import MiniRust.Iris.ParAdequacy
import MiniRust.Iris.AtomicWP
import MiniRust.Iris.IntrinsicWP
import MiniRust.Iris.ExprWP
import MiniRust.RunSoundness

/-!
# End-to-End Showcase 4: `Arc::drop` with `AtomicFetchAndOp`, Custom Extra CMRA & Later Credits

This module implements End-to-End Showcase 4 from Milestone 7B of the MiniRust Iris plan:
1. **Concrete 2-thread `Arc::drop` program (`arcDropProg`) on `X86_64`:**
   `main` allocates an 8-byte `(refcount: i32, payload: i32)` block, initializes `refcount := 2`
   and `payload := 42`, and spawns `worker(p)`. Both `worker` and `main` run the same drop step:
   `old := AtomicFetchAndOp .Sub (p, 1)`, then `Switch` on `old`: the last dropper (`old == 1`)
   reads the non-atomic `i32` payload at `p + 4`, verifies `payload == 42` via `BinOp.Rel .Eq` +
   `Intrinsic.Assume`, and deallocates `p` via `Intrinsic.Deallocate`; the first dropper (`old == 2`)
   skips payload access and deallocation. Finally `main` joins `worker`, prints `"1\n"`, tears
   down stack locals with `StorageDead`, and exits via `Intrinsic.Exit`.
2. **Custom extra CMRA via `extendMiniRustParGF`:**
   Slot `0` (global slot `18`) of `arcExtraGF` holds `constOF Qp`. Each thread's `Arc` handle owns
   a fractional share `arc_share γ (Qp.half 1)`. The last dropper combines both shares to deposit
   `arc_share γ 1` into the outer invariant, statically ruling out any further access to the
   already-deallocated `0`-refcount state.
3. **Genuine later-credit consumption (`£ 1`) with `hlc := .hasLC`:**
   Verified via `minirust_iris_par_verify_io_step_lc (hlc := .hasLC) (GF := extendMiniRustParGF arcExtraGF)
   arcDropProg arcDropProg_initOk 1 ...`, placing `£ 1` inside the outer invariant alongside a
   non-timeless nested invariant `inv arcInnerN (arcPayloadInv ...)`. Whichever thread observes
   `old == 1` extracts `£ 1` and consumes it via `lc_fupd_elim_later` to strip `▷` from
   `▷ inv arcInnerN (arcPayloadInv ...)`, opens the inner invariant to reclaim the payload and
   `alloc_alive`, and proves `arcDropProg_safe_io` and `arcDropProg_exec_safe`.
-/

open _root_.Iris _root_.Iris.BI _root_.Iris.ProofMode _root_.Iris.Algebra
open _root_.Auth _root_.Iris.ORA _root_.Iris.COFE _root_.Iris.Std
open Specr MiniRust

namespace MiniRust.Iris

/-! ## Section 1: Concrete `Arc::drop` Program (`arcDropProg`) and Runtime Tests -/

section ArcProgram

def arcMainName : FnName := ⟨⟨0⟩⟩
def arcWorkerName : FnName := ⟨⟨1⟩⟩

def arcU32Ty : Ty := .Int { signed := .Unsigned, size := Size.fromBytesConst 4 }
def arcI32Ty : Ty := .Int { signed := .Signed, size := Size.fromBytesConst 4 }
def arcPairTy : Ty := .Tuple [(⟨0⟩, arcI32Ty), (⟨4⟩, arcI32Ty)] ⟨⟨8⟩, ⟨2⟩, none⟩ none
def arcRawPtrTy : Ty := .Ptr (.Raw .None)
def arcFnPtrTy : Ty := .Ptr .FnPtr

private abbrev arcSz4 : Size := Size.fromBytesConst 4
private abbrev arcSz8 : Size := Size.fromBytesConst 8
private abbrev arcAl1 : Align := Align.ONE
private abbrev arcAl4 : Align := ⟨2⟩
private abbrev arcAl8 : Align := ⟨3⟩

def arcMRet : LocalName := ⟨⟨0⟩⟩
def arcMPtr : LocalName := ⟨⟨1⟩⟩
def arcMTid : LocalName := ⟨⟨2⟩⟩
def arcMOld : LocalName := ⟨⟨3⟩⟩

def arcWRet : LocalName := ⟨⟨0⟩⟩
def arcWArg : LocalName := ⟨⟨1⟩⟩
def arcWOld : LocalName := ⟨⟨2⟩⟩

def arcBb (n : UInt32) : BbName := ⟨⟨n⟩⟩

private abbrev arcDerefPair (loc : LocalName) : PlaceExpr :=
  .Deref (.Load (.Local loc)) arcPairTy

private abbrev arcCheckPayloadAssume (ptrLoc retLoc : LocalName) (nextBb : BbName) : Terminator :=
  .Intrinsic .Assume
    [.BinOp (.Rel .Eq) (.Load (.Field (arcDerefPair ptrLoc) 1)) (.Constant (.Int 42) arcI32Ty)]
    (.Local retLoc) (some nextBb)

private abbrev arcDeallocBlock (ptrLoc retLoc : LocalName) (nextBb : BbName) : Terminator :=
  .Intrinsic .Deallocate
    [.Load (.Local ptrLoc), .Constant (.Int 8) arcU32Ty, .Constant (.Int 4) arcU32Ty]
    (.Local retLoc) (some nextBb)

def arcMainFn : Function := {
  locals := { entries := [
    (arcMRet, unitTy), (arcMPtr, arcRawPtrTy), (arcMTid, arcU32Ty), (arcMOld, arcI32Ty)
  ] }
  args := []
  ret := arcMRet
  calling_convention := .C
  blocks := { entries := [
    (arcBb 0, {
      statements := [.StorageLive arcMPtr, .StorageLive arcMTid, .StorageLive arcMOld]
      terminator := .Intrinsic .Allocate
        [.Constant (.Int 8) arcU32Ty, .Constant (.Int 4) arcU32Ty] (.Local arcMPtr) (some (arcBb 1))
      kind := .Regular
    }),
    (arcBb 1, {
      statements := [
        .Assign (.Deref (.Load (.Local arcMPtr)) arcI32Ty) (.Constant (.Int 2) arcI32Ty),
        .Assign (.Field (arcDerefPair arcMPtr) 1) (.Constant (.Int 42) arcI32Ty)
      ]
      terminator := .Intrinsic .Spawn
        [.Constant (.FnPointer arcWorkerName) arcFnPtrTy, .Load (.Local arcMPtr)]
        (.Local arcMTid) (some (arcBb 2))
      kind := .Regular
    }),
    (arcBb 2, {
      statements := []
      terminator := .Intrinsic (.AtomicFetchAndOp .Sub)
        [.Load (.Local arcMPtr), .Constant (.Int 1) arcI32Ty] (.Local arcMOld) (some (arcBb 3))
      kind := .Regular
    }),
    (arcBb 3, {
      statements := []
      terminator := .Switch (.Load (.Local arcMOld)) ⟨[(1, arcBb 4)]⟩ (arcBb 6)
      kind := .Regular
    }),
    (arcBb 4, {
      statements := []
      terminator := arcCheckPayloadAssume arcMPtr arcMRet (arcBb 5)
      kind := .Regular
    }),
    (arcBb 5, {
      statements := []
      terminator := arcDeallocBlock arcMPtr arcMRet (arcBb 6)
      kind := .Regular
    }),
    (arcBb 6, {
      statements := []
      terminator := .Intrinsic .Join [.Load (.Local arcMTid)] (.Local arcMRet) (some (arcBb 7))
      kind := .Regular
    }),
    (arcBb 7, {
      statements := []
      terminator := .Intrinsic .PrintStdout [.Constant (.Int 1) arcI32Ty] (.Local arcMRet) (some (arcBb 8))
      kind := .Regular
    }),
    (arcBb 8, {
      statements := [.StorageDead arcMOld, .StorageDead arcMTid, .StorageDead arcMPtr]
      terminator := .Intrinsic .Exit [] (.Local arcMRet) (some (arcBb 8))
      kind := .Regular
    })
  ] }
  start := arcBb 0
  implicit_writes := false
}

def arcWorkerFn : Function := {
  locals := { entries := [(arcWRet, unitTy), (arcWArg, arcRawPtrTy), (arcWOld, arcI32Ty)] }
  args := [arcWArg]
  ret := arcWRet
  calling_convention := .C
  blocks := { entries := [
    (arcBb 0, {
      statements := [.StorageLive arcWOld]
      terminator := .Intrinsic (.AtomicFetchAndOp .Sub)
        [.Load (.Local arcWArg), .Constant (.Int 1) arcI32Ty] (.Local arcWOld) (some (arcBb 1))
      kind := .Regular
    }),
    (arcBb 1, {
      statements := []
      terminator := .Switch (.Load (.Local arcWOld)) ⟨[(1, arcBb 2)]⟩ (arcBb 4)
      kind := .Regular
    }),
    (arcBb 2, {
      statements := []
      terminator := arcCheckPayloadAssume arcWArg arcWRet (arcBb 3)
      kind := .Regular
    }),
    (arcBb 3, {
      statements := []
      terminator := arcDeallocBlock arcWArg arcWRet (arcBb 4)
      kind := .Regular
    }),
    (arcBb 4, {
      statements := [.StorageDead arcWOld]
      terminator := .Return
      kind := .Regular
    })
  ] }
  start := arcBb 0
  implicit_writes := false
}

/-- Toy refcounted `Arc::drop` program: `main` allocates `(refcount = 2, payload = 42)`,
spawns `worker`, and both threads decrement `refcount` via `AtomicFetchAndOp .Sub`. Whichever
thread observes `old == 1` validates `payload == 42` and deallocates the heap block. -/
def arcDropProg : Program := {
  functions := { entries := [(arcMainName, arcMainFn), (arcWorkerName, arcWorkerFn)] }
  start := arcMainName
  globals := { entries := [] }
  traits := { entries := [] }
  vtables := { entries := [] }
}

def arcExpectedStdout : String := "1\n"

def arcTermOk (info : TerminationInfo) (out err : String) : Prop :=
  match info with
  | .MachineStop | .MemoryLeak => out = arcExpectedStdout ∧ err = ""
  | .Deadlock => True
  | _ => False

def arcTermPost {GF : BundledGFunctors} [OutputGS GF] (info : TerminationInfo) : IProp GF :=
  match info with
  | .MachineStop | .MemoryLeak =>
    iprop(output_is .Stdout arcExpectedStdout ∗ output_is .Stderr "")
  | .Deadlock => iprop(True)
  | _ => iprop(False)

theorem arcTermPost_sound {hlc : HasLC} {GF : BundledGFunctors}
    [InvGS_gen hlc GF] [OutputGS GF]
    (info : TerminationInfo) (out err : String) :
    iprop(output_interp out err ∗ arcTermPost info) ⊢@{IProp GF} |={⊤}=>
      ⌜arcTermOk info out err⌝ := by
  cases info with
  | MachineStop | MemoryLeak =>
    unfold arcTermPost arcTermOk
    iintro ⟨Hauth, Hout, Herr⟩
    ihave %hout := output_agree .Stdout out err arcExpectedStdout $$ Hauth Hout
    ihave %herr := output_agree .Stderr out err "" $$ Hauth Herr
    imodintro; ipureintro; exact ⟨hout.symm, herr.symm⟩
  | Deadlock =>
    unfold arcTermPost arcTermOk
    iintro _; imodintro; ipureintro; trivial
  | Ub _ | Abort | IllFormed _ =>
    unfold arcTermPost
    iintro ⟨_, %Hf⟩; exfalso; exact Hf

theorem arcDropProg_wf : arcDropProg.Wf X86_64 := by
  unfold Program.Wf; decide +kernel

theorem arcDropProg_initOk : arcDropProg.InitOk X86_64 = true := by
  decide +kernel

theorem arcDropProg_noInt2Ptr : arcDropProg.noInt2Ptr = true := by
  decide

#guard (runBasicProgramPure X86_64 arcDropProg 0 500).outcome == .Terminated .MachineStop
#guard (List.range 20).all fun seed =>
  let r := runBasicProgramPure X86_64 arcDropProg seed 1000
  (r.outcome == .Terminated .MachineStop) &&
    (r.stdout == arcExpectedStdout) && (r.stderr == "")

end ArcProgram

/-! ## Section 2: Custom Extra CMRA (`arcExtraGF`), Invariants & Shared Helpers -/

section ArcGhostAndHelpers

private instance : IncOrd Qp where
  inc_ord := fun h => Frac.ord_iff.mpr (Frac.inc_iff.mp h)

/-- Custom extra ghost-functor extension placing `constOF Qp` in user slot `0` (global slot `18`). -/
noncomputable def arcExtraGF : Nat → GFunctor
  | 0 => ⟨constOF Qp⟩
  | _ => ⟨constOF Unit⟩

noncomputable abbrev ArcGF : BundledGFunctors := extendMiniRustParGF arcExtraGF

noncomputable instance : ElemG ArcGF (constOF Qp) :=
  extendMiniRustParGF_extra arcExtraGF 0 rfl

private noncomputable def arcShare (γ : GName) (q : Qp) : IProp ArcGF :=
  iOwn (F := constOF Qp) γ q

private instance arcShare_timeless (γ : GName) (q : Qp) :
    Timeless (PROP := IProp ArcGF) (arcShare γ q) := by
  unfold arcShare; infer_instance

private theorem arcShare_alloc :
    ⊢@{IProp ArcGF} |==> ∃ γ, arcShare γ 1 := by
  unfold arcShare
  exact iOwn_alloc (F := constOF Qp) (1 : Qp) Qp.valid_one

private theorem arcShare_split (γ : GName) :
    arcShare γ 1 ⊢@{IProp ArcGF} arcShare γ (Qp.half 1) ∗ arcShare γ (Qp.half 1) := by
  unfold arcShare
  have heq : (1 : Qp) = Qp.half 1 • Qp.half 1 := (Qp.half_add_half 1).symm
  have h := (iOwn_op (GF := ArcGF) (F := constOF Qp) (γ := γ) (a1 := Qp.half 1) (a2 := Qp.half 1)).mp
  rwa [← heq] at h

private theorem arcShare_combine (γ : GName) :
    arcShare γ (Qp.half 1) ∗ arcShare γ (Qp.half 1) ⊢@{IProp ArcGF} arcShare γ 1 := by
  unfold arcShare
  iintro ⟨H1, H2⟩
  ihave H := iOwn_op.mpr $$ [H1 H2]
  · isplitl [H1]; · iexact H1
    iexact H2
  rw [show Qp.half 1 • Qp.half 1 = (1 : Qp) from Qp.half_add_half 1]
  iexact H

private theorem arcShare_one_half_absurd (γ : GName) :
    arcShare γ 1 ∗ arcShare γ (Qp.half 1) ⊢@{IProp ArcGF} False := by
  unfold arcShare
  iintro ⟨H1, H2⟩
  ihave H := iOwn_cmraValid_op $$ [H1 H2]
  · isplitl [H1]; · iexact H1
    iexact H2
  icases internalCmraValid_discrete (A := Qp) $$ H with %hv
  exfalso
  have hle : ((1 : Qp) + Qp.half 1).val ≤ 1 := hv
  simp only [Qp.val_add, Qp.val_one, Qp.val_half] at hle
  grind

private abbrev arcPtr := ThinPointer (BasicProvenance Unit)
private abbrev arcPlace (p : arcPtr) : Place (BasicProvenance Unit) :=
  { ptr := p.widen none, aligned := true }

private def arcField1Ptr (p : arcPtr) : arcPtr :=
  { addr := p.addr + 4, provenance := p.provenance }

private def arcOuterN : Namespace := nroot .@ "arcOuter"
private def arcInnerN : Namespace := nroot .@ "arcInner"
private def arcJoinN : Namespace := nroot .@ "arcJoin"

private def arcI32Bytes (n : UInt8) : List ByteVal :=
  [.Init n none, .Init 0 none, .Init 0 none, .Init 0 none]

private theorem arc_encode_i32_0 : Ty.encode X86_64 arcI32Ty (.Int 0) = .ret (arcI32Bytes 0) := by
  unfold Ty.encode; rfl
private theorem arc_encode_i32_1 : Ty.encode X86_64 arcI32Ty (.Int 1) = .ret (arcI32Bytes 1) := by
  unfold Ty.encode; rfl
private theorem arc_encode_i32_2 : Ty.encode X86_64 arcI32Ty (.Int 2) = .ret (arcI32Bytes 2) := by
  unfold Ty.encode; rfl

private theorem arc_decode_i32_1 :
    OptionT.run (Ty.decode X86_64 arcI32Ty (arcI32Bytes 1)) = .ret (some (.Int 1)) := by
  unfold Ty.decode; rfl
private theorem arc_decode_i32_2 :
    OptionT.run (Ty.decode X86_64 arcI32Ty (arcI32Bytes 2)) = .ret (some (.Int 2)) := by
  unfold Ty.decode; rfl

private instance arc_place_pts_timeless {GF : BundledGFunctors} [BasicMemGS X86_64 GF]
    (env : GlobalEnv (BasicMem X86_64)) (p : Place (BasicProvenance Unit))
    (dq : DFrac) (v : Value (BasicProvenance Unit)) (ty : Ty) :
    Timeless (PROP := IProp GF) (place_pts X86_64 env p dq v ty) := by
  unfold place_pts place_pts_raw; infer_instance

private instance arc_ptr_inbounds_timeless {GF : BundledGFunctors} [BasicMemGS X86_64 GF]
    (p : arcPtr) (off : Int) (dq : DFrac) :
    Timeless (PROP := IProp GF) (ptr_inbounds_alive X86_64 p off dq) := by
  unfold ptr_inbounds_alive; split <;> infer_instance

/-- Inner invariant protecting the non-atomic payload `42` and full heap allocation liveness
`alloc_alive id .Heap arcSz8 (.own 1)` until the last dropper claims them using `token γ_claim`. -/
private noncomputable def arcPayloadInv [InvGS_gen .hasLC ArcGF] [BasicMemGS X86_64 ArcGF]
    (env : GlobalEnv (BasicMem X86_64)) (id : AllocId) (p : arcPtr) (γ_claim : GName) :
    IProp ArcGF :=
  iprop(
    (place_pts X86_64 env (arcPlace (arcField1Ptr p)) (.own 1) (.Int 42) arcI32Ty ∗
      alloc_alive (T := X86_64) id .Heap arcSz8 (.own 1)) ∨
    token γ_claim)

private instance arcPayloadInv_timeless [InvGS_gen .hasLC ArcGF] [BasicMemGS X86_64 ArcGF]
    (env : GlobalEnv (BasicMem X86_64)) (id : AllocId) (p : arcPtr) (γ_claim : GName) :
    Timeless (PROP := IProp ArcGF) (arcPayloadInv env id p γ_claim) := by
  unfold arcPayloadInv; infer_instance

/-- Outer invariant for the toy `Arc::drop` protocol:
- State `2`: initial state (`refcount = 2`), holding `£ 1`, `token γ_claim`, and nested
  non-timeless `inv arcInnerN (arcPayloadInv env id p γ_claim)`.
- State `1`: one thread dropped (`refcount = 1`), holding one `arcShare γ_share (Qp.half 1)`
  alongside `£ 1`, `token γ_claim`, and `inv arcInnerN (arcPayloadInv env id p γ_claim)`.
- State `0`: last thread dropped (`refcount = 0`) and claimed the slice, payload, and `alloc_alive`,
  leaving full `arcShare γ_share 1` so no thread with `arcShare γ_share (Qp.half 1)` can ever
  enter state `0`. -/
private noncomputable def arcOuterInv [InvGS_gen .hasLC ArcGF] [BasicMemGS X86_64 ArcGF]
    (env : GlobalEnv (BasicMem X86_64)) (id : AllocId) (p : arcPtr)
    (γ_share γ_claim : GName) : IProp ArcGF :=
  iprop(
    (alloc_slice_pts (T := X86_64) id ⟨0⟩ (.own 1) (arcI32Bytes 2) ∗
      token γ_claim ∗ £ 1 ∗ inv arcInnerN (arcPayloadInv env id p γ_claim)) ∨
    (alloc_slice_pts (T := X86_64) id ⟨0⟩ (.own 1) (arcI32Bytes 1) ∗
      arcShare γ_share (Qp.half 1) ∗ token γ_claim ∗ £ 1 ∗
      inv arcInnerN (arcPayloadInv env id p γ_claim)) ∨
    arcShare γ_share 1)

private theorem arc_widePtrWf : Target.WidePtrWf X86_64 := by
  unfold Target.WidePtrWf IntType.align IntType.usizeTy; rfl

private theorem arc_step_fupd_intro {hlc : HasLC} {GF : BundledGFunctors} [InvGS_gen hlc GF]
    (P : IProp GF) : P ⊢ |={⊤,∅}=> ▷ |={∅,⊤}=> P := by
  iintro HP; iapply fupd_mask_intro; · simp
  iintro Hclose; imodintro; imod Hclose; imodintro; iexact HP

private theorem arc_coPset_sub_top (N : Namespace) : ↑N ⊆ (⊤ : CoPset) := by
  intro _ _; exact CoPset.mem_full

private theorem arc_i32_noSafe : arcI32Ty.hasNoSafePtrs = true := by
  unfold arcI32Ty Ty.hasNoSafePtrs; rfl

private theorem arc_u32_noSafe : arcU32Ty.hasNoSafePtrs = true := by
  unfold arcU32Ty Ty.hasNoSafePtrs; rfl

private theorem arc_rawPtr_noSafe : arcRawPtrTy.hasNoSafePtrs = true := by
  unfold arcRawPtrTy Ty.hasNoSafePtrs; rfl

private theorem arc_unit_wf (prog : Program) : unitTy.Wf X86_64 prog := by
  unfold Ty.Wf unitTy Ty.checkWf; rfl

private theorem arc_i32_wf (prog : Program) : arcI32Ty.Wf X86_64 prog := by
  unfold Ty.Wf arcI32Ty Ty.checkWf; rfl

private theorem arc_u32_wf (prog : Program) : arcU32Ty.Wf X86_64 prog := by
  unfold Ty.Wf arcU32Ty Ty.checkWf; rfl

private theorem arc_rawPtr_wf (prog : Program) : arcRawPtrTy.Wf X86_64 prog := by
  unfold Ty.Wf arcRawPtrTy Ty.checkWf PtrType.checkWf; rfl

private theorem arc_iwp_wand_of {E : EffectSig} {α : Type} {hlc : HasLC} {GF : BundledGFunctors}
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

private theorem arc_iwp_wand_emp {E : EffectSig} {α : Type} {hlc : HasLC} {GF : BundledGFunctors}
    [InvGS_gen hlc GF] {H : iHandler E GF} {TermPost : TerminationInfo → IProp GF}
    {t : ITree E (Except TerminationInfo α)} {Φ Ψ : α → IProp GF}
    (ht : (emp : IProp GF) ⊢ iwp_itree H TermPost t Φ) :
    (∀ x, Φ x -∗ Ψ x) ⊢ iwp_itree H TermPost t Ψ := by
  iintro Hk
  iapply (arc_iwp_wand_of ht) $$ [] Hk
  itrivial

private theorem arc_place_pts_to_uninit {GF : BundledGFunctors} [BasicMemGS X86_64 GF]
    (env : GlobalEnv (BasicMem X86_64)) (p : Place (BasicProvenance Unit))
    (dq : DFrac) (v : Value (BasicProvenance Unit)) (ty : Ty) :
    place_pts X86_64 env p dq v ty ⊢@{IProp GF} place_pts_uninit X86_64 env p dq ty := by
  unfold place_pts place_pts_uninit
  iintro ⟨%bs, _, Hraw, _⟩; iexists bs; iexact Hraw

private theorem arc_valValid_unit {GF : BundledGFunctors} [BasicMemGS X86_64 GF]
    (env : GlobalEnv (BasicMem X86_64)) :
    (emp : IProp GF) ⊢ val_valid X86_64 env unitValue unitTy := by
  iintro _; unfold val_valid unitValue unitTy tuple_fields_valid; ipureintro; exact ⟨rfl, trivial⟩

private theorem arc_valValid_i32 {GF : BundledGFunctors} [BasicMemGS X86_64 GF]
    (env : GlobalEnv (BasicMem X86_64)) (i : Int)
    (hi : IntType.canRepresent { signed := .Signed, size := Size.fromBytesConst 4 } i = true) :
    (emp : IProp GF) ⊢ val_valid X86_64 env (.Int i) arcI32Ty := by
  iintro _; unfold val_valid arcI32Ty; ipureintro; exact hi

private theorem arc_valValid_u32 {GF : BundledGFunctors} [BasicMemGS X86_64 GF]
    (env : GlobalEnv (BasicMem X86_64)) (i : Int)
    (hi : IntType.canRepresent { signed := .Unsigned, size := Size.fromBytesConst 4 } i = true) :
    (emp : IProp GF) ⊢ val_valid X86_64 env (.Int i) arcU32Ty := by
  iintro _; unfold val_valid arcU32Ty; ipureintro; exact hi

private theorem arc_valValid_rawPtr {GF : BundledGFunctors} [BasicMemGS X86_64 GF]
    (env : GlobalEnv (BasicMem X86_64)) (p : arcPtr)
    (hpos : p.addr > 0)
    (hinb8 : SpecInt.inBounds (p.addr + 8) .Unsigned (Target.ptrSize X86_64) = true) :
    (emp : IProp GF) ⊢ val_valid X86_64 env (.Ptr (p.widen none)) arcRawPtrTy := by
  iintro _
  unfold val_valid arcRawPtrTy ptr_valid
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

private theorem arc_inbounds4_of_add8 (addr : Int) (hpos : addr > 0)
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

private theorem arc_unit_uninit_to_pts {GF : BundledGFunctors} [BasicMemGS X86_64 GF]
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
  · iapply (arc_valValid_unit env); itrivial

private theorem arc_splitPairPts {GF : BundledGFunctors} [BasicMemGS X86_64 GF]
    (env : GlobalEnv (BasicMem X86_64)) (id : AllocId) (addr : Address)
    (hal : arcAl4.isAligned addr = true) :
    let p : arcPtr := { addr := addr, provenance := some (id, ()) }
    alloc_info (T := X86_64) (GF := GF) id .Heap addr arcSz8 arcAl4 ∗
      alloc_slice_pts (T := X86_64) id ⟨0⟩ (.own 1) (List.replicate arcSz8.bytesNat .Uninit) ⊢@{IProp GF}
      place_pts_uninit X86_64 env (arcPlace p) (.own 1) arcI32Ty ∗
      place_pts_uninit X86_64 env (arcPlace (arcField1Ptr p)) (.own 1) arcI32Ty := by
  intro p
  iintro ⟨#Hinfo, Hslice⟩
  have hrep : List.replicate arcSz8.bytesNat (AbstractByte.Uninit : ByteVal) =
      List.replicate arcSz4.bytesNat .Uninit ++ List.replicate arcSz4.bytesNat .Uninit := by decide
  rw [hrep]
  icases (alloc_slice_pts_append id ⟨0⟩ (.own 1) (List.replicate arcSz4.bytesNat .Uninit)
    (List.replicate arcSz4.bytesNat .Uninit)).mp $$ Hslice with ⟨Hsl0, Hsl1⟩
  have h4b : ({ log2 := 2 } : Align).bytes = 4 := rfl
  have hmod : addr % 4 = 0 := by
    change Int.emod addr 4 = 0; rw [← h4b]
    exact beq_iff_eq.mp (by simpa only [Align.isAligned, arcAl4] using hal)
  have hal1 : arcAl4.isAligned (addr + 4) = true := by
    have h4m : Int.emod (addr + 4) 4 = 0 := by
      change (addr + 4) % 4 = 0; rw [Int.add_emod, hmod]; decide
    simpa only [Align.isAligned, arcAl4, h4b, beq_iff_eq] using h4m
  isplitl [Hsl0]
  · unfold place_pts_uninit place_pts_raw arcPlace
    iexists (List.replicate arcSz4.bytesNat .Uninit)
    iexists id, .Heap, addr, arcSz8, arcAl4, ⟨0⟩, arcSz4, arcAl4
    isplitr
    · ipureintro; refine ⟨rfl, rfl, ?_, rfl, rfl, hal, List.length_replicate⟩
      simp [p, Size.bytes, ThinPointer.widen]
    isplitr; · iexact Hinfo
    iexact Hsl0
  · unfold place_pts_uninit place_pts_raw arcPlace arcField1Ptr
    iexists (List.replicate arcSz4.bytesNat .Uninit)
    iexists id, .Heap, addr, arcSz8, arcAl4, ⟨4⟩, arcSz4, arcAl4
    isplitr
    · ipureintro; refine ⟨rfl, rfl, ?_, rfl, rfl, hal1, List.length_replicate⟩
      simp only [p, Size.bytes, ThinPointer.widen]
      rw [Int.add_comm addr 4, Int.add_sub_cancel]; rfl
    isplitr; · iexact Hinfo
    rw [show (⟨4⟩ : Offset) = ⟨({ raw := 0 } : Offset).bytesNat +
        (List.replicate arcSz4.bytesNat (AbstractByte.Uninit : ByteVal)).length⟩ by decide]
    iexact Hsl1

private theorem arc_place_pts_i32_to_slice {GF : BundledGFunctors} [BasicMemGS X86_64 GF]
    (env : GlobalEnv (BasicMem X86_64)) (id : AllocId) (addr : Address) (n : UInt8)
    (henc_n : Ty.encode X86_64 arcI32Ty (.Int (n.toNat : Int)) = .ret (arcI32Bytes n)) :
    let p : arcPtr := { addr := addr, provenance := some (id, ()) }
    alloc_info (T := X86_64) (GF := GF) id .Heap addr arcSz8 arcAl4 ∗
      place_pts X86_64 env (arcPlace p) (.own 1) (.Int (n.toNat : Int)) arcI32Ty ⊢@{IProp GF}
      alloc_slice_pts (T := X86_64) id ⟨0⟩ (.own 1) (arcI32Bytes n) := by
  intro p
  iintro ⟨#Hinfo, Hpts⟩
  unfold place_pts place_pts_raw
  icases Hpts with ⟨%bs, %henc, ⟨%id', %kind', %ba', %asz', %aal', %off', %sz', %al', ⟨_, %hprov', %hoff', _, _, _, _⟩, #Hinfo', Hsl⟩, _⟩
  have hbs : bs = arcI32Bytes n := by
    have h0 := henc.symm.trans henc_n
    cases h0; rfl
  subst hbs
  have hid : id' = id := by
    simpa [arcPlace, p, ThinPointer.widen] using hprov'.symm
  subst id'
  ihave ⟨_, %hba, _, _⟩ := alloc_info_agree id .Heap kind' addr ba' arcSz8 asz' arcAl4 aal' $$ Hinfo Hinfo'
  subst ba'
  have hoff0 : off' = ⟨0⟩ := by
    cases off' with | mk ob =>
    congr 1; simpa [Size.bytes, arcPlace, p, ThinPointer.widen] using hoff'
  subst hoff0
  iexact Hsl

private theorem arc_merge_slices_for_dealloc {GF : BundledGFunctors} [BasicMemGS X86_64 GF]
    (env : GlobalEnv (BasicMem X86_64)) (id : AllocId) (addr : Address) :
    let p : arcPtr := { addr := addr, provenance := some (id, ()) }
    alloc_info (T := X86_64) (GF := GF) id .Heap addr arcSz8 arcAl4 ∗
      alloc_slice_pts (T := X86_64) id ⟨0⟩ (.own 1) (arcI32Bytes 0) ∗
      place_pts X86_64 env (arcPlace (arcField1Ptr p)) (.own 1) (.Int 42) arcI32Ty ⊢@{IProp GF}
      ∃ bs8, ⌜bs8.length = arcSz8.bytesNat⌝ ∗
        alloc_slice_pts (T := X86_64) id ⟨0⟩ (.own 1) bs8 := by
  intro p
  iintro ⟨#Hinfo, Hsl0, Hpts1⟩
  unfold place_pts place_pts_raw
  icases Hpts1 with ⟨%bs4, _, ⟨%id', %kind', %ba', %asz', %aal', %off', %sz', %al',
    ⟨_, %hprov', %hoff', _, %hlay', _, %hlen'⟩, #Hinfo', Hsl1⟩, _⟩
  have hid : id' = id := by
    simpa [arcPlace, arcField1Ptr, p, ThinPointer.widen] using hprov'.symm
  subst id'
  ihave ⟨_, %hba, _, _⟩ := alloc_info_agree id .Heap kind' addr ba' arcSz8 asz' arcAl4 aal' $$ Hinfo Hinfo'
  subst ba'
  have hsz4 : sz' = arcSz4 := by
    have : (LayoutStrategy.Sized sz' al' : LayoutStrategy) = .Sized arcSz4 arcAl4 := by
      have hl : arcI32Ty.layout X86_64 = .ret (.Sized arcSz4 arcAl4) := rfl
      rw [hlay'] at hl; exact ITree.ret.inj hl
    exact (LayoutStrategy.Sized.inj this).1
  subst hsz4
  have hoff4 : off' = ⟨({ raw := 0 } : Offset).bytesNat + (arcI32Bytes 0).length⟩ := by
    cases off' with | mk ob =>
    congr 1
    have hob : (ob : Int) = 4 := by
      have h' := hoff'
      simp only [Size.bytes, arcField1Ptr, p, ThinPointer.widen] at h'
      rw [Int.add_comm addr 4, Int.add_sub_cancel] at h'
      exact h'
    exact Int.ofNat.inj hob
  iexists (arcI32Bytes 0 ++ bs4)
  isplitr; · ipureintro; simp [arcI32Bytes, hlen']; decide
  iapply (alloc_slice_pts_append id ⟨0⟩ (.own 1) (arcI32Bytes 0) bs4).mpr
  isplitl [Hsl0]; · iexact Hsl0
  rw [← hoff4]
  iexact Hsl1

private theorem arc_ptr_inbounds_from_alive {GF : BundledGFunctors} [BasicMemGS X86_64 GF]
    (aid : AllocId) (addr : Address) :
    let p : arcPtr := { addr := addr, provenance := some (aid, ()) }
    alloc_info (T := X86_64) (GF := GF) aid .Heap addr arcSz8 arcAl4 ∗
      alloc_alive (T := X86_64) aid .Heap arcSz8 (.own 1) ⊢@{IProp GF}
      ptr_inbounds_alive X86_64 p 4 (.own 1) := by
  intro p
  iintro ⟨#Hinfo, Halive⟩
  unfold ptr_inbounds_alive
  simp only [show (4 : Int) ≠ 0 by decide, ↓reduceIte, show (4 : Int) > 0 by decide]
  iexists aid, .Heap, addr, arcSz8, arcAl4
  isplitr; · ipureintro; refine ⟨rfl, by simp [p], by simp [p, Size.bytes]; decide⟩
  isplitr; · iexact Hinfo
  iexact Halive

private theorem arc_alive_from_ptr_inbounds {GF : BundledGFunctors} [BasicMemGS X86_64 GF]
    (aid : AllocId) (addr : Address) :
    let p : arcPtr := { addr := addr, provenance := some (aid, ()) }
    alloc_info (T := X86_64) (GF := GF) aid .Heap addr arcSz8 arcAl4 ∗
      ptr_inbounds_alive X86_64 p 4 (.own 1) ⊢@{IProp GF}
      alloc_alive (T := X86_64) aid .Heap arcSz8 (.own 1) := by
  intro p
  iintro ⟨#Hinfo, Hpib⟩
  unfold ptr_inbounds_alive
  simp only [show (4 : Int) ≠ 0 by decide, ↓reduceIte, show (4 : Int) > 0 by decide]
  icases Hpib with ⟨%id', %kind', %ba', %asz', %aal', ⟨%hprov', _, _⟩, #Hinfo', Halive⟩
  have hid : id' = aid := by
    have : some (id', ()) = some (aid, ()) := hprov'.symm
    exact (Prod.mk.inj (Option.some.inj this)).1
  subst id'
  ihave ⟨%hk, _, %hsz, _⟩ := alloc_info_agree aid .Heap kind' addr ba' arcSz8 asz' arcAl4 aal' $$ Hinfo Hinfo'
  subst hk hsz
  iexact Halive

private theorem arc_storageDead_place_uninit {T : Type} [Target T]
    {hlc : HasLC} {GF : BundledGFunctors} [InvGS_gen hlc GF] [BasicMemGS T GF] [OutputGS GF]
    (H_conc : iHandler (ConcSig (BasicMem T)) GF) (TermPost : TerminationInfo → IProp GF)
    {LeakPost : IProp GF}
    (self : Thread (BasicMem T)) (env : GlobalEnv (BasicMem T))
    (init : List (StackFrame (BasicMem T))) (frame : StackFrame (BasicMem T))
    (loc : LocalName) (ty : Ty) (size : Size) (align : Align)
    (ptr : ThinPointer (BasicProvenance Unit))
    (locals' : SpecMap LocalName (ThinPointer (BasicProvenance Unit)))
    (aid : AllocId)
    (hstack : self.stack = init ++ [frame])
    (hfty : frame.func.locals.indexAtM loc = .ret ty)
    (hlay : ty.layout T = .ret (.Sized size align))
    (hrem : frame.locals.remove loc = (some ptr, locals'))
    (hprov : ptr.provenance = some (aid, ())) :
    alloc_info (T := T) aid .Stack ptr.addr size align ∗
      alloc_alive (T := T) aid .Stack size (.own 1) ∗
      place_pts_uninit T env { ptr := ptr.widen none, aligned := true } (.own 1) ty ⊢
      iwp_itree (lang_iHandler T H_conc LeakPost) TermPost
        (self.evalStatementLang env (.StorageDead loc)).run
        (fun th => iprop(⌜th = { self with stack := init ++ [{ frame with locals := locals' }] }⌝)) := by
  iintro ⟨#Hinfo, Halive, Hu⟩
  unfold place_pts_uninit place_pts_raw
  icases Hu with ⟨%bs, %id', %kind', %ba', %asz', %aal', %off', %sz', %al',
    ⟨_, %hprov', %hoff', _, %hlay', _, %hlen'⟩, #Hinfo', Hsl⟩
  have hid : id' = aid := by
    have : some (id', ()) = some (aid, ()) := by
      simpa [ThinPointer.widen] using hprov'.symm.trans hprov
    exact (Prod.mk.inj (Option.some.inj this)).1
  subst id'
  ihave ⟨_, %hba, _, _⟩ :=
    alloc_info_agree aid .Stack kind' ptr.addr ba' size asz' align aal' $$ Hinfo Hinfo'
  subst ba'
  have hoff0 : off' = ⟨0⟩ := by
    cases off' with | mk ob =>
    congr 1
    have hob : (ob : Int) = 0 := by
      simpa [Size.bytes, ThinPointer.widen] using hoff'
    exact Int.ofNat.inj hob
  subst hoff0
  have hsz : sz' = size := by
    rw [hlay] at hlay'
    exact (LayoutStrategy.Sized.inj (ITree.ret.inj hlay')).1.symm
  subst sz'
  iapply (iwp_evalStatement_storageDead H_conc TermPost self env init frame loc ty size align ptr
    locals' aid bs hstack hfty hlay hrem hprov hlen')
  isplitr; · iexact Hinfo
  isplitl [Halive]; · iexact Halive
  iexact Hsl

private theorem arc_storageDead_place {T : Type} [Target T]
    {hlc : HasLC} {GF : BundledGFunctors} [InvGS_gen hlc GF] [BasicMemGS T GF] [OutputGS GF]
    (H_conc : iHandler (ConcSig (BasicMem T)) GF) (TermPost : TerminationInfo → IProp GF)
    {LeakPost : IProp GF}
    (self : Thread (BasicMem T)) (env : GlobalEnv (BasicMem T))
    (init : List (StackFrame (BasicMem T))) (frame : StackFrame (BasicMem T))
    (loc : LocalName) (ty : Ty) (size : Size) (align : Align)
    (ptr : ThinPointer (BasicProvenance Unit))
    (locals' : SpecMap LocalName (ThinPointer (BasicProvenance Unit)))
    (id : AllocId) (v : Value (BasicProvenance Unit))
    (hstack : self.stack = init ++ [frame])
    (hfty : frame.func.locals.indexAtM loc = .ret ty)
    (hlay : ty.layout T = .ret (.Sized size align))
    (hrem : frame.locals.remove loc = (some ptr, locals'))
    (hprov : ptr.provenance = some (id, ())) :
    alloc_info (T := T) id .Stack ptr.addr size align ∗
      alloc_alive (T := T) id .Stack size (.own 1) ∗
      place_pts T env { ptr := ptr.widen none, aligned := true } (.own 1) v ty ⊢
      iwp_itree (lang_iHandler T H_conc LeakPost) TermPost
        (self.evalStatementLang env (.StorageDead loc)).run
        (fun th => iprop(⌜th = { self with stack := init ++ [{ frame with locals := locals' }] }⌝)) := by
  iintro ⟨#Hinfo, Halive, Hpts⟩
  iapply (arc_storageDead_place_uninit H_conc TermPost self env init frame loc ty size align ptr
    locals' id hstack hfty hlay hrem hprov)
  isplitr; · iexact Hinfo
  isplitl [Halive]; · iexact Halive
  iapply (place_pts_to_uninit T env _ (.own 1) v ty) $$ Hpts

private theorem arc_storageLive_place_uninit {T : Type} [Target T]
    {hlc : HasLC} {GF : BundledGFunctors} [InvGS_gen hlc GF] [BasicMemGS T GF] [OutputGS GF]
    (H_conc : iHandler (ConcSig (BasicMem T)) GF) (TermPost : TerminationInfo → IProp GF)
    {LeakPost : IProp GF}
    (self : Thread (BasicMem T)) (env : GlobalEnv (BasicMem T))
    (init : List (StackFrame (BasicMem T))) (frame : StackFrame (BasicMem T))
    (loc : LocalName) (ty : Ty) (size : Size) (align : Align)
    (locals' : SpecMap LocalName (ThinPointer (BasicProvenance Unit)))
    (hstack : self.stack = init ++ [frame])
    (hfty : frame.func.locals.indexAtM loc = .ret ty)
    (hlay_opt : ty.layout? T = some (.Sized size align))
    (hrem : frame.locals.remove loc = (none, locals'))
    (hsz : Target.validSize T size = true) :
    (emp : IProp GF) ⊢
      iwp_itree (lang_iHandler T H_conc LeakPost) TermPost
        (self.evalStatementLang env (.StorageLive loc)).run
        (fun th => iprop(∃ aid addr,
          ⌜addr > 0 ∧ align.isAligned addr = true ∧
            SpecInt.inBounds (addr + size.bytes) .Unsigned (Target.ptrSize T) = true ∧
            th = { self with stack := init ++ [{ frame with locals := locals'.insertOnly loc { addr := addr, provenance := some (aid, ()) } }] }⌝ ∗
          alloc_info (T := T) aid .Stack addr size align ∗
          alloc_alive (T := T) aid .Stack size (.own 1) ∗
          place_pts_uninit T env
            { ptr := ({ addr := addr, provenance := some (aid, ()) } : ThinPointer (BasicProvenance Unit)).widen none,
              aligned := true }
            (.own 1) ty)) := by
  have hlay : ty.layout T = .ret (.Sized size align) :=
    Ty.layout_eq_ret_of_layout? T ty (.Sized size align) hlay_opt
  iintro Hemp
  ihave Hsl := iwp_evalStatement_storageLive H_conc TermPost self env init frame loc ty size align locals'
    hstack hfty hlay hrem hsz $$ Hemp
  iapply iwp_itree_mono $$ Hsl
  intro th; iintro ⟨%aid, %addr, ⟨%hgt, %hal, %hinb, %hth⟩, #Hinfo, Hfree, Hslice⟩
  iexists aid, addr
  isplitr; · ipureintro; exact ⟨hgt, hal, hinb, hth⟩
  isplitr; · iexact Hinfo
  isplitl [Hfree]; · iexact Hfree
  unfold place_pts_uninit place_pts_raw
  iexists (List.replicate size.bytesNat .Uninit)
  iexists aid, .Stack, addr, size, align, ⟨0⟩, size, align
  isplitr
  · ipureintro; refine ⟨rfl, rfl, ?_, hlay_opt, hlay, hal, List.length_replicate⟩
    simp [Size.bytes, ThinPointer.widen]
  isplitr; · iexact Hinfo
  iexact Hslice

private theorem arc_evalValue_constant_fnPointer
    {hlc : HasLC} {GF : BundledGFunctors} [InvGS_gen hlc GF] [BasicMemGS X86_64 GF] [OutputGS GF]
    (H_conc : iHandler (ConcSig (BasicMem X86_64)) GF) (TermPost : TerminationInfo → IProp GF)
    {LeakPost : IProp GF} (th : Thread (BasicMem X86_64)) (env : GlobalEnv (BasicMem X86_64))
    (fnName : FnName) (ptr : arcPtr) (ty : Ty)
    (hget : env.fn_ptrs.get fnName = some ptr) :
    (emp : IProp GF) ⊢
      iwp_itree (lang_iHandler X86_64 H_conc LeakPost) TermPost
        (th.evalValueLang env (.Constant (.FnPointer fnName) ty)).run
        (fun res => iprop(⌜res = ((.Ptr (ptr.widen none), ty), th)⌝)) := by
  have heval : env.evalConstant (.FnPointer fnName) = Pure.pure (.Ptr (ptr.widen none)) := by
    unfold GlobalEnv.evalConstant; dsimp only
    have hidx : (liftM (env.fn_ptrs.indexAtM fnName) : ResultPanicM arcPtr) = Pure.pure ptr := by
      simp [SpecMap.indexAtM, hget, Option.unwrapM]
    rw [hidx]; rfl
  have heq : th.evalValueLang env (.Constant (.FnPointer fnName) ty) =
      pure ((.Ptr (ptr.widen none), ty), th) := by
    unfold Thread.evalValueLang; rw [heval]; rfl
  rw [heq]; dsimp only [ExceptT.run, ExceptT.mk, ITree.pure, Pure.pure, ExceptT.pure, iwp_itree]
  iintro _; imodintro; ipureintro; rfl

private theorem arc_evalPlace_deref_field1
    {hlc : HasLC} {GF : BundledGFunctors} [InvGS_gen hlc GF] [BasicMemGS X86_64 GF] [OutputGS GF]
    (H_conc : iHandler (ConcSig (BasicMem X86_64)) GF) (TermPost : TerminationInfo → IProp GF)
    {LeakPost : IProp GF} (env : GlobalEnv (BasicMem X86_64))
    (fr : StackFrame (BasicMem X86_64)) (loc : LocalName) (locPtr p : arcPtr) (dq dqPib : DFrac)
    (hloc : fr.locals.get loc = some locPtr)
    (hlty : fr.func.locals.get loc = some arcRawPtrTy)
    (hal : arcAl4.isAligned p.addr = true)
    (hinb4 : SpecInt.inBounds (p.addr + 4) .Unsigned (Target.ptrSize X86_64) = true) :
    let th : Thread (BasicMem X86_64) := { stack := [fr], state := .Enabled, unwind_payloads := [] }
    iprop(ptr_inbounds_alive X86_64 p 4 dqPib ∗
      place_pts X86_64 env (arcPlace locPtr) dq (.Ptr (p.widen none)) arcRawPtrTy) ⊢
      iwp_itree (lang_iHandler X86_64 H_conc LeakPost) TermPost
        (th.evalPlaceLang env (.Field (arcDerefPair loc) 1)).run
        (fun res => iprop(⌜res = ((arcPlace (arcField1Ptr p), arcI32Ty), th)⌝ ∗
          ptr_inbounds_alive X86_64 p 4 dqPib ∗
          place_pts X86_64 env (arcPlace locPtr) dq (.Ptr (p.widen none)) arcRawPtrTy)) := by
  intro th
  have hwf : arcRawPtrTy.Wf X86_64 env.prog := arc_rawPtr_wf env.prog
  refine iwp_evalPlace_field H_conc TermPost th env (arcDerefPair loc) 1 _ _ ?_
  refine iwp_evalPlace_deref_raw H_conc NoErrPost th env (.Load (.Local loc)) arcPairTy _ _ ?_
  iintro ⟨Hpib, Hlp⟩
  ihave Hld := (iwp_evalValue_load_local_noSafePtrs H_conc NoErrPost th env fr loc arcRawPtrTy locPtr dq
    (.Ptr (p.widen none)) rfl hlty hloc hwf arc_rawPtr_noSafe :
    place_pts X86_64 env (arcPlace locPtr) dq (.Ptr (p.widen none)) arcRawPtrTy ⊢ _) $$ Hlp
  ihave HldF := iwp_itree_frame_r (lang_iHandler X86_64 H_conc LeakPost) NoErrPost _ _
    (ptr_inbounds_alive X86_64 p 4 dqPib) $$ Hpib Hld
  iapply iwp_itree_mono $$ HldF
  intro ((v, ty), th1); iintro ⟨⟨%heq, Hlp'⟩, Hpib'⟩
  injection heq with hvt hth1; injection hvt with hv hty; subst hv hty hth1
  iexists p.widen none, (.Raw .None), (.Sized arcSz8 arcAl4), arcAl4
  isplitr; · ipureintro; refine ⟨rfl, rfl, rfl, rfl, rfl⟩
  iexists [(⟨0⟩, arcI32Ty), (⟨4⟩, arcI32Ty)], ⟨⟨8⟩, ⟨2⟩, none⟩, none, ⟨4⟩, arcI32Ty,
    (.Sized arcSz8 arcAl4), arcSz8, (.Sized arcSz4 arcAl4), dqPib
  isplitr
  · ipureintro
    exact ⟨rfl, by decide, by decide, rfl, rfl, rfl, by decide, rfl, by decide, hinb4⟩
  · isplitl [Hpib']; · dsimp only [ThinPointer.widen, Size.bytes]; iexact Hpib'
    iintro Hpib''
    isplitr
    · ipureintro
      simp [arcPlace, arcField1Ptr, arcAl4, hal, ThinPointer.widen, LayoutStrategy.isSized, Size.bytes]
    · isplitl [Hpib'']; · dsimp only [ThinPointer.widen, Size.bytes]; iexact Hpib''
      iexact Hlp'

private theorem arc_mapStateM_nil {T : Type} [Target T]
    {hlc : HasLC} {GF : BundledGFunctors} [InvGS_gen hlc GF] [BasicMemGS T GF] [OutputGS GF]
    (H_conc : iHandler (ConcSig (BasicMem T)) GF) (TermPost : TerminationInfo → IProp GF)
    {LeakPost : IProp GF} (env : GlobalEnv (BasicMem T)) (th : Thread (BasicMem T))
    (Φ : SpecList (Value (BasicProvenance Unit) × Ty) × Thread (BasicMem T) → IProp GF) :
    Φ ([], th) ⊢
      iwp_itree (lang_iHandler T H_conc LeakPost) TermPost
        (SpecList.mapStateM [] th fun arg t => t.evalValueLang env arg).run Φ := by
  dsimp only [SpecList.mapStateM, ExceptT.run, ExceptT.mk, ITree.pure, Pure.pure, ExceptT.pure, iwp_itree]
  exact fupd_intro

private theorem arc_mapStateM_cons {T : Type} [Target T]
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

private theorem arc_outer_split [InvGS_gen .hasLC ArcGF] [BasicMemGS X86_64 ArcGF]
    (env : GlobalEnv (BasicMem X86_64)) (id : AllocId) (p : arcPtr) (γ_share γ_claim : GName) :
    ▷ arcOuterInv env id p γ_share γ_claim ⊢@{IProp ArcGF}
      (▷ alloc_slice_pts (T := X86_64) id ⟨0⟩ (.own 1) (arcI32Bytes 2) ∗
        ▷ (token γ_claim ∗ £ 1 ∗ inv arcInnerN (arcPayloadInv env id p γ_claim))) ∨
      (▷ alloc_slice_pts (T := X86_64) id ⟨0⟩ (.own 1) (arcI32Bytes 1) ∗
        ▷ arcShare γ_share (Qp.half 1) ∗ ▷ token γ_claim ∗ ▷ £ 1 ∗
        ▷ inv arcInnerN (arcPayloadInv env id p γ_claim)) ∨
      ▷ arcShare γ_share 1 := by
  unfold arcOuterInv
  iintro H
  have hor : ▷ (
      (alloc_slice_pts (T := X86_64) id ⟨0⟩ (.own 1) (arcI32Bytes 2) ∗
        token γ_claim ∗ £ 1 ∗ inv arcInnerN (arcPayloadInv env id p γ_claim)) ∨
      (alloc_slice_pts (T := X86_64) id ⟨0⟩ (.own 1) (arcI32Bytes 1) ∗
        arcShare γ_share (Qp.half 1) ∗ token γ_claim ∗ £ 1 ∗
        inv arcInnerN (arcPayloadInv env id p γ_claim)) ∨
      arcShare γ_share 1) ⊢@{IProp ArcGF}
      ▷ (alloc_slice_pts (T := X86_64) id ⟨0⟩ (.own 1) (arcI32Bytes 2) ∗
        token γ_claim ∗ £ 1 ∗ inv arcInnerN (arcPayloadInv env id p γ_claim)) ∨
      ▷ (alloc_slice_pts (T := X86_64) id ⟨0⟩ (.own 1) (arcI32Bytes 1) ∗
        arcShare γ_share (Qp.half 1) ∗ token γ_claim ∗ £ 1 ∗
        inv arcInnerN (arcPayloadInv env id p γ_claim)) ∨
      ▷ arcShare γ_share 1 :=
    (later_or.mp).trans (BI.or_mono .rfl later_or.mp)
  icases hor $$ H with (H2 | H1 | H0)
  · ileft
    icases later_sep.mp $$ H2 with ⟨Hsl2, Hrest⟩
    isplitl [Hsl2]; · iexact Hsl2
    iexact Hrest
  · iright; ileft
    icases later_sep.mp $$ H1 with ⟨Hsl1, Hrest1⟩
    icases later_sep.mp $$ Hrest1 with ⟨Hsh, Hrest2⟩
    icases later_sep.mp $$ Hrest2 with ⟨Htok, Hrest3⟩
    icases later_sep.mp $$ Hrest3 with ⟨Hlc, Hinner⟩
    isplitl [Hsl1]; · iexact Hsl1
    isplitl [Hsh]; · iexact Hsh
    isplitl [Htok]; · iexact Htok
    isplitl [Hlc]; · iexact Hlc
    iexact Hinner
  · iright; iright; iexact H0

private theorem arc_outer_close_1 [InvGS_gen .hasLC ArcGF] [BasicMemGS X86_64 ArcGF]
    (env : GlobalEnv (BasicMem X86_64)) (id : AllocId) (p : arcPtr) (γ_share γ_claim : GName) :
    alloc_slice_pts (T := X86_64) id ⟨0⟩ (.own 1) (arcI32Bytes 1) ∗
      arcShare γ_share (Qp.half 1) ∗
      ▷ (token γ_claim ∗ £ 1 ∗ inv arcInnerN (arcPayloadInv env id p γ_claim)) ⊢@{IProp ArcGF}
      ▷ arcOuterInv env id p γ_share γ_claim := by
  iintro ⟨Hsl1, Hsh, Hrest⟩
  unfold arcOuterInv
  iapply later_or.mpr; iright
  iapply later_or.mpr; ileft
  iapply later_sep.mpr; isplitl [Hsl1]; · imodintro; iexact Hsl1
  iapply later_sep.mpr; isplitl [Hsh]; · imodintro; iexact Hsh
  iexact Hrest

end ArcGhostAndHelpers

/-! ## Section 3: Shared `Arc::drop` Verification, Worker & Main Proofs -/

section ArcDropProof

private noncomputable abbrev arcParH
    [InvGS_gen .hasLC ArcGF] [BasicMemGS X86_64 ArcGF] [OutputGS ArcGF]
    [ThreadStatusGS ArcGF] [ParLockGS ArcGF]
    (env : GlobalEnv (BasicMem X86_64)) (tid : ThreadId) :
    iHandler (ConcSig (BasicMem X86_64)) ArcGF :=
  parConc_iHandler (BasicMem X86_64)
    (par_thread_steps env (basicMem_iHandler X86_64 (arcTermPost .MemoryLeak)) arcTermPost) tid

private theorem arc_par_step_fold
    [InvGS_gen .hasLC ArcGF] [BasicMemGS X86_64 ArcGF] [OutputGS ArcGF]
    [ThreadStatusGS ArcGF] [ParLockGS ArcGF]
    (env : GlobalEnv (BasicMem X86_64)) (tid : ThreadId) (t : Thread (BasicMem X86_64)) :
    iwp_itree (lang_iHandler X86_64 (arcParH env tid) (arcTermPost .MemoryLeak))
      arcTermPost (t.stepLang env).run
      (fun t' => iprop(|={⊤}[∅]▷=>
        match t'.state with
        | .Enabled => par_thread_steps env (basicMem_iHandler X86_64 (arcTermPost .MemoryLeak)) arcTermPost tid t'
        | .Terminated => thread_terminated tid.toNat
        | .BlockedOnJoin target =>
          thread_terminated target.toNat -∗
            par_thread_steps env (basicMem_iHandler X86_64 (arcTermPost .MemoryLeak)) arcTermPost tid
              { t' with state := .Enabled }
        | .BlockedOnLock lid =>
          par_lock_woken lid.toNat tid -∗
            ∀ physLocks, par_lock_interp physLocks ={⊤}=∗
              par_lock_interp physLocks ∗
              par_thread_steps env (basicMem_iHandler X86_64 (arcTermPost .MemoryLeak)) arcTermPost tid
                { t' with state := .Enabled })) ⊢
      par_thread_steps env (basicMem_iHandler X86_64 (arcTermPost .MemoryLeak)) arcTermPost tid t :=
  par_thread_steps_fold env (basicMem_iHandler X86_64 (arcTermPost .MemoryLeak)) arcTermPost tid t

/-- Unified verification of the 4-block `Arc::drop` protocol (`AtomicFetchAndOp .Sub`,
`Switch`, `Assume(payload == 42)`, `Deallocate`), parameterized by thread ID, frame layout,
and post-drop continuation `K_done`. Used by both `worker` and `main`. -/
private theorem arc_drop_blocks_verify
    [InvGS_gen .hasLC ArcGF] [BasicMemGS X86_64 ArcGF] [OutputGS ArcGF]
    [ThreadStatusGS ArcGF] [ParLockGS ArcGF]
    (env : GlobalEnv (BasicMem X86_64)) (tid : ThreadId)
    (fn : Function) (locs : SpecMap LocalName arcPtr)
    (ptrLoc oldLoc retLoc : LocalName) (ptrLocalPtr oldPtr retPtr : arcPtr)
    (bbFetch bbSwitch bbAssume bbDealloc bbDone : BbName) (stmtFetch : Int)
    (id : AllocId) (addr : Address) (γ_share γ_claim : GName)
    (hal_p : arcAl4.isAligned addr = true)
    (hinb4 : SpecInt.inBounds (addr + 4) .Unsigned (Target.ptrSize X86_64) = true)
    (hptr_loc : locs.get ptrLoc = some ptrLocalPtr)
    (hold_loc : locs.get oldLoc = some oldPtr)
    (hret_loc : locs.get retLoc = some retPtr)
    (hptr_ty : fn.locals.get ptrLoc = some arcRawPtrTy)
    (hold_ty : fn.locals.get oldLoc = some arcI32Ty)
    (hret_ty : fn.locals.get retLoc = some unitTy)
    (hbbFetch : fn.blocks.get bbFetch = some {
      statements := if stmtFetch == 0 then [] else [.StorageLive oldLoc]
      terminator := .Intrinsic (.AtomicFetchAndOp .Sub)
        [.Load (.Local ptrLoc), .Constant (.Int 1) arcI32Ty] (.Local oldLoc) (some bbSwitch)
      kind := .Regular })
    (hstmtFetch : stmtFetch = 0 ∨ stmtFetch = 1)
    (hbbSwitch : fn.blocks.get bbSwitch = some {
      statements := []
      terminator := .Switch (.Load (.Local oldLoc)) ⟨[(1, bbAssume)]⟩ bbDone
      kind := .Regular })
    (hbbAssume : fn.blocks.get bbAssume = some {
      statements := []
      terminator := arcCheckPayloadAssume ptrLoc retLoc bbDealloc
      kind := .Regular })
    (hbbDealloc : fn.blocks.get bbDealloc = some {
      statements := []
      terminator := arcDeallocBlock ptrLoc retLoc bbDone
      kind := .Regular })
    (K_done : IProp ArcGF)
    (hK :
      let p : arcPtr := { addr := addr, provenance := some (id, ()) }
      let mkFrame := fun bb stmt => ({
        func := fn, locals := locs, stack_pop_action := .BottomOfStack,
        next_block := bb, next_stmt := stmt, extra := ()
      } : StackFrame (BasicMem X86_64))
      place_pts X86_64 env (arcPlace retPtr) (.own 1) unitValue unitTy ∗
        place_pts X86_64 env (arcPlace ptrLocalPtr) (.own 1) (.Ptr (p.widen none)) arcRawPtrTy ∗
        place_pts_uninit X86_64 env (arcPlace oldPtr) (.own 1) arcI32Ty ∗
        K_done ⊢
        par_thread_steps env (basicMem_iHandler X86_64 (arcTermPost .MemoryLeak)) arcTermPost tid
          { stack := [mkFrame bbDone 0], state := .Enabled, unwind_payloads := [] }) :
    let p : arcPtr := { addr := addr, provenance := some (id, ()) }
    let mkFrame := fun bb stmt => ({
      func := fn, locals := locs, stack_pop_action := .BottomOfStack,
      next_block := bb, next_stmt := stmt, extra := ()
    } : StackFrame (BasicMem X86_64))
    alloc_info (T := X86_64) (GF := ArcGF) id .Heap addr arcSz8 arcAl4 ∗
      inv arcOuterN (arcOuterInv env id p γ_share γ_claim) ∗
      arcShare γ_share (Qp.half 1) ∗
      place_pts X86_64 env (arcPlace retPtr) (.own 1) unitValue unitTy ∗
      place_pts X86_64 env (arcPlace ptrLocalPtr) (.own 1) (.Ptr (p.widen none)) arcRawPtrTy ∗
      place_pts_uninit X86_64 env (arcPlace oldPtr) (.own 1) arcI32Ty ∗
      K_done ⊢
      par_thread_steps env (basicMem_iHandler X86_64 (arcTermPost .MemoryLeak)) arcTermPost tid
        { stack := [mkFrame bbFetch stmtFetch], state := .Enabled, unwind_payloads := [] } := by
  intro p mkFrame
  iintro ⟨#Hinfo, #Houter, Hshare, Hret, Hptr, Holdu, HKdone⟩
  -- Step 1 (`bbFetch`): `old = AtomicFetchAndOp .Sub (p, 1)`
  iapply (arc_par_step_fold env tid)
  have hstmt_idx : (stmtFetch == (SpecList.len (if stmtFetch == 0 then [] else [Statement.StorageLive oldLoc]))) = true := by
    rcases hstmtFetch with rfl | rfl <;> rfl
  iapply (iwp_stepLang_terminator_singleton (arcParH env tid) arcTermPost (LeakPost := arcTermPost .MemoryLeak)
    (mkFrame bbFetch stmtFetch) .Enabled [] env _ hbbFetch hstmt_idx _ _ .rfl)
  iapply (iwp_evalTerminator_intrinsic arc_widePtrWf (arcParH env tid) arcTermPost
    (LeakPost := arcTermPost .MemoryLeak) _ env _ _ _ _ _ _ .rfl)
  iapply (arc_iwp_wand_emp (iwp_evalPlace_local (arcParH env tid) NoErrPost
    (LeakPost := arcTermPost .MemoryLeak) { stack := [mkFrame bbFetch stmtFetch], state := .Enabled, unwind_payloads := [] }
    env oldLoc (mkFrame bbFetch stmtFetch) arcI32Ty oldPtr rfl hold_ty hold_loc))
  iintro %res %hr
  rcases res with ⟨⟨rpl, rty⟩, th1⟩
  injection hr with hpt hth1; injection hpt with hrpl hrty; subst hrpl hrty hth1; dsimp only
  -- Evaluate 2 args: `[Load (Local ptrLoc), Constant 1]`
  iapply (arc_mapStateM_cons (arcParH env tid) NoErrPost (LeakPost := arcTermPost .MemoryLeak) env)
  iapply (arc_iwp_wand_of (iwp_evalValue_load_local_noSafePtrs (arcParH env tid) NoErrPost
    (LeakPost := arcTermPost .MemoryLeak)
    { stack := [mkFrame bbFetch stmtFetch], state := .Enabled, unwind_payloads := [] }
    env (mkFrame bbFetch stmtFetch) ptrLoc arcRawPtrTy ptrLocalPtr (.own 1)
    (.Ptr (p.widen none)) rfl hptr_ty hptr_loc (arc_rawPtr_wf env.prog) arc_rawPtr_noSafe)) $$ Hptr
  iintro %res ⟨%ha0, Hptr⟩
  rcases res with ⟨a0, th2⟩
  injection ha0 with ha0 hth2; subst ha0 hth2; dsimp only
  iapply (arc_mapStateM_cons (arcParH env tid) NoErrPost (LeakPost := arcTermPost .MemoryLeak) env)
  iapply (arc_iwp_wand_emp (iwp_evalValue_constant_int (arcParH env tid) NoErrPost
    (LeakPost := arcTermPost .MemoryLeak)
    { stack := [mkFrame bbFetch stmtFetch], state := .Enabled, unwind_payloads := [] } env 1 arcI32Ty))
  iintro %res %ha1
  rcases res with ⟨a1, th3⟩
  injection ha1 with ha1 hth3; subst ha1 hth3; dsimp only
  iapply (arc_mapStateM_nil (arcParH env tid) NoErrPost (LeakPost := arcTermPost .MemoryLeak) env)
  dsimp only
  -- Apply `iwp_evalIntrinsic_atomicFetchSub` opening `inv arcOuterN`!
  iapply (show _ ⊢ iwp_itree (lang_iHandler X86_64 (arcParH env tid) (arcTermPost .MemoryLeak)) NoErrPost
      (({ stack := [mkFrame bbFetch stmtFetch], state := .Enabled, unwind_payloads := [] } :
          Thread (BasicMem X86_64)).evalIntrinsicLang env (.AtomicFetchAndOp .Sub)
        [(.Ptr (p.widen none), arcRawPtrTy), (.Int 1, arcI32Ty)] arcI32Ty).run _ from
    iwp_evalIntrinsic_atomicFetchSub (arcParH env tid) NoErrPost
      (LeakPost := arcTermPost .MemoryLeak)
      { stack := [mkFrame bbFetch stmtFetch], state := .Enabled, unwind_payloads := [] }
      env p arcRawPtrTy { signed := .Signed, size := Size.fromBytesConst 4 } 1
      arcSz4 arcAl4 arcAl4 rfl rfl (by decide) hal_p _)
  iexists (⊤ \ ↑arcOuterN)
  imod (inv_acc (E := ⊤) (N := arcOuterN) (arc_coPset_sub_top arcOuterN)) $$ Houter with ⟨Hbody, Hclose⟩
  icases (arc_outer_split env id p γ_share γ_claim) $$ Hbody with (⟨>Hsl2, Hrest⟩ | ⟨>Hsl1, >Hsh_inv, >Htok, >Hlc, Hinner_later⟩ | >Hsh1)
  · -- Branch `refcount = 2` (first dropper): decrements `2 → 1`, deposits `Hshare` into `arcOuterInv`!
    imodintro
    iexists id, .Heap, addr, arcSz8, arcAl4, ⟨0⟩, (arcI32Bytes 2), 2
    isplitr; · ipureintro; exact ⟨rfl, by simp [p, Size.bytes], rfl, arc_decode_i32_2, by decide, by decide⟩
    isplitr; · iexact Hinfo
    isplitl [Hsl2]; · iexact Hsl2
    iintro %new_bs ⟨%henc1, _⟩ Hsl1_new
    have hnew1 : new_bs = arcI32Bytes 1 := by
      have h0 := henc1.symm.trans arc_encode_i32_1
      cases h0; rfl
    subst hnew1
    imod Hclose $$ [Hsl1_new Hshare Hrest]
    · iapply (arc_outer_close_1 env id p γ_share γ_claim)
      isplitl [Hsl1_new]; · iexact Hsl1_new
      isplitl [Hshare]; · iexact Hshare
      iexact Hrest
    imodintro; dsimp only
    iexists { stack := [mkFrame bbSwitch 0], state := .Enabled, unwind_payloads := [] }
    isplitr; · ipureintro; exact ⟨arc_i32_wf env.prog, rfl⟩
    isplitr; · iapply (arc_valValid_i32 env 2 (by decide)); itrivial
    isplitl [Holdu]; · iexact Holdu
    iintro Hold
    dsimp only
    iapply arc_step_fupd_intro
    -- `bbSwitch`: `Switch old` sees `2 ≠ 1`, jumps to `bbDone`!
    iapply (arc_par_step_fold env tid)
    iapply (iwp_stepLang_terminator_singleton (arcParH env tid) arcTermPost (LeakPost := arcTermPost .MemoryLeak)
      (mkFrame bbSwitch 0) .Enabled [] env _ hbbSwitch rfl _ _ .rfl)
    iapply (iwp_evalTerminator_switch (arcParH env tid) arcTermPost (LeakPost := arcTermPost .MemoryLeak)
      _ env _ _ _ _ _ .rfl)
    iapply (arc_iwp_wand_of (iwp_evalValue_load_local_noSafePtrs (arcParH env tid) NoErrPost
      (LeakPost := arcTermPost .MemoryLeak)
      { stack := [mkFrame bbSwitch 0], state := .Enabled, unwind_payloads := [] }
      env (mkFrame bbSwitch 0) oldLoc arcI32Ty oldPtr (.own 1) (.Int 2)
      rfl hold_ty hold_loc (arc_i32_wf env.prog) arc_i32_noSafe)) $$ Hold
    iintro %res ⟨%hsv, Hold⟩
    rcases res with ⟨⟨sv, sty⟩, ths⟩
    injection hsv with hvt hths; injection hvt with hv hty; subst hv hty hths; dsimp only
    iexists 2, { stack := [mkFrame bbDone 0], state := .Enabled, unwind_payloads := [] }
    isplitr; · ipureintro; exact ⟨rfl, rfl⟩
    dsimp only
    iapply arc_step_fupd_intro
    ihave Holdu' := arc_place_pts_to_uninit env (arcPlace oldPtr) (.own 1) (.Int 2) arcI32Ty $$ Hold
    iapply hK
    isplitl [Hret]; · iexact Hret
    isplitl [Hptr]; · iexact Hptr
    isplitl [Holdu']; · iexact Holdu'
    iexact HKdone
  · -- Branch `refcount = 1` (LAST dropper!):
    -- Consume `Hlc : £ 1` via `lc_fupd_elim_later` to strip `▷` from `▷ inv arcInnerN ...`!
    imod (lc_fupd_elim_later (E := ⊤ \ ↑arcOuterN)) $$ Hlc Hinner_later with #Hinner
    ihave Hsh_full := arcShare_combine γ_share $$ [Hsh_inv Hshare]
    · isplitl [Hsh_inv]; · iexact Hsh_inv
      iexact Hshare
    imodintro
    iexists id, .Heap, addr, arcSz8, arcAl4, ⟨0⟩, (arcI32Bytes 1), 1
    isplitr; · ipureintro; exact ⟨rfl, by simp [p, Size.bytes], rfl, arc_decode_i32_1, by decide, by decide⟩
    isplitr; · iexact Hinfo
    isplitl [Hsl1]; · iexact Hsl1
    iintro %new_bs ⟨%henc0, _⟩ Hsl0_new
    have hnew0 : new_bs = arcI32Bytes 0 := by
      have h0 := henc0.symm.trans arc_encode_i32_0
      cases h0; rfl
    subst hnew0
    -- Close `arcOuterInv` in state `0` with `arcShare γ_share 1`, restoring mask to `⊤`!
    imod Hclose $$ [Hsh_full]
    · imodintro; unfold arcOuterInv; iright; iright; iexact Hsh_full
    -- Now at mask `⊤`, open `Hinner : inv arcInnerN (arcPayloadInv env id p γ_claim)`!
    imod (inv_acc (E := ⊤) (N := arcInnerN) (arc_coPset_sub_top arcInnerN)) $$ Hinner with ⟨>Hpay_body, Hinner_close⟩
    icases (show arcPayloadInv env id p γ_claim ⊢@{IProp ArcGF}
        (place_pts X86_64 env (arcPlace (arcField1Ptr p)) (.own 1) (.Int 42) arcI32Ty ∗
          alloc_alive (T := X86_64) id .Heap arcSz8 (.own 1)) ∨ token γ_claim from by
        unfold arcPayloadInv; exact .rfl) $$ Hpay_body with (⟨Hpay, Halive⟩ | Htok2)
    · imod Hinner_close $$ [Htok]
      · imodintro; unfold arcPayloadInv; iright; iexact Htok
      imodintro; dsimp only
      iexists { stack := [mkFrame bbSwitch 0], state := .Enabled, unwind_payloads := [] }
      isplitr; · ipureintro; exact ⟨arc_i32_wf env.prog, rfl⟩
      isplitr; · iapply (arc_valValid_i32 env 1 (by decide)); itrivial
      isplitl [Holdu]; · iexact Holdu
      iintro Hold
      dsimp only
      iapply arc_step_fupd_intro
      -- `bbSwitch`: `Switch old` sees `1`, jumps to `bbAssume`!
      iapply (arc_par_step_fold env tid)
      iapply (iwp_stepLang_terminator_singleton (arcParH env tid) arcTermPost (LeakPost := arcTermPost .MemoryLeak)
        (mkFrame bbSwitch 0) .Enabled [] env _ hbbSwitch rfl _ _ .rfl)
      iapply (iwp_evalTerminator_switch (arcParH env tid) arcTermPost (LeakPost := arcTermPost .MemoryLeak)
        _ env _ _ _ _ _ .rfl)
      iapply (arc_iwp_wand_of (iwp_evalValue_load_local_noSafePtrs (arcParH env tid) NoErrPost
        (LeakPost := arcTermPost .MemoryLeak)
        { stack := [mkFrame bbSwitch 0], state := .Enabled, unwind_payloads := [] }
        env (mkFrame bbSwitch 0) oldLoc arcI32Ty oldPtr (.own 1) (.Int 1)
        rfl hold_ty hold_loc (arc_i32_wf env.prog) arc_i32_noSafe)) $$ Hold
      iintro %res ⟨%hsv, Hold⟩
      rcases res with ⟨⟨sv, sty⟩, ths⟩
      injection hsv with hvt hths; injection hvt with hv hty; subst hv hty hths; dsimp only
      iexists 1, { stack := [mkFrame bbAssume 0], state := .Enabled, unwind_payloads := [] }
      isplitr; · ipureintro; exact ⟨rfl, rfl⟩
      dsimp only
      iapply arc_step_fupd_intro
      -- `bbAssume`: `Assume (Load (Field (Deref (Load ptrLoc)) 1) == 42)` → `bbDealloc`!
      iapply (arc_par_step_fold env tid)
      iapply (iwp_stepLang_terminator_singleton (arcParH env tid) arcTermPost (LeakPost := arcTermPost .MemoryLeak)
        (mkFrame bbAssume 0) .Enabled [] env _ hbbAssume rfl _ _ .rfl)
      iapply (iwp_evalTerminator_intrinsic arc_widePtrWf (arcParH env tid) arcTermPost
        (LeakPost := arcTermPost .MemoryLeak) _ env _ _ _ _ _ _ .rfl)
      iapply (arc_iwp_wand_emp (iwp_evalPlace_local (arcParH env tid) NoErrPost
        (LeakPost := arcTermPost .MemoryLeak)
        { stack := [mkFrame bbAssume 0], state := .Enabled, unwind_payloads := [] }
        env retLoc (mkFrame bbAssume 0) unitTy retPtr rfl hret_ty hret_loc))
      iintro %res %hr_a
      rcases res with ⟨⟨rpl_a, rty_a⟩, th_a1⟩
      injection hr_a with hpt htha; injection hpt with hrpla hrtya; subst hrpla hrtya htha; dsimp only
      iapply (arc_mapStateM_cons (arcParH env tid) NoErrPost (LeakPost := arcTermPost .MemoryLeak) env)
      ihave Hpib := arc_ptr_inbounds_from_alive id addr $$ [Halive]
      · isplitr; · iexact Hinfo
        iexact Halive
      iapply (arc_iwp_wand_of (iwp_evalValue_binOp_rel_int (arcParH env tid) NoErrPost
        (LeakPost := arcTermPost .MemoryLeak)
        { stack := [mkFrame bbAssume 0], state := .Enabled, unwind_payloads := [] }
        env .Eq (.Load (.Field (arcDerefPair ptrLoc) 1)) (.Constant (.Int 42) arcI32Ty)
        (fun res => iprop(⌜res = ((.Bool true, .Bool), { stack := [mkFrame bbAssume 0], state := .Enabled, unwind_payloads := [] })⌝ ∗
          ptr_inbounds_alive X86_64 p 4 (.own 1) ∗
          place_pts X86_64 env (arcPlace ptrLocalPtr) (.own 1) (.Ptr (p.widen none)) arcRawPtrTy ∗
          place_pts X86_64 env (arcPlace (arcField1Ptr p)) (.own 1) (.Int 42) arcI32Ty))
        iprop(ptr_inbounds_alive X86_64 p 4 (.own 1) ∗
          place_pts X86_64 env (arcPlace ptrLocalPtr) (.own 1) (.Ptr (p.widen none)) arcRawPtrTy ∗
          place_pts X86_64 env (arcPlace (arcField1Ptr p)) (.own 1) (.Int 42) arcI32Ty)
        ?_)) $$ [Hpib Hptr Hpay]
      · iintro ⟨Hpib0, Hptr0, Hpay0⟩
        iapply (iwp_evalValue_load_noSafePtrs (arcParH env tid) NoErrPost (LeakPost := arcTermPost .MemoryLeak)
          _ env _ _ _ .rfl)
        iapply (arc_iwp_wand_of (arc_evalPlace_deref_field1 (arcParH env tid) NoErrPost
          (LeakPost := arcTermPost .MemoryLeak) env (mkFrame bbAssume 0)
          ptrLoc ptrLocalPtr p (.own 1) (.own 1) hptr_loc hptr_ty hal_p hinb4)) $$ [Hpib0 Hptr0]
        · isplitl [Hpib0]; · iexact Hpib0
          iexact Hptr0
        iintro %res ⟨%hpl1, Hpib1, Hptr1⟩
        rcases res with ⟨⟨spl1, sty1⟩, th_a2⟩
        injection hpl1 with hpt htha2; injection hpt with hspl1 hsty1; subst hspl1 hsty1 htha2; dsimp only
        iexists (.own 1), (.Int 42)
        isplitr; · ipureintro; exact ⟨arc_i32_wf env.prog, arc_i32_noSafe⟩
        isplitl [Hpay0]; · iexact Hpay0
        iintro Hpay1
        iapply (arc_iwp_wand_emp (iwp_evalValue_constant_int (arcParH env tid) NoErrPost
          (LeakPost := arcTermPost .MemoryLeak)
          { stack := [mkFrame bbAssume 0], state := .Enabled, unwind_payloads := [] } env 42 arcI32Ty))
        iintro %res %hc42
        rcases res with ⟨⟨rv42, rty42⟩, th_a3⟩
        injection hc42 with hvt htha3; injection hvt with hrv hty; subst hrv hty htha3; dsimp only
        iexists { signed := .Signed, size := Size.fromBytesConst 4 }, 42, 42
        isplitr; · ipureintro; exact ⟨rfl, rfl, rfl⟩
        dsimp only [GlobalEnv.evalRelOp, compare, compareOfLessAndEq]
        isplitr; · ipureintro; rfl
        isplitl [Hpib1]; · iexact Hpib1
        isplitl [Hptr1]; · iexact Hptr1
        iexact Hpay1
      · isplitl [Hpib]; · iexact Hpib
        isplitl [Hptr]; · iexact Hptr
        iexact Hpay
      iintro %res ⟨%hcmp, Hpib1, Hptr1, Hpay1⟩
      rcases res with ⟨a0, th_a4⟩
      injection hcmp with ha0 htha4; subst ha0 htha4; dsimp only
      iapply (arc_mapStateM_nil (arcParH env tid) NoErrPost (LeakPost := arcTermPost .MemoryLeak) env)
      dsimp only
      iapply (arc_iwp_wand_emp (iwp_evalIntrinsic_assume (arcParH env tid) NoErrPost
        (LeakPost := arcTermPost .MemoryLeak)
        { stack := [mkFrame bbAssume 0], state := .Enabled, unwind_payloads := [] } env .Bool))
      iintro %res %ha_res
      rcases res with ⟨aval, th_a5⟩
      injection ha_res with haval htha5; subst haval htha5; dsimp only
      iexists { stack := [mkFrame bbDealloc 0], state := .Enabled, unwind_payloads := [] }
      isplitr; · ipureintro; exact ⟨arc_unit_wf env.prog, rfl⟩
      isplitr; · rw [show (Value.Tuple [] : Value (BasicProvenance Unit)) = unitValue from rfl]; iapply (arc_valValid_unit env); itrivial
      isplitl [Hret]; · iapply (arc_place_pts_to_uninit env) $$ Hret
      iintro Hret
      dsimp only
      iapply arc_step_fupd_intro
      -- `bbDealloc`: `Deallocate(p, 8, 4)` → `bbDone`!
      iapply (arc_par_step_fold env tid)
      iapply (iwp_stepLang_terminator_singleton (arcParH env tid) arcTermPost (LeakPost := arcTermPost .MemoryLeak)
        (mkFrame bbDealloc 0) .Enabled [] env _ hbbDealloc rfl _ _ .rfl)
      iapply (iwp_evalTerminator_intrinsic arc_widePtrWf (arcParH env tid) arcTermPost
        (LeakPost := arcTermPost .MemoryLeak) _ env _ _ _ _ _ _ .rfl)
      iapply (arc_iwp_wand_emp (iwp_evalPlace_local (arcParH env tid) NoErrPost
        (LeakPost := arcTermPost .MemoryLeak)
        { stack := [mkFrame bbDealloc 0], state := .Enabled, unwind_payloads := [] }
        env retLoc (mkFrame bbDealloc 0) unitTy retPtr rfl hret_ty hret_loc))
      iintro %res %hr_d
      rcases res with ⟨⟨rpl_d, rty_d⟩, th_d1⟩
      injection hr_d with hpt hthd1; injection hpt with hrpld hrtyd; subst hrpld hrtyd hthd1; dsimp only
      iapply (arc_mapStateM_cons (arcParH env tid) NoErrPost (LeakPost := arcTermPost .MemoryLeak) env)
      iapply (arc_iwp_wand_of (iwp_evalValue_load_local_noSafePtrs (arcParH env tid) NoErrPost
        (LeakPost := arcTermPost .MemoryLeak)
        { stack := [mkFrame bbDealloc 0], state := .Enabled, unwind_payloads := [] }
        env (mkFrame bbDealloc 0) ptrLoc arcRawPtrTy ptrLocalPtr (.own 1)
        (.Ptr (p.widen none)) rfl hptr_ty hptr_loc (arc_rawPtr_wf env.prog) arc_rawPtr_noSafe)) $$ Hptr1
      iintro %res ⟨%hd0, Hptr2⟩
      rcases res with ⟨d0, th_d2⟩
      injection hd0 with hd0 hthd2; subst hd0 hthd2; dsimp only
      iapply (arc_mapStateM_cons (arcParH env tid) NoErrPost (LeakPost := arcTermPost .MemoryLeak) env)
      iapply (arc_iwp_wand_emp (iwp_evalValue_constant_int (arcParH env tid) NoErrPost
        (LeakPost := arcTermPost .MemoryLeak)
        { stack := [mkFrame bbDealloc 0], state := .Enabled, unwind_payloads := [] } env 8 arcU32Ty))
      iintro %res %hd1
      rcases res with ⟨d1, th_d3⟩
      injection hd1 with hd1 hthd3; subst hd1 hthd3; dsimp only
      iapply (arc_mapStateM_cons (arcParH env tid) NoErrPost (LeakPost := arcTermPost .MemoryLeak) env)
      iapply (arc_iwp_wand_emp (iwp_evalValue_constant_int (arcParH env tid) NoErrPost
        (LeakPost := arcTermPost .MemoryLeak)
        { stack := [mkFrame bbDealloc 0], state := .Enabled, unwind_payloads := [] } env 4 arcU32Ty))
      iintro %res %hd2
      rcases res with ⟨d2, th_d4⟩
      injection hd2 with hd2 hthd4; subst hd2 hthd4; dsimp only
      iapply (arc_mapStateM_nil (arcParH env tid) NoErrPost (LeakPost := arcTermPost .MemoryLeak) env)
      dsimp only
      ihave Halive' := arc_alive_from_ptr_inbounds id addr $$ [Hpib1]
      · isplitr; · iexact Hinfo
        iexact Hpib1
      ihave ⟨%bs8, %hlen8, Hsl8⟩ := arc_merge_slices_for_dealloc env id addr $$ [Hsl0_new Hpay1]
      · isplitr; · iexact Hinfo
        isplitl [Hsl0_new]; · iexact Hsl0_new
        iexact Hpay1
      iapply (arc_iwp_wand_of (iwp_evalIntrinsic_deallocate (arcParH env tid) NoErrPost
        (LeakPost := arcTermPost .MemoryLeak)
        { stack := [mkFrame bbDealloc 0], state := .Enabled, unwind_payloads := [] }
        env p 8 4 arcRawPtrTy arcU32Ty arcU32Ty arcSz8 arcAl4 id bs8 rfl rfl rfl hlen8)) $$ [Halive' Hsl8]
      · isplitr; · iexact Hinfo
        isplitl [Halive']; · iexact Halive'
        iexact Hsl8
      iintro %res %hd_res
      rcases res with ⟨dval, th_d5⟩
      injection hd_res with hdval hthd5; subst hdval hthd5; dsimp only
      iexists { stack := [mkFrame bbDone 0], state := .Enabled, unwind_payloads := [] }
      isplitr; · ipureintro; exact ⟨arc_unit_wf env.prog, rfl⟩
      isplitr; · iapply (arc_valValid_unit env); itrivial
      isplitl [Hret]; · iapply (arc_place_pts_to_uninit env) $$ Hret
      iintro Hret
      dsimp only
      iapply arc_step_fupd_intro
      ihave Holdu' := arc_place_pts_to_uninit env (arcPlace oldPtr) (.own 1) (.Int 1) arcI32Ty $$ Hold
      iapply hK
      isplitl [Hret]; · iexact Hret
      isplitl [Hptr2]; · iexact Hptr2
      isplitl [Holdu']; · iexact Holdu'
      iexact HKdone
    · -- Impossible: `arcInnerN` already held `token γ_claim`!
      icombine Htok Htok2 gives %Hf
      exfalso; exact Hf
  · -- Branch `refcount = 0`: impossible because `arcShare γ_share 1 ∗ arcShare γ_share (Qp.half 1) ⊢ False`!
    ihave %Hf := arcShare_one_half_absurd γ_share $$ [Hsh1 Hshare]
    · isplitl [Hsh1]; · iexact Hsh1
      iexact Hshare
    exfalso; exact Hf

private def arcMainLocs1 (retPtr : arcPtr) : SpecMap LocalName arcPtr :=
  SpecMap.empty.insertOnly arcMRet retPtr

private def arcMainLocs4 (retPtr pPtr tidPtr oldPtr : arcPtr) : SpecMap LocalName arcPtr :=
  ⟨[(arcMRet, retPtr), (arcMPtr, pPtr), (arcMTid, tidPtr), (arcMOld, oldPtr)]⟩

private abbrev arcMainFrame (locs : SpecMap LocalName arcPtr) (bb : BbName) (stmt : Int) :
    StackFrame (BasicMem X86_64) := {
  func := arcMainFn
  locals := locs
  stack_pop_action := .BottomOfStack
  next_block := bb
  next_stmt := stmt
  extra := ()
}

private abbrev arcWorkerFrame (locs : SpecMap LocalName arcPtr) (bb : BbName) (stmt : Int) :
    StackFrame (BasicMem X86_64) := {
  func := arcWorkerFn
  locals := locs
  stack_pop_action := .BottomOfStack
  next_block := bb
  next_stmt := stmt
  extra := ()
}

private abbrev arcTh (fr : StackFrame (BasicMem X86_64)) : Thread (BasicMem X86_64) :=
  { stack := [fr], state := .Enabled, unwind_payloads := [] }

private theorem arc_worker_verify
    [InvGS_gen .hasLC ArcGF] [BasicMemGS X86_64 ArcGF] [OutputGS ArcGF]
    [ThreadStatusGS ArcGF] [ParLockGS ArcGF]
    (env : GlobalEnv (BasicMem X86_64)) (γ_join : GName × GName)
    (id retId argId : AllocId) (addr : Address) (retPtr argPtr : arcPtr)
    (γ_share γ_claim : GName)
    (hal_p : arcAl4.isAligned addr = true)
    (hinb4 : SpecInt.inBounds (addr + 4) .Unsigned (Target.ptrSize X86_64) = true)
    (hr_prov : retPtr.provenance = some (retId, ()))
    (ha_prov : argPtr.provenance = some (argId, ())) :
    let p : arcPtr := { addr := addr, provenance := some (id, ()) }
    let initLocs := (SpecMap.empty.insertOnly arcWRet retPtr).insertOnly arcWArg argPtr
    alloc_info (T := X86_64) (GF := ArcGF) id .Heap addr arcSz8 arcAl4 ∗
      inv arcOuterN (arcOuterInv env id p γ_share γ_claim) ∗
      arcShare γ_share (Qp.half 1) ∗
      finish_oblig arcJoinN γ_join 1 emp ∗
      alloc_info (T := X86_64) retId .Stack retPtr.addr Size.ZERO arcAl1 ∗
      alloc_alive (T := X86_64) retId .Stack Size.ZERO (.own 1) ∗
      place_pts_uninit X86_64 env (arcPlace retPtr) (.own 1) unitTy ∗
      alloc_info (T := X86_64) argId .Stack argPtr.addr arcSz8 arcAl8 ∗
      alloc_alive (T := X86_64) argId .Stack arcSz8 (.own 1) ∗
      place_pts X86_64 env (arcPlace argPtr) (.own 1) (.Ptr (p.widen none)) arcRawPtrTy ⊢
      par_thread_steps env (basicMem_iHandler X86_64 (arcTermPost .MemoryLeak)) arcTermPost 1
        { stack := [arcWorkerFrame initLocs (arcBb 0) 0], state := .Enabled, unwind_payloads := [] } := by
  intro p initLocs
  iintro ⟨#Hinfo, #Houter, Hshare, Hfin, #Hri, Hra, Hru, #Hai, Haa, Hap⟩
  ihave Hrp := arc_unit_uninit_to_pts env (arcPlace retPtr) $$ Hru
  -- `bb0`, stmt 0: `StorageLive arcWOld`
  iapply (arc_par_step_fold env 1)
  iapply (iwp_stepLang_stmt_singleton (arcParH env 1) arcTermPost (LeakPost := arcTermPost .MemoryLeak)
    (arcWorkerFrame initLocs (arcBb 0) 0) .Enabled [] env _ (.StorageLive arcWOld) rfl rfl rfl _ _ .rfl)
  iapply (arc_iwp_wand_emp (arc_storageLive_place_uninit (arcParH env 1) NoErrPost
    (LeakPost := arcTermPost .MemoryLeak) (arcTh (arcWorkerFrame initLocs (arcBb 0) 0))
    env [] (arcWorkerFrame initLocs (arcBb 0) 0) arcWOld arcI32Ty arcSz4 arcAl4 initLocs
    rfl rfl rfl rfl (by decide)))
  iintro %th1 ⟨%oldId, %oldAddr, ⟨_, _, _, %hth1⟩, #Hoi, Hoa, Holdu⟩
  subst hth1
  let oldPtr : arcPtr := { addr := oldAddr, provenance := some (oldId, ()) }
  let locs := initLocs.insertOnly arcWOld oldPtr
  iexists [], (arcWorkerFrame locs (arcBb 0) 0)
  isplitr; · ipureintro; rfl
  dsimp only [List.nil_append]
  rw [show (0 : Int) + 1 = 1 from rfl]
  iapply arc_step_fupd_intro
  -- `bb0..bb3` via shared `arc_drop_blocks_verify`!
  iapply (arc_drop_blocks_verify env 1 arcWorkerFn locs arcWArg arcWOld arcWRet
    argPtr oldPtr retPtr
    (arcBb 0) (arcBb 1) (arcBb 2) (arcBb 3) (arcBb 4) 1 id addr γ_share γ_claim
    hal_p hinb4
    (by dsimp only [locs, initLocs]; rfl)
    (by dsimp only [locs, initLocs]; rfl)
    (by dsimp only [locs, initLocs]; rfl)
    rfl rfl rfl
    rfl (Or.inr rfl) rfl rfl rfl
    iprop(alloc_info (T := X86_64) retId .Stack retPtr.addr Size.ZERO arcAl1 ∗
      alloc_alive (T := X86_64) retId .Stack Size.ZERO (.own 1) ∗
      alloc_info (T := X86_64) argId .Stack argPtr.addr arcSz8 arcAl8 ∗
      alloc_alive (T := X86_64) argId .Stack arcSz8 (.own 1) ∗
      alloc_info (T := X86_64) oldId .Stack oldPtr.addr arcSz4 arcAl4 ∗
      alloc_alive (T := X86_64) oldId .Stack arcSz4 (.own 1) ∗
      finish_oblig arcJoinN γ_join 1 emp)
    ?_)
  · iintro ⟨Hrp, Hap, Holdu, #Hri2, Hra, #Hai2, Haa, #Hoi2, Hoa, Hfin⟩
    -- `bb4`, stmt 0: `StorageDead arcWOld`
    iapply (arc_par_step_fold env 1)
    iapply (iwp_stepLang_stmt_singleton (arcParH env 1) arcTermPost (LeakPost := arcTermPost .MemoryLeak)
      (arcWorkerFrame locs (arcBb 4) 0) .Enabled [] env _ (.StorageDead arcWOld) rfl rfl rfl _ _ .rfl)
    iapply (arc_iwp_wand_of (arc_storageDead_place_uninit (arcParH env 1) NoErrPost
      (LeakPost := arcTermPost .MemoryLeak) (arcTh (arcWorkerFrame locs (arcBb 4) 0))
      env [] (arcWorkerFrame locs (arcBb 4) 0) arcWOld arcI32Ty arcSz4 arcAl4 oldPtr initLocs oldId
      rfl rfl rfl (by dsimp only [locs, initLocs]; rfl) rfl)) $$ [Hoa Holdu]
    · isplitr; · iexact Hoi2
      isplitl [Hoa]; · iexact Hoa
      iexact Holdu
    iintro %th_sd %hth_sd
    subst hth_sd
    iexists [], (arcWorkerFrame initLocs (arcBb 4) 0)
    isplitr; · ipureintro; rfl
    dsimp only [List.nil_append]
    rw [show (0 : Int) + 1 = 1 from rfl]
    iapply arc_step_fupd_intro
    -- `bb4`, terminator: `Return` (`.BottomOfStack`)
    iapply (arc_par_step_fold env 1)
    iapply (iwp_stepLang_terminator_singleton (arcParH env 1) arcTermPost (LeakPost := arcTermPost .MemoryLeak)
      (arcWorkerFrame initLocs (arcBb 4) 1) .Enabled [] env _ rfl rfl _ _ .rfl)
    ihave Hau := arc_place_pts_to_uninit env (arcPlace argPtr) (.own 1) (.Ptr (p.widen none)) arcRawPtrTy $$ Hap
    iapply (arc_iwp_wand_of (iwp_evalTerminator_return_bottom_unit (arcParH env 1) arcTermPost
      (LeakPost := arcTermPost .MemoryLeak) env (arcWorkerFrame initLocs (arcBb 4) 1) []
      arcWArg arcRawPtrTy retPtr argPtr retId argId arcSz8 arcAl8 (thread_terminated (1 : Int).toNat)
      (by dsimp only [arcWorkerFrame, arcWorkerFn]; decide) rfl rfl rfl rfl hr_prov ha_prov rfl (arc_unit_wf env.prog))) $$ [Hra Hrp Haa Hau Hfin]
    · isplitr; · iexact Hri2
      isplitl [Hra]; · iexact Hra
      isplitl [Hrp]; · iexact Hrp
      isplitr; · iexact Hai2
      isplitl [Haa]; · iexact Haa
      isplitl [Hau]; · iexact Hau
      have hfb : ⊢@{IProp ArcGF}
          finish_oblig arcJoinN γ_join (1 : Int) emp -∗
          ▷ emp -∗
          (thread_terminated (1 : Int).toNat -∗ thread_terminated (1 : Int).toNat) -∗
          (arcParH env 1).handle .finishBottomFrame (fun _ => thread_terminated (1 : Int).toNat) := by
        dsimp only [arcParH]
        exact parConc_handle_finishBottomFrame env
          (basicMem_iHandler X86_64 (arcTermPost .MemoryLeak)) arcTermPost arcJoinN γ_join (1 : Int) emp
          (fun _ => thread_terminated (1 : Int).toNat)
      iapply hfb $$ Hfin
      · imodintro; itrivial
      · iintro Ht; iexact Ht
    iintro %th' ⟨%hth', #Hterm⟩
    subst hth'; dsimp only
    iapply arc_step_fupd_intro
    iexact Hterm
  · isplitr; · iexact Hinfo
    isplitr; · iexact Houter
    isplitl [Hshare]; · iexact Hshare
    isplitl [Hrp]; · iexact Hrp
    isplitl [Hap]; · iexact Hap
    isplitl [Holdu]; · iexact Holdu
    isplitr; · iexact Hri
    isplitl [Hra]; · iexact Hra
    isplitr; · iexact Hai
    isplitl [Haa]; · iexact Haa
    isplitr; · iexact Hoi
    isplitl [Hoa]; · iexact Hoa
    iexact Hfin

private theorem arc_fnFromPtr_worker {GF : BundledGFunctors} [BasicMemGS X86_64 GF]
    (m₀ : Machine (BasicMem X86_64)) (start_fn : Function) (ret_ty : Ty)
    (t₀ : Thread (BasicMem X86_64)) (retPtr : arcPtr) (retId : AllocId)
    (hpost : MachineNewPost X86_64 arcDropProg .Stdout .Stderr m₀ start_fn ret_ty t₀ retPtr retId) :
    listSep (fn_init_res X86_64 m₀.toGlobalEnv) m₀.toGlobalEnv.prog.functions.entries ⊢@{IProp GF}
      ∃ workerPtr,
        ⌜m₀.toGlobalEnv.fn_ptrs.get arcWorkerName = some workerPtr ∧
          0 < workerPtr.addr ∧
          m₀.toGlobalEnv.fnFromPtr (.Ptr (workerPtr.widen none)) = .ret (.ok arcWorkerFn)⌝ := by
  have hentries : m₀.toGlobalEnv.prog.functions.entries = [(arcMainName, arcMainFn), (arcWorkerName, arcWorkerFn)] := by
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
  refine ⟨hget1, hpos1, fnFromPtr_of_fn_ptrs_dom m₀.toGlobalEnv arcWorkerName arcWorkerFn ptr1 ?_ hget1 ?_ ?_⟩
  · change m₀.prog.functions.get arcWorkerName = some arcWorkerFn; rw [hpost.prog_eq]; rfl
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
    have hcases : name = arcMainName ∨ name = arcWorkerName := by
      change arcDropProg.functions.get name = some f0 at hf0
      unfold arcDropProg at hf0
      rcases name with ⟨⟨s⟩⟩
      by_cases h0 : s = 0
      · left; simp [h0]; rfl
      · by_cases h1 : s = 1
        · right; simp [h1]; rfl
        · exfalso
          have hgetn : (SpecMap.mk [(arcMainName, arcMainFn), (arcWorkerName, arcWorkerFn)]).get ⟨⟨s⟩⟩ = none := by
            unfold SpecMap.get List.find?
            have hc0 : (compare arcMainName ⟨⟨s⟩⟩ == .eq) = false := by
              simp only [beq_eq_false_iff_ne]; intro hc
              exact h0 (by cases (Std.LawfulEqOrd.eq_of_compare hc : arcMainName = ⟨⟨s⟩⟩); rfl)
            have hc1 : (compare arcWorkerName ⟨⟨s⟩⟩ == .eq) = false := by
              simp only [beq_eq_false_iff_ne]; intro hc
              exact h1 (by cases (Std.LawfulEqOrd.eq_of_compare hc : arcWorkerName = ⟨⟨s⟩⟩); rfl)
            simp [hc0, hc1]
          change (SpecMap.mk [(arcMainName, arcMainFn), (arcWorkerName, arcWorkerFn)]).get ⟨⟨s⟩⟩ = some f0 at hf0
          rw [hgetn] at hf0; cases hf0
    rcases hcases with rfl | rfl
    · exact absurd (Option.some.inj (hget0.symm.trans hg')) hne_ptr
    · rfl

/-- Main post-drop verification (`bb6 → bb7 → bb8`): joins `worker`, prints `"1\n"`,
tears down stack locals with `StorageDead`, and exits via `Intrinsic.Exit`. -/
private theorem arc_main_bb6_to_exit
    [InvGS_gen .hasLC ArcGF] [BasicMemGS X86_64 ArcGF] [OutputGS ArcGF]
    [ThreadStatusGS ArcGF] [ParLockGS ArcGF]
    (env : GlobalEnv (BasicMem X86_64)) (γ_join : GName × GName)
    (retPtr pPtr tidPtr oldPtr p : arcPtr)
    (pId tidId oldId : AllocId)
    (hp_prov : pPtr.provenance = some (pId, ()))
    (htid_prov : tidPtr.provenance = some (tidId, ()))
    (hold_prov : oldPtr.provenance = some (oldId, ()))
    (hstdout : env.stdout = .Stdout) :
    let locs := arcMainLocs4 retPtr pPtr tidPtr oldPtr
    place_pts X86_64 env (arcPlace retPtr) (.own 1) unitValue unitTy ∗
      place_pts X86_64 env (arcPlace pPtr) (.own 1) (.Ptr (p.widen none)) arcRawPtrTy ∗
      place_pts X86_64 env (arcPlace tidPtr) (.own 1) (.Int 1) arcU32Ty ∗
      place_pts_uninit X86_64 env (arcPlace oldPtr) (.own 1) arcI32Ty ∗
      alloc_info (T := X86_64) pId .Stack pPtr.addr arcSz8 arcAl8 ∗
      alloc_alive (T := X86_64) pId .Stack arcSz8 (.own 1) ∗
      alloc_info (T := X86_64) tidId .Stack tidPtr.addr arcSz4 arcAl4 ∗
      alloc_alive (T := X86_64) tidId .Stack arcSz4 (.own 1) ∗
      alloc_info (T := X86_64) oldId .Stack oldPtr.addr arcSz4 arcAl4 ∗
      alloc_alive (T := X86_64) oldId .Stack arcSz4 (.own 1) ∗
      join_handle arcJoinN γ_join 1 emp ∗
      output_is .Stdout "" ∗
      output_is .Stderr "" ⊢@{IProp ArcGF}
      par_thread_steps env (basicMem_iHandler X86_64 (arcTermPost .MemoryLeak)) arcTermPost 0
        { stack := [arcMainFrame locs (arcBb 6) 0], state := .Enabled, unwind_payloads := [] } := by
  intro locs
  iintro ⟨Hrp, Hp, Htid, Holdu, #Hpi, Hpa, #Hti, Hta, #Hoi, Hoa, Hjh, Hout, Herr⟩
  -- Shared `bb7 → bb8`: `PrintStdout [1]`, `StorageDead` for locals, `Exit`
  have hbb7 :
      alloc_info (T := X86_64) pId .Stack pPtr.addr arcSz8 arcAl8 ∗
      alloc_info (T := X86_64) tidId .Stack tidPtr.addr arcSz4 arcAl4 ∗
      alloc_info (T := X86_64) oldId .Stack oldPtr.addr arcSz4 arcAl4 ∗
      place_pts X86_64 env (arcPlace retPtr) (.own 1) unitValue unitTy ∗
      place_pts X86_64 env (arcPlace pPtr) (.own 1) (.Ptr (p.widen none)) arcRawPtrTy ∗
      place_pts X86_64 env (arcPlace tidPtr) (.own 1) (.Int 1) arcU32Ty ∗
      place_pts_uninit X86_64 env (arcPlace oldPtr) (.own 1) arcI32Ty ∗
      alloc_alive (T := X86_64) pId .Stack arcSz8 (.own 1) ∗
      alloc_alive (T := X86_64) tidId .Stack arcSz4 (.own 1) ∗
      alloc_alive (T := X86_64) oldId .Stack arcSz4 (.own 1) ∗
      output_is .Stdout "" ∗
      output_is .Stderr "" ⊢@{IProp ArcGF}
      par_thread_steps env (basicMem_iHandler X86_64 (arcTermPost .MemoryLeak)) arcTermPost 0
        { stack := [arcMainFrame locs (arcBb 7) 0], state := .Enabled, unwind_payloads := [] } := by
    iintro ⟨#Hpi7, #Hti7, #Hoi7, Hrp7, Hp7, Htid7, Holdu7, Hpa7, Hta7, Hoa7, Hout7, Herr7⟩
    -- `bb7`: `PrintStdout [1]` → `bb8`
    iapply (arc_par_step_fold env 0)
    iapply (iwp_stepLang_terminator_singleton (arcParH env 0) arcTermPost (LeakPost := arcTermPost .MemoryLeak)
      (arcMainFrame locs (arcBb 7) 0) .Enabled [] env _ rfl rfl _ _ .rfl)
    iapply (iwp_evalTerminator_intrinsic arc_widePtrWf (arcParH env 0) arcTermPost
      (LeakPost := arcTermPost .MemoryLeak) _ env _ _ _ _ _ _ .rfl)
    iapply (arc_iwp_wand_emp (iwp_evalPlace_local (arcParH env 0) NoErrPost
      (LeakPost := arcTermPost .MemoryLeak) (arcTh (arcMainFrame locs (arcBb 7) 0))
      env arcMRet (arcMainFrame locs (arcBb 7) 0) unitTy retPtr rfl rfl rfl))
    iintro %res %hr7
    rcases res with ⟨⟨rpl7, rty7⟩, th7⟩
    injection hr7 with hpt hth7; injection hpt with hrpl7 hrty7; subst hrpl7 hrty7 hth7; dsimp only
    iapply (arc_mapStateM_cons (arcParH env 0) NoErrPost (LeakPost := arcTermPost .MemoryLeak) env)
    iapply (arc_iwp_wand_emp (iwp_evalValue_constant_int (arcParH env 0) NoErrPost
      (LeakPost := arcTermPost .MemoryLeak) (arcTh (arcMainFrame locs (arcBb 7) 0)) env 1 arcI32Ty))
    iintro %res %hc1
    rcases res with ⟨a0, th8⟩
    injection hc1 with ha0 hth8; subst ha0 hth8; dsimp only
    iapply (arc_mapStateM_nil (arcParH env 0) NoErrPost (LeakPost := arcTermPost .MemoryLeak) env)
    dsimp only
    iapply (arc_iwp_wand_of (iwp_evalIntrinsic_printStdout (arcParH env 0) NoErrPost
      (LeakPost := arcTermPost .MemoryLeak) (arcTh (arcMainFrame locs (arcBb 7) 0))
      env [(.Int 1, arcI32Ty)]
      (fun p hp => by simp at hp; subst hp; exact Or.inl ⟨1, rfl⟩) "")) $$ [Hout7]
    · rw [hstdout]; iexact Hout7
    iintro %res ⟨%hpr, Hout8⟩
    rcases res with ⟨pval, th9⟩
    injection hpr with hpval hth9; subst hpval hth9; dsimp only
    rw [hstdout, show "" ++ evalPrintOutput [(.Int 1, arcI32Ty)] = arcExpectedStdout from rfl]
    iexists { stack := [arcMainFrame locs (arcBb 8) 0], state := .Enabled, unwind_payloads := [] }
    isplitr; · ipureintro; exact ⟨arc_unit_wf env.prog, rfl⟩
    isplitr; · iapply (arc_valValid_unit env); itrivial
    isplitl [Hrp7]; · iapply (arc_place_pts_to_uninit env) $$ Hrp7
    iintro Hrp8
    dsimp only
    iapply arc_step_fupd_intro
    -- `bb8`, stmt 0: `StorageDead arcMOld`
    let locs3 : SpecMap LocalName arcPtr := ⟨[(arcMRet, retPtr), (arcMPtr, pPtr), (arcMTid, tidPtr)]⟩
    iapply (arc_par_step_fold env 0)
    iapply (iwp_stepLang_stmt_singleton (arcParH env 0) arcTermPost (LeakPost := arcTermPost .MemoryLeak)
      (arcMainFrame locs (arcBb 8) 0) .Enabled [] env _ (.StorageDead arcMOld) rfl rfl rfl _ _ .rfl)
    iapply (arc_iwp_wand_of (arc_storageDead_place_uninit (arcParH env 0) NoErrPost
      (LeakPost := arcTermPost .MemoryLeak) (arcTh (arcMainFrame locs (arcBb 8) 0))
      env [] (arcMainFrame locs (arcBb 8) 0) arcMOld arcI32Ty arcSz4 arcAl4 oldPtr locs3 oldId
      rfl rfl rfl rfl hold_prov)) $$ [Hoa7 Holdu7]
    · isplitr; · iexact Hoi7
      isplitl [Hoa7]; · iexact Hoa7
      iexact Holdu7
    iintro %th_s0 %hth_s0
    subst hth_s0
    iexists [], (arcMainFrame locs3 (arcBb 8) 0)
    isplitr; · ipureintro; rfl
    dsimp only [List.nil_append]
    rw [show (0 : Int) + 1 = 1 from rfl]
    iapply arc_step_fupd_intro
    -- `bb8`, stmt 1: `StorageDead arcMTid`
    let locs2 : SpecMap LocalName arcPtr := ⟨[(arcMRet, retPtr), (arcMPtr, pPtr)]⟩
    iapply (arc_par_step_fold env 0)
    iapply (iwp_stepLang_stmt_singleton (arcParH env 0) arcTermPost (LeakPost := arcTermPost .MemoryLeak)
      (arcMainFrame locs3 (arcBb 8) 1) .Enabled [] env _ (.StorageDead arcMTid) rfl rfl rfl _ _ .rfl)
    iapply (arc_iwp_wand_of (arc_storageDead_place (arcParH env 0) NoErrPost
      (LeakPost := arcTermPost .MemoryLeak) (arcTh (arcMainFrame locs3 (arcBb 8) 1))
      env [] (arcMainFrame locs3 (arcBb 8) 1) arcMTid arcU32Ty arcSz4 arcAl4 tidPtr locs2 tidId (.Int 1)
      rfl rfl rfl rfl htid_prov)) $$ [Hta7 Htid7]
    · isplitr; · iexact Hti7
      isplitl [Hta7]; · iexact Hta7
      iexact Htid7
    iintro %th_s1 %hth_s1
    subst hth_s1
    iexists [], (arcMainFrame locs2 (arcBb 8) 1)
    isplitr; · ipureintro; rfl
    dsimp only [List.nil_append]
    rw [show (1 : Int) + 1 = 2 from rfl]
    iapply arc_step_fupd_intro
    -- `bb8`, stmt 2: `StorageDead arcMPtr`
    let locs1 := arcMainLocs1 retPtr
    iapply (arc_par_step_fold env 0)
    iapply (iwp_stepLang_stmt_singleton (arcParH env 0) arcTermPost (LeakPost := arcTermPost .MemoryLeak)
      (arcMainFrame locs2 (arcBb 8) 2) .Enabled [] env _ (.StorageDead arcMPtr) rfl rfl rfl _ _ .rfl)
    iapply (arc_iwp_wand_of (arc_storageDead_place (arcParH env 0) NoErrPost
      (LeakPost := arcTermPost .MemoryLeak) (arcTh (arcMainFrame locs2 (arcBb 8) 2))
      env [] (arcMainFrame locs2 (arcBb 8) 2) arcMPtr arcRawPtrTy arcSz8 arcAl8 pPtr locs1 pId
      (.Ptr (p.widen none)) rfl rfl rfl rfl hp_prov)) $$ [Hpa7 Hp7]
    · isplitr; · iexact Hpi7
      isplitl [Hpa7]; · iexact Hpa7
      iexact Hp7
    iintro %th_s2 %hth_s2
    subst hth_s2
    iexists [], (arcMainFrame locs1 (arcBb 8) 2)
    isplitr; · ipureintro; rfl
    dsimp only [List.nil_append]
    rw [show (2 : Int) + 1 = 3 from rfl]
    iapply arc_step_fupd_intro
    -- `bb8`, terminator: `Exit`
    iapply (arc_par_step_fold env 0)
    iapply (iwp_stepLang_terminator_singleton (arcParH env 0) arcTermPost (LeakPost := arcTermPost .MemoryLeak)
      (arcMainFrame locs1 (arcBb 8) 3) .Enabled [] env _ rfl rfl _ _ .rfl)
    rw [evalTerminatorLang_intrinsic]
    iapply (iwp_itree_noErr_bind (lang_iHandler X86_64 (arcParH env 0) (arcTermPost .MemoryLeak)) arcTermPost)
    iapply (arc_iwp_wand_emp (iwp_evalPlace_local (arcParH env 0) NoErrPost
      (LeakPost := arcTermPost .MemoryLeak) (arcTh (arcMainFrame locs1 (arcBb 8) 3))
      env arcMRet (arcMainFrame locs1 (arcBb 8) 3) unitTy retPtr rfl rfl rfl))
    iintro %res %hr8
    rcases res with ⟨⟨rpl8, rty8⟩, th10⟩
    injection hr8 with hpt hth10; injection hpt with hrpl8 hrty8; subst hrpl8 hrty8 hth10; dsimp only
    iapply (iwp_itree_noErr_bind (lang_iHandler X86_64 (arcParH env 0) (arcTermPost .MemoryLeak)) arcTermPost)
    iapply (arc_mapStateM_nil (arcParH env 0) NoErrPost (LeakPost := arcTermPost .MemoryLeak) env)
    dsimp only
    iapply (iwp_itree_bind (lang_iHandler X86_64 (arcParH env 0) (arcTermPost .MemoryLeak)) arcTermPost)
    iapply (iwp_evalIntrinsic_exit (arcParH env 0) arcTermPost (LeakPost := arcTermPost .MemoryLeak) _ env [] unitTy)
    unfold arcTermPost
    isplit
    · isplitl [Hout8]; · iexact Hout8
      iexact Herr7
    · isplitl [Hout8]; · iexact Hout8
      iexact Herr7
  -- `bb6`: `Join (Load tid)` → `bb7`
  iapply (arc_par_step_fold env 0)
  iapply (iwp_stepLang_terminator_singleton (arcParH env 0) arcTermPost (LeakPost := arcTermPost .MemoryLeak)
    (arcMainFrame locs (arcBb 6) 0) .Enabled [] env _ rfl rfl _ _ .rfl)
  iapply (iwp_evalTerminator_intrinsic arc_widePtrWf (arcParH env 0) arcTermPost
    (LeakPost := arcTermPost .MemoryLeak) _ env _ _ _ _ _ _ .rfl)
  iapply (arc_iwp_wand_emp (iwp_evalPlace_local (arcParH env 0) NoErrPost
    (LeakPost := arcTermPost .MemoryLeak) (arcTh (arcMainFrame locs (arcBb 6) 0))
    env arcMRet (arcMainFrame locs (arcBb 6) 0) unitTy retPtr rfl rfl rfl))
  iintro %res %hr6
  rcases res with ⟨⟨rpl6, rty6⟩, th6⟩
  injection hr6 with hpt hth6; injection hpt with hrpl6 hrty6; subst hrpl6 hrty6 hth6; dsimp only
  iapply (arc_mapStateM_cons (arcParH env 0) NoErrPost (LeakPost := arcTermPost .MemoryLeak) env)
  iapply (arc_iwp_wand_of (iwp_evalValue_load_local_noSafePtrs (arcParH env 0) NoErrPost
    (LeakPost := arcTermPost .MemoryLeak) (arcTh (arcMainFrame locs (arcBb 6) 0))
    env (arcMainFrame locs (arcBb 6) 0) arcMTid arcU32Ty tidPtr (.own 1) (.Int 1)
    rfl rfl rfl (arc_u32_wf env.prog) arc_u32_noSafe)) $$ Htid
  iintro %res ⟨%ha0, Htid⟩
  rcases res with ⟨a0, th7⟩
  injection ha0 with ha0 hth7; subst ha0 hth7; dsimp only
  iapply (arc_mapStateM_nil (arcParH env 0) NoErrPost (LeakPost := arcTermPost .MemoryLeak) env)
  dsimp only
  iapply (iwp_evalIntrinsic_join (arcParH env 0) NoErrPost (LeakPost := arcTermPost .MemoryLeak) _ env 1 arcU32Ty)
  dsimp only [arcParH]
  iapply (parConc_handle_join env (basicMem_iHandler X86_64 (arcTermPost .MemoryLeak))
    arcTermPost arcJoinN γ_join (0 : Int) (1 : Int) emp) $$ Hjh [Hrp Hp Htid Holdu Hpa Hta Hoa Hout Herr]
  iintro %done _
  cases done with
  | true =>
    simp only [↓reduceIte]
    iexists { stack := [arcMainFrame locs (arcBb 7) 0], state := .Enabled, unwind_payloads := [] }
    isplitr; · ipureintro; exact ⟨arc_unit_wf env.prog, rfl⟩
    isplitr; · iapply (arc_valValid_unit env); itrivial
    isplitl [Hrp]; · iapply (arc_place_pts_to_uninit env) $$ Hrp
    iintro Hrp; dsimp only
    iapply arc_step_fupd_intro
    iapply hbb7
    isplitr; · iexact Hpi
    isplitr; · iexact Hti
    isplitr; · iexact Hoi
    isplitl [Hrp]; · iexact Hrp
    isplitl [Hp]; · iexact Hp
    isplitl [Htid]; · iexact Htid
    isplitl [Holdu]; · iexact Holdu
    isplitl [Hpa]; · iexact Hpa
    isplitl [Hta]; · iexact Hta
    isplitl [Hoa]; · iexact Hoa
    isplitl [Hout]; · iexact Hout
    iexact Herr
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte]
    iexists { stack := [arcMainFrame locs (arcBb 7) 0], state := .BlockedOnJoin 1, unwind_payloads := [] }
    isplitr; · ipureintro; exact ⟨arc_unit_wf env.prog, rfl⟩
    isplitr; · iapply (arc_valValid_unit env); itrivial
    isplitl [Hrp]; · iapply (arc_place_pts_to_uninit env) $$ Hrp
    iintro Hrp; dsimp only
    iapply arc_step_fupd_intro
    iintro _
    iapply hbb7
    isplitr; · iexact Hpi
    isplitr; · iexact Hti
    isplitr; · iexact Hoi
    isplitl [Hrp]; · iexact Hrp
    isplitl [Hp]; · iexact Hp
    isplitl [Htid]; · iexact Htid
    isplitl [Holdu]; · iexact Holdu
    isplitl [Hpa]; · iexact Hpa
    isplitl [Hta]; · iexact Hta
    isplitl [Hoa]; · iexact Hoa
    isplitl [Hout]; · iexact Hout
    iexact Herr

/-- Main entry verification (`bb0 → bb1 → bb2..bb5 → bb6..bb8`): allocates locals and shared
`(refcount, payload)`, initializes `refcount = 2` and `payload = 42`, allocates `inv arcInnerN`
and `inv arcOuterN` (depositing `£ 1` inside `arcOuterN`), splits `arcShare γ_share 1`, spawns
`worker`, runs `arc_drop_blocks_verify`, joins `worker`, prints `"1\n"`, tears down locals, and
exits. -/
private theorem arc_main_bb0_to_exit
    [InvGS_gen .hasLC ArcGF] [BasicMemGS X86_64 ArcGF] [OutputGS ArcGF]
    [ThreadStatusGS ArcGF] [ParLockGS ArcGF]
    (env : GlobalEnv (BasicMem X86_64)) (retPtr workerPtr : arcPtr)
    (hfn_w : env.fnFromPtr (.Ptr (workerPtr.widen none)) = .ret (.ok arcWorkerFn))
    (hget_w : env.fn_ptrs.get arcWorkerName = some workerPtr)
    (hstdout : env.stdout = .Stdout) :
    £ 1 ∗
      thread_count 1 ∗
      place_pts X86_64 env (arcPlace retPtr) (.own 1) unitValue unitTy ∗
      output_is .Stdout "" ∗
      output_is .Stderr "" ⊢@{IProp ArcGF}
      par_thread_steps env (basicMem_iHandler X86_64 (arcTermPost .MemoryLeak)) arcTermPost 0
        { stack := [arcMainFrame (arcMainLocs1 retPtr) (arcBb 0) 0], state := .Enabled, unwind_payloads := [] } := by
  have hstepSL : ∀ (locs : SpecMap LocalName arcPtr) (stmtIdx : Int) (loc : LocalName)
      (ty : Ty) (sz : Size) (al : Align) (R : IProp ArcGF)
      (hne : (stmtIdx == (SpecList.len [Statement.StorageLive arcMPtr, .StorageLive arcMTid, .StorageLive arcMOld])) = false)
      (hstmt : SpecList.indexAtM [Statement.StorageLive arcMPtr, .StorageLive arcMTid, .StorageLive arcMOld] stmtIdx = .ret (.StorageLive loc))
      (hfty : arcMainFn.locals.indexAtM loc = .ret ty)
      (hlay : ty.layout? X86_64 = some (.Sized sz al))
      (hrem : locs.remove loc = (none, locs))
      (hsz : Target.validSize X86_64 sz = true),
      (∀ (aid : AllocId) (ptr : arcPtr),
        ⌜ptr.provenance = some (aid, ())⌝ ∗
          alloc_info (T := X86_64) aid .Stack ptr.addr sz al ∗
          alloc_alive (T := X86_64) aid .Stack sz (.own 1) ∗
          place_pts_uninit X86_64 env (arcPlace ptr) (.own 1) ty ∗ R ⊢
          par_thread_steps env (basicMem_iHandler X86_64 (arcTermPost .MemoryLeak)) arcTermPost 0
            { stack := [arcMainFrame (locs.insertOnly loc ptr) (arcBb 0) (stmtIdx + 1)],
              state := .Enabled, unwind_payloads := [] }) →
      R ⊢ par_thread_steps env (basicMem_iHandler X86_64 (arcTermPost .MemoryLeak)) arcTermPost 0
        { stack := [arcMainFrame locs (arcBb 0) stmtIdx], state := .Enabled, unwind_payloads := [] } := by
    intro locs stmtIdx loc ty sz al R hne hstmt hfty hlay hrem hsz hnext
    iintro HR
    iapply (arc_par_step_fold env 0)
    iapply (iwp_stepLang_stmt_singleton (arcParH env 0) arcTermPost (LeakPost := arcTermPost .MemoryLeak)
      (arcMainFrame locs (arcBb 0) stmtIdx) .Enabled [] env _ (.StorageLive loc) rfl hne hstmt _ _ .rfl)
    iapply (arc_iwp_wand_emp (arc_storageLive_place_uninit (arcParH env 0) NoErrPost
      (LeakPost := arcTermPost .MemoryLeak) (arcTh (arcMainFrame locs (arcBb 0) stmtIdx))
      env [] (arcMainFrame locs (arcBb 0) stmtIdx) loc ty sz al locs rfl hfty hlay hrem hsz))
    iintro %th1 ⟨%aid, %addr, ⟨_, _, _, %hth1⟩, #Hinfo_l, Hal_l, Hu_l⟩
    subst hth1
    let lptr : arcPtr := { addr := addr, provenance := some (aid, ()) }
    iexists [], { arcMainFrame locs (arcBb 0) stmtIdx with locals := locs.insertOnly loc lptr }
    isplitr; · ipureintro; rfl
    dsimp only [List.nil_append]
    iapply arc_step_fupd_intro
    iapply (hnext aid lptr)
    isplitr; · ipureintro; rfl
    isplitr; · iexact Hinfo_l
    isplitl [Hal_l]; · iexact Hal_l
    isplitl [Hu_l]; · iexact Hu_l
    iexact HR
  -- `bb0`: `StorageLive arcMPtr, arcMTid, arcMOld`
  refine hstepSL (arcMainLocs1 retPtr) 0 arcMPtr arcRawPtrTy arcSz8 arcAl8 _ rfl rfl rfl rfl rfl (by decide) fun pId pPtr => ?_
  refine hstepSL ((arcMainLocs1 retPtr).insertOnly arcMPtr pPtr) 1 arcMTid arcU32Ty arcSz4 arcAl4 _ rfl rfl rfl rfl rfl (by decide) fun tidId tidPtr => ?_
  refine hstepSL (((arcMainLocs1 retPtr).insertOnly arcMPtr pPtr).insertOnly arcMTid tidPtr) 2 arcMOld arcI32Ty arcSz4 arcAl4 _ rfl rfl rfl rfl rfl (by decide) fun oldId oldPtr => ?_
  have hlocs_eq : ((((arcMainLocs1 retPtr).insertOnly arcMPtr pPtr).insertOnly arcMTid tidPtr).insertOnly arcMOld oldPtr) =
      arcMainLocs4 retPtr pPtr tidPtr oldPtr := rfl
  rw [hlocs_eq, show (2 : Int) + 1 = 3 from rfl]
  let locs := arcMainLocs4 retPtr pPtr tidPtr oldPtr
  iintro ⟨%hold_prov, #Hoi, Hoa, Holdu, ⟨%htid_prov, #Hti, Hta, Htidu, ⟨%hp_prov, #Hpi, Hpa, Hpu, Hlc, Hcnt, Hrp, Hout, Herr⟩⟩⟩
  -- `bb0` terminator: `Allocate(8, 4) -> pPtr, bb1`
  iapply (arc_par_step_fold env 0)
  iapply (iwp_stepLang_terminator_singleton (arcParH env 0) arcTermPost (LeakPost := arcTermPost .MemoryLeak)
    (arcMainFrame locs (arcBb 0) 3) .Enabled [] env _ rfl rfl _ _ .rfl)
  iapply (iwp_evalTerminator_intrinsic arc_widePtrWf (arcParH env 0) arcTermPost
    (LeakPost := arcTermPost .MemoryLeak) _ env _ _ _ _ _ _ .rfl)
  iapply (arc_iwp_wand_emp (iwp_evalPlace_local (arcParH env 0) NoErrPost
    (LeakPost := arcTermPost .MemoryLeak) (arcTh (arcMainFrame locs (arcBb 0) 3))
    env arcMPtr (arcMainFrame locs (arcBb 0) 3) arcRawPtrTy pPtr rfl rfl rfl))
  iintro %res %hr
  rcases res with ⟨⟨rpl, rty⟩, th1⟩
  injection hr with hpt hth1; injection hpt with hrpl hrty; subst hrpl hrty hth1; dsimp only
  iapply (arc_mapStateM_cons (arcParH env 0) NoErrPost (LeakPost := arcTermPost .MemoryLeak) env)
  iapply (arc_iwp_wand_emp (iwp_evalValue_constant_int (arcParH env 0) NoErrPost
    (LeakPost := arcTermPost .MemoryLeak) (arcTh (arcMainFrame locs (arcBb 0) 3)) env 8 arcU32Ty))
  iintro %res %ha0
  rcases res with ⟨a0, th2⟩
  injection ha0 with ha0 hth2; subst ha0 hth2; dsimp only
  iapply (arc_mapStateM_cons (arcParH env 0) NoErrPost (LeakPost := arcTermPost .MemoryLeak) env)
  iapply (arc_iwp_wand_emp (iwp_evalValue_constant_int (arcParH env 0) NoErrPost
    (LeakPost := arcTermPost .MemoryLeak) (arcTh (arcMainFrame locs (arcBb 0) 3)) env 4 arcU32Ty))
  iintro %res %ha1
  rcases res with ⟨a1, th3⟩
  injection ha1 with ha1 hth3; subst ha1 hth3; dsimp only
  iapply (arc_mapStateM_nil (arcParH env 0) NoErrPost (LeakPost := arcTermPost .MemoryLeak) env)
  dsimp only
  have halloc := iwp_evalIntrinsic_allocate (arcParH env 0) NoErrPost
    (LeakPost := arcTermPost .MemoryLeak) (arcTh (arcMainFrame locs (arcBb 0) 3)) env 8 4
    arcU32Ty arcU32Ty (.Raw .None) arcSz8 arcAl4 rfl rfl rfl (by decide)
  change _ ⊢ iwp_itree _ _ ((arcTh (arcMainFrame locs (arcBb 0) 3)).evalIntrinsicLang env .Allocate
    [(.Int 8, arcU32Ty), (.Int 4, arcU32Ty)] arcRawPtrTy).run _ at halloc
  iapply (arc_iwp_wand_emp halloc)
  iintro %res ⟨%id, %addr, ⟨%hpos, %hal_p, %hinb8, %hres⟩, #Hinfo, Halive, Hslice⟩
  rcases res with ⟨val, th4⟩
  injection hres with hres_eq hth4; subst hres_eq hth4; dsimp only
  let p : arcPtr := { addr := addr, provenance := some (id, ()) }
  have hinb4 := arc_inbounds4_of_add8 addr hpos hinb8
  iexists { stack := [arcMainFrame locs (arcBb 1) 0], state := .Enabled, unwind_payloads := [] }
  isplitr; · ipureintro; exact ⟨arc_rawPtr_wf env.prog, rfl⟩
  isplitr; · iapply (arc_valValid_rawPtr env p hpos hinb8); itrivial
  isplitl [Hpu]; · iexact Hpu
  iintro Hp
  dsimp only
  ihave ⟨Hf0u, Hf1u⟩ := arc_splitPairPts env id addr hal_p $$ [Hslice]
  · isplitr; · iexact Hinfo
    iexact Hslice
  iapply arc_step_fupd_intro
  -- `bb1`, stmt 0: `*p = 2` (initialize atomic refcount to `2`)
  iapply (arc_par_step_fold env 0)
  iapply (iwp_stepLang_stmt_singleton (arcParH env 0) arcTermPost (LeakPost := arcTermPost .MemoryLeak)
    (arcMainFrame locs (arcBb 1) 0) .Enabled [] env _ _ rfl rfl rfl _ _ .rfl)
  iapply (iwp_evalStatement_assign (arcParH env 0) NoErrPost (LeakPost := arcTermPost .MemoryLeak)
    _ env _ _ _ _ .rfl)
  iapply (iwp_evalPlace_deref_raw (arcParH env 0) NoErrPost (LeakPost := arcTermPost .MemoryLeak)
    _ env _ arcI32Ty _ _ .rfl)
  iapply (arc_iwp_wand_of (iwp_evalValue_load_local_noSafePtrs (arcParH env 0) NoErrPost
    (LeakPost := arcTermPost .MemoryLeak) (arcTh (arcMainFrame locs (arcBb 1) 0))
    env (arcMainFrame locs (arcBb 1) 0) arcMPtr arcRawPtrTy pPtr (.own 1)
    (.Ptr (p.widen none)) rfl rfl rfl (arc_rawPtr_wf env.prog) arc_rawPtr_noSafe)) $$ Hp
  iintro %res ⟨%hv, Hp⟩
  rcases res with ⟨⟨v, ty⟩, th5⟩
  injection hv with hvt hth5; injection hvt with hv hty; subst hv hty hth5; dsimp only
  iexists p.widen none, (.Raw .None), (.Sized arcSz4 arcAl4), arcAl4
  isplitr; · ipureintro; exact ⟨rfl, rfl, rfl, rfl, rfl⟩
  have hal_w : arcAl4.isAligned (p.widen none).thin_pointer.addr = true := hal_p
  rw [hal_w]
  iapply (arc_iwp_wand_emp (iwp_evalValue_constant_int (arcParH env 0) NoErrPost
    (LeakPost := arcTermPost .MemoryLeak) (arcTh (arcMainFrame locs (arcBb 1) 0)) env 2 arcI32Ty))
  iintro %res %hv2
  rcases res with ⟨⟨v2, ty2⟩, th6⟩
  injection hv2 with hvt hth6; injection hvt with hv2 hty2; subst hv2 hty2 hth6; dsimp only
  isplitr; · ipureintro; exact ⟨rfl, arc_widePtrWf, arc_i32_wf env.prog⟩
  isplitl [Hf0u]; · iexact Hf0u
  isplitr; · iapply (arc_valValid_i32 env 2 (by decide)); itrivial
  iintro Hf0
  iexists [], (arcMainFrame locs (arcBb 1) 0)
  isplitr; · ipureintro; rfl
  dsimp only [List.nil_append]
  rw [show (0 : Int) + 1 = 1 from rfl]
  iapply arc_step_fupd_intro
  -- `bb1`, stmt 1: `(*p).1 = 42` (initialize non-atomic payload to `42`)
  iapply (arc_par_step_fold env 0)
  iapply (iwp_stepLang_stmt_singleton (arcParH env 0) arcTermPost (LeakPost := arcTermPost .MemoryLeak)
    (arcMainFrame locs (arcBb 1) 1) .Enabled [] env _ _ rfl rfl rfl _ _ .rfl)
  iapply (iwp_evalStatement_assign (arcParH env 0) NoErrPost (LeakPost := arcTermPost .MemoryLeak)
    _ env _ _ _ _ .rfl)
  ihave Hpib := arc_ptr_inbounds_from_alive id addr $$ [Halive]
  · isplitr; · iexact Hinfo
    iexact Halive
  iapply (arc_iwp_wand_of (arc_evalPlace_deref_field1 (arcParH env 0) NoErrPost
    (LeakPost := arcTermPost .MemoryLeak) env (arcMainFrame locs (arcBb 1) 1)
    arcMPtr pPtr p (.own 1) (.own 1) rfl rfl hal_p hinb4)) $$ [Hpib Hp]
  · isplitl [Hpib]; · iexact Hpib
    iexact Hp
  iintro %res ⟨%hpl1, Hpib, Hp⟩
  rcases res with ⟨⟨pl1, ty1⟩, th7⟩
  injection hpl1 with hpt hth7; injection hpt with hpl1 hty1; subst hpl1 hty1 hth7; dsimp only
  iapply (arc_iwp_wand_emp (iwp_evalValue_constant_int (arcParH env 0) NoErrPost
    (LeakPost := arcTermPost .MemoryLeak) (arcTh (arcMainFrame locs (arcBb 1) 1)) env 42 arcI32Ty))
  iintro %res %hv42
  rcases res with ⟨⟨v42, ty42⟩, th8⟩
  injection hv42 with hvt hth8; injection hvt with hv42 hty42; subst hv42 hty42 hth8; dsimp only
  isplitr; · ipureintro; exact ⟨rfl, arc_widePtrWf, arc_i32_wf env.prog⟩
  isplitl [Hf1u]; · iexact Hf1u
  isplitr; · iapply (arc_valValid_i32 env 42 (by decide)); itrivial
  iintro Hf1
  iexists [], (arcMainFrame locs (arcBb 1) 1)
  isplitr; · ipureintro; rfl
  dsimp only [List.nil_append]
  rw [show (1 : Int) + 1 = 2 from rfl]
  -- Allocate ghost state and both invariants (`arcInnerN` and `arcOuterN` with `Hlc : £ 1`)!
  ihave Halive' := arc_alive_from_ptr_inbounds id addr $$ [Hpib]
  · isplitr; · iexact Hinfo
    iexact Hpib
  imod (token_alloc (GF := ArcGF)) with ⟨%γ_claim, Htok⟩
  imod arcShare_alloc with ⟨%γ_share, Hsh_full⟩
  ihave ⟨Hsh_main, Hsh_worker⟩ := arcShare_split γ_share $$ Hsh_full
  imod (inv_alloc arcInnerN ⊤ (arcPayloadInv env id p γ_claim)) $$ [Hf1 Halive'] with #Hinner
  · imodintro; unfold arcPayloadInv; ileft
    isplitl [Hf1]; · iexact Hf1
    iexact Halive'
  ihave Hsl2 := arc_place_pts_i32_to_slice env id addr 2 arc_encode_i32_2 $$ [Hf0]
  · isplitr; · iexact Hinfo
    rw [show ((2 : UInt8).toNat : Int) = 2 from rfl]; iexact Hf0
  imod (inv_alloc arcOuterN ⊤ (arcOuterInv env id p γ_share γ_claim)) $$ [Hsl2 Htok Hlc Hinner] with #Houter
  · imodintro; unfold arcOuterInv; ileft
    isplitl [Hsl2]; · iexact Hsl2
    isplitl [Htok]; · iexact Htok
    isplitl [Hlc]; · iexact Hlc
    iexact Hinner
  iapply arc_step_fupd_intro
  -- `bb1` terminator: `Spawn(worker, p) -> tidPtr, bb2`
  iapply (arc_par_step_fold env 0)
  iapply (iwp_stepLang_terminator_singleton (arcParH env 0) arcTermPost (LeakPost := arcTermPost .MemoryLeak)
    (arcMainFrame locs (arcBb 1) 2) .Enabled [] env _ rfl rfl _ _ .rfl)
  iapply (iwp_evalTerminator_intrinsic arc_widePtrWf (arcParH env 0) arcTermPost
    (LeakPost := arcTermPost .MemoryLeak) _ env _ _ _ _ _ _ .rfl)
  iapply (arc_iwp_wand_emp (iwp_evalPlace_local (arcParH env 0) NoErrPost
    (LeakPost := arcTermPost .MemoryLeak) (arcTh (arcMainFrame locs (arcBb 1) 2))
    env arcMTid (arcMainFrame locs (arcBb 1) 2) arcU32Ty tidPtr rfl rfl rfl))
  iintro %res %hr_sp
  rcases res with ⟨⟨rpl_sp, rty_sp⟩, th9⟩
  injection hr_sp with hpt hth9; injection hpt with hrplsp hrtysp; subst hrplsp hrtysp hth9; dsimp only
  iapply (arc_mapStateM_cons (arcParH env 0) NoErrPost (LeakPost := arcTermPost .MemoryLeak) env)
  iapply (arc_iwp_wand_emp (arc_evalValue_constant_fnPointer (arcParH env 0) NoErrPost
    (LeakPost := arcTermPost .MemoryLeak) (arcTh (arcMainFrame locs (arcBb 1) 2))
    env arcWorkerName workerPtr arcFnPtrTy hget_w))
  iintro %res %ha0_sp
  rcases res with ⟨a0_sp, th10⟩
  injection ha0_sp with ha0sp hth10; subst ha0sp hth10; dsimp only
  iapply (arc_mapStateM_cons (arcParH env 0) NoErrPost (LeakPost := arcTermPost .MemoryLeak) env)
  iapply (arc_iwp_wand_of (iwp_evalValue_load_local_noSafePtrs (arcParH env 0) NoErrPost
    (LeakPost := arcTermPost .MemoryLeak) (arcTh (arcMainFrame locs (arcBb 1) 2))
    env (arcMainFrame locs (arcBb 1) 2) arcMPtr arcRawPtrTy pPtr (.own 1)
    (.Ptr (p.widen none)) rfl rfl rfl (arc_rawPtr_wf env.prog) arc_rawPtr_noSafe)) $$ Hp
  iintro %res ⟨%ha1_sp, Hp⟩
  rcases res with ⟨a1_sp, th11⟩
  injection ha1_sp with ha1sp hth11; subst ha1sp hth11; dsimp only
  iapply (arc_mapStateM_nil (arcParH env 0) NoErrPost (LeakPost := arcTermPost .MemoryLeak) env)
  dsimp only
  iapply (show _ ⊢ iwp_itree (lang_iHandler X86_64 (arcParH env 0) (arcTermPost .MemoryLeak)) NoErrPost
    ((arcTh (arcMainFrame locs (arcBb 1) 2)).evalIntrinsicLang env .Spawn
      [(.Ptr (workerPtr.widen none), arcFnPtrTy), (.Ptr (p.widen none), arcRawPtrTy)] arcU32Ty).run _ from
    iwp_evalIntrinsic_spawn arc_widePtrWf (arcParH env 0) NoErrPost
      (LeakPost := arcTermPost .MemoryLeak) (arcTh (arcMainFrame locs (arcBb 1) 2)) env
      (.Ptr (workerPtr.widen none)) arcFnPtrTy arcWorkerFn arcWArg arcRawPtrTy
      (.Ptr (p.widen none)) (.Raw .None)
      { signed := .Unsigned, size := Size.fromBytesConst 4 } arcSz8 arcAl8
      hfn_w rfl rfl (by decide) rfl rfl (by unfold checkAbiCompatibility arcRawPtrTy; rfl) rfl (arc_rawPtr_wf env.prog)
      (by decide) (by decide) _)
  isplitr
  · iapply (show (emp : IProp ArcGF) ⊢ val_valid X86_64 env (.Ptr (p.widen none)) (.Ptr (.Raw .None)) from
      arc_valValid_rawPtr env p hpos hinb8)
    itrivial
  iintro %init_frame ⟨%wRetId, %wRetPtr, %wArgId, %wArgPtr,
    ⟨%hwrp, %hwap, %_, %_, %_, %_, %hinit_eq⟩, #Hwri, Hwra, Hwru, #Hwai, Hwaa, Hwap⟩
  subst hinit_eq
  dsimp only
  let Ψ : ThreadId → IProp ArcGF := fun tid =>
    iprop(∃ th4,
      ⌜arcU32Ty.Wf X86_64 env.prog ∧ (arcTh (arcMainFrame locs (arcBb 1) 2)).jumpToBlock (arcBb 2) = .ret th4⌝ ∗
      val_valid X86_64 env (.Int tid) arcU32Ty ∗
      place_pts_uninit X86_64 env (arcPlace tidPtr) (.own 1) arcU32Ty ∗
      (place_pts X86_64 env (arcPlace tidPtr) (.own 1) (.Int tid) arcU32Ty ={⊤}[∅]▷=∗
        match th4.state with
        | .Enabled =>
          par_thread_steps env (basicMem_iHandler X86_64 (arcTermPost .MemoryLeak)) arcTermPost 0 th4
        | .Terminated => thread_terminated (Int.toNat 0)
        | .BlockedOnJoin target =>
          thread_terminated target.toNat -∗
            par_thread_steps env (basicMem_iHandler X86_64 (arcTermPost .MemoryLeak)) arcTermPost 0
              { th4 with state := .Enabled }
        | .BlockedOnLock lid =>
          par_lock_woken lid.toNat 0 -∗
            ∀ physLocks, par_lock_interp physLocks ={⊤}=∗
              par_lock_interp physLocks ∗
              par_thread_steps env (basicMem_iHandler X86_64 (arcTermPost .MemoryLeak)) arcTermPost 0
                { th4 with state := .Enabled }))
  have hsp : ⊢@{IProp ArcGF}
      thread_count 1 -∗
      (∀ γ_join, ⌜0 < 1⌝ -∗ finish_oblig arcJoinN γ_join (1 : Int) emp -∗
        par_thread_steps env (basicMem_iHandler X86_64 (arcTermPost .MemoryLeak)) arcTermPost (1 : Int)
          { stack := [arcWorkerFrame ((SpecMap.empty.insertOnly arcWRet wRetPtr).insertOnly arcWArg wArgPtr) (arcBb 0) 0],
            state := .Enabled, unwind_payloads := [] }) -∗
      (∀ γ_join, ⌜0 < 1⌝ -∗ thread_count (1 + 1) -∗ join_handle arcJoinN γ_join (1 : Int) emp -∗ Ψ (1 : Int)) -∗
      (arcParH env 0).handle (.spawn {
        func := arcWorkerFn
        locals := (SpecMap.empty.insertOnly arcWorkerFn.ret wRetPtr).insertOnly arcWArg wArgPtr
        stack_pop_action := .BottomOfStack
        next_block := arcWorkerFn.start
        next_stmt := 0
        extra := ()
      }) Ψ := by
    dsimp only [arcParH]
    exact parConc_handle_spawn env (basicMem_iHandler X86_64 (arcTermPost .MemoryLeak))
      arcTermPost arcJoinN (0 : Int) _ 1 (fun _ => iprop(emp)) Ψ
  ihave Hsp := hsp $$ Hcnt [Hsh_worker Hwra Hwru Hwaa Hwap] [Hsh_main Hp Holdu Htidu Hrp Hpa Hta Hoa Hout Herr]
  · iintro %γ_join _ Hfin
    iapply (arc_worker_verify env γ_join id wRetId wArgId addr wRetPtr wArgPtr γ_share γ_claim
      hal_p hinb4 hwrp hwap)
    isplitr; · iexact Hinfo
    isplitr; · iexact Houter
    isplitl [Hsh_worker]; · iexact Hsh_worker
    isplitl [Hfin]; · iexact Hfin
    isplitr; · iexact Hwri
    isplitl [Hwra]; · iexact Hwra
    isplitl [Hwru]; · iexact Hwru
    isplitr; · iexact Hwai
    isplitl [Hwaa]; · iexact Hwaa
    iapply (show place_pts X86_64 env { ptr := wArgPtr.widen none, aligned := true } (.own 1)
          (.Ptr (p.widen none)) (.Ptr (.Raw .None)) ⊢@{IProp ArcGF}
          place_pts X86_64 env (arcPlace wArgPtr) (.own 1)
          (.Ptr (({ addr := addr, provenance := some (id, ()) } : arcPtr).widen none)) arcRawPtrTy from .rfl) $$ Hwap
  · iintro %γ_join _ _ Hjh; dsimp only [Ψ]
    iexists { stack := [arcMainFrame locs (arcBb 2) 0], state := .Enabled, unwind_payloads := [] }
    isplitr; · ipureintro; exact ⟨arc_u32_wf env.prog, rfl⟩
    isplitr; · iapply (arc_valValid_u32 env 1 (by decide)); itrivial
    isplitl [Htidu]; · iexact Htidu
    iintro Htid
    dsimp only
    iapply arc_step_fupd_intro
    -- `bb2..bb5` via shared `arc_drop_blocks_verify`!
    iapply (arc_drop_blocks_verify env 0 arcMainFn locs arcMPtr arcMOld arcMRet
      pPtr oldPtr retPtr (arcBb 2) (arcBb 3) (arcBb 4) (arcBb 5) (arcBb 6) 0
      id addr γ_share γ_claim hal_p hinb4
      (by dsimp only [locs, arcMainLocs4]; rfl)
      (by dsimp only [locs, arcMainLocs4]; rfl)
      (by dsimp only [locs, arcMainLocs4]; rfl)
      rfl rfl rfl rfl (Or.inl rfl) rfl rfl rfl
      iprop(place_pts X86_64 env (arcPlace tidPtr) (.own 1) (.Int 1) arcU32Ty ∗
        alloc_info (T := X86_64) pId .Stack pPtr.addr arcSz8 arcAl8 ∗
        alloc_alive (T := X86_64) pId .Stack arcSz8 (.own 1) ∗
        alloc_info (T := X86_64) tidId .Stack tidPtr.addr arcSz4 arcAl4 ∗
        alloc_alive (T := X86_64) tidId .Stack arcSz4 (.own 1) ∗
        alloc_info (T := X86_64) oldId .Stack oldPtr.addr arcSz4 arcAl4 ∗
        alloc_alive (T := X86_64) oldId .Stack arcSz4 (.own 1) ∗
        join_handle arcJoinN γ_join 1 emp ∗
        output_is .Stdout "" ∗
        output_is .Stderr "")
      ?_)
    · iintro ⟨Hrp, Hp, Holdu, Htid, #Hpi2, Hpa, #Hti2, Hta, #Hoi2, Hoa, Hjh, Hout, Herr⟩
      iapply (arc_main_bb6_to_exit env γ_join retPtr pPtr tidPtr oldPtr p pId tidId oldId
        hp_prov htid_prov hold_prov hstdout)
      isplitl [Hrp]; · iexact Hrp
      isplitl [Hp]; · iexact Hp
      isplitl [Htid]; · iexact Htid
      isplitl [Holdu]; · iexact Holdu
      isplitr; · iexact Hpi2
      isplitl [Hpa]; · iexact Hpa
      isplitr; · iexact Hti2
      isplitl [Hta]; · iexact Hta
      isplitr; · iexact Hoi2
      isplitl [Hoa]; · iexact Hoa
      isplitl [Hjh]; · iexact Hjh
      isplitl [Hout]; · iexact Hout
      iexact Herr
    · isplitr; · iexact Hinfo
      isplitr; · iexact Houter
      isplitl [Hsh_main]; · iexact Hsh_main
      isplitl [Hrp]; · iexact Hrp
      isplitl [Hp]; · iexact Hp
      isplitl [Holdu]; · iexact Holdu
      isplitl [Htid]; · iexact Htid
      isplitr; · iexact Hpi
      isplitl [Hpa]; · iexact Hpa
      isplitr; · iexact Hti
      isplitl [Hta]; · iexact Hta
      isplitr; · iexact Hoi
      isplitl [Hoa]; · iexact Hoa
      isplitl [Hjh]; · iexact Hjh
      isplitl [Hout]; · iexact Hout
      iexact Herr
  iclear Hinfo Houter Hinner Hwri Hwai Hpi Hti Hoi
  istop
  exact entails_refl

end ArcDropProof

/-! ## Section 4: Closed End-to-End Adequacy (`arcDropProg_safe_io` & `arcDropProg_exec_safe`) -/

section ClosedArcAdequacy

/-- Closed Iris-Lean multi-threaded I/O adequacy for `arcDropProg` under `hlc := .hasLC`,
custom extra CMRA `extendMiniRustParGF arcExtraGF`, and initial later credit `£ 1`. -/
theorem arcDropProg_safe_io :
    SafeStepsIO (fun s => (Machine.step s).run) arcTermOk "" ""
      (Machine.new (BasicMem X86_64) arcDropProg () .Stdout .Stderr).run :=
  minirust_iris_par_verify_io_step_lc (hlc := .hasLC) (GF := ArcGF)
    arcDropProg arcDropProg_initOk 1
    (fun [InvGS_gen .hasLC ArcGF] [OutputGS ArcGF]
         [ThreadStatusGS ArcGF] [ParLockGS ArcGF] => arcTermPost)
    arcTermOk
    (fun info out err => arcTermPost_sound info out err)
    (by intro _ _ _ _; unfold arcTermPost; ipureintro; trivial)
    (fun m₀ start_fn ret_ty t₀ retPtr retId => by
      iintro Hlc %hpost Hres Hcnt _ Hout Herr
      have hsf : start_fn = arcMainFn := by
        have h0 := hpost.start_fn_eq
        have h1 : arcDropProg.functions.get arcDropProg.start = some arcMainFn := rfl
        rw [h1] at h0; exact Option.some.inj h0.symm
      have hrty : ret_ty = unitTy := by
        have h0 := hpost.ret_ty_eq; rw [hsf] at h0
        have h1 : arcMainFn.locals.get arcMainFn.ret = some unitTy := rfl
        rw [h1] at h0; exact Option.some.inj h0.symm
      have ht0 : t₀ = ({ stack := [arcMainFrame (arcMainLocs1 retPtr) (arcBb 0) 0],
                         state := .Enabled, unwind_payloads := [] } : Thread (BasicMem X86_64)) := by
        cases t₀
        have hst := hpost.t0_state_eq; have hsk := hpost.t0_stack_eq; have huw := hpost.t0_unwind_eq
        dsimp at hst hsk huw; rw [hst, hsk, huw, hsf]; rfl
      rw [ht0]
      have hunfold : prog_init_resources (GF := ArcGF) X86_64 m₀.toGlobalEnv ret_ty retPtr retId ⊢
          place_pts_uninit X86_64 m₀.toGlobalEnv (arcPlace retPtr) (.own 1) ret_ty ∗
          listSep (fn_init_res X86_64 m₀.toGlobalEnv) m₀.toGlobalEnv.prog.functions.entries := by
        unfold prog_init_resources
        iintro ⟨_, _, HretU, _, Hfns, _⟩
        isplitl [HretU]; · iexact HretU
        iexact Hfns
      ihave ⟨HretU, Hfns⟩ := hunfold $$ Hres
      have hunit : place_pts_uninit X86_64 m₀.toGlobalEnv (arcPlace retPtr) (.own 1) ret_ty ⊢@{IProp ArcGF}
          place_pts X86_64 m₀.toGlobalEnv (arcPlace retPtr) (.own 1) unitValue unitTy := by
        rw [hrty]; exact arc_unit_uninit_to_pts m₀.toGlobalEnv (arcPlace retPtr)
      ihave Hrp := hunit $$ HretU
      ihave ⟨%workerPtr, %hget_w, %_, %hfn_w⟩ :=
        arc_fnFromPtr_worker m₀ start_fn ret_ty t₀ retPtr retId hpost $$ Hfns
      iapply (arc_main_bb0_to_exit m₀.toGlobalEnv retPtr workerPtr hfn_w hget_w hpost.stdout_eq)
      isplitl [Hlc]; · iexact Hlc
      isplitl [Hcnt]; · iexact Hcnt
      isplitl [Hrp]; · iexact Hrp
      isplitl [Hout]; · iexact Hout
      iexact Herr)

/-- End-to-end partial-correctness execution soundness for `arcDropProg`: for ALL `seed` and
ALL `maxSteps`, execution never hits spec panic or data-race UB, and on termination prints
exact stdout `"1\n"` and empty stderr. -/
theorem arcDropProg_exec_safe (seed maxSteps : Nat) :
    let r := runBasicProgramPure X86_64 arcDropProg seed maxSteps
    (∀ msg, r.outcome ≠ .SpecPanic msg) ∧
      (∀ info, r.outcome = .Terminated info → arcTermOk info r.stdout r.stderr) ∧
      ((r.outcome = .Terminated .MachineStop ∨ r.outcome = .Terminated .MemoryLeak) →
        r.stdout = arcExpectedStdout ∧ r.stderr = "") := by
  have h := runBasicProgramPure_no_ub_or_panic_io_of_safeStepsIO X86_64 arcDropProg
    arcDropProg_noInt2Ptr arcDropProg_safe_io seed maxSteps
  refine ⟨h.1, h.2, fun hterm => ?_⟩
  rcases hterm with hms | hml
  · exact h.2 .MachineStop hms
  · exact h.2 .MemoryLeak hml

end ClosedArcAdequacy

end MiniRust.Iris

