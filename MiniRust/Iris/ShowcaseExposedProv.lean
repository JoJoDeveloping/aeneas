import MiniRust.Iris.ParAdequacy
import MiniRust.Iris.PlaceAlgebra
import MiniRust.Iris.ExprWP
import MiniRust.Iris.IntrinsicWP
import MiniRust.Iris.CfgWP

/-!
# End-to-End Showcase 5: Exposed Provenance Round-Trip (`PointerExposeProvenance` + `PointerWithExposedProvenance`)

End-to-end Milestone 7B showcase verifying `exposedProvProg` via `minirust_iris_par_verify_io_step_gen`:

1. `main` brings a stack local `x : i32` live (`StorageLive`), stores `42 : i32` into `x` (`Assign`).
2. Takes a raw thin pointer `p : *mut i32` to `x` (`ValueExpr.AddrOf (.Local epX) (.Raw .None)`).
3. Exposes `p`'s provenance and converts it to `usize` via `IntrinsicOp.PointerExposeProvenance`
   (`iwp_evalIntrinsic_expose`), obtaining `addr : usize` together with the persistent exposed
   provenance witness `is_exposed (T := X86_64) (xId, ())`.
4. Calls `IntrinsicOp.PointerWithExposedProvenance` on `[addr]` with return type `.Ptr (.Raw .None)`,
   using `IntrinsicWP.iwp_evalIntrinsic_ptrWithExposedProvenance_exposed` to angelically recover a
   raw pointer `q` whose provenance is `some (xId, ())` and whose address equals `p.addr` (`q = xPtr`).
5. Dereferences `q` (`PlaceExpr.Deref (.Load (.Local epQ)) epI32Ty`), loads `v : i32` using `x`'s
   `place_pts`, verifies `v == 42` via `BinOp.Rel .Eq` + `Intrinsic.Assume` (`iwp_evalIntrinsic_assume_bool`),
   prints `"42\n"` via `Intrinsic.PrintStdout`, cleans up all non-return locals (`StorageDead`),
   and terminates cleanly via `Intrinsic.Exit`.
6. Proves `exposedProvProg_safe_io` end-to-end via `minirust_iris_par_verify_io_step_gen`.
-/

open _root_.Iris _root_.Iris.BI _root_.Iris.ProofMode _root_.Iris.Algebra
open _root_.Iris.Std Specr MiniRust

namespace MiniRust.Iris

/-! ## Section 1: Concrete Program `exposedProvProg` & Termination Specification -/

section ExposedProvProgram

def epMainName : FnName := ⟨⟨0⟩⟩

def epI32Int : IntType := ⟨.Signed, Size.fromBytesConst 4⟩
def epUsizeInt : IntType := IntType.usizeTy X86_64

def epI32Ty : Ty := .Int epI32Int
def epUsizeTy : Ty := .Int epUsizeInt
def epRawPtrTy : Ty := .Ptr (.Raw .None)

def epSz4 : Size := Size.fromBytesConst 4
def epSz8 : Size := Size.fromBytesConst 8
def epAl4 : Align := ⟨2⟩
def epAl8 : Align := ⟨3⟩

def epRet : LocalName := ⟨⟨0⟩⟩
def epX : LocalName := ⟨⟨1⟩⟩
def epP : LocalName := ⟨⟨2⟩⟩
def epAddr : LocalName := ⟨⟨3⟩⟩
def epQ : LocalName := ⟨⟨4⟩⟩
def epV : LocalName := ⟨⟨5⟩⟩
def epCond : LocalName := ⟨⟨6⟩⟩

def epBb (n : UInt32) : BbName := ⟨⟨n⟩⟩

def epBb0Block : BasicBlock := {
  statements := [
    .StorageLive epX,
    .Assign (.Local epX) (.Constant (.Int 42) epI32Ty),
    .StorageLive epP,
    .Assign (.Local epP) (.AddrOf (.Local epX) (.Raw .None)),
    .StorageLive epAddr
  ]
  terminator := .Intrinsic .PointerExposeProvenance [.Load (.Local epP)] (.Local epAddr) (some (epBb 1))
  kind := .Regular
}

def epBb1Block : BasicBlock := {
  statements := [
    .StorageLive epQ
  ]
  terminator := .Intrinsic .PointerWithExposedProvenance [.Load (.Local epAddr)] (.Local epQ) (some (epBb 2))
  kind := .Regular
}

def epBb2Block : BasicBlock := {
  statements := [
    .StorageLive epV,
    .Assign (.Local epV) (.Load (.Deref (.Load (.Local epQ)) epI32Ty)),
    .StorageLive epCond,
    .Assign (.Local epCond) (.BinOp (.Rel .Eq) (.Load (.Local epV)) (.Constant (.Int 42) epI32Ty))
  ]
  terminator := .Intrinsic .Assume [.Load (.Local epCond)] (.Local epRet) (some (epBb 3))
  kind := .Regular
}

def epBb3Block : BasicBlock := {
  statements := []
  terminator := .Intrinsic .PrintStdout [.Load (.Local epV)] (.Local epRet) (some (epBb 4))
  kind := .Regular
}

def epBb4Block : BasicBlock := {
  statements := [
    .StorageDead epCond,
    .StorageDead epV,
    .StorageDead epQ,
    .StorageDead epAddr,
    .StorageDead epP,
    .StorageDead epX
  ]
  terminator := .Intrinsic .Exit [] (.Local epRet) none
  kind := .Regular
}

def epMainFn : Function := {
  locals := { entries := [
    (epRet, unitTy),
    (epX, epI32Ty),
    (epP, epRawPtrTy),
    (epAddr, epUsizeTy),
    (epQ, epRawPtrTy),
    (epV, epI32Ty),
    (epCond, .Bool)
  ] }
  args := []
  ret := epRet
  calling_convention := .C
  blocks := { entries := [
    (epBb 0, epBb0Block),
    (epBb 1, epBb1Block),
    (epBb 2, epBb2Block),
    (epBb 3, epBb3Block),
    (epBb 4, epBb4Block)
  ] }
  start := epBb 0
  implicit_writes := false
}

def exposedProvProg : Program := {
  functions := { entries := [(epMainName, epMainFn)] }
  start := epMainName
  globals := { entries := [] }
  traits := { entries := [] }
  vtables := { entries := [] }
}

def exposedProvExpectedStdout : String := "42\n"

def exposedProvTermOk (info : TerminationInfo) (out err : String) : Prop :=
  match info with
  | .MachineStop | .MemoryLeak => out = exposedProvExpectedStdout ∧ err = ""
  | .Deadlock => True
  | _ => False

def exposedProvTermPost {GF : BundledGFunctors} [OutputGS GF] (info : TerminationInfo) : IProp GF :=
  match info with
  | .MachineStop | .MemoryLeak =>
    iprop(output_is .Stdout exposedProvExpectedStdout ∗ output_is .Stderr "")
  | .Deadlock => iprop(True)
  | _ => iprop(False)

theorem exposedProvTermPost_sound {hlc : HasLC} {GF : BundledGFunctors}
    [InvGS_gen hlc GF] [OutputGS GF]
    (info : TerminationInfo) (out err : String) :
    iprop(output_interp out err ∗ exposedProvTermPost info) ⊢@{IProp GF} |={⊤}=>
      ⌜exposedProvTermOk info out err⌝ := by
  cases info with
  | MachineStop | MemoryLeak =>
    unfold exposedProvTermPost exposedProvTermOk
    iintro ⟨Hauth, Hout, Herr⟩
    ihave %hout := output_agree .Stdout out err exposedProvExpectedStdout $$ Hauth Hout
    ihave %herr := output_agree .Stderr out err "" $$ Hauth Herr
    imodintro; ipureintro; exact ⟨hout.symm, herr.symm⟩
  | Deadlock =>
    unfold exposedProvTermPost exposedProvTermOk
    iintro _; imodintro; ipureintro; trivial
  | Ub _ | Abort | IllFormed _ =>
    unfold exposedProvTermPost
    iintro ⟨_, %Hf⟩; exfalso; exact Hf

theorem exposedProvProg_wf : exposedProvProg.Wf X86_64 := by
  unfold Program.Wf; cbv

theorem exposedProvProg_initOk : exposedProvProg.InitOk X86_64 = true := by
  cbv

#guard (exposedProvProg.checkWf X86_64 == .ok ()) && exposedProvProg.InitOk X86_64

end ExposedProvProgram

/-! ## Section 2: Helper Lemmas -/

section ExposedProvHelpers

private abbrev epPtr := ThinPointer (BasicProvenance Unit)
private abbrev epPlace (p : epPtr) : Place (BasicProvenance Unit) :=
  { ptr := p.widen none, aligned := true }

private abbrev epLocalRes {GF : BundledGFunctors} [BasicMemGS X86_64 GF]
    (env : GlobalEnv (BasicMem X86_64)) (id : AllocId) (ptr : epPtr)
    (sz : Size) (al : Align) (v : Value (BasicProvenance Unit)) (ty : Ty) : IProp GF :=
  iprop(alloc_info (T := X86_64) id .Stack ptr.addr sz al ∗
    alloc_alive (T := X86_64) id .Stack sz (.own 1) ∗
    place_pts X86_64 env (epPlace ptr) (.own 1) v ty)

private theorem ep_widePtrWf : Target.WidePtrWf X86_64 := by
  unfold Target.WidePtrWf IntType.align IntType.usizeTy; rfl

private theorem ep_step_fupd_intro {hlc : HasLC} {GF : BundledGFunctors} [InvGS_gen hlc GF]
    (P : IProp GF) : P ⊢ |={⊤,∅}=> ▷ |={∅,⊤}=> P := by
  iintro HP; iapply fupd_mask_intro; · simp
  iintro Hclose; imodintro; imod Hclose; imodintro; iexact HP

private theorem ep_par_step_fold
    [InvGS_gen .hasNoLC MiniRustParGF] [BasicMemGS X86_64 MiniRustParGF] [OutputGS MiniRustParGF]
    [ThreadStatusGS MiniRustParGF] [ParLockGS MiniRustParGF]
    (env : GlobalEnv (BasicMem X86_64)) (th : Thread (BasicMem X86_64)) :
    iwp_itree (lang_iHandler X86_64 (parConcHandler X86_64 env (exposedProvTermPost (GF := MiniRustParGF) .MemoryLeak)
        (exposedProvTermPost (GF := MiniRustParGF)) 0)
        (exposedProvTermPost (GF := MiniRustParGF) .MemoryLeak)) (exposedProvTermPost (GF := MiniRustParGF))
      (th.stepLang env).run
      (fun th' => iprop(|={⊤,∅}=> ▷ |={∅,⊤}=> (⌜th'.state = .Enabled⌝ ∗
        par_thread_steps env (basicMem_iHandler X86_64 (exposedProvTermPost (GF := MiniRustParGF) .MemoryLeak))
          (exposedProvTermPost (GF := MiniRustParGF)) 0 th'))) ⊢
      par_thread_steps env (basicMem_iHandler X86_64 (exposedProvTermPost (GF := MiniRustParGF) .MemoryLeak))
        (exposedProvTermPost (GF := MiniRustParGF)) 0 th :=
  par_thread_steps_fold_enabled env (exposedProvTermPost (GF := MiniRustParGF))
    (LeakPost := exposedProvTermPost (GF := MiniRustParGF) .MemoryLeak) 0 th

private theorem ep_iwp_wand_of {E : EffectSig} {α : Type} {hlc : HasLC} {GF : BundledGFunctors}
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

private theorem ep_iwp_wand_emp {E : EffectSig} {α : Type} {hlc : HasLC} {GF : BundledGFunctors}
    [InvGS_gen hlc GF] {H : iHandler E GF} {TermPost : TerminationInfo → IProp GF}
    {t : ITree E (Except TerminationInfo α)} {Φ Ψ : α → IProp GF}
    (ht : (emp : IProp GF) ⊢ iwp_itree H TermPost t Φ) :
    (∀ x, Φ x -∗ Ψ x) ⊢ iwp_itree H TermPost t Ψ := by
  iintro Hk
  iapply (ep_iwp_wand_of ht) $$ [] Hk
  itrivial

private theorem ep_mapStateM_nil {T : Type} [Target T]
    {hlc : HasLC} {GF : BundledGFunctors} [InvGS_gen hlc GF] [BasicMemGS T GF] [OutputGS GF]
    (H_conc : iHandler (ConcSig (BasicMem T)) GF) (TermPost : TerminationInfo → IProp GF)
    {LeakPost : IProp GF} (env : GlobalEnv (BasicMem T)) (th : Thread (BasicMem T))
    (Φ : SpecList (Value (BasicProvenance Unit) × Ty) × Thread (BasicMem T) → IProp GF) :
    Φ ([], th) ⊢
      iwp_itree (lang_iHandler T H_conc LeakPost) TermPost
        (SpecList.mapStateM [] th fun arg t => t.evalValueLang env arg).run Φ := by
  dsimp only [SpecList.mapStateM, ExceptT.run, ExceptT.mk, ITree.pure, Pure.pure, ExceptT.pure, iwp_itree]
  exact fupd_intro

private theorem ep_mapStateM_cons {T : Type} [Target T]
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

private theorem ep_unit_wf (prog : Program) : unitTy.Wf X86_64 prog := by
  unfold Ty.Wf unitTy Ty.checkWf; rfl
private theorem ep_i32_wf (prog : Program) : epI32Ty.Wf X86_64 prog := by
  unfold Ty.Wf epI32Ty epI32Int Ty.checkWf; rfl
private theorem ep_usize_wf (prog : Program) : epUsizeTy.Wf X86_64 prog := by
  unfold Ty.Wf epUsizeTy epUsizeInt IntType.usizeTy Ty.checkWf; rfl
private theorem ep_rawPtr_wf (prog : Program) : epRawPtrTy.Wf X86_64 prog := by
  unfold Ty.Wf epRawPtrTy Ty.checkWf; rfl
private theorem ep_bool_wf (prog : Program) : Ty.Bool.Wf X86_64 prog := by
  unfold Ty.Wf Ty.checkWf; rfl

private theorem ep_i32_noSafe : epI32Ty.hasNoSafePtrs = true := by
  unfold epI32Ty Ty.hasNoSafePtrs; rfl
private theorem ep_usize_noSafe : epUsizeTy.hasNoSafePtrs = true := by
  unfold epUsizeTy Ty.hasNoSafePtrs; rfl
private theorem ep_rawPtr_noSafe : epRawPtrTy.hasNoSafePtrs = true := by
  unfold epRawPtrTy Ty.hasNoSafePtrs; rfl
private theorem ep_bool_noSafe : Ty.Bool.hasNoSafePtrs = true := by
  unfold Ty.hasNoSafePtrs; rfl

private theorem ep_valValid_unit {GF : BundledGFunctors} [BasicMemGS X86_64 GF]
    (env : GlobalEnv (BasicMem X86_64)) :
    (emp : IProp GF) ⊢ val_valid X86_64 env unitValue unitTy := by
  iintro _; unfold val_valid unitValue unitTy tuple_fields_valid; ipureintro; exact ⟨rfl, trivial⟩

private theorem ep_valValid_i32 {GF : BundledGFunctors} [BasicMemGS X86_64 GF]
    (env : GlobalEnv (BasicMem X86_64)) (i : Int) (hi : epI32Int.canRepresent i = true) :
    (emp : IProp GF) ⊢ val_valid X86_64 env (.Int i) epI32Ty := by
  iintro _; unfold val_valid epI32Ty; ipureintro; exact hi

private theorem ep_valValid_usize {GF : BundledGFunctors} [BasicMemGS X86_64 GF]
    (env : GlobalEnv (BasicMem X86_64)) (i : Int)
    (hi : SpecInt.inBounds i .Unsigned (Target.ptrSize X86_64) = true) :
    (emp : IProp GF) ⊢ val_valid X86_64 env (.Int i) epUsizeTy := by
  iintro _; unfold val_valid epUsizeTy epUsizeInt IntType.usizeTy IntType.canRepresent
  ipureintro; exact hi

private theorem ep_valValid_rawPtr {GF : BundledGFunctors} [BasicMemGS X86_64 GF]
    (env : GlobalEnv (BasicMem X86_64)) (p : epPtr)
    (hi : SpecInt.inBounds p.addr .Unsigned (Target.ptrSize X86_64) = true) :
    (emp : IProp GF) ⊢ val_valid X86_64 env (.Ptr (p.widen none)) epRawPtrTy := by
  iintro _; unfold val_valid epRawPtrTy ptr_valid
  isplitr; · ipureintro; exact hi
  isplitr; · ipureintro; trivial
  dsimp only [PtrType.safePointee]; itrivial

private theorem ep_valValid_bool {GF : BundledGFunctors} [BasicMemGS X86_64 GF]
    (env : GlobalEnv (BasicMem X86_64)) (b : Bool) :
    (emp : IProp GF) ⊢ val_valid X86_64 env (.Bool b) .Bool := by
  iintro _; unfold val_valid; ipureintro; trivial

private theorem ep_place_pts_to_uninit {GF : BundledGFunctors} [BasicMemGS X86_64 GF]
    (env : GlobalEnv (BasicMem X86_64)) (p : Place (BasicProvenance Unit))
    (dq : DFrac) (v : Value (BasicProvenance Unit)) (ty : Ty) :
    place_pts X86_64 env p dq v ty ⊢@{IProp GF} place_pts_uninit X86_64 env p dq ty := by
  unfold place_pts place_pts_uninit
  iintro ⟨%bs, _, Hraw, _⟩; iexists bs; iexact Hraw

private theorem ep_unit_uninit_to_pts {GF : BundledGFunctors} [BasicMemGS X86_64 GF]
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
  · ipureintro; unfold Ty.encode unitTy unitValue
    simp [assertM, SpecList.len, Size.bytesNat, Ty.encodeTupleFields]; rfl
  isplitl [Hsl]
  · iexists id, kind, baddr, asz, aal, off, Size.ZERO, al
    isplitr; · ipureintro; exact ⟨h1, h2, h3, hl, h5, h6, hlen⟩
    isplitr; · iexact Hinfo
    iexact Hsl
  · iapply (ep_valValid_unit env); itrivial

private theorem ep_inbounds_of_add {addr k : Int} (hpos : addr > 0) (hk : 0 ≤ k)
    (hinb : SpecInt.inBounds (addr + k) .Unsigned (Target.ptrSize X86_64) = true) :
    SpecInt.inBounds addr .Unsigned (Target.ptrSize X86_64) = true := by
  have hps : Target.ptrSize X86_64 = ⟨8⟩ := rfl
  simp [hps, SpecInt.inBounds, SpecInt.bringInBounds, Size.isZero] at hinb ⊢
  change addr + k = Int.emod (addr + k) 18446744073709551616 at hinb
  change addr = Int.emod addr 18446744073709551616
  have hm : (0 : Int) < 18446744073709551616 := by decide
  have hlt : Int.emod (addr + k) 18446744073709551616 < 18446744073709551616 :=
    Int.emod_lt_of_pos _ hm
  rw [← hinb] at hlt
  exact (Int.emod_eq_of_lt (by omega) (by omega)).symm

private theorem ep_slice_to_place_pts_uninit {GF : BundledGFunctors} [BasicMemGS X86_64 GF]
    (env : GlobalEnv (BasicMem X86_64)) (id : AllocId) (ptr : epPtr)
    (ty : Ty) (sz : Size) (al : Align)
    (hprov : ptr.provenance = some (id, ()))
    (hlay : ty.layout? X86_64 = some (.Sized sz al))
    (hal : al.isAligned ptr.addr = true) :
    alloc_info (T := X86_64) id .Stack ptr.addr sz al ∗
      alloc_slice_pts (T := X86_64) id ⟨0⟩ (.own 1) (List.replicate sz.bytesNat .Uninit) ⊢@{IProp GF}
      place_pts_uninit X86_64 env (epPlace ptr) (.own 1) ty := by
  iintro ⟨#Hinfo, Hsl⟩
  unfold place_pts_uninit place_pts_raw
  iexists (List.replicate sz.bytesNat .Uninit)
  iexists id, .Stack, ptr.addr, sz, al, ⟨0⟩, sz, al
  isplitr
  · ipureintro
    refine ⟨rfl, hprov, ?_, hlay, Ty.layout_eq_ret_of_layout? X86_64 ty (.Sized sz al) hlay, hal, ?_⟩
    · simp [Size.bytes, ThinPointer.widen]
    · simp
  isplitr; · iexact Hinfo
  iexact Hsl

private theorem ep_storageDead_of_localRes
    {hlc : HasLC} {GF : BundledGFunctors} [InvGS_gen hlc GF] [BasicMemGS X86_64 GF] [OutputGS GF]
    (H_conc : iHandler (ConcSig (BasicMem X86_64)) GF)
    (TermPost : TerminationInfo → IProp GF) {LeakPost : IProp GF}
    (env : GlobalEnv (BasicMem X86_64)) (fr : StackFrame (BasicMem X86_64))
    (loc : LocalName) (ty : Ty) (ptr : epPtr) (v : Value (BasicProvenance Unit))
    (locals' : SpecMap LocalName epPtr) (id : AllocId) (sz : Size) (al : Align)
    (hfty : fr.func.locals.indexAtM loc = .ret ty)
    (hlay : ty.layout? X86_64 = some (.Sized sz al))
    (hrem : fr.locals.remove loc = (some ptr, locals'))
    (hprov : ptr.provenance = some (id, ())) :
    epLocalRes env id ptr sz al v ty ⊢
      iwp_itree (lang_iHandler X86_64 H_conc LeakPost) TermPost
        (({ stack := [fr], state := .Enabled, unwind_payloads := [] } : Thread (BasicMem X86_64)).evalStatementLang env (.StorageDead loc)).run
        (fun th' => iprop(⌜th' = { stack := [{ fr with locals := locals' }], state := .Enabled, unwind_payloads := [] }⌝)) := by
  unfold epLocalRes
  iintro ⟨#Hinfo, Halive, Hpts⟩
  have htoUninit : place_pts X86_64 env (epPlace ptr) (.own 1) v ty ⊢@{IProp GF}
      ∃ bs, place_pts_raw X86_64 env (epPlace ptr) (.own 1) bs ty := by
    unfold place_pts; iintro ⟨%bs, _, Hraw, _⟩; iexists bs; iexact Hraw
  icases htoUninit $$ Hpts with ⟨%bs, Hraw⟩
  icases (place_pts_raw_iff_meta X86_64 env (epPlace ptr) (.own 1) bs ty).mp $$ Hraw with
    ⟨%id', %off', %sz', %al', ⟨%hl', %hlen'⟩, #Hm', Hsl⟩
  icases (show place_meta X86_64 (epPlace ptr) ty id' off' ⊢@{IProp GF}
      ∃ kind' ba' asz' aal',
        ⌜ptr.provenance = some (id', ()) ∧ off'.bytes = ptr.addr - ba'⌝ ∗
        alloc_info (T := X86_64) id' kind' ba' asz' aal' from by
      unfold place_meta
      iintro ⟨%k, %b, %s, %a, %szm, %alm, %hp, #Hi⟩
      iexists k, b, s, a
      isplitr
      · ipureintro
        exact ⟨by simpa [ThinPointer.widen] using hp.2.1, by simpa [ThinPointer.widen] using hp.2.2.1⟩
      · iexact Hi) $$ Hm' with ⟨%kind', %ba', %asz', %aal', ⟨%hp', %hoff'⟩, #Hinfo'⟩
  have hid : id' = id := by
    have : (some (id', ()) : Option (AllocId × Unit)) = some (id, ()) := hp'.symm.trans hprov
    exact (Prod.mk.inj (Option.some.inj this)).1
  subst id'
  have hsz' : sz' = sz := (LayoutStrategy.Sized.inj (Option.some.inj (hl'.symm.trans hlay))).1
  subst sz'
  icases (alloc_info_agree id .Stack kind' ptr.addr ba' sz asz' al aal') $$ Hinfo Hinfo' with
    ⟨%hk, %hb, %hasz, %haal⟩
  subst hk hb hasz haal
  have hoff0 : off' = ⟨0⟩ := by
    cases off' with | mk ob =>
    have : ob = 0 := by simpa [Size.bytes] using hoff'
    subst this; rfl
  subst hoff0
  have hlay_ret : ty.layout X86_64 = .ret (.Sized sz al) :=
    Ty.layout_eq_ret_of_layout? X86_64 ty (.Sized sz al) hlay
  ihave Hsd := iwp_evalStatement_storageDead H_conc TermPost (LeakPost := LeakPost)
    { stack := [fr], state := .Enabled, unwind_payloads := [] }
    env [] fr loc ty sz al ptr locals' id bs rfl hfty hlay_ret hrem hprov hlen' $$ [Hinfo Halive Hsl]
  · isplitr; · iexact Hinfo
    isplitl [Halive]; · iexact Halive
    iexact Hsl
  iapply iwp_itree_mono $$ Hsd
  intro th'; iintro %hth; ipureintro; simpa using hth

private theorem ep_evalIntrinsic_expose
    {hlc : HasLC} {GF : BundledGFunctors} [InvGS_gen hlc GF] [BasicMemGS X86_64 GF] [OutputGS GF]
    (H_conc : iHandler (ConcSig (BasicMem X86_64)) GF)
    (TermPost : TerminationInfo → IProp GF) {LeakPost : IProp GF}
    (self : Thread (BasicMem X86_64)) (env : GlobalEnv (BasicMem X86_64))
    (ptr : epPtr) (id : AllocId) (hprov : ptr.provenance = some (id, ())) :
    (emp : IProp GF) ⊢
      iwp_itree (lang_iHandler X86_64 H_conc LeakPost) TermPost
        (self.evalIntrinsicLang env .PointerExposeProvenance [(.Ptr (ptr.widen none), epRawPtrTy)] epUsizeTy).run
        (fun res => iprop(⌜res = (.Int ptr.addr, self)⌝ ∗ is_exposed (T := X86_64) (id, ()))) := by
  have husize : epUsizeTy = .Int { signed := .Unsigned, size := Target.ptrSize X86_64 } := rfl
  rw [husize]
  iintro _
  ihave H := iwp_evalIntrinsic_expose H_conc TermPost (LeakPost := LeakPost) self env ptr epRawPtrTy $$ []
  · itrivial
  rw [hprov]; iexact H

private theorem ep_evalIntrinsic_withExposed
    {hlc : HasLC} {GF : BundledGFunctors} [InvGS_gen hlc GF] [BasicMemGS X86_64 GF] [OutputGS GF]
    (H_conc : iHandler (ConcSig (BasicMem X86_64)) GF)
    (TermPost : TerminationInfo → IProp GF) {LeakPost : IProp GF}
    (self : Thread (BasicMem X86_64)) (env : GlobalEnv (BasicMem X86_64))
    (addr : Int) (p : BasicProvenance Unit) :
    is_exposed (T := X86_64) p ⊢
      iwp_itree (lang_iHandler X86_64 H_conc LeakPost) TermPost
        (self.evalIntrinsicLang env .PointerWithExposedProvenance [(.Int addr, epUsizeTy)] epRawPtrTy).run
        (fun res => iprop(⌜res = (.Ptr (({ addr := addr, provenance := some p } : epPtr).widen none), self)⌝ ∗
          is_exposed (T := X86_64) p)) := by
  have hraw : epRawPtrTy = .Ptr (.Raw .None) := rfl
  rw [hraw]
  exact iwp_evalIntrinsic_ptrWithExposedProvenance_exposed H_conc TermPost self env addr epUsizeTy (.Raw .None) p rfl

end ExposedProvHelpers

/-! ## Section 3: Iris Verification of `exposedProvProg` -/

section ExposedProvProof

private noncomputable abbrev epParH
    [InvGS_gen .hasNoLC MiniRustParGF] [BasicMemGS X86_64 MiniRustParGF] [OutputGS MiniRustParGF]
    [ThreadStatusGS MiniRustParGF] [ParLockGS MiniRustParGF]
    (env : GlobalEnv (BasicMem X86_64)) : iHandler (ConcSig (BasicMem X86_64)) MiniRustParGF :=
  parConcHandler X86_64 env (exposedProvTermPost (GF := MiniRustParGF) .MemoryLeak)
    (exposedProvTermPost (GF := MiniRustParGF)) 0

private abbrev epMainFrame (locs : SpecMap LocalName epPtr) (bb : BbName) (idx : Int) :
    StackFrame (BasicMem X86_64) :=
  { func := epMainFn, locals := locs, next_block := bb, next_stmt := idx,
    stack_pop_action := .BottomOfStack, extra := () }

private abbrev epMainTh (locs : SpecMap LocalName epPtr) (bb : BbName) (idx : Int) :
    Thread (BasicMem X86_64) :=
  { stack := [epMainFrame locs bb idx], state := .Enabled, unwind_payloads := [] }

private def epLocs1 (retPtr : epPtr) : SpecMap LocalName epPtr := SpecMap.empty.insertOnly epRet retPtr
private def epLocs2 (retPtr xPtr : epPtr) : SpecMap LocalName epPtr := (epLocs1 retPtr).insertOnly epX xPtr
private def epLocs3 (retPtr xPtr pPtr : epPtr) : SpecMap LocalName epPtr := (epLocs2 retPtr xPtr).insertOnly epP pPtr
private def epLocs4 (retPtr xPtr pPtr addrPtr : epPtr) : SpecMap LocalName epPtr := (epLocs3 retPtr xPtr pPtr).insertOnly epAddr addrPtr
private def epLocs5 (retPtr xPtr pPtr addrPtr qPtr : epPtr) : SpecMap LocalName epPtr := (epLocs4 retPtr xPtr pPtr addrPtr).insertOnly epQ qPtr
private def epLocs6 (retPtr xPtr pPtr addrPtr qPtr vPtr : epPtr) : SpecMap LocalName epPtr := (epLocs5 retPtr xPtr pPtr addrPtr qPtr).insertOnly epV vPtr
private def epLocs7 (retPtr xPtr pPtr addrPtr qPtr vPtr condPtr : epPtr) : SpecMap LocalName epPtr := (epLocs6 retPtr xPtr pPtr addrPtr qPtr vPtr).insertOnly epCond condPtr

/-- Generic `StorageLive` step helper for `epMainFn`. -/
private theorem ep_step_storageLive
    [InvGS_gen .hasNoLC MiniRustParGF] [BasicMemGS X86_64 MiniRustParGF] [OutputGS MiniRustParGF]
    [ThreadStatusGS MiniRustParGF] [ParLockGS MiniRustParGF]
    (env : GlobalEnv (BasicMem X86_64)) (bb : BbName) (blk : BasicBlock)
    (lcur : SpecMap LocalName epPtr) (idx : Int) (loc : LocalName)
    (ty : Ty) (sz : Size) (al : Align)
    (hblk : epMainFn.blocks.get bb = some blk)
    (hne : (idx == SpecList.len blk.statements) = false)
    (hstmt : blk.statements.indexAtM idx = .ret (.StorageLive loc))
    (hfty : epMainFn.locals.indexAtM loc = .ret ty)
    (hlay : ty.layout X86_64 = .ret (.Sized sz al))
    (hrem : lcur.remove loc = (none, lcur))
    (hsz : Target.validSize X86_64 sz = true) :
    (∀ (id : AllocId) (ptr : epPtr),
      ⌜ptr.addr > 0 ∧ al.isAligned ptr.addr = true ∧
        ptr.provenance = some (id, ()) ∧
        SpecInt.inBounds (ptr.addr + sz.bytes) .Unsigned (Target.ptrSize X86_64) = true⌝ -∗
      alloc_info (T := X86_64) (GF := MiniRustParGF) id .Stack ptr.addr sz al -∗
      alloc_alive (T := X86_64) id .Stack sz (.own 1) -∗
      alloc_slice_pts (T := X86_64) id ⟨0⟩ (.own 1) (List.replicate sz.bytesNat .Uninit) -∗
      par_thread_steps env (basicMem_iHandler X86_64 (exposedProvTermPost .MemoryLeak)) exposedProvTermPost 0
        (epMainTh (lcur.insertOnly loc ptr) bb (idx + 1))) ⊢@{IProp MiniRustParGF}
      par_thread_steps env (basicMem_iHandler X86_64 (exposedProvTermPost .MemoryLeak)) exposedProvTermPost 0
        (epMainTh lcur bb idx) := by
  iintro Hnext
  iapply (ep_par_step_fold env)
  iapply (iwp_stepLang_stmt_singleton (epParH env) exposedProvTermPost
    (LeakPost := exposedProvTermPost .MemoryLeak)
    (epMainFrame lcur bb idx) .Enabled [] env blk (.StorageLive loc) hblk hne hstmt _ _ .rfl)
  iapply (ep_iwp_wand_emp (iwp_evalStatement_storageLive (epParH env) NoErrPost
    (LeakPost := exposedProvTermPost .MemoryLeak) (epMainTh lcur bb idx)
    env [] (epMainFrame lcur bb idx) loc ty sz al lcur rfl hfty hlay hrem hsz))
  iintro %th1 ⟨%id, %addr, ⟨%hpos, %hal, %hinb, %hth1⟩, #Hi, Ha, Hsl⟩
  subst hth1
  let ptr : epPtr := { addr := addr, provenance := some (id, ()) }
  iexists [], { epMainFrame lcur bb idx with locals := lcur.insertOnly loc ptr }
  isplitr; · ipureintro; rfl
  dsimp only [List.nil_append]
  iapply ep_step_fupd_intro
  isplitr; · ipureintro; rfl
  iapply Hnext $$ %id %ptr [] Hi Ha Hsl
  ipureintro; exact ⟨hpos, hal, rfl, hinb⟩

/-- Generic `StorageDead` step helper for `epBb 4`. -/
private theorem ep_step_storageDead_bb4
    [InvGS_gen .hasNoLC MiniRustParGF] [BasicMemGS X86_64 MiniRustParGF] [OutputGS MiniRustParGF]
    [ThreadStatusGS MiniRustParGF] [ParLockGS MiniRustParGF]
    (env : GlobalEnv (BasicMem X86_64))
    (lcur lnext : SpecMap LocalName epPtr) (idx : Int) (loc : LocalName)
    (ty : Ty) (ptr : epPtr) (v : Value (BasicProvenance Unit))
    (id : AllocId) (sz : Size) (al : Align)
    (hne : (idx == SpecList.len epBb4Block.statements) = false)
    (hstmt : epBb4Block.statements.indexAtM idx = .ret (.StorageDead loc))
    (hfty : epMainFn.locals.indexAtM loc = .ret ty)
    (hlay : ty.layout? X86_64 = some (.Sized sz al))
    (hrem : lcur.remove loc = (some ptr, lnext))
    (hprov : ptr.provenance = some (id, ())) :
    (epLocalRes env id ptr sz al v ty ∗
      par_thread_steps env (basicMem_iHandler X86_64 (exposedProvTermPost .MemoryLeak)) exposedProvTermPost 0
        (epMainTh lnext (epBb 4) (idx + 1))) ⊢@{IProp MiniRustParGF}
      par_thread_steps env (basicMem_iHandler X86_64 (exposedProvTermPost .MemoryLeak)) exposedProvTermPost 0
        (epMainTh lcur (epBb 4) idx) := by
  iintro ⟨Hloc, Hnext⟩
  iapply (ep_par_step_fold env)
  iapply (iwp_stepLang_stmt_singleton (epParH env) exposedProvTermPost
    (LeakPost := exposedProvTermPost .MemoryLeak)
    (epMainFrame lcur (epBb 4) idx) .Enabled [] env _ (.StorageDead loc) rfl hne hstmt _ _ .rfl)
  iapply (ep_iwp_wand_of (ep_storageDead_of_localRes (epParH env) NoErrPost
    (LeakPost := exposedProvTermPost .MemoryLeak) env (epMainFrame lcur (epBb 4) idx)
    loc ty ptr v lnext id sz al hfty hlay hrem hprov)) $$ Hloc
  iintro %th_s %hth_s; subst hth_s
  iexists [], { epMainFrame lcur (epBb 4) idx with locals := lnext }
  isplitr; · ipureintro; rfl
  dsimp only [List.nil_append]
  iapply ep_step_fupd_intro
  isplitr; · ipureintro; rfl
  iexact Hnext

/-- Verification of `bb3 → bb4 → Exit`: prints `"42\n"` via `PrintStdout`, cleans up all
non-return locals via `StorageDead`, and exits cleanly with `MachineStop`. -/
private theorem ep_bb3_to_exit
    [InvGS_gen .hasNoLC MiniRustParGF] [BasicMemGS X86_64 MiniRustParGF] [OutputGS MiniRustParGF]
    [ThreadStatusGS MiniRustParGF] [ParLockGS MiniRustParGF]
    (env : GlobalEnv (BasicMem X86_64))
    (retPtr xPtr pPtr addrPtr qPtr vPtr condPtr : epPtr)
    (xId pId addrId qId vId condId : AllocId)
    (hx_prov : xPtr.provenance = some (xId, ()))
    (hp_prov : pPtr.provenance = some (pId, ()))
    (haddr_prov : addrPtr.provenance = some (addrId, ()))
    (hq_prov : qPtr.provenance = some (qId, ()))
    (hv_prov : vPtr.provenance = some (vId, ()))
    (hcond_prov : condPtr.provenance = some (condId, ()))
    (hstdout : env.stdout = .Stdout) :
    let locs := epLocs7 retPtr xPtr pPtr addrPtr qPtr vPtr condPtr
    epLocalRes env xId xPtr epSz4 epAl4 (.Int 42) epI32Ty ∗
      epLocalRes env pId pPtr epSz8 epAl8 (.Ptr (xPtr.widen none)) epRawPtrTy ∗
      epLocalRes env addrId addrPtr epSz8 epAl8 (.Int xPtr.addr) epUsizeTy ∗
      epLocalRes env qId qPtr epSz8 epAl8 (.Ptr (xPtr.widen none)) epRawPtrTy ∗
      epLocalRes env vId vPtr epSz4 epAl4 (.Int 42) epI32Ty ∗
      epLocalRes env condId condPtr (Size.fromBytesConst 1) Align.ONE (.Bool true) .Bool ∗
      place_pts X86_64 env (epPlace retPtr) (.own 1) unitValue unitTy ∗
      output_is .Stdout "" ∗
      output_is .Stderr "" ⊢@{IProp MiniRustParGF}
      par_thread_steps env (basicMem_iHandler X86_64 (exposedProvTermPost .MemoryLeak)) exposedProvTermPost 0
        (epMainTh locs (epBb 3) 0) := by
  intro locs
  iintro ⟨HxR, HpR, HaddrR, HqR, ⟨#HvI, HvA, HvP⟩, HcondR, Hrp, Hout, Herr⟩
  -- `bb3`, terminator: `PrintStdout [Load epV]` → `"42\n"`, jumps to `bb4`
  dsimp only [epMainTh]
  iapply (ep_par_step_fold env)
  iapply (iwp_stepLang_terminator_singleton (epParH env) exposedProvTermPost
    (LeakPost := exposedProvTermPost .MemoryLeak)
    (epMainFrame locs (epBb 3) 0) .Enabled [] env _ rfl rfl _ _ .rfl)
  dsimp only [epBb3Block]
  iapply (iwp_evalTerminator_intrinsic ep_widePtrWf (epParH env) exposedProvTermPost
    (LeakPost := exposedProvTermPost .MemoryLeak) _ env _ _ _ _ _ _ .rfl)
  iapply (ep_iwp_wand_emp (iwp_evalPlace_local (epParH env) NoErrPost
    (LeakPost := exposedProvTermPost .MemoryLeak) (epMainTh locs (epBb 3) 0)
    env epRet (epMainFrame locs (epBb 3) 0) unitTy retPtr rfl rfl rfl))
  iintro %res %hr
  rcases res with ⟨⟨rpl, rty⟩, th1⟩
  injection hr with hpt hth1; injection hpt with hrpl hrty; subst hrpl hrty hth1; dsimp only
  iapply (ep_mapStateM_cons (epParH env) NoErrPost (LeakPost := exposedProvTermPost .MemoryLeak) env)
  iapply (ep_iwp_wand_of (iwp_evalValue_load_local_noSafePtrs (epParH env) NoErrPost
    (LeakPost := exposedProvTermPost .MemoryLeak) (epMainTh locs (epBb 3) 0)
    env (epMainFrame locs (epBb 3) 0) epV epI32Ty vPtr (.own 1) (.Int 42)
    rfl rfl rfl (ep_i32_wf env.prog) ep_i32_noSafe)) $$ HvP
  iintro %res ⟨%ha0, HvP'⟩
  rcases res with ⟨a0, th2⟩
  injection ha0 with ha0 hth2; subst ha0 hth2; dsimp only
  iapply (ep_mapStateM_nil (epParH env) NoErrPost (LeakPost := exposedProvTermPost .MemoryLeak) env)
  dsimp only
  iapply (ep_iwp_wand_of (iwp_evalIntrinsic_printStdout (epParH env) NoErrPost
    (LeakPost := exposedProvTermPost .MemoryLeak) (epMainTh locs (epBb 3) 0)
    env [(.Int 42, epI32Ty)]
    (fun p hp => by simp at hp; subst hp; exact Or.inl ⟨42, rfl⟩) "")) $$ [Hout]
  · rw [hstdout]; iexact Hout
  iintro %res ⟨%hres, Hout'⟩
  rcases res with ⟨val, th3⟩
  injection hres with hval hth3; subst hval hth3; dsimp only
  rw [hstdout, show "" ++ evalPrintOutput [(.Int 42, epI32Ty)] = exposedProvExpectedStdout from rfl]
  iexists (epMainTh locs (epBb 4) 0)
  isplitr; · ipureintro; exact ⟨ep_unit_wf env.prog, rfl⟩
  isplitr; · iapply (ep_valValid_unit env); itrivial
  isplitl [Hrp]; · iapply (ep_place_pts_to_uninit env) $$ Hrp
  iintro _Hrp'
  dsimp only
  iapply ep_step_fupd_intro
  isplitr; · ipureintro; rfl
  -- `bb4`: `StorageDead` for `epCond`, `epV`, `epQ`, `epAddr`, `epP`, `epX`
  have hl6 : locs.remove epCond = (some condPtr, epLocs6 retPtr xPtr pPtr addrPtr qPtr vPtr) := rfl
  have hl5 : (epLocs6 retPtr xPtr pPtr addrPtr qPtr vPtr).remove epV =
      (some vPtr, epLocs5 retPtr xPtr pPtr addrPtr qPtr) := rfl
  have hl4 : (epLocs5 retPtr xPtr pPtr addrPtr qPtr).remove epQ =
      (some qPtr, epLocs4 retPtr xPtr pPtr addrPtr) := rfl
  have hl3 : (epLocs4 retPtr xPtr pPtr addrPtr).remove epAddr =
      (some addrPtr, epLocs3 retPtr xPtr pPtr) := rfl
  have hl2 : (epLocs3 retPtr xPtr pPtr).remove epP = (some pPtr, epLocs2 retPtr xPtr) := rfl
  have hl1 : (epLocs2 retPtr xPtr).remove epX = (some xPtr, epLocs1 retPtr) := rfl
  iapply (ep_step_storageDead_bb4 env locs _ 0 epCond .Bool condPtr (.Bool true)
    condId (Size.fromBytesConst 1) Align.ONE rfl rfl rfl rfl hl6 hcond_prov)
  isplitl [HcondR]; · iexact HcondR
  rw [show (0 : Int) + 1 = 1 from rfl]
  iapply (ep_step_storageDead_bb4 env _ _ 1 epV epI32Ty vPtr (.Int 42)
    vId epSz4 epAl4 rfl rfl rfl rfl hl5 hv_prov)
  isplitl [HvA HvP']
  · unfold epLocalRes
    isplitr; · iexact HvI
    isplitl [HvA]; · iexact HvA
    iexact HvP'
  rw [show (1 : Int) + 1 = 2 from rfl]
  iapply (ep_step_storageDead_bb4 env _ _ 2 epQ epRawPtrTy qPtr (.Ptr (xPtr.widen none))
    qId epSz8 epAl8 rfl rfl rfl rfl hl4 hq_prov)
  isplitl [HqR]; · iexact HqR
  rw [show (2 : Int) + 1 = 3 from rfl]
  iapply (ep_step_storageDead_bb4 env _ _ 3 epAddr epUsizeTy addrPtr (.Int xPtr.addr)
    addrId epSz8 epAl8 rfl rfl rfl rfl hl3 haddr_prov)
  isplitl [HaddrR]; · iexact HaddrR
  rw [show (3 : Int) + 1 = 4 from rfl]
  iapply (ep_step_storageDead_bb4 env _ _ 4 epP epRawPtrTy pPtr (.Ptr (xPtr.widen none))
    pId epSz8 epAl8 rfl rfl rfl rfl hl2 hp_prov)
  isplitl [HpR]; · iexact HpR
  rw [show (4 : Int) + 1 = 5 from rfl]
  iapply (ep_step_storageDead_bb4 env _ (epLocs1 retPtr) 5 epX epI32Ty xPtr (.Int 42)
    xId epSz4 epAl4 rfl rfl rfl rfl hl1 hx_prov)
  isplitl [HxR]; · iexact HxR
  rw [show (5 : Int) + 1 = 6 from rfl]
  -- `bb4`, terminator: `Exit`
  iapply (ep_par_step_fold env)
  iapply (iwp_stepLang_terminator_singleton (epParH env) exposedProvTermPost
    (LeakPost := exposedProvTermPost .MemoryLeak)
    (epMainFrame (epLocs1 retPtr) (epBb 4) 6) .Enabled [] env _ rfl rfl _ _ .rfl)
  dsimp only [epBb4Block]
  unfold Thread.evalTerminatorLang; dsimp only
  iapply (iwp_itree_noErr_bind (lang_iHandler X86_64 (epParH env) (exposedProvTermPost .MemoryLeak)) exposedProvTermPost)
  iapply (ep_iwp_wand_emp (iwp_evalPlace_local (epParH env) NoErrPost
    (LeakPost := exposedProvTermPost .MemoryLeak) (epMainTh (epLocs1 retPtr) (epBb 4) 6)
    env epRet (epMainFrame (epLocs1 retPtr) (epBb 4) 6) unitTy retPtr rfl rfl rfl))
  iintro %res %hr_ex
  rcases res with ⟨⟨rpl_ex, rty_ex⟩, th_ex⟩
  injection hr_ex with hpt_ex hth_ex; injection hpt_ex with hrpl_ex hrty_ex
  subst hrpl_ex hrty_ex hth_ex; dsimp only
  iapply (iwp_itree_noErr_bind (lang_iHandler X86_64 (epParH env) (exposedProvTermPost .MemoryLeak)) exposedProvTermPost)
  iapply (ep_mapStateM_nil (epParH env) NoErrPost (LeakPost := exposedProvTermPost .MemoryLeak) env)
  dsimp only
  iapply (iwp_itree_bind (lang_iHandler X86_64 (epParH env) (exposedProvTermPost .MemoryLeak)) exposedProvTermPost)
  iapply (iwp_evalIntrinsic_exit (epParH env) exposedProvTermPost
    (LeakPost := exposedProvTermPost .MemoryLeak) _ env [] unitTy)
  unfold exposedProvTermPost
  isplit
  · isplitl [Hout']; · iexact Hout'
    iexact Herr
  · isplitl [Hout']; · iexact Hout'
    iexact Herr

/-- Verification of `bb2 → bb3`: dereferences `q` (`PlaceExpr.Deref (.Load (.Local epQ)) epI32Ty`),
loads `v = 42` using `x`'s `place_pts`, checks `v == 42` via `BinOp.Rel .Eq` + `Intrinsic.Assume`,
and continues to `bb3`. -/
private theorem ep_bb2_to_exit
    [InvGS_gen .hasNoLC MiniRustParGF] [BasicMemGS X86_64 MiniRustParGF] [OutputGS MiniRustParGF]
    [ThreadStatusGS MiniRustParGF] [ParLockGS MiniRustParGF]
    (env : GlobalEnv (BasicMem X86_64))
    (retPtr xPtr pPtr addrPtr qPtr : epPtr)
    (xId pId addrId qId : AllocId)
    (hx_al : epAl4.isAligned xPtr.addr = true)
    (hx_prov : xPtr.provenance = some (xId, ()))
    (hp_prov : pPtr.provenance = some (pId, ()))
    (haddr_prov : addrPtr.provenance = some (addrId, ()))
    (hq_prov : qPtr.provenance = some (qId, ()))
    (hstdout : env.stdout = .Stdout) :
    let locs := epLocs5 retPtr xPtr pPtr addrPtr qPtr
    epLocalRes env xId xPtr epSz4 epAl4 (.Int 42) epI32Ty ∗
      epLocalRes env pId pPtr epSz8 epAl8 (.Ptr (xPtr.widen none)) epRawPtrTy ∗
      epLocalRes env addrId addrPtr epSz8 epAl8 (.Int xPtr.addr) epUsizeTy ∗
      epLocalRes env qId qPtr epSz8 epAl8 (.Ptr (xPtr.widen none)) epRawPtrTy ∗
      place_pts X86_64 env (epPlace retPtr) (.own 1) unitValue unitTy ∗
      output_is .Stdout "" ∗
      output_is .Stderr "" ⊢@{IProp MiniRustParGF}
      par_thread_steps env (basicMem_iHandler X86_64 (exposedProvTermPost .MemoryLeak)) exposedProvTermPost 0
        (epMainTh locs (epBb 2) 0) := by
  intro locs
  iintro ⟨⟨#HxI, HxA, HxP⟩, HpR, HaddrR, ⟨#HqI, HqA, HqP⟩, Hrp, Hout, Herr⟩
  -- `bb2`, stmt 0: `StorageLive epV`
  iapply (ep_step_storageLive env (epBb 2) epBb2Block locs 0 epV epI32Ty epSz4 epAl4
    rfl rfl rfl rfl rfl rfl (by decide))
  iintro %vId %vPtr ⟨%hv_pos, %hv_al, %hv_prov, _⟩ #HvI HvA HvSl
  ihave HvU := ep_slice_to_place_pts_uninit env vId vPtr epI32Ty epSz4 epAl4 hv_prov rfl hv_al $$ [HvSl]
  · isplitr; · iexact HvI
    iexact HvSl
  rw [show locs.insertOnly epV vPtr = epLocs6 retPtr xPtr pPtr addrPtr qPtr vPtr from rfl]
  rw [show (0 : Int) + 1 = 1 from rfl]
  -- `bb2`, stmt 1: `epV = Load (Deref (Load epQ) epI32Ty)`
  iapply (ep_par_step_fold env)
  iapply (iwp_stepLang_stmt_singleton (epParH env) exposedProvTermPost
    (LeakPost := exposedProvTermPost .MemoryLeak)
    (epMainFrame (epLocs6 retPtr xPtr pPtr addrPtr qPtr vPtr) (epBb 2) 1) .Enabled [] env _ _ rfl rfl rfl _ _ .rfl)
  iapply (iwp_evalStatement_assign (epParH env) NoErrPost (LeakPost := exposedProvTermPost .MemoryLeak)
    _ env _ _ _ _ .rfl)
  iapply (ep_iwp_wand_emp (iwp_evalPlace_local (epParH env) NoErrPost
    (LeakPost := exposedProvTermPost .MemoryLeak)
    (epMainTh (epLocs6 retPtr xPtr pPtr addrPtr qPtr vPtr) (epBb 2) 1)
    env epV (epMainFrame (epLocs6 retPtr xPtr pPtr addrPtr qPtr vPtr) (epBb 2) 1) epI32Ty vPtr rfl rfl rfl))
  iintro %res %hs1_d
  rcases res with ⟨⟨dpl1, dty1⟩, th1_d⟩
  injection hs1_d with hpt1 hth1_d; injection hpt1 with hdpl1 hdty1; subst hdpl1 hdty1 hth1_d; dsimp only
  iapply (iwp_evalValue_load_noSafePtrs (epParH env) NoErrPost
    (LeakPost := exposedProvTermPost .MemoryLeak) _ env _ _ _ .rfl)
  iapply (iwp_evalPlace_deref_raw (epParH env) NoErrPost
    (LeakPost := exposedProvTermPost .MemoryLeak) _ env _ _ _ _ .rfl)
  iapply (ep_iwp_wand_of (iwp_evalValue_load_local_noSafePtrs (epParH env) NoErrPost
    (LeakPost := exposedProvTermPost .MemoryLeak)
    (epMainTh (epLocs6 retPtr xPtr pPtr addrPtr qPtr vPtr) (epBb 2) 1)
    env (epMainFrame (epLocs6 retPtr xPtr pPtr addrPtr qPtr vPtr) (epBb 2) 1)
    epQ epRawPtrTy qPtr (.own 1) (.Ptr (xPtr.widen none))
    rfl rfl rfl (ep_rawPtr_wf env.prog) ep_rawPtr_noSafe)) $$ HqP
  iintro %res ⟨%hs1_q, HqP'⟩
  rcases res with ⟨⟨qv1, qty1⟩, th1_q⟩
  injection hs1_q with hqpt hth1_q; injection hqpt with hqv1 hqty1; subst hqv1 hqty1 hth1_q; dsimp only
  iexists (xPtr.widen none), (.Raw .None), (.Sized epSz4 epAl4), epAl4
  isplitr; · ipureintro; exact ⟨rfl, rfl, rfl, rfl, rfl⟩
  have hal_eq : epAl4.isAligned (xPtr.widen none).thin_pointer.addr = true := by
    simpa [ThinPointer.widen] using hx_al
  have hplace_eq : ({ ptr := xPtr.widen none, aligned := epAl4.isAligned (xPtr.widen none).thin_pointer.addr } :
      Place (BasicProvenance Unit)) = epPlace xPtr := by
    simp [epPlace, hal_eq]
  rw [hplace_eq]
  iexists (.own 1), (.Int 42)
  isplitr; · ipureintro; exact ⟨ep_i32_wf env.prog, ep_i32_noSafe⟩
  isplitl [HxP]; · iexact HxP
  iintro HxP'
  isplitr; · ipureintro; exact ⟨rfl, ep_widePtrWf, ep_i32_wf env.prog⟩
  isplitl [HvU]; · iexact HvU
  isplitr; · iapply (ep_valValid_i32 env 42 (by decide)); itrivial
  iintro HvP
  iexists [], (epMainFrame (epLocs6 retPtr xPtr pPtr addrPtr qPtr vPtr) (epBb 2) 1)
  isplitr; · ipureintro; rfl
  dsimp only [List.nil_append]
  rw [show (1 : Int) + 1 = 2 from rfl]
  iapply ep_step_fupd_intro
  isplitr; · ipureintro; rfl
  -- `bb2`, stmt 2: `StorageLive epCond`
  iapply (ep_step_storageLive env (epBb 2) epBb2Block
    (epLocs6 retPtr xPtr pPtr addrPtr qPtr vPtr) 2 epCond .Bool
    (Size.fromBytesConst 1) Align.ONE rfl rfl rfl rfl rfl rfl (by decide))
  iintro %condId %condPtr ⟨%hcond_pos, %hcond_al, %hcond_prov, _⟩ #HcondI HcondA HcondSl
  ihave HcondU := ep_slice_to_place_pts_uninit env condId condPtr .Bool
    (Size.fromBytesConst 1) Align.ONE hcond_prov rfl hcond_al $$ [HcondSl]
  · isplitr; · iexact HcondI
    iexact HcondSl
  rw [show (epLocs6 retPtr xPtr pPtr addrPtr qPtr vPtr).insertOnly epCond condPtr =
    epLocs7 retPtr xPtr pPtr addrPtr qPtr vPtr condPtr from rfl]
  rw [show (2 : Int) + 1 = 3 from rfl]
  let locs7 := epLocs7 retPtr xPtr pPtr addrPtr qPtr vPtr condPtr
  -- `bb2`, stmt 3: `epCond = BinOp (Rel Eq) (Load epV) (Constant 42)`
  iapply (ep_par_step_fold env)
  iapply (iwp_stepLang_stmt_singleton (epParH env) exposedProvTermPost
    (LeakPost := exposedProvTermPost .MemoryLeak)
    (epMainFrame locs7 (epBb 2) 3) .Enabled [] env _ _ rfl rfl rfl _ _ .rfl)
  iapply (iwp_evalStatement_assign (epParH env) NoErrPost (LeakPost := exposedProvTermPost .MemoryLeak)
    _ env _ _ _ _ .rfl)
  iapply (ep_iwp_wand_emp (iwp_evalPlace_local (epParH env) NoErrPost
    (LeakPost := exposedProvTermPost .MemoryLeak) (epMainTh locs7 (epBb 2) 3)
    env epCond (epMainFrame locs7 (epBb 2) 3) .Bool condPtr rfl rfl rfl))
  iintro %res %hs3_d
  rcases res with ⟨⟨dpl3, dty3⟩, th3_d⟩
  injection hs3_d with hpt3 hth3_d; injection hpt3 with hdpl3 hdty3; subst hdpl3 hdty3 hth3_d; dsimp only
  iapply (iwp_evalValue_binOp_rel_int (epParH env) NoErrPost
    (LeakPost := exposedProvTermPost .MemoryLeak) _ env _ _ _ _ _ .rfl)
  iapply (ep_iwp_wand_of (iwp_evalValue_load_local_noSafePtrs (epParH env) NoErrPost
    (LeakPost := exposedProvTermPost .MemoryLeak) (epMainTh locs7 (epBb 2) 3)
    env (epMainFrame locs7 (epBb 2) 3) epV epI32Ty vPtr (.own 1) (.Int 42)
    rfl rfl rfl (ep_i32_wf env.prog) ep_i32_noSafe)) $$ HvP
  iintro %res ⟨%hs3_l, HvP'⟩
  rcases res with ⟨⟨lv3, lty3⟩, th3_l⟩
  injection hs3_l with hlv3 hth3_l; injection hlv3 with hlv3_v hlv3_t
  subst hlv3_v hlv3_t hth3_l; dsimp only
  iapply (ep_iwp_wand_emp (iwp_evalValue_constant_int (epParH env) NoErrPost
    (LeakPost := exposedProvTermPost .MemoryLeak) (epMainTh locs7 (epBb 2) 3) env 42 epI32Ty))
  iintro %res %hs3_r
  rcases res with ⟨⟨rv3, rty3⟩, th3_r⟩
  injection hs3_r with hrv3 hth3_r; injection hrv3 with hrv3_v hrv3_t
  subst hrv3_v hrv3_t hth3_r; dsimp only
  iexists epI32Int, 42, 42
  isplitr; · ipureintro; exact ⟨rfl, rfl, rfl⟩
  rw [show GlobalEnv.evalRelOp .Eq (compare (42 : Int) 42) = (.Bool true, .Bool) from rfl]
  isplitr; · ipureintro; exact ⟨rfl, ep_widePtrWf, ep_bool_wf env.prog⟩
  isplitl [HcondU]; · iexact HcondU
  isplitr; · iapply (ep_valValid_bool env true); itrivial
  iintro HcondP
  iexists [], (epMainFrame locs7 (epBb 2) 3)
  isplitr; · ipureintro; rfl
  dsimp only [List.nil_append]
  rw [show (3 : Int) + 1 = 4 from rfl]
  iapply ep_step_fupd_intro
  isplitr; · ipureintro; rfl
  -- `bb2`, terminator: `Assume [Load epCond]` → `bb3`
  iapply (ep_par_step_fold env)
  iapply (iwp_stepLang_terminator_singleton (epParH env) exposedProvTermPost
    (LeakPost := exposedProvTermPost .MemoryLeak)
    (epMainFrame locs7 (epBb 2) 4) .Enabled [] env _ rfl rfl _ _ .rfl)
  dsimp only [epBb2Block]
  iapply (iwp_evalTerminator_intrinsic ep_widePtrWf (epParH env) exposedProvTermPost
    (LeakPost := exposedProvTermPost .MemoryLeak) _ env _ _ _ _ _ _ .rfl)
  iapply (ep_iwp_wand_emp (iwp_evalPlace_local (epParH env) NoErrPost
    (LeakPost := exposedProvTermPost .MemoryLeak) (epMainTh locs7 (epBb 2) 4)
    env epRet (epMainFrame locs7 (epBb 2) 4) unitTy retPtr rfl rfl rfl))
  iintro %res %hr_a
  rcases res with ⟨⟨rpl_a, rty_a⟩, th_a0⟩
  injection hr_a with hpt_a hth_a0; injection hpt_a with hrpl_a hrty_a
  subst hrpl_a hrty_a hth_a0; dsimp only
  iapply (ep_mapStateM_cons (epParH env) NoErrPost (LeakPost := exposedProvTermPost .MemoryLeak) env)
  iapply (ep_iwp_wand_of (iwp_evalValue_load_local_noSafePtrs (epParH env) NoErrPost
    (LeakPost := exposedProvTermPost .MemoryLeak) (epMainTh locs7 (epBb 2) 4)
    env (epMainFrame locs7 (epBb 2) 4) epCond .Bool condPtr (.own 1) (.Bool true)
    rfl rfl rfl (ep_bool_wf env.prog) ep_bool_noSafe)) $$ HcondP
  iintro %res ⟨%ha_c, HcondP'⟩
  rcases res with ⟨ac, th_a1⟩
  injection ha_c with hac hth_a1; subst hac hth_a1; dsimp only
  iapply (ep_mapStateM_nil (epParH env) NoErrPost (LeakPost := exposedProvTermPost .MemoryLeak) env)
  dsimp only
  iapply (ep_iwp_wand_of (iwp_evalIntrinsic_assume_bool (epParH env) NoErrPost
    (LeakPost := exposedProvTermPost .MemoryLeak) (epMainTh locs7 (epBb 2) 4) env true .Bool))
  · ipureintro; rfl
  iintro %res %hres_a
  rcases res with ⟨av, th_a2⟩
  injection hres_a with hav hth_a2; subst hav hth_a2; dsimp only
  iexists (epMainTh locs7 (epBb 3) 0)
  isplitr; · ipureintro; exact ⟨ep_unit_wf env.prog, rfl⟩
  isplitr; · rw [show (Value.Tuple [] : Value (BasicProvenance Unit)) = unitValue from rfl]; iapply (ep_valValid_unit env); itrivial
  isplitl [Hrp]; · iapply (ep_place_pts_to_uninit env) $$ Hrp
  iintro Hrp'
  rw [show (Value.Tuple [] : Value (BasicProvenance Unit)) = unitValue from rfl] at *
  iapply ep_step_fupd_intro
  isplitr; · ipureintro; rfl
  iapply (ep_bb3_to_exit env retPtr xPtr pPtr addrPtr qPtr vPtr condPtr
    xId pId addrId qId vId condId hx_prov hp_prov haddr_prov hq_prov hv_prov hcond_prov hstdout)
  isplitl [HxA HxP']; · (isplitr; (· iexact HxI); isplitl [HxA]; (· iexact HxA); iexact HxP')
  isplitl [HpR]; · iexact HpR
  isplitl [HaddrR]; · iexact HaddrR
  isplitl [HqA HqP']; · (isplitr; (· iexact HqI); isplitl [HqA]; (· iexact HqA); iexact HqP')
  isplitl [HvA HvP']; · (isplitr; (· iexact HvI); isplitl [HvA]; (· iexact HvA); iexact HvP')
  isplitl [HcondA HcondP']; · (isplitr; (· iexact HcondI); isplitl [HcondA]; (· iexact HcondA); iexact HcondP')
  isplitl [Hrp']; · iexact Hrp'
  isplitl [Hout]; · iexact Hout
  iexact Herr

/-- Verification of `bb1 → bb2`: consumes `is_exposed (xId, ())` via
`iwp_evalIntrinsic_ptrWithExposedProvenance_exposed` to recover `q = xPtr` with provenance `some (xId, ())`. -/
private theorem ep_bb1_to_exit
    [InvGS_gen .hasNoLC MiniRustParGF] [BasicMemGS X86_64 MiniRustParGF] [OutputGS MiniRustParGF]
    [ThreadStatusGS MiniRustParGF] [ParLockGS MiniRustParGF]
    (env : GlobalEnv (BasicMem X86_64))
    (retPtr xPtr pPtr addrPtr : epPtr)
    (xId pId addrId : AllocId)
    (hx_al : epAl4.isAligned xPtr.addr = true)
    (hx_prov : xPtr.provenance = some (xId, ()))
    (hx_inb0 : SpecInt.inBounds xPtr.addr .Unsigned (Target.ptrSize X86_64) = true)
    (hp_prov : pPtr.provenance = some (pId, ()))
    (haddr_prov : addrPtr.provenance = some (addrId, ()))
    (hstdout : env.stdout = .Stdout) :
    let locs := epLocs4 retPtr xPtr pPtr addrPtr
    is_exposed (T := X86_64) (GF := MiniRustParGF) (xId, ()) ∗
      epLocalRes env xId xPtr epSz4 epAl4 (.Int 42) epI32Ty ∗
      epLocalRes env pId pPtr epSz8 epAl8 (.Ptr (xPtr.widen none)) epRawPtrTy ∗
      epLocalRes env addrId addrPtr epSz8 epAl8 (.Int xPtr.addr) epUsizeTy ∗
      place_pts X86_64 env (epPlace retPtr) (.own 1) unitValue unitTy ∗
      output_is .Stdout "" ∗
      output_is .Stderr "" ⊢@{IProp MiniRustParGF}
      par_thread_steps env (basicMem_iHandler X86_64 (exposedProvTermPost .MemoryLeak)) exposedProvTermPost 0
        (epMainTh locs (epBb 1) 0) := by
  intro locs
  iintro ⟨#Hexp, HxR, HpR, ⟨#HaddrI, HaddrA, HaddrP⟩, Hrp, Hout, Herr⟩
  -- `bb1`, stmt 0: `StorageLive epQ`
  iapply (ep_step_storageLive env (epBb 1) epBb1Block locs 0 epQ epRawPtrTy epSz8 epAl8
    rfl rfl rfl rfl rfl rfl (by decide))
  iintro %qId %qPtr ⟨%hq_pos, %hq_al, %hq_prov, _⟩ #HqI HqA HqSl
  ihave HqU := ep_slice_to_place_pts_uninit env qId qPtr epRawPtrTy epSz8 epAl8 hq_prov rfl hq_al $$ [HqSl]
  · isplitr; · iexact HqI
    iexact HqSl
  rw [show locs.insertOnly epQ qPtr = epLocs5 retPtr xPtr pPtr addrPtr qPtr from rfl]
  rw [show (0 : Int) + 1 = 1 from rfl]
  let locs5 := epLocs5 retPtr xPtr pPtr addrPtr qPtr
  -- `bb1`, terminator: `PointerWithExposedProvenance [Load epAddr] -> epQ`, jumps to `bb2`
  iapply (ep_par_step_fold env)
  iapply (iwp_stepLang_terminator_singleton (epParH env) exposedProvTermPost
    (LeakPost := exposedProvTermPost .MemoryLeak)
    (epMainFrame locs5 (epBb 1) 1) .Enabled [] env _ rfl rfl _ _ .rfl)
  dsimp only [epBb1Block]
  iapply (iwp_evalTerminator_intrinsic ep_widePtrWf (epParH env) exposedProvTermPost
    (LeakPost := exposedProvTermPost .MemoryLeak) _ env _ _ _ _ _ _ .rfl)
  iapply (ep_iwp_wand_emp (iwp_evalPlace_local (epParH env) NoErrPost
    (LeakPost := exposedProvTermPost .MemoryLeak) (epMainTh locs5 (epBb 1) 1)
    env epQ (epMainFrame locs5 (epBb 1) 1) epRawPtrTy qPtr rfl rfl rfl))
  iintro %res %hr_q
  rcases res with ⟨⟨rpl_q, rty_q⟩, th_q0⟩
  injection hr_q with hpt_q hth_q0; injection hpt_q with hrpl_q hrty_q
  subst hrpl_q hrty_q hth_q0; dsimp only
  iapply (ep_mapStateM_cons (epParH env) NoErrPost (LeakPost := exposedProvTermPost .MemoryLeak) env)
  iapply (ep_iwp_wand_of (iwp_evalValue_load_local_noSafePtrs (epParH env) NoErrPost
    (LeakPost := exposedProvTermPost .MemoryLeak) (epMainTh locs5 (epBb 1) 1)
    env (epMainFrame locs5 (epBb 1) 1) epAddr epUsizeTy addrPtr (.own 1) (.Int xPtr.addr)
    rfl rfl rfl (ep_usize_wf env.prog) ep_usize_noSafe)) $$ HaddrP
  iintro %res ⟨%ha_addr, HaddrP'⟩
  rcases res with ⟨a_addr, th_q1⟩
  injection ha_addr with ha_addr hth_q1; subst ha_addr hth_q1; dsimp only
  iapply (ep_mapStateM_nil (epParH env) NoErrPost (LeakPost := exposedProvTermPost .MemoryLeak) env)
  dsimp only
  iapply (ep_iwp_wand_of (ep_evalIntrinsic_withExposed (epParH env) NoErrPost
    (LeakPost := exposedProvTermPost .MemoryLeak) (epMainTh locs5 (epBb 1) 1) env
    xPtr.addr (xId, ()))) $$ [Hexp]
  · iexact Hexp
  iintro %res ⟨%hres_q, _Hexp'⟩
  rcases res with ⟨val_q, th_q2⟩
  injection hres_q with hval_q hth_q2; subst hval_q hth_q2; dsimp only
  have hthin_eq : ({ addr := xPtr.addr, provenance := some (xId, ()) } : epPtr) = xPtr := by
    cases xPtr with | mk xa xp => simp at hx_prov; subst hx_prov; rfl
  rw [hthin_eq]
  iexists (epMainTh locs5 (epBb 2) 0)
  isplitr; · ipureintro; exact ⟨ep_rawPtr_wf env.prog, rfl⟩
  isplitr; · iapply (ep_valValid_rawPtr env xPtr hx_inb0); itrivial
  isplitl [HqU]; · iexact HqU
  iintro HqP
  iapply ep_step_fupd_intro
  isplitr; · ipureintro; rfl
  iapply (ep_bb2_to_exit env retPtr xPtr pPtr addrPtr qPtr xId pId addrId qId
    hx_al hx_prov hp_prov haddr_prov hq_prov hstdout)
  isplitl [HxR]; · iexact HxR
  isplitl [HpR]; · iexact HpR
  isplitl [HaddrA HaddrP']; · (isplitr; (· iexact HaddrI); isplitl [HaddrA]; (· iexact HaddrA); iexact HaddrP')
  isplitl [HqA HqP]; · (isplitr; (· iexact HqI); isplitl [HqA]; (· iexact HqA); iexact HqP)
  isplitl [Hrp]; · iexact Hrp
  isplitl [Hout]; · iexact Hout
  iexact Herr

/-- Verification of `bb0 → bb1`: initializes `x = 42`, takes raw pointer `p = &raw x`,
exposes `p`'s provenance via `PointerExposeProvenance` (`iwp_evalIntrinsic_expose`), producing
`addr = xPtr.addr` and persistent `is_exposed (xId, ())`. -/
private theorem ep_bb0_to_exit
    [InvGS_gen .hasNoLC MiniRustParGF] [BasicMemGS X86_64 MiniRustParGF] [OutputGS MiniRustParGF]
    [ThreadStatusGS MiniRustParGF] [ParLockGS MiniRustParGF]
    (env : GlobalEnv (BasicMem X86_64)) (retPtr : epPtr)
    (hstdout : env.stdout = .Stdout) :
    place_pts X86_64 env (epPlace retPtr) (.own 1) unitValue unitTy ∗
      output_is .Stdout "" ∗
      output_is .Stderr "" ⊢@{IProp MiniRustParGF}
      par_thread_steps env (basicMem_iHandler X86_64 (exposedProvTermPost .MemoryLeak)) exposedProvTermPost 0
        (epMainTh (epLocs1 retPtr) (epBb 0) 0) := by
  iintro ⟨Hrp, Hout, Herr⟩
  -- `bb0`, stmt 0: `StorageLive epX`
  iapply (ep_step_storageLive env (epBb 0) epBb0Block (epLocs1 retPtr) 0 epX epI32Ty epSz4 epAl4
    rfl rfl rfl rfl rfl rfl (by decide))
  iintro %xId %xPtr ⟨%hx_pos, %hx_al, %hx_prov, %hx_inb4⟩ #HxI HxA HxSl
  have hx_inb0 : SpecInt.inBounds xPtr.addr .Unsigned (Target.ptrSize X86_64) = true :=
    ep_inbounds_of_add hx_pos (by decide) hx_inb4
  ihave HxU := ep_slice_to_place_pts_uninit env xId xPtr epI32Ty epSz4 epAl4 hx_prov rfl hx_al $$ [HxSl]
  · isplitr; · iexact HxI
    iexact HxSl
  rw [show (epLocs1 retPtr).insertOnly epX xPtr = epLocs2 retPtr xPtr from rfl]
  rw [show (0 : Int) + 1 = 1 from rfl]
  -- `bb0`, stmt 1: `epX = Constant 42 i32`
  iapply (ep_par_step_fold env)
  iapply (iwp_stepLang_stmt_singleton (epParH env) exposedProvTermPost
    (LeakPost := exposedProvTermPost .MemoryLeak)
    (epMainFrame (epLocs2 retPtr xPtr) (epBb 0) 1) .Enabled [] env _ _ rfl rfl rfl _ _ .rfl)
  iapply (iwp_evalStatement_assign (epParH env) NoErrPost (LeakPost := exposedProvTermPost .MemoryLeak)
    _ env _ _ _ _ .rfl)
  iapply (ep_iwp_wand_emp (iwp_evalPlace_local (epParH env) NoErrPost
    (LeakPost := exposedProvTermPost .MemoryLeak) (epMainTh (epLocs2 retPtr xPtr) (epBb 0) 1)
    env epX (epMainFrame (epLocs2 retPtr xPtr) (epBb 0) 1) epI32Ty xPtr rfl rfl rfl))
  iintro %res %hs1_d
  rcases res with ⟨⟨dpl1, dty1⟩, th1_d⟩
  injection hs1_d with hpt1 hth1_d; injection hpt1 with hdpl1 hdty1; subst hdpl1 hdty1 hth1_d; dsimp only
  iapply (ep_iwp_wand_emp (iwp_evalValue_constant_int (epParH env) NoErrPost
    (LeakPost := exposedProvTermPost .MemoryLeak) (epMainTh (epLocs2 retPtr xPtr) (epBb 0) 1)
    env 42 epI32Ty))
  iintro %res %hs1_v
  rcases res with ⟨⟨v1, vt1⟩, th1_v⟩
  injection hs1_v with hvt1 hth1_v; injection hvt1 with hv1 hvt1_t; subst hv1 hvt1_t hth1_v; dsimp only
  isplitr; · ipureintro; exact ⟨rfl, ep_widePtrWf, ep_i32_wf env.prog⟩
  isplitl [HxU]; · iexact HxU
  isplitr; · iapply (ep_valValid_i32 env 42 (by decide)); itrivial
  iintro HxP
  iexists [], (epMainFrame (epLocs2 retPtr xPtr) (epBb 0) 1)
  isplitr; · ipureintro; rfl
  dsimp only [List.nil_append]
  rw [show (1 : Int) + 1 = 2 from rfl]
  iapply ep_step_fupd_intro
  isplitr; · ipureintro; rfl
  -- `bb0`, stmt 2: `StorageLive epP`
  iapply (ep_step_storageLive env (epBb 0) epBb0Block (epLocs2 retPtr xPtr) 2 epP epRawPtrTy epSz8 epAl8
    rfl rfl rfl rfl rfl rfl (by decide))
  iintro %pId %pPtr ⟨%hp_pos, %hp_al, %hp_prov, _⟩ #HpI HpA HpSl
  ihave HpU := ep_slice_to_place_pts_uninit env pId pPtr epRawPtrTy epSz8 epAl8 hp_prov rfl hp_al $$ [HpSl]
  · isplitr; · iexact HpI
    iexact HpSl
  rw [show (epLocs2 retPtr xPtr).insertOnly epP pPtr = epLocs3 retPtr xPtr pPtr from rfl]
  rw [show (2 : Int) + 1 = 3 from rfl]
  -- `bb0`, stmt 3: `epP = AddrOf (Local epX) (.Raw .None)`
  iapply (ep_par_step_fold env)
  iapply (iwp_stepLang_stmt_singleton (epParH env) exposedProvTermPost
    (LeakPost := exposedProvTermPost .MemoryLeak)
    (epMainFrame (epLocs3 retPtr xPtr pPtr) (epBb 0) 3) .Enabled [] env _ _ rfl rfl rfl _ _ .rfl)
  iapply (iwp_evalStatement_assign (epParH env) NoErrPost (LeakPost := exposedProvTermPost .MemoryLeak)
    _ env _ _ _ _ .rfl)
  iapply (ep_iwp_wand_emp (iwp_evalPlace_local (epParH env) NoErrPost
    (LeakPost := exposedProvTermPost .MemoryLeak) (epMainTh (epLocs3 retPtr xPtr pPtr) (epBb 0) 3)
    env epP (epMainFrame (epLocs3 retPtr xPtr pPtr) (epBb 0) 3) epRawPtrTy pPtr rfl rfl rfl))
  iintro %res %hs3_d
  rcases res with ⟨⟨dpl3, dty3⟩, th3_d⟩
  injection hs3_d with hpt3 hth3_d; injection hpt3 with hdpl3 hdty3; subst hdpl3 hdty3 hth3_d; dsimp only
  iapply (ep_iwp_wand_emp (iwp_evalValue_addrOf (epParH env) NoErrPost
    (LeakPost := exposedProvTermPost .MemoryLeak) (epMainTh (epLocs3 retPtr xPtr pPtr) (epBb 0) 3)
    env (.Local epX) (.Raw .None)
    (fun res => iprop(⌜res = ((.Ptr (xPtr.widen none), .Ptr (.Raw .None)),
      epMainTh (epLocs3 retPtr xPtr pPtr) (epBb 0) 3)⌝))
    emp ?_))
  · iintro _
    iapply (ep_iwp_wand_emp (iwp_evalPlace_local (epParH env) NoErrPost
      (LeakPost := exposedProvTermPost .MemoryLeak) (epMainTh (epLocs3 retPtr xPtr pPtr) (epBb 0) 3)
      env epX (epMainFrame (epLocs3 retPtr xPtr pPtr) (epBb 0) 3) epI32Ty xPtr rfl rfl rfl))
    iintro %res %hs3_x
    rcases res with ⟨⟨xpl, xty⟩, th3_x⟩
    injection hs3_x with hxpt hth3_x; injection hxpt with hxpl hxty; subst hxpl hxty hth3_x; dsimp only
    iexists [], (epMainFrame (epLocs3 retPtr xPtr pPtr) (epBb 0) 3), emp
    isplitr
    · ipureintro; refine ⟨rfl, ?_⟩
      exact iwp_checkPtrDerefLang_nonSafe (epParH env) NoErrPost env (xPtr.widen none) (.Raw .None) rfl
    isplitr
    · unfold ptr_valid
      isplitr; · ipureintro; exact hx_inb0
      isplitr; · ipureintro; trivial
      dsimp only [PtrType.safePointee]; itrivial
    isplitr; · itrivial
    iintro _; ipureintro; rfl
  iintro %res %hs3_v
  rcases res with ⟨⟨v3, vt3⟩, th3_v⟩
  injection hs3_v with hvt3 hth3_v; injection hvt3 with hv3 hvt3_t; subst hv3 hvt3_t hth3_v; dsimp only
  isplitr; · ipureintro; exact ⟨rfl, ep_widePtrWf, ep_rawPtr_wf env.prog⟩
  isplitl [HpU]; · iexact HpU
  isplitr; · iapply (ep_valValid_rawPtr env xPtr hx_inb0); itrivial
  iintro HpP
  iexists [], (epMainFrame (epLocs3 retPtr xPtr pPtr) (epBb 0) 3)
  isplitr; · ipureintro; rfl
  dsimp only [List.nil_append]
  rw [show (3 : Int) + 1 = 4 from rfl]
  iapply ep_step_fupd_intro
  isplitr; · ipureintro; rfl
  -- `bb0`, stmt 4: `StorageLive epAddr`
  iapply (ep_step_storageLive env (epBb 0) epBb0Block (epLocs3 retPtr xPtr pPtr) 4 epAddr epUsizeTy epSz8 epAl8
    rfl rfl rfl rfl rfl rfl (by decide))
  iintro %addrId %addrPtr ⟨%haddr_pos, %haddr_al, %haddr_prov, _⟩ #HaddrI HaddrA HaddrSl
  ihave HaddrU := ep_slice_to_place_pts_uninit env addrId addrPtr epUsizeTy epSz8 epAl8 haddr_prov rfl haddr_al $$ [HaddrSl]
  · isplitr; · iexact HaddrI
    iexact HaddrSl
  rw [show (epLocs3 retPtr xPtr pPtr).insertOnly epAddr addrPtr = epLocs4 retPtr xPtr pPtr addrPtr from rfl]
  rw [show (4 : Int) + 1 = 5 from rfl]
  let locs4 := epLocs4 retPtr xPtr pPtr addrPtr
  -- `bb0`, terminator: `PointerExposeProvenance [Load epP] -> epAddr`, jumps to `bb1`
  iapply (ep_par_step_fold env)
  iapply (iwp_stepLang_terminator_singleton (epParH env) exposedProvTermPost
    (LeakPost := exposedProvTermPost .MemoryLeak)
    (epMainFrame locs4 (epBb 0) 5) .Enabled [] env _ rfl rfl _ _ .rfl)
  dsimp only [epBb0Block]
  iapply (iwp_evalTerminator_intrinsic ep_widePtrWf (epParH env) exposedProvTermPost
    (LeakPost := exposedProvTermPost .MemoryLeak) _ env _ _ _ _ _ _ .rfl)
  iapply (ep_iwp_wand_emp (iwp_evalPlace_local (epParH env) NoErrPost
    (LeakPost := exposedProvTermPost .MemoryLeak) (epMainTh locs4 (epBb 0) 5)
    env epAddr (epMainFrame locs4 (epBb 0) 5) epUsizeTy addrPtr rfl rfl rfl))
  iintro %res %hr_e
  rcases res with ⟨⟨rpl_e, rty_e⟩, th_e0⟩
  injection hr_e with hpt_e hth_e0; injection hpt_e with hrpl_e hrty_e
  subst hrpl_e hrty_e hth_e0; dsimp only
  iapply (ep_mapStateM_cons (epParH env) NoErrPost (LeakPost := exposedProvTermPost .MemoryLeak) env)
  iapply (ep_iwp_wand_of (iwp_evalValue_load_local_noSafePtrs (epParH env) NoErrPost
    (LeakPost := exposedProvTermPost .MemoryLeak) (epMainTh locs4 (epBb 0) 5)
    env (epMainFrame locs4 (epBb 0) 5) epP epRawPtrTy pPtr (.own 1) (.Ptr (xPtr.widen none))
    rfl rfl rfl (ep_rawPtr_wf env.prog) ep_rawPtr_noSafe)) $$ HpP
  iintro %res ⟨%ha_p, HpP'⟩
  rcases res with ⟨a_p, th_e1⟩
  injection ha_p with ha_p hth_e1; subst ha_p hth_e1; dsimp only
  iapply (ep_mapStateM_nil (epParH env) NoErrPost (LeakPost := exposedProvTermPost .MemoryLeak) env)
  dsimp only
  iapply (ep_iwp_wand_emp (ep_evalIntrinsic_expose (epParH env) NoErrPost
    (LeakPost := exposedProvTermPost .MemoryLeak) (epMainTh locs4 (epBb 0) 5) env xPtr xId hx_prov))
  iintro %res ⟨%hres_e, #Hexp⟩
  rcases res with ⟨val_e, th_e2⟩
  injection hres_e with hval_e hth_e2; subst hval_e hth_e2; dsimp only
  iexists (epMainTh locs4 (epBb 1) 0)
  isplitr; · ipureintro; exact ⟨ep_usize_wf env.prog, rfl⟩
  isplitr; · iapply (ep_valValid_usize env xPtr.addr hx_inb0); itrivial
  isplitl [HaddrU]; · iexact HaddrU
  iintro HaddrP
  iapply ep_step_fupd_intro
  isplitr; · ipureintro; rfl
  iapply (ep_bb1_to_exit env retPtr xPtr pPtr addrPtr xId pId addrId
    hx_al hx_prov hx_inb0 hp_prov haddr_prov hstdout)
  isplitr; · iexact Hexp
  isplitl [HxA HxP]; · (isplitr; (· iexact HxI); isplitl [HxA]; (· iexact HxA); iexact HxP)
  isplitl [HpA HpP']; · (isplitr; (· iexact HpI); isplitl [HpA]; (· iexact HpA); iexact HpP')
  isplitl [HaddrA HaddrP]; · (isplitr; (· iexact HaddrI); isplitl [HaddrA]; (· iexact HaddrA); iexact HaddrP)
  isplitl [Hrp]; · iexact Hrp
  isplitl [Hout]; · iexact Hout
  iexact Herr

end ExposedProvProof

/-! ## Section 4: Closed End-to-End Adequacy via `minirust_iris_par_verify_io_step_gen` -/

section ClosedExposedProvAdequacy

/-- Closed Iris-Lean end-to-end I/O safety theorem for `exposedProvProg` via
`minirust_iris_par_verify_io_step_gen`. -/
theorem exposedProvProg_safe_io :
    SafeStepsIO (fun s => (Machine.step s).run) exposedProvTermOk "" ""
      (Machine.new (BasicMem X86_64) exposedProvProg () .Stdout .Stderr).run :=
  minirust_iris_par_verify_io_step_gen (hlc := .hasNoLC) (GF := MiniRustParGF)
    exposedProvProg exposedProvProg_initOk
    (fun [InvGS_gen .hasNoLC MiniRustParGF] [OutputGS MiniRustParGF]
         [ThreadStatusGS MiniRustParGF] [ParLockGS MiniRustParGF] => exposedProvTermPost)
    exposedProvTermOk
    (fun info out err => exposedProvTermPost_sound info out err)
    (by intro _ _ _ _; unfold exposedProvTermPost; ipureintro; trivial)
    (fun m₀ start_fn ret_ty t₀ retPtr retId => by
      iintro %hpost Hres _ _ Hout Herr
      have hsf : start_fn = epMainFn := by
        have h0 := hpost.start_fn_eq
        have h1 : exposedProvProg.functions.get exposedProvProg.start = some epMainFn := rfl
        rw [h1] at h0; exact Option.some.inj h0.symm
      have hrty : ret_ty = unitTy := by
        have h0 := hpost.ret_ty_eq; rw [hsf] at h0
        have h1 : epMainFn.locals.get epMainFn.ret = some unitTy := rfl
        rw [h1] at h0; exact Option.some.inj h0.symm
      have ht0 : t₀ = epMainTh (epLocs1 retPtr) (epBb 0) 0 := by
        cases t₀
        have hst := hpost.t0_state_eq; have hsk := hpost.t0_stack_eq; have huw := hpost.t0_unwind_eq
        dsimp at hst hsk huw; rw [hst, hsk, huw, hsf]; rfl
      rw [ht0]
      have hunfold : prog_init_resources (GF := MiniRustParGF) X86_64 m₀.toGlobalEnv ret_ty retPtr retId ⊢
          place_pts_uninit X86_64 m₀.toGlobalEnv (epPlace retPtr) (.own 1) ret_ty := by
        unfold prog_init_resources
        iintro ⟨_, _, HretU, _⟩
        iexact HretU
      ihave HretU := hunfold $$ Hres
      have hunit : place_pts_uninit X86_64 m₀.toGlobalEnv (epPlace retPtr) (.own 1) ret_ty ⊢@{IProp MiniRustParGF}
          place_pts X86_64 m₀.toGlobalEnv (epPlace retPtr) (.own 1) unitValue unitTy := by
        rw [hrty]; exact ep_unit_uninit_to_pts m₀.toGlobalEnv (epPlace retPtr)
      ihave Hrp := hunit $$ HretU
      iapply (ep_bb0_to_exit m₀.toGlobalEnv retPtr hpost.stdout_eq)
      isplitl [Hrp]; · iexact Hrp
      isplitl [Hout]; · iexact Hout
      iexact Herr)

end ClosedExposedProvAdequacy

end MiniRust.Iris
