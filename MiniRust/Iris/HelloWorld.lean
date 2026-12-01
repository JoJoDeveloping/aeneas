import MiniRust.Iris.ProgramLogic
import MiniRust.Iris.MachineInit

/-! # Verified MiniRust "Hello, World!" Program via `Iris-Lean` WP & Adequacy

Defines `helloWorldProg`, a well-formed MiniRust program on `X86_64` that prints the ASCII byte
codes of `"Hello, World!"` (`72, 101, 108, 108, 111, 44, 32, 87, 111, 114, 108, 100, 33`) using
`IntrinsicOp.PrintStdout` (note: MiniRust's `PrintStdout` intrinsic only accepts `Int`/`Bool`
values) and exits via `IntrinsicOp.Exit`. Both `Machine.new` initialization, `StorageLive` stack
allocation, and per-step scheduler choices exercise runtime nondeterminism (`pick`).

Verified completely using the `Iris-Lean` `LangWP` rules and lifted to the mathematical ITree
semantics (`SafeSteps` on `Machine.step` and `Machine.SafeProgramModLeak`) via adequacy.
-/

open _root_.Iris _root_.Iris.BI _root_.Iris.ProofMode _root_.Iris.Algebra
open _root_.Auth _root_.Iris.ORA _root_.Iris.COFE _root_.Iris.Std
open Specr MiniRust

namespace MiniRust.Iris

section HelloWorldProgram

def hwFnName : FnName := ⟨⟨0⟩⟩
def hwRetLoc : LocalName := ⟨⟨0⟩⟩
def hwMsgLoc : LocalName := ⟨⟨1⟩⟩
def hwBb0 : BbName := ⟨⟨0⟩⟩
def hwBb1 : BbName := ⟨⟨1⟩⟩
def hwU8Ty : Ty := .Int { signed := .Unsigned, size := Size.fromBytesConst 1 }

private abbrev hwSz1 : Size := Size.fromBytesConst 1
private abbrev hwAl1 : Align := ⟨0⟩

def hwBb0Block : BasicBlock := {
  statements := [
    .StorageLive hwMsgLoc,
    .Assign (.Local hwMsgLoc) (.Constant (.Int 72) hwU8Ty)
  ]
  terminator := .Intrinsic .PrintStdout
    [ .Load (.Local hwMsgLoc)
    , .Constant (.Int 101) hwU8Ty
    , .Constant (.Int 108) hwU8Ty
    , .Constant (.Int 108) hwU8Ty
    , .Constant (.Int 111) hwU8Ty
    , .Constant (.Int 44) hwU8Ty
    , .Constant (.Int 32) hwU8Ty
    , .Constant (.Int 87) hwU8Ty
    , .Constant (.Int 111) hwU8Ty
    , .Constant (.Int 114) hwU8Ty
    , .Constant (.Int 108) hwU8Ty
    , .Constant (.Int 100) hwU8Ty
    , .Constant (.Int 33) hwU8Ty
    ]
    (.Local hwRetLoc) (some hwBb1)
  kind := .Regular
}

def hwBb1Block : BasicBlock := {
  statements := [.StorageDead hwMsgLoc]
  terminator := .Intrinsic .Exit [] (.Local hwRetLoc) (some hwBb1)
  kind := .Regular
}

def hwMainFn : Function := {
  locals := { entries := [
    (hwRetLoc, unitTy),
    (hwMsgLoc, hwU8Ty)
  ] }
  args := []
  ret := hwRetLoc
  calling_convention := .C
  blocks := { entries := [(hwBb0, hwBb0Block), (hwBb1, hwBb1Block)] }
  start := hwBb0
  implicit_writes := false
}

/-- MiniRust program printing the ASCII bytes of `"Hello, World!"` via `PrintStdout` and exiting. -/
def helloWorldProg : Program := {
  functions := { entries := [(hwFnName, hwMainFn)] }
  start := hwFnName
  globals := { entries := [] }
  traits := { entries := [] }
  vtables := { entries := [] }
}

def helloWorldExpectedStdout : String :=
  "72\n101\n108\n108\n111\n44\n32\n87\n111\n114\n108\n100\n33\n"

def helloWorldTermOk (info : TerminationInfo) (out err : String) : Prop :=
  Machine.TermOkModLeak info ∧ out = helloWorldExpectedStdout ∧ err = ""

def helloWorldTermPost {GF : BundledGFunctors} [OutputGS GF] (info : TerminationInfo) : IProp GF :=
  iprop(⌜Machine.TermOkModLeak info⌝ ∗ output_is .Stdout helloWorldExpectedStdout ∗ output_is .Stderr "")

theorem helloWorldTermPost_sound {hlc : HasLC} {GF : BundledGFunctors}
    [InvGS_gen hlc GF] [OutputGS GF]
    (info : TerminationInfo) (out err : String) :
    iprop(output_interp out err ∗ helloWorldTermPost info) ⊢@{IProp GF} |={⊤}=>
      ⌜helloWorldTermOk info out err⌝ := by
  unfold helloWorldTermPost helloWorldTermOk
  iintro ⟨Hauth, %hterm, Hout, Herr⟩
  ihave %hout := output_agree .Stdout out err helloWorldExpectedStdout $$ Hauth Hout
  ihave %herr := output_agree .Stderr out err "" $$ Hauth Herr
  imodintro
  ipureintro
  exact ⟨hterm, hout.symm, herr.symm⟩

/-- `helloWorldProg` satisfies `Program.Wf X86_64` via kernel `decide` (0 `native_decide`). -/
theorem helloWorldProg_wf : helloWorldProg.Wf X86_64 := by
  unfold Program.Wf; decide +kernel

/-- `helloWorldProg` satisfies `Program.InitOk X86_64` via kernel `decide` (0 `native_decide`). -/
theorem helloWorldProg_initOk : helloWorldProg.InitOk X86_64 = true := by
  decide +kernel

end HelloWorldProgram

section HelloWorldVerification

private abbrev HwPtr := ThinPointer (BasicProvenance Unit)

private def mkHwLocs1 (retPtr : HwPtr) : SpecMap LocalName HwPtr :=
  { entries := [(hwRetLoc, retPtr)] }

private def mkHwLocs2 (retPtr msgPtr : HwPtr) : SpecMap LocalName HwPtr :=
  { entries := [(hwRetLoc, retPtr), (hwMsgLoc, msgPtr)] }

private def mkHwFrame (bb : BbName) (stmt : Int) (locals : SpecMap LocalName HwPtr) :
    StackFrame (BasicMem X86_64) := {
  func := hwMainFn
  locals := locals
  stack_pop_action := .BottomOfStack
  next_block := bb
  next_stmt := stmt
  extra := ()
}

private def mkHwThread (bb : BbName) (stmt : Int) (locals : SpecMap LocalName HwPtr) :
    Thread (BasicMem X86_64) := {
  stack := [mkHwFrame bb stmt locals]
  state := .Enabled
  unwind_payloads := []
}

private abbrev hwPlace (ptr : HwPtr) : Place (BasicProvenance Unit) :=
  { ptr := ptr.widen none, aligned := true }

private def hwMsgDeadRes {GF : BundledGFunctors} [BasicMemGS X86_64 GF]
    (_env : GlobalEnv (BasicMem X86_64)) (msgId : AllocId) (msgPtr : HwPtr) : IProp GF :=
  iprop(⌜msgPtr.provenance = some (msgId, ()) ∧ hwAl1.isAligned msgPtr.addr = true⌝ ∗
    alloc_info (T := X86_64) msgId .Stack msgPtr.addr hwSz1 hwAl1 ∗
    alloc_alive (T := X86_64) msgId .Stack hwSz1 (.own 1))

private theorem hw_step_fupd_intro {hlc : HasLC} {GF : BundledGFunctors} [InvGS_gen hlc GF]
    (P : IProp GF) :
    P ⊢ |={⊤,∅}=> ▷ |={∅,⊤}=> P := by
  iintro HP; iapply fupd_mask_intro; · simp
  iintro Hclose; imodintro; imod Hclose; imodintro; iexact HP

private theorem hw_widePtrWf : Target.WidePtrWf X86_64 := by
  unfold Target.WidePtrWf IntType.align IntType.usizeTy; rfl

private theorem hw_u8Ty_wf_any (prog : Program) : hwU8Ty.Wf X86_64 prog := by
  unfold Ty.Wf hwU8Ty Ty.checkWf IntType.checkWf; rfl

private theorem hw_unitTy_wf_any (prog : Program) : unitTy.Wf X86_64 prog := by
  unfold Ty.Wf unitTy Ty.checkWf; rfl

private theorem hw_valValid_72 {GF : BundledGFunctors} [BasicMemGS X86_64 GF]
    (env : GlobalEnv (BasicMem X86_64)) :
    (emp : IProp GF) ⊢ val_valid X86_64 env (.Int 72) hwU8Ty := by
  iintro _; unfold val_valid hwU8Ty; ipureintro; decide

private theorem hw_valValid_unit {GF : BundledGFunctors} [BasicMemGS X86_64 GF]
    (env : GlobalEnv (BasicMem X86_64)) :
    (emp : IProp GF) ⊢ val_valid X86_64 env unitValue unitTy := by
  iintro _; unfold val_valid unitValue unitTy tuple_fields_valid; ipureintro; exact ⟨rfl, trivial⟩

private theorem hw_iwp_frame_emp {E : EffectSig} {α : Type} {hlc : HasLC} {GF : BundledGFunctors}
    [InvGS_gen hlc GF] {H : iHandler E GF} {TermPost : TerminationInfo → IProp GF}
    {t : ITree E (Except TerminationInfo α)} {Φ : α → IProp GF}
    (ht : (emp : IProp GF) ⊢ iwp_itree H TermPost t Φ) (R : IProp GF) :
    R ⊢ iwp_itree H TermPost t (fun x => iprop(Φ x ∗ R)) := by
  iintro HR; iapply (iwp_itree_frame_r H TermPost t Φ R) $$ HR; iapply ht; itrivial

private theorem hw_iwp_step_0
    {hlc : HasLC} {GF : BundledGFunctors} [InvGS_gen hlc GF] [BasicMemGS X86_64 GF] [OutputGS GF]
    (H_conc : iHandler (ConcSig (BasicMem X86_64)) GF)
    (env : GlobalEnv (BasicMem X86_64)) (retPtr : HwPtr) :
    place_pts_uninit X86_64 env (hwPlace retPtr) (.own 1) unitTy ∗
      output_is .Stdout "" ∗ output_is .Stderr "" ⊢
      iwp_itree (lang_iHandler X86_64 H_conc (helloWorldTermPost .MemoryLeak)) helloWorldTermPost
        ((mkHwThread hwBb0 0 (mkHwLocs1 retPtr)).stepLang env).run
        (fun t' => iprop(∃ msgPtr msgId, ⌜t' = mkHwThread hwBb0 1 (mkHwLocs2 retPtr msgPtr)⌝ ∗
          place_pts_uninit X86_64 env (hwPlace retPtr) (.own 1) unitTy ∗
          hwMsgDeadRes env msgId msgPtr ∗
          place_pts_uninit X86_64 env (hwPlace msgPtr) (.own 1) hwU8Ty ∗
          output_is .Stdout "" ∗ output_is .Stderr "")) := by
  iintro ⟨HretU, Hout, Herr⟩
  dsimp only [mkHwThread]
  iapply (iwp_stepLang_stmt_singleton H_conc helloWorldTermPost
    (mkHwFrame hwBb0 0 (mkHwLocs1 retPtr)) .Enabled [] env hwBb0Block (.StorageLive hwMsgLoc)
    rfl rfl rfl _
    (iprop(place_pts_uninit X86_64 env (hwPlace retPtr) (.own 1) unitTy ∗
      output_is .Stdout "" ∗ output_is .Stderr "")) ?_)
  · iintro ⟨HretU', Hout', Herr'⟩
    ihave HslF := hw_iwp_frame_emp (iwp_evalStatement_storageLive H_conc NoErrPost
      { stack := [mkHwFrame hwBb0 0 (mkHwLocs1 retPtr)], state := .Enabled, unwind_payloads := [] }
      env [] (mkHwFrame hwBb0 0 (mkHwLocs1 retPtr))
      hwMsgLoc hwU8Ty hwSz1 hwAl1 (mkHwLocs1 retPtr) rfl rfl rfl rfl (by decide))
      (iprop(place_pts_uninit X86_64 env (hwPlace retPtr) (.own 1) unitTy ∗
        output_is .Stdout "" ∗ output_is .Stderr "")) $$ [HretU' Hout' Herr']
    · isplitl [HretU']; · iexact HretU'
      isplitl [Hout']; · iexact Hout'
      iexact Herr'
    iapply iwp_itree_mono $$ HslF
    intro th1; iintro ⟨⟨%msgId, %msgAddr, ⟨%hgt, %hal, %hinb, %hth⟩, #HmsgInfo, HmsgFree, HmsgSlice⟩, HretU'', Hout'', Herr''⟩
    subst hth
    iexists []; iexists (mkHwFrame hwBb0 0 (mkHwLocs2 retPtr { addr := msgAddr, provenance := some (msgId, ()) }))
    isplitr; · ipureintro; rfl
    iexists { addr := msgAddr, provenance := some (msgId, ()) }; iexists msgId
    isplitr; · ipureintro; rfl
    isplitl [HretU'']; · iexact HretU''
    isplitl [HmsgFree]
    · unfold hwMsgDeadRes
      isplitr; · ipureintro; exact ⟨rfl, hal⟩
      isplitr; · iexact HmsgInfo
      iexact HmsgFree
    isplitr [Hout'' Herr'']
    · unfold place_pts_uninit place_pts_raw hwPlace
      iexists (List.replicate hwSz1.bytesNat .Uninit)
      iexists msgId; iexists .Stack; iexists msgAddr; iexists hwSz1; iexists hwAl1; iexists ⟨0⟩; iexists hwSz1; iexists hwAl1
      isplitr; · ipureintro; exact ⟨rfl, rfl, by simp [Size.bytes, ThinPointer.widen], rfl, rfl, hal, List.length_replicate⟩
      isplitr; · iexact HmsgInfo
      iexact HmsgSlice
    isplitl [Hout'']; · iexact Hout''
    iexact Herr''
  · isplitl [HretU]; · iexact HretU
    isplitl [Hout]; · iexact Hout
    iexact Herr

private theorem hw_iwp_step_1
    {hlc : HasLC} {GF : BundledGFunctors} [InvGS_gen hlc GF] [BasicMemGS X86_64 GF] [OutputGS GF]
    (H_conc : iHandler (ConcSig (BasicMem X86_64)) GF)
    (env : GlobalEnv (BasicMem X86_64)) (retPtr msgPtr : HwPtr) (msgId : AllocId) :
    place_pts_uninit X86_64 env (hwPlace retPtr) (.own 1) unitTy ∗
      hwMsgDeadRes env msgId msgPtr ∗
      place_pts_uninit X86_64 env (hwPlace msgPtr) (.own 1) hwU8Ty ∗
      output_is .Stdout "" ∗ output_is .Stderr "" ⊢
      iwp_itree (lang_iHandler X86_64 H_conc (helloWorldTermPost .MemoryLeak)) helloWorldTermPost
        ((mkHwThread hwBb0 1 (mkHwLocs2 retPtr msgPtr)).stepLang env).run
        (fun t' => iprop(⌜t' = mkHwThread hwBb0 2 (mkHwLocs2 retPtr msgPtr)⌝ ∗
          place_pts_uninit X86_64 env (hwPlace retPtr) (.own 1) unitTy ∗
          hwMsgDeadRes env msgId msgPtr ∗
          place_pts X86_64 env (hwPlace msgPtr) (.own 1) (.Int 72) hwU8Ty ∗
          output_is .Stdout "" ∗ output_is .Stderr "")) := by
  iintro ⟨HretU, Hdead, HmsgU, Hout, Herr⟩
  dsimp only [mkHwThread]
  iapply (iwp_stepLang_stmt_singleton H_conc helloWorldTermPost
    (mkHwFrame hwBb0 1 (mkHwLocs2 retPtr msgPtr)) .Enabled [] env hwBb0Block
    (.Assign (.Local hwMsgLoc) (.Constant (.Int 72) hwU8Ty)) rfl rfl rfl _
    (iprop(place_pts_uninit X86_64 env (hwPlace retPtr) (.own 1) unitTy ∗
      hwMsgDeadRes env msgId msgPtr ∗
      place_pts_uninit X86_64 env (hwPlace msgPtr) (.own 1) hwU8Ty ∗
      output_is .Stdout "" ∗ output_is .Stderr "")) ?_)
  · iapply (iwp_evalStatement_assign H_conc NoErrPost _ env (.Local hwMsgLoc) (.Constant (.Int 72) hwU8Ty) _
      (iprop(place_pts_uninit X86_64 env (hwPlace retPtr) (.own 1) unitTy ∗
        hwMsgDeadRes env msgId msgPtr ∗
        place_pts_uninit X86_64 env (hwPlace msgPtr) (.own 1) hwU8Ty ∗
        output_is .Stdout "" ∗ output_is .Stderr "")) ?_)
    iintro ⟨HretU', Hdead', HmsgU', Hout', Herr'⟩
    ihave HplF := hw_iwp_frame_emp (iwp_evalPlace_local H_conc NoErrPost
      { stack := [mkHwFrame hwBb0 1 (mkHwLocs2 retPtr msgPtr)], state := .Enabled, unwind_payloads := [] }
      env hwMsgLoc (mkHwFrame hwBb0 1 (mkHwLocs2 retPtr msgPtr)) hwU8Ty msgPtr rfl rfl rfl)
      (iprop(place_pts_uninit X86_64 env (hwPlace retPtr) (.own 1) unitTy ∗
        hwMsgDeadRes env msgId msgPtr ∗
        place_pts_uninit X86_64 env (hwPlace msgPtr) (.own 1) hwU8Ty ∗
        output_is .Stdout "" ∗ output_is .Stderr "")) $$ [HretU' Hdead' HmsgU' Hout' Herr']
    · isplitl [HretU']; · iexact HretU'
      isplitl [Hdead']; · iexact Hdead'
      isplitl [HmsgU']; · iexact HmsgU'
      isplitl [Hout']; · iexact Hout'
      iexact Herr'
    iapply iwp_itree_mono $$ HplF
    intro ((p, ty_dst), th1); iintro ⟨%hp, HretU'', Hdead'', HmsgU'', Hout'', Herr''⟩
    injection hp with hpt hth1; injection hpt with hp_eq hty_eq; subst hp_eq hty_eq hth1
    ihave HvalF := hw_iwp_frame_emp (iwp_evalValue_constant_int H_conc NoErrPost
      { stack := [mkHwFrame hwBb0 1 (mkHwLocs2 retPtr msgPtr)], state := .Enabled, unwind_payloads := [] }
      env 72 hwU8Ty)
      (iprop(place_pts_uninit X86_64 env (hwPlace retPtr) (.own 1) unitTy ∗
        hwMsgDeadRes env msgId msgPtr ∗
        place_pts_uninit X86_64 env (hwPlace msgPtr) (.own 1) hwU8Ty ∗
        output_is .Stdout "" ∗ output_is .Stderr "")) $$ [HretU'' Hdead'' HmsgU'' Hout'' Herr'']
    · isplitl [HretU'']; · iexact HretU''
      isplitl [Hdead'']; · iexact Hdead''
      isplitl [HmsgU'']; · iexact HmsgU''
      isplitl [Hout'']; · iexact Hout''
      iexact Herr''
    iapply iwp_itree_mono $$ HvalF
    intro ((v, ty_src), th2); iintro ⟨%hv, HretU''', Hdead''', HmsgU''', Hout''', Herr'''⟩
    injection hv with hvt hth2; injection hvt with hv_eq hty_eq; subst hv_eq hty_eq hth2
    isplitr; · ipureintro; exact ⟨rfl, hw_widePtrWf, hw_u8Ty_wf_any env.prog⟩
    isplitl [HmsgU''']; · dsimp only [hwPlace]; iexact HmsgU'''
    isplitr; · iapply hw_valValid_72; itrivial
    iintro HmsgPts
    iexists []; iexists (mkHwFrame hwBb0 1 (mkHwLocs2 retPtr msgPtr))
    isplitr; · ipureintro; rfl
    isplitr; · ipureintro; rfl
    isplitl [HretU''']; · iexact HretU'''
    isplitl [Hdead''']; · iexact Hdead'''
    isplitl [HmsgPts]; · dsimp only [hwPlace]; iexact HmsgPts
    isplitl [Hout''']; · iexact Hout'''
    iexact Herr'''
  · isplitl [HretU]; · iexact HretU
    isplitl [Hdead]; · iexact Hdead
    isplitl [HmsgU]; · iexact HmsgU
    isplitl [Hout]; · iexact Hout
    iexact Herr

private theorem iwp_mapStateM_constInts
    {hlc : HasLC} {GF : BundledGFunctors} [InvGS_gen hlc GF] [BasicMemGS X86_64 GF] [OutputGS GF]
    {LeakPost : IProp GF}
    (H_conc : iHandler (ConcSig (BasicMem X86_64)) GF)
    (th : Thread (BasicMem X86_64)) (env : GlobalEnv (BasicMem X86_64))
    (cs : List Int) (R : IProp GF) :
    R ⊢
      iwp_itree (lang_iHandler X86_64 H_conc LeakPost) NoErrPost
        (SpecList.mapStateM (cs.map fun c => ValueExpr.Constant (.Int c) hwU8Ty) th
          fun arg t => t.evalValueLang env arg).run
        (fun res => iprop(⌜res = (cs.map fun c => (Value.Int c, hwU8Ty), th)⌝ ∗ R)) := by
  induction cs with
  | nil =>
    have hnil : (SpecList.mapStateM ([] : List ValueExpr) th fun arg t => t.evalValueLang env arg) =
        pure ([], th) := rfl
    dsimp only [List.map]; rw [hnil]
    dsimp only [ExceptT.run, ExceptT.mk, ITree.pure, Pure.pure, ExceptT.pure, iwp_itree]
    iintro HR; imodintro; isplitr; · ipureintro; rfl
    iexact HR
  | cons x xs ih =>
    have hcons : (SpecList.mapStateM (ValueExpr.Constant (.Int x) hwU8Ty ::
        (xs.map fun c => ValueExpr.Constant (.Int c) hwU8Ty)) th fun arg t => t.evalValueLang env arg) =
        (th.evalValueLang env (.Constant (.Int x) hwU8Ty) >>= fun (b, s') =>
          SpecList.mapStateM (xs.map fun c => ValueExpr.Constant (.Int c) hwU8Ty) s'
            (fun arg t => t.evalValueLang env arg) >>= fun (bs, s'') =>
          pure (b :: bs, s'')) := rfl
    dsimp only [List.map] at hcons ⊢
    rw [hcons]
    iintro HR
    iapply (iwp_itree_noErr_bind (lang_iHandler X86_64 H_conc LeakPost) NoErrPost)
    ihave H1 := hw_iwp_frame_emp (iwp_evalValue_constant_int H_conc NoErrPost (LeakPost := LeakPost) th env x hwU8Ty) R $$ HR
    iapply iwp_itree_mono $$ H1
    intro ((v, ty), th1); iintro ⟨%heq, HR2⟩
    injection heq with hvt hth1; injection hvt with hv hty; subst hv hty hth1
    iapply (iwp_itree_noErr_bind (lang_iHandler X86_64 H_conc LeakPost) NoErrPost)
    ihave H2 := ih $$ HR2
    iapply iwp_itree_mono $$ H2
    intro (bs, th2); iintro ⟨%heq2, HR3⟩; injection heq2 with hbs hth2; subst hbs hth2
    dsimp only [ExceptT.run, ExceptT.mk, ITree.pure, Pure.pure, ExceptT.pure, iwp_itree]
    imodintro; isplitr; · ipureintro; rfl
    iexact HR3

private def hwTailInts : List Int := [101, 108, 108, 111, 44, 32, 87, 111, 114, 108, 100, 33]

private theorem hw_tail_map_eq :
    [ ValueExpr.Constant (.Int 101) hwU8Ty, .Constant (.Int 108) hwU8Ty, .Constant (.Int 108) hwU8Ty,
      .Constant (.Int 111) hwU8Ty, .Constant (.Int 44) hwU8Ty, .Constant (.Int 32) hwU8Ty,
      .Constant (.Int 87) hwU8Ty, .Constant (.Int 111) hwU8Ty, .Constant (.Int 114) hwU8Ty,
      .Constant (.Int 108) hwU8Ty, .Constant (.Int 100) hwU8Ty, .Constant (.Int 33) hwU8Ty ] =
    hwTailInts.map (fun c => ValueExpr.Constant (.Int c) hwU8Ty) := rfl

private theorem mapStateM_cons_eq {m : Type → Type} [Monad m] {S A B : Type}
    (x : A) (xs : List A) (s : S) (f : A → S → m (B × S)) :
    SpecList.mapStateM (x :: xs) s f =
      (f x s >>= fun (b, s') => SpecList.mapStateM xs s' f >>= fun (bs, s'') => pure (b :: bs, s'')) := rfl

private theorem hw_iwp_step_2
    {hlc : HasLC} {GF : BundledGFunctors} [InvGS_gen hlc GF] [BasicMemGS X86_64 GF] [OutputGS GF]
    (H_conc : iHandler (ConcSig (BasicMem X86_64)) GF)
    (env : GlobalEnv (BasicMem X86_64)) (hstdout : env.stdout = .Stdout)
    (retPtr msgPtr : HwPtr) (msgId : AllocId) :
    place_pts_uninit X86_64 env (hwPlace retPtr) (.own 1) unitTy ∗
      hwMsgDeadRes env msgId msgPtr ∗
      place_pts X86_64 env (hwPlace msgPtr) (.own 1) (.Int 72) hwU8Ty ∗
      output_is .Stdout "" ∗ output_is .Stderr "" ⊢
      iwp_itree (lang_iHandler X86_64 H_conc (helloWorldTermPost .MemoryLeak)) helloWorldTermPost
        ((mkHwThread hwBb0 2 (mkHwLocs2 retPtr msgPtr)).stepLang env).run
        (fun t' => iprop(⌜t' = mkHwThread hwBb1 0 (mkHwLocs2 retPtr msgPtr)⌝ ∗
          hwMsgDeadRes env msgId msgPtr ∗
          place_pts X86_64 env (hwPlace msgPtr) (.own 1) (.Int 72) hwU8Ty ∗
          output_is .Stdout helloWorldExpectedStdout ∗ output_is .Stderr "")) := by
  iintro ⟨HretU, Hdead, HmsgPts, Hout, Herr⟩
  dsimp only [mkHwThread]
  iapply (iwp_stepLang_terminator_singleton H_conc helloWorldTermPost
    (mkHwFrame hwBb0 2 (mkHwLocs2 retPtr msgPtr)) .Enabled [] env hwBb0Block rfl rfl _
    (iprop(place_pts_uninit X86_64 env (hwPlace retPtr) (.own 1) unitTy ∗
      hwMsgDeadRes env msgId msgPtr ∗
      place_pts X86_64 env (hwPlace msgPtr) (.own 1) (.Int 72) hwU8Ty ∗
      output_is .Stdout "" ∗ output_is .Stderr "")) ?_)
  · iintro ⟨HretU', Hdead', HmsgP', Hout', Herr'⟩
    dsimp only [hwBb0Block]
    iapply (iwp_evalTerminator_intrinsic hw_widePtrWf H_conc helloWorldTermPost
      { stack := [mkHwFrame hwBb0 2 (mkHwLocs2 retPtr msgPtr)], state := .Enabled, unwind_payloads := [] }
      env .PrintStdout
      [ .Load (.Local hwMsgLoc), .Constant (.Int 101) hwU8Ty, .Constant (.Int 108) hwU8Ty,
        .Constant (.Int 108) hwU8Ty, .Constant (.Int 111) hwU8Ty, .Constant (.Int 44) hwU8Ty,
        .Constant (.Int 32) hwU8Ty, .Constant (.Int 87) hwU8Ty, .Constant (.Int 111) hwU8Ty,
        .Constant (.Int 114) hwU8Ty, .Constant (.Int 108) hwU8Ty, .Constant (.Int 100) hwU8Ty,
        .Constant (.Int 33) hwU8Ty ]
      (.Local hwRetLoc) hwBb1 _
      (iprop(place_pts_uninit X86_64 env (hwPlace retPtr) (.own 1) unitTy ∗
        hwMsgDeadRes env msgId msgPtr ∗
        place_pts X86_64 env (hwPlace msgPtr) (.own 1) (.Int 72) hwU8Ty ∗
        output_is .Stdout "" ∗ output_is .Stderr "")) ?_)
    {
    iintro ⟨HretU'', Hdead'', HmsgP'', Hout'', Herr''⟩
    ihave HplF := hw_iwp_frame_emp (iwp_evalPlace_local H_conc NoErrPost
      { stack := [mkHwFrame hwBb0 2 (mkHwLocs2 retPtr msgPtr)], state := .Enabled, unwind_payloads := [] }
      env hwRetLoc (mkHwFrame hwBb0 2 (mkHwLocs2 retPtr msgPtr)) unitTy retPtr rfl rfl rfl)
      (iprop(place_pts_uninit X86_64 env (hwPlace retPtr) (.own 1) unitTy ∗
        hwMsgDeadRes env msgId msgPtr ∗
        place_pts X86_64 env (hwPlace msgPtr) (.own 1) (.Int 72) hwU8Ty ∗
        output_is .Stdout "" ∗ output_is .Stderr "")) $$ [HretU'' Hdead'' HmsgP'' Hout'' Herr'']
    · isplitl [HretU'']; · iexact HretU''
      isplitl [Hdead'']; · iexact Hdead''
      isplitl [HmsgP'']; · iexact HmsgP''
      isplitl [Hout'']; · iexact Hout''
      iexact Herr''
    iapply iwp_itree_mono $$ HplF
    intro ((ret_p, ret_ty), th1); iintro ⟨%hp, HretU''', Hdead''', HmsgP''', Hout''', Herr'''⟩
    injection hp with hpt hth1; injection hpt with hp_eq hty_eq; subst hp_eq hty_eq hth1
    rw [hw_tail_map_eq]; dsimp only; rw [mapStateM_cons_eq]
    iapply (iwp_itree_noErr_bind (lang_iHandler X86_64 H_conc (helloWorldTermPost .MemoryLeak)) NoErrPost)
    ihave Hld := (iwp_evalValue_load_local_noSafePtrs H_conc NoErrPost
      { stack := [mkHwFrame hwBb0 2 (mkHwLocs2 retPtr msgPtr)], state := .Enabled, unwind_payloads := [] } env
      (mkHwFrame hwBb0 2 (mkHwLocs2 retPtr msgPtr)) hwMsgLoc hwU8Ty msgPtr (.own 1) (.Int 72)
      rfl rfl rfl (hw_u8Ty_wf_any env.prog) (by unfold hwU8Ty Ty.hasNoSafePtrs; rfl) :
      place_pts X86_64 env (hwPlace msgPtr) (.own 1) (.Int 72) hwU8Ty ⊢ _) $$ HmsgP'''
    ihave HldF := iwp_itree_frame_r (lang_iHandler X86_64 H_conc (helloWorldTermPost .MemoryLeak)) NoErrPost _ _
      (iprop(place_pts_uninit X86_64 env (hwPlace retPtr) (.own 1) unitTy ∗
        hwMsgDeadRes env msgId msgPtr ∗ output_is .Stdout "" ∗ output_is .Stderr ""))
      $$ [HretU''' Hdead''' Hout''' Herr'''] Hld
    · isplitl [HretU''']; · iexact HretU'''
      isplitl [Hdead''']; · iexact Hdead'''
      isplitl [Hout''']; · iexact Hout'''
      iexact Herr'''
    iapply iwp_itree_mono $$ HldF
    intro ((v0, ty0), th1'); iintro ⟨⟨%hv0, HmsgP4⟩, HretU4, Hdead4, Hout4, Herr4⟩
    injection hv0 with hvt0 hth1'; injection hvt0 with hv0_eq hty0_eq; subst hv0_eq hty0_eq hth1'
    iapply (iwp_itree_noErr_bind (lang_iHandler X86_64 H_conc (helloWorldTermPost .MemoryLeak)) NoErrPost)
    ihave HrestF := iwp_mapStateM_constInts H_conc
      { stack := [mkHwFrame hwBb0 2 (mkHwLocs2 retPtr msgPtr)], state := .Enabled, unwind_payloads := [] } env
      hwTailInts
      (iprop(place_pts_uninit X86_64 env (hwPlace retPtr) (.own 1) unitTy ∗
        hwMsgDeadRes env msgId msgPtr ∗
        place_pts X86_64 env (hwPlace msgPtr) (.own 1) (.Int 72) hwU8Ty ∗
        output_is .Stdout "" ∗ output_is .Stderr "")) $$ [HretU4 Hdead4 HmsgP4 Hout4 Herr4]
    · isplitl [HretU4]; · iexact HretU4
      isplitl [Hdead4]; · iexact Hdead4
      isplitl [HmsgP4]; · iexact HmsgP4
      isplitl [Hout4]; · iexact Hout4
      iexact Herr4
    iapply iwp_itree_mono $$ HrestF
    intro (vs, th2); iintro ⟨%hvs, HretU5, Hdead5, HmsgP5, Hout5, Herr5⟩
    dsimp only [ExceptT.run, ExceptT.mk, ITree.pure, Pure.pure, ExceptT.pure, iwp_itree]
    imodintro; injection hvs with hvs_eq hth2; subst hvs_eq hth2
    have hpr := iwp_evalIntrinsic_printStdout H_conc NoErrPost
      (LeakPost := helloWorldTermPost .MemoryLeak)
      { stack := [mkHwFrame hwBb0 2 (mkHwLocs2 retPtr msgPtr)], state := .Enabled, unwind_payloads := [] } env
      ((.Int 72, hwU8Ty) :: hwTailInts.map fun c => (Value.Int c, hwU8Ty))
      (by intro p hp
          cases hp with
          | head => left; exact ⟨72, rfl⟩
          | tail _ h => obtain ⟨c, _, hc⟩ := List.mem_map.mp h; left; exact ⟨c, congrArg Prod.fst hc.symm⟩)
      ""
    dsimp only [ExceptT.run] at hpr
    rw [hstdout, show ("" ++ evalPrintOutput ((.Int 72, hwU8Ty) :: hwTailInts.map fun c => (Value.Int c, hwU8Ty))) =
      helloWorldExpectedStdout from by decide] at hpr
    ihave Hpr := hpr $$ Hout5
    ihave HprF := iwp_itree_frame_r (lang_iHandler X86_64 H_conc (helloWorldTermPost .MemoryLeak)) NoErrPost _ _
      (iprop(place_pts_uninit X86_64 env (hwPlace retPtr) (.own 1) unitTy ∗
        hwMsgDeadRes env msgId msgPtr ∗
        place_pts X86_64 env (hwPlace msgPtr) (.own 1) (.Int 72) hwU8Ty ∗
        output_is .Stderr "")) $$ [HretU5 Hdead5 HmsgP5 Herr5] Hpr
    · isplitl [HretU5]; · iexact HretU5
      isplitl [Hdead5]; · iexact Hdead5
      isplitl [HmsgP5]; · iexact HmsgP5
      iexact Herr5
    iapply iwp_itree_mono $$ HprF
    intro (val_res, th3); iintro ⟨⟨%hpr, Hout6⟩, HretU6, Hdead6, HmsgP6, Herr6⟩
    injection hpr with hval_eq hth3; subst hval_eq hth3
    iexists (mkHwThread hwBb1 0 (mkHwLocs2 retPtr msgPtr))
    isplitr; · ipureintro; exact ⟨hw_unitTy_wf_any env.prog, rfl⟩
    isplitr; · iapply hw_valValid_unit; itrivial
    isplitl [HretU6]; · dsimp only [hwPlace]; iexact HretU6
    iintro _
    isplitr; · ipureintro; rfl
    isplitl [Hdead6]; · iexact Hdead6
    isplitl [HmsgP6]; · iexact HmsgP6
    isplitl [Hout6]; · iexact Hout6
    iexact Herr6 }
    · isplitl [HretU']; · iexact HretU'
      isplitl [Hdead']; · iexact Hdead'
      isplitl [HmsgP']; · iexact HmsgP'
      isplitl [Hout']; · iexact Hout'
      iexact Herr'
  · isplitl [HretU]; · iexact HretU
    isplitl [Hdead]; · iexact Hdead
    isplitl [HmsgPts]; · iexact HmsgPts
    isplitl [Hout]; · iexact Hout
    iexact Herr

private theorem hw_iwp_step_3
    {hlc : HasLC} {GF : BundledGFunctors} [InvGS_gen hlc GF] [BasicMemGS X86_64 GF] [OutputGS GF]
    (H_conc : iHandler (ConcSig (BasicMem X86_64)) GF)
    (env : GlobalEnv (BasicMem X86_64)) (retPtr msgPtr : HwPtr) (msgId : AllocId) :
    hwMsgDeadRes env msgId msgPtr ∗
      place_pts X86_64 env (hwPlace msgPtr) (.own 1) (.Int 72) hwU8Ty ∗
      output_is .Stdout helloWorldExpectedStdout ∗ output_is .Stderr "" ⊢
      iwp_itree (lang_iHandler X86_64 H_conc (helloWorldTermPost .MemoryLeak)) helloWorldTermPost
        ((mkHwThread hwBb1 0 (mkHwLocs2 retPtr msgPtr)).stepLang env).run
        (fun t' => iprop(⌜t' = mkHwThread hwBb1 1 (mkHwLocs1 retPtr)⌝ ∗
          output_is .Stdout helloWorldExpectedStdout ∗ output_is .Stderr "")) := by
  iintro ⟨Hdead, HmsgP, Hout, Herr⟩
  unfold hwMsgDeadRes place_pts place_pts_raw
  icases Hdead with ⟨⟨%hprov, _⟩, #Hinfo, Hfree⟩
  icases HmsgP with ⟨%bs, _, ⟨%id', %kind, %ba, %asz, %aal, %off, %sz, %al,
    ⟨_, %hprov', %hoff, %hlay_opt, _, _, %hlen⟩, #Hinfo2, Hslice⟩, _⟩
  dsimp only [hwPlace, ThinPointer.widen] at hprov' hoff
  rw [hprov] at hprov'; injection hprov' with hp_eq; injection hp_eq with hid_eq; subst hid_eq
  icases (alloc_info_agree msgId .Stack kind msgPtr.addr ba hwSz1 asz hwAl1 aal) $$ Hinfo Hinfo2 with
    ⟨%hk_eq, %hba_eq, %hsz_eq, %hal_eq⟩
  subst hk_eq hba_eq
  have hoff_zero : off = ⟨0⟩ := by
    cases off with | mk r =>
      have hr : r = 0 := by simpa [Size.bytes] using hoff
      subst hr; rfl
  subst hoff_zero
  have hsz1 : sz = hwSz1 := by
    have hlo : hwU8Ty.layout? X86_64 = some (.Sized hwSz1 hwAl1) := rfl
    rw [hlo] at hlay_opt; cases hlay_opt; rfl
  subst hsz1
  dsimp only [mkHwThread]
  iapply (iwp_stepLang_stmt_singleton H_conc helloWorldTermPost
    (mkHwFrame hwBb1 0 (mkHwLocs2 retPtr msgPtr)) .Enabled [] env hwBb1Block (.StorageDead hwMsgLoc)
    rfl rfl rfl _
    (iprop((alloc_info (T := X86_64) msgId .Stack msgPtr.addr hwSz1 hwAl1 ∗
      alloc_alive (T := X86_64) msgId .Stack hwSz1 (.own 1) ∗
      alloc_slice_pts (T := X86_64) msgId ⟨0⟩ (.own 1) bs) ∗
      output_is .Stdout helloWorldExpectedStdout ∗ output_is .Stderr "")) ?_)
  · iintro ⟨Hres, Hout', Herr'⟩
    ihave Hsd := iwp_evalStatement_storageDead H_conc NoErrPost
      (LeakPost := helloWorldTermPost .MemoryLeak)
      { stack := [mkHwFrame hwBb1 0 (mkHwLocs2 retPtr msgPtr)], state := .Enabled, unwind_payloads := [] }
      env [] (mkHwFrame hwBb1 0 (mkHwLocs2 retPtr msgPtr))
      hwMsgLoc hwU8Ty hwSz1 hwAl1 msgPtr (mkHwLocs1 retPtr) msgId bs
      rfl rfl rfl rfl hprov hlen $$ Hres
    ihave HsdF := iwp_itree_frame_r (lang_iHandler X86_64 H_conc (helloWorldTermPost .MemoryLeak)) NoErrPost _ _
      (iprop(output_is .Stdout helloWorldExpectedStdout ∗ output_is .Stderr "")) $$ [Hout' Herr'] Hsd
    · isplitl [Hout']; · iexact Hout'
      iexact Herr'
    iapply iwp_itree_mono $$ HsdF
    intro th1; iintro ⟨%hth1, Hout'', Herr''⟩; subst hth1
    iexists []; iexists (mkHwFrame hwBb1 0 (mkHwLocs1 retPtr))
    isplitr; · ipureintro; rfl
    isplitr; · ipureintro; rfl
    isplitl [Hout'']; · iexact Hout''
    iexact Herr''
  · isplitr [Hout Herr]
    · isplitr [Hfree Hslice]; · iexact Hinfo
      isplitl [Hfree]; · iexact Hfree
      iexact Hslice
    · isplitl [Hout]; · iexact Hout
      iexact Herr

private theorem hw_thread_steps_fold_lang
    {hlc : HasLC} {GF : BundledGFunctors} [InvGS_gen hlc GF] [BasicMemGS X86_64 GF] [OutputGS GF]
    (H_conc : iHandler (ConcSig (BasicMem X86_64)) GF)
    (env : GlobalEnv (BasicMem X86_64)) (t : Thread (BasicMem X86_64)) :
    iwp_itree (lang_iHandler X86_64 H_conc (helloWorldTermPost .MemoryLeak)) helloWorldTermPost
        (t.stepLang env).run
        (fun t' => iprop(|={⊤,∅}=> ▷ |={∅,⊤}=> (⌜t'.state = .Enabled⌝ ∗
          iwp_thread_steps H_conc (basicMem_iHandler X86_64 (helloWorldTermPost .MemoryLeak))
            helloWorldTermPost env t'))) ⊢
      iwp_thread_steps H_conc (basicMem_iHandler X86_64 (helloWorldTermPost .MemoryLeak))
        helloWorldTermPost env t :=
  iwp_thread_steps_fold H_conc (basicMem_iHandler X86_64 (helloWorldTermPost .MemoryLeak))
    helloWorldTermPost env t

private theorem hw_iwp_step_4
    {hlc : HasLC} {GF : BundledGFunctors} [InvGS_gen hlc GF] [BasicMemGS X86_64 GF] [OutputGS GF]
    (H_conc : iHandler (ConcSig (BasicMem X86_64)) GF)
    (env : GlobalEnv (BasicMem X86_64)) (retPtr : HwPtr) :
    output_is .Stdout helloWorldExpectedStdout ∗ output_is .Stderr "" ⊢
      iwp_thread_steps H_conc (basicMem_iHandler X86_64 (helloWorldTermPost .MemoryLeak))
        helloWorldTermPost env (mkHwThread hwBb1 1 (mkHwLocs1 retPtr)) := by
  iintro ⟨Hout, Herr⟩
  iapply hw_thread_steps_fold_lang
  dsimp only [mkHwThread]
  iapply (iwp_stepLang_terminator_singleton H_conc helloWorldTermPost
    (mkHwFrame hwBb1 1 (mkHwLocs1 retPtr)) .Enabled [] env hwBb1Block rfl rfl _
    (iprop(output_is .Stdout helloWorldExpectedStdout ∗ output_is .Stderr "")) ?_)
  · iintro ⟨Hout', Herr'⟩
    dsimp only [hwBb1Block]
    unfold Thread.evalTerminatorLang; dsimp only
    iapply (iwp_itree_noErr_bind (lang_iHandler X86_64 H_conc (helloWorldTermPost .MemoryLeak)) helloWorldTermPost)
    ihave HplF := hw_iwp_frame_emp (iwp_evalPlace_local H_conc NoErrPost
      (LeakPost := helloWorldTermPost .MemoryLeak)
      { stack := [mkHwFrame hwBb1 1 (mkHwLocs1 retPtr)], state := .Enabled, unwind_payloads := [] }
      env hwRetLoc (mkHwFrame hwBb1 1 (mkHwLocs1 retPtr)) unitTy retPtr rfl rfl rfl)
      (iprop(output_is .Stdout helloWorldExpectedStdout ∗ output_is .Stderr "")) $$ [Hout' Herr']
    · isplitl [Hout']; · iexact Hout'
      iexact Herr'
    iapply iwp_itree_mono $$ HplF
    intro ((p, ty), th1); iintro ⟨%hp, Hout'', Herr''⟩
    injection hp with hpt hth1; injection hpt with hp_eq hty_eq; subst hp_eq hty_eq hth1
    have hnil_bind : ∀ (f : SpecList (Value (BasicProvenance Unit) × Ty) × Thread (BasicMem X86_64) →
        LangStepM (BasicMem X86_64) (Thread (BasicMem X86_64))),
        ((SpecList.mapStateM ([] : List ValueExpr)
          { stack := [mkHwFrame hwBb1 1 (mkHwLocs1 retPtr)], state := .Enabled, unwind_payloads := [] }
          fun arg th => th.evalValueLang env arg) >>= f).run =
        (f ([], { stack := [mkHwFrame hwBb1 1 (mkHwLocs1 retPtr)], state := .Enabled, unwind_payloads := [] })).run :=
      fun _ => rfl
    rw [hnil_bind]
    iapply (iwp_itree_bind (lang_iHandler X86_64 H_conc (helloWorldTermPost .MemoryLeak)) helloWorldTermPost)
    iapply (iwp_evalIntrinsic_exit H_conc helloWorldTermPost (LeakPost := helloWorldTermPost .MemoryLeak) _ env [] unitTy _)
    isplit
    · unfold helloWorldTermPost
      isplitr; · ipureintro; unfold Machine.TermOkModLeak; trivial
      isplitl [Hout'']; · iexact Hout''
      iexact Herr''
    · unfold helloWorldTermPost
      isplitr; · ipureintro; unfold Machine.TermOkModLeak; trivial
      isplitl [Hout'']; · iexact Hout''
      iexact Herr''
  · isplitl [Hout]; · iexact Hout
    iexact Herr

private theorem hw_thread_steps
    {hlc : HasLC} {GF : BundledGFunctors} [InvGS_gen hlc GF] [BasicMemGS X86_64 GF] [OutputGS GF]
    (H_conc : iHandler (ConcSig (BasicMem X86_64)) GF)
    (env : GlobalEnv (BasicMem X86_64)) (hstdout : env.stdout = .Stdout)
    (retPtr : HwPtr) :
    place_pts_uninit X86_64 env (hwPlace retPtr) (.own 1) unitTy ∗
      output_is .Stdout "" ∗ output_is .Stderr "" ⊢
      iwp_thread_steps H_conc (basicMem_iHandler X86_64 (helloWorldTermPost .MemoryLeak))
        helloWorldTermPost env (mkHwThread hwBb0 0 (mkHwLocs1 retPtr)) := by
  iintro ⟨HretU, Hout, Herr⟩
  iapply hw_thread_steps_fold_lang
  ihave H0 := hw_iwp_step_0 H_conc env retPtr $$ [HretU Hout Herr]
  · isplitl [HretU]; · iexact HretU
    isplitl [Hout]; · iexact Hout
    iexact Herr
  iapply iwp_itree_mono $$ H0
  intro t1; iintro ⟨%msgPtr, %msgId, %ht1, HretU, Hdead, HmsgU, Hout, Herr⟩; subst ht1
  iapply hw_step_fupd_intro; isplitr; · ipureintro; rfl
  iapply hw_thread_steps_fold_lang
  ihave H1 := hw_iwp_step_1 H_conc env retPtr msgPtr msgId $$ [HretU Hdead HmsgU Hout Herr]
  · isplitl [HretU]; · iexact HretU
    isplitl [Hdead]; · iexact Hdead
    isplitl [HmsgU]; · iexact HmsgU
    isplitl [Hout]; · iexact Hout
    iexact Herr
  iapply iwp_itree_mono $$ H1
  intro t2; iintro ⟨%ht2, HretU, Hdead, HmsgP, Hout, Herr⟩; subst ht2
  iapply hw_step_fupd_intro; isplitr; · ipureintro; rfl
  iapply hw_thread_steps_fold_lang
  ihave H2 := hw_iwp_step_2 H_conc env hstdout retPtr msgPtr msgId $$ [HretU Hdead HmsgP Hout Herr]
  · isplitl [HretU]; · iexact HretU
    isplitl [Hdead]; · iexact Hdead
    isplitl [HmsgP]; · iexact HmsgP
    isplitl [Hout]; · iexact Hout
    iexact Herr
  iapply iwp_itree_mono $$ H2
  intro t3; iintro ⟨%ht3, Hdead, HmsgP, Hout, Herr⟩; subst ht3
  iapply hw_step_fupd_intro; isplitr; · ipureintro; rfl
  iapply hw_thread_steps_fold_lang
  ihave H3 := hw_iwp_step_3 H_conc env retPtr msgPtr msgId $$ [Hdead HmsgP Hout Herr]
  · isplitl [Hdead]; · iexact Hdead
    isplitl [HmsgP]; · iexact HmsgP
    isplitl [Hout]; · iexact Hout
    iexact Herr
  iapply iwp_itree_mono $$ H3
  intro t4; iintro ⟨%ht4, Hout, Herr⟩; subst ht4
  iapply hw_step_fupd_intro; isplitr; · ipureintro; rfl
  iapply hw_iwp_step_4
  isplitl [Hout]; · iexact Hout
  iexact Herr

end HelloWorldVerification

section ClosedProgramAdequacy

private theorem safeSteps_of_safeStepsIO_weaken {Prov S ERes : Type}
    {step : S → SpecTree Prov (Except ERes S)}
    {TermOk₁ : ERes → String → String → Prop} {TermOk₂ : ERes → Prop}
    (hweaken : ∀ e out err, TermOk₁ e out err → TermOk₂ e)
    {out err : String} {t : SpecTree Prov (Except ERes S)}
    (h : SafeStepsIO step TermOk₁ out err t) :
    SafeSteps step TermOk₂ t := by
  refine SafeSteps.coinduct step TermOk₂
    (fun u => ∃ out' err', SafeStepsIO step TermOk₁ out' err' u)
    (?_) t ⟨out, err, h⟩
  rintro u ⟨out', err', hu⟩
  cases hu with
  | term e _ _ hok => exact Or.inl ⟨e, hweaken e out' err' hok, rfl⟩
  | next s' _ _ hs' => exact Or.inr (Or.inl ⟨s', ⟨out', err', hs'⟩, rfl⟩)
  | write st text _ _ k hk => exact Or.inr (Or.inr (Or.inl ⟨st, text, k, ⟨_, _, hk⟩, rfl⟩))
  | pick dom distr pred _ _ k hk =>
    exact Or.inr (Or.inr (Or.inr (Or.inl ⟨dom, distr, pred, k, fun x => ⟨out', err', hk x⟩, rfl⟩)))
  | predict dom pred _ _ k hk =>
    rcases hk with ⟨x, hx⟩
    exact Or.inr (Or.inr (Or.inr (Or.inr ⟨dom, pred, k, ⟨x, out', err', hx⟩, rfl⟩)))

theorem helloWorldProg_itree_safe_io :
    SafeStepsIO (fun s => (Machine.step s).run) helloWorldTermOk "" ""
      (Machine.new (BasicMem X86_64) helloWorldProg () .Stdout .Stderr).run :=
  minirust_iris_verify_io_step helloWorldProg
    (fun [InvGS_gen .hasNoLC MiniRustFullGF] [OutputGS MiniRustFullGF] => helloWorldTermPost)
    helloWorldTermOk
    helloWorldProg_initOk
    (fun info out err => helloWorldTermPost_sound info out err)
    (fun m₀ start_fn ret_ty t₀ retPtr retId => by
      iintro ⟨%hpost, Hout, Herr, Hres⟩
      have hsf : start_fn = hwMainFn := by
        have h0 := hpost.start_fn_eq
        have h1 : helloWorldProg.functions.get helloWorldProg.start = some hwMainFn := rfl
        rw [h1] at h0; exact Option.some.inj h0.symm
      have hrty : ret_ty = unitTy := by
        have h0 := hpost.ret_ty_eq
        rw [hsf] at h0
        have h1 : hwMainFn.locals.get hwMainFn.ret = some unitTy := rfl
        rw [h1] at h0; exact Option.some.inj h0.symm
      have ht0 : t₀ = mkHwThread hwBb0 0 (mkHwLocs1 retPtr) := by
        cases t₀
        have hst := hpost.t0_state_eq
        have hsk := hpost.t0_stack_eq
        have huw := hpost.t0_unwind_eq
        dsimp at hst hsk huw
        rw [hst, hsk, huw, hsf]
        rfl
      rw [ht0]
      have hunfold : prog_init_resources (GF := MiniRustFullGF) X86_64 m₀.toGlobalEnv ret_ty retPtr retId ⊢
          place_pts_uninit X86_64 m₀.toGlobalEnv (hwPlace retPtr) (.own 1) ret_ty := by
        unfold prog_init_resources; iintro ⟨_, _, HretU, _⟩; iexact HretU
      ihave HretU := hunfold $$ Hres
      iapply (hw_thread_steps (seqNoLockConc_iHandler (BasicMem X86_64)) m₀.toGlobalEnv hpost.stdout_eq retPtr)
      isplitl [HretU]
      · rw [← hrty]; iexact HretU
      · isplitl [Hout]; · iexact Hout
        iexact Herr)

theorem helloWorldProg_itree_safe :
    SafeSteps (fun s => (Machine.step s).run) Machine.TermOkModLeak
      (Machine.new (BasicMem X86_64) helloWorldProg () .Stdout .Stderr).run :=
  safeSteps_of_safeStepsIO_weaken (fun _ _ _ h => h.1) helloWorldProg_itree_safe_io

theorem helloWorldProg_safeProgramModLeak :
    Machine.SafeProgramModLeak (BasicMem X86_64) helloWorldProg () :=
  helloWorldProg_itree_safe

end ClosedProgramAdequacy

end MiniRust.Iris