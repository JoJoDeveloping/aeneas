import Proofs.MiniRust.Iris.ProgramLogic
import Proofs.MiniRust.Iris.MachineInit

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
open _root_.Auth _root_.Iris.ORA _root_.Iris.COFE _root_.Iris.Std _root_.IrisITree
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

private theorem hw_iwp_frame_r {E : _root_.ITree.Effect} {α : Type} {hlc : HasLC} {GF : BundledGFunctors}
    [InvGS_gen hlc GF] {H : IHandler (IProp GF) E} {Ms Me : CoPset}
    {t : _root_.ITree.ITree E α} {Φ : α → IProp GF} (R : IProp GF) :
    R ∗ WPi t @> H; Ms, Me {{ Φ }} ⊢ WPi t @> H; Ms, Me {{ x, Φ x ∗ R }} := by
  iintro ⟨HR, Hw⟩
  iapply wpi_wand $$ Hw
  iintro %x Hφ
  isplitl [Hφ]; · iexact Hφ
  iexact HR

private theorem hw_iwp_frame_emp {E : _root_.ITree.Effect} {α : Type} {hlc : HasLC} {GF : BundledGFunctors}
    [InvGS_gen hlc GF] {H : IHandler (IProp GF) E} {Ms Me : CoPset}
    {t : _root_.ITree.ITree E α} {Φ : α → IProp GF}
    (ht : (emp : IProp GF) ⊢ WPi t @> H; Ms, Me {{ Φ }}) (R : IProp GF) :
    R ⊢ WPi t @> H; Ms, Me {{ x, Φ x ∗ R }} := by
  iintro HR
  ihave Hw := ht $$ []
  · itrivial
  iapply wpi_wand $$ Hw
  iintro %x Hφ
  isplitl [Hφ]; · iexact Hφ
  iexact HR

private theorem hw_iwp_step_0
    {hlc : HasLC} {GF : BundledGFunctors}
    [InvGS_gen hlc GF] [BasicMemGS X86_64 GF] [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF]
    (SpawnOblig : ThreadId → Thread (BasicMem X86_64) → IProp GF) (tid : ThreadId)
    (env : GlobalEnv (BasicMem X86_64)) (retPtr : HwPtr) :
    place_pts_uninit X86_64 env (hwPlace retPtr) (.own 1) unitTy ∗
      output_is .Stdout "" ∗ output_is .Stderr "" ⊢
      WPi (embedLangStep tid ((mkHwThread hwBb0 0 (mkHwLocs1 retPtr)).stepLang env).run) @>
        langH X86_64 SpawnOblig helloWorldTermPost; ⊤
        {{ t', ∃ msgPtr msgId, ⌜t' = mkHwThread hwBb0 1 (mkHwLocs2 retPtr msgPtr)⌝ ∗
          place_pts_uninit X86_64 env (hwPlace retPtr) (.own 1) unitTy ∗
          hwMsgDeadRes env msgId msgPtr ∗
          place_pts_uninit X86_64 env (hwPlace msgPtr) (.own 1) hwU8Ty ∗
          output_is .Stdout "" ∗ output_is .Stderr "" }} := by
  iintro ⟨HretU, Hout, Herr⟩
  dsimp only [mkHwThread]
  iapply (iwp_stepLang_stmt_singleton SpawnOblig helloWorldTermPost tid
    (mkHwFrame hwBb0 0 (mkHwLocs1 retPtr)) .Enabled [] env hwBb0Block (.StorageLive hwMsgLoc)
    rfl rfl rfl _
    (iprop(place_pts_uninit X86_64 env (hwPlace retPtr) (.own 1) unitTy ∗
      output_is .Stdout "" ∗ output_is .Stderr "")) ?_)
  · iintro ⟨HretU', Hout', Herr'⟩
    ihave HslF := hw_iwp_frame_emp (iwp_evalStatement_storageLive SpawnOblig NoErrPost tid (Ms := ⊤)
      { stack := [mkHwFrame hwBb0 0 (mkHwLocs1 retPtr)], state := .Enabled, unwind_payloads := [] }
      env [] (mkHwFrame hwBb0 0 (mkHwLocs1 retPtr))
      hwMsgLoc hwU8Ty hwSz1 hwAl1 (mkHwLocs1 retPtr) rfl rfl rfl rfl (by decide))
      (iprop(place_pts_uninit X86_64 env (hwPlace retPtr) (.own 1) unitTy ∗
        output_is .Stdout "" ∗ output_is .Stderr "")) $$ [HretU' Hout' Herr']
    · isplitl [HretU']; · iexact HretU'
      isplitl [Hout']; · iexact Hout'
      iexact Herr'
    iapply wpi_wand $$ HslF
    iintro %th1 ⟨⟨%msgId, %msgAddr, ⟨%hgt, %hal, %hinb, %hth⟩, #HmsgInfo, HmsgFree, HmsgSlice⟩, HretU'', Hout'', Herr''⟩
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
    {hlc : HasLC} {GF : BundledGFunctors}
    [InvGS_gen hlc GF] [BasicMemGS X86_64 GF] [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF]
    (SpawnOblig : ThreadId → Thread (BasicMem X86_64) → IProp GF) (tid : ThreadId)
    (env : GlobalEnv (BasicMem X86_64)) (retPtr msgPtr : HwPtr) (msgId : AllocId) :
    place_pts_uninit X86_64 env (hwPlace retPtr) (.own 1) unitTy ∗
      hwMsgDeadRes env msgId msgPtr ∗
      place_pts_uninit X86_64 env (hwPlace msgPtr) (.own 1) hwU8Ty ∗
      output_is .Stdout "" ∗ output_is .Stderr "" ⊢
      WPi (embedLangStep tid ((mkHwThread hwBb0 1 (mkHwLocs2 retPtr msgPtr)).stepLang env).run) @>
        langH X86_64 SpawnOblig helloWorldTermPost; ⊤
        {{ t', ⌜t' = mkHwThread hwBb0 2 (mkHwLocs2 retPtr msgPtr)⌝ ∗
          place_pts_uninit X86_64 env (hwPlace retPtr) (.own 1) unitTy ∗
          hwMsgDeadRes env msgId msgPtr ∗
          place_pts X86_64 env (hwPlace msgPtr) (.own 1) (.Int 72) hwU8Ty ∗
          output_is .Stdout "" ∗ output_is .Stderr "" }} := by
  iintro ⟨HretU, Hdead, HmsgU, Hout, Herr⟩
  dsimp only [mkHwThread]
  iapply (iwp_stepLang_stmt_singleton SpawnOblig helloWorldTermPost tid
    (mkHwFrame hwBb0 1 (mkHwLocs2 retPtr msgPtr)) .Enabled [] env hwBb0Block
    (.Assign (.Local hwMsgLoc) (.Constant (.Int 72) hwU8Ty)) rfl rfl rfl _
    (iprop(place_pts_uninit X86_64 env (hwPlace retPtr) (.own 1) unitTy ∗
      hwMsgDeadRes env msgId msgPtr ∗
      place_pts_uninit X86_64 env (hwPlace msgPtr) (.own 1) hwU8Ty ∗
      output_is .Stdout "" ∗ output_is .Stderr "")) ?_)
  · iapply (iwp_evalStatement_assign SpawnOblig NoErrPost tid _ env (.Local hwMsgLoc) (.Constant (.Int 72) hwU8Ty) _
      (iprop(place_pts_uninit X86_64 env (hwPlace retPtr) (.own 1) unitTy ∗
        hwMsgDeadRes env msgId msgPtr ∗
        place_pts_uninit X86_64 env (hwPlace msgPtr) (.own 1) hwU8Ty ∗
        output_is .Stdout "" ∗ output_is .Stderr "")) ?_)
    iintro ⟨HretU', Hdead', HmsgU', Hout', Herr'⟩
    ihave HplF := hw_iwp_frame_emp (iwp_evalPlace_local SpawnOblig NoErrPost tid (Ms := ⊤)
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
    iapply wpi_wand $$ HplF
    iintro %res1 ⟨%hp, HretU'', Hdead'', HmsgU'', Hout'', Herr''⟩
    rcases res1 with ⟨⟨p, ty_dst⟩, th1⟩
    injection hp with hpt hth1; injection hpt with hp_eq hty_eq; subst hp_eq hty_eq hth1
    ihave HvalF := hw_iwp_frame_emp (iwp_evalValue_constant_int SpawnOblig NoErrPost tid (Ms := ⊤)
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
    iapply wpi_wand $$ HvalF
    iintro %res2 ⟨%hv, HretU''', Hdead''', HmsgU''', Hout''', Herr'''⟩
    rcases res2 with ⟨⟨v, ty_src⟩, th2⟩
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
    {hlc : HasLC} {GF : BundledGFunctors}
    [InvGS_gen hlc GF] [BasicMemGS X86_64 GF] [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF]
    (SpawnOblig : ThreadId → Thread (BasicMem X86_64) → IProp GF) (tid : ThreadId) {Ms : CoPset}
    (th : Thread (BasicMem X86_64)) (env : GlobalEnv (BasicMem X86_64))
    (cs : List Int) (R : IProp GF) :
    R ⊢
      WPi (embedLangStep tid
        (SpecList.mapStateM (cs.map fun c => ValueExpr.Constant (.Int c) hwU8Ty) th
          fun arg t => t.evalValueLang env arg).run) @>
        langH X86_64 SpawnOblig NoErrPost; Ms
        {{ res, ⌜res = (cs.map fun c => (Value.Int c, hwU8Ty), th)⌝ ∗ R }} := by
  induction cs with
  | nil =>
    have hnil : (SpecList.mapStateM ([] : List ValueExpr) th fun arg t => t.evalValueLang env arg) =
        pure ([], th) := rfl
    dsimp only [List.map]; rw [hnil, embedLangStep_pure]
    iintro HR; iapply wpi_pure; isplitr; · ipureintro; rfl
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
    iapply (wpi_lang_noErr_bind SpawnOblig NoErrPost tid Ms Ms Ms)
    ihave H1 := hw_iwp_frame_emp (iwp_evalValue_constant_int SpawnOblig NoErrPost tid (Ms := Ms) th env x hwU8Ty) R $$ HR
    iapply wpi_wand $$ H1
    iintro %res1 ⟨%heq, HR2⟩
    rcases res1 with ⟨⟨v, ty⟩, th1⟩
    injection heq with hvt hth1; injection hvt with hv hty; subst hv hty hth1
    iapply (wpi_lang_noErr_bind SpawnOblig NoErrPost tid Ms Ms Ms)
    ihave H2 := ih $$ HR2
    iapply wpi_wand $$ H2
    iintro %res2 ⟨%heq2, HR3⟩
    rcases res2 with ⟨bs, th2⟩
    injection heq2 with hbs hth2; subst hbs hth2
    rw [embedLangStep_pure]
    iapply wpi_pure; isplitr; · ipureintro; rfl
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
    {hlc : HasLC} {GF : BundledGFunctors}
    [InvGS_gen hlc GF] [BasicMemGS X86_64 GF] [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF]
    (SpawnOblig : ThreadId → Thread (BasicMem X86_64) → IProp GF) (tid : ThreadId)
    (env : GlobalEnv (BasicMem X86_64)) (hstdout : env.stdout = .Stdout)
    (retPtr msgPtr : HwPtr) (msgId : AllocId) :
    place_pts_uninit X86_64 env (hwPlace retPtr) (.own 1) unitTy ∗
      hwMsgDeadRes env msgId msgPtr ∗
      place_pts X86_64 env (hwPlace msgPtr) (.own 1) (.Int 72) hwU8Ty ∗
      output_is .Stdout "" ∗ output_is .Stderr "" ⊢
      WPi (embedLangStep tid ((mkHwThread hwBb0 2 (mkHwLocs2 retPtr msgPtr)).stepLang env).run) @>
        langH X86_64 SpawnOblig helloWorldTermPost; ⊤
        {{ t', ⌜t' = mkHwThread hwBb1 0 (mkHwLocs2 retPtr msgPtr)⌝ ∗
          hwMsgDeadRes env msgId msgPtr ∗
          place_pts X86_64 env (hwPlace msgPtr) (.own 1) (.Int 72) hwU8Ty ∗
          output_is .Stdout helloWorldExpectedStdout ∗ output_is .Stderr "" }} := by
  iintro ⟨HretU, Hdead, HmsgPts, Hout, Herr⟩
  dsimp only [mkHwThread]
  iapply (iwp_stepLang_terminator_singleton SpawnOblig helloWorldTermPost tid
    (mkHwFrame hwBb0 2 (mkHwLocs2 retPtr msgPtr)) .Enabled [] env hwBb0Block rfl rfl _
    (iprop(place_pts_uninit X86_64 env (hwPlace retPtr) (.own 1) unitTy ∗
      hwMsgDeadRes env msgId msgPtr ∗
      place_pts X86_64 env (hwPlace msgPtr) (.own 1) (.Int 72) hwU8Ty ∗
      output_is .Stdout "" ∗ output_is .Stderr "")) ?_)
  · iintro ⟨HretU', Hdead', HmsgP', Hout', Herr'⟩
    dsimp only [hwBb0Block]
    iapply (iwp_evalTerminator_intrinsic hw_widePtrWf SpawnOblig helloWorldTermPost tid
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
    ihave HplF := hw_iwp_frame_emp (iwp_evalPlace_local SpawnOblig NoErrPost tid (Ms := ⊤)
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
    iapply wpi_wand $$ HplF
    iintro %res1 ⟨%hp, HretU''', Hdead''', HmsgP''', Hout''', Herr'''⟩
    rcases res1 with ⟨⟨ret_p, ret_ty⟩, th1⟩
    injection hp with hpt hth1; injection hpt with hp_eq hty_eq; subst hp_eq hty_eq hth1
    rw [hw_tail_map_eq]; dsimp only; rw [mapStateM_cons_eq]
    iapply (wpi_lang_noErr_bind SpawnOblig NoErrPost tid ⊤ ⊤ ⊤)
    ihave Hld := (iwp_evalValue_load_local_noSafePtrs SpawnOblig NoErrPost tid
      { stack := [mkHwFrame hwBb0 2 (mkHwLocs2 retPtr msgPtr)], state := .Enabled, unwind_payloads := [] } env
      (mkHwFrame hwBb0 2 (mkHwLocs2 retPtr msgPtr)) hwMsgLoc hwU8Ty msgPtr (.own 1) (.Int 72)
      rfl rfl rfl (hw_u8Ty_wf_any env.prog) (by unfold hwU8Ty Ty.hasNoSafePtrs; rfl) :
      place_pts X86_64 env (hwPlace msgPtr) (.own 1) (.Int 72) hwU8Ty ⊢ _) $$ HmsgP'''
    ihave HldF := hw_iwp_frame_r
      (iprop(place_pts_uninit X86_64 env (hwPlace retPtr) (.own 1) unitTy ∗
        hwMsgDeadRes env msgId msgPtr ∗ output_is .Stdout "" ∗ output_is .Stderr ""))
      $$ [HretU''' Hdead''' Hout''' Herr''' Hld]
    · isplitr [Hld]
      · isplitl [HretU''']; · iexact HretU'''
        isplitl [Hdead''']; · iexact Hdead'''
        isplitl [Hout''']; · iexact Hout'''
        iexact Herr'''
      · iexact Hld
    iapply wpi_wand $$ HldF
    iintro %res2 ⟨⟨%hv0, HmsgP4⟩, HretU4, Hdead4, Hout4, Herr4⟩
    rcases res2 with ⟨⟨v0, ty0⟩, th1'⟩
    injection hv0 with hvt0 hth1'; injection hvt0 with hv0_eq hty0_eq; subst hv0_eq hty0_eq hth1'
    iapply (wpi_lang_noErr_bind SpawnOblig NoErrPost tid ⊤ ⊤ ⊤)
    ihave HrestF := iwp_mapStateM_constInts SpawnOblig tid (Ms := ⊤)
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
    iapply wpi_wand $$ HrestF
    iintro %res3 ⟨%hvs, HretU5, Hdead5, HmsgP5, Hout5, Herr5⟩
    rcases res3 with ⟨vs, th2⟩
    rw [embedLangStep_pure]
    iapply wpi_pure
    injection hvs with hvs_eq hth2; subst hvs_eq hth2; dsimp only
    have hpr := iwp_evalIntrinsic_printStdout SpawnOblig NoErrPost tid (Ms := ⊤)
      { stack := [mkHwFrame hwBb0 2 (mkHwLocs2 retPtr msgPtr)], state := .Enabled, unwind_payloads := [] } env
      ((.Int 72, hwU8Ty) :: hwTailInts.map fun c => (Value.Int c, hwU8Ty))
      (by intro p hp
          cases hp with
          | head => left; exact ⟨72, rfl⟩
          | tail _ h => obtain ⟨c, _, hc⟩ := List.mem_map.mp h; left; exact ⟨c, congrArg Prod.fst hc.symm⟩)
      ""
    rw [hstdout, show ("" ++ evalPrintOutput ((.Int 72, hwU8Ty) :: hwTailInts.map fun c => (Value.Int c, hwU8Ty))) =
      helloWorldExpectedStdout from by decide] at hpr
    ihave Hpr := hpr $$ Hout5
    ihave HprF := hw_iwp_frame_r
      (iprop(place_pts_uninit X86_64 env (hwPlace retPtr) (.own 1) unitTy ∗
        hwMsgDeadRes env msgId msgPtr ∗
        place_pts X86_64 env (hwPlace msgPtr) (.own 1) (.Int 72) hwU8Ty ∗
        output_is .Stderr "")) $$ [HretU5 Hdead5 HmsgP5 Herr5 Hpr]
    · isplitr [Hpr]
      · isplitl [HretU5]; · iexact HretU5
        isplitl [Hdead5]; · iexact Hdead5
        isplitl [HmsgP5]; · iexact HmsgP5
        iexact Herr5
      · iexact Hpr
    iapply wpi_wand $$ HprF
    iintro %res4 ⟨⟨%hpr, Hout6⟩, HretU6, Hdead6, HmsgP6, Herr6⟩
    rcases res4 with ⟨val_res, th3⟩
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
    {hlc : HasLC} {GF : BundledGFunctors}
    [InvGS_gen hlc GF] [BasicMemGS X86_64 GF] [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF]
    (SpawnOblig : ThreadId → Thread (BasicMem X86_64) → IProp GF) (tid : ThreadId)
    (env : GlobalEnv (BasicMem X86_64)) (retPtr msgPtr : HwPtr) (msgId : AllocId) :
    hwMsgDeadRes env msgId msgPtr ∗
      place_pts X86_64 env (hwPlace msgPtr) (.own 1) (.Int 72) hwU8Ty ∗
      output_is .Stdout helloWorldExpectedStdout ∗ output_is .Stderr "" ⊢
      WPi (embedLangStep tid ((mkHwThread hwBb1 0 (mkHwLocs2 retPtr msgPtr)).stepLang env).run) @>
        langH X86_64 SpawnOblig helloWorldTermPost; ⊤
        {{ t', ⌜t' = mkHwThread hwBb1 1 (mkHwLocs1 retPtr)⌝ ∗
          output_is .Stdout helloWorldExpectedStdout ∗ output_is .Stderr "" }} := by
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
  iapply (iwp_stepLang_stmt_singleton SpawnOblig helloWorldTermPost tid
    (mkHwFrame hwBb1 0 (mkHwLocs2 retPtr msgPtr)) .Enabled [] env hwBb1Block (.StorageDead hwMsgLoc)
    rfl rfl rfl _
    (iprop((alloc_info (T := X86_64) msgId .Stack msgPtr.addr hwSz1 hwAl1 ∗
      alloc_alive (T := X86_64) msgId .Stack hwSz1 (.own 1) ∗
      alloc_slice_pts (T := X86_64) msgId ⟨0⟩ (.own 1) bs) ∗
      output_is .Stdout helloWorldExpectedStdout ∗ output_is .Stderr "")) ?_)
  · iintro ⟨Hres, Hout', Herr'⟩
    ihave Hsd := iwp_evalStatement_storageDead SpawnOblig NoErrPost tid (Ms := ⊤)
      { stack := [mkHwFrame hwBb1 0 (mkHwLocs2 retPtr msgPtr)], state := .Enabled, unwind_payloads := [] }
      env [] (mkHwFrame hwBb1 0 (mkHwLocs2 retPtr msgPtr))
      hwMsgLoc hwU8Ty hwSz1 hwAl1 msgPtr (mkHwLocs1 retPtr) msgId bs
      rfl rfl rfl rfl hprov hlen $$ Hres
    ihave HsdF := hw_iwp_frame_r
      (iprop(output_is .Stdout helloWorldExpectedStdout ∗ output_is .Stderr "")) $$ [Hout' Herr' Hsd]
    · isplitr [Hsd]
      · isplitl [Hout']; · iexact Hout'
        iexact Herr'
      · iexact Hsd
    iapply wpi_wand $$ HsdF
    iintro %th1 ⟨%hth1, Hout'', Herr''⟩; subst hth1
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
    {hlc : HasLC} {GF : BundledGFunctors}
    [InvGS_gen hlc GF] [BasicMemGS X86_64 GF] [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF]
    (env : GlobalEnv (BasicMem X86_64)) (t : Thread (BasicMem X86_64)) :
    WPi (embedLangStep 0 (t.stepLang env).run) @>
      langH X86_64 (threadWP env (helloWorldTermPost (GF := GF))) (helloWorldTermPost (GF := GF)); ⊤
      {{ t', ⌜t'.state = .Enabled⌝ ∗ threadWP env (helloWorldTermPost (GF := GF)) 0 t' }} ⊢
      threadWP env (helloWorldTermPost (GF := GF)) 0 t := by
  iintro H
  iapply threadWP_step
  inext
  iapply wpi_wand $$ H
  iintro %t' ⟨%hst, Hnext⟩
  rw [hst]; iexact Hnext

private theorem hw_iwp_step_4
    {hlc : HasLC} {GF : BundledGFunctors}
    [InvGS_gen hlc GF] [BasicMemGS X86_64 GF] [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF]
    (env : GlobalEnv (BasicMem X86_64)) (retPtr : HwPtr) :
    output_is .Stdout helloWorldExpectedStdout ∗ output_is .Stderr "" ⊢
      threadWP env (helloWorldTermPost (GF := GF)) 0 (mkHwThread hwBb1 1 (mkHwLocs1 retPtr)) := by
  iintro ⟨Hout, Herr⟩
  iapply hw_thread_steps_fold_lang
  dsimp only [mkHwThread]
  iapply (iwp_stepLang_terminator_singleton (threadWP env (helloWorldTermPost (GF := GF))) helloWorldTermPost 0
    (mkHwFrame hwBb1 1 (mkHwLocs1 retPtr)) .Enabled [] env hwBb1Block rfl rfl _
    (iprop(output_is .Stdout helloWorldExpectedStdout ∗ output_is .Stderr "")) ?_)
  · iintro ⟨Hout', Herr'⟩
    dsimp only [hwBb1Block]
    unfold Thread.evalTerminatorLang; dsimp only
    iapply (wpi_lang_noErr_bind (threadWP env (helloWorldTermPost (GF := GF))) helloWorldTermPost 0 ⊤ ⊤ ⊤)
    ihave HplF := hw_iwp_frame_emp (iwp_evalPlace_local (threadWP env (helloWorldTermPost (GF := GF))) NoErrPost 0 (Ms := ⊤)
      { stack := [mkHwFrame hwBb1 1 (mkHwLocs1 retPtr)], state := .Enabled, unwind_payloads := [] }
      env hwRetLoc (mkHwFrame hwBb1 1 (mkHwLocs1 retPtr)) unitTy retPtr rfl rfl rfl)
      (iprop(output_is .Stdout helloWorldExpectedStdout ∗ output_is .Stderr "")) $$ [Hout' Herr']
    · isplitl [Hout']; · iexact Hout'
      iexact Herr'
    iapply wpi_wand $$ HplF
    iintro %res1 ⟨%hp, Hout'', Herr''⟩
    rcases res1 with ⟨⟨p, ty⟩, th1⟩
    injection hp with hpt hth1; injection hpt with hp_eq hty_eq; subst hp_eq hty_eq hth1
    have hnil_bind : ∀ (f : SpecList (Value (BasicProvenance Unit) × Ty) × Thread (BasicMem X86_64) →
        LangStepM (BasicMem X86_64) (Thread (BasicMem X86_64))),
        ((SpecList.mapStateM ([] : List ValueExpr)
          { stack := [mkHwFrame hwBb1 1 (mkHwLocs1 retPtr)], state := .Enabled, unwind_payloads := [] }
          fun arg th => th.evalValueLang env arg) >>= f).run =
        (f ([], { stack := [mkHwFrame hwBb1 1 (mkHwLocs1 retPtr)], state := .Enabled, unwind_payloads := [] })).run :=
      fun _ => rfl
    rw [hnil_bind, embedLangStep_bind]
    iapply (wpi_bind (A := Value (BasicProvenance Unit) × Thread (BasicMem X86_64)))
    iapply (iwp_evalIntrinsic_exit (threadWP env (helloWorldTermPost (GF := GF))) helloWorldTermPost 0 _ env [] unitTy _)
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
    {hlc : HasLC} {GF : BundledGFunctors}
    [InvGS_gen hlc GF] [BasicMemGS X86_64 GF] [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF]
    (env : GlobalEnv (BasicMem X86_64)) (hstdout : env.stdout = .Stdout)
    (retPtr : HwPtr) :
    place_pts_uninit X86_64 env (hwPlace retPtr) (.own 1) unitTy ∗
      output_is .Stdout "" ∗ output_is .Stderr "" ⊢
      threadWP env (helloWorldTermPost (GF := GF)) 0 (mkHwThread hwBb0 0 (mkHwLocs1 retPtr)) := by
  iintro ⟨HretU, Hout, Herr⟩
  iapply hw_thread_steps_fold_lang
  ihave H0 := hw_iwp_step_0 (threadWP env (helloWorldTermPost (GF := GF))) 0 env retPtr $$ [HretU Hout Herr]
  · isplitl [HretU]; · iexact HretU
    isplitl [Hout]; · iexact Hout
    iexact Herr
  iapply wpi_wand $$ H0
  iintro %t1 ⟨%msgPtr, %msgId, %ht1, HretU, Hdead, HmsgU, Hout, Herr⟩; subst ht1
  isplitr; · ipureintro; rfl
  iapply hw_thread_steps_fold_lang
  ihave H1 := hw_iwp_step_1 (threadWP env (helloWorldTermPost (GF := GF))) 0 env retPtr msgPtr msgId $$ [HretU Hdead HmsgU Hout Herr]
  · isplitl [HretU]; · iexact HretU
    isplitl [Hdead]; · iexact Hdead
    isplitl [HmsgU]; · iexact HmsgU
    isplitl [Hout]; · iexact Hout
    iexact Herr
  iapply wpi_wand $$ H1
  iintro %t2 ⟨%ht2, HretU, Hdead, HmsgP, Hout, Herr⟩; subst ht2
  isplitr; · ipureintro; rfl
  iapply hw_thread_steps_fold_lang
  ihave H2 := hw_iwp_step_2 (threadWP env (helloWorldTermPost (GF := GF))) 0 env hstdout retPtr msgPtr msgId $$ [HretU Hdead HmsgP Hout Herr]
  · isplitl [HretU]; · iexact HretU
    isplitl [Hdead]; · iexact Hdead
    isplitl [HmsgP]; · iexact HmsgP
    isplitl [Hout]; · iexact Hout
    iexact Herr
  iapply wpi_wand $$ H2
  iintro %t3 ⟨%ht3, Hdead, HmsgP, Hout, Herr⟩; subst ht3
  isplitr; · ipureintro; rfl
  iapply hw_thread_steps_fold_lang
  ihave H3 := hw_iwp_step_3 (threadWP env (helloWorldTermPost (GF := GF))) 0 env retPtr msgPtr msgId $$ [Hdead HmsgP Hout Herr]
  · isplitl [Hdead]; · iexact Hdead
    isplitl [HmsgP]; · iexact HmsgP
    isplitl [Hout]; · iexact Hout
    iexact Herr
  iapply wpi_wand $$ H3
  iintro %t4 ⟨%ht4, Hout, Herr⟩; subst ht4
  isplitr; · ipureintro; rfl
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
    (fun [InvGS MiniRustParGF] [OutputGS MiniRustParGF] => helloWorldTermPost)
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
      have hunfold : prog_init_resources (GF := MiniRustParGF) X86_64 m₀.toGlobalEnv ret_ty retPtr retId ⊢
          place_pts_uninit X86_64 m₀.toGlobalEnv (hwPlace retPtr) (.own 1) ret_ty := by
        unfold prog_init_resources; iintro ⟨_, _, HretU, _⟩; iexact HretU
      ihave HretU := hunfold $$ Hres
      iapply (hw_thread_steps m₀.toGlobalEnv hpost.stdout_eq retPtr)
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