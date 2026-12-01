import MiniRust.Iris.ParAdequacy
import MiniRust.Iris.PlaceAlgebra
import MiniRust.Iris.PlaceAlgebraSum
import MiniRust.Iris.EnumUnionWP
import MiniRust.Iris.ExprWP
import MiniRust.Iris.IntrinsicWP
import MiniRust.Iris.CfgWP
import MiniRust.RunSoundness

/-!
# End-to-End Showcase 2: Enum (`Downcast` / `GetDiscriminant` / `SetDiscriminant`) + Union (`MaybeUninit`)

End-to-end Milestone 7B showcase verifying `enumUnionProg` via `minirust_iris_par_verify_io_step_gen`:

1. **`MaybeUninit<i32>`-style `.Union`** (`euMaybeUninitTy`, size 4, align 4, chunk `[0, 4)`,
   field `0` = `i32`, field `1` = `unitTy`):
   - Initializes a union local via `ValueExpr.Union` (`iwp_evalValue_union_maybeUninit`),
   - Writes `42 : i32` into field `0` via `PlaceExpr.Field` (`iwp_evalPlace_field_union`) and
     `PlaceAlgebraSum` (`place_pts_maybeUninit_to_uninit_field`, `place_pts_maybeUninit_of_field`),
   - Loads `42` back from field `0` via `PlaceExpr.Field` (`iwp_evalPlace_field_union`) and
     `PlaceAlgebraSum.place_pts_maybeUninit_to_field`.
2. **`Option<i32>`-style `.Enum`** (`euOptionI32Ty`, size 8, align 4, discriminant `u32`,
   variant `0` = `None`, variant `1` = `Some(i32)` with payload at offset `4`):
   - Brings the enum local live (`StorageLive`),
   - Projects variant `1` via `PlaceExpr.Downcast` (`iwp_evalPlace_downcast`) and writes `42`
     into the payload field,
   - Writes tag `1` via `Statement.SetDiscriminant` (`iwp_evalStatement_setDiscriminant_recombine`),
   - Reads the discriminant via `ValueExpr.GetDiscriminant` (`iwp_evalValue_getDiscriminant`) and
     asserts `discr == 1` via `BinOp.Rel .Eq` + `Intrinsic.Assume` (`iwp_evalIntrinsic_assume_bool`),
   - Projects variant `1` again via `PlaceExpr.Downcast` (`iwp_evalPlace_downcast` +
     `PlaceAlgebraSum.place_pts_enum_downcast_read`), loads `42`, asserts `payload == 42` via
     `Intrinsic.Assume`, prints `"42\n"`, cleans up all non-return locals (`StorageDead`), and exits.
3. Proves the closed end-to-end theorem `enumUnionProg_safe_io` via
   `minirust_iris_par_verify_io_step_gen` and `enumUnionProg_exec_prints_42` via `RunSoundness`.
-/

open _root_.Iris _root_.Iris.BI _root_.Iris.ProofMode _root_.Iris.Algebra
open _root_.Iris.Std Specr MiniRust

namespace MiniRust.Iris

/-! ## Section 1: Concrete `MaybeUninit<i32>` & `Option<i32>` Types and `enumUnionProg` -/

section EnumUnionProgram

def euMainName : FnName := ⟨⟨0⟩⟩

def euI32Int : IntType := ⟨.Signed, Size.fromBytesConst 4⟩
def euU32Int : IntType := ⟨.Unsigned, Size.fromBytesConst 4⟩

def euI32Ty : Ty := .Int euI32Int
def euU32Ty : Ty := .Int euU32Int

def euSz4 : Size := Size.fromBytesConst 4
def euSz8 : Size := Size.fromBytesConst 8
def euAl4 : Align := ⟨2⟩

/-- `MaybeUninit<i32>`-style union: size 4, align 4, full chunk `[0, 4)`,
field `0` = `i32` at offset 0 and field `1` = `unitTy` at offset 0. -/
def euMaybeUninitTy : Ty :=
  .Union [(Size.ZERO, euI32Ty), (Size.ZERO, unitTy)] [(Size.ZERO, euSz4)] euSz4 euAl4

/-- Variant `0` (`None`) payload type: 8-byte empty tuple so variant size equals enum size. -/
def euNoneTy : Ty := .Tuple [] ⟨euSz8, Align.ONE, none⟩ none

/-- Variant `1` (`Some(i32)`) payload type: `i32` at offset `4` inside an 8-byte aligned tuple. -/
def euSomeTy : Ty := .Tuple [(⟨4⟩, euI32Ty)] ⟨euSz8, euAl4, none⟩ none

/-- `Option<i32>`-style enum variants: `0 ↦ None` (tag `0` at offset 0) and
`1 ↦ Some(i32)` (tag `1` at offset 0, payload `i32` at offset 4). -/
def euOptionVariants : SpecMap Int Variant :=
  { entries := [
      (0, ⟨euNoneTy, { entries := [(Size.ZERO, (euU32Int, 0))] }⟩),
      (1, ⟨euSomeTy, { entries := [(Size.ZERO, (euU32Int, 1))] }⟩)
    ] }

def euOptionDiscr : Discriminator :=
  .Branch Size.ZERO euU32Int .Invalid { entries := [((0, 1), .Known 0), ((1, 2), .Known 1)] }

/-- `Option<i32>`-style enum type: size 8, align 4, `u32` discriminant at offset 0. -/
def euOptionI32Ty : Ty :=
  .Enum euOptionVariants euU32Int euOptionDiscr euSz8 euAl4

def euRet : LocalName := ⟨⟨0⟩⟩
def euMu : LocalName := ⟨⟨1⟩⟩
def euOpt : LocalName := ⟨⟨2⟩⟩
def euTmp : LocalName := ⟨⟨3⟩⟩
def euDiscr : LocalName := ⟨⟨4⟩⟩
def euCond : LocalName := ⟨⟨5⟩⟩

def euBb (n : UInt32) : BbName := ⟨⟨n⟩⟩

def euBb0Block : BasicBlock := {
  statements := [
    .StorageLive euMu,
    .Assign (.Local euMu) (.Union 0 (.Constant (.Int 0) euI32Ty) euMaybeUninitTy),
    .Assign (.Field (.Local euMu) 0) (.Constant (.Int 42) euI32Ty),
    .StorageLive euTmp,
    .Assign (.Local euTmp) (.Load (.Field (.Local euMu) 0)),
    .StorageLive euOpt,
    .Assign (.Field (.Downcast (.Local euOpt) 1) 0) (.Load (.Local euTmp)),
    .SetDiscriminant (.Local euOpt) 1,
    .StorageLive euDiscr,
    .Assign (.Local euDiscr) (.GetDiscriminant (.Local euOpt)),
    .StorageLive euCond,
    .Assign (.Local euCond) (.BinOp (.Rel .Eq) (.Load (.Local euDiscr)) (.Constant (.Int 1) euU32Ty))
  ]
  terminator := .Intrinsic .Assume [.Load (.Local euCond)] (.Local euRet) (some (euBb 1))
  kind := .Regular
}

def euBb1Block : BasicBlock := {
  statements := [
    .Assign (.Local euTmp) (.Load (.Field (.Downcast (.Local euOpt) 1) 0)),
    .Assign (.Local euCond) (.BinOp (.Rel .Eq) (.Load (.Local euTmp)) (.Constant (.Int 42) euI32Ty))
  ]
  terminator := .Intrinsic .Assume [.Load (.Local euCond)] (.Local euRet) (some (euBb 2))
  kind := .Regular
}

def euBb2Block : BasicBlock := {
  statements := []
  terminator := .Intrinsic .PrintStdout [.Load (.Local euTmp)] (.Local euRet) (some (euBb 3))
  kind := .Regular
}

def euBb3Block : BasicBlock := {
  statements := [
    .StorageDead euCond,
    .StorageDead euDiscr,
    .StorageDead euOpt,
    .StorageDead euTmp,
    .StorageDead euMu
  ]
  terminator := .Intrinsic .Exit [] (.Local euRet) none
  kind := .Regular
}

def euMainFn : Function := {
  locals := { entries := [
    (euRet, unitTy),
    (euMu, euMaybeUninitTy),
    (euOpt, euOptionI32Ty),
    (euTmp, euI32Ty),
    (euDiscr, euU32Ty),
    (euCond, .Bool)
  ] }
  args := []
  ret := euRet
  calling_convention := .C
  blocks := { entries := [
    (euBb 0, euBb0Block),
    (euBb 1, euBb1Block),
    (euBb 2, euBb2Block),
    (euBb 3, euBb3Block)
  ] }
  start := euBb 0
  implicit_writes := false
}

def enumUnionProg : Program := {
  functions := { entries := [(euMainName, euMainFn)] }
  start := euMainName
  globals := { entries := [] }
  traits := { entries := [] }
  vtables := { entries := [] }
}

def enumUnionExpectedStdout : String := "42\n"

def enumUnionTermOk (info : TerminationInfo) (out err : String) : Prop :=
  match info with
  | .MachineStop | .MemoryLeak => out = enumUnionExpectedStdout ∧ err = ""
  | .Deadlock => True
  | _ => False

def enumUnionTermPost {GF : BundledGFunctors} [OutputGS GF] (info : TerminationInfo) : IProp GF :=
  match info with
  | .MachineStop | .MemoryLeak =>
    iprop(output_is .Stdout enumUnionExpectedStdout ∗ output_is .Stderr "")
  | .Deadlock => iprop(True)
  | _ => iprop(False)

theorem enumUnionTermPost_sound {hlc : HasLC} {GF : BundledGFunctors}
    [InvGS_gen hlc GF] [OutputGS GF]
    (info : TerminationInfo) (out err : String) :
    iprop(output_interp out err ∗ enumUnionTermPost info) ⊢@{IProp GF} |={⊤}=>
      ⌜enumUnionTermOk info out err⌝ := by
  cases info with
  | MachineStop | MemoryLeak =>
    unfold enumUnionTermPost enumUnionTermOk
    iintro ⟨Hauth, Hout, Herr⟩
    ihave %hout := output_agree .Stdout out err enumUnionExpectedStdout $$ Hauth Hout
    ihave %herr := output_agree .Stderr out err "" $$ Hauth Herr
    imodintro; ipureintro; exact ⟨hout.symm, herr.symm⟩
  | Deadlock =>
    unfold enumUnionTermPost enumUnionTermOk
    iintro _; imodintro; ipureintro; trivial
  | Ub _ | Abort | IllFormed _ =>
    unfold enumUnionTermPost
    iintro ⟨_, %Hf⟩; exfalso; exact Hf

theorem euMaybeUninitTy_wf (prog : Program) : euMaybeUninitTy.Wf X86_64 prog := by
  unfold Ty.Wf euMaybeUninitTy; cbv

theorem euOptionI32Ty_wf (prog : Program) : euOptionI32Ty.Wf X86_64 prog := by
  unfold Ty.Wf euOptionI32Ty; cbv

theorem enumUnionProg_wf : enumUnionProg.Wf X86_64 := by
  unfold Program.Wf; cbv

theorem enumUnionProg_initOk : enumUnionProg.InitOk X86_64 = true := by
  cbv

theorem enumUnionProg_noInt2Ptr : enumUnionProg.noInt2Ptr = true := by
  decide

#guard (enumUnionProg.checkWf X86_64 == .ok ()) && enumUnionProg.InitOk X86_64
#guard
  let r := runBasicProgramPure X86_64 enumUnionProg 0 500
  (r.outcome == .Terminated .MachineStop) &&
    (r.stdout == enumUnionExpectedStdout) && (r.stderr == "")

end EnumUnionProgram

/-! ## Section 2: Helper Lemmas for `MaybeUninit<i32>` & `Option<i32>` Proofs -/

section EnumUnionHelpers

private abbrev euPtr := ThinPointer (BasicProvenance Unit)
private abbrev euPlace (p : euPtr) : Place (BasicProvenance Unit) :=
  { ptr := p.widen none, aligned := true }

private def euOff4 (p : euPtr) : euPtr :=
  { addr := p.addr + 4, provenance := p.provenance }

private theorem eu_widePtrWf : Target.WidePtrWf X86_64 := by
  unfold Target.WidePtrWf IntType.align IntType.usizeTy; rfl

private theorem eu_step_fupd_intro {hlc : HasLC} {GF : BundledGFunctors} [InvGS_gen hlc GF]
    (P : IProp GF) : P ⊢ |={⊤,∅}=> ▷ |={∅,⊤}=> P := by
  iintro HP; iapply fupd_mask_intro; · simp
  iintro Hclose; imodintro; imod Hclose; imodintro; iexact HP

private theorem eu_par_step_fold
    [InvGS_gen .hasNoLC MiniRustParGF] [BasicMemGS X86_64 MiniRustParGF] [OutputGS MiniRustParGF]
    [ThreadStatusGS MiniRustParGF] [ParLockGS MiniRustParGF]
    (env : GlobalEnv (BasicMem X86_64)) (th : Thread (BasicMem X86_64)) :
    iwp_itree (lang_iHandler X86_64 (parConcHandler X86_64 env (enumUnionTermPost (GF := MiniRustParGF) .MemoryLeak)
        (enumUnionTermPost (GF := MiniRustParGF)) 0)
        (enumUnionTermPost (GF := MiniRustParGF) .MemoryLeak)) (enumUnionTermPost (GF := MiniRustParGF))
      (th.stepLang env).run
      (fun th' => iprop(|={⊤,∅}=> ▷ |={∅,⊤}=> (⌜th'.state = .Enabled⌝ ∗
        par_thread_steps env (basicMem_iHandler X86_64 (enumUnionTermPost (GF := MiniRustParGF) .MemoryLeak))
          (enumUnionTermPost (GF := MiniRustParGF)) 0 th'))) ⊢
      par_thread_steps env (basicMem_iHandler X86_64 (enumUnionTermPost (GF := MiniRustParGF) .MemoryLeak))
        (enumUnionTermPost (GF := MiniRustParGF)) 0 th :=
  par_thread_steps_fold_enabled env (enumUnionTermPost (GF := MiniRustParGF))
    (LeakPost := enumUnionTermPost (GF := MiniRustParGF) .MemoryLeak) 0 th

private theorem eu_iwp_wand_of {E : EffectSig} {α : Type} {hlc : HasLC} {GF : BundledGFunctors}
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

private theorem eu_iwp_wand_emp {E : EffectSig} {α : Type} {hlc : HasLC} {GF : BundledGFunctors}
    [InvGS_gen hlc GF] {H : iHandler E GF} {TermPost : TerminationInfo → IProp GF}
    {t : ITree E (Except TerminationInfo α)} {Φ Ψ : α → IProp GF}
    (ht : (emp : IProp GF) ⊢ iwp_itree H TermPost t Φ) :
    (∀ x, Φ x -∗ Ψ x) ⊢ iwp_itree H TermPost t Ψ := by
  iintro Hk
  iapply (eu_iwp_wand_of ht) $$ [] Hk
  itrivial

private theorem eu_mapStateM_nil {T : Type} [Target T]
    {hlc : HasLC} {GF : BundledGFunctors} [InvGS_gen hlc GF] [BasicMemGS T GF] [OutputGS GF]
    (H_conc : iHandler (ConcSig (BasicMem T)) GF) (TermPost : TerminationInfo → IProp GF)
    {LeakPost : IProp GF} (env : GlobalEnv (BasicMem T)) (th : Thread (BasicMem T))
    (Φ : SpecList (Value (BasicProvenance Unit) × Ty) × Thread (BasicMem T) → IProp GF) :
    Φ ([], th) ⊢
      iwp_itree (lang_iHandler T H_conc LeakPost) TermPost
        (SpecList.mapStateM [] th fun arg t => t.evalValueLang env arg).run Φ := by
  dsimp only [SpecList.mapStateM, ExceptT.run, ExceptT.mk, ITree.pure, Pure.pure, ExceptT.pure, iwp_itree]
  exact fupd_intro

private theorem eu_mapStateM_cons {T : Type} [Target T]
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

private theorem eu_unit_wf (prog : Program) : unitTy.Wf X86_64 prog := by
  unfold Ty.Wf unitTy Ty.checkWf; rfl
private theorem eu_i32_wf (prog : Program) : euI32Ty.Wf X86_64 prog := by
  unfold Ty.Wf euI32Ty euI32Int Ty.checkWf; rfl
private theorem eu_u32_wf (prog : Program) : euU32Ty.Wf X86_64 prog := by
  unfold Ty.Wf euU32Ty euU32Int Ty.checkWf; rfl
private theorem eu_bool_wf (prog : Program) : Ty.Bool.Wf X86_64 prog := by
  unfold Ty.Wf Ty.checkWf; rfl
private theorem eu_someTy_wf (prog : Program) : euSomeTy.Wf X86_64 prog := by
  unfold Ty.Wf euSomeTy; cbv

private theorem eu_i32_noSafe : euI32Ty.hasNoSafePtrs = true := by
  unfold euI32Ty Ty.hasNoSafePtrs; rfl
private theorem eu_u32_noSafe : euU32Ty.hasNoSafePtrs = true := by
  unfold euU32Ty Ty.hasNoSafePtrs; rfl
private theorem eu_bool_noSafe : Ty.Bool.hasNoSafePtrs = true := by
  unfold Ty.hasNoSafePtrs; rfl

private theorem eu_valValid_unit {GF : BundledGFunctors} [BasicMemGS X86_64 GF]
    (env : GlobalEnv (BasicMem X86_64)) :
    (emp : IProp GF) ⊢ val_valid X86_64 env unitValue unitTy := by
  iintro _; unfold val_valid unitValue unitTy tuple_fields_valid; ipureintro; exact ⟨rfl, trivial⟩

private theorem eu_valValid_i32 {GF : BundledGFunctors} [BasicMemGS X86_64 GF]
    (env : GlobalEnv (BasicMem X86_64)) (i : Int) (hi : euI32Int.canRepresent i = true) :
    (emp : IProp GF) ⊢ val_valid X86_64 env (.Int i) euI32Ty := by
  iintro _; unfold val_valid euI32Ty; ipureintro; exact hi

private theorem eu_valValid_u32 {GF : BundledGFunctors} [BasicMemGS X86_64 GF]
    (env : GlobalEnv (BasicMem X86_64)) (i : Int) (hi : euU32Int.canRepresent i = true) :
    (emp : IProp GF) ⊢ val_valid X86_64 env (.Int i) euU32Ty := by
  iintro _; unfold val_valid euU32Ty; ipureintro; exact hi

private theorem eu_valValid_bool {GF : BundledGFunctors} [BasicMemGS X86_64 GF]
    (env : GlobalEnv (BasicMem X86_64)) (b : Bool) :
    (emp : IProp GF) ⊢ val_valid X86_64 env (.Bool b) .Bool := by
  iintro _; unfold val_valid; ipureintro; trivial

private theorem eu_place_pts_to_uninit {GF : BundledGFunctors} [BasicMemGS X86_64 GF]
    (env : GlobalEnv (BasicMem X86_64)) (p : Place (BasicProvenance Unit))
    (dq : DFrac) (v : Value (BasicProvenance Unit)) (ty : Ty) :
    place_pts X86_64 env p dq v ty ⊢@{IProp GF} place_pts_uninit X86_64 env p dq ty := by
  unfold place_pts place_pts_uninit
  iintro ⟨%bs, _, Hraw, _⟩; iexists bs; iexact Hraw

private theorem eu_unit_uninit_to_pts {GF : BundledGFunctors} [BasicMemGS X86_64 GF]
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
  · iapply (eu_valValid_unit env); itrivial

private theorem eu_inbounds_of_add {addr k : Int} (hpos : addr > 0) (hk : 0 ≤ k)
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

private theorem eu_inbounds4_of_add8 {addr : Int} (hpos : addr > 0)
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

private theorem eu_al4_add4 {addr : Int} (hal : euAl4.isAligned addr = true) :
    euAl4.isAligned (addr + 4) = true := by
  have h4b : ({ log2 := 2 } : Align).bytes = 4 := rfl
  have hmod : addr % 4 = 0 := by
    change Int.emod addr 4 = 0; rw [← h4b]
    exact beq_iff_eq.mp (by simpa only [Align.isAligned, euAl4] using hal)
  have h4m : Int.emod (addr + 4) 4 = 0 := by
    change (addr + 4) % 4 = 0; rw [Int.add_emod, hmod]; decide
  simpa only [Align.isAligned, euAl4, h4b, beq_iff_eq] using h4m

private def euI32Bytes (n : UInt8) : List ByteVal :=
  [.Init n none, .Init 0 none, .Init 0 none, .Init 0 none]

private theorem eu_encode_i32_42 :
    euI32Ty.encode X86_64 (.Int 42) = ITree.ret (euI32Bytes 42) := by
  unfold Ty.encode euI32Ty euI32Int; rfl

private theorem eu_encode_some_42 :
    euSomeTy.encode X86_64 (.Tuple [.Int 42]) =
      ITree.ret (List.replicate 4 .Uninit ++ euI32Bytes 42) := by
  unfold euSomeTy euI32Ty euI32Int euSz8 euAl4 euI32Bytes
  cbv

private theorem eu_opt_split_init {GF : BundledGFunctors} [BasicMemGS X86_64 GF]
    (env : GlobalEnv (BasicMem X86_64)) (id : AllocId) (optPtr : euPtr)
    (hal : euAl4.isAligned optPtr.addr = true)
    (hprov : optPtr.provenance = some (id, ())) :
    alloc_info (T := X86_64) id .Stack optPtr.addr euSz8 euAl4 ∗
      alloc_alive (T := X86_64) id .Stack euSz8 (.own 1) ∗
      alloc_slice_pts (T := X86_64) id ⟨0⟩ (.own 1) (List.replicate euSz8.bytesNat .Uninit) ⊢@{IProp GF}
      place_meta X86_64 (euPlace optPtr) euOptionI32Ty id ⟨0⟩ ∗
      ptr_inbounds_alive X86_64 optPtr 8 (.own 1) ∗
      alloc_slice_pts (T := X86_64) id ⟨0⟩ (.own 1) (List.replicate 4 .Uninit) ∗
      place_pts_uninit X86_64 env (euPlace (euOff4 optPtr)) (.own 1) euI32Ty := by
  iintro ⟨#Hinfo, Halive, Hslice⟩
  have hrep : List.replicate euSz8.bytesNat (AbstractByte.Uninit : ByteVal) =
      List.replicate 4 .Uninit ++ List.replicate 4 .Uninit := by decide
  rw [hrep]
  icases (alloc_slice_pts_append id ⟨0⟩ (.own 1) (List.replicate 4 .Uninit)
    (List.replicate 4 .Uninit)).mp $$ Hslice with ⟨Hsl0, Hsl1⟩
  have hal4 := eu_al4_add4 hal
  have hsz8_b : euSz8.bytes = 8 := rfl
  isplitr
  · unfold place_meta
    iexists .Stack, optPtr.addr, euSz8, euAl4, euSz8, euAl4
    isplitr
    · ipureintro; refine ⟨rfl, ?_, ?_, rfl, rfl, hal⟩
      · simpa [ThinPointer.widen] using hprov
      · simp [ThinPointer.widen, Size.bytes]
    · iexact Hinfo
  isplitl [Halive]
  · unfold ptr_inbounds_alive
    simp only [show (8 : Int) ≠ 0 by decide, ↓reduceIte, show (8 : Int) > 0 by decide]
    iexists id, .Stack, optPtr.addr, euSz8, euAl4
    isplitr
    · ipureintro
      refine ⟨hprov, ?_, ?_⟩
      · simp
      · simp [hsz8_b]
    isplitr; · iexact Hinfo
    iexact Halive
  isplitl [Hsl0]; · iexact Hsl0
  · unfold place_pts_uninit place_pts_raw euPlace euOff4
    iexists (List.replicate 4 .Uninit)
    iexists id, .Stack, optPtr.addr, euSz8, euAl4, ⟨4⟩, euSz4, euAl4
    isplitr
    · ipureintro; refine ⟨rfl, ?_, ?_, rfl, rfl, hal4, by decide⟩
      · simpa [ThinPointer.widen] using hprov
      · simp only [Size.bytes, ThinPointer.widen]; rw [Int.add_comm optPtr.addr 4, Int.add_sub_cancel]; rfl
    isplitr; · iexact Hinfo
    rw [show (⟨4⟩ : Offset) = ⟨({ raw := 0 } : Offset).bytesNat +
        (List.replicate 4 (AbstractByte.Uninit : ByteVal)).length⟩ by decide]
    iexact Hsl1

private theorem eu_opt_payload_to_slices {GF : BundledGFunctors} [BasicMemGS X86_64 GF]
    (env : GlobalEnv (BasicMem X86_64)) (id : AllocId) (optPtr : euPtr)
    (hprov : optPtr.provenance = some (id, ())) :
    alloc_info (T := X86_64) id .Stack optPtr.addr euSz8 euAl4 ∗
      place_pts X86_64 env (euPlace (euOff4 optPtr)) (.own 1) (.Int 42) euI32Ty ⊢@{IProp GF}
      ∃ bytes0 : List ByteVal,
        ⌜euSomeTy.encode X86_64 (.Tuple [.Int 42]) = ITree.ret bytes0⌝ ∗
        val_valid X86_64 env (.Tuple [.Int 42]) euSomeTy ∗
        ([∗list] g ∈ complementGaps euSz8 (taggerIntervals { entries := [(Size.ZERO, (euU32Int, 1))] }),
          alloc_slice_pts (T := X86_64) id ⟨({ raw := 0 } : Offset).bytesNat + g.1.bytesNat⟩ (.own 1)
            (subsliceBytes bytes0 g.1.bytesNat g.2.bytesNat)) := by
  iintro ⟨#Hinfo, Hpts⟩
  unfold place_pts place_pts_raw
  icases Hpts with ⟨%bs, %hbs_enc, ⟨%id', %kind', %ba', %asz', %aal', %off', %sz', %al',
    ⟨_, %hprov', %hoff', _, _, _, _⟩, #Hinfo', Hsl⟩, #Hval⟩
  have hid : id' = id := by
    have h1 : (some (id', ()) : Option (AllocId × Unit)) = some (id, ()) := by
      simpa [euOff4, ThinPointer.widen] using hprov'.symm.trans hprov
    exact (Prod.mk.inj (Option.some.inj h1)).1
  subst id'
  icases (alloc_info_agree id .Stack kind' optPtr.addr ba' euSz8 asz' euAl4 aal') $$ Hinfo Hinfo' with
    ⟨%hk, %hb, %hasz, %haal⟩
  subst hk hb hasz haal
  have hoff4 : off' = ⟨4⟩ := by
    cases off' with | mk ob =>
    simp only [Size.bytes, euOff4, ThinPointer.widen] at hoff'
    rw [Int.add_comm optPtr.addr 4, Int.add_sub_cancel] at hoff'
    have hobn : ob = 4 := Int.ofNat.inj hoff'
    subst hobn; rfl
  subst hoff4
  have hbs_eq : bs = euI32Bytes 42 := by
    exact ITree.ret.inj (hbs_enc.symm.trans eu_encode_i32_42)
  subst hbs_eq
  let bytes0 := List.replicate 4 (AbstractByte.Uninit : ByteVal) ++ euI32Bytes 42
  iexists bytes0
  isplitr; · ipureintro; exact eu_encode_some_42
  isplitr
  · iapply (show (emp : IProp GF) ⊢@{IProp GF}
        val_valid X86_64 env (.Tuple [.Int 42]) euSomeTy from by
      unfold val_valid euSomeTy tuple_fields_valid
      dsimp only
      iintro _
      isplitr; · ipureintro; rfl
      isplitr; · iapply (eu_valValid_i32 env 42 (by decide)); itrivial
      unfold tuple_fields_valid; itrivial)
    itrivial
  have hgaps_eq : complementGaps euSz8 (taggerIntervals { entries := [(Size.ZERO, (euU32Int, 1))] }) =
      [(Size.ZERO, Size.ZERO), (⟨4⟩, euSz4)] := by
    unfold taggerIntervals complementGaps sortIntervals
    rfl
  rw [hgaps_eq]
  iapply (BigSepL.bigSepL_cons (PROP := IProp GF)).mpr
  isplitr
  · rw [show (subsliceBytes bytes0 Size.ZERO.bytesNat Size.ZERO.bytesNat) = [] by rfl]
    unfold alloc_slice_pts
    itrivial
  iapply (BigSepL.bigSepL_cons (PROP := IProp GF)).mpr
  isplitl [Hsl]
  · rw [show (subsliceBytes bytes0 ({ raw := 4 } : Offset).bytesNat euSz4.bytesNat) = euI32Bytes 42 by rfl]
    rw [show (⟨({ raw := 0 } : Offset).bytesNat + ({ raw := 4 } : Offset).bytesNat⟩ : Offset) = ⟨4⟩ by rfl]
    iexact Hsl
  rw [(BigSepL.bigSepL_nil (PROP := IProp GF)).to_eq]; itrivial

private theorem eu_enum_some_acc_payload {GF : BundledGFunctors} [BasicMemGS X86_64 GF]
    (env : GlobalEnv (BasicMem X86_64)) (optPtr : euPtr)
    (hal : euAl4.isAligned optPtr.addr = true) :
    place_pts X86_64 env (euPlace optPtr) (.own 1) (.Variant 1 (.Tuple [.Int 42])) euOptionI32Ty ⊢@{IProp GF}
      place_pts X86_64 env (euPlace (euOff4 optPtr)) (.own 1) (.Int 42) euI32Ty ∗
      (place_pts X86_64 env (euPlace (euOff4 optPtr)) (.own 1) (.Int 42) euI32Ty -∗
        place_pts X86_64 env (euPlace optPtr) (.own 1) (.Variant 1 (.Tuple [.Int 42])) euOptionI32Ty) := by
  have hwf := euOptionI32Ty_wf env.prog
  let var1 : Variant := ⟨euSomeTy, { entries := [(Size.ZERO, (euU32Int, 1))] }⟩
  have hget1 : euOptionVariants.get 1 = some var1 := rfl
  have hal4 := eu_al4_add4 hal
  dsimp only [euOptionI32Ty]
  iintro Hpts
  icases (place_pts_enum_to_raw_tagger X86_64 env (euPlace optPtr) (.own 1)
      1 (.Tuple [.Int 42]) euOptionVariants euU32Int euOptionDiscr euSz8 euAl4 var1 hwf hget1) $$ Hpts with
    ⟨%id, %off, %bs, %bytes0, %var_al,
     ⟨_, _, %henc0, _, _, _, _, _, %hgaps⟩, #Hm, _, Htags, Hgaps, Hclose⟩
  have hb0_eq : bytes0 = List.replicate 4 .Uninit ++ euI32Bytes 42 :=
    ITree.ret.inj (henc0.symm.trans eu_encode_some_42)
  subst hb0_eq
  icases (show place_meta X86_64 (euPlace optPtr) (.Enum euOptionVariants euU32Int euOptionDiscr euSz8 euAl4) id off ⊢@{IProp GF}
      ∃ kind ba asz aal,
        ⌜optPtr.provenance = some (id, ()) ∧ off.bytes = optPtr.addr - ba⌝ ∗
        alloc_info (T := X86_64) id kind ba asz aal from by
      unfold place_meta
      iintro ⟨%k, %b, %s, %a, %szm, %alm, %hp, #Hi⟩
      iexists k, b, s, a
      isplitr
      · ipureintro
        exact ⟨by simpa [ThinPointer.widen] using hp.2.1, by simpa [ThinPointer.widen] using hp.2.2.1⟩
      · iexact Hi) $$ Hm with ⟨%kind, %ba, %asz, %aal, ⟨%hprov, %hoff⟩, #Hinfo⟩
  have hoff_add : ({ raw := off.bytesNat + 4 } : Offset).bytes = (euOff4 optPtr).addr - ba := by
    simp [Size.bytes, Size.bytesNat, euOff4] at hoff ⊢; omega
  have hgaps_eq : complementGaps euSz8 (taggerIntervals var1.tagger) =
      [(Size.ZERO, Size.ZERO), (⟨4⟩, euSz4)] := by
    unfold var1 taggerIntervals complementGaps sortIntervals; rfl
  have hrew : (([∗list] g ∈ complementGaps euSz8 (taggerIntervals var1.tagger),
        alloc_slice_pts (T := X86_64) id ⟨off.bytesNat + g.1.bytesNat⟩ (.own 1)
          (subsliceBytes bs g.1.bytesNat g.2.bytesNat)) : IProp GF) =
      ([∗list] g ∈ [(Size.ZERO, Size.ZERO), (⟨4⟩, euSz4)],
        alloc_slice_pts (T := X86_64) id ⟨off.bytesNat + g.1.bytesNat⟩ (.own 1)
          (subsliceBytes bs g.1.bytesNat g.2.bytesNat)) := by
    rw [hgaps_eq]
  ihave Hgaps' := (show ([∗list] g ∈ complementGaps euSz8 (taggerIntervals var1.tagger),
        alloc_slice_pts (T := X86_64) id ⟨off.bytesNat + g.1.bytesNat⟩ (.own 1)
          (subsliceBytes bs g.1.bytesNat g.2.bytesNat)) ⊢@{IProp GF}
      ([∗list] g ∈ [(Size.ZERO, Size.ZERO), (⟨4⟩, euSz4)],
        alloc_slice_pts (T := X86_64) id ⟨off.bytesNat + g.1.bytesNat⟩ (.own 1)
          (subsliceBytes bs g.1.bytesNat g.2.bytesNat)) from by rw [hgaps_eq]) $$ Hgaps
  icases (BigSepL.bigSepL_cons (PROP := IProp GF)).mp $$ Hgaps' with ⟨Hg0, Hg1_cons⟩
  icases (BigSepL.bigSepL_cons (PROP := IProp GF)).mp $$ Hg1_cons with ⟨Hg1, Hgnil⟩
  have hsub4_bs : subsliceBytes bs ({ raw := 4 } : Offset).bytesNat euSz4.bytesNat = euI32Bytes 42 := by
    have hmem : (({ raw := 4 } : Offset), euSz4) ∈ complementGaps euSz8 (taggerIntervals var1.tagger) := by
      rw [hgaps_eq]; simp
    exact (hgaps _ hmem).trans rfl
  isplitl [Hg1]
  · unfold place_pts place_pts_raw
    iexists (euI32Bytes 42)
    isplitr; · ipureintro; exact eu_encode_i32_42
    isplitl [Hg1]
    · iexists id, kind, ba, asz, aal, ⟨off.bytesNat + 4⟩, euSz4, euAl4
      isplitr
      · ipureintro; refine ⟨rfl, ?_, hoff_add, rfl, rfl, hal4, rfl⟩
        simpa [euOff4, ThinPointer.widen] using hprov
      isplitr; · iexact Hinfo
      dsimp only [Size.bytesNat]
      rw [← hsub4_bs]; dsimp only [Size.bytesNat]; iexact Hg1
    · iapply (eu_valValid_i32 env 42 (by decide)); itrivial
  · iintro Hpay
    unfold place_pts place_pts_raw
    icases Hpay with ⟨%bs', %henc', ⟨%id', %kind', %ba', %asz', %aal', %off', %sz', %al',
      ⟨_, %hprov', %hoff', _, _, _, _⟩, #Hinfo', Hsl'⟩, _⟩
    have hid : id' = id := by
      have h1 : (some (id', ()) : Option (AllocId × Unit)) = some (id, ()) := by
        simpa [euOff4, ThinPointer.widen] using hprov'.symm.trans hprov
      exact (Prod.mk.inj (Option.some.inj h1)).1
    subst id'
    icases (alloc_info_agree id kind kind' ba ba' asz asz' aal aal') $$ Hinfo Hinfo' with
      ⟨%hk, %hb, %hasz, %haal⟩
    subst hk hb hasz haal
    have hoff_eq : off' = ⟨off.bytesNat + 4⟩ := by
      cases off' with | mk ob =>
      simp only [Size.bytes, Size.bytesNat, ThinPointer.widen] at hoff_add hoff'
      have hobn : ob = off.bytesNat + 4 := Int.ofNat.inj (hoff'.trans hoff_add.symm)
      subst hobn; rfl
    subst hoff_eq
    have hbs'_eq : bs' = euI32Bytes 42 := ITree.ret.inj (henc'.symm.trans eu_encode_i32_42)
    subst hbs'_eq
    iapply Hclose $$ Htags
    rw [hgaps_eq]
    iapply (BigSepL.bigSepL_cons (PROP := IProp GF)).mpr
    isplitl [Hg0]; · iexact Hg0
    iapply (BigSepL.bigSepL_cons (PROP := IProp GF)).mpr
    isplitl [Hsl']; · rw [hsub4_bs]; dsimp only [Size.bytesNat]; iexact Hsl'
    iexact Hgnil

private theorem eu_storageDead_of_place_pts_uninit
    {hlc : HasLC} {GF : BundledGFunctors} [InvGS_gen hlc GF] [BasicMemGS X86_64 GF] [OutputGS GF]
    (H_conc : iHandler (ConcSig (BasicMem X86_64)) GF)
    (TermPost : TerminationInfo → IProp GF) {LeakPost : IProp GF}
    (env : GlobalEnv (BasicMem X86_64)) (fr : StackFrame (BasicMem X86_64))
    (loc : LocalName) (ty : Ty) (ptr : euPtr)
    (locals' : SpecMap LocalName euPtr)
    (id : AllocId) (sz : Size) (al : Align)
    (hfty : fr.func.locals.indexAtM loc = .ret ty)
    (hlay : ty.layout? X86_64 = some (.Sized sz al))
    (hrem : fr.locals.remove loc = (some ptr, locals'))
    (hprov : ptr.provenance = some (id, ())) :
    alloc_info (T := X86_64) id .Stack ptr.addr sz al ∗
      alloc_alive (T := X86_64) id .Stack sz (.own 1) ∗
      place_pts_uninit X86_64 env (euPlace ptr) (.own 1) ty ⊢
      iwp_itree (lang_iHandler X86_64 H_conc LeakPost) TermPost
        (({ stack := [fr], state := .Enabled, unwind_payloads := [] } : Thread (BasicMem X86_64)).evalStatementLang env (.StorageDead loc)).run
        (fun th' => iprop(⌜th' = { stack := [{ fr with locals := locals' }], state := .Enabled, unwind_payloads := [] }⌝)) := by
  iintro ⟨#Hinfo, Halive, Hu⟩
  icases (show place_pts_uninit X86_64 env (euPlace ptr) (.own 1) ty ⊢@{IProp GF}
      iprop(∃ bs, place_pts_raw X86_64 env (euPlace ptr) (.own 1) bs ty) from by
      unfold place_pts_uninit; exact .rfl) $$ Hu with ⟨%bs, Hraw⟩
  icases (place_pts_raw_iff_meta X86_64 env (euPlace ptr) (.own 1) bs ty).mp $$ Hraw with
    ⟨%id', %off', %sz', %al', ⟨%hl', %hlen'⟩, #Hm', Hsl⟩
  icases (show place_meta X86_64 (euPlace ptr) ty id' off' ⊢@{IProp GF}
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

private theorem eu_storageDead_of_place_pts
    {hlc : HasLC} {GF : BundledGFunctors} [InvGS_gen hlc GF] [BasicMemGS X86_64 GF] [OutputGS GF]
    (H_conc : iHandler (ConcSig (BasicMem X86_64)) GF)
    (TermPost : TerminationInfo → IProp GF) {LeakPost : IProp GF}
    (env : GlobalEnv (BasicMem X86_64)) (fr : StackFrame (BasicMem X86_64))
    (loc : LocalName) (ty : Ty) (ptr : euPtr) (v : Value (BasicProvenance Unit))
    (locals' : SpecMap LocalName euPtr)
    (id : AllocId) (sz : Size) (al : Align)
    (hfty : fr.func.locals.indexAtM loc = .ret ty)
    (hlay : ty.layout? X86_64 = some (.Sized sz al))
    (hrem : fr.locals.remove loc = (some ptr, locals'))
    (hprov : ptr.provenance = some (id, ())) :
    alloc_info (T := X86_64) id .Stack ptr.addr sz al ∗
      alloc_alive (T := X86_64) id .Stack sz (.own 1) ∗
      place_pts X86_64 env (euPlace ptr) (.own 1) v ty ⊢
      iwp_itree (lang_iHandler X86_64 H_conc LeakPost) TermPost
        (({ stack := [fr], state := .Enabled, unwind_payloads := [] } : Thread (BasicMem X86_64)).evalStatementLang env (.StorageDead loc)).run
        (fun th' => iprop(⌜th' = { stack := [{ fr with locals := locals' }], state := .Enabled, unwind_payloads := [] }⌝)) := by
  iintro ⟨#Hinfo, Halive, Hpts⟩
  iapply (eu_storageDead_of_place_pts_uninit H_conc TermPost env fr loc ty ptr locals' id sz al hfty hlay hrem hprov)
  isplitr; · iexact Hinfo
  isplitl [Halive]; · iexact Halive
  iapply (eu_place_pts_to_uninit env) $$ Hpts

private theorem eu_ptr_inbounds_to_alive {GF : BundledGFunctors} [BasicMemGS X86_64 GF]
    (id : AllocId) (ptr : euPtr) (sz : Size) (al : Align)
    (hprov : ptr.provenance = some (id, ())) :
    alloc_info (T := X86_64) id .Stack ptr.addr sz al ∗
      ptr_inbounds_alive X86_64 ptr (8 : Int) (.own 1) ⊢@{IProp GF}
      alloc_alive (T := X86_64) id .Stack sz (.own 1) := by
  iintro ⟨#Hinfo, Hpib⟩
  icases (show ptr_inbounds_alive X86_64 ptr (8 : Int) (.own 1) ⊢@{IProp GF}
      ∃ id' kind' ba' asz' aal',
        ⌜ptr.provenance = some (id', ()) ∧ 0 ≤ ptr.addr - ba' ∧ ptr.addr - ba' + 8 ≤ asz'.bytes⌝ ∗
        alloc_info (T := X86_64) id' kind' ba' asz' aal' ∗
        alloc_alive (T := X86_64) id' kind' asz' (.own 1) from by
      unfold ptr_inbounds_alive
      simp only [show (8 : Int) ≠ 0 by decide, ↓reduceIte, show (8 : Int) > 0 by decide]
      exact .rfl) $$ Hpib with ⟨%id', %kind', %ba', %asz', %aal', ⟨%hp', _, _⟩, #Hinfo', Halive⟩
  have hid : id' = id := by
    rw [hprov] at hp'; cases hp'; rfl
  subst id'
  icases (alloc_info_agree id .Stack kind' ptr.addr ba' sz asz' al aal') $$ Hinfo Hinfo' with
    ⟨%hk, _, %hasz, _⟩
  subst hk hasz
  iexact Halive

private theorem eu_opt_pib_8_to_4 {GF : BundledGFunctors} [BasicMemGS X86_64 GF]
    (ptr : euPtr) (dq : DFrac) :
    ptr_inbounds_alive X86_64 ptr (8 : Int) dq ⊢@{IProp GF}
      ptr_inbounds_alive X86_64 ptr (4 : Int) dq ∗
      (ptr_inbounds_alive X86_64 ptr (4 : Int) dq -∗
        ptr_inbounds_alive X86_64 ptr (8 : Int) dq) := by
  unfold ptr_inbounds_alive
  simp only [show (8 : Int) ≠ 0 by decide, ↓reduceIte, show (8 : Int) > 0 by decide,
    show (4 : Int) ≠ 0 by decide, show (4 : Int) > 0 by decide]
  iintro ⟨%id, %kind, %ba, %asz, %aal, ⟨%hp, %hge, %hle8⟩, #Hi, Hal⟩
  isplitl [Hal]
  · iexists id, kind, ba, asz, aal
    isplitr
    · ipureintro; refine ⟨hp, hge, Int.le_trans (Int.add_le_add_left (by decide : (4 : Int) ≤ 8) _) hle8⟩
    isplitr; · iexact Hi
    iexact Hal
  · iintro ⟨%id', %kind', %ba', %asz', %aal', ⟨%hp', _, _⟩, #Hi', Hal'⟩
    have hid : id' = id := by rw [hp] at hp'; cases hp'; rfl
    subst id'
    icases (alloc_info_agree id kind' kind ba' ba asz' asz aal' aal) $$ Hi' Hi with
      ⟨%hk, %hb, %hasz, %haal⟩
    subst hk hb hasz haal
    iexists id, kind', ba', asz', aal'
    isplitr; · ipureintro; exact ⟨hp, hge, hle8⟩
    isplitr; · iexact Hi
    iexact Hal'

private theorem eu_encode_i32_0 :
    euI32Ty.encode X86_64 (.Int 0) = ITree.ret (euI32Bytes 0) := by
  unfold Ty.encode euI32Ty euI32Int euI32Bytes; rfl

private theorem eu_slice_to_place_pts_uninit {GF : BundledGFunctors} [BasicMemGS X86_64 GF]
    (env : GlobalEnv (BasicMem X86_64)) (id : AllocId) (ptr : euPtr)
    (ty : Ty) (sz : Size) (al : Align)
    (hprov : ptr.provenance = some (id, ()))
    (hlay : ty.layout? X86_64 = some (.Sized sz al))
    (hal : al.isAligned ptr.addr = true) :
    alloc_info (T := X86_64) id .Stack ptr.addr sz al ∗
      alloc_slice_pts (T := X86_64) id ⟨0⟩ (.own 1) (List.replicate sz.bytesNat .Uninit) ⊢@{IProp GF}
      place_pts_uninit X86_64 env (euPlace ptr) (.own 1) ty := by
  iintro ⟨#Hinfo, Hsl⟩
  unfold place_pts_uninit place_pts_raw
  iexists (List.replicate sz.bytesNat .Uninit)
  iexists id, .Stack, ptr.addr, sz, al, ⟨0⟩, sz, al
  isplitr
  · ipureintro
    exact ⟨rfl, by simpa [ThinPointer.widen] using hprov,
      by simp [Size.bytes, ThinPointer.widen],
      hlay, Ty.layout_eq_ret_of_layout? X86_64 ty (.Sized sz al) hlay, hal, List.length_replicate⟩
  isplitr; · iexact Hinfo
  iexact Hsl

private theorem eu_evalPlace_downcast_opt_field
    {hlc : HasLC} {GF : BundledGFunctors} [InvGS_gen hlc GF] [BasicMemGS X86_64 GF] [OutputGS GF]
    (H_conc : iHandler (ConcSig (BasicMem X86_64)) GF) (TermPost : TerminationInfo → IProp GF)
    {LeakPost : IProp GF} (env : GlobalEnv (BasicMem X86_64))
    (fr : StackFrame (BasicMem X86_64)) (optPtr : euPtr) (dq : DFrac)
    (hloc : fr.locals.get euOpt = some optPtr)
    (hlty : fr.func.locals.get euOpt = some euOptionI32Ty)
    (hinb4 : SpecInt.inBounds (optPtr.addr + 4) .Unsigned (Target.ptrSize X86_64) = true) :
    let th : Thread (BasicMem X86_64) := { stack := [fr], state := .Enabled, unwind_payloads := [] }
    ptr_inbounds_alive X86_64 optPtr 4 dq ⊢
      iwp_itree (lang_iHandler X86_64 H_conc LeakPost) TermPost
        (th.evalPlaceLang env (.Field (.Downcast (.Local euOpt) 1) 0)).run
        (fun res => iprop(⌜res = ((euPlace (euOff4 optPtr), euI32Ty), th)⌝ ∗
          ptr_inbounds_alive X86_64 optPtr 4 dq)) := by
  intro th
  refine iwp_evalPlace_field H_conc TermPost th env (.Downcast (.Local euOpt) 1) 0 _ _ ?_
  refine iwp_evalPlace_downcast H_conc NoErrPost th env (.Local euOpt) 1 _ _ ?_
  iintro Hpib
  iapply (eu_iwp_wand_emp (iwp_evalPlace_local H_conc NoErrPost (LeakPost := LeakPost)
    th env euOpt fr euOptionI32Ty optPtr rfl hlty hloc)) $$ [Hpib]
  iintro %res %hr
  rcases res with ⟨⟨pl, ty⟩, th1⟩
  injection hr with hpt hth1; injection hpt with hpl hty; subst hpl hty hth1; dsimp only
  iexists euOptionVariants, euU32Int, euOptionDiscr, euSz8, euAl4,
    ⟨euSomeTy, { entries := [(Size.ZERO, (euU32Int, 1))] }⟩
  isplitr; · ipureintro; exact ⟨rfl, rfl⟩
  iexists [(⟨4⟩, euI32Ty)], ⟨euSz8, euAl4, none⟩, none, ⟨4⟩, euI32Ty,
    (.Sized euSz8 euAl4), euSz8, (.Sized euSz4 euAl4), dq
  isplitr
  · ipureintro
    exact ⟨rfl, by decide, by decide, rfl, rfl, rfl, by decide, rfl, by decide, hinb4⟩
  isplitl [Hpib]; · dsimp only [ThinPointer.widen, Size.bytes]; iexact Hpib
  iintro Hpib'
  isplitr
  · ipureintro
    simp [euPlace, euOff4, ThinPointer.widen, LayoutStrategy.isSized, Size.bytes]
  dsimp only [ThinPointer.widen, Size.bytes]; iexact Hpib'

private theorem eu_evalPlace_union_mu_field0
    {hlc : HasLC} {GF : BundledGFunctors} [InvGS_gen hlc GF] [BasicMemGS X86_64 GF] [OutputGS GF]
    (H_conc : iHandler (ConcSig (BasicMem X86_64)) GF) (TermPost : TerminationInfo → IProp GF)
    {LeakPost : IProp GF} (env : GlobalEnv (BasicMem X86_64))
    (fr : StackFrame (BasicMem X86_64)) (muPtr : euPtr)
    (hloc : fr.locals.get euMu = some muPtr)
    (hlty : fr.func.locals.get euMu = some euMaybeUninitTy)
    (hinb0 : SpecInt.inBounds muPtr.addr .Unsigned (Target.ptrSize X86_64) = true) :
    let th : Thread (BasicMem X86_64) := { stack := [fr], state := .Enabled, unwind_payloads := [] }
    (emp : IProp GF) ⊢
      iwp_itree (lang_iHandler X86_64 H_conc LeakPost) TermPost
        (th.evalPlaceLang env (.Field (.Local euMu) 0)).run
        (fun res => iprop(⌜res = ((euPlace muPtr, euI32Ty), th)⌝)) := by
  intro th
  refine iwp_evalPlace_field_union H_conc TermPost th env (.Local euMu) 0 _ _ ?_
  iintro _
  iapply (eu_iwp_wand_emp (iwp_evalPlace_local H_conc NoErrPost (LeakPost := LeakPost)
    th env euMu fr euMaybeUninitTy muPtr rfl hlty hloc))
  iintro %res %hr
  rcases res with ⟨⟨pl, ty⟩, th1⟩
  injection hr with hpt hth1; injection hpt with hpl hty; subst hpl hty hth1; dsimp only
  iexists [(Size.ZERO, euI32Ty), (Size.ZERO, unitTy)], [(Size.ZERO, euSz4)], euSz4, euAl4,
    Size.ZERO, euI32Ty, euSz4, (.Sized euSz4 euAl4), DFrac.discard
  isplitr
  · ipureintro
    refine ⟨rfl, by decide, by decide, rfl, rfl, by decide, rfl, by decide, ?_⟩
    simpa [ThinPointer.widen, Size.ZERO, Size.bytes] using hinb0
  isplitr
  · unfold ptr_inbounds_alive; simp [Size.ZERO, Size.bytes]; itrivial
  iintro _; ipureintro
  simp [euPlace, ThinPointer.widen, LayoutStrategy.isSized, Size.ZERO, Size.bytes]

end EnumUnionHelpers

/-! ## Section 3: Iris Verification of `enumUnionProg` -/

section EnumUnionProof

private noncomputable abbrev euParH
    [InvGS_gen .hasNoLC MiniRustParGF] [BasicMemGS X86_64 MiniRustParGF] [OutputGS MiniRustParGF]
    [ThreadStatusGS MiniRustParGF] [ParLockGS MiniRustParGF]
    (env : GlobalEnv (BasicMem X86_64)) : iHandler (ConcSig (BasicMem X86_64)) MiniRustParGF :=
  parConcHandler X86_64 env (enumUnionTermPost (GF := MiniRustParGF) .MemoryLeak)
    (enumUnionTermPost (GF := MiniRustParGF)) 0

private abbrev euMainFrame (locs : SpecMap LocalName euPtr) (bb : BbName) (idx : Int) :
    StackFrame (BasicMem X86_64) :=
  { func := euMainFn
    locals := locs
    next_block := bb
    next_stmt := idx
    stack_pop_action := .BottomOfStack
    extra := () }

private abbrev euMainTh (locs : SpecMap LocalName euPtr) (bb : BbName) (idx : Int) :
    Thread (BasicMem X86_64) :=
  { stack := [euMainFrame locs bb idx], state := .Enabled, unwind_payloads := [] }

private def euLocs1 (retPtr : euPtr) : SpecMap LocalName euPtr :=
  SpecMap.empty.insertOnly euRet retPtr
private def euLocs2 (retPtr muPtr : euPtr) : SpecMap LocalName euPtr :=
  (euLocs1 retPtr).insertOnly euMu muPtr
private def euLocs3 (retPtr muPtr tmpPtr : euPtr) : SpecMap LocalName euPtr :=
  (euLocs2 retPtr muPtr).insertOnly euTmp tmpPtr
private def euLocs4 (retPtr muPtr tmpPtr optPtr : euPtr) : SpecMap LocalName euPtr :=
  (euLocs3 retPtr muPtr tmpPtr).insertOnly euOpt optPtr
private def euLocs5 (retPtr muPtr tmpPtr optPtr discrPtr : euPtr) : SpecMap LocalName euPtr :=
  (euLocs4 retPtr muPtr tmpPtr optPtr).insertOnly euDiscr discrPtr
private def euLocs6 (retPtr muPtr tmpPtr optPtr discrPtr condPtr : euPtr) : SpecMap LocalName euPtr :=
  (euLocs5 retPtr muPtr tmpPtr optPtr discrPtr).insertOnly euCond condPtr

/-- Verification of `bb2 → bb3 → Exit`: prints `"42\n"`, cleans up all non-return locals
via `StorageDead`, and exits cleanly with `MachineStop`. -/
private theorem eu_bb2_to_exit
    [InvGS_gen .hasNoLC MiniRustParGF] [BasicMemGS X86_64 MiniRustParGF] [OutputGS MiniRustParGF]
    [ThreadStatusGS MiniRustParGF] [ParLockGS MiniRustParGF]
    (env : GlobalEnv (BasicMem X86_64))
    (retPtr muPtr tmpPtr optPtr discrPtr condPtr : euPtr)
    (muId tmpId optId discrId condId : AllocId)
    (hmu_prov : muPtr.provenance = some (muId, ()))
    (htmp_prov : tmpPtr.provenance = some (tmpId, ()))
    (hopt_prov : optPtr.provenance = some (optId, ()))
    (hdiscr_prov : discrPtr.provenance = some (discrId, ()))
    (hcond_prov : condPtr.provenance = some (condId, ()))
    (hstdout : env.stdout = .Stdout) :
    let locs := euLocs6 retPtr muPtr tmpPtr optPtr discrPtr condPtr
    alloc_info (T := X86_64) (GF := MiniRustParGF) muId .Stack muPtr.addr euSz4 euAl4 ∗
      alloc_alive (T := X86_64) muId .Stack euSz4 (.own 1) ∗
      alloc_info (T := X86_64) tmpId .Stack tmpPtr.addr euSz4 euAl4 ∗
      alloc_alive (T := X86_64) tmpId .Stack euSz4 (.own 1) ∗
      alloc_info (T := X86_64) optId .Stack optPtr.addr euSz8 euAl4 ∗
      ptr_inbounds_alive X86_64 optPtr 8 (.own 1) ∗
      alloc_info (T := X86_64) discrId .Stack discrPtr.addr euSz4 euAl4 ∗
      alloc_alive (T := X86_64) discrId .Stack euSz4 (.own 1) ∗
      alloc_info (T := X86_64) condId .Stack condPtr.addr (Size.fromBytesConst 1) Align.ONE ∗
      alloc_alive (T := X86_64) condId .Stack (Size.fromBytesConst 1) (.own 1) ∗
      place_pts X86_64 env (euPlace retPtr) (.own 1) unitValue unitTy ∗
      place_pts X86_64 env (euPlace muPtr) (.own 1) (.Union [euI32Bytes 42]) euMaybeUninitTy ∗
      place_pts X86_64 env (euPlace tmpPtr) (.own 1) (.Int 42) euI32Ty ∗
      place_pts X86_64 env (euPlace optPtr) (.own 1) (.Variant 1 (.Tuple [.Int 42])) euOptionI32Ty ∗
      place_pts X86_64 env (euPlace discrPtr) (.own 1) (.Int 1) euU32Ty ∗
      place_pts X86_64 env (euPlace condPtr) (.own 1) (.Bool true) .Bool ∗
      output_is .Stdout "" ∗
      output_is .Stderr "" ⊢@{IProp MiniRustParGF}
      par_thread_steps env (basicMem_iHandler X86_64 (enumUnionTermPost .MemoryLeak)) enumUnionTermPost 0
        (euMainTh locs (euBb 2) 0) := by
  intro locs
  iintro ⟨#HmuI, HmuA, #HtmpI, HtmpA, #HoptI, HoptPib, #HdiscrI, HdiscrA, #HcondI, HcondA,
    Hrp, HmuP, HtmpP, HoptP, HdiscrP, HcondP, Hout, Herr⟩
  -- `bb2`, terminator: `PrintStdout [Load euTmp]` → `"42\n"`, jumps to `bb3`
  dsimp only [euMainTh]
  iapply (eu_par_step_fold env)
  iapply (iwp_stepLang_terminator_singleton (euParH env) enumUnionTermPost
    (LeakPost := enumUnionTermPost .MemoryLeak)
    (euMainFrame locs (euBb 2) 0) .Enabled [] env _ rfl rfl _ _ .rfl)
  dsimp only [euBb2Block]
  iapply (iwp_evalTerminator_intrinsic eu_widePtrWf (euParH env) enumUnionTermPost
    (LeakPost := enumUnionTermPost .MemoryLeak) _ env _ _ _ _ _ _ .rfl)
  iapply (eu_iwp_wand_emp (iwp_evalPlace_local (euParH env) NoErrPost
    (LeakPost := enumUnionTermPost .MemoryLeak) (euMainTh locs (euBb 2) 0)
    env euRet (euMainFrame locs (euBb 2) 0) unitTy retPtr rfl rfl rfl))
  iintro %res %hr
  rcases res with ⟨⟨rpl, rty⟩, th1⟩
  injection hr with hpt hth1; injection hpt with hrpl hrty; subst hrpl hrty hth1; dsimp only
  iapply (eu_mapStateM_cons (euParH env) NoErrPost (LeakPost := enumUnionTermPost .MemoryLeak) env)
  iapply (eu_iwp_wand_of (iwp_evalValue_load_local_noSafePtrs (euParH env) NoErrPost
    (LeakPost := enumUnionTermPost .MemoryLeak) (euMainTh locs (euBb 2) 0)
    env (euMainFrame locs (euBb 2) 0) euTmp euI32Ty tmpPtr (.own 1) (.Int 42)
    rfl rfl rfl (eu_i32_wf env.prog) eu_i32_noSafe)) $$ HtmpP
  iintro %res ⟨%ha0, HtmpP⟩
  rcases res with ⟨a0, th2⟩
  injection ha0 with ha0 hth2; subst ha0 hth2; dsimp only
  iapply (eu_mapStateM_nil (euParH env) NoErrPost (LeakPost := enumUnionTermPost .MemoryLeak) env)
  dsimp only
  iapply (eu_iwp_wand_of (iwp_evalIntrinsic_printStdout (euParH env) NoErrPost
    (LeakPost := enumUnionTermPost .MemoryLeak) (euMainTh locs (euBb 2) 0)
    env [(.Int 42, euI32Ty)]
    (fun p hp => by simp at hp; subst hp; exact Or.inl ⟨42, rfl⟩) "")) $$ [Hout]
  · rw [hstdout]; iexact Hout
  iintro %res ⟨%hres, Hout'⟩
  rcases res with ⟨val, th3⟩
  injection hres with hval hth3; subst hval hth3; dsimp only
  rw [hstdout, show "" ++ evalPrintOutput [(.Int 42, euI32Ty)] = enumUnionExpectedStdout from rfl]
  iexists (euMainTh locs (euBb 3) 0)
  isplitr; · ipureintro; exact ⟨eu_unit_wf env.prog, rfl⟩
  isplitr; · iapply (eu_valValid_unit env); itrivial
  isplitl [Hrp]; · iapply (eu_place_pts_to_uninit env) $$ Hrp
  iintro Hrp
  dsimp only
  iapply eu_step_fupd_intro
  isplitr; · ipureintro; rfl
  -- Helper for stepping `StorageDead` in `bb3` (preserving Iris context across steps)
  have hsdStep : ∀ (lcur lnext : SpecMap LocalName euPtr) (idx : Int) (loc : LocalName)
      (ty : Ty) (ptr : euPtr) (v : Value (BasicProvenance Unit))
      (id : AllocId) (sz : Size) (al : Align)
      (hne : (idx == SpecList.len euBb3Block.statements) = false)
      (hstmt : euBb3Block.statements.indexAtM idx = .ret (.StorageDead loc))
      (hfty : euMainFn.locals.indexAtM loc = .ret ty)
      (hlay : ty.layout? X86_64 = some (.Sized sz al))
      (hrem : lcur.remove loc = (some ptr, lnext))
      (hprov : ptr.provenance = some (id, ())),
      (alloc_info (T := X86_64) id .Stack ptr.addr sz al ∗
        alloc_alive (T := X86_64) id .Stack sz (.own 1) ∗
        place_pts X86_64 env (euPlace ptr) (.own 1) v ty ∗
        par_thread_steps env (basicMem_iHandler X86_64 (enumUnionTermPost .MemoryLeak)) enumUnionTermPost 0
          (euMainTh lnext (euBb 3) (idx + 1))) ⊢@{IProp MiniRustParGF}
      par_thread_steps env (basicMem_iHandler X86_64 (enumUnionTermPost .MemoryLeak)) enumUnionTermPost 0
        (euMainTh lcur (euBb 3) idx) := by
    intro lcur lnext idx loc ty ptr v id sz al hne hstmt hfty hlay hrem hprov
    iintro ⟨#Hi, Ha, Hp, Hnext⟩
    iapply (eu_par_step_fold env)
    iapply (iwp_stepLang_stmt_singleton (euParH env) enumUnionTermPost
      (LeakPost := enumUnionTermPost .MemoryLeak)
      (euMainFrame lcur (euBb 3) idx) .Enabled [] env _ (.StorageDead loc) rfl hne hstmt _ _ .rfl)
    iapply (eu_iwp_wand_of (eu_storageDead_of_place_pts (euParH env) NoErrPost
      (LeakPost := enumUnionTermPost .MemoryLeak) env (euMainFrame lcur (euBb 3) idx)
      loc ty ptr v lnext id sz al hfty hlay hrem hprov)) $$ [Ha Hp]
    · isplitr; · iexact Hi
      isplitl [Ha]; · iexact Ha
      iexact Hp
    iintro %th_s %hth_s; subst hth_s
    iexists [], { euMainFrame lcur (euBb 3) idx with locals := lnext }
    isplitr; · ipureintro; rfl
    dsimp only [List.nil_append]
    iapply eu_step_fupd_intro
    isplitr; · ipureintro; rfl
    iexact Hnext
  -- Step `StorageDead euCond`, `euDiscr`, `euOpt`, `euTmp`, `euMu`
  ihave HoptA := eu_ptr_inbounds_to_alive optId optPtr euSz8 euAl4 hopt_prov $$ [HoptPib]
  · isplitr; · iexact HoptI
    iexact HoptPib
  have hl5 : locs.remove euCond = (some condPtr, euLocs5 retPtr muPtr tmpPtr optPtr discrPtr) := rfl
  have hl4 : (euLocs5 retPtr muPtr tmpPtr optPtr discrPtr).remove euDiscr =
      (some discrPtr, euLocs4 retPtr muPtr tmpPtr optPtr) := rfl
  have hl3 : (euLocs4 retPtr muPtr tmpPtr optPtr).remove euOpt =
      (some optPtr, euLocs3 retPtr muPtr tmpPtr) := rfl
  have hl2 : (euLocs3 retPtr muPtr tmpPtr).remove euTmp =
      (some tmpPtr, euLocs2 retPtr muPtr) := rfl
  have hl1 : (euLocs2 retPtr muPtr).remove euMu =
      (some muPtr, euLocs1 retPtr) := rfl
  iapply (hsdStep locs (euLocs5 retPtr muPtr tmpPtr optPtr discrPtr) 0 euCond .Bool condPtr (.Bool true)
    condId (Size.fromBytesConst 1) Align.ONE rfl rfl rfl rfl hl5 hcond_prov)
  isplitr; · iexact HcondI
  isplitl [HcondA]; · iexact HcondA
  isplitl [HcondP]; · iexact HcondP
  rw [show (0 : Int) + 1 = 1 from rfl]
  iapply (hsdStep _ (euLocs4 retPtr muPtr tmpPtr optPtr) 1 euDiscr euU32Ty discrPtr (.Int 1)
    discrId euSz4 euAl4 rfl rfl rfl rfl hl4 hdiscr_prov)
  isplitr; · iexact HdiscrI
  isplitl [HdiscrA]; · iexact HdiscrA
  isplitl [HdiscrP]; · iexact HdiscrP
  rw [show (1 : Int) + 1 = 2 from rfl]
  iapply (hsdStep _ (euLocs3 retPtr muPtr tmpPtr) 2 euOpt euOptionI32Ty optPtr
    (.Variant 1 (.Tuple [.Int 42])) optId euSz8 euAl4 rfl rfl rfl rfl hl3 hopt_prov)
  isplitr; · iexact HoptI
  isplitl [HoptA]; · iexact HoptA
  isplitl [HoptP]; · iexact HoptP
  rw [show (2 : Int) + 1 = 3 from rfl]
  iapply (hsdStep _ (euLocs2 retPtr muPtr) 3 euTmp euI32Ty tmpPtr (.Int 42)
    tmpId euSz4 euAl4 rfl rfl rfl rfl hl2 htmp_prov)
  isplitr; · iexact HtmpI
  isplitl [HtmpA]; · iexact HtmpA
  isplitl [HtmpP]; · iexact HtmpP
  rw [show (3 : Int) + 1 = 4 from rfl]
  iapply (hsdStep _ (euLocs1 retPtr) 4 euMu euMaybeUninitTy muPtr (.Union [euI32Bytes 42])
    muId euSz4 euAl4 rfl rfl rfl rfl hl1 hmu_prov)
  isplitr; · iexact HmuI
  isplitl [HmuA]; · iexact HmuA
  isplitl [HmuP]; · iexact HmuP
  rw [show (4 : Int) + 1 = 5 from rfl]
  iapply (eu_par_step_fold env)
  iapply (iwp_stepLang_terminator_singleton (euParH env) enumUnionTermPost
    (LeakPost := enumUnionTermPost .MemoryLeak)
    (euMainFrame (euLocs1 retPtr) (euBb 3) 5) .Enabled [] env _ rfl rfl _ _ .rfl)
  dsimp only [euBb3Block]
  unfold Thread.evalTerminatorLang; dsimp only
  iapply (iwp_itree_noErr_bind (lang_iHandler X86_64 (euParH env) (enumUnionTermPost .MemoryLeak)) enumUnionTermPost)
  iapply (eu_iwp_wand_emp (iwp_evalPlace_local (euParH env) NoErrPost
    (LeakPost := enumUnionTermPost .MemoryLeak) (euMainTh (euLocs1 retPtr) (euBb 3) 5)
    env euRet (euMainFrame (euLocs1 retPtr) (euBb 3) 5) unitTy retPtr rfl rfl rfl))
  iintro %res %hr_ex
  rcases res with ⟨⟨rpl_ex, rty_ex⟩, th_ex⟩
  injection hr_ex with hpt_ex hth_ex; injection hpt_ex with hrpl_ex hrty_ex
  subst hrpl_ex hrty_ex hth_ex; dsimp only
  iapply (iwp_itree_noErr_bind (lang_iHandler X86_64 (euParH env) (enumUnionTermPost .MemoryLeak)) enumUnionTermPost)
  iapply (eu_mapStateM_nil (euParH env) NoErrPost (LeakPost := enumUnionTermPost .MemoryLeak) env)
  dsimp only
  iapply (iwp_itree_bind (lang_iHandler X86_64 (euParH env) (enumUnionTermPost .MemoryLeak)) enumUnionTermPost)
  iapply (iwp_evalIntrinsic_exit (euParH env) enumUnionTermPost
    (LeakPost := enumUnionTermPost .MemoryLeak) _ env [] unitTy)
  unfold enumUnionTermPost
  isplit
  · isplitl [Hout']; · iexact Hout'
    iexact Herr
  · isplitl [Hout']; · iexact Hout'
    iexact Herr

/-- Verification of `bb1 → bb2`: projects variant `1` via `PlaceExpr.Downcast`, reads the `i32`
payload (`42`), checks `payload == 42` via `BinOp.Rel .Eq` + `Intrinsic.Assume`, and continues. -/
private theorem eu_bb1_to_exit
    [InvGS_gen .hasNoLC MiniRustParGF] [BasicMemGS X86_64 MiniRustParGF] [OutputGS MiniRustParGF]
    [ThreadStatusGS MiniRustParGF] [ParLockGS MiniRustParGF]
    (env : GlobalEnv (BasicMem X86_64))
    (retPtr muPtr tmpPtr optPtr discrPtr condPtr : euPtr)
    (muId tmpId optId discrId condId : AllocId)
    (hmu_prov : muPtr.provenance = some (muId, ()))
    (htmp_prov : tmpPtr.provenance = some (tmpId, ()))
    (hopt_prov : optPtr.provenance = some (optId, ()))
    (hdiscr_prov : discrPtr.provenance = some (discrId, ()))
    (hcond_prov : condPtr.provenance = some (condId, ()))
    (hopt_al : euAl4.isAligned optPtr.addr = true)
    (hopt_inb4 : SpecInt.inBounds (optPtr.addr + 4) .Unsigned (Target.ptrSize X86_64) = true)
    (hstdout : env.stdout = .Stdout) :
    let locs := euLocs6 retPtr muPtr tmpPtr optPtr discrPtr condPtr
    alloc_info (T := X86_64) (GF := MiniRustParGF) muId .Stack muPtr.addr euSz4 euAl4 ∗
      alloc_alive (T := X86_64) muId .Stack euSz4 (.own 1) ∗
      alloc_info (T := X86_64) tmpId .Stack tmpPtr.addr euSz4 euAl4 ∗
      alloc_alive (T := X86_64) tmpId .Stack euSz4 (.own 1) ∗
      alloc_info (T := X86_64) optId .Stack optPtr.addr euSz8 euAl4 ∗
      ptr_inbounds_alive X86_64 optPtr 8 (.own 1) ∗
      alloc_info (T := X86_64) discrId .Stack discrPtr.addr euSz4 euAl4 ∗
      alloc_alive (T := X86_64) discrId .Stack euSz4 (.own 1) ∗
      alloc_info (T := X86_64) condId .Stack condPtr.addr (Size.fromBytesConst 1) Align.ONE ∗
      alloc_alive (T := X86_64) condId .Stack (Size.fromBytesConst 1) (.own 1) ∗
      place_pts X86_64 env (euPlace retPtr) (.own 1) unitValue unitTy ∗
      place_pts X86_64 env (euPlace muPtr) (.own 1) (.Union [euI32Bytes 42]) euMaybeUninitTy ∗
      place_pts X86_64 env (euPlace tmpPtr) (.own 1) (.Int 42) euI32Ty ∗
      place_pts X86_64 env (euPlace optPtr) (.own 1) (.Variant 1 (.Tuple [.Int 42])) euOptionI32Ty ∗
      place_pts X86_64 env (euPlace discrPtr) (.own 1) (.Int 1) euU32Ty ∗
      place_pts X86_64 env (euPlace condPtr) (.own 1) (.Bool true) .Bool ∗
      output_is .Stdout "" ∗
      output_is .Stderr "" ⊢@{IProp MiniRustParGF}
      par_thread_steps env (basicMem_iHandler X86_64 (enumUnionTermPost .MemoryLeak)) enumUnionTermPost 0
        (euMainTh locs (euBb 1) 0) := by
  intro locs
  iintro ⟨#HmuI, HmuA, #HtmpI, HtmpA, #HoptI, HoptPib, #HdiscrI, HdiscrA, #HcondI, HcondA,
    Hrp, HmuP, HtmpP, HoptP, HdiscrP, HcondP, Hout, Herr⟩
  -- `bb1`, stmt 0: `euTmp = Load (Field (Downcast (Local euOpt) 1) 0)`
  dsimp only [euMainTh]
  iapply (eu_par_step_fold env)
  iapply (iwp_stepLang_stmt_singleton (euParH env) enumUnionTermPost
    (LeakPost := enumUnionTermPost .MemoryLeak)
    (euMainFrame locs (euBb 1) 0) .Enabled [] env _ _ rfl rfl rfl _ _ .rfl)
  iapply (iwp_evalStatement_assign (euParH env) NoErrPost (LeakPost := enumUnionTermPost .MemoryLeak)
    _ env _ _ _ _ .rfl)
  iapply (eu_iwp_wand_emp (iwp_evalPlace_local (euParH env) NoErrPost
    (LeakPost := enumUnionTermPost .MemoryLeak) (euMainTh locs (euBb 1) 0)
    env euTmp (euMainFrame locs (euBb 1) 0) euI32Ty tmpPtr rfl rfl rfl))
  iintro %res %hd0
  rcases res with ⟨⟨dpl0, dty0⟩, th0⟩
  injection hd0 with hpt0 hth0; injection hpt0 with hdpl0 hdty0; subst hdpl0 hdty0 hth0; dsimp only
  icases (eu_opt_pib_8_to_4 optPtr (.own 1)) $$ HoptPib with ⟨HoptPib4, HoptPib8⟩
  icases (eu_enum_some_acc_payload env optPtr hopt_al) $$ HoptP with ⟨Hpay, HoptClose⟩
  iapply (iwp_evalValue_load_noSafePtrs (euParH env) NoErrPost
    (LeakPost := enumUnionTermPost .MemoryLeak) _ env _ _ _ .rfl)
  iapply (eu_iwp_wand_of (eu_evalPlace_downcast_opt_field (euParH env) NoErrPost
    (LeakPost := enumUnionTermPost .MemoryLeak) env (euMainFrame locs (euBb 1) 0)
    optPtr (.own 1) rfl rfl hopt_inb4)) $$ [HoptPib4]
  · iexact HoptPib4
  iintro %res ⟨%hs0, HoptPib4'⟩
  rcases res with ⟨⟨spl0, sty0⟩, th_s0⟩
  injection hs0 with hps0 hths0; injection hps0 with hspl0 hsty0; subst hspl0 hsty0 hths0; dsimp only
  iexists (.own 1), (.Int 42)
  isplitr; · ipureintro; exact ⟨eu_i32_wf env.prog, eu_i32_noSafe⟩
  isplitl [Hpay]; · iexact Hpay
  iintro Hpay'
  ihave HoptP' := HoptClose $$ Hpay'
  ihave HoptPib' := HoptPib8 $$ HoptPib4'
  isplitr; · ipureintro; exact ⟨rfl, eu_widePtrWf, eu_i32_wf env.prog⟩
  isplitl [HtmpP]; · iapply (eu_place_pts_to_uninit env) $$ HtmpP
  isplitr; · iapply (eu_valValid_i32 env 42 (by decide)); itrivial
  iintro HtmpP'
  iexists [], (euMainFrame locs (euBb 1) 0)
  isplitr; · ipureintro; rfl
  dsimp only [List.nil_append, euMainFrame]
  rw [show (0 : Int) + 1 = 1 from rfl]
  iapply eu_step_fupd_intro
  isplitr; · ipureintro; rfl
  -- `bb1`, stmt 1: `euCond = BinOp (Rel Eq) (Load euTmp) (Constant 42)`
  iapply (eu_par_step_fold env)
  iapply (iwp_stepLang_stmt_singleton (euParH env) enumUnionTermPost
    (LeakPost := enumUnionTermPost .MemoryLeak)
    (euMainFrame locs (euBb 1) 1) .Enabled [] env _ _ rfl rfl rfl _ _ .rfl)
  iapply (iwp_evalStatement_assign (euParH env) NoErrPost (LeakPost := enumUnionTermPost .MemoryLeak)
    _ env _ _ _ _ .rfl)
  iapply (eu_iwp_wand_emp (iwp_evalPlace_local (euParH env) NoErrPost
    (LeakPost := enumUnionTermPost .MemoryLeak) (euMainTh locs (euBb 1) 1)
    env euCond (euMainFrame locs (euBb 1) 1) .Bool condPtr rfl rfl rfl))
  iintro %res %hd1
  rcases res with ⟨⟨dpl1, dty1⟩, th1⟩
  injection hd1 with hpt1 hth1; injection hpt1 with hdpl1 hdty1; subst hdpl1 hdty1 hth1; dsimp only
  iapply (iwp_evalValue_binOp_rel_int (euParH env) NoErrPost
    (LeakPost := enumUnionTermPost .MemoryLeak) _ env _ _ _ _ _ .rfl)
  iapply (eu_iwp_wand_of (iwp_evalValue_load_local_noSafePtrs (euParH env) NoErrPost
    (LeakPost := enumUnionTermPost .MemoryLeak) (euMainTh locs (euBb 1) 1)
    env (euMainFrame locs (euBb 1) 1) euTmp euI32Ty tmpPtr (.own 1) (.Int 42)
    rfl rfl rfl (eu_i32_wf env.prog) eu_i32_noSafe)) $$ HtmpP'
  iintro %res ⟨%hl1, HtmpP''⟩
  rcases res with ⟨⟨lv1, lty1⟩, th_l1⟩
  injection hl1 with hlv1 hthl1; injection hlv1 with hlv1_v hlv1_t
  subst hlv1_v hlv1_t hthl1; dsimp only
  iapply (eu_iwp_wand_emp (iwp_evalValue_constant_int (euParH env) NoErrPost
    (LeakPost := enumUnionTermPost .MemoryLeak) (euMainTh locs (euBb 1) 1) env 42 euI32Ty))
  iintro %res %hr1
  rcases res with ⟨⟨rv1, rty1⟩, th_r1⟩
  injection hr1 with hrv1 hthr1; injection hrv1 with hrv1_v hrv1_t
  subst hrv1_v hrv1_t hthr1; dsimp only
  iexists euI32Int, 42, 42
  isplitr; · ipureintro; exact ⟨rfl, rfl, rfl⟩
  rw [show GlobalEnv.evalRelOp .Eq (compare (42 : Int) 42) = (.Bool true, .Bool) from rfl]
  isplitr; · ipureintro; exact ⟨rfl, eu_widePtrWf, eu_bool_wf env.prog⟩
  isplitl [HcondP]; · iapply (eu_place_pts_to_uninit env) $$ HcondP
  isplitr; · iapply (eu_valValid_bool env true); itrivial
  iintro HcondP'
  iexists [], (euMainFrame locs (euBb 1) 1)
  isplitr; · ipureintro; rfl
  dsimp only [List.nil_append, euMainFrame]
  rw [show (1 : Int) + 1 = 2 from rfl]
  iapply eu_step_fupd_intro
  isplitr; · ipureintro; rfl
  -- `bb1`, terminator: `Assume [Load euCond]` → `bb2`
  iapply (eu_par_step_fold env)
  iapply (iwp_stepLang_terminator_singleton (euParH env) enumUnionTermPost
    (LeakPost := enumUnionTermPost .MemoryLeak)
    (euMainFrame locs (euBb 1) 2) .Enabled [] env _ rfl rfl _ _ .rfl)
  dsimp only [euBb1Block]
  iapply (iwp_evalTerminator_intrinsic eu_widePtrWf (euParH env) enumUnionTermPost
    (LeakPost := enumUnionTermPost .MemoryLeak) _ env _ _ _ _ _ _ .rfl)
  iapply (eu_iwp_wand_emp (iwp_evalPlace_local (euParH env) NoErrPost
    (LeakPost := enumUnionTermPost .MemoryLeak) (euMainTh locs (euBb 1) 2)
    env euRet (euMainFrame locs (euBb 1) 2) unitTy retPtr rfl rfl rfl))
  iintro %res %hr_a
  rcases res with ⟨⟨rpl_a, rty_a⟩, th_a0⟩
  injection hr_a with hpt_a hth_a0; injection hpt_a with hrpl_a hrty_a
  subst hrpl_a hrty_a hth_a0; dsimp only
  iapply (eu_mapStateM_cons (euParH env) NoErrPost (LeakPost := enumUnionTermPost .MemoryLeak) env)
  iapply (eu_iwp_wand_of (iwp_evalValue_load_local_noSafePtrs (euParH env) NoErrPost
    (LeakPost := enumUnionTermPost .MemoryLeak) (euMainTh locs (euBb 1) 2)
    env (euMainFrame locs (euBb 1) 2) euCond .Bool condPtr (.own 1) (.Bool true)
    rfl rfl rfl (eu_bool_wf env.prog) eu_bool_noSafe)) $$ HcondP'
  iintro %res ⟨%ha_c, HcondP''⟩
  rcases res with ⟨ac, th_a1⟩
  injection ha_c with hac hth_a1; subst hac hth_a1; dsimp only
  iapply (eu_mapStateM_nil (euParH env) NoErrPost (LeakPost := enumUnionTermPost .MemoryLeak) env)
  dsimp only
  iapply (eu_iwp_wand_of (iwp_evalIntrinsic_assume_bool (euParH env) NoErrPost
    (LeakPost := enumUnionTermPost .MemoryLeak) (euMainTh locs (euBb 1) 2) env true .Bool))
  · ipureintro; rfl
  iintro %res %hres_a
  rcases res with ⟨av, th_a2⟩
  injection hres_a with hav hth_a2; subst hav hth_a2; dsimp only
  iexists (euMainTh locs (euBb 2) 0)
  isplitr; · ipureintro; exact ⟨eu_unit_wf env.prog, rfl⟩
  isplitr; · rw [show (Value.Tuple [] : Value (BasicProvenance Unit)) = unitValue from rfl]; iapply (eu_valValid_unit env); itrivial
  isplitl [Hrp]; · iapply (eu_place_pts_to_uninit env) $$ Hrp
  iintro Hrp'
  rw [show (Value.Tuple [] : Value (BasicProvenance Unit)) = unitValue from rfl] at *
  iapply eu_step_fupd_intro
  isplitr; · ipureintro; rfl
  iapply (eu_bb2_to_exit env retPtr muPtr tmpPtr optPtr discrPtr condPtr
    muId tmpId optId discrId condId hmu_prov htmp_prov hopt_prov hdiscr_prov hcond_prov hstdout)
  isplitr; · iexact HmuI
  isplitl [HmuA]; · iexact HmuA
  isplitr; · iexact HtmpI
  isplitl [HtmpA]; · iexact HtmpA
  isplitr; · iexact HoptI
  isplitl [HoptPib']; · iexact HoptPib'
  isplitr; · iexact HdiscrI
  isplitl [HdiscrA]; · iexact HdiscrA
  isplitr; · iexact HcondI
  isplitl [HcondA]; · iexact HcondA
  isplitl [Hrp']; · iexact Hrp'
  isplitl [HmuP]; · iexact HmuP
  isplitl [HtmpP'']; · iexact HtmpP''
  isplitl [HoptP']; · iexact HoptP'
  isplitl [HdiscrP]; · iexact HdiscrP
  isplitl [HcondP'']; · iexact HcondP''
  isplitl [Hout]; · iexact Hout
  iexact Herr

/-- Verification of `bb0 → bb1`: exercises `ValueExpr.Union` (`MaybeUninit<i32>`),
`PlaceExpr.Field` on `.Union` (write `42` and load `42`), `PlaceExpr.Downcast` (write payload `42`),
`Statement.SetDiscriminant` (recombine into typed `place_pts`), `ValueExpr.GetDiscriminant`,
and `BinOp.Rel .Eq` + `Intrinsic.Assume` (`discr == 1`). -/
private theorem eu_bb0_to_exit
    [InvGS_gen .hasNoLC MiniRustParGF] [BasicMemGS X86_64 MiniRustParGF] [OutputGS MiniRustParGF]
    [ThreadStatusGS MiniRustParGF] [ParLockGS MiniRustParGF]
    (env : GlobalEnv (BasicMem X86_64)) (retPtr : euPtr)
    (hstdout : env.stdout = .Stdout) :
    place_pts X86_64 env (euPlace retPtr) (.own 1) unitValue unitTy ∗
      output_is .Stdout "" ∗
      output_is .Stderr "" ⊢@{IProp MiniRustParGF}
      par_thread_steps env (basicMem_iHandler X86_64 (enumUnionTermPost .MemoryLeak)) enumUnionTermPost 0
        (euMainTh (euLocs1 retPtr) (euBb 0) 0) := by
  -- Helper for stepping `StorageLive` in `bb0` (preserving Iris context via wand)
  have hstepSL : ∀ (lcur : SpecMap LocalName euPtr) (idx : Int) (loc : LocalName)
      (ty : Ty) (sz : Size) (al : Align)
      (hne : (idx == SpecList.len euBb0Block.statements) = false)
      (hstmt : euBb0Block.statements.indexAtM idx = .ret (.StorageLive loc))
      (hfty : euMainFn.locals.indexAtM loc = .ret ty)
      (hlay : ty.layout X86_64 = .ret (.Sized sz al))
      (hrem : lcur.remove loc = (none, lcur))
      (hsz : Target.validSize X86_64 sz = true),
      (∀ (id : AllocId) (ptr : euPtr),
        ⌜ptr.addr > 0 ∧ al.isAligned ptr.addr = true ∧
          ptr.provenance = some (id, ()) ∧
          SpecInt.inBounds (ptr.addr + sz.bytes) .Unsigned (Target.ptrSize X86_64) = true⌝ -∗
        alloc_info (T := X86_64) (GF := MiniRustParGF) id .Stack ptr.addr sz al -∗
        alloc_alive (T := X86_64) id .Stack sz (.own 1) -∗
        alloc_slice_pts (T := X86_64) id ⟨0⟩ (.own 1) (List.replicate sz.bytesNat .Uninit) -∗
        par_thread_steps env (basicMem_iHandler X86_64 (enumUnionTermPost .MemoryLeak)) enumUnionTermPost 0
          (euMainTh (lcur.insertOnly loc ptr) (euBb 0) (idx + 1))) ⊢@{IProp MiniRustParGF}
        par_thread_steps env (basicMem_iHandler X86_64 (enumUnionTermPost .MemoryLeak)) enumUnionTermPost 0
          (euMainTh lcur (euBb 0) idx) := by
    intro lcur idx loc ty sz al hne hstmt hfty hlay hrem hsz
    iintro Hnext
    iapply (eu_par_step_fold env)
    iapply (iwp_stepLang_stmt_singleton (euParH env) enumUnionTermPost
      (LeakPost := enumUnionTermPost .MemoryLeak)
      (euMainFrame lcur (euBb 0) idx) .Enabled [] env _ (.StorageLive loc) rfl hne hstmt _ _ .rfl)
    iapply (eu_iwp_wand_emp (iwp_evalStatement_storageLive (euParH env) NoErrPost
      (LeakPost := enumUnionTermPost .MemoryLeak) (euMainTh lcur (euBb 0) idx)
      env [] (euMainFrame lcur (euBb 0) idx) loc ty sz al lcur rfl hfty hlay hrem hsz))
    iintro %th1 ⟨%id, %addr, ⟨%hpos, %hal, %hinb, %hth1⟩, #Hi, Ha, Hsl⟩
    subst hth1
    let ptr : euPtr := { addr := addr, provenance := some (id, ()) }
    iexists [], { euMainFrame lcur (euBb 0) idx with locals := lcur.insertOnly loc ptr }
    isplitr; · ipureintro; rfl
    dsimp only [List.nil_append]
    iapply eu_step_fupd_intro
    isplitr; · ipureintro; rfl
    iapply Hnext $$ %id %ptr [] Hi Ha Hsl
    ipureintro; exact ⟨hpos, hal, rfl, hinb⟩
  iintro ⟨Hrp, Hout, Herr⟩
  -- Stmt 0: `StorageLive euMu`
  iapply (hstepSL (euLocs1 retPtr) 0 euMu euMaybeUninitTy euSz4 euAl4 rfl rfl rfl rfl rfl (by decide))
  iintro %muId %muPtr ⟨%hmu_pos, %hmu_al, %hmu_prov, %hmu_inb4⟩ #HmuI HmuA HmuSl
  ihave HmuU := eu_slice_to_place_pts_uninit env muId muPtr euMaybeUninitTy euSz4 euAl4 hmu_prov rfl hmu_al $$ [HmuSl]
  · isplitr; · iexact HmuI
    iexact HmuSl
  rw [show (euLocs1 retPtr).insertOnly euMu muPtr = euLocs2 retPtr muPtr from rfl]
  rw [show (0 : Int) + 1 = 1 from rfl]
  -- Stmt 1: `euMu = ValueExpr.Union 0 (Constant 0 i32) MaybeUninit<i32>`
  iapply (eu_par_step_fold env)
  iapply (iwp_stepLang_stmt_singleton (euParH env) enumUnionTermPost
    (LeakPost := enumUnionTermPost .MemoryLeak)
    (euMainFrame (euLocs2 retPtr muPtr) (euBb 0) 1) .Enabled [] env _ _ rfl rfl rfl _ _ .rfl)
  iapply (iwp_evalStatement_assign (euParH env) NoErrPost (LeakPost := enumUnionTermPost .MemoryLeak)
    _ env _ _ _ _ .rfl)
  iapply (eu_iwp_wand_emp (iwp_evalPlace_local (euParH env) NoErrPost
    (LeakPost := enumUnionTermPost .MemoryLeak) (euMainTh (euLocs2 retPtr muPtr) (euBb 0) 1)
    env euMu (euMainFrame (euLocs2 retPtr muPtr) (euBb 0) 1) euMaybeUninitTy muPtr rfl rfl rfl))
  iintro %res %hs1_d
  rcases res with ⟨⟨dpl1, dty1⟩, th1_d⟩
  injection hs1_d with hpt1 hth1_d; injection hpt1 with hdpl1 hdty1; subst hdpl1 hdty1 hth1_d; dsimp only
  dsimp only [euMaybeUninitTy]
  iapply (iwp_evalValue_union_maybeUninit eu_widePtrWf (euParH env) NoErrPost
    (LeakPost := enumUnionTermPost .MemoryLeak) (euMainTh (euLocs2 retPtr muPtr) (euBb 0) 1)
    env 0 (.Constant (.Int 0) euI32Ty) [(Size.ZERO, euI32Ty), (Size.ZERO, unitTy)] euSz4 euAl4
    euI32Ty euAl4 (euMaybeUninitTy_wf env.prog) (by decide) rfl rfl _ _ .rfl)
  iapply (eu_iwp_wand_emp (iwp_evalValue_constant_int (euParH env) NoErrPost
    (LeakPost := enumUnionTermPost .MemoryLeak) (euMainTh (euLocs2 retPtr muPtr) (euBb 0) 1) env 0 euI32Ty))
  iintro %res %hs1_v
  rcases res with ⟨⟨v1, vt1⟩, th1_v⟩
  injection hs1_v with hvt1 hth1_v; injection hvt1 with hv1 hvt1_t; subst hv1 hvt1_t hth1_v; dsimp only
  isplitr; · iapply (eu_valValid_i32 env 0 (by decide)); itrivial
  iintro %enc0 %henc0 Hval_u0
  have henc0_eq : enc0 = euI32Bytes 0 := ITree.ret.inj (henc0.symm.trans eu_encode_i32_0)
  subst henc0_eq
  isplitr; · ipureintro; exact ⟨rfl, eu_widePtrWf, euMaybeUninitTy_wf env.prog⟩
  isplitl [HmuU]; · iexact HmuU
  isplitl [Hval_u0]; · iexact Hval_u0
  iintro HmuP0
  iexists [], (euMainFrame (euLocs2 retPtr muPtr) (euBb 0) 1)
  isplitr; · ipureintro; rfl
  dsimp only [List.nil_append]
  rw [show (1 : Int) + 1 = 2 from rfl]
  iapply eu_step_fupd_intro
  isplitr; · ipureintro; rfl
  -- Stmt 2: `euMu.0 = 42 : i32` (using `PlaceExpr.Field` on union + `place_pts_maybeUninit_*`)
  have hmu_inb0 : SpecInt.inBounds muPtr.addr .Unsigned (Target.ptrSize X86_64) = true :=
    eu_inbounds_of_add hmu_pos (by decide) hmu_inb4
  ihave HmuF_u : place_pts_uninit X86_64 env (euPlace muPtr) (.own 1) euI32Ty $$ [HmuP0]
  · iapply (place_pts_maybeUninit_to_uninit_field X86_64 env (euPlace muPtr) (.own 1)
      euI32Ty euAl4 [(Size.ZERO, euI32Ty), (Size.ZERO, unitTy)] euSz4 euAl4 rfl hmu_al)
    iapply (eu_place_pts_to_uninit env) $$ HmuP0
  iapply (eu_par_step_fold env)
  iapply (iwp_stepLang_stmt_singleton (euParH env) enumUnionTermPost
    (LeakPost := enumUnionTermPost .MemoryLeak)
    (euMainFrame (euLocs2 retPtr muPtr) (euBb 0) 2) .Enabled [] env _ _ rfl rfl rfl _ _ .rfl)
  iapply (iwp_evalStatement_assign (euParH env) NoErrPost (LeakPost := enumUnionTermPost .MemoryLeak)
    _ env _ _ _ _ .rfl)
  iapply (eu_iwp_wand_emp (eu_evalPlace_union_mu_field0 (euParH env) NoErrPost
    (LeakPost := enumUnionTermPost .MemoryLeak) env (euMainFrame (euLocs2 retPtr muPtr) (euBb 0) 2)
    muPtr rfl rfl hmu_inb0))
  iintro %res %hs2_d
  rcases res with ⟨⟨dpl2, dty2⟩, th2_d⟩
  injection hs2_d with hpt2 hth2_d; injection hpt2 with hdpl2 hdty2; subst hdpl2 hdty2 hth2_d; dsimp only
  iapply (eu_iwp_wand_emp (iwp_evalValue_constant_int (euParH env) NoErrPost
    (LeakPost := enumUnionTermPost .MemoryLeak) (euMainTh (euLocs2 retPtr muPtr) (euBb 0) 2) env 42 euI32Ty))
  iintro %res %hs2_v
  rcases res with ⟨⟨v2, vt2⟩, th2_v⟩
  injection hs2_v with hvt2 hth2_v; injection hvt2 with hv2 hvt2_t; subst hv2 hvt2_t hth2_v; dsimp only
  isplitr; · ipureintro; exact ⟨rfl, eu_widePtrWf, eu_i32_wf env.prog⟩
  isplitl [HmuF_u]; · iexact HmuF_u
  isplitr; · iapply (eu_valValid_i32 env 42 (by decide)); itrivial
  iintro HmuI32
  ihave ⟨%bs42, %hbs42_enc, HmuP42⟩ :=
    (place_pts_maybeUninit_of_field X86_64 env (euPlace muPtr) (.own 1) (.Int 42)
      euI32Ty euAl4 [(Size.ZERO, euI32Ty), (Size.ZERO, unitTy)] euSz4 euAl4
      (euMaybeUninitTy_wf env.prog) rfl hmu_al) $$ HmuI32
  have hbs42_eq : bs42 = euI32Bytes 42 := ITree.ret.inj (hbs42_enc.symm.trans eu_encode_i32_42)
  subst hbs42_eq
  iexists [], (euMainFrame (euLocs2 retPtr muPtr) (euBb 0) 2)
  isplitr; · ipureintro; rfl
  dsimp only [List.nil_append]
  rw [show (2 : Int) + 1 = 3 from rfl]
  iapply eu_step_fupd_intro
  isplitr; · ipureintro; rfl
  -- Stmt 3: `StorageLive euTmp`
  iapply (hstepSL (euLocs2 retPtr muPtr) 3 euTmp euI32Ty euSz4 euAl4 rfl rfl rfl rfl rfl (by decide))
  iintro %tmpId %tmpPtr ⟨%htmp_pos, %htmp_al, %htmp_prov, %htmp_inb4⟩ #HtmpI HtmpA HtmpSl
  ihave HtmpU := eu_slice_to_place_pts_uninit env tmpId tmpPtr euI32Ty euSz4 euAl4 htmp_prov rfl htmp_al $$ [HtmpSl]
  · isplitr; · iexact HtmpI
    iexact HtmpSl
  rw [show (euLocs2 retPtr muPtr).insertOnly euTmp tmpPtr = euLocs3 retPtr muPtr tmpPtr from rfl]
  rw [show (3 : Int) + 1 = 4 from rfl]
  -- Stmt 4: `euTmp = Load (Field (Local euMu) 0)`
  ihave HmuF42 : place_pts X86_64 env (euPlace muPtr) (.own 1) (.Int 42) euI32Ty $$ [HmuP42]
  · iapply (place_pts_maybeUninit_to_field X86_64 env (euPlace muPtr) (.own 1) (euI32Bytes 42)
      (.Int 42) euI32Ty euAl4 [(Size.ZERO, euI32Ty), (Size.ZERO, unitTy)] euSz4 euAl4
      (euMaybeUninitTy_wf env.prog) rfl hmu_al eu_encode_i32_42)
    isplitl [HmuP42]; · iexact HmuP42
    iapply (eu_valValid_i32 env 42 (by decide)); itrivial
  iapply (eu_par_step_fold env)
  iapply (iwp_stepLang_stmt_singleton (euParH env) enumUnionTermPost
    (LeakPost := enumUnionTermPost .MemoryLeak)
    (euMainFrame (euLocs3 retPtr muPtr tmpPtr) (euBb 0) 4) .Enabled [] env _ _ rfl rfl rfl _ _ .rfl)
  iapply (iwp_evalStatement_assign (euParH env) NoErrPost (LeakPost := enumUnionTermPost .MemoryLeak)
    _ env _ _ _ _ .rfl)
  iapply (eu_iwp_wand_emp (iwp_evalPlace_local (euParH env) NoErrPost
    (LeakPost := enumUnionTermPost .MemoryLeak) (euMainTh (euLocs3 retPtr muPtr tmpPtr) (euBb 0) 4)
    env euTmp (euMainFrame (euLocs3 retPtr muPtr tmpPtr) (euBb 0) 4) euI32Ty tmpPtr rfl rfl rfl))
  iintro %res %hs4_d
  rcases res with ⟨⟨dpl4, dty4⟩, th4_d⟩
  injection hs4_d with hpt4 hth4_d; injection hpt4 with hdpl4 hdty4; subst hdpl4 hdty4 hth4_d; dsimp only
  iapply (iwp_evalValue_load_noSafePtrs (euParH env) NoErrPost
    (LeakPost := enumUnionTermPost .MemoryLeak) _ env _ _ _ .rfl)
  iapply (eu_iwp_wand_emp (eu_evalPlace_union_mu_field0 (euParH env) NoErrPost
    (LeakPost := enumUnionTermPost .MemoryLeak) env (euMainFrame (euLocs3 retPtr muPtr tmpPtr) (euBb 0) 4)
    muPtr rfl rfl hmu_inb0))
  iintro %res %hs4_s
  rcases res with ⟨⟨spl4, sty4⟩, th4_s⟩
  injection hs4_s with hps4 hths4; injection hps4 with hspl4 hsty4; subst hspl4 hsty4 hths4; dsimp only
  iexists (.own 1), (.Int 42)
  isplitr; · ipureintro; exact ⟨eu_i32_wf env.prog, eu_i32_noSafe⟩
  isplitl [HmuF42]; · iexact HmuF42
  iintro HmuF42'
  ihave ⟨%bs42', %hbs42'_enc, HmuP42'⟩ :=
    (place_pts_maybeUninit_of_field X86_64 env (euPlace muPtr) (.own 1) (.Int 42)
      euI32Ty euAl4 [(Size.ZERO, euI32Ty), (Size.ZERO, unitTy)] euSz4 euAl4
      (euMaybeUninitTy_wf env.prog) rfl hmu_al) $$ HmuF42'
  have hbs42'_eq : bs42' = euI32Bytes 42 := ITree.ret.inj (hbs42'_enc.symm.trans eu_encode_i32_42)
  subst hbs42'_eq
  isplitr; · ipureintro; exact ⟨rfl, eu_widePtrWf, eu_i32_wf env.prog⟩
  isplitl [HtmpU]; · iexact HtmpU
  isplitr; · iapply (eu_valValid_i32 env 42 (by decide)); itrivial
  iintro HtmpP
  iexists [], (euMainFrame (euLocs3 retPtr muPtr tmpPtr) (euBb 0) 4)
  isplitr; · ipureintro; rfl
  dsimp only [List.nil_append]
  rw [show (4 : Int) + 1 = 5 from rfl]
  iapply eu_step_fupd_intro
  isplitr; · ipureintro; rfl
  -- Stmt 5: `StorageLive euOpt`
  iapply (hstepSL (euLocs3 retPtr muPtr tmpPtr) 5 euOpt euOptionI32Ty euSz8 euAl4 rfl rfl rfl rfl rfl (by decide))
  iintro %optId %optPtr ⟨%hopt_pos, %hopt_al, %hopt_prov, %hopt_inb8⟩ #HoptI HoptA HoptSl
  icases (eu_opt_split_init env optId optPtr hopt_al hopt_prov) $$ [HoptA HoptSl] with
    ⟨#HoptM, HoptPib, HoptTag0, HoptPayU⟩
  · isplitr; · iexact HoptI
    isplitl [HoptA]; · iexact HoptA
    iexact HoptSl
  rw [show (euLocs3 retPtr muPtr tmpPtr).insertOnly euOpt optPtr = euLocs4 retPtr muPtr tmpPtr optPtr from rfl]
  rw [show (5 : Int) + 1 = 6 from rfl]
  -- Stmt 6: `(Downcast (Local euOpt) 1).0 = Load euTmp`
  have hopt_inb4 : SpecInt.inBounds (optPtr.addr + 4) .Unsigned (Target.ptrSize X86_64) = true :=
    eu_inbounds4_of_add8 hopt_pos hopt_inb8
  have hopt_inb0 : SpecInt.inBounds optPtr.addr .Unsigned (Target.ptrSize X86_64) = true :=
    eu_inbounds_of_add hopt_pos (by decide) hopt_inb8
  icases (eu_opt_pib_8_to_4 optPtr (.own 1)) $$ HoptPib with ⟨HoptPib4, HoptPib8⟩
  iapply (eu_par_step_fold env)
  iapply (iwp_stepLang_stmt_singleton (euParH env) enumUnionTermPost
    (LeakPost := enumUnionTermPost .MemoryLeak)
    (euMainFrame (euLocs4 retPtr muPtr tmpPtr optPtr) (euBb 0) 6) .Enabled [] env _ _ rfl rfl rfl _ _ .rfl)
  iapply (iwp_evalStatement_assign (euParH env) NoErrPost (LeakPost := enumUnionTermPost .MemoryLeak)
    _ env _ _ _ _ .rfl)
  iapply (eu_iwp_wand_of (eu_evalPlace_downcast_opt_field (euParH env) NoErrPost
    (LeakPost := enumUnionTermPost .MemoryLeak) env
    (euMainFrame (euLocs4 retPtr muPtr tmpPtr optPtr) (euBb 0) 6)
    optPtr (.own 1) rfl rfl hopt_inb4)) $$ [HoptPib4]
  · iexact HoptPib4
  iintro %res ⟨%hs6_d, HoptPib4'⟩
  rcases res with ⟨⟨dpl6, dty6⟩, th6_d⟩
  injection hs6_d with hpt6 hth6_d; injection hpt6 with hdpl6 hdty6; subst hdpl6 hdty6 hth6_d; dsimp only
  ihave HoptPib' := HoptPib8 $$ HoptPib4'
  iapply (eu_iwp_wand_of (iwp_evalValue_load_local_noSafePtrs (euParH env) NoErrPost
    (LeakPost := enumUnionTermPost .MemoryLeak) (euMainTh (euLocs4 retPtr muPtr tmpPtr optPtr) (euBb 0) 6)
    env (euMainFrame (euLocs4 retPtr muPtr tmpPtr optPtr) (euBb 0) 6) euTmp euI32Ty tmpPtr (.own 1) (.Int 42)
    rfl rfl rfl (eu_i32_wf env.prog) eu_i32_noSafe)) $$ HtmpP
  iintro %res ⟨%hs6_v, HtmpP'⟩
  rcases res with ⟨⟨v6, vt6⟩, th6_v⟩
  injection hs6_v with hvt6 hth6_v; injection hvt6 with hv6 hvt6_t; subst hv6 hvt6_t hth6_v; dsimp only
  isplitr; · ipureintro; exact ⟨rfl, eu_widePtrWf, eu_i32_wf env.prog⟩
  isplitl [HoptPayU]; · iexact HoptPayU
  isplitr; · iapply (eu_valValid_i32 env 42 (by decide)); itrivial
  iintro HoptPayP
  iexists [], (euMainFrame (euLocs4 retPtr muPtr tmpPtr optPtr) (euBb 0) 6)
  isplitr; · ipureintro; rfl
  dsimp only [List.nil_append]
  rw [show (6 : Int) + 1 = 7 from rfl]
  iapply eu_step_fupd_intro
  isplitr; · ipureintro; rfl
  -- Stmt 7: `SetDiscriminant (Local euOpt) 1`
  icases (eu_opt_payload_to_slices env optId optPtr hopt_prov) $$ [HoptPayP] with
    ⟨%bytes0, %henc0, Hval0, Hgaps0⟩
  · isplitr; · iexact HoptI
    iexact HoptPayP
  iapply (eu_par_step_fold env)
  iapply (iwp_stepLang_stmt_singleton (euParH env) enumUnionTermPost
    (LeakPost := enumUnionTermPost .MemoryLeak)
    (euMainFrame (euLocs4 retPtr muPtr tmpPtr optPtr) (euBb 0) 7) .Enabled [] env _ _ rfl rfl rfl _ _ .rfl)
  iapply (iwp_evalStatement_setDiscriminant_recombine (euParH env) NoErrPost
    (LeakPost := enumUnionTermPost .MemoryLeak) _ env _ _ _ _ .rfl)
  iapply (eu_iwp_wand_emp (iwp_evalPlace_local (euParH env) NoErrPost
    (LeakPost := enumUnionTermPost .MemoryLeak) (euMainTh (euLocs4 retPtr muPtr tmpPtr optPtr) (euBb 0) 7)
    env euOpt (euMainFrame (euLocs4 retPtr muPtr tmpPtr optPtr) (euBb 0) 7) euOptionI32Ty optPtr rfl rfl rfl))
  iintro %res %hs7
  rcases res with ⟨⟨pl7, ty7⟩, th7⟩
  injection hs7 with hpt7 hth7; injection hpt7 with hpl7 hty7; subst hpl7 hty7 hth7; dsimp only
  let var1 : Variant := ⟨euSomeTy, { entries := [(Size.ZERO, (euU32Int, 1))] }⟩
  iexists euOptionVariants, euU32Int, euOptionDiscr, euSz8, euAl4, var1, optId, ⟨0⟩,
    (.Tuple [.Int 42]), bytes0, (.own 1)
  isplitr
  · ipureintro
    exact ⟨rfl, euOptionI32Ty_wf env.prog, rfl, henc0, by decide, hopt_inb0, hopt_inb8⟩
  isplitr; · iexact HoptM
  isplitl [Hval0]; · iexact Hval0
  isplitl [Hgaps0]; · iexact Hgaps0
  isplitl [HoptTag0]
  · iapply (BigSepL.bigSepL_cons (PROP := IProp MiniRustParGF)).mpr
    isplitl [HoptTag0]
    · iexists (List.replicate 4 .Uninit)
      isplitr; · ipureintro; rfl
      rw [show (⟨({ raw := 0 } : Offset).bytesNat + Size.ZERO.bytesNat⟩ : Offset) = ⟨0⟩ by rfl]
      iexact HoptTag0
    rw [(BigSepL.bigSepL_nil (PROP := IProp MiniRustParGF)).to_eq]; itrivial
  isplitl [HoptPib']; · dsimp only [ThinPointer.widen, euSz8, Size.fromBytesConst, Size.bytes]; iexact HoptPib'
  iintro HoptP HoptPib''
  iexists [], (euMainFrame (euLocs4 retPtr muPtr tmpPtr optPtr) (euBb 0) 7)
  isplitr; · ipureintro; rfl
  dsimp only [List.nil_append]
  rw [show (7 : Int) + 1 = 8 from rfl]
  iapply eu_step_fupd_intro
  isplitr; · ipureintro; rfl
  -- Stmt 8: `StorageLive euDiscr`
  iapply (hstepSL (euLocs4 retPtr muPtr tmpPtr optPtr) 8 euDiscr euU32Ty euSz4 euAl4 rfl rfl rfl rfl rfl (by decide))
  iintro %discrId %discrPtr ⟨%hdiscr_pos, %hdiscr_al, %hdiscr_prov, _⟩ #HdiscrI HdiscrA HdiscrSl
  ihave HdiscrU := eu_slice_to_place_pts_uninit env discrId discrPtr euU32Ty euSz4 euAl4 hdiscr_prov rfl hdiscr_al $$ [HdiscrSl]
  · isplitr; · iexact HdiscrI
    iexact HdiscrSl
  rw [show (euLocs4 retPtr muPtr tmpPtr optPtr).insertOnly euDiscr discrPtr =
    euLocs5 retPtr muPtr tmpPtr optPtr discrPtr from rfl]
  rw [show (8 : Int) + 1 = 9 from rfl]
  -- Stmt 9: `euDiscr = GetDiscriminant (Local euOpt)`
  iapply (eu_par_step_fold env)
  iapply (iwp_stepLang_stmt_singleton (euParH env) enumUnionTermPost
    (LeakPost := enumUnionTermPost .MemoryLeak)
    (euMainFrame (euLocs5 retPtr muPtr tmpPtr optPtr discrPtr) (euBb 0) 9) .Enabled [] env _ _ rfl rfl rfl _ _ .rfl)
  iapply (iwp_evalStatement_assign (euParH env) NoErrPost (LeakPost := enumUnionTermPost .MemoryLeak)
    _ env _ _ _ _ .rfl)
  iapply (eu_iwp_wand_emp (iwp_evalPlace_local (euParH env) NoErrPost
    (LeakPost := enumUnionTermPost .MemoryLeak)
    (euMainTh (euLocs5 retPtr muPtr tmpPtr optPtr discrPtr) (euBb 0) 9)
    env euDiscr (euMainFrame (euLocs5 retPtr muPtr tmpPtr optPtr discrPtr) (euBb 0) 9) euU32Ty discrPtr rfl rfl rfl))
  iintro %res %hs9_d
  rcases res with ⟨⟨dpl9, dty9⟩, th9_d⟩
  injection hs9_d with hpt9 hth9_d; injection hpt9 with hdpl9 hdty9; subst hdpl9 hdty9 hth9_d; dsimp only
  iapply (iwp_evalValue_getDiscriminant (euParH env) NoErrPost
    (LeakPost := enumUnionTermPost .MemoryLeak)
    (euMainTh (euLocs5 retPtr muPtr tmpPtr optPtr discrPtr) (euBb 0) 9) env (.Local euOpt) _ _ .rfl)
  iapply (eu_iwp_wand_emp (iwp_evalPlace_local (euParH env) NoErrPost
    (LeakPost := enumUnionTermPost .MemoryLeak)
    (euMainTh (euLocs5 retPtr muPtr tmpPtr optPtr discrPtr) (euBb 0) 9)
    env euOpt (euMainFrame (euLocs5 retPtr muPtr tmpPtr optPtr discrPtr) (euBb 0) 9) euOptionI32Ty optPtr rfl rfl rfl))
  iintro %res %hs9_p
  rcases res with ⟨⟨pl9, ty9⟩, th9_p⟩
  injection hs9_p with hpt9p hth9_p; injection hpt9p with hpl9 hty9; subst hpl9 hty9 hth9_p; dsimp only
  iexists euOptionVariants, euU32Int, euOptionDiscr, euSz8, euAl4, (.own 1), (.own 1), 1, (.Tuple [.Int 42])
  isplitr
  · ipureintro; exact ⟨rfl, euOptionI32Ty_wf env.prog, by decide, hopt_inb0, hopt_inb8⟩
  isplitl [HoptP]; · iexact HoptP
  isplitl [HoptPib'']; · dsimp only [ThinPointer.widen]; iexact HoptPib''
  iintro HoptP' HoptPib'''
  isplitr; · ipureintro; exact ⟨rfl, eu_widePtrWf, eu_u32_wf env.prog⟩
  isplitl [HdiscrU]; · iexact HdiscrU
  isplitr; · iapply (eu_valValid_u32 env 1 (by decide)); itrivial
  iintro HdiscrP
  iexists [], (euMainFrame (euLocs5 retPtr muPtr tmpPtr optPtr discrPtr) (euBb 0) 9)
  isplitr; · ipureintro; rfl
  dsimp only [List.nil_append]
  rw [show (9 : Int) + 1 = 10 from rfl]
  iapply eu_step_fupd_intro
  isplitr; · ipureintro; rfl
  -- Stmt 10: `StorageLive euCond`
  iapply (hstepSL (euLocs5 retPtr muPtr tmpPtr optPtr discrPtr) 10 euCond .Bool
    (Size.fromBytesConst 1) Align.ONE rfl rfl rfl rfl rfl (by decide))
  iintro %condId %condPtr ⟨%hcond_pos, %hcond_al, %hcond_prov, _⟩ #HcondI HcondA HcondSl
  ihave HcondU := eu_slice_to_place_pts_uninit env condId condPtr .Bool
    (Size.fromBytesConst 1) Align.ONE hcond_prov rfl hcond_al $$ [HcondSl]
  · isplitr; · iexact HcondI
    iexact HcondSl
  rw [show (euLocs5 retPtr muPtr tmpPtr optPtr discrPtr).insertOnly euCond condPtr =
    euLocs6 retPtr muPtr tmpPtr optPtr discrPtr condPtr from rfl]
  rw [show (10 : Int) + 1 = 11 from rfl]
  let locs := euLocs6 retPtr muPtr tmpPtr optPtr discrPtr condPtr
  -- Stmt 11: `euCond = BinOp (Rel Eq) (Load euDiscr) (Constant 1)`
  iapply (eu_par_step_fold env)
  iapply (iwp_stepLang_stmt_singleton (euParH env) enumUnionTermPost
    (LeakPost := enumUnionTermPost .MemoryLeak)
    (euMainFrame locs (euBb 0) 11) .Enabled [] env _ _ rfl rfl rfl _ _ .rfl)
  iapply (iwp_evalStatement_assign (euParH env) NoErrPost (LeakPost := enumUnionTermPost .MemoryLeak)
    _ env _ _ _ _ .rfl)
  iapply (eu_iwp_wand_emp (iwp_evalPlace_local (euParH env) NoErrPost
    (LeakPost := enumUnionTermPost .MemoryLeak) (euMainTh locs (euBb 0) 11)
    env euCond (euMainFrame locs (euBb 0) 11) .Bool condPtr rfl rfl rfl))
  iintro %res %hs11_d
  rcases res with ⟨⟨dpl11, dty11⟩, th11_d⟩
  injection hs11_d with hpt11 hth11_d; injection hpt11 with hdpl11 hdty11; subst hdpl11 hdty11 hth11_d; dsimp only
  iapply (iwp_evalValue_binOp_rel_int (euParH env) NoErrPost
    (LeakPost := enumUnionTermPost .MemoryLeak) _ env _ _ _ _ _ .rfl)
  iapply (eu_iwp_wand_of (iwp_evalValue_load_local_noSafePtrs (euParH env) NoErrPost
    (LeakPost := enumUnionTermPost .MemoryLeak) (euMainTh locs (euBb 0) 11)
    env (euMainFrame locs (euBb 0) 11) euDiscr euU32Ty discrPtr (.own 1) (.Int 1)
    rfl rfl rfl (eu_u32_wf env.prog) eu_u32_noSafe)) $$ HdiscrP
  iintro %res ⟨%hs11_l, HdiscrP'⟩
  rcases res with ⟨⟨lv11, lty11⟩, th11_l⟩
  injection hs11_l with hlv11 hth11_l; injection hlv11 with hlv11_v hlv11_t
  subst hlv11_v hlv11_t hth11_l; dsimp only
  iapply (eu_iwp_wand_emp (iwp_evalValue_constant_int (euParH env) NoErrPost
    (LeakPost := enumUnionTermPost .MemoryLeak) (euMainTh locs (euBb 0) 11) env 1 euU32Ty))
  iintro %res %hs11_r
  rcases res with ⟨⟨rv11, rty11⟩, th11_r⟩
  injection hs11_r with hrv11 hth11_r; injection hrv11 with hrv11_v hrv11_t
  subst hrv11_v hrv11_t hth11_r; dsimp only
  iexists euU32Int, 1, 1
  isplitr; · ipureintro; exact ⟨rfl, rfl, rfl⟩
  rw [show GlobalEnv.evalRelOp .Eq (compare (1 : Int) 1) = (.Bool true, .Bool) from rfl]
  isplitr; · ipureintro; exact ⟨rfl, eu_widePtrWf, eu_bool_wf env.prog⟩
  isplitl [HcondU]; · iexact HcondU
  isplitr; · iapply (eu_valValid_bool env true); itrivial
  iintro HcondP
  iexists [], (euMainFrame locs (euBb 0) 11)
  isplitr; · ipureintro; rfl
  dsimp only [List.nil_append]
  rw [show (11 : Int) + 1 = 12 from rfl]
  iapply eu_step_fupd_intro
  isplitr; · ipureintro; rfl
  -- `bb0`, terminator: `Assume [Load euCond]` → `bb1`
  iapply (eu_par_step_fold env)
  iapply (iwp_stepLang_terminator_singleton (euParH env) enumUnionTermPost
    (LeakPost := enumUnionTermPost .MemoryLeak)
    (euMainFrame locs (euBb 0) 12) .Enabled [] env _ rfl rfl _ _ .rfl)
  dsimp only [euBb0Block]
  iapply (iwp_evalTerminator_intrinsic eu_widePtrWf (euParH env) enumUnionTermPost
    (LeakPost := enumUnionTermPost .MemoryLeak) _ env _ _ _ _ _ _ .rfl)
  iapply (eu_iwp_wand_emp (iwp_evalPlace_local (euParH env) NoErrPost
    (LeakPost := enumUnionTermPost .MemoryLeak) (euMainTh locs (euBb 0) 12)
    env euRet (euMainFrame locs (euBb 0) 12) unitTy retPtr rfl rfl rfl))
  iintro %res %hr_a0
  rcases res with ⟨⟨rpl_a0, rty_a0⟩, th_a0⟩
  injection hr_a0 with hpt_a0 hth_a0; injection hpt_a0 with hrpl_a0 hrty_a0
  subst hrpl_a0 hrty_a0 hth_a0; dsimp only
  iapply (eu_mapStateM_cons (euParH env) NoErrPost (LeakPost := enumUnionTermPost .MemoryLeak) env)
  iapply (eu_iwp_wand_of (iwp_evalValue_load_local_noSafePtrs (euParH env) NoErrPost
    (LeakPost := enumUnionTermPost .MemoryLeak) (euMainTh locs (euBb 0) 12)
    env (euMainFrame locs (euBb 0) 12) euCond .Bool condPtr (.own 1) (.Bool true)
    rfl rfl rfl (eu_bool_wf env.prog) eu_bool_noSafe)) $$ HcondP
  iintro %res ⟨%ha_c0, HcondP'⟩
  rcases res with ⟨ac0, th_a1⟩
  injection ha_c0 with hac0 hth_a1; subst hac0 hth_a1; dsimp only
  iapply (eu_mapStateM_nil (euParH env) NoErrPost (LeakPost := enumUnionTermPost .MemoryLeak) env)
  dsimp only
  iapply (eu_iwp_wand_of (iwp_evalIntrinsic_assume_bool (euParH env) NoErrPost
    (LeakPost := enumUnionTermPost .MemoryLeak) (euMainTh locs (euBb 0) 12) env true .Bool))
  · ipureintro; rfl
  iintro %res %hres_a0
  rcases res with ⟨av0, th_a2⟩
  injection hres_a0 with hav0 hth_a2; subst hav0 hth_a2; dsimp only
  iexists (euMainTh locs (euBb 1) 0)
  isplitr; · ipureintro; exact ⟨eu_unit_wf env.prog, rfl⟩
  isplitr; · rw [show (Value.Tuple [] : Value (BasicProvenance Unit)) = unitValue from rfl]; iapply (eu_valValid_unit env); itrivial
  isplitl [Hrp]; · iapply (eu_place_pts_to_uninit env) $$ Hrp
  iintro Hrp'
  rw [show (Value.Tuple [] : Value (BasicProvenance Unit)) = unitValue from rfl] at *
  iapply eu_step_fupd_intro
  isplitr; · ipureintro; rfl
  iapply (eu_bb1_to_exit env retPtr muPtr tmpPtr optPtr discrPtr condPtr
    muId tmpId optId discrId condId hmu_prov htmp_prov hopt_prov hdiscr_prov hcond_prov
    hopt_al hopt_inb4 hstdout)
  isplitr; · iexact HmuI
  isplitl [HmuA]; · iexact HmuA
  isplitr; · iexact HtmpI
  isplitl [HtmpA]; · iexact HtmpA
  isplitr; · iexact HoptI
  isplitl [HoptPib''']; · dsimp only [ThinPointer.widen, euSz8, Size.fromBytesConst, Size.bytes] at *; iexact HoptPib'''
  isplitr; · iexact HdiscrI
  isplitl [HdiscrA]; · iexact HdiscrA
  isplitr; · iexact HcondI
  isplitl [HcondA]; · iexact HcondA
  isplitl [Hrp']; · iexact Hrp'
  isplitl [HmuP42']; · dsimp only [euMaybeUninitTy]; iexact HmuP42'
  isplitl [HtmpP']; · iexact HtmpP'
  isplitl [HoptP']; · iexact HoptP'
  isplitl [HdiscrP']; · iexact HdiscrP'
  isplitl [HcondP']; · iexact HcondP'
  isplitl [Hout]; · iexact Hout
  iexact Herr

end EnumUnionProof

/-! ## Section 4: Closed End-to-End Adequacy via `minirust_iris_par_verify_io_step_gen` -/

section ClosedEnumUnionAdequacy

/-- Closed Iris-Lean end-to-end I/O safety theorem for `enumUnionProg` via
`minirust_iris_par_verify_io_step_gen`. -/
theorem enumUnionProg_safe_io :
    SafeStepsIO (fun s => (Machine.step s).run) enumUnionTermOk "" ""
      (Machine.new (BasicMem X86_64) enumUnionProg () .Stdout .Stderr).run :=
  minirust_iris_par_verify_io_step_gen (hlc := .hasNoLC) (GF := MiniRustParGF)
    enumUnionProg enumUnionProg_initOk
    (fun [InvGS_gen .hasNoLC MiniRustParGF] [OutputGS MiniRustParGF]
         [ThreadStatusGS MiniRustParGF] [ParLockGS MiniRustParGF] => enumUnionTermPost)
    enumUnionTermOk
    (fun info out err => enumUnionTermPost_sound info out err)
    (by intro _ _ _ _; unfold enumUnionTermPost; ipureintro; trivial)
    (fun m₀ start_fn ret_ty t₀ retPtr retId => by
      iintro %hpost Hres _ _ Hout Herr
      have hsf : start_fn = euMainFn := by
        have h0 := hpost.start_fn_eq
        have h1 : enumUnionProg.functions.get enumUnionProg.start = some euMainFn := rfl
        rw [h1] at h0; exact Option.some.inj h0.symm
      have hrty : ret_ty = unitTy := by
        have h0 := hpost.ret_ty_eq; rw [hsf] at h0
        have h1 : euMainFn.locals.get euMainFn.ret = some unitTy := rfl
        rw [h1] at h0; exact Option.some.inj h0.symm
      have ht0 : t₀ = euMainTh (euLocs1 retPtr) (euBb 0) 0 := by
        cases t₀
        have hst := hpost.t0_state_eq; have hsk := hpost.t0_stack_eq; have huw := hpost.t0_unwind_eq
        dsimp at hst hsk huw; rw [hst, hsk, huw, hsf]; rfl
      rw [ht0]
      have hunfold : prog_init_resources (GF := MiniRustParGF) X86_64 m₀.toGlobalEnv ret_ty retPtr retId ⊢
          place_pts_uninit X86_64 m₀.toGlobalEnv (euPlace retPtr) (.own 1) ret_ty := by
        unfold prog_init_resources
        iintro ⟨_, _, HretU, _⟩
        iexact HretU
      ihave HretU := hunfold $$ Hres
      have hunit : place_pts_uninit X86_64 m₀.toGlobalEnv (euPlace retPtr) (.own 1) ret_ty ⊢@{IProp MiniRustParGF}
          place_pts X86_64 m₀.toGlobalEnv (euPlace retPtr) (.own 1) unitValue unitTy := by
        rw [hrty]; exact eu_unit_uninit_to_pts m₀.toGlobalEnv (euPlace retPtr)
      ihave Hrp := hunit $$ HretU
      iapply (eu_bb0_to_exit m₀.toGlobalEnv retPtr hpost.stdout_eq)
      isplitl [Hrp]; · iexact Hrp
      isplitl [Hout]; · iexact Hout
      iexact Herr)

/-- End-to-end execution soundness for `enumUnionProg`: for ALL `seed` and ALL `maxSteps`,
execution never hits spec panic or UB, and on termination prints `"42\n"` with empty stderr. -/
theorem enumUnionProg_exec_prints_42 (seed maxSteps : Nat) :
    let r := runBasicProgramPure X86_64 enumUnionProg seed maxSteps
    (∀ msg, r.outcome ≠ .SpecPanic msg) ∧
      (∀ info, r.outcome = .Terminated info → enumUnionTermOk info r.stdout r.stderr) ∧
      ((r.outcome = .Terminated .MachineStop ∨ r.outcome = .Terminated .MemoryLeak) →
        r.stdout = enumUnionExpectedStdout ∧ r.stderr = "") := by
  have h := runBasicProgramPure_no_ub_or_panic_io_of_safeStepsIO X86_64 enumUnionProg
    enumUnionProg_noInt2Ptr enumUnionProg_safe_io seed maxSteps
  refine ⟨h.1, h.2, fun hterm => ?_⟩
  rcases hterm with hms | hml
  · exact h.2 .MachineStop hms
  · exact h.2 .MemoryLeak hml

end ClosedEnumUnionAdequacy

end MiniRust.Iris
