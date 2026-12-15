/-
  Wave-5 End-to-End Closed-World Adequacy (`Aeneas.IrisWP.AeneasAdequacy`, Milestone `M79`).

  Connects `M78` (`LinkedCharonCrate`) and `M66` (`CrateFnSpecsCharon`) to `Proofs.LLBC.Adequacy`
  and `Proofs.LLBC.ImportedAdequacy`, delivering:
  1. **Closed Functor Bundle (`AeneasGF`) & Unified `AeneasStdlibPreG` Typeclass**:
     Extends `LLBCGF` via `LLBC.extendLLBCGF` with `CellValF` (`CellLibGS`) and `ArcGhostF`
     (`ArcLibGS`), enabling one-line instantiation of `Box`, `Vec`, `Cell`, `Arc`, and `SpinMutex`.
  2. **Unified `aeneasTermPost` (`allowAbort : Bool`) & Mask-Split `makeStartFunction` Bridge**:
     - `aeneasTermPost_noUb`: proves `aeneasTermPost ... (.Ub msg) ⊢ ⌜False⌝` (`hNoUb` for `M59`/`M66`)
       in 1 line (`exact .rfl`)!
     - `threadWP_makeStartFunction_of_lfn_spec_sub`: parameterizes `makeStartFunction` over an
       arbitrary pool mask `F` (so `F := ⊤ \ ↑unsyncN` leaves `NaPool γt (↑unsyncN)` cleanly inside
       `aeneasPolyFnSpec.Pre`/`Post`, with **0 edits** to `Proofs/LLBC/Adequacy.lean`!).
  3. **Flagship End-to-End Adequacy (`aeneas_imported_crate_adequacy_x86_64`)**:
     Proves zero panic, zero UB (`≠ .Ub`), zero `IllFormed`, exact `ExpectedIO` refinement on
     `.MachineStop`/`.MemoryLeak`, and strict `allowAbort = false → info ≠ .Abort` over concrete
     `import_llbc` MiniRust programs (`prog : MiniRust.Program`) under `[propext, Classical.choice,
     Quot.sound]` only, plus universal-oracle polymorphic adequacy (`aeneas_poly_universal_oracle_adequacy_x86_64`).
-/
import PolyMiniRust.MonoSpec
import Tools.LlbcRegSyntax
import Proofs.LLBC.Adequacy
import Proofs.LLBC.ImportedAdequacy
import Proofs.Aeneas.IrisWP.OwnStateSpecs
import Proofs.Aeneas.IrisWP.StaticGlobals
import Proofs.LLBC.Lib.CellAndArc
import Proofs.Aeneas.LinkedCrate

set_option autoImplicit false
set_option relaxedAutoImplicit false

local stepindex Nat

namespace Aeneas.IrisWP

open _root_.Iris _root_.Iris.Std _root_.Iris.Algebra _root_.Iris.BI _root_.Iris.ProofMode
open _root_.IrisITree
open _root_.Specr _root_.MiniRust _root_.MiniRust.Poly _root_.MiniRust.Iris
open _root_.MiniRust.LLBC (
  TypeDeclId FunDeclId GlobalDeclId TraitDeclId TraitImplId VariantId FieldId
  LocalId BbId TypeVarId ConstVarId TraitClauseId AssocTypeId AssocConstId MethodId
  IntTy UIntTy IntegerTy IntegerValue ScalarTy TargetInfo RefKind BuiltinTy DbVar
  OverflowMode BinOp BorrowKind BuiltinFunId NullOp DropKind ItemMeta MarkerTraits
  GlobalReloc RawDiscriminator RawReprOptions RuntimeChecks
)
open _root_.MiniRust.LLBC.Reg
open _root_.LLBC _root_.LLBC.Poly _root_.LLBC.IrisExt _root_.LLBC.Lib
open _root_.Aeneas.HiRel _root_.Aeneas.Stdlib _root_.Aeneas.Sym _root_.Aeneas.ITree

/-! ## Section 1: Closed Functor Bundle `AeneasGF` & `AeneasStdlibPreG` -/

section AeneasFunctorBundle

/-- Closed `BundledGFunctors` extending `LLBCGF` with `CellValF` (slot `0`) and `ArcGhostF`
    (slot `1`), supporting `BasicMemGS`, `LLBCBaseGS`, `CellLibGS`, `ArcLibGS`, `Vec`, `Box`,
    and `SpinMutex` simultaneously in closed end-to-end adequacy proofs. -/
noncomputable def AeneasGF : BundledGFunctors :=
  LLBC.extendLLBCGF fun k =>
    match k with
    | 0 => ⟨CellValF⟩
    | _ => ⟨ArcGhostF⟩

instance : WsatGpreS AeneasGF := inferInstanceAs (WsatGpreS (LLBC.extendLLBCGF _))
instance : LcGpreS AeneasGF := inferInstanceAs (LcGpreS (LLBC.extendLLBCGF _))
instance : InvGpreS AeneasGF := inferInstanceAs (InvGpreS (LLBC.extendLLBCGF _))
instance : BasicMemPreG AeneasGF := inferInstanceAs (BasicMemPreG (LLBC.extendLLBCGF _))
instance : TokenG AeneasGF := inferInstanceAs (TokenG (LLBC.extendLLBCGF _))
instance : OutputPreG AeneasGF := inferInstanceAs (OutputPreG (LLBC.extendLLBCGF _))
instance : ThreadStatusPreG AeneasGF := inferInstanceAs (ThreadStatusPreG (LLBC.extendLLBCGF _))
instance : ParLockPreG AeneasGF := inferInstanceAs (ParLockPreG (LLBC.extendLLBCGF _))
instance : LLBCBasePreG AeneasGF := inferInstanceAs (LLBCBasePreG (LLBC.extendLLBCGF _))

instance : CellLibGS AeneasGF where
  cellValElem := LLBC.extendLLBCGF_extra _ 0 rfl

instance : ArcLibGS AeneasGF where
  arcElem := LLBC.extendLLBCGF_extra _ 1 rfl

/-- Bundled open-`GF` pre-GS typeclass combining `LLBC` + `CellLibGS` + `ArcLibGS`. -/
class AeneasStdlibPreG (GF : BundledGFunctors) extends
    InvGpreS GF, BasicMemPreG GF, OutputPreG GF, ThreadStatusPreG GF,
    ParLockPreG GF, TokenG GF, LLBCBasePreG GF, CellLibGS GF, ArcLibGS GF where

instance : AeneasStdlibPreG AeneasGF where

end AeneasFunctorBundle

/-! ## Section 2: `aeneasTermPost`, `hNoUb`, & Mask-Split `makeStartFunction` Bridge -/

section TermPostAndStartBridge

/-- Unified termination postcondition (`D6`, `Plan §6.2`) shared across `wpWith`, `LAstWP`,
    `lfn_wp`, and `ImportedAdequacy`:
    - `.MachineStop` / `.MemoryLeak` assert `ExpectedIO out err`;
    - `.Deadlock` is allowed (`True`);
    - `.Abort` is allowed iff `allowAbort = true`;
    - `.Ub _` and `.IllFormed _` are strictly `False` (`hNoUb`). -/
noncomputable def aeneasTermPost {GF : BundledGFunctors} {hlc : HasLC}
    [InvGS_gen hlc GF] [OutputGS GF]
    (allowAbort : Bool) (ExpectedIO : String → String → Prop) : TerminationInfo → IProp GF
  | .MachineStop | .MemoryLeak =>
    iprop(∀ out err, output_interp out err ={⊤}=∗ ⌜ExpectedIO out err⌝)
  | .Deadlock => iprop(True)
  | .Abort => if allowAbort then iprop(True) else iprop(False)
  | .Ub _ | .IllFormed _ => iprop(False)

/-- Pure machine termination predicate corresponding to `aeneasTermPost allowAbort ExpectedIO`. -/
def aeneasTermOk (allowAbort : Bool) (ExpectedIO : String → String → Prop)
    (info : TerminationInfo) (out err : String) : Prop :=
  ((info = .MachineStop ∨ info = .MemoryLeak) ∧ ExpectedIO out err) ∨
  info = .Deadlock ∨
  (allowAbort = true ∧ info = .Abort)

/-- Immediate `hNoUb` witness (`∀ msg, aeneasTermPost ... (.Ub msg) ⊢ ⌜False⌝`) for `M59` & `M66`. -/
theorem aeneasTermPost_noUb {GF : BundledGFunctors} {hlc : HasLC}
    [InvGS_gen hlc GF] [OutputGS GF]
    (allowAbort : Bool) (ExpectedIO : String → String → Prop) :
    ∀ msg, aeneasTermPost (GF := GF) allowAbort ExpectedIO (.Ub msg) ⊢@{IProp GF} ⌜False⌝ :=
  fun _ => .rfl

/-- Bridge `output_interp out err ∗ aeneasTermPost ... info ⊢ |={⊤}=> ⌜aeneasTermOk ... info out err⌝`
    matching `ImportedAdequacy.llbc_verified_program_*`. -/
theorem aeneasTermPost_elim {GF : BundledGFunctors} {hlc : HasLC}
    [InvGS_gen hlc GF] [OutputGS GF]
    (allowAbort : Bool) (ExpectedIO : String → String → Prop)
    (info : TerminationInfo) (out err : String) :
    iprop(output_interp out err ∗ aeneasTermPost (GF := GF) allowAbort ExpectedIO info) ⊢@{IProp GF}
      |={⊤}=> ⌜aeneasTermOk allowAbort ExpectedIO info out err⌝ := by
  cases info with
  | MachineStop =>
    dsimp only [aeneasTermPost]
    iintro ⟨Hout, Hio⟩
    imod Hio $$ %out %err Hout with %hexp
    imodintro; ipureintro; exact Or.inl ⟨Or.inl rfl, hexp⟩
  | MemoryLeak =>
    dsimp only [aeneasTermPost]
    iintro ⟨Hout, Hio⟩
    imod Hio $$ %out %err Hout with %hexp
    imodintro; ipureintro; exact Or.inl ⟨Or.inr rfl, hexp⟩
  | Deadlock =>
    dsimp only [aeneasTermPost]
    iintro ⟨_, _⟩; imodintro; ipureintro; exact Or.inr (Or.inl rfl)
  | Abort =>
    cases allowAbort with
    | true =>
      dsimp only [aeneasTermPost]
      iintro ⟨_, _⟩; imodintro; ipureintro; exact Or.inr (Or.inr ⟨rfl, rfl⟩)
    | false =>
      simp only [aeneasTermPost, Bool.false_eq_true, ↓reduceIte]
      iintro ⟨_, %hf⟩; exact False.elim hf
  | Ub _ | IllFormed _ =>
    dsimp only [aeneasTermPost]
    iintro ⟨_, %hf⟩; exact False.elim hf

/-- Lift a panic-free functional `wp` specification (`NoErrPost`) cleanly into `aeneasTermPost`
    in 1 step via `wp_to_wpWith` (`Plan §6.2`). -/
theorem aeneas_wp_pure_lift {GF : BundledGFunctors} {hlc : HasLC} [InvGS_gen hlc GF] [OutputGS GF]
    {Eff : _root_.ITree.Effect.{0}} {MSpecs : MagicSpecs GF Eff} {R : Type}
    (allowAbort : Bool) (ExpectedIO : String → String → Prop)
    (t : _root_.ITree.ITree (termE ⊕ₑ Eff) R) (Φ : R → IProp GF) :
    wp MSpecs ⊤ t Φ ⊢@{IProp GF}
      wpWith MSpecs ⊤ (aeneasTermPost allowAbort ExpectedIO) t Φ :=
  wp_to_wpWith (aeneasTermPost allowAbort ExpectedIO)

private theorem makeStart_locals_ret_eq (mainName : FnName) :
    (makeStartFunction mainName).locals.get ⟨mkName 0⟩ = some MiniRust.unitTy := rfl

private theorem makeStart_blocks_0_eq (mainName : FnName) :
    (makeStartFunction mainName).blocks.get ⟨mkName 0⟩ = some {
      statements := []
      terminator := .Call (.Constant (.FnPointer mainName) (.Ptr .FnPtr)) .Rust []
        (.Local ⟨mkName 0⟩) (some ⟨mkName 1⟩) none
      kind := .Regular
    } := rfl

private theorem makeStart_blocks_1_eq (mainName : FnName) :
    (makeStartFunction mainName).blocks.get ⟨mkName 1⟩ = some {
      statements := []
      terminator := .Intrinsic .Exit [] (.Local ⟨mkName 0⟩) none
      kind := .Regular
    } := rfl

/-- Mask-general `makeStartFunction mainName` bridge (`0` edits to `Proofs/LLBC/Adequacy.lean`):
    threads `NaPool γt F` (specifically `F := ⊤ \ ↑unsyncN`) across `Call mainFn` and `.Exit`,
    leaving `NaPool γt (↑unsyncN)` available for `mainSpec.Pre γt []` (`aeneasPolyFnSpec`). -/
theorem threadWP_makeStartFunction_of_lfn_spec_sub
    {T : Type} [Target T] {hlc : HasLC}
    {GF : BundledGFunctors} [InvGS_gen hlc GF] [BasicMemGS T GF] [OutputGS GF]
    [ThreadStatusGS GF] [ParLockGS GF] [LLBCBaseGS GF]
    (pc : ProgCtx T) (TermPost : TerminationInfo → IProp GF)
    (prog : Program) (m₀ : Machine (BasicMem T)) (start_fn : Function) (ret_ty : MiniRust.Ty)
    (t₀ : Thread (BasicMem T)) (retPtr : ThinPointer (BasicProvenance Unit)) (retId : AllocId)
    (mainName : FnName) (mainFn : Function) (mainSpec : LFnSpec GF)
    (fnPtr : MrThinPtr) (γt : LLBCThreadId) (F : CoPset)
    (hwide : Target.WidePtrWf T)
    (hprog : pc.env.prog = prog)
    (hpost : MachineNewPost T prog .Stdout .Stderr m₀ start_fn ret_ty t₀ retPtr retId)
    (hstart : start_fn = makeStartFunction mainName)
    (hmain_fn : prog.functions.get mainName = some mainFn)
    (hmain_wf : Function.Wf T mainFn prog)
    (hmain_vs : mainFn.localsValidSize T = true)
    (hmain_abi : MainFnAbiOk mainFn)
    (hfn_ptr : pc.env.fn_ptrs.get mainName = some fnPtr)
    (hinj : ∀ name ptr', (name, ptr') ∈ pc.env.fn_ptrs.entries → ptr' = fnPtr → name = mainName) :
    NaPool γt F -∗
      alloc_info (T := T) retId .Stack retPtr.addr Size.ZERO Align.ONE -∗
      alloc_alive (T := T) retId .Stack Size.ZERO (.own 1) -∗
      place_pts_uninit T pc.env { ptr := retPtr.widen none, aligned := true } (.own 1) ret_ty -∗
      lfn_spec pc TermPost mainFn mainSpec -∗
      mainSpec.Pre γt [] -∗
      (∀ rv, mainSpec.Post γt rv -∗ |={⊤}=> iprop(TermPost .MachineStop ∧ TermPost .MemoryLeak)) -∗
      threadWP pc.env TermPost 0 t₀ := by
  let κ0 : InstCtx T GF pc SemCtx.empty := InstCtx.empty
  rcases hmain_abi with ⟨hcc, hargs, callee_ret_ty, hret_loc, hcompat⟩
  have hret_ty_unit : ret_ty = MiniRust.unitTy := by
    have h1 := hpost.ret_ty_eq
    rw [hstart] at h1
    change (makeStartFunction mainName).locals.get ⟨mkName 0⟩ = some ret_ty at h1
    rw [makeStart_locals_ret_eq] at h1
    exact (Option.some.inj h1).symm
  subst hret_ty_unit
  have hmain_prog : pc.env.prog.functions.get mainName = some mainFn := hprog ▸ hmain_fn
  have hmain_wf' : Function.Wf T mainFn pc.env.prog := hprog ▸ hmain_wf
  have hfrom := fnFromPtr_of_fn_ptrs_dom_basicMem pc.env mainName mainFn fnPtr hmain_prog hfn_ptr hinj
  let fr0 : StackFrame (BasicMem T) := {
    func := start_fn
    locals := SpecMap.empty.insertOnly start_fn.ret retPtr
    stack_pop_action := .BottomOfStack
    next_block := start_fn.start
    next_stmt := 0
    extra := ()
  }
  have ht0_eq : t₀ = { stack := [] ++ [fr0], state := .Enabled, unwind_payloads := [] } := by
    rcases t₀ with ⟨stk, st, up⟩
    have hstk := hpost.t0_stack_eq
    have hst := hpost.t0_state_eq
    have hup := hpost.t0_unwind_eq
    dsimp only at hstk hst hup
    subst hstk hst hup
    rfl
  have hretPtr_eq : ({ addr := retPtr.addr, provenance := some (retId, ()) } : MrThinPtr) = retPtr := by
    rcases retPtr with ⟨addr, prov⟩
    have hp := hpost.retPtr_prov
    dsimp only at hp
    rw [hp]
  have hloc_get : fr0.locals.get ⟨mkName 0⟩ = some { addr := retPtr.addr, provenance := some (retId, ()) } := by
    dsimp only [fr0]
    rw [hstart]
    change (SpecMap.empty.insertOnly (⟨mkName 0⟩ : LocalName) retPtr).get ⟨mkName 0⟩ = _
    rw [hretPtr_eq]
    rfl
  have hbb0 : fr0.func.blocks.get fr0.next_block = some {
      statements := []
      terminator := .Call (.Constant (.FnPointer mainName) (.Ptr .FnPtr)) .Rust []
        (.Local ⟨mkName 0⟩) (some ⟨mkName 1⟩) none
      kind := .Regular
    } := by
    dsimp only [fr0]; rw [hstart]; exact makeStart_blocks_0_eq mainName
  have hbb1 : (fr0.jumpToBlock ⟨mkName 1⟩).func.blocks.get (fr0.jumpToBlock ⟨mkName 1⟩).next_block = some {
      statements := []
      terminator := .Intrinsic .Exit [] (.Local ⟨mkName 0⟩) none
      kind := .Regular
    } := by
    dsimp only [fr0, StackFrame.jumpToBlock]; rw [hstart]; exact makeStart_blocks_1_eq mainName
  have hcur0 : ({ stack := [] ++ [fr0], state := .Enabled, unwind_payloads := [] } :
      Thread (BasicMem T)).curFrame = .ret fr0 :=
    Thread.curFrame_append_singleton [] fr0 .Enabled []
  have hcur1 : ({ stack := [] ++ [fr0.jumpToBlock ⟨mkName 1⟩], state := .Enabled, unwind_payloads := [] } :
      Thread (BasicMem T)).curFrame = .ret (fr0.jumpToBlock ⟨mkName 1⟩) :=
    Thread.curFrame_append_singleton [] (fr0.jumpToBlock ⟨mkName 1⟩) .Enabled []
  iintro Hpool #Hinfo _Hal Huninit_raw #HmainSpec Hpre Hexit
  iapply threadWP_fupd
  imod (LLBCFrame.alloc_empty κ0 γt) with ⟨%γf, Hframe⟩
  imodintro
  rw [ht0_eq]
  iapply (LCfgWP_adequacy κ0 γt γf TermPost 0 (F := F) (fun _ _ => iprop(False)))
  isplitr [Hframe Hpool]
  · ihave Huninit : live_place_pts_uninit T pc.env { ptr := retPtr.widen none, aligned := true } (.own 1)
        MiniRust.unitTy $$ [Huninit_raw]
    · iapply (live_place_pts_uninit_zst pc.env _ (.own 1) MiniRust.unitTy Size.ZERO Align.ONE
        hpost.ret_layout_eq rfl).mpr
      iexact Huninit_raw
    have hfty0 : fr0.func.locals.get ⟨mkName 0⟩ = some MiniRust.unitTy := by
      dsimp only [fr0]; rw [hstart]; exact makeStart_locals_ret_eq mainName
    have hloc0 : alloc_info (T := T) retId .Stack retPtr.addr Size.ZERO Align.ONE ⊢@{IProp GF}
        localPlace T fr0 0 retId retPtr.addr MiniRust.unitTy Size.ZERO Align.ONE := by
      unfold localPlace
      iintro #Hi
      isplitr
      · ipureintro; exact ⟨hfty0, hloc_get⟩
      · iexact Hi
    have hloc1 : alloc_info (T := T) retId .Stack retPtr.addr Size.ZERO Align.ONE ⊢@{IProp GF}
        localPlace T (fr0.jumpToBlock ⟨mkName 1⟩) 0 retId retPtr.addr MiniRust.unitTy Size.ZERO Align.ONE := by
      unfold localPlace StackFrame.jumpToBlock
      iintro #Hi
      isplitr
      · ipureintro; exact ⟨hfty0, hloc_get⟩
      · iexact Hi
    let P_call : IProp GF := iprop(
      alloc_info (T := T) retId .Stack retPtr.addr Size.ZERO Align.ONE ∗
      lfn_spec pc TermPost mainFn mainSpec ∗
      live_place_pts_uninit T pc.env { ptr := retPtr.widen none, aligned := true } (.own 1) MiniRust.unitTy ∗
      mainSpec.Pre γt [] ∗
      (∀ rv, mainSpec.Post γt rv -∗ |={⊤}=> iprop(TermPost .MachineStop ∧ TermPost .MemoryLeak)))
    iapply (lcfg_call_uninit hwide κ0 γt γf TermPost 0 (fun _ _ => iprop(False))
      [] fr0 [] _ (.Constant (.FnPointer mainName) (.Ptr .FnPtr)) .Rust []
      (.Local ⟨mkName 0⟩) ⟨mkName 1⟩ none mainFn mainSpec P_call hbb0 rfl rfl)
    · iintro ⟨#Hi_call, #Hms, Hun, Hp, Hex⟩
      ihave Hloc0 := hloc0 $$ Hi_call
      ihave Hpl := lplace_local κ0 γt γf (threadWP pc.env TermPost) MiniRust.Iris.NoErrPost 0
        { stack := [] ++ [fr0], state := .Enabled, unwind_payloads := [] }
        fr0 0 retId retPtr.addr MiniRust.unitTy Size.ZERO Align.ONE hcur0 $$ Hloc0
      iapply (LPlaceWP_wand κ0 γt γf (threadWP pc.env TermPost) MiniRust.Iris.NoErrPost 0) $$ [Hun Hp Hex] Hpl
      iintro %ret_place %rty ⟨%hrp, %hrty⟩
      subst hrp hrty
      isplitr; { ipureintro; exact ⟨rfl, rfl⟩ }
      isplitl [Hun]
      · dsimp only [stackPlace, ThinPointer.widen]; rw [hretPtr_eq]; iexact Hun
      ihave Hvl := lval_const_fnPointer κ0 γt γf (threadWP pc.env TermPost) MiniRust.Iris.NoErrPost 0
        { stack := [] ++ [fr0], state := .Enabled, unwind_payloads := [] }
        mainName (.Ptr .FnPtr) fnPtr hfn_ptr $$ []
      · itrivial
      iapply (LValWP_wand κ0 γt γf (threadWP pc.env TermPost) MiniRust.Iris.NoErrPost 0) $$ [Hp Hex] Hvl
      iintro %cval %_ ⟨%hcval, %_⟩
      subst hcval
      isplitr; { ipureintro; exact hfrom }
      ihave Hargs := LArgListWP_nil κ0 γt γf (threadWP pc.env TermPost) 0
        { stack := [] ++ [fr0], state := .Enabled, unwind_payloads := [] } (F := F) $$ []
      · itrivial
      iapply (LArgListWP_wand κ0 γt γf (threadWP pc.env TermPost) 0) $$ [Hp Hex] Hargs
      iintro %evalArgs %heval
      subst heval
      iexists callee_ret_ty
      isplitr
      · ipureintro
        refine ⟨hmain_wf', hmain_vs, hcc.symm, hret_loc, hcompat, ?_, ?_⟩
        · simp [hargs]
        · intro loc cval cty hmem; simp [hargs] at hmem
      isplitr; { dsimp only [listSep]; itrivial }
      isplitr; { iexact Hms }
      isplitl [Hp]; { iexact Hp }
      iintro %ret_val %caller_th' %hjmp Hpost_main _Hret_pts
      have hcth : caller_th' = { stack := [] ++ [fr0.jumpToBlock ⟨mkName 1⟩], state := .Enabled, unwind_payloads := [] } := by
        have h1 := hjmp.symm.trans (Thread.jumpToBlock_append_singleton [] fr0 .Enabled [] ⟨mkName 1⟩)
        injection h1
      subst hcth
      iapply LCfgWP_fupd
      imod Hex $$ %ret_val Hpost_main with Hterm_pair
      imodintro
      iapply (lcfg_intrinsic_exit κ0 γt γf TermPost 0 (fun _ _ => iprop(False))
        [] (fr0.jumpToBlock ⟨mkName 1⟩) [] _ [] (.Local ⟨mkName 0⟩) none hbb1 rfl rfl)
      inext
      ihave Hloc1 := hloc1 $$ Hi_call
      ihave Hpl1 := lplace_local κ0 γt γf (threadWP pc.env TermPost) MiniRust.Iris.NoErrPost 0
        { stack := [] ++ [fr0.jumpToBlock ⟨mkName 1⟩], state := .Enabled, unwind_payloads := [] }
        (fr0.jumpToBlock ⟨mkName 1⟩) 0 retId retPtr.addr MiniRust.unitTy Size.ZERO Align.ONE hcur1 $$ Hloc1
      iapply (LPlaceWP_wand κ0 γt γf (threadWP pc.env TermPost) MiniRust.Iris.NoErrPost 0) $$ [Hterm_pair] Hpl1
      iintro %_ %_ _
      ihave Hvals1 := LValTypedListWP_nil κ0 γt γf (threadWP pc.env TermPost) MiniRust.Iris.NoErrPost 0
        { stack := [] ++ [fr0.jumpToBlock ⟨mkName 1⟩], state := .Enabled, unwind_payloads := [] } (F := F) $$ []
      · itrivial
      iapply (LValTypedListWP_wand κ0 γt γf (threadWP pc.env TermPost) MiniRust.Iris.NoErrPost 0) $$ [Hterm_pair] Hvals1
      iintro %_ _; iexact Hterm_pair
    · inext; dsimp only [P_call]; iframe Hinfo HmainSpec Huninit Hpre Hexit
  · iframe Hframe Hpool
    iintro %bb %th' _ _ _ Hfalse; iexfalso; iexact Hfalse

/-- High-level `makeStartFunction` wrapper splitting `NaPool γt ⊤` into
    `NaPool γt (↑unsyncN)` (handed to the user verification proof for `mainSpec.Pre`) and
    `NaPool γt (⊤ \ ↑unsyncN)` (threaded across `makeStartFunction`). -/
theorem threadWP_makeStartFunction_of_main_spec_sub
    {T : Type} [Target T] {hlc : HasLC}
    {GF : BundledGFunctors} [InvGS_gen hlc GF] [BasicMemGS T GF] [OutputGS GF]
    [ThreadStatusGS GF] [ParLockGS GF] [LLBCBaseGS GF]
    (pc : ProgCtx T) (TermPost : TerminationInfo → IProp GF)
    (prog : Program) (m₀ : Machine (BasicMem T)) (start_fn : Function) (ret_ty : MiniRust.Ty)
    (t₀ : Thread (BasicMem T)) (retPtr : ThinPointer (BasicProvenance Unit)) (retId : AllocId)
    (mainName : FnName) (mainFn : Function) (γt : LLBCThreadId)
    (hInit : prog.InitOk T = true)
    (hwide : Target.WidePtrWf T)
    (hprog : pc.env.prog = prog)
    (hm0_env : m₀.toGlobalEnv = pc.env)
    (hpost : MachineNewPost T prog .Stdout .Stderr m₀ start_fn ret_ty t₀ retPtr retId)
    (hstart : start_fn = makeStartFunction mainName)
    (hmain_fn : prog.functions.get mainName = some mainFn) :
    NaPool γt ⊤ -∗
      prog_init_resources T m₀.toGlobalEnv ret_ty retPtr retId -∗
      (NaPool γt (↑unsyncN) -∗
        listSep (global_init_res T pc.env) prog.globals.entries -∗
        listSep (fn_init_res T pc.env) prog.functions.entries -∗
        listSep (vtable_init_res T pc.env) prog.vtables.entries -∗
        |={⊤}=> ∃ (mainSpec : LFnSpec GF),
          ⌜MainFnAbiOk mainFn⌝ ∗
          lfn_spec pc TermPost mainFn mainSpec ∗
          mainSpec.Pre γt [] ∗
          (∀ rv, mainSpec.Post γt rv -∗ |={⊤}=> iprop(TermPost .MachineStop ∧ TermPost .MemoryLeak))) -∗
      threadWP m₀.toGlobalEnv TermPost 0 t₀ := by
  have ⟨hmain_wf, hmain_vs⟩ := function_wf_of_initOk hInit hmain_fn
  unfold prog_init_resources
  rw [show m₀.toGlobalEnv.prog = prog from hpost.prog_eq]
  iintro Hpool ⟨HretInfo, HretAlive, HretUninit, Hglobs, Hfuns, Hvts⟩ Huser
  icases fn_init_res_extract_fnFromPtr hpost hmain_fn $$ Hfuns with
    ⟨%fnPtr, ⟨%hfn_ptr, _, %hinj, _⟩, Hfuns'⟩
  icases (NaPool_split (inv_coPset_sub_top_sg unsyncN)).mp $$ Hpool with ⟨Hpool_unsync, Hpool_rem⟩
  rw [hm0_env]
  iapply threadWP_fupd
  imod Huser $$ Hpool_unsync Hglobs Hfuns' Hvts with ⟨%mainSpec, %hmain_abi, Hspec, Hpre, Hexit⟩
  imodintro
  have hfn_ptr' : pc.env.fn_ptrs.get mainName = some fnPtr := hm0_env ▸ hfn_ptr
  have hinj' : ∀ name ptr', (name, ptr') ∈ pc.env.fn_ptrs.entries → ptr' = fnPtr → name = mainName :=
    hm0_env ▸ hinj
  iapply (threadWP_makeStartFunction_of_lfn_spec_sub pc TermPost prog m₀ start_fn ret_ty t₀ retPtr retId
    mainName mainFn mainSpec fnPtr γt (⊤ \ ↑unsyncN) hwide hprog hpost hstart hmain_fn
    hmain_wf hmain_vs hmain_abi hfn_ptr' hinj')
    $$ Hpool_rem HretInfo HretAlive HretUninit Hspec Hpre Hexit

end TermPostAndStartBridge

/-! ## Section 3: Flagship End-to-End Crate Adequacy (`X86_64` & Generic `T`) -/

section EndToEndAdequacy

/-- Compact initial resource bundle handed to `M79` adequacy callers after `MachineNewPost`,
    containing `prog.globals`/`functions`/`vtables` initialization resources (`Plan §6.2`). -/
noncomputable def GlobalAndFnInitResources (T : Type) [Target T] {GF : BundledGFunctors}
    [BasicMemGS T GF] (env : GlobalEnv (BasicMem T)) (prog : MiniRust.Program) : IProp GF :=
  iprop(
    listSep (global_init_res T env) prog.globals.entries ∗
    listSep (fn_init_res T env) prog.functions.entries ∗
    ⌜∀ fnName func, prog.functions.get fnName = some func →
      ∃ fnPtr : MrThinPtr, FnPtrDomValid env fnName fnPtr⌝ ∗
    listSep (vtable_init_res T env) prog.vtables.entries ∗
    ⌜∀ vtName vt, prog.vtables.get vtName = some vt →
      ∃ vtPtr : ThinPointer (BasicProvenance Unit), VTablePtrDomValid env vtName vtPtr⌝)

/-- **End-to-End Concrete-Crate Aeneas-on-MiniRust Adequacy (Open-`GF`, Arbitrary Target `T`)**:
    Works directly on concrete `import_llbc`-emitted `prog : MiniRust.Program` with **NO**
    un-kernel-reducible `monomorphize? = .ok prog` hypothesis (`[propext, Classical.choice,
    Quot.sound]` only!).

    Guarantees on every `k`-step `RawMachineTrace` execution of `Machine.new (BasicMem T) prog ()`:
    - Zero Specr spec-panics or stuck angelic choices;
    - Zero UB (`∀ msg, info ≠ .Ub msg`) and zero `IllFormed`;
    - Strict `allowAbort = false → info ≠ .Abort`;
    - Exact `ExpectedIO out err` output refinement on `.MachineStop` / `.MemoryLeak`! -/
theorem aeneas_imported_crate_adequacy_gen
    {GF : BundledGFunctors} [AeneasStdlibPreG GF]
    {T : Type} [Target T]
    {Eff : _root_.ITree.Effect.{0}}
    (prog : MiniRust.Program) (hInit : prog.InitOk T = true)
    (hwide : Target.WidePtrWf T)
    (mainName : FnName) (mainFn : MiniRust.Function)
    (hStartWrap : prog.functions.get prog.start = some (MiniRust.Poly.makeStartFunction mainName))
    (hMainFn : prog.functions.get mainName = some mainFn)
    (hMainAbi : MainFnAbiOk mainFn)
    (bundle : PolyBundle)
    (horacle : OracleValid T prog bundle)
    (hpolyWf : BundlePolyTysWf T prog bundle)
    (hexact : ∀ declId, OracleDeclExactNonLegacy T prog bundle declId)
    (hnoCycle : OracleNoCycleStubs bundle)
    (allowAbort : Bool) (ExpectedIO : String → String → Prop)
    (_main_itree : Unit → _root_.ITree.ITree (termE ⊕ₑ Eff) Unit)
    (Hverify : ∀ [InvGS GF] [BasicMemGS T GF] [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF]
        (γt : LLBCThreadId) (pc : ProgCtx T),
      pc.bundle = bundle → pc.env.prog = prog →
      pc.env.stdout = .Stdout → pc.env.stderr = .Stderr →
      ⊢ NaPool γt (↑unsyncN) -∗
        GlobalAndFnInitResources T pc.env prog -∗
        thread_count 1 -∗ par_lock_count 0 -∗
        output_is .Stdout "" -∗ output_is .Stderr "" -∗
        |={⊤}=> ∃ (_MSpecs : LLBCThreadId → MagicSpecs GF Eff) (mainSpec : LFnSpec GF),
          lfn_spec pc (aeneasTermPost (GF := GF) allowAbort ExpectedIO) mainFn mainSpec ∗
          mainSpec.Pre γt [] ∗
          (∀ rv, mainSpec.Post γt rv -∗
            |={⊤}=> iprop(aeneasTermPost (GF := GF) allowAbort ExpectedIO .MachineStop ∧
              aeneasTermPost (GF := GF) allowAbort ExpectedIO .MemoryLeak))) :
    ∃ (angel : AngelicResolver (BasicProvenance Unit) (Machine (BasicMem T)) TerminationInfo),
      ∀ (k : Nat) (res : RawTraceResult (Machine (BasicMem T)) TerminationInfo),
        RawMachineTrace (fun s => (Machine.step s).run) angel k
          (Machine.new (BasicMem T) prog () .Stdout .Stderr).run res →
        (∀ d msg, res ≠ .panicked d msg) ∧
        (∀ d info out err, res = .terminated d info out err →
          d ≤ k ∧
          (((info = .MachineStop ∨ info = .MemoryLeak) ∧ ExpectedIO out err) ∨
            info = .Deadlock ∨ (allowAbort = true ∧ info = .Abort)) ∧
          (∀ msg, info ≠ .Ub msg) ∧ (allowAbort = false → info ≠ .Abort) ∧ (∀ msg, info ≠ .IllFormed msg)) ∧
        (∀ d m_k out_k err_k, res = .running d m_k out_k err_k →
          d = k ∧
          ∀ res1, RawTreeStep angel out_k err_k (Machine.step m_k).run res1 →
            (∀ msg, res1 ≠ .panic msg) ∧
            (∀ info out' err', res1 = .terminated info out' err' →
              (((info = .MachineStop ∨ info = .MemoryLeak) ∧ ExpectedIO out' err') ∨
                info = .Deadlock ∨ (allowAbort = true ∧ info = .Abort)) ∧
              (∀ msg, info ≠ .Ub msg) ∧ (allowAbort = false → info ≠ .Abort) ∧ (∀ msg, info ≠ .IllFormed msg))) := by
  have hraw :=
    llbc_verified_program_raw_1step_safety_gen (GF := GF) (T := T) prog hInit
      (fun {_ _ _ _} => aeneasTermPost (GF := GF) allowAbort ExpectedIO)
      (aeneasTermOk allowAbort ExpectedIO)
      (fun info out err => aeneasTermPost_elim allowAbort ExpectedIO info out err)
      (fun {Hinv Hmem Hout Hts Hlk} γt m₀ start_fn ret_ty t₀ retPtr retId => by
        iintro Hpool %hpost Hres Htc Hlk_cnt Hout0 Herr0
        let pc : ProgCtx T := mkProgCtx bundle prog m₀.toGlobalEnv hpost.prog_eq
          horacle hpolyWf hexact hnoCycle
        have hstart : start_fn = makeStartFunction mainName := by
          have h1 := hpost.start_fn_eq; rw [hStartWrap] at h1; exact (Option.some.inj h1).symm
        iapply (threadWP_makeStartFunction_of_main_spec_sub pc
          (aeneasTermPost (GF := GF) allowAbort ExpectedIO) prog m₀ start_fn ret_ty t₀ retPtr retId
          mainName mainFn γt hInit hwide hpost.prog_eq rfl hpost hstart hMainFn)
          $$ Hpool Hres [Htc Hlk_cnt Hout0 Herr0]
        have hpc_env : m₀.toGlobalEnv = pc.env := rfl
        iintro Hpool_u Hglobs Hfuns Hvts
        icases (hpc_env ▸ fn_init_res_extract_all_dom (GF := GF) hpost :
          listSep (fn_init_res T pc.env) prog.functions.entries ⊢
            ⌜∀ fnName func, prog.functions.get fnName = some func →
              ∃ fnPtr : MrThinPtr, FnPtrDomValid pc.env fnName fnPtr⌝ ∗
            listSep (fn_init_res T pc.env) prog.functions.entries) $$ Hfuns with ⟨%hfn_ptrs, Hfuns'⟩
        icases (hpc_env ▸ LLBC.IrisExt.vtable_init_res_extract_all_dom (GF := GF) hpost :
          listSep (vtable_init_res T pc.env) prog.vtables.entries ⊢
            ⌜∀ vtName vt, prog.vtables.get vtName = some vt →
              ∃ vtPtr : ThinPointer (BasicProvenance Unit), VTablePtrDomValid pc.env vtName vtPtr⌝ ∗
            listSep (vtable_init_res T pc.env) prog.vtables.entries) $$ Hvts with ⟨%hvt_ptrs, Hvts'⟩
        ihave Hver := @Hverify Hinv Hmem Hout Hts Hlk γt pc rfl hpost.prog_eq
          hpost.stdout_eq hpost.stderr_eq $$ Hpool_u [Hglobs Hfuns' Hvts'] Htc Hlk_cnt Hout0 Herr0
        · unfold GlobalAndFnInitResources
          isplitl [Hglobs]; { iexact Hglobs }
          isplitl [Hfuns']; { iexact Hfuns' }
          isplitr; { ipureintro; exact hfn_ptrs }
          isplitl [Hvts']; { iexact Hvts' }
          ipureintro; exact hvt_ptrs
        imod Hver with ⟨%_, %mainSpec, Hspec, Hpre, Hexit⟩
        imodintro
        iexists mainSpec
        isplitr; { ipureintro; exact hMainAbi }
        iframe Hspec Hpre Hexit)
  rcases hraw with ⟨angel, htrace⟩
  refine ⟨angel, fun k res hr => ?_⟩
  obtain ⟨hnp, hterm, hrun⟩ := htrace k res hr
  have hbad : ∀ info out err, aeneasTermOk allowAbort ExpectedIO info out err →
      (((info = .MachineStop ∨ info = .MemoryLeak) ∧ ExpectedIO out err) ∨
        info = .Deadlock ∨ (allowAbort = true ∧ info = .Abort)) ∧
      (∀ msg, info ≠ .Ub msg) ∧ (allowAbort = false → info ≠ .Abort) ∧ (∀ msg, info ≠ .IllFormed msg) := by
    intro info out err hok
    refine ⟨hok, ?_, ?_, ?_⟩
    · intro msg heq; subst heq
      rcases hok with ⟨h1 | h1, _⟩ | h1 | ⟨_, h1⟩ <;> cases h1
    · intro hf heq; subst heq
      rcases hok with ⟨h1 | h1, _⟩ | h1 | ⟨ht, _⟩
      · cases h1
      · cases h1
      · cases h1
      · rw [hf] at ht; cases ht
    · intro msg heq; subst heq
      rcases hok with ⟨h1 | h1, _⟩ | h1 | ⟨_, h1⟩ <;> cases h1
  refine ⟨hnp, fun d info out err ht => ?_, fun d m_k out_k err_k hk => ?_⟩
  · obtain ⟨hd, hok⟩ := hterm d info out err ht
    exact ⟨hd, hbad info out err hok⟩
  · obtain ⟨hd, hnext⟩ := hrun d m_k out_k err_k hk
    refine ⟨hd, fun res1 hr1 => ?_⟩
    obtain ⟨hnp1, ht1⟩ := hnext res1 hr1
    exact ⟨hnp1, fun info out' err' hti => hbad info out' err' (ht1 info out' err' hti)⟩

/-- **Flagship Closed `AeneasGF` `X86_64` Imported-Crate Adequacy (`aeneas_imported_crate_adequacy_x86_64`)**:
    Instantiates `aeneas_imported_crate_adequacy_gen` at closed `GF := AeneasGF` and `T := X86_64`
    under `[propext, Classical.choice, Quot.sound]` only! -/
theorem aeneas_imported_crate_adequacy_x86_64
    {Eff : _root_.ITree.Effect.{0}}
    (prog : MiniRust.Program) (hInit : prog.InitOk X86_64 = true)
    (hwide : Target.WidePtrWf X86_64)
    (mainName : FnName) (mainFn : MiniRust.Function)
    (hStartWrap : prog.functions.get prog.start = some (MiniRust.Poly.makeStartFunction mainName))
    (hMainFn : prog.functions.get mainName = some mainFn)
    (hMainAbi : MainFnAbiOk mainFn)
    (bundle : PolyBundle)
    (horacle : OracleValid X86_64 prog bundle)
    (hpolyWf : BundlePolyTysWf X86_64 prog bundle)
    (hexact : ∀ declId, OracleDeclExactNonLegacy X86_64 prog bundle declId)
    (hnoCycle : OracleNoCycleStubs bundle)
    (allowAbort : Bool) (ExpectedIO : String → String → Prop)
    (main_itree : Unit → _root_.ITree.ITree (termE ⊕ₑ Eff) Unit)
    (Hverify : ∀ [InvGS AeneasGF] [BasicMemGS X86_64 AeneasGF] [OutputGS AeneasGF]
        [ThreadStatusGS AeneasGF] [ParLockGS AeneasGF]
        (γt : LLBCThreadId) (pc : ProgCtx X86_64),
      pc.bundle = bundle → pc.env.prog = prog →
      pc.env.stdout = .Stdout → pc.env.stderr = .Stderr →
      ⊢ NaPool γt (↑unsyncN) -∗
        GlobalAndFnInitResources X86_64 pc.env prog -∗
        thread_count 1 -∗ par_lock_count 0 -∗
        output_is .Stdout "" -∗ output_is .Stderr "" -∗
        |={⊤}=> ∃ (_MSpecs : LLBCThreadId → MagicSpecs AeneasGF Eff) (mainSpec : LFnSpec AeneasGF),
          lfn_spec pc (aeneasTermPost (GF := AeneasGF) allowAbort ExpectedIO) mainFn mainSpec ∗
          mainSpec.Pre γt [] ∗
          (∀ rv, mainSpec.Post γt rv -∗
            |={⊤}=> iprop(aeneasTermPost (GF := AeneasGF) allowAbort ExpectedIO .MachineStop ∧
              aeneasTermPost (GF := AeneasGF) allowAbort ExpectedIO .MemoryLeak))) :
    ∃ (angel : AngelicResolver (BasicProvenance Unit) (Machine (BasicMem X86_64)) TerminationInfo),
      ∀ (k : Nat) (res : RawTraceResult (Machine (BasicMem X86_64)) TerminationInfo),
        RawMachineTrace (fun s => (Machine.step s).run) angel k
          (Machine.new (BasicMem X86_64) prog () .Stdout .Stderr).run res →
        (∀ d msg, res ≠ .panicked d msg) ∧
        (∀ d info out err, res = .terminated d info out err →
          d ≤ k ∧
          (((info = .MachineStop ∨ info = .MemoryLeak) ∧ ExpectedIO out err) ∨
            info = .Deadlock ∨ (allowAbort = true ∧ info = .Abort)) ∧
          (∀ msg, info ≠ .Ub msg) ∧ (allowAbort = false → info ≠ .Abort) ∧ (∀ msg, info ≠ .IllFormed msg)) ∧
        (∀ d m_k out_k err_k, res = .running d m_k out_k err_k →
          d = k ∧
          ∀ res1, RawTreeStep angel out_k err_k (Machine.step m_k).run res1 →
            (∀ msg, res1 ≠ .panic msg) ∧
            (∀ info out' err', res1 = .terminated info out' err' →
              (((info = .MachineStop ∨ info = .MemoryLeak) ∧ ExpectedIO out' err') ∨
                info = .Deadlock ∨ (allowAbort = true ∧ info = .Abort)) ∧
              (∀ msg, info ≠ .Ub msg) ∧ (allowAbort = false → info ≠ .Abort) ∧ (∀ msg, info ≠ .IllFormed msg))) :=
  aeneas_imported_crate_adequacy_gen (GF := AeneasGF) prog hInit hwide mainName mainFn
    hStartWrap hMainFn hMainAbi bundle horacle hpolyWf hexact hnoCycle allowAbort ExpectedIO
    main_itree Hverify

/-- **One-Shot `LinkedCharonCrate` `X86_64` Adequacy Corollary (`linked_charon_crate_adequacy_x86_64`)**:
    Composes `StaticGlobalInitBundle.to_main_init` (`M78`) directly with
    `aeneas_imported_crate_adequacy_x86_64` (`M79`) so `M80..M90` showcases and AoC crates
    discharge end-to-end `X86_64` machine adequacy (`allowAbort = false` supported) in a single
    theorem application under `[propext, Classical.choice, Quot.sound]` (`[P3-3]`). -/
theorem linked_charon_crate_adequacy_x86_64
    {Eff : _root_.ITree.Effect.{0}}
    (prog : MiniRust.Program) (hInit : prog.InitOk X86_64 = true)
    (hwide : Target.WidePtrWf X86_64)
    (tbl : MiniRust.Poly.MonoTables) (krate : Crate) (safeFunIds : List FunDeclId)
    (mainFunId : FunDeclId) (mainName : FnName) (mainFn : MiniRust.Function)
    (hStartWrap : prog.functions.get prog.start = some (MiniRust.Poly.makeStartFunction mainName))
    (hMainKey : tbl.fnOfKey
      { funId := mainFunId, env := { tyArgs := [], constArgs := [], traitArgs := [] } } =
      some mainName)
    (hMainFn : prog.functions.get mainName = some mainFn)
    (hMainAbi : MainFnAbiOk mainFn)
    (bundle : PolyBundle)
    (horacle : OracleValid X86_64 prog bundle)
    (hpolyWf : BundlePolyTysWf X86_64 prog bundle)
    (hexact : ∀ declId, OracleDeclExactNonLegacy X86_64 prog bundle declId)
    (hnoCycle : OracleNoCycleStubs bundle)
    (allowAbort : Bool) (ExpectedIO : String → String → Prop)
    (main_itree : Unit → _root_.ITree.ITree (termE ⊕ₑ Eff) Unit)
    (Hlink : ∀ [InvGS AeneasGF] [BasicMemGS X86_64 AeneasGF] [OutputGS AeneasGF]
        [ThreadStatusGS AeneasGF] [ParLockGS AeneasGF]
        (γt : LLBCThreadId) (pc : ProgCtx X86_64),
      pc.bundle = bundle → pc.env.prog = prog →
      pc.env.stdout = .Stdout → pc.env.stderr = .Stderr →
      (∀ fnName func, prog.functions.get fnName = some func →
        ∃ fnPtr : MrThinPtr, FnPtrDomValid pc.env fnName fnPtr) →
      (∀ vtName vt, prog.vtables.get vtName = some vt →
        ∃ vtPtr : ThinPointer (BasicProvenance Unit), VTablePtrDomValid pc.env vtName vtPtr) →
      ⊢ listSep (fn_init_res X86_64 pc.env) prog.functions.entries -∗
        listSep (vtable_init_res X86_64 pc.env) prog.vtables.entries -∗
        thread_count 1 -∗ par_lock_count 0 -∗
        output_is .Stdout "" -∗ output_is .Stderr "" -∗
        |={⊤}=> ∃ (MSpecs : LLBCThreadId → MagicSpecs AeneasGF Eff)
            (gb : StaticGlobalInitBundle X86_64 AeneasGF Eff pc prog γt (↑unsyncN)),
          ⌜∀ (sglob : StaticGlobalEnv X86_64 AeneasGF Eff pc),
            AllLiteralSpecsMatch gb.litSpecs (sglob.entries.take gb.litSpecs.length) →
            AllLazySpecsMatch gb.lazySpecs (sglob.entries.drop gb.litSpecs.length) →
            sglob.LoansNodup → sglob.lockN = gb.lockN →
            sglob.lockName? = gb.lockName? → sglob.prom4Cfg? = gb.prom4Cfg? →
            Nonempty (Σ (lc : LinkedCharonCrate X86_64 AeneasGF Eff pc sglob tbl
                (aeneasTermPost (GF := AeneasGF) allowAbort ExpectedIO) MSpecs krate safeFunIds),
              PLift (lc.mainEntry.funId = mainFunId ∧ lc.main_itree = main_itree))⌝ ∗
          wpWith (MSpecs γt) ⊤ (aeneasTermPost (GF := AeneasGF) allowAbort ExpectedIO) (main_itree ())
            (fun () => iprop(aeneasTermPost (GF := AeneasGF) allowAbort ExpectedIO .MachineStop ∧
              aeneasTermPost (GF := AeneasGF) allowAbort ExpectedIO .MemoryLeak))) :
    ∃ (angel : AngelicResolver (BasicProvenance Unit) (Machine (BasicMem X86_64)) TerminationInfo),
      ∀ (k : Nat) (res : RawTraceResult (Machine (BasicMem X86_64)) TerminationInfo),
        RawMachineTrace (fun s => (Machine.step s).run) angel k
          (Machine.new (BasicMem X86_64) prog () .Stdout .Stderr).run res →
        (∀ d msg, res ≠ .panicked d msg) ∧
        (∀ d info out err, res = .terminated d info out err →
          d ≤ k ∧
          (((info = .MachineStop ∨ info = .MemoryLeak) ∧ ExpectedIO out err) ∨
            info = .Deadlock ∨ (allowAbort = true ∧ info = .Abort)) ∧
          (∀ msg, info ≠ .Ub msg) ∧ (allowAbort = false → info ≠ .Abort) ∧ (∀ msg, info ≠ .IllFormed msg)) ∧
        (∀ d m_k out_k err_k, res = .running d m_k out_k err_k →
          d = k ∧
          ∀ res1, RawTreeStep angel out_k err_k (Machine.step m_k).run res1 →
            (∀ msg, res1 ≠ .panic msg) ∧
            (∀ info out' err', res1 = .terminated info out' err' →
              (((info = .MachineStop ∨ info = .MemoryLeak) ∧ ExpectedIO out' err') ∨
                info = .Deadlock ∨ (allowAbort = true ∧ info = .Abort)) ∧
              (∀ msg, info ≠ .Ub msg) ∧ (allowAbort = false → info ≠ .Abort) ∧ (∀ msg, info ≠ .IllFormed msg))) := by
  refine aeneas_imported_crate_adequacy_x86_64 prog hInit hwide mainName mainFn
    hStartWrap hMainFn hMainAbi bundle horacle hpolyWf hexact hnoCycle allowAbort ExpectedIO
    main_itree fun γt pc hbun hprog hout herr => ?_
  unfold GlobalAndFnInitResources
  iintro Hpool ⟨Hglobs, Hfuns, %hfn_dom, Hvts, %hvt_dom⟩ Htc Hlk Hout0 Herr0
  imod (Hlink γt pc hbun hprog hout herr hfn_dom hvt_dom)
    $$ Hfuns Hvts Htc Hlk Hout0 Herr0 with ⟨%MSpecs, %gb, %hlink_ne, Hwp⟩
  have hMainFn_pc : pc.env.prog.functions.get mainName = some mainFn := hprog ▸ hMainFn
  imod (gb.to_main_init (TermPost := aeneasTermPost (GF := AeneasGF) allowAbort ExpectedIO)
      (MSpecs := MSpecs) (krate := krate) (safeFunIds := safeFunIds)
      hMainKey hMainFn_pc main_itree
      (fun sglob h1 h2 h3 h4 h5 h6 => Classical.choice (hlink_ne sglob h1 h2 h3 h4 h5 h6)))
    $$ [Hglobs Hpool Hwp] with ⟨%mainSpec, Hspec, Hpre, Hpost⟩
  · iframe Hglobs Hpool Hwp
  imodintro
  iexists MSpecs, mainSpec
  iframe Hspec Hpre Hpost

/-- **Declarative `MonoInst` Polymorphic Adequacy Corollary (`aeneas_poly_universal_oracle_adequacy_x86_64`)**:
    Proves raw `X86_64` 1-step machine adequacy (`aeneasTermPost` + mask-split `NaPool`) directly
    over the declarative TCB monomorphization specification `MiniRust.Poly.MonoInst X86_64 bundle prog`
    (`PolyMiniRust/MonoSpec.lean`, verifiable in the kernel via `checkMonoInst_sound`), with zero
    `monomorphize?` or `withFreshClosures` dependency. -/
theorem aeneas_poly_universal_oracle_adequacy_x86_64
    {GF : BundledGFunctors} [AeneasStdlibPreG GF]
    (bundle : PolyBundle) (prog : Program)
    (hmono : MiniRust.Poly.MonoInst X86_64 bundle prog)
    (hInit : prog.InitOk X86_64 = true)
    (horacle : OracleValid X86_64 prog bundle)
    (hpolyWf : BundlePolyTysWf X86_64 prog bundle)
    (hexact : ∀ declId, OracleDeclExactNonLegacy X86_64 prog bundle declId)
    (hOracle : OracleNoCycleStubs bundle)
    (hwide : Target.WidePtrWf X86_64)
    (allowAbort : Bool) (ExpectedIO : String → String → Prop)
    (hVerify : ∀ [InvGS GF] [BasicMemGS X86_64 GF]
        [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF]
        (γt : LLBCThreadId) (pc : ProgCtx X86_64)
        (tbl : MiniRust.Poly.MonoTables) (mainId : Nat) (mainName : FnName)
        (pf : PolyFunction) (mainFn : Function),
      pc.bundle = bundle →
      pc.env.prog = prog →
      pc.env.stdout = .Stdout →
      pc.env.stderr = .Stderr →
      MiniRust.Poly.MonoInstWith X86_64 bundle prog tbl mainId mainName →
      findFun? bundle mainId = .ok pf →
      prog.functions.get mainName = some mainFn →
      MiniRust.Poly.FunInst X86_64 bundle prog tbl pf
        { funId := mainId, env := { tyArgs := [], constArgs := [], traitArgs := [] } } mainFn →
      ∃ (mainSpec : LFnSpec GF),
        ⊢ NaPool γt (↑unsyncN) -∗
          listSep (global_init_res X86_64 pc.env) prog.globals.entries -∗
          listSep (fn_init_res X86_64 pc.env) prog.functions.entries -∗
          ⌜∀ fnName func, prog.functions.get fnName = some func →
            ∃ fnPtr : MrThinPtr, FnPtrDomValid pc.env fnName fnPtr⌝ -∗
          listSep (vtable_init_res X86_64 pc.env) prog.vtables.entries -∗
          ⌜∀ vtName vt, prog.vtables.get vtName = some vt →
            ∃ vtPtr : ThinPointer (BasicProvenance Unit), VTablePtrDomValid pc.env vtName vtPtr⌝ -∗
          thread_count 1 -∗
          par_lock_count 0 -∗
          output_is .Stdout "" -∗
          output_is .Stderr "" -∗
          |={⊤}=>
            ⌜MainFnAbiOk mainFn⌝ ∗
            lfn_spec pc (aeneasTermPost (GF := GF) allowAbort ExpectedIO) mainFn mainSpec ∗
            mainSpec.Pre γt [] ∗
            (∀ rv, mainSpec.Post γt rv -∗
              |={⊤}=> iprop(aeneasTermPost (GF := GF) allowAbort ExpectedIO .MachineStop ∧
                aeneasTermPost (GF := GF) allowAbort ExpectedIO .MemoryLeak))) :
    ∃ (angel : AngelicResolver (BasicProvenance Unit) (Machine (BasicMem X86_64)) TerminationInfo),
      ∀ (k : Nat) (res : RawTraceResult (Machine (BasicMem X86_64)) TerminationInfo),
        RawMachineTrace (fun s => (Machine.step s).run) angel k
          (Machine.new (BasicMem X86_64) prog () .Stdout .Stderr).run res →
        (∀ d msg, res ≠ .panicked d msg) ∧
        (∀ d info out err, res = .terminated d info out err →
          d ≤ k ∧
          (((info = .MachineStop ∨ info = .MemoryLeak) ∧ ExpectedIO out err) ∨
            info = .Deadlock ∨ (allowAbort = true ∧ info = .Abort)) ∧
          (∀ msg, info ≠ .Ub msg) ∧ (allowAbort = false → info ≠ .Abort) ∧ (∀ msg, info ≠ .IllFormed msg)) ∧
        (∀ d m_k out_k err_k, res = .running d m_k out_k err_k →
          d = k ∧
          ∀ res1, RawTreeStep angel out_k err_k (Machine.step m_k).run res1 →
            (∀ msg, res1 ≠ .panic msg) ∧
            (∀ info out' err', res1 = .terminated info out' err' →
              (((info = .MachineStop ∨ info = .MemoryLeak) ∧ ExpectedIO out' err') ∨
                info = .Deadlock ∨ (allowAbort = true ∧ info = .Abort)) ∧
              (∀ msg, info ≠ .Ub msg) ∧ (allowAbort = false → info ≠ .Abort) ∧ (∀ msg, info ≠ .IllFormed msg))) := by
  rcases hmono with ⟨tbl, mainId, mainName, hspec⟩
  obtain ⟨pf, mainFn, hpf, hmain_get, hinst⟩ :=
    hspec.fns_ok { funId := mainId, env := { tyArgs := [], constArgs := [], traitArgs := [] } }
      mainName hspec.main_entry
  have hsafeIO :
      SafeStepsIO (fun s => (Machine.step s).run) (aeneasTermOk allowAbort ExpectedIO) "" ""
        (Machine.new (BasicMem X86_64) prog () .Stdout .Stderr).run := by
    refine llbc_par_verify_io_step_gen (GF := GF) prog hInit
      (fun {_ _ _ _} => aeneasTermPost (GF := GF) allowAbort ExpectedIO)
      (aeneasTermOk allowAbort ExpectedIO)
      (fun info out err => aeneasTermPost_elim allowAbort ExpectedIO info out err) ?_
    intro Hinv Hmem Hout Hts Hlk γt m₀ start_fn ret_ty t₀ retPtr retId
    iintro Hpool %hpost Hres Htc Hlk_cnt Hout0 Herr0
    let pc : ProgCtx X86_64 := mkProgCtx bundle prog m₀.toGlobalEnv
      hpost.prog_eq horacle hpolyWf hexact hOracle
    have hstart : start_fn = makeStartFunction mainName := by
      have h1 := hpost.start_fn_eq; rw [hspec.start_fn] at h1; exact (Option.some.inj h1).symm
    obtain ⟨mainSpec, Hmain⟩ :=
      @hVerify Hinv Hmem Hout Hts Hlk γt pc tbl mainId mainName pf mainFn
        rfl hpost.prog_eq hpost.stdout_eq hpost.stderr_eq hspec hpf hmain_get hinst
    iapply (threadWP_makeStartFunction_of_main_spec_sub pc
      (aeneasTermPost (GF := GF) allowAbort ExpectedIO) prog m₀ start_fn ret_ty t₀ retPtr retId
      mainName mainFn γt hInit hwide hpost.prog_eq rfl hpost hstart hmain_get)
      $$ Hpool Hres [Htc Hlk_cnt Hout0 Herr0]
    have hpc_env : m₀.toGlobalEnv = pc.env := rfl
    iintro Hpool_u Hglobs Hfuns Hvts
    icases (hpc_env ▸ fn_init_res_extract_all_dom (GF := GF) hpost :
      listSep (fn_init_res X86_64 pc.env) prog.functions.entries ⊢
        ⌜∀ fnName func, prog.functions.get fnName = some func →
          ∃ fnPtr : MrThinPtr, FnPtrDomValid pc.env fnName fnPtr⌝ ∗
        listSep (fn_init_res X86_64 pc.env) prog.functions.entries) $$ Hfuns with ⟨%hfn_ptrs, Hfuns'⟩
    icases (hpc_env ▸ LLBC.IrisExt.vtable_init_res_extract_all_dom (GF := GF) hpost :
      listSep (vtable_init_res X86_64 pc.env) prog.vtables.entries ⊢
        ⌜∀ vtName vt, prog.vtables.get vtName = some vt →
          ∃ vtPtr : ThinPointer (BasicProvenance Unit), VTablePtrDomValid pc.env vtName vtPtr⌝ ∗
        listSep (vtable_init_res X86_64 pc.env) prog.vtables.entries) $$ Hvts with ⟨%hvt_ptrs, Hvts'⟩
    ihave Hmain' := Hmain $$ Hpool_u Hglobs Hfuns' [] Hvts' [] Htc Hlk_cnt Hout0 Herr0
    · ipureintro; exact hfn_ptrs
    · ipureintro; exact hvt_ptrs
    imod Hmain' with ⟨%hm_abi, Hspec, Hpre, Hexit⟩
    imodintro
    iexists mainSpec
    isplitr; { ipureintro; exact hm_abi }
    iframe Hspec Hpre Hexit
  obtain ⟨angel, htrace⟩ := SafeStepsIO_to_raw_1step_safety X86_64 prog
    (aeneasTermOk allowAbort ExpectedIO) hsafeIO
  refine ⟨angel, fun k res hr => ?_⟩
  obtain ⟨hnp, hterm, hrun⟩ := htrace k res hr
  have hbad : ∀ info out err, aeneasTermOk allowAbort ExpectedIO info out err →
      (((info = .MachineStop ∨ info = .MemoryLeak) ∧ ExpectedIO out err) ∨
        info = .Deadlock ∨ (allowAbort = true ∧ info = .Abort)) ∧
      (∀ msg, info ≠ .Ub msg) ∧ (allowAbort = false → info ≠ .Abort) ∧ (∀ msg, info ≠ .IllFormed msg) := by
    intro info out err hok
    refine ⟨hok, ?_, ?_, ?_⟩
    · intro msg heq; subst heq
      rcases hok with ⟨h1 | h1, _⟩ | h1 | ⟨_, h1⟩ <;> cases h1
    · intro hf heq; subst heq
      rcases hok with ⟨h1 | h1, _⟩ | h1 | ⟨ht, _⟩
      · cases h1
      · cases h1
      · cases h1
      · rw [hf] at ht; cases ht
    · intro msg heq; subst heq
      rcases hok with ⟨h1 | h1, _⟩ | h1 | ⟨_, h1⟩ <;> cases h1
  refine ⟨hnp, fun d info out err ht => ?_, fun d m_k out_k err_k hk => ?_⟩
  · obtain ⟨hd, hok⟩ := hterm d info out err ht
    exact ⟨hd, hbad info out err hok⟩
  · obtain ⟨hd, hnext⟩ := hrun d m_k out_k err_k hk
    refine ⟨hd, fun res1 hr1 => ?_⟩
    obtain ⟨hnp1, ht1⟩ := hnext res1 hr1
    exact ⟨hnp1, fun info out' err' hti => hbad info out' err' (ht1 info out' err' hti)⟩

end EndToEndAdequacy

end Aeneas.IrisWP
