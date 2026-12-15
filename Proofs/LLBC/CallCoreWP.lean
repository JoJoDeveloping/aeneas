/-
  LLBC Polymorphic CFG WP — Function Calls, Return, VTables, Drop, Atomics & Concurrency (`LLBC/CallCoreWP.lean`).

  Wave 3 Part 4A (Core Call, Return, VTable, Drop, Atomics, Concurrency):
  - Section 1: `LFnSpec`, `LAllFnSpecs`, Mutual Löb Induction, & Return (`lcfg_return_raw`, `lcfg_return_live`)
  - Section 2: `LArgWP`/`LArgListWP`, Dest-Deinit-First `Call`, `FnPtr`, & Diverging `!` Calls
  - Section 3: `dyn Trait` VTable Dispatch (`lcfg_call_dyn_vtable`) & `Drop` (`lcfg_drop_noop`, `lcfg_drop_precise`)
  - Section 4: Atomic Intrinsics (`load`, `store`, `rmw`/`fetch_add`/`fetch_sub`, `cas`) & Memory Fences
  - Section 5: Concurrency (`lcfg_spawn`, `lcfg_spawn_send`, `lcfg_spawn_child_return`, `lcfg_join`, `lcfg_join_send`)
-/
import Proofs.LLBC.StmtWP
import Proofs.LLBC.ValSendSync
import Proofs.LLBC.ValOwnSubst
import Proofs.LLBC.IrisExt.DivergingCallWP
import Proofs.LLBC.IrisExt.VTableWP
import Proofs.LLBC.IrisExt.AtomicExtWP

local stepindex Nat

namespace LLBC

open _root_.Iris _root_.Iris.Std _root_.Iris.Algebra _root_.Iris.BI _root_.Iris.COFE _root_.Iris.ORA
open _root_.Iris.ProofMode
open _root_.IrisITree
open _root_.Specr _root_.MiniRust _root_.MiniRust.Iris _root_.LLBC.Poly
open _root_.MiniRust.Poly hiding CalleeInst ConstInst PlaceInstCore ValueListInst ValueInst
  PlaceInst ArgInst StmtInst StmtListInst TermInst BlockInst StandardFunInst FunInst
open LLBC.IrisExt

/-! ## Section 1: `LAllFnSpecs`, Mutual Löb, & Return -/

section LFnSpecsAndReturn

/-- Thread-ID-indexed LLBC function specification pair `(Pre, Post)` over MiniRust arguments
    and return values. -/
structure LFnSpec (GF : BundledGFunctors) where
  Pre  : LLBCThreadId → SpecList (MrValue × Ty) → IProp GF
  Post : LLBCThreadId → MrValue → IProp GF

variable {T : Type} [Target T] {hlc : HasLC} {GF : BundledGFunctors}
  [InvGS_gen hlc GF] [BasicMemGS T GF] [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF]
  [LLBCBaseGS GF]

/-- Weakest precondition for a compiled MiniRust `Function` parameterized over thread ID `γt`
    and non-atomic invariant pool `NaPool γt F`, built directly over `live_fn_wp`. -/
noncomputable def lfn_wp (pc : ProgCtx T) (TermPost : TerminationInfo → IProp GF)
    (func : Function) (spec : LFnSpec GF) : IProp GF :=
  iprop(∀ (γt : LLBCThreadId) (F : CoPset)
    (tid : ThreadId) (callers : SpecList (StackFrame (BasicMem T)))
    (caller_fr : StackFrame (BasicMem T)) (nb : BbName) (ub : Option BbName)
    (caller_ret_ptr : ThinPointer (BasicProvenance Unit))
    (st : ThreadState) (up : SpecList (ThinPointer (BasicProvenance Unit))),
    live_fn_wp pc.env TermPost func
      (fun args => iprop(spec.Pre γt args ∗ NaPool γt F))
      (fun ret_val => iprop(spec.Post γt ret_val ∗ NaPool γt F))
      tid callers caller_fr nb ub caller_ret_ptr st up)

/-- Persistent specification for a compiled MiniRust `Function` over `lfn_wp`. -/
noncomputable def lfn_spec (pc : ProgCtx T) (TermPost : TerminationInfo → IProp GF)
    (func : Function) (spec : LFnSpec GF) : IProp GF :=
  iprop(□ lfn_wp pc TermPost func spec)

instance lfn_spec_persistent (pc : ProgCtx T) (TermPost : TerminationInfo → IProp GF)
    (func : Function) (spec : LFnSpec GF) :
    Persistent (PROP := IProp GF) (lfn_spec pc TermPost func spec) := by
  unfold lfn_spec; infer_instance

/-- Convert `lfn_spec` at `(γt, F)` directly into `live_fn_spec`. -/
theorem lfn_spec_to_live_fn_spec (pc : ProgCtx T) (TermPost : TerminationInfo → IProp GF)
    (func : Function) (spec : LFnSpec GF) (γt : LLBCThreadId) (F : CoPset) :
    lfn_spec pc TermPost func spec ⊢@{IProp GF}
      live_fn_spec pc.env TermPost func
        (fun args => iprop(spec.Pre γt args ∗ NaPool γt F))
        (fun ret_val => iprop(spec.Post γt ret_val ∗ NaPool γt F)) := by
  unfold lfn_spec lfn_wp live_fn_spec
  iintro #Hspec
  imodintro
  iintro %tid %callers %caller_fr %nb %ub %caller_ret_ptr %st %up
  iapply Hspec $$ %γt %F %tid %callers %caller_fr %nb %ub %caller_ret_ptr %st %up

/-- Monotonicity of `lfn_spec` in `Pre` and `Post`. -/
theorem lfn_spec_mono (pc : ProgCtx T) (TermPost : TerminationInfo → IProp GF)
    (func : Function) (spec₁ spec₂ : LFnSpec GF)
    (hPre : ∀ γt args, spec₂.Pre γt args ⊢@{IProp GF} spec₁.Pre γt args)
    (hPost : ∀ γt rv, spec₁.Post γt rv ⊢@{IProp GF} spec₂.Post γt rv) :
    lfn_spec pc TermPost func spec₁ ⊢@{IProp GF} lfn_spec pc TermPost func spec₂ := by
  unfold lfn_spec lfn_wp live_fn_wp
  iintro #Hspec
  imodintro
  iintro %γt %F %tid %callers %caller_fr %nb %ub %caller_ret_ptr %st %up
  iintro %callee_fr %ret_ptr %arg_ptrs %args %callee_ret_ty %hp ⟨Hpre2, Hpool⟩ Hret Hargs Hdst Hcont
  ihave Hpre1 := hPre γt args $$ Hpre2
  iapply Hspec $$ %γt %F %tid %callers %caller_fr %nb %ub %caller_ret_ptr %st %up
    %callee_fr %ret_ptr %arg_ptrs %args %callee_ret_ty [] [Hpre1 Hpool] Hret Hargs Hdst [Hcont]
  · ipureintro; exact hp
  · isplitl [Hpre1]; · iexact Hpre1
    iexact Hpool
  · iintro %rv %cth %hjmp ⟨Hp1, Hpool'⟩ Hpts
    ihave Hp2 := hPost γt rv $$ Hp1
    iapply Hcont $$ [] [Hp2 Hpool'] Hpts
    · ipureintro; exact hjmp
    · isplitl [Hp2]; · iexact Hp2
      iexact Hpool'

/-- Löb induction principle for a single (possibly recursive) `lfn_spec`. -/
theorem lfn_spec_loeb (pc : ProgCtx T) (TermPost : TerminationInfo → IProp GF)
    (func : Function) (spec : LFnSpec GF) :
    □ (▷ lfn_spec pc TermPost func spec -∗ lfn_wp pc TermPost func spec) ⊢@{IProp GF}
      lfn_spec pc TermPost func spec := by
  iintro #Hbody
  iapply (Iris.BI.loeb_wand_intuitionistically (P := lfn_spec pc TermPost func spec))
  imodintro
  iintro #Hlater
  unfold lfn_spec
  imodintro
  iapply Hbody $$ Hlater

/-- Program-wide map of verified LLBC function specifications for all compiled `FnName`s
    present in `pc.env.prog.functions`. -/
noncomputable def LAllFnSpecs (pc : ProgCtx T) (TermPost : TerminationInfo → IProp GF)
    (specs : FnName → Option (LFnSpec GF)) : IProp GF :=
  iprop(□ ∀ (fnName : FnName) (func : Function) (spec : LFnSpec GF),
    ⌜pc.env.prog.functions.get fnName = some func ∧ specs fnName = some spec⌝ -∗
      lfn_spec pc TermPost func spec)

instance LAllFnSpecs_persistent (pc : ProgCtx T) (TermPost : TerminationInfo → IProp GF)
    (specs : FnName → Option (LFnSpec GF)) :
    Persistent (PROP := IProp GF) (LAllFnSpecs pc TermPost specs) := by
  unfold LAllFnSpecs; infer_instance

/-- Look up a compiled function's `lfn_spec` from `LAllFnSpecs`. -/
theorem LAllFnSpecs_lookup (pc : ProgCtx T) (TermPost : TerminationInfo → IProp GF)
    (specs : FnName → Option (LFnSpec GF)) {fnName : FnName} {func : Function} {spec : LFnSpec GF}
    (hfn : pc.env.prog.functions.get fnName = some func)
    (hspec : specs fnName = some spec) :
    LAllFnSpecs pc TermPost specs ⊢@{IProp GF} lfn_spec pc TermPost func spec := by
  unfold LAllFnSpecs
  iintro #Hall
  iapply Hall $$ %fnName %func %spec []
  ipureintro; exact ⟨hfn, hspec⟩

/-- Mutual Löb induction for verifying an entire specification map `specs` of mutually recursive
    LLBC functions in `pc.env.prog.functions`. -/
theorem LAllFnSpecs_loeb (pc : ProgCtx T) (TermPost : TerminationInfo → IProp GF)
    (specs : FnName → Option (LFnSpec GF)) :
    □ (▷ LAllFnSpecs pc TermPost specs -∗
      ∀ (fnName : FnName) (func : Function) (spec : LFnSpec GF),
        ⌜pc.env.prog.functions.get fnName = some func ∧ specs fnName = some spec⌝ -∗
        lfn_wp pc TermPost func spec) ⊢@{IProp GF}
      LAllFnSpecs pc TermPost specs := by
  iintro #Hbody
  iapply (Iris.BI.loeb_wand_intuitionistically (P := LAllFnSpecs pc TermPost specs))
  imodintro
  iintro #Hlater
  unfold LAllFnSpecs
  imodintro
  iintro %fnName %func %spec %hp
  unfold lfn_spec
  imodintro
  iapply Hbody $$ Hlater %fnName %func %spec []
  ipureintro; exact hp

/-- Pointwise monotonicity for `LAllFnSpecs`. -/
theorem LAllFnSpecs_mono (pc : ProgCtx T) (TermPost : TerminationInfo → IProp GF)
    (specs₁ specs₂ : FnName → Option (LFnSpec GF))
    (hRef : ∀ fnName spec₂, specs₂ fnName = some spec₂ →
      ∃ spec₁, specs₁ fnName = some spec₁ ∧
        (∀ γt args, spec₂.Pre γt args ⊢@{IProp GF} spec₁.Pre γt args) ∧
        (∀ γt rv, spec₁.Post γt rv ⊢@{IProp GF} spec₂.Post γt rv)) :
    LAllFnSpecs pc TermPost specs₁ ⊢@{IProp GF} LAllFnSpecs pc TermPost specs₂ := by
  unfold LAllFnSpecs
  iintro #Hall
  imodintro
  iintro %fnName %func %spec₂ ⟨%hfn, %hsp2⟩
  rcases hRef fnName spec₂ hsp2 with ⟨spec₁, hsp1, hPre, hPost⟩
  iapply (lfn_spec_mono pc TermPost func spec₁ spec₂ hPre hPost)
  iapply Hall $$ %fnName %func %spec₁ []
  ipureintro; exact ⟨hfn, hsp1⟩

omit [LLBCBaseGS GF] in
/-- Bridge `threadWP` directly into `cfg_region_wp` (with arbitrary `exits`). -/
theorem threadWP_to_cfg_region_wp (pc : ProgCtx T) (TermPost : TerminationInfo → IProp GF)
    (tid : ThreadId) (exits : BbName → Thread (BasicMem T) → IProp GF)
    (th : Thread (BasicMem T)) :
    threadWP pc.env TermPost tid th ⊢@{IProp GF} cfg_region_wp pc.env TermPost tid exits th := by
  unfold cfg_region_wp region_wp_of
  iintro Hwp _
  iexact Hwp

/-- Contextual version of `lfn_wp_of_LCfgWP`: verify a `lfn_wp` obligation under an arbitrary
    Iris context `P : IProp GF` (e.g., `▷ LAllFnSpecs ...` from mutual Löb or invariants),
    allocating a fresh empty `LLBCFrame κ γt γf` and entering `LCfgWP κ γt γf TermPost tid F`
    with all 11 pure conjuncts of `live_fn_wp` (including `LLBC.IrisExt.specMapSorted callee_fr.locals`). -/
theorem lfn_wp_of_LCfgWP_ctx {pc : ProgCtx T} {sem : SemCtx T GF pc} (κ : InstCtx T GF pc sem)
    (TermPost : TerminationInfo → IProp GF) (func : Function) (spec : LFnSpec GF)
    (P : IProp GF)
    (hbody : ∀ (γt : LLBCThreadId) (γf : GName) (F : CoPset)
      (tid : ThreadId) (callers : SpecList (StackFrame (BasicMem T)))
      (caller_fr callee_fr : StackFrame (BasicMem T))
      (nb : BbName) (ub : Option BbName)
      (caller_ret_ptr ret_ptr : ThinPointer (BasicProvenance Unit))
      (arg_ptrs : SpecList (ThinPointer (BasicProvenance Unit)))
      (args : SpecList (MrValue × Ty)) (callee_ret_ty : Ty)
      (st : ThreadState) (up : SpecList (ThinPointer (BasicProvenance Unit))),
      P -∗
      ⌜st = .Enabled ∧
        func.locals.get func.ret = some callee_ret_ty ∧
        callee_fr.func = func ∧
        callee_fr.stack_pop_action = .BackToCaller (some nb) ub caller_ret_ptr ∧
        callee_fr.next_block = func.start ∧
        callee_fr.next_stmt = 0 ∧
        callee_fr.extra = () ∧
        List.Perm callee_fr.locals.entries ((func.ret, ret_ptr) :: func.args.zip arg_ptrs) ∧
        func.args.length = args.length ∧
        arg_ptrs.length = args.length ∧
        LLBC.IrisExt.specMapSorted callee_fr.locals⌝ -∗
      spec.Pre γt args -∗
      live_frame_ret_pts T pc.env callee_fr ret_ptr callee_ret_ty -∗
      live_frame_args_pts T pc.env callee_fr func.args arg_ptrs args -∗
      live_place_pts_uninit T pc.env { ptr := caller_ret_ptr.widen none, aligned := true } (.own 1) callee_ret_ty -∗
      (∀ ret_val caller_th',
        ⌜({ stack := callers ++ [caller_fr], state := st, unwind_payloads := up } :
          Thread (BasicMem T)).jumpToBlock nb = .ret caller_th'⌝ -∗
        spec.Post γt ret_val -∗
        NaPool γt F -∗
        live_place_pts T pc.env { ptr := caller_ret_ptr.widen none, aligned := true } (.own 1) ret_val callee_ret_ty -∗
        threadWP pc.env TermPost tid caller_th') -∗
      LCfgWP κ γt γf TermPost tid F (fun _ _ => iprop(False))
        { stack := callers ++ [caller_fr, callee_fr], state := st, unwind_payloads := up }) :
    P ⊢@{IProp GF} lfn_wp pc TermPost func spec := by
  unfold lfn_wp live_fn_wp
  iintro HP %γt %F %tid %callers %caller_fr %nb %ub %caller_ret_ptr %st %up
    %callee_fr %ret_ptr %arg_ptrs %args %callee_ret_ty %hp ⟨Hpre, Hpool⟩ Hret Hargs Hdst Hcont
  iapply threadWP_fupd
  imod (LLBCFrame.alloc_empty κ γt) with ⟨%γf, Hframe⟩
  imodintro
  iapply (LCfgWP_adequacy κ γt γf TermPost tid (fun _ _ => iprop(False)))
  isplitl [HP Hpre Hret Hargs Hdst Hcont]
  · iapply (hbody γt γf F tid callers caller_fr callee_fr nb ub caller_ret_ptr
      ret_ptr arg_ptrs args callee_ret_ty st up) $$ HP [] Hpre Hret Hargs Hdst [Hcont]
    · ipureintro; exact hp
    · iintro %rv %cth %hjmp Hp Hpool' Hpts
      iapply Hcont $$ [] [Hp Hpool'] Hpts
      · ipureintro; exact hjmp
      · isplitl [Hp]; · iexact Hp
        iexact Hpool'
  · iframe Hframe Hpool
    iintro %bb %th' _ _ _ Hfalse
    iexfalso; iexact Hfalse

/-- Verify a `lfn_wp` obligation by allocating a fresh empty `LLBCFrame κ γt γf` and entering
    `LCfgWP κ γt γf TermPost tid F (fun _ _ => False)` on the callee frame, exposing all 11
    pure conjuncts of `live_fn_wp` (including `LLBC.IrisExt.specMapSorted callee_fr.locals`). -/
theorem lfn_wp_of_LCfgWP {pc : ProgCtx T} {sem : SemCtx T GF pc} (κ : InstCtx T GF pc sem)
    (TermPost : TerminationInfo → IProp GF) (func : Function) (spec : LFnSpec GF)
    (hbody : ∀ (γt : LLBCThreadId) (γf : GName) (F : CoPset)
      (tid : ThreadId) (callers : SpecList (StackFrame (BasicMem T)))
      (caller_fr callee_fr : StackFrame (BasicMem T))
      (nb : BbName) (ub : Option BbName)
      (caller_ret_ptr ret_ptr : ThinPointer (BasicProvenance Unit))
      (arg_ptrs : SpecList (ThinPointer (BasicProvenance Unit)))
      (args : SpecList (MrValue × Ty)) (callee_ret_ty : Ty)
      (st : ThreadState) (up : SpecList (ThinPointer (BasicProvenance Unit))),
      ⌜st = .Enabled ∧
        func.locals.get func.ret = some callee_ret_ty ∧
        callee_fr.func = func ∧
        callee_fr.stack_pop_action = .BackToCaller (some nb) ub caller_ret_ptr ∧
        callee_fr.next_block = func.start ∧
        callee_fr.next_stmt = 0 ∧
        callee_fr.extra = () ∧
        List.Perm callee_fr.locals.entries ((func.ret, ret_ptr) :: func.args.zip arg_ptrs) ∧
        func.args.length = args.length ∧
        arg_ptrs.length = args.length ∧
        LLBC.IrisExt.specMapSorted callee_fr.locals⌝ -∗
      spec.Pre γt args -∗
      live_frame_ret_pts T pc.env callee_fr ret_ptr callee_ret_ty -∗
      live_frame_args_pts T pc.env callee_fr func.args arg_ptrs args -∗
      live_place_pts_uninit T pc.env { ptr := caller_ret_ptr.widen none, aligned := true } (.own 1) callee_ret_ty -∗
      (∀ ret_val caller_th',
        ⌜({ stack := callers ++ [caller_fr], state := st, unwind_payloads := up } :
          Thread (BasicMem T)).jumpToBlock nb = .ret caller_th'⌝ -∗
        spec.Post γt ret_val -∗
        NaPool γt F -∗
        live_place_pts T pc.env { ptr := caller_ret_ptr.widen none, aligned := true } (.own 1) ret_val callee_ret_ty -∗
        threadWP pc.env TermPost tid caller_th') -∗
      LCfgWP κ γt γf TermPost tid F (fun _ _ => iprop(False))
        { stack := callers ++ [caller_fr, callee_fr], state := st, unwind_payloads := up }) :
    ⊢@{IProp GF} lfn_wp pc TermPost func spec := by
  iapply (lfn_wp_of_LCfgWP_ctx κ TermPost func spec iprop(True))
  · intro γt γf F tid callers caller_fr callee_fr nb ub caller_ret_ptr ret_ptr arg_ptrs args
      callee_ret_ty st up
    iintro _
    iapply (hbody γt γf F tid callers caller_fr callee_fr nb ub caller_ret_ptr ret_ptr arg_ptrs args
      callee_ret_ty st up)
  · itrivial

/-! ### Return Terminator Rules in `LCfgWP` -/

section ReturnRules

variable {pc : ProgCtx T} {sem : SemCtx T GF pc}

/-- Raw `Terminator.Return` rule in `LCfgWP` returning to the caller frame and tearing down the
    callee's `LLBCFrame` while threading `NaPool γt F` into the caller's continuation. -/
theorem lcfg_return_raw (hwide : Target.WidePtrWf T)
    (κ : InstCtx T GF pc sem) (γt : LLBCThreadId) (γf : GName) (TermPost : TerminationInfo → IProp GF)
    (tid : ThreadId) {F : CoPset} (exits : BbName → Thread (BasicMem T) → IProp GF) (caller_fr fr : StackFrame (BasicMem T))
    (callers : SpecList (StackFrame (BasicMem T))) (up : SpecList (ThinPointer (BasicProvenance Unit)))
    (blk : BasicBlock) (nb : BbName) (ub : Option BbName)
    (caller_ret_ptr ret_local_ptr : ThinPointer (BasicProvenance Unit)) (callee_ty : Ty) (ret_val : MrValue)
    (pref suff : List (LocalName × ThinPointer (BasicProvenance Unit))) (D : IProp GF)
    (hblk : fr.func.blocks.get fr.next_block = some blk) (heq : (fr.next_stmt == blk.statements.len) = true)
    (hterm : blk.terminator = .Return) (hpop : fr.stack_pop_action = .BackToCaller (some nb) ub caller_ret_ptr)
    (hret : fr.func.locals.get fr.func.ret = some callee_ty) (hloc : fr.locals.get fr.func.ret = some ret_local_ptr)
    (hentries : fr.locals.entries = pref ++ (fr.func.ret, ret_local_ptr) :: suff) (hwf : callee_ty.Wf T pc.env.prog)
    (hDeref : D ⊢ WPi (embedLangStep tid (pc.env.checkValueDerefLang ret_val callee_ty).run) @>
      langH T (threadWP pc.env TermPost) NoErrPost; ⊤ {{ fun () => D }}) :
    D ∗
      (∃ ret_id ret_sz ret_al,
        ⌜ret_local_ptr.provenance = some (ret_id, ()) ∧
          callee_ty.layout? T = some (.Sized ret_sz ret_al)⌝ ∗
        alloc_info (T := T) ret_id .Stack ret_local_ptr.addr ret_sz ret_al ∗
        alloc_alive (T := T) ret_id .Stack ret_sz (.own 1)) ∗
      place_pts T pc.env { ptr := ret_local_ptr.widen none, aligned := true } (.own 1) ret_val callee_ty ∗
      listSep (local_slot_res T pc.env fr.func) (pref ++ suff) ∗
      place_pts_uninit T pc.env { ptr := caller_ret_ptr.widen none, aligned := true } (.own 1) callee_ty ∗
      (D -∗ NaPool γt F -∗
        place_pts T pc.env { ptr := caller_ret_ptr.widen none, aligned := true } (.own 1) ret_val callee_ty -∗
        threadWP pc.env TermPost tid
          { stack := callers ++ [caller_fr.jumpToBlock nb], state := .Enabled, unwind_payloads := up }) ⊢@{IProp GF}
      LCfgWP κ γt γf TermPost tid F exits
        { stack := callers ++ [caller_fr, fr], state := .Enabled, unwind_payloads := up } := by
  unfold LCfgWP
  iintro ⟨HD, Hret_alloc, Hret_pts, Hother_locals, Hdst_uninit, Hcont⟩ _Hframe Hpool
  iapply (cfg_region_wp_return_backToCaller hwide pc.env TermPost tid
    (fun bb th' => iprop(LLBCFrame κ γt γf ∗ NaPool γt F ∗ exits bb th'))
    caller_fr fr callers up blk nb ub caller_ret_ptr ret_local_ptr callee_ty ret_val
    pref suff D hblk heq hterm hpop hret hloc hentries hwf hDeref)
  isplitl [HD]; · iexact HD
  isplitl [Hret_alloc]; · iexact Hret_alloc
  isplitl [Hret_pts]; · iexact Hret_pts
  isplitl [Hother_locals]; · iexact Hother_locals
  isplitl [Hdst_uninit]; · iexact Hdst_uninit
  iintro HD' Hdst_pts
  iapply (threadWP_to_cfg_region_wp pc TermPost tid _)
  iapply Hcont $$ HD' Hpool Hdst_pts

/-- Live `Terminator.Return` rule in `LCfgWP` returning to the caller frame, consuming/dropping
    the callee's `LLBCFrame κ γt γf` and passing `NaPool γt F` + `live_place_pts` on the
    caller's return destination into the caller's `threadWP` continuation. -/
theorem lcfg_return_live (hwide : Target.WidePtrWf T)
    (κ : InstCtx T GF pc sem) (γt : LLBCThreadId) (γf : GName) (TermPost : TerminationInfo → IProp GF)
    (tid : ThreadId) {F : CoPset} (exits : BbName → Thread (BasicMem T) → IProp GF) (caller_fr fr : StackFrame (BasicMem T))
    (callers : SpecList (StackFrame (BasicMem T))) (up : SpecList (ThinPointer (BasicProvenance Unit)))
    (blk : BasicBlock) (nb : BbName) (ub : Option BbName)
    (caller_ret_ptr ret_local_ptr : ThinPointer (BasicProvenance Unit)) (callee_ty : Ty) (ret_val : MrValue)
    (pref suff : List (LocalName × ThinPointer (BasicProvenance Unit))) (D : IProp GF)
    (hblk : fr.func.blocks.get fr.next_block = some blk) (heq : (fr.next_stmt == blk.statements.len) = true)
    (hterm : blk.terminator = .Return) (hpop : fr.stack_pop_action = .BackToCaller (some nb) ub caller_ret_ptr)
    (hret : fr.func.locals.get fr.func.ret = some callee_ty) (hloc : fr.locals.get fr.func.ret = some ret_local_ptr)
    (hentries : fr.locals.entries = pref ++ (fr.func.ret, ret_local_ptr) :: suff) (hwf : callee_ty.Wf T pc.env.prog)
    (hDeref : D ⊢ WPi (embedLangStep tid (pc.env.checkValueDerefLang ret_val callee_ty).run) @>
      langH T (threadWP pc.env TermPost) NoErrPost; ⊤ {{ fun () => D }}) :
    D ∗
      (∃ ret_id ret_sz ret_al,
        ⌜ret_local_ptr.provenance = some (ret_id, ()) ∧
          callee_ty.layout? T = some (.Sized ret_sz ret_al)⌝ ∗
        stackSlotTok T ret_id .Stack ret_local_ptr.addr ret_sz ret_al) ∗
      live_place_pts T pc.env { ptr := ret_local_ptr.widen none, aligned := true } (.own 1) ret_val callee_ty ∗
      listSep (live_local_slot_res T pc.env fr.func) (pref ++ suff) ∗
      live_place_pts_uninit T pc.env { ptr := caller_ret_ptr.widen none, aligned := true } (.own 1) callee_ty ∗
      (D -∗ NaPool γt F -∗
        live_place_pts T pc.env { ptr := caller_ret_ptr.widen none, aligned := true } (.own 1) ret_val callee_ty -∗
        threadWP pc.env TermPost tid
          { stack := callers ++ [caller_fr.jumpToBlock nb], state := .Enabled, unwind_payloads := up }) ⊢@{IProp GF}
      LCfgWP κ γt γf TermPost tid F exits
        { stack := callers ++ [caller_fr, fr], state := .Enabled, unwind_payloads := up } := by
  unfold LCfgWP
  iintro ⟨HD, Hret_tok, Hret_live, Hother_live, Hdst_live, Hcont⟩ _Hframe Hpool
  iapply (cfg_region_wp_return_backToCaller_live hwide pc.env TermPost tid
    (fun bb th' => iprop(LLBCFrame κ γt γf ∗ NaPool γt F ∗ exits bb th'))
    caller_fr fr callers up blk nb ub caller_ret_ptr ret_local_ptr callee_ty ret_val
    pref suff D hblk heq hterm hpop hret hloc hentries hwf hDeref)
  isplitl [HD]; · iexact HD
  isplitl [Hret_tok]; · iexact Hret_tok
  isplitl [Hret_live]; · iexact Hret_live
  isplitl [Hother_live]; · iexact Hother_live
  isplitl [Hdst_live]; · iexact Hdst_live
  iintro HD' Hdst_live'
  iapply (threadWP_to_cfg_region_wp pc TermPost tid _)
  iapply Hcont $$ HD' Hpool Hdst_live'

omit [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF] in
/-- Extract a live stack slot `.alloc id` out of `LLBCFrame κ γt γf` into
    `stackSlotTok ∗ ownValPlace`, deleting it from `γf` (used when returning or tearing down locals). -/
theorem LLBCFrame.take_stack_slot (κ : InstCtx T GF pc sem) (γt : LLBCThreadId) (γf : GName)
    (id : AllocId) (pty : PolyTyId) (v : LLBCVal) :
    locOwn (GF := GF) γf (.alloc id) pty v -∗
      LLBCFrame κ γt γf ==∗
        LLBCFrame κ γt γf ∗
        ∃ (baseAddr : Address) (sz : Size) (al : Align) (rty : ResolvedTy),
          ⌜κ.resolvePoly? pty false 64 = .ok rty ∧
            rty.ty.layout? T = some (.Sized sz al)⌝ ∗
          stackSlotTok T id .Stack baseAddr sz al ∗
          ownValPlace κ γt (stackPlace id baseAddr) pty v := by
  unfold LLBCFrame locOwn
  iintro Hfrag ⟨%Ω, Hauth, Hcells⟩
  icases frameMap_lookup $$ Hauth Hfrag with %hget
  icases (ownFrameCells_delete κ γt hget).mp $$ Hcells with ⟨Hcell, Hrest⟩
  imod frameMap_delete (.alloc id) ⟨pty, v⟩ $$ Hauth Hfrag with Hauth'
  imodintro
  isplitl [Hauth' Hrest]
  · iexists (Iris.Std.delete Ω (.alloc id))
    iframe Hauth' Hrest
  · unfold locCells
    iexact Hcell

omit [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF] in
/-- Lift `LLBCFrame.take_stack_slot` into `LUpd1`, extracting a live stack slot `.alloc id`
    from `LLBCFrame κ γt γf` into `stackSlotTok ∗ ownValPlace` so `LCfgWP` bodies tracking
    return locals in `LLBCFrame` can transition directly into `lcfg_return_live` via `LCfgWP_lupd`. -/
theorem lupd_take_stack_slot (κ : InstCtx T GF pc sem) (γt : LLBCThreadId) (γf : GName)
    {E F : CoPset} (id : AllocId) (pty : PolyTyId) (v : LLBCVal) :
    locOwn (GF := GF) γf (.alloc id) pty v ⊢@{IProp GF}
      LUpd1 κ γt γf E F
        iprop(∃ (baseAddr : Address) (sz : Size) (al : Align) (rty : ResolvedTy),
          ⌜κ.resolvePoly? pty false 64 = .ok rty ∧
            rty.ty.layout? T = some (.Sized sz al)⌝ ∗
          stackSlotTok T id .Stack baseAddr sz al ∗
          ownValPlace κ γt (stackPlace id baseAddr) pty v) := by
  iintro Hfrag
  iapply (LUpd_frame_only κ γt γf F)
  iintro Hframe
  iapply (LLBCFrame.take_stack_slot κ γt γf id pty v) $$ Hfrag Hframe

end ReturnRules

end LFnSpecsAndReturn

/-! ## Section 2: `LArgWP`/`LArgListWP`, Dest-Deinit-First `Call`, `FnPtr`, & Diverging `!` Calls -/

section CallAndDivergingRules

variable {T : Type} [Target T] {hlc : HasLC} {GF : BundledGFunctors}
  [InvGS_gen hlc GF] [BasicMemGS T GF] [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF]
  [LLBCBaseGS GF] {pc : ProgCtx T} {sem : SemCtx T GF pc}

/-! ### `LArgWP` & `LArgListWP` (Argument Evaluation) -/

/-- Wave 3 argument-evaluation judgment threading `LLBCFrame κ γt γf` and `NaPool γt F₁ → F₂`
    across `Thread.evalArgumentLang`. -/
noncomputable def LArgWP (κ : InstCtx T GF pc sem) (γt : LLBCThreadId) (γf : GName)
    (SpawnOblig : ThreadId → Thread (BasicMem T) → IProp GF) (TermPost : TerminationInfo → IProp GF)
    (tid : ThreadId) (E F₁ F₂ : CoPset) (self : Thread (BasicMem T)) (arg : ArgumentExpr)
    (Φ : MrValue → Ty → IProp GF) : IProp GF :=
  iprop(LLBCFrame κ γt γf -∗ NaPool γt F₁ -∗
    WPi (embedLangStep tid (self.evalArgumentLang pc.env arg).run) @>
      langH T SpawnOblig TermPost; E
      {{ fun ((mv, mty), th1) =>
        iprop(⌜th1 = self⌝ ∗ LLBCFrame κ γt γf ∗ NaPool γt F₂ ∗ Φ mv mty) }})

theorem LArgWP_elim (κ : InstCtx T GF pc sem) (γt : LLBCThreadId) (γf : GName)
    (SpawnOblig : ThreadId → Thread (BasicMem T) → IProp GF) (TermPost : TerminationInfo → IProp GF)
    (tid : ThreadId) {E F₁ F₂ : CoPset} {self : Thread (BasicMem T)} {arg : ArgumentExpr}
    {Φ : MrValue → Ty → IProp GF} :
    LArgWP κ γt γf SpawnOblig TermPost tid E F₁ F₂ self arg Φ ⊢@{IProp GF}
      LLBCFrame κ γt γf -∗ NaPool γt F₁ -∗
        WPi (embedLangStep tid (self.evalArgumentLang pc.env arg).run) @>
          langH T SpawnOblig TermPost; E
          {{ fun ((mv, mty), th1) =>
            iprop(⌜th1 = self⌝ ∗ LLBCFrame κ γt γf ∗ NaPool γt F₂ ∗ Φ mv mty) }} :=
  .rfl

theorem LArgWP_wand (κ : InstCtx T GF pc sem) (γt : LLBCThreadId) (γf : GName)
    (SpawnOblig : ThreadId → Thread (BasicMem T) → IProp GF) (TermPost : TerminationInfo → IProp GF)
    (tid : ThreadId) {E F₁ F₂ : CoPset} {self : Thread (BasicMem T)} {arg : ArgumentExpr}
    {Φ Ψ : MrValue → Ty → IProp GF} :
    ⊢@{IProp GF}
      (∀ mv mty, Φ mv mty -∗ Ψ mv mty) -∗
      LArgWP κ γt γf SpawnOblig TermPost tid E F₁ F₂ self arg Φ -∗
      LArgWP κ γt γf SpawnOblig TermPost tid E F₁ F₂ self arg Ψ := by
  unfold LArgWP
  iintro Hwand Hwp Hframe Hpool
  ihave H1 := Hwp $$ Hframe Hpool
  iapply wpi_wand $$ H1
  iintro %res ⟨%hth, Hframe', Hpool', HΦ⟩
  isplitr; · ipureintro; exact hth
  iframe Hframe' Hpool'
  iapply Hwand $$ HΦ

theorem LArgWP_mono (κ : InstCtx T GF pc sem) (γt : LLBCThreadId) (γf : GName)
    (SpawnOblig : ThreadId → Thread (BasicMem T) → IProp GF) (TermPost : TerminationInfo → IProp GF)
    (tid : ThreadId) {E F₁ F₂ : CoPset} {self : Thread (BasicMem T)} {arg : ArgumentExpr} {Φ Ψ : MrValue → Ty → IProp GF}
    (h : ∀ mv mty, Φ mv mty ⊢@{IProp GF} Ψ mv mty) :
    LArgWP κ γt γf SpawnOblig TermPost tid E F₁ F₂ self arg Φ ⊢@{IProp GF}
      LArgWP κ γt γf SpawnOblig TermPost tid E F₁ F₂ self arg Ψ := by
  iintro Hwp
  iapply (LArgWP_wand κ γt γf SpawnOblig TermPost tid) $$ [] Hwp
  iintro %mv %mty HΦ; iapply h $$ HΦ

theorem LArgWP_frame_l (κ : InstCtx T GF pc sem) (γt : LLBCThreadId) (γf : GName)
    (SpawnOblig : ThreadId → Thread (BasicMem T) → IProp GF) (TermPost : TerminationInfo → IProp GF)
    (tid : ThreadId) {E F₁ F₂ : CoPset} {self : Thread (BasicMem T)} {arg : ArgumentExpr}
    {R : IProp GF} {Φ : MrValue → Ty → IProp GF} :
    ⊢@{IProp GF}
      R ∗ LArgWP κ γt γf SpawnOblig TermPost tid E F₁ F₂ self arg Φ -∗
      LArgWP κ γt γf SpawnOblig TermPost tid E F₁ F₂ self arg
        (fun mv mty => iprop(R ∗ Φ mv mty)) := by
  iintro ⟨HR, Hwp⟩
  iapply (LArgWP_wand κ γt γf SpawnOblig TermPost tid) $$ [HR] Hwp
  iintro %mv %mty HΦ; iframe HR HΦ

theorem LArgWP_frame_r (κ : InstCtx T GF pc sem) (γt : LLBCThreadId) (γf : GName)
    (SpawnOblig : ThreadId → Thread (BasicMem T) → IProp GF) (TermPost : TerminationInfo → IProp GF)
    (tid : ThreadId) {E F₁ F₂ : CoPset} {self : Thread (BasicMem T)} {arg : ArgumentExpr}
    {Φ : MrValue → Ty → IProp GF} {R : IProp GF} :
    ⊢@{IProp GF}
      LArgWP κ γt γf SpawnOblig TermPost tid E F₁ F₂ self arg Φ ∗ R -∗
      LArgWP κ γt γf SpawnOblig TermPost tid E F₁ F₂ self arg
        (fun mv mty => iprop(Φ mv mty ∗ R)) := by
  iintro ⟨Hwp, HR⟩
  iapply (LArgWP_wand κ γt γf SpawnOblig TermPost tid) $$ [HR] Hwp
  iintro %mv %mty HΦ; iframe HΦ HR

theorem LArgWP_lupd_l (κ : InstCtx T GF pc sem) (γt : LLBCThreadId) (γf : GName)
    (SpawnOblig : ThreadId → Thread (BasicMem T) → IProp GF) (TermPost : TerminationInfo → IProp GF)
    (tid : ThreadId) {E F₁ F₁' F₂ : CoPset} {self : Thread (BasicMem T)} {arg : ArgumentExpr}
    {R : IProp GF} {Φ : MrValue → Ty → IProp GF} :
    ⊢@{IProp GF}
      LUpd κ γt γf E E F₁ F₁' R -∗
      (R -∗ LArgWP κ γt γf SpawnOblig TermPost tid E F₁' F₂ self arg Φ) -∗
      LArgWP κ γt γf SpawnOblig TermPost tid E F₁ F₂ self arg Φ := by
  unfold LUpd LArgWP
  iintro Hupd Hcont Hframe Hpool
  imod Hupd $$ Hframe Hpool with ⟨Hframe', Hpool', HR⟩
  iapply Hcont $$ HR Hframe' Hpool'

theorem LArgWP_noErr_weaken (κ : InstCtx T GF pc sem) (γt : LLBCThreadId) (γf : GName)
    (SpawnOblig : ThreadId → Thread (BasicMem T) → IProp GF) (TermPost : TerminationInfo → IProp GF)
    (tid : ThreadId) {E F₁ F₂ : CoPset} {self : Thread (BasicMem T)} {arg : ArgumentExpr}
    {Φ : MrValue → Ty → IProp GF} :
    LArgWP κ γt γf SpawnOblig NoErrPost tid E F₁ F₂ self arg Φ ⊢@{IProp GF}
      LArgWP κ γt γf SpawnOblig TermPost tid E F₁ F₂ self arg Φ := by
  unfold LArgWP
  iintro Hwp Hframe Hpool
  iapply (wpi_lang_noErr_weaken SpawnOblig TermPost tid E E)
  iapply Hwp $$ Hframe Hpool

/-- Evaluate `.ByValue valExpr` in `LArgWP` via `LValWP`. -/
theorem larg_byValue (κ : InstCtx T GF pc sem) (γt : LLBCThreadId) (γf : GName)
    (SpawnOblig : ThreadId → Thread (BasicMem T) → IProp GF) (TermPost : TerminationInfo → IProp GF)
    (tid : ThreadId) {E F₁ F₂ : CoPset} (self : Thread (BasicMem T)) (valExpr : ValueExpr)
    (Φ : MrValue → Ty → IProp GF) :
    LValWP κ γt γf SpawnOblig TermPost tid E F₁ F₂ self valExpr Φ ⊢@{IProp GF}
      LArgWP κ γt γf SpawnOblig TermPost tid E F₁ F₂ self (.ByValue valExpr) Φ := by
  unfold LValWP LArgWP Thread.evalArgumentLang
  iintro H Hframe Hpool
  iapply H $$ Hframe Hpool

/-- Evaluate `.InPlace placeExpr` in `LArgWP` (requiring `F₁ = F₂` and `E = ⊤`), consuming
    `live_place_pts` and returning `live_place_pts_uninit ∗ val_valid ∗ D`. -/
theorem larg_inPlace_live (κ : InstCtx T GF pc sem) (γt : LLBCThreadId) (γf : GName)
    (SpawnOblig : ThreadId → Thread (BasicMem T) → IProp GF) (TermPost : TerminationInfo → IProp GF)
    (tid : ThreadId) {F₁ F₂ : CoPset} (self : Thread (BasicMem T)) (placeExpr : PlaceExpr)
    (Φ : MrValue → Ty → IProp GF) (P : IProp GF)
    (hplace : P ⊢@{IProp GF}
      LPlaceWP κ γt γf SpawnOblig NoErrPost tid ⊤ F₁ F₂ self placeExpr
        (fun p ty => iprop(∃ v D,
          ⌜ty.Wf T pc.env.prog ∧
            (D ⊢ WPi (embedLangStep tid (pc.env.checkValueDerefLang v ty).run) @>
              langH T SpawnOblig NoErrPost; ⊤ {{ fun () => D }})⌝ ∗
          live_place_pts T pc.env p (.own 1) v ty ∗ D ∗
          (live_place_pts_uninit T pc.env p (.own 1) ty ∗ val_valid T pc.env v ty ∗ D -∗ Φ v ty)))) :
    P ⊢@{IProp GF}
      LArgWP κ γt γf SpawnOblig TermPost tid ⊤ F₁ F₂ self (.InPlace placeExpr) Φ := by
  unfold LArgWP
  iintro HP Hframe Hpool
  iapply (iwp_evalArgumentLang_inPlace_live SpawnOblig TermPost tid self pc.env placeExpr
    (fun ((mv, mty), th1) => iprop(⌜th1 = self⌝ ∗ LLBCFrame κ γt γf ∗ NaPool γt F₂ ∗ Φ mv mty))
    iprop(P ∗ LLBCFrame κ γt γf ∗ NaPool γt F₁))
  · iintro ⟨HP', Hf, Hp⟩
    have hplace' := hplace
    unfold LPlaceWP at hplace'
    ihave H1 := hplace' $$ HP' Hf Hp
    iapply wpi_wand $$ H1
    iintro %res ⟨%hth, Hf', Hp', %v, %D, %hpure, Hlive, HD, Hwand⟩
    rcases res with ⟨⟨p, ty⟩, th1⟩
    dsimp only at hth; subst hth
    iexists v, D
    isplitr; · ipureintro; exact hpure
    isplitl [Hlive]; · iexact Hlive
    isplitl [HD]; · iexact HD
    iintro ⟨Hun, Hv, HD'⟩
    isplitr; · ipureintro; rfl
    iframe Hf' Hp'
    iapply Hwand $$ [Hun Hv HD']
    iframe Hun Hv HD'
  · iframe HP Hframe Hpool

/-- No-safe-ptrs specialization of `larg_inPlace_live` requiring no `D` dereferenceability witness. -/
theorem larg_inPlace_noSafePtrs_live (κ : InstCtx T GF pc sem) (γt : LLBCThreadId) (γf : GName)
    (SpawnOblig : ThreadId → Thread (BasicMem T) → IProp GF) (TermPost : TerminationInfo → IProp GF)
    (tid : ThreadId) {F₁ F₂ : CoPset} (self : Thread (BasicMem T)) (placeExpr : PlaceExpr)
    (Φ : MrValue → Ty → IProp GF) (P : IProp GF)
    (hplace : P ⊢@{IProp GF}
      LPlaceWP κ γt γf SpawnOblig NoErrPost tid ⊤ F₁ F₂ self placeExpr
        (fun p ty => iprop(∃ v,
          ⌜ty.Wf T pc.env.prog ∧ ty.hasNoSafePtrs = true⌝ ∗
          live_place_pts T pc.env p (.own 1) v ty ∗
          (live_place_pts_uninit T pc.env p (.own 1) ty ∗ val_valid T pc.env v ty -∗ Φ v ty)))) :
    P ⊢@{IProp GF}
      LArgWP κ γt γf SpawnOblig TermPost tid ⊤ F₁ F₂ self (.InPlace placeExpr) Φ := by
  unfold LArgWP
  iintro HP Hframe Hpool
  iapply (iwp_evalArgumentLang_inPlace_noSafePtrs_live SpawnOblig TermPost tid self pc.env placeExpr
    (fun ((mv, mty), th1) => iprop(⌜th1 = self⌝ ∗ LLBCFrame κ γt γf ∗ NaPool γt F₂ ∗ Φ mv mty))
    iprop(P ∗ LLBCFrame κ γt γf ∗ NaPool γt F₁))
  · iintro ⟨HP', Hf, Hp⟩
    have hplace' := hplace
    unfold LPlaceWP at hplace'
    ihave H1 := hplace' $$ HP' Hf Hp
    iapply wpi_wand $$ H1
    iintro %res ⟨%hth, Hf', Hp', %v, %hpure, Hlive, Hwand⟩
    rcases res with ⟨⟨p, ty⟩, th1⟩
    dsimp only at hth; subst hth
    iexists v
    isplitr; · ipureintro; exact hpure
    isplitl [Hlive]; · iexact Hlive
    iintro ⟨Hun, Hv⟩
    isplitr; · ipureintro; rfl
    iframe Hf' Hp'
    iapply Hwand $$ [Hun Hv]
    iframe Hun Hv
  · iframe HP Hframe Hpool

/-- Wave 3 argument-list evaluation judgment threading `LLBCFrame κ γt γf` and `NaPool γt F₁ → F₂`
    across `evalArgsWP` (at mask `⊤`). -/
noncomputable def LArgListWP (κ : InstCtx T GF pc sem) (γt : LLBCThreadId) (γf : GName)
    (SpawnOblig : ThreadId → Thread (BasicMem T) → IProp GF) (tid : ThreadId) (F₁ F₂ : CoPset)
    (self : Thread (BasicMem T)) (args : SpecList ArgumentExpr)
    (Φ : SpecList (MrValue × Ty) → IProp GF) : IProp GF :=
  iprop(LLBCFrame κ γt γf -∗ NaPool γt F₁ -∗
    evalArgsWP SpawnOblig tid pc.env args self (fun (evalArgs, th1) =>
      iprop(⌜th1 = self⌝ ∗ LLBCFrame κ γt γf ∗ NaPool γt F₂ ∗ Φ evalArgs)))

theorem LArgListWP_elim (κ : InstCtx T GF pc sem) (γt : LLBCThreadId) (γf : GName)
    (SpawnOblig : ThreadId → Thread (BasicMem T) → IProp GF) (tid : ThreadId) {F₁ F₂ : CoPset}
    {self : Thread (BasicMem T)} {args : SpecList ArgumentExpr}
    {Φ : SpecList (MrValue × Ty) → IProp GF} :
    ⊢@{IProp GF}
      LArgListWP κ γt γf SpawnOblig tid F₁ F₂ self args Φ -∗
      LLBCFrame κ γt γf -∗ NaPool γt F₁ -∗
      evalArgsWP SpawnOblig tid pc.env args self (fun (evalArgs, th1) =>
        iprop(⌜th1 = self⌝ ∗ LLBCFrame κ γt γf ∗ NaPool γt F₂ ∗ Φ evalArgs)) := by
  unfold LArgListWP
  iintro H Hframe Hpool
  iapply H $$ Hframe Hpool

theorem LArgListWP_wand (κ : InstCtx T GF pc sem) (γt : LLBCThreadId) (γf : GName)
    (SpawnOblig : ThreadId → Thread (BasicMem T) → IProp GF) (tid : ThreadId) {F₁ F₂ : CoPset}
    {self : Thread (BasicMem T)} {args : SpecList ArgumentExpr}
    {Φ Ψ : SpecList (MrValue × Ty) → IProp GF} :
    ⊢@{IProp GF}
      (∀ evalArgs, Φ evalArgs -∗ Ψ evalArgs) -∗
      LArgListWP κ γt γf SpawnOblig tid F₁ F₂ self args Φ -∗
      LArgListWP κ γt γf SpawnOblig tid F₁ F₂ self args Ψ := by
  unfold LArgListWP
  iintro Hwand Hwp Hframe Hpool
  ihave H1 := Hwp $$ Hframe Hpool
  iapply (evalArgsWP_mono SpawnOblig tid pc.env args self
    (fun (evalArgs, th1) =>
      iprop(⌜th1 = self⌝ ∗ LLBCFrame κ γt γf ∗ NaPool γt F₂ ∗ Φ evalArgs)) _)
  isplitr [H1]
  · iintro %res ⟨%hth, Hframe', Hpool', HΦ⟩
    isplitr; · ipureintro; exact hth
    iframe Hframe' Hpool'
    iapply Hwand $$ HΦ
  · iexact H1

theorem LArgListWP_nil (κ : InstCtx T GF pc sem) (γt : LLBCThreadId) (γf : GName)
    (SpawnOblig : ThreadId → Thread (BasicMem T) → IProp GF)
    (tid : ThreadId) {F : CoPset} (self : Thread (BasicMem T)) :
    (emp : IProp GF) ⊢@{IProp GF}
      LArgListWP κ γt γf SpawnOblig tid F F self []
        (fun evalArgs => iprop(⌜evalArgs = []⌝)) := by
  unfold LArgListWP evalArgsWP
  iintro _ Hframe Hpool
  isplitr; · ipureintro; rfl
  iframe Hframe Hpool
  ipureintro; rfl

theorem LArgListWP_cons (κ : InstCtx T GF pc sem) (γt : LLBCThreadId) (γf : GName)
    (SpawnOblig : ThreadId → Thread (BasicMem T) → IProp GF) (tid : ThreadId) {F₁ F₂ F₃ : CoPset}
    (self : Thread (BasicMem T)) (arg : ArgumentExpr) (rest : SpecList ArgumentExpr)
    (Φ : SpecList (MrValue × Ty) → IProp GF) (P : IProp GF)
    (hstep : P ⊢@{IProp GF}
      LArgWP κ γt γf SpawnOblig NoErrPost tid ⊤ F₁ F₂ self arg
        (fun mv mty => LArgListWP κ γt γf SpawnOblig tid F₂ F₃ self rest (fun mvs => Φ ((mv, mty) :: mvs)))) :
    P ⊢@{IProp GF}
      LArgListWP κ γt γf SpawnOblig tid F₁ F₃ self (arg :: rest) Φ := by
  unfold LArgListWP
  dsimp only [evalArgsWP]
  iintro HP Hframe Hpool
  have hstep' := hstep
  unfold LArgWP LArgListWP at hstep'
  ihave H1 := hstep' $$ HP Hframe Hpool
  iapply wpi_wand $$ H1
  iintro %res1
  rcases res1 with ⟨⟨v, ty⟩, th1⟩
  iintro ⟨%hth1, Hf1, Hp1, Hrest⟩
  subst th1
  ihave H2 := Hrest $$ Hf1 Hp1
  iapply (evalArgsWP_mono SpawnOblig tid pc.env rest self
    (fun (vs, th2) =>
      iprop(⌜th2 = self⌝ ∗ LLBCFrame κ γt γf ∗ NaPool γt F₃ ∗ Φ ((v, ty) :: vs))) _)
  isplitr [H2]
  · iintro %res2
    rcases res2 with ⟨vs, th2⟩
    iintro ⟨%hth2, Hf2, Hp2, HΦ⟩
    isplitr; · ipureintro; exact hth2
    iframe Hf2 Hp2 HΦ
  · iexact H2

/-! ### MiniRust Dest-Deinit-First `Call`, `FnPtr`, & Diverging `!` Calls -/

private theorem place_eq_widen_none_of_aligned (p : MrPlace)
    (hal : p.aligned = true) (hmeta : p.ptr.metadata = none) :
    p = { ptr := ThinPointer.widen p.ptr.thin_pointer none, aligned := true } := by
  rcases p with ⟨⟨tp, md⟩, al⟩
  dsimp only at hal hmeta
  subst hal hmeta
  rfl

omit [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF] [LLBCBaseGS GF] in
/-- Cast `live_place_pts_uninit` across `checkAbiCompatibility ty1 ty2 = .ret true`. -/
theorem live_place_pts_uninit_cast_abi (env : GlobalEnv (BasicMem T))
    (p : MrPlace) (dq : DFrac) (ty1 ty2 : Ty)
    (hcompat : checkAbiCompatibility ty1 ty2 = .ret true) :
    live_place_pts_uninit T env p dq ty1 ⊢@{IProp GF}
      live_place_pts_uninit T env p dq ty2 := by
  have ⟨hlay1, hlay2⟩ := checkAbiCompatibility_layout T ty1 ty2 hcompat
  unfold live_place_pts_uninit live_place_pts_raw
  iintro ⟨%bs, %id, %kind, %ba, %asz, %aal, %off, %sz, %al,
    ⟨%h1, %h2, %h3, %h4, %h5, %h6, %h7⟩, Hinfo, Hsl⟩
  iexists bs, id, kind, ba, asz, aal, off, sz, al
  isplitr [Hinfo Hsl]
  · ipureintro; exact ⟨h1, h2, h3, hlay1.symm.trans h4, hlay2.symm.trans h5, h6, h7⟩
  · iframe Hinfo Hsl

/-- Direct `Terminator.Call` rule in `LCfgWP` when the destination place is uninitialized
    (`live_place_pts_uninit`) immediately after `ret_expr` evaluation.
    Frames `live_place_pts_uninit` and the caller's `LLBCFrame κ γt γf` across the call
    while threading `NaPool γt F` into and out of the callee's `lfn_spec`. -/
theorem lcfg_call_uninit (hwide : Target.WidePtrWf T)
    (κ : InstCtx T GF pc sem) (γt : LLBCThreadId) (γf : GName) (TermPost : TerminationInfo → IProp GF)
    (tid : ThreadId) {F : CoPset} (exits : BbName → Thread (BasicMem T) → IProp GF)
    (callers : SpecList (StackFrame (BasicMem T))) (caller_fr : StackFrame (BasicMem T))
    (up : SpecList (ThinPointer (BasicProvenance Unit))) (blk : BasicBlock)
    (callee_expr : ValueExpr) (caller_conv : CallingConvention) (arguments : SpecList ArgumentExpr) (ret_expr : PlaceExpr)
    (nb : BbName) (ub : Option BbName) (callee_fn : Function) (spec : LFnSpec GF) (P : IProp GF)
    (hbb : caller_fr.func.blocks.get caller_fr.next_block = some blk)
    (hlen_stmts : (caller_fr.next_stmt == blk.statements.len) = true)
    (hterm : blk.terminator = .Call callee_expr caller_conv arguments ret_expr (some nb) ub)
    (hstep : P ⊢@{IProp GF}
      let self : Thread (BasicMem T) := { stack := callers ++ [caller_fr], state := .Enabled, unwind_payloads := up }
      LPlaceWP κ γt γf (threadWP pc.env TermPost) NoErrPost tid ⊤ F F self ret_expr
        (fun ret_place ret_ty => iprop(
          ⌜ret_place.aligned = true ∧ ret_place.ptr.metadata = none⌝ ∗
          live_place_pts_uninit T pc.env ret_place (.own 1) ret_ty ∗
          LValWP κ γt γf (threadWP pc.env TermPost) NoErrPost tid ⊤ F F self callee_expr
            (fun callee_val _ => iprop(
              ⌜(pc.env.fnFromPtr callee_val).run = .ret (.ok callee_fn)⌝ ∗
              LArgListWP κ γt γf (threadWP pc.env TermPost) tid F F self arguments
                (fun evalArgs => iprop(∃ callee_ret_ty,
                  ⌜Function.Wf T callee_fn pc.env.prog ∧
                    Function.localsValidSize T callee_fn = true ∧
                    caller_conv = callee_fn.calling_convention ∧
                    callee_fn.locals.get callee_fn.ret = some callee_ret_ty ∧
                    checkAbiCompatibility ret_ty callee_ret_ty = .ret true ∧
                    callee_fn.args.length = evalArgs.length ∧
                    (∀ loc cval cty, (loc, cval, cty) ∈ callee_fn.args.zip evalArgs →
                      ∃ aty, callee_fn.locals.get loc = some aty ∧
                        checkAbiCompatibility cty aty = .ret true ∧
                        cty.Wf T pc.env.prog)⌝ ∗
                  listSep (fun (v, ty) => val_valid T pc.env v ty) evalArgs ∗
                  lfn_spec pc TermPost callee_fn spec ∗
                  spec.Pre γt evalArgs ∗
                  (∀ ret_val caller_th',
                    ⌜self.jumpToBlock nb = .ret caller_th'⌝ -∗
                    spec.Post γt ret_val -∗
                    live_place_pts T pc.env ret_place (.own 1) ret_val callee_ret_ty -∗
                    LCfgWP κ γt γf TermPost tid F exits caller_th')))))))) :
    ▷ P ⊢@{IProp GF}
      LCfgWP κ γt γf TermPost tid F exits
        { stack := callers ++ [caller_fr], state := .Enabled, unwind_payloads := up } := by
  let self : Thread (BasicMem T) := { stack := callers ++ [caller_fr], state := .Enabled, unwind_payloads := up }
  unfold LCfgWP cfg_region_wp region_wp_of
  iintro HP Hframe Hpool HK
  iapply (threadWP_call_spec_live hwide pc.env TermPost tid callers caller_fr up
    blk callee_expr caller_conv arguments ret_expr nb ub callee_fn
    (fun args => iprop(spec.Pre γt args ∗ NaPool γt F))
    (fun ret_val => iprop(spec.Post γt ret_val ∗ NaPool γt F))
    iprop(P ∗ LLBCFrame κ γt γf ∗ NaPool γt F ∗
      (∀ bb th', ⌜th'.curBlock? = some bb⌝ -∗
        (LLBCFrame κ γt γf ∗ NaPool γt F ∗ exits bb th') -∗
        threadWP pc.env TermPost tid th'))
    hbb hlen_stmts hterm)
  · iintro ⟨HP', Hf, Hp, HK'⟩
    ihave Hpl := hstep $$ HP'
    ihave H1 := LPlaceWP_elim κ γt γf (threadWP pc.env TermPost) NoErrPost tid $$ Hpl Hf Hp
    iapply wpi_wand $$ H1
    iintro %res1
    rcases res1 with ⟨⟨ret_place, ret_ty⟩, th1⟩
    iintro ⟨%hth1, Hf1, Hp1, ⟨%hal, %hmeta⟩, Huninit, Hvl⟩
    subst th1
    isplitl [Huninit]; · iexact Huninit
    iintro Huninit'
    ihave H2 := LValWP_elim κ γt γf (threadWP pc.env TermPost) NoErrPost tid $$ Hvl Hf1 Hp1
    iapply wpi_wand $$ H2
    iintro %res2
    rcases res2 with ⟨⟨callee_val, _⟩, th2⟩
    iintro ⟨%hth2, Hf2, Hp2, %hfn, Hargs⟩
    subst th2
    isplitr; · ipureintro; exact hfn
    ihave H3 := LArgListWP_elim κ γt γf (threadWP pc.env TermPost) tid $$ Hargs Hf2 Hp2
    iapply (evalArgsWP_mono (threadWP pc.env TermPost) tid pc.env arguments self
      (fun (evalArgs, th3) => iprop(⌜th3 = self⌝ ∗ LLBCFrame κ γt γf ∗ NaPool γt F ∗
        ∃ callee_ret_ty,
          ⌜Function.Wf T callee_fn pc.env.prog ∧
            Function.localsValidSize T callee_fn = true ∧
            caller_conv = callee_fn.calling_convention ∧
            callee_fn.locals.get callee_fn.ret = some callee_ret_ty ∧
            checkAbiCompatibility ret_ty callee_ret_ty = .ret true ∧
            callee_fn.args.length = evalArgs.length ∧
            (∀ loc cval cty, (loc, cval, cty) ∈ callee_fn.args.zip evalArgs →
              ∃ aty, callee_fn.locals.get loc = some aty ∧
                checkAbiCompatibility cty aty = .ret true ∧
                cty.Wf T pc.env.prog)⌝ ∗
          listSep (fun (v, ty) => val_valid T pc.env v ty) evalArgs ∗
          lfn_spec pc TermPost callee_fn spec ∗
          spec.Pre γt evalArgs ∗
          (∀ ret_val caller_th',
            ⌜self.jumpToBlock nb = .ret caller_th'⌝ -∗
            spec.Post γt ret_val -∗
            live_place_pts T pc.env ret_place (.own 1) ret_val callee_ret_ty -∗
            LCfgWP κ γt γf TermPost tid F exits caller_th'))) _)
    isplitr [H3]
    · iintro %res3
      rcases res3 with ⟨evalArgs, th3⟩
      iintro ⟨%hth3, Hf3, Hp3, %callee_ret_ty, %hpure, Hvals, #Hspec, Hpre, Hret_cont⟩
      subst th3
      have hrp : ret_place = { ptr := ThinPointer.widen ret_place.ptr.thin_pointer none, aligned := true } :=
        place_eq_widen_none_of_aligned ret_place hal hmeta
      iexists callee_ret_ty, ret_place.ptr.thin_pointer, callers, caller_fr, up
      isplitr
      · ipureintro
        exact ⟨hpure.1, hpure.2.1, hpure.2.2.1, hpure.2.2.2.1, hpure.2.2.2.2.1,
          hpure.2.2.2.2.2.1, hpure.2.2.2.2.2.2, rfl, hrp⟩
      isplitl [Hvals]; · iexact Hvals
      isplitr [Hpre Huninit' Hf3 Hp3 Hret_cont HK']
      · iapply (lfn_spec_to_live_fn_spec pc TermPost callee_fn spec γt F); iexact Hspec
      isplitl [Hpre Hp3]; · iframe Hpre Hp3
      isplitl [Huninit']
      · have hcast : live_place_pts_uninit T pc.env ret_place (.own 1) ret_ty ⊢@{IProp GF}
            live_place_pts_uninit T pc.env
              { ptr := ThinPointer.widen ret_place.ptr.thin_pointer none, aligned := true }
              (.own 1) callee_ret_ty := by
          rw [← hrp]
          exact live_place_pts_uninit_cast_abi pc.env ret_place (.own 1)
            ret_ty callee_ret_ty hpure.2.2.2.2.1
        iapply hcast; iexact Huninit'
      · iintro %ret_val %caller_th' %hjmp ⟨Hpost, Hp_back⟩ Hpts_back
        have hpts_rw :
            live_place_pts T pc.env
              { ptr := ThinPointer.widen ret_place.ptr.thin_pointer none, aligned := true }
              (.own 1) ret_val callee_ret_ty ⊢@{IProp GF}
            live_place_pts T pc.env ret_place (.own 1) ret_val callee_ret_ty := by
          rw [← hrp]
        ihave Hpts_back' := hpts_rw $$ Hpts_back
        ihave Hcfg := Hret_cont $$ [] Hpost Hpts_back'
        · ipureintro; exact hjmp
        unfold LCfgWP cfg_region_wp region_wp_of
        iapply Hcfg $$ Hf3 Hp_back
        iintro %bb %th' %hcur ⟨Hf', Hp', Hex⟩
        iapply HK' $$ [] [Hf' Hp' Hex]
        · ipureintro; exact hcur
        · iframe Hf' Hp' Hex
    · iexact H3
  · inext
    iframe HP Hframe Hpool HK

/-- Dest-deinit-first `Terminator.Call` rule in `LCfgWP`: when the destination place is currently
    initialized (`live_place_pts T pc.env ret_place (.own 1) v_old ret_ty`), deinitializes it
    to `live_place_pts_uninit` BEFORE evaluating `callee_expr` and `arguments`, then transfers
    the callee's return value into `ret_place` on normal return. -/
theorem lcfg_call_live (hwide : Target.WidePtrWf T)
    (κ : InstCtx T GF pc sem) (γt : LLBCThreadId) (γf : GName) (TermPost : TerminationInfo → IProp GF)
    (tid : ThreadId) {F : CoPset} (exits : BbName → Thread (BasicMem T) → IProp GF)
    (callers : SpecList (StackFrame (BasicMem T))) (caller_fr : StackFrame (BasicMem T))
    (up : SpecList (ThinPointer (BasicProvenance Unit))) (blk : BasicBlock)
    (callee_expr : ValueExpr) (caller_conv : CallingConvention) (arguments : SpecList ArgumentExpr) (ret_expr : PlaceExpr)
    (nb : BbName) (ub : Option BbName) (callee_fn : Function) (spec : LFnSpec GF) (P : IProp GF)
    (hbb : caller_fr.func.blocks.get caller_fr.next_block = some blk)
    (hlen_stmts : (caller_fr.next_stmt == blk.statements.len) = true)
    (hterm : blk.terminator = .Call callee_expr caller_conv arguments ret_expr (some nb) ub)
    (hstep : P ⊢@{IProp GF}
      let self : Thread (BasicMem T) := { stack := callers ++ [caller_fr], state := .Enabled, unwind_payloads := up }
      LPlaceWP κ γt γf (threadWP pc.env TermPost) NoErrPost tid ⊤ F F self ret_expr
        (fun ret_place ret_ty => iprop(∃ v_old : MrValue,
          ⌜ret_place.aligned = true ∧ ret_place.ptr.metadata = none⌝ ∗
          live_place_pts T pc.env ret_place (.own 1) v_old ret_ty ∗
          LValWP κ γt γf (threadWP pc.env TermPost) NoErrPost tid ⊤ F F self callee_expr
            (fun callee_val _ => iprop(
              ⌜(pc.env.fnFromPtr callee_val).run = .ret (.ok callee_fn)⌝ ∗
              LArgListWP κ γt γf (threadWP pc.env TermPost) tid F F self arguments
                (fun evalArgs => iprop(∃ callee_ret_ty,
                  ⌜Function.Wf T callee_fn pc.env.prog ∧
                    Function.localsValidSize T callee_fn = true ∧
                    caller_conv = callee_fn.calling_convention ∧
                    callee_fn.locals.get callee_fn.ret = some callee_ret_ty ∧
                    checkAbiCompatibility ret_ty callee_ret_ty = .ret true ∧
                    callee_fn.args.length = evalArgs.length ∧
                    (∀ loc cval cty, (loc, cval, cty) ∈ callee_fn.args.zip evalArgs →
                      ∃ aty, callee_fn.locals.get loc = some aty ∧
                        checkAbiCompatibility cty aty = .ret true ∧
                        cty.Wf T pc.env.prog)⌝ ∗
                  listSep (fun (v, ty) => val_valid T pc.env v ty) evalArgs ∗
                  lfn_spec pc TermPost callee_fn spec ∗
                  spec.Pre γt evalArgs ∗
                  (∀ ret_val caller_th',
                    ⌜self.jumpToBlock nb = .ret caller_th'⌝ -∗
                    spec.Post γt ret_val -∗
                    live_place_pts T pc.env ret_place (.own 1) ret_val callee_ret_ty -∗
                    LCfgWP κ γt γf TermPost tid F exits caller_th')))))))) :
    ▷ P ⊢@{IProp GF}
      LCfgWP κ γt γf TermPost tid F exits
        { stack := callers ++ [caller_fr], state := .Enabled, unwind_payloads := up } := by
  refine lcfg_call_uninit hwide κ γt γf TermPost tid exits callers caller_fr up
    blk callee_expr caller_conv arguments ret_expr nb ub callee_fn spec P hbb hlen_stmts hterm ?_
  iintro HP
  ihave H1 := hstep $$ HP
  iapply (LPlaceWP_wand κ γt γf (threadWP pc.env TermPost) NoErrPost tid) $$ [] H1
  iintro %ret_place %ret_ty ⟨%v_old, %halm, Hlive, Hcont⟩
  isplitr; · ipureintro; exact halm
  isplitl [Hlive]
  · iapply live_place_pts_to_uninit pc.env ret_place (.own 1) v_old ret_ty $$ Hlive
  · iexact Hcont

/-- Convenience `lcfg_call_uninit` resolving `callee_fn` and `spec` from `LAllFnSpecs` via `fnName`. -/
theorem lcfg_call_uninit_spec (hwide : Target.WidePtrWf T)
    (κ : InstCtx T GF pc sem) (γt : LLBCThreadId) (γf : GName) (TermPost : TerminationInfo → IProp GF)
    (tid : ThreadId) {F : CoPset} (exits : BbName → Thread (BasicMem T) → IProp GF)
    (callers : SpecList (StackFrame (BasicMem T))) (caller_fr : StackFrame (BasicMem T))
    (up : SpecList (ThinPointer (BasicProvenance Unit))) (blk : BasicBlock)
    (callee_expr : ValueExpr) (caller_conv : CallingConvention) (arguments : SpecList ArgumentExpr) (ret_expr : PlaceExpr)
    (nb : BbName) (ub : Option BbName) (specs : FnName → Option (LFnSpec GF))
    (fnName : FnName) (callee_fn : Function) (spec : LFnSpec GF) (P : IProp GF)
    (hbb : caller_fr.func.blocks.get caller_fr.next_block = some blk)
    (hlen_stmts : (caller_fr.next_stmt == blk.statements.len) = true)
    (hterm : blk.terminator = .Call callee_expr caller_conv arguments ret_expr (some nb) ub)
    (hfn_prog : pc.env.prog.functions.get fnName = some callee_fn) (hfn_spec : specs fnName = some spec)
    (hstep : P ⊢@{IProp GF}
      let self : Thread (BasicMem T) := { stack := callers ++ [caller_fr], state := .Enabled, unwind_payloads := up }
      iprop(LAllFnSpecs pc TermPost specs ∗
        LPlaceWP κ γt γf (threadWP pc.env TermPost) NoErrPost tid ⊤ F F self ret_expr
          (fun ret_place ret_ty => iprop(
            ⌜ret_place.aligned = true ∧ ret_place.ptr.metadata = none⌝ ∗
            live_place_pts_uninit T pc.env ret_place (.own 1) ret_ty ∗
            LValWP κ γt γf (threadWP pc.env TermPost) NoErrPost tid ⊤ F F self callee_expr
              (fun callee_val _ => iprop(
                ⌜(pc.env.fnFromPtr callee_val).run = .ret (.ok callee_fn)⌝ ∗
                LArgListWP κ γt γf (threadWP pc.env TermPost) tid F F self arguments
                  (fun evalArgs => iprop(∃ callee_ret_ty,
                    ⌜Function.Wf T callee_fn pc.env.prog ∧
                      Function.localsValidSize T callee_fn = true ∧
                      caller_conv = callee_fn.calling_convention ∧
                      callee_fn.locals.get callee_fn.ret = some callee_ret_ty ∧
                      checkAbiCompatibility ret_ty callee_ret_ty = .ret true ∧
                      callee_fn.args.length = evalArgs.length ∧
                      (∀ loc cval cty, (loc, cval, cty) ∈ callee_fn.args.zip evalArgs →
                        ∃ aty, callee_fn.locals.get loc = some aty ∧
                          checkAbiCompatibility cty aty = .ret true ∧
                          cty.Wf T pc.env.prog)⌝ ∗
                    listSep (fun (v, ty) => val_valid T pc.env v ty) evalArgs ∗
                    spec.Pre γt evalArgs ∗
                    (∀ ret_val caller_th',
                      ⌜self.jumpToBlock nb = .ret caller_th'⌝ -∗
                      spec.Post γt ret_val -∗
                      live_place_pts T pc.env ret_place (.own 1) ret_val callee_ret_ty -∗
                      LCfgWP κ γt γf TermPost tid F exits caller_th'))))))))) :
    ▷ P ⊢@{IProp GF}
      LCfgWP κ γt γf TermPost tid F exits
        { stack := callers ++ [caller_fr], state := .Enabled, unwind_payloads := up } := by
  refine lcfg_call_uninit hwide κ γt γf TermPost tid exits callers caller_fr up
    blk callee_expr caller_conv arguments ret_expr nb ub callee_fn spec P hbb hlen_stmts hterm ?_
  iintro HP
  icases hstep $$ HP with ⟨#Hall, Hpl⟩
  iapply (LPlaceWP_wand κ γt γf (threadWP pc.env TermPost) NoErrPost tid) $$ [] Hpl
  iintro %ret_place %ret_ty ⟨%halm, Hun, Hvl⟩
  isplitr; · ipureintro; exact halm
  isplitl [Hun]; · iexact Hun
  iapply (LValWP_wand κ γt γf (threadWP pc.env TermPost) NoErrPost tid) $$ [] Hvl
  iintro %callee_val %cty ⟨%hfn, Hargs⟩
  isplitr; · ipureintro; exact hfn
  iapply (LArgListWP_wand κ γt γf (threadWP pc.env TermPost) tid) $$ [] Hargs
  iintro %evalArgs ⟨%crty, %hpure, Hvals, Hpre, Hret⟩
  iexists crty
  isplitr; · ipureintro; exact hpure
  isplitl [Hvals]; · iexact Hvals
  isplitr [Hpre Hret]
  · iapply (LAllFnSpecs_lookup pc TermPost specs hfn_prog hfn_spec); iexact Hall
  · isplitl [Hpre]; · iexact Hpre
    iexact Hret

/-- Convenience `lcfg_call_live` resolving `callee_fn` and `spec` from `LAllFnSpecs` via `fnName`. -/
theorem lcfg_call_live_spec (hwide : Target.WidePtrWf T)
    (κ : InstCtx T GF pc sem) (γt : LLBCThreadId) (γf : GName) (TermPost : TerminationInfo → IProp GF)
    (tid : ThreadId) {F : CoPset} (exits : BbName → Thread (BasicMem T) → IProp GF)
    (callers : SpecList (StackFrame (BasicMem T))) (caller_fr : StackFrame (BasicMem T))
    (up : SpecList (ThinPointer (BasicProvenance Unit))) (blk : BasicBlock)
    (callee_expr : ValueExpr) (caller_conv : CallingConvention) (arguments : SpecList ArgumentExpr) (ret_expr : PlaceExpr)
    (nb : BbName) (ub : Option BbName) (specs : FnName → Option (LFnSpec GF))
    (fnName : FnName) (callee_fn : Function) (spec : LFnSpec GF) (P : IProp GF)
    (hbb : caller_fr.func.blocks.get caller_fr.next_block = some blk)
    (hlen_stmts : (caller_fr.next_stmt == blk.statements.len) = true)
    (hterm : blk.terminator = .Call callee_expr caller_conv arguments ret_expr (some nb) ub)
    (hfn_prog : pc.env.prog.functions.get fnName = some callee_fn) (hfn_spec : specs fnName = some spec)
    (hstep : P ⊢@{IProp GF}
      let self : Thread (BasicMem T) := { stack := callers ++ [caller_fr], state := .Enabled, unwind_payloads := up }
      iprop(LAllFnSpecs pc TermPost specs ∗
        LPlaceWP κ γt γf (threadWP pc.env TermPost) NoErrPost tid ⊤ F F self ret_expr
          (fun ret_place ret_ty => iprop(∃ v_old : MrValue,
            ⌜ret_place.aligned = true ∧ ret_place.ptr.metadata = none⌝ ∗
            live_place_pts T pc.env ret_place (.own 1) v_old ret_ty ∗
            LValWP κ γt γf (threadWP pc.env TermPost) NoErrPost tid ⊤ F F self callee_expr
              (fun callee_val _ => iprop(
                ⌜(pc.env.fnFromPtr callee_val).run = .ret (.ok callee_fn)⌝ ∗
                LArgListWP κ γt γf (threadWP pc.env TermPost) tid F F self arguments
                  (fun evalArgs => iprop(∃ callee_ret_ty,
                    ⌜Function.Wf T callee_fn pc.env.prog ∧
                      Function.localsValidSize T callee_fn = true ∧
                      caller_conv = callee_fn.calling_convention ∧
                      callee_fn.locals.get callee_fn.ret = some callee_ret_ty ∧
                      checkAbiCompatibility ret_ty callee_ret_ty = .ret true ∧
                      callee_fn.args.length = evalArgs.length ∧
                      (∀ loc cval cty, (loc, cval, cty) ∈ callee_fn.args.zip evalArgs →
                        ∃ aty, callee_fn.locals.get loc = some aty ∧
                          checkAbiCompatibility cty aty = .ret true ∧
                          cty.Wf T pc.env.prog)⌝ ∗
                    listSep (fun (v, ty) => val_valid T pc.env v ty) evalArgs ∗
                    spec.Pre γt evalArgs ∗
                    (∀ ret_val caller_th',
                      ⌜self.jumpToBlock nb = .ret caller_th'⌝ -∗
                      spec.Post γt ret_val -∗
                      live_place_pts T pc.env ret_place (.own 1) ret_val callee_ret_ty -∗
                      LCfgWP κ γt γf TermPost tid F exits caller_th'))))))))) :
    ▷ P ⊢@{IProp GF}
      LCfgWP κ γt γf TermPost tid F exits
        { stack := callers ++ [caller_fr], state := .Enabled, unwind_payloads := up } := by
  refine lcfg_call_live hwide κ γt γf TermPost tid exits callers caller_fr up
    blk callee_expr caller_conv arguments ret_expr nb ub callee_fn spec P hbb hlen_stmts hterm ?_
  iintro HP
  icases hstep $$ HP with ⟨#Hall, Hpl⟩
  iapply (LPlaceWP_wand κ γt γf (threadWP pc.env TermPost) NoErrPost tid) $$ [] Hpl
  iintro %ret_place %ret_ty ⟨%v_old, %halm, Hlive, Hvl⟩
  iexists v_old
  isplitr; · ipureintro; exact halm
  isplitl [Hlive]; · iexact Hlive
  iapply (LValWP_wand κ γt γf (threadWP pc.env TermPost) NoErrPost tid) $$ [] Hvl
  iintro %callee_val %cty ⟨%hfn, Hargs⟩
  isplitr; · ipureintro; exact hfn
  iapply (LArgListWP_wand κ γt γf (threadWP pc.env TermPost) tid) $$ [] Hargs
  iintro %evalArgs ⟨%crty, %hpure, Hvals, Hpre, Hret⟩
  iexists crty
  isplitr; · ipureintro; exact hpure
  isplitl [Hvals]; · iexact Hvals
  isplitr [Hpre Hret]
  · iapply (LAllFnSpecs_lookup pc TermPost specs hfn_prog hfn_spec); iexact Hall
  · isplitl [Hpre]; · iexact Hpre
    iexact Hret

/-! ### Indirect `FnPtr` Calls -/

private theorem fnPtr_beq_iff_eq_basicMem (a b : ThinPointer (Memory.Provenance (BasicMem T))) :
    @BEq.beq (ThinPointer (Memory.Provenance (BasicMem T)))
      (@instBEqThinPointer (Memory.Provenance (BasicMem T)) instBEqOfDecidableEq) a b = true ↔
      a = b := by
  rcases a with ⟨a1, p1⟩
  rcases b with ⟨a2, p2⟩
  constructor
  · intro h
    have h' : (a1 == a2 &&
        @BEq.beq (Option (Memory.Provenance (BasicMem T)))
          (@instBEqOption _ instBEqOfDecidableEq) p1 p2) = true := h
    simp only [Bool.and_eq_true, beq_iff_eq] at h'
    rcases h' with ⟨rfl, rfl⟩
    rfl
  · intro h; cases h
    change (a1 == a1 &&
        @BEq.beq (Option (Memory.Provenance (BasicMem T)))
          (@instBEqOption _ instBEqOfDecidableEq) p1 p1) = true
    simp

omit [InvGS_gen hlc GF] [BasicMemGS T GF] [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF]
  [LLBCBaseGS GF] in
/-- Resolve `env.fnFromPtr (.Ptr (ptr.widen none)) = .ret (.ok func)` from `env.prog.functions`,
    `env.fn_ptrs`, and uniqueness of `ptr` in `env.fn_ptrs.entries`. -/
theorem fnFromPtr_of_fn_ptrs_dom_basicMem (env : GlobalEnv (BasicMem T))
    (fnName : FnName) (func : Function) (ptr : MrThinPtr) (hfn : env.prog.functions.get fnName = some func)
    (hptr : env.fn_ptrs.get fnName = some ptr)
    (hinj : ∀ name ptr', (name, ptr') ∈ env.fn_ptrs.entries → ptr' = ptr → name = fnName) :
    (env.fnFromPtr (.Ptr (ptr.widen none))).run = .ret (.ok func) := by
  have h := fnFromPtr_of_fn_ptrs_dom env fnName func ptr hfn hptr
    (fun p' => fnPtr_beq_iff_eq_basicMem (T := T) p' ptr) hinj
  rw [h]; rfl

/-- Indirect `FnPtr` call rule (uninitialized destination) in `LCfgWP`, resolving the target
    `fnName`, `callee_fn`, and `spec` from `LAllFnSpecs` via the evaluated `.Ptr (fnPtr.widen none)`. -/
theorem lcfg_call_fnPtr_uninit (hwide : Target.WidePtrWf T)
    (κ : InstCtx T GF pc sem) (γt : LLBCThreadId) (γf : GName) (TermPost : TerminationInfo → IProp GF)
    (tid : ThreadId) {F : CoPset} (exits : BbName → Thread (BasicMem T) → IProp GF)
    (callers : SpecList (StackFrame (BasicMem T))) (caller_fr : StackFrame (BasicMem T))
    (up : SpecList (ThinPointer (BasicProvenance Unit))) (blk : BasicBlock)
    (callee_expr : ValueExpr) (caller_conv : CallingConvention) (arguments : SpecList ArgumentExpr) (ret_expr : PlaceExpr)
    (nb : BbName) (ub : Option BbName) (specs : FnName → Option (LFnSpec GF))
    (fnName : FnName) (callee_fn : Function) (spec : LFnSpec GF) (fnPtr : MrThinPtr) (P : IProp GF)
    (hbb : caller_fr.func.blocks.get caller_fr.next_block = some blk)
    (hlen_stmts : (caller_fr.next_stmt == blk.statements.len) = true)
    (hterm : blk.terminator = .Call callee_expr caller_conv arguments ret_expr (some nb) ub)
    (hfn_prog : pc.env.prog.functions.get fnName = some callee_fn) (hfn_spec : specs fnName = some spec)
    (hfn_ptr : pc.env.fn_ptrs.get fnName = some fnPtr)
    (hinj : ∀ name ptr', (name, ptr') ∈ pc.env.fn_ptrs.entries → ptr' = fnPtr → name = fnName)
    (hstep : P ⊢@{IProp GF}
      let self : Thread (BasicMem T) := { stack := callers ++ [caller_fr], state := .Enabled, unwind_payloads := up }
      iprop(LAllFnSpecs pc TermPost specs ∗
        LPlaceWP κ γt γf (threadWP pc.env TermPost) NoErrPost tid ⊤ F F self ret_expr
          (fun ret_place ret_ty => iprop(
            ⌜ret_place.aligned = true ∧ ret_place.ptr.metadata = none⌝ ∗
            live_place_pts_uninit T pc.env ret_place (.own 1) ret_ty ∗
            LValWP κ γt γf (threadWP pc.env TermPost) NoErrPost tid ⊤ F F self callee_expr
              (fun callee_val _ => iprop(
                ⌜callee_val = .Ptr (fnPtr.widen none)⌝ ∗
                LArgListWP κ γt γf (threadWP pc.env TermPost) tid F F self arguments
                  (fun evalArgs => iprop(∃ callee_ret_ty,
                    ⌜Function.Wf T callee_fn pc.env.prog ∧
                      Function.localsValidSize T callee_fn = true ∧
                      caller_conv = callee_fn.calling_convention ∧
                      callee_fn.locals.get callee_fn.ret = some callee_ret_ty ∧
                      checkAbiCompatibility ret_ty callee_ret_ty = .ret true ∧
                      callee_fn.args.length = evalArgs.length ∧
                      (∀ loc cval cty, (loc, cval, cty) ∈ callee_fn.args.zip evalArgs →
                        ∃ aty, callee_fn.locals.get loc = some aty ∧
                          checkAbiCompatibility cty aty = .ret true ∧
                          cty.Wf T pc.env.prog)⌝ ∗
                    listSep (fun (v, ty) => val_valid T pc.env v ty) evalArgs ∗
                    spec.Pre γt evalArgs ∗
                    (∀ ret_val caller_th',
                      ⌜self.jumpToBlock nb = .ret caller_th'⌝ -∗
                      spec.Post γt ret_val -∗
                      live_place_pts T pc.env ret_place (.own 1) ret_val callee_ret_ty -∗
                      LCfgWP κ γt γf TermPost tid F exits caller_th'))))))))) :
    ▷ P ⊢@{IProp GF}
      LCfgWP κ γt γf TermPost tid F exits
        { stack := callers ++ [caller_fr], state := .Enabled, unwind_payloads := up } := by
  have hfrom := fnFromPtr_of_fn_ptrs_dom_basicMem pc.env fnName callee_fn fnPtr hfn_prog hfn_ptr hinj
  refine lcfg_call_uninit_spec hwide κ γt γf TermPost tid exits callers caller_fr up
    blk callee_expr caller_conv arguments ret_expr nb ub specs fnName callee_fn spec P
    hbb hlen_stmts hterm hfn_prog hfn_spec ?_
  iintro HP
  icases hstep $$ HP with ⟨#Hall, Hpl⟩
  isplitr; · iexact Hall
  iapply (LPlaceWP_wand κ γt γf (threadWP pc.env TermPost) NoErrPost tid) $$ [] Hpl
  iintro %ret_place %ret_ty ⟨%halm, Hun, Hvl⟩
  isplitr; · ipureintro; exact halm
  isplitl [Hun]; · iexact Hun
  iapply (LValWP_wand κ γt γf (threadWP pc.env TermPost) NoErrPost tid) $$ [] Hvl
  iintro %callee_val %cty ⟨%hval, Hargs⟩
  subst hval
  isplitr; · ipureintro; exact hfrom
  iexact Hargs

/-- Indirect `FnPtr` call rule (dest-deinit-first on live destination) in `LCfgWP`. -/
theorem lcfg_call_fnPtr_live (hwide : Target.WidePtrWf T)
    (κ : InstCtx T GF pc sem) (γt : LLBCThreadId) (γf : GName) (TermPost : TerminationInfo → IProp GF)
    (tid : ThreadId) {F : CoPset} (exits : BbName → Thread (BasicMem T) → IProp GF)
    (callers : SpecList (StackFrame (BasicMem T))) (caller_fr : StackFrame (BasicMem T))
    (up : SpecList (ThinPointer (BasicProvenance Unit))) (blk : BasicBlock)
    (callee_expr : ValueExpr) (caller_conv : CallingConvention) (arguments : SpecList ArgumentExpr) (ret_expr : PlaceExpr)
    (nb : BbName) (ub : Option BbName) (specs : FnName → Option (LFnSpec GF))
    (fnName : FnName) (callee_fn : Function) (spec : LFnSpec GF) (fnPtr : MrThinPtr) (P : IProp GF)
    (hbb : caller_fr.func.blocks.get caller_fr.next_block = some blk)
    (hlen_stmts : (caller_fr.next_stmt == blk.statements.len) = true)
    (hterm : blk.terminator = .Call callee_expr caller_conv arguments ret_expr (some nb) ub)
    (hfn_prog : pc.env.prog.functions.get fnName = some callee_fn) (hfn_spec : specs fnName = some spec)
    (hfn_ptr : pc.env.fn_ptrs.get fnName = some fnPtr)
    (hinj : ∀ name ptr', (name, ptr') ∈ pc.env.fn_ptrs.entries → ptr' = fnPtr → name = fnName)
    (hstep : P ⊢@{IProp GF}
      let self : Thread (BasicMem T) := { stack := callers ++ [caller_fr], state := .Enabled, unwind_payloads := up }
      iprop(LAllFnSpecs pc TermPost specs ∗
        LPlaceWP κ γt γf (threadWP pc.env TermPost) NoErrPost tid ⊤ F F self ret_expr
          (fun ret_place ret_ty => iprop(∃ v_old : MrValue,
            ⌜ret_place.aligned = true ∧ ret_place.ptr.metadata = none⌝ ∗
            live_place_pts T pc.env ret_place (.own 1) v_old ret_ty ∗
            LValWP κ γt γf (threadWP pc.env TermPost) NoErrPost tid ⊤ F F self callee_expr
              (fun callee_val _ => iprop(
                ⌜callee_val = .Ptr (fnPtr.widen none)⌝ ∗
                LArgListWP κ γt γf (threadWP pc.env TermPost) tid F F self arguments
                  (fun evalArgs => iprop(∃ callee_ret_ty,
                    ⌜Function.Wf T callee_fn pc.env.prog ∧
                      Function.localsValidSize T callee_fn = true ∧
                      caller_conv = callee_fn.calling_convention ∧
                      callee_fn.locals.get callee_fn.ret = some callee_ret_ty ∧
                      checkAbiCompatibility ret_ty callee_ret_ty = .ret true ∧
                      callee_fn.args.length = evalArgs.length ∧
                      (∀ loc cval cty, (loc, cval, cty) ∈ callee_fn.args.zip evalArgs →
                        ∃ aty, callee_fn.locals.get loc = some aty ∧
                          checkAbiCompatibility cty aty = .ret true ∧
                          cty.Wf T pc.env.prog)⌝ ∗
                    listSep (fun (v, ty) => val_valid T pc.env v ty) evalArgs ∗
                    spec.Pre γt evalArgs ∗
                    (∀ ret_val caller_th',
                      ⌜self.jumpToBlock nb = .ret caller_th'⌝ -∗
                      spec.Post γt ret_val -∗
                      live_place_pts T pc.env ret_place (.own 1) ret_val callee_ret_ty -∗
                      LCfgWP κ γt γf TermPost tid F exits caller_th'))))))))) :
    ▷ P ⊢@{IProp GF}
      LCfgWP κ γt γf TermPost tid F exits
        { stack := callers ++ [caller_fr], state := .Enabled, unwind_payloads := up } := by
  have hfrom := fnFromPtr_of_fn_ptrs_dom_basicMem pc.env fnName callee_fn fnPtr hfn_prog hfn_ptr hinj
  refine lcfg_call_live_spec hwide κ γt γf TermPost tid exits callers caller_fr up
    blk callee_expr caller_conv arguments ret_expr nb ub specs fnName callee_fn spec P
    hbb hlen_stmts hterm hfn_prog hfn_spec ?_
  iintro HP
  icases hstep $$ HP with ⟨#Hall, Hpl⟩
  isplitr; · iexact Hall
  iapply (LPlaceWP_wand κ γt γf (threadWP pc.env TermPost) NoErrPost tid) $$ [] Hpl
  iintro %ret_place %ret_ty ⟨%v_old, %halm, Hlive, Hvl⟩
  iexists v_old
  isplitr; · ipureintro; exact halm
  isplitl [Hlive]; · iexact Hlive
  iapply (LValWP_wand κ γt γf (threadWP pc.env TermPost) NoErrPost tid) $$ [] Hvl
  iintro %callee_val %cty ⟨%hval, Hargs⟩
  subst hval
  isplitr; · ipureintro; exact hfrom
  iexact Hargs

/-! ### Diverging `!`-Returning Function Calls -/

/-- Thread-ID-indexed weakest precondition for a diverging (`!`-returning) MiniRust function,
    consuming `Pre γt args ∗ NaPool γt F`. -/
noncomputable def ldiverging_fn_wp (pc : ProgCtx T) (TermPost : TerminationInfo → IProp GF)
    (func : Function) (Pre : LLBCThreadId → SpecList (MrValue × Ty) → IProp GF) : IProp GF :=
  iprop(∀ (γt : LLBCThreadId) (F : CoPset)
    (tid : ThreadId) (callers : SpecList (StackFrame (BasicMem T)))
    (caller_fr : StackFrame (BasicMem T)) (next_block ub : Option BbName)
    (caller_ret_ptr : ThinPointer (BasicProvenance Unit))
    (st : ThreadState) (up : SpecList (ThinPointer (BasicProvenance Unit))),
    live_diverging_fn_wp pc.env TermPost func
      (fun args => iprop(Pre γt args ∗ NaPool γt F))
      tid callers caller_fr next_block ub caller_ret_ptr st up)

/-- Persistent specification for a diverging (`!`-returning) LLBC function. -/
noncomputable def ldiverging_fn_spec (pc : ProgCtx T) (TermPost : TerminationInfo → IProp GF)
    (func : Function) (Pre : LLBCThreadId → SpecList (MrValue × Ty) → IProp GF) : IProp GF :=
  iprop(□ ldiverging_fn_wp pc TermPost func Pre)

instance ldiverging_fn_spec_persistent (pc : ProgCtx T) (TermPost : TerminationInfo → IProp GF)
    (func : Function) (Pre : LLBCThreadId → SpecList (MrValue × Ty) → IProp GF) :
    Persistent (PROP := IProp GF) (ldiverging_fn_spec pc TermPost func Pre) := by
  unfold ldiverging_fn_spec; infer_instance

/-- Convert `ldiverging_fn_spec` at `(γt, F)` into `live_diverging_fn_spec`. -/
theorem ldiverging_fn_spec_to_live (pc : ProgCtx T) (TermPost : TerminationInfo → IProp GF)
    (func : Function) (Pre : LLBCThreadId → SpecList (MrValue × Ty) → IProp GF)
    (γt : LLBCThreadId) (F : CoPset) :
    ldiverging_fn_spec pc TermPost func Pre ⊢@{IProp GF}
      live_diverging_fn_spec pc.env TermPost func
        (fun args => iprop(Pre γt args ∗ NaPool γt F)) := by
  unfold ldiverging_fn_spec ldiverging_fn_wp live_diverging_fn_spec
  iintro #Hdiv
  imodintro
  iintro %tid %callers %caller_fr %nb %ub %crp %st %up
  iapply Hdiv $$ %γt %F %tid %callers %caller_fr %nb %ub %crp %st %up

/-- Löb induction for a single (possibly recursive) diverging LLBC function. -/
theorem ldiverging_fn_spec_loeb (pc : ProgCtx T) (TermPost : TerminationInfo → IProp GF)
    (func : Function) (Pre : LLBCThreadId → SpecList (MrValue × Ty) → IProp GF) :
    □ (▷ ldiverging_fn_spec pc TermPost func Pre -∗
      ldiverging_fn_wp pc TermPost func Pre) ⊢@{IProp GF}
      ldiverging_fn_spec pc TermPost func Pre := by
  iintro #Hbody
  iapply (Iris.BI.loeb_wand_intuitionistically (P := ldiverging_fn_spec pc TermPost func Pre))
  imodintro
  iintro #Hlater
  unfold ldiverging_fn_spec
  imodintro
  iapply Hbody $$ Hlater

/-- Contextual bridge from `LCfgWP` into `ldiverging_fn_wp` under an arbitrary Iris context
    `P : IProp GF`, allocating a fresh empty `LLBCFrame κ γt γf` and exposing all 11 pure
    conjuncts of `live_diverging_fn_wp` (including `LLBC.IrisExt.specMapSorted callee_fr.locals`). -/
theorem ldiverging_fn_wp_of_LCfgWP_ctx {pc : ProgCtx T} {sem : SemCtx T GF pc}
    (κ : InstCtx T GF pc sem) (TermPost : TerminationInfo → IProp GF)
    (func : Function) (Pre : LLBCThreadId → SpecList (MrValue × Ty) → IProp GF)
    (P : IProp GF)
    (hbody : ∀ (γt : LLBCThreadId) (γf : GName) (F : CoPset)
      (tid : ThreadId) (callers : SpecList (StackFrame (BasicMem T)))
      (caller_fr callee_fr : StackFrame (BasicMem T))
      (next_block ub : Option BbName)
      (caller_ret_ptr ret_ptr : ThinPointer (BasicProvenance Unit))
      (arg_ptrs : SpecList (ThinPointer (BasicProvenance Unit)))
      (args : SpecList (MrValue × Ty)) (callee_ret_ty : Ty)
      (st : ThreadState) (up : SpecList (ThinPointer (BasicProvenance Unit))),
      P -∗
      ⌜st = .Enabled ∧
        func.locals.get func.ret = some callee_ret_ty ∧
        callee_fr.func = func ∧
        callee_fr.stack_pop_action = .BackToCaller next_block ub caller_ret_ptr ∧
        callee_fr.next_block = func.start ∧
        callee_fr.next_stmt = 0 ∧
        callee_fr.extra = () ∧
        List.Perm callee_fr.locals.entries ((func.ret, ret_ptr) :: func.args.zip arg_ptrs) ∧
        func.args.length = args.length ∧
        arg_ptrs.length = args.length ∧
        LLBC.IrisExt.specMapSorted callee_fr.locals⌝ -∗
      Pre γt args -∗
      live_frame_ret_pts T pc.env callee_fr ret_ptr callee_ret_ty -∗
      live_frame_args_pts T pc.env callee_fr func.args arg_ptrs args -∗
      LCfgWP κ γt γf TermPost tid F (fun _ _ => iprop(False))
        { stack := callers ++ [caller_fr, callee_fr], state := st, unwind_payloads := up }) :
    P ⊢@{IProp GF} ldiverging_fn_wp pc TermPost func Pre := by
  unfold ldiverging_fn_wp live_diverging_fn_wp
  iintro HP %γt %F %tid %callers %caller_fr %next_block %ub %caller_ret_ptr %st %up
    %callee_fr %ret_ptr %arg_ptrs %args %callee_ret_ty %hp ⟨Hpre, Hpool⟩ Hret Hargs
  iapply threadWP_fupd
  imod (LLBCFrame.alloc_empty κ γt) with ⟨%γf, Hframe⟩
  imodintro
  iapply (LCfgWP_adequacy κ γt γf TermPost tid (fun _ _ => iprop(False)))
  isplitl [HP Hpre Hret Hargs]
  · iapply (hbody γt γf F tid callers caller_fr callee_fr next_block ub caller_ret_ptr
      ret_ptr arg_ptrs args callee_ret_ty st up) $$ HP [] Hpre Hret Hargs
    ipureintro; exact hp
  · iframe Hframe Hpool
    iintro %bb %th' _ _ _ Hfalse
    iexfalso; iexact Hfalse

/-- Verify a `ldiverging_fn_wp` obligation by allocating a fresh empty `LLBCFrame κ γt γf`
    and entering `LCfgWP κ γt γf TermPost tid F (fun _ _ => False)` on the callee frame,
    exposing all 11 pure conjuncts of `live_diverging_fn_wp`. -/
theorem ldiverging_fn_wp_of_LCfgWP {pc : ProgCtx T} {sem : SemCtx T GF pc}
    (κ : InstCtx T GF pc sem) (TermPost : TerminationInfo → IProp GF)
    (func : Function) (Pre : LLBCThreadId → SpecList (MrValue × Ty) → IProp GF)
    (hbody : ∀ (γt : LLBCThreadId) (γf : GName) (F : CoPset)
      (tid : ThreadId) (callers : SpecList (StackFrame (BasicMem T)))
      (caller_fr callee_fr : StackFrame (BasicMem T))
      (next_block ub : Option BbName)
      (caller_ret_ptr ret_ptr : ThinPointer (BasicProvenance Unit))
      (arg_ptrs : SpecList (ThinPointer (BasicProvenance Unit)))
      (args : SpecList (MrValue × Ty)) (callee_ret_ty : Ty)
      (st : ThreadState) (up : SpecList (ThinPointer (BasicProvenance Unit))),
      ⌜st = .Enabled ∧
        func.locals.get func.ret = some callee_ret_ty ∧
        callee_fr.func = func ∧
        callee_fr.stack_pop_action = .BackToCaller next_block ub caller_ret_ptr ∧
        callee_fr.next_block = func.start ∧
        callee_fr.next_stmt = 0 ∧
        callee_fr.extra = () ∧
        List.Perm callee_fr.locals.entries ((func.ret, ret_ptr) :: func.args.zip arg_ptrs) ∧
        func.args.length = args.length ∧
        arg_ptrs.length = args.length ∧
        LLBC.IrisExt.specMapSorted callee_fr.locals⌝ -∗
      Pre γt args -∗
      live_frame_ret_pts T pc.env callee_fr ret_ptr callee_ret_ty -∗
      live_frame_args_pts T pc.env callee_fr func.args arg_ptrs args -∗
      LCfgWP κ γt γf TermPost tid F (fun _ _ => iprop(False))
        { stack := callers ++ [caller_fr, callee_fr], state := st, unwind_payloads := up }) :
    ⊢@{IProp GF} ldiverging_fn_wp pc TermPost func Pre := by
  iapply (ldiverging_fn_wp_of_LCfgWP_ctx κ TermPost func Pre iprop(True))
  · intro γt γf F tid callers caller_fr callee_fr next_block ub caller_ret_ptr ret_ptr arg_ptrs
      args callee_ret_ty st up
    iintro _
    iapply (hbody γt γf F tid callers caller_fr callee_fr next_block ub caller_ret_ptr ret_ptr
      arg_ptrs args callee_ret_ty st up)
  · itrivial

/-- Weaken `ldiverging_fn_spec` to `lfn_spec` with an arbitrary `Post` (including `False`). -/
theorem ldiverging_fn_spec_to_lfn_spec (pc : ProgCtx T) (TermPost : TerminationInfo → IProp GF)
    (func : Function) (Pre : LLBCThreadId → SpecList (MrValue × Ty) → IProp GF)
    (Post : LLBCThreadId → MrValue → IProp GF := fun _ _ => iprop(False)) :
    ldiverging_fn_spec pc TermPost func Pre ⊢@{IProp GF}
      lfn_spec pc TermPost func ⟨Pre, Post⟩ := by
  unfold ldiverging_fn_spec ldiverging_fn_wp live_diverging_fn_wp lfn_spec lfn_wp live_fn_wp
  iintro #Hdiv
  imodintro
  iintro %γt %F %tid %callers %caller_fr %nb %ub %crp %st %up
    %cfr %rp %ap %args %crty %hp ⟨Hpre, Hpool⟩ Hret Hargs _Hdst _Hcont
  iapply Hdiv $$ %γt %F %tid %callers %caller_fr %(some nb) %ub %crp %st %up
    %cfr %rp %ap %args %crty [] [Hpre Hpool] Hret Hargs
  · ipureintro; exact hp
  · isplitl [Hpre]; · iexact Hpre
    iexact Hpool

/-- `LCfgWP` rule for a diverging (`next_block = none`) call terminator via `ldiverging_fn_spec`,
    discharging arbitrary postcondition `exits`. -/
theorem lcfg_call_diverging (hwide : Target.WidePtrWf T)
    (κ : InstCtx T GF pc sem) (γt : LLBCThreadId) (γf : GName) (TermPost : TerminationInfo → IProp GF)
    (tid : ThreadId) {F : CoPset} (exits : BbName → Thread (BasicMem T) → IProp GF)
    (callers : SpecList (StackFrame (BasicMem T))) (caller_fr : StackFrame (BasicMem T))
    (up : SpecList (ThinPointer (BasicProvenance Unit))) (blk : BasicBlock)
    (callee_expr : ValueExpr) (caller_conv : CallingConvention) (arguments : SpecList ArgumentExpr) (ret_expr : PlaceExpr)
    (ub : Option BbName) (callee_fn : Function) (Pre : LLBCThreadId → SpecList (MrValue × Ty) → IProp GF) (P : IProp GF)
    (hbb : caller_fr.func.blocks.get caller_fr.next_block = some blk)
    (hlen_stmts : (caller_fr.next_stmt == blk.statements.len) = true)
    (hterm : blk.terminator = .Call callee_expr caller_conv arguments ret_expr none ub)
    (hstep : P ⊢@{IProp GF}
      let self : Thread (BasicMem T) := { stack := callers ++ [caller_fr], state := .Enabled, unwind_payloads := up }
      LPlaceWP κ γt γf (threadWP pc.env TermPost) NoErrPost tid ⊤ F F self ret_expr
        (fun ret_place ret_ty => iprop(
          live_place_pts_uninit T pc.env ret_place (.own 1) ret_ty ∗
          LValWP κ γt γf (threadWP pc.env TermPost) NoErrPost tid ⊤ F F self callee_expr
            (fun callee_val _ => iprop(
              ⌜(pc.env.fnFromPtr callee_val).run = .ret (.ok callee_fn)⌝ ∗
              LArgListWP κ γt γf (threadWP pc.env TermPost) tid F F self arguments
                (fun evalArgs => iprop(∃ callee_ret_ty,
                  ⌜Function.Wf T callee_fn pc.env.prog ∧
                    Function.localsValidSize T callee_fn = true ∧
                    caller_conv = callee_fn.calling_convention ∧
                    callee_fn.locals.get callee_fn.ret = some callee_ret_ty ∧
                    checkAbiCompatibility ret_ty callee_ret_ty = .ret true ∧
                    callee_fn.args.length = evalArgs.length ∧
                    (∀ loc cval cty, (loc, cval, cty) ∈ callee_fn.args.zip evalArgs →
                      ∃ aty, callee_fn.locals.get loc = some aty ∧
                        checkAbiCompatibility cty aty = .ret true ∧
                        cty.Wf T pc.env.prog)⌝ ∗
                  listSep (fun (v, ty) => val_valid T pc.env v ty) evalArgs ∗
                  ldiverging_fn_spec pc TermPost callee_fn Pre ∗
                  Pre γt evalArgs))))))) :
    ▷ P ⊢@{IProp GF}
      LCfgWP κ γt γf TermPost tid F exits
        { stack := callers ++ [caller_fr], state := .Enabled, unwind_payloads := up } := by
  let self : Thread (BasicMem T) := { stack := callers ++ [caller_fr], state := .Enabled, unwind_payloads := up }
  unfold LCfgWP cfg_region_wp region_wp_of
  iintro HP Hframe Hpool _HK
  iapply (threadWP_call_diverging_live hwide pc.env TermPost tid callers caller_fr up
    blk callee_expr caller_conv arguments ret_expr ub callee_fn
    (fun args => iprop(Pre γt args ∗ NaPool γt F))
    iprop(P ∗ LLBCFrame κ γt γf ∗ NaPool γt F)
    hbb hlen_stmts hterm)
  · iintro ⟨HP', Hf, Hp⟩
    ihave Hpl := hstep $$ HP'
    ihave H1 := LPlaceWP_elim κ γt γf (threadWP pc.env TermPost) NoErrPost tid $$ Hpl Hf Hp
    iapply wpi_wand $$ H1
    iintro %res1
    rcases res1 with ⟨⟨ret_place, ret_ty⟩, th1⟩
    iintro ⟨%hth1, Hf1, Hp1, Huninit, Hvl⟩
    subst th1
    isplitl [Huninit]; · iexact Huninit
    iintro Huninit'
    ihave H2 := LValWP_elim κ γt γf (threadWP pc.env TermPost) NoErrPost tid $$ Hvl Hf1 Hp1
    iapply wpi_wand $$ H2
    iintro %res2
    rcases res2 with ⟨⟨callee_val, _⟩, th2⟩
    iintro ⟨%hth2, Hf2, Hp2, %hfn, Hargs⟩
    subst th2
    isplitr; · ipureintro; exact hfn
    ihave H3 := LArgListWP_elim κ γt γf (threadWP pc.env TermPost) tid $$ Hargs Hf2 Hp2
    iapply (evalArgsWP_mono (threadWP pc.env TermPost) tid pc.env arguments self
      (fun (evalArgs, th3) => iprop(⌜th3 = self⌝ ∗ LLBCFrame κ γt γf ∗ NaPool γt F ∗
        ∃ callee_ret_ty,
          ⌜Function.Wf T callee_fn pc.env.prog ∧
            Function.localsValidSize T callee_fn = true ∧
            caller_conv = callee_fn.calling_convention ∧
            callee_fn.locals.get callee_fn.ret = some callee_ret_ty ∧
            checkAbiCompatibility ret_ty callee_ret_ty = .ret true ∧
            callee_fn.args.length = evalArgs.length ∧
            (∀ loc cval cty, (loc, cval, cty) ∈ callee_fn.args.zip evalArgs →
              ∃ aty, callee_fn.locals.get loc = some aty ∧
                checkAbiCompatibility cty aty = .ret true ∧
                cty.Wf T pc.env.prog)⌝ ∗
          listSep (fun (v, ty) => val_valid T pc.env v ty) evalArgs ∗
          ldiverging_fn_spec pc TermPost callee_fn Pre ∗
          Pre γt evalArgs)) _)
    isplitr [H3]
    · iintro %res3
      rcases res3 with ⟨evalArgs, th3⟩
      iintro ⟨%hth3, _Hf3, Hp3, %callee_ret_ty, %hpure, Hvals, #Hdiv, Hpre⟩
      subst th3
      iexists callee_ret_ty, callers, caller_fr, up
      isplitr; · ipureintro; exact ⟨hpure.1, hpure.2.1, hpure.2.2.1, hpure.2.2.2.1,
        hpure.2.2.2.2.1, hpure.2.2.2.2.2.1, hpure.2.2.2.2.2.2, rfl⟩
      isplitl [Hvals]; · iexact Hvals
      isplitr [Hpre Hp3]
      · iapply (ldiverging_fn_spec_to_live pc TermPost callee_fn Pre γt F); iexact Hdiv
      · isplitl [Hpre]; · iexact Hpre
        iexact Hp3
    · iexact H3
  · inext
    iframe HP Hframe Hpool

/-- Dest-deinit-first `LCfgWP` rule for a diverging (`next_block = none`) call terminator via
    `ldiverging_fn_spec`, deinitializing `ret_place` from `live_place_pts` to
    `live_place_pts_uninit` before evaluating `callee_expr` and `arguments`. -/
theorem lcfg_call_diverging_live (hwide : Target.WidePtrWf T)
    (κ : InstCtx T GF pc sem) (γt : LLBCThreadId) (γf : GName) (TermPost : TerminationInfo → IProp GF)
    (tid : ThreadId) {F : CoPset} (exits : BbName → Thread (BasicMem T) → IProp GF)
    (callers : SpecList (StackFrame (BasicMem T))) (caller_fr : StackFrame (BasicMem T))
    (up : SpecList (ThinPointer (BasicProvenance Unit))) (blk : BasicBlock)
    (callee_expr : ValueExpr) (caller_conv : CallingConvention) (arguments : SpecList ArgumentExpr) (ret_expr : PlaceExpr)
    (ub : Option BbName) (callee_fn : Function) (Pre : LLBCThreadId → SpecList (MrValue × Ty) → IProp GF) (P : IProp GF)
    (hbb : caller_fr.func.blocks.get caller_fr.next_block = some blk)
    (hlen_stmts : (caller_fr.next_stmt == blk.statements.len) = true)
    (hterm : blk.terminator = .Call callee_expr caller_conv arguments ret_expr none ub)
    (hstep : P ⊢@{IProp GF}
      let self : Thread (BasicMem T) := { stack := callers ++ [caller_fr], state := .Enabled, unwind_payloads := up }
      LPlaceWP κ γt γf (threadWP pc.env TermPost) NoErrPost tid ⊤ F F self ret_expr
        (fun ret_place ret_ty => iprop(∃ v_old : MrValue,
          live_place_pts T pc.env ret_place (.own 1) v_old ret_ty ∗
          LValWP κ γt γf (threadWP pc.env TermPost) NoErrPost tid ⊤ F F self callee_expr
            (fun callee_val _ => iprop(
              ⌜(pc.env.fnFromPtr callee_val).run = .ret (.ok callee_fn)⌝ ∗
              LArgListWP κ γt γf (threadWP pc.env TermPost) tid F F self arguments
                (fun evalArgs => iprop(∃ callee_ret_ty,
                  ⌜Function.Wf T callee_fn pc.env.prog ∧
                    Function.localsValidSize T callee_fn = true ∧
                    caller_conv = callee_fn.calling_convention ∧
                    callee_fn.locals.get callee_fn.ret = some callee_ret_ty ∧
                    checkAbiCompatibility ret_ty callee_ret_ty = .ret true ∧
                    callee_fn.args.length = evalArgs.length ∧
                    (∀ loc cval cty, (loc, cval, cty) ∈ callee_fn.args.zip evalArgs →
                      ∃ aty, callee_fn.locals.get loc = some aty ∧
                        checkAbiCompatibility cty aty = .ret true ∧
                        cty.Wf T pc.env.prog)⌝ ∗
                  listSep (fun (v, ty) => val_valid T pc.env v ty) evalArgs ∗
                  ldiverging_fn_spec pc TermPost callee_fn Pre ∗
                  Pre γt evalArgs))))))) :
    ▷ P ⊢@{IProp GF}
      LCfgWP κ γt γf TermPost tid F exits
        { stack := callers ++ [caller_fr], state := .Enabled, unwind_payloads := up } := by
  refine lcfg_call_diverging hwide κ γt γf TermPost tid exits callers caller_fr up
    blk callee_expr caller_conv arguments ret_expr ub callee_fn Pre P hbb hlen_stmts hterm ?_
  iintro HP
  ihave H1 := hstep $$ HP
  iapply (LPlaceWP_wand κ γt γf (threadWP pc.env TermPost) NoErrPost tid) $$ [] H1
  iintro %ret_place %ret_ty ⟨%v_old, Hlive, Hcont⟩
  isplitl [Hlive]
  · iapply live_place_pts_to_uninit pc.env ret_place (.own 1) v_old ret_ty $$ Hlive
  · iexact Hcont

/-- `LCfgWP` rule for a call with `next_block = some nb` whose `lfn_spec` postcondition
    entails `False` (e.g., panic helpers lowered with a dummy `next_block`). -/
theorem lcfg_call_false_post (hwide : Target.WidePtrWf T)
    (κ : InstCtx T GF pc sem) (γt : LLBCThreadId) (γf : GName) (TermPost : TerminationInfo → IProp GF)
    (tid : ThreadId) {F : CoPset} (exits : BbName → Thread (BasicMem T) → IProp GF)
    (callers : SpecList (StackFrame (BasicMem T))) (caller_fr : StackFrame (BasicMem T))
    (up : SpecList (ThinPointer (BasicProvenance Unit))) (blk : BasicBlock)
    (callee_expr : ValueExpr) (caller_conv : CallingConvention) (arguments : SpecList ArgumentExpr) (ret_expr : PlaceExpr)
    (nb : BbName) (ub : Option BbName) (callee_fn : Function) (spec : LFnSpec GF)
    (hfalse : ∀ rv, spec.Post γt rv ⊢@{IProp GF} iprop(False))
    (P : IProp GF) (hbb : caller_fr.func.blocks.get caller_fr.next_block = some blk)
    (hlen_stmts : (caller_fr.next_stmt == blk.statements.len) = true)
    (hterm : blk.terminator = .Call callee_expr caller_conv arguments ret_expr (some nb) ub)
    (hstep : P ⊢@{IProp GF}
      let self : Thread (BasicMem T) := { stack := callers ++ [caller_fr], state := .Enabled, unwind_payloads := up }
      LPlaceWP κ γt γf (threadWP pc.env TermPost) NoErrPost tid ⊤ F F self ret_expr
        (fun ret_place ret_ty => iprop(
          ⌜ret_place.aligned = true ∧ ret_place.ptr.metadata = none⌝ ∗
          live_place_pts_uninit T pc.env ret_place (.own 1) ret_ty ∗
          LValWP κ γt γf (threadWP pc.env TermPost) NoErrPost tid ⊤ F F self callee_expr
            (fun callee_val _ => iprop(
              ⌜(pc.env.fnFromPtr callee_val).run = .ret (.ok callee_fn)⌝ ∗
              LArgListWP κ γt γf (threadWP pc.env TermPost) tid F F self arguments
                (fun evalArgs => iprop(∃ callee_ret_ty,
                  ⌜Function.Wf T callee_fn pc.env.prog ∧
                    Function.localsValidSize T callee_fn = true ∧
                    caller_conv = callee_fn.calling_convention ∧
                    callee_fn.locals.get callee_fn.ret = some callee_ret_ty ∧
                    checkAbiCompatibility ret_ty callee_ret_ty = .ret true ∧
                    callee_fn.args.length = evalArgs.length ∧
                    (∀ loc cval cty, (loc, cval, cty) ∈ callee_fn.args.zip evalArgs →
                      ∃ aty, callee_fn.locals.get loc = some aty ∧
                        checkAbiCompatibility cty aty = .ret true ∧
                        cty.Wf T pc.env.prog)⌝ ∗
                  listSep (fun (v, ty) => val_valid T pc.env v ty) evalArgs ∗
                  lfn_spec pc TermPost callee_fn spec ∗
                  spec.Pre γt evalArgs))))))) :
    ▷ P ⊢@{IProp GF}
      LCfgWP κ γt γf TermPost tid F exits
        { stack := callers ++ [caller_fr], state := .Enabled, unwind_payloads := up } := by
  refine lcfg_call_uninit hwide κ γt γf TermPost tid exits callers caller_fr up
    blk callee_expr caller_conv arguments ret_expr nb ub callee_fn spec P hbb hlen_stmts hterm ?_
  iintro HP
  ihave H1 := hstep $$ HP
  iapply (LPlaceWP_wand κ γt γf (threadWP pc.env TermPost) NoErrPost tid) $$ [] H1
  iintro %ret_place %ret_ty ⟨%halm, Hun, Hvl⟩
  isplitr; · ipureintro; exact halm
  isplitl [Hun]; · iexact Hun
  iapply (LValWP_wand κ γt γf (threadWP pc.env TermPost) NoErrPost tid) $$ [] Hvl
  iintro %callee_val %cty ⟨%hfn, Hargs⟩
  isplitr; · ipureintro; exact hfn
  iapply (LArgListWP_wand κ γt γf (threadWP pc.env TermPost) tid) $$ [] Hargs
  iintro %evalArgs ⟨%crty, %hpure, Hvals, Hspec, Hpre⟩
  iexists crty
  isplitr; · ipureintro; exact hpure
  isplitl [Hvals]; · iexact Hvals
  isplitl [Hspec]; · iexact Hspec
  isplitl [Hpre]; · iexact Hpre
  iintro %rv %_ %_ Hpost _
  ihave Hf := hfalse rv $$ Hpost
  iexfalso; iexact Hf

/-- Dest-deinit-first `LCfgWP` rule for a call with `next_block = some nb` whose `lfn_spec`
    postcondition entails `False`, deinitializing `ret_place` from `live_place_pts` to
    `live_place_pts_uninit` before evaluating `callee_expr` and `arguments`. -/
theorem lcfg_call_false_post_live (hwide : Target.WidePtrWf T)
    (κ : InstCtx T GF pc sem) (γt : LLBCThreadId) (γf : GName) (TermPost : TerminationInfo → IProp GF)
    (tid : ThreadId) {F : CoPset} (exits : BbName → Thread (BasicMem T) → IProp GF)
    (callers : SpecList (StackFrame (BasicMem T))) (caller_fr : StackFrame (BasicMem T))
    (up : SpecList (ThinPointer (BasicProvenance Unit))) (blk : BasicBlock)
    (callee_expr : ValueExpr) (caller_conv : CallingConvention) (arguments : SpecList ArgumentExpr) (ret_expr : PlaceExpr)
    (nb : BbName) (ub : Option BbName) (callee_fn : Function) (spec : LFnSpec GF)
    (hfalse : ∀ rv, spec.Post γt rv ⊢@{IProp GF} iprop(False))
    (P : IProp GF) (hbb : caller_fr.func.blocks.get caller_fr.next_block = some blk)
    (hlen_stmts : (caller_fr.next_stmt == blk.statements.len) = true)
    (hterm : blk.terminator = .Call callee_expr caller_conv arguments ret_expr (some nb) ub)
    (hstep : P ⊢@{IProp GF}
      let self : Thread (BasicMem T) := { stack := callers ++ [caller_fr], state := .Enabled, unwind_payloads := up }
      LPlaceWP κ γt γf (threadWP pc.env TermPost) NoErrPost tid ⊤ F F self ret_expr
        (fun ret_place ret_ty => iprop(∃ v_old : MrValue,
          ⌜ret_place.aligned = true ∧ ret_place.ptr.metadata = none⌝ ∗
          live_place_pts T pc.env ret_place (.own 1) v_old ret_ty ∗
          LValWP κ γt γf (threadWP pc.env TermPost) NoErrPost tid ⊤ F F self callee_expr
            (fun callee_val _ => iprop(
              ⌜(pc.env.fnFromPtr callee_val).run = .ret (.ok callee_fn)⌝ ∗
              LArgListWP κ γt γf (threadWP pc.env TermPost) tid F F self arguments
                (fun evalArgs => iprop(∃ callee_ret_ty,
                  ⌜Function.Wf T callee_fn pc.env.prog ∧
                    Function.localsValidSize T callee_fn = true ∧
                    caller_conv = callee_fn.calling_convention ∧
                    callee_fn.locals.get callee_fn.ret = some callee_ret_ty ∧
                    checkAbiCompatibility ret_ty callee_ret_ty = .ret true ∧
                    callee_fn.args.length = evalArgs.length ∧
                    (∀ loc cval cty, (loc, cval, cty) ∈ callee_fn.args.zip evalArgs →
                      ∃ aty, callee_fn.locals.get loc = some aty ∧
                        checkAbiCompatibility cty aty = .ret true ∧
                        cty.Wf T pc.env.prog)⌝ ∗
                  listSep (fun (v, ty) => val_valid T pc.env v ty) evalArgs ∗
                  lfn_spec pc TermPost callee_fn spec ∗
                  spec.Pre γt evalArgs))))))) :
    ▷ P ⊢@{IProp GF}
      LCfgWP κ γt γf TermPost tid F exits
        { stack := callers ++ [caller_fr], state := .Enabled, unwind_payloads := up } := by
  refine lcfg_call_false_post hwide κ γt γf TermPost tid exits callers caller_fr up
    blk callee_expr caller_conv arguments ret_expr nb ub callee_fn spec hfalse P hbb hlen_stmts hterm ?_
  iintro HP
  ihave H1 := hstep $$ HP
  iapply (LPlaceWP_wand κ γt γf (threadWP pc.env TermPost) NoErrPost tid) $$ [] H1
  iintro %ret_place %ret_ty ⟨%v_old, %halm, Hlive, Hcont⟩
  isplitr; · ipureintro; exact halm
  isplitl [Hlive]
  · iapply live_place_pts_to_uninit pc.env ret_place (.own 1) v_old ret_ty $$ Hlive
  · iexact Hcont

end CallAndDivergingRules

/-! ## Section 3: `dyn Trait` VTable Dispatch & `Drop` -/

section VTableAndDropRules

variable {T : Type} [Target T] {hlc : HasLC} {GF : BundledGFunctors}
  [InvGS_gen hlc GF] [BasicMemGS T GF] [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF]
  [LLBCBaseGS GF] {pc : ProgCtx T} {sem : SemCtx T GF pc}

/-- `LCfgWP` rule for dynamic dispatch through a `dyn Trait` vtable lookup
    (`.UnOp (.VTableMethodLookup method) vtable_operand`) on an uninitialized destination.
    Resolves the concrete `fnName`, `callee_fn`, `fnPtr`, and `spec` via `LAllFnSpecs`
    and `pc.env.vtableLookup`. -/
theorem lcfg_call_dyn_vtable_uninit (hwide : Target.WidePtrWf T)
    (κ : InstCtx T GF pc sem) (γt : LLBCThreadId) (γf : GName) (TermPost : TerminationInfo → IProp GF)
    (tid : ThreadId) {F : CoPset} (exits : BbName → Thread (BasicMem T) → IProp GF)
    (callers : SpecList (StackFrame (BasicMem T))) (caller_fr : StackFrame (BasicMem T))
    (up : SpecList (ThinPointer (BasicProvenance Unit))) (blk : BasicBlock)
    (method : TraitMethodName) (vtable_operand : ValueExpr) (caller_conv : CallingConvention)
    (arguments : SpecList ArgumentExpr) (ret_expr : PlaceExpr) (nb : BbName) (ub : Option BbName)
    (specs : FnName → Option (LFnSpec GF)) (fnName : FnName) (callee_fn : Function) (spec : LFnSpec GF) (fnPtr : MrThinPtr)
    (P : IProp GF) (hbb : caller_fr.func.blocks.get caller_fr.next_block = some blk)
    (hlen_stmts : (caller_fr.next_stmt == blk.statements.len) = true)
    (hterm : blk.terminator =
      .Call (.UnOp (.VTableMethodLookup method) vtable_operand) caller_conv arguments ret_expr (some nb) ub)
    (hfn_prog : pc.env.prog.functions.get fnName = some callee_fn) (hfn_spec : specs fnName = some spec)
    (hfn_ptr : pc.env.fn_ptrs.get fnName = some fnPtr)
    (hinj : ∀ name ptr', (name, ptr') ∈ pc.env.fn_ptrs.entries → ptr' = fnPtr → name = fnName)
    (hstep : P ⊢@{IProp GF}
      let self : Thread (BasicMem T) := { stack := callers ++ [caller_fr], state := .Enabled, unwind_payloads := up }
      iprop(LAllFnSpecs pc TermPost specs ∗
        LPlaceWP κ γt γf (threadWP pc.env TermPost) NoErrPost tid ⊤ F F self ret_expr
          (fun ret_place ret_ty => iprop(
            ⌜ret_place.aligned = true ∧ ret_place.ptr.metadata = none⌝ ∗
            live_place_pts_uninit T pc.env ret_place (.own 1) ret_ty ∗
            LValWP κ γt γf (threadWP pc.env TermPost) NoErrPost tid ⊤ F F self vtable_operand
              (fun v op_ty => iprop(∃ ptr ptr_ty vt,
                ⌜v = .Ptr ptr ∧
                  op_ty = .Ptr ptr_ty ∧
                  pc.env.vtableLookup ptr.thin_pointer = .ret vt ∧
                  vt.methods.get method = some fnName ∧
                  SpecInt.inBounds fnPtr.addr .Unsigned (Target.ptrSize T) = true ∧
                  fnPtr.addr ≠ 0⌝ ∗
                (val_valid T pc.env (.Ptr (fnPtr.widen none)) (.Ptr .FnPtr) -∗
                  LArgListWP κ γt γf (threadWP pc.env TermPost) tid F F self arguments
                    (fun evalArgs => iprop(∃ callee_ret_ty,
                      ⌜Function.Wf T callee_fn pc.env.prog ∧
                        Function.localsValidSize T callee_fn = true ∧
                        caller_conv = callee_fn.calling_convention ∧
                        callee_fn.locals.get callee_fn.ret = some callee_ret_ty ∧
                        checkAbiCompatibility ret_ty callee_ret_ty = .ret true ∧
                        callee_fn.args.length = evalArgs.length ∧
                        (∀ loc cval cty, (loc, cval, cty) ∈ callee_fn.args.zip evalArgs →
                          ∃ aty, callee_fn.locals.get loc = some aty ∧
                            checkAbiCompatibility cty aty = .ret true ∧
                            cty.Wf T pc.env.prog)⌝ ∗
                      listSep (fun (v, ty) => val_valid T pc.env v ty) evalArgs ∗
                      spec.Pre γt evalArgs ∗
                      (∀ ret_val caller_th',
                        ⌜self.jumpToBlock nb = .ret caller_th'⌝ -∗
                        spec.Post γt ret_val -∗
                        live_place_pts T pc.env ret_place (.own 1) ret_val callee_ret_ty -∗
                        LCfgWP κ γt γf TermPost tid F exits caller_th')))))))))) :
    ▷ P ⊢@{IProp GF}
      LCfgWP κ γt γf TermPost tid F exits
        { stack := callers ++ [caller_fr], state := .Enabled, unwind_payloads := up } := by
  let self : Thread (BasicMem T) := { stack := callers ++ [caller_fr], state := .Enabled, unwind_payloads := up }
  refine lcfg_call_fnPtr_uninit hwide κ γt γf TermPost tid exits callers caller_fr up
    blk (.UnOp (.VTableMethodLookup method) vtable_operand) caller_conv arguments ret_expr nb ub
    specs fnName callee_fn spec fnPtr P hbb hlen_stmts hterm hfn_prog hfn_spec hfn_ptr hinj ?_
  iintro HP
  icases hstep $$ HP with ⟨#Hall, Hpl⟩
  isplitr; · iexact Hall
  iapply (LPlaceWP_wand κ γt γf (threadWP pc.env TermPost) NoErrPost tid) $$ [] Hpl
  iintro %ret_place %ret_ty ⟨%halm, Hun, Hop⟩
  isplitr; · ipureintro; exact halm
  isplitl [Hun]; · iexact Hun
  iapply (lval_vtableMethodLookup κ γt γf (threadWP pc.env TermPost) NoErrPost tid
    self method vtable_operand _ _ BI.entails_refl)
  iapply (LValWP_wand κ γt γf (threadWP pc.env TermPost) NoErrPost tid) $$ [] Hop
  iintro %v %op_ty ⟨%ptr, %ptr_ty, %vt, %⟨hv, hop, hvt, hm, hinb, hnz⟩, Hargs⟩
  iexists ptr, ptr_ty, vt, fnName, fnPtr
  isplitr; · ipureintro; exact ⟨hv, hop, hvt, hm, hfn_ptr, hinb, hnz⟩
  iintro Hvalid
  isplitr; · ipureintro; rfl
  iapply Hargs $$ Hvalid

/-- Dest-deinit-first `dyn Trait` vtable dispatch rule in `LCfgWP` on an initialized destination. -/
theorem lcfg_call_dyn_vtable (hwide : Target.WidePtrWf T)
    (κ : InstCtx T GF pc sem) (γt : LLBCThreadId) (γf : GName) (TermPost : TerminationInfo → IProp GF)
    (tid : ThreadId) {F : CoPset} (exits : BbName → Thread (BasicMem T) → IProp GF)
    (callers : SpecList (StackFrame (BasicMem T))) (caller_fr : StackFrame (BasicMem T))
    (up : SpecList (ThinPointer (BasicProvenance Unit))) (blk : BasicBlock)
    (method : TraitMethodName) (vtable_operand : ValueExpr) (caller_conv : CallingConvention)
    (arguments : SpecList ArgumentExpr) (ret_expr : PlaceExpr) (nb : BbName) (ub : Option BbName)
    (specs : FnName → Option (LFnSpec GF)) (fnName : FnName) (callee_fn : Function) (spec : LFnSpec GF) (fnPtr : MrThinPtr)
    (P : IProp GF) (hbb : caller_fr.func.blocks.get caller_fr.next_block = some blk)
    (hlen_stmts : (caller_fr.next_stmt == blk.statements.len) = true)
    (hterm : blk.terminator =
      .Call (.UnOp (.VTableMethodLookup method) vtable_operand) caller_conv arguments ret_expr (some nb) ub)
    (hfn_prog : pc.env.prog.functions.get fnName = some callee_fn) (hfn_spec : specs fnName = some spec)
    (hfn_ptr : pc.env.fn_ptrs.get fnName = some fnPtr)
    (hinj : ∀ name ptr', (name, ptr') ∈ pc.env.fn_ptrs.entries → ptr' = fnPtr → name = fnName)
    (hstep : P ⊢@{IProp GF}
      let self : Thread (BasicMem T) := { stack := callers ++ [caller_fr], state := .Enabled, unwind_payloads := up }
      iprop(LAllFnSpecs pc TermPost specs ∗
        LPlaceWP κ γt γf (threadWP pc.env TermPost) NoErrPost tid ⊤ F F self ret_expr
          (fun ret_place ret_ty => iprop(∃ v_old : MrValue,
            ⌜ret_place.aligned = true ∧ ret_place.ptr.metadata = none⌝ ∗
            live_place_pts T pc.env ret_place (.own 1) v_old ret_ty ∗
            LValWP κ γt γf (threadWP pc.env TermPost) NoErrPost tid ⊤ F F self vtable_operand
              (fun v op_ty => iprop(∃ ptr ptr_ty vt,
                ⌜v = .Ptr ptr ∧
                  op_ty = .Ptr ptr_ty ∧
                  pc.env.vtableLookup ptr.thin_pointer = .ret vt ∧
                  vt.methods.get method = some fnName ∧
                  SpecInt.inBounds fnPtr.addr .Unsigned (Target.ptrSize T) = true ∧
                  fnPtr.addr ≠ 0⌝ ∗
                (val_valid T pc.env (.Ptr (fnPtr.widen none)) (.Ptr .FnPtr) -∗
                  LArgListWP κ γt γf (threadWP pc.env TermPost) tid F F self arguments
                    (fun evalArgs => iprop(∃ callee_ret_ty,
                      ⌜Function.Wf T callee_fn pc.env.prog ∧
                        Function.localsValidSize T callee_fn = true ∧
                        caller_conv = callee_fn.calling_convention ∧
                        callee_fn.locals.get callee_fn.ret = some callee_ret_ty ∧
                        checkAbiCompatibility ret_ty callee_ret_ty = .ret true ∧
                        callee_fn.args.length = evalArgs.length ∧
                        (∀ loc cval cty, (loc, cval, cty) ∈ callee_fn.args.zip evalArgs →
                          ∃ aty, callee_fn.locals.get loc = some aty ∧
                            checkAbiCompatibility cty aty = .ret true ∧
                            cty.Wf T pc.env.prog)⌝ ∗
                      listSep (fun (v, ty) => val_valid T pc.env v ty) evalArgs ∗
                      spec.Pre γt evalArgs ∗
                      (∀ ret_val caller_th',
                        ⌜self.jumpToBlock nb = .ret caller_th'⌝ -∗
                        spec.Post γt ret_val -∗
                        live_place_pts T pc.env ret_place (.own 1) ret_val callee_ret_ty -∗
                        LCfgWP κ γt γf TermPost tid F exits caller_th')))))))))) :
    ▷ P ⊢@{IProp GF}
      LCfgWP κ γt γf TermPost tid F exits
        { stack := callers ++ [caller_fr], state := .Enabled, unwind_payloads := up } := by
  let self : Thread (BasicMem T) := { stack := callers ++ [caller_fr], state := .Enabled, unwind_payloads := up }
  refine lcfg_call_dyn_vtable_uninit hwide κ γt γf TermPost tid exits callers caller_fr up
    blk method vtable_operand caller_conv arguments ret_expr nb ub specs fnName callee_fn spec fnPtr P
    hbb hlen_stmts hterm hfn_prog hfn_spec hfn_ptr hinj ?_
  iintro HP
  icases hstep $$ HP with ⟨#Hall, Hpl⟩
  isplitr; · iexact Hall
  iapply (LPlaceWP_wand κ γt γf (threadWP pc.env TermPost) NoErrPost tid) $$ [] Hpl
  iintro %ret_place %ret_ty ⟨%v_old, %halm, Hlive, Hcont⟩
  isplitr; · ipureintro; exact halm
  isplitl [Hlive]
  · iapply live_place_pts_to_uninit pc.env ret_place (.own 1) v_old ret_ty $$ Hlive
  · iexact Hcont

/-- Uninitialized-destination `lcfg_call_dyn_vtable_uninit` variant driven directly by
    `(pc.env.vtableFromPtr ptr.thin_pointer).run = .ret (.ok vt)`. -/
theorem lcfg_call_dyn_vtable_of_vtableFromPtr_uninit (hwide : Target.WidePtrWf T)
    (κ : InstCtx T GF pc sem) (γt : LLBCThreadId) (γf : GName) (TermPost : TerminationInfo → IProp GF)
    (tid : ThreadId) {F : CoPset} (exits : BbName → Thread (BasicMem T) → IProp GF)
    (callers : SpecList (StackFrame (BasicMem T))) (caller_fr : StackFrame (BasicMem T))
    (up : SpecList (ThinPointer (BasicProvenance Unit))) (blk : BasicBlock)
    (method : TraitMethodName) (vtable_operand : ValueExpr) (caller_conv : CallingConvention)
    (arguments : SpecList ArgumentExpr) (ret_expr : PlaceExpr) (nb : BbName) (ub : Option BbName)
    (specs : FnName → Option (LFnSpec GF)) (fnName : FnName) (callee_fn : Function) (spec : LFnSpec GF) (fnPtr : MrThinPtr)
    (P : IProp GF) (hbb : caller_fr.func.blocks.get caller_fr.next_block = some blk)
    (hlen_stmts : (caller_fr.next_stmt == blk.statements.len) = true)
    (hterm : blk.terminator =
      .Call (.UnOp (.VTableMethodLookup method) vtable_operand) caller_conv arguments ret_expr (some nb) ub)
    (hfn_prog : pc.env.prog.functions.get fnName = some callee_fn) (hfn_spec : specs fnName = some spec)
    (hfn_ptr : pc.env.fn_ptrs.get fnName = some fnPtr)
    (hinj : ∀ name ptr', (name, ptr') ∈ pc.env.fn_ptrs.entries → ptr' = fnPtr → name = fnName)
    (hstep : P ⊢@{IProp GF}
      let self : Thread (BasicMem T) := { stack := callers ++ [caller_fr], state := .Enabled, unwind_payloads := up }
      iprop(LAllFnSpecs pc TermPost specs ∗
        LPlaceWP κ γt γf (threadWP pc.env TermPost) NoErrPost tid ⊤ F F self ret_expr
          (fun ret_place ret_ty => iprop(
            ⌜ret_place.aligned = true ∧ ret_place.ptr.metadata = none⌝ ∗
            live_place_pts_uninit T pc.env ret_place (.own 1) ret_ty ∗
            LValWP κ γt γf (threadWP pc.env TermPost) NoErrPost tid ⊤ F F self vtable_operand
              (fun v op_ty => iprop(∃ ptr ptr_ty vt,
                ⌜v = .Ptr ptr ∧
                  op_ty = .Ptr ptr_ty ∧
                  (pc.env.vtableFromPtr ptr.thin_pointer).run = .ret (.ok vt) ∧
                  vt.methods.get method = some fnName ∧
                  SpecInt.inBounds fnPtr.addr .Unsigned (Target.ptrSize T) = true ∧
                  fnPtr.addr ≠ 0⌝ ∗
                (val_valid T pc.env (.Ptr (fnPtr.widen none)) (.Ptr .FnPtr) -∗
                  LArgListWP κ γt γf (threadWP pc.env TermPost) tid F F self arguments
                    (fun evalArgs => iprop(∃ callee_ret_ty,
                      ⌜Function.Wf T callee_fn pc.env.prog ∧
                        Function.localsValidSize T callee_fn = true ∧
                        caller_conv = callee_fn.calling_convention ∧
                        callee_fn.locals.get callee_fn.ret = some callee_ret_ty ∧
                        checkAbiCompatibility ret_ty callee_ret_ty = .ret true ∧
                        callee_fn.args.length = evalArgs.length ∧
                        (∀ loc cval cty, (loc, cval, cty) ∈ callee_fn.args.zip evalArgs →
                          ∃ aty, callee_fn.locals.get loc = some aty ∧
                            checkAbiCompatibility cty aty = .ret true ∧
                            cty.Wf T pc.env.prog)⌝ ∗
                      listSep (fun (v, ty) => val_valid T pc.env v ty) evalArgs ∗
                      spec.Pre γt evalArgs ∗
                      (∀ ret_val caller_th',
                        ⌜self.jumpToBlock nb = .ret caller_th'⌝ -∗
                        spec.Post γt ret_val -∗
                        live_place_pts T pc.env ret_place (.own 1) ret_val callee_ret_ty -∗
                        LCfgWP κ γt γf TermPost tid F exits caller_th')))))))))) :
    ▷ P ⊢@{IProp GF}
      LCfgWP κ γt γf TermPost tid F exits
        { stack := callers ++ [caller_fr], state := .Enabled, unwind_payloads := up } := by
  let self : Thread (BasicMem T) := { stack := callers ++ [caller_fr], state := .Enabled, unwind_payloads := up }
  refine lcfg_call_fnPtr_uninit hwide κ γt γf TermPost tid exits callers caller_fr up
    blk (.UnOp (.VTableMethodLookup method) vtable_operand) caller_conv arguments ret_expr nb ub
    specs fnName callee_fn spec fnPtr P hbb hlen_stmts hterm hfn_prog hfn_spec hfn_ptr hinj ?_
  iintro HP
  icases hstep $$ HP with ⟨#Hall, Hpl⟩
  isplitr; · iexact Hall
  iapply (LPlaceWP_wand κ γt γf (threadWP pc.env TermPost) NoErrPost tid) $$ [] Hpl
  iintro %ret_place %ret_ty ⟨%halm, Hun, Hop⟩
  isplitr; · ipureintro; exact halm
  isplitl [Hun]; · iexact Hun
  iapply (lval_vtableMethodLookup_of_vtableFromPtr κ γt γf (threadWP pc.env TermPost) NoErrPost tid
    self method vtable_operand _ _ BI.entails_refl)
  iapply (LValWP_wand κ γt γf (threadWP pc.env TermPost) NoErrPost tid) $$ [] Hop
  iintro %v %op_ty ⟨%ptr, %ptr_ty, %vt, %⟨hv, hop, hvt, hm, hinb, hnz⟩, Hargs⟩
  iexists ptr, ptr_ty, vt, fnName, fnPtr
  isplitr; · ipureintro; exact ⟨hv, hop, hvt, hm, hfn_ptr, hinb, hnz⟩
  iintro Hvalid
  isplitr; · ipureintro; rfl
  iapply Hargs $$ Hvalid

/-- `lcfg_call_dyn_vtable` variant driven directly by `(pc.env.vtableFromPtr ptr.thin_pointer).run = .ret (.ok vt)`. -/
theorem lcfg_call_dyn_vtable_of_vtableFromPtr (hwide : Target.WidePtrWf T)
    (κ : InstCtx T GF pc sem) (γt : LLBCThreadId) (γf : GName) (TermPost : TerminationInfo → IProp GF)
    (tid : ThreadId) {F : CoPset} (exits : BbName → Thread (BasicMem T) → IProp GF)
    (callers : SpecList (StackFrame (BasicMem T))) (caller_fr : StackFrame (BasicMem T))
    (up : SpecList (ThinPointer (BasicProvenance Unit))) (blk : BasicBlock)
    (method : TraitMethodName) (vtable_operand : ValueExpr) (caller_conv : CallingConvention)
    (arguments : SpecList ArgumentExpr) (ret_expr : PlaceExpr) (nb : BbName) (ub : Option BbName)
    (specs : FnName → Option (LFnSpec GF)) (fnName : FnName) (callee_fn : Function) (spec : LFnSpec GF) (fnPtr : MrThinPtr)
    (P : IProp GF) (hbb : caller_fr.func.blocks.get caller_fr.next_block = some blk)
    (hlen_stmts : (caller_fr.next_stmt == blk.statements.len) = true)
    (hterm : blk.terminator =
      .Call (.UnOp (.VTableMethodLookup method) vtable_operand) caller_conv arguments ret_expr (some nb) ub)
    (hfn_prog : pc.env.prog.functions.get fnName = some callee_fn) (hfn_spec : specs fnName = some spec)
    (hfn_ptr : pc.env.fn_ptrs.get fnName = some fnPtr)
    (hinj : ∀ name ptr', (name, ptr') ∈ pc.env.fn_ptrs.entries → ptr' = fnPtr → name = fnName)
    (hstep : P ⊢@{IProp GF}
      let self : Thread (BasicMem T) := { stack := callers ++ [caller_fr], state := .Enabled, unwind_payloads := up }
      iprop(LAllFnSpecs pc TermPost specs ∗
        LPlaceWP κ γt γf (threadWP pc.env TermPost) NoErrPost tid ⊤ F F self ret_expr
          (fun ret_place ret_ty => iprop(∃ v_old : MrValue,
            ⌜ret_place.aligned = true ∧ ret_place.ptr.metadata = none⌝ ∗
            live_place_pts T pc.env ret_place (.own 1) v_old ret_ty ∗
            LValWP κ γt γf (threadWP pc.env TermPost) NoErrPost tid ⊤ F F self vtable_operand
              (fun v op_ty => iprop(∃ ptr ptr_ty vt,
                ⌜v = .Ptr ptr ∧
                  op_ty = .Ptr ptr_ty ∧
                  (pc.env.vtableFromPtr ptr.thin_pointer).run = .ret (.ok vt) ∧
                  vt.methods.get method = some fnName ∧
                  SpecInt.inBounds fnPtr.addr .Unsigned (Target.ptrSize T) = true ∧
                  fnPtr.addr ≠ 0⌝ ∗
                (val_valid T pc.env (.Ptr (fnPtr.widen none)) (.Ptr .FnPtr) -∗
                  LArgListWP κ γt γf (threadWP pc.env TermPost) tid F F self arguments
                    (fun evalArgs => iprop(∃ callee_ret_ty,
                      ⌜Function.Wf T callee_fn pc.env.prog ∧
                        Function.localsValidSize T callee_fn = true ∧
                        caller_conv = callee_fn.calling_convention ∧
                        callee_fn.locals.get callee_fn.ret = some callee_ret_ty ∧
                        checkAbiCompatibility ret_ty callee_ret_ty = .ret true ∧
                        callee_fn.args.length = evalArgs.length ∧
                        (∀ loc cval cty, (loc, cval, cty) ∈ callee_fn.args.zip evalArgs →
                          ∃ aty, callee_fn.locals.get loc = some aty ∧
                            checkAbiCompatibility cty aty = .ret true ∧
                            cty.Wf T pc.env.prog)⌝ ∗
                      listSep (fun (v, ty) => val_valid T pc.env v ty) evalArgs ∗
                      spec.Pre γt evalArgs ∗
                      (∀ ret_val caller_th',
                        ⌜self.jumpToBlock nb = .ret caller_th'⌝ -∗
                        spec.Post γt ret_val -∗
                        live_place_pts T pc.env ret_place (.own 1) ret_val callee_ret_ty -∗
                        LCfgWP κ γt γf TermPost tid F exits caller_th')))))))))) :
    ▷ P ⊢@{IProp GF}
      LCfgWP κ γt γf TermPost tid F exits
        { stack := callers ++ [caller_fr], state := .Enabled, unwind_payloads := up } := by
  let self : Thread (BasicMem T) := { stack := callers ++ [caller_fr], state := .Enabled, unwind_payloads := up }
  refine lcfg_call_fnPtr_live hwide κ γt γf TermPost tid exits callers caller_fr up
    blk (.UnOp (.VTableMethodLookup method) vtable_operand) caller_conv arguments ret_expr nb ub
    specs fnName callee_fn spec fnPtr P hbb hlen_stmts hterm hfn_prog hfn_spec hfn_ptr hinj ?_
  iintro HP
  icases hstep $$ HP with ⟨#Hall, Hpl⟩
  isplitr; · iexact Hall
  iapply (LPlaceWP_wand κ γt γf (threadWP pc.env TermPost) NoErrPost tid) $$ [] Hpl
  iintro %ret_place %ret_ty ⟨%v_old, %halm, Hlive, Hop⟩
  iexists v_old
  isplitr; · ipureintro; exact halm
  isplitl [Hlive]; · iexact Hlive
  iapply (lval_vtableMethodLookup_of_vtableFromPtr κ γt γf (threadWP pc.env TermPost) NoErrPost tid
    self method vtable_operand _ _ BI.entails_refl)
  iapply (LValWP_wand κ γt γf (threadWP pc.env TermPost) NoErrPost tid) $$ [] Hop
  iintro %v %op_ty ⟨%ptr, %ptr_ty, %vt, %⟨hv, hop, hvt, hm, hinb, hnz⟩, Hargs⟩
  iexists ptr, ptr_ty, vt, fnName, fnPtr
  isplitr; · ipureintro; exact ⟨hv, hop, hvt, hm, hfn_ptr, hinb, hnz⟩
  iintro Hvalid
  isplitr; · ipureintro; rfl
  iapply Hargs $$ Hvalid

/-! ### `Drop` Rules (`NoopDestruct` & `.Precise`) -/

/-- No-op `Drop` rule (`NoopDestruct` lowered as `.Goto target`), executing a 0-effect jump. -/
theorem lcfg_drop_noop
    (κ : InstCtx T GF pc sem) (γt : LLBCThreadId) (γf : GName) (TermPost : TerminationInfo → IProp GF)
    (tid : ThreadId) {F : CoPset} (exits : BbName → Thread (BasicMem T) → IProp GF)
    (callers : SpecList (StackFrame (BasicMem T))) (fr : StackFrame (BasicMem T))
    (up : SpecList (ThinPointer (BasicProvenance Unit))) (blk : BasicBlock) (target : BbName)
    (hblk : fr.func.blocks.get fr.next_block = some blk) (heq : (fr.next_stmt == blk.statements.len) = true)
    (hterm : blk.terminator = .Goto target) :
    ▷ LCfgWP κ γt γf TermPost tid F exits
        { stack := callers ++ [fr.jumpToBlock target], state := .Enabled, unwind_payloads := up } ⊢@{IProp GF}
      LCfgWP κ γt γf TermPost tid F exits
        { stack := callers ++ [fr], state := .Enabled, unwind_payloads := up } :=
  LCfgWP_goto κ γt γf TermPost tid exits callers fr up blk target hblk heq hterm

/-- Single-terminator `.Call` rule for lowered precise `drop_in_place`:
    invokes destructor `fnName` (at `spec`) on `[.ByValue (.AddrOf target_expr (.Raw mk))]`,
    writing its unit result into uninitialized `ret_expr` before jumping to `afterBb`. -/
theorem lcfg_drop_precise_call (hwide : Target.WidePtrWf T)
    (κ : InstCtx T GF pc sem) (γt : LLBCThreadId) (γf : GName) (TermPost : TerminationInfo → IProp GF)
    (tid : ThreadId) {F : CoPset} (exits : BbName → Thread (BasicMem T) → IProp GF)
    (callers : SpecList (StackFrame (BasicMem T))) (caller_fr : StackFrame (BasicMem T))
    (up : SpecList (ThinPointer (BasicProvenance Unit))) (blk : BasicBlock)
    (fnName : FnName) (fnPtrTy : Ty) (target_expr : PlaceExpr) (mk : PointerMetaKind)
    (ret_expr : PlaceExpr) (afterBb : BbName) (ub : Option BbName) (specs : FnName → Option (LFnSpec GF))
    (callee_fn : Function) (spec : LFnSpec GF) (fnPtr : MrThinPtr) (P : IProp GF)
    (hbb : caller_fr.func.blocks.get caller_fr.next_block = some blk)
    (hlen_stmts : (caller_fr.next_stmt == blk.statements.len) = true)
    (hterm : blk.terminator = .Call (.Constant (.FnPointer fnName) fnPtrTy) .Rust
        [.ByValue (.AddrOf target_expr (.Raw mk))] ret_expr (some afterBb) ub)
    (hfn_prog : pc.env.prog.functions.get fnName = some callee_fn) (hfn_spec : specs fnName = some spec)
    (hfn_ptr : pc.env.fn_ptrs.get fnName = some fnPtr)
    (hinj : ∀ name ptr', (name, ptr') ∈ pc.env.fn_ptrs.entries → ptr' = fnPtr → name = fnName)
    (hstep : P ⊢@{IProp GF}
      let self : Thread (BasicMem T) := { stack := callers ++ [caller_fr], state := .Enabled, unwind_payloads := up }
      iprop(LAllFnSpecs pc TermPost specs ∗
        LPlaceWP κ γt γf (threadWP pc.env TermPost) NoErrPost tid ⊤ F F self ret_expr
          (fun ret_place ret_ty => iprop(
            ⌜ret_place.aligned = true ∧ ret_place.ptr.metadata = none⌝ ∗
            live_place_pts_uninit T pc.env ret_place (.own 1) ret_ty ∗
            LPlaceWP κ γt γf (threadWP pc.env TermPost) NoErrPost tid ⊤ F F self target_expr
              (fun p _ => iprop(∃ callee_ret_ty,
                ⌜SpecInt.inBounds p.ptr.thin_pointer.addr .Unsigned (Target.ptrSize T) = true ∧
                  (match mk, p.ptr.metadata with
                   | .None, none => True
                   | .ElementCount, some (.ElementCount num) => (IntType.usizeTy T).canRepresent num = true
                   | .VTablePointer trait_name, some (.VTablePointer vptr) =>
                     SpecInt.inBounds vptr.addr .Unsigned (Target.ptrSize T) = true ∧
                     ∃ vt, (pc.env.vtableFromPtr vptr).run = .ret (.ok vt) ∧ vt.trait_name = trait_name
                   | _, _ => False) ∧
                  Function.Wf T callee_fn pc.env.prog ∧
                  Function.localsValidSize T callee_fn = true ∧
                  callee_fn.calling_convention = .Rust ∧
                  callee_fn.locals.get callee_fn.ret = some callee_ret_ty ∧
                  checkAbiCompatibility ret_ty callee_ret_ty = .ret true ∧
                  callee_fn.args.length = 1 ∧
                  (∀ loc, loc ∈ callee_fn.args →
                    ∃ aty, callee_fn.locals.get loc = some aty ∧
                      checkAbiCompatibility (.Ptr (.Raw mk)) aty = .ret true) ∧
                  (.Ptr (.Raw mk) : Ty).Wf T pc.env.prog⌝ ∗
                spec.Pre γt [(.Ptr p.ptr, .Ptr (.Raw mk))] ∗
                (∀ ret_val caller_th',
                  ⌜self.jumpToBlock afterBb = .ret caller_th'⌝ -∗
                  spec.Post γt ret_val -∗
                  live_place_pts T pc.env ret_place (.own 1) ret_val callee_ret_ty -∗
                  LCfgWP κ γt γf TermPost tid F exits caller_th'))))))) :
    ▷ P ⊢@{IProp GF}
      LCfgWP κ γt γf TermPost tid F exits
        { stack := callers ++ [caller_fr], state := .Enabled, unwind_payloads := up } := by
  let self : Thread (BasicMem T) := { stack := callers ++ [caller_fr], state := .Enabled, unwind_payloads := up }
  refine lcfg_call_fnPtr_uninit hwide κ γt γf TermPost tid exits callers caller_fr up
    blk (.Constant (.FnPointer fnName) fnPtrTy) .Rust
    [.ByValue (.AddrOf target_expr (.Raw mk))] ret_expr afterBb ub
    specs fnName callee_fn spec fnPtr P hbb hlen_stmts hterm hfn_prog hfn_spec hfn_ptr hinj ?_
  iintro HP
  icases hstep $$ HP with ⟨#Hall, Hpl⟩
  isplitr; · iexact Hall
  iapply (LPlaceWP_wand κ γt γf (threadWP pc.env TermPost) NoErrPost tid) $$ [] Hpl
  iintro %ret_place %ret_ty ⟨%halm, Hun, Htgt⟩
  isplitr; · ipureintro; exact halm
  isplitl [Hun]; · iexact Hun
  ihave Hfn := (lval_const_fnPointer κ γt γf (threadWP pc.env TermPost) NoErrPost tid self
      fnName fnPtrTy fnPtr hfn_ptr) $$ []
  · itrivial
  ihave Hfn' := LValWP_frame_r κ γt γf (threadWP pc.env TermPost) NoErrPost tid
    (E := ⊤) (F₁ := F) (F₂ := F) $$ [Hfn Htgt]
  · isplitl [Hfn]; · iexact Hfn
    iexact Htgt
  iapply (LValWP_wand κ γt γf (threadWP pc.env TermPost) NoErrPost tid) $$ [] Hfn'
  iintro %callee_val %_ ⟨%⟨hval, _⟩, Htgt'⟩
  isplitr; · ipureintro; exact hval
  iapply (LArgListWP_cons κ γt γf (threadWP pc.env TermPost) tid self
    (.ByValue (.AddrOf target_expr (.Raw mk))) [] _ _ BI.entails_refl)
  iapply (larg_byValue κ γt γf (threadWP pc.env TermPost) NoErrPost tid)
  iapply (lval_addrOf_raw κ γt γf (threadWP pc.env TermPost) NoErrPost tid self target_expr mk _ _ BI.entails_refl)
  iapply (LPlaceWP_wand κ γt γf (threadWP pc.env TermPost) NoErrPost tid) $$ [] Htgt'
  iintro %p %_ ⟨%callee_ret_ty,
    %⟨hinb, hmeta, hwf_fn, hloc_sz, hcc, hret_loc, hcompat, hlen_args, hargs_compat, hwf_raw⟩,
    Hpre, Hcont⟩
  isplitr
  · ipureintro; exact ⟨by simp [self], hinb, hmeta⟩
  ihave Hnil := (LArgListWP_nil κ γt γf (threadWP pc.env TermPost) tid (F := F) self) $$ []
  · itrivial
  iapply (LArgListWP_wand κ γt γf (threadWP pc.env TermPost) tid) $$ [Hpre Hcont] Hnil
  iintro %mvs %hmvs
  subst hmvs
  iexists callee_ret_ty
  isplitr
  · ipureintro
    refine ⟨hwf_fn, hloc_sz, hcc.symm, hret_loc, hcompat, by simpa using hlen_args, ?_⟩
    intro loc cval cty hmem
    have hpair : (loc, cval, cty) ∈ callee_fn.args.zip [(.Ptr p.ptr, .Ptr (.Raw mk))] := hmem
    rcases hargs_eq : callee_fn.args with _ | ⟨aloc, rest⟩
    · rw [hargs_eq] at hlen_args; simp at hlen_args
    · rw [hargs_eq] at hlen_args
      have hrest_nil : rest = [] := List.length_eq_zero_iff.mp (by simpa using hlen_args)
      subst hrest_nil
      rw [hargs_eq] at hpair hargs_compat
      simp only [List.zip_cons_cons, List.zip_nil_left, List.mem_singleton, Prod.mk.injEq] at hpair
      rcases hpair with ⟨rfl, rfl, rfl⟩
      rcases hargs_compat loc (by simp) with ⟨aty, haty, hca⟩
      exact ⟨aty, haty, hca, hwf_raw⟩
  isplitl []
  · unfold listSep
    isplitr
    · unfold val_valid ptr_valid PtrType.metaKind PtrType.safePointee
      isplitr; · ipureintro; exact hinb
      isplitr; · ipureintro; exact hmeta
      itrivial
    · unfold listSep; itrivial
  · isplitl [Hpre]; · iexact Hpre
    iexact Hcont

private theorem specMap_insertOnly_nil {K V : Type} [Ord K] (k : K) (v : V) :
    ((SpecMap.mk ([] : List (K × V))).insertOnly k v).entries = [(k, v)] := rfl

private theorem specMap_insertOnly_cons {K V : Type} [Ord K] (k : K) (v : V)
    (ek : K) (ev : V) (tl : List (K × V)) :
    ((SpecMap.mk ((ek, ev) :: tl)).insertOnly k v).entries =
      match compare k ek with
      | .lt => (k, v) :: (ek, ev) :: tl
      | .eq => (k, v) :: tl
      | .gt => (ek, ev) :: ((SpecMap.mk tl).insertOnly k v).entries := by
  unfold SpecMap.insertOnly SpecMap.insert
  dsimp only
  conv => lhs; arg 1; whnf
  cases compare k ek <;> rfl

private theorem specMap_remove_cons {K V : Type} [Ord K] (k : K)
    (ek : K) (ev : V) (tl : List (K × V)) :
    (SpecMap.mk ((ek, ev) :: tl)).remove k =
      match compare k ek with
      | .lt => (none, ⟨(ek, ev) :: tl⟩)
      | .eq => (some ev, ⟨tl⟩)
      | .gt =>
        let res := (SpecMap.mk tl).remove k
        (res.1, ⟨(ek, ev) :: res.2.entries⟩) := by
  unfold SpecMap.remove
  dsimp only
  conv => lhs; arg 1; arg 1; whnf
  conv => lhs; arg 2; arg 1; arg 1; whnf
  cases compare k ek <;> rfl

private theorem specMap_insertOnly_remove_of_get_none {K V : Type} [Ord K]
    [Std.OrientedOrd K] [Std.LawfulEqOrd K]
    (m : SpecMap K V) (k : K) (v : V) (hget : m.get k = none) :
    (m.insertOnly k v).remove k = (some v, m) := by
  have hmk : ∀ x : SpecMap K V, x = ⟨x.entries⟩ := fun ⟨_⟩ => rfl
  rcases m with ⟨xs⟩
  induction xs with
  | nil =>
    rw [hmk ((SpecMap.mk ([] : List (K × V))).insertOnly k v), specMap_insertOnly_nil,
      specMap_remove_cons]
    simp [Std.ReflCmp.compare_self]
  | cons hd tl ih =>
    rcases hd with ⟨ek, ev⟩
    simp only [SpecMap.get, List.find?] at hget
    have hins := specMap_insertOnly_cons k v ek ev tl
    cases hek : compare ek k with
    | eq => simp [hek] at hget
    | gt =>
      have hcmp : compare k ek = .lt := by
        have hs := Std.OrientedOrd.eq_swap (a := k) (b := ek)
        rw [hek] at hs; exact hs
      have hcons : (SpecMap.mk ((ek, ev) :: tl)).insertOnly k v =
          SpecMap.mk ((k, v) :: (ek, ev) :: tl) := by
        rw [hmk ((SpecMap.mk ((ek, ev) :: tl)).insertOnly k v), hins, hcmp]
      rw [hcons, specMap_remove_cons]
      simp [Std.ReflCmp.compare_self]
    | lt =>
      have hne : (compare ek k == .eq) = false := by simp [hek]
      simp only [hne] at hget
      have hcmp : compare k ek = .gt := by
        have hs := Std.OrientedOrd.eq_swap (a := k) (b := ek)
        rw [hek] at hs; exact hs
      have hcons : (SpecMap.mk ((ek, ev) :: tl)).insertOnly k v =
          SpecMap.mk ((ek, ev) :: ((SpecMap.mk tl).insertOnly k v).entries) := by
        rw [hmk ((SpecMap.mk ((ek, ev) :: tl)).insertOnly k v), hins, hcmp]
      rw [hcons, specMap_remove_cons, hcmp]
      dsimp only
      rw [ih hget]

omit [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF] [LLBCBaseGS GF] in
private theorem live_place_pts_uninit_cast_abi_symm (env : GlobalEnv (BasicMem T))
    (p : MrPlace) (dq : DFrac) (ty1 ty2 : Ty)
    (hcompat : checkAbiCompatibility ty1 ty2 = .ret true) :
    live_place_pts_uninit T env p dq ty2 ⊢@{IProp GF}
      live_place_pts_uninit T env p dq ty1 := by
  have ⟨hlay1, hlay2⟩ := checkAbiCompatibility_layout T ty1 ty2 hcompat
  unfold live_place_pts_uninit live_place_pts_raw
  iintro ⟨%bs, %id, %kind, %ba, %asz, %aal, %off, %sz, %al,
    ⟨%h1, %h2, %h3, %h4, %h5, %h6, %h7⟩, Hinfo, Hsl⟩
  iexists bs, id, kind, ba, asz, aal, off, sz, al
  isplitr [Hinfo Hsl]
  · ipureintro; exact ⟨h1, h2, h3, hlay1.trans h4, hlay2.trans h5, h6, h7⟩
  · iframe Hinfo Hsl

/-- Full 4-step composite `LCfgWP` rule for lowered precise `Drop` (`.Precise` `drop_in_place`):
    1. `StorageLive retLoc` (unit return temporary `retIdx` with `retPty`)
    2. `Call fnName .Rust [.ByValue (.AddrOf target_expr (.Raw mk))] (.Local retLoc) (some afterBb) ub`
    3. `StorageDead retLoc` (in `afterBb`)
    4. `Goto nextBb` (in `afterBb`). -/
theorem lcfg_drop_precise (hwide : Target.WidePtrWf T)
    (κ : InstCtx T GF pc sem) (γt : LLBCThreadId) (γf : GName) (TermPost : TerminationInfo → IProp GF)
    (tid : ThreadId) {F : CoPset} (exits : BbName → Thread (BasicMem T) → IProp GF)
    (callers : SpecList (StackFrame (BasicMem T))) (caller_fr : StackFrame (BasicMem T))
    (up : SpecList (ThinPointer (BasicProvenance Unit))) (blk afterBlk : BasicBlock)
    (retIdx : Nat) (retPty : PolyTyId) (retRty : ResolvedTy) {retSz : Size} {retAl : Align}
    (fnName : FnName) (fnPtrTy : Ty) (target_expr : PlaceExpr) (mk : PointerMetaKind)
    (afterBb nextBb : BbName) (ub : Option BbName) (specs : FnName → Option (LFnSpec GF))
    (callee_fn : Function) (spec : LFnSpec GF) (fnPtr : MrThinPtr) (P : IProp GF)
    (hres_ret : κ.resolvePoly? retPty false 64 = .ok retRty) (hlay_ret : retRty.ty.layout? T = some (.Sized retSz retAl))
    (hz_ret : retSz.bytesNat = 0) (hwf_ret : retRty.ty.Wf T pc.env.prog)
    (hfty_ret : caller_fr.func.locals.get ⟨mkName retIdx⟩ = some retRty.ty)
    (hget_ret : caller_fr.locals.get ⟨mkName retIdx⟩ = none)
    (hbb : caller_fr.func.blocks.get caller_fr.next_block = some blk)
    (hne_cur : (caller_fr.next_stmt == blk.statements.len) = false)
    (hstmt_live : blk.statements.indexAtM caller_fr.next_stmt = .ret (.StorageLive ⟨mkName retIdx⟩))
    (hlen_after_live : ((caller_fr.next_stmt + 1) == blk.statements.len) = true)
    (hterm_call : blk.terminator = .Call (.Constant (.FnPointer fnName) fnPtrTy) .Rust
        [.ByValue (.AddrOf target_expr (.Raw mk))] (.Local ⟨mkName retIdx⟩) (some afterBb) ub)
    (hbb_after : caller_fr.func.blocks.get afterBb = some afterBlk) (hblk_after_stmts : afterBlk.statements.len = 1)
    (hstmt_dead : afterBlk.statements.indexAtM 0 = .ret (.StorageDead ⟨mkName retIdx⟩))
    (hterm_goto : afterBlk.terminator = .Goto nextBb) (hfn_prog : pc.env.prog.functions.get fnName = some callee_fn)
    (hfn_spec : specs fnName = some spec) (hfn_ptr : pc.env.fn_ptrs.get fnName = some fnPtr)
    (hinj : ∀ name ptr', (name, ptr') ∈ pc.env.fn_ptrs.entries → ptr' = fnPtr → name = fnName)
    (hstep : P ⊢@{IProp GF}
      iprop(LAllFnSpecs pc TermPost specs ∗
        (∀ (id : AllocId) (ba : Address) (fr1 : StackFrame (BasicMem T)),
          iprop(⌜fr1 = { caller_fr with
              locals := caller_fr.locals.insertOnly ⟨mkName retIdx⟩
                { addr := ba, provenance := some (id, ()) }
              next_stmt := caller_fr.next_stmt + 1 } ∧
            0 < ba ∧ retAl.isAligned ba = true ∧
            SpecInt.inBounds (ba + retSz.bytes) .Unsigned (Target.ptrSize T) = true⌝ -∗
          LPlaceWP κ γt γf (threadWP pc.env TermPost) NoErrPost tid ⊤ F F
            { stack := callers ++ [fr1], state := .Enabled, unwind_payloads := up } target_expr
            (fun p _ => iprop(∃ callee_ret_ty,
              ⌜SpecInt.inBounds p.ptr.thin_pointer.addr .Unsigned (Target.ptrSize T) = true ∧
                (match mk, p.ptr.metadata with
                 | .None, none => True
                 | .ElementCount, some (.ElementCount num) => (IntType.usizeTy T).canRepresent num = true
                 | .VTablePointer trait_name, some (.VTablePointer vptr) =>
                   SpecInt.inBounds vptr.addr .Unsigned (Target.ptrSize T) = true ∧
                   ∃ vt, (pc.env.vtableFromPtr vptr).run = .ret (.ok vt) ∧ vt.trait_name = trait_name
                 | _, _ => False) ∧
                Function.Wf T callee_fn pc.env.prog ∧
                Function.localsValidSize T callee_fn = true ∧
                callee_fn.calling_convention = .Rust ∧
                callee_fn.locals.get callee_fn.ret = some callee_ret_ty ∧
                checkAbiCompatibility retRty.ty callee_ret_ty = .ret true ∧
                callee_fn.args.length = 1 ∧
                (∀ loc, loc ∈ callee_fn.args →
                  ∃ aty, callee_fn.locals.get loc = some aty ∧
                    checkAbiCompatibility (.Ptr (.Raw mk)) aty = .ret true) ∧
                (.Ptr (.Raw mk) : Ty).Wf T pc.env.prog⌝ ∗
              spec.Pre γt [(.Ptr p.ptr, .Ptr (.Raw mk))] ∗
              (∀ ret_val, spec.Post γt ret_val -∗
                LCfgWP κ γt γf TermPost tid F exits
                  { stack := callers ++ [{ (fr1.jumpToBlock afterBb).jumpToBlock nextBb with
                      locals := caller_fr.locals }]
                    state := .Enabled, unwind_payloads := up }))))))) :
    ▷ P ⊢@{IProp GF}
      LCfgWP κ γt γf TermPost tid F exits
        { stack := callers ++ [caller_fr], state := .Enabled, unwind_payloads := up } := by
  iintro HP
  iapply (LCfgWP_stmt κ γt γf TermPost tid exits callers caller_fr up blk (.StorageLive ⟨mkName retIdx⟩) hbb hne_cur hstmt_live)
  inext; icases hstep $$ HP with ⟨#Hall, Hcont⟩
  ihave Hsl := (lstmt_storageLive_fresh κ γt γf (threadWP pc.env TermPost) NoErrPost tid
    { stack := callers ++ [caller_fr], state := .Enabled, unwind_payloads := up }
    callers caller_fr retIdx retPty rfl hres_ret hlay_ret hwf_ret hfty_ret hget_ret) $$ []
  · itrivial
  iapply (LStmtWP_wand κ γt γf (threadWP pc.env TermPost) NoErrPost tid) $$ [Hcont] Hsl
  iintro %th1 ⟨%id, %ba, %⟨hba_pos, hba_al, hba_inb, hth1⟩, Hloc, Hown⟩; subst th1
  let locals1 := caller_fr.locals.insertOnly ⟨mkName retIdx⟩ { addr := ba, provenance := some (id, ()) }
  let fr1 : StackFrame (BasicMem T) := { caller_fr with locals := locals1, next_stmt := caller_fr.next_stmt + 1 }
  iexists callers, { caller_fr with locals := locals1 }; isplitl []; · ipureintro; exact ⟨rfl, rfl⟩
  ihave Hl := (lupd_loc_free_stack κ γt γf id retPty) $$ Hown
  iapply (LCfgWP_lupd κ γt γf TermPost tid) $$ Hl
  iintro ⟨%ba', %sz', %al', %rty', ⟨%hres', %hlay'⟩, Htok, Huninit⟩
  have hrty' : rty' = retRty := by rw [hres_ret] at hres'; cases hres'; rfl
  subst rty'
  have ⟨hsz', hal'⟩ : sz' = retSz ∧ al' = retAl := by rw [hlay_ret] at hlay'; cases hlay'; exact ⟨rfl, rfl⟩
  subst sz' al'
  have htok_unfold : stackSlotTok T id .Stack ba' retSz retAl ⊢@{IProp GF}
      alloc_info (T := T) id .Stack ba' retSz retAl ∗ stackSlotTok T id .Stack ba' retSz retAl := by
    unfold stackSlotTok; simp only [hz_ret, ↓reduceIte]; iintro ⟨#Hi, Ha⟩; isplitr; · iexact Hi
    · isplitr; · iexact Hi
      iexact Ha
  have instLocP : Persistent (PROP := IProp GF)
      (localPlace T { caller_fr with locals := locals1 } retIdx id ba retRty.ty retSz retAl) := by
    unfold localPlace; infer_instance
  have hloc_unfold : localPlace T { caller_fr with locals := locals1 } retIdx id ba retRty.ty retSz retAl ⊢@{IProp GF}
      alloc_info (T := T) id .Stack ba retSz retAl ∗
        localPlace T { caller_fr with locals := locals1 } retIdx id ba retRty.ty retSz retAl := by
    unfold localPlace; iintro ⟨%hp, #Hi⟩; isplitr; · iexact Hi
    · isplitl []; · ipureintro; exact hp
      iexact Hi
  icases htok_unfold $$ Htok with ⟨#Hia1, Htok⟩; icases hloc_unfold $$ Hloc with ⟨#Hia2, #Hloc⟩
  ihave ⟨%_, %hba_eq, %_, %_⟩ := alloc_info_agree (T := T) id .Stack .Stack ba' ba retSz retSz retAl retAl $$ Hia1 Hia2
  subst ba'
  let th1 : Thread (BasicMem T) := { stack := callers ++ [fr1], state := .Enabled, unwind_payloads := up }
  let Pcall : IProp GF := iprop(LAllFnSpecs pc TermPost specs ∗
    LPlaceWP κ γt γf (threadWP pc.env TermPost) NoErrPost tid ⊤ F F th1 (.Local ⟨mkName retIdx⟩)
      (fun ret_place ret_ty => iprop(⌜ret_place.aligned = true ∧ ret_place.ptr.metadata = none⌝ ∗
        live_place_pts_uninit T pc.env ret_place (.own 1) ret_ty ∗
        LPlaceWP κ γt γf (threadWP pc.env TermPost) NoErrPost tid ⊤ F F th1 target_expr
          (fun p _ => iprop(∃ callee_ret_ty,
            ⌜SpecInt.inBounds p.ptr.thin_pointer.addr .Unsigned (Target.ptrSize T) = true ∧
              (match mk, p.ptr.metadata with
               | .None, none => True
               | .ElementCount, some (.ElementCount num) => (IntType.usizeTy T).canRepresent num = true
               | .VTablePointer trait_name, some (.VTablePointer vptr) =>
                 SpecInt.inBounds vptr.addr .Unsigned (Target.ptrSize T) = true ∧
                 ∃ vt, (pc.env.vtableFromPtr vptr).run = .ret (.ok vt) ∧ vt.trait_name = trait_name
               | _, _ => False) ∧
              Function.Wf T callee_fn pc.env.prog ∧ Function.localsValidSize T callee_fn = true ∧
              callee_fn.calling_convention = .Rust ∧ callee_fn.locals.get callee_fn.ret = some callee_ret_ty ∧
              checkAbiCompatibility ret_ty callee_ret_ty = .ret true ∧ callee_fn.args.length = 1 ∧
              (∀ loc, loc ∈ callee_fn.args → ∃ aty, callee_fn.locals.get loc = some aty ∧
                checkAbiCompatibility (.Ptr (.Raw mk)) aty = .ret true) ∧ (.Ptr (.Raw mk) : Ty).Wf T pc.env.prog⌝ ∗
            spec.Pre γt [(.Ptr p.ptr, .Ptr (.Raw mk))] ∗
            (∀ ret_val caller_th', ⌜th1.jumpToBlock afterBb = .ret caller_th'⌝ -∗
              spec.Post γt ret_val -∗ live_place_pts T pc.env ret_place (.own 1) ret_val callee_ret_ty -∗
              LCfgWP κ γt γf TermPost tid F exits caller_th'))))))
  iapply (lcfg_drop_precise_call hwide κ γt γf TermPost tid (F := F) exits callers fr1 up
    blk fnName fnPtrTy target_expr mk (.Local ⟨mkName retIdx⟩) afterBb ub
    specs callee_fn spec fnPtr Pcall hbb hlen_after_live hterm_call hfn_prog hfn_spec hfn_ptr hinj BI.entails_refl)
  inext; isplitr; · iexact Hall
  ihave Htgt := Hcont $$ %id %ba %fr1 []
  · ipureintro; exact ⟨rfl, hba_pos, hba_al, hba_inb⟩
  have Hloc_fr1 : localPlace T { caller_fr with locals := locals1 } retIdx id ba retRty.ty retSz retAl ⊢@{IProp GF}
      localPlace T fr1 retIdx id ba retRty.ty retSz retAl := by unfold localPlace; exact BI.entails_refl
  ihave Hloc' := Hloc_fr1 $$ Hloc
  ihave Hlpl := lplace_local κ γt γf (threadWP pc.env TermPost) NoErrPost tid
    { stack := callers ++ [fr1], state := .Enabled, unwind_payloads := up } fr1
    retIdx id ba retRty.ty retSz retAl (by dsimp [Thread.curFrame, SpecList.last]; rw [List.getLast?_concat]; rfl)
    $$ Hloc'
  ihave Hboth := LPlaceWP_frame_r κ γt γf (threadWP pc.env TermPost) NoErrPost tid (E := ⊤) (F₁ := F) (F₂ := F)
    (R := iprop(live_place_pts_uninit T pc.env (stackPlace id ba) (.own 1) retRty.ty ∗
      stackSlotTok T id .Stack ba retSz retAl ∗
      LPlaceWP κ γt γf (threadWP pc.env TermPost) NoErrPost tid ⊤ F F
        { stack := callers ++ [fr1], state := .Enabled, unwind_payloads := up } target_expr _))
    $$ [Hlpl Huninit Htok Htgt]
  · isplitl [Hlpl]; · iexact Hlpl
    iframe Huninit Htok Htgt
  iapply (LPlaceWP_wand κ γt γf (threadWP pc.env TermPost) NoErrPost tid) $$ [] Hboth
  iintro %ret_place %ret_ty ⟨%⟨hrp, hretty⟩, Huninit', Htok', Htgt'⟩; subst hrp hretty
  isplitr; · ipureintro; exact ⟨rfl, rfl⟩
  isplitl [Huninit']; · iexact Huninit'
  iapply (LPlaceWP_wand κ γt γf (threadWP pc.env TermPost) NoErrPost tid) $$ [Htok'] Htgt'
  iintro %p %_ ⟨%callee_ret_ty, %hpure, Hpre, Hret_cfg⟩
  iexists callee_ret_ty; isplitr; · ipureintro; exact hpure
  isplitl [Hpre]; · iexact Hpre
  iintro %ret_val %caller_th' %hjmp Hpost Hpts_back
  rw [Thread.jumpToBlock_append_singleton] at hjmp; cases hjmp
  have ⟨_, _, _, _, _, _, hcompat, _, _, _⟩ := hpure
  ihave Huninit_back := live_place_pts_to_uninit pc.env (stackPlace id ba) (.own 1) ret_val callee_ret_ty $$ Hpts_back
  ihave Huninit_ret := live_place_pts_uninit_cast_abi_symm pc.env (stackPlace id ba) (.own 1)
    retRty.ty callee_ret_ty hcompat $$ Huninit_back
  ihave Hal := (lupd_loc_alloc_stack_zst κ γt γf retPty hres_ret hlay_ret hz_ret) $$ Htok' Huninit_ret
  iapply (LCfgWP_lupd κ γt γf TermPost tid) $$ Hal; iintro Hown_back
  have hne_after : ((fr1.jumpToBlock afterBb).next_stmt == afterBlk.statements.len) = false := by
    simp [StackFrame.jumpToBlock, hblk_after_stmts]
  have hdead_after : afterBlk.statements.indexAtM (fr1.jumpToBlock afterBb).next_stmt =
      .ret (.StorageDead ⟨mkName retIdx⟩) := by simpa [StackFrame.jumpToBlock] using hstmt_dead
  have hrem_dead : (fr1.jumpToBlock afterBb).locals.remove ⟨mkName retIdx⟩ =
      (some { addr := ba, provenance := some (id, ()) }, caller_fr.locals) := by
    simpa [StackFrame.jumpToBlock, fr1, locals1] using
      specMap_insertOnly_remove_of_get_none caller_fr.locals ⟨mkName retIdx⟩
        { addr := ba, provenance := some (id, ()) } hget_ret
  iapply (LCfgWP_stmt κ γt γf TermPost tid exits callers (fr1.jumpToBlock afterBb) up afterBlk
    (.StorageDead ⟨mkName retIdx⟩) hbb_after hne_after hdead_after)
  inext
  have Hloc_after : localPlace T { caller_fr with locals := locals1 } retIdx id ba retRty.ty retSz retAl ⊢@{IProp GF}
      localPlace T (fr1.jumpToBlock afterBb) retIdx id ba retRty.ty retSz retAl := by
    unfold localPlace; simp only [StackFrame.jumpToBlock]; exact BI.entails_refl
  ihave Hloc_after' := Hloc_after $$ Hloc
  ihave Hsd := lstmt_storageDead_uninit κ γt γf (threadWP pc.env TermPost) NoErrPost tid
    { stack := callers ++ [fr1.jumpToBlock afterBb], state := .Enabled, unwind_payloads := up }
    callers (fr1.jumpToBlock afterBb) retIdx retPty id ba
    { addr := ba, provenance := some (id, ()) } caller_fr.locals rfl hres_ret hrem_dead
    $$ Hloc_after' Hown_back
  iapply (LStmtWP_wand κ γt γf (threadWP pc.env TermPost) NoErrPost tid) $$ [Hpost Hret_cfg] Hsd
  iintro %th_dead %hth_dead; subst hth_dead
  iexists callers, { (fr1.jumpToBlock afterBb) with locals := caller_fr.locals }
  isplitl []; · ipureintro; exact ⟨rfl, rfl⟩
  let fr2 : StackFrame (BasicMem T) :=
    { func := fr1.func, locals := caller_fr.locals, stack_pop_action := fr1.stack_pop_action,
      next_block := afterBb, next_stmt := 0 + 1, extra := fr1.extra }
  have heq2 : (fr2.next_stmt == afterBlk.statements.len) = true := by simp [fr2, hblk_after_stmts]
  have hcfg2 := LCfgWP_goto κ γt γf TermPost tid (F := F) exits callers fr2 up afterBlk nextBb
    hbb_after heq2 hterm_goto
  dsimp only [StackFrame.jumpToBlock, fr2] at hcfg2 ⊢
  iapply hcfg2; inext; iapply Hret_cfg $$ Hpost

end VTableAndDropRules

/-! ## Section 4: Atomic Intrinsics & Memory Fences -/

section AtomicRules

variable {T : Type} [Target T] {hlc : HasLC} {GF : BundledGFunctors}
  [InvGS_gen hlc GF] [BasicMemGS T GF] [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF]
  [LLBCBaseGS GF] {pc : ProgCtx T} {sem : SemCtx T GF pc}

private theorem lcfg_atomic_lift_args (hwide : Target.WidePtrWf T)
    (κ : InstCtx T GF pc sem) (γt : LLBCThreadId) (γf : GName)
    (TermPost : TerminationInfo → IProp GF) (tid : ThreadId) {F : CoPset} (exits : BbName → Thread (BasicMem T) → IProp GF)
    (callers : SpecList (StackFrame (BasicMem T))) (fr : StackFrame (BasicMem T))
    (up : SpecList (ThinPointer (BasicProvenance Unit))) (blk : BasicBlock)
    (intrinsic : IntrinsicOp) (arguments : SpecList ValueExpr) (ret_expr : PlaceExpr) (nb : BbName)
    (ret_ty : Ty) (fixedArgs : SpecList (MrValue × Ty)) (hwf_ret : ret_ty.Wf T pc.env.prog)
    (hblk : fr.func.blocks.get fr.next_block = some blk) (heq : (fr.next_stmt == blk.statements.len) = true)
    (hterm : blk.terminator = .Intrinsic intrinsic arguments ret_expr (some nb)) (Q : MrPlace → IProp GF) (P : IProp GF)
    (hstep : P ⊢@{IProp GF}
      let self : Thread (BasicMem T) := { stack := callers ++ [fr], state := .Enabled, unwind_payloads := up }
      LPlaceWP κ γt γf (threadWP pc.env TermPost) NoErrPost tid ⊤ F F self ret_expr
        (fun ret_place dst_ty => iprop(⌜dst_ty = ret_ty⌝ ∗
          live_place_pts_uninit T pc.env ret_place (.own 1) ret_ty ∗
          LValTypedListWP κ γt γf (threadWP pc.env TermPost) NoErrPost tid ⊤ F F self arguments
            (fun evalArgs => iprop(⌜evalArgs = fixedArgs⌝ ∗ Q ret_place)))))
    (hwpi : ∀ ret_place,
      Q ret_place ⊢@{IProp GF}
        let self : Thread (BasicMem T) := { stack := callers ++ [fr], state := .Enabled, unwind_payloads := up }
        WPi (embedLangStep tid (self.evalIntrinsicLang pc.env intrinsic fixedArgs ret_ty).run) @>
          langH T (threadWP pc.env TermPost) NoErrPost; ⊤
          {{ fun (resVal, th3) => iprop(⌜th3 = self⌝ ∗ val_valid T pc.env resVal ret_ty ∗
            (live_place_pts T pc.env ret_place (.own 1) resVal ret_ty -∗
              LCfgWP κ γt γf TermPost tid F exits
                { stack := callers ++ [fr.jumpToBlock nb], state := .Enabled, unwind_payloads := up })) }}) :
    ▷ P ⊢@{IProp GF}
      LCfgWP κ γt γf TermPost tid F exits { stack := callers ++ [fr], state := .Enabled, unwind_payloads := up } := by
  let self : Thread (BasicMem T) := { stack := callers ++ [fr], state := .Enabled, unwind_payloads := up }
  refine lcfg_intrinsic_step hwide κ γt γf TermPost tid exits callers fr up blk
    intrinsic arguments ret_expr nb hblk heq hterm P ?_
  iintro HP
  ihave Hpl := hstep $$ HP
  iapply (LPlaceWP_wand κ γt γf (threadWP pc.env TermPost) NoErrPost tid) $$ [] Hpl
  iintro %ret_place %dst_ty ⟨%hdst, Hun, Hargs⟩
  subst hdst
  iapply (LValTypedListWP_wand κ γt γf (threadWP pc.env TermPost) NoErrPost tid) $$ [Hun] Hargs
  iintro %evalArgs ⟨%heargs, HQ⟩
  subst heargs
  ihave Hw := hwpi ret_place $$ HQ
  iapply wpi_wand $$ Hw
  iintro %res
  rcases res with ⟨resVal, th3⟩
  iintro ⟨%hth3, Hval, Hcont⟩
  subst th3
  iexists { stack := callers ++ [fr.jumpToBlock nb], state := .Enabled, unwind_payloads := up }
  isplitr; · ipureintro; exact ⟨hwf_ret, rfl, Thread.jumpToBlock_append_singleton callers fr .Enabled up nb⟩
  isplitl [Hval]; · iexact Hval
  isplitl [Hun]; · iexact Hun
  iexact Hcont

omit [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF] [LLBCBaseGS GF] in
private theorem live_pts_int_val_valid (env : GlobalEnv (BasicMem T))
    (p : MrPlace) (dq : DFrac) (n : Int) (int_ty : IntType) :
    live_place_pts T env p dq (.Int n) (.Int int_ty) ⊢@{IProp GF}
      val_valid T env (.Int n) (.Int int_ty) ∗ live_place_pts T env p dq (.Int n) (.Int int_ty) := by
  unfold live_place_pts
  iintro ⟨%bs, %hdec, Hraw, #Hv⟩
  isplitr; · iexact Hv
  iexists bs; isplitr; · ipureintro; exact hdec
  iframe Hraw Hv

omit [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF] [LLBCBaseGS GF] in
private theorem live_pts_nonSafePtr_val_valid (env : GlobalEnv (BasicMem T))
    (p : MrPlace) (dq : DFrac) (v : MrThinPtr) (pt : PtrType) (hsafe : pt.safePointee = none) :
    live_place_pts T env p dq (.Ptr (v.widen none)) (.Ptr pt) ⊢@{IProp GF}
      ⌜SpecInt.inBounds v.addr .Unsigned (Target.ptrSize T) = true⌝ ∗
      val_valid T env (.Ptr (v.widen none)) (.Ptr pt) ∗
      live_place_pts T env p dq (.Ptr (v.widen none)) (.Ptr pt) := by
  unfold live_place_pts
  iintro ⟨%bs, %hdec, Hraw, Hv⟩
  have hpers : Persistent (PROP := IProp GF) (val_valid T env (.Ptr (v.widen none)) (.Ptr pt)) := by
    unfold val_valid ptr_valid; dsimp only; rw [hsafe]
    cases pt <;> dsimp only <;> infer_instance
  have hinb_ext : val_valid T env (.Ptr (v.widen none)) (.Ptr pt) ⊢@{IProp GF}
      ⌜SpecInt.inBounds v.addr .Unsigned (Target.ptrSize T) = true⌝ := by
    unfold val_valid ptr_valid; dsimp only; rw [hsafe]
    iintro ⟨%hinb, _⟩; ipureintro; exact hinb
  icases Hv with ⟨#Hv⟩
  ihave %hinb := hinb_ext $$ Hv
  isplitr; · ipureintro; exact hinb
  isplitr; · iexact Hv
  iexists bs; isplitr; · ipureintro; exact hdec
  iframe Hraw; iexact Hv

omit [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF] [LLBCBaseGS GF] in
private theorem val_valid_unit (env : GlobalEnv (BasicMem T)) :
    (emp : IProp GF) ⊢@{IProp GF} val_valid T env unitValue MiniRust.unitTy := by
  iintro _
  unfold unitValue MiniRust.unitTy val_valid tuple_fields_valid
  isplitr; · ipureintro; rfl
  itrivial

/-- Atomic integer load rule in `LCfgWP`, supporting arbitrary mask opening `|={⊤, E}=>`. -/
theorem lcfg_atomic_load_int (hwide : Target.WidePtrWf T)
    (κ : InstCtx T GF pc sem) (γt : LLBCThreadId) (γf : GName)
    (TermPost : TerminationInfo → IProp GF) (tid : ThreadId) {F : CoPset} (exits : BbName → Thread (BasicMem T) → IProp GF)
    (callers : SpecList (StackFrame (BasicMem T))) (fr : StackFrame (BasicMem T))
    (up : SpecList (ThinPointer (BasicProvenance Unit))) (blk : BasicBlock)
    (arguments : SpecList ValueExpr) (ret_expr : PlaceExpr) (nb : BbName)
    (ptr : MrThinPtr) (ptrTy : Ty) (int_ty : IntType) (size : Size) (tyAlign atomicAlign : Align)
    (hwf_ret : (Ty.Int int_ty).Wf T pc.env.prog) (hlay : (Ty.Int int_ty).layout T = .ret (.Sized size tyAlign))
    (hab : Align.fromBytes size.bytes = some atomicAlign)
    (hmax : ¬size > Target.maxAtomicSize T) (hal : atomicAlign.isAligned ptr.addr = true)
    (hblk : fr.func.blocks.get fr.next_block = some blk) (heq : (fr.next_stmt == blk.statements.len) = true)
    (hterm : blk.terminator = .Intrinsic .AtomicLoad arguments ret_expr (some nb)) (P : IProp GF)
    (hstep : P ⊢@{IProp GF}
      let self : Thread (BasicMem T) := { stack := callers ++ [fr], state := .Enabled, unwind_payloads := up }
      LPlaceWP κ γt γf (threadWP pc.env TermPost) NoErrPost tid ⊤ F F self ret_expr
        (fun ret_place dst_ty => iprop(⌜dst_ty = .Int int_ty⌝ ∗
          live_place_pts_uninit T pc.env ret_place (.own 1) (.Int int_ty) ∗
          LValTypedListWP κ γt γf (threadWP pc.env TermPost) NoErrPost tid ⊤ F F self arguments
            (fun evalArgs => iprop(⌜evalArgs = [(.Ptr (ptr.widen none), ptrTy)]⌝ ∗
              (∃ E, |={⊤, E}=> ∃ dq oldVal,
                live_place_pts T pc.env { ptr := ptr.widen none, aligned := true } dq (.Int oldVal) (.Int int_ty) ∗
                (live_place_pts T pc.env { ptr := ptr.widen none, aligned := true } dq (.Int oldVal) (.Int int_ty) ={E, ⊤}=∗
                  (live_place_pts T pc.env ret_place (.own 1) (.Int oldVal) (.Int int_ty) -∗
                    LCfgWP κ γt γf TermPost tid F exits
                      { stack := callers ++ [fr.jumpToBlock nb], state := .Enabled, unwind_payloads := up })))))))) :
    ▷ P ⊢@{IProp GF}
      LCfgWP κ γt γf TermPost tid F exits { stack := callers ++ [fr], state := .Enabled, unwind_payloads := up } := by
  refine lcfg_atomic_lift_args hwide κ γt γf TermPost tid exits callers fr up blk
    .AtomicLoad arguments ret_expr nb (.Int int_ty) [(.Ptr (ptr.widen none), ptrTy)]
    hwf_ret hblk heq hterm _ P hstep fun ret_place => ?_
  iintro ⟨%E, Hopen⟩
  iapply (iwp_evalIntrinsic_atomicLoad_int_live (threadWP pc.env TermPost) NoErrPost tid
    { stack := callers ++ [fr], state := .Enabled, unwind_payloads := up }
    pc.env ptr ptrTy int_ty size tyAlign atomicAlign hlay hab hmax hal)
  iexists E; imod Hopen with ⟨%dq, %oldVal, Hpts, Hclose⟩
  icases live_pts_int_val_valid pc.env { ptr := ptr.widen none, aligned := true } dq oldVal int_ty $$ Hpts with ⟨#Hval, Hpts'⟩
  imodintro; iexists dq, oldVal; isplitl [Hpts']; · iexact Hpts'
  iintro Hpts''; ihave Hcont := Hclose $$ Hpts''; imod Hcont; imodintro
  isplitr; · ipureintro; rfl
  isplitr [Hcont]; · iexact Hval
  iexact Hcont

/-- Atomic boolean load rule in `LCfgWP` against `.Bool` `live_place_pts`. -/
theorem lcfg_atomic_load_bool (hwide : Target.WidePtrWf T)
    (κ : InstCtx T GF pc sem) (γt : LLBCThreadId) (γf : GName)
    (TermPost : TerminationInfo → IProp GF) (tid : ThreadId) {F : CoPset} (exits : BbName → Thread (BasicMem T) → IProp GF)
    (callers : SpecList (StackFrame (BasicMem T))) (fr : StackFrame (BasicMem T))
    (up : SpecList (ThinPointer (BasicProvenance Unit))) (blk : BasicBlock)
    (arguments : SpecList ValueExpr) (ret_expr : PlaceExpr) (nb : BbName) (ptr : MrThinPtr) (ptrTy : Ty)
    (hwf_ret : Ty.Bool.Wf T pc.env.prog) (hmax : ¬Size.fromBytesConst 1 > Target.maxAtomicSize T)
    (hblk : fr.func.blocks.get fr.next_block = some blk) (heq : (fr.next_stmt == blk.statements.len) = true)
    (hterm : blk.terminator = .Intrinsic .AtomicLoad arguments ret_expr (some nb)) (P : IProp GF)
    (hstep : P ⊢@{IProp GF}
      let self : Thread (BasicMem T) := { stack := callers ++ [fr], state := .Enabled, unwind_payloads := up }
      LPlaceWP κ γt γf (threadWP pc.env TermPost) NoErrPost tid ⊤ F F self ret_expr
        (fun ret_place dst_ty => iprop(⌜dst_ty = .Bool⌝ ∗
          live_place_pts_uninit T pc.env ret_place (.own 1) .Bool ∗
          LValTypedListWP κ γt γf (threadWP pc.env TermPost) NoErrPost tid ⊤ F F self arguments
            (fun evalArgs => iprop(⌜evalArgs = [(.Ptr (ptr.widen none), ptrTy)]⌝ ∗
              (∃ E, |={⊤, E}=> ∃ dq oldB,
                live_place_pts T pc.env { ptr := ptr.widen none, aligned := true } dq (.Bool oldB) .Bool ∗
                (live_place_pts T pc.env { ptr := ptr.widen none, aligned := true } dq (.Bool oldB) .Bool ={E, ⊤}=∗
                  (live_place_pts T pc.env ret_place (.own 1) (.Bool oldB) .Bool -∗
                    LCfgWP κ γt γf TermPost tid F exits
                      { stack := callers ++ [fr.jumpToBlock nb], state := .Enabled, unwind_payloads := up })))))))) :
    ▷ P ⊢@{IProp GF}
      LCfgWP κ γt γf TermPost tid F exits { stack := callers ++ [fr], state := .Enabled, unwind_payloads := up } := by
  refine lcfg_atomic_lift_args hwide κ γt γf TermPost tid exits callers fr up blk
    .AtomicLoad arguments ret_expr nb .Bool [(.Ptr (ptr.widen none), ptrTy)]
    hwf_ret hblk heq hterm _ P hstep fun ret_place => ?_
  iintro ⟨%E, Hopen⟩
  iapply (iwp_evalIntrinsic_atomicLoad_bool_live (threadWP pc.env TermPost) NoErrPost tid
    { stack := callers ++ [fr], state := .Enabled, unwind_payloads := up } pc.env ptr ptrTy hmax)
  iexists E; imod Hopen with ⟨%dq, %oldB, Hpts, Hclose⟩
  imodintro; iexists dq, oldB; isplitl [Hpts]; · iexact Hpts
  iintro Hpts'; ihave Hcont := Hclose $$ Hpts'; imod Hcont; imodintro
  isplitr; · ipureintro; rfl
  isplitr [Hcont]; · unfold val_valid; ipureintro; trivial
  iexact Hcont

/-- Atomic pointer load rule in `LCfgWP` for thin non-safe pointers. -/
theorem lcfg_atomic_load_ptr (hwide : Target.WidePtrWf T)
    (κ : InstCtx T GF pc sem) (γt : LLBCThreadId) (γf : GName)
    (TermPost : TerminationInfo → IProp GF) (tid : ThreadId) {F : CoPset} (exits : BbName → Thread (BasicMem T) → IProp GF)
    (callers : SpecList (StackFrame (BasicMem T))) (fr : StackFrame (BasicMem T))
    (up : SpecList (ThinPointer (BasicProvenance Unit))) (blk : BasicBlock)
    (arguments : SpecList ValueExpr) (ret_expr : PlaceExpr) (nb : BbName)
    (ptr : MrThinPtr) (ptrTy : Ty) (pt : PtrType) (atomicAlign : Align) (hwf_ret : (Ty.Ptr pt).Wf T pc.env.prog)
    (hmeta : pt.metaKind = .None) (hsafe : pt.safePointee = none)
    (hab : Align.fromBytes (Target.ptrSize T).bytes = some atomicAlign)
    (hmax : ¬Target.ptrSize T > Target.maxAtomicSize T) (hal : atomicAlign.isAligned ptr.addr = true)
    (hblk : fr.func.blocks.get fr.next_block = some blk) (heq : (fr.next_stmt == blk.statements.len) = true)
    (hterm : blk.terminator = .Intrinsic .AtomicLoad arguments ret_expr (some nb)) (P : IProp GF)
    (hstep : P ⊢@{IProp GF}
      let self : Thread (BasicMem T) := { stack := callers ++ [fr], state := .Enabled, unwind_payloads := up }
      LPlaceWP κ γt γf (threadWP pc.env TermPost) NoErrPost tid ⊤ F F self ret_expr
        (fun ret_place dst_ty => iprop(⌜dst_ty = .Ptr pt⌝ ∗
          live_place_pts_uninit T pc.env ret_place (.own 1) (.Ptr pt) ∗
          LValTypedListWP κ γt γf (threadWP pc.env TermPost) NoErrPost tid ⊤ F F self arguments
            (fun evalArgs => iprop(⌜evalArgs = [(.Ptr (ptr.widen none), ptrTy)]⌝ ∗
              (∃ E, |={⊤, E}=> ∃ dq valPtr,
                live_place_pts T pc.env { ptr := ptr.widen none, aligned := true } dq
                  (.Ptr (ThinPointer.widen valPtr none)) (.Ptr pt) ∗
                (live_place_pts T pc.env { ptr := ptr.widen none, aligned := true } dq
                    (.Ptr (ThinPointer.widen valPtr none)) (.Ptr pt) ={E, ⊤}=∗
                  (live_place_pts T pc.env ret_place (.own 1) (.Ptr (ThinPointer.widen valPtr none)) (.Ptr pt) -∗
                    LCfgWP κ γt γf TermPost tid F exits
                      { stack := callers ++ [fr.jumpToBlock nb], state := .Enabled, unwind_payloads := up })))))))) :
    ▷ P ⊢@{IProp GF}
      LCfgWP κ γt γf TermPost tid F exits { stack := callers ++ [fr], state := .Enabled, unwind_payloads := up } := by
  refine lcfg_atomic_lift_args hwide κ γt γf TermPost tid exits callers fr up blk
    .AtomicLoad arguments ret_expr nb (.Ptr pt) [(.Ptr (ptr.widen none), ptrTy)]
    hwf_ret hblk heq hterm _ P hstep fun ret_place => ?_
  iintro ⟨%E, Hopen⟩
  iapply (iwp_evalIntrinsic_atomicLoad_ptr_live (threadWP pc.env TermPost) NoErrPost tid
    { stack := callers ++ [fr], state := .Enabled, unwind_payloads := up }
    pc.env ptr ptrTy pt atomicAlign hmeta hsafe hab hmax hal)
  iexists E; imod Hopen with ⟨%dq, %valPtr, Hpts, Hclose⟩
  icases live_pts_nonSafePtr_val_valid pc.env { ptr := ptr.widen none, aligned := true } dq
      valPtr pt hsafe $$ Hpts with ⟨%_, Hval, Hpts'⟩
  imodintro; iexists dq, valPtr; isplitl [Hpts']; · iexact Hpts'
  iintro Hpts''; ihave Hcont := Hclose $$ Hpts''; imod Hcont; imodintro
  isplitr; · ipureintro; rfl
  isplitl [Hval]; · iexact Hval
  iexact Hcont

/-- Atomic integer store rule in `LCfgWP`. -/
theorem lcfg_atomic_store_int (hwide : Target.WidePtrWf T)
    (κ : InstCtx T GF pc sem) (γt : LLBCThreadId) (γf : GName)
    (TermPost : TerminationInfo → IProp GF) (tid : ThreadId) {F : CoPset} (exits : BbName → Thread (BasicMem T) → IProp GF)
    (callers : SpecList (StackFrame (BasicMem T))) (fr : StackFrame (BasicMem T))
    (up : SpecList (ThinPointer (BasicProvenance Unit))) (blk : BasicBlock)
    (arguments : SpecList ValueExpr) (ret_expr : PlaceExpr) (nb : BbName)
    (ptr : MrThinPtr) (ptrTy : Ty) (val : Int) (int_ty : IntType) (size : Size) (tyAlign atomicAlign : Align)
    (hwf_unit : MiniRust.unitTy.Wf T pc.env.prog) (hlay : (Ty.Int int_ty).layout T = .ret (.Sized size tyAlign))
    (hab : Align.fromBytes size.bytes = some atomicAlign)
    (hmax : ¬size > Target.maxAtomicSize T) (hal : atomicAlign.isAligned ptr.addr = true)
    (hrep : int_ty.canRepresent val = true) (hblk : fr.func.blocks.get fr.next_block = some blk)
    (heq : (fr.next_stmt == blk.statements.len) = true)
    (hterm : blk.terminator = .Intrinsic .AtomicStore arguments ret_expr (some nb)) (P : IProp GF)
    (hstep : P ⊢@{IProp GF}
      let self : Thread (BasicMem T) := { stack := callers ++ [fr], state := .Enabled, unwind_payloads := up }
      LPlaceWP κ γt γf (threadWP pc.env TermPost) NoErrPost tid ⊤ F F self ret_expr
        (fun ret_place dst_ty => iprop(⌜dst_ty = MiniRust.unitTy⌝ ∗
          live_place_pts_uninit T pc.env ret_place (.own 1) MiniRust.unitTy ∗
          LValTypedListWP κ γt γf (threadWP pc.env TermPost) NoErrPost tid ⊤ F F self arguments
            (fun evalArgs => iprop(⌜evalArgs = [(.Ptr (ptr.widen none), ptrTy), (.Int val, .Int int_ty)]⌝ ∗
              (∃ E, |={⊤, E}=> ∃ oldVal,
                live_place_pts T pc.env { ptr := ptr.widen none, aligned := true } (.own 1) oldVal (.Int int_ty) ∗
                (live_place_pts T pc.env { ptr := ptr.widen none, aligned := true } (.own 1) (.Int val) (.Int int_ty) ={E, ⊤}=∗
                  (live_place_pts T pc.env ret_place (.own 1) unitValue MiniRust.unitTy -∗
                    LCfgWP κ γt γf TermPost tid F exits
                      { stack := callers ++ [fr.jumpToBlock nb], state := .Enabled, unwind_payloads := up })))))))) :
    ▷ P ⊢@{IProp GF}
      LCfgWP κ γt γf TermPost tid F exits { stack := callers ++ [fr], state := .Enabled, unwind_payloads := up } := by
  refine lcfg_atomic_lift_args hwide κ γt γf TermPost tid exits callers fr up blk
    .AtomicStore arguments ret_expr nb MiniRust.unitTy [(.Ptr (ptr.widen none), ptrTy), (.Int val, .Int int_ty)]
    hwf_unit hblk heq hterm _ P hstep fun ret_place => ?_
  iintro ⟨%E, Hopen⟩
  iapply (iwp_evalIntrinsic_atomicStore_int_live (threadWP pc.env TermPost) NoErrPost tid
    { stack := callers ++ [fr], state := .Enabled, unwind_payloads := up }
    pc.env ptr ptrTy val int_ty size tyAlign atomicAlign hlay hab hmax hal hrep)
  iexists E; imod Hopen with ⟨%oldVal, Hpts, Hclose⟩
  imodintro; iexists oldVal; isplitl [Hpts]; · iexact Hpts
  iintro Hpts'; ihave Hcont := Hclose $$ Hpts'; imod Hcont; imodintro
  isplitr; · ipureintro; rfl
  isplitr [Hcont]; · iapply val_valid_unit; itrivial
  iexact Hcont

/-- Atomic boolean store rule in `LCfgWP` against `.Bool` `live_place_pts`. -/
theorem lcfg_atomic_store_bool (hwide : Target.WidePtrWf T)
    (κ : InstCtx T GF pc sem) (γt : LLBCThreadId) (γf : GName)
    (TermPost : TerminationInfo → IProp GF) (tid : ThreadId) {F : CoPset} (exits : BbName → Thread (BasicMem T) → IProp GF)
    (callers : SpecList (StackFrame (BasicMem T))) (fr : StackFrame (BasicMem T))
    (up : SpecList (ThinPointer (BasicProvenance Unit))) (blk : BasicBlock)
    (arguments : SpecList ValueExpr) (ret_expr : PlaceExpr) (nb : BbName) (ptr : MrThinPtr) (ptrTy : Ty) (b : Bool)
    (hwf_unit : MiniRust.unitTy.Wf T pc.env.prog) (hmax : ¬Size.fromBytesConst 1 > Target.maxAtomicSize T)
    (hblk : fr.func.blocks.get fr.next_block = some blk) (heq : (fr.next_stmt == blk.statements.len) = true)
    (hterm : blk.terminator = .Intrinsic .AtomicStore arguments ret_expr (some nb)) (P : IProp GF)
    (hstep : P ⊢@{IProp GF}
      let self : Thread (BasicMem T) := { stack := callers ++ [fr], state := .Enabled, unwind_payloads := up }
      LPlaceWP κ γt γf (threadWP pc.env TermPost) NoErrPost tid ⊤ F F self ret_expr
        (fun ret_place dst_ty => iprop(⌜dst_ty = MiniRust.unitTy⌝ ∗
          live_place_pts_uninit T pc.env ret_place (.own 1) MiniRust.unitTy ∗
          LValTypedListWP κ γt γf (threadWP pc.env TermPost) NoErrPost tid ⊤ F F self arguments
            (fun evalArgs => iprop(⌜evalArgs = [(.Ptr (ptr.widen none), ptrTy), (.Bool b, .Bool)]⌝ ∗
              (∃ E, |={⊤, E}=> ∃ oldVal,
                live_place_pts T pc.env { ptr := ptr.widen none, aligned := true } (.own 1) oldVal .Bool ∗
                (live_place_pts T pc.env { ptr := ptr.widen none, aligned := true } (.own 1) (.Bool b) .Bool ={E, ⊤}=∗
                  (live_place_pts T pc.env ret_place (.own 1) unitValue MiniRust.unitTy -∗
                    LCfgWP κ γt γf TermPost tid F exits
                      { stack := callers ++ [fr.jumpToBlock nb], state := .Enabled, unwind_payloads := up })))))))) :
    ▷ P ⊢@{IProp GF}
      LCfgWP κ γt γf TermPost tid F exits { stack := callers ++ [fr], state := .Enabled, unwind_payloads := up } := by
  refine lcfg_atomic_lift_args hwide κ γt γf TermPost tid exits callers fr up blk
    .AtomicStore arguments ret_expr nb MiniRust.unitTy
    [(.Ptr (ptr.widen none), ptrTy), (.Bool b, .Bool)]
    hwf_unit hblk heq hterm _ P hstep fun ret_place => ?_
  iintro ⟨%E, Hopen⟩
  iapply (iwp_evalIntrinsic_atomicStore_bool_live (threadWP pc.env TermPost) NoErrPost tid
    { stack := callers ++ [fr], state := .Enabled, unwind_payloads := up } pc.env ptr ptrTy b hmax)
  iexists E; imod Hopen with ⟨%oldVal, Hpts, Hclose⟩
  imodintro; iexists oldVal; isplitl [Hpts]; · iexact Hpts
  iintro Hpts'; ihave Hcont := Hclose $$ Hpts'; imod Hcont; imodintro
  isplitr; · ipureintro; rfl
  isplitr [Hcont]; · iapply val_valid_unit; itrivial
  iexact Hcont

/-- Atomic thin-pointer store rule in `LCfgWP`. -/
theorem lcfg_atomic_store_ptr (hwide : Target.WidePtrWf T)
    (κ : InstCtx T GF pc sem) (γt : LLBCThreadId) (γf : GName)
    (TermPost : TerminationInfo → IProp GF) (tid : ThreadId) {F : CoPset} (exits : BbName → Thread (BasicMem T) → IProp GF)
    (callers : SpecList (StackFrame (BasicMem T))) (fr : StackFrame (BasicMem T))
    (up : SpecList (ThinPointer (BasicProvenance Unit))) (blk : BasicBlock)
    (arguments : SpecList ValueExpr) (ret_expr : PlaceExpr) (nb : BbName)
    (ptr : MrThinPtr) (ptrTy : Ty) (valPtr : MrThinPtr) (pt : PtrType) (atomicAlign : Align)
    (hwf_unit : MiniRust.unitTy.Wf T pc.env.prog) (hmeta : pt.metaKind = .None)
    (hab : Align.fromBytes (Target.ptrSize T).bytes = some atomicAlign)
    (hmax : ¬Target.ptrSize T > Target.maxAtomicSize T) (hal : atomicAlign.isAligned ptr.addr = true)
    (hblk : fr.func.blocks.get fr.next_block = some blk) (heq : (fr.next_stmt == blk.statements.len) = true)
    (hterm : blk.terminator = .Intrinsic .AtomicStore arguments ret_expr (some nb)) (P : IProp GF)
    (hstep : P ⊢@{IProp GF}
      let self : Thread (BasicMem T) := { stack := callers ++ [fr], state := .Enabled, unwind_payloads := up }
      LPlaceWP κ γt γf (threadWP pc.env TermPost) NoErrPost tid ⊤ F F self ret_expr
        (fun ret_place dst_ty => iprop(⌜dst_ty = MiniRust.unitTy⌝ ∗
          live_place_pts_uninit T pc.env ret_place (.own 1) MiniRust.unitTy ∗
          LValTypedListWP κ γt γf (threadWP pc.env TermPost) NoErrPost tid ⊤ F F self arguments
            (fun evalArgs => iprop(⌜evalArgs = [(.Ptr (ptr.widen none), ptrTy), (.Ptr (valPtr.widen none), .Ptr pt)]⌝ ∗
              ptr_valid T pc.env (valPtr.widen none) pt ∗
              (∃ E, |={⊤, E}=> ∃ oldVal,
                live_place_pts T pc.env { ptr := ptr.widen none, aligned := true } (.own 1) oldVal (.Ptr pt) ∗
                (live_place_pts T pc.env { ptr := ptr.widen none, aligned := true } (.own 1)
                    (.Ptr (valPtr.widen none)) (.Ptr pt) ={E, ⊤}=∗
                  (live_place_pts T pc.env ret_place (.own 1) unitValue MiniRust.unitTy -∗
                    LCfgWP κ γt γf TermPost tid F exits
                      { stack := callers ++ [fr.jumpToBlock nb], state := .Enabled, unwind_payloads := up })))))))) :
    ▷ P ⊢@{IProp GF}
      LCfgWP κ γt γf TermPost tid F exits { stack := callers ++ [fr], state := .Enabled, unwind_payloads := up } := by
  refine lcfg_atomic_lift_args hwide κ γt γf TermPost tid exits callers fr up blk
    .AtomicStore arguments ret_expr nb MiniRust.unitTy
    [(.Ptr (ptr.widen none), ptrTy), (.Ptr (valPtr.widen none), .Ptr pt)]
    hwf_unit hblk heq hterm _ P hstep fun ret_place => ?_
  iintro ⟨Hpv, %E, Hopen⟩
  iapply (iwp_evalIntrinsic_atomicStore_ptr_live (threadWP pc.env TermPost) NoErrPost tid
    { stack := callers ++ [fr], state := .Enabled, unwind_payloads := up }
    pc.env ptr ptrTy valPtr pt atomicAlign hmeta hab hmax hal)
  isplitl [Hpv]; · iexact Hpv
  iexists E; imod Hopen with ⟨%oldVal, Hpts, Hclose⟩
  imodintro; iexists oldVal; isplitl [Hpts]; · iexact Hpts
  iintro Hpts'; ihave Hcont := Hclose $$ Hpts'; imod Hcont; imodintro
  isplitr; · ipureintro; rfl
  isplitr [Hcont]; · iapply val_valid_unit; itrivial
  iexact Hcont

/-- Atomic fetch-and-op RMW rule in `LCfgWP`. -/
theorem lcfg_atomic_rmw (hwide : Target.WidePtrWf T)
    (κ : InstCtx T GF pc sem) (γt : LLBCThreadId) (γf : GName)
    (TermPost : TerminationInfo → IProp GF) (tid : ThreadId) {F : CoPset} (exits : BbName → Thread (BasicMem T) → IProp GF)
    (callers : SpecList (StackFrame (BasicMem T))) (fr : StackFrame (BasicMem T))
    (up : SpecList (ThinPointer (BasicProvenance Unit))) (blk : BasicBlock)
    (op : IntBinOp) (arguments : SpecList ValueExpr) (ret_expr : PlaceExpr) (nb : BbName)
    (ptr : MrThinPtr) (ptrTy : Ty) (int_ty : IntType) (deltaVal : Int) (size : Size) (tyAlign atomicAlign : Align)
    (hwf_ret : (Ty.Int int_ty).Wf T pc.env.prog) (hlay : (Ty.Int int_ty).layout T = .ret (.Sized size tyAlign))
    (hab : Align.fromBytes size.bytes = some atomicAlign)
    (hmax : ¬size > Target.maxAtomicSize T) (hal : atomicAlign.isAligned ptr.addr = true)
    (hblk : fr.func.blocks.get fr.next_block = some blk) (heq : (fr.next_stmt == blk.statements.len) = true)
    (hterm : blk.terminator = .Intrinsic (.AtomicFetchAndOp op) arguments ret_expr (some nb)) (P : IProp GF)
    (hstep : P ⊢@{IProp GF}
      let self : Thread (BasicMem T) := { stack := callers ++ [fr], state := .Enabled, unwind_payloads := up }
      LPlaceWP κ γt γf (threadWP pc.env TermPost) NoErrPost tid ⊤ F F self ret_expr
        (fun ret_place dst_ty => iprop(⌜dst_ty = .Int int_ty⌝ ∗
          live_place_pts_uninit T pc.env ret_place (.own 1) (.Int int_ty) ∗
          LValTypedListWP κ γt γf (threadWP pc.env TermPost) NoErrPost tid ⊤ F F self arguments
            (fun evalArgs => iprop(⌜evalArgs = [(.Ptr (ptr.widen none), ptrTy), (.Int deltaVal, .Int int_ty)]⌝ ∗
              (∃ E, |={⊤, E}=> ∃ oldVal newVal,
                ⌜GlobalEnv.evalIntBinOp op oldVal deltaVal int_ty = .ret (.ok newVal) ∧
                  int_ty.canRepresent newVal = true⌝ ∗
                live_place_pts T pc.env { ptr := ptr.widen none, aligned := true } (.own 1) (.Int oldVal) (.Int int_ty) ∗
                (live_place_pts T pc.env { ptr := ptr.widen none, aligned := true } (.own 1) (.Int newVal) (.Int int_ty) ={E, ⊤}=∗
                  (live_place_pts T pc.env ret_place (.own 1) (.Int oldVal) (.Int int_ty) -∗
                    LCfgWP κ γt γf TermPost tid F exits
                      { stack := callers ++ [fr.jumpToBlock nb], state := .Enabled, unwind_payloads := up })))))))) :
    ▷ P ⊢@{IProp GF}
      LCfgWP κ γt γf TermPost tid F exits { stack := callers ++ [fr], state := .Enabled, unwind_payloads := up } := by
  refine lcfg_atomic_lift_args hwide κ γt γf TermPost tid exits callers fr up blk
    (.AtomicFetchAndOp op) arguments ret_expr nb (.Int int_ty)
    [(.Ptr (ptr.widen none), ptrTy), (.Int deltaVal, .Int int_ty)]
    hwf_ret hblk heq hterm _ P hstep fun ret_place => ?_
  iintro ⟨%E, Hopen⟩
  iapply (iwp_evalIntrinsic_atomicFetchAndOp_live (threadWP pc.env TermPost) NoErrPost tid
    { stack := callers ++ [fr], state := .Enabled, unwind_payloads := up }
    pc.env op ptr ptrTy int_ty deltaVal size tyAlign atomicAlign hlay hab hmax hal)
  iexists E; imod Hopen with ⟨%oldVal, %newVal, %hop, Hpts, Hclose⟩
  icases live_pts_int_val_valid pc.env { ptr := ptr.widen none, aligned := true } (.own 1) oldVal int_ty $$ Hpts with ⟨#Hval, Hpts'⟩
  imodintro; iexists oldVal, newVal; isplitr; · ipureintro; exact hop
  isplitl [Hpts']; · iexact Hpts'
  iintro Hpts''; ihave Hcont := Hclose $$ Hpts''; imod Hcont; imodintro
  isplitr; · ipureintro; rfl
  isplitr [Hcont]; · iexact Hval
  iexact Hcont

/-- Atomic `fetch_add` specialization in `LCfgWP`. -/
theorem lcfg_atomic_fetch_add (hwide : Target.WidePtrWf T)
    (κ : InstCtx T GF pc sem) (γt : LLBCThreadId) (γf : GName)
    (TermPost : TerminationInfo → IProp GF) (tid : ThreadId) {F : CoPset} (exits : BbName → Thread (BasicMem T) → IProp GF)
    (callers : SpecList (StackFrame (BasicMem T))) (fr : StackFrame (BasicMem T))
    (up : SpecList (ThinPointer (BasicProvenance Unit))) (blk : BasicBlock)
    (arguments : SpecList ValueExpr) (ret_expr : PlaceExpr) (nb : BbName)
    (ptr : MrThinPtr) (ptrTy : Ty) (int_ty : IntType) (deltaVal : Int) (size : Size) (tyAlign atomicAlign : Align)
    (hwf_ret : (Ty.Int int_ty).Wf T pc.env.prog) (hlay : (Ty.Int int_ty).layout T = .ret (.Sized size tyAlign))
    (hab : Align.fromBytes size.bytes = some atomicAlign)
    (hmax : ¬size > Target.maxAtomicSize T) (hal : atomicAlign.isAligned ptr.addr = true)
    (hblk : fr.func.blocks.get fr.next_block = some blk) (heq : (fr.next_stmt == blk.statements.len) = true)
    (hterm : blk.terminator = .Intrinsic (.AtomicFetchAndOp .Add) arguments ret_expr (some nb)) (P : IProp GF)
    (hstep : P ⊢@{IProp GF}
      let self : Thread (BasicMem T) := { stack := callers ++ [fr], state := .Enabled, unwind_payloads := up }
      LPlaceWP κ γt γf (threadWP pc.env TermPost) NoErrPost tid ⊤ F F self ret_expr
        (fun ret_place dst_ty => iprop(⌜dst_ty = .Int int_ty⌝ ∗
          live_place_pts_uninit T pc.env ret_place (.own 1) (.Int int_ty) ∗
          LValTypedListWP κ γt γf (threadWP pc.env TermPost) NoErrPost tid ⊤ F F self arguments
            (fun evalArgs => iprop(⌜evalArgs = [(.Ptr (ptr.widen none), ptrTy), (.Int deltaVal, .Int int_ty)]⌝ ∗
              (∃ E, |={⊤, E}=> ∃ oldVal,
                ⌜int_ty.canRepresent (oldVal + deltaVal) = true⌝ ∗
                live_place_pts T pc.env { ptr := ptr.widen none, aligned := true } (.own 1) (.Int oldVal) (.Int int_ty) ∗
                (live_place_pts T pc.env { ptr := ptr.widen none, aligned := true } (.own 1)
                    (.Int (oldVal + deltaVal)) (.Int int_ty) ={E, ⊤}=∗
                  (live_place_pts T pc.env ret_place (.own 1) (.Int oldVal) (.Int int_ty) -∗
                    LCfgWP κ γt γf TermPost tid F exits
                      { stack := callers ++ [fr.jumpToBlock nb], state := .Enabled, unwind_payloads := up })))))))) :
    ▷ P ⊢@{IProp GF}
      LCfgWP κ γt γf TermPost tid F exits { stack := callers ++ [fr], state := .Enabled, unwind_payloads := up } := by
  refine lcfg_atomic_lift_args hwide κ γt γf TermPost tid exits callers fr up blk
    (.AtomicFetchAndOp .Add) arguments ret_expr nb (.Int int_ty)
    [(.Ptr (ptr.widen none), ptrTy), (.Int deltaVal, .Int int_ty)]
    hwf_ret hblk heq hterm _ P hstep fun ret_place => ?_
  iintro ⟨%E, Hopen⟩
  iapply (iwp_evalIntrinsic_atomicFetchAdd_live (threadWP pc.env TermPost) NoErrPost tid
    { stack := callers ++ [fr], state := .Enabled, unwind_payloads := up }
    pc.env ptr ptrTy int_ty deltaVal size tyAlign atomicAlign hlay hab hmax hal)
  iexists E; imod Hopen with ⟨%oldVal, %hrep, Hpts, Hclose⟩
  icases live_pts_int_val_valid pc.env { ptr := ptr.widen none, aligned := true } (.own 1) oldVal int_ty $$ Hpts with ⟨#Hval, Hpts'⟩
  imodintro; iexists oldVal; isplitr; · ipureintro; exact hrep
  isplitl [Hpts']; · iexact Hpts'
  iintro Hpts''; ihave Hcont := Hclose $$ Hpts''; imod Hcont; imodintro
  isplitr; · ipureintro; rfl
  isplitr [Hcont]; · iexact Hval
  iexact Hcont

/-- Atomic `fetch_sub` specialization in `LCfgWP`. -/
theorem lcfg_atomic_fetch_sub (hwide : Target.WidePtrWf T)
    (κ : InstCtx T GF pc sem) (γt : LLBCThreadId) (γf : GName)
    (TermPost : TerminationInfo → IProp GF) (tid : ThreadId) {F : CoPset} (exits : BbName → Thread (BasicMem T) → IProp GF)
    (callers : SpecList (StackFrame (BasicMem T))) (fr : StackFrame (BasicMem T))
    (up : SpecList (ThinPointer (BasicProvenance Unit))) (blk : BasicBlock)
    (arguments : SpecList ValueExpr) (ret_expr : PlaceExpr) (nb : BbName)
    (ptr : MrThinPtr) (ptrTy : Ty) (int_ty : IntType) (deltaVal : Int) (size : Size) (tyAlign atomicAlign : Align)
    (hwf_ret : (Ty.Int int_ty).Wf T pc.env.prog) (hlay : (Ty.Int int_ty).layout T = .ret (.Sized size tyAlign))
    (hab : Align.fromBytes size.bytes = some atomicAlign)
    (hmax : ¬size > Target.maxAtomicSize T) (hal : atomicAlign.isAligned ptr.addr = true)
    (hblk : fr.func.blocks.get fr.next_block = some blk) (heq : (fr.next_stmt == blk.statements.len) = true)
    (hterm : blk.terminator = .Intrinsic (.AtomicFetchAndOp .Sub) arguments ret_expr (some nb)) (P : IProp GF)
    (hstep : P ⊢@{IProp GF}
      let self : Thread (BasicMem T) := { stack := callers ++ [fr], state := .Enabled, unwind_payloads := up }
      LPlaceWP κ γt γf (threadWP pc.env TermPost) NoErrPost tid ⊤ F F self ret_expr
        (fun ret_place dst_ty => iprop(⌜dst_ty = .Int int_ty⌝ ∗
          live_place_pts_uninit T pc.env ret_place (.own 1) (.Int int_ty) ∗
          LValTypedListWP κ γt γf (threadWP pc.env TermPost) NoErrPost tid ⊤ F F self arguments
            (fun evalArgs => iprop(⌜evalArgs = [(.Ptr (ptr.widen none), ptrTy), (.Int deltaVal, .Int int_ty)]⌝ ∗
              (∃ E, |={⊤, E}=> ∃ oldVal,
                ⌜int_ty.canRepresent (oldVal - deltaVal) = true⌝ ∗
                live_place_pts T pc.env { ptr := ptr.widen none, aligned := true } (.own 1) (.Int oldVal) (.Int int_ty) ∗
                (live_place_pts T pc.env { ptr := ptr.widen none, aligned := true } (.own 1)
                    (.Int (oldVal - deltaVal)) (.Int int_ty) ={E, ⊤}=∗
                  (live_place_pts T pc.env ret_place (.own 1) (.Int oldVal) (.Int int_ty) -∗
                    LCfgWP κ γt γf TermPost tid F exits
                      { stack := callers ++ [fr.jumpToBlock nb], state := .Enabled, unwind_payloads := up })))))))) :
    ▷ P ⊢@{IProp GF}
      LCfgWP κ γt γf TermPost tid F exits { stack := callers ++ [fr], state := .Enabled, unwind_payloads := up } := by
  refine lcfg_atomic_lift_args hwide κ γt γf TermPost tid exits callers fr up blk
    (.AtomicFetchAndOp .Sub) arguments ret_expr nb (.Int int_ty)
    [(.Ptr (ptr.widen none), ptrTy), (.Int deltaVal, .Int int_ty)]
    hwf_ret hblk heq hterm _ P hstep fun ret_place => ?_
  iintro ⟨%E, Hopen⟩
  iapply (iwp_evalIntrinsic_atomicFetchSub_live (threadWP pc.env TermPost) NoErrPost tid
    { stack := callers ++ [fr], state := .Enabled, unwind_payloads := up }
    pc.env ptr ptrTy int_ty deltaVal size tyAlign atomicAlign hlay hab hmax hal)
  iexists E; imod Hopen with ⟨%oldVal, %hrep, Hpts, Hclose⟩
  icases live_pts_int_val_valid pc.env { ptr := ptr.widen none, aligned := true } (.own 1) oldVal int_ty $$ Hpts with ⟨#Hval, Hpts'⟩
  imodintro; iexists oldVal; isplitr; · ipureintro; exact hrep
  isplitl [Hpts']; · iexact Hpts'
  iintro Hpts''; ihave Hcont := Hclose $$ Hpts''; imod Hcont; imodintro
  isplitr; · ipureintro; rfl
  isplitr [Hcont]; · iexact Hval
  iexact Hcont

/-- Atomic integer compare-exchange rule in `LCfgWP`, supporting fractional reads on CAS failure. -/
theorem lcfg_atomic_cas (hwide : Target.WidePtrWf T)
    (κ : InstCtx T GF pc sem) (γt : LLBCThreadId) (γf : GName)
    (TermPost : TerminationInfo → IProp GF) (tid : ThreadId) {F : CoPset} (exits : BbName → Thread (BasicMem T) → IProp GF)
    (callers : SpecList (StackFrame (BasicMem T))) (fr : StackFrame (BasicMem T))
    (up : SpecList (ThinPointer (BasicProvenance Unit))) (blk : BasicBlock)
    (arguments : SpecList ValueExpr) (ret_expr : PlaceExpr) (nb : BbName)
    (ptr : MrThinPtr) (ptrTy : Ty) (int_ty : IntType) (currVal nextVal : Int) (size : Size) (tyAlign atomicAlign : Align)
    (hwf_ret : (Ty.Int int_ty).Wf T pc.env.prog) (hlay : (Ty.Int int_ty).layout T = .ret (.Sized size tyAlign))
    (hab : Align.fromBytes size.bytes = some atomicAlign)
    (hmax : ¬size > Target.maxAtomicSize T) (hal : atomicAlign.isAligned ptr.addr = true)
    (hnext_rep : int_ty.canRepresent nextVal = true) (hblk : fr.func.blocks.get fr.next_block = some blk)
    (heq : (fr.next_stmt == blk.statements.len) = true)
    (hterm : blk.terminator = .Intrinsic .AtomicCompareExchange arguments ret_expr (some nb)) (P : IProp GF)
    (hstep : P ⊢@{IProp GF}
      let self : Thread (BasicMem T) := { stack := callers ++ [fr], state := .Enabled, unwind_payloads := up }
      LPlaceWP κ γt γf (threadWP pc.env TermPost) NoErrPost tid ⊤ F F self ret_expr
        (fun ret_place dst_ty => iprop(⌜dst_ty = .Int int_ty⌝ ∗
          live_place_pts_uninit T pc.env ret_place (.own 1) (.Int int_ty) ∗
          LValTypedListWP κ γt γf (threadWP pc.env TermPost) NoErrPost tid ⊤ F F self arguments
            (fun evalArgs => iprop(
              ⌜evalArgs = [(.Ptr (ptr.widen none), ptrTy), (.Int currVal, .Int int_ty), (.Int nextVal, .Int int_ty)]⌝ ∗
              (∃ E, |={⊤, E}=> ∃ dq oldVal,
                ⌜currVal = oldVal → dq = .own 1⌝ ∗
                live_place_pts T pc.env { ptr := ptr.widen none, aligned := true } dq (.Int oldVal) (.Int int_ty) ∗
                (live_place_pts T pc.env { ptr := ptr.widen none, aligned := true } dq
                    (.Int (if currVal = oldVal then nextVal else oldVal)) (.Int int_ty) ={E, ⊤}=∗
                  (live_place_pts T pc.env ret_place (.own 1) (.Int oldVal) (.Int int_ty) -∗
                    LCfgWP κ γt γf TermPost tid F exits
                      { stack := callers ++ [fr.jumpToBlock nb], state := .Enabled, unwind_payloads := up })))))))) :
    ▷ P ⊢@{IProp GF}
      LCfgWP κ γt γf TermPost tid F exits { stack := callers ++ [fr], state := .Enabled, unwind_payloads := up } := by
  refine lcfg_atomic_lift_args hwide κ γt γf TermPost tid exits callers fr up blk
    .AtomicCompareExchange arguments ret_expr nb (.Int int_ty)
    [(.Ptr (ptr.widen none), ptrTy), (.Int currVal, .Int int_ty), (.Int nextVal, .Int int_ty)]
    hwf_ret hblk heq hterm _ P hstep fun ret_place => ?_
  iintro ⟨%E, Hopen⟩
  iapply (iwp_evalIntrinsic_atomicCompareExchange_place_live (threadWP pc.env TermPost) NoErrPost tid
    { stack := callers ++ [fr], state := .Enabled, unwind_payloads := up }
    pc.env ptr ptrTy int_ty currVal nextVal size tyAlign atomicAlign hlay hab hmax hal hnext_rep)
  iexists E; imod Hopen with ⟨%dq, %oldVal, %hdq, Hpts, Hclose⟩
  icases live_pts_int_val_valid pc.env { ptr := ptr.widen none, aligned := true } dq oldVal int_ty $$ Hpts with ⟨#Hval, Hpts'⟩
  imodintro; iexists dq, oldVal; isplitr; · ipureintro; exact hdq
  isplitl [Hpts']; · iexact Hpts'
  iintro Hpts''; ihave Hcont := Hclose $$ Hpts''; imod Hcont; imodintro
  isplitr; · ipureintro; rfl
  isplitr [Hcont]; · iexact Hval
  iexact Hcont

/-- Atomic `u8` boolean CAS rule in `LCfgWP` against `.Bool` `live_place_pts`. -/
theorem lcfg_atomic_cas_bool_u8 (hwide : Target.WidePtrWf T)
    (κ : InstCtx T GF pc sem) (γt : LLBCThreadId) (γf : GName)
    (TermPost : TerminationInfo → IProp GF) (tid : ThreadId) {F : CoPset} (exits : BbName → Thread (BasicMem T) → IProp GF)
    (callers : SpecList (StackFrame (BasicMem T))) (fr : StackFrame (BasicMem T))
    (up : SpecList (ThinPointer (BasicProvenance Unit))) (blk : BasicBlock)
    (arguments : SpecList ValueExpr) (ret_expr : PlaceExpr) (nb : BbName)
    (ptr : MrThinPtr) (ptrTy : Ty) (currB nextB : Bool) (hwf_ret : (Ty.Int LLBC.IrisExt.boolU8Ty).Wf T pc.env.prog)
    (hmax : ¬Size.fromBytesConst 1 > Target.maxAtomicSize T) (hblk : fr.func.blocks.get fr.next_block = some blk)
    (heq : (fr.next_stmt == blk.statements.len) = true)
    (hterm : blk.terminator = .Intrinsic .AtomicCompareExchange arguments ret_expr (some nb)) (P : IProp GF)
    (hstep : P ⊢@{IProp GF}
      let self : Thread (BasicMem T) := { stack := callers ++ [fr], state := .Enabled, unwind_payloads := up }
      LPlaceWP κ γt γf (threadWP pc.env TermPost) NoErrPost tid ⊤ F F self ret_expr
        (fun ret_place dst_ty => iprop(⌜dst_ty = .Int LLBC.IrisExt.boolU8Ty⌝ ∗
          live_place_pts_uninit T pc.env ret_place (.own 1) (.Int LLBC.IrisExt.boolU8Ty) ∗
          LValTypedListWP κ γt γf (threadWP pc.env TermPost) NoErrPost tid ⊤ F F self arguments
            (fun evalArgs => iprop(
              ⌜evalArgs = [(.Ptr (ptr.widen none), ptrTy),
                (.Int (if currB = true then 1 else 0), .Int LLBC.IrisExt.boolU8Ty),
                (.Int (if nextB = true then 1 else 0), .Int LLBC.IrisExt.boolU8Ty)]⌝ ∗
              (∃ E, |={⊤, E}=> ∃ dq oldB,
                ⌜currB = oldB → dq = .own 1⌝ ∗
                live_place_pts T pc.env { ptr := ptr.widen none, aligned := true } dq (.Bool oldB) .Bool ∗
                (live_place_pts T pc.env { ptr := ptr.widen none, aligned := true } dq
                    (.Bool (if currB = oldB then nextB else oldB)) .Bool ={E, ⊤}=∗
                  (live_place_pts T pc.env ret_place (.own 1)
                      (.Int (if oldB = true then 1 else 0)) (.Int LLBC.IrisExt.boolU8Ty) -∗
                    LCfgWP κ γt γf TermPost tid F exits
                      { stack := callers ++ [fr.jumpToBlock nb], state := .Enabled, unwind_payloads := up })))))))) :
    ▷ P ⊢@{IProp GF}
      LCfgWP κ γt γf TermPost tid F exits { stack := callers ++ [fr], state := .Enabled, unwind_payloads := up } := by
  refine lcfg_atomic_lift_args hwide κ γt γf TermPost tid exits callers fr up blk
    .AtomicCompareExchange arguments ret_expr nb (.Int LLBC.IrisExt.boolU8Ty)
    [(.Ptr (ptr.widen none), ptrTy),
      (.Int (if currB = true then 1 else 0), .Int LLBC.IrisExt.boolU8Ty),
      (.Int (if nextB = true then 1 else 0), .Int LLBC.IrisExt.boolU8Ty)]
    hwf_ret hblk heq hterm _ P hstep fun ret_place => ?_
  iintro ⟨%E, Hopen⟩
  iapply (iwp_evalIntrinsic_atomicCompareExchange_u8_bool_live (threadWP pc.env TermPost) NoErrPost tid
    { stack := callers ++ [fr], state := .Enabled, unwind_payloads := up } pc.env ptr ptrTy currB nextB hmax)
  iexists E; imod Hopen with ⟨%dq, %oldB, %hdq, Hpts, Hclose⟩
  imodintro; iexists dq, oldB; isplitr; · ipureintro; exact hdq
  isplitl [Hpts]; · iexact Hpts
  iintro Hpts'; ihave Hcont := Hclose $$ Hpts'; imod Hcont; imodintro
  isplitr; · ipureintro; rfl
  isplitr [Hcont]; · unfold val_valid; ipureintro; cases oldB <;> decide
  iexact Hcont

/-- Atomic `usize` CAS rule in `LCfgWP` against thin-pointer `live_place_pts`. -/
theorem lcfg_atomic_cas_ptr_usize (hwide : Target.WidePtrWf T)
    (κ : InstCtx T GF pc sem) (γt : LLBCThreadId) (γf : GName)
    (TermPost : TerminationInfo → IProp GF) (tid : ThreadId) {F : CoPset} (exits : BbName → Thread (BasicMem T) → IProp GF)
    (callers : SpecList (StackFrame (BasicMem T))) (fr : StackFrame (BasicMem T))
    (up : SpecList (ThinPointer (BasicProvenance Unit))) (blk : BasicBlock)
    (arguments : SpecList ValueExpr) (ret_expr : PlaceExpr) (nb : BbName)
    (ptr : MrThinPtr) (ptrTy : Ty) (pt : PtrType) (currAddr nextAddr : Int) (atomicAlign : Align)
    (hwf_ret : (Ty.Int (IntType.usizeTy T)).Wf T pc.env.prog) (hmeta : pt.metaKind = .None) (hsafe : pt.safePointee = none)
    (hab : Align.fromBytes (Target.ptrSize T).bytes = some atomicAlign)
    (hmax : ¬Target.ptrSize T > Target.maxAtomicSize T) (hal : atomicAlign.isAligned ptr.addr = true)
    (hnext_inb : SpecInt.inBounds nextAddr .Unsigned (Target.ptrSize T) = true)
    (hblk : fr.func.blocks.get fr.next_block = some blk) (heq : (fr.next_stmt == blk.statements.len) = true)
    (hterm : blk.terminator = .Intrinsic .AtomicCompareExchange arguments ret_expr (some nb)) (P : IProp GF)
    (hstep : P ⊢@{IProp GF}
      let self : Thread (BasicMem T) := { stack := callers ++ [fr], state := .Enabled, unwind_payloads := up }
      LPlaceWP κ γt γf (threadWP pc.env TermPost) NoErrPost tid ⊤ F F self ret_expr
        (fun ret_place dst_ty => iprop(⌜dst_ty = .Int (IntType.usizeTy T)⌝ ∗
          live_place_pts_uninit T pc.env ret_place (.own 1) (.Int (IntType.usizeTy T)) ∗
          LValTypedListWP κ γt γf (threadWP pc.env TermPost) NoErrPost tid ⊤ F F self arguments
            (fun evalArgs => iprop(
              ⌜evalArgs = [(.Ptr (ptr.widen none), ptrTy),
                (.Int currAddr, .Int (IntType.usizeTy T)),
                (.Int nextAddr, .Int (IntType.usizeTy T))]⌝ ∗
              (∃ E, |={⊤, E}=> ∃ dq oldPtr,
                ⌜currAddr = oldPtr.addr → dq = .own 1⌝ ∗
                live_place_pts T pc.env { ptr := ptr.widen none, aligned := true } dq
                  (.Ptr (ThinPointer.widen oldPtr none)) (.Ptr pt) ∗
                ((if currAddr = oldPtr.addr then
                    live_place_pts T pc.env { ptr := ptr.widen none, aligned := true } dq
                      (.Ptr (({ addr := nextAddr, provenance := none } : MrThinPtr).widen none)) (.Ptr (.Raw .None))
                  else
                    live_place_pts T pc.env { ptr := ptr.widen none, aligned := true } dq
                      (.Ptr (ThinPointer.widen oldPtr none)) (.Ptr pt)) ={E, ⊤}=∗
                  (live_place_pts T pc.env ret_place (.own 1) (.Int oldPtr.addr) (.Int (IntType.usizeTy T)) -∗
                    LCfgWP κ γt γf TermPost tid F exits
                      { stack := callers ++ [fr.jumpToBlock nb], state := .Enabled, unwind_payloads := up })))))))) :
    ▷ P ⊢@{IProp GF}
      LCfgWP κ γt γf TermPost tid F exits { stack := callers ++ [fr], state := .Enabled, unwind_payloads := up } := by
  refine lcfg_atomic_lift_args hwide κ γt γf TermPost tid exits callers fr up blk
    .AtomicCompareExchange arguments ret_expr nb (.Int (IntType.usizeTy T))
    [(.Ptr (ptr.widen none), ptrTy),
      (.Int currAddr, .Int (IntType.usizeTy T)),
      (.Int nextAddr, .Int (IntType.usizeTy T))]
    hwf_ret hblk heq hterm _ P hstep fun ret_place => ?_
  iintro ⟨%E, Hopen⟩
  iapply (iwp_evalIntrinsic_atomicCompareExchange_usize_ptr_live (threadWP pc.env TermPost) NoErrPost tid
    { stack := callers ++ [fr], state := .Enabled, unwind_payloads := up }
    pc.env ptr ptrTy pt currAddr nextAddr atomicAlign hmeta hab hmax hal hnext_inb)
  iexists E; imod Hopen with ⟨%dq, %oldPtr, %hdq, Hpts, Hclose⟩
  icases live_pts_nonSafePtr_val_valid pc.env { ptr := ptr.widen none, aligned := true } dq
      oldPtr pt hsafe $$ Hpts with ⟨%hinb, Hvv, Hpts'⟩
  imodintro; iexists dq, oldPtr; isplitr; · ipureintro; exact hdq
  isplitl [Hpts']; · iexact Hpts'
  iintro Hpts''; ihave Hcont := Hclose $$ Hpts''; imod Hcont; imodintro
  isplitr; · ipureintro; rfl
  isplitr [Hcont]; · iclear Hvv; unfold val_valid IntType.canRepresent IntType.usizeTy; ipureintro; exact hinb
  iexact Hcont

/-- Logical SC-DRF ghost synchronization hook in `LCfgWP`: unlike the other rules in this
    section, `lcfg_atomic_fence` does NOT step a MiniRust instruction or terminator (since
    `atomic:fence` is lowered as a unit no-op in `PolyMiniRust`). Instead, it wraps `LCfgWP_fupd`
    to open and close an arbitrary invariant mask `E` around any continuation `LCfgWP ... th`. -/
theorem lcfg_atomic_fence (κ : InstCtx T GF pc sem) (γt : LLBCThreadId) (γf : GName)
    (TermPost : TerminationInfo → IProp GF) (tid : ThreadId) {F E : CoPset}
    (exits : BbName → Thread (BasicMem T) → IProp GF) (th : Thread (BasicMem T)) (R : IProp GF) :
    (|={⊤, E}=> R ∗ (R ={E, ⊤}=∗ LCfgWP κ γt γf TermPost tid F exits th)) ⊢@{IProp GF}
      LCfgWP κ γt γf TermPost tid F exits th := by
  iintro Hfupd
  iapply (LCfgWP_fupd κ γt γf TermPost tid)
  imod Hfupd with ⟨HR, Hclose⟩
  ihave Hfin := Hclose $$ HR
  imod Hfin
  imodintro
  iexact Hfin

end AtomicRules

/-! ## Section 5: Concurrency Rules (`spawn` / `join` with `ValSendSync`) -/

section ConcurrencyRules

variable {T : Type} [Target T] {hlc : HasLC} {GF : BundledGFunctors}
  [InvGS_gen hlc GF] [BasicMemGS T GF] [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF]
  [LLBCBaseGS GF] {pc : ProgCtx T} {sem : SemCtx T GF pc}

omit [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF] [LLBCBaseGS GF] in
private theorem stackSlotTok_live_place_pts_of_whole_alloc (env : GlobalEnv (BasicMem T))
    (id : AllocId) (kind : AllocationKind) (ba : Address) (sz : Size) (al : Align)
    (v : MrValue) (ty : Ty) (hlay : ty.layout? T = some (.Sized sz al)) :
    let p : MrPlace := ⟨⟨⟨ba, some (id, ())⟩, .none⟩, true⟩
    alloc_info (T := T) id kind ba sz al ∗
      alloc_alive (T := T) id kind sz (.own 1) ∗
      place_pts T env p (.own 1) v ty ⊢@{IProp GF}
      stackSlotTok T id kind ba sz al ∗ live_place_pts T env p (.own 1) v ty := by
  intro p
  by_cases hz : sz.bytesNat = 0
  · iintro ⟨#Hinfo, Hal, Hpts⟩
    isplitr [Hpts]
    · unfold stackSlotTok; simp only [hz, ↓reduceIte]; iframe Hinfo Hal
    · iapply (live_place_pts_zst env p (.own 1) v ty sz al hlay hz).mpr; iexact Hpts
  · have hpos : sz.bytesNat > 0 := Nat.pos_of_ne_zero hz
    iintro ⟨#Hinfo, Hal, Hpts⟩
    isplitr [Hal Hpts]
    · unfold stackSlotTok; simp only [hz, ↓reduceIte]
      isplitr; · iexact Hinfo
      · itrivial
    · iapply (live_place_pts_to_raw_and_alive env p (.own 1) v ty sz al hlay hpos).mpr
      iexists id, kind, ba, sz, al
      isplitr; · ipureintro; exact ⟨rfl, hpos⟩
      isplitr; · iexact Hinfo
      isplitl [Hpts]; · iexact Hpts
      have hdq : scaleDFrac (.own 1) (qpMulNat sz.bytesNat hpos (qp_nat_inv_default sz.bytesNat)) = .own 1 := by
        simp [scaleDFrac, qp_nat_inv_default_pos sz.bytesNat hpos, qpMulNat_qp_nat_inv, qp_one_mul]
      rw [hdq]; iexact Hal

omit [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF] [LLBCBaseGS GF] in
private theorem stackSlotTok_live_place_pts_uninit_zst (env : GlobalEnv (BasicMem T))
    (id : AllocId) (kind : AllocationKind) (ba : Address) (ty : Ty)
    (hlay : ty.layout? T = some (.Sized Size.ZERO Align.ONE)) :
    let p : MrPlace := ⟨⟨⟨ba, some (id, ())⟩, .none⟩, true⟩
    alloc_info (T := T) id kind ba Size.ZERO Align.ONE ∗
      alloc_alive (T := T) id kind Size.ZERO (.own 1) ∗
      place_pts_uninit T env p (.own 1) ty ⊢@{IProp GF}
      stackSlotTok T id kind ba Size.ZERO Align.ONE ∗ live_place_pts_uninit T env p (.own 1) ty := by
  intro p
  have hz : Size.ZERO.bytesNat = 0 := rfl
  iintro ⟨#Hinfo, Hal, Hpts⟩
  isplitr [Hpts]
  · unfold stackSlotTok; simp only [hz, ↓reduceIte]; iframe Hinfo Hal
  · iapply (live_place_pts_uninit_zst env p (.own 1) ty Size.ZERO Align.ONE hlay hz).mpr; iexact Hpts

omit [InvGS_gen hlc GF] [BasicMemGS T GF] [OutputGS GF] [ThreadStatusGS GF]
  [ParLockGS GF] [LLBCBaseGS GF] in
private theorem unitTy_layout? :
    (MiniRust.unitTy).layout? T = some (.Sized Size.ZERO Align.ONE) := by
  unfold MiniRust.unitTy Ty.layout?
  rfl

omit [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF] [LLBCBaseGS GF] in
private theorem spawn_int_val_valid (env : GlobalEnv (BasicMem T)) (i : Int) (int_ty : IntType)
    (hrep : int_ty.canRepresent i = true) :
    ⊢@{IProp GF} val_valid T env (.Int i) (.Int int_ty) := by
  unfold val_valid; ipureintro; exact hrep

omit [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF] [LLBCBaseGS GF] in
private theorem stackSlotTok_live_place_pts_uninit_to_raw (env : GlobalEnv (BasicMem T))
    (id : AllocId) (kind : AllocationKind) (ba : Address) (sz : Size) (al : Align)
    (ty : Ty) (hlay : ty.layout? T = some (.Sized sz al)) :
    let p : MrPlace := ⟨⟨⟨ba, some (id, ())⟩, .none⟩, true⟩
    stackSlotTok T id kind ba sz al ∗ live_place_pts_uninit T env p (.own 1) ty ⊢@{IProp GF}
      alloc_info (T := T) id kind ba sz al ∗
      alloc_alive (T := T) id kind sz (.own 1) ∗
      place_pts_uninit T env p (.own 1) ty := by
  intro p
  unfold stackSlotTok
  by_cases hz : sz.bytesNat = 0
  · iintro ⟨⟨#Hinfo, Hal⟩, Hpts⟩
    simp only [hz, ↓reduceIte]
    isplitr; · iexact Hinfo
    isplitl [Hal]; · iexact Hal
    iapply (live_place_pts_uninit_zst env p (.own 1) ty sz al hlay hz).mp; iexact Hpts
  · have hpos : sz.bytesNat > 0 := Nat.pos_of_ne_zero hz
    iintro ⟨⟨#Hinfo, _⟩, Hpts⟩
    icases (live_place_pts_uninit_to_raw_and_alive env p (.own 1) ty sz al hlay hpos).mp $$ Hpts with
      ⟨%id', %k', %ba', %asz', %aal', ⟨%hprov', _⟩, #Hinfo', Hraw, Hal⟩
    have hid : id = id' := by simp only [p] at hprov'; cases hprov'; rfl
    subst hid
    ihave %heq := alloc_info_agree (T := T) id kind k' ba ba' sz asz' al aal' $$ Hinfo Hinfo'
    obtain ⟨rfl, rfl, rfl, rfl⟩ := heq
    have hdq : scaleDFrac (.own 1) (qpMulNat sz.bytesNat hpos (qp_nat_inv_default sz.bytesNat)) = .own 1 := by
      simp [scaleDFrac, qp_nat_inv_default_pos sz.bytesNat hpos, qpMulNat_qp_nat_inv, qp_one_mul]
    isplitr; · iexact Hinfo
    isplitl [Hal]
    · irevert Hal; rw [hdq]; iintro Hal; iexact Hal
    iexact Hraw

/-- Thread spawn rule in `LCfgWP`: allocates a fresh child thread (`γt_child`, `NaPool γt_child ⊤`,
    and fresh empty `LLBCFrame κ γt_child γf_child`), executing the child body in `LCfgWP` with
    its initial stack frame, `finish_oblig`, and stack-slot points-to ownership, while returning
    `thread_count (n + 1) ∗ join_handle` to the parent continuation. -/
theorem lcfg_spawn [TokenG GF] (hwide : Target.WidePtrWf T)
    (κ : InstCtx T GF pc sem) (γt : LLBCThreadId) (γf : GName)
    (TermPost : TerminationInfo → IProp GF) (tid : ThreadId) {F : CoPset} (exits : BbName → Thread (BasicMem T) → IProp GF)
    (callers : SpecList (StackFrame (BasicMem T))) (fr : StackFrame (BasicMem T))
    (up : SpecList (ThinPointer (BasicProvenance Unit))) (blk : BasicBlock)
    (arguments : SpecList ValueExpr) (ret_expr : PlaceExpr) (nb : BbName)
    (N : Namespace) (n : Nat) (Q : ThreadId → IProp GF)
    (fn_ptr : MrValue) (fn_ty : Ty) (func : Function) (argLoc : LocalName) (arg_ty : Ty)
    (data_ptr : MrValue) (data_ptr_ty : PtrType) (int_ty : IntType) (ptr_sz : Size) (ptr_al : Align)
    (hfn : (pc.env.fnFromPtr fn_ptr).run = .ret (.ok func))
    (hconv : func.calling_convention = .C) (hargs : func.args = [argLoc]) (hne : func.ret ≠ argLoc)
    (hret : func.locals.get func.ret = some MiniRust.unitTy) (harg : func.locals.get argLoc = some arg_ty)
    (hcompat : checkAbiCompatibility (.Ptr data_ptr_ty) arg_ty = .ret true)
    (hptr_lay : (Ty.Ptr data_ptr_ty).layout? T = some (.Sized ptr_sz ptr_al))
    (hwf_ptr : (Ty.Ptr data_ptr_ty).Wf T pc.env.prog) (hwf_ret : (Ty.Int int_ty).Wf T pc.env.prog)
    (hrep : int_ty.canRepresent (n : Int) = true) (hsz0 : Target.validSize T Size.ZERO = true)
    (hsz_ptr : Target.validSize T ptr_sz = true) (hblk : fr.func.blocks.get fr.next_block = some blk)
    (heq : (fr.next_stmt == blk.statements.len) = true)
    (hterm : blk.terminator = .Intrinsic .Spawn arguments ret_expr (some nb)) (P : IProp GF)
    (hstep : P ⊢@{IProp GF}
      let self : Thread (BasicMem T) := { stack := callers ++ [fr], state := .Enabled, unwind_payloads := up }
      LPlaceWP κ γt γf (threadWP pc.env TermPost) NoErrPost tid ⊤ F F self ret_expr
        (fun ret_place dst_ty => iprop(⌜dst_ty = .Int int_ty⌝ ∗
          live_place_pts_uninit T pc.env ret_place (.own 1) (.Int int_ty) ∗
          LValTypedListWP κ γt γf (threadWP pc.env TermPost) NoErrPost tid ⊤ F F self arguments
            (fun evalArgs => iprop(⌜evalArgs = [(fn_ptr, fn_ty), (data_ptr, .Ptr data_ptr_ty)]⌝ ∗
              val_valid T pc.env data_ptr (.Ptr data_ptr_ty) ∗
              thread_count n ∗
              (∀ (γt_child : LLBCThreadId) (γf_child : GName) (γ : GName × GName)
                  (init_frame : StackFrame (BasicMem T)) retId retPtr argId argPtr,
                ⌜0 < n ∧ retPtr.provenance = some (retId, ()) ∧ argPtr.provenance = some (argId, ()) ∧
                  0 < retPtr.addr ∧ Align.ONE.isAligned retPtr.addr = true ∧
                  0 < argPtr.addr ∧ ptr_al.isAligned argPtr.addr = true ∧
                  init_frame = {
                    func := func
                    locals := (SpecMap.empty.insertOnly func.ret retPtr).insertOnly argLoc argPtr
                    stack_pop_action := .BottomOfStack
                    next_block := func.start
                    next_stmt := 0
                    extra := ()
                  }⌝ -∗
                finish_oblig N γ (n : Int) (Q (n : Int)) -∗
                stackSlotTok T retId .Stack retPtr.addr Size.ZERO Align.ONE -∗
                live_place_pts_uninit T pc.env { ptr := retPtr.widen none, aligned := true } (.own 1) MiniRust.unitTy -∗
                stackSlotTok T argId .Stack argPtr.addr ptr_sz ptr_al -∗
                live_place_pts T pc.env { ptr := argPtr.widen none, aligned := true } (.own 1) data_ptr (.Ptr data_ptr_ty) -∗
                LCfgWP κ γt_child γf_child TermPost (n : Int) ⊤ (fun _ _ => iprop(False))
                  { stack := [init_frame], state := .Enabled, unwind_payloads := [] }) ∗
              (∀ γ, ⌜0 < n⌝ -∗ thread_count (n + 1) -∗ join_handle N γ (n : Int) (Q (n : Int)) -∗
                live_place_pts T pc.env ret_place (.own 1) (.Int (n : Int)) (.Int int_ty) -∗
                LCfgWP κ γt γf TermPost tid F exits
                  { stack := callers ++ [fr.jumpToBlock nb], state := .Enabled, unwind_payloads := up }))))) ) :
    ▷ P ⊢@{IProp GF}
      LCfgWP κ γt γf TermPost tid F exits { stack := callers ++ [fr], state := .Enabled, unwind_payloads := up } := by
  refine lcfg_atomic_lift_args hwide κ γt γf TermPost tid exits callers fr up blk
    .Spawn arguments ret_expr nb (.Int int_ty) [(fn_ptr, fn_ty), (data_ptr, .Ptr data_ptr_ty)]
    hwf_ret hblk heq hterm _ P hstep fun ret_place => ?_
  iintro ⟨Hv, Hcnt, Hchild, Hpar⟩
  iapply (iwp_evalIntrinsic_spawn hwide (threadWP pc.env TermPost) NoErrPost N tid n Q
    { stack := callers ++ [fr], state := .Enabled, unwind_payloads := up } pc.env
    fn_ptr fn_ty func argLoc arg_ty data_ptr data_ptr_ty int_ty ptr_sz ptr_al
    hfn hconv hargs hne hret harg hcompat hptr_lay hwf_ptr hsz0 hsz_ptr)
  isplitl [Hv]; · iexact Hv
  isplitl [Hcnt]; · iexact Hcnt
  isplitl [Hchild]
  · iintro %init_frame ⟨%retId, %retPtr, %argId, %argPtr, %hinfo, Hri, Hra, Hru, Hai, Haa, Hap⟩
      %γ %hn Hfin
    iapply threadWP_fupd
    imod (NaPool_alloc (GF := GF)) with ⟨%γt_child, Hpool_c⟩
    imod (LLBCFrame.alloc_empty κ γt_child) with ⟨%γf_child, Hframe_c⟩
    imodintro
    have hrt_p : ({ ptr := retPtr.widen none, aligned := true } : MrPlace) =
        ⟨⟨⟨retPtr.addr, some (retId, ())⟩, .none⟩, true⟩ := by
      cases retPtr; cases hinfo.1; rfl
    have harg_p : ({ ptr := argPtr.widen none, aligned := true } : MrPlace) =
        ⟨⟨⟨argPtr.addr, some (argId, ())⟩, .none⟩, true⟩ := by
      cases argPtr; cases hinfo.2.1; rfl
    icases stackSlotTok_live_place_pts_uninit_zst pc.env retId .Stack retPtr.addr MiniRust.unitTy
      (unitTy_layout?) $$ [Hri Hra Hru] with ⟨Hrtok, Hrlive⟩
    · isplitl [Hri]; · iexact Hri
      isplitl [Hra]; · iexact Hra
      rw [← hrt_p]; iexact Hru
    icases stackSlotTok_live_place_pts_of_whole_alloc pc.env argId .Stack argPtr.addr ptr_sz ptr_al
      data_ptr (.Ptr data_ptr_ty) hptr_lay $$ [Hai Haa Hap] with ⟨Hatok, Halive⟩
    · isplitl [Hai]; · iexact Hai
      isplitl [Haa]; · iexact Haa
      rw [← harg_p]; iexact Hap
    iapply (LCfgWP_adequacy κ γt_child γf_child TermPost (n : Int) (fun _ _ => iprop(False)))
    isplitr [Hframe_c Hpool_c]
    · ihave Hc := Hchild $$ %γt_child %γf_child %γ %init_frame %retId %retPtr %argId %argPtr
      iapply Hc $$ [] Hfin Hrtok [Hrlive] Hatok [Halive]
      · ipureintro; exact ⟨hn, hinfo⟩
      · rw [hrt_p]; iexact Hrlive
      · rw [harg_p]; iexact Halive
    · iframe Hframe_c Hpool_c
      iintro %bb %th' _ _ _ Hfalse; iexfalso; iexact Hfalse
  · iintro %γ %hn Hcnt' Hjh
    imodintro
    isplitr; · ipureintro; rfl
    isplitr; · iapply (spawn_int_val_valid pc.env (n : Int) int_ty hrep)
    iintro Hret_live
    ihave Hp := Hpar $$ %γ
    iapply Hp $$ [] Hcnt' Hjh Hret_live
    ipureintro; exact hn

/-- Convenience `lcfg_spawn` wrapper transporting a `Send`-safe `ownValPlace` from the parent
    thread `γt` into the spawned child's `γt_child` via `LLBC.ownValPlace_send`. -/
theorem lcfg_spawn_send [TokenG GF] (hwide : Target.WidePtrWf T)
    (κ : InstCtx T GF pc sem) (γt : LLBCThreadId) (γf : GName)
    {sendSpec : SemCtxSendSyncSpec} (hsem : SemCtxSendSyncWf sem sendSpec)
    {pty : PolyTyId} (hs : TyAppSend κ sendSpec (TyApp.ofPoly κ pty))
    (TermPost : TerminationInfo → IProp GF) (tid : ThreadId) {F : CoPset} (exits : BbName → Thread (BasicMem T) → IProp GF)
    (callers : SpecList (StackFrame (BasicMem T))) (fr : StackFrame (BasicMem T))
    (up : SpecList (ThinPointer (BasicProvenance Unit))) (blk : BasicBlock)
    (arguments : SpecList ValueExpr) (ret_expr : PlaceExpr) (nb : BbName)
    (N : Namespace) (n : Nat) (Q : ThreadId → IProp GF)
    (fn_ptr : MrValue) (fn_ty : Ty) (func : Function) (argLoc : LocalName) (arg_ty : Ty)
    (data_ptr : MrValue) (data_ptr_ty : PtrType) (int_ty : IntType) (ptr_sz : Size) (ptr_al : Align)
    (payload_p : MrPlace) (payload_v : LLBCVal) (hfn : (pc.env.fnFromPtr fn_ptr).run = .ret (.ok func))
    (hconv : func.calling_convention = .C) (hargs : func.args = [argLoc]) (hne : func.ret ≠ argLoc)
    (hret : func.locals.get func.ret = some MiniRust.unitTy) (harg : func.locals.get argLoc = some arg_ty)
    (hcompat : checkAbiCompatibility (.Ptr data_ptr_ty) arg_ty = .ret true)
    (hptr_lay : (Ty.Ptr data_ptr_ty).layout? T = some (.Sized ptr_sz ptr_al))
    (hwf_ptr : (Ty.Ptr data_ptr_ty).Wf T pc.env.prog) (hwf_ret : (Ty.Int int_ty).Wf T pc.env.prog)
    (hrep : int_ty.canRepresent (n : Int) = true) (hsz0 : Target.validSize T Size.ZERO = true)
    (hsz_ptr : Target.validSize T ptr_sz = true) (hblk : fr.func.blocks.get fr.next_block = some blk)
    (heq : (fr.next_stmt == blk.statements.len) = true)
    (hterm : blk.terminator = .Intrinsic .Spawn arguments ret_expr (some nb)) (P : IProp GF)
    (hstep : P ⊢@{IProp GF}
      let self : Thread (BasicMem T) := { stack := callers ++ [fr], state := .Enabled, unwind_payloads := up }
      LPlaceWP κ γt γf (threadWP pc.env TermPost) NoErrPost tid ⊤ F F self ret_expr
        (fun ret_place dst_ty => iprop(⌜dst_ty = .Int int_ty⌝ ∗
          live_place_pts_uninit T pc.env ret_place (.own 1) (.Int int_ty) ∗
          LValTypedListWP κ γt γf (threadWP pc.env TermPost) NoErrPost tid ⊤ F F self arguments
            (fun evalArgs => iprop(⌜evalArgs = [(fn_ptr, fn_ty), (data_ptr, .Ptr data_ptr_ty)]⌝ ∗
              val_valid T pc.env data_ptr (.Ptr data_ptr_ty) ∗
              thread_count n ∗
              ownValPlace κ γt payload_p pty payload_v ∗
              (∀ (γt_child : LLBCThreadId) (γf_child : GName) (γ : GName × GName)
                  (init_frame : StackFrame (BasicMem T)) retId retPtr argId argPtr,
                ⌜0 < n ∧ retPtr.provenance = some (retId, ()) ∧ argPtr.provenance = some (argId, ()) ∧
                  0 < retPtr.addr ∧ Align.ONE.isAligned retPtr.addr = true ∧
                  0 < argPtr.addr ∧ ptr_al.isAligned argPtr.addr = true ∧
                  init_frame = {
                    func := func
                    locals := (SpecMap.empty.insertOnly func.ret retPtr).insertOnly argLoc argPtr
                    stack_pop_action := .BottomOfStack
                    next_block := func.start
                    next_stmt := 0
                    extra := ()
                  }⌝ -∗
                finish_oblig N γ (n : Int) (Q (n : Int)) -∗
                ownValPlace κ γt_child payload_p pty payload_v -∗
                stackSlotTok T retId .Stack retPtr.addr Size.ZERO Align.ONE -∗
                live_place_pts_uninit T pc.env { ptr := retPtr.widen none, aligned := true } (.own 1) MiniRust.unitTy -∗
                stackSlotTok T argId .Stack argPtr.addr ptr_sz ptr_al -∗
                live_place_pts T pc.env { ptr := argPtr.widen none, aligned := true } (.own 1) data_ptr (.Ptr data_ptr_ty) -∗
                LCfgWP κ γt_child γf_child TermPost (n : Int) ⊤ (fun _ _ => iprop(False))
                  { stack := [init_frame], state := .Enabled, unwind_payloads := [] }) ∗
              (∀ γ, ⌜0 < n⌝ -∗ thread_count (n + 1) -∗ join_handle N γ (n : Int) (Q (n : Int)) -∗
                live_place_pts T pc.env ret_place (.own 1) (.Int (n : Int)) (.Int int_ty) -∗
                LCfgWP κ γt γf TermPost tid F exits
                  { stack := callers ++ [fr.jumpToBlock nb], state := .Enabled, unwind_payloads := up }))))) ) :
    ▷ P ⊢@{IProp GF}
      LCfgWP κ γt γf TermPost tid F exits { stack := callers ++ [fr], state := .Enabled, unwind_payloads := up } := by
  refine lcfg_spawn hwide κ γt γf TermPost tid exits callers fr up blk arguments ret_expr nb
    N n Q fn_ptr fn_ty func argLoc arg_ty data_ptr data_ptr_ty int_ty ptr_sz ptr_al
    hfn hconv hargs hne hret harg hcompat hptr_lay hwf_ptr hwf_ret hrep hsz0 hsz_ptr
    hblk heq hterm P ?_
  iintro HP
  ihave Hpl := hstep $$ HP
  iapply (LPlaceWP_wand κ γt γf (threadWP pc.env TermPost) NoErrPost tid) $$ [] Hpl
  iintro %ret_place %dst_ty ⟨%hdst, Hru, Hargs⟩
  isplitr; · ipureintro; exact hdst
  isplitl [Hru]; · iexact Hru
  iapply (LValTypedListWP_wand κ γt γf (threadWP pc.env TermPost) NoErrPost tid) $$ [] Hargs
  iintro %evalArgs ⟨%heargs, Hv, Hcnt, Hpay, Hchild, Hpar⟩
  isplitr; · ipureintro; exact heargs
  isplitl [Hv]; · iexact Hv
  isplitl [Hcnt]; · iexact Hcnt
  isplitl [Hpay Hchild]
  · iintro %γt_c %γf_c %γ %init_frame %retId %retPtr %argId %argPtr %hi Hfin Hrt Hrl Hat Hal
    ihave Hpay_c := ownValPlace_send κ hsem hs γt γt_c payload_p payload_v $$ Hpay
    ihave Hc := Hchild $$ %γt_c %γf_c %γ %init_frame %retId %retPtr %argId %argPtr
    iapply Hc $$ [] Hfin Hpay_c Hrt Hrl Hat Hal
    ipureintro; exact hi
  · iexact Hpar

/-- Child-thread `.BottomOfStack` `Terminator.Return` rule in `LCfgWP`: tears down the child's
    stack slots, releases its `LLBCFrame`, and fulfills `finish_oblig N γ tid Q_fin` with `▷ Q_fin`. -/
theorem lcfg_spawn_child_return [TokenG GF]
    (κ : InstCtx T GF pc sem) (γt : LLBCThreadId) (γf : GName) (TermPost : TerminationInfo → IProp GF)
    (exits : BbName → Thread (BasicMem T) → IProp GF) (N : Namespace) (γ : GName × GName) (tid : ThreadId)
    {F : CoPset}
    (fr : StackFrame (BasicMem T)) (up : SpecList (ThinPointer (BasicProvenance Unit)))
    (blk : BasicBlock) (argLoc : LocalName) (arg_ty : Ty) (retPtr argPtr : ThinPointer (BasicProvenance Unit))
    (retId argId : AllocId) (arg_sz : Size) (arg_al : Align) (Q_fin : IProp GF)
    (hblk : fr.func.blocks.get fr.next_block = some blk) (heq : (fr.next_stmt == blk.statements.len) = true)
    (hterm : blk.terminator = .Return) (hne : fr.func.ret ≠ argLoc) (hbot : fr.stack_pop_action = .BottomOfStack)
    (hloc : fr.locals = (SpecMap.empty.insertOnly fr.func.ret retPtr).insertOnly argLoc argPtr)
    (hret_ty : fr.func.locals.get fr.func.ret = some MiniRust.unitTy) (harg_ty : fr.func.locals.get argLoc = some arg_ty)
    (hr_prov : retPtr.provenance = some (retId, ())) (ha_prov : argPtr.provenance = some (argId, ()))
    (harg_lay : arg_ty.layout? T = some (.Sized arg_sz arg_al))
    (hwf_unit : MiniRust.unitTy.Wf T pc.env.prog) :
    let th : Thread (BasicMem T) := { stack := [fr], state := .Enabled, unwind_payloads := up }
    stackSlotTok T retId .Stack retPtr.addr Size.ZERO Align.ONE ∗
      live_place_pts T pc.env { ptr := retPtr.widen none, aligned := true } (.own 1) unitValue MiniRust.unitTy ∗
      stackSlotTok T argId .Stack argPtr.addr arg_sz arg_al ∗
      live_place_pts_uninit T pc.env { ptr := argPtr.widen none, aligned := true } (.own 1) arg_ty ∗
      finish_oblig N γ tid Q_fin ∗
      ▷ Q_fin ∗
      ▷ TermPost .Deadlock ⊢@{IProp GF}
      LCfgWP κ γt γf TermPost tid F exits th := by
  intro th
  unfold LCfgWP cfg_region_wp region_wp_of
  iintro ⟨Hrtok, Hrlive, Hatok, Halive, Hfin, HQ, Hdead⟩ _Hframe _Hpool HK
  iapply (threadWP_step pc.env TermPost tid th)
  inext
  iapply (iwp_stepLang_terminator_singleton (threadWP pc.env TermPost) TermPost tid
    fr .Enabled up pc.env blk hblk heq _
    iprop(stackSlotTok T retId .Stack retPtr.addr Size.ZERO Align.ONE ∗
      live_place_pts T pc.env { ptr := retPtr.widen none, aligned := true } (.own 1) unitValue MiniRust.unitTy ∗
      stackSlotTok T argId .Stack argPtr.addr arg_sz arg_al ∗
      live_place_pts_uninit T pc.env { ptr := argPtr.widen none, aligned := true } (.own 1) arg_ty ∗
      finish_oblig N γ tid Q_fin ∗ Q_fin ∗ TermPost .Deadlock))
  · iintro ⟨Hrtok, Hrlive, Hatok, Halive, Hfin, HQ, Hdead⟩
    rw [hterm]
    have hrt_p : ({ ptr := retPtr.widen none, aligned := true } : MrPlace) =
        ⟨⟨⟨retPtr.addr, some (retId, ())⟩, .none⟩, true⟩ := by
      cases retPtr; cases hr_prov; rfl
    have harg_p : ({ ptr := argPtr.widen none, aligned := true } : MrPlace) =
        ⟨⟨⟨argPtr.addr, some (argId, ())⟩, .none⟩, true⟩ := by
      cases argPtr; cases ha_prov; rfl
    icases stackSlotTok_live_place_pts_to_place_pts_and_alive pc.env retId .Stack retPtr.addr
      Size.ZERO Align.ONE unitValue MiniRust.unitTy (unitTy_layout?) $$ [Hrtok Hrlive] with
      ⟨Hri, Hra, Hrp⟩
    · isplitl [Hrtok]; · iexact Hrtok
      rw [← hrt_p]; iexact Hrlive
    icases stackSlotTok_live_place_pts_uninit_to_raw pc.env argId .Stack argPtr.addr arg_sz arg_al
      arg_ty harg_lay $$ [Hatok Halive] with ⟨Hai, Haa, Hau⟩
    · isplitl [Hatok]; · iexact Hatok
      rw [← harg_p]; iexact Halive
    iapply (iwp_evalTerminator_return_bottom_unit (threadWP pc.env TermPost) TermPost
      N γ tid pc.env fr up argLoc arg_ty retPtr argPtr retId argId arg_sz arg_al
      Q_fin _ hne hbot hloc hret_ty harg_ty hr_prov ha_prov harg_lay hwf_unit)
    isplitl [Hri]; · iexact Hri
    isplitl [Hra]; · iexact Hra
    isplitl [Hrp]; · rw [hrt_p]; iexact Hrp
    isplitl [Hai]; · iexact Hai
    isplitl [Haa]; · iexact Haa
    isplitl [Hau]; · rw [harg_p]; iexact Hau
    isplitl [Hfin]; · iexact Hfin
    isplitl [HQ]; · iexact HQ
    iapply later_intro; iexact Hdead
  · iframe Hrtok Hrlive Hatok Halive Hfin HQ Hdead

/-- Thread join rule in `LCfgWP`: executes `Terminator.Intrinsic .Join`, handling both immediate
    completion and blocking in `.BlockedOnJoin thread_id` (claiming `▷ Q` via `join_claim` upon
    wakeup with `thread_terminated`), writing `unitValue` into `ret_place`. -/
theorem lcfg_join [TokenG GF] (hwide : Target.WidePtrWf T)
    (κ : InstCtx T GF pc sem) (γt : LLBCThreadId) (γf : GName)
    (TermPost : TerminationInfo → IProp GF) (tid : ThreadId) {F : CoPset} (exits : BbName → Thread (BasicMem T) → IProp GF)
    (callers : SpecList (StackFrame (BasicMem T))) (fr : StackFrame (BasicMem T))
    (up : SpecList (ThinPointer (BasicProvenance Unit))) (blk : BasicBlock)
    (arguments : SpecList ValueExpr) (ret_expr : PlaceExpr) (nb : BbName)
    (N : Namespace) (γ : GName × GName) (thread_id : Int) (arg_ty : Ty) (Q : IProp GF)
    (hwf_unit : MiniRust.unitTy.Wf T pc.env.prog)
    (hblk : fr.func.blocks.get fr.next_block = some blk) (heq : (fr.next_stmt == blk.statements.len) = true)
    (hterm : blk.terminator = .Intrinsic .Join arguments ret_expr (some nb)) (P : IProp GF)
    (hstep : P ⊢@{IProp GF}
      let self : Thread (BasicMem T) := { stack := callers ++ [fr], state := .Enabled, unwind_payloads := up }
      LPlaceWP κ γt γf (threadWP pc.env TermPost) NoErrPost tid ⊤ F F self ret_expr
        (fun ret_place dst_ty => iprop(⌜dst_ty = MiniRust.unitTy⌝ ∗
          live_place_pts_uninit T pc.env ret_place (.own 1) MiniRust.unitTy ∗
          LValTypedListWP κ γt γf (threadWP pc.env TermPost) NoErrPost tid ⊤ F F self arguments
            (fun evalArgs => iprop(⌜evalArgs = [(.Int thread_id, arg_ty)]⌝ ∗
              join_handle N γ thread_id Q ∗
              (▷ Q -∗ live_place_pts T pc.env ret_place (.own 1) unitValue MiniRust.unitTy -∗
                LCfgWP κ γt γf TermPost tid F exits
                  { stack := callers ++ [fr.jumpToBlock nb], state := .Enabled, unwind_payloads := up })))))) :
    ▷ P ∗ ▷ TermPost .Deadlock ⊢@{IProp GF}
      LCfgWP κ γt γf TermPost tid F exits { stack := callers ++ [fr], state := .Enabled, unwind_payloads := up } := by
  let self : Thread (BasicMem T) := { stack := callers ++ [fr], state := .Enabled, unwind_payloads := up }
  unfold LCfgWP cfg_region_wp region_wp_of
  iintro ⟨HP, Hdead⟩ Hframe Hpool HK
  iapply (threadWP_step pc.env TermPost tid self)
  inext
  iapply (iwp_stepLang_terminator (threadWP pc.env TermPost) TermPost tid
    callers fr .Enabled up pc.env blk hblk heq _
    iprop(P ∗ TermPost .Deadlock ∗ LLBCFrame κ γt γf ∗ NaPool γt F ∗
      (∀ bb th', ⌜th'.curBlock? = some bb⌝ -∗
        LLBCFrame κ γt γf ∗ NaPool γt F ∗ exits bb th' -∗ threadWP pc.env TermPost tid th')))
  · iintro ⟨HP, Hdead, Hframe, Hpool, HK⟩
    rw [hterm]
    iapply (iwp_evalTerminator_intrinsic hwide (threadWP pc.env TermPost) TermPost tid
      self pc.env .Join arguments ret_expr nb _
      iprop(P ∗ TermPost .Deadlock ∗ LLBCFrame κ γt γf ∗ NaPool γt F ∗
        (∀ bb th', ⌜th'.curBlock? = some bb⌝ -∗
          LLBCFrame κ γt γf ∗ NaPool γt F ∗ exits bb th' -∗ threadWP pc.env TermPost tid th')))
    · iintro ⟨HP, Hdead, Hframe, Hpool, HK⟩
      ihave HstepPl := hstep $$ HP
      ihave Hpl := LPlaceWP_elim κ γt γf (threadWP pc.env TermPost) NoErrPost tid $$ HstepPl Hframe Hpool
      iapply wpi_wand $$ Hpl
      iintro %res1
      rcases res1 with ⟨⟨ret_place, dst_ty⟩, th1⟩
      iintro ⟨%hth1, Hf2, Hp2, %hdst, Hun, Hargs⟩
      subst th1 hdst
      unfold LValTypedListWP
      ihave H2 := Hargs $$ Hf2 Hp2
      iapply wpi_wand $$ H2
      iintro %res2
      rcases res2 with ⟨evalArgs, th2⟩
      iintro ⟨%hth2, Hf3, Hp3, %heargs, Hjh, Hcont⟩
      subst th2 heargs
      iapply (iwp_evalIntrinsic_join (threadWP pc.env TermPost) NoErrPost N γ tid self pc.env thread_id arg_ty Q)
      isplitl [Hjh]; · iexact Hjh
      iintro %done Hdone
      icases live_place_pts_uninit_acc_write pc.env ret_place (.own 1) MiniRust.unitTy $$ Hun with
        ⟨Hun_raw, Hclose⟩
      have hjmp_en : self.jumpToBlock nb =
          .ret { stack := callers ++ [fr.jumpToBlock nb], state := .Enabled, unwind_payloads := up } :=
        Thread.jumpToBlock_append_singleton callers fr .Enabled up nb
      have hjmp_bl : ({ self with state := .BlockedOnJoin thread_id } : Thread (BasicMem T)).jumpToBlock nb =
          .ret { stack := callers ++ [fr.jumpToBlock nb], state := .BlockedOnJoin thread_id, unwind_payloads := up } :=
        Thread.jumpToBlock_append_singleton callers fr (.BlockedOnJoin thread_id) up nb
      cases done with
      | true =>
        simp only [↓reduceIte]
        iexists { stack := callers ++ [fr.jumpToBlock nb], state := .Enabled, unwind_payloads := up }
        isplitr; · ipureintro; exact ⟨hwf_unit, hjmp_en⟩
        isplitr; · iapply val_valid_unit; itrivial
        isplitl [Hun_raw]; · iexact Hun_raw
        iintro Hpts
        ihave Hc := BI.and_elim_l $$ Hclose
        ihave Hlive := Hc $$ %unitValue Hpts
        iapply (LCfgWP_adequacy κ γt γf TermPost tid exits)
        isplitl [Hdone Hlive Hcont]; · iapply Hcont $$ Hdone Hlive
        isplitl [Hf3]; · iexact Hf3
        isplitl [Hp3]; · iexact Hp3
        iintro %bb %th' %hcur Hf4 Hp4 Hex
        ihave Hk1 := HK $$ %bb %th'
        iapply Hk1
        · ipureintro; exact hcur
        · iframe Hf4 Hp4 Hex
      | false =>
        simp only [Bool.false_eq_true, ↓reduceIte]
        iexists { stack := callers ++ [fr.jumpToBlock nb], state := .BlockedOnJoin thread_id, unwind_payloads := up }
        isplitr; · ipureintro; exact ⟨hwf_unit, hjmp_bl⟩
        isplitr; · iapply val_valid_unit; itrivial
        isplitl [Hun_raw]; · iexact Hun_raw
        iintro Hpts
        ihave Hc := BI.and_elim_l $$ Hclose
        ihave Hlive := Hc $$ %unitValue Hpts
        dsimp only
        isplit
        · iintro Hterm
          iapply threadWP_fupd
          ihave HQf := join_claim N γ thread_id Q $$ Hdone Hterm
          imod HQf with HQ
          imodintro
          iapply (LCfgWP_adequacy κ γt γf TermPost tid exits)
          isplitl [HQ Hlive Hcont]; · iapply Hcont $$ HQ Hlive
          isplitl [Hf3]; · iexact Hf3
          isplitl [Hp3]; · iexact Hp3
          iintro %bb %th' %hcur Hf4 Hp4 Hex
          ihave Hk1 := HK $$ %bb %th'
          iapply Hk1
          · ipureintro; exact hcur
          · iframe Hf4 Hp4 Hex
        · iapply later_intro; iexact Hdead
    · iframe HP Hdead Hframe Hpool HK
  · iframe HP Hdead Hframe Hpool HK

/-- Convenience `lcfg_join` wrapper transporting a `Send`-safe `ownValPlace` back from child
    `γt_child` to parent `γt` upon join via `LLBC.ownValPlace_send`. -/
theorem lcfg_join_send [TokenG GF] (hwide : Target.WidePtrWf T)
    (κ : InstCtx T GF pc sem) (γt γt_child : LLBCThreadId) (γf : GName)
    {sendSpec : SemCtxSendSyncSpec} (hsem : SemCtxSendSyncWf sem sendSpec)
    {pty : PolyTyId} (hs : TyAppSend κ sendSpec (TyApp.ofPoly κ pty))
    (TermPost : TerminationInfo → IProp GF) (tid : ThreadId) {F : CoPset} (exits : BbName → Thread (BasicMem T) → IProp GF)
    (callers : SpecList (StackFrame (BasicMem T))) (fr : StackFrame (BasicMem T))
    (up : SpecList (ThinPointer (BasicProvenance Unit))) (blk : BasicBlock)
    (arguments : SpecList ValueExpr) (ret_expr : PlaceExpr) (nb : BbName)
    (N : Namespace) (γ : GName × GName) (thread_id : Int) (arg_ty : Ty)
    (res_p : MrPlace) (res_v : LLBCVal) (Q_extra : IProp GF) (hwf_unit : MiniRust.unitTy.Wf T pc.env.prog)
    (hblk : fr.func.blocks.get fr.next_block = some blk) (heq : (fr.next_stmt == blk.statements.len) = true)
    (hterm : blk.terminator = .Intrinsic .Join arguments ret_expr (some nb)) (P : IProp GF)
    (hstep : P ⊢@{IProp GF}
      let self : Thread (BasicMem T) := { stack := callers ++ [fr], state := .Enabled, unwind_payloads := up }
      LPlaceWP κ γt γf (threadWP pc.env TermPost) NoErrPost tid ⊤ F F self ret_expr
        (fun ret_place dst_ty => iprop(⌜dst_ty = MiniRust.unitTy⌝ ∗
          live_place_pts_uninit T pc.env ret_place (.own 1) MiniRust.unitTy ∗
          LValTypedListWP κ γt γf (threadWP pc.env TermPost) NoErrPost tid ⊤ F F self arguments
            (fun evalArgs => iprop(⌜evalArgs = [(.Int thread_id, arg_ty)]⌝ ∗
              join_handle N γ thread_id iprop(ownValPlace κ γt_child res_p pty res_v ∗ Q_extra) ∗
              (▷ ownValPlace κ γt res_p pty res_v -∗ ▷ Q_extra -∗
                live_place_pts T pc.env ret_place (.own 1) unitValue MiniRust.unitTy -∗
                LCfgWP κ γt γf TermPost tid F exits
                  { stack := callers ++ [fr.jumpToBlock nb], state := .Enabled, unwind_payloads := up })))))) :
    ▷ P ∗ ▷ TermPost .Deadlock ⊢@{IProp GF}
      LCfgWP κ γt γf TermPost tid F exits { stack := callers ++ [fr], state := .Enabled, unwind_payloads := up } := by
  iintro ⟨HP, Hdead⟩
  iapply (lcfg_join hwide κ γt γf TermPost tid exits callers fr up blk arguments ret_expr nb
    N γ thread_id arg_ty iprop(ownValPlace κ γt_child res_p pty res_v ∗ Q_extra)
    hwf_unit hblk heq hterm P ?_)
  · iintro HP
    ihave Hpl := hstep $$ HP
    iapply (LPlaceWP_wand κ γt γf (threadWP pc.env TermPost) NoErrPost tid) $$ [] Hpl
    iintro %ret_place %dst_ty ⟨%hdst, Hru, Hargs⟩
    isplitr; · ipureintro; exact hdst
    isplitl [Hru]; · iexact Hru
    iapply (LValTypedListWP_wand κ γt γf (threadWP pc.env TermPost) NoErrPost tid) $$ [] Hargs
    iintro %evalArgs ⟨%heargs, Hjh, Hcont⟩
    isplitr; · ipureintro; exact heargs
    isplitl [Hjh]; · iexact Hjh
    iintro ⟨Hov_c, HQ⟩ Hlive
    have htr : ownValPlace κ γt_child res_p pty res_v ⊢@{IProp GF} ownValPlace κ γt res_p pty res_v :=
      ownValPlace_send κ hsem hs γt_child γt res_p res_v
    iapply Hcont $$ [Hov_c] HQ Hlive
    inext; iapply htr; iexact Hov_c
  · isplitl [HP]; · iexact HP
    iexact Hdead

end ConcurrencyRules

end LLBC
