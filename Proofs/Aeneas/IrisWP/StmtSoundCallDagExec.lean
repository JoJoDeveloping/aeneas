/-
  Wave-3C Phase-2 `M63` Concrete Call Execution Engine
  (`Proofs.Aeneas.IrisWP.StmtSoundCallDagExec`).

  Implements concrete Stage 1–7 pre-call / call / post-call execution across all 4 call-lowering
  cells (`Regular`/`Trait` + `Indirect` × `Unpacked` + `Packed`), including:
  - **Section 1 (`[P0-CALL-REBORROW]` Unpacked Call Rules & 4-Way Reborrow Dispatcher)**:
    `lcfg_call_reborrow_uninit`, `last_call_lfn_reborrow_uninit`, `last_call_indirect_reborrow_uninit`,
    `mkExecCallCore_regular_unpacked_reborrow`, `mkExecCallCore_indirect_unpacked_reborrow`, and
    `mkExecCallCore_4way_reborrow` (returning `live_place_pts_uninit` back into the pre-argument
    continuation so `CharonSimInvCall ... Ω_preArgs` remains un-punctured across `c.func` and `c.args`).
  - **Section 2 (Lockstep `LArgListWP` ↔ `EvalOperands` Engine)**:
    `evalCallArg_inPlace_move_pending_sound`, `evalCallArgRange_pending_sound`,
    `evalCallArgsRange_pending_sound`, and `evalCallArgs_sound` over `CharonEvalStaticWf`.
-/
import Proofs.Aeneas.IrisWP.StmtSoundCallDagExecCore
import Proofs.Aeneas.IrisWP.EvalPlaceAndOpSound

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
open _root_.LLBC _root_.LLBC.Poly _root_.LLBC.IrisExt _root_.LLBC.Showcases
open _root_.Aeneas.HiRel _root_.Aeneas.Stdlib _root_.Aeneas.Sym _root_.Aeneas.ITree

/-! ## Section 1: `[P0-CALL-REBORROW]` Unpacked Call Rules & 4-Way Reborrow Dispatcher -/

section CallReborrowUnpackedAndDispatcher

variable {T : Type} [Target T] {GF : BundledGFunctors} {hlc : HasLC}
  [InvGS_gen hlc GF] [BasicMemGS T GF] [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF]
  [LLBCBaseGS GF]
  {Eff : _root_.ITree.Effect.{0}} {pc : ProgCtx T}

private def callReb_qpOfLoan (ℓ : LLBC.Loan) : Qp :=
  qpMulNat (ℓ + 1) (Nat.succ_pos ℓ) 1

private theorem callReb_qpOfLoan_inj {ℓ₁ ℓ₂ : LLBC.Loan}
    (h : callReb_qpOfLoan ℓ₁ = callReb_qpOfLoan ℓ₂) : ℓ₁ = ℓ₂ := by
  have hv : (callReb_qpOfLoan ℓ₁).val = (callReb_qpOfLoan ℓ₂).val := congrArg Subtype.val h
  have hone : (1 : Qp).val = 1 := rfl
  simp only [callReb_qpOfLoan, qpMulNat_val, hone, Rat.mul_one] at hv
  have hnat : ℓ₁ + 1 = ℓ₂ + 1 := by exact_mod_cast hv
  exact Nat.succ.inj hnat

private theorem callExec_place_eq_widen_none (p : MrPlace)
    (hal : p.aligned = true) (hmeta : p.ptr.metadata = none) :
    p = { ptr := ThinPointer.widen p.ptr.thin_pointer none, aligned := true } := by
  rcases p with ⟨⟨tp, md⟩, al⟩
  dsimp only at hal hmeta
  subst hal hmeta
  rfl

private theorem callReb_termInst_goto_eq {bundle : PolyBundle} {prog : Program}
    {tbl : MonoTables} {env : MonoEnv} {target : Nat} {mt : _root_.MiniRust.Terminator}
    (ht : TermInst T bundle prog tbl env (.Goto target) mt) :
    mt = .Goto { raw := mkName target } := by
  cases ht; rfl

/-- `[P0-CALL-REBORROW]` Reborrow-capable `Terminator.Call` rule in `LCfgWP`:
    1. Evaluates `ret_expr` via `LPlaceWP` to `(ret_place, ret_ty)` and witnesses
       `live_place_pts_uninit T pc.env ret_place (.own 1) ret_ty` for MiniRust's live-place check,
    2. **Hands `live_place_pts_uninit T pc.env ret_place (.own 1) ret_ty` back** into the
       `LValWP` / `LArgListWP` continuation so `CharonSimInvCall ... Ω_preArgs` can reabsorb
       `dest`'s `.bot` slot into `OwnLocalSlots` before `callee_expr` and `arguments` access
       sibling fields or reborrows, and
    3. Re-collects `live_place_pts_uninit T pc.env ret_place (.own 1) ret_ty` only AFTER
       `LArgListWP` finishes, casting it via `live_place_pts_uninit_cast_abi` to `callee_ret_ty`. -/
theorem lcfg_call_reborrow_uninit {sem : SemCtx T GF pc} (hwide : Target.WidePtrWf T)
    (κ : InstCtx T GF pc sem) (γt : LLBCThreadId) (γf : GName)
    (TermPost : TerminationInfo → IProp GF)
    (tid : ThreadId) {F : CoPset} (exits : BbName → Thread (BasicMem T) → IProp GF)
    (callers : SpecList (StackFrame (BasicMem T))) (caller_fr : StackFrame (BasicMem T))
    (up : SpecList (ThinPointer (BasicProvenance Unit))) (blk : BasicBlock)
    (callee_expr : ValueExpr) (caller_conv : CallingConvention)
    (arguments : SpecList ArgumentExpr) (ret_expr : PlaceExpr)
    (nb : BbName) (ub : Option BbName) (callee_fn : Function) (spec : LFnSpec GF) (P : IProp GF)
    (hbb : caller_fr.func.blocks.get caller_fr.next_block = some blk)
    (hlen_stmts : (caller_fr.next_stmt == blk.statements.len) = true)
    (hterm : blk.terminator = .Call callee_expr caller_conv arguments ret_expr (some nb) ub)
    (hstep : P ⊢@{IProp GF}
      let self : Thread (BasicMem T) :=
        { stack := callers ++ [caller_fr], state := .Enabled, unwind_payloads := up }
      LPlaceWP κ γt γf (threadWP pc.env TermPost) _root_.MiniRust.Iris.NoErrPost tid ⊤ F F self ret_expr
        (fun ret_place ret_ty => iprop(
          ⌜ret_place.aligned = true ∧ ret_place.ptr.metadata = none⌝ ∗
          live_place_pts_uninit T pc.env ret_place (.own 1) ret_ty ∗
          (live_place_pts_uninit T pc.env ret_place (.own 1) ret_ty -∗
            LValWP κ γt γf (threadWP pc.env TermPost) _root_.MiniRust.Iris.NoErrPost tid ⊤ F F self callee_expr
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
                    live_place_pts_uninit T pc.env ret_place (.own 1) ret_ty ∗
                    listSep (fun (v, ty) => val_valid T pc.env v ty) evalArgs ∗
                    lfn_spec pc TermPost callee_fn spec ∗
                    spec.Pre γt evalArgs ∗
                    (∀ ret_val caller_th',
                      ⌜self.jumpToBlock nb = .ret caller_th'⌝ -∗
                      spec.Post γt ret_val -∗
                      live_place_pts T pc.env ret_place (.own 1) ret_val callee_ret_ty -∗
                      LCfgWP κ γt γf TermPost tid F exits caller_th'))))))))) :
    ▷ P ⊢@{IProp GF}
      LCfgWP κ γt γf TermPost tid F exits
        { stack := callers ++ [caller_fr], state := .Enabled, unwind_payloads := up } := by
  let self : Thread (BasicMem T) :=
    { stack := callers ++ [caller_fr], state := .Enabled, unwind_payloads := up }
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
    ihave H1 := LPlaceWP_elim κ γt γf (threadWP pc.env TermPost) _root_.MiniRust.Iris.NoErrPost tid $$ Hpl Hf Hp
    iapply wpi_wand $$ H1
    iintro %res1
    rcases res1 with ⟨⟨ret_place, ret_ty⟩, th1⟩
    iintro ⟨%hth1, Hf1, Hp1, ⟨%hal, %hmeta⟩, Huninit, Hvl_wand⟩
    subst th1
    isplitl [Huninit]; · iexact Huninit
    iintro Huninit'
    ihave Hvl := Hvl_wand $$ Huninit'
    ihave H2 := LValWP_elim κ γt γf (threadWP pc.env TermPost) _root_.MiniRust.Iris.NoErrPost tid $$ Hvl Hf1 Hp1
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
          live_place_pts_uninit T pc.env ret_place (.own 1) ret_ty ∗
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
      iintro ⟨%hth3, Hf3, Hp3, %callee_ret_ty, %hpure, Huninit_post, Hvals, #Hspec, Hpre, Hret_cont⟩
      subst th3
      have hrp : ret_place = { ptr := ThinPointer.widen ret_place.ptr.thin_pointer none, aligned := true } :=
        callExec_place_eq_widen_none ret_place hal hmeta
      iexists callee_ret_ty, ret_place.ptr.thin_pointer, callers, caller_fr, up
      isplitr
      · ipureintro
        exact ⟨hpure.1, hpure.2.1, hpure.2.2.1, hpure.2.2.2.1, hpure.2.2.2.2.1,
          hpure.2.2.2.2.2.1, hpure.2.2.2.2.2.2, rfl, hrp⟩
      isplitl [Hvals]; · iexact Hvals
      isplitr [Hpre Huninit_post Hf3 Hp3 Hret_cont HK']
      · iapply (lfn_spec_to_live_fn_spec pc TermPost callee_fn spec γt F); iexact Hspec
      isplitl [Hpre Hp3]; · iframe Hpre Hp3
      isplitl [Huninit_post]
      · have hcast : live_place_pts_uninit T pc.env ret_place (.own 1) ret_ty ⊢@{IProp GF}
            live_place_pts_uninit T pc.env
              { ptr := ThinPointer.widen ret_place.ptr.thin_pointer none, aligned := true }
              (.own 1) callee_ret_ty := by
          rw [← hrp]
          exact live_place_pts_uninit_cast_abi pc.env ret_place (.own 1)
            ret_ty callee_ret_ty hpure.2.2.2.2.1
        iapply hcast; iexact Huninit_post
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

/-- Direct `.Constant (.FnPointer fnName)` specialization of `lcfg_call_reborrow_uninit`. -/
theorem lcfg_call_fnName_reborrow_uninit {sem : SemCtx T GF pc} (hwide : Target.WidePtrWf T)
    (κ : InstCtx T GF pc sem) (γt : LLBCThreadId) (γf : GName)
    (TermPost : TerminationInfo → IProp GF)
    (tid : ThreadId) {F : CoPset} (exits : BbName → Thread (BasicMem T) → IProp GF)
    (callers : SpecList (StackFrame (BasicMem T))) (caller_fr : StackFrame (BasicMem T))
    (up : SpecList (ThinPointer (BasicProvenance Unit))) (blk : BasicBlock)
    (fnName : FnName) (fnPtrTy : _root_.MiniRust.Ty) (caller_conv : CallingConvention)
    (arguments : SpecList ArgumentExpr) (ret_expr : PlaceExpr)
    (nb : BbName) (ub : Option BbName) (callee_fn : Function) (spec : LFnSpec GF)
    (fnPtr : MrThinPtr) (P : IProp GF)
    (hbb : caller_fr.func.blocks.get caller_fr.next_block = some blk)
    (hlen_stmts : (caller_fr.next_stmt == blk.statements.len) = true)
    (hterm : blk.terminator = .Call (.Constant (.FnPointer fnName) fnPtrTy) caller_conv arguments ret_expr (some nb) ub)
    (hfn_prog : pc.env.prog.functions.get fnName = some callee_fn)
    (hfn_ptr : FnPtrDomValid pc.env fnName fnPtr)
    (hstep : P ⊢@{IProp GF}
      let self : Thread (BasicMem T) :=
        { stack := callers ++ [caller_fr], state := .Enabled, unwind_payloads := up }
      iprop(lfn_spec pc TermPost callee_fn spec ∗
        LPlaceWP κ γt γf (threadWP pc.env TermPost) _root_.MiniRust.Iris.NoErrPost tid ⊤ F F self ret_expr
          (fun ret_place ret_ty => iprop(
            ⌜ret_place.aligned = true ∧ ret_place.ptr.metadata = none⌝ ∗
            live_place_pts_uninit T pc.env ret_place (.own 1) ret_ty ∗
            (live_place_pts_uninit T pc.env ret_place (.own 1) ret_ty -∗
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
                  live_place_pts_uninit T pc.env ret_place (.own 1) ret_ty ∗
                  listSep (fun (v, ty) => val_valid T pc.env v ty) evalArgs ∗
                  spec.Pre γt evalArgs ∗
                  (∀ ret_val caller_th',
                    ⌜self.jumpToBlock nb = .ret caller_th'⌝ -∗
                    spec.Post γt ret_val -∗
                    live_place_pts T pc.env ret_place (.own 1) ret_val callee_ret_ty -∗
                    LCfgWP κ γt γf TermPost tid F exits caller_th')))))))) :
    ▷ P ⊢@{IProp GF}
      LCfgWP κ γt γf TermPost tid F exits
        { stack := callers ++ [caller_fr], state := .Enabled, unwind_payloads := up } := by
  let self : Thread (BasicMem T) :=
    { stack := callers ++ [caller_fr], state := .Enabled, unwind_payloads := up }
  refine lcfg_call_reborrow_uninit hwide κ γt γf TermPost tid exits callers caller_fr up blk
    (.Constant (.FnPointer fnName) fnPtrTy) caller_conv arguments ret_expr nb ub callee_fn spec P
    hbb hlen_stmts hterm ?_
  iintro HP
  icases hstep $$ HP with ⟨#Hspec, Hpl⟩
  iapply (LPlaceWP_wand κ γt γf (threadWP pc.env TermPost) _root_.MiniRust.Iris.NoErrPost tid) $$ [] Hpl
  iintro %ret_place %ret_ty ⟨%hal, Hun, Harg_w⟩
  isplitr; · ipureintro; exact hal
  isplitl [Hun]; · iexact Hun
  iintro Hun'
  ihave Hargs := Harg_w $$ Hun'
  ihave Hc := lval_const_fnPointer κ γt γf (threadWP pc.env TermPost)
    _root_.MiniRust.Iris.NoErrPost tid (E := ⊤) (F := F) self fnName fnPtrTy fnPtr hfn_ptr.1 $$ []
  · itrivial
  iapply (LValWP_wand κ γt γf (threadWP pc.env TermPost) _root_.MiniRust.Iris.NoErrPost tid) $$ [Hargs] Hc
  iintro %mv %_ %⟨hmv, _⟩
  isplitr
  · ipureintro
    subst hmv
    exact fnFromPtr_of_fn_ptrs_dom_basicMem pc.env fnName callee_fn fnPtr hfn_prog hfn_ptr.1 hfn_ptr.2
  iapply (LArgListWP_wand κ γt γf (threadWP pc.env TermPost) tid) $$ [] Hargs
  iintro %evalArgs ⟨%callee_ret_ty, %hpure, Hun_p, Hvals, Hpre, Hcont⟩
  iexists callee_ret_ty
  isplitr; · ipureintro; exact hpure
  isplitl [Hun_p]; · iexact Hun_p
  isplitl [Hvals]; · iexact Hvals
  isplitr [Hpre Hcont]; · iexact Hspec
  iframe Hpre Hcont

/-- Step through the unpacked `Call` post-return wrapper block `nextW` (`[.Validate mDest false]`
    or skipped validate, followed by `.Goto nextOut`) into `(nextOut, 0)`. -/
private theorem callExec_step_wrapper_unpacked
    {sem : SemCtx T GF pc} {ctx : AstFunCtx T GF pc sem} {ci : AstCallerInfo T ctx}
    {TermPost : TerminationInfo → IProp GF} {F : CoPset}
    {s0 : _root_.MiniRust.LLBC.Statement} {rest tail : List _root_.MiniRust.LLBC.Statement} {post : LAstPost T GF}
    {th0 : Thread (BasicMem T)} (pos : AstPos T ctx ci th0 (s0 :: rest ++ tail))
    (Rf : IProp GF) (outerExits : BbName → Thread (BasicMem T) → IProp GF)
    (nextW nextOut : Nat) (mDest : PolyPlaceExpr) (P_pts : IProp GF)
    (hnw : lookupBlock? ctx.pf.blocks nextW =
      some { statements := [.Validate mDest false], terminator := .Goto nextOut, kind := pos.expectedKind })
    (hrest : AstStmtsLower ctx.krate ctx.ptrSize pc.bundle ctx.pf ctx.sb.argCount
      (ctx.sb.locals.map (·.index)) true pos.inCleanup pos.canReturn pos.expectedKind
      pos.disabledBrks nextOut 0 pos.exits (rest ++ tail))
    {caller_th' : Thread (BasicMem T)}
    (hjmpW : th0.jumpToBlock ⟨mkName nextW⟩ = .ret caller_th') :
    let TailCont : IProp GF := iprop(
      ∀ (th' : Thread (BasicMem T)) (pos' : AstPos T ctx ci th' tail),
        ⌜pos'.exits = pos.exits ∧ pos'.inCleanup = pos.inCleanup ∧ pos'.canReturn = pos.canReturn ∧
          pos'.expectedKind = pos.expectedKind ∧ pos'.disabledBrks = pos.disabledBrks⌝ -∗
        Rf -∗ post.normal th' -∗ LCfgWP ctx.κ ci.γt ci.γf TermPost ci.tid F outerExits th')
    Rf -∗
    □ AstExitsMatch pos.exits (LAstPost.frameL Rf post) outerExits -∗
    TailCont -∗
    P_pts -∗
    (P_pts -∗
      ((∀ (thV : Thread (BasicMem T)) (mmDestV : PlaceExpr),
          ⌜Thread.SameRuntime th0 thV ∧
            PlaceInst T pc.bundle pc.env.prog ctx.tbl ctx.κ.monoEnv mDest mmDestV⌝ -∗
          LStmtWP ctx.κ ci.γt ci.γf (threadWP pc.env TermPost) _root_.MiniRust.Iris.NoErrPost ci.tid ⊤ F F thV
            (.Validate mmDestV false)
            (fun th2 => iprop(⌜th2 = thV⌝ ∗
              ∀ st' : AstState T ctx ci rest, ⌜Thread.SameRuntime th0 st'.th⌝ -∗
                LAstWP ctx ci TermPost F rest post st'))) ∧
        (∀ lid lty,
          ⌜mDest = .Local lid ∧ ctx.mfn.locals.get ⟨mkName lid⟩ = some lty ∧
            (!tyHasSafePtr lty) = true⌝ -∗
          ∀ st' : AstState T ctx ci rest, ⌜Thread.SameRuntime th0 st'.th⌝ -∗
            LAstWP ctx ci TermPost F rest post st'))) -∗
    LCfgWP ctx.κ ci.γt ci.γf TermPost ci.tid F outerExits caller_th' := by
  intro TailCont
  iintro HRf #HExits Hcont Hpts Hbranch
  obtain ⟨mbb_w, hmbb_w, hbi_w⟩ := astFunInst_lookupBlock? ctx.hinst hnw
  have hstd_w : BlockInst T pc.bundle pc.env.prog ctx.tbl ctx.κ.monoEnv ctx.mfn.locals
      { statements := [.Validate mDest false], terminator := .Goto nextOut, kind := pos.expectedKind } mbb_w := by
    cases hbi_w with
    | standard _ hs => exact hs
    | dropNoop _ _ _ _ _ _ _ _ _ _ hdt => cases hdt
    | dropCall _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hdt => cases hdt
  have hmterm_w : mbb_w.terminator = .Goto ⟨mkName nextOut⟩ := callReb_termInst_goto_eq hstd_w.term_ok
  have hjmpW_raw :
      ({ stack := ci.callers ++ [ci.caller_fr] ++ [pos.fr], state := .Enabled, unwind_payloads := ci.up } :
        Thread (BasicMem T)).jumpToBlock ⟨mkName nextW⟩ =
      .ret { stack := ci.callers ++ [ci.caller_fr] ++ [pos.fr.jumpToBlock ⟨mkName nextW⟩],
             state := .Enabled, unwind_payloads := ci.up } :=
    Thread.jumpToBlock_append_singleton (ci.callers ++ [ci.caller_fr]) pos.fr .Enabled ci.up ⟨mkName nextW⟩
  have hcaller_eq : caller_th' =
      { stack := ci.callers ++ [ci.caller_fr] ++ [pos.fr.jumpToBlock ⟨mkName nextW⟩],
        state := .Enabled, unwind_payloads := ci.up } := by
    rw [pos.hth_eq] at hjmpW; rw [hjmpW] at hjmpW_raw; exact _root_.Specr.ITree.ret.inj hjmpW_raw
  let frW := pos.fr.jumpToBlock ⟨mkName nextW⟩
  have hblk_w : frW.func.blocks.get frW.next_block = some mbb_w := by
    dsimp only [frW, StackFrame.jumpToBlock]; rw [pos.hfr_func]; exact hmbb_w
  have hsameW : Thread.SameRuntime th0 caller_th' := AstThreadAtEntry.toSameRuntime pos ⟨mkName nextW⟩ hjmpW
  obtain ⟨pbb_out, hpbb_out⟩ := astStmtsLower_lookupBlock? pos.hnormal_blk hrest
  have hbw := stmtListInst_elim_validate rfl hstd_w.stmts_ok
  rcases hbw with ⟨lid, lty, hloc_eq, hmfn_lid, hno_lid, hnil_inst⟩ |
    ⟨mmDestV, mRestV, hpiV, hmbb_s, hnil_inst⟩
  · have hmbb_nil : mbb_w.statements = [] := stmtListInst_elim_nil rfl hnil_inst
    have hlen_w : (frW.next_stmt == mbb_w.statements.len) = true := by
      simp [frW, StackFrame.jumpToBlock, hmbb_nil, SpecList.len]
    let th_out : Thread (BasicMem T) :=
      { stack := ci.callers ++ [ci.caller_fr] ++ [frW.jumpToBlock ⟨mkName nextOut⟩],
        state := .Enabled, unwind_payloads := ci.up }
    have hjmpOut : caller_th'.jumpToBlock ⟨mkName nextOut⟩ = .ret th_out := by
      rw [hcaller_eq]
      exact Thread.jumpToBlock_append_singleton (ci.callers ++ [ci.caller_fr]) frW .Enabled ci.up ⟨mkName nextOut⟩
    have hsameOut : Thread.SameRuntime caller_th' th_out := by
      rw [hcaller_eq] at hjmpOut ⊢
      exact Thread.SameRuntime_of_jumpToBlock (bb := ⟨mkName nextOut⟩) hjmpOut
    have hsame0 : Thread.SameRuntime th0 th_out := hsameW.trans hsameOut
    have hatW : AstThreadAtEntry ctx ci caller_th' := AstThreadAtEntry.of_pos_jumpToBlock pos ⟨mkName nextW⟩ hjmpW
    have hatOut : AstThreadAtEntry ctx ci th_out := AstThreadAtEntry.of_jumpToBlock hatW ⟨mkName nextOut⟩ hjmpOut
    have hcurOut : th_out.curBlock? = some ⟨mkName nextOut⟩ :=
      Thread.curBlock?_append_singleton (ci.callers ++ [ci.caller_fr])
        (frW.jumpToBlock ⟨mkName nextOut⟩) .Enabled ci.up
    let pos_out : AstPos T ctx ci th_out (rest ++ tail) :=
      astPos_of_entry hatOut hcurOut hpbb_out pos.hreg pos.hret_none pos.hnormal_blk hrest
    let st_out : AstState T ctx ci rest := ⟨th_out, ⟨tail, ⟨pos_out⟩⟩⟩
    rw [hcaller_eq]
    iapply (lcfg_goto ctx.κ ci.γt ci.γf TermPost ci.tid outerExits (ci.callers ++ [ci.caller_fr])
      frW ci.up mbb_w ⟨mkName nextOut⟩ hblk_w hlen_w hmterm_w)
    inext
    ihave Hskip_all := Hbranch $$ Hpts
    ihave Hskip := BI.and_elim_r $$ Hskip_all
    ihave Hwp_out := Hskip $$ %lid %lty [] %st_out []
    · ipureintro; exact ⟨hloc_eq, hmfn_lid, hno_lid⟩
    · ipureintro; exact hsame0
    iapply (last_wp_elim (st := st_out)
      (exits0 := pos.exits) (inCleanup0 := pos.inCleanup) (canReturn0 := pos.canReturn)
      (expectedKind0 := pos.expectedKind) (disabledBrks0 := pos.disabledBrks)
      Rf tail pos_out outerExits rfl ⟨rfl, rfl, rfl, rfl, rfl⟩) $$ Hwp_out HRf
    · imodintro; iexact HExits
    · iexact Hcont
  · have hmRest_nil : mRestV = [] := stmtListInst_elim_nil rfl hnil_inst
    subst hmRest_nil
    have hmbb_eq : mbb_w.statements = [.Validate mmDestV false] := hmbb_s
    have hne_w : (frW.next_stmt == mbb_w.statements.len) = false := by
      simp [frW, StackFrame.jumpToBlock, hmbb_eq, SpecList.len]
    have hstmt_w : mbb_w.statements.indexAtM frW.next_stmt = .ret (.Validate mmDestV false) := by
      simpa [frW, StackFrame.jumpToBlock, hmbb_eq] using
        specList_indexAtM_of_cons ([] : List _root_.MiniRust.Statement) (.Validate mmDestV false) []
    rw [hcaller_eq]
    iapply (LCfgWP_stmt ctx.κ ci.γt ci.γf TermPost ci.tid outerExits (ci.callers ++ [ci.caller_fr])
      frW ci.up mbb_w (.Validate mmDestV false) hblk_w hne_w hstmt_w)
    inext
    ihave Hval_all := Hbranch $$ Hpts
    ihave Hval_fn := BI.and_elim_l $$ Hval_all
    ihave Hval_stmt := Hval_fn $$ %caller_th' %mmDestV []
    · ipureintro; exact ⟨hsameW, hpiV⟩
    rw [← hcaller_eq]
    iapply (LStmtWP_wand ctx.κ ci.γt ci.γf (threadWP pc.env TermPost) _root_.MiniRust.Iris.NoErrPost ci.tid)
      $$ [HRf Hcont] Hval_stmt
    iintro %th1 ⟨%hth1, Hrest_wp⟩
    subst th1
    rw [hcaller_eq]
    let frW1 : StackFrame (BasicMem T) := { frW with next_stmt := frW.next_stmt + 1 }
    have hblk_w1 : frW1.func.blocks.get frW1.next_block = some mbb_w := by
      dsimp only [frW1]; exact hblk_w
    have hlen_w1 : (frW1.next_stmt == mbb_w.statements.len) = true := by
      simp [frW1, frW, StackFrame.jumpToBlock, hmbb_eq, SpecList.len]
    iexists (ci.callers ++ [ci.caller_fr]), frW
    isplitr; · ipureintro; exact ⟨rfl, rfl⟩
    dsimp only
    iapply (lcfg_goto ctx.κ ci.γt ci.γf TermPost ci.tid outerExits (ci.callers ++ [ci.caller_fr])
      frW1 ci.up mbb_w ⟨mkName nextOut⟩ hblk_w1 hlen_w1 hmterm_w)
    inext
    let th_out : Thread (BasicMem T) :=
      { stack := ci.callers ++ [ci.caller_fr] ++ [frW1.jumpToBlock ⟨mkName nextOut⟩],
        state := .Enabled, unwind_payloads := ci.up }
    have hjmpOut : ({ stack := ci.callers ++ [ci.caller_fr] ++ [frW1], state := .Enabled, unwind_payloads := ci.up } :
        Thread (BasicMem T)).jumpToBlock ⟨mkName nextOut⟩ = .ret th_out :=
      Thread.jumpToBlock_append_singleton (ci.callers ++ [ci.caller_fr]) frW1 .Enabled ci.up ⟨mkName nextOut⟩
    have hsameW1 : Thread.SameRuntime th0
        { stack := ci.callers ++ [ci.caller_fr] ++ [frW1], state := .Enabled, unwind_payloads := ci.up } := by
      rw [pos.hth_eq]
      exact ⟨ci.callers ++ [ci.caller_fr], pos.fr, frW1, ci.up, rfl, rfl, rfl, rfl, rfl, rfl⟩
    have hsameOut : Thread.SameRuntime
        { stack := ci.callers ++ [ci.caller_fr] ++ [frW1], state := .Enabled, unwind_payloads := ci.up } th_out :=
      Thread.SameRuntime_of_jumpToBlock (bb := ⟨mkName nextOut⟩) hjmpOut
    have hsame0 : Thread.SameRuntime th0 th_out := hsameW1.trans hsameOut
    have hatW1 : AstThreadAtEntry ctx ci th_out := by
      refine ⟨frW1.jumpToBlock ⟨mkName nextOut⟩, rfl, pos.hfr_func, pos.hfr_pop, rfl,
        pos.hfr_extra, pos.hfr_sorted, pos.hlocals_pf⟩
    have hcurOut : th_out.curBlock? = some ⟨mkName nextOut⟩ :=
      Thread.curBlock?_append_singleton (ci.callers ++ [ci.caller_fr])
        (frW1.jumpToBlock ⟨mkName nextOut⟩) .Enabled ci.up
    let pos_out : AstPos T ctx ci th_out (rest ++ tail) :=
      astPos_of_entry hatW1 hcurOut hpbb_out pos.hreg pos.hret_none pos.hnormal_blk hrest
    let st_out : AstState T ctx ci rest := ⟨th_out, ⟨tail, ⟨pos_out⟩⟩⟩
    ihave Hwp_out := Hrest_wp $$ %st_out []
    · ipureintro; exact hsame0
    iapply (last_wp_elim (st := st_out)
      (exits0 := pos.exits) (inCleanup0 := pos.inCleanup) (canReturn0 := pos.canReturn)
      (expectedKind0 := pos.expectedKind) (disabledBrks0 := pos.disabledBrks)
      Rf tail pos_out outerExits rfl ⟨rfl, rfl, rfl, rfl, rfl⟩) $$ Hwp_out HRf
    · imodintro; iexact HExits
    · iexact Hcont

private theorem callReb_termInst_call_direct_inv
    {sem : SemCtx T GF pc} {ctx : AstFunCtx T GF pc sem}
    {fp : _root_.MiniRust.LLBC.FnPtr} {callArgs : List _root_.MiniRust.LLBC.Operand}
    {callee : PolyCallee} {cc : CallingConvention}
    {cargs : List PolyArgumentExpr} {callDest : PolyPlaceExpr} {nextW : Nat} {uwTgt? : Option Nat}
    {mTerm : _root_.MiniRust.Terminator}
    (hdir : RegularDirectCall ctx fp)
    (hfp : FnPtrLowers ctx.krate ctx.ptrSize pc.bundle fp callee)
    (hcargs : CallArgsLowers ctx.krate ctx.ptrSize pc.bundle callArgs cargs)
    (ht : TermInst T pc.bundle pc.env.prog ctx.tbl ctx.κ.monoEnv
      (.Call callee cc cargs callDest (some nextW) uwTgt?) mTerm) :
    ∃ fnName mArgs mRet,
      CalleeInst T pc.bundle pc.env.prog ctx.tbl ctx.κ.monoEnv callee (some fnName) ∧
      ListRel (ArgInst T pc.bundle pc.env.prog ctx.tbl ctx.κ.monoEnv) cargs mArgs ∧
      PlaceInst T pc.bundle pc.env.prog ctx.tbl ctx.κ.monoEnv callDest mRet ∧
      mTerm = .Call (.Constant (.FnPointer fnName) (.Ptr .FnPtr)) cc mArgs mRet
        (some ⟨mkName nextW⟩) (uwTgt?.map (fun b => ⟨mkName b⟩)) := by
  have hnot_addr : ∀ {p : PolyPlaceExpr} {ptrTy : PolyTyId},
      CallArgsLowers ctx.krate ctx.ptrSize pc.bundle callArgs [.ByValue (.AddrOf p ptrTy)] → False := by
    intro p ptrTy h
    have hOp : ∀ {op : _root_.MiniRust.LLBC.Operand} {fuel : Nat},
        checkOperandLowersAux ctx.krate ctx.ptrSize pc.bundle op (.AddrOf p ptrTy) fuel = true → False := by
      intro op fuel ho
      cases fuel with
      | zero => simp [checkOperandLowersAux] at ho
      | succ fuel' =>
        cases op with
        | Copy mp | Move mp =>
          simp only [checkOperandLowersAux] at ho
          split at ho
          · simp at ho
          · cases mp.kind <;> simp at ho
        | Const co =>
          simp only [checkOperandLowersAux] at ho
          cases fuel' with
          | zero => simp [checkConstOperandLowers] at ho
          | succ _ =>
            cases hc : co.kind with
            | Repeat val cnt =>
              simp only [checkConstOperandLowers, hc] at ho
              cases cnt.kind <;> simp at ho
            | Adt vid fields =>
              cases vid with
              | some _ => simp [checkConstOperandLowers, hc] at ho
              | none =>
                simp only [checkConstOperandLowers, hc] at ho
                split at ho
                · cases fields <;> simp at ho
                · split at ho
                  · cases fields <;> simp at ho
                  · simp at ho
            | _ => simp [checkConstOperandLowers, hc] at ho
    cases callArgs with
    | nil => simp [CallArgsLowers, checkCallArgsLowers] at h
    | cons a rest =>
      cases rest with
      | cons _ _ => simp [CallArgsLowers, checkCallArgsLowers] at h
      | nil =>
        simp only [CallArgsLowers, checkCallArgsLowers, Bool.and_true] at h
        cases a with
        | Move mp =>
          simp only [checkCallArgLowers] at h
          split at h
          · exact hOp h
          · simp only [Bool.and_eq_true] at h; exact hOp h.2
        | Copy _ | Const _ => exact hOp h
  cases ht with
  | call _ _ _ _ _ _ fnName mArgs mRet hci hargs hret =>
    exact ⟨fnName, mArgs, mRet, hci, hargs, hret, rfl⟩
  | callNoopDestruct _ _ _ _ _ _ _ hci _ =>
    cases hci with
    | noopDestruct hres => exact absurd rfl (hdir callee .noopDestruct hfp hres).1
  | callElidedDestructGoto _ _ _ _ _ _ hex =>
    rcases hex with ⟨p, ptrTy, _, hcargs_eq, _, _⟩
    rw [hcargs_eq] at hcargs
    exact absurd hcargs hnot_addr
  | callDynByVal _ _ _ _ _ _ tid dt dc mid mt mc mtr da dad dsp data dnsa
      cacheKey _ rawRecvTy trampFn _ _ _ hres htramp _ _ _ _ =>
    exact absurd htramp
      ((hdir callee _ hfp hres).2 tid dt dc mid mt mc mtr da dad dsp data dnsa rfl cacheKey rawRecvTy trampFn)

private theorem callReb_termInst_callIndirect_inv
    {bundle : PolyBundle} {prog : Program} {tbl : MonoTables} {env : MonoEnv}
    {fnVal : PolyValueExpr} {cc : CallingConvention}
    {cargs : List PolyArgumentExpr} {callDest : PolyPlaceExpr}
    {nextW : Nat} {uwTgt? : Option Nat} {mTerm : _root_.MiniRust.Terminator}
    (ht : TermInst T bundle prog tbl env
      (.CallIndirect fnVal cc cargs callDest (some nextW) uwTgt?) mTerm) :
    ∃ mFn mArgs mRet,
      ValueInst T bundle prog tbl env fnVal mFn ∧
      ListRel (ArgInst T bundle prog tbl env) cargs mArgs ∧
      PlaceInst T bundle prog tbl env callDest mRet ∧
      mTerm = .Call mFn cc mArgs mRet (some ⟨mkName nextW⟩) (uwTgt?.map (fun b => ⟨mkName b⟩)) := by
  cases ht with
  | callIndirect _ _ _ _ _ _ mFn mArgs mRet hfn hargs hret =>
    exact ⟨mFn, mArgs, mRet, hfn, hargs, hret, rfl⟩

/-- `[P0-CALL-REBORROW]` Unpacked direct/trait `LAstWP` `.Call` rule returning `live_place_pts_uninit`
    into the pre-argument continuation and collecting it back after `LArgListWP`. -/
theorem last_call_lfn_reborrow_uninit
    {sem : SemCtx T GF pc} {ctx : AstFunCtx T GF pc sem} {ci : AstCallerInfo T ctx}
    {TermPost : TerminationInfo → IProp GF} {F : CoPset}
    {call : _root_.MiniRust.LLBC.Call} {dest : _root_.MiniRust.LLBC.Place} {onUnwind : _root_.MiniRust.LLBC.Block}
    {rest : List _root_.MiniRust.LLBC.Statement} {post : LAstPost T GF}
    {st : AstState T ctx ci (.Call call dest onUnwind :: rest)}
    (hnot_packed : placePackedMinAlignAny? ctx.krate dest = none)
    (fp : _root_.MiniRust.LLBC.FnPtr) (hfunc_eq : call.func = .Regular fp)
    (hdir : RegularDirectCall ctx fp)
    (hfn_dom : ∀ callee fnName,
      FnPtrLowers ctx.krate ctx.ptrSize pc.bundle fp callee →
      CalleeInst T pc.bundle pc.env.prog ctx.tbl ctx.κ.monoEnv callee (some fnName) →
      ∃ fnPtr, FnPtrDomValid pc.env fnName fnPtr)
    (spec : LFnSpec GF) (P : IProp GF)
    (hstep : P ⊢@{IProp GF}
      iprop(∀ (callee : PolyCallee) (cc : CallingConvention)
        (cargs : List PolyArgumentExpr) (mDest : PolyPlaceExpr)
        (fnName : FnName) (callee_fn : Function)
        (mArgs : List ArgumentExpr) (mmDest : PlaceExpr),
        ⌜FnPtrLowers ctx.krate ctx.ptrSize pc.bundle fp callee ∧
          checkCallRegularAbi ctx.krate fp cc = true ∧
          CallArgsLowers ctx.krate ctx.ptrSize pc.bundle call.args cargs ∧
          PlaceLowers ctx.krate ctx.ptrSize pc.bundle dest mDest ∧
          CalleeInst T pc.bundle pc.env.prog ctx.tbl ctx.κ.monoEnv callee (some fnName) ∧
          pc.env.prog.functions.get fnName = some callee_fn ∧
          ListRel (ArgInst T pc.bundle pc.env.prog ctx.tbl ctx.κ.monoEnv) cargs mArgs ∧
          PlaceInst T pc.bundle pc.env.prog ctx.tbl ctx.κ.monoEnv mDest mmDest⌝ -∗
        lfn_spec pc TermPost callee_fn spec ∗
        LPlaceWP ctx.κ ci.γt ci.γf (threadWP pc.env TermPost) _root_.MiniRust.Iris.NoErrPost ci.tid ⊤ F F st.th mmDest
          (fun ret_place ret_ty => iprop(
            ⌜ret_place.aligned = true ∧ ret_place.ptr.metadata = none⌝ ∗
            live_place_pts_uninit T pc.env ret_place (.own 1) ret_ty ∗
            (live_place_pts_uninit T pc.env ret_place (.own 1) ret_ty -∗
              LArgListWP ctx.κ ci.γt ci.γf (threadWP pc.env TermPost) ci.tid F F st.th mArgs
                (fun evalArgs => iprop(∃ callee_ret_ty,
                  ⌜Function.Wf T callee_fn pc.env.prog ∧
                    Function.localsValidSize T callee_fn = true ∧
                    cc = callee_fn.calling_convention ∧
                    callee_fn.locals.get callee_fn.ret = some callee_ret_ty ∧
                    checkAbiCompatibility ret_ty callee_ret_ty = .ret true ∧
                    callee_fn.args.length = evalArgs.length ∧
                    (∀ loc cval cty, (loc, cval, cty) ∈ callee_fn.args.zip evalArgs →
                      ∃ aty, callee_fn.locals.get loc = some aty ∧
                        checkAbiCompatibility cty aty = .ret true ∧
                        cty.Wf T pc.env.prog)⌝ ∗
                  live_place_pts_uninit T pc.env ret_place (.own 1) ret_ty ∗
                  listSep (fun (v, ty) => val_valid T pc.env v ty) evalArgs ∗
                  spec.Pre ci.γt evalArgs ∗
                  (∀ ret_val : MrValue,
                    spec.Post ci.γt ret_val -∗
                    live_place_pts T pc.env ret_place (.own 1) ret_val callee_ret_ty -∗
                    ((∀ (thV : Thread (BasicMem T)) (mmDestV : PlaceExpr),
                        ⌜Thread.SameRuntime st.th thV ∧
                          PlaceInst T pc.bundle pc.env.prog ctx.tbl ctx.κ.monoEnv mDest mmDestV⌝ -∗
                        LStmtWP ctx.κ ci.γt ci.γf (threadWP pc.env TermPost) _root_.MiniRust.Iris.NoErrPost ci.tid ⊤ F F thV
                          (.Validate mmDestV false)
                          (fun th2 => iprop(⌜th2 = thV⌝ ∗
                            ∀ st' : AstState T ctx ci rest, ⌜Thread.SameRuntime st.th st'.th⌝ -∗
                              LAstWP ctx ci TermPost F rest post st'))) ∧
                      (∀ lid lty,
                        ⌜mDest = .Local lid ∧ ctx.mfn.locals.get ⟨mkName lid⟩ = some lty ∧
                          (!tyHasSafePtr lty) = true⌝ -∗
                        ∀ st' : AstState T ctx ci rest, ⌜Thread.SameRuntime st.th st'.th⌝ -∗
                          LAstWP ctx ci TermPost F rest post st')))))))))) :
    ▷ P ⊢@{IProp GF}
      LAstWP ctx ci TermPost F (.Call call dest onUnwind :: rest) post st := by
  iintro HP
  unfold LAstWP
  iintro %Rf %tail %pos %outerExits HRf #HExits Hcont
  rcases astStmtsLower_call_inv pos.hlower with
    ⟨nextW, nextOut, uwTgt?, isPackedDest, retTmp?, fullSs, nextStmts, term, mDest, callDest,
      hpbb2, _, hpl, hpk, hterm_disj, hdest_disj, hnw, _, hrest⟩
  have hpk_f : isPackedDest = false := by rw [hpk, hnot_packed]; rfl
  obtain ⟨_, _, hdrop, hcd_eq, hns_eq⟩ :
      isPackedDest = false ∧ retTmp? = none ∧ fullSs.drop pos.stmtIdx = [] ∧
      callDest = mDest ∧ nextStmts = [.Validate mDest false] := by
    rcases hdest_disj with h | ⟨hpk_t, _⟩
    · exact h
    · rw [hpk_f] at hpk_t; exact absurd hpk_t Bool.false_ne_true
  rcases hcd_eq with rfl
  subst hns_eq
  obtain ⟨callee, cc, cargs, fp0, hterm_eq, hfunc0, hfp, habi, hcargs⟩ :
      ∃ callee cc cargs fp0,
        term = .Call callee cc cargs callDest (some nextW) uwTgt? ∧
        call.func = .Regular fp0 ∧
        FnPtrLowers ctx.krate ctx.ptrSize pc.bundle fp0 callee ∧
        checkCallRegularAbi ctx.krate fp0 cc = true ∧
        CallArgsLowers ctx.krate ctx.ptrSize pc.bundle call.args cargs := by
    rcases hterm_disj with h | ⟨_, _, _, _, hfunc_cases, _⟩
    · exact h
    · rw [hfunc_eq] at hfunc_cases
      rcases hfunc_cases with ⟨_, _, hc, _⟩ | ⟨_, hc, _⟩ <;> cases hc
  rw [hfunc_eq] at hfunc0; injection hfunc0 with hfp_eq; subst hfp_eq
  subst hterm_eq
  have hpbb_eq : pos.pbb = PolyBasicBlock.mk fullSs
      (.Call callee cc cargs callDest (some nextW) uwTgt?) pos.expectedKind := by
    rw [pos.hpbb] at hpbb2; exact Option.some.inj hpbb2
  have hisDrop : isPolyDropTerm pos.pbb.terminator = false := by rw [hpbb_eq]; rfl
  have hdrop_pos : List.drop pos.stmtIdx pos.pbb.statements = [] := by rw [hpbb_eq]; exact hdrop
  obtain ⟨hblk, hlen, hti, _⟩ := astPos_block_end_standard pos hisDrop hdrop_pos
  rw [hpbb_eq] at hti
  obtain ⟨fnName, mArgs, mmDest, hci, hargs_inst, hdest_inst, hmterm_eq⟩ :=
    callReb_termInst_call_direct_inv hdir hfp hcargs hti
  obtain ⟨callee_fn, hfn_prog⟩ := calleeInst_some_fn hci
  obtain ⟨fnPtr, hfn_ptr⟩ := hfn_dom callee fnName hfp hci
  have hth_eq := pos.hth_eq
  conv => rhs; rw [hth_eq]
  iapply (lcfg_call_fnName_reborrow_uninit ctx.hwide ctx.κ ci.γt ci.γf TermPost ci.tid outerExits
    (ci.callers ++ [ci.caller_fr]) pos.fr ci.up pos.mbb fnName (.Ptr .FnPtr) cc mArgs mmDest
    ⟨mkName nextW⟩ (uwTgt?.map (fun b => ⟨mkName b⟩)) callee_fn spec fnPtr
    iprop(P ∗ Rf ∗ (∀ (th' : Thread (BasicMem T)) (pos' : AstPos T ctx ci th' tail),
      ⌜pos'.exits = pos.exits ∧ pos'.inCleanup = pos.inCleanup ∧ pos'.canReturn = pos.canReturn ∧
        pos'.expectedKind = pos.expectedKind ∧ pos'.disabledBrks = pos.disabledBrks⌝ -∗
      Rf -∗ post.normal th' -∗ LCfgWP ctx.κ ci.γt ci.γf TermPost ci.tid F outerExits th') ∗
      □ AstExitsMatch pos.exits (LAstPost.frameL Rf post) outerExits)
    hblk hlen hmterm_eq hfn_prog hfn_ptr)
  · iintro ⟨HP', HRf', Hcont', #HExits'⟩
    ihave Hpre := hstep $$ HP' %callee %cc %cargs %callDest %fnName %callee_fn %mArgs %mmDest []
    · ipureintro; exact ⟨hfp, habi, hcargs, hpl, hci, hfn_prog, hargs_inst, hdest_inst⟩
    icases Hpre with ⟨#Hspec, Hpl'⟩
    isplitr [HRf' Hcont' Hpl']; · iexact Hspec
    rw [← hth_eq]
    iapply (LPlaceWP_wand ctx.κ ci.γt ci.γf (threadWP pc.env TermPost) _root_.MiniRust.Iris.NoErrPost ci.tid) $$
      [HRf' Hcont'] Hpl'
    iintro %ret_place %ret_ty ⟨%halm, Hun, Harg_w⟩
    isplitr; · ipureintro; exact halm
    isplitl [Hun]; · iexact Hun
    iintro Hun'
    ihave Hargs := Harg_w $$ Hun'
    iapply (LArgListWP_wand ctx.κ ci.γt ci.γf (threadWP pc.env TermPost) ci.tid) $$
      [HRf' Hcont'] Hargs
    iintro %evalArgs ⟨%callee_ret_ty, %hpure, Hun_p, Hvals, Hpre_c, Hbranch⟩
    iexists callee_ret_ty
    isplitr; · ipureintro; exact hpure
    isplitl [Hun_p]; · iexact Hun_p
    isplitl [Hvals]; · iexact Hvals
    isplitl [Hpre_c]; · iexact Hpre_c
    iintro %ret_val %caller_th' %hjmpW Hpost_c Hpts_c
    iapply (callExec_step_wrapper_unpacked pos Rf outerExits nextW nextOut callDest
      (live_place_pts T pc.env ret_place (.own 1) ret_val callee_ret_ty) hnw hrest hjmpW)
      $$ HRf' [] Hcont' Hpts_c (Hbranch $$ Hpost_c)
    · imodintro; iexact HExits'
  · inext
    iframe HP HRf Hcont
    imodintro; iexact HExits

/-- `[P0-CALL-REBORROW]` Unpacked indirect `LAstWP` `.Call` rule returning `live_place_pts_uninit`
    into the `LValWP` / `LArgListWP` continuation and collecting it back after `LArgListWP`. -/
theorem last_call_indirect_reborrow_uninit
    {sem : SemCtx T GF pc} {ctx : AstFunCtx T GF pc sem} {ci : AstCallerInfo T ctx}
    {TermPost : TerminationInfo → IProp GF} {F : CoPset}
    {call : _root_.MiniRust.LLBC.Call} {dest : _root_.MiniRust.LLBC.Place} {onUnwind : _root_.MiniRust.LLBC.Block}
    {rest : List _root_.MiniRust.LLBC.Statement} {post : LAstPost T GF}
    {st : AstState T ctx ci (.Call call dest onUnwind :: rest)}
    (hnot_packed : placePackedMinAlignAny? ctx.krate dest = none)
    (hind : (∃ p, call.func = .Move p) ∨ (∃ c, call.func = .Const c))
    (callee_fn : Function) (spec : LFnSpec GF) (P : IProp GF)
    (hstep : P ⊢@{IProp GF}
      ∀ (fnVal : PolyValueExpr) (cc : CallingConvention)
        (cargs : List PolyArgumentExpr) (mDest : PolyPlaceExpr)
        (mFn : ValueExpr) (mArgs : List ArgumentExpr) (mmDest : PlaceExpr),
        ⌜((∃ p mp, call.func = .Move p ∧ PlaceLowers ctx.krate ctx.ptrSize pc.bundle p mp ∧ fnVal = .Load mp) ∨
           (∃ c, call.func = .Const c ∧ OperandLowers ctx.krate ctx.ptrSize pc.bundle (.Const c) fnVal)) ∧
          checkCallIndirectAbi ctx.sb.argCount call.func cc = true ∧
          CallArgsLowers ctx.krate ctx.ptrSize pc.bundle call.args cargs ∧
          PlaceLowers ctx.krate ctx.ptrSize pc.bundle dest mDest ∧
          ValueInst T pc.bundle pc.env.prog ctx.tbl ctx.κ.monoEnv fnVal mFn ∧
          ListRel (ArgInst T pc.bundle pc.env.prog ctx.tbl ctx.κ.monoEnv) cargs mArgs ∧
          PlaceInst T pc.bundle pc.env.prog ctx.tbl ctx.κ.monoEnv mDest mmDest⌝ -∗
        LPlaceWP ctx.κ ci.γt ci.γf (threadWP pc.env TermPost) _root_.MiniRust.Iris.NoErrPost ci.tid ⊤ F F st.th mmDest
          (fun ret_place ret_ty => iprop(
            ⌜ret_place.aligned = true ∧ ret_place.ptr.metadata = none⌝ ∗
            live_place_pts_uninit T pc.env ret_place (.own 1) ret_ty ∗
            (live_place_pts_uninit T pc.env ret_place (.own 1) ret_ty -∗
              LValWP ctx.κ ci.γt ci.γf (threadWP pc.env TermPost) _root_.MiniRust.Iris.NoErrPost ci.tid ⊤ F F st.th mFn
                (fun callee_val _ => iprop(
                  ⌜ExceptT.run (pc.env.fnFromPtr callee_val) = .ret (.ok callee_fn)⌝ ∗
                  LArgListWP ctx.κ ci.γt ci.γf (threadWP pc.env TermPost) ci.tid F F st.th mArgs
                    (fun evalArgs => iprop(∃ callee_ret_ty,
                      ⌜Function.Wf T callee_fn pc.env.prog ∧
                        Function.localsValidSize T callee_fn = true ∧
                        cc = callee_fn.calling_convention ∧
                        callee_fn.locals.get callee_fn.ret = some callee_ret_ty ∧
                        checkAbiCompatibility ret_ty callee_ret_ty = .ret true ∧
                        callee_fn.args.length = evalArgs.length ∧
                        (∀ loc cval cty, (loc, cval, cty) ∈ callee_fn.args.zip evalArgs →
                          ∃ aty, callee_fn.locals.get loc = some aty ∧
                            checkAbiCompatibility cty aty = .ret true ∧
                            cty.Wf T pc.env.prog)⌝ ∗
                      live_place_pts_uninit T pc.env ret_place (.own 1) ret_ty ∗
                      listSep (fun (v, ty) => val_valid T pc.env v ty) evalArgs ∗
                      lfn_spec pc TermPost callee_fn spec ∗
                      spec.Pre ci.γt evalArgs ∗
                      (∀ ret_val : MrValue,
                        spec.Post ci.γt ret_val -∗
                        live_place_pts T pc.env ret_place (.own 1) ret_val callee_ret_ty -∗
                        ((∀ (thV : Thread (BasicMem T)) (mmDestV : PlaceExpr),
                            ⌜Thread.SameRuntime st.th thV ∧
                              PlaceInst T pc.bundle pc.env.prog ctx.tbl ctx.κ.monoEnv mDest mmDestV⌝ -∗
                            LStmtWP ctx.κ ci.γt ci.γf (threadWP pc.env TermPost) _root_.MiniRust.Iris.NoErrPost ci.tid ⊤ F F thV
                              (.Validate mmDestV false)
                              (fun th2 => iprop(⌜th2 = thV⌝ ∗
                                ∀ st' : AstState T ctx ci rest, ⌜Thread.SameRuntime st.th st'.th⌝ -∗
                                  LAstWP ctx ci TermPost F rest post st'))) ∧
                          (∀ lid lty,
                            ⌜mDest = .Local lid ∧ ctx.mfn.locals.get ⟨mkName lid⟩ = some lty ∧
                              (!tyHasSafePtr lty) = true⌝ -∗
                            ∀ st' : AstState T ctx ci rest, ⌜Thread.SameRuntime st.th st'.th⌝ -∗
                              LAstWP ctx ci TermPost F rest post st'))))))))))) :
    ▷ P ⊢@{IProp GF}
      LAstWP ctx ci TermPost F (.Call call dest onUnwind :: rest) post st := by
  iintro HP
  unfold LAstWP
  iintro %Rf %tail %pos %outerExits HRf #HExits Hcont
  rcases astStmtsLower_call_inv pos.hlower with
    ⟨nextW, nextOut, uwTgt?, isPackedDest, retTmp?, fullSs, nextStmts, term, mDest, callDest,
      hpbb2, _, hpl, hpk, hterm_disj, hdest_disj, hnw, _, hrest⟩
  have hpk_f : isPackedDest = false := by rw [hpk, hnot_packed]; rfl
  obtain ⟨_, _, hdrop, hcd_eq, hns_eq⟩ :
      isPackedDest = false ∧ retTmp? = none ∧ fullSs.drop pos.stmtIdx = [] ∧
      callDest = mDest ∧ nextStmts = [.Validate mDest false] := by
    rcases hdest_disj with h | ⟨hpk_t, _⟩
    · exact h
    · rw [hpk_f] at hpk_t; exact absurd hpk_t Bool.false_ne_true
  rcases hcd_eq with rfl
  subst hns_eq
  obtain ⟨fnVal, cc, cargs, hterm_eq, hfunc_cases, habi, hcargs⟩ :
      ∃ fnVal cc cargs,
        term = .CallIndirect fnVal cc cargs callDest (some nextW) uwTgt? ∧
        ((∃ p mp, call.func = .Move p ∧ PlaceLowers ctx.krate ctx.ptrSize pc.bundle p mp ∧ fnVal = .Load mp) ∨
          (∃ c, call.func = .Const c ∧ OperandLowers ctx.krate ctx.ptrSize pc.bundle (.Const c) fnVal)) ∧
        checkCallIndirectAbi ctx.sb.argCount call.func cc = true ∧
        CallArgsLowers ctx.krate ctx.ptrSize pc.bundle call.args cargs := by
    rcases hterm_disj with ⟨_, _, _, _, _, hreg_eq, _⟩ | h
    · rcases hind with ⟨_, hm⟩ | ⟨_, hc⟩
      · rw [hreg_eq] at hm; cases hm
      · rw [hreg_eq] at hc; cases hc
    · exact h
  subst hterm_eq
  have hpbb_eq : pos.pbb = PolyBasicBlock.mk fullSs
      (.CallIndirect fnVal cc cargs callDest (some nextW) uwTgt?) pos.expectedKind := by
    rw [pos.hpbb] at hpbb2; exact Option.some.inj hpbb2
  have hisDrop : isPolyDropTerm pos.pbb.terminator = false := by rw [hpbb_eq]; rfl
  have hdrop_pos : List.drop pos.stmtIdx pos.pbb.statements = [] := by rw [hpbb_eq]; exact hdrop
  obtain ⟨hblk, hlen, hti, _⟩ := astPos_block_end_standard pos hisDrop hdrop_pos
  rw [hpbb_eq] at hti
  obtain ⟨mFn, mArgs, mmDest, hfn_inst, hargs_inst, hdest_inst, hmterm_eq⟩ :=
    callReb_termInst_callIndirect_inv hti
  have hth_eq := pos.hth_eq
  conv => rhs; rw [hth_eq]
  iapply (lcfg_call_reborrow_uninit ctx.hwide ctx.κ ci.γt ci.γf TermPost ci.tid outerExits
    (ci.callers ++ [ci.caller_fr]) pos.fr ci.up pos.mbb mFn cc mArgs mmDest
    ⟨mkName nextW⟩ (uwTgt?.map (fun b => ⟨mkName b⟩)) callee_fn spec
    iprop(P ∗ Rf ∗ (∀ (th' : Thread (BasicMem T)) (pos' : AstPos T ctx ci th' tail),
      ⌜pos'.exits = pos.exits ∧ pos'.inCleanup = pos.inCleanup ∧ pos'.canReturn = pos.canReturn ∧
        pos'.expectedKind = pos.expectedKind ∧ pos'.disabledBrks = pos.disabledBrks⌝ -∗
      Rf -∗ post.normal th' -∗ LCfgWP ctx.κ ci.γt ci.γf TermPost ci.tid F outerExits th') ∗
      □ AstExitsMatch pos.exits (LAstPost.frameL Rf post) outerExits)
    hblk hlen hmterm_eq)
  · iintro ⟨HP', HRf', Hcont', #HExits'⟩
    ihave Hpl' := hstep $$ HP' %fnVal %cc %cargs %callDest %mFn %mArgs %mmDest []
    · ipureintro; exact ⟨hfunc_cases, habi, hcargs, hpl, hfn_inst, hargs_inst, hdest_inst⟩
    rw [← hth_eq]
    iapply (LPlaceWP_wand ctx.κ ci.γt ci.γf (threadWP pc.env TermPost) _root_.MiniRust.Iris.NoErrPost ci.tid) $$
      [HRf' Hcont'] Hpl'
    iintro %ret_place %ret_ty ⟨%halm, Hun, Hfn_w⟩
    isplitr; · ipureintro; exact halm
    isplitl [Hun]; · iexact Hun
    iintro Hun'
    ihave Hfn := Hfn_w $$ Hun'
    iapply (LValWP_wand ctx.κ ci.γt ci.γf (threadWP pc.env TermPost) _root_.MiniRust.Iris.NoErrPost ci.tid) $$
      [HRf' Hcont'] Hfn
    iintro %callee_val %_ ⟨%hfrom, Hargs⟩
    isplitr; · ipureintro; exact hfrom
    iapply (LArgListWP_wand ctx.κ ci.γt ci.γf (threadWP pc.env TermPost) ci.tid) $$
      [HRf' Hcont'] Hargs
    iintro %evalArgs ⟨%callee_ret_ty, %hpure, Hun_p, Hvals, #Hspec_c, Hpre_c, Hbranch⟩
    iexists callee_ret_ty
    isplitr; · ipureintro; exact hpure
    isplitl [Hun_p]; · iexact Hun_p
    isplitl [Hvals]; · iexact Hvals
    isplitr [Hpre_c Hbranch HRf' Hcont']; · iexact Hspec_c
    isplitl [Hpre_c]; · iexact Hpre_c
    iintro %ret_val %caller_th' %hjmpW Hpost_c Hpts_c
    iapply (callExec_step_wrapper_unpacked pos Rf outerExits nextW nextOut callDest
      (live_place_pts T pc.env ret_place (.own 1) ret_val callee_ret_ty) hnw hrest hjmpW)
      $$ HRf' [] Hcont' Hpts_c (Hbranch $$ Hpost_c)
    · imodintro; iexact HExits'
  · inext
    iframe HP HRf Hcont
    imodintro; iexact HExits

/-- `[P0-CALL-REBORROW]` Cell 1 (`Regular fp` × `unpacked dest`) over `last_call_lfn_reborrow_uninit`
    with `pcellPark` + `loanAddrTok` existential-`binds` bridging. -/
theorem mkExecCallCore_regular_unpacked_reborrow
    {sem : SemCtx T GF pc} {krate : Crate} {fd : FunDecl}
    {adtMap : AdtCarrierMap} {aliasFuel : Nat}
    {l1Env : CrateL1Env Eff krate fd adtMap aliasFuel}
    (sc : CharonStateCtx T GF Eff pc krate fd)
    (ctx : AstFunCtx T GF pc sem) (ci : AstCallerInfo T ctx)
    (TermPost : TerminationInfo → IProp GF)
    (tbl : MonoTables) (fnEnv : CrateFnEnv T GF Eff pc krate)
    (hvalid : ValidHiInst T GF Eff pc krate fd adtMap aliasFuel l1Env)
    (callees : CalleeSpecTable Eff krate fd adtMap aliasFuel)
    (hcallees : CalleeSpecsSound pc tbl TermPost sc.MSpecs hvalid fnEnv callees)
    {extPin : CharonExtPinHook T GF sc}
    (fr : StackFrame (BasicMem T))
    {Ω Ω_dest : SymState}
    {c : MiniRust.LLBC.Reg.Call} {dest : MiniRust.LLBC.Reg.Place} {uw : MiniRust.LLBC.Reg.Block}
    {entry : CallSpecEntry Eff krate sc.ctx}
    {it_dest : SymExecEnv sc.ctx → _root_.ITree.ITree (termE ⊕ₑ Eff) (SymExecEnv sc.ctx)}
    {argVals : List SymVal} {v_ret : SymVal}
    {Ω_args Ω_mid : SymState}
    {it_args : SymExecEnv sc.ctx →
      _root_.ITree.ITree (termE ⊕ₑ Eff) (SymExecEnv sc.ctx × rightProdType (entry.inputTys.map sc.ctx.carrier))}
    (matchAbs : CallSiteAbsMatch krate sc.opaqueAdts fd Ω_args Ω_mid entry.info argVals v_ret)
    {rest : List _root_.MiniRust.LLBC.Statement} {post : LAstPost T GF}
    (st : AstState T ctx ci (.Call c.erase dest.erase uw.erase :: rest))
    (hsc_ctx : sc.ctx = hvalid.ctx)
    (hnot_packed : placePackedMinAlignAny? ctx.krate dest.erase = none)
    (fp : MiniRust.LLBC.Reg.FnPtr) (hfunc_eq : c.func = .Regular fp)
    (hdir : RegularDirectCall ctx fp.erase)
    (hfn_dom : ∀ callee fnName,
      FnPtrLowers ctx.krate ctx.ptrSize pc.bundle fp.erase callee →
      CalleeInst T pc.bundle pc.env.prog ctx.tbl ctx.κ.monoEnv callee (some fnName) →
      ∃ fnPtr, FnPtrDomValid pc.env fnName fnPtr)
    (hlower_res : ∀ callee fnName,
      FnPtrLowers ctx.krate ctx.ptrSize pc.bundle fp.erase callee →
      CalleeInst T pc.bundle pc.env.prog ctx.tbl ctx.κ.monoEnv callee (some fnName) →
      hcallees.callResolvesTo c.func fnName)
    (Ψ_call : SymExecEnv sc.ctx → IProp GF)
    (hPreAndPost :
      let hc := hsc_ctx.trans hcallees.hstd
      let e_std := callSpecEntryToStd hc entry
      let f_std := fun a_args =>
        cast (by simp only [CallSpecResult, e_std.hsigOut])
          (e_std.callModel (cast (by simp [e_std.hsigIn]) a_args))
      ∀ (callee : PolyCallee) (cc : CallingConvention)
        (cargs : List PolyArgumentExpr) (mDest : PolyPlaceExpr)
        (fnName : FnName) (callee_fn : Function)
        (mArgs : List ArgumentExpr) (mmDest : PlaceExpr)
        (env_exec : SymExecEnv sc.ctx),
        FnPtrLowers ctx.krate ctx.ptrSize pc.bundle fp.erase callee ∧
          checkCallRegularAbi ctx.krate fp.erase cc = true ∧
          CallArgsLowers ctx.krate ctx.ptrSize pc.bundle c.erase.args cargs ∧
          PlaceLowers ctx.krate ctx.ptrSize pc.bundle dest.erase mDest ∧
          CalleeInst T pc.bundle pc.env.prog ctx.tbl ctx.κ.monoEnv callee (some fnName) ∧
          pc.env.prog.functions.get fnName = some callee_fn ∧
          ListRel (ArgInst T pc.bundle pc.env.prog ctx.tbl ctx.κ.monoEnv) cargs mArgs ∧
          PlaceInst T pc.bundle pc.env.prog ctx.tbl ctx.κ.monoEnv mDest mmDest →
        CharonSimInvCall sc ci TermPost fr Ω env_exec extPin -∗
        wpWith (sc.MSpecs ci.γt) ⊤ TermPost
          (do
            let env₀ ← it_dest env_exec
            let (env₁, argTup) ← it_args env₀
            let callRes ← entry.callModel argTup
            pure (applyCallPostEnv sc.ctx matchAbs env₁ callRes)) Ψ_call -∗
        (∀ env_call (fr_post : StackFrame (BasicMem T)) (st' : AstState T ctx ci rest),
          ⌜Thread.SameRuntime st.th st'.th ∧
            st'.th = { stack := (ci.callers ++ [ci.caller_fr]) ++ [fr_post],
                       state := .Enabled, unwind_payloads := ci.up }⌝ -∗
          Ψ_call env_call -∗
          CharonSimInvCall sc ci TermPost fr_post Ω_dest env_call extPin -∗
          LAstWP ctx ci TermPost ci.entryMask rest post st') -∗
        LPlaceWP ctx.κ ci.γt ci.γf (threadWP pc.env TermPost) _root_.MiniRust.Iris.NoErrPost
          ci.tid ⊤ ci.entryMask ci.entryMask st.th mmDest
          (fun ret_place ret_ty => iprop(
            ⌜ret_place.aligned = true ∧ ret_place.ptr.metadata = none⌝ ∗
            live_place_pts_uninit T pc.env ret_place (.own 1) ret_ty ∗
            (live_place_pts_uninit T pc.env ret_place (.own 1) ret_ty -∗
              LArgListWP ctx.κ ci.γt ci.γf (threadWP pc.env TermPost) ci.tid ci.entryMask ci.entryMask st.th mArgs
                (fun evalArgs => iprop(∃ callee_ret_ty,
                  ⌜Function.Wf T callee_fn pc.env.prog ∧
                    Function.localsValidSize T callee_fn = true ∧
                    cc = callee_fn.calling_convention ∧
                    callee_fn.locals.get callee_fn.ret = some callee_ret_ty ∧
                    checkAbiCompatibility ret_ty callee_ret_ty = .ret true ∧
                    callee_fn.args.length = evalArgs.length ∧
                    (∀ loc cval cty, (loc, cval, cty) ∈ callee_fn.args.zip evalArgs →
                      ∃ aty, callee_fn.locals.get loc = some aty ∧
                        checkAbiCompatibility cty aty = .ret true ∧
                        cty.Wf T pc.env.prog)⌝ ∗
                  live_place_pts_uninit T pc.env ret_place (.own 1) ret_ty ∗
                  listSep (fun (v, ty) => val_valid T pc.env v ty) evalArgs ∗
                  ∃ binds : AeneasCallBinds T GF Eff pc hvalid.stdCtx e_std.info,
                    (aeneasSigFnSpec hvalid.env hvalid.stdCtx (hcallees.hstd ▸ hvalid.bridge)
                      sc.MSpecs TermPost e_std.info f_std binds fnEnv.opaqueSpec).Pre ci.γt evalArgs ∗
                    (∀ (ret_val : MrValue) (mDest' : PolyPlaceExpr) (callee_ret_ty' : _root_.MiniRust.Ty),
                      (aeneasSigFnSpec hvalid.env hvalid.stdCtx (hcallees.hstd ▸ hvalid.bridge)
                        sc.MSpecs TermPost e_std.info f_std binds fnEnv.opaqueSpec).Post ci.γt ret_val -∗
                      ⌜PlaceLowers ctx.krate ctx.ptrSize pc.bundle dest.erase mDest' ∧
                        ∃ callee' fnName' callee_fn',
                          FnPtrLowers ctx.krate ctx.ptrSize pc.bundle fp.erase callee' ∧
                          CalleeInst T pc.bundle pc.env.prog ctx.tbl ctx.κ.monoEnv callee' (some fnName') ∧
                          pc.env.prog.functions.get fnName' = some callee_fn' ∧
                          Function.Wf T callee_fn' pc.env.prog ∧
                          callee_fn'.locals.get callee_fn'.ret = some callee_ret_ty'⌝ -∗
                      live_place_pts T pc.env ret_place (.own 1) ret_val callee_ret_ty' -∗
                      ((∀ (thV : Thread (BasicMem T)) (mmDestV : PlaceExpr),
                          ⌜Thread.SameRuntime st.th thV ∧
                            PlaceInst T pc.bundle pc.env.prog ctx.tbl ctx.κ.monoEnv mDest' mmDestV⌝ -∗
                          LStmtWP ctx.κ ci.γt ci.γf (threadWP pc.env TermPost) _root_.MiniRust.Iris.NoErrPost
                            ci.tid ⊤ ci.entryMask ci.entryMask thV (.Validate mmDestV false)
                            (fun th2 => iprop(⌜th2 = thV⌝ ∗
                              ∀ st' : AstState T ctx ci rest, ⌜Thread.SameRuntime st.th st'.th⌝ -∗
                                LAstWP ctx ci TermPost ci.entryMask rest post st'))) ∧
                        (∀ lid lty,
                          ⌜mDest' = .Local lid ∧ ctx.mfn.locals.get ⟨mkName lid⟩ = some lty ∧
                            (!tyHasSafePtr lty) = true⌝ -∗
                          ∀ st' : AstState T ctx ci rest, ⌜Thread.SameRuntime st.th st'.th⌝ -∗
                            LAstWP ctx ci TermPost ci.entryMask rest post st'))))))))) :
    let hc := hsc_ctx.trans hcallees.hstd
    let e_std := callSpecEntryToStd hc entry
    let f_std := fun a_args =>
      cast (by simp only [CallSpecResult, e_std.hsigOut])
        (e_std.callModel (cast (by simp [e_std.hsigIn]) a_args))
    (□ ▷ ∀ (fnName : FnName) (mfn : Function)
        (binds : AeneasCallBinds T GF Eff pc hvalid.stdCtx e_std.info),
      ⌜hcallees.callResolvesTo c.func fnName ∧
        pc.env.prog.functions.get fnName = some mfn⌝ -∗
      lfn_spec pc TermPost mfn
        (aeneasSigFnSpec hvalid.env hvalid.stdCtx (hcallees.hstd ▸ hvalid.bridge)
          sc.MSpecs TermPost e_std.info f_std binds fnEnv.opaqueSpec)) -∗
    ▷ LUpd1 ctx.κ ci.γt ci.γf ⊤ ci.entryMask
      iprop(∃ env_exec : SymExecEnv sc.ctx,
        CharonSimInvCall sc ci TermPost fr Ω env_exec extPin ∗
        wpWith (sc.MSpecs ci.γt) ⊤ TermPost
          (do
            let env₀ ← it_dest env_exec
            let (env₁, argTup) ← it_args env₀
            let callRes ← entry.callModel argTup
            pure (applyCallPostEnv sc.ctx matchAbs env₁ callRes)) Ψ_call ∗
        (∀ env_call (fr_post : StackFrame (BasicMem T)) (st' : AstState T ctx ci rest),
          ⌜Thread.SameRuntime st.th st'.th ∧
            st'.th = { stack := (ci.callers ++ [ci.caller_fr]) ++ [fr_post],
                       state := .Enabled, unwind_payloads := ci.up }⌝ -∗
          Ψ_call env_call -∗
          CharonSimInvCall sc ci TermPost fr_post Ω_dest env_call extPin -∗
          LAstWP ctx ci TermPost ci.entryMask rest post st')) -∗
    LAstWP ctx ci TermPost ci.entryMask (.Call c.erase dest.erase uw.erase :: rest) post st := by
  intro hc e_std f_std
  have hfunc_er : c.erase.func = .Regular fp.erase := by
    simp [MiniRust.LLBC.Reg.Call.erase, hfunc_eq, MiniRust.LLBC.Reg.FnOperand.erase]
  iintro #Hspec_fam Hlu
  iapply (last_fupd (ctx := ctx) (ci := ci) (TermPost := TermPost) (F := ci.entryMask))
  imod (pcell_alloc (GF := GF) ([] : List _root_.LLBC.ByteVal)) with ⟨%cid, _, _, Hpark0⟩
  imodintro
  let Q_post : LLBCThreadId → MrValue → IProp GF := fun _ ret_val =>
    iprop(∃ ℓ_tag : LLBC.Loan,
      pcellPark cid (1 : Qp).half (callReb_qpOfLoan ℓ_tag) ∗
      (∀ (mDest' : PolyPlaceExpr) (ret_place' : MrPlace) (callee_ret_ty' : _root_.MiniRust.Ty),
        (ℓ_tag ↦addr ret_place') -∗
        ⌜PlaceLowers ctx.krate ctx.ptrSize pc.bundle dest.erase mDest' ∧
          ∃ callee' fnName' callee_fn',
            FnPtrLowers ctx.krate ctx.ptrSize pc.bundle fp.erase callee' ∧
            CalleeInst T pc.bundle pc.env.prog ctx.tbl ctx.κ.monoEnv callee' (some fnName') ∧
            pc.env.prog.functions.get fnName' = some callee_fn' ∧
            Function.Wf T callee_fn' pc.env.prog ∧
            callee_fn'.locals.get callee_fn'.ret = some callee_ret_ty'⌝ -∗
        live_place_pts T pc.env ret_place' (.own 1) ret_val callee_ret_ty' -∗
        ((∀ (thV : Thread (BasicMem T)) (mmDestV : PlaceExpr),
            ⌜Thread.SameRuntime st.th thV ∧
              PlaceInst T pc.bundle pc.env.prog ctx.tbl ctx.κ.monoEnv mDest' mmDestV⌝ -∗
            LStmtWP ctx.κ ci.γt ci.γf (threadWP pc.env TermPost) _root_.MiniRust.Iris.NoErrPost
              ci.tid ⊤ ci.entryMask ci.entryMask thV (.Validate mmDestV false)
              (fun th2 => iprop(⌜th2 = thV⌝ ∗
                ∀ st' : AstState T ctx ci rest, ⌜Thread.SameRuntime st.th st'.th⌝ -∗
                  LAstWP ctx ci TermPost ci.entryMask rest post st'))) ∧
          (∀ lid lty,
            ⌜mDest' = .Local lid ∧ ctx.mfn.locals.get ⟨mkName lid⟩ = some lty ∧
              (!tyHasSafePtr lty) = true⌝ -∗
            ∀ st' : AstState T ctx ci rest, ⌜Thread.SameRuntime st.th st'.th⌝ -∗
              LAstWP ctx ci TermPost ci.entryMask rest post st'))))
  let contSpec : LFnSpec GF :=
    aeneasCallContFnSpec hvalid.env hvalid.stdCtx (hcallees.hstd ▸ hvalid.bridge)
      sc.MSpecs TermPost e_std.info f_std fnEnv.opaqueSpec Q_post
  iapply (last_call_lfn_reborrow_uninit (ctx := ctx) (ci := ci) (TermPost := TermPost) (F := ci.entryMask)
    hnot_packed fp.erase hfunc_er hdir hfn_dom contSpec
    iprop((∀ (fnName : FnName) (mfn : Function)
        (binds : AeneasCallBinds T GF Eff pc hvalid.stdCtx e_std.info),
      ⌜hcallees.callResolvesTo c.func fnName ∧
        pc.env.prog.functions.get fnName = some mfn⌝ -∗
      lfn_spec pc TermPost mfn
        (aeneasSigFnSpec hvalid.env hvalid.stdCtx (hcallees.hstd ▸ hvalid.bridge)
          sc.MSpecs TermPost e_std.info f_std binds fnEnv.opaqueSpec)) ∗
      pcellPark cid 1 1 ∗
      LUpd1 ctx.κ ci.γt ci.γf ⊤ ci.entryMask
        iprop(∃ env_exec : SymExecEnv sc.ctx,
          CharonSimInvCall sc ci TermPost fr Ω env_exec extPin ∗
          wpWith (sc.MSpecs ci.γt) ⊤ TermPost
            (do
              let env₀ ← it_dest env_exec
              let (env₁, argTup) ← it_args env₀
              let callRes ← entry.callModel argTup
              pure (applyCallPostEnv sc.ctx matchAbs env₁ callRes)) Ψ_call ∗
          (∀ env_call (fr_post : StackFrame (BasicMem T)) (st' : AstState T ctx ci rest),
            ⌜Thread.SameRuntime st.th st'.th ∧
              st'.th = { stack := (ci.callers ++ [ci.caller_fr]) ++ [fr_post],
                         state := .Enabled, unwind_payloads := ci.up }⌝ -∗
            Ψ_call env_call -∗
            CharonSimInvCall sc ci TermPost fr_post Ω_dest env_call extPin -∗
            LAstWP ctx ci TermPost ci.entryMask rest post st'))))
  · iintro ⟨#Hspec_now, Hpark_init, Hupd⟩
    iintro %callee %cc %cargs %mDest %fnName %callee_fn %mArgs %mmDest
      %⟨hfn_low, habi, hargs_low, hdest_low, hcal_inst, hfn_get, hargs_inst, hdest_inst⟩
    have hres_fn := hlower_res callee fnName hfn_low hcal_inst
    isplitr [Hpark_init Hupd]
    · iapply (aeneasCallContFnSpec_lfn_spec hvalid.env hvalid.stdCtx (hcallees.hstd ▸ hvalid.bridge)
        sc.MSpecs TermPost e_std.info f_std fnEnv.opaqueSpec Q_post callee_fn)
      iintro %binds
      iapply Hspec_now $$ %fnName %callee_fn %binds []
      ipureintro; exact ⟨hres_fn, hfn_get⟩
    · iapply (LPlaceWP_lupd_l ctx.κ ci.γt ci.γf (threadWP pc.env TermPost)
        _root_.MiniRust.Iris.NoErrPost ci.tid) $$ Hupd
      iintro ⟨%env_exec, Hsim, Hwp, Hk⟩
      ihave Hpl := hPreAndPost callee cc cargs mDest fnName callee_fn mArgs mmDest env_exec
        ⟨hfn_low, habi, hargs_low, hdest_low, hcal_inst, hfn_get, hargs_inst, hdest_inst⟩
        $$ Hsim Hwp Hk
      iapply (LPlaceWP_fupd_r ctx.κ ci.γt ci.γf (threadWP pc.env TermPost)
        _root_.MiniRust.Iris.NoErrPost ci.tid)
      iapply (LPlaceWP_wand ctx.κ ci.γt ci.γf (threadWP pc.env TermPost)
        _root_.MiniRust.Iris.NoErrPost ci.tid) $$ [Hpark_init] Hpl
      iintro %ret_place %ret_ty ⟨%hal, Hpts_u, Harg_w⟩
      imod (loanAddrTok_alloc (GF := GF) ret_place) with ⟨%ℓ_tag, #Htag⟩
      imod (pcellPark_update (GF := GF) (cid := cid) (q_old := 1) (q_new := callReb_qpOfLoan ℓ_tag))
        $$ Hpark_init with ⟨Hpark1, Hpark2⟩
      imodintro
      isplitr; · ipureintro; exact hal
      isplitl [Hpts_u]; · iexact Hpts_u
      iintro Hpts_u'
      ihave Harg_wp := Harg_w $$ Hpts_u'
      iapply (LArgListWP_wand ctx.κ ci.γt ci.γf (threadWP pc.env TermPost) ci.tid)
        $$ [Hpark1 Hpark2] Harg_wp
      iintro %evalArgs ⟨%callee_ret_ty, %hfn_wf, Hpts_post, Hvals, %binds, Hpre_b, Hpost_w⟩
      iexists callee_ret_ty
      isplitr; · ipureintro; exact hfn_wf
      isplitl [Hpts_post]; · iexact Hpts_post
      isplitl [Hvals]; · iexact Hvals
      isplitl [Hpark1 Hpre_b Hpost_w]
      · dsimp only [contSpec, aeneasCallContFnSpec]
        iexists binds
        isplitl [Hpre_b]; · iexact Hpre_b
        iintro %rv Hpost_b
        dsimp only [Q_post]
        iexists ℓ_tag
        isplitl [Hpark1]; · iexact Hpark1
        iintro %mDest' %ret_place' %callee_ret_ty' #Htag' %hpure' Hpts'
        ihave %hpl_eq := loanAddrTok_agree_wand $$ Htag' Htag
        subst hpl_eq
        iapply Hpost_w $$ %rv %mDest' %callee_ret_ty' Hpost_b [] Hpts'
        ipureintro; exact hpure'
      · dsimp only [contSpec, aeneasCallContFnSpec, Q_post]
        iintro %ret_val ⟨%ℓ_tag', Hpark1', HQw⟩ Hpts
        icases pcellPark_agree $$ Hpark1' Hpark2 with %hqp_eq
        have htag_eq : ℓ_tag' = ℓ_tag := callReb_qpOfLoan_inj hqp_eq
        subst htag_eq
        iapply HQw $$ %mDest %ret_place %callee_ret_ty Htag [] Hpts
        ipureintro
        exact ⟨hdest_low, callee, fnName, callee_fn, hfn_low, hcal_inst, hfn_get,
          hfn_wf.1, hfn_wf.2.2.2.1⟩
  · inext
    isplitr [Hpark0 Hlu]; · iexact Hspec_fam
    isplitl [Hpark0]; · iexact Hpark0
    iexact Hlu

/-- `[P0-CALL-REBORROW]` Cell 3 (`Indirect (.Move | .Const)` × `unpacked dest`) over
    `last_call_indirect_reborrow_uninit` with `pcellPark` + `loanAddrTok` existential-`binds` bridging. -/
theorem mkExecCallCore_indirect_unpacked_reborrow
    {sem : SemCtx T GF pc} {krate : Crate} {fd : FunDecl}
    {adtMap : AdtCarrierMap} {aliasFuel : Nat}
    {l1Env : CrateL1Env Eff krate fd adtMap aliasFuel}
    (sc : CharonStateCtx T GF Eff pc krate fd)
    (ctx : AstFunCtx T GF pc sem) (ci : AstCallerInfo T ctx)
    (TermPost : TerminationInfo → IProp GF)
    (tbl : MonoTables) (fnEnv : CrateFnEnv T GF Eff pc krate)
    (hvalid : ValidHiInst T GF Eff pc krate fd adtMap aliasFuel l1Env)
    (callees : CalleeSpecTable Eff krate fd adtMap aliasFuel)
    (hcallees : CalleeSpecsSound pc tbl TermPost sc.MSpecs hvalid fnEnv callees)
    {extPin : CharonExtPinHook T GF sc}
    (fr : StackFrame (BasicMem T))
    {Ω Ω_dest : SymState}
    {c : MiniRust.LLBC.Reg.Call} {dest : MiniRust.LLBC.Reg.Place} {uw : MiniRust.LLBC.Reg.Block}
    {entry : CallSpecEntry Eff krate sc.ctx}
    {it_dest : SymExecEnv sc.ctx → _root_.ITree.ITree (termE ⊕ₑ Eff) (SymExecEnv sc.ctx)}
    {argVals : List SymVal} {v_ret : SymVal}
    {Ω_args Ω_mid : SymState}
    {it_args : SymExecEnv sc.ctx →
      _root_.ITree.ITree (termE ⊕ₑ Eff) (SymExecEnv sc.ctx × rightProdType (entry.inputTys.map sc.ctx.carrier))}
    (matchAbs : CallSiteAbsMatch krate sc.opaqueAdts fd Ω_args Ω_mid entry.info argVals v_ret)
    {rest : List _root_.MiniRust.LLBC.Statement} {post : LAstPost T GF}
    (st : AstState T ctx ci (.Call c.erase dest.erase uw.erase :: rest))
    (hsc_ctx : sc.ctx = hvalid.ctx)
    (hnot_packed : placePackedMinAlignAny? ctx.krate dest.erase = none)
    (hind : (∃ p, c.func = .Move p) ∨ (∃ co, c.func = .Const co))
    (fnName : FnName) (callee_fn : Function)
    (hres_fn : hcallees.callResolvesTo c.func fnName)
    (hfn_get : pc.env.prog.functions.get fnName = some callee_fn)
    (Ψ_call : SymExecEnv sc.ctx → IProp GF)
    (hPreAndPost :
      let hc := hsc_ctx.trans hcallees.hstd
      let e_std := callSpecEntryToStd hc entry
      let f_std := fun a_args =>
        cast (by simp only [CallSpecResult, e_std.hsigOut])
          (e_std.callModel (cast (by simp [e_std.hsigIn]) a_args))
      ∀ (fnVal : PolyValueExpr) (cc : CallingConvention)
        (cargs : List PolyArgumentExpr) (mDest : PolyPlaceExpr)
        (mFn : ValueExpr) (mArgs : List ArgumentExpr) (mmDest : PlaceExpr)
        (env_exec : SymExecEnv sc.ctx),
        ((∃ p mp, c.erase.func = .Move p ∧ PlaceLowers ctx.krate ctx.ptrSize pc.bundle p mp ∧ fnVal = .Load mp) ∨
          (∃ co, c.erase.func = .Const co ∧ OperandLowers ctx.krate ctx.ptrSize pc.bundle (.Const co) fnVal)) ∧
          checkCallIndirectAbi ctx.sb.argCount c.erase.func cc = true ∧
          CallArgsLowers ctx.krate ctx.ptrSize pc.bundle c.erase.args cargs ∧
          PlaceLowers ctx.krate ctx.ptrSize pc.bundle dest.erase mDest ∧
          ValueInst T pc.bundle pc.env.prog ctx.tbl ctx.κ.monoEnv fnVal mFn ∧
          ListRel (ArgInst T pc.bundle pc.env.prog ctx.tbl ctx.κ.monoEnv) cargs mArgs ∧
          PlaceInst T pc.bundle pc.env.prog ctx.tbl ctx.κ.monoEnv mDest mmDest →
        CharonSimInvCall sc ci TermPost fr Ω env_exec extPin -∗
        wpWith (sc.MSpecs ci.γt) ⊤ TermPost
          (do
            let env₀ ← it_dest env_exec
            let (env₁, argTup) ← it_args env₀
            let callRes ← entry.callModel argTup
            pure (applyCallPostEnv sc.ctx matchAbs env₁ callRes)) Ψ_call -∗
        (∀ env_call (fr_post : StackFrame (BasicMem T)) (st' : AstState T ctx ci rest),
          ⌜Thread.SameRuntime st.th st'.th ∧
            st'.th = { stack := (ci.callers ++ [ci.caller_fr]) ++ [fr_post],
                       state := .Enabled, unwind_payloads := ci.up }⌝ -∗
          Ψ_call env_call -∗
          CharonSimInvCall sc ci TermPost fr_post Ω_dest env_call extPin -∗
          LAstWP ctx ci TermPost ci.entryMask rest post st') -∗
        LPlaceWP ctx.κ ci.γt ci.γf (threadWP pc.env TermPost) _root_.MiniRust.Iris.NoErrPost
          ci.tid ⊤ ci.entryMask ci.entryMask st.th mmDest
          (fun ret_place ret_ty => iprop(
            ⌜ret_place.aligned = true ∧ ret_place.ptr.metadata = none⌝ ∗
            live_place_pts_uninit T pc.env ret_place (.own 1) ret_ty ∗
            (live_place_pts_uninit T pc.env ret_place (.own 1) ret_ty -∗
              LValWP ctx.κ ci.γt ci.γf (threadWP pc.env TermPost) _root_.MiniRust.Iris.NoErrPost
                ci.tid ⊤ ci.entryMask ci.entryMask st.th mFn
                (fun callee_val _ => iprop(
                  ⌜ExceptT.run (pc.env.fnFromPtr callee_val) = .ret (.ok callee_fn)⌝ ∗
                  LArgListWP ctx.κ ci.γt ci.γf (threadWP pc.env TermPost) ci.tid ci.entryMask ci.entryMask st.th mArgs
                    (fun evalArgs => iprop(∃ callee_ret_ty,
                      ⌜Function.Wf T callee_fn pc.env.prog ∧
                        Function.localsValidSize T callee_fn = true ∧
                        cc = callee_fn.calling_convention ∧
                        callee_fn.locals.get callee_fn.ret = some callee_ret_ty ∧
                        checkAbiCompatibility ret_ty callee_ret_ty = .ret true ∧
                        callee_fn.args.length = evalArgs.length ∧
                        (∀ loc cval cty, (loc, cval, cty) ∈ callee_fn.args.zip evalArgs →
                          ∃ aty, callee_fn.locals.get loc = some aty ∧
                            checkAbiCompatibility cty aty = .ret true ∧
                            cty.Wf T pc.env.prog)⌝ ∗
                      live_place_pts_uninit T pc.env ret_place (.own 1) ret_ty ∗
                      listSep (fun (v, ty) => val_valid T pc.env v ty) evalArgs ∗
                      ∃ binds : AeneasCallBinds T GF Eff pc hvalid.stdCtx e_std.info,
                        (aeneasSigFnSpec hvalid.env hvalid.stdCtx (hcallees.hstd ▸ hvalid.bridge)
                          sc.MSpecs TermPost e_std.info f_std binds fnEnv.opaqueSpec).Pre ci.γt evalArgs ∗
                        (∀ (ret_val : MrValue) (mDest' : PolyPlaceExpr) (callee_ret_ty' : _root_.MiniRust.Ty),
                          (aeneasSigFnSpec hvalid.env hvalid.stdCtx (hcallees.hstd ▸ hvalid.bridge)
                            sc.MSpecs TermPost e_std.info f_std binds fnEnv.opaqueSpec).Post ci.γt ret_val -∗
                          ⌜PlaceLowers ctx.krate ctx.ptrSize pc.bundle dest.erase mDest' ∧
                            Function.Wf T callee_fn pc.env.prog ∧
                            callee_fn.locals.get callee_fn.ret = some callee_ret_ty'⌝ -∗
                          live_place_pts T pc.env ret_place (.own 1) ret_val callee_ret_ty' -∗
                          ((∀ (thV : Thread (BasicMem T)) (mmDestV : PlaceExpr),
                              ⌜Thread.SameRuntime st.th thV ∧
                                PlaceInst T pc.bundle pc.env.prog ctx.tbl ctx.κ.monoEnv mDest' mmDestV⌝ -∗
                              LStmtWP ctx.κ ci.γt ci.γf (threadWP pc.env TermPost) _root_.MiniRust.Iris.NoErrPost
                                ci.tid ⊤ ci.entryMask ci.entryMask thV (.Validate mmDestV false)
                                (fun th2 => iprop(⌜th2 = thV⌝ ∗
                                  ∀ st' : AstState T ctx ci rest, ⌜Thread.SameRuntime st.th st'.th⌝ -∗
                                    LAstWP ctx ci TermPost ci.entryMask rest post st'))) ∧
                            (∀ lid lty,
                              ⌜mDest' = .Local lid ∧ ctx.mfn.locals.get ⟨mkName lid⟩ = some lty ∧
                                (!tyHasSafePtr lty) = true⌝ -∗
                              ∀ st' : AstState T ctx ci rest, ⌜Thread.SameRuntime st.th st'.th⌝ -∗
                                LAstWP ctx ci TermPost ci.entryMask rest post st'))))))))))) :
    let hc := hsc_ctx.trans hcallees.hstd
    let e_std := callSpecEntryToStd hc entry
    let f_std := fun a_args =>
      cast (by simp only [CallSpecResult, e_std.hsigOut])
        (e_std.callModel (cast (by simp [e_std.hsigIn]) a_args))
    (□ ▷ ∀ (fnName : FnName) (mfn : Function)
        (binds : AeneasCallBinds T GF Eff pc hvalid.stdCtx e_std.info),
      ⌜hcallees.callResolvesTo c.func fnName ∧
        pc.env.prog.functions.get fnName = some mfn⌝ -∗
      lfn_spec pc TermPost mfn
        (aeneasSigFnSpec hvalid.env hvalid.stdCtx (hcallees.hstd ▸ hvalid.bridge)
          sc.MSpecs TermPost e_std.info f_std binds fnEnv.opaqueSpec)) -∗
    ▷ LUpd1 ctx.κ ci.γt ci.γf ⊤ ci.entryMask
      iprop(∃ env_exec : SymExecEnv sc.ctx,
        CharonSimInvCall sc ci TermPost fr Ω env_exec extPin ∗
        wpWith (sc.MSpecs ci.γt) ⊤ TermPost
          (do
            let env₀ ← it_dest env_exec
            let (env₁, argTup) ← it_args env₀
            let callRes ← entry.callModel argTup
            pure (applyCallPostEnv sc.ctx matchAbs env₁ callRes)) Ψ_call ∗
        (∀ env_call (fr_post : StackFrame (BasicMem T)) (st' : AstState T ctx ci rest),
          ⌜Thread.SameRuntime st.th st'.th ∧
            st'.th = { stack := (ci.callers ++ [ci.caller_fr]) ++ [fr_post],
                       state := .Enabled, unwind_payloads := ci.up }⌝ -∗
          Ψ_call env_call -∗
          CharonSimInvCall sc ci TermPost fr_post Ω_dest env_call extPin -∗
          LAstWP ctx ci TermPost ci.entryMask rest post st')) -∗
    LAstWP ctx ci TermPost ci.entryMask (.Call c.erase dest.erase uw.erase :: rest) post st := by
  intro hc e_std f_std
  have hind_er : (∃ p, c.erase.func = .Move p) ∨ (∃ co, c.erase.func = .Const co) := by
    rcases hind with ⟨p, hp⟩ | ⟨co, hco⟩
    · exact Or.inl ⟨p.erase, by simp [MiniRust.LLBC.Reg.Call.erase, hp, MiniRust.LLBC.Reg.FnOperand.erase]⟩
    · exact Or.inr ⟨co.erase, by simp [MiniRust.LLBC.Reg.Call.erase, hco, MiniRust.LLBC.Reg.FnOperand.erase]⟩
  iintro #Hspec_fam Hlu
  iapply (last_fupd (ctx := ctx) (ci := ci) (TermPost := TermPost) (F := ci.entryMask))
  imod (pcell_alloc (GF := GF) ([] : List _root_.LLBC.ByteVal)) with ⟨%cid, _, _, Hpark0⟩
  imodintro
  let Q_post : LLBCThreadId → MrValue → IProp GF := fun _ ret_val =>
    iprop(∃ ℓ_tag : LLBC.Loan,
      pcellPark cid (1 : Qp).half (callReb_qpOfLoan ℓ_tag) ∗
      (∀ (mDest' : PolyPlaceExpr) (ret_place' : MrPlace) (callee_ret_ty' : _root_.MiniRust.Ty),
        (ℓ_tag ↦addr ret_place') -∗
        ⌜PlaceLowers ctx.krate ctx.ptrSize pc.bundle dest.erase mDest' ∧
          Function.Wf T callee_fn pc.env.prog ∧
          callee_fn.locals.get callee_fn.ret = some callee_ret_ty'⌝ -∗
        live_place_pts T pc.env ret_place' (.own 1) ret_val callee_ret_ty' -∗
        ((∀ (thV : Thread (BasicMem T)) (mmDestV : PlaceExpr),
            ⌜Thread.SameRuntime st.th thV ∧
              PlaceInst T pc.bundle pc.env.prog ctx.tbl ctx.κ.monoEnv mDest' mmDestV⌝ -∗
            LStmtWP ctx.κ ci.γt ci.γf (threadWP pc.env TermPost) _root_.MiniRust.Iris.NoErrPost
              ci.tid ⊤ ci.entryMask ci.entryMask thV (.Validate mmDestV false)
              (fun th2 => iprop(⌜th2 = thV⌝ ∗
                ∀ st' : AstState T ctx ci rest, ⌜Thread.SameRuntime st.th st'.th⌝ -∗
                  LAstWP ctx ci TermPost ci.entryMask rest post st'))) ∧
          (∀ lid lty,
            ⌜mDest' = .Local lid ∧ ctx.mfn.locals.get ⟨mkName lid⟩ = some lty ∧
              (!tyHasSafePtr lty) = true⌝ -∗
            ∀ st' : AstState T ctx ci rest, ⌜Thread.SameRuntime st.th st'.th⌝ -∗
              LAstWP ctx ci TermPost ci.entryMask rest post st'))))
  let contSpec : LFnSpec GF :=
    aeneasCallContFnSpec hvalid.env hvalid.stdCtx (hcallees.hstd ▸ hvalid.bridge)
      sc.MSpecs TermPost e_std.info f_std fnEnv.opaqueSpec Q_post
  iapply (last_call_indirect_reborrow_uninit (ctx := ctx) (ci := ci) (TermPost := TermPost) (F := ci.entryMask)
    hnot_packed hind_er callee_fn contSpec
    iprop((∀ (fnName : FnName) (mfn : Function)
        (binds : AeneasCallBinds T GF Eff pc hvalid.stdCtx e_std.info),
      ⌜hcallees.callResolvesTo c.func fnName ∧
        pc.env.prog.functions.get fnName = some mfn⌝ -∗
      lfn_spec pc TermPost mfn
        (aeneasSigFnSpec hvalid.env hvalid.stdCtx (hcallees.hstd ▸ hvalid.bridge)
          sc.MSpecs TermPost e_std.info f_std binds fnEnv.opaqueSpec)) ∗
      pcellPark cid 1 1 ∗
      LUpd1 ctx.κ ci.γt ci.γf ⊤ ci.entryMask
        iprop(∃ env_exec : SymExecEnv sc.ctx,
          CharonSimInvCall sc ci TermPost fr Ω env_exec extPin ∗
          wpWith (sc.MSpecs ci.γt) ⊤ TermPost
            (do
              let env₀ ← it_dest env_exec
              let (env₁, argTup) ← it_args env₀
              let callRes ← entry.callModel argTup
              pure (applyCallPostEnv sc.ctx matchAbs env₁ callRes)) Ψ_call ∗
          (∀ env_call (fr_post : StackFrame (BasicMem T)) (st' : AstState T ctx ci rest),
            ⌜Thread.SameRuntime st.th st'.th ∧
              st'.th = { stack := (ci.callers ++ [ci.caller_fr]) ++ [fr_post],
                         state := .Enabled, unwind_payloads := ci.up }⌝ -∗
            Ψ_call env_call -∗
            CharonSimInvCall sc ci TermPost fr_post Ω_dest env_call extPin -∗
            LAstWP ctx ci TermPost ci.entryMask rest post st'))))
  · iintro ⟨#Hspec_now, Hpark_init, Hupd⟩
    iintro %fnVal %cc %cargs %mDest %mFn %mArgs %mmDest
      %⟨hfn_cases, habi, hargs_low, hdest_low, hfn_inst, hargs_inst, hdest_inst⟩
    ihave #Hspec_c : lfn_spec pc TermPost callee_fn contSpec $$ []
    · iapply (aeneasCallContFnSpec_lfn_spec hvalid.env hvalid.stdCtx (hcallees.hstd ▸ hvalid.bridge)
        sc.MSpecs TermPost e_std.info f_std fnEnv.opaqueSpec Q_post callee_fn)
      iintro %binds
      iapply Hspec_now $$ %fnName %callee_fn %binds []
      ipureintro; exact ⟨hres_fn, hfn_get⟩
    iapply (LPlaceWP_lupd_l ctx.κ ci.γt ci.γf (threadWP pc.env TermPost)
      _root_.MiniRust.Iris.NoErrPost ci.tid) $$ Hupd
    iintro ⟨%env_exec, Hsim, Hwp, Hk⟩
    ihave Hpl := hPreAndPost fnVal cc cargs mDest mFn mArgs mmDest env_exec
      ⟨hfn_cases, habi, hargs_low, hdest_low, hfn_inst, hargs_inst, hdest_inst⟩
      $$ Hsim Hwp Hk
    iapply (LPlaceWP_fupd_r ctx.κ ci.γt ci.γf (threadWP pc.env TermPost)
      _root_.MiniRust.Iris.NoErrPost ci.tid)
    iapply (LPlaceWP_wand ctx.κ ci.γt ci.γf (threadWP pc.env TermPost)
      _root_.MiniRust.Iris.NoErrPost ci.tid) $$ [Hpark_init] Hpl
    iintro %ret_place %ret_ty ⟨%hal, Hpts_u, Hfn_w⟩
    imod (loanAddrTok_alloc (GF := GF) ret_place) with ⟨%ℓ_tag, #Htag⟩
    imod (pcellPark_update (GF := GF) (cid := cid) (q_old := 1) (q_new := callReb_qpOfLoan ℓ_tag))
      $$ Hpark_init with ⟨Hpark1, Hpark2⟩
    imodintro
    isplitr; · ipureintro; exact hal
    isplitl [Hpts_u]; · iexact Hpts_u
    iintro Hpts_u'
    ihave Hfn_wp := Hfn_w $$ Hpts_u'
    iapply (LValWP_wand ctx.κ ci.γt ci.γf (threadWP pc.env TermPost) _root_.MiniRust.Iris.NoErrPost ci.tid)
      $$ [Hpark1 Hpark2] Hfn_wp
    iintro %callee_val %_ ⟨%hfrom, Harg_wp⟩
    isplitr; · ipureintro; exact hfrom
    iapply (LArgListWP_wand ctx.κ ci.γt ci.γf (threadWP pc.env TermPost) ci.tid)
      $$ [Hpark1 Hpark2] Harg_wp
    iintro %evalArgs ⟨%callee_ret_ty, %hfn_wf, Hpts_post, Hvals, %binds, Hpre_b, Hpost_w⟩
    iexists callee_ret_ty
    isplitr; · ipureintro; exact hfn_wf
    isplitl [Hpts_post]; · iexact Hpts_post
    isplitl [Hvals]; · iexact Hvals
    isplitr [Hpark1 Hpark2 Hpre_b Hpost_w]; · iexact Hspec_c
    isplitl [Hpark1 Hpre_b Hpost_w]
    · dsimp only [contSpec, aeneasCallContFnSpec]
      iexists binds
      isplitl [Hpre_b]; · iexact Hpre_b
      iintro %rv Hpost_b
      dsimp only [Q_post]
      iexists ℓ_tag
      isplitl [Hpark1]; · iexact Hpark1
      iintro %mDest' %ret_place' %callee_ret_ty' #Htag' %hpure' Hpts'
      ihave %hpl_eq := loanAddrTok_agree_wand $$ Htag' Htag
      subst hpl_eq
      iapply Hpost_w $$ %rv %mDest' %callee_ret_ty' Hpost_b [] Hpts'
      ipureintro; exact hpure'
    · dsimp only [contSpec, aeneasCallContFnSpec, Q_post]
      iintro %ret_val ⟨%ℓ_tag', Hpark1', HQw⟩ Hpts
      icases pcellPark_agree $$ Hpark1' Hpark2 with %hqp_eq
      have htag_eq : ℓ_tag' = ℓ_tag := callReb_qpOfLoan_inj hqp_eq
      subst htag_eq
      iapply HQw $$ %mDest %ret_place %callee_ret_ty Htag [] Hpts
      ipureintro; exact ⟨hdest_low, hfn_wf.1, hfn_wf.2.2.2.1⟩
  · inext
    isplitr [Hpark0 Hlu]; · iexact Hspec_fam
    isplitl [Hpark0]; · iexact Hpark0
    iexact Hlu

/-- `[P0-CALL-REBORROW]` 4-cell `.Call` execution dispatcher routing unpacked destinations through
    `mkExecCallCore_{regular,indirect}_unpacked_reborrow` and packed destinations through
    `StmtSoundCallDagExecCore.mkExecCallCore_{regular,indirect}_packed`. -/
theorem mkExecCallCore_4way_reborrow
    {sem : SemCtx T GF pc} {krate : Crate} {fd : FunDecl}
    {adtMap : AdtCarrierMap} {aliasFuel : Nat}
    {l1Env : CrateL1Env Eff krate fd adtMap aliasFuel}
    (sc : CharonStateCtx T GF Eff pc krate fd)
    (ctx : AstFunCtx T GF pc sem) (ci : AstCallerInfo T ctx)
    (TermPost : TerminationInfo → IProp GF)
    (tbl : MonoTables) (fnEnv : CrateFnEnv T GF Eff pc krate)
    (hvalid : ValidHiInst T GF Eff pc krate fd adtMap aliasFuel l1Env)
    (callees : CalleeSpecTable Eff krate fd adtMap aliasFuel)
    (hcallees : CalleeSpecsSound pc tbl TermPost sc.MSpecs hvalid fnEnv callees)
    {extPin : CharonExtPinHook T GF sc}
    (fr : StackFrame (BasicMem T))
    {Ω Ω_preArgs Ω_args Ω_mid Ω_dest : SymState}
    {c : MiniRust.LLBC.Reg.Call} {dest : MiniRust.LLBC.Reg.Place} {uw : MiniRust.LLBC.Reg.Block}
    {entry : CallSpecEntry Eff krate sc.ctx}
    {it_dest : SymExecEnv sc.ctx → _root_.ITree.ITree (termE ⊕ₑ Eff) (SymExecEnv sc.ctx)}
    {argVals : List SymVal} {v_ret : SymVal}
    {it_args : SymExecEnv sc.ctx →
      _root_.ITree.ITree (termE ⊕ₑ Eff) (SymExecEnv sc.ctx × rightProdType (entry.inputTys.map sc.ctx.carrier))}
    (matchAbs : CallSiteAbsMatch krate sc.opaqueAdts fd Ω_args Ω_mid entry.info argVals v_ret)
    {rest : List _root_.MiniRust.LLBC.Statement} {post : LAstPost T GF}
    (st : AstState T ctx ci (.Call c.erase dest.erase uw.erase :: rest))
    (hsc_ctx : sc.ctx = hvalid.ctx)
    (halign : CallLoweringAbiAlign sc ctx tbl TermPost hvalid fnEnv callees hcallees hsc_ctx)
    (horacle :
      (@Eq.rec (PolyTyCtx Eff krate fd) hvalid.stdCtx (fun c_ctx _ => CallSpecOracle Eff krate c_ctx)
        (callees.callOracle (tyCarriers := hvalid.tyCarriers) (constVals := hvalid.constVals)
          (layouts := hvalid.layouts) (dicts := hvalid.dicts)
          (adtCodec := l1Env.adtCodecOf hvalid.tyCarriers hvalid.constVals hvalid.layouts hvalid.dicts)
          (copyOracle := l1Env.copyOracleOf hvalid.tyCarriers hvalid.constVals hvalid.layouts hvalid.dicts))
        sc.ctx (hsc_ctx.trans hcallees.hstd).symm) c.func = some entry)
    (hnbox : isShallowBoxDropCall krate c.func = false)
    (Ψ_call : SymExecEnv sc.ctx → IProp GF)
    (hRegUnpacked : ∀ fp, c.func = .Regular fp → placePackedMinAlignAny? ctx.krate dest.erase = none →
      let hc := hsc_ctx.trans hcallees.hstd
      let e_std := callSpecEntryToStd hc entry
      let f_std := fun a_args =>
        cast (by simp only [CallSpecResult, e_std.hsigOut])
          (e_std.callModel (cast (by simp [e_std.hsigIn]) a_args))
      ∀ (callee : PolyCallee) (cc : CallingConvention)
        (cargs : List PolyArgumentExpr) (mDest : PolyPlaceExpr)
        (fnName : FnName) (callee_fn : Function)
        (mArgs : List ArgumentExpr) (mmDest : PlaceExpr)
        (env_exec : SymExecEnv sc.ctx),
        FnPtrLowers ctx.krate ctx.ptrSize pc.bundle fp.erase callee ∧
          checkCallRegularAbi ctx.krate fp.erase cc = true ∧
          CallArgsLowers ctx.krate ctx.ptrSize pc.bundle c.erase.args cargs ∧
          PlaceLowers ctx.krate ctx.ptrSize pc.bundle dest.erase mDest ∧
          CalleeInst T pc.bundle pc.env.prog ctx.tbl ctx.κ.monoEnv callee (some fnName) ∧
          pc.env.prog.functions.get fnName = some callee_fn ∧
          ListRel (ArgInst T pc.bundle pc.env.prog ctx.tbl ctx.κ.monoEnv) cargs mArgs ∧
          PlaceInst T pc.bundle pc.env.prog ctx.tbl ctx.κ.monoEnv mDest mmDest →
        CharonSimInvCall sc ci TermPost fr Ω env_exec extPin -∗
        wpWith (sc.MSpecs ci.γt) ⊤ TermPost
          (do
            let env₀ ← it_dest env_exec
            let (env₁, argTup) ← it_args env₀
            let callRes ← entry.callModel argTup
            pure (applyCallPostEnv sc.ctx matchAbs env₁ callRes)) Ψ_call -∗
        (∀ env_call (fr_post : StackFrame (BasicMem T)) (st' : AstState T ctx ci rest),
          ⌜Thread.SameRuntime st.th st'.th ∧
            st'.th = { stack := (ci.callers ++ [ci.caller_fr]) ++ [fr_post],
                       state := .Enabled, unwind_payloads := ci.up }⌝ -∗
          Ψ_call env_call -∗
          CharonSimInvCall sc ci TermPost fr_post Ω_dest env_call extPin -∗
          LAstWP ctx ci TermPost ci.entryMask rest post st') -∗
        LPlaceWP ctx.κ ci.γt ci.γf (threadWP pc.env TermPost) _root_.MiniRust.Iris.NoErrPost
          ci.tid ⊤ ci.entryMask ci.entryMask st.th mmDest
          (fun ret_place ret_ty => iprop(
            ⌜ret_place.aligned = true ∧ ret_place.ptr.metadata = none⌝ ∗
            live_place_pts_uninit T pc.env ret_place (.own 1) ret_ty ∗
            (live_place_pts_uninit T pc.env ret_place (.own 1) ret_ty -∗
              LArgListWP ctx.κ ci.γt ci.γf (threadWP pc.env TermPost) ci.tid ci.entryMask ci.entryMask st.th mArgs
                (fun evalArgs => iprop(∃ callee_ret_ty,
                  ⌜Function.Wf T callee_fn pc.env.prog ∧
                    Function.localsValidSize T callee_fn = true ∧
                    cc = callee_fn.calling_convention ∧
                    callee_fn.locals.get callee_fn.ret = some callee_ret_ty ∧
                    checkAbiCompatibility ret_ty callee_ret_ty = .ret true ∧
                    callee_fn.args.length = evalArgs.length ∧
                    (∀ loc cval cty, (loc, cval, cty) ∈ callee_fn.args.zip evalArgs →
                      ∃ aty, callee_fn.locals.get loc = some aty ∧
                        checkAbiCompatibility cty aty = .ret true ∧
                        cty.Wf T pc.env.prog)⌝ ∗
                  live_place_pts_uninit T pc.env ret_place (.own 1) ret_ty ∗
                  listSep (fun (v, ty) => val_valid T pc.env v ty) evalArgs ∗
                  ∃ binds : AeneasCallBinds T GF Eff pc hvalid.stdCtx e_std.info,
                    (aeneasSigFnSpec hvalid.env hvalid.stdCtx (hcallees.hstd ▸ hvalid.bridge)
                      sc.MSpecs TermPost e_std.info f_std binds fnEnv.opaqueSpec).Pre ci.γt evalArgs ∗
                    (∀ (ret_val : MrValue) (mDest' : PolyPlaceExpr) (callee_ret_ty' : _root_.MiniRust.Ty),
                      (aeneasSigFnSpec hvalid.env hvalid.stdCtx (hcallees.hstd ▸ hvalid.bridge)
                        sc.MSpecs TermPost e_std.info f_std binds fnEnv.opaqueSpec).Post ci.γt ret_val -∗
                      ⌜PlaceLowers ctx.krate ctx.ptrSize pc.bundle dest.erase mDest' ∧
                        ∃ callee' fnName' callee_fn',
                          FnPtrLowers ctx.krate ctx.ptrSize pc.bundle fp.erase callee' ∧
                          CalleeInst T pc.bundle pc.env.prog ctx.tbl ctx.κ.monoEnv callee' (some fnName') ∧
                          pc.env.prog.functions.get fnName' = some callee_fn' ∧
                          Function.Wf T callee_fn' pc.env.prog ∧
                          callee_fn'.locals.get callee_fn'.ret = some callee_ret_ty'⌝ -∗
                      live_place_pts T pc.env ret_place (.own 1) ret_val callee_ret_ty' -∗
                      ((∀ (thV : Thread (BasicMem T)) (mmDestV : PlaceExpr),
                          ⌜Thread.SameRuntime st.th thV ∧
                            PlaceInst T pc.bundle pc.env.prog ctx.tbl ctx.κ.monoEnv mDest' mmDestV⌝ -∗
                          LStmtWP ctx.κ ci.γt ci.γf (threadWP pc.env TermPost) _root_.MiniRust.Iris.NoErrPost
                            ci.tid ⊤ ci.entryMask ci.entryMask thV (.Validate mmDestV false)
                            (fun th2 => iprop(⌜th2 = thV⌝ ∗
                              ∀ st' : AstState T ctx ci rest, ⌜Thread.SameRuntime st.th st'.th⌝ -∗
                                LAstWP ctx ci TermPost ci.entryMask rest post st'))) ∧
                        (∀ lid lty,
                          ⌜mDest' = .Local lid ∧ ctx.mfn.locals.get ⟨mkName lid⟩ = some lty ∧
                            (!tyHasSafePtr lty) = true⌝ -∗
                          ∀ st' : AstState T ctx ci rest, ⌜Thread.SameRuntime st.th st'.th⌝ -∗
                            LAstWP ctx ci TermPost ci.entryMask rest post st')))))))))
    (hRegPacked : ∀ fp, c.func = .Regular fp → (placePackedMinAlignAny? ctx.krate dest.erase).isSome = true →
      let hc := hsc_ctx.trans hcallees.hstd
      let e_std := callSpecEntryToStd hc entry
      let f_std := fun a_args =>
        cast (by simp only [CallSpecResult, e_std.hsigOut])
          (e_std.callModel (cast (by simp [e_std.hsigIn]) a_args))
      ∀ (callee : PolyCallee) (cc : CallingConvention)
        (cargs : List PolyArgumentExpr) (mDest : PolyPlaceExpr)
        (retTmp : Nat) (ptyId : PolyTyId) (rty_tmp : ResolvedTy)
        (fnName : FnName) (callee_fn : Function)
        (mArgs : List ArgumentExpr) (env_exec : SymExecEnv sc.ctx),
        FnPtrLowers ctx.krate ctx.ptrSize pc.bundle fp.erase callee ∧
          checkCallRegularAbi ctx.krate fp.erase cc = true ∧
          CallArgsLowers ctx.krate ctx.ptrSize pc.bundle c.erase.args cargs ∧
          PlaceLowers ctx.krate ctx.ptrSize pc.bundle dest.erase mDest ∧
          retTmp ∉ ctx.sb.locals.map (·.index) ∧
          lookupLocal? ctx.pf.locals retTmp = some ptyId ∧
          TyLowers ctx.krate ctx.ptrSize pc.bundle dest.ty.erase ptyId ∧
          resolvePoly? T pc.bundle ctx.κ.monoEnv ptyId false = .ok rty_tmp ∧
          ctx.mfn.locals.get ⟨mkName retTmp⟩ = some rty_tmp.ty ∧
          CalleeInst T pc.bundle pc.env.prog ctx.tbl ctx.κ.monoEnv callee (some fnName) ∧
          pc.env.prog.functions.get fnName = some callee_fn ∧
          ListRel (ArgInst T pc.bundle pc.env.prog ctx.tbl ctx.κ.monoEnv) cargs mArgs →
        CharonSimInvCall sc ci TermPost fr Ω env_exec extPin -∗
        wpWith (sc.MSpecs ci.γt) ⊤ TermPost
          (do
            let env₀ ← it_dest env_exec
            let (env₁, argTup) ← it_args env₀
            let callRes ← entry.callModel argTup
            pure (applyCallPostEnv sc.ctx matchAbs env₁ callRes)) Ψ_call -∗
        (∀ env_call (fr_post : StackFrame (BasicMem T)) (st' : AstState T ctx ci rest),
          ⌜Thread.SameRuntime st.th st'.th ∧
            st'.th = { stack := (ci.callers ++ [ci.caller_fr]) ++ [fr_post],
                       state := .Enabled, unwind_payloads := ci.up }⌝ -∗
          Ψ_call env_call -∗
          CharonSimInvCall sc ci TermPost fr_post Ω_dest env_call extPin -∗
          LAstWP ctx ci TermPost ci.entryMask rest post st') -∗
        LUpd1 ctx.κ ci.γt ci.γf ⊤ ci.entryMask
          (iprop(∃ (sz : Size) (al : Align),
            ⌜(∀ fr0 : StackFrame (BasicMem T),
                st.th = { stack := (ci.callers ++ [ci.caller_fr]) ++ [fr0],
                          state := .Enabled, unwind_payloads := ci.up } →
                fr0.locals.get ⟨mkName retTmp⟩ = none) ∧
              rty_tmp.ty.layout? T = some (.Sized sz al) ∧
              rty_tmp.ty.Wf T pc.env.prog⌝ ∗
            (∀ th1 : Thread (BasicMem T),
              ⌜Thread.ExtendsLocals st.th th1⌝ -∗
              LArgListWP ctx.κ ci.γt ci.γf (threadWP pc.env TermPost) ci.tid ci.entryMask ci.entryMask th1 mArgs
                (fun evalArgs => iprop(
                  ⌜Function.Wf T callee_fn pc.env.prog ∧
                    Function.localsValidSize T callee_fn = true ∧
                    cc = callee_fn.calling_convention ∧
                    callee_fn.locals.get callee_fn.ret = some rty_tmp.ty ∧
                    checkAbiCompatibility rty_tmp.ty rty_tmp.ty = .ret true ∧
                    callee_fn.args.length = evalArgs.length ∧
                    (∀ loc cval cty, (loc, cval, cty) ∈ callee_fn.args.zip evalArgs →
                      ∃ aty, callee_fn.locals.get loc = some aty ∧
                        checkAbiCompatibility cty aty = .ret true ∧
                        cty.Wf T pc.env.prog)⌝ ∗
                  listSep (fun (v, ty) => val_valid T pc.env v ty) evalArgs ∗
                  ∃ binds : AeneasCallBinds T GF Eff pc hvalid.stdCtx e_std.info,
                    (aeneasSigFnSpec hvalid.env hvalid.stdCtx (hcallees.hstd ▸ hvalid.bridge)
                      sc.MSpecs TermPost e_std.info f_std binds fnEnv.opaqueSpec).Pre ci.γt evalArgs ∗
                    (∀ (ret_val : MrValue) (mDest' : PolyPlaceExpr) (tmp_ty' : _root_.MiniRust.Ty),
                      (aeneasSigFnSpec hvalid.env hvalid.stdCtx (hcallees.hstd ▸ hvalid.bridge)
                        sc.MSpecs TermPost e_std.info f_std binds fnEnv.opaqueSpec).Post ci.γt ret_val -∗
                      ⌜mDest' = mDest ∧ tmp_ty' = rty_tmp.ty⌝ -∗
                      ∃ D : IProp GF,
                        ⌜D ⊢ WPi (embedLangStep ci.tid (pc.env.checkValueDerefLang ret_val tmp_ty').run) @>
                          langH T (threadWP pc.env TermPost) _root_.MiniRust.Iris.NoErrPost; ⊤ {{ fun () => D }}⌝ ∗
                        D ∗
                        (∀ thA mmDestA,
                          ⌜Thread.ExtendsLocals st.th thA ∧
                            PlaceInst T pc.bundle pc.env.prog ctx.tbl ctx.κ.monoEnv mDest' mmDestA⌝ -∗
                          LPlaceWP ctx.κ ci.γt ci.γf (threadWP pc.env TermPost) _root_.MiniRust.Iris.NoErrPost
                            ci.tid ⊤ ci.entryMask ci.entryMask thA mmDestA
                            (fun ret_place ret_ty => iprop(
                              ⌜ret_ty = tmp_ty'⌝ ∗
                              live_place_pts_uninit T pc.env ret_place (.own 1) ret_ty ∗
                              (live_place_pts T pc.env ret_place (.own 1) ret_val ret_ty -∗
                                D -∗
                                ∀ st' : AstState T ctx ci rest, ⌜Thread.SameRuntime st.th st'.th⌝ -∗
                                  LAstWP ctx ci TermPost ci.entryMask rest post st')))))))))))
    (hIndUnpacked : ((∃ p, c.func = .Move p) ∨ (∃ co, c.func = .Const co)) →
      placePackedMinAlignAny? ctx.krate dest.erase = none →
      ∀ (fnName : FnName) (callee_fn : Function) (fnPtrVal : MrThinPtr),
        hcallees.callResolvesTo c.func fnName →
        pc.env.prog.functions.get fnName = some callee_fn →
        FnPtrDomValid pc.env fnName fnPtrVal →
        (∀ (ci' : AstCallerInfo T ctx) (extPin' : CharonExtPinHook T GF sc)
           (fr_cur : StackFrame (BasicMem T)) (env₀ : SymExecEnv sc.ctx)
           (fnVal : PolyValueExpr) (mFn : ValueExpr),
          ((∃ p mp, c.erase.func = .Move p ∧ PlaceLowers ctx.krate ctx.ptrSize pc.bundle p mp ∧ fnVal = .Load mp) ∨
           (∃ co, c.erase.func = .Const co ∧ OperandLowers ctx.krate ctx.ptrSize pc.bundle (.Const co) fnVal)) →
          ValueInst T pc.bundle pc.env.prog ctx.tbl ctx.κ.monoEnv fnVal mFn →
          CharonSimInv sc ci' TermPost .empty fr_cur Ω_preArgs env₀ extPin' ⊢@{IProp GF}
            LValWP ctx.κ ci'.γt ci'.γf (threadWP pc.env TermPost) _root_.MiniRust.Iris.NoErrPost
              ci'.tid ⊤ ci'.entryMask ci'.entryMask
              { stack := (ci'.callers ++ [ci'.caller_fr]) ++ [fr_cur],
                state := .Enabled, unwind_payloads := ci'.up } mFn
              (fun mv _ => iprop(
                ⌜mv = .Ptr (fnPtrVal.widen none)⌝ ∗
                CharonSimInv sc ci' TermPost .empty fr_cur Ω_preArgs env₀ extPin'))) →
        (∀ (cc : CallingConvention) (ret_ty : _root_.MiniRust.Ty) (argTys : List _root_.MiniRust.Ty),
          checkCallIndirectAbi ctx.sb.argCount c.erase.func cc = true →
          CallDestMrTyCompat sc ctx dest ret_ty →
          List.Forall₂ (CallArgOneMrTyCompat sc ctx) entry.inputTys argTys →
          Function.Wf T callee_fn pc.env.prog ∧
          Function.localsValidSize T callee_fn = true ∧
          cc = callee_fn.calling_convention ∧
          callee_fn.args.length = argTys.length ∧
          (∀ loc cty, (loc, cty) ∈ callee_fn.args.zip argTys →
            ∃ aty, callee_fn.locals.get loc = some aty ∧
              checkAbiCompatibility cty aty = .ret true ∧
              cty.Wf T pc.env.prog) ∧
          ∃ callee_ret_ty,
            callee_fn.locals.get callee_fn.ret = some callee_ret_ty ∧
            checkAbiCompatibility ret_ty callee_ret_ty = .ret true ∧
            ((placePackedMinAlignAny? ctx.krate dest.erase).isSome = true → callee_ret_ty = ret_ty)) →
        let hc := hsc_ctx.trans hcallees.hstd
        let e_std := callSpecEntryToStd hc entry
        let f_std := fun a_args =>
          cast (by simp only [CallSpecResult, e_std.hsigOut])
            (e_std.callModel (cast (by simp [e_std.hsigIn]) a_args))
        ∀ (fnVal : PolyValueExpr) (cc : CallingConvention)
          (cargs : List PolyArgumentExpr) (mDest : PolyPlaceExpr)
          (mFn : ValueExpr) (mArgs : List ArgumentExpr) (mmDest : PlaceExpr)
          (env_exec : SymExecEnv sc.ctx),
          ((∃ p mp, c.erase.func = .Move p ∧ PlaceLowers ctx.krate ctx.ptrSize pc.bundle p mp ∧ fnVal = .Load mp) ∨
            (∃ co, c.erase.func = .Const co ∧ OperandLowers ctx.krate ctx.ptrSize pc.bundle (.Const co) fnVal)) ∧
            checkCallIndirectAbi ctx.sb.argCount c.erase.func cc = true ∧
            CallArgsLowers ctx.krate ctx.ptrSize pc.bundle c.erase.args cargs ∧
            PlaceLowers ctx.krate ctx.ptrSize pc.bundle dest.erase mDest ∧
            ValueInst T pc.bundle pc.env.prog ctx.tbl ctx.κ.monoEnv fnVal mFn ∧
            ListRel (ArgInst T pc.bundle pc.env.prog ctx.tbl ctx.κ.monoEnv) cargs mArgs ∧
            PlaceInst T pc.bundle pc.env.prog ctx.tbl ctx.κ.monoEnv mDest mmDest →
          CharonSimInvCall sc ci TermPost fr Ω env_exec extPin -∗
          wpWith (sc.MSpecs ci.γt) ⊤ TermPost
            (do
              let env₀ ← it_dest env_exec
              let (env₁, argTup) ← it_args env₀
              let callRes ← entry.callModel argTup
              pure (applyCallPostEnv sc.ctx matchAbs env₁ callRes)) Ψ_call -∗
          (∀ env_call (fr_post : StackFrame (BasicMem T)) (st' : AstState T ctx ci rest),
            ⌜Thread.SameRuntime st.th st'.th ∧
              st'.th = { stack := (ci.callers ++ [ci.caller_fr]) ++ [fr_post],
                         state := .Enabled, unwind_payloads := ci.up }⌝ -∗
            Ψ_call env_call -∗
            CharonSimInvCall sc ci TermPost fr_post Ω_dest env_call extPin -∗
            LAstWP ctx ci TermPost ci.entryMask rest post st') -∗
          LPlaceWP ctx.κ ci.γt ci.γf (threadWP pc.env TermPost) _root_.MiniRust.Iris.NoErrPost
            ci.tid ⊤ ci.entryMask ci.entryMask st.th mmDest
            (fun ret_place ret_ty => iprop(
              ⌜ret_place.aligned = true ∧ ret_place.ptr.metadata = none⌝ ∗
              live_place_pts_uninit T pc.env ret_place (.own 1) ret_ty ∗
              (live_place_pts_uninit T pc.env ret_place (.own 1) ret_ty -∗
                LValWP ctx.κ ci.γt ci.γf (threadWP pc.env TermPost) _root_.MiniRust.Iris.NoErrPost
                  ci.tid ⊤ ci.entryMask ci.entryMask st.th mFn
                  (fun callee_val _ => iprop(
                    ⌜ExceptT.run (pc.env.fnFromPtr callee_val) = .ret (.ok callee_fn)⌝ ∗
                    LArgListWP ctx.κ ci.γt ci.γf (threadWP pc.env TermPost) ci.tid ci.entryMask ci.entryMask st.th mArgs
                      (fun evalArgs => iprop(∃ callee_ret_ty,
                        ⌜Function.Wf T callee_fn pc.env.prog ∧
                          Function.localsValidSize T callee_fn = true ∧
                          cc = callee_fn.calling_convention ∧
                          callee_fn.locals.get callee_fn.ret = some callee_ret_ty ∧
                          checkAbiCompatibility ret_ty callee_ret_ty = .ret true ∧
                          callee_fn.args.length = evalArgs.length ∧
                          (∀ loc cval cty, (loc, cval, cty) ∈ callee_fn.args.zip evalArgs →
                            ∃ aty, callee_fn.locals.get loc = some aty ∧
                              checkAbiCompatibility cty aty = .ret true ∧
                              cty.Wf T pc.env.prog)⌝ ∗
                        live_place_pts_uninit T pc.env ret_place (.own 1) ret_ty ∗
                        listSep (fun (v, ty) => val_valid T pc.env v ty) evalArgs ∗
                        ∃ binds : AeneasCallBinds T GF Eff pc hvalid.stdCtx e_std.info,
                          (aeneasSigFnSpec hvalid.env hvalid.stdCtx (hcallees.hstd ▸ hvalid.bridge)
                            sc.MSpecs TermPost e_std.info f_std binds fnEnv.opaqueSpec).Pre ci.γt evalArgs ∗
                          (∀ (ret_val : MrValue) (mDest' : PolyPlaceExpr) (callee_ret_ty' : _root_.MiniRust.Ty),
                            (aeneasSigFnSpec hvalid.env hvalid.stdCtx (hcallees.hstd ▸ hvalid.bridge)
                              sc.MSpecs TermPost e_std.info f_std binds fnEnv.opaqueSpec).Post ci.γt ret_val -∗
                            ⌜PlaceLowers ctx.krate ctx.ptrSize pc.bundle dest.erase mDest' ∧
                              Function.Wf T callee_fn pc.env.prog ∧
                              callee_fn.locals.get callee_fn.ret = some callee_ret_ty'⌝ -∗
                            live_place_pts T pc.env ret_place (.own 1) ret_val callee_ret_ty' -∗
                            ((∀ (thV : Thread (BasicMem T)) (mmDestV : PlaceExpr),
                                ⌜Thread.SameRuntime st.th thV ∧
                                  PlaceInst T pc.bundle pc.env.prog ctx.tbl ctx.κ.monoEnv mDest' mmDestV⌝ -∗
                                LStmtWP ctx.κ ci.γt ci.γf (threadWP pc.env TermPost) _root_.MiniRust.Iris.NoErrPost
                                  ci.tid ⊤ ci.entryMask ci.entryMask thV (.Validate mmDestV false)
                                  (fun th2 => iprop(⌜th2 = thV⌝ ∗
                                    ∀ st' : AstState T ctx ci rest, ⌜Thread.SameRuntime st.th st'.th⌝ -∗
                                      LAstWP ctx ci TermPost ci.entryMask rest post st'))) ∧
                              (∀ lid lty,
                                ⌜mDest' = .Local lid ∧ ctx.mfn.locals.get ⟨mkName lid⟩ = some lty ∧
                                  (!tyHasSafePtr lty) = true⌝ -∗
                                ∀ st' : AstState T ctx ci rest, ⌜Thread.SameRuntime st.th st'.th⌝ -∗
                                  LAstWP ctx ci TermPost ci.entryMask rest post st')))))))))))
    (hIndPacked : ((∃ p, c.func = .Move p) ∨ (∃ co, c.func = .Const co)) →
      (placePackedMinAlignAny? ctx.krate dest.erase).isSome = true →
      ∀ (fnName : FnName) (callee_fn : Function) (fnPtrVal : MrThinPtr),
        hcallees.callResolvesTo c.func fnName →
        pc.env.prog.functions.get fnName = some callee_fn →
        FnPtrDomValid pc.env fnName fnPtrVal →
        (∀ (ci' : AstCallerInfo T ctx) (extPin' : CharonExtPinHook T GF sc)
           (fr_cur : StackFrame (BasicMem T)) (env₀ : SymExecEnv sc.ctx)
           (fnVal : PolyValueExpr) (mFn : ValueExpr),
          ((∃ p mp, c.erase.func = .Move p ∧ PlaceLowers ctx.krate ctx.ptrSize pc.bundle p mp ∧ fnVal = .Load mp) ∨
           (∃ co, c.erase.func = .Const co ∧ OperandLowers ctx.krate ctx.ptrSize pc.bundle (.Const co) fnVal)) →
          ValueInst T pc.bundle pc.env.prog ctx.tbl ctx.κ.monoEnv fnVal mFn →
          CharonSimInv sc ci' TermPost .empty fr_cur Ω_preArgs env₀ extPin' ⊢@{IProp GF}
            LValWP ctx.κ ci'.γt ci'.γf (threadWP pc.env TermPost) _root_.MiniRust.Iris.NoErrPost
              ci'.tid ⊤ ci'.entryMask ci'.entryMask
              { stack := (ci'.callers ++ [ci'.caller_fr]) ++ [fr_cur],
                state := .Enabled, unwind_payloads := ci'.up } mFn
              (fun mv _ => iprop(
                ⌜mv = .Ptr (fnPtrVal.widen none)⌝ ∗
                CharonSimInv sc ci' TermPost .empty fr_cur Ω_preArgs env₀ extPin'))) →
        (∀ (cc : CallingConvention) (ret_ty : _root_.MiniRust.Ty) (argTys : List _root_.MiniRust.Ty),
          checkCallIndirectAbi ctx.sb.argCount c.erase.func cc = true →
          CallDestMrTyCompat sc ctx dest ret_ty →
          List.Forall₂ (CallArgOneMrTyCompat sc ctx) entry.inputTys argTys →
          Function.Wf T callee_fn pc.env.prog ∧
          Function.localsValidSize T callee_fn = true ∧
          cc = callee_fn.calling_convention ∧
          callee_fn.args.length = argTys.length ∧
          (∀ loc cty, (loc, cty) ∈ callee_fn.args.zip argTys →
            ∃ aty, callee_fn.locals.get loc = some aty ∧
              checkAbiCompatibility cty aty = .ret true ∧
              cty.Wf T pc.env.prog) ∧
          ∃ callee_ret_ty,
            callee_fn.locals.get callee_fn.ret = some callee_ret_ty ∧
            checkAbiCompatibility ret_ty callee_ret_ty = .ret true ∧
            ((placePackedMinAlignAny? ctx.krate dest.erase).isSome = true → callee_ret_ty = ret_ty)) →
        let hc := hsc_ctx.trans hcallees.hstd
        let e_std := callSpecEntryToStd hc entry
        let f_std := fun a_args =>
          cast (by simp only [CallSpecResult, e_std.hsigOut])
            (e_std.callModel (cast (by simp [e_std.hsigIn]) a_args))
        ∀ (fnVal : PolyValueExpr) (cc : CallingConvention)
          (cargs : List PolyArgumentExpr) (mDest : PolyPlaceExpr)
          (retTmp : Nat) (ptyId : PolyTyId) (rty_tmp : ResolvedTy)
          (mFn : ValueExpr) (mArgs : List ArgumentExpr) (env_exec : SymExecEnv sc.ctx),
          ((∃ p mp, c.erase.func = .Move p ∧ PlaceLowers ctx.krate ctx.ptrSize pc.bundle p mp ∧ fnVal = .Load mp) ∨
            (∃ co, c.erase.func = .Const co ∧ OperandLowers ctx.krate ctx.ptrSize pc.bundle (.Const co) fnVal)) ∧
            checkCallIndirectAbi ctx.sb.argCount c.erase.func cc = true ∧
            CallArgsLowers ctx.krate ctx.ptrSize pc.bundle c.erase.args cargs ∧
            PlaceLowers ctx.krate ctx.ptrSize pc.bundle dest.erase mDest ∧
            retTmp ∉ ctx.sb.locals.map (·.index) ∧
            lookupLocal? ctx.pf.locals retTmp = some ptyId ∧
            TyLowers ctx.krate ctx.ptrSize pc.bundle dest.ty.erase ptyId ∧
            resolvePoly? T pc.bundle ctx.κ.monoEnv ptyId false = .ok rty_tmp ∧
            ctx.mfn.locals.get ⟨mkName retTmp⟩ = some rty_tmp.ty ∧
            ValueInst T pc.bundle pc.env.prog ctx.tbl ctx.κ.monoEnv fnVal mFn ∧
            ListRel (ArgInst T pc.bundle pc.env.prog ctx.tbl ctx.κ.monoEnv) cargs mArgs →
          CharonSimInvCall sc ci TermPost fr Ω env_exec extPin -∗
          wpWith (sc.MSpecs ci.γt) ⊤ TermPost
            (do
              let env₀ ← it_dest env_exec
              let (env₁, argTup) ← it_args env₀
              let callRes ← entry.callModel argTup
              pure (applyCallPostEnv sc.ctx matchAbs env₁ callRes)) Ψ_call -∗
          (∀ env_call (fr_post : StackFrame (BasicMem T)) (st' : AstState T ctx ci rest),
            ⌜Thread.SameRuntime st.th st'.th ∧
              st'.th = { stack := (ci.callers ++ [ci.caller_fr]) ++ [fr_post],
                         state := .Enabled, unwind_payloads := ci.up }⌝ -∗
            Ψ_call env_call -∗
            CharonSimInvCall sc ci TermPost fr_post Ω_dest env_call extPin -∗
            LAstWP ctx ci TermPost ci.entryMask rest post st') -∗
          LUpd1 ctx.κ ci.γt ci.γf ⊤ ci.entryMask
            (iprop(∃ (sz : Size) (al : Align),
              ⌜(∀ fr0 : StackFrame (BasicMem T),
                  st.th = { stack := (ci.callers ++ [ci.caller_fr]) ++ [fr0],
                            state := .Enabled, unwind_payloads := ci.up } →
                  fr0.locals.get ⟨mkName retTmp⟩ = none) ∧
                rty_tmp.ty.layout? T = some (.Sized sz al) ∧
                rty_tmp.ty.Wf T pc.env.prog⌝ ∗
              (∀ th1 : Thread (BasicMem T),
                ⌜Thread.ExtendsLocals st.th th1⌝ -∗
                LValWP ctx.κ ci.γt ci.γf (threadWP pc.env TermPost) _root_.MiniRust.Iris.NoErrPost
                  ci.tid ⊤ ci.entryMask ci.entryMask th1 mFn
                  (fun callee_val _ => iprop(
                    ⌜ExceptT.run (pc.env.fnFromPtr callee_val) = .ret (.ok callee_fn)⌝ ∗
                    LArgListWP ctx.κ ci.γt ci.γf (threadWP pc.env TermPost) ci.tid ci.entryMask ci.entryMask th1 mArgs
                      (fun evalArgs => iprop(
                        ⌜Function.Wf T callee_fn pc.env.prog ∧
                          Function.localsValidSize T callee_fn = true ∧
                          cc = callee_fn.calling_convention ∧
                          callee_fn.locals.get callee_fn.ret = some rty_tmp.ty ∧
                          checkAbiCompatibility rty_tmp.ty rty_tmp.ty = .ret true ∧
                          callee_fn.args.length = evalArgs.length ∧
                          (∀ loc cval cty, (loc, cval, cty) ∈ callee_fn.args.zip evalArgs →
                            ∃ aty, callee_fn.locals.get loc = some aty ∧
                              checkAbiCompatibility cty aty = .ret true ∧
                              cty.Wf T pc.env.prog)⌝ ∗
                        listSep (fun (v, ty) => val_valid T pc.env v ty) evalArgs ∗
                        ∃ binds : AeneasCallBinds T GF Eff pc hvalid.stdCtx e_std.info,
                          (aeneasSigFnSpec hvalid.env hvalid.stdCtx (hcallees.hstd ▸ hvalid.bridge)
                            sc.MSpecs TermPost e_std.info f_std binds fnEnv.opaqueSpec).Pre ci.γt evalArgs ∗
                          (∀ (ret_val : MrValue) (mDest' : PolyPlaceExpr) (tmp_ty' : _root_.MiniRust.Ty),
                            (aeneasSigFnSpec hvalid.env hvalid.stdCtx (hcallees.hstd ▸ hvalid.bridge)
                              sc.MSpecs TermPost e_std.info f_std binds fnEnv.opaqueSpec).Post ci.γt ret_val -∗
                            ⌜mDest' = mDest ∧ tmp_ty' = rty_tmp.ty⌝ -∗
                            ∃ D : IProp GF,
                              ⌜D ⊢ WPi (embedLangStep ci.tid (pc.env.checkValueDerefLang ret_val tmp_ty').run) @>
                                langH T (threadWP pc.env TermPost) _root_.MiniRust.Iris.NoErrPost; ⊤ {{ fun () => D }}⌝ ∗
                              D ∗
                              (∀ thA mmDestA,
                                ⌜Thread.ExtendsLocals st.th thA ∧
                                  PlaceInst T pc.bundle pc.env.prog ctx.tbl ctx.κ.monoEnv mDest' mmDestA⌝ -∗
                                LPlaceWP ctx.κ ci.γt ci.γf (threadWP pc.env TermPost) _root_.MiniRust.Iris.NoErrPost
                                  ci.tid ⊤ ci.entryMask ci.entryMask thA mmDestA
                                  (fun ret_place ret_ty => iprop(
                                    ⌜ret_ty = tmp_ty'⌝ ∗
                                    live_place_pts_uninit T pc.env ret_place (.own 1) ret_ty ∗
                                    (live_place_pts T pc.env ret_place (.own 1) ret_val ret_ty -∗
                                      D -∗
                                      ∀ st' : AstState T ctx ci rest, ⌜Thread.SameRuntime st.th st'.th⌝ -∗
                                        LAstWP ctx ci TermPost ci.entryMask rest post st'))))))))))))) :
    let hc := hsc_ctx.trans hcallees.hstd
    let e_std := callSpecEntryToStd hc entry
    let f_std := fun a_args =>
      cast (by simp only [CallSpecResult, e_std.hsigOut])
        (e_std.callModel (cast (by simp [e_std.hsigIn]) a_args))
    (□ ▷ ∀ (fnName : FnName) (mfn : Function)
        (binds : AeneasCallBinds T GF Eff pc hvalid.stdCtx e_std.info),
      ⌜hcallees.callResolvesTo c.func fnName ∧
        pc.env.prog.functions.get fnName = some mfn⌝ -∗
      lfn_spec pc TermPost mfn
        (aeneasSigFnSpec hvalid.env hvalid.stdCtx (hcallees.hstd ▸ hvalid.bridge)
          sc.MSpecs TermPost e_std.info f_std binds fnEnv.opaqueSpec)) -∗
    ▷ LUpd1 ctx.κ ci.γt ci.γf ⊤ ci.entryMask
      iprop(∃ env_exec : SymExecEnv sc.ctx,
        CharonSimInvCall sc ci TermPost fr Ω env_exec extPin ∗
        wpWith (sc.MSpecs ci.γt) ⊤ TermPost
          (do
            let env₀ ← it_dest env_exec
            let (env₁, argTup) ← it_args env₀
            let callRes ← entry.callModel argTup
            pure (applyCallPostEnv sc.ctx matchAbs env₁ callRes)) Ψ_call ∗
        (∀ env_call (fr_post : StackFrame (BasicMem T)) (st' : AstState T ctx ci rest),
          ⌜Thread.SameRuntime st.th st'.th ∧
            st'.th = { stack := (ci.callers ++ [ci.caller_fr]) ++ [fr_post],
                       state := .Enabled, unwind_payloads := ci.up }⌝ -∗
          Ψ_call env_call -∗
          CharonSimInvCall sc ci TermPost fr_post Ω_dest env_call extPin -∗
          LAstWP ctx ci TermPost ci.entryMask rest post st')) -∗
    LAstWP ctx ci TermPost ci.entryMask (.Call c.erase dest.erase uw.erase :: rest) post st := by
  have hinPf : CallInPf ctx.krate ctx.ptrSize pc.bundle ctx.pf ctx.sb.argCount c.erase dest.erase :=
    astState_call_inPf st
  have ⟨fop, hfunc⟩ : ∃ fop, c.func = fop := ⟨c.func, rfl⟩
  cases fop with
  | Regular fp =>
    have hdir := halign.regular_direct c dest entry fp hinPf horacle hnbox hfunc
    have hdom := fun callee fnName hlow hci =>
      halign.regular_fn_dom c dest fp callee fnName hinPf hfunc hlow hci
    have hres := fun callee fnName hlow hci =>
      halign.regular_resolves c dest entry fp callee fnName hinPf horacle hnbox hfunc hlow hci
    cases hpk : placePackedMinAlignAny? ctx.krate dest.erase with
    | none =>
      exact mkExecCallCore_regular_unpacked_reborrow sc ctx ci TermPost tbl fnEnv hvalid callees hcallees
        fr matchAbs st hsc_ctx hpk fp hfunc hdir hdom hres Ψ_call
        (hRegUnpacked fp hfunc hpk)
    | some _ =>
      have hpk_t : (placePackedMinAlignAny? ctx.krate dest.erase).isSome = true := by simp [hpk]
      exact mkExecCallCore_regular_packed sc ctx ci TermPost tbl fnEnv hvalid callees hcallees
        fr matchAbs st hsc_ctx hpk_t fp hfunc hdir hdom hres Ψ_call
        (hRegPacked fp hfunc hpk_t)
  | Move p =>
    have hind : (∃ p, c.func = .Move p) ∨ (∃ co, c.func = .Const co) := Or.inl ⟨p, hfunc⟩
    obtain ⟨fnName, callee_fn, fnPtrVal, hres_fn, hfn_get, hdom_fn, hlval_fn, habi_fn⟩ :=
      halign.indirect_align c dest entry Ω_preArgs hinPf horacle hnbox hind
    cases hpk : placePackedMinAlignAny? ctx.krate dest.erase with
    | none =>
      exact mkExecCallCore_indirect_unpacked_reborrow sc ctx ci TermPost tbl fnEnv hvalid callees hcallees
        fr matchAbs st hsc_ctx hpk hind fnName callee_fn hres_fn hfn_get Ψ_call
        (hIndUnpacked hind hpk fnName callee_fn fnPtrVal hres_fn hfn_get hdom_fn hlval_fn habi_fn)
    | some _ =>
      have hpk_t : (placePackedMinAlignAny? ctx.krate dest.erase).isSome = true := by simp [hpk]
      exact mkExecCallCore_indirect_packed sc ctx ci TermPost tbl fnEnv hvalid callees hcallees
        fr matchAbs st hsc_ctx hpk_t hind fnName callee_fn hres_fn hfn_get Ψ_call
        (hIndPacked hind hpk_t fnName callee_fn fnPtrVal hres_fn hfn_get hdom_fn hlval_fn habi_fn)
  | Const co =>
    have hind : (∃ p, c.func = .Move p) ∨ (∃ co, c.func = .Const co) := Or.inr ⟨co, hfunc⟩
    obtain ⟨fnName, callee_fn, fnPtrVal, hres_fn, hfn_get, hdom_fn, hlval_fn, habi_fn⟩ :=
      halign.indirect_align c dest entry Ω_preArgs hinPf horacle hnbox hind
    cases hpk : placePackedMinAlignAny? ctx.krate dest.erase with
    | none =>
      exact mkExecCallCore_indirect_unpacked_reborrow sc ctx ci TermPost tbl fnEnv hvalid callees hcallees
        fr matchAbs st hsc_ctx hpk hind fnName callee_fn hres_fn hfn_get Ψ_call
        (hIndUnpacked hind hpk fnName callee_fn fnPtrVal hres_fn hfn_get hdom_fn hlval_fn habi_fn)
    | some _ =>
      have hpk_t : (placePackedMinAlignAny? ctx.krate dest.erase).isSome = true := by simp [hpk]
      exact mkExecCallCore_indirect_packed sc ctx ci TermPost tbl fnEnv hvalid callees hcallees
        fr matchAbs st hsc_ctx hpk_t hind fnName callee_fn hres_fn hfn_get Ψ_call
        (hIndPacked hind hpk_t fnName callee_fn fnPtrVal hres_fn hfn_get hdom_fn hlval_fn habi_fn)

end CallReborrowUnpackedAndDispatcher

/-! ## Section 2: Lockstep `LArgListWP` ↔ `EvalOperands` Engine -/

section CallArgListLockstep

variable {T : Type} [Target T] {GF : BundledGFunctors} {hlc : HasLC}
  [InvGS_gen hlc GF] [BasicMemGS T GF] [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF]
  [LLBCBaseGS GF]
  {Eff : _root_.ITree.Effect.{0}} {pc : ProgCtx T}
  {krate : Crate} {fd : FunDecl}

/-- Right `LUpd` elimination for `LArgWP`. -/
theorem LArgWP_lupd_r {sem : SemCtx T GF pc} (κ : InstCtx T GF pc sem) (γt : LLBCThreadId) (γf : GName)
    (SpawnOblig : ThreadId → Thread (BasicMem T) → IProp GF) (TermPost : TerminationInfo → IProp GF)
    (tid : ThreadId) {E F₁ F₂ F₃ : CoPset} {self : Thread (BasicMem T)} {arg : ArgumentExpr}
    {Φ Ψ : MrValue → _root_.MiniRust.Ty → IProp GF} :
    ⊢@{IProp GF}
      LArgWP κ γt γf SpawnOblig TermPost tid E F₁ F₂ self arg Φ -∗
      (∀ mv mty, Φ mv mty -∗ LUpd κ γt γf E E F₂ F₃ (Ψ mv mty)) -∗
      LArgWP κ γt γf SpawnOblig TermPost tid E F₁ F₃ self arg Ψ := by
  unfold LUpd LArgWP
  iintro Hwp Hcont Hframe Hpool
  iapply wpi_fupd
  ihave H1 := Hwp $$ Hframe Hpool
  iapply wpi_wand $$ H1
  iintro %res ⟨%hth, Hframe', Hpool', HΦ⟩
  ihave H2 := Hcont $$ %res.1.1 %res.1.2 HΦ Hframe' Hpool'
  imod H2 with ⟨Hframe'', Hpool'', HΨ⟩
  imodintro
  isplitr; · ipureintro; exact hth
  iframe Hframe'' Hpool'' HΨ

omit [LLBCBaseGS GF] in
private theorem evalArgsWP_fupd_r_cons
    (SpawnOblig : ThreadId → Thread (BasicMem T) → IProp GF)
    (tid : ThreadId) (mArg : ArgumentExpr) (mRest : List ArgumentExpr)
    (th : Thread (BasicMem T))
    (Ψ : SpecList (MrValue × _root_.MiniRust.Ty) × Thread (BasicMem T) → IProp GF) :
    evalArgsWP SpawnOblig tid pc.env (mArg :: mRest) th (fun r => iprop(|={⊤}=> Ψ r)) ⊢@{IProp GF}
      evalArgsWP SpawnOblig tid pc.env (mArg :: mRest) th Ψ := by
  induction mRest generalizing mArg th Ψ with
  | nil =>
    dsimp only [evalArgsWP]
    iintro Hwp
    iapply wpi_fupd
    iexact Hwp
  | cons mArg2 mRest2 ih =>
    dsimp only [evalArgsWP]
    iintro Hwp
    iapply wpi_wand $$ Hwp
    iintro %res H2
    rcases res with ⟨v1, th1⟩
    dsimp only
    have hih := ih mArg2 th1 (fun (vs, th2) => Ψ (v1 :: vs, th2))
    dsimp only [evalArgsWP] at hih
    iapply hih
    iexact H2

/-- Left `LUpd` elimination for non-empty `LArgListWP`. -/
theorem LArgListWP_lupd_l_cons {sem : SemCtx T GF pc}
    (κ : InstCtx T GF pc sem) (γt : LLBCThreadId) (γf : GName)
    (SpawnOblig : ThreadId → Thread (BasicMem T) → IProp GF)
    (tid : ThreadId) {F₁ F₁' F₂ : CoPset}
    {self : Thread (BasicMem T)} {mArg : ArgumentExpr} {mRest : List ArgumentExpr}
    {Φ : SpecList (MrValue × _root_.MiniRust.Ty) → IProp GF} :
    LUpd κ γt γf ⊤ ⊤ F₁ F₁' (LArgListWP κ γt γf SpawnOblig tid F₁' F₂ self (mArg :: mRest) Φ) ⊢@{IProp GF}
      LArgListWP κ γt γf SpawnOblig tid F₁ F₂ self (mArg :: mRest) Φ := by
  unfold LUpd LArgListWP
  dsimp only [evalArgsWP]
  iintro Hupd Hframe Hpool
  ihave H1 := Hupd $$ Hframe Hpool
  imod H1 with ⟨Hframe', Hpool', Hwp⟩
  iapply Hwp $$ Hframe' Hpool'

/-- Right `LUpd` elimination for non-empty `LArgListWP`. -/
theorem LArgListWP_lupd_r_cons {sem : SemCtx T GF pc}
    (κ : InstCtx T GF pc sem) (γt : LLBCThreadId) (γf : GName)
    (SpawnOblig : ThreadId → Thread (BasicMem T) → IProp GF)
    (tid : ThreadId) {F₁ F₂ F₃ : CoPset}
    {self : Thread (BasicMem T)} {mArg : ArgumentExpr} {mRest : List ArgumentExpr}
    {Φ : SpecList (MrValue × _root_.MiniRust.Ty) → IProp GF} :
    LArgListWP κ γt γf SpawnOblig tid F₁ F₂ self (mArg :: mRest)
      (fun evalArgs => LUpd κ γt γf ⊤ ⊤ F₂ F₃ (Φ evalArgs)) ⊢@{IProp GF}
      LArgListWP κ γt γf SpawnOblig tid F₁ F₃ self (mArg :: mRest) Φ := by
  unfold LUpd LArgListWP
  iintro Hwp Hframe Hpool
  iapply (evalArgsWP_fupd_r_cons SpawnOblig tid mArg mRest self)
  ihave H1 := Hwp $$ Hframe Hpool
  iapply (evalArgsWP_mono SpawnOblig tid pc.env (mArg :: mRest) self
    (fun (evalArgs, th1) => iprop(⌜th1 = self⌝ ∗ LLBCFrame κ γt γf ∗ NaPool γt F₂ ∗
      (LLBCFrame κ γt γf -∗ NaPool γt F₂ -∗ |={⊤}=> LLBCFrame κ γt γf ∗ NaPool γt F₃ ∗ Φ evalArgs))) _)
  isplitr [H1]
  · iintro %res
    rcases res with ⟨evalArgs, th1⟩
    iintro ⟨%hth, Hf', Hp', Hupd⟩
    ihave H2 := Hupd $$ Hf' Hp'
    imod H2 with ⟨Hf'', Hp'', HΦ⟩
    imodintro
    isplitr; · ipureintro; exact hth
    iframe Hf'' Hp'' HΦ
  · iexact H1

/-- Uniform `LUpd1`-bracketed argument-list WP (`LUpd1` before and after `LArgListWP`),
    allowing 0-argument calls (`args = []`) and multi-argument calls (`args = a :: as`) to
    execute `LUpd1` / `|={⊤}=>` uniformly before and after argument evaluation. -/
noncomputable def LArgListWPLUpd {sem : SemCtx T GF pc}
    (κ : InstCtx T GF pc sem) (γt : LLBCThreadId) (γf : GName)
    (SpawnOblig : ThreadId → Thread (BasicMem T) → IProp GF) (tid : ThreadId) (F : CoPset)
    (self : Thread (BasicMem T)) (args : SpecList ArgumentExpr)
    (Φ : SpecList (MrValue × _root_.MiniRust.Ty) → IProp GF) : IProp GF :=
  LUpd1 κ γt γf ⊤ F
    (LArgListWP κ γt γf SpawnOblig tid F F self args
      (fun evalArgs => LUpd1 κ γt γf ⊤ F (Φ evalArgs)))

theorem LArgListWPLUpd_of_LArgListWP {sem : SemCtx T GF pc}
    (κ : InstCtx T GF pc sem) (γt : LLBCThreadId) (γf : GName)
    (SpawnOblig : ThreadId → Thread (BasicMem T) → IProp GF) (tid : ThreadId) {F : CoPset}
    {self : Thread (BasicMem T)} {args : SpecList ArgumentExpr}
    {Φ : SpecList (MrValue × _root_.MiniRust.Ty) → IProp GF} :
    LArgListWP κ γt γf SpawnOblig tid F F self args Φ ⊢@{IProp GF}
      LArgListWPLUpd κ γt γf SpawnOblig tid F self args Φ := by
  unfold LArgListWPLUpd LUpd1 LUpd
  iintro Hwp Hf Hp
  imodintro
  iframe Hf Hp
  iapply (LArgListWP_wand κ γt γf SpawnOblig tid) $$ [] Hwp
  iintro %evalArgs HΦ Hf' Hp'
  imodintro
  iframe Hf' Hp' HΦ

theorem LArgListWPLUpd_wand {sem : SemCtx T GF pc}
    (κ : InstCtx T GF pc sem) (γt : LLBCThreadId) (γf : GName)
    (SpawnOblig : ThreadId → Thread (BasicMem T) → IProp GF) (tid : ThreadId) {F : CoPset}
    {self : Thread (BasicMem T)} {args : SpecList ArgumentExpr}
    {Φ Ψ : SpecList (MrValue × _root_.MiniRust.Ty) → IProp GF} :
    ⊢@{IProp GF}
      (∀ evalArgs, Φ evalArgs -∗ Ψ evalArgs) -∗
      LArgListWPLUpd κ γt γf SpawnOblig tid F self args Φ -∗
      LArgListWPLUpd κ γt γf SpawnOblig tid F self args Ψ := by
  unfold LArgListWPLUpd LUpd1 LUpd
  iintro Hwand Hupd Hf Hp
  ihave H1 := Hupd $$ Hf Hp
  imod H1 with ⟨Hf', Hp', Hwp⟩
  imodintro
  iframe Hf' Hp'
  iapply (LArgListWP_wand κ γt γf SpawnOblig tid) $$ [Hwand] Hwp
  iintro %evalArgs Hupd2 Hf'' Hp''
  ihave H2 := Hupd2 $$ Hf'' Hp''
  imod H2 with ⟨Hf3, Hp3, HΦ⟩
  imodintro
  iframe Hf3 Hp3
  iapply Hwand $$ HΦ

theorem LArgListWPLUpd_lupd_l {sem : SemCtx T GF pc}
    (κ : InstCtx T GF pc sem) (γt : LLBCThreadId) (γf : GName)
    (SpawnOblig : ThreadId → Thread (BasicMem T) → IProp GF) (tid : ThreadId) {F : CoPset}
    {self : Thread (BasicMem T)} {args : SpecList ArgumentExpr}
    {Φ : SpecList (MrValue × _root_.MiniRust.Ty) → IProp GF} :
    LUpd1 κ γt γf ⊤ F (LArgListWPLUpd κ γt γf SpawnOblig tid F self args Φ) ⊢@{IProp GF}
      LArgListWPLUpd κ γt γf SpawnOblig tid F self args Φ := by
  unfold LArgListWPLUpd LUpd1 LUpd
  iintro H1 Hf Hp
  ihave H1' := H1 $$ Hf Hp
  imod H1' with ⟨Hf', Hp', H2⟩
  iapply H2 $$ Hf' Hp'

theorem LArgListWPLUpd_fupd_l {sem : SemCtx T GF pc}
    (κ : InstCtx T GF pc sem) (γt : LLBCThreadId) (γf : GName)
    (SpawnOblig : ThreadId → Thread (BasicMem T) → IProp GF) (tid : ThreadId) {F : CoPset}
    {self : Thread (BasicMem T)} {args : SpecList ArgumentExpr}
    {Φ : SpecList (MrValue × _root_.MiniRust.Ty) → IProp GF} :
    (|={⊤}=> LArgListWPLUpd κ γt γf SpawnOblig tid F self args Φ) ⊢@{IProp GF}
      LArgListWPLUpd κ γt γf SpawnOblig tid F self args Φ := by
  unfold LArgListWPLUpd LUpd1 LUpd
  iintro H1 Hf Hp
  imod H1
  iapply H1 $$ Hf Hp

theorem LArgListWPLUpd_lupd_r {sem : SemCtx T GF pc}
    (κ : InstCtx T GF pc sem) (γt : LLBCThreadId) (γf : GName)
    (SpawnOblig : ThreadId → Thread (BasicMem T) → IProp GF) (tid : ThreadId) {F : CoPset}
    {self : Thread (BasicMem T)} {args : SpecList ArgumentExpr}
    {Φ : SpecList (MrValue × _root_.MiniRust.Ty) → IProp GF} :
    LArgListWPLUpd κ γt γf SpawnOblig tid F self args
      (fun evalArgs => LUpd1 κ γt γf ⊤ F (Φ evalArgs)) ⊢@{IProp GF}
      LArgListWPLUpd κ γt γf SpawnOblig tid F self args Φ := by
  unfold LArgListWPLUpd LUpd1 LUpd
  iintro Hupd Hf Hp
  ihave H0 := Hupd $$ Hf Hp
  imod H0 with ⟨Hf', Hp', Hwp⟩
  imodintro
  iframe Hf' Hp'
  iapply (LArgListWP_wand κ γt γf SpawnOblig tid) $$ [] Hwp
  iintro %evalArgs H1 Hf1 Hp1
  ihave H1' := H1 $$ Hf1 Hp1
  imod H1' with ⟨Hf2, Hp2, H2⟩
  iapply H2 $$ Hf2 Hp2

theorem LArgListWPLUpd_fupd_r {sem : SemCtx T GF pc}
    (κ : InstCtx T GF pc sem) (γt : LLBCThreadId) (γf : GName)
    (SpawnOblig : ThreadId → Thread (BasicMem T) → IProp GF) (tid : ThreadId) {F : CoPset}
    {self : Thread (BasicMem T)} {args : SpecList ArgumentExpr}
    {Φ : SpecList (MrValue × _root_.MiniRust.Ty) → IProp GF} :
    LArgListWPLUpd κ γt γf SpawnOblig tid F self args
      (fun evalArgs => iprop(|={⊤}=> Φ evalArgs)) ⊢@{IProp GF}
      LArgListWPLUpd κ γt γf SpawnOblig tid F self args Φ := by
  iintro H
  iapply (LArgListWPLUpd_lupd_r κ γt γf SpawnOblig tid)
  iapply (LArgListWPLUpd_wand κ γt γf SpawnOblig tid) $$ [] H
  iintro %evalArgs H1
  unfold LUpd1 LUpd
  iintro Hf Hp
  imod H1
  imodintro
  iframe Hf Hp H1

theorem LArgListWPLUpd_nil {sem : SemCtx T GF pc}
    (κ : InstCtx T GF pc sem) (γt : LLBCThreadId) (γf : GName)
    (SpawnOblig : ThreadId → Thread (BasicMem T) → IProp GF) (tid : ThreadId) {F : CoPset}
    (self : Thread (BasicMem T)) :
    (emp : IProp GF) ⊢@{IProp GF}
      LArgListWPLUpd κ γt γf SpawnOblig tid F self []
        (fun evalArgs => iprop(⌜evalArgs = []⌝)) := by
  iintro H
  iapply LArgListWPLUpd_of_LArgListWP
  iapply (LArgListWP_nil κ γt γf SpawnOblig tid self) $$ H

theorem LArgListWPLUpd_nil_elim {sem : SemCtx T GF pc}
    (κ : InstCtx T GF pc sem) (γt : LLBCThreadId) (γf : GName)
    (SpawnOblig : ThreadId → Thread (BasicMem T) → IProp GF) (tid : ThreadId) {F : CoPset}
    {self : Thread (BasicMem T)}
    {Φ : SpecList (MrValue × _root_.MiniRust.Ty) → IProp GF} :
    LArgListWPLUpd κ γt γf SpawnOblig tid F self [] Φ ⊢@{IProp GF}
      LUpd1 κ γt γf ⊤ F (Φ []) := by
  unfold LArgListWPLUpd LArgListWP evalArgsWP LUpd1 LUpd
  iintro H1 Hf Hp
  ihave H1' := H1 $$ Hf Hp
  imod H1' with ⟨Hf1, Hp1, Hwp⟩
  icases Hwp $$ Hf1 Hp1 with ⟨_, Hf2, Hp2, H2⟩
  iapply H2 $$ Hf2 Hp2

theorem LArgListWPLUpd_to_LArgListWP_cons {sem : SemCtx T GF pc}
    (κ : InstCtx T GF pc sem) (γt : LLBCThreadId) (γf : GName)
    (SpawnOblig : ThreadId → Thread (BasicMem T) → IProp GF) (tid : ThreadId) {F : CoPset}
    {self : Thread (BasicMem T)} {mArg : ArgumentExpr} {mRest : List ArgumentExpr}
    {Φ : SpecList (MrValue × _root_.MiniRust.Ty) → IProp GF} :
    LArgListWPLUpd κ γt γf SpawnOblig tid F self (mArg :: mRest) Φ ⊢@{IProp GF}
      LArgListWP κ γt γf SpawnOblig tid F F self (mArg :: mRest) Φ := by
  unfold LArgListWPLUpd LUpd1
  exact (LArgListWP_lupd_l_cons κ γt γf SpawnOblig tid).trans
    (LArgListWP_lupd_r_cons κ γt γf SpawnOblig tid)

theorem LArgListWPLUpd_cons_wand {sem : SemCtx T GF pc}
    (κ : InstCtx T GF pc sem) (γt : LLBCThreadId) (γf : GName)
    (SpawnOblig : ThreadId → Thread (BasicMem T) → IProp GF) (tid : ThreadId) (F : CoPset)
    (self : Thread (BasicMem T)) (mArg : ArgumentExpr) (mRest : List ArgumentExpr)
    (Φ : SpecList (MrValue × _root_.MiniRust.Ty) → IProp GF) :
    LArgWP κ γt γf SpawnOblig _root_.MiniRust.Iris.NoErrPost tid ⊤ F F self mArg
      (fun mv mty =>
        LArgListWPLUpd κ γt γf SpawnOblig tid F self mRest
          (fun mvs => Φ ((mv, mty) :: mvs))) -∗
    LArgListWPLUpd κ γt γf SpawnOblig tid F self (mArg :: mRest) Φ := by
  iintro Hwp
  unfold LArgListWPLUpd
  have hwrap :
      LArgListWP κ γt γf SpawnOblig tid F F self (mArg :: mRest)
        (fun evalArgs => LUpd1 κ γt γf ⊤ F (Φ evalArgs)) ⊢@{IProp GF}
      LUpd1 κ γt γf ⊤ F
        (LArgListWP κ γt γf SpawnOblig tid F F self (mArg :: mRest)
          (fun evalArgs => LUpd1 κ γt γf ⊤ F (Φ evalArgs))) := by
    unfold LUpd1 LUpd
    iintro H Hf Hp; imodintro; iframe Hf Hp H
  iapply hwrap
  iapply (LArgListWP_cons κ γt γf SpawnOblig tid self mArg mRest
    (fun evalArgs => LUpd1 κ γt γf ⊤ F (Φ evalArgs)) _ .rfl)
  cases mRest with
  | nil =>
    iapply (LArgWP_lupd_r κ γt γf SpawnOblig _root_.MiniRust.Iris.NoErrPost tid
      (E := ⊤) (F₁ := F) (F₂ := F) (F₃ := F)) $$ Hwp
    iintro %mv %mty Hrest
    iexact Hrest
  | cons mArg2 mRest2 =>
    iapply (LArgWP_wand κ γt γf SpawnOblig _root_.MiniRust.Iris.NoErrPost tid) $$ [] Hwp
    iintro %mv %mty Hrest
    iapply (LArgListWP_lupd_l_cons κ γt γf SpawnOblig tid) $$ Hrest

/-! ### 2.1 `checkCallArgLowers` Inversion & `CallArgOneMrTyCompat` Pending Extraction -/

omit [Target T] [InvGS_gen hlc GF] [BasicMemGS T GF] [OutputGS GF] [ThreadStatusGS GF]
  [ParLockGS GF] [LLBCBaseGS GF] in
theorem checkCallArgLowers_byValue_inv
    {kr : _root_.MiniRust.LLBC.Crate} {ptrSize : Nat} {bundle : PolyBundle}
    {op : _root_.MiniRust.LLBC.Operand} {pVal : PolyValueExpr}
    (h : checkCallArgLowers kr ptrSize bundle op (.ByValue pVal) = true) :
    OperandLowers kr ptrSize bundle op pVal := by
  unfold OperandLowers
  cases op with
  | Move pl =>
    simp only [checkCallArgLowers] at h
    split at h
    · exact h
    · simp only [Bool.and_eq_true] at h
      exact h.2
  | Copy _ | Const _ =>
    simpa [checkCallArgLowers] using h

omit [Target T] [InvGS_gen hlc GF] [BasicMemGS T GF] [OutputGS GF] [ThreadStatusGS GF]
  [ParLockGS GF] [LLBCBaseGS GF] in
theorem checkCallArgLowers_inPlace_inv
    {kr : _root_.MiniRust.LLBC.Crate} {ptrSize : Nat} {bundle : PolyBundle}
    {op : _root_.MiniRust.LLBC.Operand} {pPl : PolyPlaceExpr}
    (h : checkCallArgLowers kr ptrSize bundle op (.InPlace pPl) = true) :
    ∃ pl, op = .Move pl ∧
      (∀ base, pl.kind ≠ .Projection base .PtrMetadata) ∧
      packedSubsliceInfoAny? kr pl = none ∧
      placePackedMinAlignAny? kr pl = none ∧
      PlaceLowers kr ptrSize bundle pl pPl := by
  cases op with
  | Copy _ | Const _ => simp [checkCallArgLowers] at h
  | Move pl =>
    dsimp only [checkCallArgLowers] at h
    refine ⟨pl, rfl, ?_, ?_⟩
    · intro base hpm
      rw [hpm] at h
      cases h
    · unfold PlaceLowers
      cases hpk : pl.kind with
      | Local _ | Global _ _ =>
        rw [hpk] at h
        simp only [Bool.and_eq_true, Option.isNone_iff_eq_none] at h
        exact ⟨h.1.1, h.1.2, h.2⟩
      | Projection base elem =>
        rw [hpk] at h
        cases elem with
        | PtrMetadata => exact False.elim (Bool.false_ne_true h)
        | _ =>
          simp only [Bool.and_eq_true, Option.isNone_iff_eq_none] at h
          exact ⟨h.1.1, h.1.2, h.2⟩

theorem PendingRuntimeMatch_mrTyCompat
    {sc : CharonStateCtx T GF Eff pc krate fd} {sem : SemCtx T GF pc}
    {ctx : AstFunCtx T GF pc sem}
    (ci : AstCallerInfo T ctx) (TermPost : TerminationInfo → IProp GF)
    (L : LLBC.Loan → LLBC.Loan) (Γ : SymValTypedEnv T GF Eff pc)
    (Γ_symB : SymBValEnv) (S : ShrLoanPin T GF Eff pc)
    (anonTy? : LLBC.Unnamed → Option SymTy) (anonApp? : LLBC.Unnamed → Option TyApp)
    (F_anon : LLBC.Unnamed → BorShrFracMap) (llbcAnon : LLBC.Unnamed → LLBCVal) :
    ∀ (Ω : SymState) (pending : List (PendingEntry T)),
      PendingRuntimeMatch sc ci TermPost L Γ Γ_symB S anonTy? anonApp? F_anon llbcAnon Ω pending ⊢@{IProp GF}
        PendingRuntimeMatch sc ci TermPost L Γ Γ_symB S anonTy? anonApp? F_anon llbcAnon Ω pending ∗
        ⌜List.Forall₂ (CallArgOneMrTyCompat sc ctx)
          (pending.map (fun e => e.2.1)) (pending.map (fun e => e.2.2.2))⌝ := by
  intro Ω pending
  induction pending generalizing Ω with
  | nil =>
    iintro H
    isplitl [H]; · iexact H
    ipureintro; exact List.Forall₂.nil
  | cons hd tl ih =>
    rcases hd with ⟨v, τ, mv, ty_mr⟩
    dsimp only [PendingRuntimeMatch, List.map_cons]
    iintro ⟨Hone, Hrest⟩
    unfold PendingRuntimeOne
    icases Hone with ⟨%τ_i, %t_i, %rty_i, %P_val, %hp, #Hvv, HP⟩
    have h1 : CallArgOneMrTyCompat sc ctx τ ty_mr :=
      ⟨τ_i, t_i, rty_i, hp.2.1, hp.2.2.2.1, hp.2.2.2.2.2.2.1, hp.2.2.2.2.2.2.2.1⟩
    icases ih (pushPendingAnon Ω v) $$ Hrest with ⟨Hrest', %htl⟩
    isplitl [HP Hrest']
    · isplitl [HP]
      · iexists τ_i, t_i, rty_i, P_val
        isplitr; · ipureintro; exact hp
        iframe Hvv HP
      · iexact Hrest'
    · ipureintro; exact List.Forall₂.cons h1 htl

private theorem callArg_forall2_drop_prefix
    {α β : Type} {R : α → β → Prop} :
    ∀ (xs₁ xs₂ : List α) (ys₁ ys₂ : List β),
      xs₁.length = ys₁.length →
      List.Forall₂ R (xs₁ ++ xs₂) (ys₁ ++ ys₂) →
      List.Forall₂ R xs₂ ys₂
  | [], xs₂, [], ys₂, _, h => h
  | _ :: _, _, [], _, hlen, _ => by simp at hlen
  | [], _, _ :: _, _, hlen, _ => by simp at hlen
  | _ :: xs₁, xs₂, _ :: ys₁, ys₂, hlen, h => by
    cases h with
    | cons _ htl => exact callArg_forall2_drop_prefix xs₁ xs₂ ys₁ ys₂ (Nat.succ.inj hlen) htl

theorem CharonSimInvPending_mrTyCompat_suffix
    {sc : CharonStateCtx T GF Eff pc krate fd} {sem : SemCtx T GF pc}
    {ctx : AstFunCtx T GF pc sem}
    {ci : AstCallerInfo T ctx} {TermPost : TerminationInfo → IProp GF}
    {extPin : CharonExtPinInv GF} {extHook : CharonExtPinHook T GF sc}
    {fr : StackFrame (BasicMem T)} {Ω : SymState}
    (pending triples : List (PendingEntry T)) {env : SymExecEnv sc.ctx} :
    CharonSimInvPending sc ci TermPost extPin fr Ω (pending ++ triples) env extHook ⊢@{IProp GF}
      CharonSimInvPending sc ci TermPost extPin fr Ω (pending ++ triples) env extHook ∗
      ⌜List.Forall₂ (CallArgOneMrTyCompat sc ctx)
        (triples.map (fun e => e.2.1)) (triples.map (fun e => e.2.2.2))⌝ := by
  unfold CharonSimInvPending CharonStateInterpPending
  iintro ⟨%hNoUb, ⟨%wit, Hbody, Hpend⟩, Hpool, Hext⟩
  icases PendingRuntimeMatch_mrTyCompat ci TermPost wit.L wit.Γ wit.Γ_symB wit.S
    wit.anonTy? wit.anonApp? wit.F_anon wit.llbcAnon Ω (pending ++ triples) $$ Hpend with ⟨Hpend', %hall⟩
  simp only [List.map_append] at hall
  have hsuf : List.Forall₂ (CallArgOneMrTyCompat sc ctx)
      (triples.map (fun e => e.2.1)) (triples.map (fun e => e.2.2.2)) :=
    callArg_forall2_drop_prefix
      (pending.map (fun e => e.2.1)) (triples.map (fun e => e.2.1))
      (pending.map (fun e => e.2.2.2)) (triples.map (fun e => e.2.2.2))
      (by simp) hall
  isplitl [Hbody Hpend' Hpool Hext]
  · isplitr; · ipureintro; exact hNoUb
    isplitl [Hbody Hpend']
    · iexists wit; iframe Hbody Hpend'
    · iframe Hpool Hext
  · ipureintro; exact hsuf

omit [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF] [LLBCBaseGS GF] in
private theorem callArg_bigSepL2_val_valid_to_listSep :
    ∀ (triples : List (PendingEntry T)),
      ([∗list] mv; ty_mr ∈ triples.map (fun e => e.2.2.1); triples.map (fun e => e.2.2.2),
        val_valid T pc.env mv ty_mr) ⊢@{IProp GF}
      listSep (fun (v, ty) => val_valid T pc.env v ty) (triples.map (fun e => (e.2.2.1, e.2.2.2)))
  | [] => by
    simp only [List.map_nil, listSep]
    iintro _; itrivial
  | (_, _, mv, ty_mr) :: tl => by
    simp only [List.map_cons, listSep]
    iintro ⟨#H1, Htl⟩
    isplitr; · iexact H1
    iapply (callArg_bigSepL2_val_valid_to_listSep tl) $$ Htl

/-! ### 2.2 Single-Argument & Argument-List Lockstep Execution -/

private theorem callArg_lupd_ub_elim
    {sc : CharonStateCtx T GF Eff pc krate fd}
    {sem : SemCtx T GF pc} {astCtx : AstFunCtx T GF pc sem} {ci : AstCallerInfo T astCtx}
    {TermPost : TerminationInfo → IProp GF}
    (hNoUb : ∀ msg, TermPost (.Ub msg) ⊢@{IProp GF} ⌜False⌝)
    (msg : String) {R : Type} (Ψ : R → IProp GF) (Q : IProp GF) :
    wpWith (sc.MSpecs ci.γt) ⊤ TermPost (Aeneas.ITree.ub msg : _root_.ITree.ITree (termE ⊕ₑ Eff) R) Ψ ⊢@{IProp GF}
      LUpd1 astCtx.κ ci.γt ci.γf ⊤ ci.entryMask Q :=
  epo_lupd_ub_elim (sc.MSpecs ci.γt) hNoUb msg Ψ

private theorem callArg_lupd_elim_fupd {sem : SemCtx T GF pc} {astCtx : AstFunCtx T GF pc sem}
    {ci : AstCallerInfo T astCtx} {P Q : IProp GF} :
    (|={⊤}=> P) ⊢@{IProp GF}
      (P -∗ LUpd1 astCtx.κ ci.γt ci.γf ⊤ ci.entryMask Q) -∗
      LUpd1 astCtx.κ ci.γt ci.γf ⊤ ci.entryMask Q := by
  unfold LUpd1 LUpd
  iintro >HP Hk Hf Hp
  iapply Hk $$ HP Hf Hp

omit [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF] in
private theorem callArg_wp_congr_wand
    {sc : CharonStateCtx T GF Eff pc krate fd}
    {γt : LLBCThreadId} {TermPost : TerminationInfo → IProp GF}
    {R : Type} {t₁ t₂ : _root_.ITree.ITree (termE ⊕ₑ Eff) R}
    (Ψ : R → IProp GF) :
    ⌜t₁ = t₂⌝ -∗
      wpWith (sc.MSpecs γt) ⊤ TermPost t₁ Ψ -∗
      wpWith (sc.MSpecs γt) ⊤ TermPost t₂ Ψ := by
  iintro %heq Hwp; subst heq; iexact Hwp

omit [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF] in
private theorem callArg_wpWith_cast_ty
    {sc : CharonStateCtx T GF Eff pc krate fd}
    {TermPost : TerminationInfo → IProp GF} {γt : LLBCThreadId}
    {τ' τ : SymTy} (heq : sc.ctx.carrier τ' = sc.ctx.carrier τ)
    (it : SymExecEnv sc.ctx → _root_.ITree.ITree (termE ⊕ₑ Eff) (SymExecEnv sc.ctx × sc.ctx.carrier τ'))
    (env : SymExecEnv sc.ctx)
    (Ψ : (SymExecEnv sc.ctx × sc.ctx.carrier τ) → IProp GF) :
    wpWith (sc.MSpecs γt) ⊤ TermPost
      ((if h : τ' = τ then h ▸ it else fun env => do let (e, a) ← it env; pure (e, cast heq a)) env) Ψ ⊢@{IProp GF}
      wpWith (sc.MSpecs γt) ⊤ TermPost (it env) (fun p => iprop(|={⊤}=> Ψ (p.1, cast heq p.2))) := by
  split
  · rename_i h; cases h; exact wpWith_mono fun _ => fupd_intro
  · exact (wpWith_bind_inv _ _ _).trans (wpWith_mono fun _ => by dsimp only; rw [wpWith_pure])

/-- `.Move pl` lowered as `.InPlace mmPl` (`checkCallArgLowers` + `ArgInst.inPlace`):
    executes `larg_inPlace_live` in lockstep with `EvalOperandRange` `.move`, moving the live
    value into `pending ++ [(v, τ, mv, ty_mr)]` and overwriting `pl`'s hole with `.bot`. -/
theorem evalCallArg_inPlace_move_pending_sound
    {sc : CharonStateCtx T GF Eff pc krate fd}
    {ctx : AstFunCtx T GF pc SemCtx.empty}
    (hwf : CharonEvalStaticWf sc ctx)
    {ci : AstCallerInfo T ctx} {TermPost : TerminationInfo → IProp GF}
    {extPin : CharonExtPinInv GF} {extHook : CharonExtPinHook T GF sc}
    (hstab : CharonExtPinExprStable sc extHook)
    (pending : List (PendingEntry T))
    (fr : StackFrame (BasicMem T)) (th : Thread (BasicMem T))
    (hth : th = { stack := (ci.callers ++ [ci.caller_fr]) ++ [fr], state := .Enabled, unwind_payloads := ci.up })
    {s₀ s₁ : SymId} {Ω Ω' : SymState} (env_exec : SymExecEnv sc.ctx)
    {pl : MiniRust.LLBC.Reg.Place} {v_op : SymVal} {τ_op : SymTy}
    {it_op : SymExecEnv sc.ctx → _root_.ITree.ITree (termE ⊕ₑ Eff) (SymExecEnv sc.ctx × sc.ctx.carrier τ_op)}
    (hs₀ : (pushPendingAnons Ω (pending.map Prod.fst)).freshSym ≤ s₀)
    (hop_eval : EvalOperandRange krate sc.opaqueAdts sc.ctx sc.sglobSig s₀ s₁ Ω (.Move pl) v_op τ_op Ω' it_op)
    (hpend_box : ∀ w ∈ pending.map Prod.fst, boxDerefPtrPlacesInVal w = [])
    {pPl : PolyPlaceExpr} {mmPl : PlaceExpr}
    (hpl_ast : fdPlaceAstWf krate fd sc.ctx.aliasFuel pl = true)
    (hpl_l : PlaceLowers ctx.krate ctx.ptrSize pc.bundle pl.erase pPl)
    (hpi_l : PlaceInst T pc.bundle pc.env.prog ctx.tbl ctx.κ.monoEnv pPl mmPl)
    (Φ : MrValue → _root_.MiniRust.Ty → IProp GF)
    (Ψ : (SymExecEnv sc.ctx × sc.ctx.carrier τ_op) → IProp GF) :
    CharonSimInvPending sc ci TermPost extPin fr Ω pending env_exec extHook -∗
      wpWith (sc.MSpecs ci.γt) ⊤ TermPost (it_op env_exec) Ψ -∗
      (∀ env_out a_out mv ty_mr,
        ⌜SymEnvValsAgreeOn (pushPendingAnons Ω' (pending.map Prod.fst)) env_exec env_out ∧
          (pushPendingAnons Ω' (pending.map Prod.fst ++ [v_op])).freshSym ≤ s₁⌝ -∗
        Ψ (env_out, a_out) -∗
        CharonSimInvPending sc ci TermPost extPin fr Ω' (pending ++ [(v_op, τ_op, mv, ty_mr)]) env_out extHook -∗
        val_valid T pc.env mv ty_mr -∗
        Φ mv ty_mr) -∗
      LArgWP ctx.κ ci.γt ci.γf (threadWP pc.env TermPost) _root_.MiniRust.Iris.NoErrPost ci.tid
        ⊤ ci.entryMask ci.entryMask th (.InPlace mmPl) Φ := by
  have hs₁ : (pushPendingAnons Ω' (pending.map Prod.fst ++ [v_op])).freshSym ≤ s₁ :=
    evalOperandRange_freshSym_le hs₀ hop_eval
  obtain ⟨n, hn⟩ := hop_eval
  cases hn with
  | move valOf hexpr_at hbounds hres hbox_base hnotInShr hread hnoLoans hnoBot hnoIgn
      _hnoBoxPtr hty htym hwrite _hval =>
    rename_i Ω_pl sp it_pl hole_pl
    subst hth
    cases hole_pl with
    | anonHole _ _ =>
      have hl := epo_resolvePlace_hole_isLocal hres
      simp [SymHole.isLocal] at hl
    | localHole x C =>
      have hfresh_pl : ∀ σ, s₀ ≤ σ → σ < s₁ → ∀ w ∈ pending.map Prod.fst, w.containsSym σ = false :=
        fun _ hle _ => disj_pending_of_freshSym_le (Nat.le_trans hs₀ hle)
      have hbox_p : noAliasedBoxDerefPtr (pushPendingAnons Ω_pl (pending.map Prod.fst)) sp = true ∨
          ∃ s, τ_op = .scalar s ∧ semValMatchesErasedTy krate sc.opaqueAdts v_op (.scalar s) = true :=
        Or.inl (epo_noAliasedBoxDerefPtr_pushPendingAnons hbox_base hpend_box)
      have hmatch : symPlaceMatchesPlace pl sp = true :=
        symPlaceMatchesPlace_of_evalPlaceRange ⟨n, hexpr_at⟩
      obtain ⟨han_w, _, _, _⟩ := localHole_write?_comm_pushPendingAnons hwrite (pending.map Prod.fst)
      have hsub_w := localHole_write_bot_allSyms_allLoans_sub hwrite (pending.map Prod.fst)
      let th₀ : Thread (BasicMem T) :=
        { stack := (ci.callers ++ [ci.caller_fr]) ++ [fr], state := .Enabled, unwind_payloads := ci.up }
      dsimp only
      iintro Hsim Hwp Hk
      let it_mv : _root_.ITree.ITree (termE ⊕ₑ Eff) (SymExecEnv sc.ctx × sc.ctx.carrier τ_op) :=
        do
          let env₁ ← it_pl env_exec
          match valOf env₁ with
          | some a => pure (env₁, a)
          | none => Aeneas.ITree.ub "missing sym val"
      ihave Hwp_c := callArg_wp_congr_wand (sc := sc) (γt := ci.γt) (t₂ := it_mv) Ψ $$ [] Hwp
      · ipureintro; dsimp only [it_mv]; congr; funext env₁; cases valOf env₁ <;> rfl
      iapply (LArgWP_lupd_r ctx.κ ci.γt ci.γf (threadWP pc.env TermPost) _root_.MiniRust.Iris.NoErrPost ci.tid
        (E := ⊤) (F₁ := ci.entryMask) (F₂ := ci.entryMask) (F₃ := ci.entryMask)
        (Φ := fun mv ty_mr => LUpd1 ctx.κ ci.γt ci.γf ⊤ ci.entryMask (Φ mv ty_mr))) $$ [Hsim Hwp_c Hk]
      · iapply (larg_inPlace_live ctx.κ ci.γt ci.γf (threadWP pc.env TermPost) _root_.MiniRust.Iris.NoErrPost ci.tid
          th₀ mmPl (fun mv ty_mr => LUpd1 ctx.κ ci.γt ci.γf ⊤ ci.entryMask (Φ mv ty_mr))
          iprop(CharonSimInvPending sc ci TermPost extPin fr Ω pending env_exec extHook ∗
            wpWith (sc.MSpecs ci.γt) ⊤ TermPost it_mv Ψ ∗
            (∀ env_out a_out mv ty_mr,
              ⌜SymEnvValsAgreeOn (pushPendingAnons Ω' (pending.map Prod.fst)) env_exec env_out ∧
                (pushPendingAnons Ω' (pending.map Prod.fst ++ [v_op])).freshSym ≤ s₁⌝ -∗
              Ψ (env_out, a_out) -∗
              CharonSimInvPending sc ci TermPost extPin fr Ω' (pending ++ [(v_op, τ_op, mv, ty_mr)]) env_out extHook -∗
              val_valid T pc.env mv ty_mr -∗
              Φ mv ty_mr)))
        · iintro ⟨Hsim0, Hwp0_raw, Hk0⟩
          ihave Hwp0 := wpWith_bind_inv _ _ _ $$ Hwp0_raw
          iapply (LPlaceWP_lupd_r ctx.κ ci.γt ci.γf (threadWP pc.env TermPost) _root_.MiniRust.Iris.NoErrPost ci.tid
            (E := ⊤) (F₁ := ci.entryMask) (F₂ := ci.entryMask) (F₃ := ci.entryMask)
            (Φ := fun p_mr ty_mr => iprop(∃ env₁ wit₁,
              ⌜SymEnvValsAgreeOn (pushPendingAnons Ω_pl (pending.map Prod.fst)) env_exec env₁⌝ ∗
              wpWith (sc.MSpecs ci.γt) ⊤ TermPost
                (match valOf env₁ with
                 | some a => pure (env₁, a)
                 | none => Aeneas.ITree.ub "missing sym val") Ψ ∗
              hwf.placeStepPin wit₁.placeValWit fr (pushPendingAnons Ω_pl (pending.map Prod.fst)) pl sp p_mr ty_mr ∗
              CharonSimInvPendingAt sc ci TermPost extPin fr Ω_pl pending env₁ wit₁ extHook))) $$ [Hsim0 Hwp0] [Hk0]
          · iapply (hwf.placeStep_lockstep_p2 fr Ω Ω_pl pending env_exec pl sp it_pl pPl mmPl false
              _ _ hstab hpl_ast ⟨n, hexpr_at⟩ hfresh_pl hbounds hpl_l hpi_l) $$ Hsim0 Hwp0
            iintro %env₁ %wit₁ %p_mr %ty_mr %hagr₀₁ Hwp₁ #Hpin Hsim₁
            iexists env₁, wit₁
            isplitr; · ipureintro; exact hagr₀₁
            iframe Hwp₁ Hpin Hsim₁
          · iintro %p_mr %ty_mr ⟨%env₁, %wit₁, %hagr₀₁, Hwp₁, #Hpin, Hsim₁⟩
            unfold CharonSimInvPendingAt
            icases Hsim₁ with ⟨%hNoUb, ⟨Hbody₁, Hpend₁⟩, Hpool, Hext⟩
            cases hvo : valOf env₁ with
            | none =>
              dsimp only
              iapply (callArg_lupd_ub_elim (sc := sc) (ci := ci) hNoUb "missing sym val" Ψ); iexact Hwp₁
            | some a_out =>
              dsimp only; rw [wpWith_pure]
              iapply callArg_lupd_elim_fupd $$ Hwp₁
              iintro Hψ
              have hnotInShr' : C.insideLoanShr = false := hnotInShr
              ihave Hmv := hwf.moveHole_repack_p2 (ci := ci) (TermPost := TermPost)
                fr Ω_pl Ω' (pending.map Prod.fst) env₁ (F_upd := ci.entryMask)
                wit₁ extHook pl sp p_mr ty_mr x C v_op τ_op hstab hmatch hbounds hres hbox_p hnotInShr' hread
                hnoLoans hnoBot hnoIgn hty htym hwrite $$ [Hpin Hbody₁]
              · iframe Hpin Hbody₁
              iapply (LUpd_mono ctx.κ ci.γt ci.γf) $$ [Hpend₁ Hpool Hext Hψ Hk0] Hmv
              iintro ⟨%mv, %D, %⟨hwf_ty, _hscal, hDeref⟩, #Hvv, Hpts, HD, Hclose⟩
              have hagr_tot : SymEnvValsAgreeOn (pushPendingAnons Ω' (pending.map Prod.fst)) env_exec env₁ :=
                SymEnvValsAgreeOn_mono_state hagr₀₁ hsub_w.1 hsub_w.2
              iexists mv, D
              isplitr; · ipureintro; exact ⟨hwf_ty, hDeref⟩
              isplitl [Hpts]; · iexact Hpts
              isplitl [HD]; · iexact HD
              iintro ⟨Huninit, #_Hvv2, HD'⟩
              ihave Hcl := Hclose $$ Huninit HD'
              iapply (LUpd_mono ctx.κ ci.γt ci.γf) $$ [Hpend₁ Hpool Hext Hψ Hk0] Hcl
              iintro ⟨%wit₂, %hpres₂, Hbody₂, Hone₂⟩
              ihave Hsim₂ : CharonSimInvPending sc ci TermPost extPin fr Ω'
                  (pending ++ [(v_op, τ_op, mv, ty_mr)]) env₁ extHook $$
                  [Hbody₂ Hone₂ Hpend₁ Hpool Hext]
              · unfold CharonSimInvPending CharonStateInterpPending
                dsimp only
                isplitr; · ipureintro; exact hNoUb
                isplitr [Hpool Hext]
                · rw [show (pending ++ [(v_op, τ_op, mv, ty_mr)]).map Prod.fst =
                      pending.map Prod.fst ++ [v_op] by simp [List.map_append]]
                  iexists wit₂; isplitl [Hbody₂]; · iexact Hbody₂
                  iapply (PendingRuntimeMatch_append_singleton ci TermPost wit₂.L wit₂.Γ wit₂.Γ_symB wit₂.S
                    wit₂.anonTy? wit₂.anonApp? wit₂.F_anon wit₂.llbcAnon Ω' pending v_op τ_op mv ty_mr).2
                  isplitl [Hpend₁]
                  · iapply (PendingRuntimeMatch_mono_wit ci TermPost pending han_w.symm hpres₂); iexact Hpend₁
                  · iexact Hone₂
                · iframe Hpool Hext
              iapply Hk0 $$ %env₁ %a_out %mv %ty_mr [] Hψ Hsim₂ Hvv
              ipureintro; exact ⟨hagr_tot, hs₁⟩
        · isplitl [Hsim]; · iexact Hsim
          isplitl [Hwp_c]; · iexact Hwp_c
          iexact Hk
      · iintro %mv %ty_mr Hupd; iexact Hupd

/-- Unified single call-argument lockstep soundness (`checkCallArgLowers` + `ArgInst` across
    both `.ByValue` and `.InPlace`). -/
theorem evalCallArgRange_pending_sound
    {sc : CharonStateCtx T GF Eff pc krate fd}
    {ctx : AstFunCtx T GF pc SemCtx.empty}
    (hwf : CharonEvalStaticWf sc ctx)
    {ci : AstCallerInfo T ctx} {TermPost : TerminationInfo → IProp GF}
    {extPin : CharonExtPinInv GF} {extHook : CharonExtPinHook T GF sc}
    (hstab : CharonExtPinExprStable sc extHook)
    (pending : List (PendingEntry T))
    (fr : StackFrame (BasicMem T)) (th : Thread (BasicMem T))
    (hth : th = { stack := (ci.callers ++ [ci.caller_fr]) ++ [fr], state := .Enabled, unwind_payloads := ci.up })
    {s₀ s₁ : SymId} {Ω Ω' : SymState} (env_exec : SymExecEnv sc.ctx)
    {op : MiniRust.LLBC.Reg.Operand} {v_op : SymVal} {τ_op : SymTy}
    {it_op : SymExecEnv sc.ctx → _root_.ITree.ITree (termE ⊕ₑ Eff) (SymExecEnv sc.ctx × sc.ctx.carrier τ_op)}
    (hs₀ : (pushPendingAnons Ω (pending.map Prod.fst)).freshSym ≤ s₀)
    (hop_eval : EvalOperandRange krate sc.opaqueAdts sc.ctx sc.sglobSig s₀ s₁ Ω op v_op τ_op Ω' it_op)
    (hpend_box : ∀ w ∈ pending.map Prod.fst, boxDerefPtrPlacesInVal w = [])
    {pArg : PolyArgumentExpr} {mArg : ArgumentExpr}
    (hop_ast : fdOperandAstWf krate fd sc.ctx.aliasFuel op = true)
    (harg_low : checkCallArgLowers ctx.krate ctx.ptrSize pc.bundle op.erase pArg = true)
    (harg_inst : ArgInst T pc.bundle pc.env.prog ctx.tbl ctx.κ.monoEnv pArg mArg)
    (Φ : MrValue → _root_.MiniRust.Ty → IProp GF)
    (Ψ : (SymExecEnv sc.ctx × sc.ctx.carrier τ_op) → IProp GF) :
    CharonSimInvPending sc ci TermPost extPin fr Ω pending env_exec extHook -∗
      wpWith (sc.MSpecs ci.γt) ⊤ TermPost (it_op env_exec) Ψ -∗
      (∀ env_out a_out mv ty_mr,
        ⌜SymEnvValsAgreeOn (pushPendingAnons Ω' (pending.map Prod.fst)) env_exec env_out ∧
          (pushPendingAnons Ω' (pending.map Prod.fst ++ [v_op])).freshSym ≤ s₁⌝ -∗
        Ψ (env_out, a_out) -∗
        CharonSimInvPending sc ci TermPost extPin fr Ω' (pending ++ [(v_op, τ_op, mv, ty_mr)]) env_out extHook -∗
        val_valid T pc.env mv ty_mr -∗
        Φ mv ty_mr) -∗
      LArgWP ctx.κ ci.γt ci.γf (threadWP pc.env TermPost) _root_.MiniRust.Iris.NoErrPost ci.tid
        ⊤ ci.entryMask ci.entryMask th mArg Φ := by
  cases harg_inst with
  | byValue pVal mmOp hvi =>
    have hop_low : OperandLowers ctx.krate ctx.ptrSize pc.bundle op.erase pVal :=
      checkCallArgLowers_byValue_inv harg_low
    iintro Hsim Hwp Hk
    iapply (larg_byValue ctx.κ ci.γt ci.γf (threadWP pc.env TermPost) _root_.MiniRust.Iris.NoErrPost ci.tid th mmOp Φ)
    iapply (evalOperandRange_pending_sound hwf hstab pending fr th hth env_exec hs₀ hop_eval
      hop_ast hop_low hvi Φ Ψ (Or.inl hpend_box)) $$ Hsim Hwp
    iintro %env_out %a_out %mv %ty_mr %⟨hagr, hs₁, _⟩ Hψ Hsim' #Hvv
    iapply Hk $$ %env_out %a_out %mv %ty_mr [] Hψ Hsim' Hvv
    ipureintro; exact ⟨hagr, hs₁⟩
  | inPlace pPl mmPl hpi =>
    obtain ⟨pl_tcb, heq_er, _, _, _, hpl_low⟩ := checkCallArgLowers_inPlace_inv harg_low
    cases op with
    | Copy _ | Const _ => simp [MiniRust.LLBC.Reg.Operand.erase] at heq_er
    | Move pl =>
      simp only [MiniRust.LLBC.Reg.Operand.erase, _root_.MiniRust.LLBC.Operand.Move.injEq] at heq_er
      subst heq_er
      exact evalCallArg_inPlace_move_pending_sound hwf hstab pending fr th hth env_exec hs₀ hop_eval
        hpend_box (by simpa [fdOperandAstWf] using hop_ast) hpl_low hpi Φ Ψ

/-- Left-to-right `EvalOperandsRange` + `CallArgsLowers` + `ListRel ArgInst` lockstep execution
    into `LArgListWPLUpd`, parking all evaluated argument triples in `CharonSimInvPending` and
    exposing `listSep val_valid` + `List.Forall₂ (CallArgOneMrTyCompat sc ctx)`. -/
theorem evalCallArgsRange_pending_sound
    {sc : CharonStateCtx T GF Eff pc krate fd}
    {ctx : AstFunCtx T GF pc SemCtx.empty}
    (hwf : CharonEvalStaticWf sc ctx)
    {ci : AstCallerInfo T ctx} {TermPost : TerminationInfo → IProp GF}
    {extPin : CharonExtPinInv GF} {extHook : CharonExtPinHook T GF sc}
    (hstab : CharonExtPinExprStable sc extHook)
    (fr : StackFrame (BasicMem T)) (th : Thread (BasicMem T))
    (hth : th = { stack := (ci.callers ++ [ci.caller_fr]) ++ [fr], state := .Enabled, unwind_payloads := ci.up }) :
    ∀ {s₀ s₁ : SymId} {Ω Ω' : SymState} (pending : List (PendingEntry T)) (env_exec : SymExecEnv sc.ctx)
      {ops : List MiniRust.LLBC.Reg.Operand} {vs_op : List SymVal} {τs_op : List SymTy}
      {it_ops : SymExecEnv sc.ctx → _root_.ITree.ITree (termE ⊕ₑ Eff)
        (SymExecEnv sc.ctx × rightProdType (τs_op.map sc.ctx.carrier))}
      {pArgs : List PolyArgumentExpr} {mArgs : List ArgumentExpr}
      (_hs₀ : (pushPendingAnons Ω (pending.map Prod.fst)).freshSym ≤ s₀)
      (_hops_eval : EvalOperandsRange krate sc.opaqueAdts sc.ctx sc.sglobSig s₀ s₁ Ω ops vs_op τs_op Ω' it_ops)
      (_hops_ast : ops.all (fdOperandAstWf krate fd sc.ctx.aliasFuel) = true)
      (_hops_low : CallArgsLowers ctx.krate ctx.ptrSize pc.bundle (ops.map MiniRust.LLBC.Reg.Operand.erase) pArgs)
      (_hargs_inst : ListRel (ArgInst T pc.bundle pc.env.prog ctx.tbl ctx.κ.monoEnv) pArgs mArgs)
      (_hpend_box : ∀ w ∈ pending.map Prod.fst, boxDerefPtrPlacesInVal w = [])
      (Φ : SpecList (MrValue × _root_.MiniRust.Ty) → IProp GF)
      (Ψ : (SymExecEnv sc.ctx × rightProdType (τs_op.map sc.ctx.carrier)) → IProp GF),
      CharonSimInvPending sc ci TermPost extPin fr Ω pending env_exec extHook -∗
        wpWith (sc.MSpecs ci.γt) ⊤ TermPost (it_ops env_exec) Ψ -∗
        (∀ env_out tup_out (triples : List (PendingEntry T)),
          ⌜triples.map Prod.fst = vs_op ∧
            triples.map (fun e => e.2.1) = τs_op ∧
            triples.length = ops.length ∧
            SymEnvValsAgreeOn (pushPendingAnons Ω' (pending.map Prod.fst)) env_exec env_out ∧
            (pushPendingAnons Ω' (pending.map Prod.fst ++ vs_op)).freshSym ≤ s₁ ∧
            List.Forall₂ (CallArgOneMrTyCompat sc ctx) τs_op (triples.map (fun e => e.2.2.2))⌝ -∗
          Ψ (env_out, tup_out) -∗
          CharonSimInvPending sc ci TermPost extPin fr Ω' (pending ++ triples) env_out extHook -∗
          listSep (fun (v, ty) => val_valid T pc.env v ty) (triples.map (fun e => (e.2.2.1, e.2.2.2))) -∗
          Φ (triples.map (fun e => (e.2.2.1, e.2.2.2)))) -∗
        LArgListWPLUpd ctx.κ ci.γt ci.γf (threadWP pc.env TermPost) ci.tid ci.entryMask th mArgs Φ := by
  intro s₀ s₁ Ω Ω' pending env_exec ops vs_op τs_op it_ops pArgs mArgs hs₀ hops_eval hops_ast hops_low hargs_inst hpend_box Φ Ψ
  induction hops_eval generalizing pending env_exec pArgs mArgs Φ with
  | nil hle _ =>
    cases pArgs with
    | cons _ _ => simp [CallArgsLowers, checkCallArgsLowers] at hops_low
    | nil =>
      cases hargs_inst with
      | nil =>
        iintro Hsim Hwp Hk
        rw [wpWith_pure]
        iapply (LArgListWPLUpd_fupd_l ctx.κ ci.γt ci.γf (threadWP pc.env TermPost) ci.tid)
        imod Hwp with Hψ
        imodintro
        ihave Hnil := LArgListWPLUpd_nil ctx.κ ci.γt ci.γf (threadWP pc.env TermPost) ci.tid (F := ci.entryMask) th $$ []
        · itrivial
        iapply (LArgListWPLUpd_wand ctx.κ ci.γt ci.γf (threadWP pc.env TermPost) ci.tid)
          $$ [Hsim Hψ Hk] Hnil
        iintro %evalArgs %heq
        subst heq
        ihave Hsim' : CharonSimInvPending sc ci TermPost extPin fr _ (pending ++ []) env_exec extHook $$ [Hsim]
        · rw [List.append_nil]; iexact Hsim
        iapply (show Φ (([] : List (PendingEntry T)).map (fun e => (e.2.2.1, e.2.2.2))) ⊢@{IProp GF} Φ [] from .rfl)
        iapply Hk $$ %env_exec %() %([]) [] Hψ Hsim' []
        · ipureintro
          exact ⟨rfl, rfl, rfl, SymEnvValsAgreeOn_refl _ _, by simpa using Nat.le_trans hs₀ hle, List.Forall₂.nil⟩
        · simp only [List.map_nil, listSep]; itrivial
  | single hop_eval heqR heq =>
    rename_i s₀ s₁ Ω Ω₁ op v τ' τ it
    cases pArgs with
    | nil => simp [CallArgsLowers, checkCallArgsLowers] at hops_low
    | cons pArg pRest =>
      cases pRest with
      | cons _ _ => simp [CallArgsLowers, checkCallArgsLowers] at hops_low
      | nil =>
        simp only [List.map_cons, List.map_nil, CallArgsLowers, checkCallArgsLowers, Bool.and_true] at hops_low
        cases hargs_inst with
        | cons hinst1 hnil =>
          cases hnil
          rename_i mArg
          iintro Hsim Hwp Hk
          ihave Hwp_c := callArg_wpWith_cast_ty heq it env_exec Ψ $$ Hwp
          iapply (LArgListWPLUpd_cons_wand ctx.κ ci.γt ci.γf (threadWP pc.env TermPost) ci.tid ci.entryMask th mArg [] Φ)
          simp only [List.all_cons, List.all_nil, Bool.and_true] at hops_ast
          iapply (evalCallArgRange_pending_sound hwf hstab pending fr th hth env_exec hs₀ hop_eval
            hpend_box hops_ast hops_low hinst1 _ _) $$ Hsim Hwp_c
          iintro %env_out %a_out %mv %ty_mr %⟨hagr, hs₁⟩ Hψ_upd Hsim_out' #Hvv
          iapply (LArgListWPLUpd_fupd_l ctx.κ ci.γt ci.γf (threadWP pc.env TermPost) ci.tid)
          imod Hψ_upd with Hψ
          imodintro
          ihave Hsim_out := CharonSimInvPending_transport_last_ty heqR $$ Hsim_out'
          icases CharonSimInvPending_mrTyCompat_suffix pending [(v, τ, mv, ty_mr)] $$ Hsim_out with ⟨Hsim_out, %hcompat⟩
          simp only [List.map_cons, List.map_nil] at hcompat
          ihave Hnil := LArgListWPLUpd_nil ctx.κ ci.γt ci.γf (threadWP pc.env TermPost) ci.tid (F := ci.entryMask) th $$ []
          · itrivial
          iapply (LArgListWPLUpd_wand ctx.κ ci.γt ci.γf (threadWP pc.env TermPost) ci.tid)
            $$ [Hψ Hsim_out Hk] Hnil
          iintro %evalArgs %heq_e
          subst heq_e
          iapply (show Φ (([(v, τ, mv, ty_mr)] : List (PendingEntry T)).map (fun e => (e.2.2.1, e.2.2.2))) ⊢@{IProp GF}
            Φ [(mv, ty_mr)] from .rfl)
          iapply Hk $$ %env_out %(cast heq a_out) %([(v, τ, mv, ty_mr)]) [] Hψ Hsim_out []
          · ipureintro; exact ⟨rfl, rfl, rfl, hagr, hs₁, hcompat⟩
          · simp only [List.map_cons, List.map_nil, listSep]
            isplitr; · iexact Hvv
            itrivial
  | cons hop₁ hrest heqR heq ih =>
    rename_i s₀ s₁ s₂ Ω Ω₁ Ω₂ op₁ op₂ ops v₁ v₂ vs τ₁' τ₁ τ₂ τs it₁ it₂
    cases pArgs with
    | nil => simp [CallArgsLowers, checkCallArgsLowers] at hops_low
    | cons pArg₁ pRest =>
      simp only [List.map_cons, CallArgsLowers, checkCallArgsLowers, Bool.and_eq_true] at hops_low
      rcases hops_low with ⟨hm1, hmRest⟩
      cases hargs_inst with
      | cons hinst₁ hinstRest =>
        rename_i mArg₁ mRest
        iintro Hsim Hwp Hk
        ihave Hwp := wpWith_bind_inv _ _ _ $$ Hwp
        ihave Hwp_c := callArg_wpWith_cast_ty heq it₁ env_exec
          (fun p => wpWith (sc.MSpecs ci.γt) ⊤ TermPost (do let (env₂, tl) ← it₂ p.1; pure (env₂, (p.2, tl))) Ψ) $$ Hwp
        iapply (LArgListWPLUpd_cons_wand ctx.κ ci.γt ci.γf (threadWP pc.env TermPost) ci.tid ci.entryMask th mArg₁ mRest Φ)
        simp only [List.all_cons, Bool.and_eq_true] at hops_ast
        rcases hops_ast with ⟨ha1, haRest⟩
        iapply (evalCallArgRange_pending_sound hwf hstab pending fr th hth env_exec hs₀ hop₁
          hpend_box ha1 hm1 hinst₁ _ _) $$ Hsim Hwp_c
        iintro %env₁ %a₁' %mv₁ %ty₁ %⟨hagr₀₁, hs₁_mid⟩ Hwp₂_upd Hsim₁' #Hvv₁
        iapply (LArgListWPLUpd_fupd_l ctx.κ ci.γt ci.γf (threadWP pc.env TermPost) ci.tid)
        imod Hwp₂_upd with Hwp₂
        imodintro
        ihave Hsim₁ := CharonSimInvPending_transport_last_ty heqR $$ Hsim₁'
        let a₁ : sc.ctx.carrier τ₁ := cast heq a₁'
        ihave Hwp₂ := wpWith_bind_inv _ _ _ $$ Hwp₂
        have hs₁_next : (pushPendingAnons Ω₁ ((pending ++ [(v₁, τ₁, mv₁, ty₁)]).map Prod.fst)).freshSym ≤ s₁ := by
          simpa [List.map_append] using hs₁_mid
        have hpend_box_next : ∀ w ∈ (pending ++ [(v₁, τ₁, mv₁, ty₁)]).map Prod.fst,
            boxDerefPtrPlacesInVal w = [] := by
          intro w hw
          rw [List.map_append] at hw
          rcases List.mem_append.mp hw with h1 | h2
          · exact hpend_box w h1
          · simp only [List.map_cons, List.map_nil, List.mem_singleton] at h2
            subst h2
            exact epo_evalOperandRange_noBoxDerefPtr hop₁
        have hmRest' : CallArgsLowers ctx.krate ctx.ptrSize pc.bundle ((op₂ :: ops).map MiniRust.LLBC.Reg.Operand.erase) pRest := hmRest
        iapply (LArgListWPLUpd_fupd_r ctx.κ ci.γt ci.γf (threadWP pc.env TermPost) ci.tid)
        iapply (ih (pending ++ [(v₁, τ₁, mv₁, ty₁)]) env₁
          hs₁_next haRest hmRest' hinstRest hpend_box_next
          (fun tl => iprop(|={⊤}=> Φ ((mv₁, ty₁) :: tl)))
          (fun (env₂, tl) => wpWith (sc.MSpecs ci.γt) ⊤ TermPost (pure (env₂, (a₁, tl))) Ψ)) $$ Hsim₁ Hwp₂
        iintro %env_out %tl_out %triples %⟨hmap_v, hmap_τ, hlen_t, hagr₁₂, hs₂_out, _hcompat_tl⟩ Hwp_pure Hsim_out Hvv_tl
        dsimp only; rw [wpWith_pure]
        imod Hwp_pure with Hψ
        imodintro
        ihave Hsim_fin : CharonSimInvPending sc ci TermPost extPin fr Ω₂
            (pending ++ ((v₁, τ₁, mv₁, ty₁) :: triples)) env_out extHook $$ [Hsim_out]
        · simp only [List.append_assoc, List.singleton_append]
          iexact Hsim_out
        icases CharonSimInvPending_mrTyCompat_suffix pending ((v₁, τ₁, mv₁, ty₁) :: triples) $$ Hsim_fin with
          ⟨Hsim_fin, %hcompat_all⟩
        have hcompat_tot : List.Forall₂ (CallArgOneMrTyCompat sc ctx)
            (τ₁ :: τ₂ :: τs) (((v₁, τ₁, mv₁, ty₁) :: triples).map (fun e => e.2.2.2)) := by
          simpa [List.map_cons, hmap_τ] using hcompat_all
        have hagr_tot : SymEnvValsAgreeOn (pushPendingAnons Ω₂ (pending.map Prod.fst)) env_exec env_out := by
          have hsub_pfx := pushPendingAnons_allSyms_allLoans_mono_prefix Ω₂ (pending.map Prod.fst) [v₁]
          have hagr₁₂' : SymEnvValsAgreeOn (pushPendingAnons Ω₂ (pending.map Prod.fst)) env₁ env_out :=
            SymEnvValsAgreeOn_mono_state (by simpa [List.map_append] using hagr₁₂) hsub_pfx.1 hsub_pfx.2
          have hsub₁₂ : (∀ σ ∈ (pushPendingAnons Ω₂ (pending.map Prod.fst)).allSyms,
                σ ∈ (pushPendingAnons Ω₁ (pending.map Prod.fst)).allSyms) ∧
              (∀ ℓ ∈ (pushPendingAnons Ω₂ (pending.map Prod.fst)).allLoans,
                ℓ ∈ (pushPendingAnons Ω₁ (pending.map Prod.fst)).allLoans) := by
            suffices ∀ {s_a s_b Ω_a Ω_b ops_r vs_r τs_r it_r},
                EvalOperandsRange krate sc.opaqueAdts sc.ctx sc.sglobSig s_a s_b Ω_a ops_r vs_r τs_r Ω_b it_r →
                (∀ σ ∈ (pushPendingAnons Ω_b (pending.map Prod.fst)).allSyms,
                  σ ∈ (pushPendingAnons Ω_a (pending.map Prod.fst)).allSyms) ∧
                (∀ ℓ ∈ (pushPendingAnons Ω_b (pending.map Prod.fst)).allLoans,
                  ℓ ∈ (pushPendingAnons Ω_a (pending.map Prod.fst)).allLoans) from this hrest
            intro s_a s_b Ω_a Ω_b ops_r vs_r τs_r it_r hr
            induction hr with
            | nil => exact ⟨fun _ h => h, fun _ h => h⟩
            | single ho _ _ => exact evalOperandRange_allSyms_allLoans_sub_pushed ho _
            | cons ho _ _ _ ihr =>
              have hs := evalOperandRange_allSyms_allLoans_sub_pushed ho (pending.map Prod.fst)
              exact ⟨fun σ hσ => hs.1 σ (ihr.1 σ hσ), fun ℓ hℓ => hs.2 ℓ (ihr.2 ℓ hℓ)⟩
          exact SymEnvValsAgreeOn_trans_sub hagr₀₁ hagr₁₂' hsub₁₂.1 hsub₁₂.2
        have hs₂_fin : (pushPendingAnons Ω₂ (pending.map Prod.fst ++ (v₁ :: v₂ :: vs))).freshSym ≤ s₂ := by
          simpa [List.map_append, List.append_assoc] using hs₂_out
        iapply (show Φ (((v₁, τ₁, mv₁, ty₁) :: triples).map (fun e => (e.2.2.1, e.2.2.2))) ⊢@{IProp GF}
            Φ ((mv₁, ty₁) :: triples.map (fun e => (e.2.2.1, e.2.2.2))) from .rfl)
        iapply Hk $$ %env_out %(a₁, tl_out) %((v₁, τ₁, mv₁, ty₁) :: triples) [] Hψ Hsim_fin [Hvv_tl]
        · ipureintro
          exact ⟨by simp [hmap_v], by simp [hmap_τ], by simp [hlen_t], hagr_tot, hs₂_fin, hcompat_tot⟩
        · simp only [List.map_cons, listSep]
          isplitr [Hvv_tl]; · iexact Hvv₁
          iexact Hvv_tl

/-- Top-level `pending = []` `EvalOperands` ↔ `LArgListWPLUpd` lockstep execution theorem
    for function-call arguments `c.args`. -/
theorem evalCallArgs_sound
    {sc : CharonStateCtx T GF Eff pc krate fd}
    {ctx : AstFunCtx T GF pc SemCtx.empty}
    (hwf : CharonEvalStaticWf sc ctx)
    {ci : AstCallerInfo T ctx} {TermPost : TerminationInfo → IProp GF}
    {extPin : CharonExtPinInv GF} {extHook : CharonExtPinHook T GF sc}
    (hstab : CharonExtPinExprStable sc extHook)
    (fr : StackFrame (BasicMem T)) (th : Thread (BasicMem T))
    (hth : th = { stack := (ci.callers ++ [ci.caller_fr]) ++ [fr], state := .Enabled, unwind_payloads := ci.up })
    {Ω Ω_args : SymState} (env_exec : SymExecEnv sc.ctx)
    {ops : List MiniRust.LLBC.Reg.Operand} {vs_op : List SymVal} {τs_op : List SymTy}
    {it_ops : SymExecEnv sc.ctx → _root_.ITree.ITree (termE ⊕ₑ Eff)
      (SymExecEnv sc.ctx × rightProdType (τs_op.map sc.ctx.carrier))}
    (hops_eval : EvalOperands krate sc.opaqueAdts sc.ctx sc.sglobSig Ω ops vs_op τs_op Ω_args it_ops)
    {pArgs : List PolyArgumentExpr} {mArgs : List ArgumentExpr}
    (hops_ast : ops.all (fdOperandAstWf krate fd sc.ctx.aliasFuel) = true)
    (hops_low : CallArgsLowers ctx.krate ctx.ptrSize pc.bundle (ops.map MiniRust.LLBC.Reg.Operand.erase) pArgs)
    (hargs_inst : ListRel (ArgInst T pc.bundle pc.env.prog ctx.tbl ctx.κ.monoEnv) pArgs mArgs)
    (Φ : SpecList (MrValue × _root_.MiniRust.Ty) → IProp GF)
    (Ψ : (SymExecEnv sc.ctx × rightProdType (τs_op.map sc.ctx.carrier)) → IProp GF) :
    CharonSimInv sc ci TermPost extPin fr Ω env_exec extHook -∗
      wpWith (sc.MSpecs ci.γt) ⊤ TermPost (it_ops env_exec) Ψ -∗
      (∀ env_out tup_out (triples : List (PendingEntry T)),
        ⌜triples.map Prod.fst = vs_op ∧
          triples.map (fun e => e.2.1) = τs_op ∧
          triples.length = ops.length ∧
          SymEnvValsAgreeOn Ω_args env_exec env_out ∧
          List.Forall₂ (CallArgOneMrTyCompat sc ctx) τs_op (triples.map (fun e => e.2.2.2))⌝ -∗
        Ψ (env_out, tup_out) -∗
        CharonSimInvPending sc ci TermPost extPin fr Ω_args triples env_out extHook -∗
        listSep (fun (v, ty) => val_valid T pc.env v ty) (triples.map (fun e => (e.2.2.1, e.2.2.2))) -∗
        Φ (triples.map (fun e => (e.2.2.1, e.2.2.2)))) -∗
      LArgListWPLUpd ctx.κ ci.γt ci.γf (threadWP pc.env TermPost) ci.tid ci.entryMask th mArgs Φ := by
  obtain ⟨s₀, s₁, hs₀, hrange⟩ := hops_eval
  iintro Hsim Hwp Hk
  ihave HsimP := (CharonSimInvPending_nil_iff sc ci TermPost extPin fr Ω env_exec extHook).2 $$ Hsim
  iapply (evalCallArgsRange_pending_sound hwf hstab fr th hth [] env_exec
    (by simpa [pushPendingAnons] using hs₀) hrange hops_ast hops_low hargs_inst (fun _ h => by cases h) Φ Ψ) $$ HsimP Hwp
  iintro %env_out %tup_out %triples %⟨hv, hτ, hlen, hagr, _, hcompat⟩ Hψ Hsim_out Hvals
  have hagr' : SymEnvValsAgreeOn Ω_args env_exec env_out := by
    simpa [pushPendingAnons] using hagr
  ihave Hsim_out' : CharonSimInvPending sc ci TermPost extPin fr Ω_args triples env_out extHook $$ [Hsim_out]
  · simp only [List.nil_append]; iexact Hsim_out
  iapply Hk $$ %env_out %tup_out %triples [] Hψ Hsim_out' Hvals
  ipureintro; exact ⟨hv, hτ, hlen, hagr', hcompat⟩

/-! ### 2.3 Polymorphic 4-Cell `LArgListWPLUpd` → `LArgListWP` Bridges -/

/-- Cell 1 (`Regular` × `Unpacked`) bridge: lowers `LArgListWPLUpd` (including `mArgs = []`)
    into `LArgListWP` inside `mkExecCallCore_regular_unpacked_reborrow`'s `LPlaceWP` goal. -/
theorem LPlaceWP_reborrow_unpacked_of_LArgListWPLUpd {sem : SemCtx T GF pc}
    (κ : InstCtx T GF pc sem) (γt : LLBCThreadId) (γf : GName)
    (SpawnOblig : ThreadId → Thread (BasicMem T) → IProp GF)
    (tid : ThreadId) (F : CoPset) (self : Thread (BasicMem T))
    (mmDest : PlaceExpr) (mArgs : List ArgumentExpr)
    (Q R : MrPlace → _root_.MiniRust.Ty → SpecList (MrValue × _root_.MiniRust.Ty) → IProp GF)
    (hQR : ∀ rp rt ea, Q rp rt ea ⊢@{IProp GF}
      live_place_pts_uninit T pc.env rp (.own 1) rt ∗ R rp rt ea) :
    LPlaceWP κ γt γf SpawnOblig _root_.MiniRust.Iris.NoErrPost tid ⊤ F F self mmDest
      (fun rp rt => iprop(
        ⌜rp.aligned = true ∧ rp.ptr.metadata = none⌝ ∗
        live_place_pts_uninit T pc.env rp (.own 1) rt ∗
        (live_place_pts_uninit T pc.env rp (.own 1) rt -∗
          LArgListWPLUpd κ γt γf SpawnOblig tid F self mArgs (Q rp rt)))) ⊢@{IProp GF}
    LPlaceWP κ γt γf SpawnOblig _root_.MiniRust.Iris.NoErrPost tid ⊤ F F self mmDest
      (fun rp rt => iprop(
        ⌜rp.aligned = true ∧ rp.ptr.metadata = none⌝ ∗
        live_place_pts_uninit T pc.env rp (.own 1) rt ∗
        (live_place_pts_uninit T pc.env rp (.own 1) rt -∗
          LArgListWP κ γt γf SpawnOblig tid F F self mArgs
            (fun ea => iprop(live_place_pts_uninit T pc.env rp (.own 1) rt ∗ R rp rt ea))))) := by
  cases mArgs with
  | nil =>
    iintro Hpl
    iapply (LPlaceWP_lupd_r κ γt γf SpawnOblig _root_.MiniRust.Iris.NoErrPost tid
      (E := ⊤) (F₁ := F) (F₂ := F) (F₃ := F)) $$ Hpl
    iintro %rp %rt ⟨%hal, Hpts_u, Harg_w⟩
    ihave H0 := Harg_w $$ Hpts_u
    ihave Hupd := LArgListWPLUpd_nil_elim κ γt γf SpawnOblig tid $$ H0
    iapply (LUpd_mono κ γt γf) $$ [] Hupd
    iintro HQ
    icases hQR rp rt [] $$ HQ with ⟨Hpts_post, HR⟩
    isplitr; · ipureintro; exact hal
    isplitl [Hpts_post]; · iexact Hpts_post
    iintro Hpts_u'
    ihave Hnil := LArgListWP_nil κ γt γf SpawnOblig tid (F := F) self $$ []
    · itrivial
    iapply (LArgListWP_wand κ γt γf SpawnOblig tid) $$ [Hpts_u' HR] Hnil
    iintro %ea %heq
    subst heq
    iframe Hpts_u' HR
  | cons mArg mRest =>
    iintro Hpl
    iapply (LPlaceWP_wand κ γt γf SpawnOblig _root_.MiniRust.Iris.NoErrPost tid) $$ [] Hpl
    iintro %rp %rt ⟨%hal, Hpts_u, Harg_w⟩
    isplitr; · ipureintro; exact hal
    isplitl [Hpts_u]; · iexact Hpts_u
    iintro Hpts_u'
    ihave H0 := Harg_w $$ Hpts_u'
    ihave H1 := LArgListWPLUpd_to_LArgListWP_cons κ γt γf SpawnOblig tid $$ H0
    iapply (LArgListWP_wand κ γt γf SpawnOblig tid) $$ [] H1
    iintro %ea HQ
    iapply (hQR rp rt ea) $$ HQ

/-- Cells 3 & 4 (`Indirect` × `Unpacked`/`Packed`) bridge: lowers `LArgListWPLUpd` (including
    `mArgs = []`) into `LArgListWP` inside `LValWP ... mFn`. -/
theorem LValWP_indirect_of_LArgListWPLUpd {sem : SemCtx T GF pc}
    (κ : InstCtx T GF pc sem) (γt : LLBCThreadId) (γf : GName)
    (SpawnOblig : ThreadId → Thread (BasicMem T) → IProp GF)
    (tid : ThreadId) (F : CoPset) (self : Thread (BasicMem T))
    (mFn : ValueExpr) (mArgs : List ArgumentExpr)
    (P_fn : MrValue → Prop)
    (Q : SpecList (MrValue × _root_.MiniRust.Ty) → IProp GF) :
    LValWP κ γt γf SpawnOblig _root_.MiniRust.Iris.NoErrPost tid ⊤ F F self mFn
      (fun cv _ => iprop(⌜P_fn cv⌝ ∗ LArgListWPLUpd κ γt γf SpawnOblig tid F self mArgs Q)) ⊢@{IProp GF}
    LValWP κ γt γf SpawnOblig _root_.MiniRust.Iris.NoErrPost tid ⊤ F F self mFn
      (fun cv _ => iprop(⌜P_fn cv⌝ ∗ LArgListWP κ γt γf SpawnOblig tid F F self mArgs Q)) := by
  cases mArgs with
  | nil =>
    iintro Hvl
    iapply (LValWP_lupd_r κ γt γf SpawnOblig _root_.MiniRust.Iris.NoErrPost tid
      (E := ⊤) (F₁ := F) (F₂ := F) (F₃ := F)) $$ Hvl
    iintro %cv %_ ⟨%hp, H0⟩
    ihave Hupd := LArgListWPLUpd_nil_elim κ γt γf SpawnOblig tid $$ H0
    iapply (LUpd_mono κ γt γf) $$ [] Hupd
    iintro HQ
    isplitr; · ipureintro; exact hp
    ihave Hnil := LArgListWP_nil κ γt γf SpawnOblig tid (F := F) self $$ []
    · itrivial
    iapply (LArgListWP_wand κ γt γf SpawnOblig tid) $$ [HQ] Hnil
    iintro %ea %heq
    subst heq
    iexact HQ
  | cons mArg mRest =>
    iintro Hvl
    iapply (LValWP_wand κ γt γf SpawnOblig _root_.MiniRust.Iris.NoErrPost tid) $$ [] Hvl
    iintro %cv %_ ⟨%hp, H0⟩
    isplitr; · ipureintro; exact hp
    iapply (LArgListWPLUpd_to_LArgListWP_cons κ γt γf SpawnOblig tid) $$ H0

/-- Cell 2 (`Regular` × `Packed`) bridge: lowers `LArgListWPLUpd` (including `mArgs = []`)
    into `LArgListWP` inside `mkExecCallCore_regular_packed`'s outer `LUpd1`. -/
theorem LUpd1_packed_regular_of_LArgListWPLUpd {sem : SemCtx T GF pc}
    {ctx : AstFunCtx T GF pc sem} {ci : AstCallerInfo T ctx}
    {stmts : List _root_.MiniRust.LLBC.Statement} (st : AstState T ctx ci stmts)
    (SpawnOblig : ThreadId → Thread (BasicMem T) → IProp GF)
    (mArgs : List ArgumentExpr)
    (P_sl : IProp GF)
    (Q : SpecList (MrValue × _root_.MiniRust.Ty) → IProp GF) :
    LUpd1 ctx.κ ci.γt ci.γf ⊤ ci.entryMask
      iprop(P_sl ∗
        (∀ th1 : Thread (BasicMem T),
          ⌜Thread.ExtendsLocals st.th th1⌝ -∗
          LArgListWPLUpd ctx.κ ci.γt ci.γf SpawnOblig ci.tid ci.entryMask th1 mArgs Q)) ⊢@{IProp GF}
    LUpd1 ctx.κ ci.γt ci.γf ⊤ ci.entryMask
      iprop(P_sl ∗
        (∀ th1 : Thread (BasicMem T),
          ⌜Thread.ExtendsLocals st.th th1⌝ -∗
          LArgListWP ctx.κ ci.γt ci.γf SpawnOblig ci.tid ci.entryMask ci.entryMask th1 mArgs Q)) := by
  cases mArgs with
  | nil =>
    have hext_refl : Thread.ExtendsLocals st.th st.th := by
      rcases st.pos with ⟨_, ⟨pos⟩⟩
      exact ⟨ci.callers ++ [ci.caller_fr], pos.fr, pos.fr,
        congrArg Thread.stack pos.hth_eq, congrArg Thread.stack pos.hth_eq, rfl, fun _ _ h => h⟩
    unfold LUpd1 LUpd
    iintro H0 Hf Hp
    ihave H0' := H0 $$ Hf Hp
    imod H0' with ⟨Hf1, Hp1, HP, Hfn⟩
    ihave Hnil_u := Hfn $$ %st.th []
    · ipureintro; exact hext_refl
    have h_elim := LArgListWPLUpd_nil_elim ctx.κ ci.γt ci.γf SpawnOblig ci.tid (F := ci.entryMask) (self := st.th) (Φ := Q)
    unfold LUpd1 LUpd at h_elim
    ihave H2 := h_elim $$ Hnil_u Hf1 Hp1
    imod H2 with ⟨Hf2, Hp2, HQ⟩
    imodintro
    iframe Hf2 Hp2 HP
    iintro %th1 %_
    ihave Hnil := LArgListWP_nil ctx.κ ci.γt ci.γf SpawnOblig ci.tid (F := ci.entryMask) th1 $$ []
    · itrivial
    iapply (LArgListWP_wand ctx.κ ci.γt ci.γf SpawnOblig ci.tid) $$ [HQ] Hnil
    iintro %ea %heq
    subst heq
    iexact HQ
  | cons mArg mRest =>
    iintro H0
    iapply (LUpd_mono ctx.κ ci.γt ci.γf) $$ [] H0
    iintro ⟨HP, Hfn⟩
    iframe HP
    iintro %th1 %hext
    ihave H1 := Hfn $$ %th1 []
    · ipureintro; exact hext
    iapply (LArgListWPLUpd_to_LArgListWP_cons ctx.κ ci.γt ci.γf SpawnOblig ci.tid) $$ H1

end CallArgListLockstep

end Aeneas.IrisWP
