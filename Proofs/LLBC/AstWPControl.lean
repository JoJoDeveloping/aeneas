/-
  Structured LLBC AST Program Logic — Control Flow & Terminators (`LLBC/AstWPControl.lean`).

  Section 3 of `AstWP`: builds on `AstWPCore` and `AstWPBasic` to provide zero-CFG-ID
  `LAstWP` rules for:
  - Section 3.0: Thread entry invariants (`AstThreadAtEntry`), normal-exit stepping
      (`astPos_step_normal_exit`), `SpecMap` / `AstExitsMatch` helpers, and local slot helpers.
  - Section 3.1: Terminators (`last_return_general`, `last_return`, `last_return_entry`,
      `last_return_unit`, `last_break`, `last_continue`, `last_continue_later`,
      `last_unreachable`, `last_panic`, `last_unwindResume`, `last_unwindTerminate`).
  - Section 3.2: Assertions (`last_assert`, `last_assert_may_abort`).
  - Section 3.3: Switches (`last_switch`, `last_switch_bool`, `last_switch_bool_const`,
      `last_switch_int`, `last_switch_enum`, `last_switch_enum_val`).
  - Section 3.4: Loops (`last_loop_loeb`, `last_loop`, `last_loop_div_loeb`,
      `last_loop_div`, `last_loop_empty_div`).
-/
import Proofs.LLBC.AstWPBasic

set_option autoImplicit false
set_option relaxedAutoImplicit false

local stepindex Nat

namespace LLBC

open _root_.Iris _root_.Iris.Std _root_.Iris.Algebra _root_.Iris.BI _root_.Iris.COFE _root_.Iris.ORA
open _root_.Iris.ProofMode
open _root_.IrisITree
open _root_.Specr _root_.MiniRust _root_.MiniRust.Iris _root_.LLBC.Poly
open _root_.MiniRust.Poly hiding CalleeInst ConstInst PlaceInstCore ValueListInst ValueInst PlaceInst ArgInst StmtInst StmtListInst TermInst BlockInst StandardFunInst FunInst GlobalInst
open LLBC.IrisExt

section AstControlWP

variable {T : Type} [Target T]
variable {hlc : HasLC} {GF : BundledGFunctors} [InvGS_gen hlc GF]
variable [BasicMemGS T GF] [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF] [LLBCBaseGS GF]
variable {pc : ProgCtx T} {sem : SemCtx T GF pc}

/-! ## Section 3.0: Thread Entry Invariants, Normal Exits, & `SpecMap` Helpers -/

/-- A thread state at block entry (`next_stmt = 0`) whose stack frame invariants match
    `(ctx, ci)`. Used internally so loop/switch/break continuations can construct `AstPos`
    at target blocks cleanly. -/
def AstThreadAtEntry (ctx : AstFunCtx T GF pc sem) (ci : AstCallerInfo T ctx)
    (th : Thread (BasicMem T)) : Prop :=
  ∃ fr : StackFrame (BasicMem T),
    th = { stack := ci.callers ++ [ci.caller_fr] ++ [fr], state := .Enabled, unwind_payloads := ci.up } ∧
    fr.func = ctx.mfn ∧
    fr.stack_pop_action = .BackToCaller (some ci.nb) ci.ub ci.caller_ret_ptr ∧
    fr.next_stmt = 0 ∧
    fr.extra = () ∧
    LLBC.IrisExt.specMapSorted fr.locals ∧
    (∀ l p, fr.locals.get l = some p →
      ∃ lid pty, (lid, pty) ∈ ctx.pf.locals ∧ l = { raw := mkName lid })

theorem AstThreadAtEntry.of_pos_zero {ctx : AstFunCtx T GF pc sem} {ci : AstCallerInfo T ctx}
    {th : Thread (BasicMem T)} {stmts : List MiniRust.LLBC.Statement}
    (pos : AstPos T ctx ci th stmts) (hstmt0 : pos.fr.next_stmt = 0) :
    AstThreadAtEntry ctx ci th :=
  ⟨pos.fr, pos.hth_eq, pos.hfr_func, pos.hfr_pop, hstmt0, pos.hfr_extra, pos.hfr_sorted,
    pos.hlocals_pf⟩

theorem AstThreadAtEntry.of_jumpToBlock {ctx : AstFunCtx T GF pc sem} {ci : AstCallerInfo T ctx}
    {th th' : Thread (BasicMem T)} (hEntry : AstThreadAtEntry ctx ci th)
    (target : BbName) (hjmp : th.jumpToBlock target = .ret th') :
    AstThreadAtEntry ctx ci th' := by
  rcases hEntry with ⟨fr, hth, hfunc, hpop, _, hextra, hsort, hpf⟩
  rw [hth] at hjmp
  have h1 := Thread.jumpToBlock_append_singleton (ci.callers ++ [ci.caller_fr]) fr .Enabled ci.up target
  rw [h1] at hjmp
  injection hjmp with hth'
  exact ⟨fr.jumpToBlock target, hth'.symm, hfunc, hpop, rfl, hextra, hsort, hpf⟩

theorem AstThreadAtEntry.of_pos_jumpToBlock {ctx : AstFunCtx T GF pc sem} {ci : AstCallerInfo T ctx}
    {th th' : Thread (BasicMem T)} {stmts : List MiniRust.LLBC.Statement}
    (pos : AstPos T ctx ci th stmts) (target : BbName)
    (hjmp : th.jumpToBlock target = .ret th') :
    AstThreadAtEntry ctx ci th' := by
  have hth := pos.hth_eq
  rw [hth] at hjmp
  have h1 := Thread.jumpToBlock_append_singleton (ci.callers ++ [ci.caller_fr]) pos.fr .Enabled ci.up target
  rw [h1] at hjmp
  injection hjmp with hth'
  exact ⟨pos.fr.jumpToBlock target, hth'.symm, pos.hfr_func, pos.hfr_pop, rfl, pos.hfr_extra,
    pos.hfr_sorted, pos.hlocals_pf⟩

theorem AstThreadAtEntry.toSameRuntime {ctx : AstFunCtx T GF pc sem} {ci : AstCallerInfo T ctx}
    {th th' : Thread (BasicMem T)} {stmts : List MiniRust.LLBC.Statement}
    (pos : AstPos T ctx ci th stmts) (target : BbName)
    (hjmp : th.jumpToBlock target = .ret th') :
    Thread.SameRuntime th th' := by
  have hth := pos.hth_eq
  rw [hth] at hjmp ⊢
  exact Thread.SameRuntime_of_jumpToBlock (bb := target) hjmp

theorem AstThreadAtEntry.sameRuntime_refl {ctx : AstFunCtx T GF pc sem} {ci : AstCallerInfo T ctx}
    {th : Thread (BasicMem T)} (hat : AstThreadAtEntry ctx ci th) :
    Thread.SameRuntime th th := by
  rcases hat with ⟨fr, rfl, _⟩; exact Thread.SameRuntime_refl

/-- Construct an `AstPos` at `(targetBb, 0)` directly from `AstThreadAtEntry` and
    `th.curBlock? = some ⟨mkName targetBb⟩`. -/
noncomputable def astPos_of_entry {ctx : AstFunCtx T GF pc sem} {ci : AstCallerInfo T ctx}
    {th : Thread (BasicMem T)} (hat : AstThreadAtEntry ctx ci th)
    {allowEmpty' inCleanup' canReturn' : Bool} {expectedKind' : BbKind}
    {disabledBrks' : List Nat} {targetBb : Nat} {exits' : PolyStructuredExits}
    {stmts' : List MiniRust.LLBC.Statement} {pbb' : PolyBasicBlock}
    (hcur : th.curBlock? = some ⟨mkName targetBb⟩)
    (hpbb' : lookupBlock? ctx.pf.blocks targetBb = some pbb')
    (hreg' : expectedKind' = .Regular)
    (hret' : exits'.ret = none)
    (hnorm' : ∀ nb, exits'.normal = some nb → ∃ pbb, lookupBlock? ctx.pf.blocks nb = some pbb)
    (hlower' : AstStmtsLower ctx.krate ctx.ptrSize pc.bundle ctx.pf ctx.sb.argCount
      (ctx.sb.locals.map (fun l => l.index)) allowEmpty' inCleanup' canReturn' expectedKind'
      disabledBrks' targetBb 0 exits' stmts') :
    AstPos T ctx ci th stmts' := by
  have hfr_ex : ∃ fr : StackFrame (BasicMem T),
      th = { stack := ci.callers ++ [ci.caller_fr] ++ [fr], state := .Enabled, unwind_payloads := ci.up } ∧
      fr.func = ctx.mfn ∧
      fr.stack_pop_action = .BackToCaller (some ci.nb) ci.ub ci.caller_ret_ptr ∧
      fr.next_block = ⟨mkName targetBb⟩ ∧
      fr.next_stmt = 0 ∧
      fr.extra = () ∧
      LLBC.IrisExt.specMapSorted fr.locals ∧
      (∀ l p, fr.locals.get l = some p →
        ∃ lid pty, (lid, pty) ∈ ctx.pf.locals ∧ l = { raw := mkName lid }) := by
    rcases hat with ⟨fr, hth, hfunc, hpop, hstmt, hextra, hsort, hpf⟩
    have hbb : fr.next_block = ⟨mkName targetBb⟩ := by
      have hc := hcur
      rw [hth, Thread.curBlock?_append_singleton] at hc
      exact Option.some.inj hc
    exact ⟨fr, hth, hfunc, hpop, hbb, hstmt, hextra, hsort, hpf⟩
  let fr := Classical.choose hfr_ex
  have hfr := Classical.choose_spec hfr_ex
  let mbb' := Classical.choose (astFunInst_lookupBlock? ctx.hinst hpbb')
  have hmbb' := Classical.choose_spec (astFunInst_lookupBlock? ctx.hinst hpbb')
  let stmtPrefix' := Classical.choose (astBlockInst_to_split hmbb'.2)
  let mTail' := Classical.choose (Classical.choose_spec (astBlockInst_to_split hmbb'.2))
  have hpref_spec' :=
    Classical.choose_spec (Classical.choose_spec (astBlockInst_to_split hmbb'.2))
  exact {
    allowEmpty := allowEmpty'
    inCleanup := inCleanup'
    canReturn := canReturn'
    expectedKind := expectedKind'
    disabledBrks := disabledBrks'
    curBb := targetBb
    stmtIdx := 0
    exits := exits'
    pbb := pbb'
    mbb := mbb'
    stmtPrefix := stmtPrefix'
    mTail := mTail'
    mPref := []
    mSuff := stmtPrefix'
    fr := fr
    hpbb := hpbb'
    hmbb := hmbb'.1
    hbi := hmbb'.2
    hbi_split := hpref_spec'.2.2
    hprefix_eq := hpref_spec'.1
    hlist_inst := hpref_spec'.2.1
    hsplit := rfl
    hstmt_le := Nat.zero_le _
    hpref_inst := by simp only [List.take_zero]; exact StmtListInst.nil
    hsuff_inst := by simp only [List.drop_zero]; exact hpref_spec'.2.1
    hth_eq := hfr.1
    hfr_func := hfr.2.1
    hfr_pop := hfr.2.2.1
    hfr_bb := hfr.2.2.2.1
    hfr_stmt := by simp only [List.length_nil]; exact hfr.2.2.2.2.1
    hfr_extra := hfr.2.2.2.2.2.1
    hfr_sorted := hfr.2.2.2.2.2.2.1
    hlocals_pf := hfr.2.2.2.2.2.2.2
    hreg := hreg'
    hret_none := hret'
    hnormal_blk := hnorm'
    hlower := hlower'
  }

private theorem lookupBlock?_of_polyBlockStmtAtKind? {pf : PolyFunction} {curBb stmtIdx : Nat}
    {expectedKind : BbKind} {ps : PolyStatement}
    (h : polyBlockStmtAtKind? pf.blocks curBb stmtIdx expectedKind = some ps) :
    ∃ pbb, lookupBlock? pf.blocks curBb = some pbb := by
  unfold polyBlockStmtAtKind? at h
  cases hblk : lookupBlock? pf.blocks curBb with
  | none => simp [hblk] at h
  | some blk => exact ⟨blk, rfl⟩

-- Any `AstStmtsLower` derivation starting at `(curBb, 0)` guarantees `curBb` exists in
-- `pf.blocks`, provided `exits.normal` targets exist in `pf.blocks`.
omit [InvGS_gen hlc GF] [BasicMemGS T GF] [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF] [LLBCBaseGS GF] in
theorem astStmtsLower_lookupBlock? {krate : MiniRust.LLBC.Crate} {ptrSize : Nat}
    {bundle : PolyBundle} {pf : PolyFunction} {argCount : Nat} {userLocals : List Nat}
    {allowEmpty inCleanup canReturn : Bool} {expectedKind : BbKind}
    {disabledBrks : List Nat} {curBb stmtIdx : Nat} {exits : PolyStructuredExits}
    {ss : List MiniRust.LLBC.Statement}
    (hnorm : ∀ nb, exits.normal = some nb → ∃ pbb, lookupBlock? pf.blocks nb = some pbb)
    (hlower : AstStmtsLower krate ptrSize bundle pf argCount userLocals
      allowEmpty inCleanup canReturn expectedKind disabledBrks curBb stmtIdx exits ss) :
    ∃ pbb, lookupBlock? pf.blocks curBb = some pbb := by
  induction ss generalizing allowEmpty inCleanup canReturn expectedKind disabledBrks curBb stmtIdx exits with
  | nil =>
    cases hlower with
    | nilEmpty => exact hnorm curBb (by assumption)
    | _ => exact ⟨_, by assumption⟩
  | cons _ _ ih =>
    cases hlower with
    | nop => exact ih hnorm (by assumption)
    | storageLiveSkip => exact ih hnorm (by assumption)
    | storageDeadSkip => exact ih hnorm (by assumption)
    | _ =>
      first
      | exact ⟨_, by assumption⟩
      | exact lookupBlock?_of_polyBlockStmtAtKind? (by assumption)

-- No `AstStmtsLower` derivation can exist for `[]` when `exits.normal = none`,
-- `canReturn = false`, and `expectedKind = .Regular` (as inside every switch branch and loop body).
omit [InvGS_gen hlc GF] [BasicMemGS T GF] [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF] [LLBCBaseGS GF] in
theorem astStmtsLower_nil_normal_none_false {krate : MiniRust.LLBC.Crate} {ptrSize : Nat}
    {bundle : PolyBundle} {pf : PolyFunction} {argCount : Nat} {userLocals : List Nat}
    {allowEmpty inCleanup : Bool} {disabledBrks : List Nat} {curBb stmtIdx : Nat}
    {exits : PolyStructuredExits}
    (hnorm : exits.normal = none)
    (hlower : AstStmtsLower krate ptrSize bundle pf argCount userLocals
      allowEmpty inCleanup false BbKind.Regular disabledBrks curBb stmtIdx exits []) :
    False := by
  cases hlower with
  | nilEmpty _ _ _ _ _ _ hn => rw [hnorm] at hn; cases hn
  | nilGoto _ _ _ _ _ _ _ _ _ _ _ _ _ hn => rw [hnorm] at hn; cases hn

private theorem astStmtsLower_nil_normal_some_inv {krate : MiniRust.LLBC.Crate} {ptrSize : Nat}
    {bundle : PolyBundle} {pf : PolyFunction} {argCount : Nat} {userLocals : List Nat}
    {allowEmpty inCleanup canReturn : Bool} {expectedKind : BbKind}
    {disabledBrks : List Nat} {curBb stmtIdx nextBb : Nat} {exits : PolyStructuredExits}
    (hnorm : exits.normal = some nextBb)
    (hlower : AstStmtsLower krate ptrSize bundle pf argCount userLocals
      allowEmpty inCleanup canReturn expectedKind disabledBrks curBb stmtIdx exits []) :
    (allowEmpty = true ∧ curBb = nextBb ∧ stmtIdx = 0) ∨
      ∃ fullSs,
        lookupBlock? pf.blocks curBb =
          some { statements := fullSs, terminator := .Goto nextBb, kind := expectedKind } ∧
        stmtIdx ≤ fullSs.length ∧ List.drop stmtIdx fullSs = [] := by
  cases hlower with
  | nilEmpty _ _ _ _ _ _ hn =>
    rw [hnorm] at hn
    exact Or.inl ⟨rfl, (Option.some.inj hn).symm, rfl⟩
  | nilGoto _ _ _ _ _ _ _ _ fullSs _ hpbb hle hdrop hn =>
    rw [hnorm] at hn
    have hnx := Option.some.inj hn
    subst hnx
    exact Or.inr ⟨fullSs, hpbb, hle, hdrop⟩
  | nilReturn _ _ _ _ _ _ hn => rw [hnorm] at hn; cases hn
  | nilRetGoto _ _ _ _ _ _ _ hn => rw [hnorm] at hn; cases hn
  | nilResumeUnwind _ _ _ _ _ _ hn => rw [hnorm] at hn; cases hn
  | nilAbort _ _ _ _ _ _ _ hn => rw [hnorm] at hn; cases hn

private theorem termInst_goto_eq {T' : Type} [Target T'] {bundle : PolyBundle} {prog : Program}
    {tbl : MonoTables} {env : MonoEnv} {target : Nat} {mt : Terminator}
    (ht : TermInst T' bundle prog tbl env (.Goto target) mt) :
    mt = .Goto { raw := mkName target } := by
  cases ht; rfl

/-- From `pos : AstPos ... []` with `pos.exits.normal = some nextBb`, step across either
    `nilEmpty` (no CFG step) or `nilGoto nextBb` (`lcfg_goto`) to arrive at `pos' : AstPos`
    at `(nextBb, 0)` with `Thread.SameRuntime th th'`. -/
theorem astPos_step_normal_exit {ctx : AstFunCtx T GF pc sem} {ci : AstCallerInfo T ctx}
    {TermPost : TerminationInfo → IProp GF} {F : CoPset}
    {exits : BbName → Thread (BasicMem T) → IProp GF}
    {th : Thread (BasicMem T)} (pos : AstPos T ctx ci th [])
    {nextBb : Nat} (hnorm : pos.exits.normal = some nextBb)
    {allowEmpty' canReturn' : Bool} {disabledBrks' : List Nat}
    {exits' : PolyStructuredExits} {stmts' : List MiniRust.LLBC.Statement}
    {pbb' : PolyBasicBlock}
    (hpbb' : lookupBlock? ctx.pf.blocks nextBb = some pbb')
    (hret' : exits'.ret = none)
    (hnorm' : ∀ nb, exits'.normal = some nb → ∃ pbb, lookupBlock? ctx.pf.blocks nb = some pbb)
    (hlower' : AstStmtsLower ctx.krate ctx.ptrSize pc.bundle ctx.pf ctx.sb.argCount
      (ctx.sb.locals.map (fun l => l.index)) allowEmpty' pos.inCleanup canReturn' .Regular
      disabledBrks' nextBb 0 exits' stmts')
    (P : IProp GF)
    (hcont : ∀ (th' : Thread (BasicMem T)) (pos' : AstPos T ctx ci th' stmts'),
      Thread.SameRuntime th th' →
      AstThreadAtEntry ctx ci th' →
      th'.curBlock? = some ⟨mkName nextBb⟩ →
      pos'.exits = exits' ∧ pos'.inCleanup = pos.inCleanup ∧
        pos'.canReturn = canReturn' ∧ pos'.expectedKind = .Regular ∧
        pos'.disabledBrks = disabledBrks' →
      P ⊢@{IProp GF} LCfgWP ctx.κ ci.γt ci.γf TermPost ci.tid F exits th') :
    P ⊢@{IProp GF} LCfgWP ctx.κ ci.γt ci.γf TermPost ci.tid F exits th := by
  rcases astStmtsLower_nil_normal_some_inv hnorm pos.hlower with
    ⟨_, hcur_eq, hstmt0⟩ | ⟨fullSs, hpbb2, _, hdrop⟩
  · subst hcur_eq
    let hat : AstThreadAtEntry ctx ci th := by
      refine ⟨pos.fr, pos.hth_eq, pos.hfr_func, pos.hfr_pop, ?_, pos.hfr_extra, pos.hfr_sorted, pos.hlocals_pf⟩
      have htake : List.take pos.stmtIdx pos.pbb.statements = [] := by rw [hstmt0]; rfl
      have hinst := pos.hpref_inst
      rw [htake] at hinst
      have hpf : pos.mPref = [] := stmtListInst_elim_nil rfl hinst
      rw [pos.hfr_stmt, hpf]; rfl
    have hcur_bb : th.curBlock? = some ⟨mkName pos.curBb⟩ := pos.curBlock?
    let pos' := astPos_of_entry hat hcur_bb hpbb' rfl hret' hnorm' hlower'
    exact hcont th pos' (by rw [pos.hth_eq]; exact Thread.SameRuntime_refl) hat hcur_bb ⟨rfl, rfl, rfl, rfl, rfl⟩
  · have hpbb_eq : pos.pbb = { statements := fullSs, terminator := .Goto nextBb, kind := pos.expectedKind } := by
      rw [pos.hpbb] at hpbb2; exact Option.some.inj hpbb2
    have hisDrop : isPolyDropTerm pos.pbb.terminator = false := by rw [hpbb_eq]; rfl
    have hdrop_pos : List.drop pos.stmtIdx pos.pbb.statements = [] := by rw [hpbb_eq]; exact hdrop
    obtain ⟨hblk_get, hstmt_end, hti, _⟩ := astPos_block_end_standard pos hisDrop hdrop_pos
    rw [hpbb_eq] at hti
    have hmterm : pos.mbb.terminator = .Goto ⟨mkName nextBb⟩ := termInst_goto_eq hti
    have hth_eq := pos.hth_eq
    have hjmp : th.jumpToBlock ⟨mkName nextBb⟩ =
        .ret { stack := ci.callers ++ [ci.caller_fr] ++ [pos.fr.jumpToBlock ⟨mkName nextBb⟩],
               state := .Enabled, unwind_payloads := ci.up } := by
      conv => lhs; rw [hth_eq]
      exact Thread.jumpToBlock_append_singleton (ci.callers ++ [ci.caller_fr]) pos.fr .Enabled ci.up ⟨mkName nextBb⟩
    have hsame : Thread.SameRuntime th
        { stack := ci.callers ++ [ci.caller_fr] ++ [pos.fr.jumpToBlock ⟨mkName nextBb⟩],
          state := .Enabled, unwind_payloads := ci.up } :=
      AstThreadAtEntry.toSameRuntime pos ⟨mkName nextBb⟩ hjmp
    let th' : Thread (BasicMem T) :=
      { stack := ci.callers ++ [ci.caller_fr] ++ [pos.fr.jumpToBlock ⟨mkName nextBb⟩],
        state := .Enabled, unwind_payloads := ci.up }
    have hat' : AstThreadAtEntry ctx ci th' := AstThreadAtEntry.of_pos_jumpToBlock pos ⟨mkName nextBb⟩ hjmp
    let pos' := astPos_jump_block pos hjmp hpbb' rfl hret' hnorm' hlower'
    iintro HP
    conv => rhs; rw [hth_eq]
    iapply (lcfg_goto ctx.κ ci.γt ci.γf TermPost ci.tid exits (ci.callers ++ [ci.caller_fr]) pos.fr ci.up
      pos.mbb ⟨mkName nextBb⟩ hblk_get hstmt_end hmterm)
    inext
    iapply (hcont th' pos' hsame hat' pos'.curBlock? ⟨rfl, rfl, rfl, rfl, rfl⟩)
    iexact HP

-- Package `AstExitsMatch exits post outerExits` into `AstExitsMatch (exits.withNormal nb?) (switchBranch Q post) outerExits`.
omit [BasicMemGS T GF] [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF] [LLBCBaseGS GF] in
theorem astExitsMatch_withNormal {exits : PolyStructuredExits} {post : LAstPost T GF}
    {outerExits : BbName → Thread (BasicMem T) → IProp GF}
    (nb? : Option Nat) (Q : Thread (BasicMem T) → IProp GF) :
    AstExitsMatch exits post outerExits ⊢@{IProp GF}
      AstExitsMatch (exits.withNormal nb?)
        { normal := Q, ret := post.ret, abort := post.abort, brk := post.brk, cont := post.cont }
        outerExits := by
  dsimp only [AstExitsMatch, PolyStructuredExits.withNormal]
  iintro ⟨Hret, Habort, Hbrk, Hcont⟩
  isplitl [Hret]; · iexact Hret
  isplitl [Habort]; · iexact Habort
  isplitl [Hbrk]; · iexact Hbrk
  iexact Hcont

-- Package `AstExitsMatch` over `exits.enterLoop afterBb headerBb` when `AstExitsMatch`
-- for `(Rf ∗ Extra) post` is built from `AstExitsMatch` for `Rf post` plus handlers for `brk 0` and `cont 0`.
omit [BasicMemGS T GF] [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF] [LLBCBaseGS GF] in
theorem astExitsMatch_enterLoop {exits : PolyStructuredExits} {post : LAstPost T GF}
    {outerExits : BbName → Thread (BasicMem T) → IProp GF}
    (Rf Extra : IProp GF) (afterBb headerBb : Nat)
    (I_norm cont0 Q_brk0 : Thread (BasicMem T) → IProp GF) :
    AstExitsMatch exits (LAstPost.frameL Rf post) outerExits ∗
    (□ ∀ th', ⌜th'.curBlock? = some ⟨mkName afterBb⟩⌝ -∗ Rf -∗ Extra -∗ Q_brk0 th' -∗
      outerExits ⟨mkName afterBb⟩ th') ∗
    (□ ∀ th', ⌜th'.curBlock? = some ⟨mkName headerBb⟩⌝ -∗ Rf -∗ Extra -∗ cont0 th' -∗
      outerExits ⟨mkName headerBb⟩ th') ⊢@{IProp GF}
      AstExitsMatch (exits.enterLoop afterBb headerBb)
        (LAstPost.frameL (iprop(Rf ∗ Extra))
          { normal := I_norm
            ret := post.ret
            abort := post.abort
            brk := fun d th => match d with | 0 => Q_brk0 th | d + 1 => post.brk d th
            cont := fun d th => match d with | 0 => cont0 th | d + 1 => post.cont d th })
        outerExits := by
  dsimp only [AstExitsMatch]
  iintro ⟨Hmatch, #Hbrk0, #Hcont0⟩
  icases Hmatch with ⟨Hret, Habort, Hbrk, Hcont⟩
  isplitl [Hret]
  · iintro %retBb %th' %hcond ⟨⟨HRf, _HEx⟩, Hp⟩
    iapply Hret $$ [] [HRf Hp]
    · ipureintro; exact hcond
    · iframe HRf Hp
  isplitl [Habort]
  · iintro %abortBb %th' %hcond ⟨⟨HRf, _HEx⟩, Hp⟩
    iapply Habort $$ [] [HRf Hp]
    · ipureintro; exact hcond
    · iframe HRf Hp
  isplitl [Hbrk]
  · iintro %d %brkBb %th' ⟨%hget, %hcur⟩ ⟨⟨HRf, HEx⟩, Hp⟩
    cases d with
    | zero =>
      simp only [List.getElem?_cons_zero] at hget
      have hbb : afterBb = brkBb := Option.some.inj hget
      subst hbb
      iapply Hbrk0 $$ [] HRf HEx Hp
      ipureintro; exact hcur
    | succ k =>
      simp only [List.getElem?_cons_succ] at hget
      iapply Hbrk $$ [] [HRf Hp]
      · ipureintro; exact ⟨hget, hcur⟩
      · iframe HRf Hp
  · iintro %d %contBb %th' ⟨%hget, %hcur⟩ ⟨⟨HRf, HEx⟩, Hp⟩
    cases d with
    | zero =>
      simp only [List.getElem?_cons_zero] at hget
      have hbb : headerBb = contBb := Option.some.inj hget
      subst hbb
      iapply Hcont0 $$ [] HRf HEx Hp
      ipureintro; exact hcur
    | succ k =>
      simp only [List.getElem?_cons_succ] at hget
      iapply Hcont $$ [] [HRf Hp]
      · ipureintro; exact ⟨hget, hcur⟩
      · iframe HRf Hp

private theorem specMap_foldl_insert_get_mem (m0 : SpecMap Int BbName) (cases : List (Int × Nat))
    (k : Int) (bid : Nat) (hnd : (cases.map Prod.fst).Nodup)
    (hmem : (k, bid) ∈ cases) (hk0 : m0.get k = none) :
    (cases.foldl (fun (m : SpecMap Int BbName) (p : Int × Nat) => (m.insert p.1 ⟨mkName p.2⟩).2) m0).get k =
      some ⟨mkName bid⟩ := by
  induction cases generalizing m0 with
  | nil => simp at hmem
  | cons hd tl ih =>
    rcases hd with ⟨k0, b0⟩
    simp only [List.map_cons, List.nodup_cons] at hnd
    rcases hnd with ⟨hnotmem, hnd_tl⟩
    simp only [List.foldl_cons]
    rcases List.mem_cons.mp hmem with heq | hmem_tl
    · injection heq with hk_eq hb_eq
      subst hk_eq hb_eq
      clear ih hk0
      suffices ∀ (m : SpecMap Int BbName) (xs : List (Int × Nat)),
          k ∉ xs.map Prod.fst → m.get k = some ⟨mkName bid⟩ →
          (xs.foldl (fun (m : SpecMap Int BbName) (p : Int × Nat) => (m.insert p.1 ⟨mkName p.2⟩).2) m).get k =
            some ⟨mkName bid⟩ by
        exact this (m0.insert k ⟨mkName bid⟩).2 tl hnotmem (LLBC.Poly.specMap_get_insert_self m0 k ⟨mkName bid⟩)
      intro m xs hnm hm
      induction xs generalizing m with
      | nil => exact hm
      | cons y ys ihy =>
        simp only [List.map_cons, List.mem_cons, not_or] at hnm
        exact ihy (m.insert y.1 ⟨mkName y.2⟩).2 hnm.2
          (by rw [LLBC.Poly.specMap_get_insert_ne m (Ne.symm hnm.1)]; exact hm)
    · have hne : k ≠ k0 := fun heq => hnotmem (heq ▸ List.mem_map.mpr ⟨(k, bid), hmem_tl, rfl⟩)
      exact ih (m0.insert k0 ⟨mkName b0⟩).2 hnd_tl hmem_tl
        (by rw [LLBC.Poly.specMap_get_insert_ne m0 hne.symm]; exact hk0)

private theorem specMap_foldl_insert_get_none (m0 : SpecMap Int BbName) (cases : List (Int × Nat))
    (k : Int) (hnotmem : k ∉ cases.map Prod.fst) (hk0 : m0.get k = none) :
    (cases.foldl (fun (m : SpecMap Int BbName) (p : Int × Nat) => (m.insert p.1 ⟨mkName p.2⟩).2) m0).get k =
      none := by
  induction cases generalizing m0 with
  | nil => exact hk0
  | cons hd tl ih =>
    simp only [List.map_cons, List.mem_cons, not_or] at hnotmem
    simp only [List.foldl_cons]
    exact ih (m0.insert hd.1 ⟨mkName hd.2⟩).2 hnotmem.2
      (by rw [LLBC.Poly.specMap_get_insert_ne m0 (Ne.symm hnotmem.1)]; exact hk0)

theorem specMap_foldl_mkName_get_of_nodup (cases : List (Int × Nat)) (k : Int) (bid : Nat)
    (hnd : (cases.map Prod.fst).Nodup) (hmem : (k, bid) ∈ cases) :
    ((cases.foldl (fun (m : SpecMap Int BbName) (p : Int × Nat) => (m.insert p.1 ⟨mkName p.2⟩).2)
      SpecMap.empty).get k) = some ⟨mkName bid⟩ :=
  specMap_foldl_insert_get_mem SpecMap.empty cases k bid hnd hmem (LLBC.Poly.specMap_get_empty k)

theorem specMap_foldl_mkName_get_none (cases : List (Int × Nat)) (k : Int)
    (hnotmem : k ∉ cases.map Prod.fst) :
    ((cases.foldl (fun (m : SpecMap Int BbName) (p : Int × Nat) => (m.insert p.1 ⟨mkName p.2⟩).2)
      SpecMap.empty).get k) = none :=
  specMap_foldl_insert_get_none SpecMap.empty cases k hnotmem (LLBC.Poly.specMap_get_empty k)

private theorem except_bind_ok_ast {α β ε : Type} {x : Except ε α} {f : α → Except ε β} {b : β}
    (h : (x >>= f) = .ok b) : ∃ a, x = .ok a ∧ f a = .ok b := by
  cases x with
  | error e => simp [Bind.bind, Except.bind] at h
  | ok a => exact ⟨a, rfl, h⟩

private theorem scalarResolved_bind_ty_eq_ast (T' : Type) [Target T'] (ty : Ty) (inh : Bool := true)
    {f : ResolvedTy → ResolvedTy} {rty : ResolvedTy}
    (hr : (do
      let r : ResolvedTy ← (do
        let some layout := ty.layout? T' | throw s!"cannot compute layout for {repr ty}"
        return { ty := ty, pointee := { layout := layout, inhabited := inh, unsafe_cells := .Sized [], freeze := true, unpin := true } })
      Pure.pure (f r) : Except String ResolvedTy) = .ok rty)
    (hf : ∀ r, (f r).ty = r.ty := by intro _; rfl) :
    rty.ty = ty := by
  obtain ⟨r0, hr0, hret⟩ := except_bind_ok_ast hr
  simp only [Pure.pure, Except.pure, Except.ok.injEq] at hret
  subst hret
  rw [hf]
  cases hlay : ty.layout? T' with
  | none => simp [hlay, throw, throwThe, MonadExceptOf.throw] at hr0
  | some lay =>
    simp only [hlay, Pure.pure, Except.pure, Except.ok.injEq] at hr0
    subst hr0
    rfl

private theorem valueInst_transmute_int_inv (T' : Type) [Target T'] (bundle : PolyBundle) (prog : Program)
    (tbl : MonoTables) (env : MonoEnv) (id : PolyTyId) (it : IntType)
    (pOp : PolyValueExpr) (mRes : ValueExpr) {isPtr : Bool}
    (hget : bundle.polyTypes[id]? = some (.Int it isPtr))
    (hv : ValueInst T' bundle prog tbl env (.UnOp (.Cast (.Transmute id)) pOp) mRes) :
    ∃ mOp, ValueInst T' bundle prog tbl env pOp mOp ∧
      mRes = .UnOp (.Cast (.Transmute (.Int it))) mOp := by
  cases hv with
  | unOp _ _ mOp _ hvi hlow =>
    unfold lowerUnOpExpr? at hlow
    dsimp only at hlow
    cases hres : resolvePolyTy? T' bundle env id with
    | error e => simp [hres, Bind.bind, Except.bind] at hlow
    | ok targetTy =>
      rw [hres] at hlow
      simp only [Bind.bind, Except.bind, Pure.pure, Except.pure, Except.ok.injEq] at hlow
      have hty_eq : targetTy = .Int it := by
        unfold resolvePolyTy? at hres
        cases hrp : MiniRust.Poly.resolvePoly? T' bundle env id with
        | error e => simp [hrp, Functor.map, Except.map] at hres
        | ok rf =>
          simp only [hrp, Functor.map, Except.map, Except.ok.injEq] at hres
          subst hres
          obtain ⟨hlt, helem⟩ := Array.getElem?_eq_some_iff.mp hget
          have hgp : getPolyTy? bundle id = .ok (.Int it isPtr) := by
            simp only [getPolyTy?, hlt, ↓reduceDIte, helem]
            rfl
          unfold MiniRust.Poly.resolvePoly? at hrp
          rw [hgp] at hrp
          dsimp only [Bind.bind, Except.bind] at hrp
          exact scalarResolved_bind_ty_eq_ast T' (.Int it) true hrp
      subst hty_eq
      exact ⟨mOp, hvi, hlow.symm⟩

omit [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF] [LLBCBaseGS GF] in
private theorem ast_live_place_pts_extract_val_valid (env : GlobalEnv (BasicMem T))
    (p : MrPlace) (dq : DFrac) (v : MrValue) (ty : Ty) :
    live_place_pts T env p dq v ty ⊢@{IProp GF}
      live_place_pts T env p dq v ty ∗ val_valid T env v ty := by
  iintro Hlive
  icases live_place_pts_decode env p dq v ty $$ Hlive with ⟨%bs, %hdec, Hraw, #Hv⟩
  isplitl [Hraw]
  · unfold live_place_pts
    iexists bs; isplitr; · ipureintro; exact hdec
    iframe Hraw Hv
  · iexact Hv

-- Package `stackSlotTok` and `live_place_pts_uninit` into `live_local_slot_res`.
omit [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF] [LLBCBaseGS GF] in
theorem ast_local_slot_res_of_uninit (env : GlobalEnv (BasicMem T)) (fn : Function)
    (loc : LocalName) (ptr : ThinPointer (BasicProvenance Unit))
    (id : AllocId) (sz : Size) (al : Align) (ty : Ty)
    (hfty : fn.locals.get loc = some ty)
    (hlay : ty.layout? T = some (.Sized sz al))
    (hprov : ptr.provenance = some (id, ())) :
    stackSlotTok T id .Stack ptr.addr sz al ∗
      live_place_pts_uninit T env { ptr := ptr.widen none, aligned := true } (.own 1) ty ⊢@{IProp GF}
      live_local_slot_res T env fn (loc, ptr) := by
  iintro ⟨Htok, Huninit⟩
  iunfold live_local_slot_res
  iexists id, sz, al, ty
  isplitr; · ipureintro; exact ⟨hfty, hlay, hprov⟩
  iframe Htok Huninit

-- Package `stackSlotTok` and `live_place_pts` into `live_local_slot_res`.
omit [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF] [LLBCBaseGS GF] in
theorem ast_local_slot_res_of_pts (env : GlobalEnv (BasicMem T)) (fn : Function)
    (loc : LocalName) (ptr : ThinPointer (BasicProvenance Unit))
    (id : AllocId) (sz : Size) (al : Align) (v : MrValue) (ty : Ty)
    (hfty : fn.locals.get loc = some ty)
    (hlay : ty.layout? T = some (.Sized sz al))
    (hprov : ptr.provenance = some (id, ())) :
    stackSlotTok T id .Stack ptr.addr sz al ∗
      live_place_pts T env { ptr := ptr.widen none, aligned := true } (.own 1) v ty ⊢@{IProp GF}
      live_local_slot_res T env fn (loc, ptr) := by
  iintro ⟨Htok, Hpts⟩
  iapply (ast_local_slot_res_of_uninit env fn loc ptr id sz al ty hfty hlay hprov)
  isplitl [Htok]; · iexact Htok
  iapply (live_place_pts_to_uninit env { ptr := ptr.widen none, aligned := true } (.own 1) v ty)
  iexact Hpts

-- Convert function entry `live_frame_args_pts` directly into `listSep (live_local_slot_res ...) (arg_locs.zip arg_ptrs)` for returning.
omit [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF] [LLBCBaseGS GF] in
theorem live_frame_args_pts_to_slots (env : GlobalEnv (BasicMem T)) (frame : StackFrame (BasicMem T))
    (arg_locs : SpecList LocalName)
    (arg_ptrs : SpecList (ThinPointer (BasicProvenance Unit)))
    (args : SpecList (MrValue × Ty))
    (hlen1 : arg_locs.length = arg_ptrs.length)
    (hlen2 : arg_ptrs.length = args.length) :
    live_frame_args_pts T env frame arg_locs arg_ptrs args ⊢@{IProp GF}
      listSep (live_local_slot_res T env frame.func) (arg_locs.zip arg_ptrs) := by
  induction arg_locs generalizing arg_ptrs args with
  | nil =>
    simp only [live_frame_args_pts, List.zip_nil_left, listSep]
    iintro _; iempintro
  | cons a atail ih =>
    cases arg_ptrs with
    | nil => simp at hlen1
    | cons p ptail =>
      cases args with
      | nil => simp at hlen2
      | cons arg argtail =>
        simp only [List.length_cons, Nat.succ.injEq] at hlen1 hlen2
        simp only [live_frame_args_pts, List.zip_cons_cons, listSep]
        iintro ⟨Hhd, Htl⟩
        isplitl [Hhd]
        · iapply (live_frame_arg_pts_to_live_local_slot_res env frame (a, p, arg)); iexact Hhd
        · iapply (ih ptail argtail hlen1 hlen2)
          iunfold live_frame_args_pts
          iexact Htl

omit [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF] in
/-- Logical update extracting `stackSlotTok` and `live_place_pts` from a `locOwn`-registered
    local slot (`localPlace` + `locOwn`, e.g. `_0` at `.Return`), unifying `baseAddr = ret_ptr.addr`
    via `localPlace` and `alloc_info_agree`. -/
theorem lupd_loc_take_ret_pts (κ : InstCtx T GF pc sem) (γt : LLBCThreadId) (γf : GName)
    {E F : CoPset} (frame : StackFrame (BasicMem T)) (x : Nat) (id : AllocId)
    (ret_ptr : ThinPointer (BasicProvenance Unit))
    (ty : Ty) (sz : Size) (al : Align) (pty : PolyTyId) (v : LLBCVal) (ret_val : MrValue) :
    localPlace T frame x id ret_ptr.addr ty sz al -∗
    locOwn (GF := GF) γf (.alloc id) pty v -∗
    (∀ rty : ResolvedTy,
      ⌜κ.resolvePoly? pty false 64 = .ok rty⌝ -∗
      ownValPlace κ γt (stackPlace id ret_ptr.addr) pty v ==∗
        live_place_pts T pc.env { ptr := ret_ptr.widen none, aligned := true } (.own 1) ret_val ty) -∗
    LUpd1 κ γt γf E F
      iprop(stackSlotTok T id .Stack ret_ptr.addr sz al ∗
        live_place_pts T pc.env { ptr := ret_ptr.widen none, aligned := true } (.own 1) ret_val ty) := by
  iintro #Hloc Hown Hconv
  iunfold localPlace at Hloc
  icases Hloc with ⟨_, #Hinfo⟩
  ihave Htake := (lupd_take_stack_slot κ γt γf id pty v (E := E) (F := F)) $$ Hown
  iapply (LUpd_bind κ γt γf) $$ Htake
  iintro ⟨%ba', %sz', %al', %rty, %⟨hres, _⟩, Htok, Hval⟩
  iapply (LUpd_fupd κ γt γf E E F)
  icases stackSlotTok_extract_info id .Stack ba' sz' al' $$ Htok with ⟨Htok', #Hinfo'⟩
  icases alloc_info_agree (T := T) id .Stack .Stack ba' ret_ptr.addr sz' sz al' al $$ Hinfo' Hinfo
    with ⟨_, %hba, %hsz, %hal⟩
  subst hba hsz hal
  imod Hconv $$ [] Hval with Hpts
  · ipureintro; exact hres
  imodintro
  isplitl [Htok']; · iexact Htok'
  iexact Hpts

omit [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF] in
/-- Logical update converting a `locOwn`-registered local slot (`localPlace` + `locOwn`)
    directly into `live_local_slot_res T pc.env frame.func (⟨mkName x⟩, ptr)` for `.Return`. -/
theorem lupd_loc_to_local_slot_res (κ : InstCtx T GF pc sem) (γt : LLBCThreadId) (γf : GName)
    {E F : CoPset} (frame : StackFrame (BasicMem T)) (x : Nat) (id : AllocId)
    (ptr : ThinPointer (BasicProvenance Unit))
    (ty : Ty) (sz : Size) (al : Align) (pty : PolyTyId) (v : LLBCVal)
    (hprov : ptr.provenance = some (id, ()))
    (hlay : ty.layout? T = some (.Sized sz al)) :
    localPlace T frame x id ptr.addr ty sz al -∗
    locOwn (GF := GF) γf (.alloc id) pty v -∗
    (∀ rty : ResolvedTy,
      ⌜κ.resolvePoly? pty false 64 = .ok rty ∧
        rty.ty.layout? T = some (.Sized sz al)⌝ -∗
      ownValPlace κ γt (stackPlace id ptr.addr) pty v ==∗
        live_place_pts_uninit T pc.env { ptr := ptr.widen none, aligned := true } (.own 1) ty) -∗
    LUpd1 κ γt γf E F (live_local_slot_res T pc.env frame.func (⟨mkName x⟩, ptr)) := by
  iintro #Hloc Hown Hclean
  iunfold localPlace at Hloc
  icases Hloc with ⟨%⟨hfty, _⟩, #Hinfo⟩
  ihave Htake := (lupd_take_stack_slot κ γt γf id pty v (E := E) (F := F)) $$ Hown
  iapply (LUpd_bind κ γt γf) $$ Htake
  iintro ⟨%ba', %sz', %al', %rty, %⟨hres, hlay'⟩, Htok, Hval⟩
  iapply (LUpd_fupd κ γt γf E E F)
  icases stackSlotTok_extract_info id .Stack ba' sz' al' $$ Htok with ⟨Htok', #Hinfo'⟩
  icases alloc_info_agree (T := T) id .Stack .Stack ba' ptr.addr sz' sz al' al $$ Hinfo' Hinfo
    with ⟨_, %hba, %hsz, %hal⟩
  subst hba hsz hal
  imod Hclean $$ [] Hval with Huninit
  · ipureintro; exact ⟨hres, hlay'⟩
  imodintro
  iapply (ast_local_slot_res_of_uninit pc.env frame.func ⟨mkName x⟩ ptr id sz' al' ty hfty hlay hprov)
  isplitl [Htok']; · iexact Htok'
  iexact Huninit

omit [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF] in
/-- Specialization of `lupd_loc_to_local_slot_res` for uninitialized (`.bot`) `locOwn` slots,
    requiring no cleanup wand. -/
theorem lupd_loc_bot_to_local_slot_res (κ : InstCtx T GF pc sem) (γt : LLBCThreadId) (γf : GName)
    {E F : CoPset} (frame : StackFrame (BasicMem T)) (x : Nat) (id : AllocId)
    (ptr : ThinPointer (BasicProvenance Unit))
    (rty : ResolvedTy) (sz : Size) (al : Align) (pty : PolyTyId)
    (hprov : ptr.provenance = some (id, ()))
    (hres_eq : κ.resolvePoly? pty false 64 = .ok rty)
    (hlay : rty.ty.layout? T = some (.Sized sz al)) :
    localPlace T frame x id ptr.addr rty.ty sz al -∗
    locOwn (GF := GF) γf (.alloc id) pty .bot -∗
    LUpd1 κ γt γf E F (live_local_slot_res T pc.env frame.func (⟨mkName x⟩, ptr)) := by
  iintro #Hloc Hown
  iapply (lupd_loc_to_local_slot_res κ γt γf frame x id ptr rty.ty sz al pty .bot hprov hlay)
    $$ Hloc Hown
  iintro %rty' %⟨hres', _⟩ Hval
  have hrty' : rty' = rty := by rw [hres_eq] at hres'; cases hres'; rfl
  subst hrty'
  obtain ⟨ptyDef, hgp⟩ := getPolyTy?_of_resolvePoly? κ hres_eq
  have hplace_eq : stackPlace id ptr.addr = { ptr := ptr.widen none, aligned := true } := by
    cases ptr; dsimp only at hprov; subst hprov; rfl
  rw [ownValPlace_bot κ hres_eq hgp γt (stackPlace id ptr.addr), hplace_eq]
  imodintro; iexact Hval

/-! ## Section 3.1: Structured Terminators -/

/-- General `Return` rule in `LAstWP` consuming `AstRetToken` and all live local slots.
    Requires `ci.entryMask ⊆ F` (always holds by `CoPset.subseteq_refl` when `F = ci.entryMask`). -/
theorem last_return_general {ctx : AstFunCtx T GF pc sem} {ci : AstCallerInfo T ctx}
    {TermPost : TerminationInfo → IProp GF} {F : CoPset}
    {Post : MrValue → IProp GF}
    {deadRest : List MiniRust.LLBC.Statement} {post : LAstPost T GF}
    {st : AstState T ctx ci (.Return :: deadRest)}
    (hmask : ci.entryMask ⊆ F)
    (fr : StackFrame (BasicMem T))
    (hfr : st.th.stack.getLast? = some fr)
    (ret_local_ptr : ThinPointer (BasicProvenance Unit))
    (ret_val : MrValue) (ret_id : AllocId) (ret_sz : Size) (ret_al : Align)
    (rest_slots : List (LocalName × ThinPointer (BasicProvenance Unit)))
    (D : IProp GF)
    (hperm : List.Perm fr.locals.entries ((ctx.mfn.ret, ret_local_ptr) :: rest_slots))
    (hprov : ret_local_ptr.provenance = some (ret_id, ()))
    (hlay : ci.callee_ret_ty.layout? T = some (.Sized ret_sz ret_al))
    (hwf : ci.callee_ret_ty.Wf T pc.env.prog)
    (hDeref : D ⊢@{IProp GF}
      WPi (embedLangStep ci.tid (pc.env.checkValueDerefLang ret_val ci.callee_ret_ty).run) @>
        langH T (threadWP pc.env TermPost) NoErrPost; ⊤ {{ fun () => D }}) :
    D ∗
      stackSlotTok T ret_id .Stack ret_local_ptr.addr ret_sz ret_al ∗
      live_place_pts T pc.env { ptr := ret_local_ptr.widen none, aligned := true } (.own 1) ret_val ci.callee_ret_ty ∗
      listSep (live_local_slot_res T pc.env ctx.mfn) rest_slots ∗
      AstRetToken ctx ci TermPost Post ∗
      (D -∗ Post ret_val) ⊢@{IProp GF}
      LAstWP ctx ci TermPost F (.Return :: deadRest) post st := by
  iintro ⟨HD, Htok, Hret_pts, Hslots, HtokRet, Hpost_fn⟩
  unfold LAstWP
  iintro %Rf %tail %pos %outerExits _ #_ _
  have hfr_eq : pos.fr = fr := by
    have hstk := hfr
    rw [pos.hth_eq] at hstk
    simp at hstk
    exact hstk
  have hret_in : (ctx.mfn.ret, ret_local_ptr) ∈ pos.fr.locals.entries := by
    rw [hfr_eq]; exact hperm.mem_iff.mpr (List.mem_cons_self ..)
  have hget_ret : pos.fr.locals.get pos.fr.func.ret = some ret_local_ptr := by
    rw [pos.hfr_func]
    exact LLBC.IrisExt.specMap_get_of_sorted_mem pos.hfr_sorted hret_in
  obtain ⟨pref, suff, hentries⟩ := List.append_of_mem (by rw [← pos.hfr_func] at hret_in; exact hret_in)
  have hperm_rest : List.Perm rest_slots (pref ++ suff) := by
    have hperm_pos : List.Perm pos.fr.locals.entries ((pos.fr.func.ret, ret_local_ptr) :: rest_slots) := by
      rw [pos.hfr_func, hfr_eq]; exact hperm
    have h1 : List.Perm ((pos.fr.func.ret, ret_local_ptr) :: rest_slots)
        (pref ++ (pos.fr.func.ret, ret_local_ptr) :: suff) :=
      hperm_pos.symm.trans (by rw [hentries])
    exact (h1.trans List.perm_middle).cons_inv
  have hinv := astStmtsLower_return_inv pos.hreg pos.hret_none pos.hlower
  rcases hinv with ⟨fullSs, hpbb2, _, hdrop⟩
  have hpbb_eq : pos.pbb = { statements := fullSs, terminator := .Return, kind := pos.expectedKind } := by
    rw [pos.hpbb] at hpbb2; exact Option.some.inj hpbb2
  have hisDrop : isPolyDropTerm pos.pbb.terminator = false := by rw [hpbb_eq]; rfl
  have hdrop_pos : List.drop pos.stmtIdx pos.pbb.statements = [] := by rw [hpbb_eq]; exact hdrop
  obtain ⟨hblk, hlen, hti, _⟩ := astPos_block_end_standard pos hisDrop hdrop_pos
  rw [hpbb_eq] at hti
  have hret_ty : pos.fr.func.locals.get pos.fr.func.ret = some ci.callee_ret_ty := by
    rw [pos.hfr_func]; exact ci.hret_ty
  have hth_eq := pos.hth_eq
  conv => rhs; rw [hth_eq, List.append_assoc, List.singleton_append]
  iapply (lcfg_termInst_return_live ctx.hwide ctx.κ ci.γt ci.γf TermPost ci.tid
    outerExits ci.caller_fr pos.fr ci.callers ci.up pos.mbb ctx.tbl pos.mbb.terminator
    ci.nb ci.ub ci.caller_ret_ptr ret_local_ptr ci.callee_ret_ty ret_val pref suff D
    hblk hlen hti rfl pos.hfr_pop hret_ty hget_ret hentries hwf hDeref)
  isplitl [HD]; · iexact HD
  isplitl [Htok]
  · iexists ret_id, ret_sz, ret_al; isplitr; · (ipureintro; exact ⟨hprov, hlay⟩)
    iexact Htok
  isplitl [Hret_pts]; · iexact Hret_pts
  isplitl [Hslots]
  · rw [pos.hfr_func]
    iapply (listSep_perm (live_local_slot_res T pc.env ctx.mfn) hperm_rest).mp
    iexact Hslots
  iunfold AstRetToken at HtokRet
  icases HtokRet with ⟨Hcaller_uninit, Hcont⟩
  isplitl [Hcaller_uninit]; · iexact Hcaller_uninit
  iintro HD' Hpool Hcaller_pts
  ihave Hpost := Hpost_fn $$ HD'
  icases (NaPool_split hmask).mp $$ Hpool with ⟨Hpool_entry, _Hpool_rem⟩
  iapply Hcont $$ [] Hpost Hpool_entry Hcaller_pts
  ipureintro
  exact Thread.jumpToBlock_append_singleton ci.callers ci.caller_fr .Enabled ci.up ci.nb

/-- `Return` rule specialized for `noSafePtrs` return types (discharging `checkValueDerefLang`). -/
theorem last_return {ctx : AstFunCtx T GF pc sem} {ci : AstCallerInfo T ctx}
    {TermPost : TerminationInfo → IProp GF} {F : CoPset}
    {Post : MrValue → IProp GF}
    {deadRest : List MiniRust.LLBC.Statement} {post : LAstPost T GF}
    {st : AstState T ctx ci (.Return :: deadRest)}
    (hmask : ci.entryMask ⊆ F)
    (fr : StackFrame (BasicMem T))
    (hfr : st.th.stack.getLast? = some fr)
    (ret_local_ptr : ThinPointer (BasicProvenance Unit))
    (ret_val : MrValue) (ret_id : AllocId) (ret_sz : Size) (ret_al : Align)
    (rest_slots : List (LocalName × ThinPointer (BasicProvenance Unit)))
    (hperm : List.Perm fr.locals.entries ((ctx.mfn.ret, ret_local_ptr) :: rest_slots))
    (hprov : ret_local_ptr.provenance = some (ret_id, ()))
    (hlay : ci.callee_ret_ty.layout? T = some (.Sized ret_sz ret_al))
    (hwf : ci.callee_ret_ty.Wf T pc.env.prog)
    (hno : ci.callee_ret_ty.hasNoSafePtrs = true) :
    stackSlotTok T ret_id .Stack ret_local_ptr.addr ret_sz ret_al ∗
      live_place_pts T pc.env { ptr := ret_local_ptr.widen none, aligned := true } (.own 1) ret_val ci.callee_ret_ty ∗
      listSep (live_local_slot_res T pc.env ctx.mfn) rest_slots ∗
      AstRetToken ctx ci TermPost Post ∗
      Post ret_val ⊢@{IProp GF}
      LAstWP ctx ci TermPost F (.Return :: deadRest) post st := by
  iintro ⟨Htok, Hret_pts, Hslots, HtokRet, Hpost⟩
  icases ast_live_place_pts_extract_val_valid pc.env _ (.own 1) ret_val ci.callee_ret_ty $$ Hret_pts with ⟨Hret_pts', #Hv⟩
  have hDeref : val_valid T pc.env ret_val ci.callee_ret_ty ⊢
      WPi (embedLangStep ci.tid (pc.env.checkValueDerefLang ret_val ci.callee_ret_ty).run) @>
        langH T (threadWP pc.env TermPost) NoErrPost; ⊤ {{ fun () => val_valid T pc.env ret_val ci.callee_ret_ty }} := by
    iintro #Hv'
    ihave Hdf := iwp_checkValueDerefLang_of_noSafePtrs (threadWP pc.env TermPost) NoErrPost ci.tid (Ms := ⊤)
      pc.env ret_val ci.callee_ret_ty hno $$ Hv'
    iapply wpi_wand $$ Hdf; iintro %u _; cases u; iexact Hv'
  iapply (last_return_general hmask fr hfr ret_local_ptr ret_val ret_id ret_sz ret_al rest_slots
    (val_valid T pc.env ret_val ci.callee_ret_ty) hperm hprov hlay hwf hDeref)
  isplitr [Htok Hret_pts' Hslots HtokRet Hpost]; · iexact Hv
  isplitl [Htok]; · iexact Htok
  isplitl [Hret_pts']; · iexact Hret_pts'
  isplitl [Hslots]; · iexact Hslots
  isplitl [HtokRet]; · iexact HtokRet
  iintro _; iexact Hpost

/-- Entry-mask `Return` rule (`F = ci.entryMask`, `noSafePtrs` return type). -/
theorem last_return_entry {ctx : AstFunCtx T GF pc sem} {ci : AstCallerInfo T ctx}
    {TermPost : TerminationInfo → IProp GF}
    {Post : MrValue → IProp GF}
    {deadRest : List MiniRust.LLBC.Statement} {post : LAstPost T GF}
    {st : AstState T ctx ci (.Return :: deadRest)}
    (fr : StackFrame (BasicMem T))
    (hfr : st.th.stack.getLast? = some fr)
    (ret_local_ptr : ThinPointer (BasicProvenance Unit))
    (ret_val : MrValue) (ret_id : AllocId) (ret_sz : Size) (ret_al : Align)
    (rest_slots : List (LocalName × ThinPointer (BasicProvenance Unit)))
    (hperm : List.Perm fr.locals.entries ((ctx.mfn.ret, ret_local_ptr) :: rest_slots))
    (hprov : ret_local_ptr.provenance = some (ret_id, ()))
    (hlay : ci.callee_ret_ty.layout? T = some (.Sized ret_sz ret_al))
    (hwf : ci.callee_ret_ty.Wf T pc.env.prog)
    (hno : ci.callee_ret_ty.hasNoSafePtrs = true) :
    stackSlotTok T ret_id .Stack ret_local_ptr.addr ret_sz ret_al ∗
      live_place_pts T pc.env { ptr := ret_local_ptr.widen none, aligned := true } (.own 1) ret_val ci.callee_ret_ty ∗
      listSep (live_local_slot_res T pc.env ctx.mfn) rest_slots ∗
      AstRetToken ctx ci TermPost Post ∗
      Post ret_val ⊢@{IProp GF}
      LAstWP ctx ci TermPost ci.entryMask (.Return :: deadRest) post st :=
  last_return CoPset.subseteq_refl fr hfr ret_local_ptr ret_val ret_id ret_sz ret_al
    rest_slots hperm hprov hlay hwf hno

/-- `Return` rule specialized for 0-remaining-slot unit-returning functions (e.g. `main()`). -/
theorem last_return_unit {ctx : AstFunCtx T GF pc sem} {ci : AstCallerInfo T ctx}
    {TermPost : TerminationInfo → IProp GF} {F : CoPset}
    {Post : MrValue → IProp GF}
    {deadRest : List MiniRust.LLBC.Statement} {post : LAstPost T GF}
    {st : AstState T ctx ci (.Return :: deadRest)}
    (hmask : ci.entryMask ⊆ F)
    (fr : StackFrame (BasicMem T))
    (hfr : st.th.stack.getLast? = some fr)
    (ret_local_ptr : ThinPointer (BasicProvenance Unit))
    (ret_id : AllocId) (ret_sz : Size) (ret_al : Align)
    (hret_unit : ci.callee_ret_ty = MiniRust.unitTy)
    (hperm : List.Perm fr.locals.entries ((ctx.mfn.ret, ret_local_ptr) :: []))
    (hprov : ret_local_ptr.provenance = some (ret_id, ()))
    (hlay : MiniRust.unitTy.layout? T = some (.Sized ret_sz ret_al))
    (hwf : MiniRust.unitTy.Wf T pc.env.prog) :
    stackSlotTok T ret_id .Stack ret_local_ptr.addr ret_sz ret_al ∗
      live_place_pts T pc.env { ptr := ret_local_ptr.widen none, aligned := true } (.own 1) unitValue MiniRust.unitTy ∗
      AstRetToken ctx ci TermPost Post ∗
      Post unitValue ⊢@{IProp GF}
      LAstWP ctx ci TermPost F (.Return :: deadRest) post st := by
  iintro ⟨Htok, Hunit_pts, HtokRet, Hpost⟩
  rw [← hret_unit] at hlay hwf
  iapply (last_return hmask fr hfr ret_local_ptr unitValue ret_id ret_sz ret_al [] hperm hprov hlay hwf
    (by rw [hret_unit]; unfold MiniRust.unitTy Ty.hasNoSafePtrs Ty.hasNoSafePtrsFields; rfl))
  isplitl [Htok]; · iexact Htok
  isplitl [Hunit_pts]; · rw [hret_unit]; iexact Hunit_pts
  isplitr [HtokRet Hpost]; · simp only [listSep]; iempintro
  iframe HtokRet Hpost

/-- `Break d` rule in `LAstWP`: jumps to `exits.brk[d]?` and invokes `post.brk d`
    with `Thread.SameRuntime st.th th'` and `AstThreadAtEntry ctx ci th'`. -/
theorem last_break {ctx : AstFunCtx T GF pc sem} {ci : AstCallerInfo T ctx}
    {TermPost : TerminationInfo → IProp GF} {F : CoPset}
    {d : Nat} {deadRest : List MiniRust.LLBC.Statement} {post : LAstPost T GF}
    {st : AstState T ctx ci (.Break d :: deadRest)}
    (P : IProp GF)
    (hstep : P ⊢@{IProp GF}
      ∀ th', ⌜Thread.SameRuntime st.th th' ∧ AstThreadAtEntry ctx ci th'⌝ -∗ post.brk d th') :
    P ⊢@{IProp GF} LAstWP ctx ci TermPost F (.Break d :: deadRest) post st := by
  iintro HP
  unfold LAstWP
  iintro %Rf %tail %pos %outerExits HRf #HExits _
  have hinv := astStmtsLower_break_inv pos.hlower
  rcases hinv with ⟨target, fullSs, _, hbrk_get, hpbb2, _, hdrop⟩
  have hpbb_eq : pos.pbb = { statements := fullSs, terminator := .Goto target, kind := pos.expectedKind } := by
    rw [pos.hpbb] at hpbb2; exact Option.some.inj hpbb2
  have hisDrop : isPolyDropTerm pos.pbb.terminator = false := by rw [hpbb_eq]; rfl
  have hdrop_pos : List.drop pos.stmtIdx pos.pbb.statements = [] := by rw [hpbb_eq]; exact hdrop
  obtain ⟨hblk, hlen, hti, _⟩ := astPos_block_end_standard pos hisDrop hdrop_pos
  rw [hpbb_eq] at hti
  have hmterm : pos.mbb.terminator = .Goto ⟨mkName target⟩ := termInst_goto_eq hti
  let th' : Thread (BasicMem T) :=
    { stack := ci.callers ++ [ci.caller_fr] ++ [pos.fr.jumpToBlock ⟨mkName target⟩],
      state := .Enabled, unwind_payloads := ci.up }
  have hjmp : st.th.jumpToBlock ⟨mkName target⟩ = .ret th' := by
    rw [pos.hth_eq]
    exact Thread.jumpToBlock_append_singleton (ci.callers ++ [ci.caller_fr]) pos.fr .Enabled ci.up ⟨mkName target⟩
  have hsame : Thread.SameRuntime st.th th' := AstThreadAtEntry.toSameRuntime pos ⟨mkName target⟩ hjmp
  have hat : AstThreadAtEntry ctx ci th' := AstThreadAtEntry.of_pos_jumpToBlock pos ⟨mkName target⟩ hjmp
  have hcur' : th'.curBlock? = some ⟨mkName target⟩ :=
    Thread.curBlock?_append_singleton (ci.callers ++ [ci.caller_fr]) (pos.fr.jumpToBlock ⟨mkName target⟩)
      .Enabled ci.up
  have hth_eq := pos.hth_eq
  conv => rhs; rw [hth_eq]
  iapply (lcfg_goto ctx.κ ci.γt ci.γf TermPost ci.tid outerExits (ci.callers ++ [ci.caller_fr]) pos.fr ci.up
    pos.mbb ⟨mkName target⟩ hblk hlen hmterm)
  inext
  iapply (LCfgWP_exit ctx.κ ci.γt ci.γf TermPost ci.tid outerExits ⟨mkName target⟩ th')
  isplitr; · ipureintro; exact hcur'
  ihave Hp := hstep $$ HP %th'
  iunfold AstExitsMatch at HExits
  icases HExits with ⟨_, _, HbrkExits, _⟩
  iapply HbrkExits $$ [] [HRf Hp]
  · ipureintro; exact ⟨hbrk_get, hcur'⟩
  · isplitl [HRf]; · iexact HRf
    iapply Hp; ipureintro; exact ⟨hsame, hat⟩

/-- `Continue d` rule in `LAstWP`: jumps to `exits.cont[d]?` and invokes `post.cont d`
    with `Thread.SameRuntime st.th th'` and `AstThreadAtEntry ctx ci th'`. -/
theorem last_continue {ctx : AstFunCtx T GF pc sem} {ci : AstCallerInfo T ctx}
    {TermPost : TerminationInfo → IProp GF} {F : CoPset}
    {d : Nat} {deadRest : List MiniRust.LLBC.Statement} {post : LAstPost T GF}
    {st : AstState T ctx ci (.Continue d :: deadRest)}
    (P : IProp GF)
    (hstep : P ⊢@{IProp GF}
      ∀ th', ⌜Thread.SameRuntime st.th th' ∧ AstThreadAtEntry ctx ci th'⌝ -∗ post.cont d th') :
    P ⊢@{IProp GF} LAstWP ctx ci TermPost F (.Continue d :: deadRest) post st := by
  iintro HP
  unfold LAstWP
  iintro %Rf %tail %pos %outerExits HRf #HExits _
  have hinv := astStmtsLower_continue_inv pos.hlower
  rcases hinv with ⟨target, fullSs, hcont_get, hpbb2, _, hdrop⟩
  have hpbb_eq : pos.pbb = { statements := fullSs, terminator := .Goto target, kind := pos.expectedKind } := by
    rw [pos.hpbb] at hpbb2; exact Option.some.inj hpbb2
  have hisDrop : isPolyDropTerm pos.pbb.terminator = false := by rw [hpbb_eq]; rfl
  have hdrop_pos : List.drop pos.stmtIdx pos.pbb.statements = [] := by rw [hpbb_eq]; exact hdrop
  obtain ⟨hblk, hlen, hti, _⟩ := astPos_block_end_standard pos hisDrop hdrop_pos
  rw [hpbb_eq] at hti
  have hmterm : pos.mbb.terminator = .Goto ⟨mkName target⟩ := termInst_goto_eq hti
  let th' : Thread (BasicMem T) :=
    { stack := ci.callers ++ [ci.caller_fr] ++ [pos.fr.jumpToBlock ⟨mkName target⟩],
      state := .Enabled, unwind_payloads := ci.up }
  have hjmp : st.th.jumpToBlock ⟨mkName target⟩ = .ret th' := by
    rw [pos.hth_eq]
    exact Thread.jumpToBlock_append_singleton (ci.callers ++ [ci.caller_fr]) pos.fr .Enabled ci.up ⟨mkName target⟩
  have hsame : Thread.SameRuntime st.th th' := AstThreadAtEntry.toSameRuntime pos ⟨mkName target⟩ hjmp
  have hat : AstThreadAtEntry ctx ci th' := AstThreadAtEntry.of_pos_jumpToBlock pos ⟨mkName target⟩ hjmp
  have hcur' : th'.curBlock? = some ⟨mkName target⟩ :=
    Thread.curBlock?_append_singleton (ci.callers ++ [ci.caller_fr]) (pos.fr.jumpToBlock ⟨mkName target⟩)
      .Enabled ci.up
  have hth_eq := pos.hth_eq
  conv => rhs; rw [hth_eq]
  iapply (lcfg_goto ctx.κ ci.γt ci.γf TermPost ci.tid outerExits (ci.callers ++ [ci.caller_fr]) pos.fr ci.up
    pos.mbb ⟨mkName target⟩ hblk hlen hmterm)
  inext
  iapply (LCfgWP_exit ctx.κ ci.γt ci.γf TermPost ci.tid outerExits ⟨mkName target⟩ th')
  isplitr; · ipureintro; exact hcur'
  ihave Hp := hstep $$ HP %th'
  iunfold AstExitsMatch at HExits
  icases HExits with ⟨_, _, _, HcontExits⟩
  iapply HcontExits $$ [] [HRf Hp]
  · ipureintro; exact ⟨hcont_get, hcur'⟩
  · isplitl [HRf]; · iexact HRf
    iapply Hp; ipureintro; exact ⟨hsame, hat⟩

/-- Later-guarded `Continue d` rule in `LAstWP` (consumes one `▷` step from `Goto`),
    matching the guarded back-edge `cont` in `last_loop_loeb` and `last_loop`. -/
theorem last_continue_later {ctx : AstFunCtx T GF pc sem} {ci : AstCallerInfo T ctx}
    {TermPost : TerminationInfo → IProp GF} {F : CoPset}
    {d : Nat} {deadRest : List MiniRust.LLBC.Statement} {post : LAstPost T GF}
    {st : AstState T ctx ci (.Continue d :: deadRest)}
    (P : IProp GF)
    (hstep : P ⊢@{IProp GF}
      ▷ ∀ th', ⌜Thread.SameRuntime st.th th' ∧ AstThreadAtEntry ctx ci th'⌝ -∗ post.cont d th') :
    P ⊢@{IProp GF} LAstWP ctx ci TermPost F (.Continue d :: deadRest) post st := by
  iintro HP
  unfold LAstWP
  iintro %Rf %tail %pos %outerExits HRf #HExits _
  have hinv := astStmtsLower_continue_inv pos.hlower
  rcases hinv with ⟨target, fullSs, hcont_get, hpbb2, _, hdrop⟩
  have hpbb_eq : pos.pbb = { statements := fullSs, terminator := .Goto target, kind := pos.expectedKind } := by
    rw [pos.hpbb] at hpbb2; exact Option.some.inj hpbb2
  have hisDrop : isPolyDropTerm pos.pbb.terminator = false := by rw [hpbb_eq]; rfl
  have hdrop_pos : List.drop pos.stmtIdx pos.pbb.statements = [] := by rw [hpbb_eq]; exact hdrop
  obtain ⟨hblk, hlen, hti, _⟩ := astPos_block_end_standard pos hisDrop hdrop_pos
  rw [hpbb_eq] at hti
  have hmterm : pos.mbb.terminator = .Goto ⟨mkName target⟩ := termInst_goto_eq hti
  let th' : Thread (BasicMem T) :=
    { stack := ci.callers ++ [ci.caller_fr] ++ [pos.fr.jumpToBlock ⟨mkName target⟩],
      state := .Enabled, unwind_payloads := ci.up }
  have hjmp : st.th.jumpToBlock ⟨mkName target⟩ = .ret th' := by
    rw [pos.hth_eq]
    exact Thread.jumpToBlock_append_singleton (ci.callers ++ [ci.caller_fr]) pos.fr .Enabled ci.up ⟨mkName target⟩
  have hsame : Thread.SameRuntime st.th th' := AstThreadAtEntry.toSameRuntime pos ⟨mkName target⟩ hjmp
  have hat : AstThreadAtEntry ctx ci th' := AstThreadAtEntry.of_pos_jumpToBlock pos ⟨mkName target⟩ hjmp
  have hcur' : th'.curBlock? = some ⟨mkName target⟩ :=
    Thread.curBlock?_append_singleton (ci.callers ++ [ci.caller_fr]) (pos.fr.jumpToBlock ⟨mkName target⟩)
      .Enabled ci.up
  ihave Hp := hstep $$ HP
  have hth_eq := pos.hth_eq
  conv => rhs; rw [hth_eq]
  iapply (lcfg_goto ctx.κ ci.γt ci.γf TermPost ci.tid outerExits (ci.callers ++ [ci.caller_fr]) pos.fr ci.up
    pos.mbb ⟨mkName target⟩ hblk hlen hmterm)
  inext
  iapply (LCfgWP_exit ctx.κ ci.γt ci.γf TermPost ci.tid outerExits ⟨mkName target⟩ th')
  isplitr; · ipureintro; exact hcur'
  iunfold AstExitsMatch at HExits
  icases HExits with ⟨_, _, _, HcontExits⟩
  iapply HcontExits $$ [] [HRf Hp]
  · ipureintro; exact ⟨hcont_get, hcur'⟩
  · isplitl [HRf]; · iexact HRf
    iapply Hp; ipureintro; exact ⟨hsame, hat⟩

/-- `UndefinedBehavior` rule in `LAstWP`: closed by proving `False`. -/
theorem last_unreachable {ctx : AstFunCtx T GF pc sem} {ci : AstCallerInfo T ctx}
    {TermPost : TerminationInfo → IProp GF} {F : CoPset}
    {deadRest : List MiniRust.LLBC.Statement} {post : LAstPost T GF}
    {st : AstState T ctx ci (.UndefinedBehavior :: deadRest)} :
    iprop(False) ⊢@{IProp GF}
      LAstWP ctx ci TermPost F (.UndefinedBehavior :: deadRest) post st := by
  iintro HF
  unfold LAstWP
  iintro %Rf %tail %pos %outerExits _ #_ _
  have hinv := astStmtsLower_unreachable_inv pos.hlower
  rcases hinv with ⟨fullSs, hpbb2, _, hdrop⟩
  have hpbb_eq : pos.pbb = { statements := fullSs, terminator := .Unreachable, kind := pos.expectedKind } := by
    rw [pos.hpbb] at hpbb2; exact Option.some.inj hpbb2
  have hisDrop : isPolyDropTerm pos.pbb.terminator = false := by rw [hpbb_eq]; rfl
  have hdrop_pos : List.drop pos.stmtIdx pos.pbb.statements = [] := by rw [hpbb_eq]; exact hdrop
  obtain ⟨hblk, hlen, hti, _⟩ := astPos_block_end_standard pos hisDrop hdrop_pos
  rw [hpbb_eq] at hti
  have hth_eq := pos.hth_eq
  conv => rhs; rw [hth_eq]
  iapply (lcfg_termInst_unreachable ctx.κ ci.γt ci.γf TermPost ci.tid outerExits
    (ci.callers ++ [ci.caller_fr]) pos.fr ci.up pos.mbb ctx.tbl pos.mbb.terminator
    hblk hlen hti rfl)
  iexact HF

private theorem termInst_abort0_eq {T' : Type} [Target T'] {bundle : PolyBundle} {prog : Program}
    {tbl : MonoTables} {env : MonoEnv} {mt : Terminator}
    (ht : TermInst T' bundle prog tbl env
      (PolyTerminator.Intrinsic PolyIntrinsicOp.Abort [] (PolyPlaceExpr.Local 0) none) mt) :
    mt = Terminator.Intrinsic IntrinsicOp.Abort [] (.Local { raw := mkName 0 }) none := by
  cases ht with
  | intrinsic _ _ _ _ _ _ ha hr =>
    cases ha
    cases hr
    rfl

private theorem lplace_localName_ast (κ : InstCtx T GF pc sem) (γt : LLBCThreadId) (γf : GName)
    (SpawnOblig : ThreadId → Thread (BasicMem T) → IProp GF) (TermPost : TerminationInfo → IProp GF)
    (tid : ThreadId) {F : CoPset}
    (callers : SpecList (StackFrame (BasicMem T))) (fr : StackFrame (BasicMem T))
    (up : SpecList (ThinPointer (BasicProvenance Unit)))
    (loc : LocalName) (ty : Ty) (ptr : ThinPointer (BasicProvenance Unit))
    (Φ : MrPlace → Ty → IProp GF)
    (hfty : fr.func.locals.get loc = some ty) (hget : fr.locals.get loc = some ptr) :
    Φ { ptr := ptr.widen none, aligned := true } ty ⊢@{IProp GF} LPlaceWP κ γt γf SpawnOblig TermPost tid ⊤ F F
      { stack := callers ++ [fr], state := .Enabled, unwind_payloads := up }
      (.Local loc) Φ := by
  unfold LPlaceWP
  iintro HΦ Hframe Hpool
  have hcur : ({ stack := callers ++ [fr], state := .Enabled, unwind_payloads := up } :
      Thread (BasicMem T)).curFrame = .ret fr := by
    simp [Thread.curFrame, SpecList.last, Option.unwrapM]; rfl
  ihave Hwp := iwp_evalPlace_local SpawnOblig TermPost tid (Ms := ⊤)
    { stack := callers ++ [fr], state := .Enabled, unwind_payloads := up }
    pc.env loc fr ty ptr hcur hfty hget
  ihave Hwp' := Hwp $$ []
  · itrivial
  iapply wpi_wand $$ Hwp'
  iintro %res %hres
  subst hres
  isplitr; · ipureintro; rfl
  iframe Hframe Hpool HΦ

private theorem lcfg_abort_poly_terminator
    {ctx : AstFunCtx T GF pc sem} {ci : AstCallerInfo T ctx}
    {TermPost : TerminationInfo → IProp GF} {F : CoPset}
    {outerExits : BbName → Thread (BasicMem T) → IProp GF}
    {th : Thread (BasicMem T)} {stmts : List MiniRust.LLBC.Statement}
    (pos : AstPos T ctx ci th stmts)
    {fullSs : List PolyStatement}
    (hpbb_eq : pos.pbb = PolyBasicBlock.mk fullSs
      (PolyTerminator.Intrinsic PolyIntrinsicOp.Abort [] (PolyPlaceExpr.Local 0) none) pos.expectedKind)
    (hdrop : List.drop pos.stmtIdx fullSs = [])
    {ret_ptr : ThinPointer (BasicProvenance Unit)}
    (hget0 : pos.fr.locals.get { raw := mkName 0 } = some ret_ptr) :
    ▷ TermPost .Abort ⊢@{IProp GF} LCfgWP ctx.κ ci.γt ci.γf TermPost ci.tid F outerExits th := by
  have hisDrop : isPolyDropTerm pos.pbb.terminator = false := by rw [hpbb_eq]; rfl
  have hdrop_pos : List.drop pos.stmtIdx pos.pbb.statements = [] := by rw [hpbb_eq]; exact hdrop
  obtain ⟨hblk, hlen, hti, _⟩ := astPos_block_end_standard pos hisDrop hdrop_pos
  rw [hpbb_eq] at hti
  have hblk_term : pos.mbb.terminator =
      Terminator.Intrinsic IntrinsicOp.Abort [] (.Local { raw := mkName 0 }) none :=
    termInst_abort0_eq hti
  obtain ⟨_, _, _, hret, _⟩ := astFunLowered_extract ctx.hlower ctx.hsb
  have hret_zero : ctx.mfn.ret = { raw := mkName 0 } := by
    rw [ctx.hinst.ret_eq, hret]
  have hfty0 : pos.fr.func.locals.get { raw := mkName 0 } = some ci.callee_ret_ty := by
    rw [pos.hfr_func, ← hret_zero]; exact ci.hret_ty
  have hth_eq := pos.hth_eq
  conv => rhs; rw [hth_eq]
  iintro Hpost
  iapply (lcfg_abort ctx.κ ci.γt ci.γf TermPost ci.tid (F₁ := F) (F₂ := F) (F₃ := F)
    outerExits (ci.callers ++ [ci.caller_fr]) pos.fr ci.up pos.mbb [] (.Local { raw := mkName 0 }) none
    hblk hlen hblk_term)
  inext
  iapply (lplace_localName_ast ctx.κ ci.γt ci.γf (threadWP pc.env TermPost) NoErrPost ci.tid
    (ci.callers ++ [ci.caller_fr]) pos.fr ci.up { raw := mkName 0 } ci.callee_ret_ty ret_ptr _ hfty0 hget0)
  ihave Hnil := LValTypedListWP_nil ctx.κ ci.γt ci.γf (threadWP pc.env TermPost) NoErrPost ci.tid
    (E := ⊤) (F := F)
    { stack := ci.callers ++ [ci.caller_fr] ++ [pos.fr], state := .Enabled, unwind_payloads := ci.up }
    $$ []
  · itrivial
  iapply (LValTypedListWP_wand ctx.κ ci.γt ci.γf (threadWP pc.env TermPost) NoErrPost ci.tid) $$
    [Hpost] Hnil
  iintro %_ %_; iexact Hpost

/-- `Panic` rule in `LAstWP` (terminates via `TermPost .Abort`). -/
theorem last_panic {ctx : AstFunCtx T GF pc sem} {ci : AstCallerInfo T ctx}
    {TermPost : TerminationInfo → IProp GF} {F : CoPset}
    {call : MiniRust.LLBC.Call} {onUnwind : MiniRust.LLBC.Block}
    {deadRest : List MiniRust.LLBC.Statement} {post : LAstPost T GF}
    {st : AstState T ctx ci (.Panic call onUnwind :: deadRest)}
    {fr : StackFrame (BasicMem T)}
    (hfr : st.th.stack.getLast? = some fr)
    {ret_ptr : ThinPointer (BasicProvenance Unit)}
    (hget0 : fr.locals.get { raw := mkName 0 } = some ret_ptr) :
    ▷ TermPost .Abort ⊢@{IProp GF}
      LAstWP ctx ci TermPost F (.Panic call onUnwind :: deadRest) post st := by
  iintro Hpost
  unfold LAstWP
  iintro %Rf %tail %pos %outerExits _ #_ _
  have hfr_eq : pos.fr = fr := by
    have hstk := hfr
    rw [pos.hth_eq] at hstk
    simp at hstk
    exact hstk
  have hget0' : pos.fr.locals.get { raw := mkName 0 } = some ret_ptr := by rw [hfr_eq]; exact hget0
  rcases astStmtsLower_panic_inv pos.hlower with ⟨fullSs, hpbb2, _, hdrop⟩
  have hpbb_eq : pos.pbb = PolyBasicBlock.mk fullSs
      (PolyTerminator.Intrinsic PolyIntrinsicOp.Abort [] (PolyPlaceExpr.Local 0) none) pos.expectedKind := by
    rw [pos.hpbb] at hpbb2; exact Option.some.inj hpbb2
  iapply (lcfg_abort_poly_terminator pos hpbb_eq hdrop hget0')
  iexact Hpost

/-- `UnwindResume` rule in `LAstWP` (terminates via `TermPost .Abort`). -/
theorem last_unwindResume {ctx : AstFunCtx T GF pc sem} {ci : AstCallerInfo T ctx}
    {TermPost : TerminationInfo → IProp GF} {F : CoPset}
    {deadRest : List MiniRust.LLBC.Statement} {post : LAstPost T GF}
    {st : AstState T ctx ci (.UnwindResume :: deadRest)}
    {fr : StackFrame (BasicMem T)}
    (hfr : st.th.stack.getLast? = some fr)
    {ret_ptr : ThinPointer (BasicProvenance Unit)}
    (hget0 : fr.locals.get { raw := mkName 0 } = some ret_ptr) :
    ▷ TermPost .Abort ⊢@{IProp GF}
      LAstWP ctx ci TermPost F (.UnwindResume :: deadRest) post st := by
  iintro Hpost
  unfold LAstWP
  iintro %Rf %tail %pos %outerExits _ #_ _
  have hfr_eq : pos.fr = fr := by
    have hstk := hfr
    rw [pos.hth_eq] at hstk
    simp at hstk
    exact hstk
  have hget0' : pos.fr.locals.get { raw := mkName 0 } = some ret_ptr := by rw [hfr_eq]; exact hget0
  rcases astStmtsLower_unwindResume_inv pos.hreg pos.hlower with ⟨fullSs, hpbb2, _, hdrop⟩
  have hpbb_eq : pos.pbb = PolyBasicBlock.mk fullSs
      (PolyTerminator.Intrinsic PolyIntrinsicOp.Abort [] (PolyPlaceExpr.Local 0) none) pos.expectedKind := by
    rw [pos.hpbb] at hpbb2; exact Option.some.inj hpbb2
  iapply (lcfg_abort_poly_terminator pos hpbb_eq hdrop hget0')
  iexact Hpost

/-- `UnwindTerminate` rule in `LAstWP` (terminates via `TermPost .Abort`). -/
theorem last_unwindTerminate {ctx : AstFunCtx T GF pc sem} {ci : AstCallerInfo T ctx}
    {TermPost : TerminationInfo → IProp GF} {F : CoPset}
    {funId : MiniRust.LLBC.FunDeclId}
    {deadRest : List MiniRust.LLBC.Statement} {post : LAstPost T GF}
    {st : AstState T ctx ci (.UnwindTerminate funId :: deadRest)}
    {fr : StackFrame (BasicMem T)}
    (hfr : st.th.stack.getLast? = some fr)
    {ret_ptr : ThinPointer (BasicProvenance Unit)}
    (hget0 : fr.locals.get { raw := mkName 0 } = some ret_ptr) :
    ▷ TermPost .Abort ⊢@{IProp GF}
      LAstWP ctx ci TermPost F (.UnwindTerminate funId :: deadRest) post st := by
  iintro Hpost
  unfold LAstWP
  iintro %Rf %tail %pos %outerExits _ #_ _
  have hfr_eq : pos.fr = fr := by
    have hstk := hfr
    rw [pos.hth_eq] at hstk
    simp at hstk
    exact hstk
  have hget0' : pos.fr.locals.get { raw := mkName 0 } = some ret_ptr := by rw [hfr_eq]; exact hget0
  rcases astStmtsLower_unwindTerminate_inv pos.hlower with ⟨fullSs, hpbb2, _, hdrop⟩
  have hpbb_eq : pos.pbb = PolyBasicBlock.mk fullSs
      (PolyTerminator.Intrinsic PolyIntrinsicOp.Abort [] (PolyPlaceExpr.Local 0) none) pos.expectedKind := by
    rw [pos.hpbb] at hpbb2; exact Option.some.inj hpbb2
  iapply (lcfg_abort_poly_terminator pos hpbb_eq hdrop hget0')
  iexact Hpost

/-! ## Section 3.2: Assertions (`Assert`) -/

private theorem termInst_switch_inv {T' : Type} [Target T'] {bundle : PolyBundle} {prog : Program}
    {tbl : MonoTables} {env : MonoEnv} {pVal : PolyValueExpr} {pCases : List (Int × Nat)}
    {pFb : Nat} {mt : Terminator}
    (ht : TermInst T' bundle prog tbl env (.Switch pVal pCases pFb) mt) :
    ∃ mVal,
      ValueInst T' bundle prog tbl env pVal mVal ∧
      mt = .Switch mVal
        (pCases.foldl (fun (m : SpecMap Int BbName) (p : Int × Nat) => (m.insert p.1 ⟨mkName p.2⟩).2)
          SpecMap.empty)
        ⟨mkName pFb⟩ := by
  cases ht with
  | switch _ _ _ mVal _ hvi hm =>
    refine ⟨mVal, hvi, ?_⟩
    rw [hm]

private theorem lval_cast_transmute_bool_to_u8_u8ty
    (κ : InstCtx T GF pc sem) (γt : LLBCThreadId) (γf : GName)
    (SpawnOblig : ThreadId → Thread (BasicMem T) → IProp GF)
    (TermPost : TerminationInfo → IProp GF) (tid : ThreadId) {E F₁ F₂ : CoPset}
    (self : Thread (BasicMem T)) (e : ValueExpr) (Φ : MrValue → Ty → IProp GF) :
    LValWP κ γt γf SpawnOblig NoErrPost tid E F₁ F₂ self e
      (fun v ty => iprop(∃ b : Bool, ⌜v = .Bool b ∧ ty = .Bool⌝ ∗ Φ (.Int (if b then 1 else 0)) (.Int astU8IntTy))) ⊢@{IProp GF}
    LValWP κ γt γf SpawnOblig TermPost tid E F₁ F₂ self (.UnOp (.Cast (.Transmute (.Int astU8IntTy))) e) Φ := by
  have hu8 : (astU8IntTy : IntType) = { signed := .Unsigned, size := Size.fromBytesConst 1 } := rfl
  rw [hu8]
  exact lval_cast_transmute_bool_to_u8 κ γt γf SpawnOblig TermPost tid self e Φ _ BI.entails_refl

/-- Structured `Assert` rule in `LAstWP`: prove the boolean condition evaluates to
    `b = data.expected`, then continue cleanly into `rest` with `Thread.SameRuntime st.th st'.th`. -/
theorem last_assert {ctx : AstFunCtx T GF pc sem} {ci : AstCallerInfo T ctx}
    {TermPost : TerminationInfo → IProp GF} {F : CoPset}
    {data : MiniRust.LLBC.AssertData} {onUnwind : MiniRust.LLBC.Block}
    {rest : List MiniRust.LLBC.Statement} {post : LAstPost T GF}
    {st : AstState T ctx ci (.Assert data onUnwind :: rest)}
    (P : IProp GF)
    (hstep : P ⊢@{IProp GF}
      ∀ (mCond : PolyValueExpr) (mmCond : ValueExpr),
        ⌜OperandLowers ctx.krate ctx.ptrSize pc.bundle data.cond mCond ∧
          ValueInst T pc.bundle pc.env.prog ctx.tbl ctx.κ.monoEnv mCond mmCond⌝ -∗
        LValWP ctx.κ ci.γt ci.γf (threadWP pc.env TermPost) NoErrPost ci.tid ⊤ F F st.th mmCond
          (fun v ty => iprop(∃ b : Bool,
            ⌜v = .Bool b ∧ ty = .Bool ∧ b = data.expected⌝ ∗
            (∀ st' : AstState T ctx ci rest, ⌜Thread.SameRuntime st.th st'.th⌝ -∗
              LAstWP ctx ci TermPost F rest post st')))) :
    ▷ P ⊢@{IProp GF}
      LAstWP ctx ci TermPost F (.Assert data onUnwind :: rest) post st := by
  iintro HP
  unfold LAstWP
  iintro %Rf %tail %pos %outerExits HRf #HExits Hcont
  rcases astStmtsLower_assert_inv pos.hlower with
    ⟨abortBb, nextOut, fullSs, u8Id, mCond, hpbb2, _, hdrop, _, hCondLow, hu8, _habort, hrest⟩
  have hpbb_eq : pos.pbb = {
      statements := fullSs,
      terminator := .Switch (.UnOp (.Cast (.Transmute u8Id)) mCond)
        [(if data.expected then 1 else 0, nextOut)] abortBb,
      kind := pos.expectedKind } := by
    rw [pos.hpbb] at hpbb2; exact Option.some.inj hpbb2
  have hisDrop : isPolyDropTerm pos.pbb.terminator = false := by rw [hpbb_eq]; rfl
  have hdrop_pos : List.drop pos.stmtIdx pos.pbb.statements = [] := by rw [hpbb_eq]; exact hdrop
  obtain ⟨hblk, hlen, hti, _⟩ := astPos_block_end_standard pos hisDrop hdrop_pos
  rw [hpbb_eq] at hti
  obtain ⟨mVal, hmVal_inst, hmterm⟩ := termInst_switch_inv hti
  obtain ⟨mmCond, hmmCond_inst, hmVal_eq⟩ :=
    valueInst_transmute_int_inv T pc.bundle pc.env.prog ctx.tbl ctx.κ.monoEnv u8Id astU8IntTy
      mCond mVal hu8 hmVal_inst
  rw [hmVal_eq] at hmterm
  have hpbb_next_ex := astStmtsLower_lookupBlock? pos.hnormal_blk hrest
  rcases hpbb_next_ex with ⟨pbb_next, hpbb_next⟩
  have hth_eq := pos.hth_eq
  let TailCont : IProp GF := iprop(
    ∀ (th' : Thread (BasicMem T)) (pos' : AstPos T ctx ci th' tail),
      ⌜pos'.exits = pos.exits ∧ pos'.inCleanup = pos.inCleanup ∧ pos'.canReturn = pos.canReturn ∧
        pos'.expectedKind = pos.expectedKind ∧ pos'.disabledBrks = pos.disabledBrks⌝ -∗
      Rf -∗ post.normal th' -∗ LCfgWP ctx.κ ci.γt ci.γf TermPost ci.tid F outerExits th')
  conv => rhs; rw [hth_eq]
  iapply (lcfg_switch_val ctx.κ ci.γt ci.γf TermPost ci.tid outerExits
    (ci.callers ++ [ci.caller_fr]) pos.fr ci.up pos.mbb
    (.UnOp (.Cast (.Transmute (.Int astU8IntTy))) mmCond)
    (List.foldl (fun (m : SpecMap Int BbName) (p : Int × Nat) => (m.insert p.1 ⟨mkName p.2⟩).2)
      SpecMap.empty [(if data.expected then 1 else 0, nextOut)])
    ⟨mkName abortBb⟩ hblk hlen hmterm
    iprop(P ∗ Rf ∗ TailCont ∗ □ AstExitsMatch pos.exits (LAstPost.frameL Rf post) outerExits))
  · iintro ⟨HP', HRf', Hcont', #HExits'⟩
    iapply (lval_cast_transmute_bool_to_u8_u8ty ctx.κ ci.γt ci.γf (threadWP pc.env TermPost) NoErrPost
      ci.tid { stack := ci.callers ++ [ci.caller_fr] ++ [pos.fr], state := .Enabled, unwind_payloads := ci.up }
      mmCond)
    ihave Hval := hstep $$ HP' %mCond %mmCond []
    · ipureintro; exact ⟨hCondLow, hmmCond_inst⟩
    rw [← hth_eq]
    iapply (LValWP_wand ctx.κ ci.γt ci.γf (threadWP pc.env TermPost) NoErrPost ci.tid) $$
      [HRf' Hcont'] Hval
    · iintro %v %ty ⟨%b, %⟨hv_eq, hty_eq, hb_eq⟩, Hrest_wp⟩
      iexists b
      isplitr; · ipureintro; exact ⟨hv_eq, hty_eq⟩
      let th' : Thread (BasicMem T) :=
        { stack := ci.callers ++ [ci.caller_fr] ++ [pos.fr.jumpToBlock ⟨mkName nextOut⟩],
          state := .Enabled, unwind_payloads := ci.up }
      have hjmp_raw :
          ({ stack := ci.callers ++ [ci.caller_fr] ++ [pos.fr], state := .Enabled, unwind_payloads := ci.up } :
            Thread (BasicMem T)).jumpToBlock ⟨mkName nextOut⟩ = .ret th' :=
        Thread.jumpToBlock_append_singleton (ci.callers ++ [ci.caller_fr]) pos.fr .Enabled ci.up ⟨mkName nextOut⟩
      have hjmp_st : st.th.jumpToBlock ⟨mkName nextOut⟩ = .ret th' := by
        conv => lhs; rw [hth_eq]
        exact hjmp_raw
      have hsame : Thread.SameRuntime st.th th' := AstThreadAtEntry.toSameRuntime pos ⟨mkName nextOut⟩ hjmp_st
      have hcmap : ((List.foldl (fun (m : SpecMap Int BbName) (p : Int × Nat) => (m.insert p.1 ⟨mkName p.2⟩).2)
          SpecMap.empty [(if data.expected then 1 else 0, nextOut)]).get (if b then 1 else 0)).getD ⟨mkName abortBb⟩ =
          ⟨mkName nextOut⟩ := by
        simp only [List.foldl_cons, List.foldl_nil]
        rw [hb_eq, LLBC.Poly.specMap_get_insert_self]; rfl
      iexists (if b then 1 else 0), th'
      isplitr
      · ipureintro; refine ⟨rfl, ?_, rfl⟩; rw [hcmap]; exact hjmp_st
      · let pos' := astPos_jump_block pos hjmp_st hpbb_next pos.hreg pos.hret_none pos.hnormal_blk hrest
        let st' : AstState T ctx ci rest := ⟨th', ⟨tail, ⟨pos'⟩⟩⟩
        ihave Hwp_rest := Hrest_wp $$ %st' []
        · ipureintro; exact hsame
        iapply (last_wp_elim (st := st') (exits0 := pos.exits) (inCleanup0 := pos.inCleanup)
          (canReturn0 := pos.canReturn) (expectedKind0 := pos.expectedKind) (disabledBrks0 := pos.disabledBrks)
          Rf tail pos' outerExits rfl ⟨rfl, rfl, rfl, rfl, rfl⟩) $$ Hwp_rest HRf'
        · imodintro; iexact HExits'
        · iexact Hcont'
  · inext
    isplitl [HP]; · iexact HP
    isplitl [HRf]; · iexact HRf
    isplitl [Hcont]; · iexact Hcont
    imodintro; iexact HExits

/-- Structured `Assert` rule allowing assertion failure when `data.onFailureIsUb = false`
    (terminates via `TermPost .Abort`). -/
theorem last_assert_may_abort {ctx : AstFunCtx T GF pc sem} {ci : AstCallerInfo T ctx}
    {TermPost : TerminationInfo → IProp GF} {F : CoPset}
    {data : MiniRust.LLBC.AssertData} {onUnwind : MiniRust.LLBC.Block}
    {rest : List MiniRust.LLBC.Statement} {post : LAstPost T GF}
    {st : AstState T ctx ci (.Assert data onUnwind :: rest)}
    {fr : StackFrame (BasicMem T)}
    (hfr : st.th.stack.getLast? = some fr)
    {ret_ptr : ThinPointer (BasicProvenance Unit)}
    (hget0 : fr.locals.get { raw := mkName 0 } = some ret_ptr)
    (P : IProp GF)
    (hstep : P ⊢@{IProp GF}
      ∀ (mCond : PolyValueExpr) (mmCond : ValueExpr),
        ⌜OperandLowers ctx.krate ctx.ptrSize pc.bundle data.cond mCond ∧
          ValueInst T pc.bundle pc.env.prog ctx.tbl ctx.κ.monoEnv mCond mmCond⌝ -∗
        LValWP ctx.κ ci.γt ci.γf (threadWP pc.env TermPost) NoErrPost ci.tid ⊤ F F st.th mmCond
          (fun v ty => iprop(∃ b : Bool,
            ⌜v = .Bool b ∧ ty = .Bool⌝ ∗
            if b = data.expected then
              ∀ st' : AstState T ctx ci rest, ⌜Thread.SameRuntime st.th st'.th⌝ -∗
                LAstWP ctx ci TermPost F rest post st'
            else
              if data.onFailureIsUb then iprop(False) else ▷ TermPost .Abort))) :
    ▷ P ⊢@{IProp GF}
      LAstWP ctx ci TermPost F (.Assert data onUnwind :: rest) post st := by
  iintro HP
  unfold LAstWP
  iintro %Rf %tail %pos %outerExits HRf #HExits Hcont
  have hfr_eq : pos.fr = fr := by
    have hstk := hfr
    rw [pos.hth_eq] at hstk
    simp at hstk
    exact hstk
  have hget0' : pos.fr.locals.get { raw := mkName 0 } = some ret_ptr := by rw [hfr_eq]; exact hget0
  rcases astStmtsLower_assert_inv pos.hlower with
    ⟨abortBb, nextOut, fullSs, u8Id, mCond, hpbb2, _, hdrop, _, hCondLow, hu8, habort, hrest⟩
  have hpbb_eq : pos.pbb = {
      statements := fullSs,
      terminator := .Switch (.UnOp (.Cast (.Transmute u8Id)) mCond)
        [(if data.expected then 1 else 0, nextOut)] abortBb,
      kind := pos.expectedKind } := by
    rw [pos.hpbb] at hpbb2; exact Option.some.inj hpbb2
  have hisDrop : isPolyDropTerm pos.pbb.terminator = false := by rw [hpbb_eq]; rfl
  have hdrop_pos : List.drop pos.stmtIdx pos.pbb.statements = [] := by rw [hpbb_eq]; exact hdrop
  obtain ⟨hblk, hlen, hti, _⟩ := astPos_block_end_standard pos hisDrop hdrop_pos
  rw [hpbb_eq] at hti
  obtain ⟨mVal, hmVal_inst, hmterm⟩ := termInst_switch_inv hti
  obtain ⟨mmCond, hmmCond_inst, hmVal_eq⟩ :=
    valueInst_transmute_int_inv T pc.bundle pc.env.prog ctx.tbl ctx.κ.monoEnv u8Id astU8IntTy
      mCond mVal hu8 hmVal_inst
  rw [hmVal_eq] at hmterm
  have hpbb_next_ex := astStmtsLower_lookupBlock? pos.hnormal_blk hrest
  rcases hpbb_next_ex with ⟨pbb_next, hpbb_next⟩
  obtain ⟨mbb_abort, hmbb_abort, hbi_abort⟩ := astFunInst_lookupBlock? ctx.hinst habort
  have hth_eq := pos.hth_eq
  let TailCont : IProp GF := iprop(
    ∀ (th' : Thread (BasicMem T)) (pos' : AstPos T ctx ci th' tail),
      ⌜pos'.exits = pos.exits ∧ pos'.inCleanup = pos.inCleanup ∧ pos'.canReturn = pos.canReturn ∧
        pos'.expectedKind = pos.expectedKind ∧ pos'.disabledBrks = pos.disabledBrks⌝ -∗
      Rf -∗ post.normal th' -∗ LCfgWP ctx.κ ci.γt ci.γf TermPost ci.tid F outerExits th')
  conv => rhs; rw [hth_eq]
  iapply (lcfg_switch_val ctx.κ ci.γt ci.γf TermPost ci.tid outerExits
    (ci.callers ++ [ci.caller_fr]) pos.fr ci.up pos.mbb
    (.UnOp (.Cast (.Transmute (.Int astU8IntTy))) mmCond)
    (List.foldl (fun (m : SpecMap Int BbName) (p : Int × Nat) => (m.insert p.1 ⟨mkName p.2⟩).2)
      SpecMap.empty [(if data.expected then 1 else 0, nextOut)])
    ⟨mkName abortBb⟩ hblk hlen hmterm
    iprop(P ∗ Rf ∗ TailCont ∗ □ AstExitsMatch pos.exits (LAstPost.frameL Rf post) outerExits))
  · iintro ⟨HP', HRf', Hcont', #HExits'⟩
    iapply (lval_cast_transmute_bool_to_u8_u8ty ctx.κ ci.γt ci.γf (threadWP pc.env TermPost) NoErrPost
      ci.tid { stack := ci.callers ++ [ci.caller_fr] ++ [pos.fr], state := .Enabled, unwind_payloads := ci.up }
      mmCond)
    ihave Hval := hstep $$ HP' %mCond %mmCond []
    · ipureintro; exact ⟨hCondLow, hmmCond_inst⟩
    rw [← hth_eq]
    iapply (LValWP_wand ctx.κ ci.γt ci.γf (threadWP pc.env TermPost) NoErrPost ci.tid) $$
      [HRf' Hcont'] Hval
    · iintro %v %ty ⟨%b, %⟨hv_eq, hty_eq⟩, Hbranch⟩
      iexists b
      isplitr; · ipureintro; exact ⟨hv_eq, hty_eq⟩
      by_cases hbeq : b = data.expected
      · have hbr_t : (if b = data.expected then
            iprop(∀ st' : AstState T ctx ci rest, ⌜Thread.SameRuntime st.th st'.th⌝ -∗
              LAstWP ctx ci TermPost F rest post st')
            else if data.onFailureIsUb then iprop(False) else ▷ TermPost .Abort) ⊢@{IProp GF}
            iprop(∀ st' : AstState T ctx ci rest, ⌜Thread.SameRuntime st.th st'.th⌝ -∗
              LAstWP ctx ci TermPost F rest post st') := by
          simp [hbeq]
        ihave Hbranch' := hbr_t $$ Hbranch
        let th' : Thread (BasicMem T) :=
          { stack := ci.callers ++ [ci.caller_fr] ++ [pos.fr.jumpToBlock ⟨mkName nextOut⟩],
            state := .Enabled, unwind_payloads := ci.up }
        have hjmp_raw :
            ({ stack := ci.callers ++ [ci.caller_fr] ++ [pos.fr], state := .Enabled, unwind_payloads := ci.up } :
              Thread (BasicMem T)).jumpToBlock ⟨mkName nextOut⟩ = .ret th' :=
          Thread.jumpToBlock_append_singleton (ci.callers ++ [ci.caller_fr]) pos.fr .Enabled ci.up ⟨mkName nextOut⟩
        have hjmp_st : st.th.jumpToBlock ⟨mkName nextOut⟩ = .ret th' := by
          conv => lhs; rw [hth_eq]
          exact hjmp_raw
        have hsame : Thread.SameRuntime st.th th' := AstThreadAtEntry.toSameRuntime pos ⟨mkName nextOut⟩ hjmp_st
        have hcmap : ((List.foldl (fun (m : SpecMap Int BbName) (p : Int × Nat) => (m.insert p.1 ⟨mkName p.2⟩).2)
            SpecMap.empty [(if data.expected then 1 else 0, nextOut)]).get (if b then 1 else 0)).getD ⟨mkName abortBb⟩ =
            ⟨mkName nextOut⟩ := by
          simp only [List.foldl_cons, List.foldl_nil]
          rw [hbeq, LLBC.Poly.specMap_get_insert_self]; rfl
        iexists (if b then 1 else 0), th'
        isplitr
        · ipureintro; refine ⟨?_, ?_, rfl⟩
          · rw [hbeq]
          · rw [hcmap]; exact hjmp_st
        · let pos' := astPos_jump_block pos hjmp_st hpbb_next pos.hreg pos.hret_none pos.hnormal_blk hrest
          let st' : AstState T ctx ci rest := ⟨th', ⟨tail, ⟨pos'⟩⟩⟩
          ihave Hwp_rest := Hbranch' $$ %st' []
          · ipureintro; exact hsame
          iapply (last_wp_elim (st := st') (exits0 := pos.exits) (inCleanup0 := pos.inCleanup)
            (canReturn0 := pos.canReturn) (expectedKind0 := pos.expectedKind) (disabledBrks0 := pos.disabledBrks)
            Rf tail pos' outerExits rfl ⟨rfl, rfl, rfl, rfl, rfl⟩) $$ Hwp_rest HRf'
          · imodintro; iexact HExits'
          · iexact Hcont'
      · by_cases hub : data.onFailureIsUb = true
        · have hbr_f : (if b = data.expected then
              iprop(∀ st' : AstState T ctx ci rest, ⌜Thread.SameRuntime st.th st'.th⌝ -∗
                LAstWP ctx ci TermPost F rest post st')
              else if data.onFailureIsUb then iprop(False) else ▷ TermPost .Abort) ⊢@{IProp GF}
              iprop(False) := by
            simp [hbeq, hub]
          ihave Hfalse := hbr_f $$ Hbranch
          iexfalso; iexact Hfalse
        · have hbr_f : (if b = data.expected then
              iprop(∀ st' : AstState T ctx ci rest, ⌜Thread.SameRuntime st.th st'.th⌝ -∗
                LAstWP ctx ci TermPost F rest post st')
              else if data.onFailureIsUb then iprop(False) else ▷ TermPost .Abort) ⊢@{IProp GF}
              ▷ TermPost .Abort := by
            simp [hbeq, hub]
          ihave Hterm_ab := hbr_f $$ Hbranch
          have hub_f : data.onFailureIsUb = false := Bool.eq_false_iff.mpr hub
          let th_ab : Thread (BasicMem T) :=
            { stack := ci.callers ++ [ci.caller_fr] ++ [pos.fr.jumpToBlock ⟨mkName abortBb⟩],
              state := .Enabled, unwind_payloads := ci.up }
          have hjmp_raw :
              ({ stack := ci.callers ++ [ci.caller_fr] ++ [pos.fr], state := .Enabled, unwind_payloads := ci.up } :
                Thread (BasicMem T)).jumpToBlock ⟨mkName abortBb⟩ = .ret th_ab :=
            Thread.jumpToBlock_append_singleton (ci.callers ++ [ci.caller_fr]) pos.fr .Enabled ci.up ⟨mkName abortBb⟩
          have hjmp_ab : st.th.jumpToBlock ⟨mkName abortBb⟩ = .ret th_ab := by
            conv => lhs; rw [hth_eq]
            exact hjmp_raw
          have hne_int : (if data.expected then (1 : Int) else 0) ≠ (if b then 1 else 0) := by
            cases b <;> cases hde : data.expected <;> simp_all
          have hcmap : ((List.foldl (fun (m : SpecMap Int BbName) (p : Int × Nat) => (m.insert p.1 ⟨mkName p.2⟩).2)
              SpecMap.empty [(if data.expected then 1 else 0, nextOut)]).get (if b then 1 else 0)).getD ⟨mkName abortBb⟩ =
              ⟨mkName abortBb⟩ := by
            simp only [List.foldl_cons, List.foldl_nil]
            rw [LLBC.Poly.specMap_get_insert_ne _ hne_int, LLBC.Poly.specMap_get_empty]; rfl
          iexists (if b then 1 else 0), th_ab
          isplitr
          · ipureintro; refine ⟨rfl, ?_, rfl⟩; rw [hcmap]; exact hjmp_ab
          · rw [hub_f] at hbi_abort
            have hstd_ab : BlockInst T pc.bundle pc.env.prog ctx.tbl ctx.κ.monoEnv ctx.mfn.locals
                { statements := [],
                  terminator := PolyTerminator.Intrinsic PolyIntrinsicOp.Abort [] (PolyPlaceExpr.Local 0) none,
                  kind := pos.expectedKind } mbb_abort := by
              cases hbi_abort with
              | standard _ hstd => exact hstd
              | dropNoop _ _ _ _ _ _ _ _ _ _ hdt => cases hdt
              | dropCall _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hdt => cases hdt
            have hmbb_stmts : mbb_abort.statements = [] :=
              stmtListInst_elim_nil rfl hstd_ab.stmts_ok
            have hblk_ab : (pos.fr.jumpToBlock ⟨mkName abortBb⟩).func.blocks.get
                (pos.fr.jumpToBlock ⟨mkName abortBb⟩).next_block = some mbb_abort := by
              simp only [StackFrame.jumpToBlock, pos.hfr_func]
              exact hmbb_abort
            have hlen_ab : ((pos.fr.jumpToBlock ⟨mkName abortBb⟩).next_stmt == mbb_abort.statements.len) = true := by
              simp [StackFrame.jumpToBlock, hmbb_stmts, SpecList.len]
            have hterm_ab := hstd_ab.term_ok
            have hblk_term_ab : mbb_abort.terminator =
                Terminator.Intrinsic IntrinsicOp.Abort [] (.Local { raw := mkName 0 }) none :=
              termInst_abort0_eq hterm_ab
            obtain ⟨_, _, _, hret, _⟩ := astFunLowered_extract ctx.hlower ctx.hsb
            have hret_zero : ctx.mfn.ret = { raw := mkName 0 } := by rw [ctx.hinst.ret_eq, hret]
            have hfty0 : (pos.fr.jumpToBlock ⟨mkName abortBb⟩).func.locals.get { raw := mkName 0 } =
                some ci.callee_ret_ty := by
              simp only [StackFrame.jumpToBlock, pos.hfr_func, ← hret_zero]; exact ci.hret_ty
            have hget0_ab : (pos.fr.jumpToBlock ⟨mkName abortBb⟩).locals.get { raw := mkName 0 } =
                some ret_ptr := hget0'
            iapply (lcfg_abort ctx.κ ci.γt ci.γf TermPost ci.tid (F₁ := F) (F₂ := F) (F₃ := F)
              outerExits (ci.callers ++ [ci.caller_fr]) (pos.fr.jumpToBlock ⟨mkName abortBb⟩) ci.up
              mbb_abort [] (.Local { raw := mkName 0 }) none hblk_ab hlen_ab hblk_term_ab)
            inext
            iapply (lplace_localName_ast ctx.κ ci.γt ci.γf (threadWP pc.env TermPost) NoErrPost ci.tid
              (ci.callers ++ [ci.caller_fr]) (pos.fr.jumpToBlock ⟨mkName abortBb⟩) ci.up
              { raw := mkName 0 } ci.callee_ret_ty ret_ptr _ hfty0 hget0_ab)
            ihave Hnil := LValTypedListWP_nil ctx.κ ci.γt ci.γf (threadWP pc.env TermPost) NoErrPost ci.tid
              (E := ⊤) (F := F)
              { stack := ci.callers ++ [ci.caller_fr] ++ [pos.fr.jumpToBlock ⟨mkName abortBb⟩],
                state := .Enabled, unwind_payloads := ci.up } $$ []
            · itrivial
            iapply (LValTypedListWP_wand ctx.κ ci.γt ci.γf (threadWP pc.env TermPost) NoErrPost ci.tid) $$
              [Hterm_ab] Hnil
            iintro %_ %_; iexact Hterm_ab
  · inext
    isplitl [HP]; · iexact HP
    isplitl [HRf]; · iexact HRf
    isplitl [Hcont]; · iexact Hcont
    imodintro; iexact HExits

/-! ## Section 3.3: Structured Switches (`Switch`) -/

/-- Branch postcondition inside a `Switch`: normal completion joins at `Q_join`; all non-local
    control flow (`ret`, `abort`, `brk`, `cont`) propagates directly to the outer `post`. -/
def LAstPost.switchBranch (Q_join : Thread (BasicMem T) → IProp GF) (post : LAstPost T GF) :
    LAstPost T GF where
  normal := Q_join
  ret := post.ret
  abort := post.abort
  brk := post.brk
  cont := post.cont

/-- Pure target-branch index computation matching `AstLower`'s `AstSwitchCasesLower` + fallback. -/
def astSwitchTarget (krate : MiniRust.LLBC.Crate) (data : MiniRust.LLBC.SwitchData)
    (iv : Int) : Nat :=
  ((data.branches.find? (fun (c, _) => constSwitchInt? krate c == some iv)).map Prod.snd).getD
    data.fallback

omit [BasicMemGS T GF] [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF] [LLBCBaseGS GF] in
private theorem astExitsMatch_withNormal_frameExtra {exits : PolyStructuredExits}
    {post : LAstPost T GF} {outerExits : BbName → Thread (BasicMem T) → IProp GF}
    (Rf Extra : IProp GF) (nb? : Option Nat) (Q_join : Thread (BasicMem T) → IProp GF) :
    AstExitsMatch exits (LAstPost.frameL Rf post) outerExits ⊢@{IProp GF}
      AstExitsMatch (exits.withNormal nb?)
        (LAstPost.frameL (iprop(Rf ∗ Extra)) (LAstPost.switchBranch Q_join post)) outerExits := by
  dsimp only [AstExitsMatch, PolyStructuredExits.withNormal, LAstPost.switchBranch]
  iintro ⟨Hret, Habort, Hbrk, Hcont⟩
  isplitl [Hret]
  · iintro %retBb %th' %hcond ⟨⟨HRf, _HEx⟩, Hp⟩
    iapply Hret $$ [] [HRf Hp]
    · ipureintro; exact hcond
    · iframe HRf Hp
  isplitl [Habort]
  · iintro %abortBb %th' %hcond ⟨⟨HRf, _HEx⟩, Hp⟩
    iapply Habort $$ [] [HRf Hp]
    · ipureintro; exact hcond
    · iframe HRf Hp
  isplitl [Hbrk]
  · iintro %d %brkBb %th' %hcond ⟨⟨HRf, _HEx⟩, Hp⟩
    iapply Hbrk $$ [] [HRf Hp]
    · ipureintro; exact hcond
    · iframe HRf Hp
  · iintro %d %contBb %th' %hcond ⟨⟨HRf, _HEx⟩, Hp⟩
    iapply Hcont $$ [] [HRf Hp]
    · ipureintro; exact hcond
    · iframe HRf Hp

private theorem astSwitchCasesLower_dispatch {krate : MiniRust.LLBC.Crate} {ptrSize : Nat}
    {bundle : PolyBundle} {pf : PolyFunction} {argCount : Nat} {userLocals : List Nat}
    {inCleanup : Bool} {disabledBrks : List Nat} {branchExits : PolyStructuredExits}
    {branches : List MiniRust.LLBC.Block} {cs : List (LLBC.ConstExpr × Nat)}
    {fb : Nat} {mCases : List (Int × Nat)} {mFb : Nat}
    (hnd : (mCases.map Prod.fst).Nodup)
    (hcases : AstSwitchCasesLower krate ptrSize bundle pf argCount userLocals inCleanup false
      .Regular disabledBrks branchExits branches cs mCases)
    (hfb : AstSwitchBranchLower krate ptrSize bundle pf argCount userLocals inCleanup false
      .Regular disabledBrks branchExits branches fb mFb)
    (iv : Int) :
    ∃ tgtBb br,
      ((mCases.foldl (fun (m : SpecMap Int BbName) (p : Int × Nat) => (m.insert p.1 ⟨mkName p.2⟩).2)
        SpecMap.empty).get iv).getD ⟨mkName mFb⟩ = ⟨mkName tgtBb⟩ ∧
      branches[((cs.find? (fun (c, _) => constSwitchInt? krate c == some iv)).map Prod.snd).getD fb]? =
        some br ∧
      AstStmtsLower krate ptrSize bundle pf argCount userLocals true inCleanup false .Regular
        disabledBrks tgtBb 0 branchExits br.statements := by
  induction cs generalizing mCases with
  | nil =>
    cases hcases with
    | nil =>
      simp only [List.find?_nil, Option.map_none, Option.getD_none, List.foldl_nil,
        LLBC.Poly.specMap_get_empty]
      cases hfb with
      | mk _ _ _ _ _ _ _ _ br hbr hst => exact ⟨mFb, br, rfl, hbr, hst⟩
  | cons hd csRest ih =>
    cases hcases with
    | cons _ _ _ _ _ _ c idx cv tgtBb _ mRest hconst hbr hrest =>
      simp only [List.map_cons, List.nodup_cons] at hnd
      rcases hnd with ⟨hnotmem, hnd_rest⟩
      by_cases hcv : cv = iv
      · subst hcv
        have hfind : ((c, idx) :: csRest).find? (fun (c', _) => constSwitchInt? krate c' == some cv) =
            some (c, idx) := by
          simp [List.find?, hconst]
        rw [hfind]
        simp only [Option.map_some, Option.getD_some]
        have hget_map := specMap_foldl_mkName_get_of_nodup ((cv, tgtBb) :: mRest) cv tgtBb
          (by simp [hnotmem, hnd_rest]) (List.mem_cons_self ..)
        rw [hget_map]
        cases hbr with
        | mk _ _ _ _ _ _ _ _ br hbr_get hst => exact ⟨tgtBb, br, rfl, hbr_get, hst⟩
      · have hbeq_false : (constSwitchInt? krate c == some iv) = false := by
          rw [hconst]; exact beq_false_of_ne (fun h => hcv (Option.some.inj h))
        have hfind : ((c, idx) :: csRest).find? (fun (c', _) => constSwitchInt? krate c' == some iv) =
            csRest.find? (fun (c', _) => constSwitchInt? krate c' == some iv) := by
          simp [List.find?, hbeq_false]
        rw [hfind]
        obtain ⟨tgtBb', br', hget', hbr', hst'⟩ := ih hnd_rest hrest
        refine ⟨tgtBb', br', ?_, hbr', hst'⟩
        by_cases hmem : iv ∈ mRest.map Prod.fst
        · rcases List.mem_map.mp hmem with ⟨⟨k', b'⟩, hmem_p, hk'_eq⟩
          dsimp at hk'_eq; subst hk'_eq
          have hget1 := specMap_foldl_mkName_get_of_nodup ((cv, tgtBb) :: mRest) k' b'
            (by simp [hnotmem, hnd_rest]) (List.mem_cons_of_mem _ hmem_p)
          have hget2 := specMap_foldl_mkName_get_of_nodup mRest k' b' hnd_rest hmem_p
          rw [hget2] at hget'
          rw [hget1]
          exact hget'
        · have hnotmem' : iv ∉ ((cv, tgtBb) :: mRest).map Prod.fst := by
            simp [List.map_cons, Ne.symm hcv, hmem]
          have hget1 := specMap_foldl_mkName_get_none ((cv, tgtBb) :: mRest) iv hnotmem'
          have hget2 := specMap_foldl_mkName_get_none mRest iv hmem
          rw [hget2] at hget'
          rw [hget1]
          exact hget'

/-- General structured `Switch` rule in `LAstWP` (covering `Bool`, `Int`, `Char`, `Enum`
    over both joinable and diverging switches). -/
theorem last_switch {ctx : AstFunCtx T GF pc sem} {ci : AstCallerInfo T ctx}
    {TermPost : TerminationInfo → IProp GF} {F : CoPset}
    {data : MiniRust.LLBC.SwitchData} {branches : List MiniRust.LLBC.Block}
    {rest : List MiniRust.LLBC.Statement} {post : LAstPost T GF}
    {st : AstState T ctx ci (.Switch data branches :: rest)}
    (Q_join : Thread (BasicMem T) → IProp GF)
    (P : IProp GF)
    (hstep : P ⊢@{IProp GF}
      ∀ (mScrut : PolyValueExpr) (mmScrut : ValueExpr),
        ⌜SwitchScrutLowers ctx.krate ctx.ptrSize pc.bundle data.scrutinee mScrut ∧
          ValueInst T pc.bundle pc.env.prog ctx.tbl ctx.κ.monoEnv mScrut mmScrut⌝ -∗
        LValWP ctx.κ ci.γt ci.γf (threadWP pc.env TermPost) NoErrPost ci.tid ⊤ F F st.th mmScrut
          (fun val _ => iprop(∃ (iv : Int) (br : MiniRust.LLBC.Block),
            ⌜val = .Int iv ∧ branches[astSwitchTarget ctx.krate data iv]? = some br⌝ ∗
            (∀ st_br : AstState T ctx ci br.statements,
              ⌜Thread.SameRuntime st.th st_br.th⌝ -∗
              LAstWP ctx ci TermPost F br.statements (LAstPost.switchBranch Q_join post) st_br) ∗
            (∀ th_br (st_rest : AstState T ctx ci rest),
              ⌜Thread.SameRuntime th_br st_rest.th⌝ -∗
              Q_join th_br -∗ LAstWP ctx ci TermPost F rest post st_rest)))) :
    ▷ P ⊢@{IProp GF}
      LAstWP ctx ci TermPost F (.Switch data branches :: rest) post st := by
  iintro HP
  unfold LAstWP
  iintro %Rf %tail %pos %outerExits HRf #HExits Hcont
  have hth_eq := pos.hth_eq
  let TailCont : IProp GF := iprop(
    ∀ (th' : Thread (BasicMem T)) (pos' : AstPos T ctx ci th' tail),
      ⌜pos'.exits = pos.exits ∧ pos'.inCleanup = pos.inCleanup ∧ pos'.canReturn = pos.canReturn ∧
        pos'.expectedKind = pos.expectedKind ∧ pos'.disabledBrks = pos.disabledBrks⌝ -∗
      Rf -∗ post.normal th' -∗ LCfgWP ctx.κ ci.γt ci.γf TermPost ci.tid F outerExits th')
  let JoinCont : IProp GF := iprop(
    ∀ th_br (st_rest : AstState T ctx ci rest),
      ⌜Thread.SameRuntime th_br st_rest.th⌝ -∗
      Q_join th_br -∗ LAstWP ctx ci TermPost F rest post st_rest)
  rcases astStmtsLower_switch_inv pos.hlower with
    ⟨joinBb, fullSs, mScrut, mCases, mFb, hpbb2, _, hdrop, hScrutLow, hnd, hcases, hfb, hrest⟩ |
    ⟨fullSs, mScrut, mCases, mFb, hpbb2, _, hdrop, hScrutLow, hnd, hcases, hfb⟩
  · have hpbb_eq : pos.pbb = PolyBasicBlock.mk fullSs (.Switch mScrut mCases mFb) pos.expectedKind := by
      rw [pos.hpbb] at hpbb2; exact Option.some.inj hpbb2
    have hisDrop : isPolyDropTerm pos.pbb.terminator = false := by rw [hpbb_eq]; rfl
    have hdrop_pos : List.drop pos.stmtIdx pos.pbb.statements = [] := by rw [hpbb_eq]; exact hdrop
    obtain ⟨hblk, hlen, hti, _⟩ := astPos_block_end_standard pos hisDrop hdrop_pos
    rw [hpbb_eq] at hti
    obtain ⟨mmScrut, hmmScrut_inst, hmterm⟩ := termInst_switch_inv hti
    have hcases_reg : AstSwitchCasesLower ctx.krate ctx.ptrSize pc.bundle ctx.pf ctx.sb.argCount
        (ctx.sb.locals.map (fun l => l.index)) pos.inCleanup false .Regular pos.disabledBrks
        (pos.exits.withNormal (some joinBb)) branches data.branches mCases := by
      rw [← pos.hreg]; exact hcases
    have hfb_reg : AstSwitchBranchLower ctx.krate ctx.ptrSize pc.bundle ctx.pf ctx.sb.argCount
        (ctx.sb.locals.map (fun l => l.index)) pos.inCleanup false .Regular pos.disabledBrks
        (pos.exits.withNormal (some joinBb)) branches data.fallback mFb := by
      rw [← pos.hreg]; exact hfb
    have hrest_reg : AstStmtsLower ctx.krate ctx.ptrSize pc.bundle ctx.pf ctx.sb.argCount
        (ctx.sb.locals.map (fun l => l.index)) true pos.inCleanup pos.canReturn .Regular
        pos.disabledBrks joinBb 0 pos.exits (rest ++ tail) := by
      rw [← pos.hreg]; exact hrest
    obtain ⟨pbb_join, hpbb_join⟩ := astStmtsLower_lookupBlock? pos.hnormal_blk hrest_reg
    have hnorm_br : ∀ nb, (pos.exits.withNormal (some joinBb)).normal = some nb →
        ∃ pbb, lookupBlock? ctx.pf.blocks nb = some pbb := by
      intro nb hn; simp at hn; subst hn; exact ⟨pbb_join, hpbb_join⟩
    conv => rhs; rw [hth_eq]
    iapply (lcfg_switch_val ctx.κ ci.γt ci.γf TermPost ci.tid outerExits
      (ci.callers ++ [ci.caller_fr]) pos.fr ci.up pos.mbb mmScrut _ ⟨mkName mFb⟩
      hblk hlen hmterm iprop(P ∗ Rf ∗ TailCont ∗ □ AstExitsMatch pos.exits (LAstPost.frameL Rf post) outerExits))
    · iintro ⟨HP', HRf', Hcont', #HExits'⟩
      ihave Hval := hstep $$ HP' %mScrut %mmScrut []
      · ipureintro; exact ⟨hScrutLow, hmmScrut_inst⟩
      rw [← hth_eq]
      iapply (LValWP_wand ctx.κ ci.γt ci.γf (threadWP pc.env TermPost) NoErrPost ci.tid) $$
        [HRf' Hcont'] Hval
      · iintro %val %_ ⟨%iv, %br, %⟨hval_eq, hbr_get⟩, Hbr_wp, Hjoin_wp⟩
        obtain ⟨tgtBb, br', hcmap, hbr'_get, hbr'_low⟩ :=
          astSwitchCasesLower_dispatch hnd hcases_reg hfb_reg iv
        change branches[astSwitchTarget ctx.krate data iv]? = some br' at hbr'_get
        rw [hbr_get] at hbr'_get
        have hbr_eq : br = br' := Option.some.inj hbr'_get
        subst hbr_eq
        obtain ⟨pbb_tgt, hpbb_tgt⟩ := astStmtsLower_lookupBlock? hnorm_br hbr'_low
        let th_br : Thread (BasicMem T) :=
          { stack := ci.callers ++ [ci.caller_fr] ++ [pos.fr.jumpToBlock ⟨mkName tgtBb⟩],
            state := .Enabled, unwind_payloads := ci.up }
        have hjmp_raw :
            ({ stack := ci.callers ++ [ci.caller_fr] ++ [pos.fr], state := .Enabled, unwind_payloads := ci.up } :
              Thread (BasicMem T)).jumpToBlock ⟨mkName tgtBb⟩ = .ret th_br :=
          Thread.jumpToBlock_append_singleton (ci.callers ++ [ci.caller_fr]) pos.fr .Enabled ci.up ⟨mkName tgtBb⟩
        have hjmp_st : st.th.jumpToBlock ⟨mkName tgtBb⟩ = .ret th_br := by
          conv => lhs; rw [hth_eq]
          exact hjmp_raw
        have hsame_br : Thread.SameRuntime st.th th_br :=
          AstThreadAtEntry.toSameRuntime pos ⟨mkName tgtBb⟩ hjmp_st
        iexists iv, th_br
        isplitr
        · ipureintro; refine ⟨hval_eq, ?_, rfl⟩; rw [hcmap]; exact hjmp_st
        · have hret_br : (pos.exits.withNormal (some joinBb)).ret = none := pos.hret_none
          let pos_br' : AstPos T ctx ci th_br (br.statements ++ []) :=
            astPos_jump_block pos hjmp_st hpbb_tgt rfl hret_br hnorm_br (List.append_nil br.statements ▸ hbr'_low)
          let st_br : AstState T ctx ci br.statements := ⟨th_br, ⟨[], ⟨pos_br'⟩⟩⟩
          ihave Hwp_br := Hbr_wp $$ %st_br []
          · ipureintro; exact hsame_br
          iapply (last_wp_elim (st := st_br) iprop(Rf ∗ TailCont ∗ JoinCont) [] pos_br' outerExits rfl
            ⟨rfl, rfl, rfl, rfl, rfl⟩) $$ Hwp_br [HRf' Hcont' Hjoin_wp]
          · iframe HRf' Hcont' Hjoin_wp
          · imodintro
            have hbr_ex : pos_br'.exits = pos.exits.withNormal (some joinBb) := rfl
            rw [hbr_ex]
            iapply (astExitsMatch_withNormal_frameExtra Rf iprop(TailCont ∗ JoinCont) (some joinBb) Q_join)
            iexact HExits'
          · iintro %th_end %pos_end %⟨hpend_ex, hpend_in_br, _, _, _⟩ ⟨HRf_e, HTail_e, Hjoin_e⟩ HQ_join
            have hpend_norm : pos_end.exits.normal = some joinBb := by rw [hpend_ex]; rfl
            have hpend_in : pos_end.inCleanup = pos.inCleanup := hpend_in_br
            have hrest_in : AstStmtsLower ctx.krate ctx.ptrSize pc.bundle ctx.pf ctx.sb.argCount
                (ctx.sb.locals.map (fun l => l.index)) true pos_end.inCleanup pos.canReturn .Regular
                pos.disabledBrks joinBb 0 pos.exits (rest ++ tail) := by
              rw [hpend_in]; exact hrest_reg
            iapply (astPos_step_normal_exit pos_end hpend_norm hpbb_join pos.hret_none pos.hnormal_blk hrest_in
              iprop(Rf ∗ TailCont ∗ JoinCont ∗ Q_join th_end ∗
                □ AstExitsMatch pos.exits (LAstPost.frameL Rf post) outerExits))
            · intro th_join pos_join hsame_join _ _ ⟨hj1, hj2, hj3, hj4, hj5⟩
              iintro ⟨HRf_j, HTail_j, Hjoin_j, HQ_j, #HExits_j⟩
              let st_rest : AstState T ctx ci rest := ⟨th_join, ⟨tail, ⟨pos_join⟩⟩⟩
              ihave Hwp_rest := Hjoin_j $$ %th_end %st_rest [] HQ_j
              · ipureintro; exact hsame_join
              have hpi : pos_join.inCleanup = pos.inCleanup := hj2.trans hpend_in
              iapply (last_wp_elim (st := st_rest) (exits0 := pos.exits) (inCleanup0 := pos.inCleanup)
                (canReturn0 := pos.canReturn) (expectedKind0 := pos.expectedKind) (disabledBrks0 := pos.disabledBrks)
                Rf tail pos_join outerExits rfl ⟨hj1, hpi, hj3, hj4.trans pos.hreg.symm, hj5⟩) $$ Hwp_rest HRf_j
              · imodintro; iexact HExits_j
              · iexact HTail_j
            · isplitl [HRf_e]; · iexact HRf_e
              isplitl [HTail_e]; · iexact HTail_e
              isplitl [Hjoin_e]; · iexact Hjoin_e
              isplitl [HQ_join]
              · have hq_unfold : (LAstPost.switchBranch Q_join post).normal th_end ⊢@{IProp GF} Q_join th_end := .rfl
                iapply hq_unfold; iexact HQ_join
              · imodintro; iexact HExits'
    · inext
      isplitl [HP]; · iexact HP
      isplitl [HRf]; · iexact HRf
      isplitl [Hcont]; · iexact Hcont
      imodintro; iexact HExits
  · have hpbb_eq : pos.pbb = PolyBasicBlock.mk fullSs (.Switch mScrut mCases mFb) pos.expectedKind := by
      rw [pos.hpbb] at hpbb2; exact Option.some.inj hpbb2
    have hisDrop : isPolyDropTerm pos.pbb.terminator = false := by rw [hpbb_eq]; rfl
    have hdrop_pos : List.drop pos.stmtIdx pos.pbb.statements = [] := by rw [hpbb_eq]; exact hdrop
    obtain ⟨hblk, hlen, hti, _⟩ := astPos_block_end_standard pos hisDrop hdrop_pos
    rw [hpbb_eq] at hti
    obtain ⟨mmScrut, hmmScrut_inst, hmterm⟩ := termInst_switch_inv hti
    have hcases_reg : AstSwitchCasesLower ctx.krate ctx.ptrSize pc.bundle ctx.pf ctx.sb.argCount
        (ctx.sb.locals.map (fun l => l.index)) pos.inCleanup false .Regular pos.disabledBrks
        (pos.exits.withNormal none) branches data.branches mCases := by
      rw [← pos.hreg]; exact hcases
    have hfb_reg : AstSwitchBranchLower ctx.krate ctx.ptrSize pc.bundle ctx.pf ctx.sb.argCount
        (ctx.sb.locals.map (fun l => l.index)) pos.inCleanup false .Regular pos.disabledBrks
        (pos.exits.withNormal none) branches data.fallback mFb := by
      rw [← pos.hreg]; exact hfb
    have hnorm_br : ∀ nb, (pos.exits.withNormal none).normal = some nb →
        ∃ pbb, lookupBlock? ctx.pf.blocks nb = some pbb := by
      intro nb hn; simp at hn
    conv => rhs; rw [hth_eq]
    iapply (lcfg_switch_val ctx.κ ci.γt ci.γf TermPost ci.tid outerExits
      (ci.callers ++ [ci.caller_fr]) pos.fr ci.up pos.mbb mmScrut _ ⟨mkName mFb⟩
      hblk hlen hmterm iprop(P ∗ Rf ∗ □ AstExitsMatch pos.exits (LAstPost.frameL Rf post) outerExits))
    · iintro ⟨HP', HRf', #HExits'⟩
      ihave Hval := hstep $$ HP' %mScrut %mmScrut []
      · ipureintro; exact ⟨hScrutLow, hmmScrut_inst⟩
      rw [← hth_eq]
      iapply (LValWP_wand ctx.κ ci.γt ci.γf (threadWP pc.env TermPost) NoErrPost ci.tid) $$
        [HRf'] Hval
      · iintro %val %_ ⟨%iv, %br, %⟨hval_eq, hbr_get⟩, Hbr_wp, _Hjoin_wp⟩
        obtain ⟨tgtBb, br', hcmap, hbr'_get, hbr'_low⟩ :=
          astSwitchCasesLower_dispatch hnd hcases_reg hfb_reg iv
        change branches[astSwitchTarget ctx.krate data iv]? = some br' at hbr'_get
        rw [hbr_get] at hbr'_get
        have hbr_eq : br = br' := Option.some.inj hbr'_get
        subst hbr_eq
        obtain ⟨pbb_tgt, hpbb_tgt⟩ := astStmtsLower_lookupBlock? hnorm_br hbr'_low
        let th_br : Thread (BasicMem T) :=
          { stack := ci.callers ++ [ci.caller_fr] ++ [pos.fr.jumpToBlock ⟨mkName tgtBb⟩],
            state := .Enabled, unwind_payloads := ci.up }
        have hjmp_raw :
            ({ stack := ci.callers ++ [ci.caller_fr] ++ [pos.fr], state := .Enabled, unwind_payloads := ci.up } :
              Thread (BasicMem T)).jumpToBlock ⟨mkName tgtBb⟩ = .ret th_br :=
          Thread.jumpToBlock_append_singleton (ci.callers ++ [ci.caller_fr]) pos.fr .Enabled ci.up ⟨mkName tgtBb⟩
        have hjmp_st : st.th.jumpToBlock ⟨mkName tgtBb⟩ = .ret th_br := by
          conv => lhs; rw [hth_eq]
          exact hjmp_raw
        have hsame_br : Thread.SameRuntime st.th th_br :=
          AstThreadAtEntry.toSameRuntime pos ⟨mkName tgtBb⟩ hjmp_st
        iexists iv, th_br
        isplitr
        · ipureintro; refine ⟨hval_eq, ?_, rfl⟩; rw [hcmap]; exact hjmp_st
        · have hret_br : (pos.exits.withNormal none).ret = none := pos.hret_none
          let pos_br' : AstPos T ctx ci th_br (br.statements ++ []) :=
            astPos_jump_block pos hjmp_st hpbb_tgt rfl hret_br hnorm_br (List.append_nil br.statements ▸ hbr'_low)
          let st_br : AstState T ctx ci br.statements := ⟨th_br, ⟨[], ⟨pos_br'⟩⟩⟩
          ihave Hwp_br := Hbr_wp $$ %st_br []
          · ipureintro; exact hsame_br
          iapply (last_wp_elim (st := st_br) Rf [] pos_br' outerExits rfl ⟨rfl, rfl, rfl, rfl, rfl⟩) $$ Hwp_br HRf'
          · imodintro
            have hbr_ex : pos_br'.exits = pos.exits.withNormal none := rfl
            rw [hbr_ex]
            have hax := astExitsMatch_withNormal (exits := pos.exits) (post := LAstPost.frameL Rf post)
              (outerExits := outerExits) none (fun th => iprop(Rf ∗ Q_join th))
            dsimp only [LAstPost.frameL, LAstPost.switchBranch] at hax ⊢
            iapply hax
            iexact HExits'
          · iintro %_th_end %pos_end %⟨hpend_ex, _, hpend_can, hpend_kind, _⟩ _ _
            have hlow_end := pos_end.hlower
            rw [hpend_ex, hpend_can, hpend_kind] at hlow_end
            exact absurd (astStmtsLower_nil_normal_none_false rfl hlow_end) False.elim
    · inext
      isplitl [HP]; · iexact HP
      isplitl [HRf]; · iexact HRf
      imodintro; iexact HExits

theorem switchScrutLowers_bool_inv {krate : MiniRust.LLBC.Crate} {ptrSize : Nat}
    {bundle : PolyBundle} {op : LLBC.Operand} {mScrut : PolyValueExpr}
    (hop : operandTy op = .Scalar .Bool)
    (hscrut : SwitchScrutLowers krate ptrSize bundle op mScrut) :
    ∃ mOp u8Id,
      OperandLowers krate ptrSize bundle op mOp ∧
      bundle.polyTypes[u8Id]? = some (.Int astU8IntTy) ∧
      mScrut = .UnOp (.Cast (.Transmute u8Id)) mOp := by
  cases hscrut with
  | boolTransmute _ mOp u8Id _ hopLow hu8 => exact ⟨mOp, u8Id, hopLow, hu8, rfl⟩
  | charTransmute _ _ _ hty _ _ => rw [hop] at hty; cases hty
  | direct _ _ hex _ =>
    rcases hex with ⟨it, heq⟩
    rw [hop] at heq; unfold unwrapPatternTy at heq; cases heq
  | enumDiscriminant p isMove _ _ henum _ _ =>
    cases isMove <;>
      · simp only [Bool.false_eq_true, ↓reduceIte, operandTy] at hop
        cases p with | mk _ pty =>
        simp only [isEnumPlaceTy] at henum
        dsimp at hop; rw [hop] at henum; cases henum

/-- Structured `Bool` (`if/else`) `Switch` rule in `LAstWP`: evaluates a boolean scrutinee
    to `b : Bool`, runs the `astSwitchTarget` branch for `b` (`then` for `1`, `else` for `0`),
    and rejoins via `Q_join` into `rest`. -/
theorem last_switch_bool {ctx : AstFunCtx T GF pc sem} {ci : AstCallerInfo T ctx}
    {TermPost : TerminationInfo → IProp GF} {F : CoPset}
    {data : MiniRust.LLBC.SwitchData} {branches : List MiniRust.LLBC.Block}
    {rest : List MiniRust.LLBC.Statement} {post : LAstPost T GF}
    {st : AstState T ctx ci (.Switch data branches :: rest)}
    (hbool : operandTy data.scrutinee = .Scalar .Bool)
    (Q_join : Thread (BasicMem T) → IProp GF)
    (P : IProp GF)
    (hstep : P ⊢@{IProp GF}
      ∀ (mOp : PolyValueExpr) (mmOp : ValueExpr),
        ⌜OperandLowers ctx.krate ctx.ptrSize pc.bundle data.scrutinee mOp ∧
          ValueInst T pc.bundle pc.env.prog ctx.tbl ctx.κ.monoEnv mOp mmOp⌝ -∗
        LValWP ctx.κ ci.γt ci.γf (threadWP pc.env TermPost) NoErrPost ci.tid ⊤ F F st.th mmOp
          (fun v ty => iprop(∃ (b : Bool) (br : MiniRust.LLBC.Block),
            ⌜v = .Bool b ∧ ty = .Bool ∧
              branches[astSwitchTarget ctx.krate data (if b then 1 else 0)]? = some br⌝ ∗
            (∀ st_br : AstState T ctx ci br.statements,
              ⌜Thread.SameRuntime st.th st_br.th⌝ -∗
              LAstWP ctx ci TermPost F br.statements (LAstPost.switchBranch Q_join post) st_br) ∗
            (∀ th_br (st_rest : AstState T ctx ci rest),
              ⌜Thread.SameRuntime th_br st_rest.th⌝ -∗
              Q_join th_br -∗ LAstWP ctx ci TermPost F rest post st_rest)))) :
    ▷ P ⊢@{IProp GF}
      LAstWP ctx ci TermPost F (.Switch data branches :: rest) post st := by
  refine last_switch Q_join P ?_
  iintro HP %mScrut %mmScrut %⟨hScrutLow, hmmScrut_inst⟩
  obtain ⟨mOp, u8Id, hopLow, hu8, rfl⟩ := switchScrutLowers_bool_inv hbool hScrutLow
  obtain ⟨mmOp, hmmOp_inst, rfl⟩ :=
    valueInst_transmute_int_inv T pc.bundle pc.env.prog ctx.tbl ctx.κ.monoEnv u8Id astU8IntTy
      mOp mmScrut hu8 hmmScrut_inst
  iapply (lval_cast_transmute_bool_to_u8_u8ty ctx.κ ci.γt ci.γf (threadWP pc.env TermPost) NoErrPost
    ci.tid st.th mmOp)
  ihave Hval := hstep $$ HP %mOp %mmOp []
  · ipureintro; exact ⟨hopLow, hmmOp_inst⟩
  iapply (LValWP_wand ctx.κ ci.γt ci.γf (threadWP pc.env TermPost) NoErrPost ci.tid) $$ [] Hval
  · iintro %v %ty ⟨%b, %br, %⟨hv, hty, hbr⟩, Hbr, Hjoin⟩
    iexists b
    isplitr; · ipureintro; exact ⟨hv, hty⟩
    iexists (if b then 1 else 0), br
    isplitr; · ipureintro; exact ⟨rfl, hbr⟩
    iframe Hbr Hjoin

/-- Frame-free `Bool` `Switch` specialization where `Q_join` does not depend on the branch-exit thread. -/
theorem last_switch_bool_const {ctx : AstFunCtx T GF pc sem} {ci : AstCallerInfo T ctx}
    {TermPost : TerminationInfo → IProp GF} {F : CoPset}
    {data : MiniRust.LLBC.SwitchData} {branches : List MiniRust.LLBC.Block}
    {rest : List MiniRust.LLBC.Statement} {post : LAstPost T GF}
    {st : AstState T ctx ci (.Switch data branches :: rest)}
    (hbool : operandTy data.scrutinee = .Scalar .Bool)
    (Q_join : IProp GF)
    (P : IProp GF)
    (hstep : P ⊢@{IProp GF}
      ∀ (mOp : PolyValueExpr) (mmOp : ValueExpr),
        ⌜OperandLowers ctx.krate ctx.ptrSize pc.bundle data.scrutinee mOp ∧
          ValueInst T pc.bundle pc.env.prog ctx.tbl ctx.κ.monoEnv mOp mmOp⌝ -∗
        LValWP ctx.κ ci.γt ci.γf (threadWP pc.env TermPost) NoErrPost ci.tid ⊤ F F st.th mmOp
          (fun v ty => iprop(∃ (b : Bool) (br : MiniRust.LLBC.Block),
            ⌜v = .Bool b ∧ ty = .Bool ∧
              branches[astSwitchTarget ctx.krate data (if b then 1 else 0)]? = some br⌝ ∗
            (∀ st_br : AstState T ctx ci br.statements,
              ⌜Thread.SameRuntime st.th st_br.th⌝ -∗
              LAstWP ctx ci TermPost F br.statements (LAstPost.switchBranch (fun _ => Q_join) post) st_br) ∗
            (∀ st_rest : AstState T ctx ci rest, Q_join -∗ LAstWP ctx ci TermPost F rest post st_rest)))) :
    ▷ P ⊢@{IProp GF}
      LAstWP ctx ci TermPost F (.Switch data branches :: rest) post st := by
  refine last_switch_bool hbool (fun _ => Q_join) P ?_
  iintro HP %mOp %mmOp %hcond
  ihave Hval := hstep $$ HP %mOp %mmOp []
  · ipureintro; exact hcond
  iapply (LValWP_wand ctx.κ ci.γt ci.γf (threadWP pc.env TermPost) NoErrPost ci.tid) $$ [] Hval
  · iintro %v %ty ⟨%b, %br, %hp, Hbr, Hrest⟩
    iexists b, br
    isplitr; · ipureintro; exact hp
    isplitl [Hbr]; · iexact Hbr
    iintro %_ %st_rest _ HQ
    iapply Hrest; iexact HQ

theorem switchScrutLowers_int_inv {krate : MiniRust.LLBC.Crate} {ptrSize : Nat}
    {bundle : PolyBundle} {op : LLBC.Operand} {it : MiniRust.LLBC.IntegerTy} {mScrut : PolyValueExpr}
    (hint : unwrapPatternTy (operandTy op) = .Scalar (.Integer it))
    (hscrut : SwitchScrutLowers krate ptrSize bundle op mScrut) :
    OperandLowers krate ptrSize bundle op mScrut := by
  cases hscrut with
  | direct _ _ _ hopLow => exact hopLow
  | boolTransmute _ _ _ hty _ _ => rw [hty] at hint; unfold unwrapPatternTy at hint; cases hint
  | charTransmute _ _ _ hty _ _ => rw [hty] at hint; unfold unwrapPatternTy at hint; cases hint
  | enumDiscriminant p isMove _ _ henum _ _ =>
    cases isMove <;>
      · simp only [Bool.false_eq_true, ↓reduceIte, operandTy] at hint
        cases hty_p : p.ty with
        | Scalar _ => rw [hty_p] at henum; cases henum
        | Pattern _ _ =>
          rw [hty_p] at henum
          cases henum
        | _ =>
          rw [hty_p] at hint
          unfold unwrapPatternTy at hint
          cases hint

/-- Structured integer `Switch` rule in `LAstWP` (when `unwrapPatternTy (operandTy data.scrutinee)`
    is an integer scalar). -/
theorem last_switch_int {ctx : AstFunCtx T GF pc sem} {ci : AstCallerInfo T ctx}
    {TermPost : TerminationInfo → IProp GF} {F : CoPset}
    {data : MiniRust.LLBC.SwitchData} {branches : List MiniRust.LLBC.Block}
    {rest : List MiniRust.LLBC.Statement} {post : LAstPost T GF}
    {st : AstState T ctx ci (.Switch data branches :: rest)}
    {it : MiniRust.LLBC.IntegerTy}
    (hint : unwrapPatternTy (operandTy data.scrutinee) = .Scalar (.Integer it))
    (Q_join : Thread (BasicMem T) → IProp GF)
    (P : IProp GF)
    (hstep : P ⊢@{IProp GF}
      ∀ (mOp : PolyValueExpr) (mmOp : ValueExpr),
        ⌜OperandLowers ctx.krate ctx.ptrSize pc.bundle data.scrutinee mOp ∧
          ValueInst T pc.bundle pc.env.prog ctx.tbl ctx.κ.monoEnv mOp mmOp⌝ -∗
        LValWP ctx.κ ci.γt ci.γf (threadWP pc.env TermPost) NoErrPost ci.tid ⊤ F F st.th mmOp
          (fun v _ => iprop(∃ (iv : Int) (br : MiniRust.LLBC.Block),
            ⌜v = .Int iv ∧ branches[astSwitchTarget ctx.krate data iv]? = some br⌝ ∗
            (∀ st_br : AstState T ctx ci br.statements,
              ⌜Thread.SameRuntime st.th st_br.th⌝ -∗
              LAstWP ctx ci TermPost F br.statements (LAstPost.switchBranch Q_join post) st_br) ∗
            (∀ th_br (st_rest : AstState T ctx ci rest),
              ⌜Thread.SameRuntime th_br st_rest.th⌝ -∗
              Q_join th_br -∗ LAstWP ctx ci TermPost F rest post st_rest)))) :
    ▷ P ⊢@{IProp GF}
      LAstWP ctx ci TermPost F (.Switch data branches :: rest) post st := by
  refine last_switch Q_join P ?_
  iintro HP %mScrut %mmScrut %⟨hScrutLow, hmmScrut_inst⟩
  have hopLow := switchScrutLowers_int_inv hint hScrutLow
  iapply hstep $$ HP %mScrut %mmScrut []
  ipureintro; exact ⟨hopLow, hmmScrut_inst⟩

theorem switchScrutLowers_enum_inv {krate : MiniRust.LLBC.Crate} {ptrSize : Nat}
    {bundle : PolyBundle} {op : LLBC.Operand} {p : LLBC.Place} {isMove : Bool}
    {mScrut : PolyValueExpr}
    (hop : op = if isMove then .Move p else .Copy p)
    (henum : isEnumPlaceTy krate p.ty = true)
    (hscrut : SwitchScrutLowers krate ptrSize bundle op mScrut) :
    ∃ mPlace ptOpt,
      PlaceLowers krate ptrSize bundle p mPlace ∧
      (∀ ptId, ptOpt = some ptId → TyLowers krate ptrSize bundle p.ty ptId) ∧
      mScrut = .GetDiscriminant mPlace ptOpt := by
  cases hscrut with
  | enumDiscriminant p' isMove' mPlace ptOpt _ hpl hty =>
    have hp' : p' = p := by
      cases isMove <;> cases isMove' <;> simp at hop <;> exact hop
    subst hp'
    exact ⟨mPlace, ptOpt, hpl, hty, rfl⟩
  | boolTransmute _ _ _ hty _ _ =>
    subst hop
    cases isMove <;> (simp [operandTy] at hty; simp [isEnumPlaceTy, hty] at henum)
  | charTransmute _ _ _ hty _ _ =>
    subst hop
    cases isMove <;> (simp [operandTy] at hty; simp [isEnumPlaceTy, hty] at henum)
  | direct _ _ hex _ =>
    subst hop
    cases isMove <;>
      · rcases hex with ⟨it, heq⟩
        simp only [Bool.false_eq_true, ↓reduceIte, operandTy] at heq
        cases hp : p.ty <;> simp [isEnumPlaceTy, hp] at henum
        rw [hp] at heq; unfold unwrapPatternTy at heq; cases heq

/-- Structured enum-discriminant `Switch` rule in `LAstWP` using `live_place_pts ... (Value.Variant d data) ty`. -/
theorem last_switch_enum {ctx : AstFunCtx T GF pc sem} {ci : AstCallerInfo T ctx}
    {TermPost : TerminationInfo → IProp GF} {F : CoPset}
    {data : MiniRust.LLBC.SwitchData} {branches : List MiniRust.LLBC.Block}
    {rest : List MiniRust.LLBC.Statement} {post : LAstPost T GF}
    {st : AstState T ctx ci (.Switch data branches :: rest)}
    {p : LLBC.Place} {isMove : Bool}
    (hscrut_eq : data.scrutinee = if isMove then .Move p else .Copy p)
    (henum : isEnumPlaceTy ctx.krate p.ty = true)
    (hmEnum : ∀ ptId mPt,
      TyLowers ctx.krate ctx.ptrSize pc.bundle p.ty ptId →
      MiniRust.Poly.resolvePolyTy? T pc.bundle ctx.κ.monoEnv ptId = .ok mPt →
      ∃ variants dt d sz al, mPt = .Enum variants dt d sz al)
    (Q_join : Thread (BasicMem T) → IProp GF)
    (P : IProp GF)
    (hstep : P ⊢@{IProp GF}
      ∀ (mPlace : PolyPlaceExpr) (mmPlace : PlaceExpr),
        ⌜PlaceLowers ctx.krate ctx.ptrSize pc.bundle p mPlace ∧
          PlaceInstCore T pc.bundle pc.env.prog ctx.tbl ctx.κ.monoEnv false mPlace mmPlace⌝ -∗
        LPlaceWP ctx.κ ci.γt ci.γf (threadWP pc.env TermPost) NoErrPost ci.tid ⊤ F F st.th mmPlace
          (fun pl ty => iprop(∃ variants discr_ty disc size align dq d vdata br,
            ⌜ty = .Enum variants discr_ty disc size align ∧
              ty.Wf T pc.env.prog ∧
              SpecInt.inBounds size.bytes .Signed (Target.ptrSize T) = true ∧
              SpecInt.inBounds pl.ptr.thin_pointer.addr .Unsigned (Target.ptrSize T) = true ∧
              SpecInt.inBounds (pl.ptr.thin_pointer.addr + size.bytes) .Unsigned (Target.ptrSize T) = true ∧
              branches[astSwitchTarget ctx.krate data d]? = some br⌝ ∗
            live_place_pts T pc.env pl dq (.Variant d vdata) ty ∗
            live_place_inbounds T pl size ∗
            (live_place_pts T pc.env pl dq (.Variant d vdata) ty -∗
              (∀ st_br : AstState T ctx ci br.statements,
                ⌜Thread.SameRuntime st.th st_br.th⌝ -∗
                LAstWP ctx ci TermPost F br.statements (LAstPost.switchBranch Q_join post) st_br) ∗
              (∀ th_br (st_rest : AstState T ctx ci rest),
                ⌜Thread.SameRuntime th_br st_rest.th⌝ -∗
                Q_join th_br -∗ LAstWP ctx ci TermPost F rest post st_rest))))) :
    ▷ P ⊢@{IProp GF}
      LAstWP ctx ci TermPost F (.Switch data branches :: rest) post st := by
  refine last_switch Q_join P ?_
  iintro HP %mScrut %mmScrut %⟨hScrutLow, hmmScrut_inst⟩
  obtain ⟨mPlace, ptOpt, hpl, hty_opt, rfl⟩ :=
    switchScrutLowers_enum_inv hscrut_eq henum hScrutLow
  cases hmmScrut_inst with
  | getDiscriminant _ _ mmPlace hpi _ =>
    ihave Hpl := hstep $$ HP %mPlace %mmPlace []
    · ipureintro; exact ⟨hpl, hpi⟩
    iapply (lval_getDiscriminant_live ctx.κ ci.γt ci.γf (threadWP pc.env TermPost) NoErrPost
      ci.tid (F₁ := F) (F₂ := F) st.th mmPlace
      (fun val _ => iprop(∃ (iv : Int) (br : MiniRust.LLBC.Block),
        ⌜val = .Int iv ∧ branches[astSwitchTarget ctx.krate data iv]? = some br⌝ ∗
        (∀ st_br : AstState T ctx ci br.statements,
          ⌜Thread.SameRuntime st.th st_br.th⌝ -∗
          LAstWP ctx ci TermPost F br.statements (LAstPost.switchBranch Q_join post) st_br) ∗
        (∀ th_br (st_rest : AstState T ctx ci rest),
          ⌜Thread.SameRuntime th_br st_rest.th⌝ -∗
          Q_join th_br -∗ LAstWP ctx ci TermPost F rest post st_rest)))
      _ BI.entails_refl)
    iapply (LPlaceWP_wand ctx.κ ci.γt ci.γf (threadWP pc.env TermPost) NoErrPost ci.tid) $$ [] Hpl
    · iintro %pl %ty ⟨%variants, %discr_ty, %disc, %size, %align, %dq, %d, %vdata, %br,
        %⟨hty_eq, hwf, hsb, haddr, hend, hbr_get⟩, Hpts, Hinb, Hcont⟩
      iexists variants, discr_ty, disc, size, align, dq, d, vdata
      isplitr; · ipureintro; exact ⟨hty_eq, hwf, hsb, haddr, hend⟩
      isplitl [Hpts]; · iexact Hpts
      isplitl [Hinb]; · iexact Hinb
      iintro Hpts'
      iexists d, br
      isplitr; · ipureintro; exact ⟨rfl, hbr_get⟩
      iapply Hcont $$ Hpts'
  | getDiscriminantNonEnum _ ptId mPt mmPlace _ hres hmne =>
    exfalso
    rcases hmEnum ptId mPt (hty_opt ptId rfl) hres with ⟨v, dt, d, sz, al, hEq⟩
    exact hmne v dt d sz al hEq

/-- Structured enum-discriminant `Switch` rule in `LAstWP` exposing `LValWP ... (.GetDiscriminant mmPlace)`,
    so `ExprValWP.lval_valueInst_getDiscriminant_{loc,loc_root,shr,loanShr,shr_acc,loanShr_acc}` compose
    directly on `locOwn` locals and `&Enum` shared borrows. -/
theorem last_switch_enum_val {ctx : AstFunCtx T GF pc sem} {ci : AstCallerInfo T ctx}
    {TermPost : TerminationInfo → IProp GF} {F : CoPset}
    {data : MiniRust.LLBC.SwitchData} {branches : List MiniRust.LLBC.Block}
    {rest : List MiniRust.LLBC.Statement} {post : LAstPost T GF}
    {st : AstState T ctx ci (.Switch data branches :: rest)}
    {p : LLBC.Place} {isMove : Bool}
    (hscrut_eq : data.scrutinee = if isMove then .Move p else .Copy p)
    (henum : isEnumPlaceTy ctx.krate p.ty = true)
    (hmEnum : ∀ ptId mPt,
      TyLowers ctx.krate ctx.ptrSize pc.bundle p.ty ptId →
      MiniRust.Poly.resolvePolyTy? T pc.bundle ctx.κ.monoEnv ptId = .ok mPt →
      ∃ variants dt d sz al, mPt = .Enum variants dt d sz al)
    (Q_join : Thread (BasicMem T) → IProp GF)
    (P : IProp GF)
    (hstep : P ⊢@{IProp GF}
      ∀ (mPlace : PolyPlaceExpr) (mmPlace : PlaceExpr),
        ⌜PlaceLowers ctx.krate ctx.ptrSize pc.bundle p mPlace ∧
          PlaceInstCore T pc.bundle pc.env.prog ctx.tbl ctx.κ.monoEnv false mPlace mmPlace⌝ -∗
        LValWP ctx.κ ci.γt ci.γf (threadWP pc.env TermPost) NoErrPost ci.tid ⊤ F F st.th
          (.GetDiscriminant mmPlace)
          (fun val _ => iprop(∃ (iv : Int) (br : MiniRust.LLBC.Block),
            ⌜val = .Int iv ∧ branches[astSwitchTarget ctx.krate data iv]? = some br⌝ ∗
            (∀ st_br : AstState T ctx ci br.statements,
              ⌜Thread.SameRuntime st.th st_br.th⌝ -∗
              LAstWP ctx ci TermPost F br.statements (LAstPost.switchBranch Q_join post) st_br) ∗
            (∀ th_br (st_rest : AstState T ctx ci rest),
              ⌜Thread.SameRuntime th_br st_rest.th⌝ -∗
              Q_join th_br -∗ LAstWP ctx ci TermPost F rest post st_rest)))) :
    ▷ P ⊢@{IProp GF}
      LAstWP ctx ci TermPost F (.Switch data branches :: rest) post st := by
  refine last_switch Q_join P ?_
  iintro HP %mScrut %mmScrut %⟨hScrutLow, hmmScrut_inst⟩
  obtain ⟨mPlace, ptOpt, hpl, hty_opt, rfl⟩ :=
    switchScrutLowers_enum_inv hscrut_eq henum hScrutLow
  cases hmmScrut_inst with
  | getDiscriminant _ _ mmPlace hpi _ =>
    iapply hstep $$ HP %mPlace %mmPlace []
    ipureintro; exact ⟨hpl, hpi⟩
  | getDiscriminantNonEnum _ ptId mPt mmPlace _ hres hmne =>
    exfalso
    rcases hmEnum ptId mPt (hty_opt ptId rfl) hres with ⟨v, dt, d, sz, al, hEq⟩
    exact hmne v dt d sz al hEq

/-! ## Section 3.4: Loops (`last_loop`, `last_loop_div`, `last_loop_empty_div`) -/

private theorem astStmtsLower_lookupBlock?_of_not_allowEmpty
    {krate : MiniRust.LLBC.Crate} {ptrSize : Nat}
    {bundle : PolyBundle} {pf : PolyFunction} {argCount : Nat} {userLocals : List Nat}
    {inCleanup canReturn : Bool} {expectedKind : BbKind}
    {disabledBrks : List Nat} {curBb stmtIdx : Nat} {exits : PolyStructuredExits}
    {ss : List MiniRust.LLBC.Statement}
    (hlower : AstStmtsLower krate ptrSize bundle pf argCount userLocals
      false inCleanup canReturn expectedKind disabledBrks curBb stmtIdx exits ss) :
    ∃ pbb, lookupBlock? pf.blocks curBb = some pbb := by
  induction ss generalizing inCleanup canReturn expectedKind disabledBrks curBb stmtIdx exits with
  | nil => cases hlower <;> exact ⟨_, by assumption⟩
  | cons _ _ ih =>
    cases hlower with
    | nop => exact ih (by assumption)
    | storageLiveSkip => exact ih (by assumption)
    | storageDeadSkip => exact ih (by assumption)
    | _ =>
      first
      | exact ⟨_, by assumption⟩
      | exact lookupBlock?_of_polyBlockStmtAtKind? (by assumption)

-- Mutual syntactic checks for structured `Break d` reachability and fallthrough.
mutual
  /-- Syntactic check that `Break d` occurs at a guaranteed-lowered position within `ss`
      (directly before any terminator, inside a `Switch` branch target, at `d + 1` inside a
      nested `Loop`, or in `rest` after a `Loop`/`Switch` that can fall through), ruling out
      `loopStmtDiv` (`0 ∈ disabledBrks`). -/
  def stmtsReachableBreakDepth (d : Nat) : List MiniRust.LLBC.Statement → Bool
    | [] => false
    | .Nop :: rest
    | .StorageLive _ :: rest
    | .StorageDead _ :: rest
    | .PlaceMention _ :: rest
    | .Assign _ _ :: rest
    | .SetDiscriminant _ _ :: rest
    | .Assert _ _ :: rest
    | .Call _ _ _ :: rest
    | .Drop _ _ _ _ :: rest => stmtsReachableBreakDepth d rest
    | .Break d' :: _ => d' == d
    | .Continue _ :: _
    | .Return :: _
    | .UndefinedBehavior :: _
    | .UnwindResume :: _
    | .UnwindTerminate _ :: _
    | .Panic _ _ :: _
    | .Unsupported _ :: _ => false
    | .Loop ⟨bodySs⟩ :: rest =>
        stmtsReachableBreakDepth (d + 1) bodySs ||
        (stmtsReachableBreakDepth 0 bodySs && stmtsReachableBreakDepth d rest)
    | .Switch data branches :: rest =>
        let branchReach := branches.attach.map (fun ⟨b, hb⟩ =>
          have : sizeOf b.statements < sizeOf branches := by
            have hmem := List.sizeOf_lt_of_mem hb
            cases b; dsimp only at hmem ⊢; simp only [MiniRust.LLBC.Block.mk.sizeOf_spec] at hmem; omega
          stmtsReachableBreakDepth d b.statements)
        let branchFall := branches.attach.map (fun ⟨b, hb⟩ =>
          have : sizeOf b.statements < sizeOf branches := by
            have hmem := List.sizeOf_lt_of_mem hb
            cases b; dsimp only at hmem ⊢; simp only [MiniRust.LLBC.Block.mk.sizeOf_spec] at hmem; omega
          stmtsCanFallthrough b.statements)
        let anyReach :=
          (branchReach[data.fallback]?.getD false) ||
          data.branches.any (fun p => branchReach[p.2]?.getD false)
        let anyFall :=
          (branchFall[data.fallback]?.getD false) ||
          data.branches.any (fun p => branchFall[p.2]?.getD false)
        anyReach || (anyFall && stmtsReachableBreakDepth d rest)
  termination_by ss => sizeOf ss

  def stmtsCanFallthrough : List MiniRust.LLBC.Statement → Bool
    | [] => true
    | .Nop :: rest
    | .StorageLive _ :: rest
    | .StorageDead _ :: rest
    | .PlaceMention _ :: rest
    | .Assign _ _ :: rest
    | .SetDiscriminant _ _ :: rest
    | .Assert _ _ :: rest
    | .Call _ _ _ :: rest
    | .Drop _ _ _ _ :: rest => stmtsCanFallthrough rest
    | .Break _ :: _
    | .Continue _ :: _
    | .Return :: _
    | .UndefinedBehavior :: _
    | .UnwindResume :: _
    | .UnwindTerminate _ :: _
    | .Panic _ _ :: _
    | .Unsupported _ :: _ => false
    | .Loop ⟨bodySs⟩ :: rest =>
        stmtsReachableBreakDepth 0 bodySs && stmtsCanFallthrough rest
    | .Switch data branches :: rest =>
        let branchFall := branches.attach.map (fun ⟨b, hb⟩ =>
          have : sizeOf b.statements < sizeOf branches := by
            have hmem := List.sizeOf_lt_of_mem hb
            cases b; dsimp only at hmem ⊢; simp only [MiniRust.LLBC.Block.mk.sizeOf_spec] at hmem; omega
          stmtsCanFallthrough b.statements)
        let anyFall :=
          (branchFall[data.fallback]?.getD false) ||
          data.branches.any (fun p => branchFall[p.2]?.getD false)
        anyFall && stmtsCanFallthrough rest
  termination_by ss => sizeOf ss
end

private theorem astSwitchCasesLower_get_branch_lower
    {krate : MiniRust.LLBC.Crate} {ptrSize : Nat}
    {bundle : PolyBundle} {pf : PolyFunction} {argCount : Nat} {userLocals : List Nat}
    {inCleanup canReturn : Bool} {expectedKind : BbKind} {disabledBrks : List Nat}
    {exits : PolyStructuredExits} {branches : List MiniRust.LLBC.Block}
    {cs : List (MiniRust.LLBC.ConstExpr × Nat)} {mcs : List (Int × Nat)}
    (hcases : AstSwitchCasesLower krate ptrSize bundle pf argCount userLocals
      inCleanup canReturn expectedKind disabledBrks exits branches cs mcs)
    {c : MiniRust.LLBC.ConstExpr} {idx : Nat} (hmem : (c, idx) ∈ cs) :
    ∃ tgtBb br, branches[idx]? = some br ∧
      AstStmtsLower krate ptrSize bundle pf argCount userLocals
        true inCleanup canReturn expectedKind disabledBrks tgtBb 0 exits br.statements := by
  induction cs generalizing mcs with
  | nil => simp at hmem
  | cons hd tl ih =>
    cases hcases with
    | cons _ _ _ _ _ _ _ _ _ tgtBb _ _ _ hbr hrest =>
      rcases List.mem_cons.mp hmem with heq | hmem'
      · cases heq
        cases hbr with
        | mk _ _ _ _ _ _ _ _ br hget hlow => exact ⟨tgtBb, br, hget, hlow⟩
      · exact ih hrest hmem'

mutual
  theorem stmtsReachableBreakDepth_not_disabled
      {krate : MiniRust.LLBC.Crate} {ptrSize : Nat}
      {bundle : PolyBundle} {pf : PolyFunction} {argCount : Nat} {userLocals : List Nat}
      {allowEmpty inCleanup canReturn : Bool} {expectedKind : BbKind}
      {disabledBrks : List Nat} {curBb stmtIdx d : Nat} {exits : PolyStructuredExits}
      {ss : List MiniRust.LLBC.Statement}
      (hreach : stmtsReachableBreakDepth d ss = true)
      (hlower : AstStmtsLower krate ptrSize bundle pf argCount userLocals
        allowEmpty inCleanup canReturn expectedKind disabledBrks curBb stmtIdx exits ss) :
      d ∉ disabledBrks := by
    match ss with
    | [] => simp [stmtsReachableBreakDepth] at hreach
    | s :: rest =>
      match s with
      | .Nop | .StorageLive _ | .StorageDead _ | .PlaceMention _ | .Assign _ _
      | .SetDiscriminant _ _ | .Assert _ _ | .Call _ _ _ | .Drop _ _ _ _ =>
        simp only [stmtsReachableBreakDepth] at hreach
        cases hlower <;> exact stmtsReachableBreakDepth_not_disabled (ss := rest) hreach (by assumption)
      | .Break d' =>
        simp only [stmtsReachableBreakDepth, beq_iff_eq] at hreach
        subst hreach
        rcases astStmtsLower_break_inv hlower with ⟨_, _, hnd, _⟩
        exact hnd
      | .Continue _ | .Return | .UndefinedBehavior | .UnwindResume | .UnwindTerminate _ | .Panic _ _ | .Unsupported _ =>
        simp [stmtsReachableBreakDepth] at hreach
      | .Loop ⟨bodySs⟩ =>
        simp only [stmtsReachableBreakDepth, Bool.or_eq_true, Bool.and_eq_true] at hreach
        rcases hreach with hbody_reach | ⟨h0_reach, hrest_reach⟩
        · have hbody_not_dis : d + 1 ∉ disabledBrks.map (· + 1) := by
            rcases astStmtsLower_loop_inv hlower with
              ⟨_, _, _, _, _, _, hbody, _⟩ | ⟨_, _, _, _, _, hbody⟩
            · exact stmtsReachableBreakDepth_not_disabled (ss := bodySs) hbody_reach hbody
            · have hnd0 : d + 1 ∉ (0 :: disabledBrks.map (· + 1)) :=
                stmtsReachableBreakDepth_not_disabled (ss := bodySs) hbody_reach hbody
              intro hmem; exact hnd0 (List.mem_cons_of_mem 0 hmem)
          intro hmem
          exact hbody_not_dis (List.mem_map.mpr ⟨d, hmem, rfl⟩)
        · rcases astStmtsLower_loop_inv hlower with
            ⟨_, _, _, _, _, _, _, hrest_low⟩ | ⟨_, _, _, _, _, hbody_low⟩
          · exact stmtsReachableBreakDepth_not_disabled (ss := rest) hrest_reach hrest_low
          · exact absurd (stmtsReachableBreakDepth_not_disabled (ss := bodySs) h0_reach hbody_low) (by simp)
      | .Switch data branches =>
        simp only [stmtsReachableBreakDepth, Bool.or_eq_true, Bool.and_eq_true, List.any_eq_true] at hreach
        rcases hreach with hbr_reach | ⟨hbr_fall, hrest_reach⟩
        · have hbrs : ∃ br : MiniRust.LLBC.Block, ∃ inCleanup' canReturn' kind' curBb' exits',
              br ∈ branches ∧
              stmtsReachableBreakDepth d br.statements = true ∧
              AstStmtsLower krate ptrSize bundle pf argCount userLocals
                true inCleanup' canReturn' kind' disabledBrks curBb' 0 exits' br.statements := by
            rcases astStmtsLower_switch_inv hlower with
              ⟨_, _, _, _, _, _, _, _, _, _, hcases, hfb, _⟩ |
              ⟨_, _, _, _, _, _, _, _, _, hcases, hfb⟩
            · rcases hbr_reach with hfb_reach | ⟨⟨c, idx⟩, hmem_db, hbr_r⟩
              · cases hfb with
                | mk _ _ _ _ _ _ _ tgtFb fb hget hlow =>
                  simp only [List.getElem?_map, List.getElem?_attach, hget, Option.map_some,
                    Option.pmap_some, Option.getD_some] at hfb_reach
                  exact ⟨fb, _, _, _, _, _, List.mem_of_getElem? hget, hfb_reach, hlow⟩
              · obtain ⟨tgtBb, br, hget, hlow⟩ := astSwitchCasesLower_get_branch_lower hcases hmem_db
                simp only [List.getElem?_map, List.getElem?_attach, hget, Option.map_some,
                  Option.pmap_some, Option.getD_some] at hbr_r
                exact ⟨br, _, _, _, _, _, List.mem_of_getElem? hget, hbr_r, hlow⟩
            · rcases hbr_reach with hfb_reach | ⟨⟨c, idx⟩, hmem_db, hbr_r⟩
              · cases hfb with
                | mk _ _ _ _ _ _ _ tgtFb fb hget hlow =>
                  simp only [List.getElem?_map, List.getElem?_attach, hget, Option.map_some,
                    Option.pmap_some, Option.getD_some] at hfb_reach
                  exact ⟨fb, _, _, _, _, _, List.mem_of_getElem? hget, hfb_reach, hlow⟩
              · obtain ⟨tgtBb, br, hget, hlow⟩ := astSwitchCasesLower_get_branch_lower hcases hmem_db
                simp only [List.getElem?_map, List.getElem?_attach, hget, Option.map_some,
                  Option.pmap_some, Option.getD_some] at hbr_r
                exact ⟨br, _, _, _, _, _, List.mem_of_getElem? hget, hbr_r, hlow⟩
          rcases hbrs with ⟨br, _, _, _, _, _, hmem_br, hreach_br, hlow_br⟩
          have hdec : sizeOf br.statements < 1 + (1 + sizeOf data + sizeOf branches) + sizeOf rest := by
            have hlt := List.sizeOf_lt_of_mem hmem_br
            cases br; dsimp only at hlt ⊢; simp only [MiniRust.LLBC.Block.mk.sizeOf_spec] at hlt; omega
          exact stmtsReachableBreakDepth_not_disabled (ss := br.statements) hreach_br hlow_br
        · rcases astStmtsLower_switch_inv hlower with
            ⟨_, _, _, _, _, _, _, _, _, _, _, _, hrest_low⟩ |
            ⟨_, _, _, _, _, _, _, _, _, hcases, hfb⟩
          · exact stmtsReachableBreakDepth_not_disabled (ss := rest) hrest_reach hrest_low
          · have hbrs : ∃ br : MiniRust.LLBC.Block, ∃ inCleanup' kind' curBb',
                br ∈ branches ∧
                stmtsCanFallthrough br.statements = true ∧
                AstStmtsLower krate ptrSize bundle pf argCount userLocals
                  true inCleanup' false kind' disabledBrks curBb' 0 (exits.withNormal none) br.statements := by
              rcases hbr_fall with hfb_f | ⟨⟨c, idx⟩, hmem_db, hbr_f⟩
              · cases hfb with
                | mk _ _ _ _ _ _ _ tgtFb fb hget hlow =>
                  simp only [List.getElem?_map, List.getElem?_attach, hget, Option.map_some,
                    Option.pmap_some, Option.getD_some] at hfb_f
                  exact ⟨fb, _, _, _, List.mem_of_getElem? hget, hfb_f, hlow⟩
              · obtain ⟨tgtBb, br, hget, hlow⟩ := astSwitchCasesLower_get_branch_lower hcases hmem_db
                simp only [List.getElem?_map, List.getElem?_attach, hget, Option.map_some,
                  Option.pmap_some, Option.getD_some] at hbr_f
                exact ⟨br, _, _, _, List.mem_of_getElem? hget, hbr_f, hlow⟩
            rcases hbrs with ⟨br, _, _, _, hmem_br, hfall_br, hlow_br⟩
            have hdec : sizeOf br.statements < 1 + (1 + sizeOf data + sizeOf branches) + sizeOf rest := by
              have hlt := List.sizeOf_lt_of_mem hmem_br
              cases br; dsimp only at hlt ⊢; simp only [MiniRust.LLBC.Block.mk.sizeOf_spec] at hlt; omega
            exact absurd (stmtsCanFallthrough_normal_ne_none (ss := br.statements) hfall_br hlow_br rfl) (by simp)
  termination_by sizeOf ss
  decreasing_by
    all_goals
      simp_wf
      try (first | exact hdec | omega)

  theorem stmtsCanFallthrough_normal_ne_none
      {krate : MiniRust.LLBC.Crate} {ptrSize : Nat}
      {bundle : PolyBundle} {pf : PolyFunction} {argCount : Nat} {userLocals : List Nat}
      {allowEmpty inCleanup canReturn : Bool} {expectedKind : BbKind}
      {disabledBrks : List Nat} {curBb stmtIdx : Nat} {exits : PolyStructuredExits}
      {ss : List MiniRust.LLBC.Statement}
      (hfall : stmtsCanFallthrough ss = true)
      (hlower : AstStmtsLower krate ptrSize bundle pf argCount userLocals
        allowEmpty inCleanup canReturn expectedKind disabledBrks curBb stmtIdx exits ss)
      (hcr : canReturn = false) :
      exits.normal ≠ none := by
    match ss with
    | [] =>
      cases hcr
      cases hlower <;> simp [*]
    | s :: rest =>
      match s with
      | .Nop | .StorageLive _ | .StorageDead _ | .PlaceMention _ | .Assign _ _
      | .SetDiscriminant _ _ | .Assert _ _ | .Call _ _ _ | .Drop _ _ _ _ =>
        simp only [stmtsCanFallthrough] at hfall
        cases hlower <;>
          exact stmtsCanFallthrough_normal_ne_none (ss := rest) hfall (by assumption) hcr
      | .Break _ | .Continue _ | .Return | .UndefinedBehavior | .UnwindResume
      | .UnwindTerminate _ | .Panic _ _ | .Unsupported _ =>
        simp [stmtsCanFallthrough] at hfall
      | .Loop ⟨bodySs⟩ =>
        simp only [stmtsCanFallthrough, Bool.and_eq_true] at hfall
        rcases hfall with ⟨h0_reach, hrest_fall⟩
        rcases astStmtsLower_loop_inv hlower with
          ⟨_, _, _, _, _, _, _, hrest_low⟩ | ⟨_, _, _, _, _, hbody_low⟩
        · exact stmtsCanFallthrough_normal_ne_none (ss := rest) hrest_fall hrest_low hcr
        · exact absurd (stmtsReachableBreakDepth_not_disabled (ss := bodySs) h0_reach hbody_low) (by simp)
      | .Switch data branches =>
        simp only [stmtsCanFallthrough, Bool.and_eq_true, Bool.or_eq_true, List.any_eq_true] at hfall
        rcases hfall with ⟨hbr_fall, hrest_fall⟩
        rcases astStmtsLower_switch_inv hlower with
          ⟨_, _, _, _, _, _, _, _, _, _, _, _, hrest_low⟩ |
          ⟨_, _, _, _, _, _, _, _, _, hcases, hfb⟩
        · exact stmtsCanFallthrough_normal_ne_none (ss := rest) hrest_fall hrest_low hcr
        · have hbrs : ∃ br : MiniRust.LLBC.Block, ∃ inCleanup' kind' curBb',
              br ∈ branches ∧
              stmtsCanFallthrough br.statements = true ∧
              AstStmtsLower krate ptrSize bundle pf argCount userLocals
                true inCleanup' false kind' disabledBrks curBb' 0 (exits.withNormal none) br.statements := by
            rcases hbr_fall with hfb_f | ⟨⟨c, idx⟩, hmem_db, hbr_f⟩
            · cases hfb with
              | mk _ _ _ _ _ _ _ tgtFb fb hget hlow =>
                simp only [List.getElem?_map, List.getElem?_attach, hget, Option.map_some,
                  Option.pmap_some, Option.getD_some] at hfb_f
                exact ⟨fb, _, _, _, List.mem_of_getElem? hget, hfb_f, hlow⟩
            · obtain ⟨tgtBb, br, hget, hlow⟩ := astSwitchCasesLower_get_branch_lower hcases hmem_db
              simp only [List.getElem?_map, List.getElem?_attach, hget, Option.map_some,
                Option.pmap_some, Option.getD_some] at hbr_f
              exact ⟨br, _, _, _, List.mem_of_getElem? hget, hbr_f, hlow⟩
          rcases hbrs with ⟨br, _, _, _, hmem_br, hfall_br, hlow_br⟩
          have hdec : sizeOf br.statements < 1 + (1 + sizeOf data + sizeOf branches) + sizeOf rest := by
            have hlt := List.sizeOf_lt_of_mem hmem_br
            cases br; dsimp only at hlt ⊢; simp only [MiniRust.LLBC.Block.mk.sizeOf_spec] at hlt; omega
          exact absurd (stmtsCanFallthrough_normal_ne_none (ss := br.statements) hfall_br hlow_br rfl) (by simp)
  termination_by sizeOf ss
  decreasing_by
    all_goals
      simp_wf
      try (first | exact hdec | omega)
end

-- Lift `AstExitsMatch` to `fun bb th' => LCfgWP ... outerExits th' ∨ outerExits bb th'`.
private theorem astExitsMatch_or_right
    (ctx : AstFunCtx T GF pc sem) (ci : AstCallerInfo T ctx)
    (TermPost : TerminationInfo → IProp GF) (F : CoPset)
    {exits : PolyStructuredExits} {post : LAstPost T GF}
    {outerExits : BbName → Thread (BasicMem T) → IProp GF} :
    AstExitsMatch exits post outerExits ⊢@{IProp GF}
      AstExitsMatch exits post
        (fun bb th' => iprop(LCfgWP ctx.κ ci.γt ci.γf TermPost ci.tid F outerExits th' ∨ outerExits bb th')) := by
  dsimp only [AstExitsMatch]
  iintro ⟨Hret, Habort, Hbrk, Hcont⟩
  isplitl [Hret]
  · iintro %rb %th' %hc Hp; iright; iapply Hret $$ [] Hp; ipureintro; exact hc
  isplitl [Habort]
  · iintro %ab %th' %hc Hp; iright; iapply Habort $$ [] Hp; ipureintro; exact hc
  isplitl [Hbrk]
  · iintro %d %bb %th' %hc Hp; iright; iapply Hbrk $$ [] Hp; ipureintro; exact hc
  · iintro %d %cb %th' %hc Hp; iright; iapply Hcont $$ [] Hp; ipureintro; exact hc

/-- Postcondition wrapper used by `last_loop`, attaching `AstThreadAtEntry` to `brk 0` and
    `cont 0` while leaving `normal`, `ret`, `abort`, and outer `d + 1` exits clean. -/
@[reducible] def astLoopPost {ctx : AstFunCtx T GF pc sem} (ci : AstCallerInfo T ctx)
    (post : LAstPost T GF) (cont Q_after : Thread (BasicMem T) → IProp GF) : LAstPost T GF where
  normal := cont
  ret    := post.ret
  abort  := post.abort
  brk    := fun d th => match d with
    | 0 => iprop(⌜AstThreadAtEntry ctx ci th⌝ ∗ Q_after th)
    | d' + 1 => post.brk d' th
  cont   := fun d th => match d with
    | 0 => iprop(⌜AstThreadAtEntry ctx ci th⌝ ∗ cont th)
    | d' + 1 => post.cont d' th

/-- Convenience `Break 0` rule inside `last_loop` (`astLoopPost`). -/
theorem last_break_loop {ctx : AstFunCtx T GF pc sem} {ci : AstCallerInfo T ctx}
    {TermPost : TerminationInfo → IProp GF} {F : CoPset}
    {deadRest : List MiniRust.LLBC.Statement} {post : LAstPost T GF}
    {cont Q_after : Thread (BasicMem T) → IProp GF}
    {st : AstState T ctx ci (.Break 0 :: deadRest)}
    (P : IProp GF)
    (hstep : P ⊢@{IProp GF}
      ∀ th', ⌜Thread.SameRuntime st.th th'⌝ -∗ Q_after th') :
    P ⊢@{IProp GF}
      LAstWP ctx ci TermPost F (.Break 0 :: deadRest)
        (astLoopPost ci post cont Q_after) st := by
  iapply (last_break (d := 0) P)
  iintro HP %th' %⟨hsame, hat⟩
  dsimp only [astLoopPost]
  isplitr; · ipureintro; exact hat
  iapply hstep $$ HP
  ipureintro; exact hsame

/-- Convenience `Continue 0` rule inside `last_loop` / `last_loop_div` (`astLoopPost`). -/
theorem last_continue_loop {ctx : AstFunCtx T GF pc sem} {ci : AstCallerInfo T ctx}
    {TermPost : TerminationInfo → IProp GF} {F : CoPset}
    {deadRest : List MiniRust.LLBC.Statement} {post : LAstPost T GF}
    {cont Q_after : Thread (BasicMem T) → IProp GF}
    {st : AstState T ctx ci (.Continue 0 :: deadRest)}
    (P : IProp GF)
    (hstep : P ⊢@{IProp GF}
      ∀ th', ⌜Thread.SameRuntime st.th th'⌝ -∗ cont th') :
    P ⊢@{IProp GF}
      LAstWP ctx ci TermPost F (.Continue 0 :: deadRest)
        (astLoopPost ci post cont Q_after) st := by
  iapply (last_continue (d := 0) P)
  iintro HP %th' %⟨hsame, hat⟩
  dsimp only [astLoopPost]
  isplitr; · ipureintro; exact hat
  iapply hstep $$ HP
  ipureintro; exact hsame

/-- Later-guarded `Continue 0` rule inside `last_loop` / `last_loop_div` (`astLoopPost`). -/
theorem last_continue_loop_later {ctx : AstFunCtx T GF pc sem} {ci : AstCallerInfo T ctx}
    {TermPost : TerminationInfo → IProp GF} {F : CoPset}
    {deadRest : List MiniRust.LLBC.Statement} {post : LAstPost T GF}
    {cont Q_after : Thread (BasicMem T) → IProp GF}
    {st : AstState T ctx ci (.Continue 0 :: deadRest)}
    (P : IProp GF)
    (hstep : P ⊢@{IProp GF}
      ▷ ∀ th', ⌜Thread.SameRuntime st.th th'⌝ -∗ cont th') :
    P ⊢@{IProp GF}
      LAstWP ctx ci TermPost F (.Continue 0 :: deadRest)
        (astLoopPost ci post cont Q_after) st := by
  iapply (last_continue_later (d := 0) P)
  iintro HP
  ihave H := hstep $$ HP
  inext
  iintro %th' %⟨hsame, hat⟩
  dsimp only [astLoopPost]
  isplitr; · ipureintro; exact hat
  iapply H
  ipureintro; exact hsame

/-- General `Thread`-indexed Löb loop rule in `LAstWP` for loops with a reachable `Break 0`
    (`stmtsReachableBreakDepth 0 body.statements = true`), eliminating all CFG block IDs while
    threading linear resources through `Q_after` and `Rf`.
    Unlike `last_loop`, `Inv : Thread (BasicMem T) → IProp GF` is indexed by the thread at the
    loop header (`st_body.th`) and drops `Thread.SameRuntime st_body.th th_end` across the
    back-edge, so loop bodies may reallocate or reuse local stack slots via `StorageLive`. -/
theorem last_loop_loeb {ctx : AstFunCtx T GF pc sem} {ci : AstCallerInfo T ctx}
    {TermPost : TerminationInfo → IProp GF} {F : CoPset}
    {body : MiniRust.LLBC.Block}
    {rest : List MiniRust.LLBC.Statement} {post : LAstPost T GF}
    {st : AstState T ctx ci (.Loop body :: rest)}
    (hbrk : stmtsReachableBreakDepth 0 body.statements = true)
    (Inv : Thread (BasicMem T) → IProp GF) (Q_after : Thread (BasicMem T) → IProp GF)
    (P : IProp GF)
    (hstep : P ⊢@{IProp GF}
      (∀ th0, ⌜Thread.SameRuntime st.th th0 ∧ AstThreadAtEntry ctx ci th0⌝ -∗ Inv th0) ∗
      (□ ∀ (st_body : AstState T ctx ci body.statements)
          (cont : Thread (BasicMem T) → IProp GF),
        ⌜AstThreadAtEntry ctx ci st_body.th⌝ -∗
        Inv st_body.th -∗
        (▷ ∀ th_end,
          (∀ th_next, ⌜Thread.SameRuntime th_end th_next ∧ AstThreadAtEntry ctx ci th_next⌝ -∗
            Inv th_next) -∗
          cont th_end) -∗
        LAstWP ctx ci TermPost F body.statements
          (astLoopPost ci post cont Q_after) st_body) ∗
      (∀ th_brk (st_rest : AstState T ctx ci rest),
        ⌜Thread.SameRuntime th_brk st_rest.th⌝ -∗
        Q_after th_brk -∗ LAstWP ctx ci TermPost F rest post st_rest)) :
    ▷ P ⊢@{IProp GF}
      LAstWP ctx ci TermPost F (.Loop body :: rest) post st := by
  iintro HP
  unfold LAstWP
  iintro %Rf %tail %pos %outerExits HRf #HExits Hcont
  have hth_eq := pos.hth_eq
  let TailCont : IProp GF := iprop(
    ∀ (th' : Thread (BasicMem T)) (pos' : AstPos T ctx ci th' tail),
      ⌜pos'.exits = pos.exits ∧ pos'.inCleanup = pos.inCleanup ∧ pos'.canReturn = pos.canReturn ∧
        pos'.expectedKind = pos.expectedKind ∧ pos'.disabledBrks = pos.disabledBrks⌝ -∗
      Rf -∗ post.normal th' -∗ LCfgWP ctx.κ ci.γt ci.γf TermPost ci.tid F outerExits th')
  let AfterCont : IProp GF := iprop(
    ∀ th_brk (st_rest : AstState T ctx ci rest),
      ⌜Thread.SameRuntime th_brk st_rest.th⌝ -∗
      Q_after th_brk -∗ LAstWP ctx ci TermPost F rest post st_rest)
  rcases astStmtsLower_loop_inv pos.hlower with
    ⟨headerBb, afterBb, fullSs, hpbb2, _, hdrop, hbody, hrest⟩ |
    ⟨_, _, _, _, _, hbody⟩
  · have hpbb_eq : pos.pbb = PolyBasicBlock.mk fullSs (.Goto headerBb) pos.expectedKind := by
      rw [pos.hpbb] at hpbb2; exact Option.some.inj hpbb2
    have hisDrop : isPolyDropTerm pos.pbb.terminator = false := by rw [hpbb_eq]; rfl
    have hdrop_pos : List.drop pos.stmtIdx pos.pbb.statements = [] := by rw [hpbb_eq]; exact hdrop
    obtain ⟨hblk, hlen, hti, _⟩ := astPos_block_end_standard pos hisDrop hdrop_pos
    rw [hpbb_eq] at hti
    have hmterm : pos.mbb.terminator = .Goto ⟨mkName headerBb⟩ := termInst_goto_eq hti
    have hbody_reg : AstStmtsLower ctx.krate ctx.ptrSize pc.bundle ctx.pf ctx.sb.argCount
        (ctx.sb.locals.map (fun l => l.index)) false pos.inCleanup false .Regular
        (pos.disabledBrks.map (· + 1)) headerBb 0
        (pos.exits.enterLoop afterBb headerBb) body.statements := by
      rw [← pos.hreg]; exact hbody
    have hrest_reg : AstStmtsLower ctx.krate ctx.ptrSize pc.bundle ctx.pf ctx.sb.argCount
        (ctx.sb.locals.map (fun l => l.index)) true pos.inCleanup pos.canReturn .Regular
        pos.disabledBrks afterBb 0 pos.exits (rest ++ tail) := by
      rw [← pos.hreg]; exact hrest
    obtain ⟨pbb_h, hpbb_h⟩ := astStmtsLower_lookupBlock?_of_not_allowEmpty hbody_reg
    obtain ⟨pbb_a, hpbb_a⟩ := astStmtsLower_lookupBlock? pos.hnormal_blk hrest_reg
    have hret_body : (pos.exits.enterLoop afterBb headerBb).ret = none := pos.hret_none
    have hnorm_body : ∀ nb, (pos.exits.enterLoop afterBb headerBb).normal = some nb →
        ∃ pbb, lookupBlock? ctx.pf.blocks nb = some pbb := by
      intro nb hnb
      simp only [Option.some.injEq] at hnb
      subst hnb; exact ⟨pbb_h, hpbb_h⟩
    let th_h0 : Thread (BasicMem T) :=
      { stack := ci.callers ++ [ci.caller_fr] ++ [pos.fr.jumpToBlock ⟨mkName headerBb⟩],
        state := .Enabled, unwind_payloads := ci.up }
    have hjmp_raw :
        ({ stack := ci.callers ++ [ci.caller_fr] ++ [pos.fr], state := .Enabled, unwind_payloads := ci.up } :
          Thread (BasicMem T)).jumpToBlock ⟨mkName headerBb⟩ = .ret th_h0 :=
      Thread.jumpToBlock_append_singleton (ci.callers ++ [ci.caller_fr]) pos.fr .Enabled ci.up ⟨mkName headerBb⟩
    have hjmp_st : st.th.jumpToBlock ⟨mkName headerBb⟩ = .ret th_h0 := by
      conv => lhs; rw [hth_eq]
      exact hjmp_raw
    have hsame_h0 : Thread.SameRuntime st.th th_h0 :=
      AstThreadAtEntry.toSameRuntime pos ⟨mkName headerBb⟩ hjmp_st
    have hat_h0 : AstThreadAtEntry ctx ci th_h0 :=
      AstThreadAtEntry.of_pos_jumpToBlock pos ⟨mkName headerBb⟩ hjmp_st
    have hcur_h0 : th_h0.curBlock? = some ⟨mkName headerBb⟩ :=
      Thread.curBlock?_append_singleton (ci.callers ++ [ci.caller_fr])
        (pos.fr.jumpToBlock ⟨mkName headerBb⟩) .Enabled ci.up
    conv => rhs; rw [hth_eq]
    iapply (lcfg_goto ctx.κ ci.γt ci.γf TermPost ci.tid outerExits (ci.callers ++ [ci.caller_fr])
      pos.fr ci.up pos.mbb ⟨mkName headerBb⟩ hblk hlen hmterm)
    inext
    ihave ⟨Hinv0_fn, #Hbody, Hafter⟩ := hstep $$ HP
    ihave Hinv0 := Hinv0_fn $$ []
    · ipureintro; exact ⟨hsame_h0, hat_h0⟩
    let InvCfg (th_h : Thread (BasicMem T)) : IProp GF :=
      iprop(⌜AstThreadAtEntry ctx ci th_h⌝ ∗ Inv th_h ∗ Rf ∗ TailCont ∗ AfterCont)
    let outerExits_loop : BbName → Thread (BasicMem T) → IProp GF :=
      fun bb th' =>
        iprop(LCfgWP ctx.κ ci.γt ci.γf TermPost ci.tid F outerExits th' ∨ outerExits bb th')
    iapply (LCfgWP_loop ctx.κ ci.γt ci.γf TermPost ci.tid F ⟨mkName headerBb⟩ InvCfg outerExits)
    · imodintro
      iintro %th_h %hcur_h ⟨%hat_h, Hinv_h, HRf_h, Htail_h, Hafter_h⟩ Hih
      let pos_h : AstPos T ctx ci th_h (body.statements ++ []) :=
        astPos_of_entry hat_h hcur_h hpbb_h rfl hret_body hnorm_body
          (List.append_nil body.statements ▸ hbody_reg)
      let st_body : AstState T ctx ci body.statements := ⟨th_h, ⟨[], ⟨pos_h⟩⟩⟩
      let InvUpd (th_end : Thread (BasicMem T)) : IProp GF :=
        iprop(∀ th_next, ⌜Thread.SameRuntime th_end th_next ∧ AstThreadAtEntry ctx ci th_next⌝ -∗
          Inv th_next)
      let contLoop (th_end : Thread (BasicMem T)) : IProp GF :=
        iprop(∀ th', ⌜th'.curBlock? = some ⟨mkName headerBb⟩ ∧ AstThreadAtEntry ctx ci th'⌝ -∗
          Inv th' -∗ Rf -∗ TailCont -∗ AfterCont -∗
          LCfgWP ctx.κ ci.γt ci.γf TermPost ci.tid F outerExits th')
      let contWrap (th_end : Thread (BasicMem T)) : IProp GF :=
        iprop(InvUpd th_end ∗ contLoop th_end)
      have hback_step :
          (▷ ∀ th', ⌜th'.curBlock? = some ⟨mkName headerBb⟩⌝ -∗ InvCfg th' -∗
            LCfgWP ctx.κ ci.γt ci.γf TermPost ci.tid F outerExits th') ⊢@{IProp GF}
          ▷ ∀ th_end, InvUpd th_end -∗ contWrap th_end := by
        iintro Hih'
        inext
        iintro %th_end Hinv_upd
        isplitl [Hinv_upd]; · iexact Hinv_upd
        iintro %th' %⟨hcur', hat'⟩ Hinv_t HRf_n Htail_n Hafter_n
        iapply Hih' $$ [] [Hinv_t HRf_n Htail_n Hafter_n]
        · ipureintro; exact hcur'
        · isplitr; · ipureintro; exact hat'
          iframe Hinv_t HRf_n Htail_n Hafter_n
      ihave Hback := hback_step $$ Hih
      ihave Hwp_body := Hbody $$ %st_body %contWrap [] Hinv_h Hback
      · ipureintro; exact hat_h
      iapply (LCfgWP_seq ctx.κ ci.γt ci.γf TermPost ci.tid outerExits_loop outerExits th_h)
      isplitl [Hwp_body HRf_h Htail_h Hafter_h]
      · iapply (last_wp_elim (st := st_body)
          (exits0 := pos.exits.enterLoop afterBb headerBb)
          (inCleanup0 := pos.inCleanup) (canReturn0 := false)
          (expectedKind0 := BbKind.Regular) (disabledBrks0 := pos.disabledBrks.map (· + 1))
          iprop(Rf ∗ TailCont ∗ AfterCont) [] pos_h outerExits_loop rfl
          ⟨rfl, rfl, rfl, rfl, rfl⟩) $$ Hwp_body [HRf_h Htail_h Hafter_h]
        · iframe HRf_h Htail_h Hafter_h
        · imodintro
          have hax := astExitsMatch_enterLoop (exits := pos.exits) (post := post)
            (outerExits := outerExits_loop) Rf iprop(TailCont ∗ AfterCont) afterBb headerBb
            contWrap
            (fun th => iprop(⌜AstThreadAtEntry ctx ci th⌝ ∗ contWrap th))
            (fun th => iprop(⌜AstThreadAtEntry ctx ci th⌝ ∗ Q_after th))
          dsimp only [astLoopPost] at hax ⊢
          iapply hax
          isplitl []
          · iapply (astExitsMatch_or_right ctx ci TermPost F)
            iexact HExits
          isplitl []
          · iintro !> %th_brk %hcur_brk HRf_b ⟨Htail_b, Hafter_b⟩ ⟨%hat_brk, HQ_after⟩
            ileft
            let pos_brk : AstPos T ctx ci th_brk (rest ++ tail) :=
              astPos_of_entry hat_brk hcur_brk hpbb_a rfl pos.hret_none pos.hnormal_blk hrest_reg
            let st_rest : AstState T ctx ci rest := ⟨th_brk, ⟨tail, ⟨pos_brk⟩⟩⟩
            ihave Hwp_rest := Hafter_b $$ %th_brk %st_rest [] HQ_after
            · ipureintro; exact hat_brk.sameRuntime_refl
            iapply (last_wp_elim (st := st_rest)
              (exits0 := pos.exits) (inCleanup0 := pos.inCleanup) (canReturn0 := pos.canReturn)
              (expectedKind0 := pos.expectedKind) (disabledBrks0 := pos.disabledBrks)
              Rf tail pos_brk outerExits rfl ⟨rfl, rfl, rfl, pos.hreg.symm, rfl⟩) $$ Hwp_rest HRf_b
            · imodintro; iexact HExits
            · iexact Htail_b
          · iintro !> %th' %hcur' HRf_c ⟨Htail_c, Hafter_c⟩ ⟨%hat', Hinv_upd, HcontLoop⟩
            ileft
            ihave Hinv_t := Hinv_upd $$ []
            · ipureintro; exact ⟨hat'.sameRuntime_refl, hat'⟩
            iapply HcontLoop $$ [] Hinv_t HRf_c Htail_c Hafter_c
            ipureintro; exact ⟨hcur', hat'⟩
        · iintro %th_end %pos_end %⟨hpe_ex, hpe_in, _, _, _⟩
            ⟨HRf_e, Htail_e, Hafter_e⟩ ⟨Hinv_upd, HcontLoop⟩
          have hnorm_end : pos_end.exits.normal = some headerBb := by rw [hpe_ex]
          have hret_end : (pos.exits.enterLoop afterBb headerBb).ret = none := pos.hret_none
          have hbody_in : AstStmtsLower ctx.krate ctx.ptrSize pc.bundle ctx.pf ctx.sb.argCount
              (ctx.sb.locals.map (fun l => l.index)) false pos_end.inCleanup false .Regular
              (pos.disabledBrks.map (· + 1)) headerBb 0
              (pos.exits.enterLoop afterBb headerBb) body.statements := by
            rw [hpe_in]; exact hbody_reg
          iapply (astPos_step_normal_exit pos_end hnorm_end hpbb_h hret_end hnorm_body
            (List.append_nil body.statements ▸ hbody_in)
            iprop(Rf ∗ TailCont ∗ AfterCont ∗ InvUpd th_end ∗ contLoop th_end))
          · intro th' pos' hsame' hat' hcur' _
            iintro ⟨HRf', Htail', Hafter', Hinv_upd', Hcl⟩
            iapply (LCfgWP_exit ctx.κ ci.γt ci.γf TermPost ci.tid outerExits_loop ⟨mkName headerBb⟩ th')
            isplitr; · ipureintro; exact hcur'
            ileft
            ihave Hinv' := Hinv_upd' $$ []
            · ipureintro; exact ⟨hsame', hat'⟩
            iapply Hcl $$ [] Hinv' HRf' Htail' Hafter'
            ipureintro; exact ⟨hcur', hat'⟩
          · iframe HRf_e Htail_e Hafter_e Hinv_upd HcontLoop
      iintro %bb %th' %hcur' (Hcfg | Hex)
      · iexact Hcfg
      · iapply (LCfgWP_exit ctx.κ ci.γt ci.γf TermPost ci.tid outerExits bb th')
        isplitr [Hex]; · ipureintro; exact hcur'
        iexact Hex
    · ipureintro; exact hcur_h0
    · isplitr; · ipureintro; exact hat_h0
      iframe Hinv0 HRf Hcont Hafter
  · exact absurd (stmtsReachableBreakDepth_not_disabled hbrk hbody) (by simp)

/-- Structured Löb loop rule in `LAstWP` for loops with a reachable `Break 0`
    (`stmtsReachableBreakDepth 0 body.statements = true`), with thread-independent invariant
    `Inv : IProp GF` preserving `Thread.SameRuntime st.th st_body.th`.
    Derived as a direct corollary of `last_loop_loeb`. -/
theorem last_loop {ctx : AstFunCtx T GF pc sem} {ci : AstCallerInfo T ctx}
    {TermPost : TerminationInfo → IProp GF} {F : CoPset}
    {body : MiniRust.LLBC.Block}
    {rest : List MiniRust.LLBC.Statement} {post : LAstPost T GF}
    {st : AstState T ctx ci (.Loop body :: rest)}
    (hbrk : stmtsReachableBreakDepth 0 body.statements = true)
    (Inv : IProp GF) (Q_after : Thread (BasicMem T) → IProp GF)
    (P : IProp GF)
    (hstep : P ⊢@{IProp GF}
      Inv ∗
      (□ ∀ (st_body : AstState T ctx ci body.statements)
          (cont : Thread (BasicMem T) → IProp GF),
        ⌜Thread.SameRuntime st.th st_body.th⌝ -∗
        Inv -∗
        (▷ ∀ th_end, ⌜Thread.SameRuntime st_body.th th_end⌝ -∗ Inv -∗ cont th_end) -∗
        LAstWP ctx ci TermPost F body.statements
          (astLoopPost ci post cont Q_after) st_body) ∗
      (∀ th_brk (st_rest : AstState T ctx ci rest),
        ⌜Thread.SameRuntime th_brk st_rest.th⌝ -∗
        Q_after th_brk -∗ LAstWP ctx ci TermPost F rest post st_rest)) :
    ▷ P ⊢@{IProp GF}
      LAstWP ctx ci TermPost F (.Loop body :: rest) post st := by
  let Inv' : Thread (BasicMem T) → IProp GF := fun th => iprop(⌜Thread.SameRuntime st.th th⌝ ∗ Inv)
  iapply (last_loop_loeb hbrk Inv' Q_after P)
  iintro HP
  ihave ⟨Hinv0, #Hbody, Hafter⟩ := hstep $$ HP
  isplitl [Hinv0]
  · iintro %_ %⟨hsame0, _⟩
    isplitr; · ipureintro; exact hsame0
    iexact Hinv0
  isplitl []
  · iintro !> %st_body %cont %_ ⟨%hsame_body, Hinv_body⟩ Hcont
    iapply Hbody $$ %st_body %cont [] Hinv_body [Hcont]
    · ipureintro; exact hsame_body
    · inext
      iintro %th_end %hsame_end Hinv_end
      iapply Hcont $$ %th_end [Hinv_end]
      iintro %_ %⟨hsame_next, _⟩
      isplitr; · ipureintro; exact (hsame_body.trans hsame_end).trans hsame_next
      iexact Hinv_end
  · iexact Hafter

/-- General `Thread`-indexed Löb loop rule in `LAstWP` for diverging / non-breaking loops
    (`last_loop_div_loeb`), covering both `loopStmtCont` and `loopStmtDiv` (`brk 0 = False`),
    and dropping `Thread.SameRuntime` across the back-edge. -/
theorem last_loop_div_loeb {ctx : AstFunCtx T GF pc sem} {ci : AstCallerInfo T ctx}
    {TermPost : TerminationInfo → IProp GF} {F : CoPset}
    {body : MiniRust.LLBC.Block}
    {deadRest : List MiniRust.LLBC.Statement} {post : LAstPost T GF}
    {st : AstState T ctx ci (.Loop body :: deadRest)}
    (Inv : Thread (BasicMem T) → IProp GF) (P : IProp GF)
    (hstep : P ⊢@{IProp GF}
      (∀ th0, ⌜Thread.SameRuntime st.th th0 ∧ AstThreadAtEntry ctx ci th0⌝ -∗ Inv th0) ∗
      (□ ∀ (st_body : AstState T ctx ci body.statements)
          (cont : Thread (BasicMem T) → IProp GF),
        ⌜AstThreadAtEntry ctx ci st_body.th⌝ -∗
        Inv st_body.th -∗
        (▷ ∀ th_end,
          (∀ th_next, ⌜Thread.SameRuntime th_end th_next ∧ AstThreadAtEntry ctx ci th_next⌝ -∗
            Inv th_next) -∗
          cont th_end) -∗
        LAstWP ctx ci TermPost F body.statements
          (astLoopPost ci post cont (fun _ => iprop(False))) st_body)) :
    ▷ P ⊢@{IProp GF}
      LAstWP ctx ci TermPost F (.Loop body :: deadRest) post st := by
  iintro HP
  unfold LAstWP
  iintro %Rf %tail %pos %outerExits HRf #HExits _
  have hth_eq := pos.hth_eq
  let outerExits_loop : BbName → Thread (BasicMem T) → IProp GF :=
    fun bb th' =>
      iprop(LCfgWP ctx.κ ci.γt ci.γf TermPost ci.tid F outerExits th' ∨ outerExits bb th')
  rcases astStmtsLower_loop_inv pos.hlower with
    ⟨headerBb, afterBb, fullSs, hpbb2, _, hdrop, hbody, _⟩ |
    ⟨headerBb, fullSs, hpbb2, _, hdrop, hbody⟩
  · have hpbb_eq : pos.pbb = PolyBasicBlock.mk fullSs (.Goto headerBb) pos.expectedKind := by
      rw [pos.hpbb] at hpbb2; exact Option.some.inj hpbb2
    have hisDrop : isPolyDropTerm pos.pbb.terminator = false := by rw [hpbb_eq]; rfl
    have hdrop_pos : List.drop pos.stmtIdx pos.pbb.statements = [] := by rw [hpbb_eq]; exact hdrop
    obtain ⟨hblk, hlen, hti, _⟩ := astPos_block_end_standard pos hisDrop hdrop_pos
    rw [hpbb_eq] at hti
    have hmterm : pos.mbb.terminator = .Goto ⟨mkName headerBb⟩ := termInst_goto_eq hti
    have hbody_reg : AstStmtsLower ctx.krate ctx.ptrSize pc.bundle ctx.pf ctx.sb.argCount
        (ctx.sb.locals.map (fun l => l.index)) false pos.inCleanup false .Regular
        (pos.disabledBrks.map (· + 1)) headerBb 0
        (pos.exits.enterLoop afterBb headerBb) body.statements := by
      rw [← pos.hreg]; exact hbody
    obtain ⟨pbb_h, hpbb_h⟩ := astStmtsLower_lookupBlock?_of_not_allowEmpty hbody_reg
    have hnorm_body : ∀ nb, (pos.exits.enterLoop afterBb headerBb).normal = some nb →
        ∃ pbb, lookupBlock? ctx.pf.blocks nb = some pbb := by
      intro nb hnb
      simp only [Option.some.injEq] at hnb
      subst hnb; exact ⟨pbb_h, hpbb_h⟩
    let th_h0 : Thread (BasicMem T) :=
      { stack := ci.callers ++ [ci.caller_fr] ++ [pos.fr.jumpToBlock ⟨mkName headerBb⟩],
        state := .Enabled, unwind_payloads := ci.up }
    have hjmp_raw :
        ({ stack := ci.callers ++ [ci.caller_fr] ++ [pos.fr], state := .Enabled, unwind_payloads := ci.up } :
          Thread (BasicMem T)).jumpToBlock ⟨mkName headerBb⟩ = .ret th_h0 :=
      Thread.jumpToBlock_append_singleton (ci.callers ++ [ci.caller_fr]) pos.fr .Enabled ci.up ⟨mkName headerBb⟩
    have hjmp_st : st.th.jumpToBlock ⟨mkName headerBb⟩ = .ret th_h0 := by
      conv => lhs; rw [hth_eq]
      exact hjmp_raw
    have hsame_h0 : Thread.SameRuntime st.th th_h0 :=
      AstThreadAtEntry.toSameRuntime pos ⟨mkName headerBb⟩ hjmp_st
    have hat_h0 : AstThreadAtEntry ctx ci th_h0 :=
      AstThreadAtEntry.of_pos_jumpToBlock pos ⟨mkName headerBb⟩ hjmp_st
    have hcur_h0 : th_h0.curBlock? = some ⟨mkName headerBb⟩ :=
      Thread.curBlock?_append_singleton (ci.callers ++ [ci.caller_fr])
        (pos.fr.jumpToBlock ⟨mkName headerBb⟩) .Enabled ci.up
    conv => rhs; rw [hth_eq]
    iapply (lcfg_goto ctx.κ ci.γt ci.γf TermPost ci.tid outerExits (ci.callers ++ [ci.caller_fr])
      pos.fr ci.up pos.mbb ⟨mkName headerBb⟩ hblk hlen hmterm)
    inext
    ihave ⟨Hinv0_fn, #Hbody⟩ := hstep $$ HP
    ihave Hinv0 := Hinv0_fn $$ []
    · ipureintro; exact ⟨hsame_h0, hat_h0⟩
    let InvCfg (th_h : Thread (BasicMem T)) : IProp GF :=
      iprop(⌜AstThreadAtEntry ctx ci th_h⌝ ∗ Inv th_h ∗ Rf)
    iapply (LCfgWP_loop ctx.κ ci.γt ci.γf TermPost ci.tid F ⟨mkName headerBb⟩ InvCfg outerExits)
    · imodintro
      iintro %th_h %hcur_h ⟨%hat_h, Hinv_h, HRf_h⟩ Hih
      let pos_h : AstPos T ctx ci th_h (body.statements ++ []) :=
        astPos_of_entry (exits' := pos.exits.enterLoop afterBb headerBb)
          hat_h hcur_h hpbb_h rfl pos.hret_none hnorm_body
          (List.append_nil body.statements ▸ hbody_reg)
      let st_body : AstState T ctx ci body.statements := ⟨th_h, ⟨[], ⟨pos_h⟩⟩⟩
      let InvUpd (th_end : Thread (BasicMem T)) : IProp GF :=
        iprop(∀ th_next, ⌜Thread.SameRuntime th_end th_next ∧ AstThreadAtEntry ctx ci th_next⌝ -∗
          Inv th_next)
      let contLoop (th_end : Thread (BasicMem T)) : IProp GF :=
        iprop(∀ th', ⌜th'.curBlock? = some ⟨mkName headerBb⟩ ∧ AstThreadAtEntry ctx ci th'⌝ -∗
          Inv th' -∗ Rf -∗ LCfgWP ctx.κ ci.γt ci.γf TermPost ci.tid F outerExits th')
      let contWrap (th_end : Thread (BasicMem T)) : IProp GF := iprop(InvUpd th_end ∗ contLoop th_end)
      have hback_step :
          (▷ ∀ th', ⌜th'.curBlock? = some ⟨mkName headerBb⟩⌝ -∗ InvCfg th' -∗
            LCfgWP ctx.κ ci.γt ci.γf TermPost ci.tid F outerExits th') ⊢@{IProp GF}
          ▷ ∀ th_end, InvUpd th_end -∗ contWrap th_end := by
        iintro Hih'
        inext
        iintro %th_end Hinv_upd
        isplitl [Hinv_upd]; · iexact Hinv_upd
        iintro %th' %⟨hcur', hat'⟩ Hinv_t HRf_n
        iapply Hih' $$ [] [Hinv_t HRf_n]
        · ipureintro; exact hcur'
        · isplitr; · ipureintro; exact hat'
          iframe Hinv_t HRf_n
      ihave Hback := hback_step $$ Hih
      ihave Hwp_body := Hbody $$ %st_body %contWrap [] Hinv_h Hback
      · ipureintro; exact hat_h
      iapply (LCfgWP_seq ctx.κ ci.γt ci.γf TermPost ci.tid outerExits_loop outerExits th_h)
      isplitl [Hwp_body HRf_h]
      · iapply (last_wp_elim (st := st_body)
          (exits0 := pos.exits.enterLoop afterBb headerBb)
          (inCleanup0 := pos.inCleanup) (canReturn0 := false)
          (expectedKind0 := BbKind.Regular) (disabledBrks0 := pos.disabledBrks.map (· + 1))
          iprop(Rf ∗ emp) [] pos_h outerExits_loop rfl ⟨rfl, rfl, rfl, rfl, rfl⟩) $$ Hwp_body [HRf_h]
        · isplitl [HRf_h]; · iexact HRf_h
          ipureintro; trivial
        · imodintro
          have hax := astExitsMatch_enterLoop (exits := pos.exits) (post := post)
            (outerExits := outerExits_loop) Rf iprop(emp : IProp GF) afterBb headerBb
            contWrap
            (fun th => iprop(⌜AstThreadAtEntry ctx ci th⌝ ∗ contWrap th))
            (fun th => iprop(⌜AstThreadAtEntry ctx ci th⌝ ∗ iprop(False)))
          dsimp only [astLoopPost] at hax ⊢
          iapply hax
          isplitl []
          · iapply (astExitsMatch_or_right ctx ci TermPost F)
            iexact HExits
          isplitl []
          · iintro !> %_ %_ _ _ ⟨_, Hfalse⟩; iexfalso; iexact Hfalse
          · iintro !> %th' %hcur' HRf_c _ ⟨%hat', Hinv_upd, HcontLoop⟩
            ileft
            ihave Hinv_t := Hinv_upd $$ []
            · ipureintro; exact ⟨hat'.sameRuntime_refl, hat'⟩
            iapply HcontLoop $$ [] Hinv_t HRf_c
            ipureintro; exact ⟨hcur', hat'⟩
        · iintro %th_end %pos_end %⟨hpe_ex, hpe_in, _, _, _⟩ ⟨HRf_e, _⟩ ⟨Hinv_upd, HcontLoop⟩
          have hnorm_end : pos_end.exits.normal = some headerBb := by rw [hpe_ex]
          have hret_end : (pos.exits.enterLoop afterBb headerBb).ret = none := pos.hret_none
          have hbody_in : AstStmtsLower ctx.krate ctx.ptrSize pc.bundle ctx.pf ctx.sb.argCount
              (ctx.sb.locals.map (fun l => l.index)) false pos_end.inCleanup false .Regular
              (pos.disabledBrks.map (· + 1)) headerBb 0
              (pos.exits.enterLoop afterBb headerBb) body.statements := by
            rw [hpe_in]; exact hbody_reg
          iapply (astPos_step_normal_exit pos_end hnorm_end hpbb_h hret_end hnorm_body
            (List.append_nil body.statements ▸ hbody_in)
            iprop(Rf ∗ InvUpd th_end ∗ contLoop th_end))
          · intro th' pos' hsame' hat' hcur' _
            iintro ⟨HRf', Hinv_upd', Hcl⟩
            iapply (LCfgWP_exit ctx.κ ci.γt ci.γf TermPost ci.tid outerExits_loop ⟨mkName headerBb⟩ th')
            isplitr; · ipureintro; exact hcur'
            ileft
            ihave Hinv' := Hinv_upd' $$ []
            · ipureintro; exact ⟨hsame', hat'⟩
            iapply Hcl $$ [] Hinv' HRf'
            ipureintro; exact ⟨hcur', hat'⟩
          · iframe HRf_e Hinv_upd HcontLoop
      iintro %bb %th' %hcur' (Hcfg | Hex)
      · iexact Hcfg
      · iapply (LCfgWP_exit ctx.κ ci.γt ci.γf TermPost ci.tid outerExits bb th')
        isplitr [Hex]; · ipureintro; exact hcur'
        iexact Hex
    · ipureintro; exact hcur_h0
    · isplitr; · ipureintro; exact hat_h0
      iframe Hinv0 HRf
  · have hpbb_eq : pos.pbb = PolyBasicBlock.mk fullSs (.Goto headerBb) pos.expectedKind := by
      rw [pos.hpbb] at hpbb2; exact Option.some.inj hpbb2
    have hisDrop : isPolyDropTerm pos.pbb.terminator = false := by rw [hpbb_eq]; rfl
    have hdrop_pos : List.drop pos.stmtIdx pos.pbb.statements = [] := by rw [hpbb_eq]; exact hdrop
    obtain ⟨hblk, hlen, hti, _⟩ := astPos_block_end_standard pos hisDrop hdrop_pos
    rw [hpbb_eq] at hti
    have hmterm : pos.mbb.terminator = .Goto ⟨mkName headerBb⟩ := termInst_goto_eq hti
    have hbody_reg : AstStmtsLower ctx.krate ctx.ptrSize pc.bundle ctx.pf ctx.sb.argCount
        (ctx.sb.locals.map (fun l => l.index)) false pos.inCleanup false .Regular
        (0 :: pos.disabledBrks.map (· + 1)) headerBb 0
        ((pos.exits.withNormal none).enterLoop headerBb headerBb) body.statements := by
      rw [← pos.hreg]; exact hbody
    obtain ⟨pbb_h, hpbb_h⟩ := astStmtsLower_lookupBlock?_of_not_allowEmpty hbody_reg
    have hret_body : ((pos.exits.withNormal none).enterLoop headerBb headerBb).ret = none := pos.hret_none
    have hnorm_body : ∀ nb, ((pos.exits.withNormal none).enterLoop headerBb headerBb).normal = some nb →
        ∃ pbb, lookupBlock? ctx.pf.blocks nb = some pbb := by
      intro nb hnb
      simp only [Option.some.injEq] at hnb
      subst hnb; exact ⟨pbb_h, hpbb_h⟩
    let th_h0 : Thread (BasicMem T) :=
      { stack := ci.callers ++ [ci.caller_fr] ++ [pos.fr.jumpToBlock ⟨mkName headerBb⟩],
        state := .Enabled, unwind_payloads := ci.up }
    have hjmp_raw :
        ({ stack := ci.callers ++ [ci.caller_fr] ++ [pos.fr], state := .Enabled, unwind_payloads := ci.up } :
          Thread (BasicMem T)).jumpToBlock ⟨mkName headerBb⟩ = .ret th_h0 :=
      Thread.jumpToBlock_append_singleton (ci.callers ++ [ci.caller_fr]) pos.fr .Enabled ci.up ⟨mkName headerBb⟩
    have hjmp_st : st.th.jumpToBlock ⟨mkName headerBb⟩ = .ret th_h0 := by
      conv => lhs; rw [hth_eq]
      exact hjmp_raw
    have hsame_h0 : Thread.SameRuntime st.th th_h0 :=
      AstThreadAtEntry.toSameRuntime pos ⟨mkName headerBb⟩ hjmp_st
    have hat_h0 : AstThreadAtEntry ctx ci th_h0 :=
      AstThreadAtEntry.of_pos_jumpToBlock pos ⟨mkName headerBb⟩ hjmp_st
    have hcur_h0 : th_h0.curBlock? = some ⟨mkName headerBb⟩ :=
      Thread.curBlock?_append_singleton (ci.callers ++ [ci.caller_fr])
        (pos.fr.jumpToBlock ⟨mkName headerBb⟩) .Enabled ci.up
    conv => rhs; rw [hth_eq]
    iapply (lcfg_goto ctx.κ ci.γt ci.γf TermPost ci.tid outerExits (ci.callers ++ [ci.caller_fr])
      pos.fr ci.up pos.mbb ⟨mkName headerBb⟩ hblk hlen hmterm)
    inext
    ihave ⟨Hinv0_fn, #Hbody⟩ := hstep $$ HP
    ihave Hinv0 := Hinv0_fn $$ []
    · ipureintro; exact ⟨hsame_h0, hat_h0⟩
    let InvCfg (th_h : Thread (BasicMem T)) : IProp GF :=
      iprop(⌜AstThreadAtEntry ctx ci th_h⌝ ∗ Inv th_h ∗ Rf)
    iapply (LCfgWP_loop ctx.κ ci.γt ci.γf TermPost ci.tid F ⟨mkName headerBb⟩ InvCfg outerExits)
    · imodintro
      iintro %th_h %hcur_h ⟨%hat_h, Hinv_h, HRf_h⟩ Hih
      let pos_h : AstPos T ctx ci th_h (body.statements ++ []) :=
        astPos_of_entry (exits' := (pos.exits.withNormal none).enterLoop headerBb headerBb)
          hat_h hcur_h hpbb_h rfl pos.hret_none hnorm_body
          (List.append_nil body.statements ▸ hbody_reg)
      let st_body : AstState T ctx ci body.statements := ⟨th_h, ⟨[], ⟨pos_h⟩⟩⟩
      let InvUpd (th_end : Thread (BasicMem T)) : IProp GF :=
        iprop(∀ th_next, ⌜Thread.SameRuntime th_end th_next ∧ AstThreadAtEntry ctx ci th_next⌝ -∗
          Inv th_next)
      let contLoop (th_end : Thread (BasicMem T)) : IProp GF :=
        iprop(∀ th', ⌜th'.curBlock? = some ⟨mkName headerBb⟩ ∧ AstThreadAtEntry ctx ci th'⌝ -∗
          Inv th' -∗ Rf -∗ LCfgWP ctx.κ ci.γt ci.γf TermPost ci.tid F outerExits th')
      let contWrap (th_end : Thread (BasicMem T)) : IProp GF := iprop(InvUpd th_end ∗ contLoop th_end)
      have hback_step :
          (▷ ∀ th', ⌜th'.curBlock? = some ⟨mkName headerBb⟩⌝ -∗ InvCfg th' -∗
            LCfgWP ctx.κ ci.γt ci.γf TermPost ci.tid F outerExits th') ⊢@{IProp GF}
          ▷ ∀ th_end, InvUpd th_end -∗ contWrap th_end := by
        iintro Hih'
        inext
        iintro %th_end Hinv_upd
        isplitl [Hinv_upd]; · iexact Hinv_upd
        iintro %th' %⟨hcur', hat'⟩ Hinv_t HRf_n
        iapply Hih' $$ [] [Hinv_t HRf_n]
        · ipureintro; exact hcur'
        · isplitr; · ipureintro; exact hat'
          iframe Hinv_t HRf_n
      ihave Hback := hback_step $$ Hih
      ihave Hwp_body := Hbody $$ %st_body %contWrap [] Hinv_h Hback
      · ipureintro; exact hat_h
      iapply (LCfgWP_seq ctx.κ ci.γt ci.γf TermPost ci.tid outerExits_loop outerExits th_h)
      isplitl [Hwp_body HRf_h]
      · iapply (last_wp_elim (st := st_body)
          (exits0 := (pos.exits.withNormal none).enterLoop headerBb headerBb)
          (inCleanup0 := pos.inCleanup) (canReturn0 := false)
          (expectedKind0 := BbKind.Regular) (disabledBrks0 := 0 :: pos.disabledBrks.map (· + 1))
          iprop(Rf ∗ emp) [] pos_h outerExits_loop rfl ⟨rfl, rfl, rfl, rfl, rfl⟩) $$ Hwp_body [HRf_h]
        · isplitl [HRf_h]; · iexact HRf_h
          ipureintro; trivial
        · imodintro
          have hax := astExitsMatch_enterLoop (exits := pos.exits.withNormal none) (post := post)
            (outerExits := outerExits_loop) Rf iprop(emp : IProp GF) headerBb headerBb
            contWrap
            (fun th => iprop(⌜AstThreadAtEntry ctx ci th⌝ ∗ contWrap th))
            (fun th => iprop(⌜AstThreadAtEntry ctx ci th⌝ ∗ iprop(False)))
          dsimp only [astLoopPost] at hax ⊢
          iapply hax
          isplitl []
          · iapply (astExitsMatch_or_right ctx ci TermPost F)
            have hax_eq : AstExitsMatch pos.exits (LAstPost.frameL Rf post) outerExits ⊢@{IProp GF}
                AstExitsMatch (pos.exits.withNormal none) (LAstPost.frameL Rf post) outerExits := by
              dsimp only [AstExitsMatch]; exact .rfl
            iapply hax_eq
            iexact HExits
          isplitl []
          · iintro !> %_ %_ _ _ ⟨_, Hfalse⟩; iexfalso; iexact Hfalse
          · iintro !> %th' %hcur' HRf_c _ ⟨%hat', Hinv_upd, HcontLoop⟩
            ileft
            ihave Hinv_t := Hinv_upd $$ []
            · ipureintro; exact ⟨hat'.sameRuntime_refl, hat'⟩
            iapply HcontLoop $$ [] Hinv_t HRf_c
            ipureintro; exact ⟨hcur', hat'⟩
        · iintro %th_end %pos_end %⟨hpe_ex, hpe_in, _, _, _⟩ ⟨HRf_e, _⟩ ⟨Hinv_upd, HcontLoop⟩
          have hnorm_end : pos_end.exits.normal = some headerBb := by rw [hpe_ex]
          have hret_end : ((pos.exits.withNormal none).enterLoop headerBb headerBb).ret = none :=
            pos.hret_none
          have hbody_in : AstStmtsLower ctx.krate ctx.ptrSize pc.bundle ctx.pf ctx.sb.argCount
              (ctx.sb.locals.map (fun l => l.index)) false pos_end.inCleanup false .Regular
              (0 :: pos.disabledBrks.map (· + 1)) headerBb 0
              ((pos.exits.withNormal none).enterLoop headerBb headerBb) body.statements := by
            rw [hpe_in]; exact hbody_reg
          iapply (astPos_step_normal_exit pos_end hnorm_end hpbb_h hret_end hnorm_body
            (List.append_nil body.statements ▸ hbody_in)
            iprop(Rf ∗ InvUpd th_end ∗ contLoop th_end))
          · intro th' pos' hsame' hat' hcur' _
            iintro ⟨HRf', Hinv_upd', Hcl⟩
            iapply (LCfgWP_exit ctx.κ ci.γt ci.γf TermPost ci.tid outerExits_loop ⟨mkName headerBb⟩ th')
            isplitr; · ipureintro; exact hcur'
            ileft
            ihave Hinv' := Hinv_upd' $$ []
            · ipureintro; exact ⟨hsame', hat'⟩
            iapply Hcl $$ [] Hinv' HRf'
            ipureintro; exact ⟨hcur', hat'⟩
          · iframe HRf_e Hinv_upd HcontLoop
      iintro %bb %th' %hcur' (Hcfg | Hex)
      · iexact Hcfg
      · iapply (LCfgWP_exit ctx.κ ci.γt ci.γf TermPost ci.tid outerExits bb th')
        isplitr [Hex]; · ipureintro; exact hcur'
        iexact Hex
    · ipureintro; exact hcur_h0
    · isplitr; · ipureintro; exact hat_h0
      iframe Hinv0 HRf

/-- Structured Löb loop rule in `LAstWP` for diverging / non-breaking loops (`last_loop_div`),
    covering both `loopStmtCont` and `loopStmtDiv` (`brk 0 = False`), with thread-independent
    invariant `Inv : IProp GF`. Derived as a direct corollary of `last_loop_div_loeb`. -/
theorem last_loop_div {ctx : AstFunCtx T GF pc sem} {ci : AstCallerInfo T ctx}
    {TermPost : TerminationInfo → IProp GF} {F : CoPset}
    {body : MiniRust.LLBC.Block}
    {deadRest : List MiniRust.LLBC.Statement} {post : LAstPost T GF}
    {st : AstState T ctx ci (.Loop body :: deadRest)}
    (Inv : IProp GF) (P : IProp GF)
    (hstep : P ⊢@{IProp GF}
      Inv ∗
      (□ ∀ (st_body : AstState T ctx ci body.statements)
          (cont : Thread (BasicMem T) → IProp GF),
        ⌜Thread.SameRuntime st.th st_body.th⌝ -∗
        Inv -∗
        (▷ ∀ th_end, ⌜Thread.SameRuntime st_body.th th_end⌝ -∗ Inv -∗ cont th_end) -∗
        LAstWP ctx ci TermPost F body.statements
          (astLoopPost ci post cont (fun _ => iprop(False))) st_body)) :
    ▷ P ⊢@{IProp GF}
      LAstWP ctx ci TermPost F (.Loop body :: deadRest) post st := by
  let Inv' : Thread (BasicMem T) → IProp GF := fun th => iprop(⌜Thread.SameRuntime st.th th⌝ ∗ Inv)
  iapply (last_loop_div_loeb Inv' P)
  iintro HP
  ihave ⟨Hinv0, #Hbody⟩ := hstep $$ HP
  isplitl [Hinv0]
  · iintro %_ %⟨hsame0, _⟩
    isplitr; · ipureintro; exact hsame0
    iexact Hinv0
  · iintro !> %st_body %cont %_ ⟨%hsame_body, Hinv_body⟩ Hcont
    iapply Hbody $$ %st_body %cont [] Hinv_body [Hcont]
    · ipureintro; exact hsame_body
    · inext
      iintro %th_end %hsame_end Hinv_end
      iapply Hcont $$ %th_end [Hinv_end]
      iintro %_ %⟨hsame_next, _⟩
      isplitr; · ipureintro; exact (hsame_body.trans hsame_end).trans hsame_next
      iexact Hinv_end

/-- Empty infinite loop rule (`loop {}`) in `LAstWP` requiring only `emp`. -/
theorem last_loop_empty_div {ctx : AstFunCtx T GF pc sem} {ci : AstCallerInfo T ctx}
    {TermPost : TerminationInfo → IProp GF} {F : CoPset}
    {deadRest : List MiniRust.LLBC.Statement} {post : LAstPost T GF}
    {st : AstState T ctx ci (.Loop ⟨[]⟩ :: deadRest)} :
    (emp : IProp GF) ⊢@{IProp GF}
      LAstWP ctx ci TermPost F (.Loop ⟨[]⟩ :: deadRest) post st := by
  iintro _
  unfold LAstWP
  iintro %Rf %tail %pos %outerExits _ _ _
  have hth_eq := pos.hth_eq
  have hstep_body : ∀ (headerBb : Nat) (inCleanup' : Bool) (disabledBrks' : List Nat)
      (exits' : PolyStructuredExits),
      exits'.normal = some headerBb →
      AstStmtsLower ctx.krate ctx.ptrSize pc.bundle ctx.pf ctx.sb.argCount
        (ctx.sb.locals.map (fun l => l.index)) false inCleanup' false .Regular
        disabledBrks' headerBb 0 exits' [] →
      ∀ th0 : Thread (BasicMem T),
        th0.curBlock? = some ⟨mkName headerBb⟩ →
        AstThreadAtEntry ctx ci th0 →
        ⊢@{IProp GF} LCfgWP ctx.κ ci.γt ci.γf TermPost ci.tid F outerExits th0 := by
    intro headerBb inCleanup' disabledBrks' exits' hnorm' hnil' th0 hcur0 hat0
    let InvE (t : Thread (BasicMem T)) : IProp GF := iprop(⌜AstThreadAtEntry ctx ci t⌝)
    iapply (LCfgWP_loop ctx.κ ci.γt ci.γf TermPost ci.tid F ⟨mkName headerBb⟩ InvE outerExits)
    · imodintro
      iintro %th_h %hcur_h %hat_h Hih
      cases hnil' with
      | nilGoto _ _ _ _ _ _ _ next fullSs _ hpbb_h _ hdrop_h hnext =>
        rw [hnorm'] at hnext
        have heq_n : headerBb = next := Option.some.inj hnext
        subst heq_n
        rcases hat_h with ⟨fr_h, hth_h, hfunc_h, hpop_h, hstmt0_h, hextra_h, hsort_h, hloc_h⟩
        have hfr_bb_h : fr_h.next_block = ⟨mkName headerBb⟩ := by
          rw [hth_h, Thread.curBlock?_append_singleton] at hcur_h
          exact Option.some.inj hcur_h
        obtain ⟨mbb_h, hmbb_h, hbi_h⟩ := astFunInst_lookupBlock? ctx.hinst hpbb_h
        have hstd_h : BlockInst T pc.bundle pc.env.prog ctx.tbl ctx.κ.monoEnv ctx.mfn.locals
            { statements := fullSs, terminator := .Goto headerBb, kind := .Regular } mbb_h := by
          cases hbi_h with
          | standard _ hs => exact hs
          | dropNoop _ _ _ _ _ _ _ _ _ _ hdt => cases hdt
          | dropCall _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hdt => cases hdt
        rw [List.drop_zero] at hdrop_h
        subst hdrop_h
        have hdrop_m : mbb_h.statements = [] := stmtListInst_elim_nil rfl hstd_h.stmts_ok
        have hblk_h : fr_h.func.blocks.get fr_h.next_block = some mbb_h := by
          rw [hfunc_h, hfr_bb_h]; exact hmbb_h
        have hlen_h : (fr_h.next_stmt == mbb_h.statements.len) = true := by
          rw [hstmt0_h]
          have : mbb_h.statements.len = 0 := by simp [SpecList.len, hdrop_m]
          rw [this]; rfl
        have hmterm_h : mbb_h.terminator = .Goto ⟨mkName headerBb⟩ := termInst_goto_eq hstd_h.term_ok
        let th' : Thread (BasicMem T) :=
          { stack := ci.callers ++ [ci.caller_fr] ++ [fr_h.jumpToBlock ⟨mkName headerBb⟩],
            state := .Enabled, unwind_payloads := ci.up }
        have hjmp_h : th_h.jumpToBlock ⟨mkName headerBb⟩ = .ret th' := by
          rw [hth_h]
          exact Thread.jumpToBlock_append_singleton (ci.callers ++ [ci.caller_fr]) fr_h .Enabled ci.up ⟨mkName headerBb⟩
        have hat' : AstThreadAtEntry ctx ci th' :=
          AstThreadAtEntry.of_jumpToBlock ⟨fr_h, hth_h, hfunc_h, hpop_h, hstmt0_h, hextra_h, hsort_h, hloc_h⟩
            ⟨mkName headerBb⟩ hjmp_h
        have hcur' : th'.curBlock? = some ⟨mkName headerBb⟩ :=
          Thread.curBlock?_append_singleton (ci.callers ++ [ci.caller_fr])
            (fr_h.jumpToBlock ⟨mkName headerBb⟩) .Enabled ci.up
        conv => rhs; rw [hth_h]
        iapply (lcfg_goto ctx.κ ci.γt ci.γf TermPost ci.tid outerExits (ci.callers ++ [ci.caller_fr])
          fr_h ci.up mbb_h ⟨mkName headerBb⟩ hblk_h hlen_h hmterm_h)
        inext
        iapply Hih $$ []
        · ipureintro; exact hcur'
        · ipureintro; exact hat'
    · ipureintro; exact hcur0
    · ipureintro; exact hat0
  rcases astStmtsLower_loop_inv pos.hlower with
    ⟨headerBb, afterBb, fullSs, hpbb2, _, hdrop, hbody, _⟩ |
    ⟨headerBb, fullSs, hpbb2, _, hdrop, hbody⟩
  · have hpbb_eq : pos.pbb = PolyBasicBlock.mk fullSs (.Goto headerBb) pos.expectedKind := by
      rw [pos.hpbb] at hpbb2; exact Option.some.inj hpbb2
    have hisDrop : isPolyDropTerm pos.pbb.terminator = false := by rw [hpbb_eq]; rfl
    have hdrop_pos : List.drop pos.stmtIdx pos.pbb.statements = [] := by rw [hpbb_eq]; exact hdrop
    obtain ⟨hblk, hlen, hti, _⟩ := astPos_block_end_standard pos hisDrop hdrop_pos
    rw [hpbb_eq] at hti
    have hmterm : pos.mbb.terminator = .Goto ⟨mkName headerBb⟩ := termInst_goto_eq hti
    have hbody_reg : AstStmtsLower ctx.krate ctx.ptrSize pc.bundle ctx.pf ctx.sb.argCount
        (ctx.sb.locals.map (fun l => l.index)) false pos.inCleanup false .Regular
        (pos.disabledBrks.map (· + 1)) headerBb 0
        (pos.exits.enterLoop afterBb headerBb) [] := by
      rw [← pos.hreg]; exact hbody
    let th_h0 : Thread (BasicMem T) :=
      { stack := ci.callers ++ [ci.caller_fr] ++ [pos.fr.jumpToBlock ⟨mkName headerBb⟩],
        state := .Enabled, unwind_payloads := ci.up }
    have hjmp_st : st.th.jumpToBlock ⟨mkName headerBb⟩ = .ret th_h0 := by
      conv => lhs; rw [hth_eq]
      exact Thread.jumpToBlock_append_singleton (ci.callers ++ [ci.caller_fr]) pos.fr .Enabled ci.up ⟨mkName headerBb⟩
    have hat_h0 : AstThreadAtEntry ctx ci th_h0 := AstThreadAtEntry.of_pos_jumpToBlock pos ⟨mkName headerBb⟩ hjmp_st
    have hcur_h0 : th_h0.curBlock? = some ⟨mkName headerBb⟩ :=
      Thread.curBlock?_append_singleton (ci.callers ++ [ci.caller_fr])
        (pos.fr.jumpToBlock ⟨mkName headerBb⟩) .Enabled ci.up
    conv => rhs; rw [hth_eq]
    iapply (lcfg_goto ctx.κ ci.γt ci.γf TermPost ci.tid outerExits (ci.callers ++ [ci.caller_fr])
      pos.fr ci.up pos.mbb ⟨mkName headerBb⟩ hblk hlen hmterm)
    inext
    iapply (hstep_body headerBb pos.inCleanup (pos.disabledBrks.map (· + 1))
      (pos.exits.enterLoop afterBb headerBb) rfl hbody_reg th_h0 hcur_h0 hat_h0)
  · have hpbb_eq : pos.pbb = PolyBasicBlock.mk fullSs (.Goto headerBb) pos.expectedKind := by
      rw [pos.hpbb] at hpbb2; exact Option.some.inj hpbb2
    have hisDrop : isPolyDropTerm pos.pbb.terminator = false := by rw [hpbb_eq]; rfl
    have hdrop_pos : List.drop pos.stmtIdx pos.pbb.statements = [] := by rw [hpbb_eq]; exact hdrop
    obtain ⟨hblk, hlen, hti, _⟩ := astPos_block_end_standard pos hisDrop hdrop_pos
    rw [hpbb_eq] at hti
    have hmterm : pos.mbb.terminator = .Goto ⟨mkName headerBb⟩ := termInst_goto_eq hti
    have hbody_reg : AstStmtsLower ctx.krate ctx.ptrSize pc.bundle ctx.pf ctx.sb.argCount
        (ctx.sb.locals.map (fun l => l.index)) false pos.inCleanup false .Regular
        (0 :: pos.disabledBrks.map (· + 1)) headerBb 0
        ((pos.exits.withNormal none).enterLoop headerBb headerBb) [] := by
      rw [← pos.hreg]; exact hbody
    let th_h0 : Thread (BasicMem T) :=
      { stack := ci.callers ++ [ci.caller_fr] ++ [pos.fr.jumpToBlock ⟨mkName headerBb⟩],
        state := .Enabled, unwind_payloads := ci.up }
    have hjmp_st : st.th.jumpToBlock ⟨mkName headerBb⟩ = .ret th_h0 := by
      conv => lhs; rw [hth_eq]
      exact Thread.jumpToBlock_append_singleton (ci.callers ++ [ci.caller_fr]) pos.fr .Enabled ci.up ⟨mkName headerBb⟩
    have hat_h0 : AstThreadAtEntry ctx ci th_h0 := AstThreadAtEntry.of_pos_jumpToBlock pos ⟨mkName headerBb⟩ hjmp_st
    have hcur_h0 : th_h0.curBlock? = some ⟨mkName headerBb⟩ :=
      Thread.curBlock?_append_singleton (ci.callers ++ [ci.caller_fr])
        (pos.fr.jumpToBlock ⟨mkName headerBb⟩) .Enabled ci.up
    conv => rhs; rw [hth_eq]
    iapply (lcfg_goto ctx.κ ci.γt ci.γf TermPost ci.tid outerExits (ci.callers ++ [ci.caller_fr])
      pos.fr ci.up pos.mbb ⟨mkName headerBb⟩ hblk hlen hmterm)
    inext
    iapply (hstep_body headerBb pos.inCleanup (0 :: pos.disabledBrks.map (· + 1))
      ((pos.exits.withNormal none).enterLoop headerBb headerBb) rfl hbody_reg th_h0 hcur_h0 hat_h0)

end AstControlWP
end LLBC
