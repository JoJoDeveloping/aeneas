/-
  `RawVec::drop`, `Vec<T, Global>` `drop_glue`, & Recursive `Node::drop_glue`
  Core Weakest-Precondition Foundation (`Aeneas.Stdlib.VecDropWPCore`).

  Companion Wave-4A module (`M71a`, strictly isolated from `OwnVal*`/`OwnState*`,
  `VecCoreWPCore`, and `VecGrowAndPushWPCore`) building directly on
  `Proofs.Aeneas.Stdlib.VecPopIndexDropWPCore`:
  - **Section 1**: `NaPool γt (↑unsyncN)` CFG lifting helpers (`vecDrop_*`).
  - **Section 2**: `RawVec::drop` (`rawVecDropSpec`, `rawVecDealloc_of_globalDeallocate`,
      `rawVecDrop_lfn_spec`) and `Vec<T, Global>` `drop_glue` (`vecDropGlueSpec`,
      `vecDropGlueSpec_mono`, `vecDropGlue_pureDrop_lfn_spec`,
      `vecDrop_elemLoop_helper_of_elemDrop` via `cfg_region_wp_loop`,
      `vecDropGlue_elemLoop_lfn_spec`, and canonical `X86_64` `vecDropGlueHiRelSpec`),
      handling `Global::deallocate` / `__rust_dealloc` for non-ZST `cap > 0` and 0-step
      no-dealloc for `cap == 0` and ZST `Vec<()>`.
  - **Section 3**: Recursive `Node` (`VecHiRel.Node`) `drop_glue` (`nodeDropItree`,
      `nodeDropListItree`, `nodeRecHiTyRel`, `nodeDropGlueSpec`) and Löb-inductive
      `nodeDropGlue_loeb_lfn_spec` via `lfn_spec_loeb`, dropping `children : Vec<Node>`
      recursively via `vecDropGlue_elemLoop_lfn_spec` and recombining `val : i32` +
      `children` into `live_place_pts_uninit` (`nodeCanonTy_x86_64`).
  - **Section 4**: Silent kernel sanity canaries (`0` banned tokens).
-/
import Proofs.Aeneas.Stdlib.VecPopIndexDropWPCore

set_option autoImplicit false
set_option relaxedAutoImplicit false

local stepindex Nat

namespace Aeneas.Stdlib

open _root_.Iris _root_.Iris.Std _root_.Iris.Algebra _root_.Iris.BI _root_.Iris.ProofMode
open _root_.IrisITree
open _root_.Specr _root_.MiniRust _root_.MiniRust.Poly _root_.MiniRust.Iris
open _root_.LLBC _root_.LLBC.Poly _root_.LLBC.IrisExt _root_.LLBC.Showcases
open _root_.Aeneas.Std _root_.Aeneas.HiRel _root_.Aeneas.IrisWP
open _root_.Aeneas.ITree hiding NoErrPost

local notation "ByteVal" => _root_.LLBC.ByteVal
private abbrev mrUnitTy : Ty := _root_.MiniRust.unitTy
local notation "Usize64" => _root_.Aeneas.Std.Usize

/-! ## Section 1: `NaPool γt (↑unsyncN)` CFG Lifting Helpers (`vecDrop_*`) -/

section VecDropCfgHelpers

variable {T : Type} [Target T] {GF : BundledGFunctors} {hlc : HasLC}
  [InvGS_gen hlc GF] [BasicMemGS T GF] [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF]
  [LLBCBaseGS GF] {pc : ProgCtx T}

private theorem vecDrop_nodup_get_ne {α : Type} : ∀ {xs : List α}, xs.Nodup →
    ∀ (i j : Nat) (hi : i < xs.length := by simp) (hj : j < xs.length := by simp) (_hij : i ≠ j := by decide),
    xs[i] ≠ xs[j]
  | [], _, _, _, hi, _, _ => absurd hi (Nat.not_lt_zero _)
  | _ :: xs, hnd, 0, j + 1, _, hj, _ => by
    have h1 := (List.nodup_cons.mp hnd).1
    intro heq; simp only [List.getElem_cons_zero, List.getElem_cons_succ] at heq
    exact h1 (heq ▸ List.getElem_mem (Nat.lt_of_succ_lt_succ hj))
  | _ :: xs, hnd, i + 1, 0, hi, _, _ => by
    have h1 := (List.nodup_cons.mp hnd).1
    intro heq; simp only [List.getElem_cons_zero, List.getElem_cons_succ] at heq
    exact h1 (heq.symm ▸ List.getElem_mem (Nat.lt_of_succ_lt_succ hi))
  | _ :: xs, hnd, i + 1, j + 1, hi, hj, hij =>
    vecDrop_nodup_get_ne (List.nodup_cons.mp hnd).2 i j
      (Nat.lt_of_succ_lt_succ hi) (Nat.lt_of_succ_lt_succ hj) (by omega)

omit [InvGS_gen hlc GF] [BasicMemGS T GF] [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF] [LLBCBaseGS GF] in
private theorem vecDrop_removeLocal_not_mem {α : Type} (loc : LocalName) :
    ∀ (rest : List (LocalName × α)), loc ∉ rest.map Prod.fst → removeLocal loc rest = rest
  | [], _ => std_removeLocal_nil loc
  | (k, _) :: tl, h => by
    simp only [List.map_cons, List.mem_cons, not_or] at h
    rw [std_removeLocal_cons_ne (Ne.symm h.1), vecDrop_removeLocal_not_mem loc tl h.2]

omit [InvGS_gen hlc GF] [BasicMemGS T GF] [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF] [LLBCBaseGS GF] in
private theorem vecDrop_LiveLocals_remove_head {bound : LocalName}
    {m : SpecMap LocalName (ThinPointer (BasicProvenance Unit))}
    {loc : LocalName} {ptr : ThinPointer (BasicProvenance Unit)}
    {rest : List (LocalName × ThinPointer (BasicProvenance Unit))}
    (h : LiveLocals bound m ((loc, ptr) :: rest)) (hle : compare bound loc ≠ .gt) :
    ∃ locals', m.remove loc = (some ptr, locals') ∧ LiveLocals bound locals' rest := by
  obtain ⟨locals', hrem, hlive'⟩ := h.remove hle (List.mem_cons_self ..)
  have hnd : loc ∉ rest.map Prod.fst := by
    have h1 := h.nodup; rw [List.map_cons, List.nodup_cons] at h1; exact h1.1
  rw [std_removeLocal_cons_eq, vecDrop_removeLocal_not_mem loc rest hnd] at hlive'
  exact ⟨locals', hrem, hlive'⟩

omit [LLBCBaseGS GF] in
private theorem vecDrop_assign_binop_int_self
    (hwide : Target.WidePtrWf T) (env : GlobalEnv (BasicMem T))
    (TermPost : TerminationInfo → IProp GF) (tid : ThreadId)
    (exits : BbName → Thread (BasicMem T) → IProp GF)
    (callers : SpecList (StackFrame (BasicMem T))) (fr : StackFrame (BasicMem T))
    (up : SpecList (ThinPointer (BasicProvenance Unit)))
    (blk : BasicBlock) (dst : LocalName) (op : IntBinOp) (c : Int) (it : IntType)
    (ptr_dst : ThinPointer (BasicProvenance Unit)) (v1 res : Int)
    (hblk : fr.func.blocks.get fr.next_block = some blk)
    (hne : (fr.next_stmt == blk.statements.len) = false)
    (hstmt : blk.statements.indexAtM fr.next_stmt =
      .ret (.Assign (.Local dst) (.BinOp (.Int op) (.Load (.Local dst)) (.Constant (.Int c) (.Int it)))))
    (hfty : fr.func.locals.get dst = some (.Int it))
    (hget : fr.locals.get dst = some ptr_dst)
    (hwf : (Ty.Int it).Wf T env.prog) (hev : GlobalEnv.evalIntBinOp op v1 c it = .ret (.ok res)) :
    ▷ (live_place_pts T env { ptr := ptr_dst.widen none, aligned := true } (.own 1) (.Int v1) (.Int it) ∗
        (live_place_pts T env { ptr := ptr_dst.widen none, aligned := true } (.own 1) (.Int (it.bringInBounds res)) (.Int it) -∗
          cfg_region_wp env TermPost tid exits
            { stack := callers ++ [{ fr with next_stmt := fr.next_stmt + 1 }], state := .Enabled, unwind_payloads := up })) ⊢
      cfg_region_wp env TermPost tid exits { stack := callers ++ [fr], state := .Enabled, unwind_payloads := up } := by
  have hno : (Ty.Int it).hasNoSafePtrs = true := by unfold Ty.hasNoSafePtrs; rfl
  let self : Thread (BasicMem T) := { stack := callers ++ [fr], state := .Enabled, unwind_payloads := up }
  refine cfg_region_wp_stmt env TermPost tid exits callers fr up blk
    (.Assign (.Local dst) (.BinOp (.Int op) (.Load (.Local dst)) (.Constant (.Int c) (.Int it))))
    hblk hne hstmt _ ?_
  iintro ⟨Hdst, Hcont⟩
  iapply (iwp_evalStatement_assign_live (threadWP env TermPost) NoErrPost tid self env
    (.Local dst) (.BinOp (.Int op) (.Load (.Local dst)) (.Constant (.Int c) (.Int it))) _
    (iprop(live_place_pts T env { ptr := ptr_dst.widen none, aligned := true } (.own 1) (.Int v1) (.Int it) ∗
      (live_place_pts T env { ptr := ptr_dst.widen none, aligned := true } (.own 1) (.Int (it.bringInBounds res)) (.Int it) -∗
        cfg_region_wp env TermPost tid exits
          { stack := callers ++ [{ fr with next_stmt := fr.next_stmt + 1 }], state := .Enabled, unwind_payloads := up }))))
  · iintro ⟨Hdst', Hcont'⟩
    ihave Hpl := iwp_evalPlace_local (threadWP env TermPost) NoErrPost tid (Ms := ⊤)
      self env dst fr (.Int it) ptr_dst (Thread.curFrame_append_singleton callers fr .Enabled up) hfty hget $$ []
    · itrivial
    iapply IrisITree.wpi_wand $$ Hpl; iintro %res1 %hres1
    rcases res1 with ⟨⟨p', ty'⟩, th1⟩; rcases Prod.mk.inj hres1 with ⟨hpt, rfl⟩; rcases Prod.mk.inj hpt with ⟨rfl, rfl⟩
    have hbv :
        live_place_pts T env { ptr := ptr_dst.widen none, aligned := true } (.own 1) (.Int v1) (.Int it) ∗
        (live_place_pts T env { ptr := ptr_dst.widen none, aligned := true } (.own 1) (.Int (it.bringInBounds res)) (.Int it) -∗
          cfg_region_wp env TermPost tid exits
            { stack := callers ++ [{ fr with next_stmt := fr.next_stmt + 1 }], state := .Enabled, unwind_payloads := up }) ⊢
        WPi (embedLangStep tid (self.evalValueLang env (.BinOp (.Int op) (.Load (.Local dst)) (.Constant (.Int c) (.Int it)))).run) @>
          langH T (threadWP env TermPost) NoErrPost; ⊤
          {{ fun ((v, ty_src), th2) => ∃ v_old,
            iprop(⌜Ty.Int it = ty_src ∧ Target.WidePtrWf T ∧ (Ty.Int it).Wf T env.prog⌝ ∗
              live_place_pts T env { ptr := ptr_dst.widen none, aligned := true } (.own 1) v_old (.Int it) ∗
              val_valid T env v (.Int it) ∗
              (live_place_pts T env { ptr := ptr_dst.widen none, aligned := true } (.own 1) v (.Int it) -∗
                ∃ init1 fr1,
                  ⌜th2.stack = init1 ++ [fr1] ∧ th2.state = .Enabled⌝ ∗
                  cfg_region_wp env TermPost tid exits
                    { stack := init1 ++ [{ fr1 with next_stmt := fr1.next_stmt + 1 }], state := th2.state, unwind_payloads := th2.unwind_payloads })) }} := by
      refine iwp_evalValue_binOp_int (threadWP env TermPost) NoErrPost tid (Ms := ⊤)
        self env op (.Load (.Local dst)) (.Constant (.Int c) (.Int it)) _ _ ?_
      iintro ⟨Hdst'', Hcont''⟩
      ihave Hld := iwp_evalValue_load_local_noSafePtrs_live (threadWP env TermPost) NoErrPost tid
        self env fr dst (.Int it) ptr_dst (.own 1) (.Int v1)
        (Thread.curFrame_append_singleton callers fr .Enabled up) hfty hget hwf hno $$ Hdst''
      iapply IrisITree.wpi_wand $$ Hld; iintro %res_l ⟨%hres_l, Hdst'''⟩
      rcases res_l with ⟨⟨lv, lty⟩, th_l⟩; rcases Prod.mk.inj hres_l.symm with ⟨hvt1, rfl⟩; rcases Prod.mk.inj hvt1 with ⟨rfl, rfl⟩
      ihave Hc := iwp_evalValue_constant_int (threadWP env TermPost) NoErrPost tid (Ms := ⊤)
        self env c (.Int it) $$ []
      · itrivial
      iapply IrisITree.wpi_wand $$ Hc; iintro %res_c %hres_c
      rcases res_c with ⟨⟨rv, rty⟩, th_c⟩; rcases Prod.mk.inj hres_c.symm with ⟨hvt2, rfl⟩; rcases Prod.mk.inj hvt2 with ⟨rfl, rfl⟩
      icases live_place_pts_extract_val_valid env _ (.own 1) (.Int v1) (.Int it) $$ Hdst''' with ⟨Hdst4, #Hv1⟩
      have hval_unfold : val_valid (GF := GF) T env (.Int v1) (.Int it) ⊢@{IProp GF} ⌜it.canRepresent v1 = true⌝ := by
        unfold val_valid; dsimp only; exact .rfl
      icases hval_unfold $$ Hv1 with %hv1; unfold IntType.canRepresent at hv1
      have hpos : 0 < it.size.raw := specInt_inBounds_pos_raw hv1
      iexists v1, c, res, it
      isplitr; · ipureintro; exact ⟨rfl, rfl, rfl, hev⟩
      iexists (.Int v1)
      isplitr; · ipureintro; exact ⟨rfl, hwide, hwf⟩
      isplitl [Hdst4]; · iexact Hdst4
      isplitr [Hcont'']
      · unfold val_valid IntType.canRepresent; dsimp only
        exact BI.pure_intro (specInt_inBounds_bringInBounds res it.signed it.size hpos)
      · iintro Hnew; iexists callers, fr; isplitr; · ipureintro; exact ⟨rfl, rfl⟩
        iapply Hcont'' $$ Hnew
    iapply hbv; iframe Hdst' Hcont'
  · iframe Hdst Hcont

omit [LLBCBaseGS GF] in
private theorem vecDrop_step_opt_validate_goto
    (hwide : Target.WidePtrWf T)
    (env : GlobalEnv (BasicMem T)) (TermPost : TerminationInfo → IProp GF) (tid : ThreadId)
    (exits : BbName → Thread (BasicMem T) → IProp GF)
    (callers : SpecList (StackFrame (BasicMem T))) (func : Function)
    (locals : SpecMap LocalName (ThinPointer (BasicProvenance Unit)))
    (popAct : StackPopAction (BasicProvenance Unit))
    (up : SpecList (ThinPointer (BasicProvenance Unit)))
    (wb nxt : BbName) (stmts : List MiniRust.Statement)
    (loc : LocalName) (ty : Ty) (p : ThinPointer (BasicProvenance Unit))
    (v : MrValue)
    (hbb : func.blocks.get wb = some ⟨stmts, .Goto nxt, .Regular⟩)
    (hstmts : stmts = [] ∨ stmts = [.Validate (.Local loc) false])
    (hfty : func.locals.get loc = some ty) (hloc : locals.get loc = some p)
    (hwf : ty.Wf T env.prog) (hno : ty.hasNoSafePtrs = true) :
    ▷ (live_place_pts T env { ptr := p.widen none, aligned := true } (.own 1) v ty ∗
      (live_place_pts T env { ptr := p.widen none, aligned := true } (.own 1) v ty -∗
        cfg_region_wp env TermPost tid exits
          { stack := callers ++ [{ func := func, locals := locals, stack_pop_action := popAct,
                                   next_block := nxt, next_stmt := 0, extra := () }],
            state := .Enabled, unwind_payloads := up })) ⊢
      cfg_region_wp env TermPost tid exits
        { stack := callers ++ [⟨func, locals, popAct, wb, 0, ()⟩],
          state := .Enabled, unwind_payloads := up } := by
  iintro ⟨Hpts, Hk⟩
  rcases hstmts with rfl | rfl
  · iapply live_wp_goto; { exact hbb }; { rfl }; { rfl }
    dsimp only [StackFrame.jumpToBlock]
    inext; iapply Hk $$ Hpts
  · iapply (live_wp_validate_local_noSafePtrs hwide)
    { exact hbb }; { rfl }; { rfl }; { exact hfty }; { exact hloc }; { exact hwf }; { exact hno }
    inext; isplitl [Hpts]; { iexact Hpts }
    iintro Hpts'
    iapply live_wp_goto; { exact hbb }; { rfl }; { rfl }
    dsimp only [StackFrame.jumpToBlock]
    inext; iapply Hk $$ Hpts'

omit [LLBCBaseGS GF] in
private theorem vecDrop_step_opt_validate_goto_ptr
    (hwide : Target.WidePtrWf T)
    (env : GlobalEnv (BasicMem T)) (TermPost : TerminationInfo → IProp GF) (tid : ThreadId)
    (exits : BbName → Thread (BasicMem T) → IProp GF)
    (callers : SpecList (StackFrame (BasicMem T))) (func : Function)
    (locals : SpecMap LocalName (ThinPointer (BasicProvenance Unit)))
    (popAct : StackPopAction (BasicProvenance Unit))
    (up : SpecList (ThinPointer (BasicProvenance Unit)))
    (wb nxt : BbName) (stmts : List MiniRust.Statement)
    (loc : LocalName) (ty : Ty) (p : ThinPointer (BasicProvenance Unit))
    (v : MrValue) (D : IProp GF)
    (hbb : func.blocks.get wb = some ⟨stmts, .Goto nxt, .Regular⟩)
    (hstmts : stmts = [] ∨ stmts = [.Validate (.Local loc) false])
    (hfty : func.locals.get loc = some ty) (hloc : locals.get loc = some p)
    (hwf : ty.Wf T env.prog)
    (hd : D ⊢ WPi (embedLangStep tid (env.checkValueDerefLang v ty).run) @>
      langH T (threadWP env TermPost) NoErrPost; ⊤ {{ fun () => D }}) :
    ▷ (live_place_pts T env { ptr := p.widen none, aligned := true } (.own 1) v ty ∗ D ∗
      (live_place_pts T env { ptr := p.widen none, aligned := true } (.own 1) v ty -∗ D -∗
        cfg_region_wp env TermPost tid exits
          { stack := callers ++ [{ func := func, locals := locals, stack_pop_action := popAct,
                                   next_block := nxt, next_stmt := 0, extra := () }],
            state := .Enabled, unwind_payloads := up })) ⊢
      cfg_region_wp env TermPost tid exits
        { stack := callers ++ [⟨func, locals, popAct, wb, 0, ()⟩],
          state := .Enabled, unwind_payloads := up } := by
  rcases hstmts with rfl | rfl
  · iintro ⟨Hpts, HD, Hk⟩
    iapply live_wp_goto; { exact hbb }; { rfl }; { rfl }
    dsimp only [StackFrame.jumpToBlock]
    inext; iapply Hk $$ Hpts HD
  · refine cfg_region_wp_stmt env TermPost tid exits callers ⟨func, locals, popAct, wb, 0, ()⟩ up
      ⟨[.Validate (.Local loc) false], .Goto nxt, .Regular⟩ (.Validate (.Local loc) false) hbb (by rfl) (by rfl) _ ?_
    iintro ⟨Hpts, HD, Hk⟩
    iapply (iwp_evalStatement_validate_live (threadWP env TermPost) NoErrPost tid
      { stack := callers ++ [⟨func, locals, popAct, wb, 0, ()⟩], state := .Enabled, unwind_payloads := up }
      env (.Local loc) false _
      (iprop(live_place_pts T env { ptr := p.widen none, aligned := true } (.own 1) v ty ∗ D ∗
        (live_place_pts T env { ptr := p.widen none, aligned := true } (.own 1) v ty -∗ D -∗
          cfg_region_wp env TermPost tid exits
            { stack := callers ++ [{ func := func, locals := locals, stack_pop_action := popAct,
                                     next_block := nxt, next_stmt := 0, extra := () }],
              state := .Enabled, unwind_payloads := up }))))
    · iintro ⟨Hpts3, HD3, Hk3⟩
      ihave Hpl := iwp_evalPlace_local (threadWP env TermPost) NoErrPost tid (Ms := ⊤)
        { stack := callers ++ [⟨func, locals, popAct, wb, 0, ()⟩], state := .Enabled, unwind_payloads := up }
        env loc ⟨func, locals, popAct, wb, 0, ()⟩ ty p
        (Thread.curFrame_append_singleton callers ⟨func, locals, popAct, wb, 0, ()⟩ .Enabled up) hfty hloc $$ []
      · itrivial
      iapply IrisITree.wpi_wand $$ Hpl; iintro %res %hres
      rcases res with ⟨⟨p', ty'⟩, th1⟩; rcases Prod.mk.inj hres.symm with ⟨hpt, rfl⟩; rcases Prod.mk.inj hpt with ⟨rfl, rfl⟩
      icases live_place_pts_extract_val_valid env _ (.own 1) v ty $$ Hpts3 with ⟨Hpts4, #Hv⟩
      iexists v, D
      isplitr; · ipureintro; exact ⟨hwf, hwide, ⟨callers, ⟨func, locals, popAct, wb, 0, ()⟩, rfl⟩, hd⟩
      isplitl [Hpts4]; · iexact Hpts4
      isplitl [HD3]; · iexact HD3
      iintro ⟨Hpts5, HD4⟩; iexists callers, ⟨func, locals, popAct, wb, 0, ()⟩
      isplitr; · ipureintro; exact ⟨rfl, rfl⟩
      iapply live_wp_goto; { exact hbb }; { rfl }; { rfl }
      dsimp only [StackFrame.jumpToBlock]
      inext; iapply Hk3 $$ Hpts5 HD4
    · iframe Hpts HD Hk

omit [LLBCBaseGS GF] in
private theorem vecDrop_cfg_adequacy
    (env : GlobalEnv (BasicMem T)) (TermPost : TerminationInfo → IProp GF) (tid : ThreadId)
    (th : Thread (BasicMem T)) :
    cfg_region_wp env TermPost tid (fun _ _ => iprop(False)) th ⊢@{IProp GF} threadWP env TermPost tid th := by
  unfold cfg_region_wp region_wp_of
  iintro H; iapply H; iintro %_ %_ _ Hf; iexfalso; iexact Hf

private theorem vecDrop_enter_lfn_1
    (pc : ProgCtx T) (TermPost : TerminationInfo → IProp GF) (func : Function) (spec : LFnSpec GF)
    (P : IProp GF) (b0 : BbName)
    (ret_ty arg1_ty : Ty) (ret_sz arg1_sz : Size) (ret_al arg1_al : Align)
    (hargs : func.args = [ln 1]) (hret : func.ret = ln 0) (hstart : func.start = b0)
    (hf0 : func.locals.get (ln 0) = some ret_ty) (hf1 : func.locals.get (ln 1) = some arg1_ty)
    (hlay0 : ret_ty.layout? T = some (.Sized ret_sz ret_al))
    (hlay1 : arg1_ty.layout? T = some (.Sized arg1_sz arg1_al))
    (hbody : ∀ (γt : LLBCThreadId) (F : CoPset) (tid : ThreadId)
      (callers : SpecList (StackFrame (BasicMem T))) (caller_fr : StackFrame (BasicMem T))
      (nb : BbName) (ub : Option BbName) (caller_ret_ptr : ThinPointer (BasicProvenance Unit))
      (up : SpecList (ThinPointer (BasicProvenance Unit)))
      (fr_locals : SpecMap LocalName (ThinPointer (BasicProvenance Unit)))
      (ret_ptr p1 : ThinPointer (BasicProvenance Unit)) (id0 id1 : AllocId) (v1 : MrValue) (ty1 : Ty),
      LiveLocals (ln 2) fr_locals [(ln 0, ret_ptr), (ln 1, p1)] →
      ret_ptr.provenance = some (id0, ()) → p1.provenance = some (id1, ()) →
      □ P ∗ spec.Pre γt [(v1, ty1)] ∗ NaPool γt F ∗
        stackSlotTok T id0 .Stack ret_ptr.addr ret_sz ret_al ∗
        live_place_pts_uninit T pc.env { ptr := ret_ptr.widen none, aligned := true } (.own 1) ret_ty ∗
        stackSlotTok T id1 .Stack p1.addr arg1_sz arg1_al ∗
        live_place_pts T pc.env { ptr := p1.widen none, aligned := true } (.own 1) v1 ty1 ∗
        live_place_pts_uninit T pc.env { ptr := caller_ret_ptr.widen none, aligned := true } (.own 1) ret_ty ∗
        (∀ ret_val caller_th',
          ⌜({ stack := callers ++ [caller_fr], state := .Enabled, unwind_payloads := up } :
            Thread (BasicMem T)).jumpToBlock nb = .ret caller_th'⌝ -∗
          spec.Post γt ret_val -∗ NaPool γt F -∗
          live_place_pts T pc.env { ptr := caller_ret_ptr.widen none, aligned := true } (.own 1) ret_val ret_ty -∗
          threadWP pc.env TermPost tid caller_th') ⊢@{IProp GF}
        cfg_region_wp pc.env TermPost tid (fun _ _ => iprop(False))
          { stack := (callers ++ [caller_fr]) ++
              [{ func := func, locals := fr_locals,
                 stack_pop_action := .BackToCaller (some nb) ub caller_ret_ptr,
                 next_block := b0, next_stmt := 0, extra := () }],
            state := .Enabled, unwind_payloads := up }) :
    □ P ⊢@{IProp GF} lfn_spec pc TermPost func spec := by
  unfold lfn_spec lfn_wp live_fn_wp
  iintro #HP; imodintro
  iintro %γt %F %tid %callers %caller_fr %nb %ub %caller_ret_ptr %st %up
  iintro %callee_fr %ret_ptr %arg_ptrs %args %callee_ret_ty %hp ⟨Hpre, Hpool⟩ Hret Hargs Hdst Hcont
  rcases hp with ⟨rfl, hret_ty, hfr_fn, hfr_pop, hfr_blk, hfr_stmt, hfr_ex, hperm, hlen1, hlen2, _⟩
  rw [hret, hf0] at hret_ty; cases hret_ty
  rcases args with _ | ⟨⟨v1, ty1⟩, _ | _⟩ <;> simp [hargs] at hlen1
  rcases arg_ptrs with _ | ⟨p1, _ | _⟩ <;> simp at hlen2
  icases live_frame_ret_pts_unpack pc.env callee_fr ret_ptr ret_ty ret_sz ret_al hlay0 $$ Hret with
    ⟨%id0, %⟨hloc0, hprov0, _⟩, Htok0, Hun0⟩
  icases live_frame_args_pts_cons pc.env callee_fr func.args (ln 1) [] hargs p1 [] (v1, ty1) [] $$ Hargs with
    ⟨Ha1, _⟩
  icases live_frame_arg_pts_unpack pc.env callee_fr (ln 1) p1 v1 ty1 arg1_ty arg1_sz arg1_al
      (by rw [hfr_fn]; exact hf1) hlay1 $$ Ha1 with
    ⟨%id1, %⟨hloc1, _, hprov1, _, _, _⟩, Htok1, Hp1⟩
  have hperm1 : List.Perm callee_fr.locals.entries [(ln 0, ret_ptr), (ln 1, p1)] := by
    simpa [hargs, hret] using hperm
  rw [hfr_fn, hret] at hloc0
  have hne01 : ln 0 ≠ ln 1 := by decide
  have hlive : LiveLocals (ln 2) callee_fr.locals [(ln 0, ret_ptr), (ln 1, p1)] :=
    ⟨specMapSortedAbove_of_all_lt (ln 2) callee_fr.locals (fun p hmem => by
        have hp' := hperm1.mem_iff.mp hmem; simp only [List.mem_cons, List.not_mem_nil, _root_.or_false] at hp'
        rcases hp' with rfl | rfl
        · exact (by decide : compare (ln 0) (ln 2) = .lt)
        · exact (by decide : compare (ln 1) (ln 2) = .lt)),
      hperm1, by simp [hne01], fun p hmem => by
        simp only [List.mem_cons, List.not_mem_nil, _root_.or_false] at hmem
        rcases hmem with rfl | rfl; exact hloc0; exact hloc1⟩
  let fr0 : StackFrame (BasicMem T) :=
    { func := func, locals := callee_fr.locals, stack_pop_action := .BackToCaller (some nb) ub caller_ret_ptr,
      next_block := b0, next_stmt := 0, extra := () }
  have hfr_eq : callee_fr = fr0 := by
    cases callee_fr; simp only at hfr_fn hfr_pop hfr_blk hfr_stmt hfr_ex
    subst hfr_fn hfr_pop hfr_ex; rw [hfr_blk, hstart, hfr_stmt]
  rw [hfr_eq]
  have heq_stack : callers ++ [caller_fr, fr0] = (callers ++ [caller_fr]) ++ [fr0] := by simp
  rw [heq_stack]
  iapply vecDrop_cfg_adequacy
  iapply (hbody γt F tid callers caller_fr nb ub caller_ret_ptr up callee_fr.locals ret_ptr p1 id0 id1 v1 ty1
    hlive hprov0 hprov1)
  isplitl [HP]; · iexact HP
  isplitl [Hpre]; · iexact Hpre
  isplitl [Hpool]; · iexact Hpool
  isplitl [Htok0]; · iexact Htok0
  isplitl [Hun0]; · iexact Hun0
  isplitl [Htok1]; · iexact Htok1
  isplitl [Hp1]; · iexact Hp1
  isplitl [Hdst]; · iexact Hdst
  iintro %rv %cth %hjmp Hp Hpool' Hpts_c
  iapply Hcont $$ %rv %cth [] [Hp Hpool'] Hpts_c
  · ipureintro; exact hjmp
  · isplitl [Hp]; · iexact Hp
    iexact Hpool'

omit [LLBCBaseGS GF] in
private theorem vecDrop_call_0
    (hwide : Target.WidePtrWf T)
    (env : GlobalEnv (BasicMem T)) (TermPost : TerminationInfo → IProp GF) (tid : ThreadId)
    (exits : BbName → Thread (BasicMem T) → IProp GF) (callers : SpecList (StackFrame (BasicMem T)))
    (caller_fr : StackFrame (BasicMem T)) (up : SpecList (ThinPointer (BasicProvenance Unit)))
    (blk : BasicBlock) (fnName : FnName) (fnPtrTy : Ty) (conv : CallingConvention)
    (retLoc : LocalName) (nb : BbName) (ub : Option BbName) (callee : Function)
    (fnPtr retPtr : ThinPointer (BasicProvenance Unit)) (ret_ty : Ty)
    (Pre : SpecList (MrValue × Ty) → IProp GF) (Post : MrValue → IProp GF)
    (hbb : caller_fr.func.blocks.get caller_fr.next_block = some blk)
    (hlen : (caller_fr.next_stmt == blk.statements.len) = true)
    (hterm : blk.terminator = .Call (.Constant (.FnPointer fnName) fnPtrTy) conv [] (.Local retLoc) (some nb) ub)
    (hfty_ret : caller_fr.func.locals.get retLoc = some ret_ty) (hget_ret : caller_fr.locals.get retLoc = some retPtr)
    (hfn_ptr : env.fn_ptrs.get fnName = some fnPtr) (hfn_from : (env.fnFromPtr (.Ptr (fnPtr.widen none))).run = .ret (.ok callee))
    (hwf_fn : Function.Wf T callee env.prog) (hvsz : Function.localsValidSize T callee = true)
    (hconv : conv = callee.calling_convention) (hcal_ret : callee.locals.get callee.ret = some ret_ty)
    (hret_compat : checkAbiCompatibility ret_ty ret_ty = .ret true)
    (hargs : callee.args = []) :
    ▷ (live_place_pts_uninit T env { ptr := retPtr.widen none, aligned := true } (.own 1) ret_ty ∗
        Pre [] ∗ live_fn_spec env TermPost callee Pre Post ∗
        (∀ ret_val, Post ret_val -∗ val_valid T env ret_val ret_ty -∗
          live_place_pts T env { ptr := retPtr.widen none, aligned := true } (.own 1) ret_val ret_ty -∗
          cfg_region_wp env TermPost tid exits
            { stack := callers ++ [caller_fr.jumpToBlock nb], state := .Enabled, unwind_payloads := up })) ⊢
      cfg_region_wp env TermPost tid exits { stack := callers ++ [caller_fr], state := .Enabled, unwind_payloads := up } := by
  iintro ⟨Hret, Hpre, Hfn, Hk⟩
  iapply (live_wp_call_frame hwide env TermPost tid exits callers caller_fr up blk fnName fnPtrTy conv
    [] retLoc nb ub callee fnPtr retPtr ret_ty ret_ty Pre Post
    hbb hlen hterm hfty_ret hget_ret hfn_ptr hfn_from hwf_fn hvsz hconv hcal_ret rfl hret_compat
    (Pre []) iprop(emp) [] ?_ (by rw [hargs]; rfl) ?_)
  · iintro Hp; dsimp only [evalArgsWP, listSep]
    isplitr; · ipureintro; exact ⟨rfl, rfl⟩
    isplitr; · itrivial
    isplitl [Hp]; · iexact Hp
    itrivial
  · intro loc _ _ hc; rw [hargs] at hc; simp at hc
  · inext; isplitl [Hret]; · iexact Hret
    isplitl [Hpre]; · iexact Hpre
    isplitl [Hfn]; · iexact Hfn
    iintro %rv _ Hp Hr
    icases live_place_pts_extract_val_valid env _ _ rv ret_ty $$ Hr with ⟨Hr, #Hv⟩
    iapply Hk $$ Hp Hv Hr

omit [LLBCBaseGS GF] in
private theorem vecDrop_call_1_ptr
    (hwide : Target.WidePtrWf T)
    (env : GlobalEnv (BasicMem T)) (TermPost : TerminationInfo → IProp GF) (tid : ThreadId)
    (exits : BbName → Thread (BasicMem T) → IProp GF) (callers : SpecList (StackFrame (BasicMem T)))
    (caller_fr : StackFrame (BasicMem T)) (up : SpecList (ThinPointer (BasicProvenance Unit)))
    (blk : BasicBlock) (fnName : FnName) (fnPtrTy : Ty) (conv : CallingConvention)
    (argLoc retLoc : LocalName) (nb : BbName) (ub : Option BbName) (callee : Function)
    (fnPtr argPtr retPtr : ThinPointer (BasicProvenance Unit)) (arg_ty cal_arg_ty ret_ty : Ty)
    (argCal : LocalName) (argVal : MrValue) (D P_pre : IProp GF)
    (Pre : SpecList (MrValue × Ty) → IProp GF) (Post : MrValue → IProp GF)
    (hbb : caller_fr.func.blocks.get caller_fr.next_block = some blk)
    (hlen : (caller_fr.next_stmt == blk.statements.len) = true)
    (hterm : blk.terminator = .Call (.Constant (.FnPointer fnName) fnPtrTy) conv [.InPlace (.Local argLoc)] (.Local retLoc) (some nb) ub)
    (hfty_arg : caller_fr.func.locals.get argLoc = some arg_ty) (hget_arg : caller_fr.locals.get argLoc = some argPtr)
    (hwf_arg : arg_ty.Wf T env.prog)
    (hd : D ⊢ WPi embedLangStep tid (ExceptT.run (env.checkValueDerefLang argVal arg_ty)) @>
      langH T (threadWP env TermPost) NoErrPost; ⊤{{ _u, D }})
    (hfty_ret : caller_fr.func.locals.get retLoc = some ret_ty) (hget_ret : caller_fr.locals.get retLoc = some retPtr)
    (hfn_ptr : env.fn_ptrs.get fnName = some fnPtr) (hfn_from : (env.fnFromPtr (.Ptr (fnPtr.widen none))).run = .ret (.ok callee))
    (hwf_fn : Function.Wf T callee env.prog) (hvsz : Function.localsValidSize T callee = true)
    (hconv : conv = callee.calling_convention) (hcal_ret : callee.locals.get callee.ret = some ret_ty)
    (hret_compat : checkAbiCompatibility ret_ty ret_ty = .ret true)
    (hargs : callee.args = [argCal]) (hcal_arg : callee.locals.get argCal = some cal_arg_ty)
    (harg_compat : checkAbiCompatibility arg_ty cal_arg_ty = .ret true)
    (hpack : P_pre ∗ D ⊢ Pre [(argVal, arg_ty)]) :
    ▷ (live_place_pts_uninit T env { ptr := retPtr.widen none, aligned := true } (.own 1) ret_ty ∗
        live_place_pts T env { ptr := argPtr.widen none, aligned := true } (.own 1) argVal arg_ty ∗
        D ∗ P_pre ∗ live_fn_spec env TermPost callee Pre Post ∗
        (∀ ret_val, Post ret_val -∗ val_valid T env ret_val ret_ty -∗
          live_place_pts T env { ptr := retPtr.widen none, aligned := true } (.own 1) ret_val ret_ty -∗
          live_place_pts_uninit T env { ptr := argPtr.widen none, aligned := true } (.own 1) arg_ty -∗
          cfg_region_wp env TermPost tid exits
            { stack := callers ++ [caller_fr.jumpToBlock nb], state := .Enabled, unwind_payloads := up })) ⊢
      cfg_region_wp env TermPost tid exits { stack := callers ++ [caller_fr], state := .Enabled, unwind_payloads := up } := by
  iintro ⟨Hret, Harg, HD, HP, Hfn, Hk⟩
  let Q : IProp GF := live_place_pts_uninit T env { ptr := argPtr.widen none, aligned := true } (.own 1) arg_ty
  iapply (live_wp_call_frame hwide env TermPost tid exits callers caller_fr up blk fnName fnPtrTy conv
    [.InPlace (.Local argLoc)] retLoc nb ub callee fnPtr retPtr ret_ty ret_ty Pre Post
    hbb hlen hterm hfty_ret hget_ret hfn_ptr hfn_from hwf_fn hvsz hconv hcal_ret rfl hret_compat
    iprop(live_place_pts T env { ptr := argPtr.widen none, aligned := true } (.own 1) argVal arg_ty ∗ D ∗ P_pre)
    Q [(argVal, arg_ty)] ?_ (by rw [hargs]; rfl) ?_)
  · iintro ⟨Ha, Hd, Hp⟩
    iapply (evalArgsWP_inPlace_local_ptr env TermPost tid argLoc [] callers caller_fr up arg_ty argPtr argVal D hfty_arg hget_arg hwf_arg hd)
    isplitl [Ha]; · iexact Ha
    isplitl [Hd]; · iexact Hd
    iintro Hua #Hva Hd'; dsimp only [evalArgsWP, listSep]
    isplitr; · ipureintro; exact ⟨rfl, rfl⟩
    isplitr; · { isplitr; { iexact Hva }; iempintro }
    isplitl [Hp Hd']; · iapply hpack; iframe Hp Hd'
    iexact Hua
  · intro loc cval cty hc; rw [hargs] at hc; simp at hc; rcases hc with ⟨rfl, rfl, rfl⟩
    exact ⟨cal_arg_ty, hcal_arg, harg_compat, hwf_arg⟩
  · inext; isplitl [Hret]; · iexact Hret
    isplitl [Harg HD HP]; · iframe Harg HD HP
    isplitl [Hfn]; · iexact Hfn
    iintro %rv Hq Hp Hr
    icases live_place_pts_extract_val_valid env _ _ rv ret_ty $$ Hr with ⟨Hr, #Hv⟩
    iapply Hk $$ Hp Hv Hr Hq

omit [LLBCBaseGS GF] in
private theorem vecDrop_call_1_byVal_ptr
    (hwide : Target.WidePtrWf T)
    (env : GlobalEnv (BasicMem T)) (TermPost : TerminationInfo → IProp GF) (tid : ThreadId)
    (exits : BbName → Thread (BasicMem T) → IProp GF) (callers : SpecList (StackFrame (BasicMem T)))
    (caller_fr : StackFrame (BasicMem T)) (up : SpecList (ThinPointer (BasicProvenance Unit)))
    (blk : BasicBlock) (fnName : FnName) (fnPtrTy : Ty) (conv : CallingConvention)
    (argLoc retLoc : LocalName) (nb : BbName) (ub : Option BbName) (callee : Function)
    (fnPtr argPtr retPtr : ThinPointer (BasicProvenance Unit)) (arg_ty cal_arg_ty ret_ty : Ty)
    (argCal : LocalName) (argVal : MrValue) (D P_pre : IProp GF)
    (Pre : SpecList (MrValue × Ty) → IProp GF) (Post : MrValue → IProp GF)
    (hbb : caller_fr.func.blocks.get caller_fr.next_block = some blk)
    (hlen : (caller_fr.next_stmt == blk.statements.len) = true)
    (hterm : blk.terminator = .Call (.Constant (.FnPointer fnName) fnPtrTy) conv [.ByValue (.Load (.Local argLoc))] (.Local retLoc) (some nb) ub)
    (hfty_arg : caller_fr.func.locals.get argLoc = some arg_ty) (hget_arg : caller_fr.locals.get argLoc = some argPtr)
    (hwf_arg : arg_ty.Wf T env.prog)
    (hd : D ⊢ WPi embedLangStep tid (ExceptT.run (env.checkValueDerefLang argVal arg_ty)) @>
      langH T (threadWP env TermPost) NoErrPost; ⊤{{ _u, D }})
    (hfty_ret : caller_fr.func.locals.get retLoc = some ret_ty) (hget_ret : caller_fr.locals.get retLoc = some retPtr)
    (hfn_ptr : env.fn_ptrs.get fnName = some fnPtr) (hfn_from : (env.fnFromPtr (.Ptr (fnPtr.widen none))).run = .ret (.ok callee))
    (hwf_fn : Function.Wf T callee env.prog) (hvsz : Function.localsValidSize T callee = true)
    (hconv : conv = callee.calling_convention) (hcal_ret : callee.locals.get callee.ret = some ret_ty)
    (hret_compat : checkAbiCompatibility ret_ty ret_ty = .ret true)
    (hargs : callee.args = [argCal]) (hcal_arg : callee.locals.get argCal = some cal_arg_ty)
    (harg_compat : checkAbiCompatibility arg_ty cal_arg_ty = .ret true)
    (hpack : P_pre ∗ D ⊢ Pre [(argVal, arg_ty)]) :
    ▷ (live_place_pts_uninit T env { ptr := retPtr.widen none, aligned := true } (.own 1) ret_ty ∗
        live_place_pts T env { ptr := argPtr.widen none, aligned := true } (.own 1) argVal arg_ty ∗
        D ∗ P_pre ∗ live_fn_spec env TermPost callee Pre Post ∗
        (∀ ret_val, Post ret_val -∗ val_valid T env ret_val ret_ty -∗
          live_place_pts T env { ptr := retPtr.widen none, aligned := true } (.own 1) ret_val ret_ty -∗
          live_place_pts T env { ptr := argPtr.widen none, aligned := true } (.own 1) argVal arg_ty -∗
          cfg_region_wp env TermPost tid exits
            { stack := callers ++ [caller_fr.jumpToBlock nb], state := .Enabled, unwind_payloads := up })) ⊢
      cfg_region_wp env TermPost tid exits { stack := callers ++ [caller_fr], state := .Enabled, unwind_payloads := up } := by
  iintro ⟨Hret, Harg, HD, HP, Hfn, Hk⟩
  iapply (live_wp_call_frame hwide env TermPost tid exits callers caller_fr up blk fnName fnPtrTy conv
    [.ByValue (.Load (.Local argLoc))] retLoc nb ub callee fnPtr retPtr ret_ty ret_ty Pre Post
    hbb hlen hterm hfty_ret hget_ret hfn_ptr hfn_from hwf_fn hvsz hconv hcal_ret rfl hret_compat
    iprop(live_place_pts T env { ptr := argPtr.widen none, aligned := true } (.own 1) argVal arg_ty ∗ D ∗ P_pre)
    (live_place_pts T env { ptr := argPtr.widen none, aligned := true } (.own 1) argVal arg_ty)
    [(argVal, arg_ty)] ?_ (by rw [hargs]; rfl) ?_)
  · iintro ⟨Ha, Hd, Hp⟩
    icases live_place_pts_extract_val_valid env { ptr := argPtr.widen none, aligned := true } (.own 1) argVal arg_ty $$ Ha with ⟨Ha, #Hva⟩
    ihave Hld := iwp_evalValue_load_local_live (threadWP env TermPost) NoErrPost tid
      { stack := callers ++ [caller_fr], state := .Enabled, unwind_payloads := up } env caller_fr
      argLoc arg_ty argPtr (.own 1) argVal D (Thread.curFrame_append_singleton callers caller_fr .Enabled up)
      hfty_arg hget_arg hwf_arg hd $$ [Ha Hd]
    · iframe Ha Hd
    dsimp only [evalArgsWP, Thread.evalArgumentLang, listSep]
    iapply IrisITree.wpi_wand $$ Hld; iintro %res ⟨%hres, Ha', Hd'⟩; subst hres; dsimp only
    isplitr; · ipureintro; exact ⟨rfl, rfl⟩
    isplitr; · { isplitr; { iexact Hva }; iempintro }
    isplitl [Hp Hd']; · iapply hpack; iframe Hp Hd'
    iexact Ha'
  · intro loc cval cty hc; rw [hargs] at hc; simp at hc; rcases hc with ⟨rfl, rfl, rfl⟩
    exact ⟨cal_arg_ty, hcal_arg, harg_compat, hwf_arg⟩
  · inext; isplitl [Hret]; · iexact Hret
    isplitl [Harg HD HP]; · iframe Harg HD HP
    isplitl [Hfn]; · iexact Hfn
    iintro %rv Ha' Hp Hr
    icases live_place_pts_extract_val_valid env _ _ rv ret_ty $$ Hr with ⟨Hr, #Hv⟩
    iapply Hk $$ Hp Hv Hr Ha'

omit [LLBCBaseGS GF] in
private theorem vecDrop_call_2_noSafe_locals
    (hwide : Target.WidePtrWf T)
    (env : GlobalEnv (BasicMem T)) (TermPost : TerminationInfo → IProp GF) (tid : ThreadId)
    (exits : BbName → Thread (BasicMem T) → IProp GF) (callers : SpecList (StackFrame (BasicMem T)))
    (caller_fr : StackFrame (BasicMem T)) (up : SpecList (ThinPointer (BasicProvenance Unit)))
    (blk : BasicBlock) (fnName : FnName) (fnPtrTy : Ty) (conv : CallingConvention)
    (arg1Loc arg2Loc retLoc : LocalName) (nb : BbName) (ub : Option BbName) (callee : Function)
    (fnPtr arg1Ptr arg2Ptr retPtr : ThinPointer (BasicProvenance Unit))
    (arg1_ty arg2_ty cal_arg1_ty cal_arg2_ty ret_ty : Ty)
    (arg1Cal arg2Cal : LocalName) (arg1Val arg2Val : MrValue) (P_pre : IProp GF)
    (Pre : SpecList (MrValue × Ty) → IProp GF) (Post : MrValue → IProp GF)
    (hbb : caller_fr.func.blocks.get caller_fr.next_block = some blk)
    (hlen : (caller_fr.next_stmt == blk.statements.len) = true)
    (hterm : blk.terminator = .Call (.Constant (.FnPointer fnName) fnPtrTy) conv
      [.InPlace (.Local arg1Loc), .InPlace (.Local arg2Loc)] (.Local retLoc) (some nb) ub)
    (hfty_1 : caller_fr.func.locals.get arg1Loc = some arg1_ty) (hget_1 : caller_fr.locals.get arg1Loc = some arg1Ptr)
    (hwf_1 : arg1_ty.Wf T env.prog) (hno_1 : arg1_ty.hasNoSafePtrs = true)
    (hfty_2 : caller_fr.func.locals.get arg2Loc = some arg2_ty) (hget_2 : caller_fr.locals.get arg2Loc = some arg2Ptr)
    (hwf_2 : arg2_ty.Wf T env.prog) (hno_2 : arg2_ty.hasNoSafePtrs = true)
    (hfty_ret : caller_fr.func.locals.get retLoc = some ret_ty) (hget_ret : caller_fr.locals.get retLoc = some retPtr)
    (hfn_ptr : env.fn_ptrs.get fnName = some fnPtr) (hfn_from : (env.fnFromPtr (.Ptr (fnPtr.widen none))).run = .ret (.ok callee))
    (hwf_fn : Function.Wf T callee env.prog) (hvsz : Function.localsValidSize T callee = true)
    (hconv : conv = callee.calling_convention) (hcal_ret : callee.locals.get callee.ret = some ret_ty)
    (hret_compat : checkAbiCompatibility ret_ty ret_ty = .ret true)
    (hargs : callee.args = [arg1Cal, arg2Cal])
    (hcal_1 : callee.locals.get arg1Cal = some cal_arg1_ty) (hcompat_1 : checkAbiCompatibility arg1_ty cal_arg1_ty = .ret true)
    (hcal_2 : callee.locals.get arg2Cal = some cal_arg2_ty) (hcompat_2 : checkAbiCompatibility arg2_ty cal_arg2_ty = .ret true)
    (hpack : P_pre ⊢ Pre [(arg1Val, arg1_ty), (arg2Val, arg2_ty)]) :
    ▷ (live_place_pts_uninit T env { ptr := retPtr.widen none, aligned := true } (.own 1) ret_ty ∗
        live_place_pts T env { ptr := arg1Ptr.widen none, aligned := true } (.own 1) arg1Val arg1_ty ∗
        live_place_pts T env { ptr := arg2Ptr.widen none, aligned := true } (.own 1) arg2Val arg2_ty ∗
        P_pre ∗ live_fn_spec env TermPost callee Pre Post ∗
        (∀ ret_val, Post ret_val -∗ val_valid T env ret_val ret_ty -∗
          live_place_pts T env { ptr := retPtr.widen none, aligned := true } (.own 1) ret_val ret_ty -∗
          live_place_pts_uninit T env { ptr := arg1Ptr.widen none, aligned := true } (.own 1) arg1_ty -∗
          live_place_pts_uninit T env { ptr := arg2Ptr.widen none, aligned := true } (.own 1) arg2_ty -∗
          cfg_region_wp env TermPost tid exits
            { stack := callers ++ [caller_fr.jumpToBlock nb], state := .Enabled, unwind_payloads := up })) ⊢
      cfg_region_wp env TermPost tid exits { stack := callers ++ [caller_fr], state := .Enabled, unwind_payloads := up } := by
  iintro ⟨Hret, Ha1, Ha2, HP, Hfn, Hk⟩
  let Q : IProp GF := iprop(
    live_place_pts_uninit T env { ptr := arg1Ptr.widen none, aligned := true } (.own 1) arg1_ty ∗
    live_place_pts_uninit T env { ptr := arg2Ptr.widen none, aligned := true } (.own 1) arg2_ty)
  iapply (live_wp_call_frame hwide env TermPost tid exits callers caller_fr up blk fnName fnPtrTy conv
    [.InPlace (.Local arg1Loc), .InPlace (.Local arg2Loc)] retLoc nb ub callee fnPtr retPtr ret_ty ret_ty Pre Post
    hbb hlen hterm hfty_ret hget_ret hfn_ptr hfn_from hwf_fn hvsz hconv hcal_ret rfl hret_compat
    iprop(live_place_pts T env { ptr := arg1Ptr.widen none, aligned := true } (.own 1) arg1Val arg1_ty ∗
      live_place_pts T env { ptr := arg2Ptr.widen none, aligned := true } (.own 1) arg2Val arg2_ty ∗ P_pre)
    Q [(arg1Val, arg1_ty), (arg2Val, arg2_ty)] ?_ (by rw [hargs]; rfl) ?_)
  · iintro ⟨Ha1, Ha2, Hp⟩
    iapply (evalArgsWP_inPlace_local_noSafePtrs env TermPost tid arg1Loc [ArgumentExpr.InPlace (.Local arg2Loc)]
      callers caller_fr up arg1_ty arg1Ptr arg1Val hfty_1 hget_1 hwf_1 hno_1)
    isplitl [Ha1]; · iexact Ha1
    iintro Hu1 #Hv1
    iapply (evalArgsWP_inPlace_local_noSafePtrs env TermPost tid arg2Loc []
      callers caller_fr up arg2_ty arg2Ptr arg2Val hfty_2 hget_2 hwf_2 hno_2)
    isplitl [Ha2]; · iexact Ha2
    iintro Hu2 #Hv2
    dsimp only [evalArgsWP, listSep]
    isplitr; · ipureintro; exact ⟨rfl, rfl⟩
    isplitr; · { isplitr; { iexact Hv1 }; isplitr; { iexact Hv2 }; iempintro }
    isplitl [Hp]; · iapply hpack; iexact Hp
    dsimp only [Q]; iframe Hu1 Hu2
  · intro loc cval cty hc; rw [hargs] at hc; simp at hc
    rcases hc with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
    · exact ⟨cal_arg1_ty, hcal_1, hcompat_1, hwf_1⟩
    · exact ⟨cal_arg2_ty, hcal_2, hcompat_2, hwf_2⟩
  · inext; isplitl [Hret]; · iexact Hret
    isplitl [Ha1 Ha2 HP]; · iframe Ha1 Ha2 HP
    isplitl [Hfn]; · iexact Hfn
    iintro %rv ⟨Hu1, Hu2⟩ Hp Hr
    icases live_place_pts_extract_val_valid env _ _ rv ret_ty $$ Hr with ⟨Hr, #Hv⟩
    iapply Hk $$ Hp Hv Hr Hu1 Hu2

omit [LLBCBaseGS GF] in
private theorem vecDrop_evalArgsWP_byValue_local_noSafePtrs
    (env : GlobalEnv (BasicMem T)) (TermPost : TerminationInfo → IProp GF) (tid : ThreadId)
    (loc : LocalName) (rest : SpecList ArgumentExpr)
    (callers : SpecList (StackFrame (BasicMem T))) (fr : StackFrame (BasicMem T))
    (up : SpecList (ThinPointer (BasicProvenance Unit)))
    (ty : Ty) (ptr : ThinPointer (BasicProvenance Unit)) (v : MrValue)
    (hfty : fr.func.locals.get loc = some ty)
    (hget : fr.locals.get loc = some ptr)
    (hwf : ty.Wf T env.prog) (hno : ty.hasNoSafePtrs = true)
    (Φ : SpecList (MrValue × Ty) × Thread (BasicMem T) → IProp GF) :
    live_place_pts T env { ptr := ptr.widen none, aligned := true } (.own 1) v ty ∗
      (live_place_pts T env { ptr := ptr.widen none, aligned := true } (.own 1) v ty -∗
        evalArgsWP (threadWP env TermPost) tid env rest
          { stack := callers ++ [fr], state := .Enabled, unwind_payloads := up }
          (fun (vs, th') => Φ ((v, ty) :: vs, th'))) ⊢
      evalArgsWP (threadWP env TermPost) tid env (.ByValue (.Load (.Local loc)) :: rest)
        { stack := callers ++ [fr], state := .Enabled, unwind_payloads := up } Φ := by
  dsimp only [evalArgsWP]
  refine iwp_evalArgumentLang_byValue (threadWP env TermPost) NoErrPost tid
    { stack := callers ++ [fr], state := .Enabled, unwind_payloads := up } env
    (.Load (.Local loc))
    (fun (v', th1) => evalArgsWP (threadWP env TermPost) tid env rest th1 (fun (vs, th2) => Φ (v' :: vs, th2)))
    (iprop(live_place_pts T env { ptr := ptr.widen none, aligned := true } (.own 1) v ty ∗
      (live_place_pts T env { ptr := ptr.widen none, aligned := true } (.own 1) v ty -∗
        evalArgsWP (threadWP env TermPost) tid env rest
          { stack := callers ++ [fr], state := .Enabled, unwind_payloads := up }
          (fun (vs, th') => Φ ((v, ty) :: vs, th'))))) ?_
  iintro ⟨Hpts, Hcont⟩
  ihave Hld := iwp_evalValue_load_local_noSafePtrs_live (threadWP env TermPost) NoErrPost tid
    { stack := callers ++ [fr], state := .Enabled, unwind_payloads := up } env fr loc ty ptr (.own 1) v
    (Thread.curFrame_append_singleton callers fr .Enabled up) hfty hget hwf hno $$ Hpts
  iapply IrisITree.wpi_wand $$ Hld
  iintro %res ⟨%hres, Hpts'⟩; subst hres; dsimp only
  iapply Hcont $$ Hpts'

omit [LLBCBaseGS GF] in
private theorem vecDrop_call_2_byVal_noSafe_locals
    (hwide : Target.WidePtrWf T)
    (env : GlobalEnv (BasicMem T)) (TermPost : TerminationInfo → IProp GF) (tid : ThreadId)
    (exits : BbName → Thread (BasicMem T) → IProp GF) (callers : SpecList (StackFrame (BasicMem T)))
    (caller_fr : StackFrame (BasicMem T)) (up : SpecList (ThinPointer (BasicProvenance Unit)))
    (blk : BasicBlock) (fnName : FnName) (fnPtrTy : Ty) (conv : CallingConvention)
    (arg1Loc arg2Loc retLoc : LocalName) (nb : BbName) (ub : Option BbName) (callee : Function)
    (fnPtr arg1Ptr arg2Ptr retPtr : ThinPointer (BasicProvenance Unit))
    (arg1_ty arg2_ty cal_arg1_ty cal_arg2_ty ret_ty : Ty)
    (arg1Cal arg2Cal : LocalName) (arg1Val arg2Val : MrValue) (P_pre : IProp GF)
    (Pre : SpecList (MrValue × Ty) → IProp GF) (Post : MrValue → IProp GF)
    (hbb : caller_fr.func.blocks.get caller_fr.next_block = some blk)
    (hlen : (caller_fr.next_stmt == blk.statements.len) = true)
    (hterm : blk.terminator = .Call (.Constant (.FnPointer fnName) fnPtrTy) conv
      [.ByValue (.Load (.Local arg1Loc)), .ByValue (.Load (.Local arg2Loc))] (.Local retLoc) (some nb) ub)
    (hfty_1 : caller_fr.func.locals.get arg1Loc = some arg1_ty) (hget_1 : caller_fr.locals.get arg1Loc = some arg1Ptr)
    (hwf_1 : arg1_ty.Wf T env.prog) (hno_1 : arg1_ty.hasNoSafePtrs = true)
    (hfty_2 : caller_fr.func.locals.get arg2Loc = some arg2_ty) (hget_2 : caller_fr.locals.get arg2Loc = some arg2Ptr)
    (hwf_2 : arg2_ty.Wf T env.prog) (hno_2 : arg2_ty.hasNoSafePtrs = true)
    (hfty_ret : caller_fr.func.locals.get retLoc = some ret_ty) (hget_ret : caller_fr.locals.get retLoc = some retPtr)
    (hfn_ptr : env.fn_ptrs.get fnName = some fnPtr) (hfn_from : (env.fnFromPtr (.Ptr (fnPtr.widen none))).run = .ret (.ok callee))
    (hwf_fn : Function.Wf T callee env.prog) (hvsz : Function.localsValidSize T callee = true)
    (hconv : conv = callee.calling_convention) (hcal_ret : callee.locals.get callee.ret = some ret_ty)
    (hret_compat : checkAbiCompatibility ret_ty ret_ty = .ret true)
    (hargs : callee.args = [arg1Cal, arg2Cal])
    (hcal_1 : callee.locals.get arg1Cal = some cal_arg1_ty) (hcompat_1 : checkAbiCompatibility arg1_ty cal_arg1_ty = .ret true)
    (hcal_2 : callee.locals.get arg2Cal = some cal_arg2_ty) (hcompat_2 : checkAbiCompatibility arg2_ty cal_arg2_ty = .ret true)
    (hpack : P_pre ⊢ Pre [(arg1Val, arg1_ty), (arg2Val, arg2_ty)]) :
    ▷ (live_place_pts_uninit T env { ptr := retPtr.widen none, aligned := true } (.own 1) ret_ty ∗
        live_place_pts T env { ptr := arg1Ptr.widen none, aligned := true } (.own 1) arg1Val arg1_ty ∗
        live_place_pts T env { ptr := arg2Ptr.widen none, aligned := true } (.own 1) arg2Val arg2_ty ∗
        P_pre ∗ live_fn_spec env TermPost callee Pre Post ∗
        (∀ ret_val, Post ret_val -∗ val_valid T env ret_val ret_ty -∗
          live_place_pts T env { ptr := retPtr.widen none, aligned := true } (.own 1) ret_val ret_ty -∗
          live_place_pts T env { ptr := arg1Ptr.widen none, aligned := true } (.own 1) arg1Val arg1_ty -∗
          live_place_pts T env { ptr := arg2Ptr.widen none, aligned := true } (.own 1) arg2Val arg2_ty -∗
          cfg_region_wp env TermPost tid exits
            { stack := callers ++ [caller_fr.jumpToBlock nb], state := .Enabled, unwind_payloads := up })) ⊢
      cfg_region_wp env TermPost tid exits { stack := callers ++ [caller_fr], state := .Enabled, unwind_payloads := up } := by
  iintro ⟨Hret, Ha1, Ha2, HP, Hfn, Hk⟩
  let Q : IProp GF := iprop(
    live_place_pts T env { ptr := arg1Ptr.widen none, aligned := true } (.own 1) arg1Val arg1_ty ∗
    live_place_pts T env { ptr := arg2Ptr.widen none, aligned := true } (.own 1) arg2Val arg2_ty)
  iapply (live_wp_call_frame hwide env TermPost tid exits callers caller_fr up blk fnName fnPtrTy conv
    [.ByValue (.Load (.Local arg1Loc)), .ByValue (.Load (.Local arg2Loc))] retLoc nb ub callee fnPtr retPtr ret_ty ret_ty Pre Post
    hbb hlen hterm hfty_ret hget_ret hfn_ptr hfn_from hwf_fn hvsz hconv hcal_ret rfl hret_compat
    iprop(live_place_pts T env { ptr := arg1Ptr.widen none, aligned := true } (.own 1) arg1Val arg1_ty ∗
      live_place_pts T env { ptr := arg2Ptr.widen none, aligned := true } (.own 1) arg2Val arg2_ty ∗ P_pre)
    Q [(arg1Val, arg1_ty), (arg2Val, arg2_ty)] ?_ (by rw [hargs]; rfl) ?_)
  · iintro ⟨Ha1, Ha2, Hp⟩
    icases live_place_pts_extract_val_valid env { ptr := arg1Ptr.widen none, aligned := true } (.own 1) arg1Val arg1_ty $$ Ha1 with ⟨Ha1, #Hv1⟩
    icases live_place_pts_extract_val_valid env { ptr := arg2Ptr.widen none, aligned := true } (.own 1) arg2Val arg2_ty $$ Ha2 with ⟨Ha2, #Hv2⟩
    iapply (vecDrop_evalArgsWP_byValue_local_noSafePtrs env TermPost tid arg1Loc [ArgumentExpr.ByValue (.Load (.Local arg2Loc))]
      callers caller_fr up arg1_ty arg1Ptr arg1Val hfty_1 hget_1 hwf_1 hno_1)
    isplitl [Ha1]; · iexact Ha1
    iintro Ha1'
    iapply (vecDrop_evalArgsWP_byValue_local_noSafePtrs env TermPost tid arg2Loc []
      callers caller_fr up arg2_ty arg2Ptr arg2Val hfty_2 hget_2 hwf_2 hno_2)
    isplitl [Ha2]; · iexact Ha2
    iintro Ha2'
    dsimp only [evalArgsWP, listSep]
    isplitr; · ipureintro; exact ⟨rfl, rfl⟩
    isplitr; · { isplitr; { iexact Hv1 }; isplitr; { iexact Hv2 }; iempintro }
    isplitl [Hp]; · iapply hpack; iexact Hp
    dsimp only [Q]; iframe Ha1' Ha2'
  · intro loc cval cty hc; rw [hargs] at hc; simp at hc
    rcases hc with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
    · exact ⟨cal_arg1_ty, hcal_1, hcompat_1, hwf_1⟩
    · exact ⟨cal_arg2_ty, hcal_2, hcompat_2, hwf_2⟩
  · inext; isplitl [Hret]; · iexact Hret
    isplitl [Ha1 Ha2 HP]; · iframe Ha1 Ha2 HP
    isplitl [Hfn]; · iexact Hfn
    iintro %rv ⟨Hu1, Hu2⟩ Hp Hr
    icases live_place_pts_extract_val_valid env _ _ rv ret_ty $$ Hr with ⟨Hr, #Hv⟩
    iapply Hk $$ Hp Hv Hr Hu1 Hu2

omit [LLBCBaseGS GF] in
private theorem vecDrop_call_3_ptr1
    (hwide : Target.WidePtrWf T)
    (env : GlobalEnv (BasicMem T)) (TermPost : TerminationInfo → IProp GF) (tid : ThreadId)
    (exits : BbName → Thread (BasicMem T) → IProp GF) (callers : SpecList (StackFrame (BasicMem T)))
    (caller_fr : StackFrame (BasicMem T)) (up : SpecList (ThinPointer (BasicProvenance Unit)))
    (blk : BasicBlock) (fnName : FnName) (fnPtrTy : Ty) (conv : CallingConvention)
    (arg1Loc arg2Loc arg3Loc retLoc : LocalName) (nb : BbName) (ub : Option BbName) (callee : Function)
    (fnPtr arg1Ptr arg2Ptr arg3Ptr retPtr : ThinPointer (BasicProvenance Unit))
    (arg1_ty arg2_ty arg3_ty cal_arg1_ty cal_arg2_ty cal_arg3_ty ret_ty : Ty)
    (arg1Cal arg2Cal arg3Cal : LocalName) (arg1Val arg2Val arg3Val : MrValue)
    (D1 P_pre : IProp GF) (Pre : SpecList (MrValue × Ty) → IProp GF) (Post : MrValue → IProp GF)
    (hbb : caller_fr.func.blocks.get caller_fr.next_block = some blk)
    (hlen : (caller_fr.next_stmt == blk.statements.len) = true)
    (hterm : blk.terminator = .Call (.Constant (.FnPointer fnName) fnPtrTy) conv
      [.InPlace (.Local arg1Loc), .InPlace (.Local arg2Loc), .InPlace (.Local arg3Loc)] (.Local retLoc) (some nb) ub)
    (hfty_1 : caller_fr.func.locals.get arg1Loc = some arg1_ty) (hget_1 : caller_fr.locals.get arg1Loc = some arg1Ptr)
    (hwf_1 : arg1_ty.Wf T env.prog)
    (hd1 : D1 ⊢ WPi embedLangStep tid (ExceptT.run (env.checkValueDerefLang arg1Val arg1_ty)) @>
      langH T (threadWP env TermPost) NoErrPost; ⊤{{ _u, D1 }})
    (hfty_2 : caller_fr.func.locals.get arg2Loc = some arg2_ty) (hget_2 : caller_fr.locals.get arg2Loc = some arg2Ptr)
    (hwf_2 : arg2_ty.Wf T env.prog) (hno_2 : arg2_ty.hasNoSafePtrs = true)
    (hfty_3 : caller_fr.func.locals.get arg3Loc = some arg3_ty) (hget_3 : caller_fr.locals.get arg3Loc = some arg3Ptr)
    (hwf_3 : arg3_ty.Wf T env.prog) (hno_3 : arg3_ty.hasNoSafePtrs = true)
    (hfty_ret : caller_fr.func.locals.get retLoc = some ret_ty) (hget_ret : caller_fr.locals.get retLoc = some retPtr)
    (hfn_ptr : env.fn_ptrs.get fnName = some fnPtr) (hfn_from : (env.fnFromPtr (.Ptr (fnPtr.widen none))).run = .ret (.ok callee))
    (hwf_fn : Function.Wf T callee env.prog) (hvsz : Function.localsValidSize T callee = true)
    (hconv : conv = callee.calling_convention) (hcal_ret : callee.locals.get callee.ret = some ret_ty)
    (hret_compat : checkAbiCompatibility ret_ty ret_ty = .ret true)
    (hargs : callee.args = [arg1Cal, arg2Cal, arg3Cal])
    (hcal_1 : callee.locals.get arg1Cal = some cal_arg1_ty) (hcompat_1 : checkAbiCompatibility arg1_ty cal_arg1_ty = .ret true)
    (hcal_2 : callee.locals.get arg2Cal = some cal_arg2_ty) (hcompat_2 : checkAbiCompatibility arg2_ty cal_arg2_ty = .ret true)
    (hcal_3 : callee.locals.get arg3Cal = some cal_arg3_ty) (hcompat_3 : checkAbiCompatibility arg3_ty cal_arg3_ty = .ret true)
    (hpack : P_pre ∗ D1 ⊢ Pre [(arg1Val, arg1_ty), (arg2Val, arg2_ty), (arg3Val, arg3_ty)]) :
    ▷ (live_place_pts_uninit T env { ptr := retPtr.widen none, aligned := true } (.own 1) ret_ty ∗
        live_place_pts T env { ptr := arg1Ptr.widen none, aligned := true } (.own 1) arg1Val arg1_ty ∗ D1 ∗
        live_place_pts T env { ptr := arg2Ptr.widen none, aligned := true } (.own 1) arg2Val arg2_ty ∗
        live_place_pts T env { ptr := arg3Ptr.widen none, aligned := true } (.own 1) arg3Val arg3_ty ∗ P_pre ∗
        live_fn_spec env TermPost callee Pre Post ∗
        (∀ ret_val, Post ret_val -∗ val_valid T env ret_val ret_ty -∗
          live_place_pts T env { ptr := retPtr.widen none, aligned := true } (.own 1) ret_val ret_ty -∗
          live_place_pts_uninit T env { ptr := arg1Ptr.widen none, aligned := true } (.own 1) arg1_ty -∗
          live_place_pts_uninit T env { ptr := arg2Ptr.widen none, aligned := true } (.own 1) arg2_ty -∗
          live_place_pts_uninit T env { ptr := arg3Ptr.widen none, aligned := true } (.own 1) arg3_ty -∗
          cfg_region_wp env TermPost tid exits
            { stack := callers ++ [caller_fr.jumpToBlock nb], state := .Enabled, unwind_payloads := up })) ⊢
      cfg_region_wp env TermPost tid exits { stack := callers ++ [caller_fr], state := .Enabled, unwind_payloads := up } := by
  iintro ⟨Hret, Ha1, HD1, Ha2, Ha3, HP, Hfn, Hk⟩
  let Q : IProp GF := iprop(
    live_place_pts_uninit T env { ptr := arg1Ptr.widen none, aligned := true } (.own 1) arg1_ty ∗
    live_place_pts_uninit T env { ptr := arg2Ptr.widen none, aligned := true } (.own 1) arg2_ty ∗
    live_place_pts_uninit T env { ptr := arg3Ptr.widen none, aligned := true } (.own 1) arg3_ty)
  iapply (live_wp_call_frame hwide env TermPost tid exits callers caller_fr up blk fnName fnPtrTy conv
    [.InPlace (.Local arg1Loc), .InPlace (.Local arg2Loc), .InPlace (.Local arg3Loc)]
    retLoc nb ub callee fnPtr retPtr ret_ty ret_ty Pre Post
    hbb hlen hterm hfty_ret hget_ret hfn_ptr hfn_from hwf_fn hvsz hconv hcal_ret rfl hret_compat
    iprop(live_place_pts T env { ptr := arg1Ptr.widen none, aligned := true } (.own 1) arg1Val arg1_ty ∗ D1 ∗
      live_place_pts T env { ptr := arg2Ptr.widen none, aligned := true } (.own 1) arg2Val arg2_ty ∗
      live_place_pts T env { ptr := arg3Ptr.widen none, aligned := true } (.own 1) arg3Val arg3_ty ∗ P_pre)
    Q [(arg1Val, arg1_ty), (arg2Val, arg2_ty), (arg3Val, arg3_ty)] ?_ (by rw [hargs]; rfl) ?_)
  · iintro ⟨Ha1, HD1, Ha2, Ha3, Hp⟩
    iapply (evalArgsWP_inPlace_local_ptr env TermPost tid arg1Loc
      [ArgumentExpr.InPlace (.Local arg2Loc), ArgumentExpr.InPlace (.Local arg3Loc)]
      callers caller_fr up arg1_ty arg1Ptr arg1Val D1 hfty_1 hget_1 hwf_1 hd1)
    isplitl [Ha1]; · iexact Ha1
    isplitl [HD1]; · iexact HD1
    iintro Hu1 #Hv1 HD1'
    iapply (evalArgsWP_inPlace_local_noSafePtrs env TermPost tid arg2Loc
      [ArgumentExpr.InPlace (.Local arg3Loc)] callers caller_fr up arg2_ty arg2Ptr arg2Val hfty_2 hget_2 hwf_2 hno_2)
    isplitl [Ha2]; · iexact Ha2
    iintro Hu2 #Hv2
    iapply (evalArgsWP_inPlace_local_noSafePtrs env TermPost tid arg3Loc []
      callers caller_fr up arg3_ty arg3Ptr arg3Val hfty_3 hget_3 hwf_3 hno_3)
    isplitl [Ha3]; · iexact Ha3
    iintro Hu3 #Hv3
    dsimp only [evalArgsWP, listSep]
    isplitr; · ipureintro; exact ⟨rfl, rfl⟩
    isplitr; · { isplitr; { iexact Hv1 }; isplitr; { iexact Hv2 }; isplitr; { iexact Hv3 }; iempintro }
    isplitl [Hp HD1']; · iapply hpack; iframe Hp HD1'
    dsimp only [Q]; iframe Hu1 Hu2 Hu3
  · intro loc cval cty hc; rw [hargs] at hc; simp at hc
    rcases hc with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
    · exact ⟨cal_arg1_ty, hcal_1, hcompat_1, hwf_1⟩
    · exact ⟨cal_arg2_ty, hcal_2, hcompat_2, hwf_2⟩
    · exact ⟨cal_arg3_ty, hcal_3, hcompat_3, hwf_3⟩
  · inext; isplitl [Hret]; · iexact Hret
    isplitl [Ha1 HD1 Ha2 Ha3 HP]; · iframe Ha1 HD1 Ha2 Ha3 HP
    isplitl [Hfn]; · iexact Hfn
    iintro %rv ⟨Hu1, Hu2, Hu3⟩ Hp Hr
    icases live_place_pts_extract_val_valid env _ _ rv ret_ty $$ Hr with ⟨Hr, #Hv⟩
    iapply Hk $$ Hp Hv Hr Hu1 Hu2 Hu3

end VecDropCfgHelpers

/-! ## Section 2: `RawVec::drop` & `Vec<T, Global>` `drop_glue` -/

section RawVecAndVecDropSpecs

variable {T : Type} [Target T] {GF : BundledGFunctors} {hlc : HasLC}
  [InvGS_gen hlc GF] [BasicMemGS T GF] [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF]
  [LLBCBaseGS GF] {Eff : _root_.ITree.Effect.{0}} {pc : ProgCtx T}

/-- `NaPool γt (↑unsyncN)`-absorbing `LFnSpec` for `RawVec<T, Global>::drop(&mut self)`
    (explicitly parameterized by receiver place `p_v : MrPlace`).
    Deallocates `(aid, ptr, allocSz, elemAl)` via `Global::deallocate` / `__rust_dealloc`
    when `needsDealloc = true` (`elemSz ≠ 0 ∧ 0 < allocSz`), executes a 0-dealloc no-op
    when `needsDealloc = false` (`elemSz = 0 ∨ cap = 0`), and leaves `p_v` uninitialized. -/
noncomputable def rawVecDropSpec (pc : ProgCtx T)
    (elemSz : Size) (elemAl : Align)
    (callerPtrTy : PtrType) (rawTy bufTy : Ty) (rawSize : Size)
    (p_v : MrPlace) (mv_raw : MrValue)
    (needsDealloc : Bool) (aid : AllocId) (ptr : MrPtr) (allocSz : Size) : LFnSpec GF where
  Pre γt args := iprop(
    ⌜args = [(.Ptr p_v.ptr, .Ptr callerPtrTy)] ∧
      p_v.ptr.metadata = none ∧ p_v.aligned = true ∧ p_v.ptr.thin_pointer.addr ≠ 0 ∧
      (needsDealloc = true → elemSz.bytesNat ≠ 0 ∧ 0 < allocSz.bytesNat ∧
        ptr.thin_pointer.provenance = some (aid, ()) ∧
        elemAl.isAligned ptr.thin_pointer.addr = true)⌝ ∗
    NaPool γt (↑unsyncN) ∗
    live_place_pts T pc.env p_v (.own 1) mv_raw rawTy ∗
    live_place_inbounds T p_v rawSize ∗
    (if needsDealloc then
      stackSlotTok T aid .Heap ptr.thin_pointer.addr allocSz elemAl ∗
      live_place_pts_uninit T pc.env { ptr := ptr.thin_pointer.widen none, aligned := true } (.own 1) bufTy
    else emp))
  Post γt rv := iprop(
    ⌜rv = .Tuple []⌝ ∗
    NaPool γt (↑unsyncN) ∗
    live_place_pts_uninit T pc.env p_v (.own 1) rawTy ∗
    live_place_inbounds T p_v rawSize)

/-- **RawVec Dealloc Adapter (`rawVecDealloc_of_globalDeallocate`)**:
    verifies a MiniRust `RawVec` dealloc shim CFG that obtains `&Global` (`globRefFn`),
    `NonNull<u8>` buffer pointer (`rawPtrFn`), and `Layout(allocSz, elemAl)` (`rawLayoutFn`),
    invokes `Global::deallocate` (`std_live_fn_spec_globalDeallocate` spec) to free
    `stackSlotTok T aid .Heap ... ∗ live_place_pts_uninit ... bufTy`, and leaves `p_v` uninitialized. -/
theorem rawVecDealloc_of_globalDeallocate
    (hwide : Target.WidePtrWf T)
    (TermPost : TerminationInfo → IProp GF)
    (elemSz : Size) (elemAl : Align) (d : Int)
    (callerPtrTy : PtrType) (rawTy bufTy : Ty) (rawSize : Size)
    (p_v : MrPlace) (mv_raw : MrValue) (aid : AllocId) (ptr : MrPtr) (allocSz : Size)
    (p_g : Pointer (BasicProvenance Unit)) (dq_g : DFrac)
    (func globRefFn rawPtrFn rawLayFn globDeallocFn : Function)
    (globRefName rawPtrName rawLayName globDeallocName : FnName)
    (globRefPtr rawPtrPtr rawLayPtr globDeallocPtr : ThinPointer (BasicProvenance Unit))
    (t_g t_ptr t_lay c_rp c_rl c_g c_p c_l : LocalName)
    (b0 w_g b1 w_ptr b2 w_lay b3 w_gd b_ret : BbName)
    (w_g_stmts w_ptr_stmts w_lay_stmts w_gd_stmts : List MiniRust.Statement)
    (uw_g uw_ptr uw_lay uw_gd : Option BbName)
    (hcaller_mk : callerPtrTy.metaKind = .None)
    (_hraw_lay : ∃ rsz ral, rawTy.layout? T = some (.Sized rsz ral))
    (hwf : func.Wf T pc.env.prog) (hargs : func.args = [ln 1]) (hret : func.ret = ln 0) (hstart : func.start = b0)
    (ht_ge : ∀ t ∈ [t_g, t_ptr, t_lay], compare (ln 2) t ≠ .gt)
    (ht_nodup : [ln 0, ln 1, t_g, t_ptr, t_lay].Nodup)
    (hf0 : func.locals.get (ln 0) = some mrUnitTy)
    (hf1 : func.locals.get (ln 1) = some (.Ptr callerPtrTy))
    (hf_g : func.locals.get t_g = some stdGlobalRefTy)
    (hf_ptr : func.locals.get t_ptr = some stdNonNullThinTy)
    (hf_lay : func.locals.get t_lay = some stdLayoutTy)
    (hbb0 : func.blocks.get b0 = some ⟨[.StorageLive t_g, .StorageLive t_ptr, .StorageLive t_lay],
      .Call (.Constant (.FnPointer globRefName) (.Ptr .FnPtr)) func.calling_convention
        [] (.Local t_g) (some w_g) uw_g, .Regular⟩)
    (hbbWG : func.blocks.get w_g = some ⟨w_g_stmts, .Goto b1, .Regular⟩)
    (hwG : w_g_stmts = [] ∨ w_g_stmts = [.Validate (.Local t_g) false])
    (hbb1 : func.blocks.get b1 = some ⟨[],
      .Call (.Constant (.FnPointer rawPtrName) (.Ptr .FnPtr)) func.calling_convention
        [.ByValue (.Load (.Local (ln 1)))] (.Local t_ptr) (some w_ptr) uw_ptr, .Regular⟩)
    (hbbWPtr : func.blocks.get w_ptr = some ⟨w_ptr_stmts, .Goto b2, .Regular⟩)
    (hwPtr : w_ptr_stmts = [] ∨ w_ptr_stmts = [.Validate (.Local t_ptr) false])
    (hbb2 : func.blocks.get b2 = some ⟨[],
      .Call (.Constant (.FnPointer rawLayName) (.Ptr .FnPtr)) func.calling_convention
        [.ByValue (.Load (.Local (ln 1)))] (.Local t_lay) (some w_lay) uw_lay, .Regular⟩)
    (hbbWLay : func.blocks.get w_lay = some ⟨w_lay_stmts, .Goto b3, .Regular⟩)
    (hwLay : w_lay_stmts = [] ∨ w_lay_stmts = [.Validate (.Local t_lay) false])
    (hbb3 : func.blocks.get b3 = some ⟨[],
      .Call (.Constant (.FnPointer globDeallocName) (.Ptr .FnPtr)) func.calling_convention
        [.InPlace (.Local t_g), .InPlace (.Local t_ptr), .InPlace (.Local t_lay)] (.Local (ln 0)) (some w_gd) uw_gd,
      .Regular⟩)
    (hbbWGd : func.blocks.get w_gd = some ⟨w_gd_stmts, .Goto b_ret, .Regular⟩)
    (hwGd : w_gd_stmts = [] ∨ w_gd_stmts = [.Validate (.Local (ln 0)) false])
    (hbbRet : func.blocks.get b_ret = some ⟨[.StorageDead t_lay, .StorageDead t_ptr, .StorageDead t_g], .Return, .Regular⟩)
    (hg_ptr : pc.env.fn_ptrs.get globRefName = some globRefPtr)
    (hg_from : (pc.env.fnFromPtr (.Ptr (globRefPtr.widen none))).run = .ret (.ok globRefFn))
    (hg_wf : Function.Wf T globRefFn pc.env.prog) (hg_vsz : globRefFn.localsValidSize T = true)
    (hg_conv : func.calling_convention = globRefFn.calling_convention)
    (hg_ret : globRefFn.locals.get globRefFn.ret = some stdGlobalRefTy) (hg_args : globRefFn.args = [])
    (hrp_ptr : pc.env.fn_ptrs.get rawPtrName = some rawPtrPtr)
    (hrp_from : (pc.env.fnFromPtr (.Ptr (rawPtrPtr.widen none))).run = .ret (.ok rawPtrFn))
    (hrp_wf : Function.Wf T rawPtrFn pc.env.prog) (hrp_vsz : rawPtrFn.localsValidSize T = true)
    (hrp_conv : func.calling_convention = rawPtrFn.calling_convention)
    (hrp_ret : rawPtrFn.locals.get rawPtrFn.ret = some stdNonNullThinTy)
    (hrp_args : rawPtrFn.args = [c_rp]) (hrp_a0 : rawPtrFn.locals.get c_rp = some (.Ptr callerPtrTy))
    (hrl_ptr : pc.env.fn_ptrs.get rawLayName = some rawLayPtr)
    (hrl_from : (pc.env.fnFromPtr (.Ptr (rawLayPtr.widen none))).run = .ret (.ok rawLayFn))
    (hrl_wf : Function.Wf T rawLayFn pc.env.prog) (hrl_vsz : rawLayFn.localsValidSize T = true)
    (hrl_conv : func.calling_convention = rawLayFn.calling_convention)
    (hrl_ret : rawLayFn.locals.get rawLayFn.ret = some stdLayoutTy)
    (hrl_args : rawLayFn.args = [c_rl]) (hrl_a0 : rawLayFn.locals.get c_rl = some (.Ptr callerPtrTy))
    (hgd_ptr : pc.env.fn_ptrs.get globDeallocName = some globDeallocPtr)
    (hgd_from : (pc.env.fnFromPtr (.Ptr (globDeallocPtr.widen none))).run = .ret (.ok globDeallocFn))
    (hgd_wf : Function.Wf T globDeallocFn pc.env.prog) (hgd_vsz : globDeallocFn.localsValidSize T = true)
    (hgd_conv : func.calling_convention = globDeallocFn.calling_convention)
    (hgd_ret : globDeallocFn.locals.get globDeallocFn.ret = some mrUnitTy)
    (hgd_args : globDeallocFn.args = [c_g, c_p, c_l])
    (hgd_a0 : globDeallocFn.locals.get c_g = some stdGlobalRefTy)
    (hgd_a1 : globDeallocFn.locals.get c_p = some stdNonNullThinTy)
    (hgd_a2 : globDeallocFn.locals.get c_l = some stdLayoutTy)
    (hderef : ∀ tid,
      live_place_pts T pc.env p_v (.own 1) mv_raw rawTy ∗ live_place_inbounds T p_v rawSize ⊢@{IProp GF}
        WPi (embedLangStep tid (pc.env.checkValueDerefLang (.Ptr p_v.ptr) (.Ptr callerPtrTy)).run) @>
          langH T (threadWP pc.env TermPost) NoErrPost; ⊤ {{ fun () =>
            iprop(live_place_pts T pc.env p_v (.own 1) mv_raw rawTy ∗ live_place_inbounds T p_v rawSize) }})
    (hderef_g : ∀ tid,
      live_place_pts T pc.env { ptr := p_g, aligned := true } dq_g (.Tuple []) mrUnitTy ∗
        live_place_inbounds T { ptr := p_g, aligned := true } ⟨0⟩ ⊢@{IProp GF}
        WPi (embedLangStep tid (pc.env.checkValueDerefLang (.Ptr p_g) stdGlobalRefTy).run) @>
          langH T (threadWP pc.env TermPost) NoErrPost; ⊤ {{ fun () =>
            iprop(live_place_pts T pc.env { ptr := p_g, aligned := true } dq_g (.Tuple []) mrUnitTy ∗
              live_place_inbounds T { ptr := p_g, aligned := true } ⟨0⟩) }}) :
    let gdLiveSpec : Prop → IProp GF := fun _ => live_fn_spec pc.env TermPost globDeallocFn
      (fun args => iprop(⌜args = [(.Ptr p_g, stdGlobalRefTy),
            (.Ptr (ptr.thin_pointer.widen none), stdNonNullThinTy), (stdLayoutVal allocSz.bytes d, stdLayoutTy)] ∧
            p_g.metadata = none⌝ ∗
          live_place_pts T pc.env { ptr := p_g, aligned := true } dq_g (.Tuple []) mrUnitTy ∗
          live_place_inbounds T { ptr := p_g, aligned := true } ⟨0⟩ ∗
          stackSlotTok T aid .Heap ptr.thin_pointer.addr allocSz elemAl ∗
          live_place_pts_uninit T pc.env { ptr := ptr.thin_pointer.widen none, aligned := true } (.own 1) bufTy))
      (fun rv => iprop(⌜rv = .Tuple []⌝ ∗
          live_place_pts T pc.env { ptr := p_g, aligned := true } dq_g (.Tuple []) mrUnitTy ∗
          live_place_inbounds T { ptr := p_g, aligned := true } ⟨0⟩))
    lfn_spec pc TermPost globRefFn
      { Pre := fun _ args => iprop(⌜args = []⌝)
        Post := fun _ rv => iprop(⌜rv = .Ptr p_g ∧ p_g.metadata = none⌝ ∗
          live_place_pts T pc.env { ptr := p_g, aligned := true } dq_g (.Tuple []) mrUnitTy ∗
          live_place_inbounds T { ptr := p_g, aligned := true } ⟨0⟩) } ∗
    lfn_spec pc TermPost rawPtrFn
      { Pre := fun _ args => iprop(⌜args = [(.Ptr p_v.ptr, .Ptr callerPtrTy)]⌝ ∗
          live_place_pts T pc.env p_v (.own 1) mv_raw rawTy ∗ live_place_inbounds T p_v rawSize)
        Post := fun _ rv => iprop(⌜rv = .Ptr (ptr.thin_pointer.widen none)⌝ ∗
          live_place_pts T pc.env p_v (.own 1) mv_raw rawTy ∗ live_place_inbounds T p_v rawSize) } ∗
    lfn_spec pc TermPost rawLayFn
      { Pre := fun _ args => iprop(⌜args = [(.Ptr p_v.ptr, .Ptr callerPtrTy)]⌝ ∗
          live_place_pts T pc.env p_v (.own 1) mv_raw rawTy ∗ live_place_inbounds T p_v rawSize)
        Post := fun _ rv => iprop(⌜rv = stdLayoutVal allocSz.bytes d⌝ ∗
          live_place_pts T pc.env p_v (.own 1) mv_raw rawTy ∗ live_place_inbounds T p_v rawSize) } ∗
    □ (gdLiveSpec True) ⊢@{IProp GF}
      lfn_spec pc TermPost func
        (rawVecDropSpec pc elemSz elemAl callerPtrTy rawTy bufTy rawSize p_v mv_raw true aid ptr allocSz) := by
  intro gdLiveSpec
  have hcompat_ptr : checkAbiCompatibility (.Ptr callerPtrTy) (.Ptr callerPtrTy) = .ret true :=
    checkAbiCompatibility_thin_ptr_refl callerPtrTy hcaller_mk
  have hlay_p1 : (Ty.Ptr callerPtrTy).layout? T = some (.Sized (Target.ptrSize T) (Target.ptrAlign T)) := by
    unfold Ty.layout?; rw [ite_eq_left (by simp [hcaller_mk])]
  have hwf0 : mrUnitTy.Wf T pc.env.prog := (Function.wf_locals_get hwf hf0).1
  have hwf1 : (Ty.Ptr callerPtrTy).Wf T pc.env.prog := (Function.wf_locals_get hwf hf1).1
  have hwf_g : stdGlobalRefTy.Wf T pc.env.prog := (Function.wf_locals_get hwf hf_g).1
  have hwf_ptr : stdNonNullThinTy.Wf T pc.env.prog := (Function.wf_locals_get hwf hf_ptr).1
  have hwf_lay : stdLayoutTy.Wf T pc.env.prog := (Function.wf_locals_get hwf hf_lay).1
  have hno_u : mrUnitTy.hasNoSafePtrs = true := ty_hasNoSafePtrs_unit
  have hno_nn : stdNonNullThinTy.hasNoSafePtrs = true := stdNonNullThinTy_hasNoSafePtrs
  have hno_lay : stdLayoutTy.hasNoSafePtrs = true := stdLayoutTy_hasNoSafePtrs
  have hsz_g := ty_wf_layout_sized_validSize T pc.env.prog stdGlobalRefTy (Target.ptrSize T) (Target.ptrAlign T) hwf_g rfl
  have hsz_nn := ty_wf_layout_sized_validSize T pc.env.prog stdNonNullThinTy (Target.ptrSize T) (Target.ptrAlign T) hwf_ptr rfl
  have hsz_lay := ty_wf_layout_sized_validSize T pc.env.prog stdLayoutTy ⟨16⟩ ⟨3⟩ hwf_lay (stdLayoutTy_layout? T)
  have ht_g_ge := ht_ge t_g (by simp); have ht_p_ge := ht_ge t_ptr (by simp); have ht_l_ge := ht_ge t_lay (by simp)
  have hne01 : ln 0 ≠ ln 1 := by decide
  have hne0g := vecDrop_nodup_get_ne ht_nodup 0 2 (by simp) (by simp) (by decide)
  have hne1g := vecDrop_nodup_get_ne ht_nodup 1 2 (by simp) (by simp) (by decide)
  have hne0p := vecDrop_nodup_get_ne ht_nodup 0 3 (by simp) (by simp) (by decide)
  have hne1p := vecDrop_nodup_get_ne ht_nodup 1 3 (by simp) (by simp) (by decide)
  have hnegp := vecDrop_nodup_get_ne ht_nodup 2 3 (by simp) (by simp) (by decide)
  have hne0l := vecDrop_nodup_get_ne ht_nodup 0 4 (by simp) (by simp) (by decide)
  have hne1l := vecDrop_nodup_get_ne ht_nodup 1 4 (by simp) (by simp) (by decide)
  have hnegl := vecDrop_nodup_get_ne ht_nodup 2 4 (by simp) (by simp) (by decide)
  have hnepl := vecDrop_nodup_get_ne ht_nodup 3 4 (by simp) (by simp) (by decide)
  let P_ctx : IProp GF := iprop(
    lfn_spec pc TermPost globRefFn
      { Pre := fun _ args => iprop(⌜args = []⌝)
        Post := fun _ rv => iprop(⌜rv = .Ptr p_g ∧ p_g.metadata = none⌝ ∗
          live_place_pts T pc.env { ptr := p_g, aligned := true } dq_g (.Tuple []) mrUnitTy ∗
          live_place_inbounds T { ptr := p_g, aligned := true } ⟨0⟩) } ∗
    lfn_spec pc TermPost rawPtrFn
      { Pre := fun _ args => iprop(⌜args = [(.Ptr p_v.ptr, .Ptr callerPtrTy)]⌝ ∗
          live_place_pts T pc.env p_v (.own 1) mv_raw rawTy ∗ live_place_inbounds T p_v rawSize)
        Post := fun _ rv => iprop(⌜rv = .Ptr (ptr.thin_pointer.widen none)⌝ ∗
          live_place_pts T pc.env p_v (.own 1) mv_raw rawTy ∗ live_place_inbounds T p_v rawSize) } ∗
    lfn_spec pc TermPost rawLayFn
      { Pre := fun _ args => iprop(⌜args = [(.Ptr p_v.ptr, .Ptr callerPtrTy)]⌝ ∗
          live_place_pts T pc.env p_v (.own 1) mv_raw rawTy ∗ live_place_inbounds T p_v rawSize)
        Post := fun _ rv => iprop(⌜rv = stdLayoutVal allocSz.bytes d⌝ ∗
          live_place_pts T pc.env p_v (.own 1) mv_raw rawTy ∗ live_place_inbounds T p_v rawSize) } ∗
    □ gdLiveSpec True)
  iintro ⟨#HgSpec, #HrpSpec, #HrlSpec, #HgdSpec⟩
  iapply (vecDrop_enter_lfn_1 pc TermPost func _ P_ctx b0 mrUnitTy (.Ptr callerPtrTy) ⟨0⟩ (Target.ptrSize T) ⟨0⟩ (Target.ptrAlign T)
    hargs hret hstart hf0 hf1 rfl hlay_p1)
  · intro γt F tid callers caller_fr nb ub caller_ret_ptr up fr_locals ret_ptr p1 id0 id1 v1 ty1
      hlive hprov0 hprov1
    iunfold rawVecDropSpec
    simp only [↓reduceIte]
    iintro ⟨#Hboth, ⟨%⟨harg, hpv_meta, hpv_al, hpv_nz, _⟩, Hpool_u, Hpts_v, #Hinb_v, Htok_h, Hun_h⟩,
      Hpool, Htok0, Hun0, Htok1, Hp1, Hdst, Hcont⟩
    icases Hboth with ⟨#HgSpec, #HrpSpec, #HrlSpec, #HgdSpec⟩
    injection harg with hv1 _; injection hv1 with hv1_eq hty1_eq; subst hv1_eq; subst hty1_eq
    std_sl_hl hlive pt_g id_g hprov_g Htok_g Hun_g at t_g with hbb0, hf_g, hsz_g
    std_sl_hl hlive pt_p id_p hprov_p Htok_p Hun_p at t_ptr with hbb0, hf_ptr, hsz_nn
    std_sl_hl hlive pt_l id_l hprov_l Htok_l Hun_l at t_lay with hbb0, hf_lay, hsz_lay
    ihave #HgLive := lfn_spec_to_live_fn_spec pc TermPost globRefFn _ γt F $$ HgSpec
    ihave #HrpLive := lfn_spec_to_live_fn_spec pc TermPost rawPtrFn _ γt F $$ HrpSpec
    ihave #HrlLive := lfn_spec_to_live_fn_spec pc TermPost rawLayFn _ γt F $$ HrlSpec
    iapply (vecDrop_call_0 hwide pc.env TermPost tid (fun _ _ => iprop(False)) (callers ++ [caller_fr])
      _ up _ globRefName (.Ptr .FnPtr) func.calling_convention t_g w_g uw_g globRefFn globRefPtr pt_g stdGlobalRefTy
      (fun args => iprop(⌜args = []⌝ ∗ NaPool γt F))
      (fun rv => iprop((⌜rv = .Ptr p_g ∧ p_g.metadata = none⌝ ∗
        live_place_pts T pc.env { ptr := p_g, aligned := true } dq_g (.Tuple []) mrUnitTy ∗
        live_place_inbounds T { ptr := p_g, aligned := true } ⟨0⟩) ∗ NaPool γt F)))
    { exact hbb0 }; { rfl }; { rfl }; { exact hf_g }; { exact hlive.get (by live_mem) }
    { exact hg_ptr }; { exact hg_from }; { exact hg_wf }; { exact hg_vsz }; { exact hg_conv }
    { exact hg_ret }; { exact std_abi_self_ref_global }; { exact hg_args }
    inext; isplitl [Hun_g]; { iexact Hun_g }
    isplitl [Hpool]; { isplitr; · { ipureintro; rfl }; iexact Hpool }
    isplitr; · iexact HgLive
    iintro %rv_g ⟨⟨%⟨hrv_g, hpg_meta⟩, Hpg_pts, #Hinb_g⟩, Hpool⟩ _ Hpt_g
    subst hrv_g; dsimp only [StackFrame.jumpToBlock]
    iapply (vecDrop_step_opt_validate_goto_ptr hwide pc.env TermPost tid (fun _ _ => iprop(False)) (callers ++ [caller_fr]) func _
      (.BackToCaller (some nb) ub caller_ret_ptr) up w_g b1 w_g_stmts t_g stdGlobalRefTy pt_g (.Ptr p_g)
      (iprop(live_place_pts T pc.env { ptr := p_g, aligned := true } dq_g (.Tuple []) mrUnitTy ∗
        live_place_inbounds T { ptr := p_g, aligned := true } ⟨0⟩)))
    { exact hbbWG }; { exact hwG }; { exact hf_g }; { exact hlive.get (by live_mem) }
    { exact hwf_g }; { exact hderef_g tid }
    inext; isplitl [Hpt_g]; { iexact Hpt_g }; isplitl [Hpg_pts]; { iframe Hpg_pts Hinb_g }
    iintro Hpt_g ⟨Hpg_pts, _⟩
    let Pre_rp : SpecList (MrValue × Ty) → IProp GF := fun args => iprop(
      (⌜args = [(.Ptr p_v.ptr, .Ptr callerPtrTy)]⌝ ∗
        live_place_pts T pc.env p_v (.own 1) mv_raw rawTy ∗ live_place_inbounds T p_v rawSize) ∗ NaPool γt F)
    let Post_rp : MrValue → IProp GF := fun rv => iprop(
      (⌜rv = .Ptr (ptr.thin_pointer.widen none)⌝ ∗
        live_place_pts T pc.env p_v (.own 1) mv_raw rawTy ∗ live_place_inbounds T p_v rawSize) ∗ NaPool γt F)
    iapply (vecDrop_call_1_byVal_ptr hwide pc.env TermPost tid (fun _ _ => iprop(False)) (callers ++ [caller_fr])
      _ up _ rawPtrName (.Ptr .FnPtr) func.calling_convention (ln 1) t_ptr w_ptr uw_ptr rawPtrFn rawPtrPtr
      p1 pt_p (.Ptr callerPtrTy) (.Ptr callerPtrTy) stdNonNullThinTy c_rp (.Ptr p_v.ptr)
      iprop(live_place_pts T pc.env p_v (.own 1) mv_raw rawTy ∗ live_place_inbounds T p_v rawSize) (NaPool γt F)
      Pre_rp Post_rp)
    { exact hbb1 }; { rfl }; { rfl }; { exact hf1 }; { exact hlive.get (by live_mem) }; { exact hwf1 }
    { exact hderef tid }
    { exact hf_ptr }; { exact hlive.get (by live_mem) }
    { exact hrp_ptr }; { exact hrp_from }; { exact hrp_wf }; { exact hrp_vsz }; { exact hrp_conv }
    { exact hrp_ret }; { exact std_abi_self_nonNull .None (Or.inl rfl) }; { exact hrp_args }; { exact hrp_a0 }; { exact hcompat_ptr }
    { iintro ⟨HF, Hv, #Hi⟩; dsimp only [Pre_rp]; isplitl [Hv]; · { isplitr; · { ipureintro; rfl }; iframe Hv Hi }; iexact HF }
    inext; isplitl [Hun_p]; { iexact Hun_p }; isplitl [Hp1]; { iexact Hp1 }
    isplitl [Hpts_v]; { iframe Hpts_v Hinb_v }; isplitl [Hpool]; { iexact Hpool }
    isplitr; · iexact HrpLive
    iintro %rv_p ⟨⟨%hrv_p, Hpts_v, _⟩, Hpool⟩ _ Hpt_p Hp1
    subst hrv_p; dsimp only [StackFrame.jumpToBlock]
    iapply (vecDrop_step_opt_validate_goto hwide pc.env TermPost tid (fun _ _ => iprop(False)) (callers ++ [caller_fr]) func _
      (.BackToCaller (some nb) ub caller_ret_ptr) up w_ptr b2 w_ptr_stmts t_ptr stdNonNullThinTy pt_p (.Ptr (ptr.thin_pointer.widen none)))
    { exact hbbWPtr }; { exact hwPtr }; { exact hf_ptr }; { exact hlive.get (by live_mem) }
    { exact hwf_ptr }; { exact hno_nn }
    inext; isplitl [Hpt_p]; { iexact Hpt_p }; iintro Hpt_p
    let Pre_rl : SpecList (MrValue × Ty) → IProp GF := fun args => iprop(
      (⌜args = [(.Ptr p_v.ptr, .Ptr callerPtrTy)]⌝ ∗
        live_place_pts T pc.env p_v (.own 1) mv_raw rawTy ∗ live_place_inbounds T p_v rawSize) ∗ NaPool γt F)
    let Post_rl : MrValue → IProp GF := fun rv => iprop(
      (⌜rv = stdLayoutVal allocSz.bytes d⌝ ∗
        live_place_pts T pc.env p_v (.own 1) mv_raw rawTy ∗ live_place_inbounds T p_v rawSize) ∗ NaPool γt F)
    iapply (vecDrop_call_1_byVal_ptr hwide pc.env TermPost tid (fun _ _ => iprop(False)) (callers ++ [caller_fr])
      _ up _ rawLayName (.Ptr .FnPtr) func.calling_convention (ln 1) t_lay w_lay uw_lay rawLayFn rawLayPtr
      p1 pt_l (.Ptr callerPtrTy) (.Ptr callerPtrTy) stdLayoutTy c_rl (.Ptr p_v.ptr)
      iprop(live_place_pts T pc.env p_v (.own 1) mv_raw rawTy ∗ live_place_inbounds T p_v rawSize) (NaPool γt F)
      Pre_rl Post_rl)
    { exact hbb2 }; { rfl }; { rfl }; { exact hf1 }; { exact hlive.get (by live_mem) }; { exact hwf1 }
    { exact hderef tid }
    { exact hf_lay }; { exact hlive.get (by live_mem) }
    { exact hrl_ptr }; { exact hrl_from }; { exact hrl_wf }; { exact hrl_vsz }; { exact hrl_conv }
    { exact hrl_ret }; { exact std_abi_self_layout }; { exact hrl_args }; { exact hrl_a0 }; { exact hcompat_ptr }
    { iintro ⟨HF, Hv, #Hi⟩; dsimp only [Pre_rl]; isplitl [Hv]; · { isplitr; · { ipureintro; rfl }; iframe Hv Hi }; iexact HF }
    inext; isplitl [Hun_l]; { iexact Hun_l }; isplitl [Hp1]; { iexact Hp1 }
    isplitl [Hpts_v]; { iframe Hpts_v Hinb_v }; isplitl [Hpool]; { iexact Hpool }
    isplitr; · iexact HrlLive
    iintro %rv_l ⟨⟨%hrv_l, Hpts_v, _⟩, Hpool⟩ _ Hpt_l Hp1
    subst hrv_l; dsimp only [StackFrame.jumpToBlock]
    iapply (vecDrop_step_opt_validate_goto hwide pc.env TermPost tid (fun _ _ => iprop(False)) (callers ++ [caller_fr]) func _
      (.BackToCaller (some nb) ub caller_ret_ptr) up w_lay b3 w_lay_stmts t_lay stdLayoutTy pt_l (stdLayoutVal allocSz.bytes d))
    { exact hbbWLay }; { exact hwLay }; { exact hf_lay }; { exact hlive.get (by live_mem) }
    { exact hwf_lay }; { exact hno_lay }
    inext; isplitl [Hpt_l]; { iexact Hpt_l }; iintro Hpt_l
    let Pre_gd : SpecList (MrValue × Ty) → IProp GF := fun args => iprop(
      ⌜args = [(.Ptr p_g, stdGlobalRefTy), (.Ptr (ptr.thin_pointer.widen none), stdNonNullThinTy),
        (stdLayoutVal allocSz.bytes d, stdLayoutTy)] ∧ p_g.metadata = none⌝ ∗
      live_place_pts T pc.env { ptr := p_g, aligned := true } dq_g (.Tuple []) mrUnitTy ∗
      live_place_inbounds T { ptr := p_g, aligned := true } ⟨0⟩ ∗
      stackSlotTok T aid .Heap ptr.thin_pointer.addr allocSz elemAl ∗
      live_place_pts_uninit T pc.env { ptr := ptr.thin_pointer.widen none, aligned := true } (.own 1) bufTy)
    let Post_gd : MrValue → IProp GF := fun rv => iprop(⌜rv = .Tuple []⌝ ∗
      live_place_pts T pc.env { ptr := p_g, aligned := true } dq_g (.Tuple []) mrUnitTy ∗
      live_place_inbounds T { ptr := p_g, aligned := true } ⟨0⟩)
    iapply (vecDrop_call_3_ptr1 hwide pc.env TermPost tid (fun _ _ => iprop(False)) (callers ++ [caller_fr])
      _ up _ globDeallocName (.Ptr .FnPtr) func.calling_convention t_g t_ptr t_lay (ln 0) w_gd uw_gd globDeallocFn globDeallocPtr
      pt_g pt_p pt_l ret_ptr stdGlobalRefTy stdNonNullThinTy stdLayoutTy stdGlobalRefTy stdNonNullThinTy stdLayoutTy mrUnitTy
      c_g c_p c_l (.Ptr p_g) (.Ptr (ptr.thin_pointer.widen none)) (stdLayoutVal allocSz.bytes d)
      iprop(live_place_pts T pc.env { ptr := p_g, aligned := true } dq_g (.Tuple []) mrUnitTy ∗
        live_place_inbounds T { ptr := p_g, aligned := true } ⟨0⟩)
      iprop(stackSlotTok T aid .Heap ptr.thin_pointer.addr allocSz elemAl ∗
        live_place_pts_uninit T pc.env { ptr := ptr.thin_pointer.widen none, aligned := true } (.own 1) bufTy)
      Pre_gd Post_gd)
    { exact hbb3 }; { rfl }; { rfl }; { exact hf_g }; { exact hlive.get (by live_mem) }; { exact hwf_g }
    { exact hderef_g tid }
    { exact hf_ptr }; { exact hlive.get (by live_mem) }; { exact hwf_ptr }; { exact hno_nn }
    { exact hf_lay }; { exact hlive.get (by live_mem) }; { exact hwf_lay }; { exact hno_lay }
    { exact hf0 }; { exact hlive.get (by live_mem) }
    { exact hgd_ptr }; { exact hgd_from }; { exact hgd_wf }; { exact hgd_vsz }; { exact hgd_conv }
    { exact hgd_ret }; { exact std_abi_self_unit }; { exact hgd_args }
    { exact hgd_a0 }; { exact std_abi_self_ref_global }
    { exact hgd_a1 }; { exact std_abi_self_nonNull .None (Or.inl rfl) }
    { exact hgd_a2 }; { exact std_abi_self_layout }
    { iintro ⟨⟨Ht_h, Hu_h⟩, Hg_p, #Hg_i⟩; dsimp only [Pre_gd]; isplitr; · { ipureintro; exact ⟨rfl, hpg_meta⟩ }; iframe Hg_p Hg_i Ht_h Hu_h }
    inext; isplitl [Hun0]; { iexact Hun0 }; isplitl [Hpt_g]; { iexact Hpt_g }
    isplitl [Hpg_pts]; { iframe Hpg_pts Hinb_g }; isplitl [Hpt_p]; { iexact Hpt_p }
    isplitl [Hpt_l]; { iexact Hpt_l }; isplitl [Htok_h Hun_h]; { iframe Htok_h Hun_h }
    isplitr; · iexact HgdSpec
    iintro %rv_gd ⟨%hrv_gd, _, _⟩ _ Hp0 Hun_g Hun_p Hun_l
    subst hrv_gd; dsimp only [StackFrame.jumpToBlock]
    iapply (vecDrop_step_opt_validate_goto hwide pc.env TermPost tid (fun _ _ => iprop(False)) (callers ++ [caller_fr]) func _
      (.BackToCaller (some nb) ub caller_ret_ptr) up w_gd b_ret w_gd_stmts (ln 0) mrUnitTy ret_ptr (.Tuple []))
    { exact hbbWGd }; { exact hwGd }; { exact hf0 }; { exact hlive.get (by live_mem) }
    { exact hwf0 }; { exact hno_u }
    inext; isplitl [Hp0]; { iexact Hp0 }; iintro Hp0
    std_sd_un_hb hlive Htok_l Hun_l at t_lay with hbbRet, hf_lay
    std_sd_un_hb hlive Htok_p Hun_p at t_ptr with hbbRet, hf_ptr
    std_sd_un_hb hlive Htok_g Hun_g at t_g with hbbRet, hf_g
    have hperm_ret := hlive.perm_ret (ret := ln 0) (ptr := ret_ptr) [(ln 1, p1)] (by live_mem) (by
      rw [std_removeLocal_cons_eq, std_removeLocal_cons_ne hne01.symm, std_removeLocal_nil])
    rw [← hret] at hperm_ret
    iapply (live_wp_return_fn_live hwide pc.env TermPost tid (fun _ _ => iprop(False)) caller_fr _ callers up _
      nb ub caller_ret_ptr ret_ptr mrUnitTy (.Tuple []) id0 ⟨0⟩ ⟨0⟩
      [(ln 1, p1)] (rawVecDropSpec pc elemSz elemAl callerPtrTy rawTy bufTy rawSize p_v mv_raw true aid ptr allocSz |>.Post γt))
    { exact hbbRet }; { rfl }; { rfl }; { rfl }; { rw [hret]; exact hf0 }; { rw [hret]; exact hlive.get (by live_mem) }
    { exact hperm_ret }; { exact hprov0 }; { rfl }; { exact hwf0 }; { exact hno_u }
    isplitl [Htok0]; { iexact Htok0 }; isplitl [Hp0]; { iexact Hp0 }
    isplitl [Hdst]; { iexact Hdst }
    isplitl [Hcont Hpool]
    · iintro %rv %cth %hjmp Hpost Hpts_c; iunfold rawVecDropSpec at Hpost
      iapply Hcont $$ %rv %cth [] Hpost Hpool Hpts_c
      ipureintro; exact hjmp
    isplitr [Hpool_u Hpts_v]
    · dsimp only [listSep]
      isplitl [Htok1 Hp1]
      · iapply (live_local_slot_res_of_pts pc.env func (ln 1) p1 id1 (Target.ptrSize T) (Target.ptrAlign T)
          (.Ptr p_v.ptr) (.Ptr callerPtrTy) hf1 hlay_p1 hprov1)
        iframe Htok1 Hp1
      · iempintro
    · iunfold rawVecDropSpec
      ihave Hun_v := live_place_pts_to_uninit pc.env p_v (.own 1) mv_raw rawTy $$ Hpts_v
      isplitr; · ipureintro; rfl
      iframe Hpool_u Hun_v Hinb_v
  · imodintro; dsimp only [P_ctx]; iframe HgSpec HrpSpec HrlSpec HgdSpec

/-- **MiniRust CFG `RawVec::drop` Proof (`rawVecDrop_lfn_spec`)**:
    verifies compiled `RawVec<T, Global>::drop(&mut self)` that queries whether deallocation
    is needed (`needsDeallocFn`), branching between 0-step no-dealloc (`cap == 0` or ZST `Vec<()>`)
    and `deallocFn` (freeing `(aid, ptr, allocSz, elemAl)` via `Global::deallocate` / `__rust_dealloc`),
    leaving `p_v` cleanly deinitialized (`live_place_pts_uninit`). -/
theorem rawVecDrop_lfn_spec
    (hwide : Target.WidePtrWf T) (TermPost : TerminationInfo → IProp GF)
    (elemSz : Size) (elemAl : Align)
    (callerPtrTy : PtrType) (rawTy bufTy : Ty) (rawSize : Size)
    (p_v : MrPlace) (mv_raw : MrValue)
    (needsDealloc : Bool) (aid : AllocId) (ptr : MrPtr) (allocSz : Size)
    (func needsFn deallocFn : Function) (needsName deallocName : FnName)
    (needsPtr deallocPtr : ThinPointer (BasicProvenance Unit))
    (t_need c_need c_dealloc : LocalName)
    (b0 b_check b_noop b_dealloc b_ret : BbName)
    (w_need w_dealloc : BbName) (uw_need uw_dealloc : Option BbName)
    (w_need_stmts w_dealloc_stmts : List MiniRust.Statement)
    (needCases : SpecMap Int BbName) (needFallback : BbName)
    (hcaller_mk : callerPtrTy.metaKind = .None)
    (hwf : func.Wf T pc.env.prog) (hargs : func.args = [ln 1]) (hret : func.ret = ln 0) (hstart : func.start = b0)
    (ht_ge : compare (ln 2) t_need ≠ .gt)
    (ht_nodup : [ln 0, ln 1, t_need].Nodup)
    (hf0 : func.locals.get (ln 0) = some mrUnitTy)
    (hf1 : func.locals.get (ln 1) = some (.Ptr callerPtrTy))
    (hf_need : func.locals.get t_need = some .Bool)
    (hbb0 : func.blocks.get b0 = some ⟨[.StorageLive t_need],
      .Call (.Constant (.FnPointer needsName) (.Ptr .FnPtr)) func.calling_convention
        [.ByValue (.Load (.Local (ln 1)))] (.Local t_need) (some w_need) uw_need, .Regular⟩)
    (hbbWNeed : func.blocks.get w_need = some ⟨w_need_stmts, .Goto b_check, .Regular⟩)
    (hwNeed : w_need_stmts = [] ∨ w_need_stmts = [.Validate (.Local t_need) false])
    (hbbCheck : func.blocks.get b_check = some ⟨[],
      .Switch (.UnOp (.Cast (.Transmute stdU8Ty)) (.Load (.Local t_need))) needCases needFallback, .Regular⟩)
    (hneed_tgt : ∀ b : Bool, (needCases.get (if b then 1 else 0)).getD needFallback =
      if b then b_dealloc else b_noop)
    (hbbNoop : func.blocks.get b_noop = some ⟨
      [.Assign (.Local (ln 0)) (.Tuple [] mrUnitTy)], .Goto b_ret, .Regular⟩)
    (hbbDealloc : func.blocks.get b_dealloc = some ⟨[],
      .Call (.Constant (.FnPointer deallocName) (.Ptr .FnPtr)) func.calling_convention
        [.InPlace (.Local (ln 1))] (.Local (ln 0)) (some w_dealloc) uw_dealloc, .Regular⟩)
    (hbbWDealloc : func.blocks.get w_dealloc = some ⟨w_dealloc_stmts, .Goto b_ret, .Regular⟩)
    (hwDealloc : w_dealloc_stmts = [] ∨ w_dealloc_stmts = [.Validate (.Local (ln 0)) false])
    (hbbRet : func.blocks.get b_ret = some ⟨[.StorageDead t_need], .Return, .Regular⟩)
    (hnd_ptr : pc.env.fn_ptrs.get needsName = some needsPtr)
    (hnd_from : (pc.env.fnFromPtr (.Ptr (needsPtr.widen none))).run = .ret (.ok needsFn))
    (hnd_wf : Function.Wf T needsFn pc.env.prog) (hnd_vsz : needsFn.localsValidSize T = true)
    (hnd_conv : func.calling_convention = needsFn.calling_convention)
    (hnd_ret : needsFn.locals.get needsFn.ret = some .Bool)
    (hnd_args : needsFn.args = [c_need]) (hnd_a0 : needsFn.locals.get c_need = some (.Ptr callerPtrTy))
    (hd_ptr : pc.env.fn_ptrs.get deallocName = some deallocPtr)
    (hd_from : (pc.env.fnFromPtr (.Ptr (deallocPtr.widen none))).run = .ret (.ok deallocFn))
    (hd_wf : Function.Wf T deallocFn pc.env.prog) (hd_vsz : deallocFn.localsValidSize T = true)
    (hd_conv : func.calling_convention = deallocFn.calling_convention)
    (hd_ret : deallocFn.locals.get deallocFn.ret = some mrUnitTy)
    (hd_args : deallocFn.args = [c_dealloc]) (hd_a0 : deallocFn.locals.get c_dealloc = some (.Ptr callerPtrTy))
    (hderef : ∀ tid,
      live_place_pts T pc.env p_v (.own 1) mv_raw rawTy ∗ live_place_inbounds T p_v rawSize ⊢@{IProp GF}
        WPi (embedLangStep tid (pc.env.checkValueDerefLang (.Ptr p_v.ptr) (.Ptr callerPtrTy)).run) @>
          langH T (threadWP pc.env TermPost) NoErrPost; ⊤ {{ fun () =>
            iprop(live_place_pts T pc.env p_v (.own 1) mv_raw rawTy ∗ live_place_inbounds T p_v rawSize) }}) :
    lfn_spec pc TermPost needsFn
      { Pre := fun _ args => iprop(⌜args = [(.Ptr p_v.ptr, .Ptr callerPtrTy)]⌝ ∗
          live_place_pts T pc.env p_v (.own 1) mv_raw rawTy ∗
          live_place_inbounds T p_v rawSize)
        Post := fun _ rv => iprop(⌜rv = .Bool needsDealloc⌝ ∗
          live_place_pts T pc.env p_v (.own 1) mv_raw rawTy ∗
          live_place_inbounds T p_v rawSize) } ∗
    (⌜needsDealloc = true⌝ -∗
      lfn_spec pc TermPost deallocFn
        (rawVecDropSpec pc elemSz elemAl callerPtrTy rawTy bufTy rawSize p_v mv_raw true aid ptr allocSz)) ⊢@{IProp GF}
      lfn_spec pc TermPost func
        (rawVecDropSpec pc elemSz elemAl callerPtrTy rawTy bufTy rawSize p_v mv_raw needsDealloc aid ptr allocSz) := by
  have hcompat_ptr : checkAbiCompatibility (.Ptr callerPtrTy) (.Ptr callerPtrTy) = .ret true :=
    checkAbiCompatibility_thin_ptr_refl callerPtrTy hcaller_mk
  have hlay_p1 : (Ty.Ptr callerPtrTy).layout? T = some (.Sized (Target.ptrSize T) (Target.ptrAlign T)) := by
    unfold Ty.layout?; rw [ite_eq_left (by simp [hcaller_mk])]
  have hwf0 : mrUnitTy.Wf T pc.env.prog := (Function.wf_locals_get hwf hf0).1
  have hwf1 : (Ty.Ptr callerPtrTy).Wf T pc.env.prog := (Function.wf_locals_get hwf hf1).1
  have hwf_b : Ty.Bool.Wf T pc.env.prog := (Function.wf_locals_get hwf hf_need).1
  have hno_u : mrUnitTy.hasNoSafePtrs = true := ty_hasNoSafePtrs_unit
  have hno_b : Ty.Bool.hasNoSafePtrs = true := by simp [Ty.hasNoSafePtrs]
  have hsz_b := ty_wf_layout_sized_validSize T pc.env.prog .Bool ⟨1⟩ ⟨0⟩ hwf_b rfl
  have hne01 : ln 0 ≠ ln 1 := by decide
  have hne0n := vecDrop_nodup_get_ne ht_nodup 0 2 (by simp) (by simp) (by decide)
  have hne1n := vecDrop_nodup_get_ne ht_nodup 1 2 (by simp) (by simp) (by decide)
  let P_ctx : IProp GF := iprop(
    lfn_spec pc TermPost needsFn
      { Pre := fun _ args => iprop(⌜args = [(.Ptr p_v.ptr, .Ptr callerPtrTy)]⌝ ∗
          live_place_pts T pc.env p_v (.own 1) mv_raw rawTy ∗
          live_place_inbounds T p_v rawSize)
        Post := fun _ rv => iprop(⌜rv = .Bool needsDealloc⌝ ∗
          live_place_pts T pc.env p_v (.own 1) mv_raw rawTy ∗
          live_place_inbounds T p_v rawSize) } ∗
    (⌜needsDealloc = true⌝ -∗
      lfn_spec pc TermPost deallocFn
        (rawVecDropSpec pc elemSz elemAl callerPtrTy rawTy bufTy rawSize p_v mv_raw true aid ptr allocSz)))
  iintro ⟨#HndSpec, #HdSpec⟩
  iapply (vecDrop_enter_lfn_1 pc TermPost func _ P_ctx b0 mrUnitTy (.Ptr callerPtrTy) ⟨0⟩ (Target.ptrSize T) ⟨0⟩ (Target.ptrAlign T)
    hargs hret hstart hf0 hf1 rfl hlay_p1)
  · intro γt F tid callers caller_fr nb ub caller_ret_ptr up fr_locals ret_ptr p1 id0 id1 v1 ty1
      hlive hprov0 hprov1
    iunfold rawVecDropSpec
    iintro ⟨#Hboth, ⟨%⟨harg, hpv_meta, hpv_al, hpv_nz, hpure⟩, Hpool_u, Hpts_v, #Hinb_v, Hbuf⟩,
      Hpool, Htok0, Hun0, Htok1, Hp1, Hdst, Hcont⟩
    icases Hboth with ⟨#HndSpec, #HdSpec⟩
    injection harg with hv1 _; injection hv1 with hv1_eq hty1_eq; subst hv1_eq; subst hty1_eq
    std_sl_hl hlive pt_n id_n hprov_n Htok_n Hun_n at t_need with hbb0, hf_need, hsz_b
    ihave #HndLive := lfn_spec_to_live_fn_spec pc TermPost needsFn _ γt F $$ HndSpec
    let Pre_nd : SpecList (MrValue × Ty) → IProp GF := fun args => iprop(
      (⌜args = [(.Ptr p_v.ptr, .Ptr callerPtrTy)]⌝ ∗
        live_place_pts T pc.env p_v (.own 1) mv_raw rawTy ∗ live_place_inbounds T p_v rawSize) ∗ NaPool γt F)
    let Post_nd : MrValue → IProp GF := fun rv => iprop(
      (⌜rv = .Bool needsDealloc⌝ ∗
        live_place_pts T pc.env p_v (.own 1) mv_raw rawTy ∗ live_place_inbounds T p_v rawSize) ∗ NaPool γt F)
    iapply (vecDrop_call_1_byVal_ptr hwide pc.env TermPost tid (fun _ _ => iprop(False)) (callers ++ [caller_fr])
      _ up _ needsName (.Ptr .FnPtr) func.calling_convention (ln 1) t_need w_need uw_need needsFn needsPtr
      p1 pt_n (.Ptr callerPtrTy) (.Ptr callerPtrTy) .Bool c_need (.Ptr p_v.ptr)
      iprop(live_place_pts T pc.env p_v (.own 1) mv_raw rawTy ∗ live_place_inbounds T p_v rawSize) (NaPool γt F)
      Pre_nd Post_nd)
    { exact hbb0 }; { rfl }; { rfl }; { exact hf1 }; { exact hlive.get (by live_mem) }; { exact hwf1 }
    { exact hderef tid }
    { exact hf_need }; { exact hlive.get (by live_mem) }
    { exact hnd_ptr }; { exact hnd_from }; { exact hnd_wf }; { exact hnd_vsz }; { exact hnd_conv }
    { exact hnd_ret }; { exact std_abi_self_bool }; { exact hnd_args }; { exact hnd_a0 }; { exact hcompat_ptr }
    { iintro ⟨HF, Hv, #Hi⟩; dsimp only [Pre_nd]; isplitl [Hv]; · { isplitr; · { ipureintro; rfl }; iframe Hv Hi }; iexact HF }
    inext; isplitl [Hun_n]; { iexact Hun_n }; isplitl [Hp1]; { iexact Hp1 }
    isplitl [Hpts_v]; { iframe Hpts_v Hinb_v }; isplitl [Hpool]; { iexact Hpool }
    isplitr; · iexact HndLive
    iintro %rv_n ⟨⟨%hrv_n, Hpts_v, _⟩, Hpool⟩ _ Hpt_n Hp1
    subst hrv_n; dsimp only [StackFrame.jumpToBlock]
    iapply (vecDrop_step_opt_validate_goto hwide pc.env TermPost tid (fun _ _ => iprop(False)) (callers ++ [caller_fr]) func _
      (.BackToCaller (some nb) ub caller_ret_ptr) up w_need b_check w_need_stmts t_need .Bool pt_n (.Bool needsDealloc))
    { exact hbbWNeed }; { exact hwNeed }; { exact hf_need }; { exact hlive.get (by live_mem) }
    { exact hwf_b }; { exact hno_b }
    inext; isplitl [Hpt_n]; { iexact Hpt_n }; iintro Hpt_n
    iapply (std_live_wp_switch_bool_transmute (R := iprop(emp)))
    { exact hbbCheck }; { rfl }; { rfl }; { exact hf_need }; { exact hlive.get (by live_mem) }; { exact hwf_b }
    inext; isplitl [Hpt_n]; { iexact Hpt_n }; isplitr; { iempintro }; iintro Hpt_n _
    dsimp only [StackFrame.jumpToBlock]; rw [hneed_tgt needsDealloc]
    cases needsDealloc
    · simp only [Bool.false_eq_true, ↓reduceIte]
      iapply (live_wp_assign_unit_tuple_uninit hwide)
      { exact hbbNoop }; { rfl }; { rfl }; { exact hf0 }; { exact hlive.get (by live_mem) }; { exact hwf0 }
      inext; isplitl [Hun0]; { iexact Hun0 }; iintro Hp0
      iapply live_wp_goto; { exact hbbNoop }; { rfl }; { rfl }; inext
      dsimp only [StackFrame.jumpToBlock]
      std_sd_hb hlive Htok_n Hpt_n at t_need with hbbRet, hf_need
      have hperm_ret := hlive.perm_ret (ret := ln 0) (ptr := ret_ptr) [(ln 1, p1)] (by live_mem) (by
        rw [std_removeLocal_cons_eq, std_removeLocal_cons_ne hne01.symm, std_removeLocal_nil])
      rw [← hret] at hperm_ret
      iapply (live_wp_return_fn_live hwide pc.env TermPost tid (fun _ _ => iprop(False)) caller_fr _ callers up _
        nb ub caller_ret_ptr ret_ptr mrUnitTy unitValue id0 ⟨0⟩ ⟨0⟩
        [(ln 1, p1)] (rawVecDropSpec pc elemSz elemAl callerPtrTy rawTy bufTy rawSize p_v mv_raw false aid ptr allocSz |>.Post γt))
      { exact hbbRet }; { rfl }; { rfl }; { rfl }; { rw [hret]; exact hf0 }; { rw [hret]; exact hlive.get (by live_mem) }
      { exact hperm_ret }; { exact hprov0 }; { rfl }; { exact hwf0 }; { exact hno_u }
      isplitl [Htok0]; { iexact Htok0 }; isplitl [Hp0]; { iexact Hp0 }
      isplitl [Hdst]; { iexact Hdst }
      isplitl [Hcont Hpool]
      · iintro %rv %cth %hjmp Hpost Hpts_c; iunfold rawVecDropSpec at Hpost
        iapply Hcont $$ %rv %cth [] Hpost Hpool Hpts_c
        ipureintro; exact hjmp
      isplitr [Hpool_u Hpts_v]
      · dsimp only [listSep]
        isplitl [Htok1 Hp1]
        · iapply (live_local_slot_res_of_pts pc.env func (ln 1) p1 id1 (Target.ptrSize T) (Target.ptrAlign T)
            (.Ptr p_v.ptr) (.Ptr callerPtrTy) hf1 hlay_p1 hprov1)
          iframe Htok1 Hp1
        · iempintro
      · iunfold rawVecDropSpec
        ihave Hun_v := live_place_pts_to_uninit pc.env p_v (.own 1) mv_raw rawTy $$ Hpts_v
        isplitr; · ipureintro; rfl
        iframe Hpool_u Hun_v Hinb_v
    · simp only [↓reduceIte]
      let D_de : IProp GF := iprop(live_place_pts T pc.env p_v (.own 1) mv_raw rawTy ∗ live_place_inbounds T p_v rawSize)
      let Pre_de : SpecList (MrValue × Ty) → IProp GF := fun args => iprop(
        (rawVecDropSpec pc elemSz elemAl callerPtrTy rawTy bufTy rawSize p_v mv_raw true aid ptr allocSz).Pre γt args ∗ NaPool γt F)
      let Post_de : MrValue → IProp GF := fun rv => iprop(
        (rawVecDropSpec pc elemSz elemAl callerPtrTy rawTy bufTy rawSize p_v mv_raw true aid ptr allocSz).Post γt rv ∗ NaPool γt F)
      iapply (vecDrop_call_1_ptr hwide pc.env TermPost tid (fun _ _ => iprop(False)) (callers ++ [caller_fr])
        _ up _ deallocName (.Ptr .FnPtr) func.calling_convention (ln 1) (ln 0) w_dealloc uw_dealloc deallocFn deallocPtr
        p1 ret_ptr (.Ptr callerPtrTy) (.Ptr callerPtrTy) mrUnitTy c_dealloc (.Ptr p_v.ptr)
        D_de
        iprop(NaPool γt (↑unsyncN) ∗
          (stackSlotTok T aid .Heap ptr.thin_pointer.addr allocSz elemAl ∗
            live_place_pts_uninit T pc.env { ptr := ptr.thin_pointer.widen none, aligned := true } (.own 1) bufTy) ∗
          NaPool γt F)
        Pre_de Post_de)
      { exact hbbDealloc }; { rfl }; { rfl }; { exact hf1 }; { exact hlive.get (by live_mem) }; { exact hwf1 }
      { exact hderef tid }
      { exact hf0 }; { exact hlive.get (by live_mem) }
      { exact hd_ptr }; { exact hd_from }; { exact hd_wf }; { exact hd_vsz }; { exact hd_conv }
      { exact hd_ret }; { exact std_abi_self_unit }; { exact hd_args }; { exact hd_a0 }; { exact hcompat_ptr }
      { iintro ⟨⟨Hu, Hbf, HF⟩, ⟨Hv, #Hi⟩⟩
        dsimp only [Pre_de]; iunfold rawVecDropSpec; simp only [↓reduceIte]
        isplitl [Hu Hbf Hv]
        · isplitr; · ipureintro; exact ⟨by simp, hpv_meta, hpv_al, hpv_nz, fun _ => hpure rfl⟩
          iframe Hu Hv Hi Hbf
        · iexact HF }
      inext; isplitl [Hun0]; { iexact Hun0 }; isplitl [Hp1]; { iexact Hp1 }
      isplitl [Hpts_v]; { dsimp only [D_de]; iframe Hpts_v Hinb_v }
      isplitl [Hpool_u Hbuf Hpool]; { iframe Hpool_u Hbuf Hpool }
      isplitr
      · iapply (lfn_spec_to_live_fn_spec pc TermPost deallocFn _ γt F)
        iapply HdSpec; ipureintro; trivial
      iintro %rv_de ⟨Hpost_de, Hpool⟩ _ Hp0 Hun1
      iunfold rawVecDropSpec at Hpost_de
      icases Hpost_de with ⟨%hrv_de, Hpool_u, Hun_v, _⟩
      subst hrv_de; dsimp only [StackFrame.jumpToBlock]
      iapply (vecDrop_step_opt_validate_goto hwide pc.env TermPost tid (fun _ _ => iprop(False)) (callers ++ [caller_fr]) func _
        (.BackToCaller (some nb) ub caller_ret_ptr) up w_dealloc b_ret w_dealloc_stmts (ln 0) mrUnitTy ret_ptr (.Tuple []))
      { exact hbbWDealloc }; { exact hwDealloc }; { exact hf0 }; { exact hlive.get (by live_mem) }
      { exact hwf0 }; { exact hno_u }
      inext; isplitl [Hp0]; { iexact Hp0 }; iintro Hp0
      std_sd_hb hlive Htok_n Hpt_n at t_need with hbbRet, hf_need
      have hperm_ret := hlive.perm_ret (ret := ln 0) (ptr := ret_ptr) [(ln 1, p1)] (by live_mem) (by
        rw [std_removeLocal_cons_eq, std_removeLocal_cons_ne hne01.symm, std_removeLocal_nil])
      rw [← hret] at hperm_ret
      iapply (live_wp_return_fn_live hwide pc.env TermPost tid (fun _ _ => iprop(False)) caller_fr _ callers up _
        nb ub caller_ret_ptr ret_ptr mrUnitTy (.Tuple []) id0 ⟨0⟩ ⟨0⟩
        [(ln 1, p1)] (rawVecDropSpec pc elemSz elemAl callerPtrTy rawTy bufTy rawSize p_v mv_raw true aid ptr allocSz |>.Post γt))
      { exact hbbRet }; { rfl }; { rfl }; { rfl }; { rw [hret]; exact hf0 }; { rw [hret]; exact hlive.get (by live_mem) }
      { exact hperm_ret }; { exact hprov0 }; { rfl }; { exact hwf0 }; { exact hno_u }
      isplitl [Htok0]; { iexact Htok0 }; isplitl [Hp0]; { iexact Hp0 }
      isplitl [Hdst]; { iexact Hdst }
      isplitl [Hcont Hpool]
      · iintro %rv %cth %hjmp Hpost Hpts_c; iunfold rawVecDropSpec at Hpost
        iapply Hcont $$ %rv %cth [] Hpost Hpool Hpts_c
        ipureintro; exact hjmp
      isplitr [Hpool_u Hun_v]
      · dsimp only [listSep]
        isplitl [Htok1 Hun1]
        · iapply (live_local_slot_res_of_uninit pc.env func (ln 1) p1 id1 (Target.ptrSize T) (Target.ptrAlign T)
            (.Ptr callerPtrTy) hf1 hlay_p1 hprov1)
          iframe Htok1 Hun1
        · iempintro
      · iunfold rawVecDropSpec; isplitr; · { ipureintro; rfl }; iframe Hpool_u Hun_v Hinb_v
  · imodintro; dsimp only [P_ctx]; isplitr; · iexact HndSpec
    iexact HdSpec

/-- `NaPool γt (↑unsyncN)`-absorbing `LFnSpec` for `core::ptr::drop_in_place::<Vec<T, Global>>`
    (explicitly parameterized by receiver place `p_v : MrPlace`), consuming `ownHiPlace`
    and `wpWith (MSpecs γt) ⊤ TermPost (vecDropItree H_T xs) Ψ` and producing
    `(vecHiTyRelWithSem H_T elemSz elemAl vecSem br hZst).deinitPlace p_v ∗ live_place_inbounds ∗ Ψ ()`. -/
noncomputable def vecDropGlueSpec
    (H_T : HiTyRel T GF Eff pc) (elemSz : Size) (elemAl : Align)
    (vecSem : SemTyInterp T GF pc) (br : VecSemBridge pc vecSem)
    (hZst : elemSz.bytesNat = 0 → VecZstShareSpec H_T)
    (callerPtrTy : PtrType) (vecSize : Size)
    (MSpecs : LLBCThreadId → MagicSpecs GF Eff) (TermPost : TerminationInfo → IProp GF)
    (p_v : MrPlace) (xs : List H_T.HiTy) (v_vec : LLBCVal)
    (Ψ : Unit → IProp GF) : LFnSpec GF where
  Pre γt args := iprop(
    ⌜args = [(.Ptr p_v.ptr, .Ptr callerPtrTy)] ∧
      p_v.ptr.metadata = none ∧ p_v.aligned = true ∧ p_v.ptr.thin_pointer.addr ≠ 0⌝ ∗
    NaPool γt (↑unsyncN) ∗
    (vecHiTyRelWithSem H_T elemSz elemAl vecSem br hZst).ownHiPlace γt p_v xs v_vec ∗
    live_place_inbounds T p_v vecSize ∗
    wpWith (MSpecs γt) ⊤ TermPost (vecDropItree H_T xs) Ψ)
  Post γt rv := iprop(
    ⌜rv = .Tuple []⌝ ∗
    NaPool γt (↑unsyncN) ∗
    (vecHiTyRelWithSem H_T elemSz elemAl vecSem br hZst).deinitPlace p_v ∗
    live_place_inbounds T p_v vecSize ∗
    Ψ ())

theorem vecDropGlueSpec_mono
    (H_T : HiTyRel T GF Eff pc) (elemSz : Size) (elemAl : Align)
    (vecSem : SemTyInterp T GF pc) (br : VecSemBridge pc vecSem)
    (hZst : elemSz.bytesNat = 0 → VecZstShareSpec H_T)
    (callerPtrTy : PtrType) (vecSize : Size)
    (MSpecs : LLBCThreadId → MagicSpecs GF Eff) (TermPost : TerminationInfo → IProp GF)
    (func : Function) (p_v : MrPlace) (xs : List H_T.HiTy) (v_vec : LLBCVal)
    (Ψ₁ Ψ₂ : Unit → IProp GF)
    (hback : Ψ₂ () ⊢@{IProp GF} Ψ₁ ()) (hfwd : Ψ₁ () ⊢@{IProp GF} Ψ₂ ()) :
    lfn_spec pc TermPost func (vecDropGlueSpec H_T elemSz elemAl vecSem br hZst callerPtrTy vecSize MSpecs TermPost p_v xs v_vec Ψ₁)
      ⊢@{IProp GF}
    lfn_spec pc TermPost func (vecDropGlueSpec H_T elemSz elemAl vecSem br hZst callerPtrTy vecSize MSpecs TermPost p_v xs v_vec Ψ₂) := by
  refine lfn_spec_mono pc TermPost func _ _ ?_ ?_
  · intro γt args; iunfold vecDropGlueSpec
    iintro ⟨%ha, Hpool, Hhi, #Hinb, Hwp⟩
    isplitr; · ipureintro; exact ha
    iframe Hpool Hhi Hinb
    iapply (wpWith_wand (MSpecs := MSpecs γt)) $$ [] Hwp
    iintro %u Hu; cases u; iapply hback; iexact Hu
  · intro γt rv; iunfold vecDropGlueSpec
    iintro ⟨%hrv, Hpool, Hde, #Hinb, Hψ⟩
    isplitr; · ipureintro; exact hrv
    iframe Hpool Hde Hinb
    iapply hfwd; iexact Hψ

/-- **MiniRust CFG `[HiPureDrop H_T]` `Vec::drop_glue` Proof (`vecDropGlue_pureDrop_lfn_spec`)**:
    uses `vecDrop_pureDrop_step` (0-step element drop) and delegates buffer cleanup to
    `rawVecDropFn` (`rawVecDropSpec`), handling both ZST/`cap = 0` (`needsDealloc = false`)
    and non-ZST `0 < cap` (`needsDealloc = true`). -/
theorem vecDropGlue_pureDrop_lfn_spec
    (hwide : Target.WidePtrWf T)
    (H_T : HiTyRel T GF Eff pc) [hd : HiPureDrop H_T]
    (hsized : H_T.semInterp.resolvedTy.pointee.layout.isSized = true)
    (elemSz : Size) (elemAl : Align)
    (hlay : H_T.semInterp.resolvedTy.ty.layout? T = some (.Sized elemSz elemAl))
    (vecSem : SemTyInterp T GF pc) (br : VecSemBridge pc vecSem)
    (hsized_vec : vecSem.resolvedTy.pointee.layout.isSized = true)
    (hZst : elemSz.bytesNat = 0 → VecZstShareSpec H_T)
    (callerPtrTy : PtrType) (vecSize : Size) (bufTyOf : Nat → Ty)
    (hbufLay : ∀ c : Nat, 0 < c → (bufTyOf c).layout? T = some (.Sized ⟨c * elemSz.bytesNat⟩ elemAl))
    (MSpecs : LLBCThreadId → MagicSpecs GF Eff) (TermPost : TerminationInfo → IProp GF)
    (p_v : MrPlace) (xs : List H_T.HiTy) (v_vec : LLBCVal) (Ψ : Unit → IProp GF)
    (func rawVecDropFn : Function) (rawVecDropName : FnName)
    (rawVecDropPtr : ThinPointer (BasicProvenance Unit))
    (c_raw : LocalName) (b0 w_drop b_ret : BbName)
    (w_drop_stmts : List MiniRust.Statement) (uw_drop : Option BbName)
    (hcaller_mk : callerPtrTy.metaKind = .None)
    (hwf : func.Wf T pc.env.prog) (hargs : func.args = [ln 1]) (hret : func.ret = ln 0) (hstart : func.start = b0)
    (hf0 : func.locals.get (ln 0) = some mrUnitTy)
    (hf1 : func.locals.get (ln 1) = some (.Ptr callerPtrTy))
    (hbb0 : func.blocks.get b0 = some ⟨[],
      .Call (.Constant (.FnPointer rawVecDropName) (.Ptr .FnPtr)) func.calling_convention
        [.InPlace (.Local (ln 1))] (.Local (ln 0)) (some w_drop) uw_drop, .Regular⟩)
    (hbbWDrop : func.blocks.get w_drop = some ⟨w_drop_stmts, .Goto b_ret, .Regular⟩)
    (hwDrop : w_drop_stmts = [] ∨ w_drop_stmts = [.Validate (.Local (ln 0)) false])
    (hbbRet : func.blocks.get b_ret = some ⟨[], .Return, .Regular⟩)
    (hr_ptr : pc.env.fn_ptrs.get rawVecDropName = some rawVecDropPtr)
    (hr_from : (pc.env.fnFromPtr (.Ptr (rawVecDropPtr.widen none))).run = .ret (.ok rawVecDropFn))
    (hr_wf : Function.Wf T rawVecDropFn pc.env.prog) (hr_vsz : rawVecDropFn.localsValidSize T = true)
    (hr_conv : func.calling_convention = rawVecDropFn.calling_convention)
    (hr_ret : rawVecDropFn.locals.get rawVecDropFn.ret = some mrUnitTy)
    (hr_args : rawVecDropFn.args = [c_raw]) (hr_a0 : rawVecDropFn.locals.get c_raw = some (.Ptr callerPtrTy))
    (hderef_mv : ∀ tid mv_v,
      live_place_pts T pc.env p_v (.own 1) mv_v vecSem.resolvedTy.ty ∗ live_place_inbounds T p_v vecSize ⊢@{IProp GF}
        WPi (embedLangStep tid (pc.env.checkValueDerefLang (.Ptr p_v.ptr) (.Ptr callerPtrTy)).run) @>
          langH T (threadWP pc.env TermPost) NoErrPost; ⊤ {{ fun () =>
            iprop(live_place_pts T pc.env p_v (.own 1) mv_v vecSem.resolvedTy.ty ∗ live_place_inbounds T p_v vecSize) }}) :
    (∀ (mv_v : MrValue) (needsDealloc : Bool) (aid : AllocId) (ptr : MrPtr) (allocSz : Size) (bufTy : Ty),
      lfn_spec pc TermPost rawVecDropFn
        (rawVecDropSpec pc elemSz elemAl callerPtrTy vecSem.resolvedTy.ty bufTy vecSize
          p_v mv_v needsDealloc aid ptr allocSz)) ⊢@{IProp GF}
      lfn_spec pc TermPost func
        (vecDropGlueSpec H_T elemSz elemAl vecSem br hZst callerPtrTy vecSize MSpecs TermPost p_v xs v_vec Ψ) := by
  have hcompat_ptr : checkAbiCompatibility (.Ptr callerPtrTy) (.Ptr callerPtrTy) = .ret true :=
    checkAbiCompatibility_thin_ptr_refl callerPtrTy hcaller_mk
  have hlay_p1 : (Ty.Ptr callerPtrTy).layout? T = some (.Sized (Target.ptrSize T) (Target.ptrAlign T)) := by
    unfold Ty.layout?; rw [ite_eq_left (by simp [hcaller_mk])]
  have hwf0 : mrUnitTy.Wf T pc.env.prog := (Function.wf_locals_get hwf hf0).1
  have hwf1 : (Ty.Ptr callerPtrTy).Wf T pc.env.prog := (Function.wf_locals_get hwf hf1).1
  have hno_u : mrUnitTy.hasNoSafePtrs = true := ty_hasNoSafePtrs_unit
  have hne01 : ln 0 ≠ ln 1 := by decide
  let P_ctx : IProp GF := iprop(
    ∀ (mv_v : MrValue) (needsDealloc : Bool) (aid : AllocId) (ptr : MrPtr) (allocSz : Size) (bufTy : Ty),
      lfn_spec pc TermPost rawVecDropFn
        (rawVecDropSpec pc elemSz elemAl callerPtrTy vecSem.resolvedTy.ty bufTy vecSize
          p_v mv_v needsDealloc aid ptr allocSz))
  iintro #HrawSpec
  iapply (vecDrop_enter_lfn_1 pc TermPost func _ P_ctx b0 mrUnitTy (.Ptr callerPtrTy) ⟨0⟩ (Target.ptrSize T) ⟨0⟩ (Target.ptrAlign T)
    hargs hret hstart hf0 hf1 rfl hlay_p1)
  · intro γt F tid callers caller_fr nb ub caller_ret_ptr up fr_locals ret_ptr p1 id0 id1 v1 ty1
      hlive hprov0 hprov1
    iunfold vecDropGlueSpec
    iintro ⟨#HrawSpec, ⟨%⟨harg, hpv_meta, hpv_al, hpv_nz⟩, Hpool_u, Hhi_v, #Hinb_v, Hwp⟩,
      Hpool, Htok0, Hun0, Htok1, Hp1, Hdst, Hcont⟩
    injection harg with hv1 _; injection hv1 with hv1_eq hty1_eq; subst hv1_eq; subst hty1_eq
    iapply (cfg_region_wp_fupd pc.env TermPost tid (fun _ _ => iprop(False)))
    imod (vecDrop_pureDrop_step H_T hsized elemSz elemAl hlay vecSem br hsized_vec hZst
        MSpecs TermPost γt p_v xs v_vec Ψ bufTyOf hbufLay) $$ [Hhi_v Hwp] with
      ⟨%mv_v, Hpts_v, _, Hψ, Hbranch⟩
    · iframe Hhi_v Hwp
    imodintro
    ihave ⟨%needsDealloc, %aid, %ptr, %allocSz, %bufTy, %hpure, Hbuf⟩ :
        iprop(∃ (needsDealloc : Bool) (aid : AllocId) (ptr : MrPtr) (allocSz : Size) (bufTy : Ty),
          ⌜needsDealloc = true → elemSz.bytesNat ≠ 0 ∧ 0 < allocSz.bytesNat ∧
              ptr.thin_pointer.provenance = some (aid, ()) ∧
              elemAl.isAligned ptr.thin_pointer.addr = true⌝ ∗
            (if needsDealloc then
              stackSlotTok T aid .Heap ptr.thin_pointer.addr allocSz elemAl ∗
              live_place_pts_uninit T pc.env { ptr := ptr.thin_pointer.widen none, aligned := true } (.own 1) bufTy
            else emp)) $$ [Hbranch]
    · icases Hbranch with (⟨%hz, _⟩ | ⟨%v', %ptr, %cap, %len, %⟨_, _, hnz, hcap0⟩⟩ |
          ⟨%v', %ptr, %cap, %len, %aid, %allocSz, %⟨_, hhdr, halloc, hnz, _, hasz_pos⟩, Htok_h, Hun_h⟩)
      · iexists false, ⟨0⟩, p_v.ptr, Size.ZERO, mrUnitTy
        isplitr; · { ipureintro; intro h; cases h }; simp only [Bool.false_eq_true, ↓reduceIte]; itrivial
      · iexists false, ⟨0⟩, p_v.ptr, Size.ZERO, mrUnitTy
        isplitr; · { ipureintro; intro h; cases h }; simp only [Bool.false_eq_true, ↓reduceIte]; itrivial
      · iexists true, aid, ptr, allocSz, (bufTyOf cap.toNat)
        isplitr; · { ipureintro; intro _; exact ⟨hnz, hasz_pos, halloc.1, hhdr.2.2.2.2.2.2.2⟩ }
        simp only [↓reduceIte]; iframe Htok_h Hun_h
    ihave #HrawSpec_i := HrawSpec $$ %mv_v %needsDealloc %aid %ptr %allocSz %bufTy
    ihave #HrawLive := lfn_spec_to_live_fn_spec pc TermPost rawVecDropFn _ γt F $$ HrawSpec_i
    let D_r : IProp GF := iprop(live_place_pts T pc.env p_v (.own 1) mv_v vecSem.resolvedTy.ty ∗ live_place_inbounds T p_v vecSize)
    let Pre_r : SpecList (MrValue × Ty) → IProp GF := fun args => iprop(
      (rawVecDropSpec pc elemSz elemAl callerPtrTy vecSem.resolvedTy.ty bufTy vecSize
        p_v mv_v needsDealloc aid ptr allocSz).Pre γt args ∗ NaPool γt F)
    let Post_r : MrValue → IProp GF := fun rv => iprop(
      (rawVecDropSpec pc elemSz elemAl callerPtrTy vecSem.resolvedTy.ty bufTy vecSize
        p_v mv_v needsDealloc aid ptr allocSz).Post γt rv ∗ NaPool γt F)
    iapply (vecDrop_call_1_ptr hwide pc.env TermPost tid (fun _ _ => iprop(False)) (callers ++ [caller_fr])
      _ up _ rawVecDropName (.Ptr .FnPtr) func.calling_convention (ln 1) (ln 0) w_drop uw_drop rawVecDropFn rawVecDropPtr
      p1 ret_ptr (.Ptr callerPtrTy) (.Ptr callerPtrTy) mrUnitTy c_raw (.Ptr p_v.ptr)
      D_r
      iprop(NaPool γt (↑unsyncN) ∗
        (if needsDealloc then
          stackSlotTok T aid .Heap ptr.thin_pointer.addr allocSz elemAl ∗
          live_place_pts_uninit T pc.env { ptr := ptr.thin_pointer.widen none, aligned := true } (.own 1) bufTy
        else emp) ∗
        NaPool γt F)
      Pre_r Post_r)
    { exact hbb0 }; { rfl }; { rfl }; { exact hf1 }; { exact hlive.get (by live_mem) }; { exact hwf1 }
    { exact hderef_mv tid mv_v }
    { exact hf0 }; { exact hlive.get (by live_mem) }
    { exact hr_ptr }; { exact hr_from }; { exact hr_wf }; { exact hr_vsz }; { exact hr_conv }
    { exact hr_ret }; { exact std_abi_self_unit }; { exact hr_args }; { exact hr_a0 }; { exact hcompat_ptr }
    { iintro ⟨⟨Hu, Hbf, HF⟩, ⟨Hv, #Hi⟩⟩
      dsimp only [Pre_r]; iunfold rawVecDropSpec
      isplitl [Hu Hbf Hv]
      · isplitr; · ipureintro; exact ⟨rfl, hpv_meta, hpv_al, hpv_nz, hpure⟩
        iframe Hu Hv Hi Hbf
      · iexact HF }
    inext; isplitl [Hun0]; { iexact Hun0 }; isplitl [Hp1]; { iexact Hp1 }
    isplitl [Hpts_v]; { dsimp only [D_r]; iframe Hpts_v Hinb_v }
    isplitl [Hpool_u Hbuf Hpool]; { iframe Hpool_u Hbuf Hpool }
    isplitr; · iexact HrawLive
    iintro %rv_r ⟨Hpost_r, Hpool⟩ _ Hp0 Hun1
    iunfold rawVecDropSpec at Hpost_r
    icases Hpost_r with ⟨%hrv_r, Hpool_u, Hun_v, _⟩
    subst hrv_r; dsimp only [StackFrame.jumpToBlock]
    iapply (vecDrop_step_opt_validate_goto hwide pc.env TermPost tid (fun _ _ => iprop(False)) (callers ++ [caller_fr]) func _
      (.BackToCaller (some nb) ub caller_ret_ptr) up w_drop b_ret w_drop_stmts (ln 0) mrUnitTy ret_ptr (.Tuple []))
    { exact hbbWDrop }; { exact hwDrop }; { exact hf0 }; { exact hlive.get (by live_mem) }
    { exact hwf0 }; { exact hno_u }
    inext; isplitl [Hp0]; { iexact Hp0 }; iintro Hp0
    have hperm_ret := hlive.perm_ret (ret := ln 0) (ptr := ret_ptr) [(ln 1, p1)] (by live_mem) (by
      rw [std_removeLocal_cons_eq, std_removeLocal_cons_ne hne01.symm, std_removeLocal_nil])
    rw [← hret] at hperm_ret
    iapply (live_wp_return_fn_live hwide pc.env TermPost tid (fun _ _ => iprop(False)) caller_fr _ callers up _
      nb ub caller_ret_ptr ret_ptr mrUnitTy (.Tuple []) id0 ⟨0⟩ ⟨0⟩
      [(ln 1, p1)] (vecDropGlueSpec H_T elemSz elemAl vecSem br hZst callerPtrTy vecSize MSpecs TermPost p_v xs v_vec Ψ |>.Post γt))
    { exact hbbRet }; { rfl }; { rfl }; { rfl }; { rw [hret]; exact hf0 }; { rw [hret]; exact hlive.get (by live_mem) }
    { exact hperm_ret }; { exact hprov0 }; { rfl }; { exact hwf0 }; { exact hno_u }
    isplitl [Htok0]; { iexact Htok0 }; isplitl [Hp0]; { iexact Hp0 }
    isplitl [Hdst]; { iexact Hdst }
    isplitl [Hcont Hpool]
    · iintro %rv %cth %hjmp Hpost Hpts_c; iunfold vecDropGlueSpec at Hpost
      iapply Hcont $$ %rv %cth [] Hpost Hpool Hpts_c
      ipureintro; exact hjmp
    isplitr [Hpool_u Hun_v Hψ]
    · dsimp only [listSep]
      isplitl [Htok1 Hun1]
      · iapply (live_local_slot_res_of_uninit pc.env func (ln 1) p1 id1 (Target.ptrSize T) (Target.ptrAlign T)
          (.Ptr callerPtrTy) hf1 hlay_p1 hprov1)
        iframe Htok1 Hun1
      · iempintro
    · iunfold vecDropGlueSpec
      have hde_eq : (vecHiTyRelWithSem H_T elemSz elemAl vecSem br hZst).deinitPlace p_v =
          live_place_pts_uninit T pc.env p_v (.own 1) vecSem.resolvedTy.ty := rfl
      rw [hde_eq]; isplitr; · { ipureintro; rfl }; iframe Hpool_u Hun_v Hinb_v Hψ
  · imodintro; iexact HrawSpec

omit [InvGS_gen hlc GF] [BasicMemGS T GF] [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF] [LLBCBaseGS GF] in
private theorem vecDrop_usize_canRep_mono {T : Type} [Target T] {m n : Nat}
    (hle : m ≤ n) (hn : (IntType.usizeTy T).canRepresent (Int.ofNat n) = true) :
    (IntType.usizeTy T).canRepresent (Int.ofNat m) = true :=
  specInt_inBounds_unsigned_le (Int.natCast_nonneg m) (Int.ofNat_le.mpr hle) hn

/-- **MiniRust CFG Element-Destructor `while (i < len)` Loop Proof (`vecDrop_elemLoop_helper_of_elemDrop`)**:
    verifies a compiled slice-drop loop CFG iterating `i = 0 .. xs.length - 1` calling `elemDropFn`
    on each element `elemPlace ptr elemSz i` via `cfg_region_wp_loop`, threading
    `wpWith (MSpecs γt) ⊤ TermPost (vecDropItree H_T (xs.drop i)) Ψ` and accumulating
    `[∗list] j ∈ List.range i, H_T.deinitPlace (elemPlace ptr elemSz j)`. -/
theorem vecDrop_elemLoop_helper_of_elemDrop
    (hwide : Target.WidePtrWf T)
    (H_T : HiTyRel T GF Eff pc) (elemSz : Size) (_elemAl : Align)
    (elemPtrTy callerPtrTy : PtrType)
    (MSpecs : LLBCThreadId → MagicSpecs GF Eff) (TermPost : TerminationInfo → IProp GF)
    (γt : LLBCThreadId) (p_v : MrPlace) (xs : List H_T.HiTy) (ptr : MrPtr)
    (hxs_pos : ∀ i < xs.length, 0 < (elemPlace ptr elemSz i).ptr.thin_pointer.addr ∧
      SpecInt.inBounds (elemPlace ptr elemSz i).ptr.thin_pointer.addr .Unsigned (Target.ptrSize T) = true)
    (hrep_len : (IntType.usizeTy T).canRepresent (Int.ofNat xs.length) = true)
    (Ψ : Unit → IProp GF)
    (func elemPtrFn elemDropFn : Function) (elemPtrName elemDropName : FnName)
    (elemPtrFnPtr elemDropFnPtr : ThinPointer (BasicProvenance Unit))
    (t_ptr t_len t_idx t_cond t_el t_u c_p0 c_p1 c_ed : LocalName)
    (b_loop b_body w_el b_drop w_drop b_inc b_exit : BbName)
    (w_el_stmts w_drop_stmts : List MiniRust.Statement)
    (uw_el uw_drop : Option BbName)
    (loopCases : SpecMap Int BbName) (loopFallback : BbName)
    (helem_mk : elemPtrTy.metaKind = .None) (helem_safe : elemPtrTy.safePointee = none)
    (hwf : func.Wf T pc.env.prog) (hret : func.ret = ln 0)
    (ht_nodup : [ln 0, ln 1, t_ptr, t_len, t_idx, t_cond, t_el, t_u].Nodup)
    (ht_ge : ∀ t ∈ [t_ptr, t_len, t_idx, t_cond, t_el, t_u], compare (ln 2) t ≠ .gt)
    (hf0 : func.locals.get (ln 0) = some mrUnitTy)
    (hf1 : func.locals.get (ln 1) = some (.Ptr callerPtrTy))
    (hf_ptr : func.locals.get t_ptr = some (.Ptr (.Raw .None)))
    (hf_len : func.locals.get t_len = some (.Int (IntType.usizeTy T)))
    (hf_idx : func.locals.get t_idx = some (.Int (IntType.usizeTy T)))
    (hf_cond : func.locals.get t_cond = some .Bool)
    (hf_el : func.locals.get t_el = some (.Ptr elemPtrTy))
    (hf_u : func.locals.get t_u = some mrUnitTy)
    (hbbLoop : func.blocks.get b_loop = some ⟨
      [.Assign (.Local t_cond) (.BinOp (.Rel .Lt) (.Load (.Local t_idx)) (.Load (.Local t_len)))],
      .Switch (.UnOp (.Cast (.Transmute stdU8Ty)) (.Load (.Local t_cond))) loopCases loopFallback, .Regular⟩)
    (hloop_tgt : ∀ b : Bool, (loopCases.get (if b then 1 else 0)).getD loopFallback =
      if b then b_body else b_exit)
    (hbbBody : func.blocks.get b_body = some ⟨[],
      .Call (.Constant (.FnPointer elemPtrName) (.Ptr .FnPtr)) func.calling_convention
        [.ByValue (.Load (.Local t_ptr)), .ByValue (.Load (.Local t_idx))] (.Local t_el) (some w_el) uw_el, .Regular⟩)
    (hbbWEl : func.blocks.get w_el = some ⟨w_el_stmts, .Goto b_drop, .Regular⟩)
    (hwEl : w_el_stmts = [] ∨ w_el_stmts = [.Validate (.Local t_el) false])
    (hbbDrop : func.blocks.get b_drop = some ⟨[],
      .Call (.Constant (.FnPointer elemDropName) (.Ptr .FnPtr)) func.calling_convention
        [.InPlace (.Local t_el)] (.Local t_u) (some w_drop) uw_drop, .Regular⟩)
    (hbbWDrop : func.blocks.get w_drop = some ⟨w_drop_stmts, .Goto b_inc, .Regular⟩)
    (hwDrop : w_drop_stmts = [] ∨ w_drop_stmts = [.Validate (.Local t_u) false])
    (hbbInc : func.blocks.get b_inc = some ⟨
      [.Assign (.Local t_idx) (.BinOp (.Int .Add) (.Load (.Local t_idx)) (.Constant (.Int 1) (.Int (IntType.usizeTy T))))],
      .Goto b_loop, .Regular⟩)
    (hbbExit : func.blocks.get b_exit = some ⟨
      [.Assign (.Local (ln 0)) (.Tuple [] mrUnitTy),
       .StorageDead t_u, .StorageDead t_el, .StorageDead t_cond,
       .StorageDead t_idx, .StorageDead t_len, .StorageDead t_ptr], .Return, .Regular⟩)
    (hep_ptr : pc.env.fn_ptrs.get elemPtrName = some elemPtrFnPtr)
    (hep_from : (pc.env.fnFromPtr (.Ptr (elemPtrFnPtr.widen none))).run = .ret (.ok elemPtrFn))
    (hep_wf : Function.Wf T elemPtrFn pc.env.prog) (hep_vsz : elemPtrFn.localsValidSize T = true)
    (hep_conv : func.calling_convention = elemPtrFn.calling_convention)
    (hep_ret : elemPtrFn.locals.get elemPtrFn.ret = some (.Ptr elemPtrTy))
    (hep_args : elemPtrFn.args = [c_p0, c_p1])
    (hep_a0 : elemPtrFn.locals.get c_p0 = some (.Ptr (.Raw .None)))
    (hep_a1 : elemPtrFn.locals.get c_p1 = some (.Int (IntType.usizeTy T)))
    (hed_ptr : pc.env.fn_ptrs.get elemDropName = some elemDropFnPtr)
    (hed_from : (pc.env.fnFromPtr (.Ptr (elemDropFnPtr.widen none))).run = .ret (.ok elemDropFn))
    (hed_wf : Function.Wf T elemDropFn pc.env.prog) (hed_vsz : elemDropFn.localsValidSize T = true)
    (hed_conv : func.calling_convention = elemDropFn.calling_convention)
    (hed_ret : elemDropFn.locals.get elemDropFn.ret = some mrUnitTy)
    (hed_args : elemDropFn.args = [c_ed]) (hed_a0 : elemDropFn.locals.get c_ed = some (.Ptr elemPtrTy))
    (hderef_el : ∀ tid (p_el : MrPlace) (x_el : H_T.HiTy) (v_el : LLBCVal),
      p_el.ptr.metadata = none → p_el.aligned = true → p_el.ptr.thin_pointer.addr ≠ 0 →
      H_T.ownHiPlace γt p_el x_el v_el ∗ live_place_inbounds T p_el elemSz ⊢@{IProp GF}
        WPi (embedLangStep tid (pc.env.checkValueDerefLang (.Ptr p_el.ptr) (.Ptr elemPtrTy)).run) @>
          langH T (threadWP pc.env TermPost) NoErrPost; ⊤ {{ fun () =>
            iprop(H_T.ownHiPlace γt p_el x_el v_el ∗ live_place_inbounds T p_el elemSz) }})
    (hnz_elem : ∀ i < xs.length, ⊢@{IProp GF} live_place_inbounds T (elemPlace ptr elemSz i) elemSz)
    (F : CoPset) (tid : ThreadId) (callers : SpecList (StackFrame (BasicMem T))) (caller_fr : StackFrame (BasicMem T))
    (nb : BbName) (ub : Option BbName) (caller_ret_ptr : ThinPointer (BasicProvenance Unit))
    (up : SpecList (ThinPointer (BasicProvenance Unit)))
    (fr_locals : SpecMap LocalName (ThinPointer (BasicProvenance Unit)))
    (ret_ptr p1 pt_ptr pt_len pt_idx pt_cond pt_el pt_u : ThinPointer (BasicProvenance Unit))
    (id0 id1 id_ptr id_len id_idx id_cond id_el id_u : AllocId)
    (hlive : LiveLocals (ln 2) fr_locals
      [(t_u, pt_u), (t_el, pt_el), (t_cond, pt_cond), (t_idx, pt_idx), (t_len, pt_len), (t_ptr, pt_ptr),
       (ln 0, ret_ptr), (ln 1, p1)])
    (hprov0 : ret_ptr.provenance = some (id0, ()))
    (hprov1 : p1.provenance = some (id1, ()))
    (hprov_ptr : pt_ptr.provenance = some (id_ptr, ())) (hprov_len : pt_len.provenance = some (id_len, ()))
    (hprov_idx : pt_idx.provenance = some (id_idx, ())) (hprov_cond : pt_cond.provenance = some (id_cond, ()))
    (hprov_el : pt_el.provenance = some (id_el, ())) (hprov_u : pt_u.provenance = some (id_u, ()))
    (al_us : Align) (hlay_us : (Ty.Int (IntType.usizeTy T)).layout? T = some (.Sized (Target.ptrSize T) al_us))
    (hlay_p1 : (Ty.Ptr callerPtrTy).layout? T = some (.Sized (Target.ptrSize T) (Target.ptrAlign T)))
    (Post : MrValue → IProp GF) :
    (∀ i : Nat, lfn_spec pc TermPost elemPtrFn
      { Pre := fun _ args => iprop(⌜args = [(.Ptr ptr, .Ptr (.Raw .None)), (.Int (Int.ofNat i), .Int (IntType.usizeTy T))]⌝)
        Post := fun _ rv => iprop(⌜rv = .Ptr (elemPlace ptr elemSz i).ptr⌝) }) ∗
    (∀ (p_el : MrPlace) (x_el : H_T.HiTy) (v_el : LLBCVal) (Φ : Unit → IProp GF),
      lfn_spec pc TermPost elemDropFn
        { Pre := fun γt' args => iprop(⌜γt' = γt ∧ args = [(.Ptr p_el.ptr, .Ptr elemPtrTy)] ∧
            p_el.ptr.metadata = none ∧ p_el.aligned = true ∧ p_el.ptr.thin_pointer.addr ≠ 0⌝ ∗
            NaPool γt (↑unsyncN) ∗ H_T.ownHiPlace γt p_el x_el v_el ∗
            live_place_inbounds T p_el elemSz ∗ wpWith (MSpecs γt) ⊤ TermPost (H_T.dropItree x_el) Φ)
          Post := fun _ rv => iprop(⌜rv = .Tuple []⌝ ∗
            NaPool γt (↑unsyncN) ∗ H_T.deinitPlace p_el ∗ Φ ()) }) ∗
    NaPool γt (↑unsyncN) ∗ NaPool γt F ∗
    ([∗list] i ↦ x_i ∈ xs, iprop(∃ v_i : LLBCVal, H_T.ownHiPlace γt (elemPlace ptr elemSz i) x_i v_i)) ∗
    wpWith (MSpecs γt) ⊤ TermPost (vecDropItree H_T xs) Ψ ∗
    stackSlotTok T id0 .Stack ret_ptr.addr ⟨0⟩ ⟨0⟩ ∗
    live_place_pts_uninit T pc.env { ptr := ret_ptr.widen none, aligned := true } (.own 1) mrUnitTy ∗
    stackSlotTok T id1 .Stack p1.addr (Target.ptrSize T) (Target.ptrAlign T) ∗
    live_place_pts T pc.env { ptr := p1.widen none, aligned := true } (.own 1) (.Ptr p_v.ptr) (.Ptr callerPtrTy) ∗
    stackSlotTok T id_ptr .Stack pt_ptr.addr (Target.ptrSize T) (Target.ptrAlign T) ∗
    live_place_pts T pc.env { ptr := pt_ptr.widen none, aligned := true } (.own 1) (.Ptr ptr) (.Ptr (.Raw .None)) ∗
    stackSlotTok T id_len .Stack pt_len.addr (Target.ptrSize T) al_us ∗
    live_place_pts T pc.env { ptr := pt_len.widen none, aligned := true } (.own 1) (.Int (Int.ofNat xs.length)) (.Int (IntType.usizeTy T)) ∗
    stackSlotTok T id_idx .Stack pt_idx.addr (Target.ptrSize T) al_us ∗
    live_place_pts T pc.env { ptr := pt_idx.widen none, aligned := true } (.own 1) (.Int 0) (.Int (IntType.usizeTy T)) ∗
    stackSlotTok T id_cond .Stack pt_cond.addr ⟨1⟩ ⟨0⟩ ∗
    live_place_pts_uninit T pc.env { ptr := pt_cond.widen none, aligned := true } (.own 1) .Bool ∗
    stackSlotTok T id_el .Stack pt_el.addr (Target.ptrSize T) (Target.ptrAlign T) ∗
    live_place_pts_uninit T pc.env { ptr := pt_el.widen none, aligned := true } (.own 1) (.Ptr elemPtrTy) ∗
    stackSlotTok T id_u .Stack pt_u.addr ⟨0⟩ ⟨0⟩ ∗
    live_place_pts_uninit T pc.env { ptr := pt_u.widen none, aligned := true } (.own 1) mrUnitTy ∗
    live_place_pts_uninit T pc.env { ptr := caller_ret_ptr.widen none, aligned := true } (.own 1) mrUnitTy ∗
    (∀ ret_val caller_th',
      ⌜({ stack := callers ++ [caller_fr], state := .Enabled, unwind_payloads := up } :
        Thread (BasicMem T)).jumpToBlock nb = .ret caller_th'⌝ -∗
      Post ret_val -∗ NaPool γt F -∗
      live_place_pts T pc.env { ptr := caller_ret_ptr.widen none, aligned := true } (.own 1) ret_val mrUnitTy -∗
      threadWP pc.env TermPost tid caller_th') ∗
    (NaPool γt (↑unsyncN) ∗
      ([∗list] j ∈ List.range xs.length, H_T.deinitPlace (elemPlace ptr elemSz j)) ∗
      Ψ () -∗ Post (.Tuple [])) ⊢@{IProp GF}
      cfg_region_wp pc.env TermPost tid (fun _ _ => iprop(False))
        { stack := (callers ++ [caller_fr]) ++
            [{ func := func, locals := fr_locals,
               stack_pop_action := .BackToCaller (some nb) ub caller_ret_ptr,
               next_block := b_loop, next_stmt := 0, extra := () }],
          state := .Enabled, unwind_payloads := up } := by
  have hwf0 : mrUnitTy.Wf T pc.env.prog := (Function.wf_locals_get hwf hf0).1
  have hwf_ptr : (Ty.Ptr (.Raw .None)).Wf T pc.env.prog := (Function.wf_locals_get hwf hf_ptr).1
  have hwf_us : (Ty.Int (IntType.usizeTy T)).Wf T pc.env.prog := (Function.wf_locals_get hwf hf_len).1
  have hwf_b : Ty.Bool.Wf T pc.env.prog := (Function.wf_locals_get hwf hf_cond).1
  have hwf_el : (Ty.Ptr elemPtrTy).Wf T pc.env.prog := (Function.wf_locals_get hwf hf_el).1
  have hno_u : mrUnitTy.hasNoSafePtrs = true := ty_hasNoSafePtrs_unit
  have hno_raw : (Ty.Ptr (.Raw .None)).hasNoSafePtrs = true := by simp [Ty.hasNoSafePtrs, PtrType.safePointee]
  have hno_us : (Ty.Int (IntType.usizeTy T)).hasNoSafePtrs = true := by simp [Ty.hasNoSafePtrs]
  have hno_b : Ty.Bool.hasNoSafePtrs = true := by simp [Ty.hasNoSafePtrs]
  have hno_el : (Ty.Ptr elemPtrTy).hasNoSafePtrs = true := by simp [Ty.hasNoSafePtrs, helem_safe]
  have hcompat_u : checkAbiCompatibility mrUnitTy mrUnitTy = .ret true := std_abi_self_unit
  have hcompat_raw : checkAbiCompatibility (.Ptr (.Raw .None)) (.Ptr (.Raw .None)) = .ret true :=
    checkAbiCompatibility_thin_ptr_refl (.Raw .None) rfl
  have hcompat_us : checkAbiCompatibility (Ty.Int (IntType.usizeTy T)) (Ty.Int (IntType.usizeTy T)) = .ret true := by
    simp [checkAbiCompatibility]; rfl
  have hcompat_el : checkAbiCompatibility (.Ptr elemPtrTy) (.Ptr elemPtrTy) = .ret true :=
    checkAbiCompatibility_thin_ptr_refl elemPtrTy helem_mk
  have hlay_raw : (Ty.Ptr (.Raw .None)).layout? T = some (.Sized (Target.ptrSize T) (Target.ptrAlign T)) := rfl
  have hlay_el : (Ty.Ptr elemPtrTy).layout? T = some (.Sized (Target.ptrSize T) (Target.ptrAlign T)) := by
    unfold Ty.layout?; rw [ite_eq_left (by simp [helem_mk])]
  have hne01 := vecDrop_nodup_get_ne ht_nodup 0 1 (by simp) (by simp) (by decide)
  let ht_u := ht_ge t_u (by simp); let ht_e := ht_ge t_el (by simp)
  let ht_c := ht_ge t_cond (by simp); let ht_i := ht_ge t_idx (by simp)
  let ht_l := ht_ge t_len (by simp); let ht_p := ht_ge t_ptr (by simp)
  let frLoop : StackFrame (BasicMem T) :=
    { func := func, locals := fr_locals,
      stack_pop_action := .BackToCaller (some nb) ub caller_ret_ptr,
      next_block := b_loop, next_stmt := 0, extra := () }
  let thLoop : Thread (BasicMem T) :=
    { stack := (callers ++ [caller_fr]) ++ [frLoop], state := .Enabled, unwind_payloads := up }
  let LoopInv : Thread (BasicMem T) → IProp GF := fun th => iprop(
    ⌜th = thLoop⌝ ∗
    (∀ i : Nat, lfn_spec pc TermPost elemPtrFn
      { Pre := fun _ args => iprop(⌜args = [(.Ptr ptr, .Ptr (.Raw .None)), (.Int (Int.ofNat i), .Int (IntType.usizeTy T))]⌝)
        Post := fun _ rv => iprop(⌜rv = .Ptr (elemPlace ptr elemSz i).ptr⌝) }) ∗
    (∀ (p_el : MrPlace) (x_el : H_T.HiTy) (v_el : LLBCVal) (Φ : Unit → IProp GF),
      lfn_spec pc TermPost elemDropFn
        { Pre := fun γt' args => iprop(⌜γt' = γt ∧ args = [(.Ptr p_el.ptr, .Ptr elemPtrTy)] ∧
            p_el.ptr.metadata = none ∧ p_el.aligned = true ∧ p_el.ptr.thin_pointer.addr ≠ 0⌝ ∗
            NaPool γt (↑unsyncN) ∗ H_T.ownHiPlace γt p_el x_el v_el ∗
            live_place_inbounds T p_el elemSz ∗ wpWith (MSpecs γt) ⊤ TermPost (H_T.dropItree x_el) Φ)
          Post := fun _ rv => iprop(⌜rv = .Tuple []⌝ ∗
            NaPool γt (↑unsyncN) ∗ H_T.deinitPlace p_el ∗ Φ ()) }) ∗
    (∃ i : Nat, ⌜i ≤ xs.length⌝ ∗
      NaPool γt (↑unsyncN) ∗ NaPool γt F ∗
      ([∗list] j ∈ List.range i, H_T.deinitPlace (elemPlace ptr elemSz j)) ∗
      ([∗list] j ↦ x_j ∈ xs.drop i, iprop(∃ v_j : LLBCVal, H_T.ownHiPlace γt (elemPlace ptr elemSz (i + j)) x_j v_j)) ∗
      wpWith (MSpecs γt) ⊤ TermPost (vecDropItree H_T (xs.drop i)) Ψ ∗
      live_place_pts T pc.env { ptr := pt_idx.widen none, aligned := true } (.own 1) (.Int (Int.ofNat i)) (.Int (IntType.usizeTy T))) ∗
    stackSlotTok T id0 .Stack ret_ptr.addr ⟨0⟩ ⟨0⟩ ∗
    live_place_pts_uninit T pc.env { ptr := ret_ptr.widen none, aligned := true } (.own 1) mrUnitTy ∗
    stackSlotTok T id1 .Stack p1.addr (Target.ptrSize T) (Target.ptrAlign T) ∗
    live_place_pts T pc.env { ptr := p1.widen none, aligned := true } (.own 1) (.Ptr p_v.ptr) (.Ptr callerPtrTy) ∗
    stackSlotTok T id_ptr .Stack pt_ptr.addr (Target.ptrSize T) (Target.ptrAlign T) ∗
    live_place_pts T pc.env { ptr := pt_ptr.widen none, aligned := true } (.own 1) (.Ptr ptr) (.Ptr (.Raw .None)) ∗
    stackSlotTok T id_len .Stack pt_len.addr (Target.ptrSize T) al_us ∗
    live_place_pts T pc.env { ptr := pt_len.widen none, aligned := true } (.own 1) (.Int (Int.ofNat xs.length)) (.Int (IntType.usizeTy T)) ∗
    stackSlotTok T id_idx .Stack pt_idx.addr (Target.ptrSize T) al_us ∗
    stackSlotTok T id_cond .Stack pt_cond.addr ⟨1⟩ ⟨0⟩ ∗
    live_place_pts_uninit T pc.env { ptr := pt_cond.widen none, aligned := true } (.own 1) .Bool ∗
    stackSlotTok T id_el .Stack pt_el.addr (Target.ptrSize T) (Target.ptrAlign T) ∗
    live_place_pts_uninit T pc.env { ptr := pt_el.widen none, aligned := true } (.own 1) (.Ptr elemPtrTy) ∗
    stackSlotTok T id_u .Stack pt_u.addr ⟨0⟩ ⟨0⟩ ∗
    live_place_pts_uninit T pc.env { ptr := pt_u.widen none, aligned := true } (.own 1) mrUnitTy ∗
    live_place_pts_uninit T pc.env { ptr := caller_ret_ptr.widen none, aligned := true } (.own 1) mrUnitTy ∗
    (∀ ret_val caller_th',
      ⌜({ stack := callers ++ [caller_fr], state := .Enabled, unwind_payloads := up } :
        Thread (BasicMem T)).jumpToBlock nb = .ret caller_th'⌝ -∗
      Post ret_val -∗ NaPool γt F -∗
      live_place_pts T pc.env { ptr := caller_ret_ptr.widen none, aligned := true } (.own 1) ret_val mrUnitTy -∗
      threadWP pc.env TermPost tid caller_th') ∗
    (NaPool γt (↑unsyncN) ∗
      ([∗list] j ∈ List.range xs.length, H_T.deinitPlace (elemPlace ptr elemSz j)) ∗
      Ψ () -∗ Post (.Tuple [])))
  iintro ⟨#HepSpec, #HedSpec, Hpool_u, Hpool, Helems, Hwp,
    Htok0, Hun0, Htok1, Hp1, Htok_p, Hpt_p, Htok_l, Hpt_l, Htok_i, Hpt_i,
    Htok_c, Hun_c, Htok_e, Hun_e, Htok_u, Hun_u, Hdst, Hcont, Hpost_fn⟩
  iapply (cfg_region_wp_loop pc.env TermPost tid b_loop LoopInv (fun _ _ => iprop(False)))
  · imodintro
    iintro %th %hcur Hinv Hih
    iunfold LoopInv at Hinv
    icases Hinv with ⟨%hth_eq, #HepSpec', #HedSpec',
      ⟨%i, %hi_le, Hpool_u, Hpool, Hde_acc, Hrem, Hwp, Hpt_i⟩,
      Htok0, Hun0, Htok1, Hp1, Htok_p, Hpt_p, Htok_l, Hpt_l, Htok_i,
      Htok_c, Hun_c, Htok_e, Hun_e, Htok_u, Hun_u, Hdst, Hcont, Hpost_fn⟩
    subst th
    let bLt : Bool := decide (i < xs.length)
    have hlt_eq : evalIntRelBool .Lt (Int.ofNat i) (Int.ofNat xs.length) = bLt := by
      simp [bLt, evalIntRelBool]
    iapply (live_wp_assign_binop_rel_ll_uninit hwide)
    { exact hbbLoop }; { rfl }; { rfl }
    { exact hf_cond }; { exact hf_idx }; { exact hf_len }
    { exact hlive.get (by live_mem) }; { exact hlive.get (by live_mem) }; { exact hlive.get (by live_mem) }
    { exact hwf_b }; { exact hwf_us }; { decide }
    inext; isplitl [Hun_c]; { iexact Hun_c }; isplitl [Hpt_i]; { iexact Hpt_i }; isplitl [Hpt_l]; { iexact Hpt_l }
    iintro Hpt_c Hpt_i Hpt_l
    rw [hlt_eq]
    iapply (std_live_wp_switch_bool_transmute (R := iprop(emp)))
    { exact hbbLoop }; { rfl }; { rfl }; { exact hf_cond }; { exact hlive.get (by live_mem) }; { exact hwf_b }
    inext; isplitl [Hpt_c]; { iexact Hpt_c }; isplitr; { iempintro }; iintro Hpt_c _
    dsimp only [StackFrame.jumpToBlock]; rw [hloop_tgt bLt]
    by_cases hlt : i < xs.length
    · have hb_t : bLt = true := decide_eq_true hlt
      rw [hb_t]; simp only [↓reduceIte]
      have hdrop_cons : xs.drop i = (xs[i]'hlt) :: xs.drop (i + 1) := List.drop_eq_getElem_cons hlt
      have hshift_rem : ([∗list] j ↦ x_j ∈ xs.drop i, iprop(∃ v_j : LLBCVal,
            H_T.ownHiPlace γt (elemPlace ptr elemSz (i + j)) x_j v_j) : IProp GF) =
          iprop((∃ v_i : LLBCVal, H_T.ownHiPlace γt (elemPlace ptr elemSz i) (xs[i]'hlt) v_i) ∗
            ([∗list] j ↦ x_j ∈ xs.drop (i + 1), iprop(∃ v_j : LLBCVal,
              H_T.ownHiPlace γt (elemPlace ptr elemSz ((i + 1) + j)) x_j v_j))) := by
        rw [hdrop_cons, BigSepL.bigSepL_cons.to_eq]
        have h0 : elemPlace ptr elemSz (i + 0) = elemPlace ptr elemSz i := by simp
        rw [h0]
        congr 1
        apply BigSepL.bigSepL_eq
        intro j x _; rw [show i + (j + 1) = (i + 1) + j by omega]
      rw [hshift_rem]
      icases Hrem with ⟨⟨%v_i, Hi_el⟩, Hrem_tl⟩
      have hwp_bind : wpWith (MSpecs γt) ⊤ TermPost (vecDropItree (Eff := Eff) H_T (xs.drop i)) Ψ =
          wpWith (MSpecs γt) ⊤ TermPost (H_T.dropItree (xs[i]'hlt))
            (fun () => wpWith (MSpecs γt) ⊤ TermPost (vecDropItree H_T (xs.drop (i + 1))) Ψ) := by
        rw [hdrop_cons, vecDropItree_cons, wpWith_bind_eq]
      rw [hwp_bind]
      ihave #HepLive := lfn_spec_to_live_fn_spec pc TermPost elemPtrFn _ γt F $$ (HepSpec' $$ %i)
      let Pre_ep : SpecList (MrValue × Ty) → IProp GF := fun args => iprop(
        ⌜args = [(.Ptr ptr, .Ptr (.Raw .None)), (.Int (Int.ofNat i), .Int (IntType.usizeTy T))]⌝ ∗ NaPool γt F)
      let Post_ep : MrValue → IProp GF := fun rv => iprop(
        ⌜rv = .Ptr (elemPlace ptr elemSz i).ptr⌝ ∗ NaPool γt F)
      iapply (vecDrop_call_2_byVal_noSafe_locals hwide pc.env TermPost tid (fun _ _ => iprop(False)) (callers ++ [caller_fr])
        _ up _ elemPtrName (.Ptr .FnPtr) func.calling_convention t_ptr t_idx t_el w_el uw_el elemPtrFn elemPtrFnPtr
        pt_ptr pt_idx pt_el (.Ptr (.Raw .None)) (.Int (IntType.usizeTy T)) (.Ptr (.Raw .None)) (.Int (IntType.usizeTy T))
        (.Ptr elemPtrTy) c_p0 c_p1 (.Ptr ptr) (.Int (Int.ofNat i)) (NaPool γt F) Pre_ep Post_ep)
      { exact hbbBody }; { rfl }; { rfl }
      { exact hf_ptr }; { exact hlive.get (by live_mem) }; { exact hwf_ptr }; { exact hno_raw }
      { exact hf_idx }; { exact hlive.get (by live_mem) }; { exact hwf_us }; { exact hno_us }
      { exact hf_el }; { exact hlive.get (by live_mem) }
      { exact hep_ptr }; { exact hep_from }; { exact hep_wf }; { exact hep_vsz }; { exact hep_conv }
      { exact hep_ret }; { exact hcompat_el }; { exact hep_args }; { exact hep_a0 }; { exact hcompat_raw }
      { exact hep_a1 }; { exact hcompat_us }
      { iintro HF; dsimp only [Pre_ep]; isplitr; · { ipureintro; rfl }; iexact HF }
      inext; isplitl [Hun_e]; { iexact Hun_e }; isplitl [Hpt_p]; { iexact Hpt_p }
      isplitl [Hpt_i]; { iexact Hpt_i }; isplitl [Hpool]; { iexact Hpool }
      isplitr; · iexact HepLive
      iintro %rv_ep ⟨%hrv_ep, Hpool⟩ _ Hpt_e Hpt_p Hpt_i
      subst hrv_ep; dsimp only [StackFrame.jumpToBlock]
      iapply (vecDrop_step_opt_validate_goto hwide pc.env TermPost tid (fun _ _ => iprop(False)) (callers ++ [caller_fr]) func _
        (.BackToCaller (some nb) ub caller_ret_ptr) up w_el b_drop w_el_stmts t_el (.Ptr elemPtrTy) pt_el
        (.Ptr (elemPlace ptr elemSz i).ptr))
      { exact hbbWEl }; { exact hwEl }; { exact hf_el }; { exact hlive.get (by live_mem) }
      { exact hwf_el }; { exact hno_el }
      inext; isplitl [Hpt_e]; { iexact Hpt_e }; iintro Hpt_e
      let p_el : MrPlace := elemPlace ptr elemSz i
      let x_el : H_T.HiTy := xs[i]'hlt
      let Ψ_rest : Unit → IProp GF := fun () => wpWith (MSpecs γt) ⊤ TermPost (vecDropItree H_T (xs.drop (i + 1))) Ψ
      ihave #Hinb_el := hnz_elem i hlt
      ihave #HedLive := lfn_spec_to_live_fn_spec pc TermPost elemDropFn _ γt F $$
        (HedSpec' $$ %p_el %x_el %v_i %Ψ_rest)
      let D_ed : IProp GF := iprop(H_T.ownHiPlace γt p_el x_el v_i ∗ live_place_inbounds T p_el elemSz)
      let Pre_ed : SpecList (MrValue × Ty) → IProp GF := fun args => iprop(
        (⌜γt = γt ∧ args = [(.Ptr p_el.ptr, .Ptr elemPtrTy)] ∧
            p_el.ptr.metadata = none ∧ p_el.aligned = true ∧ p_el.ptr.thin_pointer.addr ≠ 0⌝ ∗
          NaPool γt (↑unsyncN) ∗ H_T.ownHiPlace γt p_el x_el v_i ∗
          live_place_inbounds T p_el elemSz ∗ wpWith (MSpecs γt) ⊤ TermPost (H_T.dropItree x_el) Ψ_rest) ∗ NaPool γt F)
      let Post_ed : MrValue → IProp GF := fun rv => iprop(
        (⌜rv = .Tuple []⌝ ∗ NaPool γt (↑unsyncN) ∗ H_T.deinitPlace p_el ∗ Ψ_rest ()) ∗ NaPool γt F)
      iapply (vecDrop_call_1_ptr hwide pc.env TermPost tid (fun _ _ => iprop(False)) (callers ++ [caller_fr])
        _ up _ elemDropName (.Ptr .FnPtr) func.calling_convention t_el t_u w_drop uw_drop elemDropFn elemDropFnPtr
        pt_el pt_u (.Ptr elemPtrTy) (.Ptr elemPtrTy) mrUnitTy c_ed (.Ptr p_el.ptr)
        D_ed iprop(NaPool γt (↑unsyncN) ∗ wpWith (MSpecs γt) ⊤ TermPost (H_T.dropItree x_el) Ψ_rest ∗ NaPool γt F)
        Pre_ed Post_ed)
      { exact hbbDrop }; { rfl }; { rfl }; { exact hf_el }; { exact hlive.get (by live_mem) }; { exact hwf_el }
      { exact hderef_el tid p_el x_el v_i rfl rfl (Int.ne_of_gt (hxs_pos i hlt).1) }
      { exact hf_u }; { exact hlive.get (by live_mem) }
      { exact hed_ptr }; { exact hed_from }; { exact hed_wf }; { exact hed_vsz }; { exact hed_conv }
      { exact hed_ret }; { exact hcompat_u }; { exact hed_args }; { exact hed_a0 }; { exact hcompat_el }
      { iintro ⟨⟨Hu, Hwp', HF⟩, ⟨Hhi, #Hinb⟩⟩
        dsimp only [Pre_ed]
        isplitl [Hu Hwp' Hhi]
        · isplitr; · ipureintro; exact ⟨rfl, rfl, rfl, rfl, Int.ne_of_gt (hxs_pos i hlt).1⟩
          iframe Hu Hhi Hinb Hwp'
        · iexact HF }
      inext; isplitl [Hun_u]; { iexact Hun_u }; isplitl [Hpt_e]; { iexact Hpt_e }
      isplitl [Hi_el]; { dsimp only [D_ed]; iframe Hi_el Hinb_el }
      isplitl [Hpool_u Hwp Hpool]; { iframe Hpool_u Hwp Hpool }
      isplitr; · iexact HedLive
      iintro %rv_ed ⟨⟨%hrv_ed, Hpool_u, Hde_i, Hwp_rest⟩, Hpool⟩ _ Hpt_u Hun_e
      subst hrv_ed; dsimp only [StackFrame.jumpToBlock]
      iapply (vecDrop_step_opt_validate_goto hwide pc.env TermPost tid (fun _ _ => iprop(False)) (callers ++ [caller_fr]) func _
        (.BackToCaller (some nb) ub caller_ret_ptr) up w_drop b_inc w_drop_stmts t_u mrUnitTy pt_u (.Tuple []))
      { exact hbbWDrop }; { exact hwDrop }; { exact hf_u }; { exact hlive.get (by live_mem) }
      { exact hwf0 }; { exact hno_u }
      inext; isplitl [Hpt_u]; { iexact Hpt_u }; iintro Hpt_u
      have hev_add : GlobalEnv.evalIntBinOp .Add (Int.ofNat i) 1 (IntType.usizeTy T) = .ret (.ok (Int.ofNat i + 1)) :=
        evalIntBinOp_add (Int.ofNat i) 1 (IntType.usizeTy T)
      iapply (vecDrop_assign_binop_int_self hwide)
      { exact hbbInc }; { rfl }; { rfl }; { exact hf_idx }; { exact hlive.get (by live_mem) }
      { exact hwf_us }; { exact hev_add }
      inext; isplitl [Hpt_i]; { iexact Hpt_i }; iintro Hpt_i
      have hrep_succ : (IntType.usizeTy T).canRepresent (Int.ofNat (i + 1)) = true :=
        vecDrop_usize_canRep_mono (by omega : i + 1 ≤ xs.length) hrep_len
      have hbib : (IntType.usizeTy T).bringInBounds (Int.ofNat i + 1) = Int.ofNat (i + 1) := by
        rw [show Int.ofNat i + 1 = Int.ofNat (i + 1) by simp [Int.ofNat_eq_natCast]]
        exact bringInBounds_eq_of_canRepresent (IntType.usizeTy T) (Int.ofNat (i + 1)) hrep_succ
      rw [hbib]
      iapply live_wp_goto; { exact hbbInc }; { rfl }; { rfl }; inext
      dsimp only [StackFrame.jumpToBlock]
      ihave Hun_c' := live_place_pts_to_uninit pc.env { ptr := pt_cond.widen none, aligned := true } (.own 1)
        (.Bool true) .Bool $$ Hpt_c
      ihave Hun_u' := live_place_pts_to_uninit pc.env { ptr := pt_u.widen none, aligned := true } (.own 1)
        (.Tuple []) mrUnitTy $$ Hpt_u
      iapply Hih $$ []
      · ipureintro; exact Thread.curBlock?_append_singleton (callers ++ [caller_fr]) _ .Enabled up
      · iunfold LoopInv
        isplitr; · ipureintro; rfl
        isplitr; · iexact HepSpec'
        isplitr; · iexact HedSpec'
        isplitl [Hpool_u Hpool Hde_acc Hde_i Hrem_tl Hwp_rest Hpt_i]
        · iexists (i + 1)
          isplitr; · ipureintro; omega
          isplitl [Hpool_u]; · iexact Hpool_u
          isplitl [Hpool]; · iexact Hpool
          isplitl [Hde_acc Hde_i]
          · rw [List.range_succ, BigSepL.bigSepL_append.to_eq, BigSepL.bigSepL_singleton.to_eq]
            iframe Hde_acc Hde_i
          · iframe Hrem_tl Hwp_rest Hpt_i
        · iframe Htok0 Hun0 Htok1 Hp1 Htok_p Hpt_p Htok_l Hpt_l Htok_i
            Htok_c Hun_c' Htok_e Hun_e Htok_u Hun_u' Hdst Hcont Hpost_fn
    · have hb_f : bLt = false := decide_eq_false hlt
      rw [hb_f]; simp only [Bool.false_eq_true, ↓reduceIte]
      have hi_eq : i = xs.length := Nat.le_antisymm hi_le (Nat.not_lt.mp hlt)
      subst hi_eq
      rw [List.drop_length]
      iapply (cfg_region_wp_fupd pc.env TermPost tid (fun _ _ => iprop(False)))
      imod (show wpWith (MSpecs γt) ⊤ TermPost (vecDropItree (Eff := Eff) H_T []) Ψ ⊢@{IProp GF}
          |={⊤}=> Ψ () by rw [vecDropItree_nil, wpWith_pure]) $$ Hwp with Hψ
      imodintro
      iapply (live_wp_assign_unit_tuple_uninit hwide)
      { exact hbbExit }; { rfl }; { rfl }; { exact hf0 }; { exact hlive.get (by live_mem) }; { exact hwf0 }
      inext; isplitl [Hun0]; { iexact Hun0 }; iintro Hp0
      have hlay_u : mrUnitTy.layout? T = some (.Sized ⟨0⟩ ⟨0⟩) := by
        unfold mrUnitTy _root_.MiniRust.unitTy Ty.layout?; rfl
      have hlay_b : Ty.Bool.layout? T = some (.Sized ⟨1⟩ ⟨0⟩) := rfl
      obtain ⟨l1, hrem_u, hlive1⟩ := vecDrop_LiveLocals_remove_head hlive ht_u
      iapply (live_wp_storageDead_uninit (loc := t_u) (locals' := l1))
      { exact hbbExit }; { rfl }; { rfl }; { exact hf_u }; { exact hlay_u }; { exact hrem_u }; { exact hprov_u }
      inext; isplitl [Htok_u]; { iexact Htok_u }; isplitl [Hun_u]; { iexact Hun_u }
      obtain ⟨l2, hrem_e, hlive2⟩ := vecDrop_LiveLocals_remove_head hlive1 ht_e
      iapply (live_wp_storageDead_uninit (loc := t_el) (locals' := l2))
      { exact hbbExit }; { rfl }; { rfl }; { exact hf_el }; { exact hlay_el }; { exact hrem_e }; { exact hprov_el }
      inext; isplitl [Htok_e]; { iexact Htok_e }; isplitl [Hun_e]; { iexact Hun_e }
      obtain ⟨l3, hrem_c, hlive3⟩ := vecDrop_LiveLocals_remove_head hlive2 ht_c
      iapply (live_wp_storageDead (loc := t_cond) (locals' := l3))
      { exact hbbExit }; { rfl }; { rfl }; { exact hf_cond }; { exact hlay_b }; { exact hrem_c }; { exact hprov_cond }
      inext; isplitl [Htok_c]; { iexact Htok_c }; isplitl [Hpt_c]; { iexact Hpt_c }
      obtain ⟨l4, hrem_i, hlive4⟩ := vecDrop_LiveLocals_remove_head hlive3 ht_i
      iapply (live_wp_storageDead (loc := t_idx) (locals' := l4))
      { exact hbbExit }; { rfl }; { rfl }; { exact hf_idx }; { exact hlay_us }; { exact hrem_i }; { exact hprov_idx }
      inext; isplitl [Htok_i]; { iexact Htok_i }; isplitl [Hpt_i]; { iexact Hpt_i }
      obtain ⟨l5, hrem_l, hlive5⟩ := vecDrop_LiveLocals_remove_head hlive4 ht_l
      iapply (live_wp_storageDead (loc := t_len) (locals' := l5))
      { exact hbbExit }; { rfl }; { rfl }; { exact hf_len }; { exact hlay_us }; { exact hrem_l }; { exact hprov_len }
      inext; isplitl [Htok_l]; { iexact Htok_l }; isplitl [Hpt_l]; { iexact Hpt_l }
      obtain ⟨l6, hrem_p, hlive6⟩ := vecDrop_LiveLocals_remove_head hlive5 ht_p
      iapply (live_wp_storageDead (loc := t_ptr) (locals' := l6))
      { exact hbbExit }; { rfl }; { rfl }; { exact hf_ptr }; { exact hlay_raw }; { exact hrem_p }; { exact hprov_ptr }
      inext; isplitl [Htok_p]; { iexact Htok_p }; isplitl [Hpt_p]; { iexact Hpt_p }
      have hperm_ret := hlive6.perm
      rw [← hret] at hperm_ret
      iapply (live_wp_return_fn_live hwide pc.env TermPost tid (fun _ _ => iprop(False)) caller_fr _ callers up _
        nb ub caller_ret_ptr ret_ptr mrUnitTy unitValue id0 ⟨0⟩ ⟨0⟩ [(ln 1, p1)] Post)
      { exact hbbExit }; { rfl }; { rfl }; { rfl }; { rw [hret]; exact hf0 }; { rw [hret]; exact hlive6.get (by live_mem) }
      { exact hperm_ret }; { exact hprov0 }; { exact hlay_u }; { exact hwf0 }; { exact hno_u }
      isplitl [Htok0]; { iexact Htok0 }; isplitl [Hp0]; { iexact Hp0 }
      isplitl [Hdst]; { iexact Hdst }
      isplitl [Hcont Hpool]
      · iintro %rv %cth %hjmp Hpost Hpts_c; iapply Hcont $$ %rv %cth [] Hpost Hpool Hpts_c
        ipureintro; exact hjmp
      isplitr [Hpost_fn Hpool_u Hde_acc Hψ]
      · dsimp only [listSep]
        isplitl [Htok1 Hp1]
        · iapply (live_local_slot_res_of_pts pc.env func (ln 1) p1 id1 (Target.ptrSize T) (Target.ptrAlign T)
            (.Ptr p_v.ptr) (.Ptr callerPtrTy) hf1 hlay_p1 hprov1)
          iframe Htok1 Hp1
        · iempintro
      · dsimp only [unitValue]; iapply Hpost_fn; iframe Hpool_u Hde_acc Hψ
  · ipureintro; exact Thread.curBlock?_append_singleton (callers ++ [caller_fr]) _ .Enabled up
  · iunfold LoopInv
    isplitr; · ipureintro; rfl
    isplitr; · iexact HepSpec
    isplitr; · iexact HedSpec
    isplitl [Hpool_u Hpool Helems Hwp Hpt_i]
    · iexists 0
      isplitr; · ipureintro; exact Nat.zero_le _
      rw [List.range_zero, BigSepL.bigSepL_nil.to_eq, List.drop_zero]
      have h0shift : ([∗list] j ↦ x_j ∈ xs, iprop(∃ v_j : LLBCVal,
            H_T.ownHiPlace γt (elemPlace ptr elemSz (0 + j)) x_j v_j) : IProp GF) =
          ([∗list] j ↦ x_j ∈ xs, iprop(∃ v_j : LLBCVal,
            H_T.ownHiPlace γt (elemPlace ptr elemSz j) x_j v_j)) := by
        apply BigSepL.bigSepL_eq; intro j x _; simp
      isplitl [Hpool_u]; · iexact Hpool_u
      isplitl [Hpool]; · iexact Hpool
      isplitr; · itrivial
      isplitl [Helems]; · rw [h0shift]; iexact Helems
      iframe Hwp Hpt_i
    iframe Htok0 Hun0 Htok1 Hp1 Htok_p Hpt_p Htok_l Hpt_l Htok_i
      Htok_c Hun_c Htok_e Hun_e Htok_u Hun_u Hdst Hcont Hpost_fn

/-- **MiniRust CFG General Impure-Destructor `Vec::drop_glue` Proof (`vecDropGlue_elemLoop_lfn_spec`)**:
    handles arbitrary non-`HiPureDrop` element destructors (`elemDropFn` / `dropElemsFn`, e.g., `Vec<Node>`
    or `Vec<Box<U>>`), first running `dropElemsFn` to drop all elements and recombine their uninit
    slots into `stackSlotTok ∗ live_place_pts_uninit ... (bufTyOf cap.toNat)` (when `elemSz ≠ 0 ∧ 0 < cap`),
    then delegating heap buffer deallocation to `rawVecDropFn` (`rawVecDropSpec`). -/
theorem vecDropGlue_elemLoop_lfn_spec
    (hwide : Target.WidePtrWf T)
    (H_T : HiTyRel T GF Eff pc) (elemSz : Size) (elemAl : Align)
    (hlay : H_T.semInterp.resolvedTy.ty.layout? T = some (.Sized elemSz elemAl))
    (hdeinit : ∀ p', H_T.deinitPlace p' ⊢@{IProp GF}
      live_place_pts_uninit T pc.env p' (.own 1) H_T.semInterp.resolvedTy.ty)
    (vecSem : SemTyInterp T GF pc) (br : VecSemBridge pc vecSem)
    (hsized_vec : vecSem.resolvedTy.pointee.layout.isSized = true)
    (hZst : elemSz.bytesNat = 0 → VecZstShareSpec H_T)
    (callerPtrTy : PtrType) (vecSize : Size) (bufTyOf : Nat → Ty)
    (hbufLay : ∀ c : Nat, 0 < c → (bufTyOf c).layout? T = some (.Sized ⟨c * elemSz.bytesNat⟩ elemAl))
    (MSpecs : LLBCThreadId → MagicSpecs GF Eff) (TermPost : TerminationInfo → IProp GF)
    (p_v : MrPlace) (xs : List H_T.HiTy) (v_vec : LLBCVal) (Ψ : Unit → IProp GF)
    (func dropElemsFn rawVecDropFn : Function) (dropElemsName rawVecDropName : FnName)
    (dropElemsPtr rawVecDropPtr : ThinPointer (BasicProvenance Unit))
    (c_el c_raw t_u : LocalName) (b0 w_el b1 w_raw b_ret : BbName)
    (w_el_stmts w_raw_stmts : List MiniRust.Statement) (uw_el uw_raw : Option BbName)
    (hcaller_mk : callerPtrTy.metaKind = .None)
    (hwf : func.Wf T pc.env.prog) (hargs : func.args = [ln 1]) (hret : func.ret = ln 0) (hstart : func.start = b0)
    (ht_ge : compare (ln 2) t_u ≠ .gt)
    (ht_nodup : [ln 0, ln 1, t_u].Nodup)
    (hf0 : func.locals.get (ln 0) = some mrUnitTy)
    (hf1 : func.locals.get (ln 1) = some (.Ptr callerPtrTy))
    (hf_u : func.locals.get t_u = some mrUnitTy)
    (hbb0 : func.blocks.get b0 = some ⟨[.StorageLive t_u],
      .Call (.Constant (.FnPointer dropElemsName) (.Ptr .FnPtr)) func.calling_convention
        [.ByValue (.Load (.Local (ln 1)))] (.Local t_u) (some w_el) uw_el, .Regular⟩)
    (hbbWEl : func.blocks.get w_el = some ⟨w_el_stmts, .Goto b1, .Regular⟩)
    (hwEl : w_el_stmts = [] ∨ w_el_stmts = [.Validate (.Local t_u) false])
    (hbb1 : func.blocks.get b1 = some ⟨[],
      .Call (.Constant (.FnPointer rawVecDropName) (.Ptr .FnPtr)) func.calling_convention
        [.InPlace (.Local (ln 1))] (.Local (ln 0)) (some w_raw) uw_raw, .Regular⟩)
    (hbbWRaw : func.blocks.get w_raw = some ⟨w_raw_stmts, .Goto b_ret, .Regular⟩)
    (hwRaw : w_raw_stmts = [] ∨ w_raw_stmts = [.Validate (.Local (ln 0)) false])
    (hbbRet : func.blocks.get b_ret = some ⟨[.StorageDead t_u], .Return, .Regular⟩)
    (hel_ptr : pc.env.fn_ptrs.get dropElemsName = some dropElemsPtr)
    (hel_from : (pc.env.fnFromPtr (.Ptr (dropElemsPtr.widen none))).run = .ret (.ok dropElemsFn))
    (hel_wf : Function.Wf T dropElemsFn pc.env.prog) (hel_vsz : dropElemsFn.localsValidSize T = true)
    (hel_conv : func.calling_convention = dropElemsFn.calling_convention)
    (hel_ret : dropElemsFn.locals.get dropElemsFn.ret = some mrUnitTy)
    (hel_args : dropElemsFn.args = [c_el]) (hel_a0 : dropElemsFn.locals.get c_el = some (.Ptr callerPtrTy))
    (hr_ptr : pc.env.fn_ptrs.get rawVecDropName = some rawVecDropPtr)
    (hr_from : (pc.env.fnFromPtr (.Ptr (rawVecDropPtr.widen none))).run = .ret (.ok rawVecDropFn))
    (hr_wf : Function.Wf T rawVecDropFn pc.env.prog) (hr_vsz : rawVecDropFn.localsValidSize T = true)
    (hr_conv : func.calling_convention = rawVecDropFn.calling_convention)
    (hr_ret : rawVecDropFn.locals.get rawVecDropFn.ret = some mrUnitTy)
    (hr_args : rawVecDropFn.args = [c_raw]) (hr_a0 : rawVecDropFn.locals.get c_raw = some (.Ptr callerPtrTy))
    (hderef_mv : ∀ tid mv_v,
      live_place_pts T pc.env p_v (.own 1) mv_v vecSem.resolvedTy.ty ∗ live_place_inbounds T p_v vecSize ⊢@{IProp GF}
        WPi (embedLangStep tid (pc.env.checkValueDerefLang (.Ptr p_v.ptr) (.Ptr callerPtrTy)).run) @>
          langH T (threadWP pc.env TermPost) NoErrPost; ⊤ {{ fun () =>
            iprop(live_place_pts T pc.env p_v (.own 1) mv_v vecSem.resolvedTy.ty ∗ live_place_inbounds T p_v vecSize) }}) :
    (∀ (mv_v : MrValue) (ptr : MrPtr) (cap len : Int) (aid : AllocId) (allocSz : Size),
      lfn_spec pc TermPost dropElemsFn
        { Pre := fun γt args => iprop(
            ⌜args = [(.Ptr p_v.ptr, .Ptr callerPtrTy)] ∧ p_v.ptr.metadata = none ∧
              (elemSz.bytesNat ≠ 0 → cap ≠ 0 →
                VecHeaderPure T elemAl ptr cap len xs.length ∧
                VecAllocPure T elemSz elemAl ptr cap aid allocSz ∧
                len ≤ cap ∧ 0 < cap ∧ 0 < allocSz.bytesNat)⌝ ∗
            NaPool γt (↑unsyncN) ∗
            live_place_pts T pc.env p_v (.own 1) mv_v vecSem.resolvedTy.ty ∗
            live_place_inbounds T p_v vecSize ∗
            (if decide (elemSz.bytesNat ≠ 0 ∧ 0 < cap) then
              alloc_info (T := T) aid .Heap ptr.thin_pointer.addr allocSz elemAl ∗
              ([∗list] i ↦ x_i ∈ xs, iprop(∃ v_i : LLBCVal, H_T.ownHiPlace γt (elemPlace ptr elemSz i) x_i v_i)) ∗
              liveSlicePtsUninit (T := T) aid ⟨xs.length * elemSz.bytesNat⟩ (.own 1)
                ((cap.toNat - xs.length) * elemSz.bytesNat) ∗
              wpWith (MSpecs γt) ⊤ TermPost (vecDropItree H_T xs) Ψ
            else wpWith (MSpecs γt) ⊤ TermPost (vecDropItree H_T xs) Ψ))
          Post := fun γt rv => iprop(
            ⌜rv = .Tuple []⌝ ∗
            NaPool γt (↑unsyncN) ∗
            live_place_pts T pc.env p_v (.own 1) mv_v vecSem.resolvedTy.ty ∗
            live_place_inbounds T p_v vecSize ∗ Ψ () ∗
            (if decide (elemSz.bytesNat ≠ 0 ∧ 0 < cap) then
              alloc_info (T := T) aid .Heap ptr.thin_pointer.addr allocSz elemAl ∗
              ([∗list] i ∈ List.range xs.length, H_T.deinitPlace (elemPlace ptr elemSz i)) ∗
              liveSlicePtsUninit (T := T) aid ⟨xs.length * elemSz.bytesNat⟩ (.own 1)
                ((cap.toNat - xs.length) * elemSz.bytesNat)
            else emp)) }) ∗
    (∀ (mv_v : MrValue) (needsDealloc : Bool) (aid : AllocId) (ptr : MrPtr) (allocSz : Size) (bufTy : Ty),
      lfn_spec pc TermPost rawVecDropFn
        (rawVecDropSpec pc elemSz elemAl callerPtrTy vecSem.resolvedTy.ty bufTy vecSize
          p_v mv_v needsDealloc aid ptr allocSz)) ⊢@{IProp GF}
      lfn_spec pc TermPost func
        (vecDropGlueSpec H_T elemSz elemAl vecSem br hZst callerPtrTy vecSize MSpecs TermPost p_v xs v_vec Ψ) := by
  have hcompat_ptr : checkAbiCompatibility (.Ptr callerPtrTy) (.Ptr callerPtrTy) = .ret true :=
    checkAbiCompatibility_thin_ptr_refl callerPtrTy hcaller_mk
  have hlay_p1 : (Ty.Ptr callerPtrTy).layout? T = some (.Sized (Target.ptrSize T) (Target.ptrAlign T)) := by
    unfold Ty.layout?; rw [ite_eq_left (by simp [hcaller_mk])]
  have hwf0 : mrUnitTy.Wf T pc.env.prog := (Function.wf_locals_get hwf hf0).1
  have hwf1 : (Ty.Ptr callerPtrTy).Wf T pc.env.prog := (Function.wf_locals_get hwf hf1).1
  have hno_u : mrUnitTy.hasNoSafePtrs = true := ty_hasNoSafePtrs_unit
  have hsz_u := ty_wf_layout_sized_validSize T pc.env.prog mrUnitTy ⟨0⟩ ⟨0⟩ hwf0 rfl
  have hne01 : ln 0 ≠ ln 1 := by decide
  have hne0u := vecDrop_nodup_get_ne ht_nodup 0 2 (by simp) (by simp) (by decide)
  have hne1u := vecDrop_nodup_get_ne ht_nodup 1 2 (by simp) (by simp) (by decide)
  let P_ctx : IProp GF := iprop(
    (∀ (mv_v : MrValue) (ptr : MrPtr) (cap len : Int) (aid : AllocId) (allocSz : Size),
      lfn_spec pc TermPost dropElemsFn
        { Pre := fun γt args => iprop(
            ⌜args = [(.Ptr p_v.ptr, .Ptr callerPtrTy)] ∧ p_v.ptr.metadata = none ∧
              (elemSz.bytesNat ≠ 0 → cap ≠ 0 →
                VecHeaderPure T elemAl ptr cap len xs.length ∧
                VecAllocPure T elemSz elemAl ptr cap aid allocSz ∧
                len ≤ cap ∧ 0 < cap ∧ 0 < allocSz.bytesNat)⌝ ∗
            NaPool γt (↑unsyncN) ∗
            live_place_pts T pc.env p_v (.own 1) mv_v vecSem.resolvedTy.ty ∗
            live_place_inbounds T p_v vecSize ∗
            (if decide (elemSz.bytesNat ≠ 0 ∧ 0 < cap) then
              alloc_info (T := T) aid .Heap ptr.thin_pointer.addr allocSz elemAl ∗
              ([∗list] i ↦ x_i ∈ xs, iprop(∃ v_i : LLBCVal, H_T.ownHiPlace γt (elemPlace ptr elemSz i) x_i v_i)) ∗
              liveSlicePtsUninit (T := T) aid ⟨xs.length * elemSz.bytesNat⟩ (.own 1)
                ((cap.toNat - xs.length) * elemSz.bytesNat) ∗
              wpWith (MSpecs γt) ⊤ TermPost (vecDropItree H_T xs) Ψ
            else wpWith (MSpecs γt) ⊤ TermPost (vecDropItree H_T xs) Ψ))
          Post := fun γt rv => iprop(
            ⌜rv = .Tuple []⌝ ∗
            NaPool γt (↑unsyncN) ∗
            live_place_pts T pc.env p_v (.own 1) mv_v vecSem.resolvedTy.ty ∗
            live_place_inbounds T p_v vecSize ∗ Ψ () ∗
            (if decide (elemSz.bytesNat ≠ 0 ∧ 0 < cap) then
              alloc_info (T := T) aid .Heap ptr.thin_pointer.addr allocSz elemAl ∗
              ([∗list] i ∈ List.range xs.length, H_T.deinitPlace (elemPlace ptr elemSz i)) ∗
              liveSlicePtsUninit (T := T) aid ⟨xs.length * elemSz.bytesNat⟩ (.own 1)
                ((cap.toNat - xs.length) * elemSz.bytesNat)
            else emp)) }) ∗
    (∀ (mv_v : MrValue) (needsDealloc : Bool) (aid : AllocId) (ptr : MrPtr) (allocSz : Size) (bufTy : Ty),
      lfn_spec pc TermPost rawVecDropFn
        (rawVecDropSpec pc elemSz elemAl callerPtrTy vecSem.resolvedTy.ty bufTy vecSize
          p_v mv_v needsDealloc aid ptr allocSz)))
  iintro ⟨#HelSpec, #HrawSpec⟩
  iapply (vecDrop_enter_lfn_1 pc TermPost func _ P_ctx b0 mrUnitTy (.Ptr callerPtrTy) ⟨0⟩ (Target.ptrSize T) ⟨0⟩ (Target.ptrAlign T)
    hargs hret hstart hf0 hf1 rfl hlay_p1)
  · intro γt F tid callers caller_fr nb ub caller_ret_ptr up fr_locals ret_ptr p1 id0 id1 v1 ty1
      hlive hprov0 hprov1
    iunfold vecDropGlueSpec
    iintro ⟨#Hboth, ⟨%⟨harg, hpv_meta, hpv_al, hpv_nz⟩, Hpool_u, Hhi_v, #Hinb_v, Hwp⟩,
      Hpool, Htok0, Hun0, Htok1, Hp1, Hdst, Hcont⟩
    icases Hboth with ⟨#HelSpec, #HrawSpec⟩
    injection harg with hv1 _; injection hv1 with hv1_eq hty1_eq; subst hv1_eq; subst hty1_eq
    std_sl_hl hlive pt_u id_u hprov_u Htok_u Hun_u at t_u with hbb0, hf_u, hsz_u
    icases (vecHiTyRelWithSem H_T elemSz elemAl vecSem br hZst).hi_load_val_hiPlace γt p_v xs v_vec
        (by simp [vecHiTyRelWithSem, mkNoSafePtrHiTyRel]; exact hsized_vec) $$ Hhi_v with
      ⟨%mv_v, Hpts_v, _, Hhi_val⟩
    have hpts_rw : live_place_pts T pc.env p_v (.own 1) mv_v
          (vecHiTyRelWithSem H_T elemSz elemAl vecSem br hZst).semInterp.resolvedTy.ty ⊢@{IProp GF}
        live_place_pts T pc.env p_v (.own 1) mv_v vecSem.resolvedTy.ty := .rfl
    ihave Hpts_v := hpts_rw $$ Hpts_v
    iunfold vecHiTyRelWithSem at Hhi_val
    iunfold mkNoSafePtrHiTyRel at Hhi_val
    icases Hhi_val with ⟨%v_vec', _, _, Hown⟩
    have run_drop : ∀ (ptr : MrPtr) (cap len : Int) (aid : AllocId) (allocSz : Size) (bufTy : Ty),
        (∀ (mv_v : MrValue) (ptr : MrPtr) (cap len : Int) (aid : AllocId) (allocSz : Size),
          lfn_spec pc TermPost dropElemsFn
            { Pre := fun γt args => iprop(
                ⌜args = [(.Ptr p_v.ptr, .Ptr callerPtrTy)] ∧ p_v.ptr.metadata = none ∧
                  (elemSz.bytesNat ≠ 0 → cap ≠ 0 →
                    VecHeaderPure T elemAl ptr cap len xs.length ∧
                    VecAllocPure T elemSz elemAl ptr cap aid allocSz ∧
                    len ≤ cap ∧ 0 < cap ∧ 0 < allocSz.bytesNat)⌝ ∗
                NaPool γt (↑unsyncN) ∗
                live_place_pts T pc.env p_v (.own 1) mv_v vecSem.resolvedTy.ty ∗
                live_place_inbounds T p_v vecSize ∗
                (if decide (elemSz.bytesNat ≠ 0 ∧ 0 < cap) then
                  alloc_info (T := T) aid .Heap ptr.thin_pointer.addr allocSz elemAl ∗
                  ([∗list] i ↦ x_i ∈ xs, iprop(∃ v_i : LLBCVal, H_T.ownHiPlace γt (elemPlace ptr elemSz i) x_i v_i)) ∗
                  liveSlicePtsUninit (T := T) aid ⟨xs.length * elemSz.bytesNat⟩ (.own 1)
                    ((cap.toNat - xs.length) * elemSz.bytesNat) ∗
                  wpWith (MSpecs γt) ⊤ TermPost (vecDropItree H_T xs) Ψ
                else wpWith (MSpecs γt) ⊤ TermPost (vecDropItree H_T xs) Ψ))
              Post := fun γt rv => iprop(
                ⌜rv = .Tuple []⌝ ∗
                NaPool γt (↑unsyncN) ∗
                live_place_pts T pc.env p_v (.own 1) mv_v vecSem.resolvedTy.ty ∗
                live_place_inbounds T p_v vecSize ∗ Ψ () ∗
                (if decide (elemSz.bytesNat ≠ 0 ∧ 0 < cap) then
                  alloc_info (T := T) aid .Heap ptr.thin_pointer.addr allocSz elemAl ∗
                  ([∗list] i ∈ List.range xs.length, H_T.deinitPlace (elemPlace ptr elemSz i)) ∗
                  liveSlicePtsUninit (T := T) aid ⟨xs.length * elemSz.bytesNat⟩ (.own 1)
                    ((cap.toNat - xs.length) * elemSz.bytesNat)
                else emp)) }) -∗
        (∀ (mv_v : MrValue) (needsDealloc : Bool) (aid : AllocId) (ptr : MrPtr) (allocSz : Size) (bufTy : Ty),
          lfn_spec pc TermPost rawVecDropFn
            (rawVecDropSpec pc elemSz elemAl callerPtrTy vecSem.resolvedTy.ty bufTy vecSize
              p_v mv_v needsDealloc aid ptr allocSz)) -∗
        ((⌜elemSz.bytesNat ≠ 0 → cap ≠ 0 →
            VecHeaderPure T elemAl ptr cap len xs.length ∧
            VecAllocPure T elemSz elemAl ptr cap aid allocSz ∧
            len ≤ cap ∧ 0 < cap ∧ 0 < allocSz.bytesNat ∧
            (bufTy.layout? T = some (.Sized allocSz elemAl))⌝ ∗
          (if decide (elemSz.bytesNat ≠ 0 ∧ 0 < cap) then
            alloc_info (T := T) aid .Heap ptr.thin_pointer.addr allocSz elemAl ∗
            ([∗list] i ↦ x_i ∈ xs, iprop(∃ v_i : LLBCVal, H_T.ownHiPlace γt (elemPlace ptr elemSz i) x_i v_i)) ∗
            liveSlicePtsUninit (T := T) aid ⟨xs.length * elemSz.bytesNat⟩ (.own 1)
              ((cap.toNat - xs.length) * elemSz.bytesNat) ∗
            wpWith (MSpecs γt) ⊤ TermPost (vecDropItree H_T xs) Ψ
          else wpWith (MSpecs γt) ⊤ TermPost (vecDropItree H_T xs) Ψ)) ∗
        (live_place_pts_uninit T pc.env { ptr := pt_u.widen none, aligned := true } (.own 1) mrUnitTy ∗
         stackSlotTok T id_u .Stack pt_u.addr (Size.ZERO.alignTo .ONE) .ONE ∗
         live_place_pts T pc.env { ptr := p1.widen none, aligned := true } (.own 1) (.Ptr p_v.ptr) (.Ptr callerPtrTy) ∗
         live_place_pts T pc.env p_v (.own 1) mv_v vecSem.resolvedTy.ty ∗
         live_place_inbounds T p_v vecSize ∗
         NaPool γt (↑unsyncN) ∗ NaPool γt F ∗
         stackSlotTok T id0 .Stack ret_ptr.addr ⟨0⟩ ⟨0⟩ ∗
         live_place_pts_uninit T pc.env { ptr := ret_ptr.widen none, aligned := true } (.own 1) mrUnitTy ∗
         stackSlotTok T id1 .Stack p1.addr (Target.ptrSize T) (Target.ptrAlign T) ∗
         live_place_pts_uninit T pc.env { ptr := caller_ret_ptr.widen none, aligned := true } (.own 1) mrUnitTy ∗
         (∀ ret_val caller_th',
           ⌜({ stack := callers ++ [caller_fr], state := .Enabled, unwind_payloads := up } :
             Thread (BasicMem T)).jumpToBlock nb = .ret caller_th'⌝ -∗
           (⌜ret_val = .Tuple []⌝ ∗ NaPool γt (↑unsyncN) ∗
             (vecHiTyRelWithSem H_T elemSz elemAl vecSem br hZst).deinitPlace p_v ∗
             live_place_inbounds T p_v vecSize ∗ Ψ ()) -∗
           NaPool γt F -∗
           live_place_pts T pc.env { ptr := caller_ret_ptr.widen none, aligned := true } (.own 1) ret_val mrUnitTy -∗
           threadWP pc.env TermPost tid caller_th'))) -∗
        cfg_region_wp pc.env TermPost tid (fun _ _ => iprop(False))
          { stack := (callers ++ [caller_fr]) ++
              [{ func := func, locals := fr_locals.insertOnly t_u pt_u,
                 stack_pop_action := .BackToCaller (some nb) ub caller_ret_ptr,
                 next_block := b0, next_stmt := 0 + 1, extra := () }],
            state := .Enabled, unwind_payloads := up } := by
      intro ptr cap len aid allocSz bufTy
      iintro #HelSpec_in #HrawSpec_in
        ⟨⟨%hpure, Hel_in⟩, ⟨Hun_u, Htok_u, Hp1, Hpts_v, #Hinb_v, Hpool_u, Hpool, Htok0, Hun0, Htok1, Hdst, Hcont⟩⟩
      ihave #HelSpec_i := HelSpec_in $$ %mv_v %ptr %cap %len %aid %allocSz
      ihave #HelLive := lfn_spec_to_live_fn_spec pc TermPost dropElemsFn _ γt F $$ HelSpec_i
      ihave #HrawSpec_i := HrawSpec_in $$ %mv_v %(decide (elemSz.bytesNat ≠ 0 ∧ 0 < cap)) %aid %ptr %allocSz %bufTy
      ihave #HrawLive := lfn_spec_to_live_fn_spec pc TermPost rawVecDropFn _ γt F $$ HrawSpec_i
      let D_el : IProp GF := iprop(live_place_pts T pc.env p_v (.own 1) mv_v vecSem.resolvedTy.ty ∗ live_place_inbounds T p_v vecSize)
      let Pre_el : SpecList (MrValue × Ty) → IProp GF := fun args => iprop(
        (⌜args = [(.Ptr p_v.ptr, .Ptr callerPtrTy)] ∧ p_v.ptr.metadata = none ∧
            (elemSz.bytesNat ≠ 0 → cap ≠ 0 →
              VecHeaderPure T elemAl ptr cap len xs.length ∧
              VecAllocPure T elemSz elemAl ptr cap aid allocSz ∧
              len ≤ cap ∧ 0 < cap ∧ 0 < allocSz.bytesNat)⌝ ∗
          NaPool γt (↑unsyncN) ∗
          live_place_pts T pc.env p_v (.own 1) mv_v vecSem.resolvedTy.ty ∗
          live_place_inbounds T p_v vecSize ∗
          (if decide (elemSz.bytesNat ≠ 0 ∧ 0 < cap) then
            alloc_info (T := T) aid .Heap ptr.thin_pointer.addr allocSz elemAl ∗
            ([∗list] i ↦ x_i ∈ xs, iprop(∃ v_i : LLBCVal, H_T.ownHiPlace γt (elemPlace ptr elemSz i) x_i v_i)) ∗
            liveSlicePtsUninit (T := T) aid ⟨xs.length * elemSz.bytesNat⟩ (.own 1)
              ((cap.toNat - xs.length) * elemSz.bytesNat) ∗
            wpWith (MSpecs γt) ⊤ TermPost (vecDropItree H_T xs) Ψ
          else wpWith (MSpecs γt) ⊤ TermPost (vecDropItree H_T xs) Ψ)) ∗ NaPool γt F)
      let Post_el : MrValue → IProp GF := fun rv => iprop(
        (⌜rv = .Tuple []⌝ ∗
          NaPool γt (↑unsyncN) ∗
          live_place_pts T pc.env p_v (.own 1) mv_v vecSem.resolvedTy.ty ∗
          live_place_inbounds T p_v vecSize ∗ Ψ () ∗
          (if decide (elemSz.bytesNat ≠ 0 ∧ 0 < cap) then
            alloc_info (T := T) aid .Heap ptr.thin_pointer.addr allocSz elemAl ∗
            ([∗list] i ∈ List.range xs.length, H_T.deinitPlace (elemPlace ptr elemSz i)) ∗
            liveSlicePtsUninit (T := T) aid ⟨xs.length * elemSz.bytesNat⟩ (.own 1)
              ((cap.toNat - xs.length) * elemSz.bytesNat)
          else emp)) ∗ NaPool γt F)
      iapply (vecDrop_call_1_byVal_ptr hwide pc.env TermPost tid (fun _ _ => iprop(False)) (callers ++ [caller_fr])
        _ up _ dropElemsName (.Ptr .FnPtr) func.calling_convention (ln 1) t_u w_el uw_el dropElemsFn dropElemsPtr
        p1 pt_u (.Ptr callerPtrTy) (.Ptr callerPtrTy) mrUnitTy c_el (.Ptr p_v.ptr)
        D_el
        iprop(NaPool γt (↑unsyncN) ∗
          (if decide (elemSz.bytesNat ≠ 0 ∧ 0 < cap) then
            alloc_info (T := T) aid .Heap ptr.thin_pointer.addr allocSz elemAl ∗
            ([∗list] i ↦ x_i ∈ xs, iprop(∃ v_i : LLBCVal, H_T.ownHiPlace γt (elemPlace ptr elemSz i) x_i v_i)) ∗
            liveSlicePtsUninit (T := T) aid ⟨xs.length * elemSz.bytesNat⟩ (.own 1)
              ((cap.toNat - xs.length) * elemSz.bytesNat) ∗
            wpWith (MSpecs γt) ⊤ TermPost (vecDropItree H_T xs) Ψ
          else wpWith (MSpecs γt) ⊤ TermPost (vecDropItree H_T xs) Ψ) ∗
          NaPool γt F)
        Pre_el Post_el)
      { exact hbb0 }; { rfl }; { rfl }; { exact hf1 }; { exact hlive.get (by live_mem) }; { exact hwf1 }
      { exact hderef_mv tid mv_v }
      { exact hf_u }; { exact hlive.get (by live_mem) }
      { exact hel_ptr }; { exact hel_from }; { exact hel_wf }; { exact hel_vsz }; { exact hel_conv }
      { exact hel_ret }; { exact std_abi_self_unit }; { exact hel_args }; { exact hel_a0 }; { exact hcompat_ptr }
      { iintro ⟨⟨Hu, Hel, HF⟩, ⟨Hv, #Hi⟩⟩
        dsimp only [Pre_el]
        isplitl [Hu Hel Hv]
        · isplitr
          · ipureintro; exact ⟨rfl, hpv_meta, fun hnz hc0 =>
              let h := hpure hnz hc0; ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2.1⟩⟩
          · iframe Hu Hv Hi Hel
        · iexact HF }
      inext; isplitl [Hun_u]; { iexact Hun_u }; isplitl [Hp1]; { iexact Hp1 }
      isplitl [Hpts_v]; { dsimp only [D_el]; iframe Hpts_v Hinb_v }
      isplitl [Hpool_u Hel_in Hpool]; { iframe Hpool_u Hel_in Hpool }
      isplitr; · iexact HelLive
      iintro %rv_el ⟨⟨%hrv_el, Hpool_u, Hpts_v, _, Hψ, Hbuf_de⟩, Hpool⟩ _ Hpt_u Hp1
      subst hrv_el; dsimp only [StackFrame.jumpToBlock]
      iapply (vecDrop_step_opt_validate_goto hwide pc.env TermPost tid (fun _ _ => iprop(False)) (callers ++ [caller_fr]) func _
        (.BackToCaller (some nb) ub caller_ret_ptr) up w_el b1 w_el_stmts t_u mrUnitTy pt_u (.Tuple []))
      { exact hbbWEl }; { exact hwEl }; { exact hf_u }; { exact hlive.get (by live_mem) }
      { exact hwf0 }; { exact hno_u }
      inext; isplitl [Hpt_u]; { iexact Hpt_u }; iintro Hpt_u
      let needsDealloc : Bool := decide (elemSz.bytesNat ≠ 0 ∧ 0 < cap)
      have hpure_raw : needsDealloc = true → elemSz.bytesNat ≠ 0 ∧ 0 < allocSz.bytesNat ∧
          ptr.thin_pointer.provenance = some (aid, ()) ∧ elemAl.isAligned ptr.thin_pointer.addr = true := by
        intro hnd
        have hc : elemSz.bytesNat ≠ 0 ∧ 0 < cap := by simpa [needsDealloc] using hnd
        have h := hpure hc.1 (Int.ne_of_gt hc.2)
        exact ⟨hc.1, h.2.2.2.2.1, h.2.1.1, h.1.2.2.2.2.2.2.2⟩
      have hbuf_raw :
          (if decide (elemSz.bytesNat ≠ 0 ∧ 0 < cap) then
            alloc_info (T := T) aid .Heap ptr.thin_pointer.addr allocSz elemAl ∗
            ([∗list] i ∈ List.range xs.length, H_T.deinitPlace (elemPlace ptr elemSz i)) ∗
            liveSlicePtsUninit (T := T) aid ⟨xs.length * elemSz.bytesNat⟩ (.own 1)
              ((cap.toNat - xs.length) * elemSz.bytesNat)
          else emp) ⊢@{IProp GF}
          (if needsDealloc then
            stackSlotTok T aid .Heap ptr.thin_pointer.addr allocSz elemAl ∗
            live_place_pts_uninit T pc.env { ptr := ptr.thin_pointer.widen none, aligned := true } (.own 1) bufTy
          else emp) := by
        by_cases hnd : elemSz.bytesNat ≠ 0 ∧ 0 < cap
        · simp only [needsDealloc, decide_eq_true hnd, ↓reduceIte]
          have h := hpure hnd.1 (Int.ne_of_gt hnd.2)
          have hle_cap : xs.length ≤ cap.toNat := by
            have h1 := h.1.1; have h2 := h.1.2.1; have h3 := h.2.2.1
            simp only [Int.ofNat_eq_natCast] at h1 h3; omega
          exact vecDrop_nonZst_to_heap_dealloc H_T elemSz elemAl hnd.1 hlay hdeinit ptr aid allocSz xs.length cap
            h.1.2.2.2.2.2.2.2 h.2.1 hle_cap hnd.2 bufTy h.2.2.2.2.2
        · simp only [needsDealloc, decide_eq_false hnd, Bool.false_eq_true, ↓reduceIte]
          exact .rfl
      ihave Hbuf_ready := hbuf_raw $$ Hbuf_de
      let D_r : IProp GF := iprop(live_place_pts T pc.env p_v (.own 1) mv_v vecSem.resolvedTy.ty ∗ live_place_inbounds T p_v vecSize)
      let Pre_r : SpecList (MrValue × Ty) → IProp GF := fun args => iprop(
        (rawVecDropSpec pc elemSz elemAl callerPtrTy vecSem.resolvedTy.ty bufTy vecSize
          p_v mv_v needsDealloc aid ptr allocSz).Pre γt args ∗ NaPool γt F)
      let Post_r : MrValue → IProp GF := fun rv => iprop(
        (rawVecDropSpec pc elemSz elemAl callerPtrTy vecSem.resolvedTy.ty bufTy vecSize
          p_v mv_v needsDealloc aid ptr allocSz).Post γt rv ∗ NaPool γt F)
      iapply (vecDrop_call_1_ptr hwide pc.env TermPost tid (fun _ _ => iprop(False)) (callers ++ [caller_fr])
        _ up _ rawVecDropName (.Ptr .FnPtr) func.calling_convention (ln 1) (ln 0) w_raw uw_raw rawVecDropFn rawVecDropPtr
        p1 ret_ptr (.Ptr callerPtrTy) (.Ptr callerPtrTy) mrUnitTy c_raw (.Ptr p_v.ptr)
        D_r
        iprop(NaPool γt (↑unsyncN) ∗
          (if needsDealloc then
            stackSlotTok T aid .Heap ptr.thin_pointer.addr allocSz elemAl ∗
            live_place_pts_uninit T pc.env { ptr := ptr.thin_pointer.widen none, aligned := true } (.own 1) bufTy
          else emp) ∗
          NaPool γt F)
        Pre_r Post_r)
      { exact hbb1 }; { rfl }; { rfl }; { exact hf1 }; { exact hlive.get (by live_mem) }; { exact hwf1 }
      { exact hderef_mv tid mv_v }
      { exact hf0 }; { exact hlive.get (by live_mem) }
      { exact hr_ptr }; { exact hr_from }; { exact hr_wf }; { exact hr_vsz }; { exact hr_conv }
      { exact hr_ret }; { exact std_abi_self_unit }; { exact hr_args }; { exact hr_a0 }; { exact hcompat_ptr }
      { iintro ⟨⟨Hu, Hbf, HF⟩, ⟨Hv, #Hi⟩⟩
        dsimp only [Pre_r]; iunfold rawVecDropSpec
        isplitl [Hu Hbf Hv]
        · isplitr; · ipureintro; exact ⟨rfl, hpv_meta, hpv_al, hpv_nz, hpure_raw⟩
          iframe Hu Hv Hi Hbf
        · iexact HF }
      inext; isplitl [Hun0]; { iexact Hun0 }; isplitl [Hp1]; { iexact Hp1 }
      isplitl [Hpts_v]; { dsimp only [D_r]; iframe Hpts_v Hinb_v }
      isplitl [Hpool_u Hbuf_ready Hpool]; { iframe Hpool_u Hbuf_ready Hpool }
      isplitr; · iexact HrawLive
      iintro %rv_r ⟨Hpost_r, Hpool⟩ _ Hp0 Hun1
      iunfold rawVecDropSpec at Hpost_r
      icases Hpost_r with ⟨%hrv_r, Hpool_u, Hun_v, _⟩
      subst hrv_r; dsimp only [StackFrame.jumpToBlock]
      iapply (vecDrop_step_opt_validate_goto hwide pc.env TermPost tid (fun _ _ => iprop(False)) (callers ++ [caller_fr]) func _
        (.BackToCaller (some nb) ub caller_ret_ptr) up w_raw b_ret w_raw_stmts (ln 0) mrUnitTy ret_ptr (.Tuple []))
      { exact hbbWRaw }; { exact hwRaw }; { exact hf0 }; { exact hlive.get (by live_mem) }
      { exact hwf0 }; { exact hno_u }
      inext; isplitl [Hp0]; { iexact Hp0 }; iintro Hp0
      std_sd_hb hlive Htok_u Hpt_u at t_u with hbbRet, hf_u
      have hperm_ret := hlive.perm_ret (ret := ln 0) (ptr := ret_ptr) [(ln 1, p1)] (by live_mem) (by
        rw [std_removeLocal_cons_eq, std_removeLocal_cons_ne hne01.symm, std_removeLocal_nil])
      rw [← hret] at hperm_ret
      iapply (live_wp_return_fn_live hwide pc.env TermPost tid (fun _ _ => iprop(False)) caller_fr _ callers up _
        nb ub caller_ret_ptr ret_ptr mrUnitTy (.Tuple []) id0 ⟨0⟩ ⟨0⟩
        [(ln 1, p1)] (vecDropGlueSpec H_T elemSz elemAl vecSem br hZst callerPtrTy vecSize MSpecs TermPost p_v xs v_vec Ψ |>.Post γt))
      { exact hbbRet }; { rfl }; { rfl }; { rfl }; { rw [hret]; exact hf0 }; { rw [hret]; exact hlive.get (by live_mem) }
      { exact hperm_ret }; { exact hprov0 }; { rfl }; { exact hwf0 }; { exact hno_u }
      isplitl [Htok0]; { iexact Htok0 }; isplitl [Hp0]; { iexact Hp0 }
      isplitl [Hdst]; { iexact Hdst }
      isplitl [Hcont Hpool]
      · iintro %rv %cth %hjmp Hpost Hpts_c; iunfold vecDropGlueSpec at Hpost
        iapply Hcont $$ %rv %cth [] Hpost Hpool Hpts_c
        ipureintro; exact hjmp
      isplitr [Hpool_u Hun_v Hψ]
      · dsimp only [listSep]
        isplitl [Htok1 Hun1]
        · iapply (live_local_slot_res_of_uninit pc.env func (ln 1) p1 id1 (Target.ptrSize T) (Target.ptrAlign T)
            (.Ptr callerPtrTy) hf1 hlay_p1 hprov1)
          iframe Htok1 Hun1
        · iempintro
      · iunfold vecDropGlueSpec
        have hde_eq : (vecHiTyRelWithSem H_T elemSz elemAl vecSem br hZst).deinitPlace p_v =
            live_place_pts_uninit T pc.env p_v (.own 1) vecSem.resolvedTy.ty := rfl
        rw [hde_eq]; isplitr; · { ipureintro; rfl }; iframe Hpool_u Hun_v Hinb_v Hψ
    by_cases hz : elemSz.bytesNat = 0
    · have hnd_f : ¬(elemSz.bytesNat ≠ 0 ∧ 0 < (0 : Int)) := fun h => h.1 hz
      iapply (run_drop p_v.ptr 0 0 ⟨0⟩ Size.ZERO mrUnitTy)
      · iexact HelSpec
      · iexact HrawSpec
      · isplitl [Hwp]
        · isplitr; · { ipureintro; intro hnz; exact absurd hz hnz }
          simp only [decide_eq_false hnd_f, Bool.false_eq_true, ↓reduceIte]
          iexact Hwp
        · iframe Hun_u Htok_u Hp1 Hpts_v Hinb_v Hpool_u Hpool Htok0 Hun0 Htok1 Hdst Hcont
    · cases hex : extractVecFields? v_vec' with
      | none =>
        have hf : vecOwnRel H_T elemSz elemAl γt xs v_vec' ⊢@{IProp GF} ⌜False⌝ := by
          unfold vecOwnRel; rw [hex]
        icases hf $$ Hown with %hff; cases hff
      | some fields =>
        rcases fields with ⟨ptr, cap, len⟩
        by_cases hcap : cap == 0
        · have hc0 : cap = 0 := beq_iff_eq.mp hcap
          have hnd_f : ¬(elemSz.bytesNat ≠ 0 ∧ 0 < cap) := by omega
          iapply (run_drop ptr cap len ⟨0⟩ Size.ZERO mrUnitTy)
          · iexact HelSpec
          · iexact HrawSpec
          · isplitl [Hwp]
            · isplitr; · { ipureintro; intro _ hc; exact absurd hc0 hc }
              simp only [decide_eq_false hnd_f, Bool.false_eq_true, ↓reduceIte]
              iexact Hwp
            · iframe Hun_u Htok_u Hp1 Hpts_v Hinb_v Hpool_u Hpool Htok0 Hun0 Htok1 Hdst Hcont
        · have hown_nz : vecOwnRel H_T elemSz elemAl γt xs v_vec' ⊢@{IProp GF}
              ⌜VecHeaderPure T elemAl ptr cap len xs.length⌝ ∗ ⌜len ≤ cap⌝ ∗
              ∃ (aid : AllocId) (allocSz : Size),
                ⌜VecAllocPure T elemSz elemAl ptr cap aid allocSz⌝ ∗
                alloc_info (T := T) aid .Heap ptr.thin_pointer.addr allocSz elemAl ∗
                liveSlicePtsUninit (T := T) aid ⟨xs.length * elemSz.bytesNat⟩ (.own 1)
                  ((cap.toNat - xs.length) * elemSz.bytesNat) ∗
                [∗list] i ↦ x_i ∈ xs, iprop(∃ v_i, H_T.ownHiPlace γt (elemPlace ptr elemSz i) x_i v_i) := by
            unfold vecOwnRel; rw [hex]; dsimp only
            simp only [beq_false_of_ne hz, Bool.eq_false_iff.mpr hcap, Bool.false_eq_true, ↓reduceIte]
            exact .rfl
          icases hown_nz $$ Hown with ⟨%hhdr, %hle, %aid, %allocSz, %halloc, #Hi, Hun, Helems⟩
          have hcap_nz : cap ≠ 0 := fun h => by simp [h] at hcap
          have hcap_pos : 0 < cap := Int.lt_iff_le_and_ne.mpr ⟨hhdr.2.1, hcap_nz.symm⟩
          have hcap_nat_pos : 0 < cap.toNat := by omega
          have hasz_pos : 0 < allocSz.bytesNat := by
            rw [halloc.2.1]; exact Nat.mul_pos hcap_nat_pos (Nat.pos_of_ne_zero hz)
          have hasz_eq : allocSz = ⟨cap.toNat * elemSz.bytesNat⟩ := by
            cases allocSz with | mk r =>
            have hr : r = cap.toNat * elemSz.bytesNat := halloc.2.1; subst hr; rfl
          have hbuf' : (bufTyOf cap.toNat).layout? T = some (.Sized allocSz elemAl) := by
            rw [hasz_eq]; exact hbufLay cap.toNat hcap_nat_pos
          have hnd_t : elemSz.bytesNat ≠ 0 ∧ 0 < cap := ⟨hz, hcap_pos⟩
          iapply (run_drop ptr cap len aid allocSz (bufTyOf cap.toNat))
          · iexact HelSpec
          · iexact HrawSpec
          · isplitl [Helems Hun Hwp]
            · isplitr; · { ipureintro; exact fun _ _ => ⟨hhdr, halloc, hle, hcap_pos, hasz_pos, hbuf'⟩ }
              simp only [decide_eq_true hnd_t, ↓reduceIte]
              isplitr; · iexact Hi
              iframe Helems Hun Hwp
            · iframe Hun_u Htok_u Hp1 Hpts_v Hinb_v Hpool_u Hpool Htok0 Hun0 Htok1 Hdst Hcont
  · imodintro; dsimp only [P_ctx]; isplitr; · iexact HelSpec
    iexact HrawSpec

end RawVecAndVecDropSpecs

section VecDropX86_64Specs

variable {GF : BundledGFunctors} {hlc : HasLC}
  [InvGS_gen hlc GF] [BasicMemGS X86_64 GF] [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF]
  [LLBCBaseGS GF] {Eff : _root_.ITree.Effect.{0}}

/-- Canonical `X86_64` specialization of `vecDropGlueSpec` over `vecHiTyRel`. -/
noncomputable abbrev vecDropGlueHiRelSpec {pc : ProgCtx X86_64}
    (H_T : HiTyRel X86_64 GF Eff pc) (elemSz : Size) (elemAl : Align)
    (hZst : elemSz.bytesNat = 0 → VecZstShareSpec H_T)
    (callerPtrTy : PtrType)
    (MSpecs : LLBCThreadId → MagicSpecs GF Eff) (TermPost : TerminationInfo → IProp GF)
    (p_v : MrPlace) (xs : List H_T.HiTy) (v_vec : LLBCVal)
    (Ψ : Unit → IProp GF) : LFnSpec GF :=
  vecDropGlueSpec H_T elemSz elemAl (vecSemTyInterp_x86_64 (GF := GF) pc) (vecSemBridge_x86_64 pc)
    hZst callerPtrTy (Size.fromBytesConst 24) MSpecs TermPost p_v xs v_vec Ψ

end VecDropX86_64Specs

/-! ## Section 3: Recursive `Node` (`VecHiRel.Node`) `drop_glue` via Löb Induction -/

section NodeDropGlueSpecs

variable {GF : BundledGFunctors} {hlc : HasLC}
  [InvGS_gen hlc GF] [BasicMemGS X86_64 GF] [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF]
  [LLBCBaseGS GF] {Eff : _root_.ITree.Effect.{0}}

mutual
  /-- Layer-1 structural drop `ITree` for recursive `Node`: recursively drops every child
      `Node` in order (`nodeDropListItree children`). -/
  def nodeDropItree {Eff : _root_.ITree.Effect.{0}} :
      Node → _root_.ITree.ITree (termE ⊕ₑ Eff) Unit
    | .mk _ children => nodeDropListItree children

  /-- Element-wise helper for `nodeDropItree` over `children : List Node`. -/
  def nodeDropListItree {Eff : _root_.ITree.Effect.{0}} :
      List Node → _root_.ITree.ITree (termE ⊕ₑ Eff) Unit
    | [] => pure ()
    | c :: cs => do
      nodeDropItree c
      nodeDropListItree cs
end

omit [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF] in
/-- `Node` `HiTyRel` on `X86_64` equipped with the recursive destructor model `nodeDropItree`
    (sharing identical `ownRel`, `shrRel`, `semInterp`, and `deinitPlace` with `nodeHiTyRel_x86_64`). -/
def nodeRecHiTyRel (Eff : _root_.ITree.Effect.{0}) (pc : ProgCtx X86_64) : HiTyRel X86_64 GF Eff pc :=
  { nodeHiTyRel_x86_64 (GF := GF) (Eff := Eff) (pc := pc) with
    dropItree := nodeDropItree }

omit [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF] in
theorem vecDropItree_nodeRecHiTyRel (Eff : _root_.ITree.Effect.{0}) {pc : ProgCtx X86_64} :
    ∀ cs : List Node,
      vecDropItree (nodeRecHiTyRel (GF := GF) Eff pc) cs = nodeDropListItree cs
  | [] => rfl
  | c :: cs =>
    (vecDropItree_cons (nodeRecHiTyRel (GF := GF) Eff pc) c cs).trans
      (by rw [vecDropItree_nodeRecHiTyRel Eff cs]; rfl)

/-- Offset place of `Node.children : Vec<Node>` (`field 1` at offset `8`) within a `Node` place. -/
def nodeChildrenPlace (p_node : MrPlace) : MrPlace :=
  placeOffset p_node (Size.fromBytesConst 8)

omit [InvGS_gen hlc GF] [BasicMemGS X86_64 GF] [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF] [LLBCBaseGS GF] in
private theorem nodeChildrenPlace_meta_eq (p_node : MrPlace) :
    (nodeChildrenPlace p_node).ptr.metadata = none := by
  simp [nodeChildrenPlace, placeOffset, ThinPointer.widen]

private def nodeTupleFields : List (Offset × Ty) :=
  [(Size.ZERO, .Int ⟨.Signed, Size.fromBytesConst 4⟩), (Size.fromBytesConst 8, vecCanonTy X86_64)]

private def nodeHeadLayout : TupleHeadLayout :=
  { «end» := Size.fromBytesConst 32, align := ⟨3⟩, packed_align := none }

omit [InvGS_gen hlc GF] [BasicMemGS X86_64 GF] [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF] [LLBCBaseGS GF] in
private theorem nodeCanonTy_wf (pc : ProgCtx X86_64) :
    nodeCanonTy_x86_64.Wf X86_64 pc.env.prog :=
  (nodeResolvedTy_wf_x86_64 pc).ty_wf

omit [InvGS_gen hlc GF] [BasicMemGS X86_64 GF] [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF] [LLBCBaseGS GF] in
private theorem nodeFields_aligned (addr : Address)
    (hal : (⟨3⟩ : Align).isAligned addr = true) :
    ∀ f ∈ nodeTupleFields, ∀ fsz fal, f.2.layout? X86_64 = some (.Sized fsz fal) →
      fal.isAligned (addr + f.1.bytes) = true := by
  intro f hf fsz fal hfl
  simp only [nodeTupleFields, List.mem_cons, List.not_mem_nil, _root_.or_false] at hf
  rcases hf with rfl | rfl
  · have heq : fsz = Size.fromBytesConst 4 ∧ fal = ⟨2⟩ := by
      cases hfl; exact ⟨rfl, rfl⟩
    rw [heq.2]
    have h8 : (⟨3⟩ : Align).bytesNat = 8 := rfl
    have h4 : (⟨2⟩ : Align).bytesNat = 4 := rfl
    have ha : (addr : Int).emod 8 = 0 := by
      unfold Align.isAligned Align.bytes at hal; rw [h8] at hal; exact beq_iff_eq.mp hal
    obtain ⟨k, hk⟩ := Int.dvd_of_emod_eq_zero ha
    unfold Align.isAligned Align.bytes Size.ZERO Size.bytes
    rw [h4, beq_iff_eq]
    refine Int.emod_eq_zero_of_dvd ⟨2 * k, ?_⟩
    dsimp only [Address] at hk ⊢
    rw [show (Int.ofNat 0 : Int) = 0 from rfl, show (Int.ofNat 4 : Int) = 4 from rfl, hk]; omega
  · have hvec_lay : (vecCanonTy X86_64).layout? X86_64 = some (.Sized (Size.fromBytesConst 24) ⟨3⟩) := rfl
    rw [hvec_lay] at hfl; cases hfl
    have h8 : (⟨3⟩ : Align).bytesNat = 8 := rfl
    have ha : (addr : Int).emod 8 = 0 := by
      unfold Align.isAligned Align.bytes at hal; rw [h8] at hal; exact beq_iff_eq.mp hal
    obtain ⟨k, hk⟩ := Int.dvd_of_emod_eq_zero ha
    unfold Align.isAligned Align.bytes Size.fromBytesConst Size.bytes
    rw [h8, beq_iff_eq]
    refine Int.emod_eq_zero_of_dvd ⟨k + 1, ?_⟩
    dsimp only [Address] at hk ⊢
    rw [show (Int.ofNat 8 : Int) = 8 from rfl, hk]; omega

omit [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF] in
private theorem nodeOwnList_to_vecElems {pc : ProgCtx X86_64} (γt : LLBCThreadId) (ptr : MrPtr) :
    ∀ (k : Nat) (cs : List Node),
      nodeOwnList (Size.fromBytesConst 32) ⟨3⟩ (nodeSemTyInterp_x86_64 pc) γt ptr k cs ⊢@{IProp GF}
        ([∗list] j ↦ c_j ∈ cs, iprop(∃ v_j : LLBCVal,
          (nodeRecHiTyRel (GF := GF) Eff pc).ownHiPlace γt (elemPlace ptr (Size.fromBytesConst 32) (k + j)) c_j v_j))
  | k, [] => by
    unfold nodeOwnList
    exact (BigSepL.bigSepL_nil (PROP := IProp GF)).mpr
  | k, c :: cs => by
    unfold nodeOwnList
    refine .trans ?_ (BigSepL.bigSepL_cons (PROP := IProp GF)).mpr
    iintro ⟨⟨%v0, Hown0, Hpl0⟩, Hrest⟩
    isplitl [Hown0 Hpl0]
    · iexists v0
      rw [show (nodeRecHiTyRel (GF := GF) Eff pc).ownHiPlace γt (elemPlace ptr (Size.fromBytesConst 32) (k + 0)) c v0 =
          iprop((nodeRecHiTyRel (GF := GF) Eff pc).ownRel γt c v0 ∗
            (nodeRecHiTyRel (GF := GF) Eff pc).semInterp.ownPlace γt (elemPlace ptr (Size.fromBytesConst 32) (k + 0)) v0) from rfl]
      have h0 : k + 0 = k := Nat.add_zero k
      rw [h0]
      dsimp only [nodeRecHiTyRel, nodeHiTyRel_x86_64, nodeHiTyRelWithSem, mkNoSafePtrHiTyRel]
      iframe Hown0 Hpl0
    · have ih := nodeOwnList_to_vecElems (pc := pc) γt ptr (k + 1) cs
      ihave Htl := ih $$ Hrest
      have hshift : ([∗list] j ↦ c_j ∈ cs, iprop(∃ v_j : LLBCVal,
            (nodeRecHiTyRel (GF := GF) Eff pc).ownHiPlace γt
              (elemPlace ptr (Size.fromBytesConst 32) ((k + 1) + j)) c_j v_j) : IProp GF) =
          ([∗list] j ↦ c_j ∈ cs, iprop(∃ v_j : LLBCVal,
            (nodeRecHiTyRel (GF := GF) Eff pc).ownHiPlace γt
              (elemPlace ptr (Size.fromBytesConst 32) (k + (j + 1))) c_j v_j)) := by
        apply BigSepL.bigSepL_eq; intro j x _; rw [show (k + 1) + j = k + (j + 1) by omega]
      rw [← hshift]; iexact Htl

omit [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF] [LLBCBaseGS GF] in
private theorem nodeDrop_live_place_pts_align (pc : ProgCtx X86_64)
    (p_node : MrPlace) (mv : MrValue) :
    live_place_pts X86_64 pc.env p_node (.own 1) mv nodeCanonTy_x86_64 ⊢@{IProp GF}
      ⌜(⟨3⟩ : Align).isAligned p_node.ptr.thin_pointer.addr = true⌝ ∗
      live_place_pts X86_64 pc.env p_node (.own 1) mv nodeCanonTy_x86_64 := by
  iintro Hpts
  icases live_place_pts_decode pc.env p_node (.own 1) mv nodeCanonTy_x86_64 $$ Hpts with
    ⟨%bs, %hdec, Hraw, #Hvv⟩
  iunfold live_place_pts_raw at Hraw
  icases Hraw with ⟨%id, %kind, %ba, %asz, %aal, %off, %sz, %al, %hp, #Hi, Hsl⟩
  have hal_ok : (⟨3⟩ : Align).isAligned p_node.ptr.thin_pointer.addr = true := by
    have hl : nodeCanonTy_x86_64.layout? X86_64 = some (.Sized (Size.fromBytesConst 32) ⟨3⟩) := rfl
    have h1 := hp.2.2.2.1; rw [hl] at h1; cases h1; exact hp.2.2.2.2.2.1
  isplitr; · ipureintro; exact hal_ok
  ihave Hraw' : live_place_pts_raw X86_64 pc.env p_node (.own 1) bs nodeCanonTy_x86_64 $$ [Hsl]
  · iunfold live_place_pts_raw
    iexists id, kind, ba, asz, aal, off, sz, al
    isplitr; · ipureintro; exact hp
    iframe Hi Hsl
  iapply (live_place_pts_of_decode pc.env p_node (.own 1) mv bs nodeCanonTy_x86_64 hdec) $$ Hraw' Hvv

omit [InvGS_gen hlc GF] [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF] [LLBCBaseGS GF] in
private theorem nodeDrop_ptr_inbounds_alive_shrink (p : MrThinPtr) (dq : DFrac) :
    ptr_inbounds_alive X86_64 p (Size.fromBytesConst 32).bytes dq ⊢@{IProp GF}
      ptr_inbounds_alive X86_64 p 8 dq ∗
      (ptr_inbounds_alive X86_64 p 8 dq -∗ ptr_inbounds_alive X86_64 p (Size.fromBytesConst 32).bytes dq) := by
  have h32_ne : (Size.fromBytesConst 32).bytes ≠ 0 := by decide
  have h32_pos : (Size.fromBytesConst 32).bytes > 0 := by decide
  have h8_ne : (8 : Int) ≠ 0 := by omega
  have h8_pos : (8 : Int) > 0 := by omega
  unfold ptr_inbounds_alive
  simp only [ite_eq_right h32_ne, ite_eq_left h32_pos, ite_eq_right h8_ne, ite_eq_left h8_pos]
  iintro ⟨%id, %kind, %ba, %asz, %aal, ⟨%hprov, %hge, %hle⟩, #Hi, Hal⟩
  rw [show (↑(Int.natAbs (Size.fromBytesConst 32).bytes) : Int) = 32 from rfl] at hle
  rw [show (↑(Int.natAbs 8) : Int) = 8 from rfl]
  dsimp only [Address] at hge hle ⊢
  isplitl [Hal]
  · iexists id, kind, ba, asz, aal
    isplitr; · ipureintro; exact ⟨hprov, hge, by omega⟩
    iframe Hi Hal
  iintro ⟨%id', %kind', %ba', %asz', %aal', ⟨%hprov', %hge', _⟩, #Hi', Hal'⟩
  have hid : id = id' := by rw [hprov] at hprov'; cases hprov'; rfl
  subst hid
  ihave %heq := alloc_info_agree (T := X86_64) id kind kind' ba ba' asz asz' aal aal' $$ Hi Hi'
  obtain ⟨rfl, rfl, rfl, rfl⟩ := heq
  iexists id, kind, ba, asz, aal
  isplitr; · ipureintro; exact ⟨hprov, hge, by exact (show (32 : Int) = (↑(Int.natAbs (Size.fromBytesConst 32).bytes) : Int) from rfl) ▸ hle⟩
  iframe Hi Hal'

omit [InvGS_gen hlc GF] [BasicMemGS X86_64 GF] [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF] [LLBCBaseGS GF] in
private theorem nodeDrop_pure_keep {P : IProp GF} {φ : Prop} (h : P ⊢@{IProp GF} ⌜φ⌝) :
    P ⊢@{IProp GF} ⌜φ⌝ ∗ P :=
  (BI.and_intro h .rfl).trans <| BI.imp_elim <| BI.pure_elim' fun hφ =>
    BI.imp_intro <| BI.and_elim_r.trans (by iintro HP; isplitr; · { ipureintro; exact hφ }; iexact HP)

omit [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF] in
/-- Unpack `(nodeRecHiTyRel pc).ownHiPlace γt p_node n v_node ∗ live_place_inbounds X86_64 p_node ⟨32⟩`
    into `ptr_inbounds_alive ... 8` (for `Node.children` `.Field 1` pointer computation) plus a
    continuation producing `(vecHiTyRel (nodeRecHiTyRel pc) ⟨32⟩ ⟨3⟩ ...).ownHiPlace` at
    `nodeChildrenPlace p_node`, `live_place_inbounds ... ⟨24⟩`, and a restoration wand from
    `live_place_pts_uninit` on `nodeChildrenPlace p_node` back to `(nodeRecHiTyRel pc).deinitPlace p_node`. -/
theorem nodeOwnHiPlace_unpack_for_drop {pc : ProgCtx X86_64}
    (γt : LLBCThreadId) (p_node : MrPlace) (n : Node) (v_node : LLBCVal) :
    (nodeRecHiTyRel (GF := GF) Eff pc).ownHiPlace γt p_node n v_node ∗
      live_place_inbounds X86_64 p_node (Size.fromBytesConst 32) ⊢@{IProp GF}
      ∃ (ptr : MrPtr) (cap len : Int) (v_vec : LLBCVal) (dq_al : DFrac),
        ⌜extractNodeFields? v_node = some (match n with | .mk val _ => val.val, ptr, cap, len) ∧
          (⟨3⟩ : Align).isAligned p_node.ptr.thin_pointer.addr = true⌝ ∗
        ptr_inbounds_alive X86_64 p_node.ptr.thin_pointer 8 dq_al ∗
        (ptr_inbounds_alive X86_64 p_node.ptr.thin_pointer 8 dq_al -∗
          (vecHiTyRel (nodeRecHiTyRel (GF := GF) Eff pc) (Size.fromBytesConst 32) ⟨3⟩
              (fun hz => absurd hz (by decide))).ownHiPlace γt
            (nodeChildrenPlace p_node) (match n with | .mk _ cs => cs) v_vec ∗
          live_place_inbounds X86_64 (nodeChildrenPlace p_node) (Size.fromBytesConst 24) ∗
          (live_place_pts_uninit X86_64 pc.env (nodeChildrenPlace p_node) (.own 1) (vecCanonTy X86_64) -∗
            (nodeRecHiTyRel (GF := GF) Eff pc).deinitPlace p_node)) := by
  rcases n with ⟨val, children⟩
  have h_unfold : (nodeRecHiTyRel (GF := GF) Eff pc).ownHiPlace γt p_node (.mk val children) v_node ⊣⊢@{IProp GF}
      nodeOwnRel (Size.fromBytesConst 32) ⟨3⟩ (nodeSemTyInterp_x86_64 pc) γt (.mk val children) v_node ∗
      (nodeSemTyInterp_x86_64 pc).ownPlace γt p_node v_node := .rfl
  iintro ⟨Hhi, #Hinb_node⟩
  icases h_unfold.mp $$ Hhi with ⟨Hown, Hpl⟩
  have h_nl : nodeOwnRel (Size.fromBytesConst 32) ⟨3⟩ (nodeSemTyInterp_x86_64 pc) γt (.mk val children) v_node ⊢@{IProp GF}
      ⌜v_node.hasNoLoans = true⌝ := by
    change (nodeHiTyRel_x86_64 (Eff := Eff) (pc := pc)).ownRel γt (.mk val children) v_node ⊢@{IProp GF} ⌜v_node.hasNoLoans = true⌝
    iintro H; icases (nodeHiTyRel_x86_64 (Eff := Eff) (pc := pc)).ownRel_wf γt (.mk val children) v_node $$ H with %hwf
    ipureintro; exact hwf.2.1
  icases (nodeDrop_pure_keep h_nl) $$ Hown with ⟨%hnl, Hown⟩
  have hno_loan : v_node.hasOuterLoan = false := LLBCVal.hasOuterLoan_eq_false_of_hasNoLoans hnl
  cases hex : extractNodeFields? v_node with
  | none =>
    have hf : nodeOwnRel (Size.fromBytesConst 32) ⟨3⟩ (nodeSemTyInterp_x86_64 pc) γt (.mk val children) v_node ⊢@{IProp GF}
        ⌜False⌝ := by unfold nodeOwnRel; rw [hex]
    icases hf $$ Hown with %hff; cases hff
  | some fields =>
    rcases fields with ⟨i_val, ptr, cap, len⟩
    have hown_some : nodeOwnRel (Size.fromBytesConst 32) ⟨3⟩ (nodeSemTyInterp_x86_64 pc) γt (.mk val children) v_node ⊢@{IProp GF}
        ⌜i_val = val.val ∧ VecHeaderPure X86_64 ⟨3⟩ ptr cap len children.length ∧ len ≤ cap⌝ ∗
        if cap == 0 then ⌜children = []⌝
        else ∃ id allocSz,
          ⌜VecAllocPure X86_64 (Size.fromBytesConst 32) ⟨3⟩ ptr cap id allocSz⌝ ∗
          alloc_info (T := X86_64) id .Heap ptr.thin_pointer.addr allocSz ⟨3⟩ ∗
          liveSlicePtsUninit (T := X86_64) id ⟨children.length * (Size.fromBytesConst 32).bytesNat⟩ (.own 1)
            ((cap.toNat - children.length) * (Size.fromBytesConst 32).bytesNat) ∗
          nodeOwnList (Size.fromBytesConst 32) ⟨3⟩ (nodeSemTyInterp_x86_64 pc) γt ptr 0 children := by
      unfold nodeOwnRel; rw [hex]
    ihave Hown := hown_some $$ Hown
    cases hv : v_node with
    | tuple fs =>
      subst hv
      have hpl_cast : (nodeSemTyInterp_x86_64 (GF := GF) pc).ownPlace γt p_node (.tuple fs) ⊢@{IProp GF}
          ∃ mv, live_place_pts X86_64 pc.env p_node (.own 1) mv nodeResolvedTy_x86_64.ty ∗
            ⌜∃ i_val ptr cap len,
              extractNodeFields? (.tuple fs) = some (i_val, ptr, cap, len) ∧
              mv = .Tuple [.Int i_val, .Tuple [.Ptr ptr, .Int cap, .Int len]] ∧
              (IntType.mk .Signed (Size.fromBytesConst 4)).canRepresent i_val = true ∧
              SpecInt.inBounds ptr.thin_pointer.addr .Unsigned (Target.ptrSize X86_64) = true ∧
              ptr.metadata = none ∧
              (IntType.usizeTy X86_64).canRepresent cap = true ∧
              (IntType.usizeTy X86_64).canRepresent len = true⌝ ∗
            (nodeSemTyInterp_x86_64 (GF := GF) pc).ownNoAddr γt (.tuple fs) := by
        dsimp only [nodeSemTyInterp_x86_64, mkPrimSemTyInterp]; rw [hno_loan]
        simp only [Bool.false_eq_true, ↓reduceIte]
        exact .rfl
      icases hpl_cast $$ Hpl with ⟨%mv, Hpts, %hp, _⟩
      rcases hp with ⟨i_val', ptr', cap', len', hex', rfl, _⟩
      rw [hex] at hex'; cases hex'
      icases Hown with ⟨%⟨hi_eq, hhdr, hle⟩, Hrest⟩
      have hpts_cast : live_place_pts X86_64 pc.env p_node (.own 1)
            (.Tuple [.Int i_val, .Tuple [.Ptr ptr, .Int cap, .Int len]]) nodeResolvedTy_x86_64.ty ⊢@{IProp GF}
          live_place_pts X86_64 pc.env p_node (.own 1)
            (.Tuple [.Int i_val, .Tuple [.Ptr ptr, .Int cap, .Int len]]) nodeCanonTy_x86_64 := .rfl
      ihave Hpts0 := hpts_cast $$ Hpts
      icases nodeDrop_live_place_pts_align pc p_node (.Tuple [.Int i_val, .Tuple [.Ptr ptr, .Int cap, .Int len]]) $$ Hpts0 with
        ⟨%hal_node, Hpts0⟩
      icases live_place_pts_to_ptr_inbounds_acc pc.env p_node (.own 1)
          (.Tuple [.Int i_val, .Tuple [.Ptr ptr, .Int cap, .Int len]]) nodeCanonTy_x86_64
          (Size.fromBytesConst 32) ⟨3⟩ rfl $$ [Hpts0] with ⟨%dq_al, Hraw_node, Hpinb32, Hclose32⟩
      · iframe Hpts0 Hinb_node
      icases nodeDrop_ptr_inbounds_alive_shrink p_node.ptr.thin_pointer dq_al $$ Hpinb32 with
        ⟨Hpinb8, Hclose8⟩
      let v_vec_c : LLBCVal := .tuple [.rawPtr ptr, .int cap, .int len]
      iexists ptr, cap, len, v_vec_c, dq_al
      isplitr; · ipureintro; exact ⟨congrArg (fun x => some (x, ptr, cap, len)) hi_eq, hal_node⟩
      isplitl [Hpinb8]; · iexact Hpinb8
      iintro Hpinb8
      ihave Hpinb32' := Hclose8 $$ Hpinb8
      ihave Hpts_back := Hclose32 $$ Hraw_node Hpinb32'
      have hsplit_eq := live_place_pts_tuple_split (GF := GF) pc.env p_node (.own 1)
        [.Int i_val, .Tuple [.Ptr ptr, .Int cap, .Int len]] nodeTupleFields nodeHeadLayout
        (nodeCanonTy_wf pc) (nodeFields_aligned p_node.ptr.thin_pointer.addr hal_node)
      rw [show Ty.Tuple nodeTupleFields nodeHeadLayout none = nodeCanonTy_x86_64 from rfl] at hsplit_eq
      icases hsplit_eq.mp $$ Hpts_back with ⟨%id_m, %off_m, #Hm, _, Hfields, Hgaps⟩
      have hfields_rw : ([∗list] f;v ∈ nodeTupleFields;[Value.Int i_val, Value.Tuple [Value.Ptr ptr, Value.Int cap, Value.Int len]],
            live_place_pts X86_64 pc.env (placeOffset p_node f.fst) (.own 1) v f.snd) ⊢@{IProp GF}
          live_place_pts X86_64 pc.env (placeOffset p_node Size.ZERO) (.own 1) (.Int i_val) (.Int ⟨.Signed, Size.fromBytesConst 4⟩) ∗
          live_place_pts X86_64 pc.env (placeOffset p_node (Size.fromBytesConst 8)) (.own 1)
            (.Tuple [.Ptr ptr, .Int cap, .Int len]) (vecCanonTy X86_64) ∗ emp := by
        unfold nodeTupleFields
        rw [BigSepL2.bigSepL2_cons.to_eq, BigSepL2.bigSepL2_cons.to_eq, BigSepL2.bigSepL2_nil.to_eq]
      ihave Hfields' := hfields_rw $$ Hfields
      icases Hfields' with ⟨Hval_i32, Hvec_pts, _⟩
      ihave Hval_un := live_place_pts_to_uninit pc.env (placeOffset p_node Size.ZERO) (.own 1)
        (.Int i_val) (.Int ⟨.Signed, Size.fromBytesConst 4⟩) $$ Hval_i32
      have hvec_own_eq : (vecHiTyRel (nodeRecHiTyRel (GF := GF) Eff pc) (Size.fromBytesConst 32) ⟨3⟩
            (fun hz => absurd hz (by decide))).ownHiPlace γt
            (nodeChildrenPlace p_node) children v_vec_c ⊣⊢@{IProp GF}
          vecOwnRel (nodeRecHiTyRel (GF := GF) Eff pc) (Size.fromBytesConst 32) ⟨3⟩ γt children v_vec_c ∗
          (vecSemTyInterp_x86_64 pc).ownPlace γt (nodeChildrenPlace p_node) v_vec_c := .rfl
      have hvec_place_own : live_place_pts X86_64 pc.env (nodeChildrenPlace p_node) (.own 1)
            (.Tuple [.Ptr ptr, .Int cap, .Int len]) (vecCanonTy X86_64) ⊢@{IProp GF}
          (vecSemTyInterp_x86_64 pc).ownPlace γt (nodeChildrenPlace p_node) v_vec_c := by
        iintro Hvpts
        icases live_place_pts_extract_val_valid pc.env (nodeChildrenPlace p_node) (.own 1)
            (.Tuple [.Ptr ptr, .Int cap, .Int len]) (vecCanonTy X86_64) $$ Hvpts with ⟨Hvpts, #Hvv⟩
        have hvv_pure : val_valid (GF := GF) X86_64 pc.env (.Tuple [.Ptr ptr, .Int cap, .Int len]) (vecCanonTy X86_64) ⊢
            iprop(⌜SpecInt.inBounds ptr.thin_pointer.addr .Unsigned (Target.ptrSize X86_64) = true⌝) := by
          unfold vecCanonTy val_valid tuple_fields_valid val_valid ptr_valid
          iintro ⟨_, ⟨%hinb, _⟩, _⟩; ipureintro; exact hinb
        icases hvv_pure $$ Hvv with %hinb
        dsimp only [vecSemTyInterp_x86_64, mkPrimSemTyInterp, v_vec_c]
        simp only [LLBCVal.hasOuterLoanList, LLBCVal.hasOuterLoan, Bool.or_self, Bool.false_eq_true, ↓reduceIte]
        rw [show (vecResolvedTy X86_64).ty = vecCanonTy X86_64 from rfl]
        iexists .Tuple [.Ptr ptr, .Int cap, .Int len]
        isplitl [Hvpts]; · iexact Hvpts
        ipureintro
        exact ⟨⟨ptr, cap, len, rfl, rfl, hinb, hhdr.2.2.2.2.2.1, hhdr.2.2.2.1, hhdr.2.2.1⟩,
          .Tuple [.Ptr ptr, .Int cap, .Int len], ptr, cap, len, rfl, rfl, hinb, hhdr.2.2.2.2.2.1, hhdr.2.2.2.1, hhdr.2.2.1⟩
      have hvec_pts_rw : live_place_pts X86_64 pc.env (placeOffset p_node (Size.fromBytesConst 8)) (.own 1)
            (.Tuple [.Ptr ptr, .Int cap, .Int len]) (vecCanonTy X86_64) ⊢@{IProp GF}
          live_place_pts X86_64 pc.env (nodeChildrenPlace p_node) (.own 1)
            (.Tuple [.Ptr ptr, .Int cap, .Int len]) (vecCanonTy X86_64) := .rfl
      ihave Hvec_pts := hvec_pts_rw $$ Hvec_pts
      ihave Hvec_pl := hvec_place_own $$ Hvec_pts
      ihave Hvec_own : vecOwnRel (nodeRecHiTyRel (GF := GF) Eff pc) (Size.fromBytesConst 32) ⟨3⟩ γt
          children v_vec_c $$ [Hrest]
      · unfold vecOwnRel
        simp only [v_vec_c, extractVecFields?_flat, show ((Size.fromBytesConst 32).bytesNat == 0) = false from rfl,
          Bool.false_eq_true, ↓reduceIte]
        by_cases hcap : cap == 0
        · have hrest_t : (if (cap == 0) = true then ⌜children = []⌝ else
              ∃ id allocSz, ⌜VecAllocPure X86_64 (Size.fromBytesConst 32) ⟨3⟩ ptr cap id allocSz⌝ ∗
                alloc_info (T := X86_64) id .Heap ptr.thin_pointer.addr allocSz ⟨3⟩ ∗
                liveSlicePtsUninit (T := X86_64) id ⟨children.length * (Size.fromBytesConst 32).bytesNat⟩ (.own 1)
                  ((cap.toNat - children.length) * (Size.fromBytesConst 32).bytesNat) ∗
                nodeOwnList (Size.fromBytesConst 32) ⟨3⟩ (nodeSemTyInterp_x86_64 pc) γt ptr 0 children) ⊢@{IProp GF}
              ⌜children = []⌝ := by rw [ite_eq_left hcap]
          ihave Hcs := hrest_t $$ Hrest
          icases Hcs with %hcs
          simp only [hcap, ↓reduceIte]
          isplitr; · ipureintro; exact hhdr
          isplitr; · ipureintro; exact hle
          ipureintro; exact hcs
        · have hrest_f : (if (cap == 0) = true then ⌜children = []⌝ else
              ∃ id allocSz, ⌜VecAllocPure X86_64 (Size.fromBytesConst 32) ⟨3⟩ ptr cap id allocSz⌝ ∗
                alloc_info (T := X86_64) id .Heap ptr.thin_pointer.addr allocSz ⟨3⟩ ∗
                liveSlicePtsUninit (T := X86_64) id ⟨children.length * (Size.fromBytesConst 32).bytesNat⟩ (.own 1)
                  ((cap.toNat - children.length) * (Size.fromBytesConst 32).bytesNat) ∗
                nodeOwnList (Size.fromBytesConst 32) ⟨3⟩ (nodeSemTyInterp_x86_64 pc) γt ptr 0 children) ⊢@{IProp GF}
              ∃ id allocSz, ⌜VecAllocPure X86_64 (Size.fromBytesConst 32) ⟨3⟩ ptr cap id allocSz⌝ ∗
                alloc_info (T := X86_64) id .Heap ptr.thin_pointer.addr allocSz ⟨3⟩ ∗
                liveSlicePtsUninit (T := X86_64) id ⟨children.length * (Size.fromBytesConst 32).bytesNat⟩ (.own 1)
                  ((cap.toNat - children.length) * (Size.fromBytesConst 32).bytesNat) ∗
                nodeOwnList (Size.fromBytesConst 32) ⟨3⟩ (nodeSemTyInterp_x86_64 pc) γt ptr 0 children := by
            rw [ite_eq_right hcap]
          ihave Hrest' := hrest_f $$ Hrest
          icases Hrest' with ⟨%id_a, %allocSz, %hal_a, #Hi_a, Hun_a, Hlist_a⟩
          simp only [hcap, Bool.false_eq_true, ↓reduceIte]
          isplitr; · ipureintro; exact hhdr
          isplitr; · ipureintro; exact hle
          iexists id_a, allocSz
          isplitr; · ipureintro; exact hal_a
          isplitr; · iexact Hi_a
          isplitl [Hun_a]
          · dsimp only [nodeRecHiTyRel, nodeHiTyRel_x86_64, nodeHiTyRelWithSem, mkNoSafePtrHiTyRel]
            iexact Hun_a
          rw [show ([∗list] i ↦ c_i ∈ children, iprop(∃ v_i : LLBCVal,
                (nodeRecHiTyRel (GF := GF) Eff pc).ownHiPlace γt (elemPlace ptr (Size.fromBytesConst 32) i) c_i v_i)) =
              ([∗list] i ↦ c_i ∈ children, iprop(∃ v_i : LLBCVal,
                (nodeRecHiTyRel (GF := GF) Eff pc).ownHiPlace γt (elemPlace ptr (Size.fromBytesConst 32) (0 + i)) c_i v_i)) from by
            apply BigSepL.bigSepL_eq; intro i x _; simp]
          iapply nodeOwnList_to_vecElems γt ptr 0 children $$ Hlist_a
      isplitl [Hvec_own Hvec_pl]
      · iapply hvec_own_eq.mpr; iframe Hvec_own Hvec_pl
      isplitr
      · have hfit : (Size.fromBytesConst 8).raw + (Size.fromBytesConst 24).raw ≤ (Size.fromBytesConst 32).raw := by decide
        dsimp only [nodeChildrenPlace]
        iapply (live_place_inbounds_offset p_node (Size.fromBytesConst 32) (Size.fromBytesConst 8)
          (Size.fromBytesConst 24) hfit)
        iexact Hinb_node
      · iintro Hvec_un
        have hun_eq := live_place_pts_uninit_tuple_split (GF := GF) pc.env p_node (.own 1)
          nodeTupleFields nodeHeadLayout (nodeCanonTy_wf pc)
          (nodeFields_aligned p_node.ptr.thin_pointer.addr hal_node)
        rw [show Ty.Tuple nodeTupleFields nodeHeadLayout none = nodeCanonTy_x86_64 from rfl] at hun_eq
        rw [show (nodeRecHiTyRel (GF := GF) Eff pc).deinitPlace p_node =
          live_place_pts_uninit X86_64 pc.env p_node (.own 1) nodeCanonTy_x86_64 from rfl]
        iapply hun_eq.mpr
        iexists id_m, off_m
        isplitr; · iexact Hm
        isplitr [Hgaps]
        · unfold nodeTupleFields
          rw [BigSepL.bigSepL_cons.to_eq, BigSepL.bigSepL_cons.to_eq, BigSepL.bigSepL_nil.to_eq]
          isplitl [Hval_un]; · iexact Hval_un
          isplitl [Hvec_un]; · dsimp only [nodeChildrenPlace] at *; iexact Hvec_un
          itrivial
        · iexact Hgaps
    | _ => simp [extractNodeFields?, hv] at hex

omit [LLBCBaseGS GF] in
private theorem nodeDrop_assign_childrenPtr_uninit
    (hwide : Target.WidePtrWf X86_64) (pc : ProgCtx X86_64)
    (TermPost : TerminationInfo → IProp GF) (tid : ThreadId)
    (exits : BbName → Thread (BasicMem X86_64) → IProp GF)
    (callers : SpecList (StackFrame (BasicMem X86_64))) (fr : StackFrame (BasicMem X86_64))
    (up : SpecList (ThinPointer (BasicProvenance Unit)))
    (blk : BasicBlock) (dst src : LocalName)
    (dst_ptr src_ptr : ThinPointer (BasicProvenance Unit))
    (p_node : MrPlace) (dq_al : DFrac)
    (hblk : fr.func.blocks.get fr.next_block = some blk)
    (hne : (fr.next_stmt == blk.statements.len) = false)
    (hstmt : blk.statements.indexAtM fr.next_stmt =
      .ret (.Assign (.Local dst) (.AddrOf (.Field (.Deref (.Load (.Local src)) nodeCanonTy_x86_64) 1) (.Raw .None))))
    (hfdst : fr.func.locals.get dst = some (.Ptr (.Raw .None))) (hdst : fr.locals.get dst = some dst_ptr)
    (hfsrc : fr.func.locals.get src = some (.Ptr (.Raw .None))) (hsrc : fr.locals.get src = some src_ptr)
    (hwf_raw : (Ty.Ptr (.Raw .None)).Wf X86_64 pc.env.prog)
    (hmeta : p_node.ptr.metadata = none)
    (hinb_ch : SpecInt.inBounds (p_node.ptr.thin_pointer.addr + 8) .Unsigned (Target.ptrSize X86_64) = true) :
    ▷ (live_place_pts_uninit X86_64 pc.env { ptr := dst_ptr.widen none, aligned := true } (.own 1) (.Ptr (.Raw .None)) ∗
        live_place_pts X86_64 pc.env { ptr := src_ptr.widen none, aligned := true } (.own 1) (.Ptr p_node.ptr) (.Ptr (.Raw .None)) ∗
        ptr_inbounds_alive X86_64 p_node.ptr.thin_pointer 8 dq_al ∗
        (live_place_pts X86_64 pc.env { ptr := dst_ptr.widen none, aligned := true } (.own 1)
            (.Ptr (nodeChildrenPlace p_node).ptr) (.Ptr (.Raw .None)) -∗
          live_place_pts X86_64 pc.env { ptr := src_ptr.widen none, aligned := true } (.own 1)
            (.Ptr p_node.ptr) (.Ptr (.Raw .None)) -∗
          ptr_inbounds_alive X86_64 p_node.ptr.thin_pointer 8 dq_al -∗
          cfg_region_wp pc.env TermPost tid exits
            { stack := callers ++ [{ fr with next_stmt := fr.next_stmt + 1 }], state := .Enabled, unwind_payloads := up })) ⊢
      cfg_region_wp pc.env TermPost tid exits { stack := callers ++ [fr], state := .Enabled, unwind_payloads := up } := by
  have hno_raw : (Ty.Ptr (.Raw .None)).hasNoSafePtrs = true := by simp [Ty.hasNoSafePtrs, PtrType.safePointee]
  refine live_wp_assign_place_uninit pc.env TermPost tid exits callers fr up blk (.Local dst)
    (.AddrOf (.Field (.Deref (.Load (.Local src)) nodeCanonTy_x86_64) 1) (.Raw .None)) _ hblk hne hstmt ?_
  iintro ⟨Hdst, Hsrc, Hal, Hk⟩
  ihave Hpl := iwp_evalPlace_local (threadWP pc.env TermPost) NoErrPost tid
    { stack := callers ++ [fr], state := .Enabled, unwind_payloads := up }
    pc.env dst fr (.Ptr (.Raw .None)) dst_ptr (Thread.curFrame_append_singleton callers fr .Enabled up) hfdst hdst $$ []
  · itrivial
  iapply IrisITree.wpi_wand $$ Hpl; iintro %res %hres; subst hres; dsimp only
  apply (iwp_evalValue_addrOf (threadWP pc.env TermPost) NoErrPost tid)
  apply (iwp_evalPlace_field (threadWP pc.env TermPost) NoErrPost tid)
  apply (iwp_evalPlace_deref_raw (threadWP pc.env TermPost) NoErrPost tid)
  iintro ⟨⟨⟨Hdst, Hsrc⟩, Hal⟩, Hk⟩
  ihave Hld := iwp_evalValue_load_local_noSafePtrs_live (threadWP pc.env TermPost) NoErrPost tid
    { stack := callers ++ [fr], state := .Enabled, unwind_payloads := up } pc.env fr src
    (.Ptr (.Raw .None)) src_ptr (.own 1) (.Ptr p_node.ptr)
    (Thread.curFrame_append_singleton callers fr .Enabled up) hfsrc hsrc hwf_raw hno_raw $$ Hsrc
  iapply IrisITree.wpi_wand $$ Hld; iintro %r_src ⟨%hr_src, Hsrc'⟩; subst hr_src; dsimp only
  iexists p_node.ptr, (.Raw .None), (.Sized (Size.fromBytesConst 32) ⟨3⟩), ⟨3⟩
  isplitr; · ipureintro; exact ⟨rfl, rfl, rfl, rfl, by rw [hmeta]; rfl⟩
  iexists nodeTupleFields, nodeHeadLayout, none, Size.fromBytesConst 8, vecCanonTy X86_64,
    (.Sized (Size.fromBytesConst 32) ⟨3⟩), (Size.fromBytesConst 32), (.Sized (Size.fromBytesConst 24) ⟨3⟩), dq_al
  isplitr
  · ipureintro; refine ⟨rfl, by decide, by decide, rfl, rfl, by rw [hmeta]; rfl, by decide, rfl, by decide, ?_⟩
    simpa [Size.fromBytesConst, Size.bytes] using hinb_ch
  isplitl [Hal]; · rw [show (Size.fromBytesConst 8).bytes = (8 : Int) from rfl]; iexact Hal
  iintro Hal'
  have hptr_eq :
      (if !(LayoutStrategy.Sized (Size.fromBytesConst 24) ⟨3⟩).isSized then
          ({ addr := p_node.ptr.thin_pointer.addr + (Size.fromBytesConst 8).bytes, provenance := p_node.ptr.thin_pointer.provenance } : MrThinPtr).widen p_node.ptr.metadata
        else
          ({ addr := p_node.ptr.thin_pointer.addr + (Size.fromBytesConst 8).bytes, provenance := p_node.ptr.thin_pointer.provenance } : MrThinPtr).widen none) =
      (nodeChildrenPlace p_node).ptr := by
    simp [LayoutStrategy.isSized, nodeChildrenPlace, placeOffset, Size.bytes, ThinPointer.widen]
  iexists callers, fr, iprop(emp)
  isplitr
  · ipureintro; refine ⟨rfl, ?_⟩
    have hrun : (pc.env.checkPtrDerefLang
        (if !(LayoutStrategy.Sized (Size.fromBytesConst 24) ⟨3⟩).isSized then
            ({ addr := p_node.ptr.thin_pointer.addr + (Size.fromBytesConst 8).bytes, provenance := p_node.ptr.thin_pointer.provenance } : MrThinPtr).widen p_node.ptr.metadata
          else
            ({ addr := p_node.ptr.thin_pointer.addr + (Size.fromBytesConst 8).bytes, provenance := p_node.ptr.thin_pointer.provenance } : MrThinPtr).widen none)
        (.Raw .None)).run = .ret (.ok ()) := by
      unfold GlobalEnv.checkPtrDerefLang; rfl
    rw [hrun, embedLangStep_ret_ok]; iintro _; iapply IrisITree.wpi_pure; itrivial
  isplitr
  · rw [hptr_eq]; dsimp only [ptr_valid, PtrType.metaKind, PtrType.safePointee]
    have hmk_c := nodeChildrenPlace_meta_eq p_node
    rw [hmk_c]; ipureintro
    exact ⟨by simpa [nodeChildrenPlace, placeOffset, Size.fromBytesConst, Size.bytes, ThinPointer.widen] using hinb_ch, trivial, trivial⟩
  isplitr; · itrivial
  iintro ⟨_, _⟩
  isplitr; · ipureintro; exact ⟨rfl, hwide, hwf_raw⟩
  isplitl [Hdst]; · iexact Hdst
  isplitr
  · rw [hptr_eq]
    have hval_ok : ⊢@{IProp GF} val_valid X86_64 pc.env (.Ptr (nodeChildrenPlace p_node).ptr) (.Ptr (.Raw .None)) := by
      unfold val_valid ptr_valid PtrType.metaKind PtrType.safePointee; dsimp only
      rw [nodeChildrenPlace_meta_eq p_node]; ipureintro
      exact ⟨by simpa [nodeChildrenPlace, placeOffset, Size.fromBytesConst, Size.bytes, ThinPointer.widen] using hinb_ch, trivial, trivial⟩
    iapply hval_ok
  iintro Hdst'; rw [hptr_eq]
  iexists callers, fr; isplitr; · ipureintro; exact ⟨rfl, rfl⟩
  iapply Hk $$ Hdst' Hsrc'
  rw [show (Size.fromBytesConst 8).bytes = (8 : Int) from rfl]
  iexact Hal'

/-- `NaPool γt (↑unsyncN)`-absorbing `LFnSpec` for `core::ptr::drop_in_place::<Node>`
    (explicitly parameterized by receiver place `p_node : MrPlace`), coupled to
    `wpWith (MSpecs γt) ⊤ TermPost (nodeDropItree n) Ψ` and returning
    `(nodeRecHiTyRel pc).deinitPlace p_node ∗ live_place_inbounds X86_64 p_node ⟨32⟩ ∗ Ψ ()`. -/
noncomputable def nodeDropGlueSpec (pc : ProgCtx X86_64)
    (callerPtrTy : PtrType)
    (MSpecs : LLBCThreadId → MagicSpecs GF Eff) (TermPost : TerminationInfo → IProp GF)
    (p_node : MrPlace) (n : Node) (v_node : LLBCVal)
    (Ψ : Unit → IProp GF) : LFnSpec GF where
  Pre γt args := iprop(
    ⌜args = [(.Ptr p_node.ptr, .Ptr callerPtrTy)] ∧
      p_node.ptr.metadata = none ∧ p_node.aligned = true ∧ 0 < p_node.ptr.thin_pointer.addr ∧
      SpecInt.inBounds (p_node.ptr.thin_pointer.addr + 8) .Unsigned (Target.ptrSize X86_64) = true⌝ ∗
    NaPool γt (↑unsyncN) ∗
    (nodeRecHiTyRel (GF := GF) Eff pc).ownHiPlace γt p_node n v_node ∗
    live_place_inbounds X86_64 p_node (Size.fromBytesConst 32) ∗
    wpWith (MSpecs γt) ⊤ TermPost (nodeDropItree n) Ψ)
  Post γt rv := iprop(
    ⌜rv = .Tuple []⌝ ∗
    NaPool γt (↑unsyncN) ∗
    (nodeRecHiTyRel (GF := GF) Eff pc).deinitPlace p_node ∗
    live_place_inbounds X86_64 p_node (Size.fromBytesConst 32) ∗
    Ψ ())

/-- Canonical element-drop spec for `Vec<Node>` children in `nodeDropGlue_loeb_lfn_spec`. -/
noncomputable abbrev nodeChildrenDropElemsSpec (pc : ProgCtx X86_64)
    (MSpecs : LLBCThreadId → MagicSpecs GF Eff) (TermPost : TerminationInfo → IProp GF)
    (p_c : MrPlace) (cs : List ((nodeRecHiTyRel (GF := GF) Eff pc).HiTy)) (mv_v : MrValue) (ptr : MrPtr) (cap _len : Int)
    (aid : AllocId) (allocSz : Size) (Φ : Unit → IProp GF) (capGuard : Prop) : LFnSpec GF where
  Pre γt args := iprop(
    ⌜args = [(.Ptr p_c.ptr, .Ptr (.Raw .None))] ∧ p_c.ptr.metadata = none ∧ capGuard⌝ ∗
    NaPool γt (↑unsyncN) ∗ live_place_pts X86_64 pc.env p_c (.own 1) mv_v (vecSemTyInterp_x86_64 (GF := GF) pc).resolvedTy.ty ∗
    live_place_inbounds X86_64 p_c (Size.fromBytesConst 24) ∗
    (if decide ((Size.fromBytesConst 32).bytesNat ≠ 0 ∧ 0 < cap) then
      alloc_info (T := X86_64) aid .Heap ptr.thin_pointer.addr allocSz ⟨3⟩ ∗
      ([∗list] i ↦ c_i ∈ cs, iprop(∃ v_i : LLBCVal, (nodeRecHiTyRel (GF := GF) Eff pc).ownHiPlace γt (elemPlace ptr (Size.fromBytesConst 32) i) c_i v_i)) ∗
      liveSlicePtsUninit (T := X86_64) aid ⟨cs.length * (Size.fromBytesConst 32).bytesNat⟩ (.own 1) ((cap.toNat - cs.length) * (Size.fromBytesConst 32).bytesNat) ∗
      wpWith (MSpecs γt) ⊤ TermPost (vecDropItree (nodeRecHiTyRel (GF := GF) Eff pc) cs) Φ
    else wpWith (MSpecs γt) ⊤ TermPost (vecDropItree (nodeRecHiTyRel (GF := GF) Eff pc) cs) Φ))
  Post γt rv := iprop(
    ⌜rv = .Tuple []⌝ ∗ NaPool γt (↑unsyncN) ∗
    live_place_pts X86_64 pc.env p_c (.own 1) mv_v (vecSemTyInterp_x86_64 (GF := GF) pc).resolvedTy.ty ∗
    live_place_inbounds X86_64 p_c (Size.fromBytesConst 24) ∗ Φ () ∗
    (if decide ((Size.fromBytesConst 32).bytesNat ≠ 0 ∧ 0 < cap) then
      alloc_info (T := X86_64) aid .Heap ptr.thin_pointer.addr allocSz ⟨3⟩ ∗
      ([∗list] i ∈ List.range cs.length, (nodeRecHiTyRel (GF := GF) Eff pc).deinitPlace (elemPlace ptr (Size.fromBytesConst 32) i)) ∗
      liveSlicePtsUninit (T := X86_64) aid ⟨cs.length * (Size.fromBytesConst 32).bytesNat⟩ (.own 1) ((cap.toNat - cs.length) * (Size.fromBytesConst 32).bytesNat)
    else emp))

/-- **Löb-Inductive MiniRust CFG Recursive `Node::drop_glue` Proof (`nodeDropGlue_loeb_lfn_spec`)**:
    unfolds `Node` into `(val : i32)` uninit + `children : Vec<Node>`, discharges `vecDropFn` over `children`
    using the `StorageLive`-stripped Löb hypothesis `#Hlater`, and recombines `Node::deinitPlace`. -/
theorem nodeDropGlue_loeb_lfn_spec {pc : ProgCtx X86_64}
    (hwide : Target.WidePtrWf X86_64)
    (MSpecs : LLBCThreadId → MagicSpecs GF Eff) (TermPost : TerminationInfo → IProp GF)
    (bufTyOf : Nat → Ty)
    (hbufLay : ∀ c : Nat, 0 < c → (bufTyOf c).layout? X86_64 = some (.Sized ⟨c * 32⟩ ⟨3⟩))
    (nodeDropFn vecDropFn dropElemsFn rawVecDropFn : Function)
    (vecDropName dropElemsName rawVecDropName : FnName)
    (vecDropPtr dropElemsPtr rawVecDropPtr : ThinPointer (BasicProvenance Unit))
    (t_ch c_vec c_el c_raw t_u : LocalName)
    (b0 w_vec b_ret vb0 w_el vb1 w_raw vb_ret : BbName)
    (w_vec_stmts w_el_stmts w_raw_stmts : List MiniRust.Statement)
    (uw_vec uw_el uw_raw : Option BbName)
    (hwf : nodeDropFn.Wf X86_64 pc.env.prog)
    (hargs : nodeDropFn.args = [ln 1]) (hret : nodeDropFn.ret = ln 0) (hstart : nodeDropFn.start = b0)
    (ht_ge : compare (ln 2) t_ch ≠ .gt)
    (ht_nodup : [ln 0, ln 1, t_ch].Nodup)
    (hf0 : nodeDropFn.locals.get (ln 0) = some mrUnitTy)
    (hf1 : nodeDropFn.locals.get (ln 1) = some (.Ptr (.Raw .None)))
    (hf_ch : nodeDropFn.locals.get t_ch = some (.Ptr (.Raw .None)))
    (hbb0 : nodeDropFn.blocks.get b0 = some ⟨
      [.StorageLive t_ch,
       .Assign (.Local t_ch) (.AddrOf (.Field (.Deref (.Load (.Local (ln 1))) nodeCanonTy_x86_64) 1) (.Raw .None))],
      .Call (.Constant (.FnPointer vecDropName) (.Ptr .FnPtr)) nodeDropFn.calling_convention
        [.ByValue (.Load (.Local t_ch))] (.Local (ln 0)) (some w_vec) uw_vec, .Regular⟩)
    (hbbWVec : nodeDropFn.blocks.get w_vec = some ⟨w_vec_stmts, .Goto b_ret, .Regular⟩)
    (hwVec : w_vec_stmts = [] ∨ w_vec_stmts = [.Validate (.Local (ln 0)) false])
    (hbbRet : nodeDropFn.blocks.get b_ret = some ⟨[.StorageDead t_ch], .Return, .Regular⟩)
    (hv_ptr : pc.env.fn_ptrs.get vecDropName = some vecDropPtr)
    (hv_from : (pc.env.fnFromPtr (.Ptr (vecDropPtr.widen none))).run = .ret (.ok vecDropFn))
    (hv_wf : Function.Wf X86_64 vecDropFn pc.env.prog) (hv_vsz : vecDropFn.localsValidSize X86_64 = true)
    (hv_conv : nodeDropFn.calling_convention = vecDropFn.calling_convention)
    (hv_ret : vecDropFn.locals.get vecDropFn.ret = some mrUnitTy)
    (hv_args : vecDropFn.args = [c_vec]) (hv_a0 : vecDropFn.locals.get c_vec = some (.Ptr (.Raw .None)))
    (hvwf : vecDropFn.Wf X86_64 pc.env.prog) (hvargs : vecDropFn.args = [ln 1]) (hvret : vecDropFn.ret = ln 0)
    (hvstart : vecDropFn.start = vb0)
    (hvt_ge : compare (ln 2) t_u ≠ .gt)
    (hvt_nodup : [ln 0, ln 1, t_u].Nodup)
    (hvf0 : vecDropFn.locals.get (ln 0) = some mrUnitTy)
    (hvf1 : vecDropFn.locals.get (ln 1) = some (.Ptr (.Raw .None)))
    (hvf_u : vecDropFn.locals.get t_u = some mrUnitTy)
    (hvbb0 : vecDropFn.blocks.get vb0 = some ⟨[.StorageLive t_u],
      .Call (.Constant (.FnPointer dropElemsName) (.Ptr .FnPtr)) vecDropFn.calling_convention
        [.ByValue (.Load (.Local (ln 1)))] (.Local t_u) (some w_el) uw_el, .Regular⟩)
    (hvbbWEl : vecDropFn.blocks.get w_el = some ⟨w_el_stmts, .Goto vb1, .Regular⟩)
    (hvwEl : w_el_stmts = [] ∨ w_el_stmts = [.Validate (.Local t_u) false])
    (hvbb1 : vecDropFn.blocks.get vb1 = some ⟨[],
      .Call (.Constant (.FnPointer rawVecDropName) (.Ptr .FnPtr)) vecDropFn.calling_convention
        [.InPlace (.Local (ln 1))] (.Local (ln 0)) (some w_raw) uw_raw, .Regular⟩)
    (hvbbWRaw : vecDropFn.blocks.get w_raw = some ⟨w_raw_stmts, .Goto vb_ret, .Regular⟩)
    (hvwRaw : w_raw_stmts = [] ∨ w_raw_stmts = [.Validate (.Local (ln 0)) false])
    (hvbbRet : vecDropFn.blocks.get vb_ret = some ⟨[.StorageDead t_u], .Return, .Regular⟩)
    (hel_ptr : pc.env.fn_ptrs.get dropElemsName = some dropElemsPtr)
    (hel_from : (pc.env.fnFromPtr (.Ptr (dropElemsPtr.widen none))).run = .ret (.ok dropElemsFn))
    (hel_wf : Function.Wf X86_64 dropElemsFn pc.env.prog) (hel_vsz : dropElemsFn.localsValidSize X86_64 = true)
    (hel_conv : vecDropFn.calling_convention = dropElemsFn.calling_convention)
    (hel_ret : dropElemsFn.locals.get dropElemsFn.ret = some mrUnitTy)
    (hel_args : dropElemsFn.args = [c_el]) (hel_a0 : dropElemsFn.locals.get c_el = some (.Ptr (.Raw .None)))
    (hr_ptr : pc.env.fn_ptrs.get rawVecDropName = some rawVecDropPtr)
    (hr_from : (pc.env.fnFromPtr (.Ptr (rawVecDropPtr.widen none))).run = .ret (.ok rawVecDropFn))
    (hr_wf : Function.Wf X86_64 rawVecDropFn pc.env.prog) (hr_vsz : rawVecDropFn.localsValidSize X86_64 = true)
    (hr_conv : vecDropFn.calling_convention = rawVecDropFn.calling_convention)
    (hr_ret : rawVecDropFn.locals.get rawVecDropFn.ret = some mrUnitTy)
    (hr_args : rawVecDropFn.args = [c_raw]) (hr_a0 : rawVecDropFn.locals.get c_raw = some (.Ptr (.Raw .None))) :
    □ (∀ (p_c : MrPlace) (cs : List Node) (mv_v : MrValue) (ptr : MrPtr) (cap len : Int)
        (aid : AllocId) (allocSz : Size) (Φ : Unit → IProp GF),
      (∀ p_el n_el v_el Φ_el,
        lfn_spec pc TermPost nodeDropFn (nodeDropGlueSpec pc (.Raw .None) MSpecs TermPost p_el n_el v_el Φ_el)) -∗
      lfn_spec pc TermPost dropElemsFn
        (nodeChildrenDropElemsSpec pc MSpecs TermPost p_c cs mv_v ptr cap len aid allocSz Φ
          (cap ≠ 0 → VecHeaderPure X86_64 ⟨3⟩ ptr cap len cs.length ∧
            VecAllocPure X86_64 (Size.fromBytesConst 32) ⟨3⟩ ptr cap aid allocSz ∧
            len ≤ cap ∧ 0 < cap ∧ 0 < allocSz.bytesNat))) ∗
    (∀ (p_c : MrPlace) (mv_v : MrValue) (needsDealloc : Bool) (aid : AllocId) (ptr : MrPtr)
        (allocSz : Size) (bufTy : Ty),
      lfn_spec pc TermPost rawVecDropFn
        (rawVecDropSpec pc (Size.fromBytesConst 32) ⟨3⟩ (.Raw .None)
          (vecSemTyInterp_x86_64 (GF := GF) pc).resolvedTy.ty bufTy (Size.fromBytesConst 24)
          p_c mv_v needsDealloc aid ptr allocSz)) ⊢@{IProp GF}
      ∀ (p_node : MrPlace) (n : Node) (v_node : LLBCVal) (Ψ : Unit → IProp GF),
        lfn_spec pc TermPost nodeDropFn (nodeDropGlueSpec pc (.Raw .None) MSpecs TermPost p_node n v_node Ψ) := by
  let Q : IProp GF := iprop(
    ∀ (p_node : MrPlace) (n : Node) (v_node : LLBCVal) (Ψ : Unit → IProp GF),
      lfn_spec pc TermPost nodeDropFn (nodeDropGlueSpec pc (.Raw .None) MSpecs TermPost p_node n v_node Ψ))
  have hcompat_raw : checkAbiCompatibility (.Ptr (.Raw .None)) (.Ptr (.Raw .None)) = .ret true :=
    checkAbiCompatibility_thin_ptr_refl (.Raw .None) rfl
  have hlay_raw : (Ty.Ptr (.Raw .None)).layout? X86_64 = some (.Sized (Target.ptrSize X86_64) (Target.ptrAlign X86_64)) := rfl
  have hwf0 : mrUnitTy.Wf X86_64 pc.env.prog := (Function.wf_locals_get hwf hf0).1
  have hwf1 : (Ty.Ptr (.Raw .None)).Wf X86_64 pc.env.prog := (Function.wf_locals_get hwf hf1).1
  have hwf_ch : (Ty.Ptr (.Raw .None)).Wf X86_64 pc.env.prog := (Function.wf_locals_get hwf hf_ch).1
  have hno_u : mrUnitTy.hasNoSafePtrs = true := ty_hasNoSafePtrs_unit
  have hno_raw : (Ty.Ptr (.Raw .None)).hasNoSafePtrs = true := by simp [Ty.hasNoSafePtrs, PtrType.safePointee]
  have hsz_raw := ty_wf_layout_sized_validSize X86_64 pc.env.prog (.Ptr (.Raw .None))
    (Target.ptrSize X86_64) (Target.ptrAlign X86_64) hwf_ch hlay_raw
  have hne01 : ln 0 ≠ ln 1 := by decide
  have hne0c := vecDrop_nodup_get_ne ht_nodup 0 2 (by simp) (by simp) (by decide)
  have hne1c := vecDrop_nodup_get_ne ht_nodup 1 2 (by simp) (by simp) (by decide)
  iintro ⟨#HdropElems, #HrawSpec⟩
  iapply (Iris.BI.loeb_wand_intuitionistically (P := Q))
  imodintro
  iintro #Hlater %p_node %n %v_node %Ψ
  let P_ctx : IProp GF := iprop(
    □ (∀ (p_c : MrPlace) (cs : List Node) (mv_v : MrValue) (ptr : MrPtr) (cap len : Int)
        (aid : AllocId) (allocSz : Size) (Φ : Unit → IProp GF),
      Q -∗
      lfn_spec pc TermPost dropElemsFn
        (nodeChildrenDropElemsSpec pc MSpecs TermPost p_c cs mv_v ptr cap len aid allocSz Φ
          (cap ≠ 0 → VecHeaderPure X86_64 ⟨3⟩ ptr cap len cs.length ∧
            VecAllocPure X86_64 (Size.fromBytesConst 32) ⟨3⟩ ptr cap aid allocSz ∧
            len ≤ cap ∧ 0 < cap ∧ 0 < allocSz.bytesNat))) ∗
    (∀ (p_c : MrPlace) (mv_v : MrValue) (needsDealloc : Bool) (aid : AllocId) (ptr : MrPtr)
        (allocSz : Size) (bufTy : Ty),
      lfn_spec pc TermPost rawVecDropFn
        (rawVecDropSpec pc (Size.fromBytesConst 32) ⟨3⟩ (.Raw .None)
          (vecSemTyInterp_x86_64 (GF := GF) pc).resolvedTy.ty bufTy (Size.fromBytesConst 24)
          p_c mv_v needsDealloc aid ptr allocSz)) ∗
    ▷ Q)
  iapply (vecDrop_enter_lfn_1 pc TermPost nodeDropFn _ P_ctx b0 mrUnitTy (.Ptr (.Raw .None)) ⟨0⟩
    (Target.ptrSize X86_64) ⟨0⟩ (Target.ptrAlign X86_64) hargs hret hstart hf0 hf1 rfl hlay_raw)
  · intro γt F tid callers caller_fr nb ub caller_ret_ptr up fr_locals ret_ptr p1 id0 id1 v1 ty1
      hlive hprov0 hprov1
    iunfold nodeDropGlueSpec
    iintro ⟨#Hboth, ⟨%⟨harg, hpv_meta, hpv_al, hpv_nz, hinb_ch⟩, Hpool_u, Hhi_n, #Hinb_n, Hwp⟩,
      Hpool, Htok0, Hun0, Htok1, Hp1, Hdst, Hcont⟩
    icases Hboth with ⟨#HdropElems, #HrawSpec, #Hlater⟩
    injection harg with hv1 _; injection hv1 with hv1_eq hty1_eq; subst hv1_eq; subst hty1_eq
    rcases n with ⟨val, children⟩
    have hwp_eq : nodeDropItree (Eff := Eff) (.mk val children) =
        vecDropItree (Eff := Eff) (nodeRecHiTyRel (GF := GF) Eff pc) children :=
      (vecDropItree_nodeRecHiTyRel Eff children).symm
    have hwp_cast : wpWith (MSpecs γt) ⊤ TermPost (nodeDropItree (.mk val children)) Ψ ⊢@{IProp GF}
        wpWith (MSpecs γt) ⊤ TermPost (vecDropItree (Eff := Eff) (nodeRecHiTyRel (GF := GF) Eff pc) children) Ψ := by
      rw [hwp_eq]
    ihave Hwp := hwp_cast $$ Hwp
    icases (nodeOwnHiPlace_unpack_for_drop γt p_node (.mk val children) v_node) $$ [Hhi_n] with
      ⟨%ptr, %cap, %len, %v_vec, %dq_al, %⟨_, _⟩, Hal8, Hfinish⟩
    · iframe Hhi_n Hinb_n
    std_sl_hl hlive pt_ch id_ch hprov_ch Htok_ch Hun_ch at t_ch with hbb0, hf_ch, hsz_raw
    -- Notice `std_sl_hl` ran `inext`, so `#Hlater : ▷ Q` in the persistent context now has NO `▷` (`#Hlater : Q`)!!
    iapply (nodeDrop_assign_childrenPtr_uninit hwide pc TermPost tid (fun _ _ => iprop(False))
      (callers ++ [caller_fr]) _ up _ t_ch (ln 1) pt_ch p1 p_node dq_al)
    { exact hbb0 }; { rfl }; { rfl }; { exact hf_ch }; { exact hlive.get (by live_mem) }
    { exact hf1 }; { exact hlive.get (by live_mem) }; { exact hwf_ch }; { exact hpv_meta }; { exact hinb_ch }
    inext; isplitl [Hun_ch]; { iexact Hun_ch }; isplitl [Hp1]; { iexact Hp1 }; isplitl [Hal8]; { iexact Hal8 }
    iintro Hpt_ch Hp1 Hal8
    ihave ⟨Hvec_own, #Hinb_ch, Hde_back⟩ := Hfinish $$ Hal8
    let p_ch : MrPlace := nodeChildrenPlace p_node
    have hch_meta : p_ch.ptr.metadata = none := nodeChildrenPlace_meta_eq p_node
    have hch_nz : p_ch.ptr.thin_pointer.addr ≠ 0 := by
      simp only [p_ch, nodeChildrenPlace, placeOffset_addr, Size.bytes, Size.fromBytesConst]
      change p_node.ptr.thin_pointer.addr + (8 : Int) ≠ 0
      dsimp only [Address] at hpv_nz ⊢
      omega
    have hch_al : p_ch.aligned = true := by simp [p_ch, nodeChildrenPlace, placeOffset, hpv_al]
    let children' : List ((nodeRecHiTyRel (GF := GF) Eff pc).HiTy) := children
    have h_inst_el : (Q ∗
        □ (∀ (p_c : MrPlace) (cs : List Node) (mv_v : MrValue) (ptr : MrPtr) (cap len : Int)
            (aid : AllocId) (allocSz : Size) (Φ : Unit → IProp GF),
          Q -∗
          lfn_spec pc TermPost dropElemsFn
            (nodeChildrenDropElemsSpec pc MSpecs TermPost p_c cs mv_v ptr cap len aid allocSz Φ
              (cap ≠ 0 → VecHeaderPure X86_64 ⟨3⟩ ptr cap len cs.length ∧
                VecAllocPure X86_64 (Size.fromBytesConst 32) ⟨3⟩ ptr cap aid allocSz ∧
                len ≤ cap ∧ 0 < cap ∧ 0 < allocSz.bytesNat)))) ⊢@{IProp GF}
        ∀ (mv_v : MrValue) (ptr : MrPtr) (cap len : Int) (aid : AllocId) (allocSz : Size),
          lfn_spec pc TermPost dropElemsFn
            { Pre := fun γt args => iprop(
                ⌜args = [(.Ptr p_ch.ptr, .Ptr (.Raw .None))] ∧ p_ch.ptr.metadata = none ∧
                  ((Size.fromBytesConst 32).bytesNat ≠ 0 → cap ≠ 0 →
                    VecHeaderPure X86_64 ⟨3⟩ ptr cap len children'.length ∧
                    VecAllocPure X86_64 (Size.fromBytesConst 32) ⟨3⟩ ptr cap aid allocSz ∧ len ≤ cap ∧ 0 < cap ∧ 0 < allocSz.bytesNat)⌝ ∗
                NaPool γt (↑unsyncN) ∗ live_place_pts X86_64 pc.env p_ch (.own 1) mv_v (vecSemTyInterp_x86_64 (GF := GF) pc).resolvedTy.ty ∗
                live_place_inbounds X86_64 p_ch (Size.fromBytesConst 24) ∗
                (if decide ((Size.fromBytesConst 32).bytesNat ≠ 0 ∧ 0 < cap) then
                  alloc_info (T := X86_64) aid .Heap ptr.thin_pointer.addr allocSz ⟨3⟩ ∗
                  ([∗list] i ↦ c_i ∈ children', iprop(∃ v_i : LLBCVal, (nodeRecHiTyRel (GF := GF) Eff pc).ownHiPlace γt (elemPlace ptr (Size.fromBytesConst 32) i) c_i v_i)) ∗
                  liveSlicePtsUninit (T := X86_64) aid ⟨children'.length * (Size.fromBytesConst 32).bytesNat⟩ (.own 1) ((cap.toNat - children'.length) * (Size.fromBytesConst 32).bytesNat) ∗
                  wpWith (MSpecs γt) ⊤ TermPost (vecDropItree (nodeRecHiTyRel (GF := GF) Eff pc) children') Ψ
                else wpWith (MSpecs γt) ⊤ TermPost (vecDropItree (nodeRecHiTyRel (GF := GF) Eff pc) children') Ψ))
              Post := fun γt rv => iprop(
                ⌜rv = .Tuple []⌝ ∗ NaPool γt (↑unsyncN) ∗
                live_place_pts X86_64 pc.env p_ch (.own 1) mv_v (vecSemTyInterp_x86_64 (GF := GF) pc).resolvedTy.ty ∗
                live_place_inbounds X86_64 p_ch (Size.fromBytesConst 24) ∗ Ψ () ∗
                (if decide ((Size.fromBytesConst 32).bytesNat ≠ 0 ∧ 0 < cap) then
                  alloc_info (T := X86_64) aid .Heap ptr.thin_pointer.addr allocSz ⟨3⟩ ∗
                  ([∗list] i ∈ List.range children'.length, (nodeRecHiTyRel (GF := GF) Eff pc).deinitPlace (elemPlace ptr (Size.fromBytesConst 32) i)) ∗
                  liveSlicePtsUninit (T := X86_64) aid ⟨children'.length * (Size.fromBytesConst 32).bytesNat⟩ (.own 1) ((cap.toNat - children'.length) * (Size.fromBytesConst 32).bytesNat)
                else emp)) } := by
      iintro ⟨#Hq, #Hde⟩ %mv %ptr' %cap' %len' %aid %allocSz
      iapply (lfn_spec_mono pc TermPost dropElemsFn
        (nodeChildrenDropElemsSpec pc MSpecs TermPost p_ch children' mv ptr' cap' len' aid allocSz Ψ
          (cap' ≠ 0 → VecHeaderPure X86_64 ⟨3⟩ ptr' cap' len' children'.length ∧
            VecAllocPure X86_64 (Size.fromBytesConst 32) ⟨3⟩ ptr' cap' aid allocSz ∧ len' ≤ cap' ∧ 0 < cap' ∧ 0 < allocSz.bytesNat))
        _ ?_ ?_)
      · intro γt' args'; iintro ⟨%⟨ha, hm, hc⟩, Hrest⟩
        isplitr; · ipureintro; exact ⟨ha, hm, fun hcap => hc (by decide) hcap⟩
        iexact Hrest
      · intro _ _; exact .rfl
      · rw [show @List.length ((nodeRecHiTyRel (GF := GF) Eff pc).HiTy) children' = children.length from rfl]
        dsimp only [children']
        iapply Hde $$ %p_ch %children %mv %ptr' %cap' %len' %aid %allocSz %Ψ Hq
    ihave #HdropElems_ch := h_inst_el $$ [Hlater HdropElems]
    · iframe Hlater HdropElems
    have h_raw_ch : (∀ (p_c : MrPlace) (mv_v : MrValue) (needsDealloc : Bool) (aid : AllocId) (ptr : MrPtr) (allocSz : Size) (bufTy : Ty),
        lfn_spec pc TermPost rawVecDropFn (rawVecDropSpec pc (Size.fromBytesConst 32) ⟨3⟩ (.Raw .None)
          (vecSemTyInterp_x86_64 (GF := GF) pc).resolvedTy.ty bufTy (Size.fromBytesConst 24) p_c mv_v needsDealloc aid ptr allocSz)) ⊢@{IProp GF}
        ∀ (mv_v : MrValue) (needsDealloc : Bool) (aid : AllocId) (ptr : MrPtr) (allocSz : Size) (bufTy : Ty),
          lfn_spec pc TermPost rawVecDropFn (rawVecDropSpec pc (Size.fromBytesConst 32) ⟨3⟩ (.Raw .None)
            (vecSemTyInterp_x86_64 (GF := GF) pc).resolvedTy.ty bufTy (Size.fromBytesConst 24) p_ch mv_v needsDealloc aid ptr allocSz) := by
      iintro #Hrw %mv %nd %aid %ptr' %allocSz %bufTy; iexact Hrw
    ihave #HrawSpec_ch := h_raw_ch $$ HrawSpec
    have h_vec_spec := vecDropGlue_elemLoop_lfn_spec (pc := pc) hwide (nodeRecHiTyRel (GF := GF) Eff pc)
      (Size.fromBytesConst 32) ⟨3⟩ rfl (fun _ => .rfl) (vecSemTyInterp_x86_64 (GF := GF) pc) (vecSemBridge_x86_64 pc)
      rfl (fun hz => absurd hz (by decide)) (.Raw .None) (Size.fromBytesConst 24) bufTyOf
      (fun c hc => by simpa [Size.fromBytesConst, Size.bytesNat] using hbufLay c hc)
      MSpecs TermPost p_ch children' v_vec Ψ
      vecDropFn dropElemsFn rawVecDropFn dropElemsName rawVecDropName dropElemsPtr rawVecDropPtr
      c_el c_raw t_u vb0 w_el vb1 w_raw vb_ret w_el_stmts w_raw_stmts uw_el uw_raw
      rfl hvwf hvargs hvret hvstart hvt_ge hvt_nodup hvf0 hvf1 hvf_u
      hvbb0 hvbbWEl hvwEl hvbb1 hvbbWRaw hvwRaw hvbbRet
      hel_ptr hel_from hel_wf hel_vsz hel_conv hel_ret hel_args hel_a0
      hr_ptr hr_from hr_wf hr_vsz hr_conv hr_ret hr_args hr_a0
      (fun tid' _ => by
        iintro H; rw [show (pc.env.checkValueDerefLang (.Ptr p_ch.ptr) (.Ptr (.Raw .None))).run = .ret (.ok ()) by
          unfold GlobalEnv.checkValueDerefLang GlobalEnv.checkPtrDerefLang; rfl]
        rw [embedLangStep_ret_ok]; iapply wpi_pure; iexact H)
    ihave #HvecDropSpec := h_vec_spec $$ [HdropElems_ch HrawSpec_ch]
    · isplitr
      · iexact HdropElems_ch
      · iexact HrawSpec_ch
    ihave #HvecDropLive := lfn_spec_to_live_fn_spec pc TermPost vecDropFn _ γt F $$ HvecDropSpec
    iapply (vecDrop_call_1_byVal_ptr hwide pc.env TermPost tid (fun _ _ => iprop(False))
      (callers ++ [caller_fr]) _ up _ vecDropName (.Ptr .FnPtr) nodeDropFn.calling_convention
      t_ch (ln 0) w_vec uw_vec vecDropFn vecDropPtr pt_ch ret_ptr (.Ptr (.Raw .None)) (.Ptr (.Raw .None))
      mrUnitTy c_vec (.Ptr p_ch.ptr) (emp : IProp GF)
      iprop(NaPool γt (↑unsyncN) ∗
        (vecHiTyRel (nodeRecHiTyRel (GF := GF) Eff pc) (Size.fromBytesConst 32) ⟨3⟩
          (fun hz => absurd hz (by decide))).ownHiPlace γt p_ch children v_vec ∗
        live_place_inbounds X86_64 p_ch (Size.fromBytesConst 24) ∗
        wpWith (MSpecs γt) ⊤ TermPost (vecDropItree (nodeRecHiTyRel (GF := GF) Eff pc) children) Ψ ∗ NaPool γt F)
      (fun args => iprop((vecDropGlueSpec (nodeRecHiTyRel (GF := GF) Eff pc) (Size.fromBytesConst 32) ⟨3⟩
        (vecSemTyInterp_x86_64 (GF := GF) pc) (vecSemBridge_x86_64 pc) (fun hz => absurd hz (by decide))
        (.Raw .None) (Size.fromBytesConst 24) MSpecs TermPost p_ch children v_vec Ψ).Pre γt args ∗ NaPool γt F))
      (fun rv => iprop((vecDropGlueSpec (nodeRecHiTyRel (GF := GF) Eff pc) (Size.fromBytesConst 32) ⟨3⟩
        (vecSemTyInterp_x86_64 (GF := GF) pc) (vecSemBridge_x86_64 pc) (fun hz => absurd hz (by decide))
        (.Raw .None) (Size.fromBytesConst 24) MSpecs TermPost p_ch children v_vec Ψ).Post γt rv ∗ NaPool γt F)))
    { exact hbb0 }; { rfl }; { rfl }; { exact hf_ch }; { exact hlive.get (by live_mem) }; { exact hwf_ch }
    { iintro H; rw [show (pc.env.checkValueDerefLang (.Ptr p_ch.ptr) (.Ptr (.Raw .None))).run = .ret (.ok ()) by
        unfold GlobalEnv.checkValueDerefLang GlobalEnv.checkPtrDerefLang; rfl]
      rw [embedLangStep_ret_ok]; iapply IrisITree.wpi_pure; iexact H }
    { exact hf0 }; { exact hlive.get (by live_mem) }
    { exact hv_ptr }; { exact hv_from }; { exact hv_wf }; { exact hv_vsz }; { exact hv_conv }
    { exact hv_ret }; { exact std_abi_self_unit }; { exact hv_args }; { exact hv_a0 }; { exact hcompat_raw }
    { have hvec_own_rw :
          (vecHiTyRel (nodeRecHiTyRel (GF := GF) Eff pc) (Size.fromBytesConst 32) ⟨3⟩
            (fun hz => absurd hz (by decide))).ownHiPlace γt p_ch children v_vec =
          (vecHiTyRelWithSem (nodeRecHiTyRel (GF := GF) Eff pc) (Size.fromBytesConst 32) ⟨3⟩
            (vecSemTyInterp_x86_64 (GF := GF) pc) (vecSemBridge_x86_64 pc)
            (fun hz => absurd hz (by decide))).ownHiPlace γt p_ch children v_vec := rfl
      iintro ⟨⟨Hu, Hvc, #Hi, Hwp', HF⟩, _⟩; iunfold vecDropGlueSpec
      isplitl [Hu Hvc Hwp']
      · isplitr; · ipureintro; exact ⟨rfl, hch_meta, hch_al, hch_nz⟩
        rw [← hvec_own_rw]
        iframe Hu Hvc Hi Hwp'
      · iexact HF }
    inext; isplitl [Hun0]; { iexact Hun0 }; isplitl [Hpt_ch]; { iexact Hpt_ch }
    isplitl []; · itrivial
    isplitl [Hpool_u Hvec_own Hwp Hpool]; { iframe Hpool_u Hvec_own Hinb_ch Hwp Hpool }
    isplitr; · iexact HvecDropLive
    iintro %rv_v ⟨Hpost_v, Hpool⟩ _ Hp0 Hpt_ch
    iunfold vecDropGlueSpec at Hpost_v
    icases Hpost_v with ⟨%hrv_v, Hpool_u, Hvec_un, _, Hψ⟩
    subst hrv_v; dsimp only [StackFrame.jumpToBlock]
    have hde_vec_rw : (vecHiTyRelWithSem (nodeRecHiTyRel (GF := GF) Eff pc) (Size.fromBytesConst 32) ⟨3⟩
        (vecSemTyInterp_x86_64 (GF := GF) pc) (vecSemBridge_x86_64 pc)
        (fun hz => absurd hz (by decide))).deinitPlace p_ch ⊢@{IProp GF}
        live_place_pts_uninit X86_64 pc.env (nodeChildrenPlace p_node) (.own 1) (vecCanonTy X86_64) := .rfl
    ihave Hvec_un := hde_vec_rw $$ Hvec_un
    ihave Hnode_deinit := Hde_back $$ Hvec_un
    iapply (vecDrop_step_opt_validate_goto hwide pc.env TermPost tid (fun _ _ => iprop(False))
      (callers ++ [caller_fr]) nodeDropFn _ (.BackToCaller (some nb) ub caller_ret_ptr)
      up w_vec b_ret w_vec_stmts (ln 0) mrUnitTy ret_ptr (.Tuple []))
    { exact hbbWVec }; { exact hwVec }; { exact hf0 }; { exact hlive.get (by live_mem) }
    { exact hwf0 }; { exact hno_u }
    inext; isplitl [Hp0]; { iexact Hp0 }; iintro Hp0
    std_sd_hb hlive Htok_ch Hpt_ch at t_ch with hbbRet, hf_ch
    have hperm_ret := hlive.perm_ret (ret := ln 0) (ptr := ret_ptr) [(ln 1, p1)] (by live_mem) (by
      rw [std_removeLocal_cons_eq, std_removeLocal_cons_ne hne01.symm, std_removeLocal_nil])
    rw [← hret] at hperm_ret
    iapply (live_wp_return_fn_live hwide pc.env TermPost tid (fun _ _ => iprop(False)) caller_fr _ callers up _
      nb ub caller_ret_ptr ret_ptr mrUnitTy (.Tuple []) id0 ⟨0⟩ ⟨0⟩ [(ln 1, p1)]
      (nodeDropGlueSpec pc (.Raw .None) MSpecs TermPost p_node (.mk val children) v_node Ψ |>.Post γt))
    { exact hbbRet }; { rfl }; { rfl }; { rfl }; { rw [hret]; exact hf0 }; { rw [hret]; exact hlive.get (by live_mem) }
    { exact hperm_ret }; { exact hprov0 }; { rfl }; { exact hwf0 }; { exact hno_u }
    isplitl [Htok0]; { iexact Htok0 }; isplitl [Hp0]; { iexact Hp0 }
    isplitl [Hdst]; { iexact Hdst }
    isplitl [Hcont Hpool]
    · iintro %rv %cth %hjmp Hpost Hpts_c; iunfold nodeDropGlueSpec at Hpost
      iapply Hcont $$ %rv %cth [] Hpost Hpool Hpts_c
      ipureintro; exact hjmp
    isplitr [Hpool_u Hnode_deinit Hψ]
    · dsimp only [listSep]
      isplitl [Htok1 Hp1]
      · iapply (live_local_slot_res_of_pts pc.env nodeDropFn (ln 1) p1 id1
          (Target.ptrSize X86_64) (Target.ptrAlign X86_64) (.Ptr p_node.ptr) (.Ptr (.Raw .None))
          hf1 hlay_raw hprov1)
        iframe Htok1 Hp1
      · iempintro
    · iunfold nodeDropGlueSpec; isplitr; · { ipureintro; rfl }
      iframe Hpool_u Hnode_deinit Hinb_n Hψ
  · imodintro; dsimp only [P_ctx]; iframe HdropElems HrawSpec Hlater

end NodeDropGlueSpecs

/-! ## Section 4: Silent Kernel Sanity Canaries -/

section VecDropSanityCanaries

private theorem canary_rawVecDropSpec_ref {T : Type} [Target T] {GF : BundledGFunctors} {hlc : HasLC}
    [InvGS_gen hlc GF] [BasicMemGS T GF] [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF]
    [LLBCBaseGS GF] {pc : ProgCtx T} :
    ∀ (elemSz : Size) (elemAl : Align) (callerPtrTy : PtrType) (rawTy bufTy : Ty) (rawSize : Size)
      (p_v : MrPlace) (mv_raw : MrValue) (needsDealloc : Bool) (aid : AllocId) (ptr : MrPtr) (allocSz : Size),
      let _ := rawVecDropSpec (GF := GF) pc elemSz elemAl callerPtrTy rawTy bufTy rawSize p_v mv_raw needsDealloc aid ptr allocSz
      True := fun _ _ _ _ _ _ _ _ _ _ _ _ => trivial

private theorem canary_vecDropGlue_pureDrop_mono {T : Type} [Target T] {GF : BundledGFunctors} {hlc : HasLC}
    [InvGS_gen hlc GF] [BasicMemGS T GF] [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF]
    [LLBCBaseGS GF] {Eff : _root_.ITree.Effect.{0}} {pc : ProgCtx T}
    (H_T : HiTyRel T GF Eff pc) (elemSz : Size) (elemAl : Align)
    (vecSem : SemTyInterp T GF pc) (br : VecSemBridge pc vecSem)
    (hZst : elemSz.bytesNat = 0 → VecZstShareSpec H_T)
    (callerPtrTy : PtrType) (vecSize : Size)
    (MSpecs : LLBCThreadId → MagicSpecs GF Eff) (TermPost : TerminationInfo → IProp GF)
    (func : Function) (p_v : MrPlace) (xs : List H_T.HiTy) (v_vec : LLBCVal)
    (Ψ₁ Ψ₂ : Unit → IProp GF)
    (hback : Ψ₂ () ⊢@{IProp GF} Ψ₁ ()) (hfwd : Ψ₁ () ⊢@{IProp GF} Ψ₂ ()) :
    lfn_spec pc TermPost func (vecDropGlueSpec H_T elemSz elemAl vecSem br hZst callerPtrTy vecSize MSpecs TermPost p_v xs v_vec Ψ₁)
      ⊢@{IProp GF}
    lfn_spec pc TermPost func (vecDropGlueSpec H_T elemSz elemAl vecSem br hZst callerPtrTy vecSize MSpecs TermPost p_v xs v_vec Ψ₂) :=
  vecDropGlueSpec_mono H_T elemSz elemAl vecSem br hZst callerPtrTy vecSize MSpecs TermPost func p_v xs v_vec Ψ₁ Ψ₂ hback hfwd

private theorem canary_nodeDropGlue_itree_eq {GF : BundledGFunctors} {hlc : HasLC}
    [InvGS_gen hlc GF] [BasicMemGS X86_64 GF] [LLBCBaseGS GF]
    {Eff : _root_.ITree.Effect.{0}} {pc : ProgCtx X86_64}
    (val : _root_.Aeneas.Std.I32) (children : List Node) :
    nodeDropItree (Eff := Eff) (.mk val children) =
      vecDropItree (Eff := Eff) (nodeRecHiTyRel (GF := GF) Eff pc) children :=
  (vecDropItree_nodeRecHiTyRel (GF := GF) Eff children).symm

end VecDropSanityCanaries

end Aeneas.Stdlib

