/-
Copyright (c) 2026 MiniRust Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: MiniRust Contributors
-/

import Proofs.LLBC.Showcases.BorrowsAndLoopsOps

set_option autoImplicit false
set_option relaxedAutoImplicit false

local stepindex Nat

/-!
# Structured LLBC AST Verification: Reborrowing Loop & Enum Matching (`borrows.llbc`)

Verifies `mut_reborrow_loop` (`fd 5`, `mfn 5`) and `unwrap_or` (`fd 6`, `mfn 6`)
**100% at the structured LLBC AST level** (`LAstWP` via `Proofs.LLBC.AstWP` and
`Proofs.LLBC.AstTactics`), with zero raw CFG basic-block stepping.
-/

namespace LLBC.Showcases.BorrowsAndLoops

open _root_.Iris _root_.Iris.Std _root_.Iris.Algebra _root_.Iris.BI _root_.Iris.ProofMode
open _root_.IrisITree
open _root_.Specr _root_.MiniRust _root_.MiniRust.Poly _root_.MiniRust.Iris _root_.LLBC.Poly
open LLBC LLBC.IrisExt

section CtrlHelpers

theorem borrows_sameRuntime_of_locals_eq {hlc : HasLC} {GF : BundledGFunctors}
    [InvGS_gen hlc GF] [BasicMemGS X86_64 GF] [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF] [LLBCBaseGS GF]
    {pc0 : ProgCtx X86_64} {ctx : AstFunCtx X86_64 GF pc0 SemCtx.empty} {ci : AstCallerInfo X86_64 ctx}
    {s₁ s₂ : List MiniRust.LLBC.Statement}
    (st₁ : AstState X86_64 ctx ci s₁) (st₂ : AstState X86_64 ctx ci s₂)
    {fr₁ fr₂ : StackFrame (BasicMem X86_64)}
    (h₁ : st₁.th = { stack := (ci.callers ++ [ci.caller_fr]) ++ [fr₁], state := .Enabled, unwind_payloads := ci.up })
    (h₂ : st₂.th = { stack := (ci.callers ++ [ci.caller_fr]) ++ [fr₂], state := .Enabled, unwind_payloads := ci.up })
    (hlocs : fr₂.locals = fr₁.locals) :
    Thread.SameRuntime st₁.th st₂.th := by
  rcases st₁.exists_frame with ⟨fr₁', h₁', hfn₁, hspa₁, hex₁, _⟩
  rcases st₂.exists_frame with ⟨fr₂', h₂', hfn₂, hspa₂, hex₂, _⟩
  have heq₁ : fr₁' = fr₁ := by
    have := congrArg (fun th : Thread (BasicMem X86_64) => th.stack.reverse) (h₁'.symm.trans h₁)
    simp only [List.reverse_append, List.reverse_singleton, List.singleton_append, List.cons.injEq] at this
    exact this.1
  have heq₂ : fr₂' = fr₂ := by
    have := congrArg (fun th : Thread (BasicMem X86_64) => th.stack.reverse) (h₂'.symm.trans h₂)
    simp only [List.reverse_append, List.reverse_singleton, List.singleton_append, List.cons.injEq] at this
    exact this.1
  subst heq₁ heq₂
  exact ⟨ci.callers ++ [ci.caller_fr], fr₁', fr₂', ci.up, h₁, h₂,
    hfn₂.trans hfn₁.symm, hlocs, hspa₂.trans hspa₁.symm, hex₂.trans hex₁.symm⟩

theorem borrows_sameRuntime_trans {th₁ th₂ th₃ : Thread (BasicMem X86_64)}
    (h₁₂ : Thread.SameRuntime th₁ th₂) (h₂₃ : Thread.SameRuntime th₂ th₃) :
    Thread.SameRuntime th₁ th₃ := by
  rcases h₁₂ with ⟨c1, f1, f2, u1, ht1, ht2, hfn12, hloc12, hspa12, hex12⟩
  rcases h₂₃ with ⟨c2, f2', f3, u2, ht2', ht3, hfn23, hloc23, hspa23, hex23⟩
  have hst := ht2.symm.trans ht2'
  have hrev := congrArg (fun th : Thread (BasicMem X86_64) => th.stack.reverse) hst
  simp only [List.reverse_append, List.reverse_singleton, List.singleton_append, List.cons.injEq] at hrev
  have hf2 : f2 = f2' := hrev.1
  have hc1 : c1 = c2 := by
    have := congrArg List.reverse hrev.2; simpa using this
  have hu : u1 = u2 := (Thread.mk.inj hst).2.2
  subst hf2 hc1 hu
  exact ⟨c1, f1, f3, u1, ht1, ht3, hfn23.trans hfn12, hloc23.trans hloc12, hspa23.trans hspa12, hex23.trans hex12⟩

private theorem borrows_monoProg_fun7_ctrl :
    borrowsMonoProg.functions.get ⟨mkName 7⟩ = some addOverflowMfn := by cbv

private theorem borrows_monoProg_fun10_ctrl :
    borrowsMonoProg.functions.get ⟨mkName 10⟩ = some subOverflowMfn := by cbv

private theorem borrows_callAbi_fun10_not_C_ctrl (g : MiniRust.LLBC.GenericArgs) :
    checkCallRegularAbi borrowsCrate { kind := .Fun 10, generics := g } .C = false := by
  cbv

private theorem borrows_callAbi_fun12_not_C_ctrl (g : MiniRust.LLBC.GenericArgs) :
    checkCallRegularAbi borrowsCrate { kind := .Fun 12, generics := g } .C = false := by
  cbv

/-- Generic `LAstWP` step for `_dst := Discriminant(_src)` on `Maybe<u64>`. -/
theorem borrows_step_discr_maybeU64 {hlc : HasLC} {GF : BundledGFunctors}
    [InvGS_gen hlc GF] [BasicMemGS X86_64 GF] [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF] [LLBCBaseGS GF]
    {pc : ProgCtx X86_64} {sem : SemCtx X86_64 GF pc}
    {ctx : AstFunCtx X86_64 GF pc sem} {ci : AstCallerInfo X86_64 ctx}
    {TermPost : TerminationInfo → IProp GF} {F : CoPset}
    {rest : List MiniRust.LLBC.Statement} {post : LAstPost X86_64 GF}
    (hbundle : pc.bundle = borrowsBundle) (hprog : pc.env.prog = borrowsMonoProg)
    (hcb : ctx.krate = borrowsCrate ∧ ctx.ptrSize = 8)
    (hmenv : ctx.κ.monoEnv = emptyMonoEnvOps)
    (dst src : Nat)
    {st : AstState X86_64 ctx ci
      (.Assign (llbcLocalIsize dst) (.Discriminant (llbcLocalMaybeU64 src)) :: rest)}
    (fr : StackFrame (BasicMem X86_64)) (hcur : st.th.curFrame = .ret fr)
    (id_dst : AllocId) (ba_dst : Address) (sz_dst : Specr.Size) (al_dst : Specr.Align)
    (id_s : AllocId) (ba_s : Address) (sz_s : Specr.Size) (al_s : Specr.Align)
    (hba_s : 0 < ba_s) (hinb16_s : SpecInt.inBounds (ba_s + 16) .Unsigned (Target.ptrSize X86_64) = true)
    (m : Option UInt64) :
    localPlace X86_64 fr dst id_dst ba_dst (.Int i64IntTy) sz_dst al_dst -∗
    localPlace X86_64 fr src id_s ba_s maybeU64MonoTy sz_s al_s -∗
    live_place_pts_uninit X86_64 pc.env (stackPlace id_dst ba_dst) (.own 1) (.Int i64IntTy) -∗
    live_place_pts X86_64 pc.env (stackPlace id_s ba_s) (.own 1) (maybeU64Val m) maybeU64MonoTy -∗
    live_place_inbounds X86_64 (stackPlace id_s ba_s) sz16 -∗
    ((live_place_pts X86_64 pc.env (stackPlace id_dst ba_dst) (.own 1)
        (.Int (match m with | none => 0 | some _ => 1)) (.Int i64IntTy) -∗
      live_place_pts X86_64 pc.env (stackPlace id_s ba_s) (.own 1) (maybeU64Val m) maybeU64MonoTy -∗
      ∀ st', ⌜Thread.SameRuntime st.th st'.th⌝ -∗ LAstWP ctx ci TermPost F rest post st') -∗
      LAstWP ctx ci TermPost F
        (.Assign (llbcLocalIsize dst) (.Discriminant (llbcLocalMaybeU64 src)) :: rest) post st) := by
  rcases hcb with ⟨hk, hp⟩
  iintro #Hlp_d #Hlp_s Hun_d Hpt_s #Hinb_s Hcont
  last_assign_uninit
  iintro %mD %mR %mmD %mmR %⟨hpl, hrl, hpi, hvi⟩
  rw [hk, hp, hbundle] at hpl hrl
  rw [hbundle, hprog] at hpi hvi
  have hmD_eq : mD = .Local dst := borrows_placeLowers_local hpl
  subst hmD_eq; cases hpi
  rw [borrows_rvalueLowers_discrLocal hrl] at hvi
  rw [borrows_valueInst_discrLocal hmenv hvi]
  ihave Hpl_d := lplace_local ctx.κ ci.γt ci.γf (threadWP pc.env TermPost) NoErrPost ci.tid st.th fr dst id_dst ba_dst
    (.Int i64IntTy) sz_dst al_dst hcur $$ Hlp_d
  iapply (LPlaceWP_wand ctx.κ ci.γt ci.γf (threadWP pc.env TermPost) NoErrPost ci.tid) $$
    [Hun_d Hpt_s Hcont] Hpl_d
  iintro %pd %tyd ⟨%hpd, %htyd⟩; subst hpd htyd
  let d : Int := match m with | none => 0 | some _ => 1
  let data : MrValue := match m with | none => .Tuple [] | some v => .Tuple [.Int (Int.ofNat v.toNat)]
  have hmval_eq : maybeU64Val m = .Variant d data := by cases m <;> rfl
  have hinb_ba_s : SpecInt.inBounds (stackPlace id_s ba_s).ptr.thin_pointer.addr .Unsigned (Target.ptrSize X86_64) = true := by
    simpa [stackPlace, ThinPointer.widen, Pointer.thin_pointer] using
      borrows_inBounds_u64_add_le hba_s (a := 0) (b := 16) (by decide) (by decide) hinb16_s
  have hinb_16_s : SpecInt.inBounds ((stackPlace id_s ba_s).ptr.thin_pointer.addr + sz16.bytes) .Unsigned (Target.ptrSize X86_64) = true := by
    simpa [stackPlace, ThinPointer.widen, Pointer.thin_pointer, sz16, Size.bytes] using hinb16_s
  have hbr_d : i64IntTy.bringInBounds d = d := by cases m <;> rfl
  have hcan_d : i64IntTy.canRepresent d = true := by cases m <;> rfl
  have Hlv : iprop(localPlace X86_64 fr src id_s ba_s maybeU64MonoTy sz_s al_s ∗
        live_place_pts X86_64 pc.env (stackPlace id_s ba_s) (.own 1) (maybeU64Val m) maybeU64MonoTy ∗
        live_place_inbounds X86_64 (stackPlace id_s ba_s) sz16) ⊢@{IProp GF}
      LValWP ctx.κ ci.γt ci.γf (threadWP pc.env TermPost) NoErrPost ci.tid ⊤ F F st.th
        (.UnOp (.Cast (.IntToInt i64IntTy)) (.GetDiscriminant (.Local ⟨mkName src⟩)))
        (fun vr tyr => iprop(⌜vr = .Int d ∧ tyr = .Int i64IntTy⌝ ∗
          live_place_pts X86_64 pc.env (stackPlace id_s ba_s) (.own 1) (maybeU64Val m) maybeU64MonoTy)) := by
    refine lval_cast_intToInt ctx.κ ci.γt ci.γf (threadWP pc.env TermPost) NoErrPost ci.tid
      st.th i64IntTy (.GetDiscriminant (.Local ⟨mkName src⟩)) _ _ ?_
    refine lval_getDiscriminant_live ctx.κ ci.γt ci.γf (threadWP pc.env TermPost) NoErrPost ci.tid
      st.th (.Local ⟨mkName src⟩) _ _ ?_
    iintro ⟨#Hlp_s0, Hpt_s0, #Hinb_s0⟩
    ihave Hpl_s := lplace_local ctx.κ ci.γt ci.γf (threadWP pc.env TermPost) NoErrPost ci.tid st.th fr src id_s ba_s
      maybeU64MonoTy sz_s al_s hcur $$ Hlp_s0
    iapply (LPlaceWP_wand ctx.κ ci.γt ci.γf (threadWP pc.env TermPost) NoErrPost ci.tid) $$ [Hpt_s0] Hpl_s
    iintro %ps %tys ⟨%hps, %htys⟩; subst hps htys
    iexists ⟨[(0, maybeU64MonoVar0), (1, maybeU64MonoVar1)]⟩, i64IntTy,
      (.Branch sz0 u64IntTy .Invalid ⟨[((0, 1), .Known 0), ((1, 2), .Known 1)]⟩), sz16, al8, (.own 1), d, data
    isplitr
    · ipureintro
      exact ⟨rfl, borrows_maybeU64Mono_wf _, by decide, hinb_ba_s, hinb_16_s⟩
    isplitl [Hpt_s0]; · (rw [hmval_eq]; iexact Hpt_s0)
    isplitr; · iexact Hinb_s0
    iintro Hpt_s1
    iexists d; isplitr; · (ipureintro; rfl)
    isplitr; · (ipureintro; exact ⟨by rw [hbr_d], rfl⟩)
    rw [hmval_eq]; iexact Hpt_s1
  ihave Hlv' := Hlv $$ [Hpt_s]
  · iframe Hlp_s Hpt_s Hinb_s
  iapply (LValWP_wand ctx.κ ci.γt ci.γf (threadWP pc.env TermPost) NoErrPost ci.tid) $$
    [Hun_d Hcont] Hlv'
  iintro %vr %tyr ⟨⟨%hvr, %htyr⟩, Hpt_s'⟩; subst hvr htyr
  isplitr; · (ipureintro; exact ⟨rfl, borrows_widePtrWf, by rw [hprog]; exact borrows_i64_wf _⟩)
  isplitl [Hun_d]; · iexact Hun_d
  have Hvv_d : (⊢@{IProp GF} val_valid X86_64 pc.env (.Int d) (.Int i64IntTy)) := by
    unfold val_valid; dsimp only; ipureintro; exact hcan_d
  isplitr; · iapply Hvv_d
  have hretag : (Bool.and (rvalueNeedsRetag (.Discriminant (llbcLocalMaybeU64 src)))
      (!tyDefinitelyNoRetag borrowsCrate (llbcLocalIsize dst).ty)) = false := rfl
  rw [hk, hretag]; simp only [Bool.false_eq_true, ↓reduceIte]
  iintro Hpt_d %st' %hst'
  iapply Hcont $$ Hpt_d Hpt_s' %st' %hst'

private theorem borrows_subslice_append_right {α : Type _} (a b : List α) (hl : a.length = 8) :
    subsliceBytes (a ++ b) 8 b.length = b := by
  simp only [subsliceBytes, List.drop_append, ← hl, Nat.sub_self, List.drop_length, List.drop_zero,
    List.nil_append, List.take_length]

private theorem borrows_subsliceWithLengthM_16 (bs : List ByteVal) (hlen : bs.length = 16) :
    SpecList.subsliceWithLengthM bs 8 8 = ITree.ret (subsliceBytes bs 8 8) := by
  unfold SpecList.subsliceWithLengthM subsliceBytes assertM
  rw [hlen]
  have h1 : (decide ((8 : Int) ≥ 0) && decide ((8 : Int) ≥ 0)) = true := by decide
  have h2 : decide (Int.toNat 8 + Int.toNat 8 ≤ 16) = true := by decide
  simp only [h1, h2, ↓reduceIte, Pure.pure, bind]
  rfl

private theorem borrows_maybeU64Var1_decode_of_bs8 {bs0 bs1 : List ByteVal} {v_int : Int}
    (hl0 : bs0.length = 8) (hl1 : bs1.length = 8)
    (hdec1 : OptionT.run (u64Ty.decode X86_64 bs1) = ITree.ret (some (.Int v_int))) :
    (bs0 ++ bs1).length = 16 ∧
      OptionT.run (maybeU64MonoVar1.ty.decode X86_64 (bs0 ++ bs1)) = ITree.ret (some (.Tuple [.Int v_int])) := by
  have hlen16 : (bs0 ++ bs1).length = 16 := by simp [hl0, hl1]
  refine ⟨hlen16, ?_⟩
  have hsub : SpecList.subsliceWithLengthM (bs0 ++ bs1) 8 8 = ITree.ret bs1 := by
    rw [borrows_subsliceWithLengthM_16 (bs0 ++ bs1) hlen16]
    congr 1; simpa [hl1] using borrows_subslice_append_right bs0 bs1 hl0
  unfold maybeU64MonoVar1
  rw [Ty.decode_tuple_iff]
  refine ⟨hlen16, [.Int v_int], rfl, ?_⟩
  rw [Ty.decodeTupleFields_cons_iff _ { raw := 8 } u64Ty [] sz8 al8 borrows_u64_layout]
  refine ⟨bs1, .Int v_int, [], hsub, hdec1, ?_, rfl⟩
  rw [Ty.decodeTupleFields_nil]

private theorem borrows_u64_decode_of_maybeU64Var1 {bs : List ByteVal} {v : UInt64}
    (hlen : bs.length = 16)
    (hdec : OptionT.run (maybeU64MonoVar1.ty.decode X86_64 bs) = ITree.ret (some (.Tuple [.Int (Int.ofNat v.toNat)]))) :
    (subsliceBytes bs 8 8).length = 8 ∧
      OptionT.run (u64Ty.decode X86_64 (subsliceBytes bs 8 8)) = ITree.ret (some (.Int (Int.ofNat v.toNat))) := by
  have hsl : (subsliceBytes bs 8 8).length = 8 := by
    unfold subsliceBytes; simp [hlen]
  refine ⟨hsl, ?_⟩
  unfold maybeU64MonoVar1 at hdec
  rw [Ty.decode_tuple_iff] at hdec
  obtain ⟨_, vals, hvals_eq, htf⟩ := hdec
  cases hvals_eq
  rw [Ty.decodeTupleFields_cons_iff _ { raw := 8 } u64Ty [] sz8 al8 borrows_u64_layout] at htf
  obtain ⟨sub, v0, vs, hsub, hdec0, hnil, hcons⟩ := htf
  change SpecList.subsliceWithLengthM bs 8 8 = ITree.ret sub at hsub
  rw [borrows_subsliceWithLengthM_16 bs hlen] at hsub
  have hsub_eq : sub = subsliceBytes bs 8 8 := (ITree.ret.inj hsub).symm
  rw [Ty.decodeTupleFields_nil] at hnil
  subst hnil hsub_eq
  injection hcons with hv0
  rw [← hv0] at hdec0
  exact hdec0

/-- Non-destructive read accessor for `Maybe<u64>`'s `Just(v)` payload field at `placeOffset p sz8`. -/
theorem borrows_maybeU64_some_field0_acc {GF : BundledGFunctors} [BasicMemGS X86_64 GF]
    (env : GlobalEnv (BasicMem X86_64)) (p : MrPlace) (v : UInt64)
    (_hpos : 0 < p.ptr.thin_pointer.addr) (hal8 : al8.isAligned p.ptr.thin_pointer.addr = true) :
    live_place_pts X86_64 env p (.own 1) (.Variant 1 (.Tuple [.Int (Int.ofNat v.toNat)])) maybeU64MonoTy ⊢@{IProp GF}
      live_place_pts X86_64 env (placeOffset p sz8) (.own 1) (.Int (Int.ofNat v.toNat)) u64Ty ∗
      (live_place_pts X86_64 env (placeOffset p sz8) (.own 1) (.Int (Int.ofNat v.toNat)) u64Ty -∗
        live_place_pts X86_64 env p (.own 1) (.Variant 1 (.Tuple [.Int (Int.ofNat v.toNat)])) maybeU64MonoTy) := by
  iintro Hpts
  have hwf : maybeU64MonoTy.Wf X86_64 env.prog := borrows_maybeU64Mono_wf env.prog
  have hget : maybeU64MonoTy = .Enum ⟨[(0, maybeU64MonoVar0), (1, maybeU64MonoVar1)]⟩ i64IntTy
      (.Branch sz0 u64IntTy .Invalid ⟨[((0, 1), .Known 0), ((1, 2), .Known 1)]⟩) sz16 al8 := rfl
  irevert Hpts; rw [hget]; iintro Hpts
  icases (live_place_pts_enum_to_raw_tagger env p (.own 1) 1 (.Tuple [.Int (Int.ofNat v.toNat)])
      ⟨[(0, maybeU64MonoVar0), (1, maybeU64MonoVar1)]⟩ i64IntTy
      (.Branch sz0 u64IntTy .Invalid ⟨[((0, 1), .Known 0), ((1, 2), .Known 1)]⟩)
      sz16 al8 maybeU64MonoVar1 hwf rfl) $$ Hpts with
    ⟨%id, %off, %bs, %var_al, %hp, #Hmeta, Hval, Htags, Hgaps, Hwand⟩
  have hgap_eq : complementGaps sz16 (taggerIntervals maybeU64MonoVar1.tagger) = [(sz0, sz0), (sz8, sz8)] := by decide
  irevert Hgaps; rw [hgap_eq]
  dsimp only [bigSepL]
  iintro ⟨Hgap0, Hgap8, Hrem⟩
  obtain ⟨hdec8_len, hdec8⟩ := borrows_u64_decode_of_maybeU64Var1 hp.2.2.1 hp.2.2.2.2.1
  have hlay_u64_r : u64Ty.layout X86_64 = .ret (.Sized sz8 al8) :=
    Ty.layout_eq_ret_of_layout? X86_64 u64Ty (.Sized sz8 al8) borrows_u64_layout
  iunfold place_meta at Hmeta
  icases Hmeta with ⟨%kind, %ba, %asz, %aal, %sz_m, %al_m, ⟨%hpal, %hprov, %hoff_b, _, _, %hal_p⟩, #Hinfo⟩
  have Hvv_v : (⊢@{IProp GF} val_valid X86_64 env (.Int (Int.ofNat v.toNat)) u64Ty) := by
    unfold val_valid u64Ty; dsimp only; ipureintro; exact borrows_u64_canRepresent _ v.toBitVec.isLt
  isplitl [Hgap8]
  · iunfold live_place_pts
    iexists (subsliceBytes bs 8 8)
    isplitr; · (ipureintro; exact hdec8)
    isplitl [Hgap8]
    · unfold live_place_pts_raw
      iexists id, kind, ba, asz, aal, ⟨off.bytesNat + sz8.bytesNat⟩, sz8, al8
      isplitr
      · ipureintro
        refine ⟨hpal, ?_, ?_, borrows_u64_layout, hlay_u64_r, ?_, hdec8_len⟩
        · simpa [placeOffset, ThinPointer.widen, Pointer.thin_pointer] using hprov
        · change ((off.bytesNat + 8 : Nat) : Int) = (p.ptr.thin_pointer.addr + 8) - ba
          have hoff_b' : ((off.bytesNat : Nat) : Int) = p.ptr.thin_pointer.addr - ba := hoff_b
          omega
        · simpa [placeOffset, ThinPointer.widen, Pointer.thin_pointer, sz8, Size.bytes] using borrows_al8_add8_ops hal8
      isplitr; · iexact Hinfo
      irevert Hgap8
      dsimp only [sz8, Size.bytesNat]
      iintro Hgap8; iexact Hgap8
    · iapply Hvv_v
  iintro Hpts_f
  iunfold live_place_pts at Hpts_f
  icases Hpts_f with ⟨%bs1, %hdec1, Hraw1, _⟩
  iunfold live_place_pts_raw at Hraw1
  icases Hraw1 with ⟨%id', %kind', %ba', %asz', %aal', %off', %sz', %al',
    ⟨%_, %hprov', %hoff', %hlay', %_, %_, %hbs1_len⟩, #Hinfo', Hsl1⟩
  have hid_eq : id = id' := by
    have hp1 : p.ptr.thin_pointer.provenance = some (id', ()) := by
      simpa [placeOffset, ThinPointer.widen, Pointer.thin_pointer] using hprov'
    rw [hprov] at hp1; cases hp1; rfl
  subst hid_eq
  ihave %heq := alloc_info_agree (T := X86_64) id kind kind' ba ba' asz asz' aal aal' $$ Hinfo Hinfo'
  obtain ⟨rfl, rfl, rfl, rfl⟩ := heq
  have hbs1_l8 : bs1.length = 8 := by rw [borrows_u64_layout] at hlay'; cases hlay'; exact hbs1_len
  have hbs_len16 : bs.length = 16 := hp.2.2.1
  have hoff'_eq : off' = ⟨off.bytesNat + sz8.bytesNat⟩ := by
    have hoff_b'' : ((off'.bytesNat : Nat) : Int) = (placeOffset p sz8).ptr.thin_pointer.addr - ba := hoff'
    have hoff_b' : ((off.bytesNat : Nat) : Int) = p.ptr.thin_pointer.addr - ba := hoff_b
    have hp_add : (placeOffset p sz8).ptr.thin_pointer.addr = p.ptr.thin_pointer.addr + 8 := rfl
    rw [hp_add] at hoff_b''
    cases off' with
    | _ n =>
      change ((n : Nat) : Int) = _ at hoff_b''
      exact congrArg (fun k : Nat => ({ raw := k } : Offset)) (by change n = off.bytesNat + 8; omega)
  subst hoff'_eq
  let bs0 := subsliceBytes bs 0 8
  have hbs0_len : bs0.length = 8 := by unfold bs0 subsliceBytes; simp [hbs_len16]
  have ⟨hnew_len, hnew_dec⟩ := borrows_maybeU64Var1_decode_of_bs8 hbs0_len hbs1_l8 hdec1
  have hsub_new : subsliceBytes (bs0 ++ bs1) 8 8 = bs1 := by
    simpa [hbs1_l8] using borrows_subslice_append_right bs0 bs1 hbs0_len
  have hsub00 : ∀ l : List ByteVal, subsliceBytes l 0 0 = [] := fun _ => rfl
  iapply Hwand $$ %(.Tuple [.Int (Int.ofNat v.toNat)]) %(bs0 ++ bs1) %⟨hnew_len, hnew_dec⟩ Hval [Htags]
  · have ht_eq : subsliceBytes bs 0 8 = subsliceBytes (bs0 ++ bs1) 0 8 := by
      simp [bs0, subsliceBytes, List.take_append_of_le_length (by simp [hbs_len16] : 8 ≤ (List.take 8 bs).length),
        List.take_take]
    irevert Htags
    dsimp only [maybeU64MonoVar1, bigSepL]
    iintro ⟨Ht0, _⟩
    isplitl [Ht0]
    · irevert Ht0; dsimp only [u64IntTy, IntType.size, Size.raw, sz0, Size.bytesNat]
      rw [ht_eq]; iintro Ht0; iexact Ht0
    · itrivial
  · irevert Hgap0; dsimp only [sz0, Size.bytesNat]; rw [hsub00 bs]; iintro Hgap0
    isplitl [Hgap0]
    · dsimp only [sz0, Size.bytesNat]; rw [hsub00 (bs0 ++ bs1)]; iexact Hgap0
    isplitl [Hsl1]
    · dsimp only [sz8, Size.raw]; rw [hsub_new]; iexact Hsl1
    · have hemp_list : ∀ f : Offset × Offset → IProp GF, ([∗list] y ∈ [], f y) = iprop(emp) := fun _ => rfl
      irevert Hrem; rw [hemp_list]; iintro _; rw [hemp_list]; itrivial

/-- Generic `LAstWP` step for `_dst := Copy(_src.f1_0)` (`u64`) when `_src : Maybe<u64>` holds `Just(v)`. -/
theorem borrows_step_copy_variant1_field0_u64 {hlc : HasLC} {GF : BundledGFunctors}
    [InvGS_gen hlc GF] [BasicMemGS X86_64 GF] [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF] [LLBCBaseGS GF]
    {pc : ProgCtx X86_64} {sem : SemCtx X86_64 GF pc}
    {ctx : AstFunCtx X86_64 GF pc sem} {ci : AstCallerInfo X86_64 ctx}
    {TermPost : TerminationInfo → IProp GF} {F : CoPset}
    {rest : List MiniRust.LLBC.Statement} {post : LAstPost X86_64 GF}
    (hbundle : pc.bundle = borrowsBundle) (hprog : pc.env.prog = borrowsMonoProg)
    (hcb : ctx.krate = borrowsCrate ∧ ctx.ptrSize = 8)
    (dst src : Nat)
    {st : AstState X86_64 ctx ci
      (.Assign (llbcLocalU64 dst)
        (.Use (.Copy { kind := .Projection (llbcLocalMaybeU64 src) (.Field (some 1) 0), ty := llbcU64 }) true) ::
        rest)}
    (fr : StackFrame (BasicMem X86_64)) (hcur : st.th.curFrame = .ret fr)
    (id_dst : AllocId) (ba_dst : Address) (sz_dst : Specr.Size) (al_dst : Specr.Align)
    (id_s : AllocId) (ba_s : Address) (sz_s : Specr.Size) (al_s : Specr.Align)
    (hba_s : 0 < ba_s) (hal_s : al8.isAligned ba_s = true)
    (hinb16_s : SpecInt.inBounds (ba_s + 16) .Unsigned (Target.ptrSize X86_64) = true)
    (v : UInt64) :
    localPlace X86_64 fr dst id_dst ba_dst u64Ty sz_dst al_dst -∗
    localPlace X86_64 fr src id_s ba_s maybeU64MonoTy sz_s al_s -∗
    live_place_pts_uninit X86_64 pc.env (stackPlace id_dst ba_dst) (.own 1) u64Ty -∗
    live_place_pts X86_64 pc.env (stackPlace id_s ba_s) (.own 1)
      (.Variant 1 (.Tuple [.Int (Int.ofNat v.toNat)])) maybeU64MonoTy -∗
    live_place_inbounds X86_64 (stackPlace id_s ba_s) sz16 -∗
    ((live_place_pts X86_64 pc.env (stackPlace id_dst ba_dst) (.own 1) (.Int (Int.ofNat v.toNat)) u64Ty -∗
      live_place_pts X86_64 pc.env (stackPlace id_s ba_s) (.own 1)
        (.Variant 1 (.Tuple [.Int (Int.ofNat v.toNat)])) maybeU64MonoTy -∗
      ∀ st', ⌜Thread.SameRuntime st.th st'.th⌝ -∗ LAstWP ctx ci TermPost F rest post st') -∗
      LAstWP ctx ci TermPost F
        (.Assign (llbcLocalU64 dst)
          (.Use (.Copy { kind := .Projection (llbcLocalMaybeU64 src) (.Field (some 1) 0), ty := llbcU64 }) true) ::
          rest) post st) := by
  rcases hcb with ⟨hk, hp⟩
  iintro #Hlp_d #Hlp_s Hun_d Hpt_s #Hinb_s Hcont
  last_assign_uninit
  iintro %mD %mR %mmD %mmR %⟨hpl, hrl, hpi, hvi⟩
  rw [hk, hp, hbundle] at hpl hrl
  rw [hbundle, hprog] at hpi hvi
  have hmD_eq : mD = .Local dst := borrows_placeLowers_local hpl
  subst hmD_eq; cases hpi
  have hmR_eq : mR = .Load (.Field (.Downcast (.Local src) 2 1) 0) :=
    borrows_opLowers_copyVar1Field0 (borrows_rvalueLowers_use hrl)
  subst hmR_eq
  rw [borrows_valueInst_loadVar1Field0 hvi]
  ihave Hpl_d := lplace_local ctx.κ ci.γt ci.γf (threadWP pc.env TermPost) NoErrPost ci.tid st.th fr dst id_dst ba_dst
    u64Ty sz_dst al_dst hcur $$ Hlp_d
  iapply (LPlaceWP_wand ctx.κ ci.γt ci.γf (threadWP pc.env TermPost) NoErrPost ci.tid) $$
    [Hun_d Hpt_s Hcont] Hpl_d
  iintro %pd %tyd ⟨%hpd, %htyd⟩; subst hpd htyd
  have hvar1_wf : maybeU64MonoVar1.ty.Wf X86_64 pc.env.prog := by
    rw [hprog]; unfold Ty.Wf maybeU64MonoVar1 u64Ty u64IntTy; cbv
  have hvar1_lay : maybeU64MonoVar1.ty.layout? X86_64 = some (.Sized sz16 al8) := by decide
  have hvar1_lay_r : maybeU64MonoVar1.ty.layout X86_64 = .ret (.Sized sz16 al8) :=
    Ty.layout_eq_ret_of_layout? X86_64 maybeU64MonoVar1.ty (.Sized sz16 al8) hvar1_lay
  have hlay_u64_r : u64Ty.layout X86_64 = .ret (.Sized sz8 al8) :=
    Ty.layout_eq_ret_of_layout? X86_64 u64Ty (.Sized sz8 al8) borrows_u64_layout
  have hinb_f8 : SpecInt.inBounds ((stackPlace id_s ba_s).ptr.thin_pointer.addr + sz8.bytes) .Unsigned
      (Target.ptrSize X86_64) = true := by
    simpa [stackPlace, ThinPointer.widen, Pointer.thin_pointer, sz8, Size.bytes] using
      borrows_inBounds_u64_add_le hba_s (a := 8) (b := 16) (by decide) (by decide) hinb16_s
  have Hlv : iprop(localPlace X86_64 fr src id_s ba_s maybeU64MonoTy sz_s al_s ∗
        live_place_pts X86_64 pc.env (stackPlace id_s ba_s) (.own 1)
          (.Variant 1 (.Tuple [.Int (Int.ofNat v.toNat)])) maybeU64MonoTy ∗
        live_place_inbounds X86_64 (stackPlace id_s ba_s) sz16) ⊢@{IProp GF}
      LValWP ctx.κ ci.γt ci.γf (threadWP pc.env TermPost) NoErrPost ci.tid ⊤ F F st.th
        (.Load (.Field (.Downcast (.Local ⟨mkName src⟩) 1) 0))
        (fun vr tyr => iprop(⌜vr = .Int (Int.ofNat v.toNat) ∧ tyr = u64Ty⌝ ∗
          live_place_pts X86_64 pc.env (stackPlace id_s ba_s) (.own 1)
            (.Variant 1 (.Tuple [.Int (Int.ofNat v.toNat)])) maybeU64MonoTy)) := by
    refine lval_load_noSafePtrs_live ctx.κ ci.γt ci.γf (threadWP pc.env TermPost) NoErrPost ci.tid
      st.th (.Field (.Downcast (.Local ⟨mkName src⟩) 1) 0) _ _ ?_
    refine lplace_field_sized ctx.κ ci.γt ci.γf (threadWP pc.env TermPost) NoErrPost ci.tid
      st.th (.Downcast (.Local ⟨mkName src⟩) 1) 0 _ _ ?_
    refine lplace_downcast ctx.κ ci.γt ci.γf (threadWP pc.env TermPost) NoErrPost ci.tid
      st.th (.Local ⟨mkName src⟩) 1 _ _ ?_
    iintro ⟨#Hlp_s0, Hpt_s0, #Hinb_s0⟩
    ihave Hpl_s := lplace_local ctx.κ ci.γt ci.γf (threadWP pc.env TermPost) NoErrPost ci.tid st.th fr src id_s ba_s
      maybeU64MonoTy sz_s al_s hcur $$ Hlp_s0
    iapply (LPlaceWP_wand ctx.κ ci.γt ci.γf (threadWP pc.env TermPost) NoErrPost ci.tid) $$ [Hpt_s0] Hpl_s
    iintro %ps %tys ⟨%hps, %htys⟩; subst hps htys
    iexists ⟨[(0, maybeU64MonoVar0), (1, maybeU64MonoVar1)]⟩, i64IntTy,
      (.Branch sz0 u64IntTy .Invalid ⟨[((0, 1), .Known 0), ((1, 2), .Known 1)]⟩), sz16, al8, maybeU64MonoVar1
    isplitr; · (ipureintro; exact ⟨rfl, borrows_maybeU64Mono_wf _, rfl⟩)
    iintro %var_al %_
    icases live_place_pts_to_ptr_inbounds_offset_acc pc.env (stackPlace id_s ba_s) (.own 1)
        (.Variant 1 (.Tuple [.Int (Int.ofNat v.toNat)])) maybeU64MonoTy sz16 al8 sz0 sz8
        borrows_maybeU64Mono_layout (by change 0 + 8 ≤ 16; omega) $$ [Hpt_s0] with
      ⟨%dq_al, Hraw, Hpi, Hclose_pi⟩
    · iframe Hpt_s0 Hinb_s0
    have hpo0 : (placeOffset (stackPlace id_s ba_s) sz0).ptr.thin_pointer =
        (stackPlace id_s ba_s).ptr.thin_pointer := by
      simp [placeOffset, sz0, Size.bytes, ThinPointer.widen]
    iexists [(sz8, u64Ty)], ⟨sz16, al8, none⟩, none, sz8, u64Ty, (.Sized sz16 al8), sz16, sz8, al8, dq_al
    isplitr
    · ipureintro
      exact ⟨rfl, by decide, by decide, rfl, hvar1_lay_r, rfl, by decide, hlay_u64_r, by decide, hinb_f8⟩
    isplitl [Hpi]; · (irevert Hpi; rw [hpo0]; iintro Hpi; iexact Hpi)
    iintro Hpi'
    ihave Hpt_s1 := Hclose_pi $$ Hraw [Hpi']
    · irevert Hpi'; rw [hpo0]; iintro Hpi'; iexact Hpi'
    icases borrows_maybeU64_some_field0_acc pc.env (stackPlace id_s ba_s) v hba_s hal_s $$ Hpt_s1 with
      ⟨Hf0, Hclose_e⟩
    iexists (.own 1), (.Int (Int.ofNat v.toNat))
    isplitr; · (ipureintro; exact ⟨by rw [hprog]; exact borrows_u64_wf _, borrows_u64_noSafePtrs⟩)
    isplitl [Hf0]; · iexact Hf0
    iintro Hf0'
    isplitr; · (ipureintro; exact ⟨rfl, rfl⟩)
    iapply Hclose_e $$ Hf0'
  ihave Hlv' := Hlv $$ [Hpt_s]
  · iframe Hlp_s Hpt_s Hinb_s
  iapply (LValWP_wand ctx.κ ci.γt ci.γf (threadWP pc.env TermPost) NoErrPost ci.tid) $$
    [Hun_d Hcont] Hlv'
  iintro %vr %tyr ⟨⟨%hvr, %htyr⟩, Hpt_s'⟩; subst hvr htyr
  isplitr; · (ipureintro; exact ⟨rfl, borrows_widePtrWf, by rw [hprog]; exact borrows_u64_wf _⟩)
  isplitl [Hun_d]; · iexact Hun_d
  have Hvv_u : (⊢@{IProp GF} val_valid X86_64 pc.env (.Int (Int.ofNat v.toNat)) u64Ty) := by
    unfold val_valid u64Ty; dsimp only; ipureintro; exact borrows_u64_canRepresent _ v.toBitVec.isLt
  isplitr; · iapply Hvv_u
  have hretag : (Bool.and (rvalueNeedsRetag (.Use (.Copy { kind := .Projection (llbcLocalMaybeU64 src) (.Field (some 1) 0), ty := llbcU64 }) true))
      (!tyDefinitelyNoRetag borrowsCrate (llbcLocalU64 dst).ty)) = false := rfl
  rw [hk, hretag]; simp only [Bool.false_eq_true, ↓reduceIte]
  iintro Hpt_d %st' %hst'
  iapply Hcont $$ Hpt_d Hpt_s' %st' %hst'

end CtrlHelpers

/-! ## Section 2: Structured LLBC AST Verification of `mut_reborrow_loop` (`fd 5`, `mfn 5`) -/

section MutReborrowLoop

private theorem borrows_mutReborrowMfn_l0 : mutReborrowLoopMfn.locals.get { raw := mkName 0 } = some u64Ty := rfl
private theorem borrows_mutReborrowMfn_l1 : mutReborrowLoopMfn.locals.get { raw := mkName 1 } = some u64Ty := rfl
private theorem borrows_mutReborrowMfn_l2 : mutReborrowLoopMfn.locals.get { raw := mkName 2 } = some u64Ty := rfl
private theorem borrows_mutReborrowMfn_l3 : mutReborrowLoopMfn.locals.get { raw := mkName 3 } = some refMutU64Ty := rfl
private theorem borrows_mutReborrowMfn_l4 : mutReborrowLoopMfn.locals.get { raw := mkName 4 } = some .Bool := rfl
private theorem borrows_mutReborrowMfn_l5 : mutReborrowLoopMfn.locals.get { raw := mkName 5 } = some u64Ty := rfl
private theorem borrows_mutReborrowMfn_l6 : mutReborrowLoopMfn.locals.get { raw := mkName 6 } = some refMutU64Ty := rfl
private theorem borrows_mutReborrowMfn_l7 : mutReborrowLoopMfn.locals.get { raw := mkName 7 } = some refMutU64Ty := rfl
private theorem borrows_mutReborrowMfn_l8 : mutReborrowLoopMfn.locals.get { raw := mkName 8 } = some u64Ty := rfl
private theorem borrows_mutReborrowMfn_l9 : mutReborrowLoopMfn.locals.get { raw := mkName 9 } = some tupleU64BoolTy := rfl
private theorem borrows_mutReborrowMfn_l10 : mutReborrowLoopMfn.locals.get { raw := mkName 10 } = some u64Ty := rfl
private theorem borrows_mutReborrowMfn_l11 : mutReborrowLoopMfn.locals.get { raw := mkName 11 } = some tupleU64BoolTy := rfl

def mutReborrowLoopSpec {hlc : HasLC} {GF : BundledGFunctors} [InvGS_gen hlc GF] [BasicMemGS X86_64 GF]
    (x steps : UInt64) (_hnoov : x.toNat + steps.toNat < 2 ^ 64) : LFnSpec GF where
  Pre := fun _ args => iprop(⌜args = [(.Int (Int.ofNat x.toNat), u64Ty), (.Int (Int.ofNat steps.toNat), u64Ty)]⌝)
  Post := fun _ rv => iprop(⌜rv = .Int (Int.ofNat (x + steps).toNat)⌝)

private theorem borrows_step_call_u64_arith1 {hlc : HasLC} {GF : BundledGFunctors}
    [InvGS_gen hlc GF] [BasicMemGS X86_64 GF] [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF] [LLBCBaseGS GF]
    {pc0 : ProgCtx X86_64} (hbundle : pc0.bundle = borrowsBundle) (hprog : pc0.env.prog = borrowsMonoProg)
    {ctx : AstFunCtx X86_64 GF pc0 SemCtx.empty}
    (hk : ctx.krate = borrowsCrate) (hp : ctx.ptrSize = 8)
    (htbl : ctx.tbl = borrowsTbl) (hmenv : ctx.κ.monoEnv = emptyMonoEnvOps)
    (hfn_dom0 : ∀ fnName func, pc0.env.prog.functions.get fnName = some func →
      ∃ fnPtr : MrThinPtr, FnPtrDomValid pc0.env fnName fnPtr)
    {ci : AstCallerInfo X86_64 ctx} {TermPost : TerminationInfo → IProp GF}
    {rest : List MiniRust.LLBC.Statement} {post : LAstPost X86_64 GF}
    (fid : Nat) (iop : IntBinOpWithOverflow) (arithMfn : Function)
    (hfid : fid = 10 ∧ iop = .Add ∧ arithMfn = addOverflowMfn ∨
            fid = 12 ∧ iop = .Sub ∧ arithMfn = subOverflowMfn)
    (dst a : Nat)
    {st : AstState X86_64 ctx ci
      (.Call
        { func := .Regular { kind := .Fun fid, generics := { types := [llbcU64], constGenerics := [], traitRefs := llbcU64TraitRefs } },
          args := [.Copy (llbcLocalU64 a), .Const { kind := .Integer { ty := .Unsigned .U64, value := 1 }, ty := llbcU64 }] }
        { kind := .Local dst, ty := llbcTupleU64Bool } { statements := [.UndefinedBehavior] } :: rest)}
    (fr : StackFrame (BasicMem X86_64))
    (hst_eq : st.th = { stack := (ci.callers ++ [ci.caller_fr]) ++ [fr], state := .Enabled, unwind_payloads := ci.up })
    (id_dst : AllocId) (ba_dst : Address) (hmfn_dst : ctx.mfn.locals.get { raw := mkName dst } = some tupleU64BoolTy)
    (hget_dst : fr.locals.get { raw := mkName dst } = some ⟨ba_dst, some (id_dst, ())⟩)
    (id_a : AllocId) (ba_a : Address) (sz_a : Specr.Size) (al_a : Specr.Align)
    (v_a : UInt64) :
    localPlace X86_64 fr a id_a ba_a u64Ty sz_a al_a -∗
    live_place_pts_uninit X86_64 pc0.env (stackPlace id_dst ba_dst) (.own 1) tupleU64BoolTy -∗
    live_place_pts X86_64 pc0.env (stackPlace id_a ba_a) (.own 1) (.Int (Int.ofNat v_a.toNat)) u64Ty -∗
    ((live_place_pts X86_64 pc0.env (stackPlace id_dst ba_dst) (.own 1)
        (.Tuple [.Int (u64IntTy.bringInBounds (ovRaw iop v_a 1)), .Bool (!u64IntTy.canRepresent (ovRaw iop v_a 1))]) tupleU64BoolTy -∗
      live_place_pts X86_64 pc0.env (stackPlace id_a ba_a) (.own 1) (.Int (Int.ofNat v_a.toNat)) u64Ty -∗
      ∀ st', ⌜Thread.SameRuntime st.th st'.th⌝ -∗ LAstWP ctx ci TermPost ci.entryMask rest post st') -∗
      LAstWP ctx ci TermPost ci.entryMask
        (.Call
          { func := .Regular { kind := .Fun fid, generics := { types := [llbcU64], constGenerics := [], traitRefs := llbcU64TraitRefs } },
            args := [.Copy (llbcLocalU64 a), .Const { kind := .Integer { ty := .Unsigned .U64, value := 1 }, ty := llbcU64 }] }
          { kind := .Local dst, ty := llbcTupleU64Bool } { statements := [.UndefinedBehavior] } :: rest) post st) := by
  have hcur : st.th.curFrame = .ret fr := by rw [hst_eq, Thread.curFrame_append_singleton]
  have hlast : st.th.stack.getLast? = some fr := by rw [hst_eq]; exact List.getLast?_concat
  iintro #Hlp_a Hun_dst Hp_a Hcont
  rcases hfid with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
  · iapply (Iris.BI.later_intro.trans
      (last_call_lfn_local_uninit (ctx := ctx) (ci := ci) (lid := dst) rfl rfl
        tupleU64BoolTy ⟨ba_dst, some (id_dst, ())⟩ hmfn_dst
        (borrows_tupleU64Bool_wf _) borrows_tupleU64Bool_noSafePtrs_ops
        ⟨fr, hlast, hget_dst⟩
        { kind := .Fun 10, generics := { types := [llbcU64], constGenerics := [], traitRefs := llbcU64TraitRefs } }
        rfl (regularDirectCall_of_funId ctx)
        (fun callee fnName hfp hci => by
          rw [hk, hp, hbundle] at hfp; rw [hbundle, hprog, htbl, hmenv] at hci
          rcases borrows_fnPtrLowers_u64_arith hfp with rfl
          rcases borrows_calleeInst_u64_add hci with rfl
          exact hfn_dom0 _ _ (by rw [hprog]; exact borrows_monoProg_fun7_ctrl))
        (intWithOverflowSpec .Add v_a 1) _ (BIBase.Entails.refl _)))
    iintro %callee %cc %cargs %fnName %callee_fn %mArgs %⟨hfp, habi, hcargs, hci, hfn_prog, hargs_inst⟩
    rw [hk, hp, hbundle] at hfp; rw [hbundle, hprog, htbl, hmenv] at hci
    rcases borrows_fnPtrLowers_u64_arith hfp with rfl
    rcases borrows_calleeInst_u64_add hci with rfl
    have hcallee_eq : callee_fn = addOverflowMfn := by
      rw [hprog, borrows_monoProg_fun7_ctrl] at hfn_prog; exact (Option.some.inj hfn_prog).symm
    subst hcallee_eq
    have hcc_eq : cc = .Rust := by
      rw [hk] at habi
      cases cc with | Rust => rfl | C => rw [borrows_callAbi_fun10_not_C_ctrl] at habi; cases habi
    subst hcc_eq
    rw [hk, hp, hbundle] at hcargs
    rcases cargs with _ | ⟨ca1, _ | ⟨ca2, _ | _⟩⟩ <;> simp [CallArgsLowers, checkCallArgsLowers] at hcargs
    rcases hcargs with ⟨hca1, hca2⟩
    rcases ca1 with ⟨pv1⟩ | ⟨pp1⟩ <;> simp [checkCallArgLowers] at hca1
    rcases ca2 with ⟨pv2⟩ | ⟨pp2⟩ <;> simp [checkCallArgLowers] at hca2
    rw [hbundle, hprog, htbl, hmenv] at hargs_inst
    rw [borrows_opLowers_copyLocal hca1, borrows_opLowers_constU64 hca2] at hargs_inst
    cases hargs_inst with | cons ha1 hrest1 =>
    cases hrest1 with | cons ha2 hnil =>
    cases hnil with | nil =>
    cases ha1 with | byValue _ mv1 hv1 =>
    cases ha2 with | byValue _ mv2 hv2 =>
    rw [borrows_valueInst_loadLocal hv1, borrows_valueInst_constU64 hv2]
    isplitr; · iapply (addOverflowMfn_lfn_spec pc0 hprog TermPost v_a 1)
    isplitl [Hun_dst]; · (rw [borrows_stackPlace_widen_eq]; iexact Hun_dst)
    iapply (LArgListWP_cons ctx.κ ci.γt ci.γf (threadWP pc0.env TermPost) ci.tid (F₂ := ci.entryMask) st.th
      (.ByValue (.Load (.Local ⟨mkName a⟩))) [.ByValue (.Constant (.Int 1) u64Ty)] _ _ (BIBase.Entails.refl _))
    iapply (larg_byValue ctx.κ ci.γt ci.γf (threadWP pc0.env TermPost) NoErrPost ci.tid st.th)
    iapply (lval_load_noSafePtrs_live ctx.κ ci.γt ci.γf (threadWP pc0.env TermPost) NoErrPost ci.tid
      st.th (.Local ⟨mkName a⟩) _ _ (BIBase.Entails.refl _))
    ihave Hpl_a := lplace_local ctx.κ ci.γt ci.γf (threadWP pc0.env TermPost) NoErrPost ci.tid st.th fr a id_a ba_a
      u64Ty sz_a al_a hcur $$ Hlp_a
    iapply (LPlaceWP_wand ctx.κ ci.γt ci.γf (threadWP pc0.env TermPost) NoErrPost ci.tid) $$ [Hp_a Hcont] Hpl_a
    iintro %pa_ev %ta_ev ⟨%hpa_ev, %hta_ev⟩; subst hpa_ev hta_ev
    iexists (.own 1), (.Int (Int.ofNat v_a.toNat))
    isplitr; · (ipureintro; exact ⟨borrows_u64_wf _, borrows_u64_noSafePtrs⟩)
    isplitl [Hp_a]; · iexact Hp_a
    iintro Hp_a
    iapply (LArgListWP_cons ctx.κ ci.γt ci.γf (threadWP pc0.env TermPost) ci.tid (F₂ := ci.entryMask) st.th
      (.ByValue (.Constant (.Int 1) u64Ty)) [] _ _ (BIBase.Entails.refl _))
    iapply (larg_byValue ctx.κ ci.γt ci.γf (threadWP pc0.env TermPost) NoErrPost ci.tid st.th)
    iapply (LValWP_wand ctx.κ ci.γt ci.γf (threadWP pc0.env TermPost) NoErrPost ci.tid
      (F₁ := ci.entryMask) (F₂ := ci.entryMask) (Φ := fun mv mty => iprop(⌜mv = .Int 1 ∧ mty = u64Ty⌝))) $$
      [Hp_a Hcont]
    · iintro %_ %_ ⟨%hmc, %htc⟩; subst hmc htc
      iapply (LArgListWP_wand ctx.κ ci.γt ci.γf (threadWP pc0.env TermPost) ci.tid
        (F₁ := ci.entryMask) (F₂ := ci.entryMask) (self := st.th) (args := [])
        (Φ := fun evalArgs => iprop(⌜evalArgs = []⌝))) $$ [Hp_a Hcont]
      · iintro %eval0 %heval0; subst heval0
        isplitr
        · ipureintro
          refine ⟨borrows_addOverflowMfn_wf_ops, borrows_addOverflowMfn_localsValid_ops, rfl, rfl,
            borrows_abi_tupleU64Bool_ops, rfl, ?_⟩
          intro loc cval cty hmem
          dsimp only [Function.args, addOverflowMfn] at hmem
          rcases List.mem_cons.mp hmem with h | h
          · injection h with h1 h2; cases h1; cases h2; exact ⟨u64Ty, rfl, borrows_abi_u64_ops, borrows_u64_wf _⟩
          · rcases List.mem_cons.mp h with h | h
            · injection h with h1 h2; cases h1; cases h2; exact ⟨u64Ty, rfl, borrows_abi_u64_ops, borrows_u64_wf _⟩
            · cases h
        ihave ⟨Hp_a, #Hv_a⟩ := borrows_live_place_pts_extract_val_valid $$ Hp_a
        have hv_const : (⊢@{IProp GF} val_valid X86_64 pc0.env (.Int 1) u64Ty) := by
          unfold val_valid u64Ty; ipureintro; exact borrows_u64_canRepresent 1 (by decide)
        ihave #Hv1 := hv_const
        isplitr; · (dsimp only [listSep]; iframe Hv_a Hv1)
        isplitr; · (iunfold intWithOverflowSpec; ipureintro; rfl)
        iintro %ret_val Hpost_ov Hp_dst %st' %hst'
        iunfold intWithOverflowSpec at Hpost_ov; icases Hpost_ov with %hret_ov; subst hret_ov
        irevert Hp_dst; rw [borrows_stackPlace_widen_eq]; iintro Hp_dst
        iapply Hcont $$ Hp_dst Hp_a %st' %hst'
      · iapply (LArgListWP_nil ctx.κ ci.γt ci.γf (threadWP pc0.env TermPost) ci.tid st.th)
        itrivial
    · iapply (lval_const_int ctx.κ ci.γt ci.γf (threadWP pc0.env TermPost) NoErrPost ci.tid st.th 1 u64Ty)
      itrivial
  · iapply (Iris.BI.later_intro.trans
      (last_call_lfn_local_uninit (ctx := ctx) (ci := ci) (lid := dst) rfl rfl
        tupleU64BoolTy ⟨ba_dst, some (id_dst, ())⟩ hmfn_dst
        (borrows_tupleU64Bool_wf _) borrows_tupleU64Bool_noSafePtrs_ops
        ⟨fr, hlast, hget_dst⟩
        { kind := .Fun 12, generics := { types := [llbcU64], constGenerics := [], traitRefs := llbcU64TraitRefs } }
        rfl (regularDirectCall_of_funId ctx)
        (fun callee fnName hfp hci => by
          rw [hk, hp, hbundle] at hfp; rw [hbundle, hprog, htbl, hmenv] at hci
          rcases borrows_fnPtrLowers_u64_arith hfp with rfl
          rcases borrows_calleeInst_u64_sub hci with rfl
          exact hfn_dom0 _ _ (by rw [hprog]; exact borrows_monoProg_fun10_ctrl))
        (intWithOverflowSpec .Sub v_a 1) _ (BIBase.Entails.refl _)))
    iintro %callee %cc %cargs %fnName %callee_fn %mArgs %⟨hfp, habi, hcargs, hci, hfn_prog, hargs_inst⟩
    rw [hk, hp, hbundle] at hfp; rw [hbundle, hprog, htbl, hmenv] at hci
    rcases borrows_fnPtrLowers_u64_arith hfp with rfl
    rcases borrows_calleeInst_u64_sub hci with rfl
    have hcallee_eq : callee_fn = subOverflowMfn := by
      rw [hprog, borrows_monoProg_fun10_ctrl] at hfn_prog; exact (Option.some.inj hfn_prog).symm
    subst hcallee_eq
    have hcc_eq : cc = .Rust := by
      rw [hk] at habi
      cases cc with | Rust => rfl | C => rw [borrows_callAbi_fun12_not_C_ctrl] at habi; cases habi
    subst hcc_eq
    rw [hk, hp, hbundle] at hcargs
    rcases cargs with _ | ⟨ca1, _ | ⟨ca2, _ | _⟩⟩ <;> simp [CallArgsLowers, checkCallArgsLowers] at hcargs
    rcases hcargs with ⟨hca1, hca2⟩
    rcases ca1 with ⟨pv1⟩ | ⟨pp1⟩ <;> simp [checkCallArgLowers] at hca1
    rcases ca2 with ⟨pv2⟩ | ⟨pp2⟩ <;> simp [checkCallArgLowers] at hca2
    rw [hbundle, hprog, htbl, hmenv] at hargs_inst
    rw [borrows_opLowers_copyLocal hca1, borrows_opLowers_constU64 hca2] at hargs_inst
    cases hargs_inst with | cons ha1 hrest1 =>
    cases hrest1 with | cons ha2 hnil =>
    cases hnil with | nil =>
    cases ha1 with | byValue _ mv1 hv1 =>
    cases ha2 with | byValue _ mv2 hv2 =>
    rw [borrows_valueInst_loadLocal hv1, borrows_valueInst_constU64 hv2]
    isplitr; · iapply (subOverflowMfn_lfn_spec pc0 hprog TermPost v_a 1)
    isplitl [Hun_dst]; · (rw [borrows_stackPlace_widen_eq]; iexact Hun_dst)
    iapply (LArgListWP_cons ctx.κ ci.γt ci.γf (threadWP pc0.env TermPost) ci.tid (F₂ := ci.entryMask) st.th
      (.ByValue (.Load (.Local ⟨mkName a⟩))) [.ByValue (.Constant (.Int 1) u64Ty)] _ _ (BIBase.Entails.refl _))
    iapply (larg_byValue ctx.κ ci.γt ci.γf (threadWP pc0.env TermPost) NoErrPost ci.tid st.th)
    iapply (lval_load_noSafePtrs_live ctx.κ ci.γt ci.γf (threadWP pc0.env TermPost) NoErrPost ci.tid
      st.th (.Local ⟨mkName a⟩) _ _ (BIBase.Entails.refl _))
    ihave Hpl_a := lplace_local ctx.κ ci.γt ci.γf (threadWP pc0.env TermPost) NoErrPost ci.tid st.th fr a id_a ba_a
      u64Ty sz_a al_a hcur $$ Hlp_a
    iapply (LPlaceWP_wand ctx.κ ci.γt ci.γf (threadWP pc0.env TermPost) NoErrPost ci.tid) $$ [Hp_a Hcont] Hpl_a
    iintro %pa_ev %ta_ev ⟨%hpa_ev, %hta_ev⟩; subst hpa_ev hta_ev
    iexists (.own 1), (.Int (Int.ofNat v_a.toNat))
    isplitr; · (ipureintro; exact ⟨borrows_u64_wf _, borrows_u64_noSafePtrs⟩)
    isplitl [Hp_a]; · iexact Hp_a
    iintro Hp_a
    iapply (LArgListWP_cons ctx.κ ci.γt ci.γf (threadWP pc0.env TermPost) ci.tid (F₂ := ci.entryMask) st.th
      (.ByValue (.Constant (.Int 1) u64Ty)) [] _ _ (BIBase.Entails.refl _))
    iapply (larg_byValue ctx.κ ci.γt ci.γf (threadWP pc0.env TermPost) NoErrPost ci.tid st.th)
    iapply (LValWP_wand ctx.κ ci.γt ci.γf (threadWP pc0.env TermPost) NoErrPost ci.tid
      (F₁ := ci.entryMask) (F₂ := ci.entryMask) (Φ := fun mv mty => iprop(⌜mv = .Int 1 ∧ mty = u64Ty⌝))) $$
      [Hp_a Hcont]
    · iintro %_ %_ ⟨%hmc, %htc⟩; subst hmc htc
      iapply (LArgListWP_wand ctx.κ ci.γt ci.γf (threadWP pc0.env TermPost) ci.tid
        (F₁ := ci.entryMask) (F₂ := ci.entryMask) (self := st.th) (args := [])
        (Φ := fun evalArgs => iprop(⌜evalArgs = []⌝))) $$ [Hp_a Hcont]
      · iintro %eval0 %heval0; subst heval0
        isplitr
        · ipureintro
          refine ⟨borrows_subOverflowMfn_wf_ops, borrows_subOverflowMfn_localsValid_ops, rfl, rfl,
            borrows_abi_tupleU64Bool_ops, rfl, ?_⟩
          intro loc cval cty hmem
          dsimp only [Function.args, subOverflowMfn] at hmem
          rcases List.mem_cons.mp hmem with h | h
          · injection h with h1 h2; cases h1; cases h2; exact ⟨u64Ty, rfl, borrows_abi_u64_ops, borrows_u64_wf _⟩
          · rcases List.mem_cons.mp h with h | h
            · injection h with h1 h2; cases h1; cases h2; exact ⟨u64Ty, rfl, borrows_abi_u64_ops, borrows_u64_wf _⟩
            · cases h
        ihave ⟨Hp_a, #Hv_a⟩ := borrows_live_place_pts_extract_val_valid $$ Hp_a
        have hv_const : (⊢@{IProp GF} val_valid X86_64 pc0.env (.Int 1) u64Ty) := by
          unfold val_valid u64Ty; ipureintro; exact borrows_u64_canRepresent 1 (by decide)
        ihave #Hv1 := hv_const
        isplitr; · (dsimp only [listSep]; iframe Hv_a Hv1)
        isplitr; · (iunfold intWithOverflowSpec; ipureintro; rfl)
        iintro %ret_val Hpost_ov Hp_dst %st' %hst'
        iunfold intWithOverflowSpec at Hpost_ov; icases Hpost_ov with %hret_ov; subst hret_ov
        irevert Hp_dst; rw [borrows_stackPlace_widen_eq]; iintro Hp_dst
        iapply Hcont $$ Hp_dst Hp_a %st' %hst'
      · iapply (LArgListWP_nil ctx.κ ci.γt ci.γf (threadWP pc0.env TermPost) ci.tid st.th)
        itrivial
    · iapply (lval_const_int ctx.κ ci.γt ci.γf (threadWP pc0.env TermPost) NoErrPost ci.tid st.th 1 u64Ty)
      itrivial

private theorem mutReborrow_loopBody_step {hlc : HasLC} {GF : BundledGFunctors}
    [InvGS_gen hlc GF] [BasicMemGS X86_64 GF] [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF] [LLBCBaseGS GF]
    {pc0 : ProgCtx X86_64}
    (hbundle : pc0.bundle = borrowsBundle) (hprog : pc0.env.prog = borrowsMonoProg)
    {ctx : AstFunCtx X86_64 GF pc0 SemCtx.empty}
    (hk : ctx.krate = borrowsCrate) (hp : ctx.ptrSize = 8)
    (htbl : ctx.tbl = borrowsTbl) (hmenv : ctx.κ.monoEnv = emptyMonoEnvOps)
    (hmfn_eq : ctx.mfn = mutReborrowLoopMfn) (hctx_sb : ctx.sb.argCount = 2)
    (hfn_dom0 : ∀ fnName func, pc0.env.prog.functions.get fnName = some func →
      ∃ fnPtr : MrThinPtr, FnPtrDomValid pc0.env fnName fnPtr)
    {ci : AstCallerInfo X86_64 ctx} {TermPost : TerminationInfo → IProp GF}
    (post : LAstPost X86_64 GF)
    (id1 : AllocId) (p1 : MrThinPtr)
    (id2 : AllocId) (p2 : MrThinPtr)
    (id3 : AllocId) (ba3 : Address)
    (id9 : AllocId) (ba9 : Address) (hba9 : 0 < ba9) (hal9 : al8.isAligned ba9 = true)
    (hinb9 : SpecInt.inBounds (ba9 + 16) .Unsigned (Target.ptrSize X86_64) = true)
    (id11 : AllocId) (ba11 : Address) (hba11 : 0 < ba11) (hal11 : al8.isAligned ba11 = true)
    (hinb11 : SpecInt.inBounds (ba11 + 16) .Unsigned (Target.ptrSize X86_64) = true)
    (x steps : UInt64) (hnoov : x.toNat + steps.toNat < 2 ^ 64)
    (fr_loop : StackFrame (BasicMem X86_64))
    (hsorted_loop : specMapSorted fr_loop.locals)
    (hget_none_loop : ∀ k, k ∈ ([4, 5, 6, 7, 8, 10] : List Nat) → fr_loop.locals.get { raw := mkName k } = none)
    (_hget1_loop : fr_loop.locals.get { raw := mkName 1 } = some { addr := p1.addr, provenance := some (id1, ()) })
    (hget2_loop : fr_loop.locals.get { raw := mkName 2 } = some { addr := p2.addr, provenance := some (id2, ()) })
    (hget3_loop : fr_loop.locals.get { raw := mkName 3 } = some ⟨ba3, some (id3, ())⟩)
    (hget9_loop : fr_loop.locals.get { raw := mkName 9 } = some ⟨ba9, some (id9, ())⟩)
    (hget11_loop : fr_loop.locals.get { raw := mkName 11 } = some ⟨ba11, some (id11, ())⟩)
    (th_loop : Thread (BasicMem X86_64))
    (hth_loop : th_loop = { stack := (ci.callers ++ [ci.caller_fr]) ++ [fr_loop], state := .Enabled, unwind_payloads := ci.up })
    (Back1 : MrValue → IProp GF)
    (loopBody : MiniRust.LLBC.Block)
    {reg3 reg6 reg7 : MiniRust.LLBC.Region}
    (hbody_eq : loopBody = { statements := [
      .StorageLive 4, .StorageLive 5,
      .Assign (llbcLocalU64 5) (.Use (.Copy (llbcLocalU64 2)) true),
      .Assign (llbcLocalBool 4) (.BinaryOp .Ne (.Move (llbcLocalU64 5))
        (.Const { kind := .Integer { ty := .Unsigned .U64, value := 0 }, ty := llbcU64 })),
      .Switch
        { scrutinee := .Move (llbcLocalBool 4),
          branches := [({ kind := .Bool false, ty := llbcBool }, 1)],
          fallback := 0 } [
        { statements := [
            .StorageDead 5, .StorageLive 6, .StorageLive 7,
            .Assign (llbcRefMutU64 7 reg7) (.Ref (llbcDerefLocalU64 3 .Mut reg3) .Mut),
            .Assign (llbcRefMutU64 6 reg6) (.Ref (llbcDerefLocalU64 7 .Mut reg7) .Mut),
            .Assign (llbcRefMutU64 3 reg3) (.Use (.Move (llbcRefMutU64 6 reg6)) true),
            .StorageDead 6, .StorageDead 7,
            .StorageLive 8,
            .Assign (llbcLocalU64 8) (.Use (.Copy (llbcDerefLocalU64 3 .Mut reg3)) true),
            .Call
              { func := .Regular { kind := .Fun 10, generics := { types := [llbcU64], constGenerics := [], traitRefs := llbcU64TraitRefs } },
                args := [.Copy (llbcLocalU64 8), .Const { kind := .Integer { ty := .Unsigned .U64, value := 1 }, ty := llbcU64 }] }
              { kind := .Local 9, ty := llbcTupleU64Bool } { statements := [.UndefinedBehavior] },
            .Assert
              { cond := .Move { kind := .Projection { kind := .Local 9, ty := llbcTupleU64Bool } (.Field none 1), ty := llbcBool },
                expected := false }
              { statements := [.UndefinedBehavior] },
            .Assign (llbcDerefLocalU64 3 .Mut reg3) (.Use (.Move { kind := .Projection { kind := .Local 9, ty := llbcTupleU64Bool } (.Field none 0), ty := llbcU64 }) true),
            .StorageDead 8, .StorageLive 10,
            .Assign (llbcLocalU64 10) (.Use (.Copy (llbcLocalU64 2)) true),
            .Call
              { func := .Regular { kind := .Fun 12, generics := { types := [llbcU64], constGenerics := [], traitRefs := llbcU64TraitRefs } },
                args := [.Copy (llbcLocalU64 10), .Const { kind := .Integer { ty := .Unsigned .U64, value := 1 }, ty := llbcU64 }] }
              { kind := .Local 11, ty := llbcTupleU64Bool } { statements := [.UndefinedBehavior] },
            .Assert
              { cond := .Move { kind := .Projection { kind := .Local 11, ty := llbcTupleU64Bool } (.Field none 1), ty := llbcBool },
                expected := false }
              { statements := [.UndefinedBehavior] },
            .Assign (llbcLocalU64 2) (.Use (.Move { kind := .Projection { kind := .Local 11, ty := llbcTupleU64Bool } (.Field none 0), ty := llbcU64 }) true),
            .StorageDead 10, .StorageDead 4] },
        { statements := [.Break 0] } ],
      .Continue 0] })
    (st_body : AstState X86_64 ctx ci loopBody.statements)
    (cont : Thread (BasicMem X86_64) → IProp GF) :
    let Inv : IProp GF := iprop(∃ cur_x cur_steps : UInt64,
      ⌜cur_x.toNat + cur_steps.toNat = x.toNat + steps.toNat⌝ ∗
      live_place_pts X86_64 pc0.env (stackPlace id2 p2.addr) (.own 1) (.Int (Int.ofNat cur_steps.toNat)) u64Ty ∗
      live_place_pts X86_64 pc0.env (stackPlace id3 ba3) (.own 1) (.Ptr (stackPlace id1 p1.addr).ptr) refMutU64Ty ∗
      borrowsMutRefD pc0.env u64Ty sz8 (stackPlace id1 p1.addr) (.Int (Int.ofNat cur_x.toNat)) Back1 ∗
      live_place_pts_uninit X86_64 pc0.env (stackPlace id9 ba9) (.own 1) tupleU64BoolTy ∗
      live_place_pts_uninit X86_64 pc0.env (stackPlace id11 ba11) (.own 1) tupleU64BoolTy)
    let Q_after : Thread (BasicMem X86_64) → IProp GF := fun th_brk => iprop(∃ id4 ba4 id5 ba5 fr_brk,
      ⌜th_brk = { stack := (ci.callers ++ [ci.caller_fr]) ++ [fr_brk], state := .Enabled, unwind_payloads := ci.up } ∧
        fr_brk.func = ctx.mfn ∧
        fr_brk.locals = (fr_loop.locals.insertOnly { raw := mkName 4 } ⟨ba4, some (id4, ())⟩).insertOnly { raw := mkName 5 } ⟨ba5, some (id5, ())⟩⌝ ∗
      stackSlotTok X86_64 id4 .Stack ba4 sz1 al0 ∗
      live_place_pts_uninit X86_64 pc0.env (stackPlace id4 ba4) (.own 1) .Bool ∗
      stackSlotTok X86_64 id5 .Stack ba5 sz8 al8 ∗
      live_place_pts_uninit X86_64 pc0.env (stackPlace id5 ba5) (.own 1) u64Ty ∗
      live_place_pts X86_64 pc0.env (stackPlace id2 p2.addr) (.own 1) (.Int 0) u64Ty ∗
      live_place_pts X86_64 pc0.env (stackPlace id3 ba3) (.own 1) (.Ptr (stackPlace id1 p1.addr).ptr) refMutU64Ty ∗
      borrowsMutRefD pc0.env u64Ty sz8 (stackPlace id1 p1.addr) (.Int (Int.ofNat (x + steps).toNat)) Back1 ∗
      live_place_pts_uninit X86_64 pc0.env (stackPlace id9 ba9) (.own 1) tupleU64BoolTy ∗
      live_place_pts_uninit X86_64 pc0.env (stackPlace id11 ba11) (.own 1) tupleU64BoolTy)
    alloc_info (T := X86_64) id2 .Stack p2.addr sz8 al8 -∗
    alloc_info (T := X86_64) id3 .Stack ba3 sz8 al8 -∗
    alloc_info (T := X86_64) id9 .Stack ba9 sz16 al8 -∗
    alloc_info (T := X86_64) id11 .Stack ba11 sz16 al8 -∗
    live_place_inbounds X86_64 (stackPlace id9 ba9) sz16 -∗
    live_place_inbounds X86_64 (stackPlace id11 ba11) sz16 -∗
    ⌜Thread.SameRuntime th_loop st_body.th⌝ -∗
    Inv -∗
    (▷ ∀ th_end, ⌜Thread.SameRuntime st_body.th th_end⌝ -∗ Inv -∗ cont th_end) -∗
    LAstWP ctx ci TermPost ci.entryMask loopBody.statements (astLoopPost ci post cont Q_after) st_body := by
  intro Inv Q_after
  iintro #Hinfo2 #Hinfo3 #Hinfo9 #Hinfo11 #Hinb9 #Hinb11 %hsr_body Hinv Hcont_rec
  subst hbody_eq
  have hcb : ctx.krate = borrowsCrate ∧ ctx.ptrSize = 8 := ⟨hk, hp⟩
  have hnot4 : Bool.or ((4 : Nat) == 0) (decide (4 ≤ ctx.sb.argCount)) = false := by rw [hctx_sb]; decide
  have hnot5 : Bool.or ((5 : Nat) == 0) (decide (5 ≤ ctx.sb.argCount)) = false := by rw [hctx_sb]; decide
  have hnot6 : Bool.or ((6 : Nat) == 0) (decide (6 ≤ ctx.sb.argCount)) = false := by rw [hctx_sb]; decide
  have hnot7 : Bool.or ((7 : Nat) == 0) (decide (7 ≤ ctx.sb.argCount)) = false := by rw [hctx_sb]; decide
  have hnot8 : Bool.or ((8 : Nat) == 0) (decide (8 ≤ ctx.sb.argCount)) = false := by rw [hctx_sb]; decide
  have hnot10 : Bool.or ((10 : Nat) == 0) (decide (10 ≤ ctx.sb.argCount)) = false := by rw [hctx_sb]; decide
  have mkLp : ∀ (frX : StackFrame (BasicMem X86_64)) (lid : Nat) (idX : AllocId) (baX : Address)
      (tyX : MiniRust.Ty) (szX : Specr.Size) (alX : Specr.Align),
      frX.func = ctx.mfn → frX.locals.get { raw := mkName lid } = some ⟨baX, some (idX, ())⟩ →
      ctx.mfn.locals.get { raw := mkName lid } = some tyX →
      alloc_info (T := X86_64) idX .Stack baX szX alX ⊢@{IProp GF} localPlace X86_64 frX lid idX baX tyX szX alX := by
    intro frX lid idX baX tyX szX alX hfnX hlocX hmfnX
    unfold localPlace; iintro H; isplitr
    · (ipureintro; exact ⟨by rw [hfnX]; exact hmfnX, hlocX⟩)
    · iexact H
  icases Hinv with ⟨%cx, %cs, %hsum, Hp2, Hp3, Hmut, Hun9, Hun11⟩
  rcases st_body.exists_frame with ⟨fr_b, hstb_eq, hfn_b, _⟩
  have hfr_b_locs : fr_b.locals = fr_loop.locals := by
    have hcl := Thread.SameRuntime.curFrame_locals_eq hsr_body
    rw [hth_loop, hstb_eq, List.getLast?_concat, List.getLast?_concat] at hcl
    dsimp only [Option.map] at hcl; exact Option.some.inj hcl
  -- [0] StorageLive 4
  iapply (last_storageLive_raw_fresh' hnot4 (hmfn_eq ▸ borrows_mutReborrowMfn_l4) borrows_bool_layout (by rw [hprog]; exact borrows_bool_wf _))
  iintro %fr_sl4 %⟨hst_sl4, _, _⟩
  have hfr_sl4_eq : fr_sl4 = fr_b := by
    have hrev := congrArg (fun th : Thread (BasicMem X86_64) => th.stack.reverse) (hst_sl4.symm.trans hstb_eq)
    simp only [List.reverse_append, List.reverse_singleton, List.singleton_append, List.cons.injEq] at hrev; exact hrev.1
  isplitr; · (ipureintro; rw [hfr_sl4_eq, hfr_b_locs]; exact hget_none_loop 4 (by decide))
  iintro %id4 %ba4 %fr4 %st_b1 %⟨_, _, _, _, hfn4, hloc4, hother4, hst_b1⟩ Htok4 Hun4
  irevert Hun4; rw [borrows_stackPlace_widen_eq]; iintro Hun4
  icases stackSlotTok_extract_info id4 .Stack ba4 sz1 al0 $$ Htok4 with ⟨Htok4, #Hinfo4⟩
  -- [1] StorageLive 5
  iapply (last_storageLive_raw_fresh' hnot5 (hmfn_eq ▸ borrows_mutReborrowMfn_l5) borrows_u64_layout (by rw [hprog]; exact borrows_u64_wf _))
  iintro %fr_sl5 %⟨hst_sl5, _, _⟩
  have hfr_sl5_eq : fr_sl5 = fr4 := by
    have hrev := congrArg (fun th : Thread (BasicMem X86_64) => th.stack.reverse) (hst_sl5.symm.trans hst_b1)
    simp only [List.reverse_append, List.reverse_singleton, List.singleton_append, List.cons.injEq] at hrev; exact hrev.1
  isplitr; · (ipureintro; rw [hfr_sl5_eq, hother4 _ (by decide), hfr_sl4_eq, hfr_b_locs]; exact hget_none_loop 5 (by decide))
  iintro %id5 %ba5 %fr5 %st_b2 %⟨_, _, _, _, hfn5, hloc5, hother5, hst_b2⟩ Htok5 Hun5
  irevert Hun5; rw [borrows_stackPlace_widen_eq]; iintro Hun5
  icases stackSlotTok_extract_info id5 .Stack ba5 sz8 al8 $$ Htok5 with ⟨Htok5, #Hinfo5⟩
  -- [2] _5 := Copy(_2)
  have hget2_b2 : fr5.locals.get { raw := mkName 2 } = some { addr := p2.addr, provenance := some (id2, ()) } := by
    rw [hother5 _ (by decide), hfr_sl5_eq, hother4 _ (by decide), hfr_sl4_eq, hfr_b_locs]; exact hget2_loop
  have hget5_b2 : fr5.locals.get { raw := mkName 5 } = some ⟨ba5, some (id5, ())⟩ := by
    rw [hloc5]; exact LLBC.IrisExt.specMap_get_insertOnly_self _ _ _
  ihave #Hlp5_b2 := mkLp fr5 5 id5 ba5 u64Ty sz8 al8 hfn5 hget5_b2 (hmfn_eq ▸ borrows_mutReborrowMfn_l5) $$ Hinfo5
  ihave #Hlp2_b2 := mkLp fr5 2 id2 p2.addr u64Ty sz8 al8 hfn5 hget2_b2 (hmfn_eq ▸ borrows_mutReborrowMfn_l2) $$ Hinfo2
  iapply (borrows_step_copyLocal_u64 (ctx := ctx) (ci := ci) (st := st_b2)
    hbundle hprog hcb 5 2 true fr5 (by rw [hst_b2, Thread.curFrame_append_singleton])
    id5 ba5 sz8 al8 id2 p2.addr sz8 al8 (Int.ofNat cs.toNat) (borrows_u64_canRepresent _ cs.toBitVec.isLt)) $$
    Hlp5_b2 Hlp2_b2 Hun5 Hp2
  iintro Hp5 Hp2 %st_b3 %hst_b3
  rcases borrows_sameRuntime_frame hst_b3 hst_b2 with ⟨fr_b3, hst_b3_eq, hfn_b3, hloc_b3⟩
  have hfn_b3' : fr_b3.func = ctx.mfn := hfn_b3.trans hfn5
  have hget4_b3 : fr_b3.locals.get { raw := mkName 4 } = some ⟨ba4, some (id4, ())⟩ := by
    rw [hloc_b3, hother5 _ (by decide), hfr_sl5_eq, hloc4]; exact LLBC.IrisExt.specMap_get_insertOnly_self _ _ _
  have hget5_b3 : fr_b3.locals.get { raw := mkName 5 } = some ⟨ba5, some (id5, ())⟩ := by
    rw [hloc_b3]; exact hget5_b2
  ihave #Hlp4_b3 := mkLp fr_b3 4 id4 ba4 .Bool sz1 al0 hfn_b3' hget4_b3 (hmfn_eq ▸ borrows_mutReborrowMfn_l4) $$ Hinfo4
  ihave #Hlp5_b3 := mkLp fr_b3 5 id5 ba5 u64Ty sz8 al8 hfn_b3' hget5_b3 (hmfn_eq ▸ borrows_mutReborrowMfn_l5) $$ Hinfo5
  -- [3] _4 := Bin(.Ne, Move(_5), Const(0:u64))
  iapply (borrows_step_ne_u64_zero (ctx := ctx) (ci := ci) (st := st_b3)
    hbundle hprog hcb 4 5 fr_b3 (by rw [hst_b3_eq, Thread.curFrame_append_singleton])
    id4 ba4 sz1 al0 id5 ba5 sz8 al8 cs) $$
    Hlp4_b3 Hlp5_b3 Hun4 Hp5
  iintro Hp4 Hun5 %st_b4 %hst_b4
  rcases borrows_sameRuntime_frame hst_b4 hst_b3_eq with ⟨fr_b4, hst_b4_eq, hfn_b4, hloc_b4⟩
  have hfn_b4' : fr_b4.func = ctx.mfn := hfn_b4.trans hfn_b3'
  -- [4] Switch(Move(_4))
  let Q_sw : Thread (BasicMem X86_64) → IProp GF := fun th_sw => iprop(∃ fr_sw,
    ⌜cs ≠ 0 ∧
      th_sw = { stack := (ci.callers ++ [ci.caller_fr]) ++ [fr_sw], state := .Enabled, unwind_payloads := ci.up } ∧
      fr_sw.func = ctx.mfn ∧ fr_sw.locals = fr_loop.locals⌝ ∗
    live_place_pts X86_64 pc0.env (stackPlace id2 p2.addr) (.own 1) (.Int (Int.ofNat (cs - 1).toNat)) u64Ty ∗
    live_place_pts X86_64 pc0.env (stackPlace id3 ba3) (.own 1) (.Ptr (stackPlace id1 p1.addr).ptr) refMutU64Ty ∗
    borrowsMutRefD pc0.env u64Ty sz8 (stackPlace id1 p1.addr) (.Int (Int.ofNat (cx + 1).toNat)) Back1 ∗
    live_place_pts_uninit X86_64 pc0.env (stackPlace id9 ba9) (.own 1) tupleU64BoolTy ∗
    live_place_pts_uninit X86_64 pc0.env (stackPlace id11 ba11) (.own 1) tupleU64BoolTy)
  iapply (last_switch_bool' (show operandTy (.Move (llbcLocalBool 4)) = .Scalar .Bool from rfl) Q_sw)
  iintro %mSw %mmSw %⟨hop_sw, hvi_sw⟩
  rw [hk, hp, hbundle] at hop_sw
  rw [hbundle, hprog] at hvi_sw
  rw [borrows_opLowers_moveLocal hop_sw] at hvi_sw
  rw [borrows_valueInst_loadLocal hvi_sw]
  have hget4_b4 : fr_b4.locals.get { raw := mkName 4 } = some ⟨ba4, some (id4, ())⟩ := by
    rw [hloc_b4]; exact hget4_b3
  have Hlv_sw : iprop(localPlace X86_64 fr_b4 4 id4 ba4 .Bool sz1 al0 ∗
        live_place_pts X86_64 pc0.env (stackPlace id4 ba4) (.own 1) (.Bool (decide (cs ≠ 0))) .Bool) ⊢@{IProp GF}
      LValWP ctx.κ ci.γt ci.γf (threadWP pc0.env TermPost) NoErrPost ci.tid ⊤ ci.entryMask ci.entryMask st_b4.th
        (.Load (.Local ⟨mkName 4⟩))
        (fun v ty => iprop(⌜v = .Bool (decide (cs ≠ 0)) ∧ ty = .Bool⌝ ∗
          live_place_pts X86_64 pc0.env (stackPlace id4 ba4) (.own 1) (.Bool (decide (cs ≠ 0))) .Bool)) := by
    refine lval_load_noSafePtrs_live ctx.κ ci.γt ci.γf (threadWP pc0.env TermPost) NoErrPost ci.tid
      st_b4.th (.Local ⟨mkName 4⟩) _ _ ?_
    iintro ⟨#Hlp_4, Hpt_4⟩
    ihave Hpl_4 := lplace_local ctx.κ ci.γt ci.γf (threadWP pc0.env TermPost) NoErrPost ci.tid st_b4.th fr_b4 4 id4 ba4
      .Bool sz1 al0 (by rw [hst_b4_eq, Thread.curFrame_append_singleton]) $$ Hlp_4
    iapply (LPlaceWP_wand ctx.κ ci.γt ci.γf (threadWP pc0.env TermPost) NoErrPost ci.tid) $$ [Hpt_4] Hpl_4
    iintro %p4s %t4s ⟨%hp4s, %ht4s⟩; subst hp4s ht4s
    iexists (.own 1), (.Bool (decide (cs ≠ 0)))
    isplitr; · (ipureintro; exact ⟨by rw [hprog]; exact borrows_bool_wf _, by cbv⟩)
    isplitl [Hpt_4]; · iexact Hpt_4
    iintro Hpt_4'
    isplitr
    · ipureintro; exact ⟨rfl, rfl⟩
    iexact Hpt_4'
  ihave #Hlp4_b4 := mkLp fr_b4 4 id4 ba4 .Bool sz1 al0 hfn_b4' hget4_b4 (hmfn_eq ▸ borrows_mutReborrowMfn_l4) $$ Hinfo4
  ihave Hlv_sw' := Hlv_sw $$ [Hp4]
  · iframe Hlp4_b4 Hp4
  iapply (LValWP_wand ctx.κ ci.γt ci.γf (threadWP pc0.env TermPost) NoErrPost ci.tid) $$
    [Htok4 Htok5 Hun5 Hp2 Hp3 Hmut Hun9 Hun11 Hcont_rec] Hlv_sw'
  iintro %v_sw %ty_sw ⟨⟨%hv_sw, %hty_sw⟩, Hp4⟩; subst hv_sw hty_sw
  by_cases hcs_zero : cs = 0
  · subst hcs_zero
    have hdec_f : decide ((0 : UInt64) ≠ 0) = false := rfl
    rw [hdec_f]
    iexists false, { statements := [.Break 0] }
    isplitr; · (ipureintro; exact ⟨rfl, rfl, rfl⟩)
    isplitr [Hcont_rec]
    · iintro %st_br %hst_br
      rcases borrows_sameRuntime_frame hst_br hst_b4_eq with ⟨fr_br, hst_br_eq, hfn_br, hloc_br⟩
      have hfn_br' : fr_br.func = ctx.mfn := hfn_br.trans hfn_b4'
      have hloc_br_eq : fr_br.locals =
          (fr_loop.locals.insertOnly { raw := mkName 4 } ⟨ba4, some (id4, ())⟩).insertOnly
            { raw := mkName 5 } ⟨ba5, some (id5, ())⟩ := by
        rw [hloc_br, hloc_b4, hloc_b3, hloc5, hfr_sl5_eq, hloc4, hfr_sl4_eq, hfr_b_locs]
      have hcx_eq : cx = x + steps := by
        have hsum0 : cx.toNat = x.toNat + steps.toNat := by simpa using hsum
        cases cx with | ofBitVec bvcx =>
        cases x with | ofBitVec bvx =>
        cases steps with | ofBitVec bvs =>
        congr 1; apply BitVec.eq_of_toNat_eq
        change bvcx.toNat = (bvx.toNat + bvs.toNat) % 2 ^ 64
        change bvcx.toNat = bvx.toNat + bvs.toNat at hsum0
        rw [hsum0, Nat.mod_eq_of_lt (by have := hnoov; exact this)]
      iapply last_break_switchBranch'
      iintro %th_brk %hsr_brk
      rcases borrows_sameRuntime_frame hsr_brk hst_br_eq with ⟨fr_brk, hst_brk_eq, hfn_brk, hloc_brk⟩
      have hfn_brk' : fr_brk.func = ctx.mfn := hfn_brk.trans hfn_br'
      have hloc_brk_eq : fr_brk.locals =
          (fr_loop.locals.insertOnly { raw := mkName 4 } ⟨ba4, some (id4, ())⟩).insertOnly
            { raw := mkName 5 } ⟨ba5, some (id5, ())⟩ := by
        rw [hloc_brk, hloc_br_eq]
      ihave Hun4_f := live_place_pts_to_uninit pc0.env (stackPlace id4 ba4) (.own 1) (.Bool false) .Bool $$ Hp4
      dsimp only [Q_after]
      iexists id4, ba4, id5, ba5, fr_brk
      isplitr; · (ipureintro; exact ⟨hst_brk_eq, hfn_brk', hloc_brk_eq⟩)
      have hz0 : Int.ofNat (0 : UInt64).toNat = 0 := rfl
      irevert Hp2; rw [hcx_eq, hz0]; iintro Hp2
      iframe Htok4 Hun4_f Htok5 Hun5 Hp2 Hp3 Hmut Hun9 Hun11
    · iintro %th_sw %st_rest %hsr_sw Hq_sw
      icases Hq_sw with ⟨%fr_sw, %⟨hcs_ne, _⟩, _⟩
      exact absurd rfl hcs_ne
  · have hdec_t : decide (cs ≠ 0) = true := decide_eq_true hcs_zero
    rw [hdec_t]
    iexists true, _
    isplitr; · (ipureintro; exact ⟨rfl, rfl, rfl⟩)
    isplitr [Hcont_rec]
    · iintro %st_br %hst_br
      rcases borrows_sameRuntime_frame hst_br hst_b4_eq with ⟨fr_br, hst_br_eq, hfn_br, hloc_br⟩
      have hfn_br' : fr_br.func = ctx.mfn := hfn_br.trans hfn_b4'
      have hloc_br_eq : fr_br.locals =
          (fr_loop.locals.insertOnly { raw := mkName 4 } ⟨ba4, some (id4, ())⟩).insertOnly
            { raw := mkName 5 } ⟨ba5, some (id5, ())⟩ := by
        rw [hloc_br, hloc_b4, hloc_b3, hloc5, hfr_sl5_eq, hloc4, hfr_sl4_eq, hfr_b_locs]
      -- [br.0] StorageDead 5
      iapply (borrows_step_dead_uninit (by rw [hst_br_eq]; exact Thread.SameRuntime_refl)
          hst_br_eq hnot5 (hmfn_eq ▸ borrows_mutReborrowMfn_l5)
          borrows_u64_layout (by rw [hprog]; exact borrows_u64_wf _) id5 ba5
          (fr_loop.locals.insertOnly { raw := mkName 4 } ⟨ba4, some (id4, ())⟩) hloc_br_eq
          (by rw [LLBC.IrisExt.specMap_get_insertOnly_ne]; exact hget_none_loop 5 (by decide); decide))
      isplitl [Htok5]; · iexact Htok5
      isplitl [Hun5]; · iexact Hun5
      iintro %fr_d5 %st_d5 %⟨hfn_d5, hloc_d5, hst_d5_eq⟩
      -- [br.1] StorageLive 6
      iapply (last_storageLive_raw_fresh' hnot6 (hmfn_eq ▸ borrows_mutReborrowMfn_l6) borrows_refMutU64_layout (by rw [hprog]; exact borrows_refMutU64_wf _))
      iintro %fr_sl6 %⟨hst_sl6, _, _⟩
      have hfr_sl6_eq : fr_sl6 = fr_d5 := by
        have hrev := congrArg (fun th : Thread (BasicMem X86_64) => th.stack.reverse) (hst_sl6.symm.trans hst_d5_eq)
        simp only [List.reverse_append, List.reverse_singleton, List.singleton_append, List.cons.injEq] at hrev; exact hrev.1
      isplitr; · (ipureintro; rw [hfr_sl6_eq, hloc_d5, LLBC.IrisExt.specMap_get_insertOnly_ne]; exact hget_none_loop 6 (by decide); decide)
      iintro %id6 %ba6 %fr6 %st_d6' %⟨_, _, _, _, hfn6, hloc6, hother6, hst6⟩ Htok6 Hun6
      irevert Hun6; rw [borrows_stackPlace_widen_eq]; iintro Hun6
      icases stackSlotTok_extract_info id6 .Stack ba6 sz8 al8 $$ Htok6 with ⟨Htok6, #Hinfo6⟩
      -- [br.2] StorageLive 7
      iapply (last_storageLive_raw_fresh' hnot7 (hmfn_eq ▸ borrows_mutReborrowMfn_l7) borrows_refMutU64_layout (by rw [hprog]; exact borrows_refMutU64_wf _))
      iintro %fr_sl7 %⟨hst_sl7, _, _⟩
      have hfr_sl7_eq : fr_sl7 = fr6 := by
        have hrev := congrArg (fun th : Thread (BasicMem X86_64) => th.stack.reverse) (hst_sl7.symm.trans hst6)
        simp only [List.reverse_append, List.reverse_singleton, List.singleton_append, List.cons.injEq] at hrev; exact hrev.1
      isplitr; · (ipureintro; rw [hfr_sl7_eq, hother6 _ (by decide), hfr_sl6_eq, hloc_d5, LLBC.IrisExt.specMap_get_insertOnly_ne]; exact hget_none_loop 7 (by decide); decide)
      iintro %id7 %ba7 %fr7 %st7 %⟨_, _, _, _, hfn7, hloc7, hother7, hst7⟩ Htok7 Hun7
      irevert Hun7; rw [borrows_stackPlace_widen_eq]; iintro Hun7
      icases stackSlotTok_extract_info id7 .Stack ba7 sz8 al8 $$ Htok7 with ⟨Htok7, #Hinfo7⟩
      have hget3_7 : fr7.locals.get { raw := mkName 3 } = some ⟨ba3, some (id3, ())⟩ := by
        rw [hother7 _ (by decide), hfr_sl7_eq, hother6 _ (by decide), hfr_sl6_eq, hloc_d5, LLBC.IrisExt.specMap_get_insertOnly_ne]; exact hget3_loop; decide
      have hget7_7 : fr7.locals.get { raw := mkName 7 } = some ⟨ba7, some (id7, ())⟩ := by
        rw [hloc7]; exact LLBC.IrisExt.specMap_get_insertOnly_self _ _ _
      ihave #Hlp7_7 := mkLp fr7 7 id7 ba7 refMutU64Ty sz8 al8 hfn7 hget7_7 (hmfn_eq ▸ borrows_mutReborrowMfn_l7) $$ Hinfo7
      ihave #Hlp3_7 := mkLp fr7 3 id3 ba3 refMutU64Ty sz8 al8 hfn7 hget3_7 (hmfn_eq ▸ borrows_mutReborrowMfn_l3) $$ Hinfo3
      -- [br.3] _7 := Ref((*_3), .Mut)
      iapply (borrows_step_reborrow_mut_u64 (ctx := ctx) (ci := ci) (st := st7)
        hbundle hprog hcb 7 3 .Mut (Or.inl rfl) fr7 (by rw [hst7, Thread.curFrame_append_singleton])
        id7 ba7 sz8 al8 id3 ba3 sz8 al8 (stackPlace id1 p1.addr) (.Int (Int.ofNat cx.toNat)) Back1) $$
        Hlp7_7 Hlp3_7 Hun7 Hp3 Hmut
      iintro Hp7 Hp3 Hmut %st8 %hst8
      rcases borrows_sameRuntime_frame hst8 hst7 with ⟨fr8, hst8_eq, hfn8, hloc8⟩
      have hfn8' : fr8.func = ctx.mfn := hfn8.trans hfn7
      have hget6_8 : fr8.locals.get { raw := mkName 6 } = some ⟨ba6, some (id6, ())⟩ := by
        rw [hloc8, hother7 _ (by decide), hfr_sl7_eq, hloc6]; exact LLBC.IrisExt.specMap_get_insertOnly_self _ _ _
      have hget7_8 : fr8.locals.get { raw := mkName 7 } = some ⟨ba7, some (id7, ())⟩ := by
        rw [hloc8]; exact hget7_7
      ihave #Hlp6_8 := mkLp fr8 6 id6 ba6 refMutU64Ty sz8 al8 hfn8' hget6_8 (hmfn_eq ▸ borrows_mutReborrowMfn_l6) $$ Hinfo6
      ihave #Hlp7_8 := mkLp fr8 7 id7 ba7 refMutU64Ty sz8 al8 hfn8' hget7_8 (hmfn_eq ▸ borrows_mutReborrowMfn_l7) $$ Hinfo7
      -- [br.4] _6 := Ref((*_7), .Mut)
      iapply (borrows_step_reborrow_mut_u64 (ctx := ctx) (ci := ci) (st := st8)
        hbundle hprog hcb 6 7 .Mut (Or.inl rfl) fr8 (by rw [hst8_eq, Thread.curFrame_append_singleton])
        id6 ba6 sz8 al8 id7 ba7 sz8 al8 (stackPlace id1 p1.addr) (.Int (Int.ofNat cx.toNat)) Back1) $$
        Hlp6_8 Hlp7_8 Hun6 Hp7 Hmut
      iintro Hp6 Hp7 Hmut %st9 %hst9
      rcases borrows_sameRuntime_frame hst9 hst8_eq with ⟨fr9, hst9_eq, hfn9, hloc9⟩
      have hfn9' : fr9.func = ctx.mfn := hfn9.trans hfn8'
      have hget3_9 : fr9.locals.get { raw := mkName 3 } = some ⟨ba3, some (id3, ())⟩ := by
        rw [hloc9, hloc8]; exact hget3_7
      have hget6_9 : fr9.locals.get { raw := mkName 6 } = some ⟨ba6, some (id6, ())⟩ := by
        rw [hloc9]; exact hget6_8
      ihave #Hlp3_9 := mkLp fr9 3 id3 ba3 refMutU64Ty sz8 al8 hfn9' hget3_9 (hmfn_eq ▸ borrows_mutReborrowMfn_l3) $$ Hinfo3
      ihave #Hlp6_9 := mkLp fr9 6 id6 ba6 refMutU64Ty sz8 al8 hfn9' hget6_9 (hmfn_eq ▸ borrows_mutReborrowMfn_l6) $$ Hinfo6
      -- [br.5] _3 := Move(_6)
      iapply (borrows_step_moveLocal_refMutU64_live (ctx := ctx) (ci := ci) (st := st9)
        hbundle hprog hcb 3 6 true fr9 (by rw [hst9_eq, Thread.curFrame_append_singleton])
        id3 ba3 sz8 al8 id6 ba6 sz8 al8 (stackPlace id1 p1.addr) (.Ptr (stackPlace id1 p1.addr).ptr) (.Int (Int.ofNat cx.toNat)) Back1 rfl) $$
        Hlp3_9 Hlp6_9 Hp3 Hp6 Hmut
      iintro Hp3 Hun6 Hmut %st10 %hst10
      rcases borrows_sameRuntime_frame hst10 hst9_eq with ⟨fr10, hst10_eq, hfn10, hloc10⟩
      have hfn10' : fr10.func = ctx.mfn := hfn10.trans hfn9'
      -- [br.6] StorageDead 6
      have hloc10_6 : fr10.locals = ((fr_loop.locals.insertOnly { raw := mkName 4 } ⟨ba4, some (id4, ())⟩).insertOnly
          { raw := mkName 7 } ⟨ba7, some (id7, ())⟩).insertOnly { raw := mkName 6 } ⟨ba6, some (id6, ())⟩ := by
        rw [hloc10, hloc9, hloc8, hloc7, hfr_sl7_eq, hloc6, hfr_sl6_eq, hloc_d5]
        exact LLBC.IrisExt.specMap_insertOnly_comm_of_sorted _ (by decide) _ _
          (LLBC.IrisExt.specMapSorted_insertOnly _ _ _ hsorted_loop)
      iapply (borrows_step_dead_uninit (by rw [hst10_eq]; exact Thread.SameRuntime_refl)
        hst10_eq hnot6 (hmfn_eq ▸ borrows_mutReborrowMfn_l6) borrows_refMutU64_layout (by rw [hprog]; exact borrows_refMutU64_wf _)
        id6 ba6 ((fr_loop.locals.insertOnly { raw := mkName 4 } ⟨ba4, some (id4, ())⟩).insertOnly
          { raw := mkName 7 } ⟨ba7, some (id7, ())⟩)
        hloc10_6
        (by rw [LLBC.IrisExt.specMap_get_insertOnly_ne, LLBC.IrisExt.specMap_get_insertOnly_ne]; exact hget_none_loop 6 (by decide); decide; decide))
      isplitl [Htok6]; · iexact Htok6
      isplitl [Hun6]; · iexact Hun6
      iintro %fr_d6 %st_d6 %⟨hfn_d6, hloc_d6, hst_d6_eq⟩
      -- [br.7] StorageDead 7
      iapply (borrows_step_dead_live (by rw [hst_d6_eq]; exact Thread.SameRuntime_refl)
        hst_d6_eq hnot7 (hmfn_eq ▸ borrows_mutReborrowMfn_l7) borrows_refMutU64_layout (by rw [hprog]; exact borrows_refMutU64_wf _)
        id7 ba7 (.Ptr (stackPlace id1 p1.addr).ptr) (fr_loop.locals.insertOnly { raw := mkName 4 } ⟨ba4, some (id4, ())⟩)
        hloc_d6
        (by rw [LLBC.IrisExt.specMap_get_insertOnly_ne]; exact hget_none_loop 7 (by decide); decide))
      isplitl [Htok7]; · iexact Htok7
      isplitl [Hp7]; · iexact Hp7
      iintro %fr_d7 %st_d7 %⟨hfn_d7, hloc_d7, hst_d7_eq⟩
      -- [br.8] StorageLive 8
      iapply (last_storageLive_raw_fresh' hnot8 (hmfn_eq ▸ borrows_mutReborrowMfn_l8) borrows_u64_layout (by rw [hprog]; exact borrows_u64_wf _))
      iintro %fr_sl8 %⟨hst_sl8, _, _⟩
      have hfr_sl8_eq : fr_sl8 = fr_d7 := by
        have hrev := congrArg (fun th : Thread (BasicMem X86_64) => th.stack.reverse) (hst_sl8.symm.trans hst_d7_eq)
        simp only [List.reverse_append, List.reverse_singleton, List.singleton_append, List.cons.injEq] at hrev; exact hrev.1
      isplitr; · (ipureintro; rw [hfr_sl8_eq, hloc_d7, LLBC.IrisExt.specMap_get_insertOnly_ne]; exact hget_none_loop 8 (by decide); decide)
      iintro %id8 %ba8 %fr8b %st8b %⟨_, _, _, _, hfn8b, hloc8b, hother8b, hst8b⟩ Htok8 Hun8
      irevert Hun8; rw [borrows_stackPlace_widen_eq]; iintro Hun8
      icases stackSlotTok_extract_info id8 .Stack ba8 sz8 al8 $$ Htok8 with ⟨Htok8, #Hinfo8⟩
      -- Unpack Hmut
      iunfold borrowsMutRefD at Hmut
      iunfold mutRefHandle at Hmut
      icases Hmut with ⟨⟨Hp1, #Hinb1'⟩, Hback1⟩
      have hget8_8b : fr8b.locals.get { raw := mkName 8 } = some ⟨ba8, some (id8, ())⟩ := by
        rw [hloc8b]; exact LLBC.IrisExt.specMap_get_insertOnly_self _ _ _
      have hget3_8b : fr8b.locals.get { raw := mkName 3 } = some ⟨ba3, some (id3, ())⟩ := by
        rw [hother8b _ (by decide), hfr_sl8_eq, hloc_d7, LLBC.IrisExt.specMap_get_insertOnly_ne]; exact hget3_loop; decide
      have hget9_8b : fr8b.locals.get { raw := mkName 9 } = some ⟨ba9, some (id9, ())⟩ := by
        rw [hother8b _ (by decide), hfr_sl8_eq, hloc_d7, LLBC.IrisExt.specMap_get_insertOnly_ne]; exact hget9_loop; decide
      have hget11_8b : fr8b.locals.get { raw := mkName 11 } = some ⟨ba11, some (id11, ())⟩ := by
        rw [hother8b _ (by decide), hfr_sl8_eq, hloc_d7, LLBC.IrisExt.specMap_get_insertOnly_ne]; exact hget11_loop; decide
      have hget2_8b : fr8b.locals.get { raw := mkName 2 } = some { addr := p2.addr, provenance := some (id2, ()) } := by
        rw [hother8b _ (by decide), hfr_sl8_eq, hloc_d7, LLBC.IrisExt.specMap_get_insertOnly_ne]; exact hget2_loop; decide
      have hget4_8b : fr8b.locals.get { raw := mkName 4 } = some ⟨ba4, some (id4, ())⟩ := by
        rw [hother8b _ (by decide), hfr_sl8_eq, hloc_d7]; exact LLBC.IrisExt.specMap_get_insertOnly_self _ _ _
      ihave #Hlp8_8b := mkLp fr8b 8 id8 ba8 u64Ty sz8 al8 hfn8b hget8_8b (hmfn_eq ▸ borrows_mutReborrowMfn_l8) $$ Hinfo8
      ihave #Hlp3_8b := mkLp fr8b 3 id3 ba3 refMutU64Ty sz8 al8 hfn8b hget3_8b (hmfn_eq ▸ borrows_mutReborrowMfn_l3) $$ Hinfo3
      -- [br.9] _8 := Copy(*_3)
      iapply (borrows_step_copyDeref_u64 (ctx := ctx) (ci := ci) (st := st8b)
        hbundle hprog hcb 8 3 .Mut true fr8b (by rw [hst8b, Thread.curFrame_append_singleton])
        id8 ba8 sz8 al8 id3 ba3 sz8 al8 refMutU64Ty (stackPlace id1 p1.addr) (Int.ofNat cx.toNat)
        rfl (borrows_u64_canRepresent _ cx.toBitVec.isLt) (Or.inl rfl)) $$
        Hlp8_8b Hlp3_8b Hun8 Hp3 Hp1 Hinb1'
      iintro Hp8 Hp3 Hp1 %st9b %hst9b
      rcases borrows_sameRuntime_frame hst9b hst8b with ⟨fr9b, hst9b_eq, hfn9b, hloc9b⟩
      have hfn9b' : fr9b.func = ctx.mfn := hfn9b.trans hfn8b
      have hget8_9b : fr9b.locals.get { raw := mkName 8 } = some ⟨ba8, some (id8, ())⟩ := by rw [hloc9b]; exact hget8_8b
      have hget9_9b : fr9b.locals.get { raw := mkName 9 } = some ⟨ba9, some (id9, ())⟩ := by rw [hloc9b]; exact hget9_8b
      ihave #Hlp8_9b := mkLp fr9b 8 id8 ba8 u64Ty sz8 al8 hfn9b' hget8_9b (hmfn_eq ▸ borrows_mutReborrowMfn_l8) $$ Hinfo8
      -- [br.10] _9 := Call(add_with_overflow, [Copy(_8), 1])
      iapply (borrows_step_call_u64_arith1 hbundle hprog hk hp htbl hmenv hfn_dom0 10 .Add addOverflowMfn
        (Or.inl ⟨rfl, rfl, rfl⟩) 9 8 fr9b hst9b_eq
        id9 ba9 (hmfn_eq ▸ borrows_mutReborrowMfn_l9) hget9_9b id8 ba8 sz8 al8 cx) $$
        Hlp8_9b Hun9 Hp8
      iintro Hp9 Hp8 %st10b %hst10b
      have hcs_pos : 0 < cs.toNat := Nat.pos_of_ne_zero (fun h0 => hcs_zero (by cases cs with | ofBitVec bvc => exact congrArg UInt64.ofBitVec (BitVec.eq_of_toNat_eq h0)))
      have hcx1_lt : cx.toNat + 1 < 2 ^ 64 := by omega
      have hraw_add : ovRaw .Add cx 1 = Int.ofNat (cx.toNat + 1) := by
        dsimp only [ovRaw, ovRawInt]; rw [show (1 : UInt64).toNat = 1 from rfl]; exact (Int.natCast_add _ _).symm
      have hcan_add : u64IntTy.canRepresent (ovRaw .Add cx 1) = true := by
        rw [hraw_add]; exact borrows_u64_canRepresent _ hcx1_lt
      have hbr_add : u64IntTy.bringInBounds (ovRaw .Add cx 1) = Int.ofNat (cx + 1).toNat := by
        rw [hraw_add]; change u64IntTy.bringInBounds (Int.ofNat (cx.toNat + 1)) = _
        rw [show Int.ofNat (cx.toNat + 1) = ((cx.toNat + 1 : Nat) : Int) from rfl,
          borrows_u64_bringInBounds_of_bounds (Int.natCast_nonneg _) (by omega),
          UInt64.toNat_add, show (1 : UInt64).toNat = 1 from rfl, Nat.mod_eq_of_lt hcx1_lt]; rfl
      irevert Hp9; rw [hcan_add, Bool.not_true, hbr_add]; iintro Hp9
      rcases borrows_sameRuntime_frame hst10b hst9b_eq with ⟨fr10b, hst10b_eq, hfn10b, hloc10b⟩
      have hfn10b' : fr10b.func = ctx.mfn := hfn10b.trans hfn9b'
      have hget9_10b : fr10b.locals.get { raw := mkName 9 } = some ⟨ba9, some (id9, ())⟩ := by rw [hloc10b]; exact hget9_9b
      ihave #Hlp9_10b := mkLp fr10b 9 id9 ba9 tupleU64BoolTy sz16 al8 hfn10b' hget9_10b (hmfn_eq ▸ borrows_mutReborrowMfn_l9) $$ Hinfo9
      -- [br.11] Assert(!_9.f1)
      iapply (borrows_step_assert_tupleU64Bool_false (ctx := ctx) (ci := ci) (st := st10b)
        hbundle hprog hcb 9 llbcTupleU64Bool { statements := [.UndefinedBehavior] }
        rfl rfl rfl fr10b (by rw [hst10b_eq, Thread.curFrame_append_singleton])
        id9 ba9 sz16 al8 (Int.ofNat (cx + 1).toNat) hba9 hal9 hinb9) $$
        Hlp9_10b Hp9 Hinb9
      iintro Hp9 %st11b %hst11b
      rcases borrows_sameRuntime_frame hst11b hst10b_eq with ⟨fr11b, hst11b_eq, hfn11b, hloc11b⟩
      have hfn11b' : fr11b.func = ctx.mfn := hfn11b.trans hfn10b'
      have hget3_11b : fr11b.locals.get { raw := mkName 3 } = some ⟨ba3, some (id3, ())⟩ := by
        rw [hloc11b, hloc10b, hloc9b]; exact hget3_8b
      have hget9_11b : fr11b.locals.get { raw := mkName 9 } = some ⟨ba9, some (id9, ())⟩ := by rw [hloc11b]; exact hget9_10b
      ihave #Hlp3_11b := mkLp fr11b 3 id3 ba3 refMutU64Ty sz8 al8 hfn11b' hget3_11b (hmfn_eq ▸ borrows_mutReborrowMfn_l3) $$ Hinfo3
      ihave #Hlp9_11b := mkLp fr11b 9 id9 ba9 tupleU64BoolTy sz16 al8 hfn11b' hget9_11b (hmfn_eq ▸ borrows_mutReborrowMfn_l9) $$ Hinfo9
      have hcx1_b : (cx + 1).toNat < 2 ^ 64 := (cx + 1).toBitVec.isLt
      -- [br.12] (*_3) := Move(_9.f0)
      iapply (borrows_step_derefStore_field0_u64 (ctx := ctx) (ci := ci) (st := st11b)
        hbundle hprog hcb 3 9 .Mut llbcTupleU64Bool true rfl rfl rfl
        fr11b (by rw [hst11b_eq, Thread.curFrame_append_singleton])
        id3 ba3 sz8 al8 id9 ba9 sz16 al8 (stackPlace id1 p1.addr) (Int.ofNat cx.toNat) (Int.ofNat (cx + 1).toNat) false
        rfl (borrows_u64_canRepresent _ hcx1_b) hba9 hal9 hinb9) $$
        Hlp3_11b Hlp9_11b Hp3 Hp1 Hinb1' Hp9 Hinb9
      iintro Hp3 Hp1 Hp9 %st12b %hst12b
      ihave Hun9' := live_place_pts_to_uninit pc0.env (stackPlace id9 ba9) (.own 1) _ tupleU64BoolTy $$ Hp9
      ihave Hmut' := borrowsMutRefD_pack pc0.env u64Ty sz8 (stackPlace id1 p1.addr) (.Int (Int.ofNat (cx + 1).toNat)) Back1 $$
        [Hp1 Hback1]
      · iframe Hp1 Hinb1' Hback1
      rcases borrows_sameRuntime_frame hst12b hst11b_eq with ⟨fr12b, hst12b_eq, hfn12b, hloc12b⟩
      have hloc12b_eq : fr12b.locals = (fr_loop.locals.insertOnly { raw := mkName 4 } ⟨ba4, some (id4, ())⟩).insertOnly
          { raw := mkName 8 } ⟨ba8, some (id8, ())⟩ := by
        rw [hloc12b, hloc11b, hloc10b, hloc9b, hloc8b, hfr_sl8_eq, hloc_d7]
      -- [br.13] StorageDead 8
      iapply (borrows_step_dead_live (by rw [hst12b_eq]; exact Thread.SameRuntime_refl)
        hst12b_eq hnot8 (hmfn_eq ▸ borrows_mutReborrowMfn_l8) borrows_u64_layout (by rw [hprog]; exact borrows_u64_wf _)
        id8 ba8 (.Int (Int.ofNat cx.toNat)) (fr_loop.locals.insertOnly { raw := mkName 4 } ⟨ba4, some (id4, ())⟩)
        hloc12b_eq
        (by rw [LLBC.IrisExt.specMap_get_insertOnly_ne]; exact hget_none_loop 8 (by decide); decide))
      isplitl [Htok8]; · iexact Htok8
      isplitl [Hp8]; · iexact Hp8
      iintro %fr_d8 %st_d8 %⟨hfn_d8, hloc_d8, hst_d8_eq⟩
      -- [br.14] StorageLive 10
      iapply (last_storageLive_raw_fresh' hnot10 (hmfn_eq ▸ borrows_mutReborrowMfn_l10) borrows_u64_layout (by rw [hprog]; exact borrows_u64_wf _))
      iintro %fr_sl10 %⟨hst_sl10, _, _⟩
      have hfr_sl10_eq : fr_sl10 = fr_d8 := by
        have hrev := congrArg (fun th : Thread (BasicMem X86_64) => th.stack.reverse) (hst_sl10.symm.trans hst_d8_eq)
        simp only [List.reverse_append, List.reverse_singleton, List.singleton_append, List.cons.injEq] at hrev; exact hrev.1
      isplitr; · (ipureintro; rw [hfr_sl10_eq, hloc_d8, LLBC.IrisExt.specMap_get_insertOnly_ne]; exact hget_none_loop 10 (by decide); decide)
      iintro %id10 %ba10 %fr10c %st10c %⟨_, _, _, _, hfn10c, hloc10c, hother10c, hst10c⟩ Htok10 Hun10
      irevert Hun10; rw [borrows_stackPlace_widen_eq]; iintro Hun10
      icases stackSlotTok_extract_info id10 .Stack ba10 sz8 al8 $$ Htok10 with ⟨Htok10, #Hinfo10⟩
      have hget10_10c : fr10c.locals.get { raw := mkName 10 } = some ⟨ba10, some (id10, ())⟩ := by
        rw [hloc10c]; exact LLBC.IrisExt.specMap_get_insertOnly_self _ _ _
      have hget2_10c : fr10c.locals.get { raw := mkName 2 } = some { addr := p2.addr, provenance := some (id2, ()) } := by
        rw [hother10c _ (by decide), hfr_sl10_eq, hloc_d8, LLBC.IrisExt.specMap_get_insertOnly_ne]; exact hget2_loop; decide
      have hget11_10c : fr10c.locals.get { raw := mkName 11 } = some ⟨ba11, some (id11, ())⟩ := by
        rw [hother10c _ (by decide), hfr_sl10_eq, hloc_d8, LLBC.IrisExt.specMap_get_insertOnly_ne]; exact hget11_loop; decide
      ihave #Hlp10_10c := mkLp fr10c 10 id10 ba10 u64Ty sz8 al8 hfn10c hget10_10c (hmfn_eq ▸ borrows_mutReborrowMfn_l10) $$ Hinfo10
      ihave #Hlp2_10c := mkLp fr10c 2 id2 p2.addr u64Ty sz8 al8 hfn10c hget2_10c (hmfn_eq ▸ borrows_mutReborrowMfn_l2) $$ Hinfo2
      -- [br.15] _10 := Copy(_2)
      iapply (borrows_step_copyLocal_u64 (ctx := ctx) (ci := ci) (st := st10c)
        hbundle hprog hcb 10 2 true fr10c (by rw [hst10c, Thread.curFrame_append_singleton])
        id10 ba10 sz8 al8 id2 p2.addr sz8 al8 (Int.ofNat cs.toNat) (borrows_u64_canRepresent _ cs.toBitVec.isLt)) $$
        Hlp10_10c Hlp2_10c Hun10 Hp2
      iintro Hp10 Hp2 %st11c %hst11c
      rcases borrows_sameRuntime_frame hst11c hst10c with ⟨fr11c, hst11c_eq, hfn11c, hloc11c⟩
      have hfn11c' : fr11c.func = ctx.mfn := hfn11c.trans hfn10c
      have hget10_11c : fr11c.locals.get { raw := mkName 10 } = some ⟨ba10, some (id10, ())⟩ := by rw [hloc11c]; exact hget10_10c
      have hget11_11c : fr11c.locals.get { raw := mkName 11 } = some ⟨ba11, some (id11, ())⟩ := by rw [hloc11c]; exact hget11_10c
      ihave #Hlp10_11c := mkLp fr11c 10 id10 ba10 u64Ty sz8 al8 hfn11c' hget10_11c (hmfn_eq ▸ borrows_mutReborrowMfn_l10) $$ Hinfo10
      -- [br.16] _11 := Call(sub_with_overflow, [Copy(_10), 1])
      iapply (borrows_step_call_u64_arith1 hbundle hprog hk hp htbl hmenv hfn_dom0 12 .Sub subOverflowMfn
        (Or.inr ⟨rfl, rfl, rfl⟩) 11 10 fr11c hst11c_eq
        id11 ba11 (hmfn_eq ▸ borrows_mutReborrowMfn_l11) hget11_11c id10 ba10 sz8 al8 cs) $$
        Hlp10_11c Hun11 Hp10
      iintro Hp11 Hp10 %st12c %hst12c
      have hraw_sub : ovRaw .Sub cs 1 = Int.ofNat (cs.toNat - 1) := by
        dsimp only [ovRaw, ovRawInt]; rw [show (1 : UInt64).toNat = 1 from rfl]
        change Int.ofNat cs.toNat - Int.ofNat 1 = Int.ofNat (cs.toNat - 1)
        exact (Int.natCast_sub hcs_pos).symm
      have hsub_lt : cs.toNat - 1 < 2 ^ 64 := by have := cs.toBitVec.isLt; omega
      have hcan_sub : u64IntTy.canRepresent (ovRaw .Sub cs 1) = true := by
        rw [hraw_sub]; exact borrows_u64_canRepresent _ hsub_lt
      have hsub1 : (cs - 1).toNat = cs.toNat - 1 := by
        rw [UInt64.toNat_sub, show (1 : UInt64).toNat = 1 from rfl]
        have := cs.toBitVec.isLt; omega
      have hbr_sub : u64IntTy.bringInBounds (ovRaw .Sub cs 1) = Int.ofNat (cs - 1).toNat := by
        rw [hraw_sub, hsub1]; change u64IntTy.bringInBounds (Int.ofNat (cs.toNat - 1)) = _
        rw [show Int.ofNat (cs.toNat - 1) = ((cs.toNat - 1 : Nat) : Int) from rfl,
          borrows_u64_bringInBounds_of_bounds (Int.natCast_nonneg _) (by omega)]
      irevert Hp11; rw [hcan_sub, Bool.not_true, hbr_sub]; iintro Hp11
      rcases borrows_sameRuntime_frame hst12c hst11c_eq with ⟨fr12c, hst12c_eq, hfn12c, hloc12c⟩
      have hfn12c' : fr12c.func = ctx.mfn := hfn12c.trans hfn11c'
      have hget11_12c : fr12c.locals.get { raw := mkName 11 } = some ⟨ba11, some (id11, ())⟩ := by rw [hloc12c]; exact hget11_11c
      ihave #Hlp11_12c := mkLp fr12c 11 id11 ba11 tupleU64BoolTy sz16 al8 hfn12c' hget11_12c (hmfn_eq ▸ borrows_mutReborrowMfn_l11) $$ Hinfo11
      -- [br.17] Assert(!_11.f1)
      iapply (borrows_step_assert_tupleU64Bool_false (ctx := ctx) (ci := ci) (st := st12c)
        hbundle hprog hcb 11 llbcTupleU64Bool { statements := [.UndefinedBehavior] }
        rfl rfl rfl fr12c (by rw [hst12c_eq, Thread.curFrame_append_singleton])
        id11 ba11 sz16 al8 (Int.ofNat (cs - 1).toNat) hba11 hal11 hinb11) $$
        Hlp11_12c Hp11 Hinb11
      iintro Hp11 %st13c %hst13c
      rcases borrows_sameRuntime_frame hst13c hst12c_eq with ⟨fr13c, hst13c_eq, hfn13c, hloc13c⟩
      have hfn13c' : fr13c.func = ctx.mfn := hfn13c.trans hfn12c'
      have hget2_13c : fr13c.locals.get { raw := mkName 2 } = some { addr := p2.addr, provenance := some (id2, ()) } := by
        rw [hloc13c, hloc12c, hloc11c]; exact hget2_10c
      have hget11_13c : fr13c.locals.get { raw := mkName 11 } = some ⟨ba11, some (id11, ())⟩ := by rw [hloc13c]; exact hget11_12c
      ihave #Hlp2_13c := mkLp fr13c 2 id2 p2.addr u64Ty sz8 al8 hfn13c' hget2_13c (hmfn_eq ▸ borrows_mutReborrowMfn_l2) $$ Hinfo2
      ihave #Hlp11_13c := mkLp fr13c 11 id11 ba11 tupleU64BoolTy sz16 al8 hfn13c' hget11_13c (hmfn_eq ▸ borrows_mutReborrowMfn_l11) $$ Hinfo11
      -- [br.18] _2 := Move(_11.f0)
      iapply (borrows_step_localStore_field0_u64_live (ctx := ctx) (ci := ci) (st := st13c)
        hbundle hprog hcb 2 11 llbcTupleU64Bool true rfl rfl rfl
        fr13c (by rw [hst13c_eq, Thread.curFrame_append_singleton])
        id2 p2.addr sz8 al8 id11 ba11 sz16 al8
        (Int.ofNat cs.toNat) (Int.ofNat (cs - 1).toNat) false
        (borrows_u64_canRepresent _ (cs - 1).toBitVec.isLt) hba11 hal11 hinb11) $$
        Hlp2_13c Hlp11_13c Hp2 Hp11 Hinb11
      iintro Hp2 Hp11 %st14c %hst14c
      ihave Hun11' := live_place_pts_to_uninit pc0.env (stackPlace id11 ba11) (.own 1) _ tupleU64BoolTy $$ Hp11
      rcases borrows_sameRuntime_frame hst14c hst13c_eq with ⟨fr14c, hst14c_eq, hfn14c, hloc14c⟩
      have hloc14c_eq : fr14c.locals = (fr_loop.locals.insertOnly { raw := mkName 4 } ⟨ba4, some (id4, ())⟩).insertOnly
          { raw := mkName 10 } ⟨ba10, some (id10, ())⟩ := by
        rw [hloc14c, hloc13c, hloc12c, hloc11c, hloc10c, hfr_sl10_eq, hloc_d8]
      -- [br.19] StorageDead 10
      iapply (borrows_step_dead_live (by rw [hst14c_eq]; exact Thread.SameRuntime_refl)
        hst14c_eq hnot10 (hmfn_eq ▸ borrows_mutReborrowMfn_l10) borrows_u64_layout (by rw [hprog]; exact borrows_u64_wf _)
        id10 ba10 (.Int (Int.ofNat cs.toNat)) (fr_loop.locals.insertOnly { raw := mkName 4 } ⟨ba4, some (id4, ())⟩)
        hloc14c_eq
        (by rw [LLBC.IrisExt.specMap_get_insertOnly_ne]; exact hget_none_loop 10 (by decide); decide))
      isplitl [Htok10]; · iexact Htok10
      isplitl [Hp10]; · iexact Hp10
      iintro %fr_d10 %st_d10 %⟨hfn_d10, hloc_d10, hst_d10_eq⟩
      -- [br.20] StorageDead 4
      iapply (borrows_step_dead_live (by rw [hst_d10_eq]; exact Thread.SameRuntime_refl)
        hst_d10_eq hnot4 (hmfn_eq ▸ borrows_mutReborrowMfn_l4) borrows_bool_layout (by rw [hprog]; exact borrows_bool_wf _)
        id4 ba4 (.Bool true) fr_loop.locals hloc_d10 (hget_none_loop 4 (by decide)))
      isplitl [Htok4]; · iexact Htok4
      isplitl [Hp4]; · iexact Hp4
      iintro %fr_sw %st_sw %⟨hfn_sw, hloc_sw, hst_sw_eq⟩
      iapply last_nil
      dsimp only [LAstPost.switchBranch, Q_sw]
      iexists fr_sw
      isplitr; · (ipureintro; exact ⟨hcs_zero, hst_sw_eq, hfn_sw, hloc_sw⟩)
      iframe Hp2 Hp3 Hmut' Hun9' Hun11'
    · iintro %th_sw %st_rest %hsr_sw Hq_sw
      icases Hq_sw with ⟨%fr_sw, %⟨_, hst_sw, hfn_sw, hloc_sw⟩, Hp2', Hp3', Hmut', Hun9', Hun11'⟩
      rcases borrows_sameRuntime_frame hsr_sw hst_sw with ⟨fr_c, hst_c_eq, _, hloc_c⟩
      iapply last_continue_loop_later'
      inext
      iintro %th_end %hsr_end
      have hsr_loop_c := borrows_sameRuntime_of_locals_eq st_body st_rest
        hstb_eq hst_c_eq (by rw [hloc_c, hloc_sw, hfr_b_locs])
      have hsr_total := borrows_sameRuntime_trans hsr_loop_c hsr_end
      iapply Hcont_rec $$ %th_end %hsr_total
      iexists (cx + 1), (cs - 1)
      have hcs_pos : 0 < cs.toNat := Nat.pos_of_ne_zero (fun h0 => hcs_zero (by cases cs with | ofBitVec bvc => exact congrArg UInt64.ofBitVec (BitVec.eq_of_toNat_eq h0)))
      have hcx1_lt : cx.toNat + 1 < 2 ^ 64 := by omega
      have hsum_next : (cx + 1).toNat + (cs - 1).toNat = x.toNat + steps.toNat := by
        rw [UInt64.toNat_add, UInt64.toNat_sub, show (1 : UInt64).toNat = 1 from rfl,
          Nat.mod_eq_of_lt hcx1_lt]
        have := cs.toBitVec.isLt; omega
      isplitr; · (ipureintro; exact hsum_next)
      iframe Hp2' Hp3' Hmut' Hun9' Hun11'

/-- Verified structured LLBC AST specification for `mut_reborrow_loop(mut x: u64, mut steps: u64) -> u64`
    (`fd 5`, `mfn 5`), repeatedly reborrowing `&mut x` across a `while` loop (`last_loop` + `mutRefHandle`)
    and returning `x + steps` without overflow. -/
theorem mutReborrowLoop_lfn_spec {hlc : HasLC} {GF : BundledGFunctors}
    [InvGS_gen hlc GF] [BasicMemGS X86_64 GF] [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF] [LLBCBaseGS GF]
    (pc : ProgCtx X86_64) (hbundle : pc.bundle = borrowsBundle) (hprog : pc.env.prog = borrowsMonoProg)
    (TermPost : TerminationInfo → IProp GF)
    (hfn_dom : ∀ fnName func, pc.env.prog.functions.get fnName = some func →
      ∃ fnPtr : MrThinPtr, FnPtrDomValid pc.env fnName fnPtr)
    (x steps : UInt64) (hnoov : x.toNat + steps.toNat < 2 ^ 64) :
    ⊢@{IProp GF} lfn_spec pc TermPost mutReborrowLoopMfn (mutReborrowLoopSpec (GF := GF) x steps hnoov) := by
  rcases pc with ⟨bundle, env, ov, ptw, oe, ncs⟩
  rcases env with ⟨prog, g_ptrs, f_ptrs, v_ptrs, out, err⟩
  dsimp only at hbundle hprog
  subst hbundle hprog
  let env0 : GlobalEnv (BasicMem X86_64) :=
    { prog := borrowsMonoProg, global_ptrs := g_ptrs, fn_ptrs := f_ptrs,
      vtable_ptrs := v_ptrs, stdout := out, stderr := err }
  let pc0 : ProgCtx X86_64 :=
    { bundle := borrowsBundle, env := env0, oracleValid := ov, polyTysWf := ptw, oracleExact := oe, noCycleStubs := ncs }
  have hfn_dom0 : ∀ fnName func, pc0.env.prog.functions.get fnName = some func →
      ∃ fnPtr : MrThinPtr, FnPtrDomValid pc0.env fnName fnPtr := hfn_dom
  let κ : InstCtx X86_64 GF pc0 SemCtx.empty := InstCtx.empty
  change ⊢@{IProp GF} lfn_spec pc0 TermPost mutReborrowLoopMfn (mutReborrowLoopSpec (GF := GF) x steps hnoov)
  last_let_ctx ctx := κ borrowsTbl borrowsCrate 8 mutReborrowLoopFd mutReborrowLoopPf mutReborrowLoopMfn
  last_enter ctx
  · intro ci ret_ptr arg_ptrs args fr0 st0
    iintro %hp Hpre Hret Hargs Htok
    iunfold mutReborrowLoopSpec at Hpre
    icases Hpre with %hargs_eq
    subst hargs_eq
    have hcb : ctx.krate = borrowsCrate ∧ ctx.ptrSize = 8 := ⟨rfl, rfl⟩
    have hmfn_eq : ctx.mfn = mutReborrowLoopMfn := rfl
    have hctx_sb : ctx.sb.argCount = 2 := rfl
    have hmfn_args : ctx.mfn.args = [{ raw := mkName 1 }, { raw := mkName 2 }] := rfl
    have hret_ty_eq : ci.callee_ret_ty = u64Ty :=
      Option.some.inj (Eq.symm ((show ctx.mfn.locals.get ctx.mfn.ret = some u64Ty from rfl).symm.trans ci.hret_ty))
    have hap' : arg_ptrs.length = 2 := hp.2.2.2.2.1
    rcases arg_ptrs with _ | ⟨p1, _ | ⟨p2, _ | _⟩⟩ <;> simp at hap'
    have hfr0_th : st0.th = { stack := (ci.callers ++ [ci.caller_fr]) ++ [fr0], state := .Enabled, unwind_payloads := ci.up } := hp.1
    have hperm0 : fr0.locals.entries.Perm [(ctx.mfn.ret, ret_ptr), (⟨mkName 1⟩, p1), (⟨mkName 2⟩, p2)] := by
      have hp_perm := hp.2.2.2.2.2.2.1
      rw [show ctx.mfn.ret = { raw := mkName 0 } from rfl, hmfn_args] at hp_perm; exact hp_perm
    iunfold live_frame_ret_pts at Hret
    icases Hret with ⟨%id0, %sz0', %al0', %⟨hget0, hprov0, _, _, hlay0, _⟩, Htok0, Hun0⟩
    rw [hret_ty_eq, borrows_u64_layout] at hlay0
    injection hlay0 with hlay0_eq; injection hlay0_eq with hsz0' hal0'; subst hsz0' hal0'
    irevert Hun0; rw [hret_ty_eq]; iintro Hun0
    have hret_eq : ret_ptr = { addr := ret_ptr.addr, provenance := some (id0, ()) } := by
      cases ret_ptr; exact congrArg (ThinPointer.mk _) hprov0
    irevert Hun0; rw [hret_eq, borrows_stackPlace_widen_eq]; iintro Hun0
    have hloc0 : fr0.locals.get { raw := mkName 0 } = some { addr := ret_ptr.addr, provenance := some (id0, ()) } := by
      rw [← hret_eq, ← show fr0.func.ret = { raw := mkName 0 } from by rw [hp.2.1]; rfl]
      exact hget0
    irevert Hargs; rw [hmfn_args]
    dsimp only [live_frame_args_pts, List.zip_cons_cons, List.zip_nil_left, listSep]
    iintro Hargs
    icases Hargs with ⟨Ha1, Ha2, _⟩
    iunfold live_frame_arg_pts at Ha1 Ha2
    icases Ha1 with ⟨%id1, %sz1', %al1', %ty1', %⟨hloc1, hfty1, _, hprov1, hba1, hal1_arg, hlay1, hinb1_arg⟩, Htok1, Hp1⟩
    icases Ha2 with ⟨%id2, %sz2', %al2', %ty2', %⟨hloc2, hfty2, _, hprov2, _, _, hlay2, _⟩, Htok2, Hp2⟩
    have hfty1' : ty1' = u64Ty := by rw [hp.2.1, hmfn_eq, borrows_mutReborrowMfn_l1] at hfty1; exact (Option.some.inj hfty1).symm
    have hfty2' : ty2' = u64Ty := by rw [hp.2.1, hmfn_eq, borrows_mutReborrowMfn_l2] at hfty2; exact (Option.some.inj hfty2).symm
    subst hfty1' hfty2'
    rw [borrows_u64_layout] at hlay1 hlay2
    injection hlay1 with hlay1_eq; injection hlay1_eq with hsz1' hal1'; subst hsz1' hal1'
    injection hlay2 with hlay2_eq; injection hlay2_eq with hsz2' hal2'; subst hsz2' hal2'
    have hp1_eq : p1 = { addr := p1.addr, provenance := some (id1, ()) } := by
      cases p1; exact congrArg (ThinPointer.mk _) hprov1
    have hp2_eq : p2 = { addr := p2.addr, provenance := some (id2, ()) } := by
      cases p2; exact congrArg (ThinPointer.mk _) hprov2
    irevert Hp1; rw [hp1_eq, borrows_stackPlace_widen_eq]; iintro Hp1
    irevert Hp2; rw [hp2_eq, borrows_stackPlace_widen_eq]; iintro Hp2
    have hloc1' : fr0.locals.get { raw := mkName 1 } = some { addr := p1.addr, provenance := some (id1, ()) } := by rw [← hp1_eq]; exact hloc1
    have hloc2' : fr0.locals.get { raw := mkName 2 } = some { addr := p2.addr, provenance := some (id2, ()) } := by rw [← hp2_eq]; exact hloc2
    icases stackSlotTok_extract_info id0 .Stack ret_ptr.addr sz8 al8 $$ Htok0 with ⟨Htok0, #Hinfo0⟩
    icases stackSlotTok_extract_info id1 .Stack p1.addr sz8 al8 $$ Htok1 with ⟨Htok1, #Hinfo1⟩
    icases stackSlotTok_extract_info id2 .Stack p2.addr sz8 al8 $$ Htok2 with ⟨Htok2, #Hinfo2⟩
    ihave #Hinb1_raw := live_place_inbounds_of_whole_alloc (T := X86_64) (GF := GF) id1 .Stack p1.addr sz8 al8 $$ Hinfo1
    ihave #Hinb1 : live_place_inbounds X86_64 (stackPlace id1 p1.addr) sz8 $$ []
    · dsimp only [stackPlace, ThinPointer.widen]; iexact Hinb1_raw
    have hperm0' : fr0.locals.entries.Perm [({ raw := mkName 0 }, ret_ptr), ({ raw := mkName 1 }, p1), ({ raw := mkName 2 }, p2)] := by
      simpa [show ctx.mfn.ret = { raw := mkName 0 } from rfl] using hperm0
    have hget_none0 : ∀ k, k ∈ ([3, 4, 5, 6, 7, 8, 9, 10, 11] : List Nat) → fr0.locals.get { raw := mkName k } = none := by
      intro k hk; apply localName_specMap_get_none_of_perm hperm0'
      intro p hpm
      simp only [List.mem_cons, List.not_mem_nil, _root_.or_false] at hk hpm
      rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
        rcases hpm with h | h | h <;> rw [h] <;> (intro heq; injection heq with hr; simp [mkName] at hr)
    have mkLp : ∀ (frX : StackFrame (BasicMem X86_64)) (lid : Nat) (idX : AllocId) (baX : Address)
        (tyX : MiniRust.Ty) (szX : Specr.Size) (alX : Specr.Align),
        frX.func = ctx.mfn → frX.locals.get { raw := mkName lid } = some ⟨baX, some (idX, ())⟩ →
        ctx.mfn.locals.get { raw := mkName lid } = some tyX →
        alloc_info (T := X86_64) idX .Stack baX szX alX ⊢@{IProp GF} localPlace X86_64 frX lid idX baX tyX szX alX := by
      intro frX lid idX baX tyX szX alX hfnX hlocX hmfnX
      unfold localPlace; iintro H; isplitr
      · (ipureintro; exact ⟨by rw [hfnX]; exact hmfnX, hlocX⟩)
      · iexact H
    have hnot3 : Bool.or ((3 : Nat) == 0) (decide (3 ≤ ctx.sb.argCount)) = false := by rw [hctx_sb]; decide
    have hnot4 : Bool.or ((4 : Nat) == 0) (decide (4 ≤ ctx.sb.argCount)) = false := by rw [hctx_sb]; decide
    have hnot5 : Bool.or ((5 : Nat) == 0) (decide (5 ≤ ctx.sb.argCount)) = false := by rw [hctx_sb]; decide
    have hnot9 : Bool.or ((9 : Nat) == 0) (decide (9 ≤ ctx.sb.argCount)) = false := by rw [hctx_sb]; decide
    have hnot11 : Bool.or ((11 : Nat) == 0) (decide (11 ≤ ctx.sb.argCount)) = false := by rw [hctx_sb]; decide
    -- [0] StorageLive 0 (skip)
    iapply (last_storageLive_skip (ctx := ctx) (st := st0) (loc := 0) (by rw [hctx_sb]; decide))
    iintro %st1 %hst1
    have hst1_th : st1.th = { stack := (ci.callers ++ [ci.caller_fr]) ++ [fr0], state := .Enabled, unwind_payloads := ci.up } := by
      rw [hst1]; exact hfr0_th
    -- [1] StorageLive 9
    iapply (last_storageLive_raw_fresh' hnot9 borrows_mutReborrowMfn_l9 borrows_tupleU64Bool_layout (borrows_tupleU64Bool_wf _))
    iintro %fr_sl9 %⟨hst_sl9, _, _⟩
    have hfr_sl9_eq : fr_sl9 = fr0 := by
      have hrev := congrArg (fun th : Thread (BasicMem X86_64) => th.stack.reverse) (hst_sl9.symm.trans hst1_th)
      simp only [List.reverse_append, List.reverse_singleton, List.singleton_append, List.cons.injEq] at hrev; exact hrev.1
    isplitr; · (ipureintro; rw [hfr_sl9_eq]; exact hget_none0 9 (by decide))
    iintro %id9 %ba9 %fr9 %st2 %⟨hba9, hal9, hinb9, _, hfn9, hloc9, hother9, hst2⟩ Htok9 Hun9
    irevert Hun9; rw [borrows_stackPlace_widen_eq]; iintro Hun9
    icases stackSlotTok_extract_info id9 .Stack ba9 sz16 al8 $$ Htok9 with ⟨Htok9, #Hinfo9⟩
    ihave #Hinb9_raw := live_place_inbounds_of_whole_alloc (T := X86_64) (GF := GF) id9 .Stack ba9 sz16 al8 $$ Hinfo9
    ihave #Hinb9 : live_place_inbounds X86_64 (stackPlace id9 ba9) sz16 $$ []
    · dsimp only [stackPlace, ThinPointer.widen]; iexact Hinb9_raw
    -- [2] StorageLive 11
    iapply (last_storageLive_raw_fresh' hnot11 borrows_mutReborrowMfn_l11 borrows_tupleU64Bool_layout (borrows_tupleU64Bool_wf _))
    iintro %fr_sl11 %⟨hst_sl11, _, _⟩
    have hfr_sl11_eq : fr_sl11 = fr9 := by
      have hrev := congrArg (fun th : Thread (BasicMem X86_64) => th.stack.reverse) (hst_sl11.symm.trans hst2)
      simp only [List.reverse_append, List.reverse_singleton, List.singleton_append, List.cons.injEq] at hrev; exact hrev.1
    isplitr; · (ipureintro; rw [hfr_sl11_eq, hother9 _ (by decide), hfr_sl9_eq]; exact hget_none0 11 (by decide))
    iintro %id11 %ba11 %fr11 %st3 %⟨hba11, hal11, hinb11, _, hfn11, hloc11, hother11, hst3⟩ Htok11 Hun11
    irevert Hun11; rw [borrows_stackPlace_widen_eq]; iintro Hun11
    icases stackSlotTok_extract_info id11 .Stack ba11 sz16 al8 $$ Htok11 with ⟨Htok11, #Hinfo11⟩
    ihave #Hinb11_raw := live_place_inbounds_of_whole_alloc (T := X86_64) (GF := GF) id11 .Stack ba11 sz16 al8 $$ Hinfo11
    ihave #Hinb11 : live_place_inbounds X86_64 (stackPlace id11 ba11) sz16 $$ []
    · dsimp only [stackPlace, ThinPointer.widen]; iexact Hinb11_raw
    -- [3] StorageLive 3
    iapply (last_storageLive_raw_fresh' hnot3 borrows_mutReborrowMfn_l3 borrows_refMutU64_layout (borrows_refMutU64_wf _))
    iintro %fr_sl3 %⟨hst_sl3, _, _⟩
    have hfr_sl3_eq : fr_sl3 = fr11 := by
      have hrev := congrArg (fun th : Thread (BasicMem X86_64) => th.stack.reverse) (hst_sl3.symm.trans hst3)
      simp only [List.reverse_append, List.reverse_singleton, List.singleton_append, List.cons.injEq] at hrev; exact hrev.1
    isplitr; · (ipureintro; rw [hfr_sl3_eq, hother11 _ (by decide), hfr_sl11_eq, hother9 _ (by decide), hfr_sl9_eq]; exact hget_none0 3 (by decide))
    iintro %id3 %ba3 %fr3 %st4 %⟨_, _, _, _, hfn3, hloc3, hother3, hst4⟩ Htok3 Hun3
    irevert Hun3; rw [borrows_stackPlace_widen_eq]; iintro Hun3
    icases stackSlotTok_extract_info id3 .Stack ba3 sz8 al8 $$ Htok3 with ⟨Htok3, #Hinfo3⟩
    -- [4] _3 := Ref(_1, .Mut)
    have hget3_4 : fr3.locals.get { raw := mkName 3 } = some ⟨ba3, some (id3, ())⟩ := by
      rw [hloc3]; exact LLBC.IrisExt.specMap_get_insertOnly_self _ _ _
    have hget1_4 : fr3.locals.get { raw := mkName 1 } = some { addr := p1.addr, provenance := some (id1, ()) } := by
      rw [hother3 _ (by decide), hfr_sl3_eq, hother11 _ (by decide), hfr_sl11_eq, hother9 _ (by decide), hfr_sl9_eq]; exact hloc1'
    have hget2_4 : fr3.locals.get { raw := mkName 2 } = some { addr := p2.addr, provenance := some (id2, ()) } := by
      rw [hother3 _ (by decide), hfr_sl3_eq, hother11 _ (by decide), hfr_sl11_eq, hother9 _ (by decide), hfr_sl9_eq]; exact hloc2'
    have hget9_4 : fr3.locals.get { raw := mkName 9 } = some ⟨ba9, some (id9, ())⟩ := by
      rw [hother3 _ (by decide), hfr_sl3_eq, hother11 _ (by decide), hfr_sl11_eq, hloc9]; exact LLBC.IrisExt.specMap_get_insertOnly_self _ _ _
    have hget11_4 : fr3.locals.get { raw := mkName 11 } = some ⟨ba11, some (id11, ())⟩ := by
      rw [hother3 _ (by decide), hfr_sl3_eq, hloc11]; exact LLBC.IrisExt.specMap_get_insertOnly_self _ _ _
    ihave #Hlp3_4 := mkLp fr3 3 id3 ba3 refMutU64Ty sz8 al8 hfn3 hget3_4 borrows_mutReborrowMfn_l3 $$ Hinfo3
    ihave #Hlp1_4 := mkLp fr3 1 id1 p1.addr u64Ty sz8 al8 hfn3 hget1_4 borrows_mutReborrowMfn_l1 $$ Hinfo1
    let Back1 : MrValue → IProp GF := fun w => iprop(
      live_place_pts X86_64 pc0.env (stackPlace id1 p1.addr) (.own 1) w u64Ty ∗
      live_place_inbounds X86_64 (stackPlace id1 p1.addr) sz8)
    iapply (borrows_step_borrow_mut_local_u64 (ctx := ctx) (ci := ci) (st := st4)
      rfl rfl hcb 3 1 .Mut (Or.inl rfl) fr3 (by rw [hst4, Thread.curFrame_append_singleton])
      id3 ba3 sz8 al8 id1 p1.addr sz8 al8 hba1 hal1_arg
      (by simpa [sz8, Size.bytes] using hinb1_arg) (.Int (Int.ofNat x.toNat)) Back1) $$
      Hlp3_4 Hlp1_4 Hun3 Hp1 Hinb1
    · iintro %w ⟨Hw, #Hiw⟩; imodintro; dsimp only [Back1]; iframe Hw Hiw
    iintro Hp3 Hmut %st5 %hst5
    rcases borrows_sameRuntime_frame hst5 hst4 with ⟨fr5, hst5_eq, hfn5, hloc5⟩
    have hfn5' : fr5.func = ctx.mfn := hfn5.trans hfn3
    have hget_none_loop : ∀ k, k ∈ ([4, 5, 6, 7, 8, 10] : List Nat) → fr5.locals.get { raw := mkName k } = none := by
      intro k hk
      simp only [List.mem_cons, List.not_mem_nil, _root_.or_false] at hk
      rw [hloc5,
        hother3 _ (by intro heq; injection heq with hr; simp [mkName] at hr; rcases hk with rfl | rfl | rfl | rfl | rfl | rfl <;> revert hr <;> decide),
        hfr_sl3_eq,
        hother11 _ (by intro heq; injection heq with hr; simp [mkName] at hr; rcases hk with rfl | rfl | rfl | rfl | rfl | rfl <;> revert hr <;> decide),
        hfr_sl11_eq,
        hother9 _ (by intro heq; injection heq with hr; simp [mkName] at hr; rcases hk with rfl | rfl | rfl | rfl | rfl | rfl <;> revert hr <;> decide),
        hfr_sl9_eq]
      exact hget_none0 k (by rcases hk with rfl | rfl | rfl | rfl | rfl | rfl <;> decide)
    have hsorted5 : specMapSorted fr5.locals := by
      have hs0 : specMapSorted fr0.locals := hp.2.2.2.2.2.2.2.1
      rw [hloc5, hloc3, hfr_sl3_eq, hloc11, hfr_sl11_eq, hloc9, hfr_sl9_eq]
      exact LLBC.IrisExt.specMapSorted_insertOnly _ _ _
        (LLBC.IrisExt.specMapSorted_insertOnly _ _ _
          (LLBC.IrisExt.specMapSorted_insertOnly _ _ _ hs0))
    -- [5] Loop
    let Inv : IProp GF := iprop(∃ cur_x cur_steps : UInt64,
      ⌜cur_x.toNat + cur_steps.toNat = x.toNat + steps.toNat⌝ ∗
      live_place_pts X86_64 pc0.env (stackPlace id2 p2.addr) (.own 1) (.Int (Int.ofNat cur_steps.toNat)) u64Ty ∗
      live_place_pts X86_64 pc0.env (stackPlace id3 ba3) (.own 1) (.Ptr (stackPlace id1 p1.addr).ptr) refMutU64Ty ∗
      borrowsMutRefD pc0.env u64Ty sz8 (stackPlace id1 p1.addr) (.Int (Int.ofNat cur_x.toNat)) Back1 ∗
      live_place_pts_uninit X86_64 pc0.env (stackPlace id9 ba9) (.own 1) tupleU64BoolTy ∗
      live_place_pts_uninit X86_64 pc0.env (stackPlace id11 ba11) (.own 1) tupleU64BoolTy)
    let Q_after : Thread (BasicMem X86_64) → IProp GF := fun th_brk => iprop(∃ id4 ba4 id5 ba5 fr_brk,
      ⌜th_brk = { stack := (ci.callers ++ [ci.caller_fr]) ++ [fr_brk], state := .Enabled, unwind_payloads := ci.up } ∧
        fr_brk.func = ctx.mfn ∧
        fr_brk.locals = (fr5.locals.insertOnly { raw := mkName 4 } ⟨ba4, some (id4, ())⟩).insertOnly { raw := mkName 5 } ⟨ba5, some (id5, ())⟩⌝ ∗
      stackSlotTok X86_64 id4 .Stack ba4 sz1 al0 ∗
      live_place_pts_uninit X86_64 pc0.env (stackPlace id4 ba4) (.own 1) .Bool ∗
      stackSlotTok X86_64 id5 .Stack ba5 sz8 al8 ∗
      live_place_pts_uninit X86_64 pc0.env (stackPlace id5 ba5) (.own 1) u64Ty ∗
      live_place_pts X86_64 pc0.env (stackPlace id2 p2.addr) (.own 1) (.Int 0) u64Ty ∗
      live_place_pts X86_64 pc0.env (stackPlace id3 ba3) (.own 1) (.Ptr (stackPlace id1 p1.addr).ptr) refMutU64Ty ∗
      borrowsMutRefD pc0.env u64Ty sz8 (stackPlace id1 p1.addr) (.Int (Int.ofNat (x + steps).toNat)) Back1 ∗
      live_place_pts_uninit X86_64 pc0.env (stackPlace id9 ba9) (.own 1) tupleU64BoolTy ∗
      live_place_pts_uninit X86_64 pc0.env (stackPlace id11 ba11) (.own 1) tupleU64BoolTy)
    last_loop Inv Q_after
    isplitl [Hp2 Hp3 Hmut Hun9 Hun11]
    · dsimp only [Inv]; iexists x, steps; isplitr; · (ipureintro; rfl)
      iframe Hp2 Hp3 Hmut Hun9 Hun11
    isplitr
    · iintro %st_body %cont %hsr_body
      imodintro
      iintro Hinv Hcont_rec
      iapply (mutReborrow_loopBody_step rfl rfl rfl rfl rfl rfl rfl hctx_sb hfn_dom0 _
        id1 p1 id2 p2 id3 ba3 id9 ba9 hba9 hal9 hinb9 id11 ba11 hba11 hal11 hinb11
        x steps hnoov fr5 hsorted5
        hget_none_loop (by rw [hloc5]; exact hget1_4) (by rw [hloc5]; exact hget2_4)
        (by rw [hloc5]; exact hget3_4) (by rw [hloc5]; exact hget9_4) (by rw [hloc5]; exact hget11_4)
        st5.th hst5_eq Back1 _ rfl st_body cont) $$ Hinfo2 Hinfo3 Hinfo9 Hinfo11 Hinb9 Hinb11 %hsr_body Hinv Hcont_rec
    · iintro %th_brk %st_rest %hsr_rest Hq_after
      icases Hq_after with ⟨%id4, %ba4, %id5, %ba5, %fr_brk, %⟨hst_brk, hfn_brk, hloc_brk⟩,
        Htok4, Hun4, Htok5, Hun5, Hp2, Hp3, Hmut, Hun9, Hun11⟩
      rcases borrows_sameRuntime_frame hsr_rest hst_brk with ⟨fr_r, hst_r_eq, _, hloc_r⟩
      have hloc_r_eq : fr_r.locals =
          (fr5.locals.insertOnly { raw := mkName 4 } ⟨ba4, some (id4, ())⟩).insertOnly { raw := mkName 5 } ⟨ba5, some (id5, ())⟩ := by
        rw [hloc_r, hloc_brk]
      -- [6] StorageDead 5
      iapply (borrows_step_dead_uninit (by rw [hst_r_eq]; exact Thread.SameRuntime_refl)
        hst_r_eq hnot5 borrows_mutReborrowMfn_l5 borrows_u64_layout (borrows_u64_wf _) id5 ba5
        (fr5.locals.insertOnly { raw := mkName 4 } ⟨ba4, some (id4, ())⟩) hloc_r_eq
        (by rw [LLBC.IrisExt.specMap_get_insertOnly_ne]; exact hget_none_loop 5 (by decide); decide))
      isplitl [Htok5]; · iexact Htok5
      isplitl [Hun5]; · iexact Hun5
      iintro %fr6 %st6 %⟨hfn6, hloc6, hst6_eq⟩
      -- [7] StorageDead 4
      iapply (borrows_step_dead_uninit (by rw [hst6_eq]; exact Thread.SameRuntime_refl)
        hst6_eq hnot4 borrows_mutReborrowMfn_l4 borrows_bool_layout (borrows_bool_wf _) id4 ba4
        fr5.locals hloc6 (hget_none_loop 4 (by decide)))
      isplitl [Htok4]; · iexact Htok4
      isplitl [Hun4]; · iexact Hun4
      iintro %fr7 %st7 %⟨hfn7, hloc7, hst7_eq⟩
      -- Redeem Hmut -> Hp1 via last_fupd!
      iapply last_fupd
      iunfold borrowsMutRefD at Hmut; iunfold mutRefHandle at Hmut
      icases Hmut with ⟨⟨Hp1_r, #Hinb1_r⟩, Hback1_r⟩
      ihave Hret_x : |={⊤}=> Back1 (.Int (Int.ofNat (x + steps).toNat)) $$ [Hback1_r Hp1_r]
      · iapply Hback1_r; dsimp only; iframe Hp1_r Hinb1_r
      imod Hret_x with ⟨Hp1, _⟩
      imodintro
      have hget0_7 : fr7.locals.get { raw := mkName 0 } = some { addr := ret_ptr.addr, provenance := some (id0, ()) } := by
        rw [hloc7, hloc5, hother3 _ (by decide), hfr_sl3_eq, hother11 _ (by decide), hfr_sl11_eq,
          hother9 _ (by decide), hfr_sl9_eq]; exact hloc0
      have hget1_7 : fr7.locals.get { raw := mkName 1 } = some { addr := p1.addr, provenance := some (id1, ()) } := by
        rw [hloc7, hloc5]; exact hget1_4
      ihave #Hlp0_7 := mkLp fr7 0 id0 ret_ptr.addr u64Ty sz8 al8 hfn7 hget0_7 borrows_mutReborrowMfn_l0 $$ Hinfo0
      ihave #Hlp1_7 := mkLp fr7 1 id1 p1.addr u64Ty sz8 al8 hfn7 hget1_7 borrows_mutReborrowMfn_l1 $$ Hinfo1
      -- [8] _0 := Copy(_1)
      iapply (borrows_step_copyLocal_u64 (ctx := ctx) (ci := ci) (st := st7)
        rfl rfl hcb 0 1 true fr7 (by rw [hst7_eq, Thread.curFrame_append_singleton])
        id0 ret_ptr.addr sz8 al8 id1 p1.addr sz8 al8 (Int.ofNat (x + steps).toNat)
        (borrows_u64_canRepresent _ (x + steps).toBitVec.isLt)) $$
        Hlp0_7 Hlp1_7 Hun0 Hp1
      iintro Hp0 Hp1 %st8 %hst8
      rcases borrows_sameRuntime_frame hst8 hst7_eq with ⟨fr8, hst8_eq, hfn8, hloc8⟩
      -- [9] StorageDead 3
      have hloc8_3 : fr8.locals = fr11.locals.insertOnly { raw := mkName 3 } ⟨ba3, some (id3, ())⟩ := by
        rw [hloc8, hloc7, hloc5, hloc3, hfr_sl3_eq]
      have hget3_none11 : fr11.locals.get { raw := mkName 3 } = none := by
        rw [hother11 _ (by decide), hfr_sl11_eq, hother9 _ (by decide), hfr_sl9_eq]; exact hget_none0 3 (by decide)
      iapply (borrows_step_dead_live (by rw [hst8_eq]; exact Thread.SameRuntime_refl)
        hst8_eq hnot3 borrows_mutReborrowMfn_l3 borrows_refMutU64_layout (borrows_refMutU64_wf _) id3 ba3
        (.Ptr (stackPlace id1 p1.addr).ptr) fr11.locals hloc8_3 hget3_none11)
      isplitl [Htok3]; · iexact Htok3
      isplitl [Hp3]; · iexact Hp3
      iintro %fr9' %st9' %⟨_, hloc9', hst9'⟩
      -- [10] Return
      have hfr9'_last : st9'.th.stack.getLast? = some fr9' := by rw [hst9']; exact List.getLast?_concat
      have hperm_9 : fr9.locals.entries.Perm
          ((⟨mkName 9⟩, ⟨ba9, some (id9, ())⟩) :: (ctx.mfn.ret, ret_ptr) :: [(⟨mkName 1⟩, p1), (⟨mkName 2⟩, p2)]) := by
        rw [hloc9, hfr_sl9_eq]
        exact (LLBC.IrisExt.specMap_perm_insertOnly_of_get_none fr0.locals { raw := mkName 9 } _ (hget_none0 9 (by decide))).trans
          (hperm0.cons _)
      have hperm_11 : fr11.locals.entries.Perm
          ((⟨mkName 11⟩, ⟨ba11, some (id11, ())⟩) :: (⟨mkName 9⟩, ⟨ba9, some (id9, ())⟩) ::
            (ctx.mfn.ret, ret_ptr) :: [(⟨mkName 1⟩, p1), (⟨mkName 2⟩, p2)]) := by
        rw [hloc11, hfr_sl11_eq]
        refine (LLBC.IrisExt.specMap_perm_insertOnly_of_get_none fr9.locals { raw := mkName 11 } _ ?_).trans (hperm_9.cons _)
        rw [hother9 _ (by decide), hfr_sl9_eq]; exact hget_none0 11 (by decide)
      have hperm_ret : fr9'.locals.entries.Perm
          ((ctx.mfn.ret, ret_ptr) :: [(⟨mkName 1⟩, p1), (⟨mkName 2⟩, p2),
            (⟨mkName 9⟩, ⟨ba9, some (id9, ())⟩), (⟨mkName 11⟩, ⟨ba11, some (id11, ())⟩)]) := by
        rw [hloc9']
        refine hperm_11.trans ?_
        refine (List.Perm.cons _ (List.perm_append_singleton _ _).symm).trans ?_
        simpa only [List.cons_append, List.append_assoc, List.nil_append] using
          (List.perm_append_singleton ({ raw := mkName 11 }, ⟨ba11, some (id11, ())⟩)
            [(ctx.mfn.ret, ret_ptr), (⟨mkName 1⟩, p1), (⟨mkName 2⟩, p2),
              ({ raw := mkName 9 }, ⟨ba9, some (id9, ())⟩)]).symm
      iapply (last_return_entry (ctx := ctx) (ci := ci)
        (Post := (mutReborrowLoopSpec (GF := GF) x steps hnoov).Post ci.γt)
        fr9' hfr9'_last ret_ptr (.Int (Int.ofNat (x + steps).toNat)) id0 sz8 al8
        [(⟨mkName 1⟩, p1), (⟨mkName 2⟩, p2), (⟨mkName 9⟩, ⟨ba9, some (id9, ())⟩), (⟨mkName 11⟩, ⟨ba11, some (id11, ())⟩)]
        hperm_ret hprov0 (by rw [hret_ty_eq]; exact borrows_u64_layout)
        (by rw [hret_ty_eq]; exact borrows_u64_wf _) (by rw [hret_ty_eq]; exact borrows_u64_noSafePtrs))
      isplitl [Htok0]; · iexact Htok0
      isplitl [Hp0]; · (irevert Hp0; unfold stackPlace; iintro Hp0; rw [hret_ty_eq, ← hret_eq]; iexact Hp0)
      isplitl [Htok1 Hp1 Htok2 Hp2 Htok9 Hun9 Htok11 Hun11]
      · dsimp only [listSep]
        isplitl [Htok1 Hp1]
        · iapply (ast_local_slot_res_of_pts pc0.env ctx.mfn { raw := mkName 1 } p1 id1 sz8 al8
            (.Int (Int.ofNat (x + steps).toNat)) u64Ty borrows_mutReborrowMfn_l1 borrows_u64_layout hprov1)
          isplitl [Htok1]; · iexact Htok1
          irevert Hp1; unfold stackPlace; iintro Hp1; rw [← hp1_eq]; iexact Hp1
        isplitl [Htok2 Hp2]
        · iapply (ast_local_slot_res_of_pts pc0.env ctx.mfn { raw := mkName 2 } p2 id2 sz8 al8
            (.Int 0) u64Ty borrows_mutReborrowMfn_l2 borrows_u64_layout hprov2)
          isplitl [Htok2]; · iexact Htok2
          irevert Hp2; unfold stackPlace; iintro Hp2; rw [← hp2_eq]; iexact Hp2
        isplitl [Htok9 Hun9]
        · iapply (ast_local_slot_res_of_uninit pc0.env ctx.mfn { raw := mkName 9 } ⟨ba9, some (id9, ())⟩ id9 sz16 al8
            tupleU64BoolTy borrows_mutReborrowMfn_l9 borrows_tupleU64Bool_layout rfl)
          isplitl [Htok9]; · iexact Htok9
          irevert Hun9; unfold stackPlace; iintro Hun9; iexact Hun9
        isplitl [Htok11 Hun11]
        · iapply (ast_local_slot_res_of_uninit pc0.env ctx.mfn { raw := mkName 11 } ⟨ba11, some (id11, ())⟩ id11 sz16 al8
            tupleU64BoolTy borrows_mutReborrowMfn_l11 borrows_tupleU64Bool_layout rfl)
          isplitl [Htok11]; · iexact Htok11
          irevert Hun11; unfold stackPlace; iintro Hun11; iexact Hun11
        · itrivial
      isplitl [Htok]; · iexact Htok
      iunfold mutReborrowLoopSpec; ipureintro; rfl
  · intro γt' args'
    iintro Hpre
    iunfold mutReborrowLoopSpec at Hpre
    icases Hpre with %hargs_eq
    subst hargs_eq
    isplitl []
    · iunfold mutReborrowLoopSpec; ipureintro; rfl
    · ipureintro
      intro loc cval cty hmem
      change (loc, (cval, cty)) ∈ List.zip [{ raw := mkName 1 }, { raw := mkName 2 }] _ at hmem
      rcases List.mem_cons.mp hmem with h | h
      · cases h; exact rfl
      · rcases List.mem_cons.mp h with h | h
        · cases h; exact rfl
        · cases h

end MutReborrowLoop

/-! ## Section 3: Structured LLBC AST Verification of `unwrap_or` (`fd 6`, `mfn 6`) -/

section UnwrapOr

private theorem borrows_unwrapOrMfn_l0 : unwrapOrMfn.locals.get { raw := mkName 0 } = some u64Ty := rfl
private theorem borrows_unwrapOrMfn_l1 : unwrapOrMfn.locals.get { raw := mkName 1 } = some maybeU64MonoTy := rfl
private theorem borrows_unwrapOrMfn_l2 : unwrapOrMfn.locals.get { raw := mkName 2 } = some u64Ty := rfl
private theorem borrows_unwrapOrMfn_l3 : unwrapOrMfn.locals.get { raw := mkName 3 } = some (.Int i64IntTy) := rfl
private theorem borrows_unwrapOrMfn_l4 : unwrapOrMfn.locals.get { raw := mkName 4 } = some u64Ty := rfl

def unwrapOrSpec {hlc : HasLC} {GF : BundledGFunctors} [InvGS_gen hlc GF] [BasicMemGS X86_64 GF]
    (m : Option UInt64) (d : UInt64) : LFnSpec GF where
  Pre := fun _ args => iprop(⌜args = [(maybeU64Val m, maybeU64MonoTy), (.Int (Int.ofNat d.toNat), u64Ty)]⌝)
  Post := fun _ rv => iprop(⌜rv = .Int (Int.ofNat (match m with | none => d | some v => v).toNat)⌝)

private theorem borrows_opt_elim_01 (m : Option UInt64) :
    Option.elim m (0 : Int) (fun _ => 1) = match m with | none => 0 | some _ => 1 := by
  cases m <;> rfl

private theorem borrows_opt_getD (m : Option UInt64) (d : UInt64) :
    m.getD d = match m with | none => d | some v => v := by
  cases m <;> rfl

/-- Verified structured LLBC AST specification for `unwrap_or(m: Maybe<u64>, default: u64) -> u64`
    (`fd 6`, `mfn 6`), pattern-matching on `Maybe::Nothing` / `Maybe::Just(v)` and returning `m.getD d`. -/
theorem unwrapOr_lfn_spec {hlc : HasLC} {GF : BundledGFunctors}
    [InvGS_gen hlc GF] [BasicMemGS X86_64 GF] [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF] [LLBCBaseGS GF]
    (pc : ProgCtx X86_64) (hbundle : pc.bundle = borrowsBundle) (hprog : pc.env.prog = borrowsMonoProg)
    (TermPost : TerminationInfo → IProp GF)
    (m : Option UInt64) (d : UInt64) :
    ⊢@{IProp GF} lfn_spec pc TermPost unwrapOrMfn (unwrapOrSpec (GF := GF) m d) := by
  rcases pc with ⟨bundle, env, ov, ptw, oe, ncs⟩
  rcases env with ⟨prog, g_ptrs, f_ptrs, v_ptrs, out, err⟩
  dsimp only at hbundle hprog
  subst hbundle hprog
  let env0 : GlobalEnv (BasicMem X86_64) :=
    { prog := borrowsMonoProg, global_ptrs := g_ptrs, fn_ptrs := f_ptrs,
      vtable_ptrs := v_ptrs, stdout := out, stderr := err }
  let pc0 : ProgCtx X86_64 :=
    { bundle := borrowsBundle, env := env0, oracleValid := ov, polyTysWf := ptw, oracleExact := oe, noCycleStubs := ncs }
  let κ : InstCtx X86_64 GF pc0 SemCtx.empty := InstCtx.empty
  let tagVal : Int := Option.elim m 0 (fun _ => 1)
  let retVal : UInt64 := m.getD d
  change ⊢@{IProp GF} lfn_spec pc0 TermPost unwrapOrMfn (unwrapOrSpec (GF := GF) m d)
  last_let_ctx ctx := κ borrowsTbl borrowsCrate 8 unwrapOrFd unwrapOrPf unwrapOrMfn
  last_enter ctx
  · intro ci ret_ptr arg_ptrs args fr0 st0
    iintro %hp Hpre Hret Hargs Htok
    iunfold unwrapOrSpec at Hpre
    icases Hpre with %hargs_eq
    subst hargs_eq
    have hcb : ctx.krate = borrowsCrate ∧ ctx.ptrSize = 8 := ⟨rfl, rfl⟩
    have hmfn_eq : ctx.mfn = unwrapOrMfn := rfl
    have hctx_sb : ctx.sb.argCount = 2 := rfl
    have hmfn_args : ctx.mfn.args = [{ raw := mkName 1 }, { raw := mkName 2 }] := rfl
    have hret_ty_eq : ci.callee_ret_ty = u64Ty :=
      Option.some.inj (Eq.symm ((show ctx.mfn.locals.get ctx.mfn.ret = some u64Ty from rfl).symm.trans ci.hret_ty))
    have hap' : arg_ptrs.length = 2 := hp.2.2.2.2.1
    rcases arg_ptrs with _ | ⟨p1, _ | ⟨p2, _ | _⟩⟩ <;> simp at hap'
    have hfr0_th : st0.th = { stack := (ci.callers ++ [ci.caller_fr]) ++ [fr0], state := .Enabled, unwind_payloads := ci.up } := hp.1
    have hperm0 : fr0.locals.entries.Perm [(ctx.mfn.ret, ret_ptr), (⟨mkName 1⟩, p1), (⟨mkName 2⟩, p2)] := by
      have hp_perm := hp.2.2.2.2.2.2.1
      rw [show ctx.mfn.ret = { raw := mkName 0 } from rfl, hmfn_args] at hp_perm; exact hp_perm
    iunfold live_frame_ret_pts at Hret
    icases Hret with ⟨%id0, %sz0', %al0', %⟨hget0, hprov0, _, _, hlay0, _⟩, Htok0, Hun0⟩
    rw [hret_ty_eq, borrows_u64_layout] at hlay0
    injection hlay0 with hlay0_eq; injection hlay0_eq with hsz0' hal0'; subst hsz0' hal0'
    irevert Hun0; rw [hret_ty_eq]; iintro Hun0
    have hret_eq : ret_ptr = { addr := ret_ptr.addr, provenance := some (id0, ()) } := by
      cases ret_ptr; exact congrArg (ThinPointer.mk _) hprov0
    irevert Hun0; rw [hret_eq, borrows_stackPlace_widen_eq]; iintro Hun0
    have hloc0 : fr0.locals.get { raw := mkName 0 } = some { addr := ret_ptr.addr, provenance := some (id0, ()) } := by
      rw [← hret_eq, ← show fr0.func.ret = { raw := mkName 0 } from by rw [hp.2.1]; rfl]
      exact hget0
    irevert Hargs; rw [hmfn_args]
    dsimp only [live_frame_args_pts, List.zip_cons_cons, List.zip_nil_left, listSep]
    iintro Hargs
    icases Hargs with ⟨Ha1, Ha2, _⟩
    iunfold live_frame_arg_pts at Ha1 Ha2
    icases Ha1 with ⟨%id1, %sz1', %al1', %ty1', %⟨hloc1, hfty1, _, hprov1, hba1, hal1_arg, hlay1, hinb1_arg⟩, Htok1, Hp1⟩
    icases Ha2 with ⟨%id2, %sz2', %al2', %ty2', %⟨hloc2, hfty2, _, hprov2, _, _, hlay2, _⟩, Htok2, Hp2⟩
    have hfty1' : ty1' = maybeU64MonoTy := by rw [hp.2.1, hmfn_eq, borrows_unwrapOrMfn_l1] at hfty1; exact (Option.some.inj hfty1).symm
    have hfty2' : ty2' = u64Ty := by rw [hp.2.1, hmfn_eq, borrows_unwrapOrMfn_l2] at hfty2; exact (Option.some.inj hfty2).symm
    subst hfty1' hfty2'
    rw [borrows_maybeU64Mono_layout] at hlay1
    rw [borrows_u64_layout] at hlay2
    injection hlay1 with hlay1_eq; injection hlay1_eq with hsz1' hal1'; subst hsz1' hal1'
    injection hlay2 with hlay2_eq; injection hlay2_eq with hsz2' hal2'; subst hsz2' hal2'
    have hp1_eq : p1 = { addr := p1.addr, provenance := some (id1, ()) } := by
      cases p1; exact congrArg (ThinPointer.mk _) hprov1
    have hp2_eq : p2 = { addr := p2.addr, provenance := some (id2, ()) } := by
      cases p2; exact congrArg (ThinPointer.mk _) hprov2
    irevert Hp1; rw [hp1_eq, borrows_stackPlace_widen_eq]; iintro Hp1
    irevert Hp2; rw [hp2_eq, borrows_stackPlace_widen_eq]; iintro Hp2
    have hloc1' : fr0.locals.get { raw := mkName 1 } = some { addr := p1.addr, provenance := some (id1, ()) } := by rw [← hp1_eq]; exact hloc1
    have hloc2' : fr0.locals.get { raw := mkName 2 } = some { addr := p2.addr, provenance := some (id2, ()) } := by rw [← hp2_eq]; exact hloc2
    icases stackSlotTok_extract_info id0 .Stack ret_ptr.addr sz8 al8 $$ Htok0 with ⟨Htok0, #Hinfo0⟩
    icases stackSlotTok_extract_info id1 .Stack p1.addr sz16 al8 $$ Htok1 with ⟨Htok1, #Hinfo1⟩
    icases stackSlotTok_extract_info id2 .Stack p2.addr sz8 al8 $$ Htok2 with ⟨Htok2, #Hinfo2⟩
    ihave #Hinb1_raw := live_place_inbounds_of_whole_alloc (T := X86_64) (GF := GF) id1 .Stack p1.addr sz16 al8 $$ Hinfo1
    ihave #Hinb1 : live_place_inbounds X86_64 (stackPlace id1 p1.addr) sz16 $$ []
    · dsimp only [stackPlace, ThinPointer.widen]; iexact Hinb1_raw
    have hperm0' : fr0.locals.entries.Perm [({ raw := mkName 0 }, ret_ptr), ({ raw := mkName 1 }, p1), ({ raw := mkName 2 }, p2)] := by
      simpa [show ctx.mfn.ret = { raw := mkName 0 } from rfl] using hperm0
    have hget_none0 : ∀ k, k ∈ ([3, 4] : List Nat) → fr0.locals.get { raw := mkName k } = none := by
      intro k hk; apply localName_specMap_get_none_of_perm hperm0'
      intro p hpm
      simp only [List.mem_cons, List.not_mem_nil, _root_.or_false] at hk hpm
      rcases hk with rfl | rfl <;> rcases hpm with h | h | h <;> rw [h] <;>
        (intro heq; injection heq with hr; simp [mkName] at hr)
    have mkLp : ∀ (frX : StackFrame (BasicMem X86_64)) (lid : Nat) (idX : AllocId) (baX : Address)
        (tyX : MiniRust.Ty) (szX : Specr.Size) (alX : Specr.Align),
        frX.func = ctx.mfn → frX.locals.get { raw := mkName lid } = some ⟨baX, some (idX, ())⟩ →
        ctx.mfn.locals.get { raw := mkName lid } = some tyX →
        alloc_info (T := X86_64) idX .Stack baX szX alX ⊢@{IProp GF} localPlace X86_64 frX lid idX baX tyX szX alX := by
      intro frX lid idX baX tyX szX alX hfnX hlocX hmfnX
      unfold localPlace; iintro H; isplitr
      · (ipureintro; exact ⟨by rw [hfnX]; exact hmfnX, hlocX⟩)
      · iexact H
    have hnot3 : Bool.or ((3 : Nat) == 0) (decide (3 ≤ ctx.sb.argCount)) = false := by rw [hctx_sb]; decide
    have hnot4 : Bool.or ((4 : Nat) == 0) (decide (4 ≤ ctx.sb.argCount)) = false := by rw [hctx_sb]; decide
    -- [0] Loop
    let Inv : IProp GF := iprop(
      live_place_pts_uninit X86_64 pc0.env (stackPlace id0 ret_ptr.addr) (.own 1) u64Ty ∗
      live_place_pts X86_64 pc0.env (stackPlace id1 p1.addr) (.own 1) (maybeU64Val m) maybeU64MonoTy ∗
      live_place_pts X86_64 pc0.env (stackPlace id2 p2.addr) (.own 1) (.Int (Int.ofNat d.toNat)) u64Ty)
    let Q_after : Thread (BasicMem X86_64) → IProp GF := fun th_brk => iprop(∃ id3 ba3 fr_brk,
      ⌜th_brk = { stack := (ci.callers ++ [ci.caller_fr]) ++ [fr_brk], state := .Enabled, unwind_payloads := ci.up } ∧
        fr_brk.func = ctx.mfn ∧
        fr_brk.locals = fr0.locals.insertOnly { raw := mkName 3 } ⟨ba3, some (id3, ())⟩⌝ ∗
      stackSlotTok X86_64 id3 .Stack ba3 sz8 al8 ∗
      live_place_pts X86_64 pc0.env (stackPlace id3 ba3) (.own 1) (.Int tagVal) (.Int i64IntTy) ∗
      live_place_pts X86_64 pc0.env (stackPlace id0 ret_ptr.addr) (.own 1) (.Int (Int.ofNat retVal.toNat)) u64Ty ∗
      live_place_pts X86_64 pc0.env (stackPlace id1 p1.addr) (.own 1) (maybeU64Val m) maybeU64MonoTy ∗
      live_place_pts X86_64 pc0.env (stackPlace id2 p2.addr) (.own 1) (.Int (Int.ofNat d.toNat)) u64Ty)
    last_loop Inv Q_after
    isplitl [Hun0 Hp1 Hp2]; · (dsimp only [Inv]; iframe Hun0 Hp1 Hp2)
    isplitr
    · iintro %st_body %cont %hsr_body
      imodintro
      iintro Hinv _
      icases Hinv with ⟨Hun0, Hp1, Hp2⟩
      rcases st_body.exists_frame with ⟨fr_b, hstb_eq, _, _⟩
      have hfr_b_locs : fr_b.locals = fr0.locals := by
        have hcl := Thread.SameRuntime.curFrame_locals_eq hsr_body
        rw [hfr0_th, hstb_eq, List.getLast?_concat, List.getLast?_concat] at hcl
        dsimp only [Option.map] at hcl; exact Option.some.inj hcl
      -- [body.0] StorageLive 0 (skip)
      iapply (last_storageLive_skip (ctx := ctx) (st := st_body) (loc := 0) (by rw [hctx_sb]; decide))
      iintro %st_b1 %hst_b1
      have hst_b1_th : st_b1.th = st_body.th := hst_b1
      -- [body.1] StorageLive 3
      iapply (last_storageLive_raw_fresh' hnot3 borrows_unwrapOrMfn_l3 borrows_i64_layout (borrows_i64_wf _))
      iintro %fr_sl3 %⟨hst_sl3, _, _⟩
      have hfr_sl3_eq : fr_sl3 = fr_b := by
        have hrev := congrArg (fun th : Thread (BasicMem X86_64) => th.stack.reverse) (hst_sl3.symm.trans (hst_b1_th.trans hstb_eq))
        simp only [List.reverse_append, List.reverse_singleton, List.singleton_append, List.cons.injEq] at hrev; exact hrev.1
      isplitr; · (ipureintro; rw [hfr_sl3_eq, hfr_b_locs]; exact hget_none0 3 (by decide))
      iintro %id3 %ba3 %fr3 %st_b2 %⟨_, _, _, _, hfn3, hloc3, hother3, hst_b2⟩ Htok3 Hun3
      irevert Hun3; rw [borrows_stackPlace_widen_eq]; iintro Hun3
      icases stackSlotTok_extract_info id3 .Stack ba3 sz8 al8 $$ Htok3 with ⟨Htok3, #Hinfo3⟩
      have hget3_b2 : fr3.locals.get { raw := mkName 3 } = some ⟨ba3, some (id3, ())⟩ := by
        rw [hloc3]; exact LLBC.IrisExt.specMap_get_insertOnly_self _ _ _
      have hget1_b2 : fr3.locals.get { raw := mkName 1 } = some { addr := p1.addr, provenance := some (id1, ()) } := by
        rw [hother3 _ (by decide), hfr_sl3_eq, hfr_b_locs]; exact hloc1'
      have hget2_b2 : fr3.locals.get { raw := mkName 2 } = some { addr := p2.addr, provenance := some (id2, ()) } := by
        rw [hother3 _ (by decide), hfr_sl3_eq, hfr_b_locs]; exact hloc2'
      have hget0_b2 : fr3.locals.get { raw := mkName 0 } = some { addr := ret_ptr.addr, provenance := some (id0, ()) } := by
        rw [hother3 _ (by decide), hfr_sl3_eq, hfr_b_locs]; exact hloc0
      ihave #Hlp3_b2 := mkLp fr3 3 id3 ba3 (.Int i64IntTy) sz8 al8 hfn3 hget3_b2 borrows_unwrapOrMfn_l3 $$ Hinfo3
      ihave #Hlp1_b2 := mkLp fr3 1 id1 p1.addr maybeU64MonoTy sz16 al8 hfn3 hget1_b2 borrows_unwrapOrMfn_l1 $$ Hinfo1
      -- [body.2] _3 := Discr(_1)
      iapply (borrows_step_discr_maybeU64 (ctx := ctx) (ci := ci) (st := st_b2) rfl rfl hcb rfl 3 1
        fr3 (by rw [hst_b2, Thread.curFrame_append_singleton])
        id3 ba3 sz8 al8 id1 p1.addr sz16 al8 hba1 (by simpa [sz16, Size.bytes] using hinb1_arg) m) $$
        Hlp3_b2 Hlp1_b2 Hun3 Hp1 Hinb1
      iintro Hp3 Hp1 %st_b3 %hst_b3
      irevert Hp3; rw [← borrows_opt_elim_01 m]; iintro Hp3
      rcases borrows_sameRuntime_frame hst_b3 hst_b2 with ⟨fr_b3, hst_b3_eq, hfn_b3, hloc_b3⟩
      have hfn_b3' : fr_b3.func = ctx.mfn := hfn_b3.trans hfn3
      have hget3_b3 : fr_b3.locals.get { raw := mkName 3 } = some ⟨ba3, some (id3, ())⟩ := by rw [hloc_b3]; exact hget3_b2
      -- [body.3] Switch(Move(_3 : isize))
      let Q_sw : Thread (BasicMem X86_64) → IProp GF := fun th_sw => iprop(∃ fr_sw,
        ⌜m = none ∧
          th_sw = { stack := (ci.callers ++ [ci.caller_fr]) ++ [fr_sw], state := .Enabled, unwind_payloads := ci.up } ∧
          fr_sw.func = ctx.mfn ∧
          fr_sw.locals = fr0.locals.insertOnly { raw := mkName 3 } ⟨ba3, some (id3, ())⟩⌝ ∗
        stackSlotTok X86_64 id3 .Stack ba3 sz8 al8 ∗
        live_place_pts X86_64 pc0.env (stackPlace id3 ba3) (.own 1) (.Int 0) (.Int i64IntTy) ∗
        live_place_pts_uninit X86_64 pc0.env (stackPlace id0 ret_ptr.addr) (.own 1) u64Ty ∗
        live_place_pts X86_64 pc0.env (stackPlace id1 p1.addr) (.own 1) (maybeU64Val none) maybeU64MonoTy ∗
        live_place_pts X86_64 pc0.env (stackPlace id2 p2.addr) (.own 1) (.Int (Int.ofNat d.toNat)) u64Ty)
      iapply (last_switch_int' (it := .Signed .Isize) rfl Q_sw)
      iintro %mSw %mmSw %⟨hop_sw, hvi_sw⟩
      rw [hcb.1, hcb.2] at hop_sw
      rw [borrows_opLowers_moveLocal hop_sw] at hvi_sw
      rw [borrows_valueInst_loadLocal hvi_sw]
      have Hlv_sw : iprop(localPlace X86_64 fr_b3 3 id3 ba3 (.Int i64IntTy) sz8 al8 ∗
            live_place_pts X86_64 pc0.env (stackPlace id3 ba3) (.own 1)
              (.Int tagVal) (.Int i64IntTy)) ⊢@{IProp GF}
          LValWP ctx.κ ci.γt ci.γf (threadWP pc0.env TermPost) NoErrPost ci.tid ⊤ ci.entryMask ci.entryMask st_b3.th
            (.Load (.Local ⟨mkName 3⟩))
            (fun v _ => iprop(⌜v = .Int tagVal⌝ ∗
              live_place_pts X86_64 pc0.env (stackPlace id3 ba3) (.own 1)
                (.Int tagVal) (.Int i64IntTy))) := by
        refine lval_load_noSafePtrs_live ctx.κ ci.γt ci.γf (threadWP pc0.env TermPost) NoErrPost ci.tid
          st_b3.th (.Local ⟨mkName 3⟩) _ _ ?_
        iintro ⟨#Hlp_3, Hpt_3⟩
        ihave Hpl_3 := lplace_local ctx.κ ci.γt ci.γf (threadWP pc0.env TermPost) NoErrPost ci.tid st_b3.th fr_b3 3 id3 ba3
          (.Int i64IntTy) sz8 al8 (by rw [hst_b3_eq, Thread.curFrame_append_singleton]) $$ Hlp_3
        iapply (LPlaceWP_wand ctx.κ ci.γt ci.γf (threadWP pc0.env TermPost) NoErrPost ci.tid) $$ [Hpt_3] Hpl_3
        iintro %p3s %t3s ⟨%hp3s, %ht3s⟩; subst hp3s ht3s
        iexists (.own 1), (.Int tagVal)
        isplitr; · (ipureintro; exact ⟨borrows_i64_wf _, borrows_i64_noSafePtrs⟩)
        isplitl [Hpt_3]; · iexact Hpt_3
        iintro Hpt_3'
        isplitr
        · ipureintro; rfl
        iexact Hpt_3'
      ihave #Hlp3_b3 := mkLp fr_b3 3 id3 ba3 (.Int i64IntTy) sz8 al8 hfn_b3' hget3_b3 borrows_unwrapOrMfn_l3 $$ Hinfo3
      ihave Hlv_sw' := Hlv_sw $$ [Hp3]; · iframe Hlp3_b3 Hp3
      iapply (LValWP_wand ctx.κ ci.γt ci.γf (threadWP pc0.env TermPost) NoErrPost ci.tid) $$
        [Htok3 Hun0 Hp1 Hp2] Hlv_sw'
      iintro %v_sw %ty_sw ⟨%hv_sw, Hp3⟩; subst hv_sw
      cases m with
      | none =>
        iexists 0, { statements := [] }
        isplitr; · (ipureintro; exact ⟨rfl, rfl⟩)
        isplitl [Htok3 Hp3 Hun0 Hp1 Hp2]
        · iintro %st_br %hst_br
          rcases borrows_sameRuntime_frame hst_br hst_b3_eq with ⟨fr_br, hst_br_eq, hfn_br, hloc_br⟩
          have hfn_br' : fr_br.func = ctx.mfn := hfn_br.trans hfn_b3'
          have hloc_br_eq : fr_br.locals = fr0.locals.insertOnly { raw := mkName 3 } ⟨ba3, some (id3, ())⟩ := by
            rw [hloc_br, hloc_b3, hloc3, hfr_sl3_eq, hfr_b_locs]
          iapply last_nil
          dsimp only [LAstPost.switchBranch, Q_sw]
          iexists fr_br
          isplitr; · (ipureintro; exact ⟨rfl, hst_br_eq, hfn_br', hloc_br_eq⟩)
          irevert Hp3; rw [show tagVal = 0 from rfl]; iintro Hp3
          iframe Htok3 Hp3 Hun0 Hp1 Hp2
        · iintro %th_sw %st_rest %hsr_sw Hq_sw
          icases Hq_sw with ⟨%fr_sw, %⟨_, hst_sw, hfn_sw, hloc_sw⟩, Htok3', Hp3', Hun0', Hp1', Hp2'⟩
          rcases borrows_sameRuntime_frame hsr_sw hst_sw with ⟨fr_r, hst_r_eq, hfn_r, hloc_r⟩
          have hfn_r' : fr_r.func = ctx.mfn := hfn_r.trans hfn_sw
          have hloc_r_eq : fr_r.locals = fr0.locals.insertOnly { raw := mkName 3 } ⟨ba3, some (id3, ())⟩ := by
            rw [hloc_r, hloc_sw]
          have hget0_r : fr_r.locals.get { raw := mkName 0 } = some { addr := ret_ptr.addr, provenance := some (id0, ()) } := by
            rw [hloc_r_eq, LLBC.IrisExt.specMap_get_insertOnly_ne]; exact hloc0; decide
          have hget2_r : fr_r.locals.get { raw := mkName 2 } = some { addr := p2.addr, provenance := some (id2, ()) } := by
            rw [hloc_r_eq, LLBC.IrisExt.specMap_get_insertOnly_ne]; exact hloc2'; decide
          ihave #Hlp0_r := mkLp fr_r 0 id0 ret_ptr.addr u64Ty sz8 al8 hfn_r' hget0_r borrows_unwrapOrMfn_l0 $$ Hinfo0
          ihave #Hlp2_r := mkLp fr_r 2 id2 p2.addr u64Ty sz8 al8 hfn_r' hget2_r borrows_unwrapOrMfn_l2 $$ Hinfo2
          -- [body.4] _0 := Copy(_2)
          iapply (borrows_step_copyLocal_u64 (ctx := ctx) (ci := ci) (st := st_rest)
            rfl rfl hcb 0 2 true fr_r (by rw [hst_r_eq, Thread.curFrame_append_singleton])
            id0 ret_ptr.addr sz8 al8 id2 p2.addr sz8 al8 (Int.ofNat d.toNat)
            (borrows_u64_canRepresent _ d.toBitVec.isLt)) $$
            Hlp0_r Hlp2_r Hun0' Hp2'
          iintro Hp0' Hp2'' %st_brk %hst_brk
          rcases borrows_sameRuntime_frame hst_brk hst_r_eq with ⟨fr_brk, hst_brk_eq, hfn_brk, hloc_brk⟩
          -- [body.5] Break 0
          iapply last_break_loop'
          iintro %th_after %hsr_after
          rcases borrows_sameRuntime_frame hsr_after hst_brk_eq with ⟨fr_a, hst_a_eq, hfn_a, hloc_a⟩
          dsimp only [Q_after, tagVal, retVal, Option.elim, Option.getD]
          iexists id3, ba3, fr_a
          isplitr; · (ipureintro; exact ⟨hst_a_eq, hfn_a.trans (hfn_brk.trans hfn_r'), by rw [hloc_a, hloc_brk, hloc_r_eq]⟩)
          iframe Htok3' Hp3' Hp0' Hp1' Hp2''
      | some v =>
        iexists 1, _
        isplitr; · (ipureintro; exact ⟨rfl, rfl⟩)
        isplitl [Htok3 Hp3 Hun0 Hp1 Hp2]
        · iintro %st_br %hst_br
          rcases borrows_sameRuntime_frame hst_br hst_b3_eq with ⟨fr_br, hst_br_eq, hfn_br, hloc_br⟩
          have hfn_br' : fr_br.func = ctx.mfn := hfn_br.trans hfn_b3'
          have hloc_br_eq : fr_br.locals = fr0.locals.insertOnly { raw := mkName 3 } ⟨ba3, some (id3, ())⟩ := by
            rw [hloc_br, hloc_b3, hloc3, hfr_sl3_eq, hfr_b_locs]
          -- [br.0] StorageLive 4
          iapply (last_storageLive_raw_fresh' hnot4 borrows_unwrapOrMfn_l4 borrows_u64_layout (borrows_u64_wf _))
          iintro %fr_sl4 %⟨hst_sl4, _, _⟩
          have hfr_sl4_eq : fr_sl4 = fr_br := by
            have hrev := congrArg (fun th : Thread (BasicMem X86_64) => th.stack.reverse) (hst_sl4.symm.trans hst_br_eq)
            simp only [List.reverse_append, List.reverse_singleton, List.singleton_append, List.cons.injEq] at hrev; exact hrev.1
          isplitr; · (ipureintro; rw [hfr_sl4_eq, hloc_br_eq, LLBC.IrisExt.specMap_get_insertOnly_ne]; exact hget_none0 4 (by decide); decide)
          iintro %id4 %ba4 %fr4 %st_br1 %⟨_, _, _, _, hfn4, hloc4, hother4, hst_br1⟩ Htok4 Hun4
          irevert Hun4; rw [borrows_stackPlace_widen_eq]; iintro Hun4
          icases stackSlotTok_extract_info id4 .Stack ba4 sz8 al8 $$ Htok4 with ⟨Htok4, #Hinfo4⟩
          have hget4_br1 : fr4.locals.get { raw := mkName 4 } = some ⟨ba4, some (id4, ())⟩ := by
            rw [hloc4]; exact LLBC.IrisExt.specMap_get_insertOnly_self _ _ _
          have hget1_br1 : fr4.locals.get { raw := mkName 1 } = some { addr := p1.addr, provenance := some (id1, ()) } := by
            rw [hother4 _ (by decide), hfr_sl4_eq, hloc_br_eq, LLBC.IrisExt.specMap_get_insertOnly_ne]; exact hloc1'; decide
          have hget0_br1 : fr4.locals.get { raw := mkName 0 } = some { addr := ret_ptr.addr, provenance := some (id0, ()) } := by
            rw [hother4 _ (by decide), hfr_sl4_eq, hloc_br_eq, LLBC.IrisExt.specMap_get_insertOnly_ne]; exact hloc0; decide
          ihave #Hlp4_br1 := mkLp fr4 4 id4 ba4 u64Ty sz8 al8 hfn4 hget4_br1 borrows_unwrapOrMfn_l4 $$ Hinfo4
          ihave #Hlp1_br1 := mkLp fr4 1 id1 p1.addr maybeU64MonoTy sz16 al8 hfn4 hget1_br1 borrows_unwrapOrMfn_l1 $$ Hinfo1
          -- [br.1] _4 := Copy(_1.f1_0)
          irevert Hp1; dsimp only [maybeU64Val]; iintro Hp1
          iapply (borrows_step_copy_variant1_field0_u64 (ctx := ctx) (ci := ci) (st := st_br1)
            rfl rfl hcb 4 1 fr4 (by rw [hst_br1, Thread.curFrame_append_singleton])
            id4 ba4 sz8 al8 id1 p1.addr sz16 al8 hba1 hal1_arg
            (by simpa [sz16, Size.bytes] using hinb1_arg) v) $$
            Hlp4_br1 Hlp1_br1 Hun4 Hp1 Hinb1
          iintro Hp4 Hp1' %st_br2 %hst_br2
          rcases borrows_sameRuntime_frame hst_br2 hst_br1 with ⟨fr_br2, hst_br2_eq, hfn_br2, hloc_br2⟩
          have hfn_br2' : fr_br2.func = ctx.mfn := hfn_br2.trans hfn4
          have hget0_br2 : fr_br2.locals.get { raw := mkName 0 } = some { addr := ret_ptr.addr, provenance := some (id0, ()) } := by
            rw [hloc_br2]; exact hget0_br1
          have hget4_br2 : fr_br2.locals.get { raw := mkName 4 } = some ⟨ba4, some (id4, ())⟩ := by
            rw [hloc_br2]; exact hget4_br1
          ihave #Hlp0_br2 := mkLp fr_br2 0 id0 ret_ptr.addr u64Ty sz8 al8 hfn_br2' hget0_br2 borrows_unwrapOrMfn_l0 $$ Hinfo0
          ihave #Hlp4_br2 := mkLp fr_br2 4 id4 ba4 u64Ty sz8 al8 hfn_br2' hget4_br2 borrows_unwrapOrMfn_l4 $$ Hinfo4
          -- [br.2] _0 := Copy(_4)
          iapply (borrows_step_copyLocal_u64 (ctx := ctx) (ci := ci) (st := st_br2)
            rfl rfl hcb 0 4 true fr_br2 (by rw [hst_br2_eq, Thread.curFrame_append_singleton])
            id0 ret_ptr.addr sz8 al8 id4 ba4 sz8 al8 (Int.ofNat v.toNat)
            (borrows_u64_canRepresent _ v.toBitVec.isLt)) $$
            Hlp0_br2 Hlp4_br2 Hun0 Hp4
          iintro Hp0' Hp4' %st_br3 %hst_br3
          rcases borrows_sameRuntime_frame hst_br3 hst_br2_eq with ⟨fr_br3, hst_br3_eq, hfn_br3, hloc_br3⟩
          have hloc_br3_eq : fr_br3.locals = (fr0.locals.insertOnly { raw := mkName 3 } ⟨ba3, some (id3, ())⟩).insertOnly
              { raw := mkName 4 } ⟨ba4, some (id4, ())⟩ := by
            rw [hloc_br3, hloc_br2, hloc4, hfr_sl4_eq, hloc_br_eq]
          -- [br.3] StorageDead 4
          iapply (borrows_step_dead_live (by rw [hst_br3_eq]; exact Thread.SameRuntime_refl)
            hst_br3_eq hnot4 borrows_unwrapOrMfn_l4 borrows_u64_layout (borrows_u64_wf _) id4 ba4
            (.Int (Int.ofNat v.toNat)) (fr0.locals.insertOnly { raw := mkName 3 } ⟨ba3, some (id3, ())⟩) hloc_br3_eq
            (by rw [LLBC.IrisExt.specMap_get_insertOnly_ne]; exact hget_none0 4 (by decide); decide))
          isplitl [Htok4]; · iexact Htok4
          isplitl [Hp4']; · iexact Hp4'
          iintro %fr_d4 %st_d4 %⟨hfn_d4, hloc_d4, hst_d4_eq⟩
          -- [br.4] Break 0
          iapply last_break_switchBranch'
          iintro %th_brk %hsr_brk
          rcases borrows_sameRuntime_frame hsr_brk hst_d4_eq with ⟨fr_a, hst_a_eq, hfn_a, hloc_a⟩
          dsimp only [Q_after, maybeU64Val, tagVal, retVal, Option.elim, Option.getD]
          iexists id3, ba3, fr_a
          isplitr; · (ipureintro; exact ⟨hst_a_eq, hfn_a.trans hfn_d4, by rw [hloc_a, hloc_d4]⟩)
          iframe Htok3 Hp3 Hp0' Hp1' Hp2
        · iintro %th_sw %st_rest %hsr_sw Hq_sw
          icases Hq_sw with ⟨%fr_sw, %⟨hm_none, _⟩, _⟩
          cases hm_none
    · iintro %th_brk %st_rest %hsr_rest Hq_after
      icases Hq_after with ⟨%id3, %ba3, %fr_brk, %⟨hst_brk, hfn_brk, hloc_brk⟩, Htok3, Hp3, Hp0, Hp1, Hp2⟩
      rcases borrows_sameRuntime_frame hsr_rest hst_brk with ⟨fr_ret, hst_ret_eq, _, hloc_ret⟩
      -- [1] Return
      have hfr_ret_last : st_rest.th.stack.getLast? = some fr_ret := by rw [hst_ret_eq]; exact List.getLast?_concat
      have hperm_ret : fr_ret.locals.entries.Perm
          ((ctx.mfn.ret, ret_ptr) :: [(⟨mkName 1⟩, p1), (⟨mkName 2⟩, p2), (⟨mkName 3⟩, ⟨ba3, some (id3, ())⟩)]) := by
        rw [hloc_ret, hloc_brk]
        refine (LLBC.IrisExt.specMap_perm_insertOnly_of_get_none fr0.locals { raw := mkName 3 } _ (hget_none0 3 (by decide))).trans ?_
        exact (hperm0.cons _).trans (List.perm_append_singleton _ _).symm
      iapply (last_return_entry (ctx := ctx) (ci := ci)
        (Post := (unwrapOrSpec (GF := GF) m d).Post ci.γt)
        fr_ret hfr_ret_last ret_ptr
        (.Int (Int.ofNat retVal.toNat)) id0 sz8 al8
        [(⟨mkName 1⟩, p1), (⟨mkName 2⟩, p2), (⟨mkName 3⟩, ⟨ba3, some (id3, ())⟩)]
        hperm_ret hprov0 (by rw [hret_ty_eq]; exact borrows_u64_layout)
        (by rw [hret_ty_eq]; exact borrows_u64_wf _) (by rw [hret_ty_eq]; exact borrows_u64_noSafePtrs))
      isplitl [Htok0]; · iexact Htok0
      isplitl [Hp0]; · (irevert Hp0; unfold stackPlace; iintro Hp0; rw [hret_ty_eq, ← hret_eq]; iexact Hp0)
      isplitl [Htok1 Hp1 Htok2 Hp2 Htok3 Hp3]
      · dsimp only [listSep]
        isplitl [Htok1 Hp1]
        · iapply (ast_local_slot_res_of_pts pc0.env ctx.mfn { raw := mkName 1 } p1 id1 sz16 al8
            (maybeU64Val m) maybeU64MonoTy borrows_unwrapOrMfn_l1 borrows_maybeU64Mono_layout hprov1)
          isplitl [Htok1]; · iexact Htok1
          irevert Hp1; unfold stackPlace; iintro Hp1; rw [← hp1_eq]; iexact Hp1
        isplitl [Htok2 Hp2]
        · iapply (ast_local_slot_res_of_pts pc0.env ctx.mfn { raw := mkName 2 } p2 id2 sz8 al8
            (.Int (Int.ofNat d.toNat)) u64Ty borrows_unwrapOrMfn_l2 borrows_u64_layout hprov2)
          isplitl [Htok2]; · iexact Htok2
          irevert Hp2; unfold stackPlace; iintro Hp2; rw [← hp2_eq]; iexact Hp2
        isplitl [Htok3 Hp3]
        · iapply (ast_local_slot_res_of_uninit pc0.env ctx.mfn { raw := mkName 3 } ⟨ba3, some (id3, ())⟩ id3 sz8 al8
            (.Int i64IntTy) borrows_unwrapOrMfn_l3 borrows_i64_layout rfl)
          isplitl [Htok3]; · iexact Htok3
          iapply (live_place_pts_to_uninit pc0.env _ (.own 1) (.Int tagVal) (.Int i64IntTy))
          irevert Hp3; unfold stackPlace; iintro Hp3; iexact Hp3
        · itrivial
      isplitl [Htok]; · iexact Htok
      iunfold unwrapOrSpec; ipureintro
      exact congrArg (fun x : UInt64 => Value.Int (Int.ofNat x.toNat)) (borrows_opt_getD m d)
  · intro γt' args'
    iintro Hpre
    iunfold unwrapOrSpec at Hpre
    icases Hpre with %hargs_eq
    subst hargs_eq
    isplitl []
    · iunfold unwrapOrSpec; ipureintro; rfl
    · ipureintro
      intro loc cval cty hmem
      change (loc, (cval, cty)) ∈ List.zip [{ raw := mkName 1 }, { raw := mkName 2 }] _ at hmem
      rcases List.mem_cons.mp hmem with h | h
      · cases h; exact rfl
      · rcases List.mem_cons.mp h with h | h
        · cases h; exact rfl
        · cases h

end UnwrapOr

end LLBC.Showcases.BorrowsAndLoops

