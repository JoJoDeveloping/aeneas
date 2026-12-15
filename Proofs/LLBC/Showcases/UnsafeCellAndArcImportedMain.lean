/-
Copyright (c) 2026 MiniRust Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

import Proofs.LLBC.Showcases.UnsafeCellAndArcImported
import Proofs.LLBC.Showcases.UnsafeCellAndArcImportedOps

/-!
# Showcase #4 (`UnsafeCellAndArcImportedMain`): `arc_client`, `main`, & Closed `X86_64` Adequacy

Top-level client and machine-adequacy module for Charon `0.1.341` `arc.llbc`, verifying **100% on
the structured LLBC AST** (`LAstWP` / `AstTactics`, zero raw CFG block-ID stepping on user Rust
functions):
1. `arcClient_lfn_spec` (`FD[1]`, `arc.rs:82-89`):
   `a1 = MyArc::new(42); a2 = a1.clone_arc(); v = *a1.get_ref() + *a2.get_ref(); a1.drop_arc(); a2.drop_arc(); v == 84`.
2. `main_lfn_spec` (`FD[2]`, `arc.rs:91-102`):
   `same = cell_alias_test(&c1, &c1) [= 20]`, `diff = cell_alias_test(&ca, &cb) [= 10]`,
   `arc_val = arc_client() [= 84]`, `total = same + diff + arc_val [= 114]`, `minirust_print(total)` (`out = "114\n"`).
3. `arc_verified_no_ub_panic_abort`:
   Closed, parameter-free, Iris-free `X86_64` `RawMachineTrace` adequacy theorem over `arcMonoProg`.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

local stepindex Nat

namespace LLBC.Showcases.UnsafeCellAndArcImported

open _root_.Iris _root_.Iris.Std _root_.Iris.Algebra _root_.Iris.BI _root_.Iris.ProofMode
open _root_.IrisITree
open _root_.Specr _root_.MiniRust _root_.MiniRust.Poly _root_.MiniRust.Iris _root_.LLBC.Poly
open LLBC LLBC.IrisExt LLBC.Lib LLBC.Showcases

/-! ## Section 1: Reusable Structured LLBC AST (`LAstWP`) Steppers for `arc_client` & `main` -/

attribute [local simp] arcRemoveLocal arcLocalEq mkName

private theorem instCtx_empty_monoEnv {hlc : HasLC} {GF : BundledGFunctors}
    [InvGS_gen hlc GF] [BasicMemGS X86_64 GF] [LLBCBaseGS GF] (pc : ProgCtx X86_64) :
    (InstCtx.empty (T := X86_64) (GF := GF) (pc := pc) (sem := SemCtx.empty)).monoEnv = emptyMonoEnv := rfl

local macro "main_fast" : tactic =>
  `(tactic| first
    | done
    | ops_kernel_rfl
    | (try dsimp +zetaDelta only [AstFunCtx.krate, AstFunCtx.ptrSize, AstFunCtx.tbl, AstFunCtx.mfn, AstFunCtx.sb,
         AstFunCtx.pf, AstFunCtx.fd, AstFunCtx.κ, ProgCtx.bundle, ProgCtx.env, GlobalEnv.prog,
         instCtx_empty_monoEnv, InstCtx.monoEnv, InstCtx.empty, InstCtx.tyArgs, InstCtx.constArgs, InstCtx.traitArgs, List.map]
       try rw [checkAbiCompatibility.eq_def]
       first | done | ops_kernel_rfl | decide +kernel | arc_fast_rfl | arc_kernel_cbv))

noncomputable section ClientAndMainAstSteppers

private def arcCell1N : Namespace := libSyncN .@ "main_c1"
private def arcCellAN : Namespace := libSyncN .@ "main_ca"
private def arcCellBN : Namespace := libSyncN .@ "main_cb"

private theorem main_ptr_size_signed_inb :
    SpecInt.inBounds (8 : Int) .Signed (Target.ptrSize X86_64) = true := by decide

private theorem main_stackPlace_inbounds8 {GF : BundledGFunctors} [BasicMemGS X86_64 GF]
    (id : AllocId) (ba : Address) (al : Specr.Align) :
    alloc_info (T := X86_64) id .Stack ba arcSz8 al ⊢@{IProp GF}
      live_place_inbounds X86_64 (stackPlace id ba) arcSz8 := by
  iintro #Hinfo
  unfold live_place_inbounds
  simp only [(by decide : ¬ (arcSz8.bytesNat = 0)), ↓reduceIte]
  iexists id, .Stack, ba, arcSz8, al
  isplitr
  · ipureintro; refine ⟨rfl, Int.le_of_eq (Int.sub_self ba).symm, ?_⟩
    dsimp only [stackPlace, ThinPointer.widen]; rw [Int.sub_self, Int.zero_add]; exact Int.le_refl _
  iexact Hinfo

private theorem main_myArcVal_valid {hlc : HasLC} {GF : BundledGFunctors}
    [InvGS_gen hlc GF] [BasicMemGS X86_64 GF]
    (env : GlobalEnv (BasicMem X86_64)) (ptr : MrThinPtr)
    (hptr_inb0 : SpecInt.inBounds ptr.addr .Unsigned (Target.ptrSize X86_64) = true) :
    ⊢@{IProp GF} val_valid X86_64 env (.Tuple [.Ptr (ptr.widen none)]) arcMyArcU64Ty := by
  have hma_eq : arcMyArcU64Ty = .Tuple [(Size.ZERO, arcRawPtrTy)]
      (match arcMyArcU64Ty with | .Tuple _ hd none => hd | _ => ⟨arcSz8, arcAl8, none⟩) none := by main_fast
  rw [hma_eq]; unfold val_valid tuple_fields_valid
  isplitr; · (ipureintro; rfl)
  isplitr; · (unfold arcRawPtrTy val_valid ptr_valid; dsimp only [PtrType.metaKind, PtrType.safePointee, ThinPointer.widen]; isplitr; { ipureintro; exact hptr_inb0 }; isplitr; { ipureintro; trivial }; itrivial)
  unfold tuple_fields_valid; itrivial

/-- Reusable step for `_dst := ()` (`Aggregate(Adt 0, [])`) on an uninitialized `arcUnitTy` local. -/
private theorem main_step_assignUnit {hlc : HasLC} {GF : BundledGFunctors}
    [InvGS_gen hlc GF] [BasicMemGS X86_64 GF] [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF] [LLBCBaseGS GF]
    {pc : ProgCtx X86_64} {sem : SemCtx X86_64 GF pc}
    {ctx : AstFunCtx X86_64 GF pc sem} {ci : AstCallerInfo X86_64 ctx}
    {TermPost : TerminationInfo → IProp GF}
    {dst : Nat} {dty : MiniRust.LLBC.Ty} {ref : MiniRust.LLBC.TypeDeclRef}
    {rest : List MiniRust.LLBC.Statement} {post : LAstPost X86_64 GF}
    {st : AstState X86_64 ctx ci
      (.Assign { kind := .Local dst, ty := dty } (.Aggregate (.Adt ref none none) []) :: rest)}
    (hpc : pc.env.prog = arcMonoProg) (hbdl : pc.bundle = arcProgBundle)
    (hk : ctx.krate = arcCrate) (hp : ctx.ptrSize = 8)
    (hnn : isNonNullRef arcCrate ref = false)
    (hbox : (isLoweredBoxTy arcCrate dty || isDynMetadataTy arcCrate dty) = false)
    (hres : checkAllMatchingPolyTysResolveFast arcCrate arcProgBundle ctx.κ.monoEnv dty arcUnitTy = true)
    (fr : StackFrame (BasicMem X86_64))
    (hst : st.th = { stack := (ci.callers ++ [ci.caller_fr]) ++ [fr], state := .Enabled, unwind_payloads := ci.up })
    (id_d : AllocId) (ba_d : Address) :
    ⊢@{IProp GF}
    localPlace X86_64 fr dst id_d ba_d arcUnitTy arcSz0 arcAl1 -∗
    live_place_pts_uninit X86_64 pc.env (stackPlace id_d ba_d) (.own 1) arcUnitTy -∗
    ((live_place_pts X86_64 pc.env (stackPlace id_d ba_d) (.own 1) unitValue arcUnitTy -∗
      ∀ st', ⌜Thread.SameRuntime st.th st'.th⌝ -∗ LAstWP ctx ci TermPost ci.entryMask rest post st') -∗
      LAstWP ctx ci TermPost ci.entryMask _ post st) := by
  iintro #Hlp Hun Hcont
  iapply (last_assign_noSafePtrs_uninit' ⟨(fun _ h => by cases h), Or.inl (by dsimp only; rw [hk]; exact (Bool.or_eq_false_iff.mp hbox).1)⟩)
  iintro %mD %mR %mmD %mmR %⟨hpl, hrl, hpi, hvi⟩
  have hmD_eq : mD = .Local dst := by rw [hk, hp, hbdl] at hpl; exact arc_placeLowers_local hpl
  subst hmD_eq; rw [hk, hp, hbdl] at hrl; rw [hbdl, hpc] at hpi hvi; rw [arc_placeInst_local hpi]
  obtain ⟨pt, hmR, hty⟩ := arc_rvalueLowers_unitTuple hnn hbox hrl; subst hmR
  have hr_u := resolvePolyTy_of_tyLowers_fast hres hty
  have hmmR : mmR = .Tuple [] arcUnitTy := by
    cases hvi with
    | tuple _ _ mElems mTy hrT hlist =>
      change resolvePolyTy? X86_64 arcProgBundle ctx.κ.monoEnv pt = .ok mTy at hrT
      rw [hr_u] at hrT; have hmT := (Except.ok.inj hrT).symm; subst hmT; cases hlist with | nil => rfl
  subst hmmR
  have hcur : st.th.curFrame = .ret fr := by rw [hst]; exact Thread.curFrame_append_singleton ..
  ihave Hpl := lplace_local ctx.κ ci.γt ci.γf (threadWP pc.env TermPost) NoErrPost ci.tid st.th fr dst id_d ba_d arcUnitTy arcSz0 arcAl1 hcur $$ Hlp
  iapply (LPlaceWP_wand ctx.κ ci.γt ci.γf (threadWP pc.env TermPost) NoErrPost ci.tid) $$ [Hun Hcont] Hpl
  iintro %pd %tyd ⟨%hpd, %htyd⟩; subst hpd htyd
  let P_u : IProp GF := iprop(localPlace X86_64 fr dst id_d ba_d arcUnitTy arcSz0 arcAl1 ∗
    live_place_pts_uninit X86_64 pc.env (stackPlace id_d ba_d) (.own 1) arcUnitTy ∗
    (live_place_pts X86_64 pc.env (stackPlace id_d ba_d) (.own 1) unitValue arcUnitTy -∗
      ∀ st', ⌜Thread.SameRuntime st.th st'.th⌝ -∗ LAstWP ctx ci TermPost ci.entryMask rest post st'))
  iapply (lval_tuple ctx.κ ci.γt ci.γf (threadWP pc.env TermPost) NoErrPost ci.tid st.th [] arcUnitTy _ P_u)
  · iintro ⟨#Hlp, Hun, Hcont⟩
    ihave Hnil := LValListWP_nil ctx.κ ci.γt ci.γf (threadWP pc.env TermPost) NoErrPost ci.tid (E := ⊤) (F := ci.entryMask) st.th $$ []; · itrivial
    iapply (LValListWP_wand ctx.κ ci.γt ci.γf (threadWP pc.env TermPost) NoErrPost ci.tid) $$ [Hun Hcont] Hnil
    iintro %vals %hvals; subst hvals
    isplitr; · (ipureintro; exact ⟨rfl, arc_widePtrWf, arc_unit_wf _, arc_unit_noSafePtrs⟩)
    isplitl [Hun]; · (dsimp only [stackPlace]; iexact Hun)
    isplitr; · (unfold val_valid arcUnitTy MiniRust.unitTy tuple_fields_valid; ipureintro; exact ⟨rfl, trivial⟩)
    split
    · iintro Hp; isplit
      · iintro %thV %mmDV %⟨hsrV, hpiV⟩; rw [hbdl, hpc] at hpiV; rw [arc_placeInst_local hpiV]
        obtain ⟨frV, hstV, hfnV, hlocV⟩ := arc_sameRuntime_frame hsrV hst
        have hcurV : thV.curFrame = .ret frV := by rw [hstV]; exact Thread.curFrame_append_singleton ..
        ihave #HlpV := (show localPlace X86_64 fr dst id_d ba_d arcUnitTy arcSz0 arcAl1 ⊢
            localPlace X86_64 frV dst id_d ba_d arcUnitTy arcSz0 arcAl1 from by unfold localPlace; rw [hfnV, hlocV]) $$ Hlp
        ihave HplV := lplace_local ctx.κ ci.γt ci.γf (threadWP pc.env TermPost) NoErrPost ci.tid thV frV dst id_d ba_d arcUnitTy arcSz0 arcAl1 hcurV $$ HlpV
        iapply (LPlaceWP_wand ctx.κ ci.γt ci.γf (threadWP pc.env TermPost) NoErrPost ci.tid) $$ [Hp Hcont] HplV
        iintro %p' %ty' ⟨%hp', %hty'⟩; subst hp' hty'
        isplitr; { ipureintro; exact ⟨rfl, rfl⟩ }; isplitl [Hp]; { dsimp only [stackPlace]; iexact Hp }
        iintro Hp; iapply Hcont; unfold unitValue; iexact Hp
      · iintro %_ %_ %_; iapply Hcont; unfold unitValue; dsimp only [stackPlace]; iexact Hp
    · iintro Hp; iapply Hcont; unfold unitValue; dsimp only [stackPlace]; iexact Hp
  · dsimp only [P_u]; iframe Hlp Hun Hcont

/-- Reusable step for `_dst := Use(Copy(_src), withRetag)` on `u64` (`arcU64Ty`). -/
private theorem main_step_copyLocalU64 {hlc : HasLC} {GF : BundledGFunctors}
    [InvGS_gen hlc GF] [BasicMemGS X86_64 GF] [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF] [LLBCBaseGS GF]
    {pc : ProgCtx X86_64} {sem : SemCtx X86_64 GF pc}
    {ctx : AstFunCtx X86_64 GF pc sem} {ci : AstCallerInfo X86_64 ctx}
    {TermPost : TerminationInfo → IProp GF}
    {dst src : Nat} {dty sty : MiniRust.LLBC.Ty} {withRetag : Bool}
    {rest : List MiniRust.LLBC.Statement} {post : LAstPost X86_64 GF}
    {vInt : Int}
    {st : AstState X86_64 ctx ci
      (.Assign { kind := .Local dst, ty := dty }
        (.Use (.Copy { kind := .Local src, ty := sty }) withRetag) :: rest)}
    (hpc : pc.env.prog = arcMonoProg) (hbdl : pc.bundle = arcProgBundle)
    (hk : ctx.krate = arcCrate) (hp : ctx.ptrSize = 8)
    (hno_retag : (withRetag && !tyDefinitelyNoRetag arcCrate dty) = false)
    (fr : StackFrame (BasicMem X86_64))
    (hst : st.th = { stack := (ci.callers ++ [ci.caller_fr]) ++ [fr], state := .Enabled, unwind_payloads := ci.up })
    (id_d : AllocId) (ba_d : Address) (id_s : AllocId) (ba_s : Address) (v : UInt64)
    (hvInt : vInt = Int.ofNat v.toNat := by rfl) :
    ⊢@{IProp GF}
    localPlace X86_64 fr dst id_d ba_d arcU64Ty arcSz8 arcAl8 -∗
    localPlace X86_64 fr src id_s ba_s arcU64Ty arcSz8 arcAl8 -∗
    live_place_pts_uninit X86_64 pc.env (stackPlace id_d ba_d) (.own 1) arcU64Ty -∗
    live_place_pts X86_64 pc.env (stackPlace id_s ba_s) (.own 1) (.Int vInt) arcU64Ty -∗
    ((live_place_pts X86_64 pc.env (stackPlace id_d ba_d) (.own 1) (.Int (Int.ofNat v.toNat)) arcU64Ty -∗
      live_place_pts X86_64 pc.env (stackPlace id_s ba_s) (.own 1) (.Int vInt) arcU64Ty -∗
      ∀ st', ⌜Thread.SameRuntime st.th st'.th⌝ -∗ LAstWP ctx ci TermPost ci.entryMask rest post st') -∗
      LAstWP ctx ci TermPost ci.entryMask _ post st) := by
  subst hvInt
  iintro #Hlp_d #Hlp_s Hun_d Hp_s Hcont
  last_assign_uninit
  iintro %mD %mR %mmD %mmR %⟨hpl, hrl, hpi, hvi⟩
  rw [hk, hp, hbdl] at hpl hrl; rw [hbdl, hpc] at hpi hvi
  rw [arc_placeLowers_local hpl] at hpi; rw [arc_placeInst_local hpi]
  rw [arc_opLowers_copyLocal (arc_rvalueLowers_use hrl)] at hvi
  rw [arc_valueInst_loadLocal hvi]
  have hcur : st.th.curFrame = .ret fr := by rw [hst]; exact Thread.curFrame_append_singleton ..
  ihave Hpl_d := lplace_local ctx.κ ci.γt ci.γf (threadWP pc.env TermPost) NoErrPost ci.tid st.th fr
    dst id_d ba_d arcU64Ty arcSz8 arcAl8 hcur $$ Hlp_d
  iapply (LPlaceWP_wand ctx.κ ci.γt ci.γf (threadWP pc.env TermPost) NoErrPost ci.tid) $$ [Hun_d Hp_s Hcont] Hpl_d
  iintro %pd %tyd ⟨%hpd, %htyd⟩; subst hpd htyd
  ihave Hld_s := lval_load_local_noSafePtrs_live ctx.κ ci.γt ci.γf (threadWP pc.env TermPost) NoErrPost ci.tid
    st.th fr src id_s ba_s arcU64Ty arcSz8 arcAl8 (.own 1) (.Int (Int.ofNat v.toNat))
    hcur (arc_u64_wf _) arc_u64_noSafePtrs $$ Hlp_s Hp_s
  iapply (LValWP_wand ctx.κ ci.γt ci.γf (threadWP pc.env TermPost) NoErrPost ci.tid) $$ [Hun_d Hcont] Hld_s
  iintro %vr %tyr ⟨⟨%hvr, %htyr⟩, Hp_s⟩; subst hvr htyr
  isplitr; · (ipureintro; exact ⟨rfl, arc_widePtrWf, arc_u64_wf _⟩)
  isplitl [Hun_d]; · (dsimp only [stackPlace]; iexact Hun_d)
  isplitr; · iapply arc_u64_val_valid
  simp only [rvalueNeedsRetag, hk, hno_retag, Bool.false_eq_true, ↓reduceIte]
  iintro Hp_d; irevert Hp_d; dsimp only [stackPlace]; iintro Hp_d
  iapply Hcont $$ Hp_d Hp_s

/-- Reusable step for `_dst := Use(Move(_src), withRetag)` on `MyArc<u64>` (`arcMyArcU64Ty`). -/
private theorem main_step_moveLocalMyArc {hlc : HasLC} {GF : BundledGFunctors}
    [InvGS_gen hlc GF] [BasicMemGS X86_64 GF] [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF] [LLBCBaseGS GF]
    {pc : ProgCtx X86_64} {sem : SemCtx X86_64 GF pc}
    {ctx : AstFunCtx X86_64 GF pc sem} {ci : AstCallerInfo X86_64 ctx}
    {TermPost : TerminationInfo → IProp GF}
    {dst src : Nat} {dty sty : MiniRust.LLBC.Ty} {withRetag : Bool}
    {rest : List MiniRust.LLBC.Statement} {post : LAstPost X86_64 GF}
    {st : AstState X86_64 ctx ci
      (.Assign { kind := .Local dst, ty := dty }
        (.Use (.Move { kind := .Local src, ty := sty }) withRetag) :: rest)}
    (hpc : pc.env.prog = arcMonoProg) (hbdl : pc.bundle = arcProgBundle)
    (hk : ctx.krate = arcCrate) (hp : ctx.ptrSize = 8)
    (hno_retag : (withRetag && !tyDefinitelyNoRetag arcCrate dty) = false)
    (fr : StackFrame (BasicMem X86_64))
    (hst : st.th = { stack := (ci.callers ++ [ci.caller_fr]) ++ [fr], state := .Enabled, unwind_payloads := ci.up })
    (id_d : AllocId) (ba_d : Address) (id_s : AllocId) (ba_s : Address)
    (ptr : MrThinPtr) (hptr_inb0 : SpecInt.inBounds ptr.addr .Unsigned (Target.ptrSize X86_64) = true) :
    ⊢@{IProp GF}
    localPlace X86_64 fr dst id_d ba_d arcMyArcU64Ty arcSz8 arcAl8 -∗
    localPlace X86_64 fr src id_s ba_s arcMyArcU64Ty arcSz8 arcAl8 -∗
    live_place_pts_uninit X86_64 pc.env (stackPlace id_d ba_d) (.own 1) arcMyArcU64Ty -∗
    live_place_pts X86_64 pc.env (stackPlace id_s ba_s) (.own 1) (.Tuple [.Ptr (ptr.widen none)]) arcMyArcU64Ty -∗
    ((live_place_pts X86_64 pc.env (stackPlace id_d ba_d) (.own 1) (.Tuple [.Ptr (ptr.widen none)]) arcMyArcU64Ty -∗
      live_place_pts X86_64 pc.env (stackPlace id_s ba_s) (.own 1) (.Tuple [.Ptr (ptr.widen none)]) arcMyArcU64Ty -∗
      ∀ st', ⌜Thread.SameRuntime st.th st'.th⌝ -∗ LAstWP ctx ci TermPost ci.entryMask rest post st') -∗
      LAstWP ctx ci TermPost ci.entryMask _ post st) := by
  iintro #Hlp_d #Hlp_s Hun_d Hp_s Hcont
  last_assign_uninit
  iintro %mD %mR %mmD %mmR %⟨hpl, hrl, hpi, hvi⟩
  rw [hk, hp, hbdl] at hpl hrl; rw [hbdl, hpc] at hpi hvi
  rw [arc_placeLowers_local hpl] at hpi; rw [arc_placeInst_local hpi]
  rw [arc_opLowers_moveLocal (arc_rvalueLowers_use hrl)] at hvi
  rw [arc_valueInst_loadLocal hvi]
  have hcur : st.th.curFrame = .ret fr := by rw [hst]; exact Thread.curFrame_append_singleton ..
  ihave Hpl_d := lplace_local ctx.κ ci.γt ci.γf (threadWP pc.env TermPost) NoErrPost ci.tid st.th fr
    dst id_d ba_d arcMyArcU64Ty arcSz8 arcAl8 hcur $$ Hlp_d
  iapply (LPlaceWP_wand ctx.κ ci.γt ci.γf (threadWP pc.env TermPost) NoErrPost ci.tid) $$ [Hun_d Hp_s Hcont] Hpl_d
  iintro %pd %tyd ⟨%hpd, %htyd⟩; subst hpd htyd
  ihave Hld_s := lval_load_local_noSafePtrs_live ctx.κ ci.γt ci.γf (threadWP pc.env TermPost) NoErrPost ci.tid
    st.th fr src id_s ba_s arcMyArcU64Ty arcSz8 arcAl8 (.own 1) (.Tuple [.Ptr (ptr.widen none)])
    hcur (hpc ▸ arc_myArcU64_wf) arc_myArcU64_noSafePtrs $$ Hlp_s Hp_s
  iapply (LValWP_wand ctx.κ ci.γt ci.γf (threadWP pc.env TermPost) NoErrPost ci.tid) $$ [Hun_d Hcont] Hld_s
  iintro %vr %tyr ⟨⟨%hvr, %htyr⟩, Hp_s⟩; subst hvr htyr
  isplitr; · (ipureintro; exact ⟨rfl, arc_widePtrWf, hpc ▸ arc_myArcU64_wf⟩)
  isplitl [Hun_d]; · (dsimp only [stackPlace]; iexact Hun_d)
  isplitr; · iapply (main_myArcVal_valid pc.env ptr hptr_inb0)
  simp only [rvalueNeedsRetag, hk, hno_retag, Bool.false_eq_true, ↓reduceIte]
  iintro Hp_d; irevert Hp_d; dsimp only [stackPlace]; iintro Hp_d
  iapply Hcont $$ Hp_d Hp_s

/-- Reusable step for `_dst := &_src` creating a shared reference `&T` (`refTy = .Ptr (.Ref .Immutable pi)`)
    to an 8-byte aligned stack local `_src` (`valTy`). -/
private theorem main_step_refLocal8 {hlc : HasLC} {GF : BundledGFunctors}
    [InvGS_gen hlc GF] [BasicMemGS X86_64 GF] [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF] [LLBCBaseGS GF]
    {pc : ProgCtx X86_64} {sem : SemCtx X86_64 GF pc}
    {ctx : AstFunCtx X86_64 GF pc sem} {ci : AstCallerInfo X86_64 ctx}
    {TermPost : TerminationInfo → IProp GF}
    {dst src : Nat} {dty sty : MiniRust.LLBC.Ty}
    {rest : List MiniRust.LLBC.Statement} {post : LAstPost X86_64 GF}
    {st : AstState X86_64 ctx ci
      (.Assign { kind := .Local dst, ty := dty }
        (.Ref { kind := .Local src, ty := sty } .Shared) :: rest)}
    (valTy refTy : MiniRust.Ty) (pi : PointeeInfo)
    (href_eq : refTy = .Ptr (.Ref .Immutable pi))
    (hpi_lay : pi.layout = .Sized arcSz8 arcAl8)
    (hpi_inh : pi.inhabited = true)
    (hval_lay : valTy.layout? X86_64 = some (.Sized arcSz8 arcAl8))
    (href_wf : refTy.Wf X86_64 arcMonoProg)
    (hpc : pc.env.prog = arcMonoProg) (hbdl : pc.bundle = arcProgBundle)
    (hk : ctx.krate = arcCrate) (hp : ctx.ptrSize = 8)
    (hres_d : checkAllMatchingSharedRefPolyTysResolveFast arcCrate arcProgBundle ctx.κ.monoEnv sty refTy = true)
    (fr : StackFrame (BasicMem X86_64))
    (hst : st.th = { stack := (ci.callers ++ [ci.caller_fr]) ++ [fr], state := .Enabled, unwind_payloads := ci.up })
    (id_d : AllocId) (ba_d : Address) (id_s : AllocId) (ba_s : Address)
    (hpos_s : 0 < ba_s) (hal_s : arcAl8.isAligned ba_s = true)
    (hinb_s8 : SpecInt.inBounds (ba_s + 8) .Unsigned (Target.ptrSize X86_64) = true)
    (v : MrValue) :
    ⊢@{IProp GF}
    localPlace X86_64 fr dst id_d ba_d refTy arcSz8 arcAl8 -∗
    localPlace X86_64 fr src id_s ba_s valTy arcSz8 arcAl8 -∗
    live_place_pts_uninit X86_64 pc.env (stackPlace id_d ba_d) (.own 1) refTy -∗
    live_place_pts X86_64 pc.env (stackPlace id_s ba_s) (.own 1) v valTy -∗
    live_place_inbounds X86_64 (stackPlace id_s ba_s) arcSz8 -∗
    ((live_place_pts X86_64 pc.env (stackPlace id_d ba_d) (.own 1) (.Ptr (stackPlace id_s ba_s).ptr) refTy -∗
      live_place_pts X86_64 pc.env (stackPlace id_s ba_s) (.own 1) v valTy -∗
      ∀ st', ⌜Thread.SameRuntime st.th st'.th⌝ -∗ LAstWP ctx ci TermPost ci.entryMask rest post st') -∗
      LAstWP ctx ci TermPost ci.entryMask _ post st) := by
  iintro #Hlp_d #Hlp_s Hun_d Hp_s #Hinb_s Hcont
  last_assign_uninit
  iintro %mD %mR %mmD %mmR %⟨hplD, hrlR, hpiD, hviR⟩
  rw [hk, hp, hbdl] at hplD hrlR; rw [hbdl, hpc] at hpiD hviR
  rw [arc_placeLowers_local hplD] at hpiD; rw [arc_placeInst_local hpiD]
  obtain ⟨pt_d, hmR, href_d⟩ := arc_rvalueLowers_refLocal hrlR
  subst hmR
  have hr_d := resolvePolyTy_of_sharedRefLowers_fast hres_d href_d
  have hmmR : mmR = .AddrOf (.Local ⟨mkName src⟩) (.Ref .Immutable pi) := by
    cases hviR with
    | addrOf _ _ mTarget pt hpiT hrP =>
      change resolvePolyTy? X86_64 arcProgBundle ctx.κ.monoEnv pt_d = .ok (.Ptr pt) at hrP
      rw [hr_d, href_eq] at hrP; have hpt' := (MiniRust.Ty.Ptr.inj (Except.ok.inj hrP)).symm; subst hpt'
      rw [arc_placeInst_local hpiT]
  subst hmmR
  have hcur : st.th.curFrame = .ret fr := by rw [hst]; exact Thread.curFrame_append_singleton ..
  have hinb_s0 : SpecInt.inBounds ba_s .Unsigned (Target.ptrSize X86_64) = true :=
    arc_inBounds_u64_of_plus_pos (by main_fast) hinb_s8 hpos_s
  have hnz_s : ba_s ≠ 0 := Int.ne_of_gt hpos_s
  ihave Hpl_d := lplace_local ctx.κ ci.γt ci.γf (threadWP pc.env TermPost) NoErrPost ci.tid st.th fr
    dst id_d ba_d refTy arcSz8 arcAl8 hcur $$ Hlp_d
  iapply (LPlaceWP_wand ctx.κ ci.γt ci.γf (threadWP pc.env TermPost) NoErrPost ci.tid) $$ [Hun_d Hp_s Hcont] Hpl_d
  iintro %pd %tyd ⟨%hpd, %htyd⟩; subst pd tyd
  have Haddr : iprop(localPlace X86_64 fr src id_s ba_s valTy arcSz8 arcAl8 ∗
      live_place_inbounds X86_64 (stackPlace id_s ba_s) arcSz8 ∗
      live_place_pts X86_64 pc.env (stackPlace id_s ba_s) (.own 1) v valTy) ⊢@{IProp GF}
      LValWP ctx.κ ci.γt ci.γf (threadWP pc.env TermPost) NoErrPost ci.tid ⊤ ci.entryMask ci.entryMask st.th
        (.AddrOf (.Local ⟨mkName src⟩) (.Ref .Immutable pi))
        (fun vr tyr => iprop(⌜vr = .Ptr (stackPlace id_s ba_s).ptr ∧ tyr = refTy⌝ ∗
          live_place_pts X86_64 pc.env (stackPlace id_s ba_s) (.own 1) v valTy)) := by
    refine lval_addrOf_safe ctx.κ ci.γt ci.γf (threadWP pc.env TermPost) NoErrPost ci.tid st.th _
      (.Ref .Immutable pi) pi rfl _ _ ?_
    iintro ⟨#Hlp_s, #Hinb_s, Hp_s⟩
    ihave Hpl_s := lplace_local ctx.κ ci.γt ci.γf (threadWP pc.env TermPost) NoErrPost ci.tid st.th fr
      src id_s ba_s valTy arcSz8 arcAl8 hcur $$ Hlp_s
    iapply (LPlaceWP_wand ctx.κ ci.γt ci.γf (threadWP pc.env TermPost) NoErrPost ci.tid) $$ [Hp_s] Hpl_s
    iintro %ps %tys ⟨%hps, %htys⟩; subst ps tys
    icases ptr_inbounds_alive_of_live_place_pts_sized pc.env (stackPlace id_s ba_s) (.own 1) v valTy
      arcSz8 arcAl8 hval_lay $$ [Hp_s] with ⟨%dq_al, Hpi8, Hclose_pi8⟩
    · dsimp only [stackPlace]; iframe Hp_s Hinb_s
    iexists arcSz8, arcAl8, dq_al
    isplitr
    · ipureintro
      have hne_stk : st.th.stack ≠ [] := by rw [hst]; exact List.append_ne_nil_of_right_ne_nil _ (List.cons_ne_nil _ _)
      have hmk : (PtrType.Ref .Immutable pi).metaKind = .None := by
        simp [PtrType.metaKind, hpi_lay, LayoutStrategy.metaKind]
      exact ⟨hne_stk, hinb_s0, by rw [hmk]; trivial,
        by rw [hpi_lay]; rfl, by rw [hpi_lay]; rfl,
        main_ptr_size_signed_inb, hnz_s, hal_s, hpi_inh⟩
    isplitl [Hpi8]; · (dsimp only [stackPlace]; iexact Hpi8)
    iintro Hpi8'
    ihave Hp_s := Hclose_pi8 $$ Hpi8'
    isplitr; · (ipureintro; exact ⟨rfl, href_eq.symm⟩)
    iexact Hp_s
  ihave Ha := Haddr $$ [Hp_s]; · iframe Hlp_s Hinb_s Hp_s
  iapply (LValWP_wand ctx.κ ci.γt ci.γf (threadWP pc.env TermPost) NoErrPost ci.tid) $$ [Hun_d Hcont] Ha
  iintro %vr %tyr ⟨⟨%hvr, %htyr⟩, Hp_s⟩; subst vr tyr
  isplitr; · (ipureintro; exact ⟨rfl, arc_widePtrWf, hpc ▸ href_wf⟩)
  isplitl [Hun_d]; · (dsimp only [stackPlace]; iexact Hun_d)
  isplitr
  · rw [href_eq]; unfold val_valid ptr_valid
    have hmk : (PtrType.Ref .Immutable pi).metaKind = .None := by
      simp [PtrType.metaKind, hpi_lay, LayoutStrategy.metaKind]
    isplitr; · (ipureintro; exact hinb_s0)
    isplitr; · (ipureintro; rw [hmk]; trivial)
    dsimp only [PtrType.safePointee]; iexists arcSz8, arcAl8; ipureintro
    exact ⟨by rw [hpi_lay]; rfl, by rw [hpi_lay]; rfl, main_ptr_size_signed_inb, hnz_s, hal_s, hpi_inh⟩
  simp only [rvalueNeedsRetag, Bool.false_and, Bool.false_eq_true, ↓reduceIte]
  iintro Hp_d; irevert Hp_d; dsimp only [stackPlace]; iintro Hp_d
  iapply Hcont $$ Hp_d Hp_s

/-- Shared-cell wrapper around `main_step_refLocal8` for `_dst := &_src` when `_src` (`MyCell<u64>`) is
    already shared inside `cellShr`. -/
private theorem main_step_refLocalMyCell_cellShr {hlc : HasLC} {GF : BundledGFunctors}
    [InvGS_gen hlc GF] [BasicMemGS X86_64 GF] [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF]
    [LLBCBaseGS GF] [CellLibGS GF]
    {pc : ProgCtx X86_64} {sem : SemCtx X86_64 GF pc}
    {ctx : AstFunCtx X86_64 GF pc sem} {ci : AstCallerInfo X86_64 ctx}
    {TermPost : TerminationInfo → IProp GF}
    {dst src : Nat} {dty sty : MiniRust.LLBC.Ty}
    {rest : List MiniRust.LLBC.Statement} {post : LAstPost X86_64 GF}
    {st : AstState X86_64 ctx ci
      (.Assign { kind := .Local dst, ty := dty }
        (.Ref { kind := .Local src, ty := sty } .Shared) :: rest)}
    (hpc : pc.env.prog = arcMonoProg) (hbdl : pc.bundle = arcProgBundle)
    (hk : ctx.krate = arcCrate) (hp : ctx.ptrSize = 8)
    (hres_d : checkAllMatchingSharedRefPolyTysResolveFast arcCrate arcProgBundle ctx.κ.monoEnv sty arcRefShrMyCellU64Ty = true)
    (fr : StackFrame (BasicMem X86_64))
    (hst : st.th = { stack := (ci.callers ++ [ci.caller_fr]) ++ [fr], state := .Enabled, unwind_payloads := ci.up })
    (id_d : AllocId) (ba_d : Address) (id_s : AllocId) (ba_s : Address)
    (hpos_s : 0 < ba_s) (hal_s : arcAl8.isAligned ba_s = true)
    (hinb_s8 : SpecInt.inBounds (ba_s + 8) .Unsigned (Target.ptrSize X86_64) = true)
    (pool : NaInvPoolName) (F : CoPset) (N : Namespace) (hNF : ↑N ⊆ F)
    (γ : CellName) (q : Qp) (v : MrValue) :
    ⊢@{IProp GF}
    localPlace X86_64 fr dst id_d ba_d arcRefShrMyCellU64Ty arcSz8 arcAl8 -∗
    localPlace X86_64 fr src id_s ba_s arcMyCellU64Ty arcSz8 arcAl8 -∗
    live_place_pts_uninit X86_64 pc.env (stackPlace id_d ba_d) (.own 1) arcRefShrMyCellU64Ty -∗
    cellShr X86_64 pool N pc.env (stackPlace id_s ba_s) arcMyCellU64Ty γ q -∗
    cellVal γ.val v -∗
    na_own (GF := GF) pool F -∗
    live_place_inbounds X86_64 (stackPlace id_s ba_s) arcSz8 -∗
    ((live_place_pts X86_64 pc.env (stackPlace id_d ba_d) (.own 1) (.Ptr (stackPlace id_s ba_s).ptr) arcRefShrMyCellU64Ty -∗
      cellShr X86_64 pool N pc.env (stackPlace id_s ba_s) arcMyCellU64Ty γ q -∗
      cellVal γ.val v -∗
      na_own (GF := GF) pool F -∗
      ∀ st', ⌜Thread.SameRuntime st.th st'.th⌝ -∗ LAstWP ctx ci TermPost ci.entryMask rest post st') -∗
      LAstWP ctx ci TermPost ci.entryMask _ post st) := by
  iintro #Hlp_d #Hlp_s Hun_d Hshr Hval Hpool #Hinb_s Hcont
  iapply last_fupd
  imod (cell_get_acc (E := ⊤) pool N pc.env (stackPlace id_s ba_s) arcMyCellU64Ty γ q v (fun _ => iprop(emp)) (@CoPset.subseteq_top _) hNF)
    $$ [Hshr Hval Hpool] with ⟨Hpts, HP_emp, Hpool_diff, Hclose⟩
  · iframe Hshr Hval Hpool
  imodintro
  iapply (main_step_refLocal8 arcMyCellU64Ty arcRefShrMyCellU64Ty arcMyCellU64Pointee
    arcRefShrMyCellU64_eq arcMyCellU64Pointee_layout arcMyCellU64Pointee_inhabited
    arc_myCellU64_layout arc_refShrMyCellU64_wf hpc hbdl hk hp hres_d
    fr hst id_d ba_d id_s ba_s hpos_s hal_s hinb_s8 v) $$ Hlp_d Hlp_s Hun_d Hpts Hinb_s
  iintro Hp_d Hpts %st' %hsr'
  iapply last_fupd
  imod Hclose $$ [Hpts HP_emp Hpool_diff] with ⟨Hshr, Hval, Hpool⟩; · iframe Hpts HP_emp Hpool_diff
  imodintro
  iapply Hcont $$ Hp_d Hshr Hval Hpool %st' []
  ipureintro; exact hsr'

/-- Reusable step for `_dst := Use(Copy(*_src), withRetag)` loading `data : u64` through
    `&u64` (`arcRefShrU64Ty`) backed by `arcHandle`. -/
private theorem main_step_copyDerefRefU64_arcHandle {hlc : HasLC} {GF : BundledGFunctors}
    [InvGS_gen hlc GF] [BasicMemGS X86_64 GF] [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF]
    [LLBCBaseGS GF] [ArcLibGS GF]
    {pc : ProgCtx X86_64} {sem : SemCtx X86_64 GF pc}
    {ctx : AstFunCtx X86_64 GF pc sem} {ci : AstCallerInfo X86_64 ctx}
    {TermPost : TerminationInfo → IProp GF}
    {dst src : Nat} {dty rty uty : MiniRust.LLBC.Ty} {withRetag : Bool}
    {rest : List MiniRust.LLBC.Statement} {post : LAstPost X86_64 GF}
    {st : AstState X86_64 ctx ci
      (.Assign { kind := .Local dst, ty := dty }
        (.Use (.Copy { kind := .Projection { kind := .Local src, ty := rty } .Deref, ty := uty }) withRetag) :: rest)}
    (hpc : pc.env.prog = arcMonoProg) (hbdl : pc.bundle = arcProgBundle)
    (hk : ctx.krate = arcCrate) (hp : ctx.ptrSize = 8)
    (hnone_d : packedSubsliceInfoAny? arcCrate
      { kind := .Projection { kind := .Local src, ty := rty } .Deref, ty := uty } = none)
    (hres_u : checkAllMatchingPolyTysResolveFast arcCrate arcProgBundle ctx.κ.monoEnv uty arcU64Ty = true)
    (hno_retag : (withRetag && !tyDefinitelyNoRetag arcCrate dty) = false)
    (fr : StackFrame (BasicMem X86_64))
    (hst : st.th = { stack := (ci.callers ++ [ci.caller_fr]) ++ [fr], state := .Enabled, unwind_payloads := ci.up })
    (id_d : AllocId) (ba_d : Address) (id_s : AllocId) (ba_s : Address)
    (aid : AllocId) (ptr : MrThinPtr) (cap : Nat) (γ : GName) (q : Qp) (data : UInt64)
    (hptr_al8 : arcAl8.isAligned ptr.addr = true) :
    ⊢@{IProp GF}
    localPlace X86_64 fr dst id_d ba_d arcU64Ty arcSz8 arcAl8 -∗
    localPlace X86_64 fr src id_s ba_s arcRefShrU64Ty arcSz8 arcAl8 -∗
    live_place_pts_uninit X86_64 pc.env (stackPlace id_d ba_d) (.own 1) arcU64Ty -∗
    live_place_pts X86_64 pc.env (stackPlace id_s ba_s) (.own 1)
      (.Ptr (arcInnerU64Layout.dataPlace ptr).ptr) arcRefShrU64Ty -∗
    arcHandle arcArcN pc.env ptr arcInnerU64Layout aid cap γ q
      (.Int (Int.ofNat data.toNat)) (fun _ => iprop(emp)) -∗
    ((live_place_pts X86_64 pc.env (stackPlace id_d ba_d) (.own 1) (.Int (Int.ofNat data.toNat)) arcU64Ty -∗
      live_place_pts X86_64 pc.env (stackPlace id_s ba_s) (.own 1)
        (.Ptr (arcInnerU64Layout.dataPlace ptr).ptr) arcRefShrU64Ty -∗
      arcHandle arcArcN pc.env ptr arcInnerU64Layout aid cap γ q
        (.Int (Int.ofNat data.toNat)) (fun _ => iprop(emp)) -∗
      ∀ st', ⌜Thread.SameRuntime st.th st'.th⌝ -∗ LAstWP ctx ci TermPost ci.entryMask rest post st') -∗
      LAstWP ctx ci TermPost ci.entryMask _ post st) := by
  iintro #Hlp_d #Hlp_s Hun_d Hp_s Hhandle Hcont
  let dPlace : MrPlace := arcInnerU64Layout.dataPlace ptr
  iapply last_fupd
  imod (arcHandle_extract_data_inbounds arcArcN pc.env ptr aid cap γ q (.Int (Int.ofNat data.toNat))
    (fun _ => iprop(emp))) $$ Hhandle with ⟨Hhandle, #Hinb_data⟩
  imodintro
  icases arc_deref_read arcArcN pc.env ptr arcInnerU64Layout aid cap γ q (.Int (Int.ofNat data.toNat))
    (fun _ => iprop(emp)) $$ Hhandle with ⟨Hdata, Hrestore⟩
  ihave Hdata := arc_iprop_cast _ (live_place_pts X86_64 pc.env dPlace (.own q) (.Int (Int.ofNat data.toNat)) arcU64Ty) $$ Hdata
  last_assign_uninit
  iintro %mD %mR %mmD %mmR %⟨hplD, hrlR, hpiD, hviR⟩
  rw [hk, hp, hbdl] at hplD hrlR; rw [hbdl, hpc] at hpiD hviR
  rw [arc_placeLowers_local hplD] at hpiD; rw [arc_placeInst_local hpiD]
  obtain ⟨pt_u, hmR, hty_u⟩ := arc_opLowers_copyDerefLocal hnone_d (arc_rvalueLowers_use hrlR)
  subst hmR
  have hr_u := resolvePolyTy_of_tyLowers_fast hres_u hty_u
  have hmmR : mmR = .Load (.Deref (.Load (.Local ⟨mkName src⟩)) arcU64Ty) := by
    cases hviR with
    | load _ mp hpi =>
      cases hpi with
      | deref _ _ mOp mTy hviO hrS =>
        change resolvePolyTy? X86_64 arcProgBundle ctx.κ.monoEnv pt_u = .ok mTy at hrS
        rw [hr_u] at hrS; have hmTy := (Except.ok.inj hrS).symm; subst hmTy
        rw [arc_valueInst_loadLocal hviO]
  subst hmmR
  have hcur : st.th.curFrame = .ret fr := by rw [hst]; exact Thread.curFrame_append_singleton ..
  have hdPlace_al8 : arcAl8.isAligned dPlace.ptr.thin_pointer.addr = true := by
    have hr : arcInnerDataOff.raw = 0 ∨ arcInnerDataOff.raw = 8 := by decide
    dsimp only [dPlace, arcInnerU64Layout, ArcInnerLayout.dataPlace, ArcInnerLayout.innerPlace, placeOffset, ThinPointer.widen]
    rcases hr with h0 | h8
    · have hb : arcInnerDataOff.bytes = 0 := by simp [Size.bytes, h0]
      rw [hb, Int.add_zero]; exact hptr_al8
    · have hb : arcInnerDataOff.bytes = 8 := by simp [Size.bytes, h8]
      rw [hb]; exact Align.isAligned_add_of_dvd hptr_al8 (by main_fast)
  have hd_u64 : iprop(live_place_pts X86_64 pc.env dPlace (.own q) (.Int (Int.ofNat data.toNat)) arcU64Ty ∗
      live_place_inbounds X86_64 dPlace arcSz8) ⊢@{IProp GF}
      WPi (embedLangStep ci.tid (pc.env.checkValueDerefLang (.Ptr dPlace.ptr) arcRefShrU64Ty).run) @>
        langH X86_64 (threadWP pc.env TermPost) NoErrPost; ⊤
        {{ fun () => iprop(live_place_pts X86_64 pc.env dPlace (.own q) (.Int (Int.ofNat data.toNat)) arcU64Ty ∗
          live_place_inbounds X86_64 dPlace arcSz8) }} :=
    live_checkValueDeref_ptr_sized (threadWP pc.env TermPost) NoErrPost ci.tid pc.env dPlace (.own q)
      (.Int (Int.ofNat data.toNat)) arcU64Ty (.Ref .Immutable arcU64Pointee) arcU64Pointee arcSz8 arcAl8
      rfl rfl arc_u64_layout
  ihave Hpl_d := lplace_local ctx.κ ci.γt ci.γf (threadWP pc.env TermPost) NoErrPost ci.tid st.th fr
    dst id_d ba_d arcU64Ty arcSz8 arcAl8 hcur $$ Hlp_d
  iapply (LPlaceWP_wand ctx.κ ci.γt ci.γf (threadWP pc.env TermPost) NoErrPost ci.tid) $$
    [Hun_d Hp_s Hdata Hrestore Hcont] Hpl_d
  iintro %pd %tyd ⟨%hpd, %htyd⟩; subst pd tyd
  have Hld : iprop(
      localPlace X86_64 fr src id_s ba_s arcRefShrU64Ty arcSz8 arcAl8 ∗
      live_place_inbounds X86_64 dPlace arcSz8 ∗
      live_place_pts X86_64 pc.env (stackPlace id_s ba_s) (.own 1) (.Ptr dPlace.ptr) arcRefShrU64Ty ∗
      live_place_pts X86_64 pc.env dPlace (.own q) (.Int (Int.ofNat data.toNat)) arcU64Ty) ⊢@{IProp GF}
      LValWP ctx.κ ci.γt ci.γf (threadWP pc.env TermPost) NoErrPost ci.tid ⊤ ci.entryMask ci.entryMask st.th
        (.Load (.Deref (.Load (.Local ⟨mkName src⟩)) arcU64Ty))
        (fun vr tyr => iprop(⌜vr = .Int (Int.ofNat data.toNat) ∧ tyr = arcU64Ty⌝ ∗
          live_place_pts X86_64 pc.env (stackPlace id_s ba_s) (.own 1) (.Ptr dPlace.ptr) arcRefShrU64Ty ∗
          live_place_pts X86_64 pc.env dPlace (.own q) (.Int (Int.ofNat data.toNat)) arcU64Ty)) := by
    refine lval_load_noSafePtrs_live ctx.κ ci.γt ci.γf (threadWP pc.env TermPost) NoErrPost ci.tid st.th _ _ _ ?_
    refine lplace_deref_ref_live_pts ctx.κ ci.γt ci.γf (threadWP pc.env TermPost) NoErrPost ci.tid st.th _ arcU64Ty _ _ ?_
    iintro ⟨#Hlp_s, #Hinb_data, Hp_s, Hdata⟩
    ihave Hld_s := lval_load_local_live ctx.κ ci.γt ci.γf (threadWP pc.env TermPost) NoErrPost ci.tid st.th fr
      src id_s ba_s arcRefShrU64Ty arcSz8 arcAl8 (.own 1) (.Ptr dPlace.ptr) _ hcur
      (hpc ▸ arc_refShrU64_wf) hd_u64 $$ Hlp_s Hp_s [Hdata]
    · iframe Hdata Hinb_data
    iapply (LValWP_wand ctx.κ ci.γt ci.γf (threadWP pc.env TermPost) NoErrPost ci.tid) $$ [] Hld_s
    iintro %vs %tys ⟨⟨%hvs, %htys⟩, Hp_s, Hdata, _⟩; subst vs tys
    iexists (.Ref .Immutable arcU64Pointee), arcU64Pointee, dPlace, (.own q), (.Int (Int.ofNat data.toNat)), arcU64Ty,
      arcSz8, arcAl8, (.Sized arcSz8 arcAl8), arcAl8
    isplitr
    · ipureintro
      exact ⟨rfl, rfl, rfl, rfl, rfl, arc_u64_layout,
        Ty.layout_eq_ret_of_layout? X86_64 arcU64Ty (.Sized arcSz8 arcAl8) arc_u64_layout, rfl, hdPlace_al8⟩
    isplitl [Hdata]; · iexact Hdata
    isplitr; · iexact Hinb_data
    iintro Hdata
    iexists (.own q), (.Int (Int.ofNat data.toNat))
    isplitr; · (ipureintro; exact ⟨arc_u64_wf _, arc_u64_noSafePtrs⟩)
    isplitl [Hdata]; · iexact Hdata
    iintro Hdata
    isplitr; · (ipureintro; exact ⟨rfl, rfl⟩)
    iframe Hp_s Hdata
  ihave Hl := Hld $$ [Hp_s Hdata]; · iframe Hlp_s Hinb_data Hp_s Hdata
  iapply (LValWP_wand ctx.κ ci.γt ci.γf (threadWP pc.env TermPost) NoErrPost ci.tid) $$
    [Hun_d Hrestore Hcont] Hl
  iintro %vr %tyr ⟨⟨%hvr, %htyr⟩, Hp_s, Hdata⟩; subst hvr htyr
  isplitr; · (ipureintro; exact ⟨rfl, arc_widePtrWf, arc_u64_wf _⟩)
  isplitl [Hun_d]; · (dsimp only [stackPlace]; iexact Hun_d)
  isplitr; · iapply arc_u64_val_valid
  simp only [rvalueNeedsRetag, hk, hno_retag, Bool.false_eq_true, ↓reduceIte]
  iintro Hp_d %st' %hsr'
  ihave Hhandle := Hrestore $$ [Hdata]; · (iapply (arc_iprop_eq_entails ?_) $$ Hdata; rfl)
  irevert Hp_d; dsimp only [stackPlace]; iintro Hp_d
  iapply Hcont $$ Hp_d Hp_s Hhandle %st' []
  ipureintro; exact hsr'

/-- Reusable step for `Call _dst := callee(Const cVal)` where `callee` takes one `u64` constant
    and returns an 8-byte `noSafePtrs` type (`MyArc<u64>` or `MyCell<u64>`). -/
private theorem main_step_call1ConstU64 {hlc : HasLC} {GF : BundledGFunctors}
    [InvGS_gen hlc GF] [BasicMemGS X86_64 GF] [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF] [LLBCBaseGS GF]
    {pc : ProgCtx X86_64} {sem : SemCtx X86_64 GF pc}
    {ctx : AstFunCtx X86_64 GF pc sem} {ci : AstCallerInfo X86_64 ctx}
    {TermPost : TerminationInfo → IProp GF}
    {dst : Nat} {dty cty : MiniRust.LLBC.Ty} {fp : MiniRust.LLBC.FnPtr}
    {onUnwind : MiniRust.LLBC.Block} {rest : List MiniRust.LLBC.Statement} {post : LAstPost X86_64 GF}
    {cVal : UInt64} {cInt : Int}
    {st : AstState X86_64 ctx ci
      (.Call { func := .Regular fp,
               args := [.Const { kind := .Integer { value := cInt, ty := .Unsigned .U64 }, ty := cty }] }
        { kind := .Local dst, ty := dty } onUnwind :: rest)}
    (calleeName : FnName) (calleeMfn : Function) (retTy : MiniRust.Ty)
    (hcallee_get0 : arcMonoProg.functions.get calleeName = some calleeMfn)
    (hcallee_cc : calleeMfn.calling_convention = .Rust)
    (hcallee_ret : calleeMfn.locals.get calleeMfn.ret = some retTy)
    (hcallee_args : calleeMfn.args = [⟨mkName 1⟩])
    (hcallee_arg1 : calleeMfn.locals.get ⟨mkName 1⟩ = some arcU64Ty)
    (hret_abi : checkAbiCompatibility retTy retTy = .ret true)
    (hret_wf : retTy.Wf X86_64 arcMonoProg)
    (hret_noSafe : retTy.hasNoSafePtrs = true)
    (spec : LFnSpec GF)
    (hspec : ⊢@{IProp GF} lfn_spec pc TermPost calleeMfn spec)
    (hpc : pc.env.prog = arcMonoProg) (hbdl : pc.bundle = arcProgBundle)
    (hk : ctx.krate = arcCrate) (hp : ctx.ptrSize = 8) (htbl : ctx.tbl = arcProgTbl)
    (hnot_packed : placePackedMinAlignAny? arcCrate { kind := .Local dst, ty := dty } = none)
    (hdir : RegularDirectCall ctx fp)
    (hno_c : checkCallRegularAbi arcCrate fp .C = false)
    (hcallee : checkAllMatchingFnPtrsInstToFast arcCrate arcProgBundle arcProgTbl ctx.κ.monoEnv fp calleeName = true)
    (hres_c : checkAllMatchingPolyTysResolveFast arcCrate arcProgBundle ctx.κ.monoEnv cty arcU64Ty = true)
    (hfn_dom : ∀ fnName func, pc.env.prog.functions.get fnName = some func → ∃ fnPtr, FnPtrDomValid pc.env fnName fnPtr)
    (hmfn_dst : ctx.mfn.locals.get ⟨mkName dst⟩ = some retTy)
    (fr : StackFrame (BasicMem X86_64))
    (hst : st.th = { stack := (ci.callers ++ [ci.caller_fr]) ++ [fr], state := .Enabled, unwind_payloads := ci.up })
    (id_d : AllocId) (ba_d : Address) (hget_d : fr.locals.get ⟨mkName dst⟩ = some ⟨ba_d, some (id_d, ())⟩)
    (hcInt : cInt = Int.ofNat cVal.toNat := by rfl) :
    ⊢@{IProp GF}
    live_place_pts_uninit X86_64 pc.env (stackPlace id_d ba_d) (.own 1) retTy -∗
    spec.Pre ci.γt [(.Int (Int.ofNat cVal.toNat), arcU64Ty)] -∗
    ((∀ rv, spec.Post ci.γt rv -∗
      live_place_pts X86_64 pc.env (stackPlace id_d ba_d) (.own 1) rv retTy -∗
      ∀ st', ⌜Thread.SameRuntime st.th st'.th⌝ -∗ LAstWP ctx ci TermPost ci.entryMask rest post st') -∗
      LAstWP ctx ci TermPost ci.entryMask _ post st) := by
  iintro Hun_d Hpre Hk
  have hcallee_get : pc.env.prog.functions.get calleeName = some calleeMfn := by rw [hpc]; exact hcallee_get0
  have hwf_vsz := function_wf_of_initOk arcMonoProg_initOk hcallee_get0
  iapply (Iris.BI.later_intro.trans (last_call_lfn_local_uninit (lid := dst) rfl (hk ▸ hnot_packed)
    retTy ⟨ba_d, some (id_d, ())⟩ hmfn_dst (hpc ▸ hret_wf) hret_noSafe
    ⟨fr, by rw [hst]; simp, hget_d⟩
    fp rfl hdir
    (fun callee fnName hfp hci => by
      rw [hk, hp, hbdl] at hfp; rw [hbdl, hpc, htbl] at hci
      rw [calleeInst_of_fnPtrLowers_fast hcallee hfp hci]
      exact hfn_dom calleeName calleeMfn hcallee_get)
    spec _ (BIBase.Entails.refl _)))
  · iintro %callee %cc %cargs %fnName %callee_fn %mArgs %⟨hfp, habi, hcargs, hci, hfn_p, hargs_i⟩
    rw [hk, hp, hbdl] at hfp hcargs; rw [hbdl, hpc, htbl] at hci hargs_i
    have hfn_eq : fnName = calleeName := calleeInst_of_fnPtrLowers_fast hcallee hfp hci
    subst hfn_eq; rw [hcallee_get] at hfn_p; have hcf := Option.some.inj hfn_p; subst hcf
    have hcc_eq : cc = .Rust := by
      cases cc with | Rust => rfl | C => exfalso; rw [hk, hno_c] at habi; cases habi
    subst hcc_eq
    rcases cargs with _ | ⟨ca1, _ | _⟩ <;> simp [CallArgsLowers, checkCallArgsLowers] at hcargs
    cases ca1 with
    | InPlace _ => exfalso; dsimp only [checkCallArgLowers] at hcargs; cases hcargs
    | ByValue pv1 =>
      dsimp only [checkCallArgLowers] at hcargs
      obtain ⟨pt_c, hpv1, hty_c⟩ := arc_opLowers_constInt hcargs
      subst hpv1
      have hr_c := resolvePolyTy_of_tyLowers_fast hres_c hty_c
      cases hargs_i with
      | cons ha1 hnil =>
        cases hnil with
        | nil =>
          cases ha1 with
          | byValue _ mv1 hvi1 =>
            rw [arc_valueInst_constInt hr_c rfl hvi1]
            isplitr; · iapply hspec
            isplitl [Hun_d]; · (dsimp only [stackPlace]; iexact Hun_d)
            iapply (LArgListWP_cons ctx.κ ci.γt ci.γf (threadWP pc.env TermPost) ci.tid (F₂ := ci.entryMask) st.th _ _ _ _ (BIBase.Entails.refl _))
            iapply larg_byValue
            ihave Hc := lval_const_int ctx.κ ci.γt ci.γf (threadWP pc.env TermPost) NoErrPost ci.tid
              (E := ⊤) (F := ci.entryMask) st.th cInt (.Int arcU64Int) $$ []; { itrivial }
            iapply (LValWP_wand ctx.κ ci.γt ci.γf (threadWP pc.env TermPost) NoErrPost ci.tid) $$ [Hpre Hk] Hc
            iintro %vc %tc ⟨%hvc, %htc⟩
            subst hcInt
            have htc' : tc = arcU64Ty := htc
            subst hvc htc'
            ihave Hnil := LArgListWP_nil ctx.κ ci.γt ci.γf (threadWP pc.env TermPost) ci.tid (F := ci.entryMask) st.th $$ []; { itrivial }
            iapply (LArgListWP_wand ctx.κ ci.γt ci.γf (threadWP pc.env TermPost) ci.tid) $$ [Hpre Hk] Hnil
            iintro %vs %hvs; subst vs
            isplitr
            · ipureintro
              refine ⟨hpc ▸ hwf_vsz.1, hwf_vsz.2, hcallee_cc.symm, hcallee_ret, hret_abi,
                by rw [hcallee_args]; rfl, ?_⟩
              intro loc cval cty hmem_a
              rw [hcallee_args] at hmem_a
              change (loc, cval, cty) ∈ [(⟨mkName 1⟩, .Int (Int.ofNat cVal.toNat), arcU64Ty)] at hmem_a
              simp only [List.mem_singleton, Prod.mk.injEq] at hmem_a
              rcases hmem_a with ⟨rfl, rfl, rfl⟩
              exact ⟨arcU64Ty, hcallee_arg1, by main_fast, arc_u64_wf _⟩
            isplitr; · (dsimp only [listSep]; isplitr; { iapply arc_u64_val_valid }; itrivial)
            isplitl [Hpre]; · iexact Hpre
            iintro %rv Hpost Hp_d %st' %hsr'
            irevert Hp_d; dsimp only [stackPlace]; iintro Hp_d
            iapply Hk $$ %rv Hpost Hp_d %st' []; ipureintro; exact hsr'

/-- Reusable step for `Call _dst := MyArc<u64>::clone_arc(Move _src)` (`FD[9]<u64>`). -/
private theorem main_step_callMyArcClone {hlc : HasLC} {GF : BundledGFunctors}
    [InvGS_gen hlc GF] [BasicMemGS X86_64 GF] [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF]
    [LLBCBaseGS GF] [ArcLibGS GF]
    {pc : ProgCtx X86_64} {sem : SemCtx X86_64 GF pc}
    {ctx : AstFunCtx X86_64 GF pc sem} {ci : AstCallerInfo X86_64 ctx}
    {TermPost : TerminationInfo → IProp GF}
    {dst src : Nat} {dty sty : MiniRust.LLBC.Ty} {fp : MiniRust.LLBC.FnPtr}
    {onUnwind : MiniRust.LLBC.Block} {rest : List MiniRust.LLBC.Statement} {post : LAstPost X86_64 GF}
    {st : AstState X86_64 ctx ci
      (.Call { func := .Regular fp, args := [.Move { kind := .Local src, ty := sty }] }
        { kind := .Local dst, ty := dty } onUnwind :: rest)}
    (hpc : pc.env.prog = arcMonoProg) (hbdl : pc.bundle = arcProgBundle)
    (hk : ctx.krate = arcCrate) (hp : ctx.ptrSize = 8) (htbl : ctx.tbl = arcProgTbl)
    (hnot_packed : placePackedMinAlignAny? arcCrate { kind := .Local dst, ty := dty } = none)
    (hdir : RegularDirectCall ctx fp)
    (hno_c : checkCallRegularAbi arcCrate fp .C = false)
    (hcallee : checkAllMatchingFnPtrsInstToFast arcCrate arcProgBundle arcProgTbl ctx.κ.monoEnv fp myArcCloneU64Name = true)
    (hfn_dom : ∀ fnName func, pc.env.prog.functions.get fnName = some func → ∃ fnPtr, FnPtrDomValid pc.env fnName fnPtr)
    (hmfn_dst : ctx.mfn.locals.get ⟨mkName dst⟩ = some arcMyArcU64Ty)
    (hmfn_src : ctx.mfn.locals.get ⟨mkName src⟩ = some arcRefShrMyArcU64Ty)
    (fr : StackFrame (BasicMem X86_64))
    (hst : st.th = { stack := (ci.callers ++ [ci.caller_fr]) ++ [fr], state := .Enabled, unwind_payloads := ci.up })
    (hfn_fr : fr.func = ctx.mfn)
    (id_d : AllocId) (ba_d : Address) (hget_d : fr.locals.get ⟨mkName dst⟩ = some ⟨ba_d, some (id_d, ())⟩)
    (id_s : AllocId) (ba_s : Address) (hget_s : fr.locals.get ⟨mkName src⟩ = some ⟨ba_s, some (id_s, ())⟩)
    (pl : MrPlace) (aid : AllocId) (ptr : MrThinPtr) (cap : Nat) (γ : GName) (q : Qp) (data : UInt64)
    (hpl_al : pl.aligned = true) (hpl_meta : pl.ptr.metadata = none)
    (hptr_pos : 0 < ptr.addr) (hptr_al8 : arcAl8.isAligned ptr.addr = true)
    (hptr_inb16 : SpecInt.inBounds (ptr.addr + 16) .Unsigned (Target.ptrSize X86_64) = true)
    (hptr_inb0 : SpecInt.inBounds ptr.addr .Unsigned (Target.ptrSize X86_64) = true)
    (hptr_prov : ptr.provenance = some (aid, ())) :
    ⊢@{IProp GF}
    alloc_info (T := X86_64) id_s .Stack ba_s arcSz8 arcAl8 -∗
    live_place_pts_uninit X86_64 pc.env (stackPlace id_d ba_d) (.own 1) arcMyArcU64Ty -∗
    live_place_pts X86_64 pc.env (stackPlace id_s ba_s) (.own 1) (.Ptr pl.ptr) arcRefShrMyArcU64Ty -∗
    live_place_pts X86_64 pc.env pl (.own 1) (.Tuple [.Ptr (ptr.widen none)]) arcMyArcU64Ty -∗
    live_place_inbounds X86_64 pl arcSz8 -∗
    arcHandle arcArcN pc.env ptr arcInnerU64Layout aid cap γ q (.Int (Int.ofNat data.toNat)) (fun _ => iprop(emp)) -∗
    arcCredit γ 1 -∗
    ((live_place_pts X86_64 pc.env (stackPlace id_d ba_d) (.own 1) (.Tuple [.Ptr (ptr.widen none)]) arcMyArcU64Ty -∗
      live_place_pts_uninit X86_64 pc.env (stackPlace id_s ba_s) (.own 1) arcRefShrMyArcU64Ty -∗
      live_place_pts X86_64 pc.env pl (.own 1) (.Tuple [.Ptr (ptr.widen none)]) arcMyArcU64Ty -∗
      arcHandle arcArcN pc.env ptr arcInnerU64Layout aid cap γ q.half (.Int (Int.ofNat data.toNat)) (fun _ => iprop(emp)) -∗
      arcHandle arcArcN pc.env ptr arcInnerU64Layout aid cap γ q.half (.Int (Int.ofNat data.toNat)) (fun _ => iprop(emp)) -∗
      ∀ st', ⌜Thread.SameRuntime st.th st'.th⌝ -∗ LAstWP ctx ci TermPost ci.entryMask rest post st') -∗
      LAstWP ctx ci TermPost ci.entryMask _ post st) := by
  iintro #Hinfo_s Hun_d Hp_s Hpl #Hinb_pl Hhandle Hcred Hk
  have hcl_get : pc.env.prog.functions.get myArcCloneU64Name = some myArcCloneU64Mfn := by rw [hpc]; main_fast
  have hcl_wf_vsz := function_wf_of_initOk arcMonoProg_initOk (by main_fast : arcMonoProg.functions.get myArcCloneU64Name = some myArcCloneU64Mfn)
  iapply (Iris.BI.later_intro.trans (last_call_lfn_local_uninit (lid := dst) rfl (hk ▸ hnot_packed)
    arcMyArcU64Ty ⟨ba_d, some (id_d, ())⟩ hmfn_dst (hpc ▸ arc_myArcU64_wf) arc_myArcU64_noSafePtrs
    ⟨fr, by rw [hst]; simp, hget_d⟩
    fp rfl hdir
    (fun callee fnName hfp hci => by
      rw [hk, hp, hbdl] at hfp; rw [hbdl, hpc, htbl] at hci
      rw [calleeInst_of_fnPtrLowers_fast hcallee hfp hci]
      exact hfn_dom myArcCloneU64Name myArcCloneU64Mfn hcl_get)
    (myArcCloneU64Spec pc (.own 1) pl aid ptr cap γ q data) _ (BIBase.Entails.refl _)))
  · iintro %callee %cc %cargs %fnName %callee_fn %mArgs %⟨hfp, habi, hcargs, hci, hfn_p, hargs_i⟩
    rw [hk, hp, hbdl] at hfp hcargs; rw [hbdl, hpc, htbl] at hci hargs_i
    have hfn_eq : fnName = myArcCloneU64Name := calleeInst_of_fnPtrLowers_fast hcallee hfp hci
    subst hfn_eq; rw [hcl_get] at hfn_p; have hcf := Option.some.inj hfn_p; subst hcf
    have hcc_eq : cc = .Rust := by
      cases cc with | Rust => rfl | C => exfalso; rw [hk, hno_c] at habi; cases habi
    subst hcc_eq
    rcases cargs with _ | ⟨ca1, _ | _⟩ <;> simp [CallArgsLowers, checkCallArgsLowers] at hcargs
    cases ca1 with
    | ByValue _ => exfalso; dsimp only [checkCallArgLowers] at hcargs; revert hcargs; simp [packedSubsliceInfoAny?]
    | InPlace pp1 =>
      dsimp only [checkCallArgLowers] at hcargs; simp only [Bool.and_eq_true] at hcargs
      rw [arc_placeLowers_local hcargs.2] at hargs_i
      cases hargs_i with
      | cons ha1 hnil =>
        cases hnil with
        | nil =>
          cases ha1 with
          | inPlace _ mp1 hpi1 =>
            rw [arc_placeInst_local hpi1]
            isplitr; · iapply (myArcCloneU64_lfn_spec pc hpc hbdl TermPost hfn_dom (.own 1) pl aid ptr cap γ q data)
            isplitl [Hun_d]; · (dsimp only [stackPlace]; iexact Hun_d)
            ihave #Hlp_s := arc_localPlace_of_allocInfo fr src id_s ba_s arcRefShrMyArcU64Ty arcSz8 arcAl8
              (by rw [hfn_fr]; exact hmfn_src) hget_s $$ Hinfo_s
            have hcur : st.th.curFrame = .ret fr := by rw [hst]; exact Thread.curFrame_append_singleton ..
            let D_s : IProp GF := iprop(live_place_pts X86_64 pc.env pl (.own 1) (.Tuple [.Ptr (ptr.widen none)]) arcMyArcU64Ty ∗
              live_place_inbounds X86_64 pl arcSz8)
            have hd_s : D_s ⊢@{IProp GF}
                WPi (embedLangStep ci.tid (pc.env.checkValueDerefLang (.Ptr pl.ptr) arcRefShrMyArcU64Ty).run) @>
                  langH X86_64 (threadWP pc.env TermPost) NoErrPost; ⊤ {{ fun () => D_s }} := by
              rw [arcRefShrMyArcU64_eq]
              exact live_checkValueDeref_ptr_sized (threadWP pc.env TermPost) NoErrPost ci.tid pc.env pl (.own 1)
                (.Tuple [.Ptr (ptr.widen none)]) arcMyArcU64Ty (.Ref .Immutable arcMyArcU64Pointee)
                arcMyArcU64Pointee arcSz8 arcAl8 rfl (by rw [arcMyArcU64Pointee_layout, hpl_meta]; rfl) arc_myArcU64_layout
            iapply (LArgListWP_cons ctx.κ ci.γt ci.γf (threadWP pc.env TermPost) ci.tid (F₂ := ci.entryMask) st.th _ _ _ _ (BIBase.Entails.refl _))
            · iapply (larg_inPlace_live ctx.κ ci.γt ci.γf (threadWP pc.env TermPost) NoErrPost ci.tid
                (F₁ := ci.entryMask) (F₂ := ci.entryMask) st.th (.Local ⟨mkName src⟩) _ _ (BIBase.Entails.refl _))
              · ihave Hpl_s := lplace_local ctx.κ ci.γt ci.γf (threadWP pc.env TermPost) NoErrPost ci.tid st.th fr src id_s ba_s
                  arcRefShrMyArcU64Ty arcSz8 arcAl8 hcur $$ Hlp_s
                iapply (LPlaceWP_wand ctx.κ ci.γt ci.γf (threadWP pc.env TermPost) NoErrPost ci.tid) $$
                  [Hp_s Hpl Hhandle Hcred Hk] Hpl_s
                iintro %ps %tys ⟨%hps, %htys⟩; subst hps htys
                iexists (.Ptr pl.ptr), D_s
                isplitr; · (ipureintro; exact ⟨hpc ▸ arc_refShrMyArcU64_wf, hd_s⟩)
                isplitl [Hp_s]; · (dsimp only [stackPlace]; iexact Hp_s)
                isplitl [Hpl]; · (dsimp only [D_s]; iframe Hpl Hinb_pl)
                iintro ⟨Hun_s, #Hv_s, ⟨Hpl, _⟩⟩
                ihave Hnil := LArgListWP_nil ctx.κ ci.γt ci.γf (threadWP pc.env TermPost) ci.tid (F := ci.entryMask) st.th $$ []; { itrivial }
                iapply (LArgListWP_wand ctx.κ ci.γt ci.γf (threadWP pc.env TermPost) ci.tid) $$
                  [Hun_s Hpl Hhandle Hcred Hk] Hnil
                iintro %vs %hvs; subst hvs
                isplitr
                · ipureintro
                  refine ⟨hpc ▸ hcl_wf_vsz.1, hcl_wf_vsz.2, by main_fast, by main_fast, by main_fast, by main_fast, ?_⟩
                  intro loc cval cty hmem_a
                  change (loc, cval, cty) ∈ [(⟨mkName 1⟩, .Ptr pl.ptr, arcRefShrMyArcU64Ty)] at hmem_a
                  simp only [List.mem_singleton, Prod.mk.injEq] at hmem_a
                  rcases hmem_a with ⟨rfl, rfl, rfl⟩
                  exact ⟨arcRefShrMyArcU64Ty, by main_fast, by main_fast, hpc ▸ arc_refShrMyArcU64_wf⟩
                isplitr; · (dsimp only [listSep]; isplitr; { iexact Hv_s }; itrivial)
                isplitl [Hpl Hhandle Hcred]
                · iunfold myArcCloneU64Spec
                  isplitr; · (ipureintro; exact ⟨rfl, hpl_al, hpl_meta, hptr_pos, hptr_al8, hptr_inb16, hptr_inb0, hptr_prov⟩)
                  iframe Hpl Hinb_pl Hhandle Hcred
                iintro %rv Hpost Hp_d %st' %hsr'
                iunfold myArcCloneU64Spec at Hpost
                icases Hpost with ⟨%hrv, Hpl, _, Hh1, Hh2⟩; subst hrv
                irevert Hp_d Hun_s; dsimp only [stackPlace]; iintro Hp_d Hun_s
                iapply Hk $$ Hp_d Hun_s Hpl Hh1 Hh2 %st' []
                ipureintro; exact hsr'

/-- Reusable step for `Call _dst := MyArc<u64>::get_ref(Move _src)` (`FD[10]<u64>`), returning
    `&u64` (`arcRefShrU64Ty`) and validating the returned reference via `lstmt_validate_live`. -/
private theorem main_step_callMyArcGetRef {hlc : HasLC} {GF : BundledGFunctors}
    [InvGS_gen hlc GF] [BasicMemGS X86_64 GF] [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF]
    [LLBCBaseGS GF] [ArcLibGS GF]
    {pc : ProgCtx X86_64} {sem : SemCtx X86_64 GF pc}
    {ctx : AstFunCtx X86_64 GF pc sem} {ci : AstCallerInfo X86_64 ctx}
    {TermPost : TerminationInfo → IProp GF}
    {dst src : Nat} {dty sty : MiniRust.LLBC.Ty} {fp : MiniRust.LLBC.FnPtr}
    {onUnwind : MiniRust.LLBC.Block} {rest : List MiniRust.LLBC.Statement} {post : LAstPost X86_64 GF}
    {st : AstState X86_64 ctx ci
      (.Call { func := .Regular fp, args := [.Move { kind := .Local src, ty := sty }] }
        { kind := .Local dst, ty := dty } onUnwind :: rest)}
    (hpc : pc.env.prog = arcMonoProg) (hbdl : pc.bundle = arcProgBundle)
    (hk : ctx.krate = arcCrate) (hp : ctx.ptrSize = 8) (htbl : ctx.tbl = arcProgTbl)
    (hnot_packed : placePackedMinAlignAny? arcCrate { kind := .Local dst, ty := dty } = none)
    (hdir : RegularDirectCall ctx fp)
    (hno_c : checkCallRegularAbi arcCrate fp .C = false)
    (hcallee : checkAllMatchingFnPtrsInstToFast arcCrate arcProgBundle arcProgTbl ctx.κ.monoEnv fp myArcGetRefU64Name = true)
    (hfn_dom : ∀ fnName func, pc.env.prog.functions.get fnName = some func → ∃ fnPtr, FnPtrDomValid pc.env fnName fnPtr)
    (hmfn_dst : ctx.mfn.locals.get ⟨mkName dst⟩ = some arcRefShrU64Ty)
    (hmfn_src : ctx.mfn.locals.get ⟨mkName src⟩ = some arcRefShrMyArcU64Ty)
    (fr : StackFrame (BasicMem X86_64))
    (hst : st.th = { stack := (ci.callers ++ [ci.caller_fr]) ++ [fr], state := .Enabled, unwind_payloads := ci.up })
    (hfn_fr : fr.func = ctx.mfn)
    (id_d : AllocId) (ba_d : Address) (hget_d : fr.locals.get ⟨mkName dst⟩ = some ⟨ba_d, some (id_d, ())⟩)
    (id_s : AllocId) (ba_s : Address) (hget_s : fr.locals.get ⟨mkName src⟩ = some ⟨ba_s, some (id_s, ())⟩)
    (pl : MrPlace) (aid : AllocId) (ptr : MrThinPtr) (cap : Nat) (γ : GName) (q : Qp) (data : UInt64)
    (hpl_al : pl.aligned = true) (hpl_meta : pl.ptr.metadata = none)
    (hptr_pos : 0 < ptr.addr) (hptr_al8 : arcAl8.isAligned ptr.addr = true)
    (hptr_inb16 : SpecInt.inBounds (ptr.addr + 16) .Unsigned (Target.ptrSize X86_64) = true)
    (hptr_inb0 : SpecInt.inBounds ptr.addr .Unsigned (Target.ptrSize X86_64) = true)
    (hptr_prov : ptr.provenance = some (aid, ())) :
    ⊢@{IProp GF}
    alloc_info (T := X86_64) id_d .Stack ba_d arcSz8 arcAl8 -∗
    alloc_info (T := X86_64) id_s .Stack ba_s arcSz8 arcAl8 -∗
    live_place_pts_uninit X86_64 pc.env (stackPlace id_d ba_d) (.own 1) arcRefShrU64Ty -∗
    live_place_pts X86_64 pc.env (stackPlace id_s ba_s) (.own 1) (.Ptr pl.ptr) arcRefShrMyArcU64Ty -∗
    live_place_pts X86_64 pc.env pl (.own 1) (.Tuple [.Ptr (ptr.widen none)]) arcMyArcU64Ty -∗
    live_place_inbounds X86_64 pl arcSz8 -∗
    arcHandle arcArcN pc.env ptr arcInnerU64Layout aid cap γ q (.Int (Int.ofNat data.toNat)) (fun _ => iprop(emp)) -∗
    ((live_place_pts X86_64 pc.env (stackPlace id_d ba_d) (.own 1)
        (.Ptr (arcInnerU64Layout.dataPlace ptr).ptr) arcRefShrU64Ty -∗
      live_place_pts_uninit X86_64 pc.env (stackPlace id_s ba_s) (.own 1) arcRefShrMyArcU64Ty -∗
      live_place_pts X86_64 pc.env pl (.own 1) (.Tuple [.Ptr (ptr.widen none)]) arcMyArcU64Ty -∗
      arcHandle arcArcN pc.env ptr arcInnerU64Layout aid cap γ q (.Int (Int.ofNat data.toNat)) (fun _ => iprop(emp)) -∗
      ∀ st', ⌜Thread.SameRuntime st.th st'.th⌝ -∗ LAstWP ctx ci TermPost ci.entryMask rest post st') -∗
      LAstWP ctx ci TermPost ci.entryMask _ post st) := by
  iintro #Hinfo_d #Hinfo_s Hun_d Hp_s Hpl #Hinb_pl Hhandle Hk
  iapply last_fupd
  imod (arcHandle_extract_data_inbounds arcArcN pc.env ptr aid cap γ q (.Int (Int.ofNat data.toNat))
    (fun _ => iprop(emp))) $$ Hhandle with ⟨Hhandle, #Hinb_data⟩
  imodintro
  have hgr_get : pc.env.prog.functions.get myArcGetRefU64Name = some myArcGetRefU64Mfn := by rw [hpc]; main_fast
  have hgr_wf_vsz := function_wf_of_initOk arcMonoProg_initOk (by main_fast : arcMonoProg.functions.get myArcGetRefU64Name = some myArcGetRefU64Mfn)
  iapply (Iris.BI.later_intro.trans (last_call_lfn_uninit (hk ▸ hnot_packed) fp rfl hdir
    (fun callee fnName hfp hci => by
      rw [hk, hp, hbdl] at hfp; rw [hbdl, hpc, htbl] at hci
      rw [calleeInst_of_fnPtrLowers_fast hcallee hfp hci]
      exact hfn_dom myArcGetRefU64Name myArcGetRefU64Mfn hgr_get)
    (myArcGetRefU64Spec pc (.own 1) pl aid ptr cap γ q data) _ (BIBase.Entails.refl _)))
  · iintro %callee %cc %cargs %mDest %fnName %callee_fn %mArgs %mmDest
      %⟨hfp, habi, hcargs, hpl_d, hci, hfn_p, hargs_i, hdest_i⟩
    rw [hk, hp, hbdl] at hfp hcargs hpl_d; rw [hbdl, hpc, htbl] at hci hargs_i hdest_i
    have hmDest : mDest = .Local dst := arc_placeLowers_local hpl_d
    subst hmDest
    have hmmDest : mmDest = .Local ⟨mkName dst⟩ := arc_placeInst_local hdest_i
    subst hmmDest
    have hfn_eq : fnName = myArcGetRefU64Name := calleeInst_of_fnPtrLowers_fast hcallee hfp hci
    subst hfn_eq; rw [hgr_get] at hfn_p; have hcf := Option.some.inj hfn_p; subst hcf
    have hcc_eq : cc = .Rust := by
      cases cc with | Rust => rfl | C => exfalso; rw [hk, hno_c] at habi; cases habi
    subst hcc_eq
    rcases cargs with _ | ⟨ca1, _ | _⟩ <;> simp [CallArgsLowers, checkCallArgsLowers] at hcargs
    cases ca1 with
    | ByValue _ => exfalso; dsimp only [checkCallArgLowers] at hcargs; revert hcargs; simp [packedSubsliceInfoAny?]
    | InPlace pp1 =>
      dsimp only [checkCallArgLowers] at hcargs; simp only [Bool.and_eq_true] at hcargs
      rw [arc_placeLowers_local hcargs.2] at hargs_i
      cases hargs_i with
      | cons ha1 hnil =>
        cases hnil with
        | nil =>
          cases ha1 with
          | inPlace _ mp1 hpi1 =>
            rw [arc_placeInst_local hpi1]
            isplitr; · iapply (myArcGetRefU64_lfn_spec pc hpc hbdl TermPost (.own 1) pl aid ptr cap γ q data)
            have hcur : st.th.curFrame = .ret fr := by rw [hst]; exact Thread.curFrame_append_singleton ..
            have hfty_d : fr.func.locals.get ⟨mkName dst⟩ = some arcRefShrU64Ty := by rw [hfn_fr]; exact hmfn_dst
            ihave #Hlp_d := arc_localPlace_of_allocInfo fr dst id_d ba_d arcRefShrU64Ty arcSz8 arcAl8 hfty_d hget_d $$ Hinfo_d
            ihave Hloc_d := lplace_local ctx.κ ci.γt ci.γf (threadWP pc.env TermPost) NoErrPost ci.tid st.th fr
              dst id_d ba_d arcRefShrU64Ty arcSz8 arcAl8 hcur $$ Hlp_d
            iapply (LPlaceWP_wand ctx.κ ci.γt ci.γf (threadWP pc.env TermPost) NoErrPost ci.tid) $$
              [Hun_d Hp_s Hpl Hhandle Hk] Hloc_d
            iintro %ret_place %ret_ty0 ⟨%hp_eq, %hty_eq⟩; subst ret_place ret_ty0
            isplitr; · (ipureintro; exact ⟨rfl, rfl⟩)
            isplitl [Hun_d]; · (dsimp only [stackPlace]; iexact Hun_d)
            ihave #Hlp_s := arc_localPlace_of_allocInfo fr src id_s ba_s arcRefShrMyArcU64Ty arcSz8 arcAl8
              (by rw [hfn_fr]; exact hmfn_src) hget_s $$ Hinfo_s
            let D_s : IProp GF := iprop(live_place_pts X86_64 pc.env pl (.own 1) (.Tuple [.Ptr (ptr.widen none)]) arcMyArcU64Ty ∗
              live_place_inbounds X86_64 pl arcSz8)
            have hd_s : D_s ⊢@{IProp GF}
                WPi (embedLangStep ci.tid (pc.env.checkValueDerefLang (.Ptr pl.ptr) arcRefShrMyArcU64Ty).run) @>
                  langH X86_64 (threadWP pc.env TermPost) NoErrPost; ⊤ {{ fun () => D_s }} := by
              rw [arcRefShrMyArcU64_eq]
              exact live_checkValueDeref_ptr_sized (threadWP pc.env TermPost) NoErrPost ci.tid pc.env pl (.own 1)
                (.Tuple [.Ptr (ptr.widen none)]) arcMyArcU64Ty (.Ref .Immutable arcMyArcU64Pointee)
                arcMyArcU64Pointee arcSz8 arcAl8 rfl (by rw [arcMyArcU64Pointee_layout, hpl_meta]; rfl) arc_myArcU64_layout
            iapply (LArgListWP_cons ctx.κ ci.γt ci.γf (threadWP pc.env TermPost) ci.tid (F₂ := ci.entryMask) st.th _ _ _ _ (BIBase.Entails.refl _))
            · iapply (larg_inPlace_live ctx.κ ci.γt ci.γf (threadWP pc.env TermPost) NoErrPost ci.tid
                (F₁ := ci.entryMask) (F₂ := ci.entryMask) st.th (.Local ⟨mkName src⟩) _ _ (BIBase.Entails.refl _))
              · ihave Hpl_s := lplace_local ctx.κ ci.γt ci.γf (threadWP pc.env TermPost) NoErrPost ci.tid st.th fr src id_s ba_s
                  arcRefShrMyArcU64Ty arcSz8 arcAl8 hcur $$ Hlp_s
                iapply (LPlaceWP_wand ctx.κ ci.γt ci.γf (threadWP pc.env TermPost) NoErrPost ci.tid) $$
                  [Hp_s Hpl Hhandle Hk] Hpl_s
                iintro %ps %tys ⟨%hps, %htys⟩; subst hps htys
                iexists (.Ptr pl.ptr), D_s
                isplitr; · (ipureintro; exact ⟨hpc ▸ arc_refShrMyArcU64_wf, hd_s⟩)
                isplitl [Hp_s]; · (dsimp only [stackPlace]; iexact Hp_s)
                isplitl [Hpl]; · (dsimp only [D_s]; iframe Hpl Hinb_pl)
                iintro ⟨Hun_s, #Hv_s, ⟨Hpl, _⟩⟩
                ihave Hnil := LArgListWP_nil ctx.κ ci.γt ci.γf (threadWP pc.env TermPost) ci.tid (F := ci.entryMask) st.th $$ []; { itrivial }
                iapply (LArgListWP_wand ctx.κ ci.γt ci.γf (threadWP pc.env TermPost) ci.tid) $$
                  [Hun_s Hpl Hhandle Hk] Hnil
                iintro %vs %hvs; subst hvs
                iexists arcRefShrU64Ty
                isplitr
                · ipureintro
                  refine ⟨hpc ▸ hgr_wf_vsz.1, hgr_wf_vsz.2, by main_fast, by main_fast, by main_fast, by main_fast, ?_⟩
                  intro loc cval cty hmem_a
                  change (loc, cval, cty) ∈ [(⟨mkName 1⟩, .Ptr pl.ptr, arcRefShrMyArcU64Ty)] at hmem_a
                  simp only [List.mem_singleton, Prod.mk.injEq] at hmem_a
                  rcases hmem_a with ⟨rfl, rfl, rfl⟩
                  exact ⟨arcRefShrMyArcU64Ty, by main_fast, by main_fast, hpc ▸ arc_refShrMyArcU64_wf⟩
                isplitr; · (dsimp only [listSep]; isplitr; { iexact Hv_s }; itrivial)
                isplitl [Hpl Hhandle]
                · iunfold myArcGetRefU64Spec
                  isplitr; · (ipureintro; exact ⟨rfl, hpl_al, hpl_meta, hptr_pos, hptr_al8, hptr_inb16, hptr_inb0, hptr_prov⟩)
                  iframe Hpl Hinb_pl Hhandle
                iintro %rv Hpost Hp_d
                iunfold myArcGetRefU64Spec at Hpost
                icases Hpost with ⟨%hrv, Hpl, _, Hhandle⟩; subst hrv
                let dPlace : MrPlace := arcInnerU64Layout.dataPlace ptr
                isplit
                · iintro %thV %mmDestV %⟨hsameV, hpiV⟩
                  rw [hbdl, hpc, htbl] at hpiV
                  have hmmV : mmDestV = .Local ⟨mkName dst⟩ := arc_placeInst_local hpiV
                  subst hmmV
                  obtain ⟨frV, hthV_eq, hfnV, hlocV⟩ := arc_sameRuntime_frame hsameV hst
                  have hcurV : thV.curFrame = .ret frV := by rw [hthV_eq]; exact Thread.curFrame_append_singleton ..
                  have hftyV : frV.func.locals.get ⟨mkName dst⟩ = some arcRefShrU64Ty := by rw [hfnV, hfn_fr]; exact hmfn_dst
                  have hgetV : frV.locals.get ⟨mkName dst⟩ = some ⟨ba_d, some (id_d, ())⟩ := by rw [hlocV]; exact hget_d
                  icases arc_deref_read arcArcN pc.env ptr arcInnerU64Layout aid cap γ q (.Int (Int.ofNat data.toNat))
                    (fun _ => iprop(emp)) $$ Hhandle with ⟨Hdata, Hrestore⟩
                  ihave Hdata := arc_iprop_cast _ (live_place_pts X86_64 pc.env dPlace (.own q) (.Int (Int.ofNat data.toNat)) arcU64Ty) $$ Hdata
                  let D_ret : IProp GF := iprop(live_place_pts X86_64 pc.env dPlace (.own q) (.Int (Int.ofNat data.toNat)) arcU64Ty ∗
                    live_place_inbounds X86_64 dPlace arcSz8)
                  have hd_ret : D_ret ⊢@{IProp GF}
                      WPi (embedLangStep ci.tid (pc.env.checkValueDerefLang (.Ptr dPlace.ptr) arcRefShrU64Ty).run) @>
                        langH X86_64 (threadWP pc.env TermPost) NoErrPost; ⊤ {{ fun () => D_ret }} :=
                    live_checkValueDeref_ptr_sized (threadWP pc.env TermPost) NoErrPost ci.tid pc.env dPlace (.own q)
                      (.Int (Int.ofNat data.toNat)) arcU64Ty (.Ref .Immutable arcU64Pointee) arcU64Pointee arcSz8 arcAl8
                      rfl rfl arc_u64_layout
                  iapply (lstmt_validate_live ctx.κ ci.γt ci.γf (threadWP pc.env TermPost) NoErrPost ci.tid
                    (F₁ := ci.entryMask) (F₂ := ci.entryMask) thV (.Local ⟨mkName dst⟩) false _ _ BI.entails_refl)
                  ihave #HlpV_d := arc_localPlace_of_allocInfo frV dst id_d ba_d arcRefShrU64Ty arcSz8 arcAl8 hftyV hgetV $$ Hinfo_d
                  ihave HlocV := lplace_local ctx.κ ci.γt ci.γf (threadWP pc.env TermPost) NoErrPost ci.tid thV frV
                    dst id_d ba_d arcRefShrU64Ty arcSz8 arcAl8 hcurV $$ HlpV_d
                  iapply (LPlaceWP_wand ctx.κ ci.γt ci.γf (threadWP pc.env TermPost) NoErrPost ci.tid) $$
                    [Hp_d Hun_s Hpl Hdata Hrestore Hk] HlocV
                  iintro %pV %tyV ⟨%hpV, %htyV⟩; subst pV tyV
                  iexists (.Ptr dPlace.ptr), D_ret
                  isplitr
                  · ipureintro
                    exact ⟨hpc ▸ arc_refShrU64_wf, arc_widePtrWf,
                      ⟨ci.callers ++ [ci.caller_fr], frV, congrArg Thread.stack hthV_eq⟩, hd_ret⟩
                  isplitl [Hp_d]; · iexact Hp_d
                  isplitl [Hdata]; · (dsimp only [D_ret]; iframe Hdata Hinb_data)
                  iintro ⟨Hp_d, ⟨Hdata, _⟩⟩
                  ihave Hhandle := Hrestore $$ [Hdata]; · (iapply (arc_iprop_eq_entails ?_) $$ Hdata; rfl)
                  isplitr; · (ipureintro; rfl)
                  irevert Hp_d Hun_s; dsimp only [stackPlace]; iintro Hp_d Hun_s
                  iapply Hk $$ Hp_d Hun_s Hpl Hhandle
                · iintro %lid %lty %⟨hml, hget_l, hnosafe⟩
                  have hlid := PolyPlaceExpr.Local.inj hml; subst hlid
                  rw [hmfn_dst] at hget_l; have hlty := Option.some.inj hget_l; subst hlty
                  exfalso; rw [show tyHasSafePtr arcRefShrU64Ty = true from by unfold arcRefShrU64Ty; rw [tyHasSafePtr.eq_def]] at hnosafe; cases hnosafe

/-- Reusable step for `Call _dst := MyArc<u64>::drop_arc(Move _src)` (`FD[11]<u64>`). -/
private theorem main_step_callMyArcDrop {hlc : HasLC} {GF : BundledGFunctors}
    [InvGS_gen hlc GF] [BasicMemGS X86_64 GF] [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF]
    [LLBCBaseGS GF] [ArcLibGS GF]
    {pc : ProgCtx X86_64} {sem : SemCtx X86_64 GF pc}
    {ctx : AstFunCtx X86_64 GF pc sem} {ci : AstCallerInfo X86_64 ctx}
    {TermPost : TerminationInfo → IProp GF}
    {dst src : Nat} {dty sty : MiniRust.LLBC.Ty} {fp : MiniRust.LLBC.FnPtr}
    {onUnwind : MiniRust.LLBC.Block} {rest : List MiniRust.LLBC.Statement} {post : LAstPost X86_64 GF}
    {st : AstState X86_64 ctx ci
      (.Call { func := .Regular fp, args := [.Move { kind := .Local src, ty := sty }] }
        { kind := .Local dst, ty := dty } onUnwind :: rest)}
    (hpc : pc.env.prog = arcMonoProg) (hbdl : pc.bundle = arcProgBundle)
    (hk : ctx.krate = arcCrate) (hp : ctx.ptrSize = 8) (htbl : ctx.tbl = arcProgTbl)
    (hnot_packed : placePackedMinAlignAny? arcCrate { kind := .Local dst, ty := dty } = none)
    (hdir : RegularDirectCall ctx fp)
    (hno_c : checkCallRegularAbi arcCrate fp .C = false)
    (hcallee : checkAllMatchingFnPtrsInstToFast arcCrate arcProgBundle arcProgTbl ctx.κ.monoEnv fp myArcDropU64Name = true)
    (hfn_dom : ∀ fnName func, pc.env.prog.functions.get fnName = some func → ∃ fnPtr, FnPtrDomValid pc.env fnName fnPtr)
    (hmfn_dst : ctx.mfn.locals.get ⟨mkName dst⟩ = some arcUnitTy)
    (hmfn_src : ctx.mfn.locals.get ⟨mkName src⟩ = some arcMyArcU64Ty)
    (fr : StackFrame (BasicMem X86_64))
    (hst : st.th = { stack := (ci.callers ++ [ci.caller_fr]) ++ [fr], state := .Enabled, unwind_payloads := ci.up })
    (hfn_fr : fr.func = ctx.mfn)
    (id_d : AllocId) (ba_d : Address) (hget_d : fr.locals.get ⟨mkName dst⟩ = some ⟨ba_d, some (id_d, ())⟩)
    (id_s : AllocId) (ba_s : Address) (hget_s : fr.locals.get ⟨mkName src⟩ = some ⟨ba_s, some (id_s, ())⟩)
    (aid : AllocId) (ptr : MrThinPtr) (cap : Nat) (γ : GName) (q : Qp) (data : UInt64)
    (hptr_pos : 0 < ptr.addr) (hptr_al8 : arcAl8.isAligned ptr.addr = true)
    (hptr_inb16 : SpecInt.inBounds (ptr.addr + 16) .Unsigned (Target.ptrSize X86_64) = true)
    (hptr_inb0 : SpecInt.inBounds ptr.addr .Unsigned (Target.ptrSize X86_64) = true)
    (hptr_prov : ptr.provenance = some (aid, ())) :
    ⊢@{IProp GF}
    alloc_info (T := X86_64) id_s .Stack ba_s arcSz8 arcAl8 -∗
    arcStaticCacheInv pc.env -∗
    live_place_pts_uninit X86_64 pc.env (stackPlace id_d ba_d) (.own 1) arcUnitTy -∗
    live_place_pts X86_64 pc.env (stackPlace id_s ba_s) (.own 1) (.Tuple [.Ptr (ptr.widen none)]) arcMyArcU64Ty -∗
    arcHandle arcArcN pc.env ptr arcInnerU64Layout aid cap γ q (.Int (Int.ofNat data.toNat)) (fun _ => iprop(emp)) -∗
    ((live_place_pts X86_64 pc.env (stackPlace id_d ba_d) (.own 1) unitValue arcUnitTy -∗
      live_place_pts_uninit X86_64 pc.env (stackPlace id_s ba_s) (.own 1) arcMyArcU64Ty -∗
      ∀ st', ⌜Thread.SameRuntime st.th st'.th⌝ -∗ LAstWP ctx ci TermPost ci.entryMask rest post st') -∗
      LAstWP ctx ci TermPost ci.entryMask _ post st) := by
  iintro #Hinfo_s #Hcache Hun_d Hp_s Hhandle Hk
  have hdr_get : pc.env.prog.functions.get myArcDropU64Name = some myArcDropU64Mfn := by rw [hpc]; main_fast
  have hdr_wf_vsz := function_wf_of_initOk arcMonoProg_initOk (by main_fast : arcMonoProg.functions.get myArcDropU64Name = some myArcDropU64Mfn)
  iapply (Iris.BI.later_intro.trans (last_call_lfn_local_uninit (lid := dst) rfl (hk ▸ hnot_packed)
    arcUnitTy ⟨ba_d, some (id_d, ())⟩ hmfn_dst (arc_unit_wf _) arc_unit_noSafePtrs
    ⟨fr, by rw [hst]; simp, hget_d⟩
    fp rfl hdir
    (fun callee fnName hfp hci => by
      rw [hk, hp, hbdl] at hfp; rw [hbdl, hpc, htbl] at hci
      rw [calleeInst_of_fnPtrLowers_fast hcallee hfp hci]
      exact hfn_dom myArcDropU64Name myArcDropU64Mfn hdr_get)
    (myArcDropU64Spec pc aid ptr cap γ q data) _ (BIBase.Entails.refl _)))
  · iintro %callee %cc %cargs %fnName %callee_fn %mArgs %⟨hfp, habi, hcargs, hci, hfn_p, hargs_i⟩
    rw [hk, hp, hbdl] at hfp hcargs; rw [hbdl, hpc, htbl] at hci hargs_i
    have hfn_eq : fnName = myArcDropU64Name := calleeInst_of_fnPtrLowers_fast hcallee hfp hci
    subst hfn_eq; rw [hdr_get] at hfn_p; have hcf := Option.some.inj hfn_p; subst hcf
    have hcc_eq : cc = .Rust := by
      cases cc with | Rust => rfl | C => exfalso; rw [hk, hno_c] at habi; cases habi
    subst hcc_eq
    rcases cargs with _ | ⟨ca1, _ | _⟩ <;> simp [CallArgsLowers, checkCallArgsLowers] at hcargs
    cases ca1 with
    | ByValue _ => exfalso; dsimp only [checkCallArgLowers] at hcargs; revert hcargs; simp [packedSubsliceInfoAny?]
    | InPlace pp1 =>
      dsimp only [checkCallArgLowers] at hcargs; simp only [Bool.and_eq_true] at hcargs
      rw [arc_placeLowers_local hcargs.2] at hargs_i
      cases hargs_i with
      | cons ha1 hnil =>
        cases hnil with
        | nil =>
          cases ha1 with
          | inPlace _ mp1 hpi1 =>
            rw [arc_placeInst_local hpi1]
            isplitr; · iapply (myArcDropU64_lfn_spec pc hpc hbdl TermPost hfn_dom aid ptr cap γ q data)
            isplitl [Hun_d]; · (dsimp only [stackPlace]; iexact Hun_d)
            ihave #Hlp_s := arc_localPlace_of_allocInfo fr src id_s ba_s arcMyArcU64Ty arcSz8 arcAl8
              (by rw [hfn_fr]; exact hmfn_src) hget_s $$ Hinfo_s
            have hcur : st.th.curFrame = .ret fr := by rw [hst]; exact Thread.curFrame_append_singleton ..
            iapply (LArgListWP_cons ctx.κ ci.γt ci.γf (threadWP pc.env TermPost) ci.tid (F₂ := ci.entryMask) st.th _ _ _ _ (BIBase.Entails.refl _))
            · iapply (larg_inPlace_noSafePtrs_live ctx.κ ci.γt ci.γf (threadWP pc.env TermPost) NoErrPost ci.tid
                (F₁ := ci.entryMask) (F₂ := ci.entryMask) st.th (.Local ⟨mkName src⟩) _ _ (BIBase.Entails.refl _))
              · ihave Hpl_s := lplace_local ctx.κ ci.γt ci.γf (threadWP pc.env TermPost) NoErrPost ci.tid st.th fr src id_s ba_s
                  arcMyArcU64Ty arcSz8 arcAl8 hcur $$ Hlp_s
                iapply (LPlaceWP_wand ctx.κ ci.γt ci.γf (threadWP pc.env TermPost) NoErrPost ci.tid) $$
                  [Hp_s Hhandle Hk] Hpl_s
                iintro %ps %tys ⟨%hps, %htys⟩; subst hps htys
                iexists (.Tuple [.Ptr (ptr.widen none)])
                isplitr; · (ipureintro; exact ⟨hpc ▸ arc_myArcU64_wf, arc_myArcU64_noSafePtrs⟩)
                isplitl [Hp_s]; · (dsimp only [stackPlace]; iexact Hp_s)
                iintro ⟨Hun_s, #Hv_s⟩
                ihave Hnil := LArgListWP_nil ctx.κ ci.γt ci.γf (threadWP pc.env TermPost) ci.tid (F := ci.entryMask) st.th $$ []; { itrivial }
                iapply (LArgListWP_wand ctx.κ ci.γt ci.γf (threadWP pc.env TermPost) ci.tid) $$
                  [Hun_s Hhandle Hk] Hnil
                iintro %vs %hvs; subst hvs
                isplitr
                · ipureintro
                  refine ⟨hpc ▸ hdr_wf_vsz.1, hdr_wf_vsz.2, by main_fast, by main_fast, by main_fast, by main_fast, ?_⟩
                  intro loc cval cty hmem_a
                  change (loc, cval, cty) ∈ [(⟨mkName 1⟩, .Tuple [.Ptr (ptr.widen none)], arcMyArcU64Ty)] at hmem_a
                  simp only [List.mem_singleton, Prod.mk.injEq] at hmem_a
                  rcases hmem_a with ⟨rfl, rfl, rfl⟩
                  exact ⟨arcMyArcU64Ty, by main_fast, by main_fast, hpc ▸ arc_myArcU64_wf⟩
                isplitr; · (dsimp only [listSep]; isplitr; { iexact Hv_s }; itrivial)
                isplitl [Hhandle]
                · iunfold myArcDropU64Spec
                  isplitr; · (ipureintro; exact ⟨rfl, hptr_pos, hptr_al8, hptr_inb16, hptr_inb0, hptr_prov⟩)
                  iframe Hcache Hhandle
                iintro %rv Hpost Hp_d %st' %hsr'
                iunfold myArcDropU64Spec at Hpost
                icases Hpost with %hrv; subst hrv
                irevert Hp_d Hun_s; dsimp only [stackPlace]; iintro Hp_d Hun_s
                iapply Hk $$ Hp_d Hun_s %st' []
                ipureintro; exact hsr'

/-- Reusable step for `Call _dst := cell_alias_test(Move _s1, Move _s2)` (`FD[0]`) in the
    **aliased** case (`_s1` and `_s2` both point to `pl`, returning `20`). -/
private theorem main_step_callCellAliasSame {hlc : HasLC} {GF : BundledGFunctors}
    [InvGS_gen hlc GF] [BasicMemGS X86_64 GF] [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF]
    [LLBCBaseGS GF] [CellLibGS GF]
    {pc : ProgCtx X86_64} {sem : SemCtx X86_64 GF pc}
    {ctx : AstFunCtx X86_64 GF pc sem} {ci : AstCallerInfo X86_64 ctx}
    {TermPost : TerminationInfo → IProp GF}
    {dst s1 s2 : Nat} {dty t1 t2 : MiniRust.LLBC.Ty} {fp : MiniRust.LLBC.FnPtr}
    {onUnwind : MiniRust.LLBC.Block} {rest : List MiniRust.LLBC.Statement} {post : LAstPost X86_64 GF}
    {st : AstState X86_64 ctx ci
      (.Call { func := .Regular fp,
               args := [.Move { kind := .Local s1, ty := t1 }, .Move { kind := .Local s2, ty := t2 }] }
        { kind := .Local dst, ty := dty } onUnwind :: rest)}
    (hpc : pc.env.prog = arcMonoProg) (hbdl : pc.bundle = arcProgBundle)
    (hk : ctx.krate = arcCrate) (hp : ctx.ptrSize = 8) (htbl : ctx.tbl = arcProgTbl)
    (hnot_packed : placePackedMinAlignAny? arcCrate { kind := .Local dst, ty := dty } = none)
    (hdir : RegularDirectCall ctx fp)
    (hno_c : checkCallRegularAbi arcCrate fp .C = false)
    (hcallee : checkAllMatchingFnPtrsInstToFast arcCrate arcProgBundle arcProgTbl ctx.κ.monoEnv fp cellAliasTestName = true)
    (hfn_dom : ∀ fnName func, pc.env.prog.functions.get fnName = some func → ∃ fnPtr, FnPtrDomValid pc.env fnName fnPtr)
    (hmfn_dst : ctx.mfn.locals.get ⟨mkName dst⟩ = some arcU64Ty)
    (hmfn_s1 : ctx.mfn.locals.get ⟨mkName s1⟩ = some arcRefShrMyCellU64Ty)
    (hmfn_s2 : ctx.mfn.locals.get ⟨mkName s2⟩ = some arcRefShrMyCellU64Ty)
    (fr : StackFrame (BasicMem X86_64))
    (hst : st.th = { stack := (ci.callers ++ [ci.caller_fr]) ++ [fr], state := .Enabled, unwind_payloads := ci.up })
    (hfn_fr : fr.func = ctx.mfn)
    (id_d : AllocId) (ba_d : Address) (hget_d : fr.locals.get ⟨mkName dst⟩ = some ⟨ba_d, some (id_d, ())⟩)
    (id_s1 : AllocId) (ba_s1 : Address) (hget_s1 : fr.locals.get ⟨mkName s1⟩ = some ⟨ba_s1, some (id_s1, ())⟩)
    (id_s2 : AllocId) (ba_s2 : Address) (hget_s2 : fr.locals.get ⟨mkName s2⟩ = some ⟨ba_s2, some (id_s2, ())⟩)
    (pool : NaInvPoolName) (F : CoPset) (N : Namespace) (hNF : ↑N ⊆ F)
    (pl : MrPlace) (γ : CellName) (q : Qp) (v₀ : UInt64)
    (hpl_al : pl.aligned = true) (hpl_meta : pl.ptr.metadata = none)
    (hpl_pos : 0 < pl.ptr.thin_pointer.addr) (hpl_al8 : arcAl8.isAligned pl.ptr.thin_pointer.addr = true)
    (hpl_inb8 : SpecInt.inBounds (pl.ptr.thin_pointer.addr + 8) .Unsigned (Target.ptrSize X86_64) = true) :
    ⊢@{IProp GF}
    alloc_info (T := X86_64) id_s1 .Stack ba_s1 arcSz8 arcAl8 -∗
    alloc_info (T := X86_64) id_s2 .Stack ba_s2 arcSz8 arcAl8 -∗
    live_place_pts_uninit X86_64 pc.env (stackPlace id_d ba_d) (.own 1) arcU64Ty -∗
    live_place_pts X86_64 pc.env (stackPlace id_s1 ba_s1) (.own 1) (.Ptr pl.ptr) arcRefShrMyCellU64Ty -∗
    live_place_pts X86_64 pc.env (stackPlace id_s2 ba_s2) (.own 1) (.Ptr pl.ptr) arcRefShrMyCellU64Ty -∗
    cellShr X86_64 pool N pc.env pl arcMyCellU64Ty γ q -∗
    cellVal γ.val (arcMyCellU64Val v₀) -∗
    na_own (GF := GF) pool F -∗
    live_place_inbounds X86_64 pl arcSz8 -∗
    ((live_place_pts X86_64 pc.env (stackPlace id_d ba_d) (.own 1) (.Int 20) arcU64Ty -∗
      live_place_pts_uninit X86_64 pc.env (stackPlace id_s1 ba_s1) (.own 1) arcRefShrMyCellU64Ty -∗
      live_place_pts_uninit X86_64 pc.env (stackPlace id_s2 ba_s2) (.own 1) arcRefShrMyCellU64Ty -∗
      cellShr X86_64 pool N pc.env pl arcMyCellU64Ty γ q -∗
      cellVal γ.val (arcMyCellU64Val 20) -∗
      na_own (GF := GF) pool F -∗
      ∀ st', ⌜Thread.SameRuntime st.th st'.th⌝ -∗ LAstWP ctx ci TermPost ci.entryMask rest post st') -∗
      LAstWP ctx ci TermPost ci.entryMask _ post st) := by
  iintro #Hinfo_s1 #Hinfo_s2 Hun_d Hp_s1 Hp_s2 Hshr Hval Hpool #Hinb Hk
  have hcat_get : pc.env.prog.functions.get cellAliasTestName = some cellAliasTestMfn := by rw [hpc]; main_fast
  have hcat_wf_vsz := function_wf_of_initOk arcMonoProg_initOk (by main_fast : arcMonoProg.functions.get cellAliasTestName = some cellAliasTestMfn)
  iapply (Iris.BI.later_intro.trans (last_call_lfn_local_uninit (lid := dst) rfl (hk ▸ hnot_packed)
    arcU64Ty ⟨ba_d, some (id_d, ())⟩ hmfn_dst (arc_u64_wf _) arc_u64_noSafePtrs
    ⟨fr, by rw [hst]; simp, hget_d⟩
    fp rfl hdir
    (fun callee fnName hfp hci => by
      rw [hk, hp, hbdl] at hfp; rw [hbdl, hpc, htbl] at hci
      rw [calleeInst_of_fnPtrLowers_fast hcallee hfp hci]
      exact hfn_dom cellAliasTestName cellAliasTestMfn hcat_get)
    (cellAliasTestSameSpec pc pool F N pl γ q v₀) _ (BIBase.Entails.refl _)))
  · iintro %callee %cc %cargs %fnName %callee_fn %mArgs
      %⟨hfp, habi, hcargs, hci, hfn_p, hargs_i⟩
    rw [hk, hp, hbdl] at hfp hcargs; rw [hbdl, hpc, htbl] at hci hargs_i
    have hfn_eq : fnName = cellAliasTestName := calleeInst_of_fnPtrLowers_fast hcallee hfp hci
    subst hfn_eq; rw [hcat_get] at hfn_p; have hcf := Option.some.inj hfn_p; subst hcf
    have hcc_eq : cc = .Rust := by
      cases cc with | Rust => rfl | C => exfalso; rw [hk, hno_c] at habi; cases habi
    subst hcc_eq
    rcases cargs with _ | ⟨ca1, _ | ⟨ca2, _ | _⟩⟩ <;> simp [CallArgsLowers, checkCallArgsLowers] at hcargs
    rcases hcargs with ⟨hca1, hca2⟩
    cases ca1 with
    | ByValue _ => exfalso; dsimp only [checkCallArgLowers] at hca1; revert hca1; simp [packedSubsliceInfoAny?]
    | InPlace pp1 =>
      cases ca2 with
      | ByValue _ => exfalso; dsimp only [checkCallArgLowers] at hca2; revert hca2; simp [packedSubsliceInfoAny?]
      | InPlace pp2 =>
        dsimp only [checkCallArgLowers] at hca1 hca2; simp only [Bool.and_eq_true] at hca1 hca2
        rw [arc_placeLowers_local hca1.2, arc_placeLowers_local hca2.2] at hargs_i
        cases hargs_i with
        | cons ha1 hrest =>
          cases hrest with
          | cons ha2 hnil =>
            cases hnil with
            | nil =>
              cases ha1 with
              | inPlace _ mp1 hpi1 =>
                cases ha2 with
                | inPlace _ mp2 hpi2 =>
                  rw [arc_placeInst_local hpi1, arc_placeInst_local hpi2]
                  isplitr; · iapply (cellAliasTest_same_lfn_spec pc hpc hbdl TermPost hfn_dom pool F N pl γ q v₀)
                  isplitl [Hun_d]; · (dsimp only [stackPlace]; iexact Hun_d)
                  ihave #Hlp_s1 := arc_localPlace_of_allocInfo fr s1 id_s1 ba_s1 arcRefShrMyCellU64Ty arcSz8 arcAl8
                    (by rw [hfn_fr]; exact hmfn_s1) hget_s1 $$ Hinfo_s1
                  ihave #Hlp_s2 := arc_localPlace_of_allocInfo fr s2 id_s2 ba_s2 arcRefShrMyCellU64Ty arcSz8 arcAl8
                    (by rw [hfn_fr]; exact hmfn_s2) hget_s2 $$ Hinfo_s2
                  have hcur : st.th.curFrame = .ret fr := by rw [hst]; exact Thread.curFrame_append_singleton ..
                  let D_c := iprop(cellShr X86_64 pool N pc.env pl arcMyCellU64Ty γ q ∗
                    cellVal γ.val (arcMyCellU64Val v₀) ∗ na_own (GF := GF) pool F ∗ live_place_inbounds X86_64 pl arcSz8)
                  have hd_c := cellShr_checkValueDeref TermPost ci.tid pc.env pool F N hNF pl hpl_meta γ q (arcMyCellU64Val v₀)
                  iapply (LArgListWP_cons ctx.κ ci.γt ci.γf (threadWP pc.env TermPost) ci.tid (F₂ := ci.entryMask) st.th _ _ _ _ (BIBase.Entails.refl _))
                  · iapply (larg_inPlace_live ctx.κ ci.γt ci.γf (threadWP pc.env TermPost) NoErrPost ci.tid
                      (F₁ := ci.entryMask) (F₂ := ci.entryMask) st.th (.Local ⟨mkName s1⟩) _ _ (BIBase.Entails.refl _))
                    · ihave Hpl_s1 := lplace_local ctx.κ ci.γt ci.γf (threadWP pc.env TermPost) NoErrPost ci.tid st.th fr s1 id_s1 ba_s1
                        arcRefShrMyCellU64Ty arcSz8 arcAl8 hcur $$ Hlp_s1
                      iapply (LPlaceWP_wand ctx.κ ci.γt ci.γf (threadWP pc.env TermPost) NoErrPost ci.tid) $$
                        [Hp_s1 Hp_s2 Hshr Hval Hpool Hk] Hpl_s1
                      iintro %ps1 %tys1 ⟨%hps1, %htys1⟩; subst hps1 htys1
                      iexists (.Ptr pl.ptr), D_c
                      isplitr; · (ipureintro; exact ⟨hpc ▸ arc_refShrMyCellU64_wf, hd_c⟩)
                      isplitl [Hp_s1]; · (dsimp only [stackPlace]; iexact Hp_s1)
                      isplitl [Hshr Hval Hpool]; · (dsimp only [D_c]; iframe Hshr Hval Hpool Hinb)
                      iintro ⟨Hun_s1, #Hv_s1, HD_c⟩
                      iapply (LArgListWP_cons ctx.κ ci.γt ci.γf (threadWP pc.env TermPost) ci.tid (F₂ := ci.entryMask) st.th _ _ _ _ (BIBase.Entails.refl _))
                      · iapply (larg_inPlace_live ctx.κ ci.γt ci.γf (threadWP pc.env TermPost) NoErrPost ci.tid
                          (F₁ := ci.entryMask) (F₂ := ci.entryMask) st.th (.Local ⟨mkName s2⟩) _ _ (BIBase.Entails.refl _))
                        · ihave Hpl_s2 := lplace_local ctx.κ ci.γt ci.γf (threadWP pc.env TermPost) NoErrPost ci.tid st.th fr s2 id_s2 ba_s2
                            arcRefShrMyCellU64Ty arcSz8 arcAl8 hcur $$ Hlp_s2
                          iapply (LPlaceWP_wand ctx.κ ci.γt ci.γf (threadWP pc.env TermPost) NoErrPost ci.tid) $$
                            [Hp_s2 HD_c Hun_s1 Hk] Hpl_s2
                          iintro %ps2 %tys2 ⟨%hps2, %htys2⟩; subst hps2 htys2
                          iexists (.Ptr pl.ptr), D_c
                          isplitr; · (ipureintro; exact ⟨hpc ▸ arc_refShrMyCellU64_wf, hd_c⟩)
                          isplitl [Hp_s2]; · (dsimp only [stackPlace]; iexact Hp_s2)
                          isplitl [HD_c]; · iexact HD_c
                          iintro ⟨Hun_s2, #Hv_s2, ⟨Hshr, Hval, Hpool, _⟩⟩
                          ihave Hnil := LArgListWP_nil ctx.κ ci.γt ci.γf (threadWP pc.env TermPost) ci.tid (F := ci.entryMask) st.th $$ []; { itrivial }
                          iapply (LArgListWP_wand ctx.κ ci.γt ci.γf (threadWP pc.env TermPost) ci.tid) $$
                            [Hun_s1 Hun_s2 Hshr Hval Hpool Hk] Hnil
                          iintro %vs %hvs; subst hvs
                          isplitr
                          · ipureintro
                            refine ⟨hpc ▸ hcat_wf_vsz.1, hcat_wf_vsz.2, by main_fast, by main_fast, by main_fast, by main_fast, ?_⟩
                            intro loc cval cty hmem_a
                            change (loc, cval, cty) ∈ [(⟨mkName 1⟩, .Ptr pl.ptr, arcRefShrMyCellU64Ty), (⟨mkName 2⟩, .Ptr pl.ptr, arcRefShrMyCellU64Ty)] at hmem_a
                            simp only [List.mem_cons, List.not_mem_nil, _root_.or_false, Prod.mk.injEq] at hmem_a
                            rcases hmem_a with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ <;>
                              exact ⟨arcRefShrMyCellU64Ty, by main_fast, by main_fast, hpc ▸ arc_refShrMyCellU64_wf⟩
                          isplitr; · (dsimp only [listSep]; isplitr; { iexact Hv_s1 }; isplitr; { iexact Hv_s2 }; itrivial)
                          isplitl [Hshr Hval Hpool]
                          · iunfold cellAliasTestSameSpec
                            isplitr; · (ipureintro; exact ⟨rfl, hNF, hpl_al, hpl_meta, hpl_pos, hpl_al8, hpl_inb8⟩)
                            iframe Hshr Hval Hpool Hinb
                          iintro %rv Hpost Hp_d %st' %hsr'
                          iunfold cellAliasTestSameSpec at Hpost
                          icases Hpost with ⟨%hrv, Hshr, Hval, Hpool, _⟩; subst hrv
                          irevert Hp_d Hun_s1 Hun_s2; dsimp only [stackPlace]; iintro Hp_d Hun_s1 Hun_s2
                          iapply Hk $$ Hp_d Hun_s1 Hun_s2 Hshr Hval Hpool %st' []
                          ipureintro; exact hsr'

/-- Reusable step for `Call _dst := cell_alias_test(Move _s1, Move _s2)` (`FD[0]`) in the
    **disjoint** case (`_s1` points to `pla`, `_s2` points to `plb`, returning `10`). -/
private theorem main_step_callCellAliasDiff {hlc : HasLC} {GF : BundledGFunctors}
    [InvGS_gen hlc GF] [BasicMemGS X86_64 GF] [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF]
    [LLBCBaseGS GF] [CellLibGS GF]
    {pc : ProgCtx X86_64} {sem : SemCtx X86_64 GF pc}
    {ctx : AstFunCtx X86_64 GF pc sem} {ci : AstCallerInfo X86_64 ctx}
    {TermPost : TerminationInfo → IProp GF}
    {dst s1 s2 : Nat} {dty t1 t2 : MiniRust.LLBC.Ty} {fp : MiniRust.LLBC.FnPtr}
    {onUnwind : MiniRust.LLBC.Block} {rest : List MiniRust.LLBC.Statement} {post : LAstPost X86_64 GF}
    {st : AstState X86_64 ctx ci
      (.Call { func := .Regular fp,
               args := [.Move { kind := .Local s1, ty := t1 }, .Move { kind := .Local s2, ty := t2 }] }
        { kind := .Local dst, ty := dty } onUnwind :: rest)}
    (hpc : pc.env.prog = arcMonoProg) (hbdl : pc.bundle = arcProgBundle)
    (hk : ctx.krate = arcCrate) (hp : ctx.ptrSize = 8) (htbl : ctx.tbl = arcProgTbl)
    (hnot_packed : placePackedMinAlignAny? arcCrate { kind := .Local dst, ty := dty } = none)
    (hdir : RegularDirectCall ctx fp)
    (hno_c : checkCallRegularAbi arcCrate fp .C = false)
    (hcallee : checkAllMatchingFnPtrsInstToFast arcCrate arcProgBundle arcProgTbl ctx.κ.monoEnv fp cellAliasTestName = true)
    (hfn_dom : ∀ fnName func, pc.env.prog.functions.get fnName = some func → ∃ fnPtr, FnPtrDomValid pc.env fnName fnPtr)
    (hmfn_dst : ctx.mfn.locals.get ⟨mkName dst⟩ = some arcU64Ty)
    (hmfn_s1 : ctx.mfn.locals.get ⟨mkName s1⟩ = some arcRefShrMyCellU64Ty)
    (hmfn_s2 : ctx.mfn.locals.get ⟨mkName s2⟩ = some arcRefShrMyCellU64Ty)
    (fr : StackFrame (BasicMem X86_64))
    (hst : st.th = { stack := (ci.callers ++ [ci.caller_fr]) ++ [fr], state := .Enabled, unwind_payloads := ci.up })
    (hfn_fr : fr.func = ctx.mfn)
    (id_d : AllocId) (ba_d : Address) (hget_d : fr.locals.get ⟨mkName dst⟩ = some ⟨ba_d, some (id_d, ())⟩)
    (id_s1 : AllocId) (ba_s1 : Address) (hget_s1 : fr.locals.get ⟨mkName s1⟩ = some ⟨ba_s1, some (id_s1, ())⟩)
    (id_s2 : AllocId) (ba_s2 : Address) (hget_s2 : fr.locals.get ⟨mkName s2⟩ = some ⟨ba_s2, some (id_s2, ())⟩)
    (pool : NaInvPoolName) (F : CoPset) (Na Nb : Namespace) (hNFa : ↑Na ⊆ F) (hNFb : ↑Nb ⊆ F)
    (pla plb : MrPlace) (γa γb : CellName) (qa qb : Qp) (va₀ vb₀ : UInt64)
    (ha_al : pla.aligned = true) (ha_meta : pla.ptr.metadata = none)
    (ha_pos : 0 < pla.ptr.thin_pointer.addr) (ha_al8 : arcAl8.isAligned pla.ptr.thin_pointer.addr = true)
    (ha_inb8 : SpecInt.inBounds (pla.ptr.thin_pointer.addr + 8) .Unsigned (Target.ptrSize X86_64) = true)
    (hb_al : plb.aligned = true) (hb_meta : plb.ptr.metadata = none)
    (hb_pos : 0 < plb.ptr.thin_pointer.addr) (hb_al8 : arcAl8.isAligned plb.ptr.thin_pointer.addr = true)
    (hb_inb8 : SpecInt.inBounds (plb.ptr.thin_pointer.addr + 8) .Unsigned (Target.ptrSize X86_64) = true) :
    ⊢@{IProp GF}
    alloc_info (T := X86_64) id_s1 .Stack ba_s1 arcSz8 arcAl8 -∗
    alloc_info (T := X86_64) id_s2 .Stack ba_s2 arcSz8 arcAl8 -∗
    live_place_pts_uninit X86_64 pc.env (stackPlace id_d ba_d) (.own 1) arcU64Ty -∗
    live_place_pts X86_64 pc.env (stackPlace id_s1 ba_s1) (.own 1) (.Ptr pla.ptr) arcRefShrMyCellU64Ty -∗
    live_place_pts X86_64 pc.env (stackPlace id_s2 ba_s2) (.own 1) (.Ptr plb.ptr) arcRefShrMyCellU64Ty -∗
    cellShr X86_64 pool Na pc.env pla arcMyCellU64Ty γa qa -∗
    cellVal γa.val (arcMyCellU64Val va₀) -∗
    live_place_inbounds X86_64 pla arcSz8 -∗
    cellShr X86_64 pool Nb pc.env plb arcMyCellU64Ty γb qb -∗
    cellVal γb.val (arcMyCellU64Val vb₀) -∗
    live_place_inbounds X86_64 plb arcSz8 -∗
    na_own (GF := GF) pool F -∗
    ((live_place_pts X86_64 pc.env (stackPlace id_d ba_d) (.own 1) (.Int 10) arcU64Ty -∗
      live_place_pts_uninit X86_64 pc.env (stackPlace id_s1 ba_s1) (.own 1) arcRefShrMyCellU64Ty -∗
      live_place_pts_uninit X86_64 pc.env (stackPlace id_s2 ba_s2) (.own 1) arcRefShrMyCellU64Ty -∗
      cellShr X86_64 pool Na pc.env pla arcMyCellU64Ty γa qa -∗
      cellVal γa.val (arcMyCellU64Val 10) -∗
      cellShr X86_64 pool Nb pc.env plb arcMyCellU64Ty γb qb -∗
      cellVal γb.val (arcMyCellU64Val 20) -∗
      na_own (GF := GF) pool F -∗
      ∀ st', ⌜Thread.SameRuntime st.th st'.th⌝ -∗ LAstWP ctx ci TermPost ci.entryMask rest post st') -∗
      LAstWP ctx ci TermPost ci.entryMask _ post st) := by
  iintro #Hinfo_s1 #Hinfo_s2 Hun_d Hp_s1 Hp_s2 Hshra Hvala #Hinba Hshrb Hvalb #Hinbb Hpool Hk
  have hcat_get : pc.env.prog.functions.get cellAliasTestName = some cellAliasTestMfn := by rw [hpc]; main_fast
  have hcat_wf_vsz := function_wf_of_initOk arcMonoProg_initOk (by main_fast : arcMonoProg.functions.get cellAliasTestName = some cellAliasTestMfn)
  iapply (Iris.BI.later_intro.trans (last_call_lfn_local_uninit (lid := dst) rfl (hk ▸ hnot_packed)
    arcU64Ty ⟨ba_d, some (id_d, ())⟩ hmfn_dst (arc_u64_wf _) arc_u64_noSafePtrs
    ⟨fr, by rw [hst]; simp, hget_d⟩
    fp rfl hdir
    (fun callee fnName hfp hci => by
      rw [hk, hp, hbdl] at hfp; rw [hbdl, hpc, htbl] at hci
      rw [calleeInst_of_fnPtrLowers_fast hcallee hfp hci]
      exact hfn_dom cellAliasTestName cellAliasTestMfn hcat_get)
    (cellAliasTestDiffSpec pc pool F Na Nb pla plb γa γb qa qb va₀ vb₀) _ (BIBase.Entails.refl _)))
  · iintro %callee %cc %cargs %fnName %callee_fn %mArgs %⟨hfp, habi, hcargs, hci, hfn_p, hargs_i⟩
    rw [hk, hp, hbdl] at hfp hcargs; rw [hbdl, hpc, htbl] at hci hargs_i
    have hfn_eq : fnName = cellAliasTestName := calleeInst_of_fnPtrLowers_fast hcallee hfp hci
    subst hfn_eq; rw [hcat_get] at hfn_p; have hcf := Option.some.inj hfn_p; subst hcf
    have hcc_eq : cc = .Rust := by
      cases cc with | Rust => rfl | C => exfalso; rw [hk, hno_c] at habi; cases habi
    subst hcc_eq
    rcases cargs with _ | ⟨ca1, _ | ⟨ca2, _ | _⟩⟩ <;> simp [CallArgsLowers, checkCallArgsLowers] at hcargs
    rcases hcargs with ⟨hca1, hca2⟩
    cases ca1 with
    | ByValue _ => exfalso; dsimp only [checkCallArgLowers] at hca1; revert hca1; simp [packedSubsliceInfoAny?]
    | InPlace pp1 =>
      cases ca2 with
      | ByValue _ => exfalso; dsimp only [checkCallArgLowers] at hca2; revert hca2; simp [packedSubsliceInfoAny?]
      | InPlace pp2 =>
        dsimp only [checkCallArgLowers] at hca1 hca2; simp only [Bool.and_eq_true] at hca1 hca2
        rw [arc_placeLowers_local hca1.2, arc_placeLowers_local hca2.2] at hargs_i
        cases hargs_i with
        | cons ha1 hrest =>
          cases hrest with
          | cons ha2 hnil =>
            cases hnil with
            | nil =>
              cases ha1 with
              | inPlace _ mp1 hpi1 =>
                cases ha2 with
                | inPlace _ mp2 hpi2 =>
                  rw [arc_placeInst_local hpi1, arc_placeInst_local hpi2]
                  isplitr; · iapply (cellAliasTest_diff_lfn_spec pc hpc hbdl TermPost hfn_dom pool F Na Nb pla plb γa γb qa qb va₀ vb₀)
                  isplitl [Hun_d]; · (dsimp only [stackPlace]; iexact Hun_d)
                  ihave #Hlp_s1 := arc_localPlace_of_allocInfo fr s1 id_s1 ba_s1 arcRefShrMyCellU64Ty arcSz8 arcAl8
                    (by rw [hfn_fr]; exact hmfn_s1) hget_s1 $$ Hinfo_s1
                  ihave #Hlp_s2 := arc_localPlace_of_allocInfo fr s2 id_s2 ba_s2 arcRefShrMyCellU64Ty arcSz8 arcAl8
                    (by rw [hfn_fr]; exact hmfn_s2) hget_s2 $$ Hinfo_s2
                  have hcur : st.th.curFrame = .ret fr := by rw [hst]; exact Thread.curFrame_append_singleton ..
                  let D_a := iprop(cellShr X86_64 pool Na pc.env pla arcMyCellU64Ty γa qa ∗
                    cellVal γa.val (arcMyCellU64Val va₀) ∗ na_own (GF := GF) pool F ∗ live_place_inbounds X86_64 pla arcSz8)
                  let D_b := iprop(cellShr X86_64 pool Nb pc.env plb arcMyCellU64Ty γb qb ∗
                    cellVal γb.val (arcMyCellU64Val vb₀) ∗ na_own (GF := GF) pool F ∗ live_place_inbounds X86_64 plb arcSz8)
                  have hd_a := cellShr_checkValueDeref TermPost ci.tid pc.env pool F Na hNFa pla ha_meta γa qa (arcMyCellU64Val va₀)
                  have hd_b := cellShr_checkValueDeref TermPost ci.tid pc.env pool F Nb hNFb plb hb_meta γb qb (arcMyCellU64Val vb₀)
                  iapply (LArgListWP_cons ctx.κ ci.γt ci.γf (threadWP pc.env TermPost) ci.tid (F₂ := ci.entryMask) st.th _ _ _ _ (BIBase.Entails.refl _))
                  · iapply (larg_inPlace_live ctx.κ ci.γt ci.γf (threadWP pc.env TermPost) NoErrPost ci.tid
                      (F₁ := ci.entryMask) (F₂ := ci.entryMask) st.th (.Local ⟨mkName s1⟩) _ _ (BIBase.Entails.refl _))
                    · ihave Hpl_s1 := lplace_local ctx.κ ci.γt ci.γf (threadWP pc.env TermPost) NoErrPost ci.tid st.th fr s1 id_s1 ba_s1
                        arcRefShrMyCellU64Ty arcSz8 arcAl8 hcur $$ Hlp_s1
                      iapply (LPlaceWP_wand ctx.κ ci.γt ci.γf (threadWP pc.env TermPost) NoErrPost ci.tid) $$
                        [Hp_s1 Hp_s2 Hshra Hvala Hshrb Hvalb Hpool Hk] Hpl_s1
                      iintro %ps1 %tys1 ⟨%hps1, %htys1⟩; subst hps1 htys1
                      iexists (.Ptr pla.ptr), D_a
                      isplitr; · (ipureintro; exact ⟨hpc ▸ arc_refShrMyCellU64_wf, hd_a⟩)
                      isplitl [Hp_s1]; · (dsimp only [stackPlace]; iexact Hp_s1)
                      isplitl [Hshra Hvala Hpool]; · (dsimp only [D_a]; iframe Hshra Hvala Hpool Hinba)
                      iintro ⟨Hun_s1, #Hv_s1, ⟨Hshra, Hvala, Hpool, _⟩⟩
                      iapply (LArgListWP_cons ctx.κ ci.γt ci.γf (threadWP pc.env TermPost) ci.tid (F₂ := ci.entryMask) st.th _ _ _ _ (BIBase.Entails.refl _))
                      · iapply (larg_inPlace_live ctx.κ ci.γt ci.γf (threadWP pc.env TermPost) NoErrPost ci.tid
                          (F₁ := ci.entryMask) (F₂ := ci.entryMask) st.th (.Local ⟨mkName s2⟩) _ _ (BIBase.Entails.refl _))
                        · ihave Hpl_s2 := lplace_local ctx.κ ci.γt ci.γf (threadWP pc.env TermPost) NoErrPost ci.tid st.th fr s2 id_s2 ba_s2
                            arcRefShrMyCellU64Ty arcSz8 arcAl8 hcur $$ Hlp_s2
                          iapply (LPlaceWP_wand ctx.κ ci.γt ci.γf (threadWP pc.env TermPost) NoErrPost ci.tid) $$
                            [Hp_s2 Hun_s1 Hshra Hvala Hshrb Hvalb Hpool Hk] Hpl_s2
                          iintro %ps2 %tys2 ⟨%hps2, %htys2⟩; subst hps2 htys2
                          iexists (.Ptr plb.ptr), D_b
                          isplitr; · (ipureintro; exact ⟨hpc ▸ arc_refShrMyCellU64_wf, hd_b⟩)
                          isplitl [Hp_s2]; · (dsimp only [stackPlace]; iexact Hp_s2)
                          isplitl [Hshrb Hvalb Hpool]; · (dsimp only [D_b]; iframe Hshrb Hvalb Hpool Hinbb)
                          iintro ⟨Hun_s2, #Hv_s2, ⟨Hshrb, Hvalb, Hpool, _⟩⟩
                          ihave Hnil := LArgListWP_nil ctx.κ ci.γt ci.γf (threadWP pc.env TermPost) ci.tid (F := ci.entryMask) st.th $$ []; { itrivial }
                          iapply (LArgListWP_wand ctx.κ ci.γt ci.γf (threadWP pc.env TermPost) ci.tid) $$
                            [Hun_s1 Hun_s2 Hshra Hvala Hshrb Hvalb Hpool Hk] Hnil
                          iintro %vs %hvs; subst hvs
                          isplitr
                          · ipureintro
                            refine ⟨hpc ▸ hcat_wf_vsz.1, hcat_wf_vsz.2, by main_fast, by main_fast, by main_fast, by main_fast, ?_⟩
                            intro loc cval cty hmem_a
                            change (loc, cval, cty) ∈ [(⟨mkName 1⟩, .Ptr pla.ptr, arcRefShrMyCellU64Ty), (⟨mkName 2⟩, .Ptr plb.ptr, arcRefShrMyCellU64Ty)] at hmem_a
                            simp only [List.mem_cons, List.not_mem_nil, _root_.or_false, Prod.mk.injEq] at hmem_a
                            rcases hmem_a with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ <;>
                              exact ⟨arcRefShrMyCellU64Ty, by main_fast, by main_fast, hpc ▸ arc_refShrMyCellU64_wf⟩
                          isplitr; · (dsimp only [listSep]; isplitr; { iexact Hv_s1 }; isplitr; { iexact Hv_s2 }; itrivial)
                          isplitl [Hshra Hvala Hshrb Hvalb Hpool]
                          · iunfold cellAliasTestDiffSpec
                            isplitr
                            · ipureintro
                              exact ⟨rfl, hNFa, hNFb, ha_al, ha_meta, ha_pos, ha_al8, ha_inb8,
                                hb_al, hb_meta, hb_pos, hb_al8, hb_inb8⟩
                            iframe Hshra Hvala Hinba Hshrb Hvalb Hinbb Hpool
                          iintro %rv Hpost Hp_d %st' %hsr'
                          iunfold cellAliasTestDiffSpec at Hpost
                          icases Hpost with ⟨%hrv, Hshra, Hvala, _, Hshrb, Hvalb, _, Hpool⟩; subst hrv
                          irevert Hp_d Hun_s1 Hun_s2; dsimp only [stackPlace]; iintro Hp_d Hun_s1 Hun_s2
                          iapply Hk $$ Hp_d Hun_s1 Hun_s2 Hshra Hvala Hshrb Hvalb Hpool %st' []
                          ipureintro; exact hsr'

/-- Reusable step for `Call _dst := arc_client()` (`FD[1]`, 0 args, returning `84`). -/
private theorem main_step_callArcClient {hlc : HasLC} {GF : BundledGFunctors}
    [InvGS_gen hlc GF] [BasicMemGS X86_64 GF] [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF]
    [LLBCBaseGS GF] [ArcLibGS GF]
    {pc : ProgCtx X86_64} {sem : SemCtx X86_64 GF pc}
    {ctx : AstFunCtx X86_64 GF pc sem} {ci : AstCallerInfo X86_64 ctx}
    {TermPost : TerminationInfo → IProp GF}
    {dst : Nat} {dty : MiniRust.LLBC.Ty} {fp : MiniRust.LLBC.FnPtr}
    {onUnwind : MiniRust.LLBC.Block} {rest : List MiniRust.LLBC.Statement} {post : LAstPost X86_64 GF}
    {st : AstState X86_64 ctx ci
      (.Call { func := .Regular fp, args := [] } { kind := .Local dst, ty := dty } onUnwind :: rest)}
    (hspec : ⊢@{IProp GF} lfn_spec pc TermPost arcClientMfn (arcClientSpec pc))
    (hpc : pc.env.prog = arcMonoProg) (hbdl : pc.bundle = arcProgBundle)
    (hk : ctx.krate = arcCrate) (hp : ctx.ptrSize = 8) (htbl : ctx.tbl = arcProgTbl)
    (hnot_packed : placePackedMinAlignAny? arcCrate { kind := .Local dst, ty := dty } = none)
    (hdir : RegularDirectCall ctx fp)
    (hno_c : checkCallRegularAbi arcCrate fp .C = false)
    (hcallee : checkAllMatchingFnPtrsInstToFast arcCrate arcProgBundle arcProgTbl ctx.κ.monoEnv fp arcClientName = true)
    (hfn_dom : ∀ fnName func, pc.env.prog.functions.get fnName = some func → ∃ fnPtr, FnPtrDomValid pc.env fnName fnPtr)
    (hmfn_dst : ctx.mfn.locals.get ⟨mkName dst⟩ = some arcU64Ty)
    (fr : StackFrame (BasicMem X86_64))
    (hst : st.th = { stack := (ci.callers ++ [ci.caller_fr]) ++ [fr], state := .Enabled, unwind_payloads := ci.up })
    (id_d : AllocId) (ba_d : Address) (hget_d : fr.locals.get ⟨mkName dst⟩ = some ⟨ba_d, some (id_d, ())⟩) :
    ⊢@{IProp GF}
    arcStaticCacheInv pc.env -∗
    live_place_pts_uninit X86_64 pc.env (stackPlace id_d ba_d) (.own 1) arcU64Ty -∗
    ((live_place_pts X86_64 pc.env (stackPlace id_d ba_d) (.own 1) (.Int 84) arcU64Ty -∗
      ∀ st', ⌜Thread.SameRuntime st.th st'.th⌝ -∗ LAstWP ctx ci TermPost ci.entryMask rest post st') -∗
      LAstWP ctx ci TermPost ci.entryMask _ post st) := by
  iintro #Hcache Hun_d Hk
  have hac_get : pc.env.prog.functions.get arcClientName = some arcClientMfn := by rw [hpc]; main_fast
  have hac_wf_vsz := function_wf_of_initOk arcMonoProg_initOk (by main_fast : arcMonoProg.functions.get arcClientName = some arcClientMfn)
  iapply (Iris.BI.later_intro.trans (last_call_lfn_local_uninit (lid := dst) rfl (hk ▸ hnot_packed)
    arcU64Ty ⟨ba_d, some (id_d, ())⟩ hmfn_dst (arc_u64_wf _) arc_u64_noSafePtrs
    ⟨fr, by rw [hst]; simp, hget_d⟩
    fp rfl hdir
    (fun callee fnName hfp hci => by
      rw [hk, hp, hbdl] at hfp; rw [hbdl, hpc, htbl] at hci
      rw [calleeInst_of_fnPtrLowers_fast hcallee hfp hci]
      exact hfn_dom arcClientName arcClientMfn hac_get)
    (arcClientSpec pc) _ (BIBase.Entails.refl _)))
  · iintro %callee %cc %cargs %fnName %callee_fn %mArgs %⟨hfp, habi, hcargs, hci, hfn_p, hargs_i⟩
    rw [hk, hp, hbdl] at hfp hcargs; rw [hbdl, hpc, htbl] at hci hargs_i
    have hfn_eq : fnName = arcClientName := calleeInst_of_fnPtrLowers_fast hcallee hfp hci
    subst hfn_eq; rw [hac_get] at hfn_p; have hcf := Option.some.inj hfn_p; subst hcf
    have hcc_eq : cc = .Rust := by
      cases cc with | Rust => rfl | C => exfalso; rw [hk, hno_c] at habi; cases habi
    subst hcc_eq
    cases cargs <;> simp [CallArgsLowers, checkCallArgsLowers] at hcargs
    cases hargs_i with
    | nil =>
      isplitr; · iapply hspec
      isplitl [Hun_d]; · (dsimp only [stackPlace]; iexact Hun_d)
      ihave Hnil := LArgListWP_nil ctx.κ ci.γt ci.γf (threadWP pc.env TermPost) ci.tid (F := ci.entryMask) st.th $$ []; { itrivial }
      iapply (LArgListWP_wand ctx.κ ci.γt ci.γf (threadWP pc.env TermPost) ci.tid) $$ [Hk] Hnil
      iintro %vs %hvs; subst hvs
      isplitr
      · ipureintro
        refine ⟨hpc ▸ hac_wf_vsz.1, hac_wf_vsz.2, by main_fast, by main_fast, by main_fast, by main_fast, ?_⟩
        intro loc cval cty hmem_a
        change (loc, cval, cty) ∈ ([] : List _) at hmem_a; cases hmem_a
      isplitr; · (dsimp only [listSep]; itrivial)
      isplitr
      · iunfold arcClientSpec; isplitr; { ipureintro; rfl }; iexact Hcache
      iintro %rv Hpost Hp_d %st' %hsr'
      iunfold arcClientSpec at Hpost; icases Hpost with %hrv; subst hrv
      irevert Hp_d; dsimp only [stackPlace]; iintro Hp_d
      iapply Hk $$ Hp_d %st' []; ipureintro; exact hsr'

/-- Reusable step for `Call _dst := minirust_print(Move _src)` (`FD[3]`, `extern "C"`). -/
private theorem main_step_callPrint {hlc : HasLC} {GF : BundledGFunctors}
    [InvGS_gen hlc GF] [BasicMemGS X86_64 GF] [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF] [LLBCBaseGS GF]
    {pc : ProgCtx X86_64} {sem : SemCtx X86_64 GF pc}
    {ctx : AstFunCtx X86_64 GF pc sem} {ci : AstCallerInfo X86_64 ctx}
    {TermPost : TerminationInfo → IProp GF}
    {dst src : Nat} {dty sty : MiniRust.LLBC.Ty} {fp : MiniRust.LLBC.FnPtr}
    {onUnwind : MiniRust.LLBC.Block} {rest : List MiniRust.LLBC.Statement} {post : LAstPost X86_64 GF}
    {st : AstState X86_64 ctx ci
      (.Call { func := .Regular fp, args := [.Move { kind := .Local src, ty := sty }] }
        { kind := .Local dst, ty := dty } onUnwind :: rest)}
    (hpc : pc.env.prog = arcMonoProg) (hbdl : pc.bundle = arcProgBundle)
    (hk : ctx.krate = arcCrate) (hp : ctx.ptrSize = 8) (htbl : ctx.tbl = arcProgTbl)
    (hnot_packed : placePackedMinAlignAny? arcCrate { kind := .Local dst, ty := dty } = none)
    (hdir : RegularDirectCall ctx fp)
    (hno_rust : checkCallRegularAbi arcCrate fp .Rust = false)
    (hcallee : checkAllMatchingFnPtrsInstToFast arcCrate arcProgBundle arcProgTbl ctx.κ.monoEnv fp printName = true)
    (hfn_dom : ∀ fnName func, pc.env.prog.functions.get fnName = some func → ∃ fnPtr, FnPtrDomValid pc.env fnName fnPtr)
    (hmfn_dst : ctx.mfn.locals.get ⟨mkName dst⟩ = some arcUnitTy)
    (hmfn_src : ctx.mfn.locals.get ⟨mkName src⟩ = some arcU64Ty)
    (fr : StackFrame (BasicMem X86_64))
    (hst : st.th = { stack := (ci.callers ++ [ci.caller_fr]) ++ [fr], state := .Enabled, unwind_payloads := ci.up })
    (hfn_fr : fr.func = ctx.mfn)
    (id_d : AllocId) (ba_d : Address) (hget_d : fr.locals.get ⟨mkName dst⟩ = some ⟨ba_d, some (id_d, ())⟩)
    (id_s : AllocId) (ba_s : Address) (hget_s : fr.locals.get ⟨mkName src⟩ = some ⟨ba_s, some (id_s, ())⟩)
    (x : UInt64) (s : String) :
    ⊢@{IProp GF}
    alloc_info (T := X86_64) id_s .Stack ba_s arcSz8 arcAl8 -∗
    live_place_pts_uninit X86_64 pc.env (stackPlace id_d ba_d) (.own 1) arcUnitTy -∗
    live_place_pts X86_64 pc.env (stackPlace id_s ba_s) (.own 1) (.Int (Int.ofNat x.toNat)) arcU64Ty -∗
    output_is pc.env.stdout s -∗
    ((live_place_pts X86_64 pc.env (stackPlace id_d ba_d) (.own 1) unitValue arcUnitTy -∗
      live_place_pts_uninit X86_64 pc.env (stackPlace id_s ba_s) (.own 1) arcU64Ty -∗
      output_is pc.env.stdout (s ++ toString x.toNat ++ "\n") -∗
      ∀ st', ⌜Thread.SameRuntime st.th st'.th⌝ -∗ LAstWP ctx ci TermPost ci.entryMask rest post st') -∗
      LAstWP ctx ci TermPost ci.entryMask _ post st) := by
  iintro #Hinfo_s Hun_d Hp_s Hout Hk
  have hpr_get : pc.env.prog.functions.get printName = some printMfn := by rw [hpc]; main_fast
  have hpr_wf_vsz := function_wf_of_initOk arcMonoProg_initOk (by main_fast : arcMonoProg.functions.get printName = some printMfn)
  iapply (Iris.BI.later_intro.trans (last_call_lfn_local_uninit (lid := dst) rfl (hk ▸ hnot_packed)
    arcUnitTy ⟨ba_d, some (id_d, ())⟩ hmfn_dst (arc_unit_wf _) arc_unit_noSafePtrs
    ⟨fr, by rw [hst]; simp, hget_d⟩
    fp rfl hdir
    (fun callee fnName hfp hci => by
      rw [hk, hp, hbdl] at hfp; rw [hbdl, hpc, htbl] at hci
      rw [calleeInst_of_fnPtrLowers_fast hcallee hfp hci]
      exact hfn_dom printName printMfn hpr_get)
    (printSpec pc.env x s) _ (BIBase.Entails.refl _)))
  · iintro %callee %cc %cargs %fnName %callee_fn %mArgs %⟨hfp, habi, hcargs, hci, hfn_p, hargs_i⟩
    rw [hk, hp, hbdl] at hfp hcargs; rw [hbdl, hpc, htbl] at hci hargs_i
    have hfn_eq : fnName = printName := calleeInst_of_fnPtrLowers_fast hcallee hfp hci
    subst hfn_eq; rw [hpr_get] at hfn_p; have hcf := Option.some.inj hfn_p; subst hcf
    have hcc_eq : cc = .C := by
      cases cc with | C => rfl | Rust => exfalso; rw [hk, hno_rust] at habi; cases habi
    subst hcc_eq
    rcases cargs with _ | ⟨ca1, _ | _⟩ <;> simp [CallArgsLowers, checkCallArgsLowers] at hcargs
    cases ca1 with
    | ByValue _ => exfalso; dsimp only [checkCallArgLowers] at hcargs; revert hcargs; simp [packedSubsliceInfoAny?]
    | InPlace pp1 =>
      dsimp only [checkCallArgLowers] at hcargs; simp only [Bool.and_eq_true] at hcargs
      rw [arc_placeLowers_local hcargs.2] at hargs_i
      cases hargs_i with
      | cons ha1 hnil =>
        cases hnil with
        | nil =>
          cases ha1 with
          | inPlace _ mp1 hpi1 =>
            rw [arc_placeInst_local hpi1]
            isplitr; · iapply (printMfn_lfn_spec pc hpc TermPost x s)
            isplitl [Hun_d]; · (dsimp only [stackPlace]; iexact Hun_d)
            ihave #Hlp_s := arc_localPlace_of_allocInfo fr src id_s ba_s arcU64Ty arcSz8 arcAl8
              (by rw [hfn_fr]; exact hmfn_src) hget_s $$ Hinfo_s
            have hcur : st.th.curFrame = .ret fr := by rw [hst]; exact Thread.curFrame_append_singleton ..
            iapply (LArgListWP_cons ctx.κ ci.γt ci.γf (threadWP pc.env TermPost) ci.tid (F₂ := ci.entryMask) st.th _ _ _ _ (BIBase.Entails.refl _))
            · iapply (larg_inPlace_noSafePtrs_live ctx.κ ci.γt ci.γf (threadWP pc.env TermPost) NoErrPost ci.tid
                (F₁ := ci.entryMask) (F₂ := ci.entryMask) st.th (.Local ⟨mkName src⟩) _ _ (BIBase.Entails.refl _))
              · ihave Hpl_s := lplace_local ctx.κ ci.γt ci.γf (threadWP pc.env TermPost) NoErrPost ci.tid st.th fr src id_s ba_s
                  arcU64Ty arcSz8 arcAl8 hcur $$ Hlp_s
                iapply (LPlaceWP_wand ctx.κ ci.γt ci.γf (threadWP pc.env TermPost) NoErrPost ci.tid) $$
                  [Hp_s Hout Hk] Hpl_s
                iintro %ps %tys ⟨%hps, %htys⟩; subst hps htys
                iexists (.Int (Int.ofNat x.toNat))
                isplitr; · (ipureintro; exact ⟨arc_u64_wf _, arc_u64_noSafePtrs⟩)
                isplitl [Hp_s]; · (dsimp only [stackPlace]; iexact Hp_s)
                iintro ⟨Hun_s, #Hv_s⟩
                ihave Hnil := LArgListWP_nil ctx.κ ci.γt ci.γf (threadWP pc.env TermPost) ci.tid (F := ci.entryMask) st.th $$ []; { itrivial }
                iapply (LArgListWP_wand ctx.κ ci.γt ci.γf (threadWP pc.env TermPost) ci.tid) $$
                  [Hun_s Hout Hk] Hnil
                iintro %vs %hvs; subst hvs
                isplitr
                · ipureintro
                  refine ⟨hpc ▸ hpr_wf_vsz.1, hpr_wf_vsz.2, by main_fast, by main_fast, by main_fast, by main_fast, ?_⟩
                  intro loc cval cty hmem_a
                  change (loc, cval, cty) ∈ [(⟨mkName 1⟩, .Int (Int.ofNat x.toNat), arcU64Ty)] at hmem_a
                  simp only [List.mem_singleton, Prod.mk.injEq] at hmem_a
                  rcases hmem_a with ⟨rfl, rfl, rfl⟩
                  exact ⟨arcU64Ty, by main_fast, by main_fast, arc_u64_wf _⟩
                isplitr; · (dsimp only [listSep]; isplitr; { iexact Hv_s }; itrivial)
                isplitl [Hout]
                · iunfold printSpec; isplitr; { ipureintro; rfl }; iexact Hout
                iintro %rv Hpost Hp_d %st' %hsr'
                iunfold printSpec at Hpost; icases Hpost with ⟨%hrv, Hout⟩; subst hrv
                irevert Hp_d Hun_s; dsimp only [stackPlace]; iintro Hp_d Hun_s
                iapply Hk $$ Hp_d Hun_s Hout %st' []; ipureintro; exact hsr'

end ClientAndMainAstSteppers

/-! ## Section 2: Structured LLBC AST Verification of `arc_client() -> u64` (`FD[1]`) -/

section ArcClientProof

arc_def_sb arcClientSb arcClient_hsb := arcClientFd
arc_def_sb mainSb main_hsb := mainFd

private theorem arcClient_lowered : AstFunLowered arcCrate 8 arcProgBundle arcClientFd arcClientPf := by
  arc_prove_lowered

private theorem arcClient_inst : AstFunInst X86_64 arcProgBundle arcMonoProg arcProgTbl arcClientPf emptyMonoEnv arcClientMfn := by
  arc_prove_inst

private theorem main_lowered : AstFunLowered arcCrate 8 arcProgBundle mainFd mainPf := by
  arc_prove_lowered

private theorem main_inst : AstFunInst X86_64 arcProgBundle arcMonoProg arcProgTbl mainPf emptyMonoEnv mainMfn := by
  arc_prove_inst

private theorem ac_callee_new :
    checkAllMatchingFnPtrsInstToFast arcCrate arcProgBundle arcProgTbl emptyMonoEnv (arcSbCallFp arcClientSb 3) myArcNewU64Name = true := by
  ops_kernel_rfl

private theorem ac_callee_clone :
    checkAllMatchingFnPtrsInstToFast arcCrate arcProgBundle arcProgTbl emptyMonoEnv (arcSbCallFp arcClientSb 7) myArcCloneU64Name = true := by
  ops_kernel_rfl

private theorem ac_callee_getRef :
    checkAllMatchingFnPtrsInstToFast arcCrate arcProgBundle arcProgTbl emptyMonoEnv (arcSbCallFp arcClientSb 14) myArcGetRefU64Name = true := by
  ops_kernel_rfl

private theorem ac_callee_addOv :
    checkAllMatchingFnPtrsInstTo arcCrate arcProgBundle arcProgTbl emptyMonoEnv (arcSbCallFp arcClientSb 24) addOverflowU64Name = true :=
  (checkAllMatchingFnPtrsInstToFast_eq ..).symm.trans (by ops_kernel_rfl)

private theorem ac_callee_drop :
    checkAllMatchingFnPtrsInstToFast arcCrate arcProgBundle arcProgTbl emptyMonoEnv (arcSbCallFp arcClientSb 34) myArcDropU64Name = true := by
  ops_kernel_rfl

private theorem main_callee_cellNew :
    checkAllMatchingFnPtrsInstToFast arcCrate arcProgBundle arcProgTbl emptyMonoEnv (arcSbCallFp mainSb 4) myCellNewU64Name = true := by
  ops_kernel_rfl

private theorem main_callee_aliasTest :
    checkAllMatchingFnPtrsInstToFast arcCrate arcProgBundle arcProgTbl emptyMonoEnv (arcSbCallFp mainSb 14) cellAliasTestName = true := by
  ops_kernel_rfl

private theorem main_callee_arcClient :
    checkAllMatchingFnPtrsInstToFast arcCrate arcProgBundle arcProgTbl emptyMonoEnv (arcSbCallFp mainSb 38) arcClientName = true := by
  ops_kernel_rfl

private theorem main_callee_print :
    checkAllMatchingFnPtrsInstToFast arcCrate arcProgBundle arcProgTbl emptyMonoEnv (arcSbCallFp mainSb 60) printName = true := by
  ops_kernel_rfl

private def mainSbRefSrcTy (sb : MiniRust.LLBC.StructuredBody) (idx : Nat) : MiniRust.LLBC.Ty :=
  match sb.body.statements[idx]? with
  | some (.Assign _ (.Ref p .Shared)) => p.ty
  | _ => .Scalar (.Integer (.Unsigned .U64))

private def mainSbAssignDstTy (sb : MiniRust.LLBC.StructuredBody) (idx : Nat) : MiniRust.LLBC.Ty :=
  match sb.body.statements[idx]? with
  | some (.Assign d _) => d.ty
  | _ => .Scalar (.Integer (.Unsigned .U64))

private theorem main_res_u64 :
    checkAllMatchingPolyTysResolveFast arcCrate arcProgBundle emptyMonoEnv (.Scalar (.Integer (.Unsigned .U64))) arcU64Ty = true := by
  ops_kernel_rfl

private theorem main_res_unit :
    checkAllMatchingPolyTysResolveFast arcCrate arcProgBundle emptyMonoEnv (mainSbAssignDstTy mainSb 63) arcUnitTy = true := by
  ops_kernel_rfl

private theorem ac_res_refMyArc :
    checkAllMatchingSharedRefPolyTysResolveFast arcCrate arcProgBundle emptyMonoEnv (mainSbRefSrcTy arcClientSb 6) arcRefShrMyArcU64Ty = true := by
  ops_kernel_rfl

private theorem main_res_myCellPo :
    checkAllMatchingPolyTysResolveAllowPoFast arcCrate arcProgBundle emptyMonoEnv true (mainSbRefSrcTy mainSb 8) arcMyCellU64Ty = true := by
  ops_kernel_rfl

private theorem main_res_refMyCell :
    checkAllMatchingSharedRefPolyTysResolveFast arcCrate arcProgBundle emptyMonoEnv (mainSbRefSrcTy mainSb 8) arcRefShrMyCellU64Ty = true := by
  ops_kernel_rfl

private theorem ac_argCount : arcClientSb.argCount = 0 := by ops_kernel_rfl
private theorem main_argCount : mainSb.argCount = 0 := by ops_kernel_rfl

private theorem hns_of_argCount0 {k cnt : Nat} (hcnt : cnt = 0) :
    Bool.or (Nat.succ k == 0) (decide (Nat.succ k ≤ cnt)) = false := by
  subst hcnt; rfl

private theorem arc_refShrU64_layout : arcRefShrU64Ty.layout? X86_64 = some (.Sized arcSz8 arcAl8) := by
  ops_kernel_rfl

private theorem myArcNew_get : arcMonoProg.functions.get myArcNewU64Name = some myArcNewU64Mfn := by ops_kernel_rfl
private theorem myArcNew_cc : myArcNewU64Mfn.calling_convention = .Rust := by ops_kernel_rfl
private theorem myArcNew_ret : myArcNewU64Mfn.locals.get myArcNewU64Mfn.ret = some arcMyArcU64Ty := by ops_kernel_rfl
private theorem myArcNew_args : myArcNewU64Mfn.args = [⟨mkName 1⟩] := by ops_kernel_rfl
private theorem myArcNew_arg1 : myArcNewU64Mfn.locals.get ⟨mkName 1⟩ = some arcU64Ty := by ops_kernel_rfl
private theorem myArcNew_abi : checkAbiCompatibility arcMyArcU64Ty arcMyArcU64Ty = .ret true := by main_fast

private theorem myCellNew_get : arcMonoProg.functions.get myCellNewU64Name = some myCellNewU64Mfn := by ops_kernel_rfl
private theorem myCellNew_cc : myCellNewU64Mfn.calling_convention = .Rust := by ops_kernel_rfl
private theorem myCellNew_ret : myCellNewU64Mfn.locals.get myCellNewU64Mfn.ret = some arcMyCellU64Ty := by ops_kernel_rfl
private theorem myCellNew_args : myCellNewU64Mfn.args = [⟨mkName 1⟩] := by ops_kernel_rfl
private theorem myCellNew_arg1 : myCellNewU64Mfn.locals.get ⟨mkName 1⟩ = some arcU64Ty := by ops_kernel_rfl
private theorem myCellNew_abi : checkAbiCompatibility arcMyCellU64Ty arcMyCellU64Ty = .ret true := by main_fast

private theorem ac_ret : arcClientMfn.ret = ⟨mkName 0⟩ := by ops_kernel_rfl
private theorem ac_loc_0 : arcClientMfn.locals.get ⟨mkName 0⟩ = some arcU64Ty := by ops_kernel_rfl
private theorem ac_loc_1 : arcClientMfn.locals.get ⟨mkName 1⟩ = some arcMyArcU64Ty := by ops_kernel_rfl
private theorem ac_loc_2 : arcClientMfn.locals.get ⟨mkName 2⟩ = some arcMyArcU64Ty := by ops_kernel_rfl
private theorem ac_loc_3 : arcClientMfn.locals.get ⟨mkName 3⟩ = some arcRefShrMyArcU64Ty := by ops_kernel_rfl
private theorem ac_loc_4 : arcClientMfn.locals.get ⟨mkName 4⟩ = some arcU64Ty := by ops_kernel_rfl
private theorem ac_loc_5 : arcClientMfn.locals.get ⟨mkName 5⟩ = some arcU64Ty := by ops_kernel_rfl
private theorem ac_loc_6 : arcClientMfn.locals.get ⟨mkName 6⟩ = some arcRefShrU64Ty := by ops_kernel_rfl
private theorem ac_loc_7 : arcClientMfn.locals.get ⟨mkName 7⟩ = some arcRefShrMyArcU64Ty := by ops_kernel_rfl
private theorem ac_loc_8 : arcClientMfn.locals.get ⟨mkName 8⟩ = some arcU64Ty := by ops_kernel_rfl
private theorem ac_loc_9 : arcClientMfn.locals.get ⟨mkName 9⟩ = some arcRefShrU64Ty := by ops_kernel_rfl
private theorem ac_loc_10 : arcClientMfn.locals.get ⟨mkName 10⟩ = some arcRefShrMyArcU64Ty := by ops_kernel_rfl
private theorem ac_loc_11 : arcClientMfn.locals.get ⟨mkName 11⟩ = some arcTupleU64BoolTy := by ops_kernel_rfl
private theorem ac_loc_12 : arcClientMfn.locals.get ⟨mkName 12⟩ = some arcUnitTy := by ops_kernel_rfl
private theorem ac_loc_13 : arcClientMfn.locals.get ⟨mkName 13⟩ = some arcMyArcU64Ty := by ops_kernel_rfl
private theorem ac_loc_14 : arcClientMfn.locals.get ⟨mkName 14⟩ = some arcUnitTy := by ops_kernel_rfl
private theorem ac_loc_15 : arcClientMfn.locals.get ⟨mkName 15⟩ = some arcMyArcU64Ty := by ops_kernel_rfl

private theorem main_ret : mainMfn.ret = ⟨mkName 0⟩ := by ops_kernel_rfl
private theorem main_loc_0 : mainMfn.locals.get ⟨mkName 0⟩ = some arcUnitTy := by ops_kernel_rfl
private theorem main_loc_1 : mainMfn.locals.get ⟨mkName 1⟩ = some arcMyCellU64Ty := by ops_kernel_rfl
private theorem main_loc_2 : mainMfn.locals.get ⟨mkName 2⟩ = some arcU64Ty := by ops_kernel_rfl
private theorem main_loc_3 : mainMfn.locals.get ⟨mkName 3⟩ = some arcRefShrMyCellU64Ty := by ops_kernel_rfl
private theorem main_loc_4 : mainMfn.locals.get ⟨mkName 4⟩ = some arcRefShrMyCellU64Ty := by ops_kernel_rfl
private theorem main_loc_5 : mainMfn.locals.get ⟨mkName 5⟩ = some arcRefShrMyCellU64Ty := by ops_kernel_rfl
private theorem main_loc_6 : mainMfn.locals.get ⟨mkName 6⟩ = some arcRefShrMyCellU64Ty := by ops_kernel_rfl
private theorem main_loc_7 : mainMfn.locals.get ⟨mkName 7⟩ = some arcMyCellU64Ty := by ops_kernel_rfl
private theorem main_loc_8 : mainMfn.locals.get ⟨mkName 8⟩ = some arcMyCellU64Ty := by ops_kernel_rfl
private theorem main_loc_9 : mainMfn.locals.get ⟨mkName 9⟩ = some arcU64Ty := by ops_kernel_rfl
private theorem main_loc_10 : mainMfn.locals.get ⟨mkName 10⟩ = some arcRefShrMyCellU64Ty := by ops_kernel_rfl
private theorem main_loc_11 : mainMfn.locals.get ⟨mkName 11⟩ = some arcRefShrMyCellU64Ty := by ops_kernel_rfl
private theorem main_loc_12 : mainMfn.locals.get ⟨mkName 12⟩ = some arcRefShrMyCellU64Ty := by ops_kernel_rfl
private theorem main_loc_13 : mainMfn.locals.get ⟨mkName 13⟩ = some arcRefShrMyCellU64Ty := by ops_kernel_rfl
private theorem main_loc_14 : mainMfn.locals.get ⟨mkName 14⟩ = some arcU64Ty := by ops_kernel_rfl
private theorem main_loc_15 : mainMfn.locals.get ⟨mkName 15⟩ = some arcU64Ty := by ops_kernel_rfl
private theorem main_loc_16 : mainMfn.locals.get ⟨mkName 16⟩ = some arcU64Ty := by ops_kernel_rfl
private theorem main_loc_17 : mainMfn.locals.get ⟨mkName 17⟩ = some arcU64Ty := by ops_kernel_rfl
private theorem main_loc_18 : mainMfn.locals.get ⟨mkName 18⟩ = some arcU64Ty := by ops_kernel_rfl
private theorem main_loc_19 : mainMfn.locals.get ⟨mkName 19⟩ = some arcTupleU64BoolTy := by ops_kernel_rfl
private theorem main_loc_20 : mainMfn.locals.get ⟨mkName 20⟩ = some arcU64Ty := by ops_kernel_rfl
private theorem main_loc_21 : mainMfn.locals.get ⟨mkName 21⟩ = some arcTupleU64BoolTy := by ops_kernel_rfl
private theorem main_loc_22 : mainMfn.locals.get ⟨mkName 22⟩ = some arcUnitTy := by ops_kernel_rfl
private theorem main_loc_23 : mainMfn.locals.get ⟨mkName 23⟩ = some arcU64Ty := by ops_kernel_rfl

/-- Structured LLBC AST verification (`LAstWP` / `AstTactics`, zero raw CFG BB stepping) of
    `arc_client() -> u64` (`FD[1]`, `arc.rs:82-89`):
    allocates `a1 = MyArc::new(42)`, clones `a2 = a1.clone_arc()`, reads `*a1.get_ref() + *a2.get_ref() == 84`,
    drops both `a1` and `a2` (`drop_arc`), and returns `84`. -/
theorem arcClient_lfn_spec {hlc : HasLC} {GF : BundledGFunctors}
    [InvGS_gen hlc GF] [BasicMemGS X86_64 GF] [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF]
    [LLBCBaseGS GF] [ArcLibGS GF]
    (pc : ProgCtx X86_64) (hpc : pc.env.prog = arcMonoProg) (hbdl : pc.bundle = arcProgBundle)
    (TermPost : TerminationInfo → IProp GF)
    (hfn_dom : ∀ fnName func, pc.env.prog.functions.get fnName = some func →
      ∃ fnPtr : MrThinPtr, FnPtrDomValid pc.env fnName fnPtr) :
    ⊢@{IProp GF} lfn_spec pc TermPost arcClientMfn (arcClientSpec (GF := GF) pc) := by
  rcases pc with ⟨bundle, env, ov, ptw, oe, ncs⟩; dsimp only at hpc hbdl
  rcases env with ⟨prog, g_ptrs, f_ptrs, v_ptrs, out, err⟩; dsimp only at hpc; subst hpc hbdl
  let pc0 : ProgCtx X86_64 :=
    { bundle := arcProgBundle
      env := { prog := arcMonoProg, global_ptrs := g_ptrs, fn_ptrs := f_ptrs, vtable_ptrs := v_ptrs, stdout := out, stderr := err }
      oracleValid := ov, polyTysWf := ptw, oracleExact := oe, noCycleStubs := ncs }
  change ⊢@{IProp GF} lfn_spec pc0 TermPost arcClientMfn (arcClientSpec (GF := GF) pc0)
  let κ : InstCtx X86_64 GF pc0 SemCtx.empty := InstCtx.empty
  let ctx : AstFunCtx X86_64 GF pc0 SemCtx.empty :=
    AstFunCtx.mk κ arcProgTbl arcCrate 8 arcClientFd arcClientSb arcClientPf arcClientMfn
      arc_widePtrWf arcClient_hsb arcClient_lowered arcClient_inst
  apply (lfn_spec_of_AstFun ctx)
  apply (lfn_wp_of_AstFun_0arg_emp ctx ac_argCount TermPost _)
  ast_unfold_body
  intro ci ret_ptr fr0 st0
  dsimp only [arcClientSpec]
  iintro %⟨hst0, hfn0, _, _, hent0, hsort0⟩ ⟨_, #Hcache⟩ Hret Htok
  have hret_ty_eq : ci.callee_ret_ty = arcU64Ty := by
    have h := ci.hret_ty
    change arcClientMfn.locals.get arcClientMfn.ret = some ci.callee_ret_ty at h
    rw [ac_ret, ac_loc_0] at h
    exact (Option.some.inj h).symm
  irevert Hret; rw [hret_ty_eq]; iintro Hret; iunfold live_frame_ret_pts at Hret
  icases Hret with ⟨%id0, %sz0, %al0, %⟨_, hprov0, _, _, hlay0, _⟩, Htok0, Hun0⟩
  rw [arc_u64_layout] at hlay0; rcases LayoutStrategy.Sized.inj (Option.some.inj hlay0.symm) with ⟨rfl, rfl⟩
  rcases ret_ptr with ⟨ba0, prov0⟩; dsimp only at hprov0; subst hprov0
  irevert Hun0; rw [arc_stackPlace_widen_eq]; iintro Hun0
  icases stackSlotTok_extract_info id0 .Stack ba0 arcSz8 arcAl8 $$ Htok0 with ⟨Htok0, #Hinfo0⟩
  have hlocs0 : MainLocals fr0.locals [(⟨mkName 0⟩, ⟨ba0, some (id0, ())⟩)] :=
    MainLocals.of_perm_sorted hsort0 (by rw [hent0, show ctx.mfn.ret = ⟨mkName 0⟩ from ac_ret])
  -- [0] StorageLive 0
  iapply (last_storageLive_skip (ctx := ctx) (st := st0) (loc := 0) rfl); iintro %st1 %hst1
  have hst1_th : st1.th = { stack := (ci.callers ++ [ci.caller_fr]) ++ [fr0], state := .Enabled, unwind_payloads := ci.up } := by
    rw [hst1]; exact hst0
  -- [1] StorageLive 11 (`(u64, bool)` overflow temporary)
  iapply (arc_step_sl 11 arcTupleU64BoolTy arcSz16 arcAl8 fr0 hst1_th hfn0 hlocs0 (hns_of_argCount0 ac_argCount) ac_loc_11
    arc_tupleU64Bool_layout (arc_tupleU64Bool_wf _) (by simp [arcHasLocal]))
  iintro %id11 %ba11 %fr11 %st2 %⟨hpos11, hal11, hinb11, hfn11, hlocs11, hst2⟩ Htok11 Hun11 #Hinfo11
  -- [2] StorageLive 1 (`a1 : MyArc<u64>`)
  iapply (arc_step_sl 1 arcMyArcU64Ty arcSz8 arcAl8 fr11 hst2 hfn11 hlocs11 (hns_of_argCount0 ac_argCount) ac_loc_1
    arc_myArcU64_layout arc_myArcU64_wf (by simp [arcHasLocal]))
  iintro %id1 %ba1 %fr1 %st3 %⟨hpos1, hal1, hinb1, hfn1, hlocs1, hst3⟩ Htok1 Hun1 #Hinfo1
  ihave #Hinb1 := main_stackPlace_inbounds8 id1 ba1 arcAl8 $$ Hinfo1
  -- [3] Call _1 := MyArc<u64>::new(42u64)
  iapply (main_step_call1ConstU64 (cVal := 42) (ctx := ctx) (ci := ci) (st := st3)
    myArcNewU64Name myArcNewU64Mfn arcMyArcU64Ty myArcNew_get myArcNew_cc myArcNew_ret myArcNew_args myArcNew_arg1 myArcNew_abi
    arc_myArcU64_wf arc_myArcU64_noSafePtrs (myArcNewU64Spec pc0 42)
    (myArcNewU64_lfn_spec pc0 rfl rfl TermPost hfn_dom 42)
    rfl rfl rfl rfl rfl (by main_fast) (regularDirectCall_of_funId ctx) (by main_fast) ac_callee_new main_res_u64
    hfn_dom ac_loc_1 fr1 hst3 id1 ba1 (hlocs1.get (by simp))) $$ Hun1 [Hcache]
  · iunfold myArcNewU64Spec; isplitr; { ipureintro; rfl }; iexact Hcache
  iintro %rv1 Hpost_new Hp1 %st4 %hsr4
  iunfold myArcNewU64Spec at Hpost_new
  icases Hpost_new with ⟨%aid, %ptr, %γ, %⟨hrv1, hptr_pos, hptr_al8, hptr_inb16, hptr_inb0, hptr_prov⟩, Hhandle, Hcred⟩
  subst hrv1
  obtain ⟨fr4, hst4, hfn4, hloc4⟩ := arc_sameRuntime_frame hsr4 hst3
  have hlocs4 : MainLocals fr4.locals _ := hloc4 ▸ hlocs1
  -- [4..5] StorageLive 2 (`a2 : MyArc<u64>`), StorageLive 3 (`&MyArc<u64>`)
  iapply (arc_step_sl 2 arcMyArcU64Ty arcSz8 arcAl8 fr4 hst4 (hfn4.trans hfn1) hlocs4 (hns_of_argCount0 ac_argCount) ac_loc_2
    arc_myArcU64_layout arc_myArcU64_wf (by simp [arcHasLocal]))
  iintro %id2 %ba2 %fr5 %st5 %⟨hpos2, hal2, hinb2, hfn5, hlocs5, hst5⟩ Htok2 Hun2 #Hinfo2
  ihave #Hinb2 := main_stackPlace_inbounds8 id2 ba2 arcAl8 $$ Hinfo2
  iapply (arc_step_sl 3 arcRefShrMyArcU64Ty arcSz8 arcAl8 fr5 hst5 hfn5 hlocs5 (hns_of_argCount0 ac_argCount) ac_loc_3
    arc_refShrMyArcU64_layout arc_refShrMyArcU64_wf (by simp [arcHasLocal]))
  iintro %id3 %ba3 %fr6 %st6 %⟨_, _, _, hfn6, hlocs6, hst6⟩ Htok3 Hun3 #Hinfo3
  -- [6] _3 := &_1
  ihave #Hlp3_6 := arc_localPlace_of_allocInfo fr6 3 id3 ba3 arcRefShrMyArcU64Ty arcSz8 arcAl8 (by rw [hfn6]; exact ac_loc_3) (hlocs6.get (by simp)) $$ Hinfo3
  ihave #Hlp1_6 := arc_localPlace_of_allocInfo fr6 1 id1 ba1 arcMyArcU64Ty arcSz8 arcAl8 (by rw [hfn6]; exact ac_loc_1) (hlocs6.get (by simp)) $$ Hinfo1
  iapply (main_step_refLocal8 (ctx := ctx) (ci := ci) (st := st6)
    arcMyArcU64Ty arcRefShrMyArcU64Ty arcMyArcU64Pointee arcRefShrMyArcU64_eq
    arcMyArcU64Pointee_layout arcMyArcU64Pointee_inhabited arc_myArcU64_layout arc_refShrMyArcU64_wf
    rfl rfl rfl rfl ac_res_refMyArc fr6 hst6 id3 ba3 id1 ba1 hpos1 hal1 hinb1 _) $$
    Hlp3_6 Hlp1_6 Hun3 Hp1 Hinb1
  iintro Hp3 Hp1 %st7 %hsr7
  obtain ⟨fr7, hst7, hfn7, hloc7⟩ := arc_sameRuntime_frame hsr7 hst6
  have hlocs7 : MainLocals fr7.locals _ := hloc7 ▸ hlocs6
  -- [7] Call _2 := MyArc<u64>::clone_arc(Move _3)
  iapply (main_step_callMyArcClone (ctx := ctx) (ci := ci) (st := st7)
    rfl rfl rfl rfl rfl (by main_fast) (regularDirectCall_of_funId ctx) (by main_fast) ac_callee_clone
    hfn_dom ac_loc_2 ac_loc_3 fr7 hst7 (hfn7.trans hfn6)
    id2 ba2 (hlocs7.get (by simp)) id3 ba3 (hlocs7.get (by simp))
    (stackPlace id1 ba1) aid ptr 2 γ 1 42 rfl rfl hptr_pos hptr_al8 hptr_inb16 hptr_inb0 hptr_prov) $$
    Hinfo3 Hun2 Hp3 Hp1 Hinb1 Hhandle Hcred
  iintro Hp2 Hun3 Hp1 Hh1 Hh2 %st8 %hsr8
  obtain ⟨fr8, hst8, hfn8, hloc8⟩ := arc_sameRuntime_frame hsr8 hst7
  have hlocs8 : MainLocals fr8.locals _ := hloc8 ▸ hlocs7
  -- [8] StorageDead 3 (`uninit`)
  iapply (arc_step_sd_uninit 3 arcRefShrMyArcU64Ty arcSz8 arcAl8 fr8 hst8 (hfn8.trans (hfn7.trans hfn6)) hlocs8
    (hns_of_argCount0 ac_argCount) ac_loc_3 arc_refShrMyArcU64_layout arc_refShrMyArcU64_wf id3 ba3 (by simp))
  isplitl [Htok3]; { iexact Htok3 }; isplitl [Hun3]; { iexact Hun3 }; iintro %fr9 %st9 %⟨hfn9, hlocs9, hst9⟩; simp at hlocs9
  -- [9..12] StorageLive 4 (`v : u64`), 5 (`u64`), 6 (`&u64`), 7 (`&MyArc<u64>`)
  iapply (arc_step_sl 4 arcU64Ty arcSz8 arcAl8 fr9 hst9 hfn9 hlocs9 (hns_of_argCount0 ac_argCount) ac_loc_4
    arc_u64_layout (arc_u64_wf _) (by simp [arcHasLocal]))
  iintro %id4 %ba4 %fr10 %st10 %⟨_, _, _, hfn10, hlocs10, hst10⟩ Htok4 Hun4 #Hinfo4
  iapply (arc_step_sl 5 arcU64Ty arcSz8 arcAl8 fr10 hst10 hfn10 hlocs10 (hns_of_argCount0 ac_argCount) ac_loc_5
    arc_u64_layout (arc_u64_wf _) (by simp [arcHasLocal]))
  iintro %id5 %ba5 %fr11' %st11 %⟨_, _, _, hfn11', hlocs11', hst11⟩ Htok5 Hun5 #Hinfo5
  iapply (arc_step_sl 6 arcRefShrU64Ty arcSz8 arcAl8 fr11' hst11 hfn11' hlocs11' (hns_of_argCount0 ac_argCount) ac_loc_6
    arc_refShrU64_layout arc_refShrU64_wf (by simp [arcHasLocal]))
  iintro %id6 %ba6 %fr12 %st12 %⟨_, _, _, hfn12, hlocs12, hst12⟩ Htok6 Hun6 #Hinfo6
  iapply (arc_step_sl 7 arcRefShrMyArcU64Ty arcSz8 arcAl8 fr12 hst12 hfn12 hlocs12 (hns_of_argCount0 ac_argCount) ac_loc_7
    arc_refShrMyArcU64_layout arc_refShrMyArcU64_wf (by simp [arcHasLocal]))
  iintro %id7 %ba7 %fr13 %st13 %⟨_, _, _, hfn13, hlocs13, hst13⟩ Htok7 Hun7 #Hinfo7
  -- [13] _7 := &_1
  ihave #Hlp7_13 := arc_localPlace_of_allocInfo fr13 7 id7 ba7 arcRefShrMyArcU64Ty arcSz8 arcAl8 (by rw [hfn13]; exact ac_loc_7) (hlocs13.get (by simp)) $$ Hinfo7
  ihave #Hlp1_13 := arc_localPlace_of_allocInfo fr13 1 id1 ba1 arcMyArcU64Ty arcSz8 arcAl8 (by rw [hfn13]; exact ac_loc_1) (hlocs13.get (by simp)) $$ Hinfo1
  iapply (main_step_refLocal8 (ctx := ctx) (ci := ci) (st := st13)
    arcMyArcU64Ty arcRefShrMyArcU64Ty arcMyArcU64Pointee arcRefShrMyArcU64_eq
    arcMyArcU64Pointee_layout arcMyArcU64Pointee_inhabited arc_myArcU64_layout arc_refShrMyArcU64_wf
    rfl rfl rfl rfl ac_res_refMyArc fr13 hst13 id7 ba7 id1 ba1 hpos1 hal1 hinb1 _) $$
    Hlp7_13 Hlp1_13 Hun7 Hp1 Hinb1
  iintro Hp7 Hp1 %st14 %hsr14
  obtain ⟨fr14, hst14, hfn14, hloc14⟩ := arc_sameRuntime_frame hsr14 hst13
  have hlocs14 : MainLocals fr14.locals _ := hloc14 ▸ hlocs13
  -- [14] Call _6 := MyArc<u64>::get_ref(Move _7)
  iapply (main_step_callMyArcGetRef (ctx := ctx) (ci := ci) (st := st14)
    rfl rfl rfl rfl rfl (by main_fast) (regularDirectCall_of_funId ctx) (by main_fast) ac_callee_getRef
    hfn_dom ac_loc_6 ac_loc_7 fr14 hst14 (hfn14.trans hfn13)
    id6 ba6 (hlocs14.get (by simp)) id7 ba7 (hlocs14.get (by simp))
    (stackPlace id1 ba1) aid ptr 2 γ (1 : Qp).half 42 rfl rfl hptr_pos hptr_al8 hptr_inb16 hptr_inb0 hptr_prov) $$
    Hinfo6 Hinfo7 Hun6 Hp7 Hp1 Hinb1 Hh1
  iintro Hp6 Hun7 Hp1 Hh1 %st15 %hsr15
  obtain ⟨fr15, hst15, hfn15, hloc15⟩ := arc_sameRuntime_frame hsr15 hst14
  have hlocs15 : MainLocals fr15.locals _ := hloc15 ▸ hlocs14
  -- [15] StorageDead 7 (`uninit`)
  iapply (arc_step_sd_uninit 7 arcRefShrMyArcU64Ty arcSz8 arcAl8 fr15 hst15 (hfn15.trans (hfn14.trans hfn13)) hlocs15
    (hns_of_argCount0 ac_argCount) ac_loc_7 arc_refShrMyArcU64_layout arc_refShrMyArcU64_wf id7 ba7 (by simp))
  isplitl [Htok7]; { iexact Htok7 }; isplitl [Hun7]; { iexact Hun7 }; iintro %fr16 %st16 %⟨hfn16, hlocs16, hst16⟩; simp at hlocs16
  -- [16] _5 := Copy(*_6) (`42`)
  ihave #Hlp5_16 := arc_localPlace_of_allocInfo fr16 5 id5 ba5 arcU64Ty arcSz8 arcAl8 (by rw [hfn16]; exact ac_loc_5) (hlocs16.get (by simp)) $$ Hinfo5
  ihave #Hlp6_16 := arc_localPlace_of_allocInfo fr16 6 id6 ba6 arcRefShrU64Ty arcSz8 arcAl8 (by rw [hfn16]; exact ac_loc_6) (hlocs16.get (by simp)) $$ Hinfo6
  iapply (main_step_copyDerefRefU64_arcHandle (ctx := ctx) (ci := ci) (st := st16)
    rfl rfl rfl rfl (by main_fast) main_res_u64 (by main_fast) fr16 hst16 id5 ba5 id6 ba6
    aid ptr 2 γ (1 : Qp).half 42 hptr_al8) $$ Hlp5_16 Hlp6_16 Hun5 Hp6 Hh1
  iintro Hp5 Hp6 Hh1 %st17 %hsr17
  obtain ⟨fr17, hst17, hfn17, hloc17⟩ := arc_sameRuntime_frame hsr17 hst16
  have hlocs17 : MainLocals fr17.locals _ := hloc17 ▸ hlocs16
  -- [17..19] StorageLive 8 (`u64`), 9 (`&u64`), 10 (`&MyArc<u64>`)
  iapply (arc_step_sl 8 arcU64Ty arcSz8 arcAl8 fr17 hst17 (hfn17.trans hfn16) hlocs17 (hns_of_argCount0 ac_argCount) ac_loc_8
    arc_u64_layout (arc_u64_wf _) (by simp [arcHasLocal]))
  iintro %id8 %ba8 %fr18 %st18 %⟨_, _, _, hfn18, hlocs18, hst18⟩ Htok8 Hun8 #Hinfo8
  iapply (arc_step_sl 9 arcRefShrU64Ty arcSz8 arcAl8 fr18 hst18 hfn18 hlocs18 (hns_of_argCount0 ac_argCount) ac_loc_9
    arc_refShrU64_layout arc_refShrU64_wf (by simp [arcHasLocal]))
  iintro %id9 %ba9 %fr19 %st19 %⟨_, _, _, hfn19, hlocs19, hst19⟩ Htok9 Hun9 #Hinfo9
  iapply (arc_step_sl 10 arcRefShrMyArcU64Ty arcSz8 arcAl8 fr19 hst19 hfn19 hlocs19 (hns_of_argCount0 ac_argCount) ac_loc_10
    arc_refShrMyArcU64_layout arc_refShrMyArcU64_wf (by simp [arcHasLocal]))
  iintro %id10 %ba10 %fr20 %st20 %⟨_, _, _, hfn20, hlocs20, hst20⟩ Htok10 Hun10 #Hinfo10
  -- [20] _10 := &_2
  ihave #Hlp10_20 := arc_localPlace_of_allocInfo fr20 10 id10 ba10 arcRefShrMyArcU64Ty arcSz8 arcAl8 (by rw [hfn20]; exact ac_loc_10) (hlocs20.get (by simp)) $$ Hinfo10
  ihave #Hlp2_20 := arc_localPlace_of_allocInfo fr20 2 id2 ba2 arcMyArcU64Ty arcSz8 arcAl8 (by rw [hfn20]; exact ac_loc_2) (hlocs20.get (by simp)) $$ Hinfo2
  iapply (main_step_refLocal8 (ctx := ctx) (ci := ci) (st := st20)
    arcMyArcU64Ty arcRefShrMyArcU64Ty arcMyArcU64Pointee arcRefShrMyArcU64_eq
    arcMyArcU64Pointee_layout arcMyArcU64Pointee_inhabited arc_myArcU64_layout arc_refShrMyArcU64_wf
    rfl rfl rfl rfl ac_res_refMyArc fr20 hst20 id10 ba10 id2 ba2 hpos2 hal2 hinb2 _) $$
    Hlp10_20 Hlp2_20 Hun10 Hp2 Hinb2
  iintro Hp10 Hp2 %st21 %hsr21
  obtain ⟨fr21, hst21, hfn21, hloc21⟩ := arc_sameRuntime_frame hsr21 hst20
  have hlocs21 : MainLocals fr21.locals _ := hloc21 ▸ hlocs20
  -- [21] Call _9 := MyArc<u64>::get_ref(Move _10)
  iapply (main_step_callMyArcGetRef (ctx := ctx) (ci := ci) (st := st21)
    rfl rfl rfl rfl rfl (by main_fast) (regularDirectCall_of_funId ctx) (by main_fast) ac_callee_getRef
    hfn_dom ac_loc_9 ac_loc_10 fr21 hst21 (hfn21.trans hfn20)
    id9 ba9 (hlocs21.get (by simp)) id10 ba10 (hlocs21.get (by simp))
    (stackPlace id2 ba2) aid ptr 2 γ (1 : Qp).half 42 rfl rfl hptr_pos hptr_al8 hptr_inb16 hptr_inb0 hptr_prov) $$
    Hinfo9 Hinfo10 Hun9 Hp10 Hp2 Hinb2 Hh2
  iintro Hp9 Hun10 Hp2 Hh2 %st22 %hsr22
  obtain ⟨fr22, hst22, hfn22, hloc22⟩ := arc_sameRuntime_frame hsr22 hst21
  have hlocs22 : MainLocals fr22.locals _ := hloc22 ▸ hlocs21
  -- [22] StorageDead 10 (`uninit`)
  iapply (arc_step_sd_uninit 10 arcRefShrMyArcU64Ty arcSz8 arcAl8 fr22 hst22 (hfn22.trans (hfn21.trans hfn20)) hlocs22
    (hns_of_argCount0 ac_argCount) ac_loc_10 arc_refShrMyArcU64_layout arc_refShrMyArcU64_wf id10 ba10 (by simp))
  isplitl [Htok10]; { iexact Htok10 }; isplitl [Hun10]; { iexact Hun10 }; iintro %fr23 %st23 %⟨hfn23, hlocs23, hst23⟩; simp at hlocs23
  -- [23] _8 := Copy(*_9) (`42`)
  ihave #Hlp8_23 := arc_localPlace_of_allocInfo fr23 8 id8 ba8 arcU64Ty arcSz8 arcAl8 (by rw [hfn23]; exact ac_loc_8) (hlocs23.get (by simp)) $$ Hinfo8
  ihave #Hlp9_23 := arc_localPlace_of_allocInfo fr23 9 id9 ba9 arcRefShrU64Ty arcSz8 arcAl8 (by rw [hfn23]; exact ac_loc_9) (hlocs23.get (by simp)) $$ Hinfo9
  iapply (main_step_copyDerefRefU64_arcHandle (ctx := ctx) (ci := ci) (st := st23)
    rfl rfl rfl rfl (by main_fast) main_res_u64 (by main_fast) fr23 hst23 id8 ba8 id9 ba9
    aid ptr 2 γ (1 : Qp).half 42 hptr_al8) $$ Hlp8_23 Hlp9_23 Hun8 Hp9 Hh2
  iintro Hp8 Hp9 Hh2 %st24 %hsr24
  obtain ⟨fr24, hst24, hfn24, hloc24⟩ := arc_sameRuntime_frame hsr24 hst23
  have hlocs24 : MainLocals fr24.locals _ := hloc24 ▸ hlocs23
  -- [24..26] Checked add `_4 := _5 + _8` (`42 + 42 == 84`)
  iapply (arc_step_checkedAddU64 (va := 42) (vb := 42) (by decide) (ctx := ctx) (ci := ci) (st := st24)
    rfl rfl rfl rfl rfl (by main_fast) (by main_fast) (by main_fast) (by main_fast) (by main_fast)
    (regularDirectCall_of_funId ctx) (by main_fast) ac_callee_addOv hfn_dom ac_loc_11 ac_loc_5 ac_loc_8 ac_loc_4
    fr24 hst24 (hfn24.trans hfn23)
    id11 ba11 (hlocs24.get (by simp)) hpos11 hal11 hinb11
    id5 ba5 (hlocs24.get (by simp)) id8 ba8 (hlocs24.get (by simp)) id4 ba4 (hlocs24.get (by simp))) $$
    Hinfo11 Hinfo5 Hinfo8 Hinfo4 Hun11 Hp5 Hp8 Hun4
  iintro Hp11 Hp5 Hp8 Hp4 %st27 %hsr27
  ihave Hp11 := arc_iprop_cast _ (live_place_pts X86_64 pc0.env (stackPlace id11 ba11) (.own 1) (.Tuple [.Int 84, .Bool false]) arcTupleU64BoolTy) $$ Hp11
  ihave Hp4 := arc_iprop_cast _ (live_place_pts X86_64 pc0.env (stackPlace id4 ba4) (.own 1) (.Int 84) arcU64Ty) $$ Hp4
  obtain ⟨fr27, hst27, hfn27, hloc27⟩ := arc_sameRuntime_frame hsr27 hst24
  have hlocs27 : MainLocals fr27.locals _ := hloc27 ▸ hlocs24
  -- [27..30] StorageDead 8, 5, 9, 6 (`live`)
  iapply (arc_step_sd_live 8 arcU64Ty arcSz8 arcAl8 fr27 hst27 (hfn27.trans (hfn24.trans hfn23)) hlocs27
    (hns_of_argCount0 ac_argCount) ac_loc_8 arc_u64_layout (arc_u64_wf _) id8 ba8 (.Int (Int.ofNat (42 : UInt64).toNat)) (by simp))
  isplitl [Htok8]; { iexact Htok8 }; isplitl [Hp8]; { iexact Hp8 }; iintro %fr28 %st28 %⟨hfn28, hlocs28, hst28⟩; simp at hlocs28
  iapply (arc_step_sd_live 5 arcU64Ty arcSz8 arcAl8 fr28 hst28 hfn28 hlocs28
    (hns_of_argCount0 ac_argCount) ac_loc_5 arc_u64_layout (arc_u64_wf _) id5 ba5 (.Int (Int.ofNat (42 : UInt64).toNat)) (by simp))
  isplitl [Htok5]; { iexact Htok5 }; isplitl [Hp5]; { iexact Hp5 }; iintro %fr29 %st29 %⟨hfn29, hlocs29, hst29⟩; simp at hlocs29
  iapply (arc_step_sd_live 9 arcRefShrU64Ty arcSz8 arcAl8 fr29 hst29 hfn29 hlocs29
    (hns_of_argCount0 ac_argCount) ac_loc_9 arc_refShrU64_layout arc_refShrU64_wf id9 ba9 (.Ptr (arcInnerU64Layout.dataPlace ptr).ptr) (by simp))
  isplitl [Htok9]; { iexact Htok9 }; isplitl [Hp9]; { iexact Hp9 }; iintro %fr30 %st30 %⟨hfn30, hlocs30, hst30⟩; simp at hlocs30
  iapply (arc_step_sd_live 6 arcRefShrU64Ty arcSz8 arcAl8 fr30 hst30 hfn30 hlocs30
    (hns_of_argCount0 ac_argCount) ac_loc_6 arc_refShrU64_layout arc_refShrU64_wf id6 ba6 (.Ptr (arcInnerU64Layout.dataPlace ptr).ptr) (by simp))
  isplitl [Htok6]; { iexact Htok6 }; isplitl [Hp6]; { iexact Hp6 }; iintro %fr31 %st31 %⟨hfn31, hlocs31, hst31⟩; simp at hlocs31
  clear hlocs0 hlocs11 hlocs1 hlocs4 hlocs5 hlocs6 hlocs7 hlocs8 hlocs9 hlocs10 hlocs11' hlocs12 hlocs13
  clear hlocs14 hlocs15 hlocs16 hlocs17 hlocs18 hlocs19 hlocs20 hlocs21 hlocs22 hlocs23 hlocs24 hlocs27 hlocs28 hlocs29 hlocs30
  -- [31..32] StorageLive 12 (`()`), StorageLive 13 (`MyArc<u64>`)
  iapply (arc_step_sl 12 arcUnitTy arcSz0 arcAl1 fr31 hst31 hfn31 hlocs31 (hns_of_argCount0 ac_argCount) ac_loc_12
    arc_unit_layout (arc_unit_wf _) (by simp [arcHasLocal]))
  iintro %id12 %ba12 %fr32 %st32 %⟨_, _, _, hfn32, hlocs32, hst32⟩ Htok12 Hun12 #_
  iapply (arc_step_sl 13 arcMyArcU64Ty arcSz8 arcAl8 fr32 hst32 hfn32 hlocs32 (hns_of_argCount0 ac_argCount) ac_loc_13
    arc_myArcU64_layout arc_myArcU64_wf (by simp [arcHasLocal]))
  iintro %id13 %ba13 %fr33 %st33 %⟨_, _, _, hfn33, hlocs33, hst33⟩ Htok13 Hun13 #Hinfo13
  -- [33] _13 := Move(_1)
  ihave #Hlp13_33 := arc_localPlace_of_allocInfo fr33 13 id13 ba13 arcMyArcU64Ty arcSz8 arcAl8 (by rw [hfn33]; exact ac_loc_13) (hlocs33.get (by simp)) $$ Hinfo13
  ihave #Hlp1_33 := arc_localPlace_of_allocInfo fr33 1 id1 ba1 arcMyArcU64Ty arcSz8 arcAl8 (by rw [hfn33]; exact ac_loc_1) (hlocs33.get (by simp)) $$ Hinfo1
  iapply (main_step_moveLocalMyArc (ctx := ctx) (ci := ci) (st := st33)
    rfl rfl rfl rfl (by main_fast) fr33 hst33 id13 ba13 id1 ba1 ptr hptr_inb0) $$ Hlp13_33 Hlp1_33 Hun13 Hp1
  iintro Hp13 Hp1 %st34 %hsr34
  obtain ⟨fr34, hst34, hfn34, hloc34⟩ := arc_sameRuntime_frame hsr34 hst33
  have hlocs34 : MainLocals fr34.locals _ := hloc34 ▸ hlocs33
  -- [34] Call _12 := MyArc<u64>::drop_arc(Move _13)
  iapply (main_step_callMyArcDrop (ctx := ctx) (ci := ci) (st := st34)
    rfl rfl rfl rfl rfl (by main_fast) (regularDirectCall_of_funId ctx) (by main_fast) ac_callee_drop
    hfn_dom ac_loc_12 ac_loc_13 fr34 hst34 (hfn34.trans hfn33)
    id12 ba12 (hlocs34.get (by simp)) id13 ba13 (hlocs34.get (by simp))
    aid ptr 2 γ (1 : Qp).half 42 hptr_pos hptr_al8 hptr_inb16 hptr_inb0 hptr_prov) $$
    Hinfo13 Hcache Hun12 Hp13 Hh1
  iintro Hp12 Hun13 %st35 %hsr35
  obtain ⟨fr35, hst35, hfn35, hloc35⟩ := arc_sameRuntime_frame hsr35 hst34
  have hlocs35 : MainLocals fr35.locals _ := hloc35 ▸ hlocs34
  -- [35..36] StorageDead 13 (`uninit`), StorageDead 12 (`live`)
  iapply (arc_step_sd_uninit 13 arcMyArcU64Ty arcSz8 arcAl8 fr35 hst35 (hfn35.trans (hfn34.trans hfn33)) hlocs35
    (hns_of_argCount0 ac_argCount) ac_loc_13 arc_myArcU64_layout arc_myArcU64_wf id13 ba13 (by simp))
  isplitl [Htok13]; { iexact Htok13 }; isplitl [Hun13]; { iexact Hun13 }; iintro %fr36 %st36 %⟨hfn36, hlocs36, hst36⟩; simp at hlocs36
  iapply (arc_step_sd_live 12 arcUnitTy arcSz0 arcAl1 fr36 hst36 hfn36 hlocs36
    (hns_of_argCount0 ac_argCount) ac_loc_12 arc_unit_layout (arc_unit_wf _) id12 ba12 unitValue (by simp))
  isplitl [Htok12]; { iexact Htok12 }; isplitl [Hp12]; { iexact Hp12 }; iintro %fr37 %st37 %⟨hfn37, hlocs37, hst37⟩; simp at hlocs37
  -- [37..38] StorageLive 14 (`()`), StorageLive 15 (`MyArc<u64>`)
  iapply (arc_step_sl 14 arcUnitTy arcSz0 arcAl1 fr37 hst37 hfn37 hlocs37 (hns_of_argCount0 ac_argCount) ac_loc_14
    arc_unit_layout (arc_unit_wf _) (by simp [arcHasLocal]))
  iintro %id14 %ba14 %fr38 %st38 %⟨_, _, _, hfn38, hlocs38, hst38⟩ Htok14 Hun14 #_
  iapply (arc_step_sl 15 arcMyArcU64Ty arcSz8 arcAl8 fr38 hst38 hfn38 hlocs38 (hns_of_argCount0 ac_argCount) ac_loc_15
    arc_myArcU64_layout arc_myArcU64_wf (by simp [arcHasLocal]))
  iintro %id15 %ba15 %fr39 %st39 %⟨_, _, _, hfn39, hlocs39, hst39⟩ Htok15 Hun15 #Hinfo15
  -- [39] _15 := Move(_2)
  ihave #Hlp15_39 := arc_localPlace_of_allocInfo fr39 15 id15 ba15 arcMyArcU64Ty arcSz8 arcAl8 (by rw [hfn39]; exact ac_loc_15) (hlocs39.get (by simp)) $$ Hinfo15
  ihave #Hlp2_39 := arc_localPlace_of_allocInfo fr39 2 id2 ba2 arcMyArcU64Ty arcSz8 arcAl8 (by rw [hfn39]; exact ac_loc_2) (hlocs39.get (by simp)) $$ Hinfo2
  iapply (main_step_moveLocalMyArc (ctx := ctx) (ci := ci) (st := st39)
    rfl rfl rfl rfl (by main_fast) fr39 hst39 id15 ba15 id2 ba2 ptr hptr_inb0) $$ Hlp15_39 Hlp2_39 Hun15 Hp2
  iintro Hp15 Hp2 %st40 %hsr40
  obtain ⟨fr40, hst40, hfn40, hloc40⟩ := arc_sameRuntime_frame hsr40 hst39
  have hlocs40 : MainLocals fr40.locals _ := hloc40 ▸ hlocs39
  -- [40] Call _14 := MyArc<u64>::drop_arc(Move _15)
  iapply (main_step_callMyArcDrop (ctx := ctx) (ci := ci) (st := st40)
    rfl rfl rfl rfl rfl (by main_fast) (regularDirectCall_of_funId ctx) (by main_fast) ac_callee_drop
    hfn_dom ac_loc_14 ac_loc_15 fr40 hst40 (hfn40.trans hfn39)
    id14 ba14 (hlocs40.get (by simp)) id15 ba15 (hlocs40.get (by simp))
    aid ptr 2 γ (1 : Qp).half 42 hptr_pos hptr_al8 hptr_inb16 hptr_inb0 hptr_prov) $$
    Hinfo15 Hcache Hun14 Hp15 Hh2
  iintro Hp14 Hun15 %st41 %hsr41
  obtain ⟨fr41, hst41, hfn41, hloc41⟩ := arc_sameRuntime_frame hsr41 hst40
  have hlocs41 : MainLocals fr41.locals _ := hloc41 ▸ hlocs40
  -- [41..42] StorageDead 15 (`uninit`), StorageDead 14 (`live`)
  iapply (arc_step_sd_uninit 15 arcMyArcU64Ty arcSz8 arcAl8 fr41 hst41 (hfn41.trans (hfn40.trans hfn39)) hlocs41
    (hns_of_argCount0 ac_argCount) ac_loc_15 arc_myArcU64_layout arc_myArcU64_wf id15 ba15 (by simp))
  isplitl [Htok15]; { iexact Htok15 }; isplitl [Hun15]; { iexact Hun15 }; iintro %fr42 %st42 %⟨hfn42, hlocs42, hst42⟩; simp at hlocs42
  iapply (arc_step_sd_live 14 arcUnitTy arcSz0 arcAl1 fr42 hst42 hfn42 hlocs42
    (hns_of_argCount0 ac_argCount) ac_loc_14 arc_unit_layout (arc_unit_wf _) id14 ba14 unitValue (by simp))
  isplitl [Htok14]; { iexact Htok14 }; isplitl [Hp14]; { iexact Hp14 }; iintro %fr43 %st43 %⟨hfn43, hlocs43, hst43⟩; simp at hlocs43
  -- [43] _0 := Copy(_4) (`84`)
  ihave #Hlp0_43 := arc_localPlace_of_allocInfo fr43 0 id0 ba0 arcU64Ty arcSz8 arcAl8 (by rw [hfn43]; exact ac_loc_0) (hlocs43.get (by simp)) $$ Hinfo0
  ihave #Hlp4_43 := arc_localPlace_of_allocInfo fr43 4 id4 ba4 arcU64Ty arcSz8 arcAl8 (by rw [hfn43]; exact ac_loc_4) (hlocs43.get (by simp)) $$ Hinfo4
  iapply (main_step_copyLocalU64 (v := 84) (ctx := ctx) (ci := ci) (st := st43)
    rfl rfl rfl rfl (by main_fast) fr43 hst43 id0 ba0 id4 ba4) $$ Hlp0_43 Hlp4_43 Hun0 Hp4
  iintro Hp0 Hp4 %st44 %hsr44
  ihave Hp0 := arc_iprop_cast _ (live_place_pts X86_64 pc0.env (stackPlace id0 ba0) (.own 1) (.Int 84) arcU64Ty) $$ Hp0
  obtain ⟨fr44, hst44, hfn44, hloc44⟩ := arc_sameRuntime_frame hsr44 hst43
  have hlocs44 : MainLocals fr44.locals _ := hloc44 ▸ hlocs43
  -- [44..46] StorageDead 4, 2, 1 (`live`)
  iapply (arc_step_sd_live 4 arcU64Ty arcSz8 arcAl8 fr44 hst44 (hfn44.trans hfn43) hlocs44
    (hns_of_argCount0 ac_argCount) ac_loc_4 arc_u64_layout (arc_u64_wf _) id4 ba4 (.Int 84) (by simp))
  isplitl [Htok4]; { iexact Htok4 }; isplitl [Hp4]; { iexact Hp4 }; iintro %fr45 %st45 %⟨hfn45, hlocs45, hst45⟩; simp at hlocs45
  iapply (arc_step_sd_live 2 arcMyArcU64Ty arcSz8 arcAl8 fr45 hst45 hfn45 hlocs45
    (hns_of_argCount0 ac_argCount) ac_loc_2 arc_myArcU64_layout arc_myArcU64_wf id2 ba2 (.Tuple [.Ptr (ptr.widen none)]) (by simp))
  isplitl [Htok2]; { iexact Htok2 }; isplitl [Hp2]; { iexact Hp2 }; iintro %fr46 %st46 %⟨hfn46, hlocs46, hst46⟩; simp at hlocs46
  iapply (arc_step_sd_live 1 arcMyArcU64Ty arcSz8 arcAl8 fr46 hst46 hfn46 hlocs46
    (hns_of_argCount0 ac_argCount) ac_loc_1 arc_myArcU64_layout arc_myArcU64_wf id1 ba1 (.Tuple [.Ptr (ptr.widen none)]) (by simp))
  isplitl [Htok1]; { iexact Htok1 }; isplitl [Hp1]; { iexact Hp1 }; iintro %fr47 %st47 %⟨_, hlocs47, hst47⟩; simp at hlocs47
  -- [47] Return (`rv == .Int 84`, deallocating remaining overflow temporary `_11`)
  have hperm47 : List.Perm fr47.locals.entries
      ((ctx.mfn.ret, ⟨ba0, some (id0, ())⟩) :: [(⟨mkName 11⟩, ⟨ba11, some (id11, ())⟩)]) := by
    rw [show ctx.mfn.ret = ⟨mkName 0⟩ from ac_ret]
    exact hlocs47.perm.trans (List.Perm.swap _ _ [])
  iapply (last_return_entry fr47 (by rw [hst47]; simp)
    ⟨ba0, some (id0, ())⟩ (.Int 84) id0 arcSz8 arcAl8
    [(⟨mkName 11⟩, ⟨ba11, some (id11, ())⟩)] hperm47 rfl
    (by rw [hret_ty_eq]; exact arc_u64_layout) (by rw [hret_ty_eq]; exact arc_u64_wf _)
    (by rw [hret_ty_eq]; exact arc_u64_noSafePtrs))
  isplitl [Htok0]; { iexact Htok0 }
  isplitl [Hp0]; { dsimp only [stackPlace]; rw [hret_ty_eq]; iexact Hp0 }
  isplitl [Htok11 Hp11]
  · dsimp only [listSep]
    isplitl [Htok11 Hp11]
    · iunfold live_local_slot_res; iexists id11, arcSz16, arcAl8, arcTupleU64BoolTy
      isplitr; { ipureintro; exact ⟨ac_loc_11, arc_tupleU64Bool_layout, rfl⟩ }
      isplitl [Htok11]; { iexact Htok11 }
      iapply (live_place_pts_to_uninit pc0.env _ (.own 1) (.Tuple [.Int 84, .Bool false]) arcTupleU64BoolTy)
      dsimp only [stackPlace]; iexact Hp11
    itrivial
  isplitl [Htok]; { iexact Htok }
  ipureintro; rfl

end ArcClientProof

/-! ## Section 3: Structured LLBC AST Verification of `main()` (`FD[2]`) & Closed `X86_64` Adequacy -/

section MainAndClosedAdequacy

private theorem perm_move3_to_front {α : Type} (a b c : α) :
    List.Perm [a, b, c] [c, a, b] :=
  (List.Perm.cons a (List.Perm.swap c b [])).trans (List.Perm.swap c a [b])

/-- Structured LLBC AST verification (`LAstWP` / `AstTactics`, zero raw CFG BB stepping) of
    `main()` (`FD[2]`, `arc.rs:91-102`):
    - allocates & shares `c1 = MyCell::new(0)` in `NaInvPoolName`, proving `cell_alias_test(&c1, &c1) == 20`;
    - allocates & shares disjoint `ca = MyCell::new(0)` and `cb = MyCell::new(0)`, proving `cell_alias_test(&ca, &cb) == 10`;
    - calls `arc_client() == 84`;
    - computes `total = 20 + 10 + 84 == 114` with overflow checks and prints `"114\n"` via `minirust_print(total)`. -/
theorem main_lfn_spec {hlc : HasLC} {GF : BundledGFunctors}
    [InvGS_gen hlc GF] [BasicMemGS X86_64 GF] [OutputGS GF]
    [ThreadStatusGS GF] [ParLockGS GF] [LLBCBaseGS GF]
    [CellLibGS GF] [ArcLibGS GF]
    (pc : ProgCtx X86_64)
    (hpc : pc.env.prog = arcMonoProg)
    (hbdl : pc.bundle = arcProgBundle)
    (TermPost : TerminationInfo → IProp GF)
    (hfn_dom : ∀ fnName func, pc.env.prog.functions.get fnName = some func →
      ∃ fnPtr : MrThinPtr, FnPtrDomValid pc.env fnName fnPtr) :
    ⊢@{IProp GF} lfn_spec pc TermPost mainMfn (mainSpec (GF := GF) pc.env) := by
  rcases pc with ⟨bundle, env, ov, ptw, oe, ncs⟩; dsimp only at hpc hbdl
  rcases env with ⟨prog, g_ptrs, f_ptrs, v_ptrs, out, err⟩; dsimp only at hpc; subst hpc hbdl
  let pc0 : ProgCtx X86_64 :=
    { bundle := arcProgBundle
      env := { prog := arcMonoProg, global_ptrs := g_ptrs, fn_ptrs := f_ptrs, vtable_ptrs := v_ptrs, stdout := out, stderr := err }
      oracleValid := ov, polyTysWf := ptw, oracleExact := oe, noCycleStubs := ncs }
  change ⊢@{IProp GF} lfn_spec pc0 TermPost mainMfn (mainSpec (GF := GF) pc0.env)
  let κ : InstCtx X86_64 GF pc0 SemCtx.empty := InstCtx.empty
  let ctx : AstFunCtx X86_64 GF pc0 SemCtx.empty :=
    AstFunCtx.mk κ arcProgTbl arcCrate 8 mainFd mainSb mainPf mainMfn
      arc_widePtrWf main_hsb main_lowered main_inst
  apply (lfn_spec_of_AstFun ctx)
  apply (lfn_wp_of_AstFun_0arg_emp ctx main_argCount TermPost _)
  ast_unfold_body
  intro ci ret_ptr fr0 st0
  dsimp only [mainSpec]
  iintro %⟨hst0, hfn0, _, _, hent0, hsort0⟩ ⟨_, #Hcache, Hout, Herr⟩ Hret Htok
  have hret_ty_eq : ci.callee_ret_ty = arcUnitTy := by
    have h := ci.hret_ty
    change mainMfn.locals.get mainMfn.ret = some ci.callee_ret_ty at h
    rw [main_ret, main_loc_0] at h
    exact (Option.some.inj h).symm
  irevert Hret; rw [hret_ty_eq]; iintro Hret; iunfold live_frame_ret_pts at Hret
  icases Hret with ⟨%id0, %sz0, %al0, %⟨_, hprov0, _, _, hlay0, _⟩, Htok0, Hun0⟩
  rw [arc_unit_layout] at hlay0; rcases LayoutStrategy.Sized.inj (Option.some.inj hlay0.symm) with ⟨rfl, rfl⟩
  rcases ret_ptr with ⟨ba0, prov0⟩; dsimp only at hprov0; subst hprov0
  irevert Hun0; rw [arc_stackPlace_widen_eq]; iintro Hun0
  icases stackSlotTok_extract_info id0 .Stack ba0 arcSz0 arcAl1 $$ Htok0 with ⟨Htok0, #Hinfo0⟩
  have hlocs0 : MainLocals fr0.locals [(⟨mkName 0⟩, ⟨ba0, some (id0, ())⟩)] :=
    MainLocals.of_perm_sorted hsort0 (by rw [hent0, show ctx.mfn.ret = ⟨mkName 0⟩ from main_ret])
  -- Allocate thread-local `NaInvPoolName` (`na_own pool ⊤`) for `!Sync` `MyCell<u64>` sharing
  iapply last_fupd
  imod (NonAtomicInvariant.alloc (GF := GF)) with ⟨%pool, Hpool⟩
  imodintro
  -- [0] StorageLive 0
  iapply (last_storageLive_skip (ctx := ctx) (st := st0) (loc := 0) rfl); iintro %st1 %hst1
  have hst1_th : st1.th = { stack := (ci.callers ++ [ci.caller_fr]) ++ [fr0], state := .Enabled, unwind_payloads := ci.up } := by
    rw [hst1]; exact hst0
  -- [1..2] StorageLive 19, 21 (`(u64, bool)` overflow temporaries)
  iapply (arc_step_sl 19 arcTupleU64BoolTy arcSz16 arcAl8 fr0 hst1_th hfn0 hlocs0 (hns_of_argCount0 main_argCount) main_loc_19
    arc_tupleU64Bool_layout (arc_tupleU64Bool_wf _) (by simp [arcHasLocal]))
  iintro %id19 %ba19 %fr19 %st2 %⟨hpos19, hal19, hinb19, hfn19, hlocs19, hst2⟩ Htok19 Hun19 #Hinfo19
  iapply (arc_step_sl 21 arcTupleU64BoolTy arcSz16 arcAl8 fr19 hst2 hfn19 hlocs19 (hns_of_argCount0 main_argCount) main_loc_21
    arc_tupleU64Bool_layout (arc_tupleU64Bool_wf _) (by simp [arcHasLocal]))
  iintro %id21 %ba21 %fr21 %st3 %⟨hpos21, hal21, hinb21, hfn21, hlocs21, hst3⟩ Htok21 Hun21 #Hinfo21
  -- [3] StorageLive 1 (`c1 : MyCell<u64>`)
  iapply (arc_step_sl 1 arcMyCellU64Ty arcSz8 arcAl8 fr21 hst3 hfn21 hlocs21 (hns_of_argCount0 main_argCount) main_loc_1
    arc_myCellU64_layout arc_myCellU64_wf (by simp [arcHasLocal]))
  iintro %id1 %ba1 %fr1 %st4 %⟨hpos1, hal1, hinb1, hfn1, hlocs1, hst4⟩ Htok1 Hun1 #Hinfo1
  ihave #Hinb1 := main_stackPlace_inbounds8 id1 ba1 arcAl8 $$ Hinfo1
  -- [4] Call _1 := MyCell<u64>::new(0u64) + share `c1` into `cellShr`
  iapply (main_step_call1ConstU64 (cVal := 0) (ctx := ctx) (ci := ci) (st := st4)
    myCellNewU64Name myCellNewU64Mfn arcMyCellU64Ty myCellNew_get myCellNew_cc myCellNew_ret myCellNew_args myCellNew_arg1 myCellNew_abi
    arc_myCellU64_wf arc_myCellU64_noSafePtrs (myCellNewU64Spec 0)
    (myCellNewU64_lfn_spec pc0 rfl rfl TermPost hfn_dom 0)
    rfl rfl rfl rfl rfl (by main_fast) (regularDirectCall_of_funId ctx) (by main_fast) main_callee_cellNew main_res_u64
    hfn_dom main_loc_1 fr1 hst4 id1 ba1 (hlocs1.get (by simp))) $$ Hun1 []
  · iunfold myCellNewU64Spec; ipureintro; rfl
  iintro %rv1 Hpost_c1 Hp1 %st5 %hsr5
  iunfold myCellNewU64Spec at Hpost_c1; icases Hpost_c1 with %hrv1; subst hrv1
  iapply last_fupd
  imod (cell_alloc_share_emp (E := ⊤) pool arcCell1N pc0.env (stackPlace id1 ba1) arcMyCellU64Ty (arcMyCellU64Val 0))
    $$ Hp1 with ⟨%γc1, Hshr_c1, Hval_c1⟩
  imodintro
  obtain ⟨fr5, hst5, hfn5, hloc5⟩ := arc_sameRuntime_frame hsr5 hst4
  have hlocs5 : MainLocals fr5.locals _ := hloc5 ▸ hlocs1
  -- [5..7] StorageLive 2 (`same : u64`), 3 (`&MyCell<u64>`), 4 (`&MyCell<u64>`)
  iapply (arc_step_sl 2 arcU64Ty arcSz8 arcAl8 fr5 hst5 (hfn5.trans hfn1) hlocs5 (hns_of_argCount0 main_argCount) main_loc_2
    arc_u64_layout (arc_u64_wf _) (by simp [arcHasLocal]))
  iintro %id2 %ba2 %fr6 %st6 %⟨_, _, _, hfn6, hlocs6, hst6⟩ Htok2 Hun2 #Hinfo2
  iapply (arc_step_sl 3 arcRefShrMyCellU64Ty arcSz8 arcAl8 fr6 hst6 hfn6 hlocs6 (hns_of_argCount0 main_argCount) main_loc_3
    arc_refShrMyCellU64_layout arc_refShrMyCellU64_wf (by simp [arcHasLocal]))
  iintro %id3 %ba3 %fr7 %st7 %⟨_, _, _, hfn7, hlocs7, hst7⟩ Htok3 Hun3 #Hinfo3
  iapply (arc_step_sl 4 arcRefShrMyCellU64Ty arcSz8 arcAl8 fr7 hst7 hfn7 hlocs7 (hns_of_argCount0 main_argCount) main_loc_4
    arc_refShrMyCellU64_layout arc_refShrMyCellU64_wf (by simp [arcHasLocal]))
  iintro %id4 %ba4 %fr8 %st8 %⟨_, _, _, hfn8, hlocs8, hst8⟩ Htok4 Hun4 #Hinfo4
  -- [8] _4 := &_1
  ihave #Hlp4_8 := arc_localPlace_of_allocInfo fr8 4 id4 ba4 arcRefShrMyCellU64Ty arcSz8 arcAl8 (by rw [hfn8]; exact main_loc_4) (hlocs8.get (by simp)) $$ Hinfo4
  ihave #Hlp1_8 := arc_localPlace_of_allocInfo fr8 1 id1 ba1 arcMyCellU64Ty arcSz8 arcAl8 (by rw [hfn8]; exact main_loc_1) (hlocs8.get (by simp)) $$ Hinfo1
  iapply (main_step_refLocalMyCell_cellShr (ctx := ctx) (ci := ci) (st := st8)
    rfl rfl rfl rfl main_res_refMyCell fr8 hst8 id4 ba4 id1 ba1 hpos1 hal1 hinb1
    pool ⊤ arcCell1N (@CoPset.subseteq_top _) γc1 1 (arcMyCellU64Val 0)) $$
    Hlp4_8 Hlp1_8 Hun4 Hshr_c1 Hval_c1 Hpool Hinb1
  iintro Hp4 Hshr_c1 Hval_c1 Hpool %st9 %hsr9
  obtain ⟨fr9, hst9, hfn9, hloc9⟩ := arc_sameRuntime_frame hsr9 hst8
  have hlocs9 : MainLocals fr9.locals _ := hloc9 ▸ hlocs8
  -- [9] _3 := &(*_4)
  ihave #Hlp3_9 := arc_localPlace_of_allocInfo fr9 3 id3 ba3 arcRefShrMyCellU64Ty arcSz8 arcAl8 (by rw [hfn9, hfn8]; exact main_loc_3) (hlocs9.get (by simp)) $$ Hinfo3
  ihave #Hlp4_9 := arc_localPlace_of_allocInfo fr9 4 id4 ba4 arcRefShrMyCellU64Ty arcSz8 arcAl8 (by rw [hfn9, hfn8]; exact main_loc_4) (hlocs9.get (by simp)) $$ Hinfo4
  iapply (arc_step_refDerefMyCell (ctx := ctx) (ci := ci) (st := st9)
    rfl rfl rfl rfl (by main_fast) main_res_myCellPo main_res_refMyCell fr9 hst9 id3 ba3 id4 ba4
    pool ⊤ arcCell1N (@CoPset.subseteq_top _) (stackPlace id1 ba1) γc1 1 (arcMyCellU64Val 0)
    rfl rfl hpos1 hal1 hinb1) $$ Hlp3_9 Hlp4_9 Hun3 Hp4 Hshr_c1 Hval_c1 Hpool Hinb1
  iintro Hp3 Hp4 Hshr_c1 Hval_c1 Hpool %st10 %hsr10
  obtain ⟨fr10, hst10, hfn10, hloc10⟩ := arc_sameRuntime_frame hsr10 hst9
  have hlocs10 : MainLocals fr10.locals _ := hloc10 ▸ hlocs9
  -- [10..11] StorageLive 5, 6 (`&MyCell<u64>`)
  iapply (arc_step_sl 5 arcRefShrMyCellU64Ty arcSz8 arcAl8 fr10 hst10 (hfn10.trans (hfn9.trans hfn8)) hlocs10 (hns_of_argCount0 main_argCount) main_loc_5
    arc_refShrMyCellU64_layout arc_refShrMyCellU64_wf (by simp [arcHasLocal]))
  iintro %id5 %ba5 %fr11 %st11 %⟨_, _, _, hfn11, hlocs11, hst11⟩ Htok5 Hun5 #Hinfo5
  iapply (arc_step_sl 6 arcRefShrMyCellU64Ty arcSz8 arcAl8 fr11 hst11 hfn11 hlocs11 (hns_of_argCount0 main_argCount) main_loc_6
    arc_refShrMyCellU64_layout arc_refShrMyCellU64_wf (by simp [arcHasLocal]))
  iintro %id6 %ba6 %fr12 %st12 %⟨_, _, _, hfn12, hlocs12, hst12⟩ Htok6 Hun6 #Hinfo6
  -- [12] _6 := &_1
  ihave #Hlp6_12 := arc_localPlace_of_allocInfo fr12 6 id6 ba6 arcRefShrMyCellU64Ty arcSz8 arcAl8 (by rw [hfn12]; exact main_loc_6) (hlocs12.get (by simp)) $$ Hinfo6
  ihave #Hlp1_12 := arc_localPlace_of_allocInfo fr12 1 id1 ba1 arcMyCellU64Ty arcSz8 arcAl8 (by rw [hfn12]; exact main_loc_1) (hlocs12.get (by simp)) $$ Hinfo1
  iapply (main_step_refLocalMyCell_cellShr (ctx := ctx) (ci := ci) (st := st12)
    rfl rfl rfl rfl main_res_refMyCell fr12 hst12 id6 ba6 id1 ba1 hpos1 hal1 hinb1
    pool ⊤ arcCell1N (@CoPset.subseteq_top _) γc1 1 (arcMyCellU64Val 0)) $$
    Hlp6_12 Hlp1_12 Hun6 Hshr_c1 Hval_c1 Hpool Hinb1
  iintro Hp6 Hshr_c1 Hval_c1 Hpool %st13 %hsr13
  obtain ⟨fr13, hst13, hfn13, hloc13⟩ := arc_sameRuntime_frame hsr13 hst12
  have hlocs13 : MainLocals fr13.locals _ := hloc13 ▸ hlocs12
  -- [13] _5 := &(*_6)
  ihave #Hlp5_13 := arc_localPlace_of_allocInfo fr13 5 id5 ba5 arcRefShrMyCellU64Ty arcSz8 arcAl8 (by rw [hfn13, hfn12]; exact main_loc_5) (hlocs13.get (by simp)) $$ Hinfo5
  ihave #Hlp6_13 := arc_localPlace_of_allocInfo fr13 6 id6 ba6 arcRefShrMyCellU64Ty arcSz8 arcAl8 (by rw [hfn13, hfn12]; exact main_loc_6) (hlocs13.get (by simp)) $$ Hinfo6
  iapply (arc_step_refDerefMyCell (ctx := ctx) (ci := ci) (st := st13)
    rfl rfl rfl rfl (by main_fast) main_res_myCellPo main_res_refMyCell fr13 hst13 id5 ba5 id6 ba6
    pool ⊤ arcCell1N (@CoPset.subseteq_top _) (stackPlace id1 ba1) γc1 1 (arcMyCellU64Val 0)
    rfl rfl hpos1 hal1 hinb1) $$ Hlp5_13 Hlp6_13 Hun5 Hp6 Hshr_c1 Hval_c1 Hpool Hinb1
  iintro Hp5 Hp6 Hshr_c1 Hval_c1 Hpool %st14 %hsr14
  obtain ⟨fr14, hst14, hfn14, hloc14⟩ := arc_sameRuntime_frame hsr14 hst13
  have hlocs14 : MainLocals fr14.locals _ := hloc14 ▸ hlocs13
  -- [14] Call _2 := cell_alias_test(Move _3, Move _5) (`same == 20`!)
  iapply (main_step_callCellAliasSame (ctx := ctx) (ci := ci) (st := st14)
    rfl rfl rfl rfl rfl (by main_fast) (regularDirectCall_of_funId ctx) (by main_fast) main_callee_aliasTest
    hfn_dom main_loc_2 main_loc_3 main_loc_5 fr14 hst14 (hfn14.trans (hfn13.trans hfn12))
    id2 ba2 (hlocs14.get (by simp)) id3 ba3 (hlocs14.get (by simp)) id5 ba5 (hlocs14.get (by simp))
    pool ⊤ arcCell1N (@CoPset.subseteq_top _) (stackPlace id1 ba1) γc1 1 0
    rfl rfl hpos1 hal1 hinb1) $$
    Hinfo3 Hinfo5 Hun2 Hp3 Hp5 Hshr_c1 Hval_c1 Hpool Hinb1
  iintro Hp2 Hun3 Hun5 Hshr_c1 Hval_c1 Hpool %st15 %hsr15
  obtain ⟨fr15, hst15, hfn15, hloc15⟩ := arc_sameRuntime_frame hsr15 hst14
  have hlocs15 : MainLocals fr15.locals _ := hloc15 ▸ hlocs14
  -- [15..18] StorageDead 5, 3 (`uninit`), 6, 4 (`live`)
  iapply (arc_step_sd_uninit 5 arcRefShrMyCellU64Ty arcSz8 arcAl8 fr15 hst15
    (hfn15.trans (hfn14.trans (hfn13.trans hfn12))) hlocs15
    (hns_of_argCount0 main_argCount) main_loc_5 arc_refShrMyCellU64_layout arc_refShrMyCellU64_wf id5 ba5 (by simp))
  isplitl [Htok5]; { iexact Htok5 }; isplitl [Hun5]; { iexact Hun5 }; iintro %fr16 %st16 %⟨hfn16, hlocs16, hst16⟩; simp at hlocs16
  iapply (arc_step_sd_uninit 3 arcRefShrMyCellU64Ty arcSz8 arcAl8 fr16 hst16 hfn16 hlocs16
    (hns_of_argCount0 main_argCount) main_loc_3 arc_refShrMyCellU64_layout arc_refShrMyCellU64_wf id3 ba3 (by simp))
  isplitl [Htok3]; { iexact Htok3 }; isplitl [Hun3]; { iexact Hun3 }; iintro %fr17 %st17 %⟨hfn17, hlocs17, hst17⟩; simp at hlocs17
  iapply (arc_step_sd_live 6 arcRefShrMyCellU64Ty arcSz8 arcAl8 fr17 hst17 hfn17 hlocs17
    (hns_of_argCount0 main_argCount) main_loc_6 arc_refShrMyCellU64_layout arc_refShrMyCellU64_wf id6 ba6 (.Ptr (stackPlace id1 ba1).ptr) (by simp))
  isplitl [Htok6]; { iexact Htok6 }; isplitl [Hp6]; { iexact Hp6 }; iintro %fr18 %st18 %⟨hfn18, hlocs18, hst18⟩; simp at hlocs18
  iapply (arc_step_sd_live 4 arcRefShrMyCellU64Ty arcSz8 arcAl8 fr18 hst18 hfn18 hlocs18
    (hns_of_argCount0 main_argCount) main_loc_4 arc_refShrMyCellU64_layout arc_refShrMyCellU64_wf id4 ba4 (.Ptr (stackPlace id1 ba1).ptr) (by simp))
  isplitl [Htok4]; { iexact Htok4 }; isplitl [Hp4]; { iexact Hp4 }; iintro %fr19' %st19 %⟨hfn19', hlocs19', hst19⟩; simp at hlocs19'
  clear hlocs0 hlocs19 hlocs21 hlocs1 hlocs5 hlocs6 hlocs7 hlocs8 hlocs9 hlocs10 hlocs11 hlocs12 hlocs13 hlocs14 hlocs15 hlocs16 hlocs17 hlocs18
  -- [19..20] StorageLive 7 (`ca : MyCell<u64>`), Call _7 := MyCell<u64>::new(0u64) + share `ca`
  iapply (arc_step_sl 7 arcMyCellU64Ty arcSz8 arcAl8 fr19' hst19 hfn19' hlocs19' (hns_of_argCount0 main_argCount) main_loc_7
    arc_myCellU64_layout arc_myCellU64_wf (by simp [arcHasLocal]))
  iintro %id7 %ba7 %fr20 %st20 %⟨hpos7, hal7, hinb7, hfn20, hlocs20, hst20⟩ Htok7 Hun7 #Hinfo7
  ihave #Hinb7 := main_stackPlace_inbounds8 id7 ba7 arcAl8 $$ Hinfo7
  iapply (main_step_call1ConstU64 (cVal := 0) (ctx := ctx) (ci := ci) (st := st20)
    myCellNewU64Name myCellNewU64Mfn arcMyCellU64Ty myCellNew_get myCellNew_cc myCellNew_ret myCellNew_args myCellNew_arg1 myCellNew_abi
    arc_myCellU64_wf arc_myCellU64_noSafePtrs (myCellNewU64Spec 0)
    (myCellNewU64_lfn_spec pc0 rfl rfl TermPost hfn_dom 0)
    rfl rfl rfl rfl rfl (by main_fast) (regularDirectCall_of_funId ctx) (by main_fast) main_callee_cellNew main_res_u64
    hfn_dom main_loc_7 fr20 hst20 id7 ba7 (hlocs20.get (by simp))) $$ Hun7 []
  · iunfold myCellNewU64Spec; ipureintro; rfl
  iintro %rv7 Hpost_ca Hp7 %st21' %hsr21'
  iunfold myCellNewU64Spec at Hpost_ca; icases Hpost_ca with %hrv7; subst hrv7
  iapply last_fupd
  imod (cell_alloc_share_emp (E := ⊤) pool arcCellAN pc0.env (stackPlace id7 ba7) arcMyCellU64Ty (arcMyCellU64Val 0))
    $$ Hp7 with ⟨%γca, Hshr_ca, Hval_ca⟩
  imodintro
  obtain ⟨fr21', hst21', hfn21', hloc21'⟩ := arc_sameRuntime_frame hsr21' hst20
  have hlocs21' : MainLocals fr21'.locals _ := hloc21' ▸ hlocs20
  -- [21..22] StorageLive 8 (`cb : MyCell<u64>`), Call _8 := MyCell<u64>::new(0u64) + share `cb`
  iapply (arc_step_sl 8 arcMyCellU64Ty arcSz8 arcAl8 fr21' hst21' (hfn21'.trans hfn20) hlocs21' (hns_of_argCount0 main_argCount) main_loc_8
    arc_myCellU64_layout arc_myCellU64_wf (by simp [arcHasLocal]))
  iintro %id8 %ba8 %fr22 %st22 %⟨hpos8, hal8, hinb8, hfn22, hlocs22, hst22⟩ Htok8 Hun8 #Hinfo8
  ihave #Hinb8 := main_stackPlace_inbounds8 id8 ba8 arcAl8 $$ Hinfo8
  iapply (main_step_call1ConstU64 (cVal := 0) (ctx := ctx) (ci := ci) (st := st22)
    myCellNewU64Name myCellNewU64Mfn arcMyCellU64Ty myCellNew_get myCellNew_cc myCellNew_ret myCellNew_args myCellNew_arg1 myCellNew_abi
    arc_myCellU64_wf arc_myCellU64_noSafePtrs (myCellNewU64Spec 0)
    (myCellNewU64_lfn_spec pc0 rfl rfl TermPost hfn_dom 0)
    rfl rfl rfl rfl rfl (by main_fast) (regularDirectCall_of_funId ctx) (by main_fast) main_callee_cellNew main_res_u64
    hfn_dom main_loc_8 fr22 hst22 id8 ba8 (hlocs22.get (by simp))) $$ Hun8 []
  · iunfold myCellNewU64Spec; ipureintro; rfl
  iintro %rv8 Hpost_cb Hp8 %st23 %hsr23
  iunfold myCellNewU64Spec at Hpost_cb; icases Hpost_cb with %hrv8; subst hrv8
  iapply last_fupd
  imod (cell_alloc_share_emp (E := ⊤) pool arcCellBN pc0.env (stackPlace id8 ba8) arcMyCellU64Ty (arcMyCellU64Val 0))
    $$ Hp8 with ⟨%γcb, Hshr_cb, Hval_cb⟩
  imodintro
  obtain ⟨fr23, hst23, hfn23, hloc23⟩ := arc_sameRuntime_frame hsr23 hst22
  have hlocs23 : MainLocals fr23.locals _ := hloc23 ▸ hlocs22
  -- [23..25] StorageLive 9 (`diff : u64`), 10, 11 (`&MyCell<u64>`)
  iapply (arc_step_sl 9 arcU64Ty arcSz8 arcAl8 fr23 hst23 (hfn23.trans hfn22) hlocs23 (hns_of_argCount0 main_argCount) main_loc_9
    arc_u64_layout (arc_u64_wf _) (by simp [arcHasLocal]))
  iintro %id9 %ba9 %fr24 %st24 %⟨_, _, _, hfn24, hlocs24, hst24⟩ Htok9 Hun9 #Hinfo9
  iapply (arc_step_sl 10 arcRefShrMyCellU64Ty arcSz8 arcAl8 fr24 hst24 hfn24 hlocs24 (hns_of_argCount0 main_argCount) main_loc_10
    arc_refShrMyCellU64_layout arc_refShrMyCellU64_wf (by simp [arcHasLocal]))
  iintro %id10 %ba10 %fr25 %st25 %⟨_, _, _, hfn25, hlocs25, hst25⟩ Htok10 Hun10 #Hinfo10
  iapply (arc_step_sl 11 arcRefShrMyCellU64Ty arcSz8 arcAl8 fr25 hst25 hfn25 hlocs25 (hns_of_argCount0 main_argCount) main_loc_11
    arc_refShrMyCellU64_layout arc_refShrMyCellU64_wf (by simp [arcHasLocal]))
  iintro %id11 %ba11 %fr26 %st26 %⟨_, _, _, hfn26, hlocs26, hst26⟩ Htok11 Hun11 #Hinfo11
  -- [26..27] _11 := &_7; _10 := &(*_11)
  ihave #Hlp11_26 := arc_localPlace_of_allocInfo fr26 11 id11 ba11 arcRefShrMyCellU64Ty arcSz8 arcAl8 (by rw [hfn26]; exact main_loc_11) (hlocs26.get (by simp)) $$ Hinfo11
  ihave #Hlp7_26 := arc_localPlace_of_allocInfo fr26 7 id7 ba7 arcMyCellU64Ty arcSz8 arcAl8 (by rw [hfn26]; exact main_loc_7) (hlocs26.get (by simp)) $$ Hinfo7
  iapply (main_step_refLocalMyCell_cellShr (ctx := ctx) (ci := ci) (st := st26)
    rfl rfl rfl rfl main_res_refMyCell fr26 hst26 id11 ba11 id7 ba7 hpos7 hal7 hinb7
    pool ⊤ arcCellAN (@CoPset.subseteq_top _) γca 1 (arcMyCellU64Val 0)) $$
    Hlp11_26 Hlp7_26 Hun11 Hshr_ca Hval_ca Hpool Hinb7
  iintro Hp11 Hshr_ca Hval_ca Hpool %st27 %hsr27
  obtain ⟨fr27, hst27, hfn27, hloc27⟩ := arc_sameRuntime_frame hsr27 hst26
  have hlocs27 : MainLocals fr27.locals _ := hloc27 ▸ hlocs26
  ihave #Hlp10_27 := arc_localPlace_of_allocInfo fr27 10 id10 ba10 arcRefShrMyCellU64Ty arcSz8 arcAl8 (by rw [hfn27, hfn26]; exact main_loc_10) (hlocs27.get (by simp)) $$ Hinfo10
  ihave #Hlp11_27 := arc_localPlace_of_allocInfo fr27 11 id11 ba11 arcRefShrMyCellU64Ty arcSz8 arcAl8 (by rw [hfn27, hfn26]; exact main_loc_11) (hlocs27.get (by simp)) $$ Hinfo11
  iapply (arc_step_refDerefMyCell (ctx := ctx) (ci := ci) (st := st27)
    rfl rfl rfl rfl (by main_fast) main_res_myCellPo main_res_refMyCell fr27 hst27 id10 ba10 id11 ba11
    pool ⊤ arcCellAN (@CoPset.subseteq_top _) (stackPlace id7 ba7) γca 1 (arcMyCellU64Val 0)
    rfl rfl hpos7 hal7 hinb7) $$ Hlp10_27 Hlp11_27 Hun10 Hp11 Hshr_ca Hval_ca Hpool Hinb7
  iintro Hp10 Hp11 Hshr_ca Hval_ca Hpool %st28 %hsr28
  obtain ⟨fr28, hst28, hfn28, hloc28⟩ := arc_sameRuntime_frame hsr28 hst27
  have hlocs28 : MainLocals fr28.locals _ := hloc28 ▸ hlocs27
  -- [28..31] StorageLive 12, 13; _13 := &_8; _12 := &(*_13)
  iapply (arc_step_sl 12 arcRefShrMyCellU64Ty arcSz8 arcAl8 fr28 hst28 (hfn28.trans (hfn27.trans hfn26)) hlocs28 (hns_of_argCount0 main_argCount) main_loc_12
    arc_refShrMyCellU64_layout arc_refShrMyCellU64_wf (by simp [arcHasLocal]))
  iintro %id12 %ba12 %fr29 %st29 %⟨_, _, _, hfn29, hlocs29, hst29⟩ Htok12 Hun12 #Hinfo12
  iapply (arc_step_sl 13 arcRefShrMyCellU64Ty arcSz8 arcAl8 fr29 hst29 hfn29 hlocs29 (hns_of_argCount0 main_argCount) main_loc_13
    arc_refShrMyCellU64_layout arc_refShrMyCellU64_wf (by simp [arcHasLocal]))
  iintro %id13 %ba13 %fr30 %st30 %⟨_, _, _, hfn30, hlocs30, hst30⟩ Htok13 Hun13 #Hinfo13
  ihave #Hlp13_30 := arc_localPlace_of_allocInfo fr30 13 id13 ba13 arcRefShrMyCellU64Ty arcSz8 arcAl8 (by rw [hfn30]; exact main_loc_13) (hlocs30.get (by simp)) $$ Hinfo13
  ihave #Hlp8_30 := arc_localPlace_of_allocInfo fr30 8 id8 ba8 arcMyCellU64Ty arcSz8 arcAl8 (by rw [hfn30]; exact main_loc_8) (hlocs30.get (by simp)) $$ Hinfo8
  iapply (main_step_refLocalMyCell_cellShr (ctx := ctx) (ci := ci) (st := st30)
    rfl rfl rfl rfl main_res_refMyCell fr30 hst30 id13 ba13 id8 ba8 hpos8 hal8 hinb8
    pool ⊤ arcCellBN (@CoPset.subseteq_top _) γcb 1 (arcMyCellU64Val 0)) $$
    Hlp13_30 Hlp8_30 Hun13 Hshr_cb Hval_cb Hpool Hinb8
  iintro Hp13 Hshr_cb Hval_cb Hpool %st31 %hsr31
  obtain ⟨fr31, hst31, hfn31, hloc31⟩ := arc_sameRuntime_frame hsr31 hst30
  have hlocs31 : MainLocals fr31.locals _ := hloc31 ▸ hlocs30
  ihave #Hlp12_31 := arc_localPlace_of_allocInfo fr31 12 id12 ba12 arcRefShrMyCellU64Ty arcSz8 arcAl8 (by rw [hfn31, hfn30]; exact main_loc_12) (hlocs31.get (by simp)) $$ Hinfo12
  ihave #Hlp13_31 := arc_localPlace_of_allocInfo fr31 13 id13 ba13 arcRefShrMyCellU64Ty arcSz8 arcAl8 (by rw [hfn31, hfn30]; exact main_loc_13) (hlocs31.get (by simp)) $$ Hinfo13
  iapply (arc_step_refDerefMyCell (ctx := ctx) (ci := ci) (st := st31)
    rfl rfl rfl rfl (by main_fast) main_res_myCellPo main_res_refMyCell fr31 hst31 id12 ba12 id13 ba13
    pool ⊤ arcCellBN (@CoPset.subseteq_top _) (stackPlace id8 ba8) γcb 1 (arcMyCellU64Val 0)
    rfl rfl hpos8 hal8 hinb8) $$ Hlp12_31 Hlp13_31 Hun12 Hp13 Hshr_cb Hval_cb Hpool Hinb8
  iintro Hp12 Hp13 Hshr_cb Hval_cb Hpool %st32 %hsr32
  obtain ⟨fr32, hst32, hfn32, hloc32⟩ := arc_sameRuntime_frame hsr32 hst31
  have hlocs32 : MainLocals fr32.locals _ := hloc32 ▸ hlocs31
  -- [32] Call _9 := cell_alias_test(Move _10, Move _12) (`diff == 10`!)
  iapply (main_step_callCellAliasDiff (ctx := ctx) (ci := ci) (st := st32)
    rfl rfl rfl rfl rfl (by main_fast) (regularDirectCall_of_funId ctx) (by main_fast) main_callee_aliasTest
    hfn_dom main_loc_9 main_loc_10 main_loc_12 fr32 hst32 (hfn32.trans (hfn31.trans hfn30))
    id9 ba9 (hlocs32.get (by simp)) id10 ba10 (hlocs32.get (by simp)) id12 ba12 (hlocs32.get (by simp))
    pool ⊤ arcCellAN arcCellBN (@CoPset.subseteq_top _) (@CoPset.subseteq_top _)
    (stackPlace id7 ba7) (stackPlace id8 ba8) γca γcb 1 1 0 0
    rfl rfl hpos7 hal7 hinb7 rfl rfl hpos8 hal8 hinb8) $$
    Hinfo10 Hinfo12 Hun9 Hp10 Hp12 Hshr_ca Hval_ca Hinb7 Hshr_cb Hval_cb Hinb8 Hpool
  iintro Hp9 Hun10 Hun12 Hshr_ca Hval_ca Hshr_cb Hval_cb Hpool %st33 %hsr33
  obtain ⟨fr33, hst33, hfn33, hloc33⟩ := arc_sameRuntime_frame hsr33 hst32
  have hlocs33 : MainLocals fr33.locals _ := hloc33 ▸ hlocs32
  -- [33..36] StorageDead 12, 10 (`uninit`), 13, 11 (`live`)
  iapply (arc_step_sd_uninit 12 arcRefShrMyCellU64Ty arcSz8 arcAl8 fr33 hst33
    (hfn33.trans (hfn32.trans (hfn31.trans hfn30))) hlocs33
    (hns_of_argCount0 main_argCount) main_loc_12 arc_refShrMyCellU64_layout arc_refShrMyCellU64_wf id12 ba12 (by simp))
  isplitl [Htok12]; { iexact Htok12 }; isplitl [Hun12]; { iexact Hun12 }; iintro %fr34 %st34 %⟨hfn34, hlocs34, hst34⟩; simp at hlocs34
  iapply (arc_step_sd_uninit 10 arcRefShrMyCellU64Ty arcSz8 arcAl8 fr34 hst34 hfn34 hlocs34
    (hns_of_argCount0 main_argCount) main_loc_10 arc_refShrMyCellU64_layout arc_refShrMyCellU64_wf id10 ba10 (by simp))
  isplitl [Htok10]; { iexact Htok10 }; isplitl [Hun10]; { iexact Hun10 }; iintro %fr35 %st35 %⟨hfn35, hlocs35, hst35⟩; simp at hlocs35
  iapply (arc_step_sd_live 13 arcRefShrMyCellU64Ty arcSz8 arcAl8 fr35 hst35 hfn35 hlocs35
    (hns_of_argCount0 main_argCount) main_loc_13 arc_refShrMyCellU64_layout arc_refShrMyCellU64_wf id13 ba13 (.Ptr (stackPlace id8 ba8).ptr) (by simp))
  isplitl [Htok13]; { iexact Htok13 }; isplitl [Hp13]; { iexact Hp13 }; iintro %fr36 %st36 %⟨hfn36, hlocs36, hst36⟩; simp at hlocs36
  iapply (arc_step_sd_live 11 arcRefShrMyCellU64Ty arcSz8 arcAl8 fr36 hst36 hfn36 hlocs36
    (hns_of_argCount0 main_argCount) main_loc_11 arc_refShrMyCellU64_layout arc_refShrMyCellU64_wf id11 ba11 (.Ptr (stackPlace id7 ba7).ptr) (by simp))
  isplitl [Htok11]; { iexact Htok11 }; isplitl [Hp11]; { iexact Hp11 }; iintro %fr37 %st37 %⟨hfn37, hlocs37, hst37⟩; simp at hlocs37
  clear hlocs19' hlocs20 hlocs21' hlocs22 hlocs23 hlocs24 hlocs25 hlocs26 hlocs27 hlocs28 hlocs29 hlocs30 hlocs31 hlocs32 hlocs33 hlocs34 hlocs35 hlocs36
  -- [37..38] StorageLive 14 (`arc_val : u64`), Call _14 := arc_client() (`== 84`!)
  iapply (arc_step_sl 14 arcU64Ty arcSz8 arcAl8 fr37 hst37 hfn37 hlocs37 (hns_of_argCount0 main_argCount) main_loc_14
    arc_u64_layout (arc_u64_wf _) (by simp [arcHasLocal]))
  iintro %id14 %ba14 %fr38 %st38 %⟨_, _, _, hfn38, hlocs38, hst38⟩ Htok14 Hun14 #Hinfo14
  iapply (main_step_callArcClient (ctx := ctx) (ci := ci) (st := st38)
    (arcClient_lfn_spec pc0 rfl rfl TermPost hfn_dom)
    rfl rfl rfl rfl rfl (by main_fast) (regularDirectCall_of_funId ctx) (by main_fast) main_callee_arcClient
    hfn_dom main_loc_14 fr38 hst38 id14 ba14 (hlocs38.get (by simp))) $$ Hcache Hun14
  iintro Hp14 %st39 %hsr39
  obtain ⟨fr39, hst39, hfn39, hloc39⟩ := arc_sameRuntime_frame hsr39 hst38
  have hlocs39 : MainLocals fr39.locals _ := hloc39 ▸ hlocs38
  -- [39..44] StorageLive 15 (`total`), 16, 17; _17 := Copy(_2); StorageLive 18; _18 := Copy(_9)
  iapply (arc_step_sl 15 arcU64Ty arcSz8 arcAl8 fr39 hst39 (hfn39.trans hfn38) hlocs39 (hns_of_argCount0 main_argCount) main_loc_15
    arc_u64_layout (arc_u64_wf _) (by simp [arcHasLocal]))
  iintro %id15 %ba15 %fr40 %st40 %⟨_, _, _, hfn40, hlocs40, hst40⟩ Htok15 Hun15 #Hinfo15
  iapply (arc_step_sl 16 arcU64Ty arcSz8 arcAl8 fr40 hst40 hfn40 hlocs40 (hns_of_argCount0 main_argCount) main_loc_16
    arc_u64_layout (arc_u64_wf _) (by simp [arcHasLocal]))
  iintro %id16 %ba16 %fr41 %st41 %⟨_, _, _, hfn41, hlocs41, hst41⟩ Htok16 Hun16 #Hinfo16
  iapply (arc_step_sl 17 arcU64Ty arcSz8 arcAl8 fr41 hst41 hfn41 hlocs41 (hns_of_argCount0 main_argCount) main_loc_17
    arc_u64_layout (arc_u64_wf _) (by simp [arcHasLocal]))
  iintro %id17 %ba17 %fr42 %st42 %⟨_, _, _, hfn42, hlocs42, hst42⟩ Htok17 Hun17 #Hinfo17
  ihave #Hlp17_42 := arc_localPlace_of_allocInfo fr42 17 id17 ba17 arcU64Ty arcSz8 arcAl8 (by rw [hfn42]; exact main_loc_17) (hlocs42.get (by simp)) $$ Hinfo17
  ihave #Hlp2_42 := arc_localPlace_of_allocInfo fr42 2 id2 ba2 arcU64Ty arcSz8 arcAl8 (by rw [hfn42]; exact main_loc_2) (hlocs42.get (by simp)) $$ Hinfo2
  iapply (main_step_copyLocalU64 (v := 20) (ctx := ctx) (ci := ci) (st := st42)
    rfl rfl rfl rfl (by main_fast) fr42 hst42 id17 ba17 id2 ba2) $$ Hlp17_42 Hlp2_42 Hun17 Hp2
  iintro Hp17 Hp2 %st43 %hsr43
  obtain ⟨fr43, hst43, hfn43, hloc43⟩ := arc_sameRuntime_frame hsr43 hst42
  have hlocs43 : MainLocals fr43.locals _ := hloc43 ▸ hlocs42
  iapply (arc_step_sl 18 arcU64Ty arcSz8 arcAl8 fr43 hst43 (hfn43.trans hfn42) hlocs43 (hns_of_argCount0 main_argCount) main_loc_18
    arc_u64_layout (arc_u64_wf _) (by simp [arcHasLocal]))
  iintro %id18 %ba18 %fr44 %st44 %⟨_, _, _, hfn44, hlocs44, hst44⟩ Htok18 Hun18 #Hinfo18
  ihave #Hlp18_44 := arc_localPlace_of_allocInfo fr44 18 id18 ba18 arcU64Ty arcSz8 arcAl8 (by rw [hfn44]; exact main_loc_18) (hlocs44.get (by simp)) $$ Hinfo18
  ihave #Hlp9_44 := arc_localPlace_of_allocInfo fr44 9 id9 ba9 arcU64Ty arcSz8 arcAl8 (by rw [hfn44]; exact main_loc_9) (hlocs44.get (by simp)) $$ Hinfo9
  iapply (main_step_copyLocalU64 (v := 10) (ctx := ctx) (ci := ci) (st := st44)
    rfl rfl rfl rfl (by main_fast) fr44 hst44 id18 ba18 id9 ba9) $$ Hlp18_44 Hlp9_44 Hun18 Hp9
  iintro Hp18 Hp9 %st45 %hsr45
  obtain ⟨fr45, hst45, hfn45, hloc45⟩ := arc_sameRuntime_frame hsr45 hst44
  have hlocs45 : MainLocals fr45.locals _ := hloc45 ▸ hlocs44
  -- [45..47] Checked add `_16 := _17 + _18` (`20 + 10 == 30`)
  iapply (arc_step_checkedAddU64 (va := 20) (vb := 10) (by decide) (ctx := ctx) (ci := ci) (st := st45)
    rfl rfl rfl rfl rfl (by main_fast) (by main_fast) (by main_fast) (by main_fast) (by main_fast)
    (regularDirectCall_of_funId ctx) (by main_fast) ac_callee_addOv hfn_dom main_loc_19 main_loc_17 main_loc_18 main_loc_16
    fr45 hst45 (hfn45.trans hfn44)
    id19 ba19 (hlocs45.get (by simp)) hpos19 hal19 hinb19
    id17 ba17 (hlocs45.get (by simp)) id18 ba18 (hlocs45.get (by simp)) id16 ba16 (hlocs45.get (by simp))) $$
    Hinfo19 Hinfo17 Hinfo18 Hinfo16 Hun19 Hp17 Hp18 Hun16
  iintro Hp19 Hp17 Hp18 Hp16 %st48 %hsr48
  ihave Hp19 := arc_iprop_cast _ (live_place_pts X86_64 pc0.env (stackPlace id19 ba19) (.own 1) (.Tuple [.Int 30, .Bool false]) arcTupleU64BoolTy) $$ Hp19
  ihave Hp16 := arc_iprop_cast _ (live_place_pts X86_64 pc0.env (stackPlace id16 ba16) (.own 1) (.Int (Int.ofNat (30 : UInt64).toNat)) arcU64Ty) $$ Hp16
  obtain ⟨fr48, hst48, hfn48, hloc48⟩ := arc_sameRuntime_frame hsr48 hst45
  have hlocs48 : MainLocals fr48.locals _ := hloc48 ▸ hlocs45
  -- [48..51] StorageDead 18, 17; StorageLive 20; _20 := Copy(_14) (`84`)
  iapply (arc_step_sd_live 18 arcU64Ty arcSz8 arcAl8 fr48 hst48 (hfn48.trans (hfn45.trans hfn44)) hlocs48
    (hns_of_argCount0 main_argCount) main_loc_18 arc_u64_layout (arc_u64_wf _) id18 ba18 (.Int (Int.ofNat (10 : UInt64).toNat)) (by simp))
  isplitl [Htok18]; { iexact Htok18 }; isplitl [Hp18]; { iexact Hp18 }; iintro %fr49 %st49 %⟨hfn49, hlocs49, hst49⟩; simp at hlocs49
  iapply (arc_step_sd_live 17 arcU64Ty arcSz8 arcAl8 fr49 hst49 hfn49 hlocs49
    (hns_of_argCount0 main_argCount) main_loc_17 arc_u64_layout (arc_u64_wf _) id17 ba17 (.Int (Int.ofNat (20 : UInt64).toNat)) (by simp))
  isplitl [Htok17]; { iexact Htok17 }; isplitl [Hp17]; { iexact Hp17 }; iintro %fr50 %st50 %⟨hfn50, hlocs50, hst50⟩; simp at hlocs50
  iapply (arc_step_sl 20 arcU64Ty arcSz8 arcAl8 fr50 hst50 hfn50 hlocs50 (hns_of_argCount0 main_argCount) main_loc_20
    arc_u64_layout (arc_u64_wf _) (by simp [arcHasLocal]))
  iintro %id20 %ba20 %fr51 %st51 %⟨_, _, _, hfn51, hlocs51, hst51⟩ Htok20 Hun20 #Hinfo20
  ihave #Hlp20_51 := arc_localPlace_of_allocInfo fr51 20 id20 ba20 arcU64Ty arcSz8 arcAl8 (by rw [hfn51]; exact main_loc_20) (hlocs51.get (by simp)) $$ Hinfo20
  ihave #Hlp14_51 := arc_localPlace_of_allocInfo fr51 14 id14 ba14 arcU64Ty arcSz8 arcAl8 (by rw [hfn51]; exact main_loc_14) (hlocs51.get (by simp)) $$ Hinfo14
  iapply (main_step_copyLocalU64 (v := 84) (ctx := ctx) (ci := ci) (st := st51)
    rfl rfl rfl rfl (by main_fast) fr51 hst51 id20 ba20 id14 ba14) $$ Hlp20_51 Hlp14_51 Hun20 Hp14
  iintro Hp20 Hp14 %st52 %hsr52
  obtain ⟨fr52, hst52, hfn52, hloc52⟩ := arc_sameRuntime_frame hsr52 hst51
  have hlocs52 : MainLocals fr52.locals _ := hloc52 ▸ hlocs51
  -- [52..54] Checked add `_15 := _16 + _20` (`30 + 84 == 114`)
  iapply (arc_step_checkedAddU64 (va := 30) (vb := 84) (by decide) (ctx := ctx) (ci := ci) (st := st52)
    rfl rfl rfl rfl rfl (by main_fast) (by main_fast) (by main_fast) (by main_fast) (by main_fast)
    (regularDirectCall_of_funId ctx) (by main_fast) ac_callee_addOv hfn_dom main_loc_21 main_loc_16 main_loc_20 main_loc_15
    fr52 hst52 (hfn52.trans hfn51)
    id21 ba21 (hlocs52.get (by simp)) hpos21 hal21 hinb21
    id16 ba16 (hlocs52.get (by simp)) id20 ba20 (hlocs52.get (by simp)) id15 ba15 (hlocs52.get (by simp))) $$
    Hinfo21 Hinfo16 Hinfo20 Hinfo15 Hun21 Hp16 Hp20 Hun15
  iintro Hp21 Hp16 Hp20 Hp15 %st55 %hsr55
  ihave Hp21 := arc_iprop_cast _ (live_place_pts X86_64 pc0.env (stackPlace id21 ba21) (.own 1) (.Tuple [.Int 114, .Bool false]) arcTupleU64BoolTy) $$ Hp21
  ihave Hp15 := arc_iprop_cast _ (live_place_pts X86_64 pc0.env (stackPlace id15 ba15) (.own 1) (.Int 114) arcU64Ty) $$ Hp15
  obtain ⟨fr55, hst55, hfn55, hloc55⟩ := arc_sameRuntime_frame hsr55 hst52
  have hlocs55 : MainLocals fr55.locals _ := hloc55 ▸ hlocs52
  -- [55..59] StorageDead 20, 16; StorageLive 22 (`()`), 23 (`u64`); _23 := Copy(_15) (`114`)
  iapply (arc_step_sd_live 20 arcU64Ty arcSz8 arcAl8 fr55 hst55 (hfn55.trans (hfn52.trans hfn51)) hlocs55
    (hns_of_argCount0 main_argCount) main_loc_20 arc_u64_layout (arc_u64_wf _) id20 ba20 (.Int (Int.ofNat (84 : UInt64).toNat)) (by simp))
  isplitl [Htok20]; { iexact Htok20 }; isplitl [Hp20]; { iexact Hp20 }; iintro %fr56 %st56 %⟨hfn56, hlocs56, hst56⟩; simp at hlocs56
  iapply (arc_step_sd_live 16 arcU64Ty arcSz8 arcAl8 fr56 hst56 hfn56 hlocs56
    (hns_of_argCount0 main_argCount) main_loc_16 arc_u64_layout (arc_u64_wf _) id16 ba16 (.Int (Int.ofNat (30 : UInt64).toNat)) (by simp))
  isplitl [Htok16]; { iexact Htok16 }; isplitl [Hp16]; { iexact Hp16 }; iintro %fr57 %st57 %⟨hfn57, hlocs57, hst57⟩; simp at hlocs57
  clear hlocs37 hlocs38 hlocs39 hlocs40 hlocs41 hlocs42 hlocs43 hlocs44 hlocs45 hlocs48 hlocs49 hlocs50 hlocs51 hlocs52 hlocs55 hlocs56
  iapply (arc_step_sl 22 arcUnitTy arcSz0 arcAl1 fr57 hst57 hfn57 hlocs57 (hns_of_argCount0 main_argCount) main_loc_22
    arc_unit_layout (arc_unit_wf _) (by simp [arcHasLocal]))
  iintro %id22 %ba22 %fr58 %st58 %⟨_, _, _, hfn58, hlocs58, hst58⟩ Htok22 Hun22 #_
  iapply (arc_step_sl 23 arcU64Ty arcSz8 arcAl8 fr58 hst58 hfn58 hlocs58 (hns_of_argCount0 main_argCount) main_loc_23
    arc_u64_layout (arc_u64_wf _) (by simp [arcHasLocal]))
  iintro %id23 %ba23 %fr59 %st59 %⟨_, _, _, hfn59, hlocs59, hst59⟩ Htok23 Hun23 #Hinfo23
  ihave #Hlp23_59 := arc_localPlace_of_allocInfo fr59 23 id23 ba23 arcU64Ty arcSz8 arcAl8 (by rw [hfn59]; exact main_loc_23) (hlocs59.get (by simp)) $$ Hinfo23
  ihave #Hlp15_59 := arc_localPlace_of_allocInfo fr59 15 id15 ba15 arcU64Ty arcSz8 arcAl8 (by rw [hfn59]; exact main_loc_15) (hlocs59.get (by simp)) $$ Hinfo15
  iapply (main_step_copyLocalU64 (v := 114) (ctx := ctx) (ci := ci) (st := st59)
    rfl rfl rfl rfl (by main_fast) fr59 hst59 id23 ba23 id15 ba15) $$ Hlp23_59 Hlp15_59 Hun23 Hp15
  iintro Hp23 Hp15 %st60 %hsr60
  obtain ⟨fr60, hst60, hfn60, hloc60⟩ := arc_sameRuntime_frame hsr60 hst59
  have hlocs60 : MainLocals fr60.locals _ := hloc60 ▸ hlocs59
  -- [60] Call _22 := minirust_print(Move _23) (`out == "114\n"`)
  iapply (main_step_callPrint (x := 114) (s := "") (ctx := ctx) (ci := ci) (st := st60)
    rfl rfl rfl rfl rfl (by main_fast) (regularDirectCall_of_funId ctx) (by main_fast) main_callee_print
    hfn_dom main_loc_22 main_loc_23 fr60 hst60 (hfn60.trans hfn59)
    id22 ba22 (hlocs60.get (by simp)) id23 ba23 (hlocs60.get (by simp))) $$
    Hinfo23 Hun22 Hp23 Hout
  iintro Hp22 Hun23 Hout %st61 %hsr61
  obtain ⟨fr61, hst61, hfn61, hloc61⟩ := arc_sameRuntime_frame hsr61 hst60
  have hlocs61 : MainLocals fr61.locals _ := hloc61 ▸ hlocs60
  -- [61..63] StorageDead 23 (`uninit`), 22 (`live`); _0 := ()
  iapply (arc_step_sd_uninit 23 arcU64Ty arcSz8 arcAl8 fr61 hst61 (hfn61.trans (hfn60.trans hfn59)) hlocs61
    (hns_of_argCount0 main_argCount) main_loc_23 arc_u64_layout (arc_u64_wf _) id23 ba23 (by simp))
  isplitl [Htok23]; { iexact Htok23 }; isplitl [Hun23]; { iexact Hun23 }; iintro %fr62 %st62 %⟨hfn62, hlocs62, hst62⟩; simp at hlocs62
  iapply (arc_step_sd_live 22 arcUnitTy arcSz0 arcAl1 fr62 hst62 hfn62 hlocs62
    (hns_of_argCount0 main_argCount) main_loc_22 arc_unit_layout (arc_unit_wf _) id22 ba22 unitValue (by simp))
  isplitl [Htok22]; { iexact Htok22 }; isplitl [Hp22]; { iexact Hp22 }; iintro %fr63 %st63 %⟨hfn63, hlocs63, hst63⟩; simp at hlocs63
  ihave #Hlp0_63 := arc_localPlace_of_allocInfo fr63 0 id0 ba0 arcUnitTy arcSz0 arcAl1 (by rw [hfn63]; exact main_loc_0) (hlocs63.get (by simp)) $$ Hinfo0
  iapply (main_step_assignUnit (ctx := ctx) (ci := ci) (st := st63)
    rfl rfl rfl rfl (by main_fast) (by main_fast) main_res_unit fr63 hst63 id0 ba0) $$ Hlp0_63 Hun0
  iintro Hp0 %st64 %hsr64
  obtain ⟨fr64, hst64, hfn64, hloc64⟩ := arc_sameRuntime_frame hsr64 hst63
  have hlocs64 : MainLocals fr64.locals _ := hloc64 ▸ hlocs63
  -- Unshare `c1`, `ca`, `cb` back into exclusive `live_place_pts` before their `StorageDead`s
  iapply last_fupd
  imod (cell_unshare_timeless pool arcCell1N pc0.env (stackPlace id1 ba1) arcMyCellU64Ty γc1 (arcMyCellU64Val 20)
    (fun _ => iprop(emp)) (@CoPset.subseteq_top _)) $$ [Hshr_c1 Hval_c1] with ⟨Hp1, _⟩; · iframe Hshr_c1 Hval_c1
  imod (cell_unshare_timeless pool arcCellAN pc0.env (stackPlace id7 ba7) arcMyCellU64Ty γca (arcMyCellU64Val 10)
    (fun _ => iprop(emp)) (@CoPset.subseteq_top _)) $$ [Hshr_ca Hval_ca] with ⟨Hp7, _⟩; · iframe Hshr_ca Hval_ca
  imod (cell_unshare_timeless pool arcCellBN pc0.env (stackPlace id8 ba8) arcMyCellU64Ty γcb (arcMyCellU64Val 20)
    (fun _ => iprop(emp)) (@CoPset.subseteq_top _)) $$ [Hshr_cb Hval_cb] with ⟨Hp8, _⟩; · iframe Hshr_cb Hval_cb
  imodintro
  -- [64..70] StorageDead 15, 14, 9, 8, 7, 2, 1 (`live`)
  iapply (arc_step_sd_live 15 arcU64Ty arcSz8 arcAl8 fr64 hst64 (hfn64.trans hfn63) hlocs64
    (hns_of_argCount0 main_argCount) main_loc_15 arc_u64_layout (arc_u64_wf _) id15 ba15 (.Int 114) (by simp))
  isplitl [Htok15]; { iexact Htok15 }; isplitl [Hp15]; { iexact Hp15 }; iintro %fr65 %st65 %⟨hfn65, hlocs65, hst65⟩; simp at hlocs65
  iapply (arc_step_sd_live 14 arcU64Ty arcSz8 arcAl8 fr65 hst65 hfn65 hlocs65
    (hns_of_argCount0 main_argCount) main_loc_14 arc_u64_layout (arc_u64_wf _) id14 ba14 (.Int 84) (by simp))
  isplitl [Htok14]; { iexact Htok14 }; isplitl [Hp14]; { iexact Hp14 }; iintro %fr66 %st66 %⟨hfn66, hlocs66, hst66⟩; simp at hlocs66
  iapply (arc_step_sd_live 9 arcU64Ty arcSz8 arcAl8 fr66 hst66 hfn66 hlocs66
    (hns_of_argCount0 main_argCount) main_loc_9 arc_u64_layout (arc_u64_wf _) id9 ba9 (.Int 10) (by simp))
  isplitl [Htok9]; { iexact Htok9 }; isplitl [Hp9]; { iexact Hp9 }; iintro %fr67 %st67 %⟨hfn67, hlocs67, hst67⟩; simp at hlocs67
  iapply (arc_step_sd_live 8 arcMyCellU64Ty arcSz8 arcAl8 fr67 hst67 hfn67 hlocs67
    (hns_of_argCount0 main_argCount) main_loc_8 arc_myCellU64_layout arc_myCellU64_wf id8 ba8 (arcMyCellU64Val 20) (by simp))
  isplitl [Htok8]; { iexact Htok8 }; isplitl [Hp8]; { iexact Hp8 }; iintro %fr68 %st68 %⟨hfn68, hlocs68, hst68⟩; simp at hlocs68
  iapply (arc_step_sd_live 7 arcMyCellU64Ty arcSz8 arcAl8 fr68 hst68 hfn68 hlocs68
    (hns_of_argCount0 main_argCount) main_loc_7 arc_myCellU64_layout arc_myCellU64_wf id7 ba7 (arcMyCellU64Val 10) (by simp))
  isplitl [Htok7]; { iexact Htok7 }; isplitl [Hp7]; { iexact Hp7 }; iintro %fr69 %st69 %⟨hfn69, hlocs69, hst69⟩; simp at hlocs69
  iapply (arc_step_sd_live 2 arcU64Ty arcSz8 arcAl8 fr69 hst69 hfn69 hlocs69
    (hns_of_argCount0 main_argCount) main_loc_2 arc_u64_layout (arc_u64_wf _) id2 ba2 (.Int 20) (by simp))
  isplitl [Htok2]; { iexact Htok2 }; isplitl [Hp2]; { iexact Hp2 }; iintro %fr70 %st70 %⟨hfn70, hlocs70, hst70⟩; simp at hlocs70
  iapply (arc_step_sd_live 1 arcMyCellU64Ty arcSz8 arcAl8 fr70 hst70 hfn70 hlocs70
    (hns_of_argCount0 main_argCount) main_loc_1 arc_myCellU64_layout arc_myCellU64_wf id1 ba1 (arcMyCellU64Val 20) (by simp))
  isplitl [Htok1]; { iexact Htok1 }; isplitl [Hp1]; { iexact Hp1 }; iintro %fr71 %st71 %⟨_, hlocs71, hst71⟩; simp at hlocs71
  -- [71] Return (`rv == ()`, `out == "114\n"`, deallocating remaining overflow temporaries `_21, _19`)
  have hperm71 : List.Perm fr71.locals.entries
      ((ctx.mfn.ret, ⟨ba0, some (id0, ())⟩) ::
        [(⟨mkName 21⟩, ⟨ba21, some (id21, ())⟩), (⟨mkName 19⟩, ⟨ba19, some (id19, ())⟩)]) := by
    rw [show ctx.mfn.ret = ⟨mkName 0⟩ from main_ret]
    exact hlocs71.perm.trans (perm_move3_to_front _ _ _)
  iapply (last_return_entry fr71 (by rw [hst71]; simp)
    ⟨ba0, some (id0, ())⟩ unitValue id0 arcSz0 arcAl1
    [(⟨mkName 21⟩, ⟨ba21, some (id21, ())⟩), (⟨mkName 19⟩, ⟨ba19, some (id19, ())⟩)] hperm71 rfl
    (by rw [hret_ty_eq]; exact arc_unit_layout) (by rw [hret_ty_eq]; exact arc_unit_wf _)
    (by rw [hret_ty_eq]; exact arc_unit_noSafePtrs))
  isplitl [Htok0]; { iexact Htok0 }
  isplitl [Hp0]; { dsimp only [stackPlace]; rw [hret_ty_eq]; iexact Hp0 }
  isplitl [Htok21 Hp21 Htok19 Hp19]
  · dsimp only [listSep]
    isplitl [Htok21 Hp21]
    · iunfold live_local_slot_res; iexists id21, arcSz16, arcAl8, arcTupleU64BoolTy
      isplitr; { ipureintro; exact ⟨main_loc_21, arc_tupleU64Bool_layout, rfl⟩ }
      isplitl [Htok21]; { iexact Htok21 }
      iapply (live_place_pts_to_uninit pc0.env _ (.own 1) (.Tuple [.Int 114, .Bool false]) arcTupleU64BoolTy)
      dsimp only [stackPlace]; iexact Hp21
    isplitl [Htok19 Hp19]
    · iunfold live_local_slot_res; iexists id19, arcSz16, arcAl8, arcTupleU64BoolTy
      isplitr; { ipureintro; exact ⟨main_loc_19, arc_tupleU64Bool_layout, rfl⟩ }
      isplitl [Htok19]; { iexact Htok19 }
      iapply (live_place_pts_to_uninit pc0.env _ (.own 1) (.Tuple [.Int 30, .Bool false]) arcTupleU64BoolTy)
      dsimp only [stackPlace]; iexact Hp19
    itrivial
  isplitl [Htok]; { iexact Htok }
  isplitr; { ipureintro; rfl }
  ihave Hout := arc_iprop_cast _ (output_is pc0.env.stdout "114\n") $$ Hout
  iframe Hout Herr

/-- Closed, parameter-free, Iris-free `X86_64` `RawMachineTrace` adequacy theorem for the
    Charon-imported `arc.rs` crate (`arcMonoProg`):
    starting from `Machine.new (BasicMem X86_64) arcMonoProg () .Stdout .Stderr`, execution never
    panics, never triggers UB, `Abort`, or `IllFormed`, and on termination produces
    `(info = .MachineStop ∨ info = .MemoryLeak) ∧ out = "114\n" ∧ err = ""`. -/
theorem arc_verified_no_ub_panic_abort :
    ∃ (angel : AngelicResolver (BasicProvenance Unit) (Machine (BasicMem X86_64)) TerminationInfo),
      ∀ (k : Nat) (res : RawTraceResult (Machine (BasicMem X86_64)) TerminationInfo),
        RawMachineTrace (fun s => (Machine.step s).run) angel k
          (Machine.new (BasicMem X86_64) arcMonoProg () .Stdout .Stderr).run res →
        (∀ d msg, res ≠ .panicked d msg) ∧
        (∀ d info out err, res = .terminated d info out err →
          d ≤ k ∧
          ((info = .MachineStop ∨ info = .MemoryLeak) ∧ out = "114\n" ∧ err = "") ∧
          (∀ msg, info ≠ .Ub msg) ∧ info ≠ .Abort ∧ (∀ msg, info ≠ .IllFormed msg)) ∧
        (∀ d m_k out_k err_k, res = .running d m_k out_k err_k →
          d = k ∧
          ∀ res1, RawTreeStep angel out_k err_k (Machine.step m_k).run res1 →
            (∀ msg, res1 ≠ .panic msg) ∧
            (∀ info out' err', res1 = .terminated info out' err' →
              ((info = .MachineStop ∨ info = .MemoryLeak) ∧ out' = "114\n" ∧ err' = "") ∧
              (∀ msg, info ≠ .Ub msg) ∧ info ≠ .Abort ∧ (∀ msg, info ≠ .IllFormed msg))) :=
  arc_adequacy_of_main_spec @main_lfn_spec

end MainAndClosedAdequacy

end LLBC.Showcases.UnsafeCellAndArcImported
