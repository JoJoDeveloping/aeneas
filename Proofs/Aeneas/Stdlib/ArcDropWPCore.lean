/-
  Standard Library `alloc::sync::Arc<T>` Drop & Drop-Glue WP Specifications (`Aeneas.Stdlib.ArcDropWPCore`).

  Wave-4A Part B drop companion module (`M72a3`, extracted from `ArcOpsWPCore` to keep every
  file comfortably below `3,500` LoC):
  - **Section 1**: `NaPool γt (↑unsyncN)`-absorbing `LFnSpec`s (`arcDropMutSpec`, `arcDropGlueSpec`,
    `arcDropGlueWpSpec`) with explicit `(p : MrPlace)` parameters, `wpWith` coupling via
    `arc_hi_drop_itree`, operational bridges (`arc_hiOwnPlace_unpack`, `arc_hi_drop_atomicSub_step`,
    `arc_step_call0_unit`, `arc_evalValue_load_arc_field0_own`), and parametric MiniRust CFG
    `lfn_wp` proofs (`arcDropGlue_of_arcDrop_lfn_wp`, `arcDrop_lfn_wp`).
  - **Section 2**: Silent `Arc<T>` drop kernel sanity check (`0` banned tokens).
-/
import Proofs.Aeneas.Stdlib.ArcOpsWPCore

set_option autoImplicit false
set_option relaxedAutoImplicit false

local stepindex Nat

namespace Aeneas.Stdlib

open _root_.Iris _root_.Iris.Std _root_.Iris.Algebra _root_.Iris.BI _root_.Iris.ProofMode
open _root_.IrisITree
open _root_.Specr _root_.MiniRust _root_.MiniRust.Iris
open _root_.LLBC _root_.LLBC.IrisExt _root_.LLBC.Lib _root_.LLBC.Showcases
open _root_.Aeneas.HiRel
open _root_.Aeneas.ITree hiding NoErrPost

/-! ## Section 1: `<Arc<T> as Drop>::drop` & `Arc<T>` `drop_glue` (`[HiSend H_T] [HiSync H_T] [HiPureDrop H_T]`) -/

section ArcDropLayer2WP

variable {T : Type} [Target T] {hlc : HasLC} {GF : BundledGFunctors}
  [InvGS_gen hlc GF] [BasicMemGS T GF]
  [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF] [LLBCBaseGS GF] [ArcLibGS GF]
  {Eff₀ : _root_.ITree.Effect.{0}} {pc : ProgCtx T}

/-- Direct `&mut self` `LFnSpec` for `<Arc<T> as Drop>::drop(&mut self)` with explicit `(p : MrPlace)`. -/
noncomputable def arcDropMutSpec (H_T : HiTyRel T GF Eff₀ pc) (L : ArcInnerLayout T)
    (arcSem : SemTyInterp T GF pc) (br : ArcPtrBridge pc arcSem)
    (arcPt : PointeeInfo) (p : MrPlace) (x : H_T.HiTy) : LFnSpec GF :=
  arcUnsyncLFnSpec
    (fun γt args => iprop(∃ (ptr : MrThinPtr),
      ⌜args = [(.Ptr p.ptr, .Ptr (.Ref .Mutable arcPt))] ∧
        p.aligned = true ∧ p.ptr.metadata = none⌝ ∗
      live_place_pts T pc.env p (.own 1) (br.mkMrVal ptr) arcSem.resolvedTy.ty ∗
      live_place_inbounds T p (Target.ptrSize T) ∗
      arcOwnRel H_T L arcSem br γt x (br.mkVal ptr)))
    (fun _ rv => iprop(∃ (ptr : MrThinPtr),
      ⌜rv = .Tuple []⌝ ∗
      live_place_pts T pc.env p (.own 1) (br.mkMrVal ptr) arcSem.resolvedTy.ty ∗
      live_place_inbounds T p (Target.ptrSize T)))

/-- Direct `LFnSpec` for `Arc<T>` `drop_glue(&mut self)` over `arcHiTyRelWithSem`, with explicit `(p : MrPlace)`. -/
noncomputable def arcDropGlueSpec (H_T : HiTyRel T GF Eff₀ pc) (L : ArcInnerLayout T)
    (arcSem : SemTyInterp T GF pc) (br : ArcPtrBridge pc arcSem)
    (callerPtrTy : PtrType) (p : MrPlace) (x : H_T.HiTy) : LFnSpec GF :=
  arcUnsyncLFnSpec
    (fun γt args => iprop(∃ (v_arc : LLBCVal),
      ⌜args = [(.Ptr p.ptr, .Ptr callerPtrTy)] ∧ p.ptr.metadata = none ∧ p.aligned = true ∧
        p.ptr.thin_pointer.addr ≠ 0⌝ ∗
      (arcHiTyRelWithSem H_T L arcSem br).ownHiPlace γt p x v_arc ∗
      live_place_inbounds T p (Target.ptrSize T)))
    (fun _ rv => iprop(⌜rv = .Tuple []⌝ ∗ (arcHiTyRelWithSem H_T L arcSem br).deinitPlace p))

/-- `wpWith`-coupled `LFnSpec` for `Arc<T>` `drop_glue(&mut self)` over `arc_hi_drop_itree`. -/
noncomputable def arcDropGlueWpSpec (H_T : HiTyRel T GF Eff₀ pc) (L : ArcInnerLayout T)
    (arcSem : SemTyInterp T GF pc) (br : ArcPtrBridge pc arcSem) (callerPtrTy : PtrType)
    (MSpecs : MagicSpecs GF Eff₀) (TermPost : TerminationInfo → IProp GF) (Φ : Unit → IProp GF)
    (p : MrPlace) (x : H_T.HiTy) : LFnSpec GF :=
  arcUnsyncLFnSpec
    (fun γt args => iprop(∃ (v_arc : LLBCVal),
      ⌜args = [(.Ptr p.ptr, .Ptr callerPtrTy)] ∧ p.ptr.metadata = none ∧ p.aligned = true ∧
        p.ptr.thin_pointer.addr ≠ 0⌝ ∗
      (arcHiTyRelWithSem H_T L arcSem br).ownHiPlace γt p x v_arc ∗
      live_place_inbounds T p (Target.ptrSize T) ∗
      wpWith MSpecs ⊤ TermPost (arc_hi_drop_itree H_T L arcSem br x) Φ))
    (fun _ rv => iprop(⌜rv = .Tuple []⌝ ∗ (arcHiTyRelWithSem H_T L arcSem br).deinitPlace p ∗ Φ ()))

/-- Lift `arcDropGlueSpec` to `arcDropGlueWpSpec` via `arc_lfn_wp_frame_fupd`. -/
theorem arcDropGlue_wp_lfn_wp_of_spec (H_T : HiTyRel T GF Eff₀ pc) (L : ArcInnerLayout T)
    (arcSem : SemTyInterp T GF pc) (br : ArcPtrBridge pc arcSem) (callerPtrTy : PtrType)
    (MSpecs : MagicSpecs GF Eff₀) (TermPost : TerminationInfo → IProp GF) (func : Function) (Φ : Unit → IProp GF)
    (p : MrPlace) (x : H_T.HiTy) :
    lfn_wp pc TermPost func (arcDropGlueSpec H_T L arcSem br callerPtrTy p x) ⊢@{IProp GF}
      lfn_wp pc TermPost func (arcDropGlueWpSpec H_T L arcSem br callerPtrTy MSpecs TermPost Φ p x) := by
  refine arc_lfn_wp_frame_fupd pc TermPost func _ _ (fun _ => Φ ()) ?_ ?_
  · intro γt args; dsimp only [arcDropGlueWpSpec, arcDropGlueSpec, arcUnsyncLFnSpec]
    iintro ⟨⟨%v_arc, %ha, Hhi, #Hinb, Hwp⟩, Hpool⟩
    irevert Hwp; rw [arc_hi_drop_itree_eq_pure, wpWith_pure]; iintro >HΦ; imodintro
    isplitl [Hhi Hpool]; { isplitr [Hpool]; { iexists v_arc; isplitr; { ipureintro; exact ha }; iframe Hhi Hinb }; iexact Hpool }; iexact HΦ
  · intro γt rv; dsimp only [arcDropGlueWpSpec, arcDropGlueSpec, arcUnsyncLFnSpec]
    iintro ⟨⟨⟨%hrv, Hd⟩, Hpool⟩, HΦ⟩; imodintro; isplitr [Hpool]; { isplitr; { ipureintro; exact hrv }; iframe Hd HΦ }; iexact Hpool

omit [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF] in
/-- Unpack `(arcHiTyRelWithSem H_T L arcSem br).ownHiPlace γt p x v_arc` for any `ArcPtrBridge`. -/
theorem arc_hiOwnPlace_unpack (H_T : HiTyRel T GF Eff₀ pc) (L : ArcInnerLayout T)
    (arcSem : SemTyInterp T GF pc) (br : ArcPtrBridge pc arcSem)
    (hsized : arcSem.resolvedTy.pointee.layout.isSized = true)
    (γt : LLBCThreadId) (p : MrPlace) (x : H_T.HiTy) (v_arc : LLBCVal) :
    (arcHiTyRelWithSem H_T L arcSem br).ownHiPlace γt p x v_arc ⊢@{IProp GF}
      ∃ (ptr : MrThinPtr), ⌜RawPtrValid T pc.env .None (ptr.widen none)⌝ ∗
        live_place_pts T pc.env p (.own 1) (br.mkMrVal ptr) arcSem.resolvedTy.ty ∗
        arcOwnRel H_T L arcSem br γt x (br.mkVal ptr) := by
  iintro Hown
  icases (arcHiTyRelWithSem H_T L arcSem br).hi_load_val_hiPlace γt p x v_arc hsized $$ Hown with ⟨%mv, Hpts, _, Hval⟩
  icases arc_hiOwnVal_unpack H_T L arcSem br γt x mv $$ Hval with ⟨%ptr, %⟨hmv, hval⟩, Hown'⟩
  subst hmv; irevert Hpts; dsimp only [arcHiTyRelWithSem, mkNoSafePtrHiTyRel]; iintro Hpts
  iexists ptr; isplitr; { ipureintro; exact hval }; iframe Hpts Hown'

/-- Atomic `fetch_sub(1, Ordering::Release)` step for `<Arc<T> as Drop>::drop` over `arcOwnRel` (`[HiSync H_T]`). -/
theorem arc_hi_drop_atomicSub_step
    (H_T : HiTyRel T GF Eff₀ pc) [HiSync H_T]
    (L : ArcInnerLayout T) (arcSem : SemTyInterp T GF pc) (br : ArcPtrBridge pc arcSem)
    (TermPost : TerminationInfo → IProp GF) (tid : ThreadId)
    (self : Thread (BasicMem T)) (ptrTy : Ty) (uSz : Size) (tyAl atomAl : Align)
    (hlay : (Ty.Int (IntType.usizeTy T)).layout T = .ret (.Sized uSz tyAl))
    (hab : Align.fromBytes uSz.bytes = some atomAl) (hmax : ¬ (uSz > Target.maxAtomicSize T))
    (γt : LLBCThreadId) (x : H_T.HiTy) (v : LLBCVal) (ptr : MrThinPtr)
    (hv : v = br.mkVal ptr)
    (hcnt_al : ∀ addr : Address, L.innerAlign.isAligned addr = true → atomAl.isAligned (addr + L.countOff.bytes) = true) :
    arcOwnRel H_T L arcSem br γt x v ⊢@{IProp GF}
      WPi (embedLangStep tid (self.evalIntrinsicLang pc.env (.AtomicFetchAndOp .Sub)
          [(.Ptr ((L.countPtr ptr).widen none), ptrTy), (.Int 1, .Int (IntType.usizeTy T))]
          (.Int (IntType.usizeTy T))).run) @>
        langH T (threadWP pc.env TermPost) NoErrPost; ⊤
        {{ fun (rv, th') => iprop(∃ (prev : Nat) (id : AllocId),
          ⌜th' = self ∧ rv = .Int (Int.ofNat prev) ∧ 1 ≤ prev ∧
            (IntType.usizeTy T).canRepresent (Int.ofNat prev) = true ∧
            ptr.provenance = some (id, ()) ∧ L.innerTy.Wf T pc.env.prog ∧
            (∀ f ∈ L.sizedFields, ∀ fsz fal, f.2.layout? T = some (.Sized fsz fal) →
              fal.isAligned (ptr.addr + f.1.bytes) = true)⌝ ∗
          (if prev = 1 then ∃ w_in u_in,
            stackSlotTok T id .Heap ptr.addr L.innerSize L.innerAlign ∗
            place_meta T (L.innerPlace ptr) L.innerTy id Size.ZERO ∗
            ([∗list] g ∈ tuplePaddingGaps T L.headLay L.sizedFields,
              ∃ pad_bs : List _root_.MiniRust.Iris.ByteVal, ⌜pad_bs.length = g.2.bytesNat⌝ ∗ live_slice_pts (T := T) id g.1 (.own 1) pad_bs) ∗
            live_place_pts T pc.env (L.countPlace ptr) (.own 1) (.Int 0) (.Int (IntType.usizeTy T)) ∗
            H_T.shrHiPlace γt 1 (L.dataPlace ptr) x w_in u_in
          else emp)) }} := by
  iintro Hown
  icases arc_hi_drop_acc (Ms := ⊤) H_T L arcSem br γt x v CoPset.subseteq_top $$ Hown with
    ⟨%ptr', %id, %γ, %⟨hv', hprov, _hpos, hptr_al, _hptr_inb, hwf_in, hal_fs⟩, Hopen⟩
  cases br.mkVal_inj (hv.symm.trans hv')
  have hal_cnt : atomAl.isAligned (L.countPtr ptr).addr = true := hcnt_al ptr.addr hptr_al
  iapply (iwp_evalIntrinsic_atomicFetchSub_live (threadWP pc.env TermPost) NoErrPost tid self pc.env (L.countPtr ptr) ptrTy (IntType.usizeTy T) 1 uSz tyAl atomAl hlay hab hmax hal_cnt)
  iexists (⊤ \ ↑(arcHiInvN γ))
  imod Hopen with ⟨%prev, %⟨hle1, hprevRep, hpredRep⟩, Hcnt, Hclose⟩
  imodintro; iexists (Int.ofNat prev)
  have hsub_eq : Int.ofNat prev - 1 = Int.ofNat (prev - 1) := by
    simp only [Int.ofNat_eq_natCast]; omega
  have hcnt_eq : (L.countPlace ptr : MrPlace) = { ptr := (L.countPtr ptr).widen none, aligned := true } := by cases ptr; rfl
  isplitr; · ipureintro; exact hsub_eq ▸ hpredRep
  isplitl [Hcnt]; · irevert Hcnt; rw [hcnt_eq]; iintro Hcnt; iexact Hcnt
  iintro Hcnt'
  have hcnt_rw : live_place_pts T pc.env { ptr := (L.countPtr ptr).widen none, aligned := true } (.own 1)
      (.Int (Int.ofNat prev - 1)) (.Int (IntType.usizeTy T)) ⊢@{IProp GF}
      live_place_pts T pc.env (L.countPlace ptr) (.own 1) (.Int (Int.ofNat (prev - 1))) (.Int (IntType.usizeTy T)) := by
    rw [hsub_eq]; exact .rfl
  ihave Hc' := hcnt_rw $$ Hcnt'
  ihave Hcl := Hclose $$ Hc'
  imod Hcl with Hres
  imodintro; iexists prev, id
  isplitr; · ipureintro; exact ⟨rfl, rfl, hle1, hprevRep, hprov, hwf_in, hal_fs⟩
  iexact Hres

omit [LLBCBaseGS GF] [ArcLibGS GF] in
private theorem arc_step_call0_unit (hwide : Target.WidePtrWf T)
    (env : GlobalEnv (BasicMem T)) (TermPost : TerminationInfo → IProp GF) (tid : ThreadId)
    (exits : BbName → Thread (BasicMem T) → IProp GF) (callers : SpecList (StackFrame (BasicMem T)))
    (fr : StackFrame (BasicMem T)) (up : SpecList (ThinPointer (BasicProvenance Unit))) (blk : BasicBlock)
    (calleeName : FnName) (conv : CallingConvention) (retLoc : LocalName) (nb : BbName) (ub : Option BbName)
    (callee : Function) (calleePtr : ThinPointer (BasicProvenance Unit))
    (retPtr : ThinPointer (BasicProvenance Unit)) (retTy : Ty)
    (hblk : fr.func.blocks.get fr.next_block = some blk) (hlen : (fr.next_stmt == blk.statements.len) = true)
    (hterm : blk.terminator = .Call (.Constant (.FnPointer calleeName) (.Ptr .FnPtr)) conv [] (.Local retLoc) (some nb) ub)
    (hfret : fr.func.locals.get retLoc = some retTy) (hgret : fr.locals.get retLoc = some retPtr)
    (hCalPtr : env.fn_ptrs.get calleeName = some calleePtr) (hCalFrom : (env.fnFromPtr (.Ptr (calleePtr.widen none))).run = .ret (.ok callee))
    (hCalWf : Function.Wf T callee env.prog) (hCalLoc : callee.localsValidSize T = true) (hCalConv : conv = callee.calling_convention)
    (hCalRet : callee.locals.get callee.ret = some retTy) (hCalArgs : callee.args = [])
    (hCompatRet : checkAbiCompatibility retTy retTy = .ret true) :
    ▷ (live_place_pts_uninit T env { ptr := retPtr.widen none, aligned := true } (.own 1) retTy ∗
        live_fn_spec env TermPost callee (fun args => iprop(⌜args = []⌝)) (fun rv => iprop(⌜rv = unitValue⌝)) ∗
        (live_place_pts T env { ptr := retPtr.widen none, aligned := true } (.own 1) unitValue retTy -∗
          cfg_region_wp env TermPost tid exits { stack := callers ++ [fr.jumpToBlock nb], state := .Enabled, unwind_payloads := up })) ⊢
      cfg_region_wp env TermPost tid exits { stack := callers ++ [fr], state := .Enabled, unwind_payloads := up } := by
  iintro ⟨Hret, Hfn, Hk⟩
  iapply (live_wp_call_frame hwide env TermPost tid exits callers fr up blk calleeName (.Ptr .FnPtr) conv
    [] retLoc nb ub callee calleePtr retPtr retTy retTy (fun args => iprop(⌜args = []⌝)) (fun rv => iprop(⌜rv = unitValue⌝))
    hblk hlen hterm hfret hgret hCalPtr hCalFrom hCalWf hCalLoc hCalConv hCalRet rfl hCompatRet
    iprop(emp) iprop(emp) [] ?_ (by simp [hCalArgs]) ?_)
  · iintro _; iapply evalArgsWP_nil; isplitr; { ipureintro; exact ⟨rfl, rfl⟩ }; isplitr; { dsimp only [listSep]; itrivial }; isplitr; { ipureintro; rfl }; itrivial
  · intro _ _ _ hc; rw [hCalArgs] at hc; cases hc
  · inext; isplitl [Hret]; { iexact Hret }; isplitr; { itrivial }; isplitl [Hfn]; { iexact Hfn }
    iintro %rv _ %hrv Hpret; subst hrv; iapply Hk $$ Hpret

omit [LLBCBaseGS GF] [ArcLibGS GF] in
private theorem arc_step_assign_addrOf_deref_mut_uninit (hwide : Target.WidePtrWf T)
    (env : GlobalEnv (BasicMem T)) (TermPost : TerminationInfo → IProp GF) (tid : ThreadId)
    (exits : BbName → Thread (BasicMem T) → IProp GF) (callers : SpecList (StackFrame (BasicMem T)))
    (fr : StackFrame (BasicMem T)) (up : SpecList (ThinPointer (BasicProvenance Unit)))
    (blk : BasicBlock) (t_ref a0 : LocalName) (callerPtrTy : PtrType) (arcPt : PointeeInfo)
    (arcTy : Ty) (pt_ref p0 : ThinPointer (BasicProvenance Unit)) (p : MrPlace) (arcVal : MrValue)
    (hblk : fr.func.blocks.get fr.next_block = some blk)
    (hne : (fr.next_stmt == blk.statements.len) = false)
    (hstmt : blk.statements.indexAtM fr.next_stmt = .ret (.Assign (.Local t_ref) (.AddrOf (.Deref (.Load (.Local a0)) arcTy) (.Ref .Mutable arcPt))))
    (hfref : fr.func.locals.get t_ref = some (.Ptr (.Ref .Mutable arcPt)))
    (hgref : fr.locals.get t_ref = some pt_ref)
    (hfa0 : fr.func.locals.get a0 = some (.Ptr callerPtrTy))
    (hga0 : fr.locals.get a0 = some p0)
    (hwf_ref : (Ty.Ptr (.Ref .Mutable arcPt)).Wf T env.prog)
    (hwf_a0 : (Ty.Ptr callerPtrTy).Wf T env.prog)
    (hcaller_ok : callerPtrTy = .Raw .None ∨ callerPtrTy.safePointee = some arcPt)
    (harcPt_lay : arcPt.layout = .Sized (Target.ptrSize T) (Target.ptrAlign T))
    (hp_meta : p.ptr.metadata = none) (hp_al : p.aligned = true)
    (hp_align : (Target.ptrAlign T).isAligned p.ptr.thin_pointer.addr = true)
    (harc_lay : arcTy.layout? T = some (.Sized (Target.ptrSize T) (Target.ptrAlign T)))
    (hd_arc0 : iprop(live_place_pts T env p (.own 1) arcVal arcTy ∗ live_place_inbounds T p (Target.ptrSize T)) ⊢@{IProp GF}
      WPi (embedLangStep tid (env.checkValueDerefLang (.Ptr p.ptr) (.Ptr callerPtrTy)).run) @> langH T (threadWP env TermPost) NoErrPost; ⊤
        {{ fun () => iprop(live_place_pts T env p (.own 1) arcVal arcTy ∗ live_place_inbounds T p (Target.ptrSize T)) }})
    (hd_arc_mut : iprop(live_place_pts T env p (.own 1) arcVal arcTy ∗ live_place_inbounds T p (Target.ptrSize T)) ⊢@{IProp GF}
      WPi (embedLangStep tid (env.checkPtrDerefLang p.ptr (.Ref .Mutable arcPt)).run) @> langH T (threadWP env TermPost) NoErrPost; ⊤
        {{ fun () => iprop(live_place_pts T env p (.own 1) arcVal arcTy ∗ live_place_inbounds T p (Target.ptrSize T)) }}) :
    ▷ (live_place_pts_uninit T env { ptr := pt_ref.widen none, aligned := true } (.own 1) (.Ptr (.Ref .Mutable arcPt)) ∗
        live_place_pts T env { ptr := p0.widen none, aligned := true } (.own 1) (.Ptr p.ptr) (.Ptr callerPtrTy) ∗
        live_place_pts T env p (.own 1) arcVal arcTy ∗ live_place_inbounds T p (Target.ptrSize T) ∗
        ptr_valid T env p.ptr (.Ref .Mutable arcPt) ∗
        (live_place_pts T env { ptr := pt_ref.widen none, aligned := true } (.own 1) (.Ptr p.ptr) (.Ptr (.Ref .Mutable arcPt)) -∗
          live_place_pts T env { ptr := p0.widen none, aligned := true } (.own 1) (.Ptr p.ptr) (.Ptr callerPtrTy) -∗
          live_place_pts T env p (.own 1) arcVal arcTy -∗
          cfg_region_wp env TermPost tid exits { stack := callers ++ [{ fr with next_stmt := fr.next_stmt + 1 }], state := .Enabled, unwind_payloads := up })) ⊢
      cfg_region_wp env TermPost tid exits { stack := callers ++ [fr], state := .Enabled, unwind_payloads := up } := by
  have hdup_inb : live_place_inbounds T p (Target.ptrSize T) ⊢@{IProp GF}
      live_place_inbounds T p (Target.ptrSize T) ∗ live_place_inbounds T p (Target.ptrSize T) := by
    iintro #H; isplitr <;> iexact H
  refine live_wp_assign_place_uninit env TermPost tid exits callers fr up blk (.Local t_ref) (.AddrOf (.Deref (.Load (.Local a0)) arcTy) (.Ref .Mutable arcPt)) _ hblk hne hstmt ?_
  iintro ⟨Hun_r, Hp0', Hpp', Hinb_p', Hpv_mut, Hk⟩
  ihave ⟨Hinb_p1, Hinb_p2⟩ := hdup_inb $$ Hinb_p'
  ihave ⟨Hinb_p2, Hinb_p3⟩ := hdup_inb $$ Hinb_p2
  let th1 : Thread (BasicMem T) := { stack := callers ++ [fr], state := .Enabled, unwind_payloads := up }
  ihave Hpl := iwp_evalPlace_local (threadWP env TermPost) NoErrPost tid (Ms := ⊤) th1 env t_ref fr (.Ptr (.Ref .Mutable arcPt)) pt_ref (Thread.curFrame_append_singleton ..) hfref hgref $$ []; { itrivial }
  iapply wpi_wand $$ Hpl; iintro %r1 %hr1; subst hr1; dsimp only
  ihave Hld0 := iwp_evalValue_load_local_live (threadWP env TermPost) NoErrPost tid th1 env fr a0 (.Ptr callerPtrTy) p0 (.own 1) (.Ptr p.ptr) _ (Thread.curFrame_append_singleton ..) hfa0 hga0 hwf_a0 hd_arc0 $$ [Hp0' Hpp' Hinb_p1]; { isplitl [Hp0']; { iexact Hp0' }; isplitl [Hpp']; { iexact Hpp' }; iexact Hinb_p1 }
  have hp_eq : ({ ptr := p.ptr, aligned := true } : MrPlace) = p := by cases p; dsimp at hp_al; subst hp_al; rfl
  rcases hcaller_ok with rfl | hcaller_sp
  · apply (iwp_evalValue_addrOf (threadWP env TermPost) NoErrPost tid)
    apply (iwp_evalPlace_deref_raw (threadWP env TermPost) NoErrPost tid)
    iintro ⟨⟨⟨⟨⟨Hun_r, #Hpv_mut⟩, Hk⟩, _⟩, #Hinb_p3⟩, Hld0⟩
    iapply wpi_wand $$ Hld0; iintro %r2 ⟨%hr2, Hp0'', Hpp'', _⟩; subst hr2; dsimp only
    iexists p.ptr, (.Raw .None), (.Sized (Target.ptrSize T) (Target.ptrAlign T)), (Target.ptrAlign T)
    isplitr; · ipureintro; exact ⟨rfl, rfl, rfl, Ty.layout_eq_ret_of_layout? T _ _ harc_lay, by rw [hp_meta]; rfl⟩
    iexists callers, fr, iprop(live_place_pts T env p (.own 1) arcVal arcTy ∗ live_place_inbounds T p (Target.ptrSize T))
    isplitr; · ipureintro; exact ⟨rfl, hd_arc_mut⟩
    isplitr; · iexact Hpv_mut
    isplitl [Hpp'']; · isplitl [Hpp'']; { iexact Hpp'' }; iexact Hinb_p3
    iintro ⟨#Hpv', ⟨Hpp'''', _⟩⟩
    isplitr; · ipureintro; exact ⟨rfl, hwide, hwf_ref⟩
    isplitl [Hun_r]; · iexact Hun_r
    isplitr; · iapply live_val_valid_ptr $$ Hpv'
    iintro Hpt_ref; iexists callers, fr; isplitr; · ipureintro; exact ⟨rfl, rfl⟩
    iapply Hk $$ Hpt_ref Hp0'' Hpp''''
  · apply (iwp_evalValue_addrOf (threadWP env TermPost) NoErrPost tid)
    apply (iwp_evalPlace_deref_safe_live (threadWP env TermPost) NoErrPost tid)
    iintro ⟨⟨⟨⟨⟨Hun_r, Hpv_mut⟩, Hk⟩, #Hinb_p2⟩, #Hinb_p3⟩, Hld0⟩
    iapply wpi_wand $$ Hld0; iintro %r2 ⟨%hr2, Hp0'', Hpp'', _⟩; subst hr2; dsimp only
    iexists p.ptr, callerPtrTy, arcPt, (Target.ptrAlign T), (Target.ptrSize T), (.Sized (Target.ptrSize T) (Target.ptrAlign T)), (Target.ptrAlign T), (.own 1), arcVal, arcTy, (Target.ptrAlign T)
    isplitr; · ipureintro; refine ⟨rfl, rfl, hcaller_sp, by rw [harcPt_lay, hp_meta]; rfl, hp_align, by rw [harcPt_lay, hp_meta]; rfl, Ty.layout_eq_ret_of_layout? T _ _ harc_lay, by rw [hp_meta]; rfl, harc_lay⟩
    rw [hp_align, hp_eq]; isplitl [Hpp'']; { iexact Hpp'' }; isplitr; { iexact Hinb_p2 }; iintro Hpp'''
    iexists callers, fr, iprop(live_place_pts T env p (.own 1) arcVal arcTy ∗ live_place_inbounds T p (Target.ptrSize T))
    isplitr; { ipureintro; exact ⟨rfl, hd_arc_mut⟩ }
    isplitl [Hpv_mut]; { iexact Hpv_mut }; isplitl [Hpp''']; { isplitl [Hpp''']; { iexact Hpp''' }; iexact Hinb_p3 }
    iintro ⟨#Hpv', ⟨Hpp'''', _⟩⟩
    isplitr; { ipureintro; exact ⟨rfl, hwide, hwf_ref⟩ }; isplitl [Hun_r]; { iexact Hun_r }
    isplitr; { iapply live_val_valid_ptr $$ Hpv' }; iintro Hpt_ref
    iexists callers, fr; isplitr; { ipureintro; exact ⟨rfl, rfl⟩ }
    iapply Hk $$ Hpt_ref Hp0'' Hpp''''

/-- Compose `arcDropMutSpec` into `arcDropGlueSpec` for any `Arc<T>` `drop_glue` CFG. -/
theorem arcDropGlue_of_arcDrop_lfn_wp (hwide : Target.WidePtrWf T)
    (H_T : HiTyRel T GF Eff₀ pc) (L : ArcInnerLayout T)
    (arcSem : SemTyInterp T GF pc) (br : ArcPtrBridge pc arcSem)
    (arcPt : PointeeInfo) (callerPtrTy : PtrType) (TermPost : TerminationInfo → IProp GF)
    (func arcDropFn : Function) (arcDropName : FnName)
    (ret a0 t_ref t_unit c_ad : LocalName) (b0 b1 : BbName) (ub : Option BbName) (b1_pre : List Statement)
    (p : MrPlace) (x : H_T.HiTy)
    (hcaller_ok : callerPtrTy = .Raw .None ∨ callerPtrTy.safePointee = some arcPt)
    (hptr_sz_inb : SpecInt.inBounds (Target.ptrSize T).bytes .Signed (Target.ptrSize T) = true)
    (harcPt_lay : arcPt.layout = .Sized (Target.ptrSize T) (Target.ptrAlign T)) (harcPt_inh : arcPt.inhabited = true)
    (harc_sized : arcSem.resolvedTy.pointee.layout.isSized = true)
    (harc_lay : arcSem.resolvedTy.ty.layout? T = some (.Sized (Target.ptrSize T) (Target.ptrAlign T)))
    (hlay_unit : unitTy.layout? T = some (.Sized Size.ZERO Align.ONE))
    (hcompat_u : checkAbiCompatibility unitTy unitTy = .ret true)
    (hcompat_ref : checkAbiCompatibility (.Ptr (.Ref .Mutable arcPt)) (.Ptr (.Ref .Mutable arcPt)) = .ret true)
    (hwf : func.Wf T pc.env.prog) (hargs : func.args = [a0]) (hret : func.ret = ret) (hstart : func.start = b0)
    (hnd : [ret, a0, t_ref, t_unit].Nodup)
    (hfret : func.locals.get ret = some unitTy) (hfa0 : func.locals.get a0 = some (.Ptr callerPtrTy))
    (hfref : func.locals.get t_ref = some (.Ptr (.Ref .Mutable arcPt))) (hfunit : func.locals.get t_unit = some unitTy)
    (hbb0 : func.blocks.get b0 = some ⟨[.Validate (.Local a0) true, .StorageLive t_ref,
      .Assign (.Local t_ref) (.AddrOf (.Deref (.Load (.Local a0)) arcSem.resolvedTy.ty) (.Ref .Mutable arcPt)),
      .StorageLive t_unit],
      .Call (.Constant (.FnPointer arcDropName) (.Ptr .FnPtr)) func.calling_convention [.InPlace (.Local t_ref)] (.Local t_unit) (some b1) ub, .Regular⟩)
    (hbb1 : func.blocks.get b1 = some ⟨b1_pre ++ [.StorageDead t_ref, .StorageDead t_unit, .Assign (.Local ret) (.Tuple [] unitTy)], .Return, .Regular⟩)
    (hb1_pre : b1_pre = [] ∨ b1_pre = [.Validate (.Local t_unit) false])
    (adPtr : ThinPointer (BasicProvenance Unit)) (hAdPtr : pc.env.fn_ptrs.get arcDropName = some adPtr)
    (hAdFrom : (pc.env.fnFromPtr (.Ptr (adPtr.widen none))).run = .ret (.ok arcDropFn))
    (hAdWf : Function.Wf T arcDropFn pc.env.prog) (hAdLoc : arcDropFn.localsValidSize T = true)
    (hAdConv : func.calling_convention = arcDropFn.calling_convention)
    (hAdRet : arcDropFn.locals.get arcDropFn.ret = some unitTy) (hAdArgs : arcDropFn.args = [c_ad])
    (hAdA0 : arcDropFn.locals.get c_ad = some (.Ptr (.Ref .Mutable arcPt)))
    (hDropSpec : ⊢@{IProp GF} lfn_wp pc TermPost arcDropFn (arcDropMutSpec H_T L arcSem br arcPt p x)) :
    ⊢@{IProp GF} lfn_wp pc TermPost func (arcDropGlueSpec H_T L arcSem br callerPtrTy p x) := by
  refine arc_lfn_wp_of_pool_sub pc TermPost func _ _ ?_; intro γt F_all hF_unsync
  have hwf_u := (Function.wf_locals_get hwf hfret).1; have hwf_a0 := (Function.wf_locals_get hwf hfa0).1
  have hwf_ref := (Function.wf_locals_get hwf hfref).1
  have hmk_c : callerPtrTy.metaKind = .None := by
    rcases hcaller_ok with rfl | hcaller_sp
    · rfl
    · cases callerPtrTy with
      | Ref _ pt | Box pt => simp [PtrType.safePointee] at hcaller_sp; subst hcaller_sp; simp [PtrType.metaKind, LayoutStrategy.metaKind, harcPt_lay]
      | Raw _ | FnPtr | VTablePtr _ => simp [PtrType.safePointee] at hcaller_sp
  have hlay_c : (Ty.Ptr callerPtrTy).layout? T = some (.Sized (Target.ptrSize T) (Target.ptrAlign T)) := box_ptr_layout?_none callerPtrTy hmk_c
  have hlay_ref : (Ty.Ptr (.Ref .Mutable arcPt)).layout? T = some (.Sized (Target.ptrSize T) (Target.ptrAlign T)) :=
    box_ptr_layout?_none (.Ref .Mutable arcPt) (by simp [PtrType.metaKind, LayoutStrategy.metaKind, harcPt_lay])
  have hsz_ref := ty_wf_layout_sized_validSize T pc.env.prog _ _ _ hwf_ref hlay_ref
  have hsz_u := ty_wf_layout_sized_validSize T pc.env.prog unitTy Size.ZERO Align.ONE hwf_u hlay_unit
  have hno_u : unitTy.hasNoSafePtrs = true := by simp [unitTy, Ty.hasNoSafePtrs, Ty.hasNoSafePtrsFields]
  have hne_ref : t_ref ≠ ret ∧ t_ref ≠ a0 := ⟨by rintro rfl; simp at hnd, by rintro rfl; simp at hnd⟩
  have hne_unit : t_unit ≠ t_ref ∧ t_unit ≠ ret ∧ t_unit ≠ a0 := ⟨by rintro rfl; simp at hnd, by rintro rfl; simp at hnd, by rintro rfl; simp at hnd⟩
  have hDropLive : ⊢@{IProp GF} live_fn_spec pc.env TermPost arcDropFn
      (fun args => iprop((arcDropMutSpec H_T L arcSem br arcPt p x).Pre γt args ∗ NaPool γt (F_all \ ↑unsyncN)))
      (fun rv => iprop((arcDropMutSpec H_T L arcSem br arcPt p x).Post γt rv ∗ NaPool γt (F_all \ ↑unsyncN))) := by
    unfold live_fn_spec; iintro; ihave #Hdrop_lfn := hDropSpec; iunfold lfn_wp at Hdrop_lfn
    iapply Hdrop_lfn $$ %γt %(F_all \ ↑unsyncN)
  unfold live_fn_spec live_fn_wp; imodintro
  iintro %tid %callers %caller_fr %nb %ub_c %caller_ret_ptr %st %up %callee_fr %ret_ptr %arg_ptrs %args %callee_ret_ty %hp ⟨⟨%v_arc, %⟨ha_eq, hp_meta, hp_al, hp_nz⟩, Hhi, #Hinb_p⟩, Hpool⟩ Hret_fr Hargs_fr HdstU Hcont
  subst ha_eq; rcases hp with ⟨rfl, hret_ty, rfl, hspa, hnb_start, hns0, hex, hperm, _, hlen2, hsorted⟩
  rw [hret, hfret] at hret_ty; cases hret_ty
  rcases arg_ptrs with _ | ⟨p0, _ | _⟩
  · simp at hlen2
  · icases live_frame_ret_pts_unpack pc.env callee_fr ret_ptr unitTy Size.ZERO Align.ONE hlay_unit $$ Hret_fr with ⟨%id_ret, %⟨_, hprov_ret, _, _, _⟩, Htok_ret, Hun_ret⟩
    icases live_frame_args_pts_cons pc.env callee_fr callee_fr.func.args a0 [] hargs p0 [] (.Ptr p.ptr, .Ptr callerPtrTy) [] $$ Hargs_fr with ⟨Harg0, _⟩
    icases live_frame_arg_pts_unpack pc.env callee_fr a0 p0 (.Ptr p.ptr) (.Ptr callerPtrTy) (.Ptr callerPtrTy) (Target.ptrSize T) (Target.ptrAlign T) hfa0 hlay_c $$ Harg0 with ⟨%id0, %⟨_, _, hprov0, _, _, _⟩, Htok0, Hp0⟩
    icases arc_hiOwnPlace_unpack H_T L arcSem br harc_sized γt p x v_arc $$ Hhi with ⟨%ptr, %hvalid_ptr, Hpts_p, Hown_arc⟩
    icases live_place_pts_extract_layout pc.env p (.own 1) (br.mkMrVal ptr) arcSem.resolvedTy.ty $$ Hpts_p with ⟨%_, %_, %⟨hlay_p, _, hp_align, _⟩, Hpts_p⟩
    rw [harc_lay] at hlay_p; cases (LayoutStrategy.Sized.inj (Option.some.inj hlay_p)).2
    icases live_place_pts_extract_val_valid pc.env { ptr := p0.widen none, aligned := true } (.own 1) (.Ptr p.ptr) (.Ptr callerPtrTy) $$ Hp0 with ⟨Hp0, #Hv_p0⟩
    icases live_ptr_valid_of_val_valid pc.env (.Ptr p.ptr) callerPtrTy $$ Hv_p0 with ⟨%p_tmp, %heq_p, #Hpv_p⟩; cases heq_p
    have hp_al_eq : (Target.ptrAlign T).isAligned p.ptr.thin_pointer.addr = true := hp_align
    icases (show ptr_valid T pc.env p.ptr callerPtrTy ⊢@{IProp GF}
        ⌜SpecInt.inBounds p.ptr.thin_pointer.addr .Unsigned (Target.ptrSize T) = true⌝ from by
      unfold ptr_valid; iintro ⟨%h1, _⟩; ipureintro; exact h1) $$ Hpv_p with %hp_inb
    have hd_arc0 : iprop(live_place_pts T pc.env p (.own 1) (br.mkMrVal ptr) arcSem.resolvedTy.ty ∗ live_place_inbounds T p (Target.ptrSize T)) ⊢@{IProp GF}
        WPi (embedLangStep tid (pc.env.checkValueDerefLang (.Ptr p.ptr) (.Ptr callerPtrTy)).run) @> langH T (threadWP pc.env TermPost) NoErrPost; ⊤
          {{ fun () => iprop(live_place_pts T pc.env p (.own 1) (br.mkMrVal ptr) arcSem.resolvedTy.ty ∗ live_place_inbounds T p (Target.ptrSize T)) }} := by
      rcases hcaller_ok with rfl | hcaller_sp
      · iintro HD
        have hno_raw : (Ty.Ptr (.Raw .None)).hasNoSafePtrs = true := by simp [Ty.hasNoSafePtrs, PtrType.safePointee]
        have hv_raw : ⊢@{IProp GF} val_valid T pc.env (.Ptr p.ptr) (.Ptr (.Raw .None)) := by
          unfold val_valid ptr_valid PtrType.safePointee
          isplitr; · ipureintro; exact hp_inb
          isplitr; · ipureintro; rw [hp_meta]; exact trivial
          itrivial
        ihave Hdf := iwp_checkValueDerefLang_of_noSafePtrs (threadWP pc.env TermPost) NoErrPost tid (Ms := ⊤) pc.env (.Ptr p.ptr) (.Ptr (.Raw .None)) hno_raw $$ []; · iapply hv_raw
        iapply wpi_wand $$ Hdf; iintro %_ _; iexact HD
      · exact live_checkValueDeref_ptr_sized (threadWP pc.env TermPost) NoErrPost tid pc.env p (.own 1) (br.mkMrVal ptr) arcSem.resolvedTy.ty callerPtrTy arcPt (Target.ptrSize T) (Target.ptrAlign T) hcaller_sp (by rw [harcPt_lay, hp_meta]; rfl) harc_lay
    have hd_arc_mut : iprop(live_place_pts T pc.env p (.own 1) (br.mkMrVal ptr) arcSem.resolvedTy.ty ∗ live_place_inbounds T p (Target.ptrSize T)) ⊢@{IProp GF}
        WPi (embedLangStep tid (pc.env.checkPtrDerefLang p.ptr (.Ref .Mutable arcPt)).run) @> langH T (threadWP pc.env TermPost) NoErrPost; ⊤
          {{ fun () => iprop(live_place_pts T pc.env p (.own 1) (br.mkMrVal ptr) arcSem.resolvedTy.ty ∗ live_place_inbounds T p (Target.ptrSize T)) }} :=
      live_checkPtrDeref_ptr_sized (threadWP pc.env TermPost) NoErrPost tid pc.env p (.own 1) (br.mkMrVal ptr) arcSem.resolvedTy.ty (.Ref .Mutable arcPt) arcPt (Target.ptrSize T) (Target.ptrAlign T) rfl (by rw [harcPt_lay, hp_meta]; rfl) harc_lay
    have hpv_r : ptr_valid T pc.env p.ptr callerPtrTy ⊢@{IProp GF} ptr_valid T pc.env p.ptr (.Ref .Mutable arcPt) := by
      rcases hcaller_ok with rfl | hcaller_sp
      · iintro _; unfold ptr_valid PtrType.safePointee
        isplitr; · ipureintro; exact hp_inb
        isplitr; · ipureintro; simp [PtrType.metaKind, LayoutStrategy.metaKind, harcPt_lay, hp_meta]
        iexists Target.ptrSize T, Target.ptrAlign T
        ipureintro; exact ⟨by rw [harcPt_lay, hp_meta]; rfl, by rw [harcPt_lay, hp_meta]; rfl, hptr_sz_inb, hp_nz, hp_al_eq, harcPt_inh⟩
      · have hm1 : callerPtrTy.metaKind = (PtrType.Ref .Mutable arcPt).metaKind := by rw [hmk_c]; simp [PtrType.metaKind, LayoutStrategy.metaKind, harcPt_lay]
        iintro Hpv; irevert Hpv; unfold ptr_valid; rw [hcaller_sp, hm1]; simp only [PtrType.safePointee]
        iintro Hpv; iexact Hpv
    ihave #Hpv_mut := hpv_r $$ Hpv_p
    rw [show callers ++ [caller_fr, callee_fr] = (callers ++ [caller_fr]) ++ [callee_fr] by simp [List.append_assoc]]
    iapply (cfg_region_wp_adequacy pc.env TermPost tid (fun _ _ => iprop(False)) { stack := (callers ++ [caller_fr]) ++ [callee_fr], state := .Enabled, unwind_payloads := up })
    isplitr []
    · let mkFr (locs : SpecMap LocalName (ThinPointer (BasicProvenance Unit))) (bb : BbName) (ns : Int) : StackFrame (BasicMem T) :=
        ⟨callee_fr.func, locs, .BackToCaller (some nb) ub_c caller_ret_ptr, bb, ns, ()⟩
      have hnb_b0 : callee_fr.next_block = b0 := hnb_start.trans hstart
      have hfr0_eq : callee_fr = mkFr callee_fr.locals b0 0 := by cases callee_fr; dsimp only [mkFr] at hspa hnb_b0 hns0 hex ⊢; subst hspa hnb_b0 hns0 hex; rfl
      rw [hfr0_eq]
      have hperm0 : callee_fr.locals.entries.Perm [(ret, ret_ptr), (a0, p0)] := by rw [hret, hargs] at hperm; exact hperm
      have hget0_a0 : callee_fr.locals.get a0 = some p0 := specMap_get_of_perm_sorted hsorted hperm0 (by simp)
      -- [b0.0] Validate a0
      iapply (live_wp_validate_local_ptr hwide pc.env TermPost tid (fun _ _ => iprop(False)) (callers ++ [caller_fr]) (mkFr callee_fr.locals b0 0) up _ a0 true (.Ptr callerPtrTy) p0 (.Ptr p.ptr) _ hbb0 rfl rfl hfa0 hget0_a0 hwf_a0 hd_arc0)
      inext; isplitl [Hp0]; { iexact Hp0 }; isplitl [Hpts_p]; { isplitl [Hpts_p]; { iexact Hpts_p }; iexact Hinb_p }; iintro Hp0 ⟨Hpts_p, _⟩
      -- [b0.1] StorageLive t_ref
      have hnone_ref : callee_fr.locals.get t_ref = none := specMap_get_none_of_perm_not_mem hsorted hperm0 fun v hm => by simp only [List.mem_cons, List.not_mem_nil, _root_.or_false, Prod.mk.injEq] at hm; rcases hm with ⟨rfl, _⟩ | ⟨rfl, _⟩; exact hne_ref.1 rfl; exact hne_ref.2 rfl
      rw [show ({ mkFr callee_fr.locals b0 0 with next_stmt := (mkFr callee_fr.locals b0 0).next_stmt + 1 } : StackFrame (BasicMem T)) = mkFr callee_fr.locals b0 1 from rfl]
      iapply (live_wp_storageLive_fresh pc.env TermPost tid (fun _ _ => iprop(False)) (callers ++ [caller_fr]) (mkFr callee_fr.locals b0 1) up _ t_ref (.Ptr (.Ref .Mutable arcPt)) (Target.ptrSize T) (Target.ptrAlign T) hbb0 rfl rfl hfref hlay_ref hnone_ref hsz_ref)
      inext; iintro %id_ref %ba_ref %_ Htok_ref Hun_ref
      let pt_ref : ThinPointer (BasicProvenance Unit) := { addr := ba_ref, provenance := some (id_ref, ()) }
      let locs1 := callee_fr.locals.insertOnly t_ref pt_ref
      have hsorted1 := specMapSorted_insertOnly _ t_ref pt_ref hsorted
      have hperm1 := (LLBC.specMap_perm_insertOnly_of_get_none _ t_ref pt_ref hnone_ref).trans (List.Perm.cons _ hperm0)
      rw [show ({ mkFr callee_fr.locals b0 1 with locals := locs1, next_stmt := (mkFr callee_fr.locals b0 1).next_stmt + 1 } : StackFrame (BasicMem T)) = mkFr locs1 b0 2 from rfl]
      -- [b0.2] t_ref := &mut (*a0)
      iapply (arc_step_assign_addrOf_deref_mut_uninit hwide pc.env TermPost tid (fun _ _ => iprop(False)) (callers ++ [caller_fr]) (mkFr locs1 b0 2) up _ t_ref a0 callerPtrTy arcPt arcSem.resolvedTy.ty pt_ref p0 p (br.mkMrVal ptr)
        hbb0 rfl rfl hfref (specMap_get_of_perm_sorted hsorted1 hperm1 (by simp)) hfa0 (specMap_get_of_perm_sorted hsorted1 hperm1 (by simp)) hwf_ref hwf_a0 hcaller_ok harcPt_lay hp_meta hp_al hp_al_eq harc_lay hd_arc0 hd_arc_mut)
      inext; isplitl [Hun_ref]; { iexact Hun_ref }; isplitl [Hp0]; { iexact Hp0 }; isplitl [Hpts_p]; { iexact Hpts_p }; isplitr; { iexact Hinb_p }; isplitr; { iexact Hpv_mut }; iintro Hpt_ref Hp0 Hpts_p
      rw [show ({ mkFr locs1 b0 2 with next_stmt := (mkFr locs1 b0 2).next_stmt + 1 } : StackFrame (BasicMem T)) = mkFr locs1 b0 3 from rfl]
      -- [b0.3] StorageLive t_unit
      have hnone_unit : locs1.get t_unit = none := specMap_get_none_of_perm_not_mem hsorted1 hperm1 fun v hm => by simp only [List.mem_cons, List.not_mem_nil, _root_.or_false, Prod.mk.injEq] at hm; rcases hm with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩; exact hne_unit.1 rfl; exact hne_unit.2.1 rfl; exact hne_unit.2.2 rfl
      iapply (live_wp_storageLive_fresh pc.env TermPost tid (fun _ _ => iprop(False)) (callers ++ [caller_fr]) (mkFr locs1 b0 3) up _ t_unit unitTy Size.ZERO Align.ONE hbb0 rfl rfl hfunit hlay_unit hnone_unit hsz_u)
      inext; iintro %id_u %ba_u %_ Htok_u Hun_u
      let pt_u : ThinPointer (BasicProvenance Unit) := { addr := ba_u, provenance := some (id_u, ()) }
      let locs2 := locs1.insertOnly t_unit pt_u
      have hsorted2 := specMapSorted_insertOnly _ t_unit pt_u hsorted1
      have hperm2 := (LLBC.specMap_perm_insertOnly_of_get_none _ t_unit pt_u hnone_unit).trans (List.Perm.cons _ hperm1)
      rw [show ({ mkFr locs1 b0 3 with locals := locs2, next_stmt := (mkFr locs1 b0 3).next_stmt + 1 } : StackFrame (BasicMem T)) = mkFr locs2 b0 4 from rfl]
      -- [b0.call] t_unit := arcDrop(t_ref)
      icases (NaPool_split (GF := GF) hF_unsync).mp $$ Hpool with ⟨Hpool_u, Hpool_r⟩
      let D_ad : IProp GF := iprop(live_place_pts T pc.env p (.own 1) (br.mkMrVal ptr) arcSem.resolvedTy.ty ∗ live_place_inbounds T p (Target.ptrSize T))
      have hd_ref : D_ad ⊢@{IProp GF} WPi (embedLangStep tid (pc.env.checkValueDerefLang (.Ptr p.ptr) (.Ptr (.Ref .Mutable arcPt))).run) @> langH T (threadWP pc.env TermPost) NoErrPost; ⊤ {{ fun () => D_ad }} :=
        live_checkValueDeref_ptr_sized (threadWP pc.env TermPost) NoErrPost tid pc.env p (.own 1) (br.mkMrVal ptr) arcSem.resolvedTy.ty (.Ref .Mutable arcPt) arcPt (Target.ptrSize T) (Target.ptrAlign T) rfl (by rw [harcPt_lay, hp_meta]; rfl) harc_lay
      iapply (arc_step_call1_ptr hwide pc.env TermPost tid (fun _ _ => iprop(False)) (callers ++ [caller_fr]) (mkFr locs2 b0 4) up _ arcDropName callee_fr.func.calling_convention t_ref t_unit b1 ub arcDropFn adPtr c_ad pt_ref pt_u (.Ptr (.Ref .Mutable arcPt)) (.Ptr (.Ref .Mutable arcPt)) unitTy (.Ptr p.ptr) D_ad iprop(arcOwnRel H_T L arcSem br γt x (br.mkVal ptr) ∗ NaPool γt ↑unsyncN ∗ NaPool γt (F_all \ ↑unsyncN)) iprop(emp)
        (fun args => iprop((arcDropMutSpec H_T L arcSem br arcPt p x).Pre γt args ∗ NaPool γt (F_all \ ↑unsyncN)))
        (fun rv => iprop((arcDropMutSpec H_T L arcSem br arcPt p x).Post γt rv ∗ NaPool γt (F_all \ ↑unsyncN)))
        hbb0 rfl rfl hfref (specMap_get_of_perm_sorted hsorted2 hperm2 (by simp)) hwf_ref hd_ref hfunit (specMap_get_of_perm_sorted hsorted2 hperm2 (by simp))
        hAdPtr hAdFrom hAdWf hAdLoc hAdConv hAdRet hAdArgs hAdA0 hcompat_u hcompat_ref
        (by iintro ⟨⟨Hown, Hpl_u, Hpl_r⟩, ⟨Hp_pts, #Hp_inb⟩⟩; dsimp only [arcDropMutSpec, arcUnsyncLFnSpec]; isplitl [Hown Hpl_u Hpl_r Hp_pts]; { isplitl [Hown Hpl_u Hp_pts]; { isplitr [Hpl_u]; { iexists ptr; isplitr; { ipureintro; exact ⟨rfl, hp_al, hp_meta⟩ }; iframe Hp_pts Hp_inb Hown }; iexact Hpl_u }; iexact Hpl_r }; itrivial))
      inext; isplitl [Hun_u]; { iexact Hun_u }; isplitl [Hpt_ref]; { iexact Hpt_ref }; isplitl [Hpts_p]; { dsimp only [D_ad]; isplitl [Hpts_p]; { iexact Hpts_p }; iexact Hinb_p }; isplitl [Hown_arc Hpool_u Hpool_r]; { isplitl [Hown_arc]; { iexact Hown_arc }; isplitl [Hpool_u]; { iexact Hpool_u }; iexact Hpool_r }; isplitr; { iapply hDropLive }
      dsimp only [arcDropMutSpec, arcUnsyncLFnSpec]
      iintro %rv_ad _ ⟨⟨⟨%ptr', %hrv_ad, Hpts_p', _⟩, Hpool_u'⟩, Hpool_r'⟩ Hpt_u Hun_ref; subst hrv_ad
      ihave Hpool' := (NaPool_split (GF := GF) hF_unsync).mpr $$ [Hpool_u' Hpool_r']; { isplitl [Hpool_u']; { iexact Hpool_u' }; iexact Hpool_r' }
      -- [b1] optional Validate t_unit, StorageDead t_ref, StorageDead t_unit, ret := (), Return
      have hjb1 : (mkFr locs2 b0 4).jumpToBlock b1 = mkFr locs2 b1 0 := rfl; rw [hjb1]
      icases live_place_pts_extract_val_valid pc.env { ptr := pt_u.widen none, aligned := true } (.own 1) (.Tuple []) unitTy $$ Hpt_u with ⟨Hpt_u, #Hv_u⟩
      have hd_u : (val_valid T pc.env (.Tuple []) unitTy : IProp GF) ⊢@{IProp GF} WPi (embedLangStep tid (pc.env.checkValueDerefLang (.Tuple []) unitTy).run) @> langH T (threadWP pc.env TermPost) NoErrPost; ⊤ {{ fun () => val_valid T pc.env (.Tuple []) unitTy }} := by
        iintro #Hv; ihave Hdf := iwp_checkValueDerefLang_of_noSafePtrs (threadWP pc.env TermPost) NoErrPost tid (Ms := ⊤) pc.env (.Tuple []) unitTy hno_u $$ Hv; iapply wpi_wand $$ Hdf; iintro %_ _; iexact Hv
      have hstep_b1_pre : (live_place_pts T pc.env { ptr := pt_u.widen none, aligned := true } (.own 1) (.Tuple []) unitTy ∗ val_valid T pc.env (.Tuple []) unitTy ∗
          (live_place_pts T pc.env { ptr := pt_u.widen none, aligned := true } (.own 1) (.Tuple []) unitTy -∗
            cfg_region_wp pc.env TermPost tid (fun _ _ => iprop(False)) { stack := (callers ++ [caller_fr]) ++ [mkFr locs2 b1 b1_pre.length], state := .Enabled, unwind_payloads := up })) ⊢
          cfg_region_wp pc.env TermPost tid (fun _ _ => iprop(False)) { stack := (callers ++ [caller_fr]) ++ [mkFr locs2 b1 0], state := .Enabled, unwind_payloads := up } := by
        iintro ⟨Hp, #Hv, Hk⟩; rcases hb1_pre with rfl | rfl
        · iapply Hk $$ Hp
        · iapply (live_wp_validate_local_ptr hwide pc.env TermPost tid (fun _ _ => iprop(False)) (callers ++ [caller_fr]) (mkFr locs2 b1 0) up _ t_unit false unitTy pt_u (.Tuple []) (val_valid T pc.env (.Tuple []) unitTy) hbb1 rfl rfl hfunit (specMap_get_of_perm_sorted hsorted2 hperm2 (by simp)) hwf_u hd_u)
          inext; isplitl [Hp]; { iexact Hp }; isplitr; { iexact Hv }; iintro Hp' _
          rw [show ({ mkFr locs2 b1 0 with next_stmt := (mkFr locs2 b1 0).next_stmt + 1 } : StackFrame (BasicMem T)) = mkFr locs2 b1 [Statement.Validate (.Local t_unit) false].length from rfl]
          iapply Hk $$ Hp'
      iapply hstep_b1_pre; isplitl [Hpt_u]; { iexact Hpt_u }; isplitr; { iexact Hv_u }; iintro Hpt_u
      have hperm2_R : List.Perm locs2.entries ((t_ref, pt_ref) :: (t_unit, pt_u) :: [(ret, ret_ptr), (a0, p0)]) := hperm2.trans (List.Perm.swap ..)
      have hrem2_R := specMap_remove_perm_of_sorted locs2 t_ref pt_ref hsorted2 (specMap_get_of_perm_sorted hsorted2 hperm2 (by simp))
      iapply (live_wp_storageDead_uninit pc.env TermPost tid (fun _ _ => iprop(False)) (callers ++ [caller_fr]) (mkFr locs2 b1 b1_pre.length) up _ t_ref (.Ptr (.Ref .Mutable arcPt)) (Target.ptrSize T) (Target.ptrAlign T) pt_ref (locs2.remove t_ref).2 id_ref hbb1 (by rcases hb1_pre with rfl | rfl <;> simp [mkFr, SpecList.len]) (by rcases hb1_pre with rfl | rfl <;> rfl) hfref hlay_ref (Prod.ext hrem2_R.1 rfl) rfl)
      inext; isplitl [Htok_ref]; { iexact Htok_ref }; isplitl [Hun_ref]; { iexact Hun_ref }
      let locs3 := (locs2.remove t_ref).2
      have hsorted3 := hrem2_R.2.1
      have hperm3 : List.Perm locs3.entries ((t_unit, pt_u) :: [(ret, ret_ptr), (a0, p0)]) := (hrem2_R.2.2.symm.trans hperm2_R).cons_inv
      have hrem3_U := specMap_remove_perm_of_sorted locs3 t_unit pt_u hsorted3 (specMap_get_of_perm_sorted hsorted3 hperm3 (by simp))
      iapply (live_wp_storageDead pc.env TermPost tid (fun _ _ => iprop(False)) (callers ++ [caller_fr]) (mkFr locs3 b1 (b1_pre.length + 1)) up _ t_unit unitTy Size.ZERO Align.ONE pt_u (locs3.remove t_unit).2 id_u (.Tuple []) hbb1 (by rcases hb1_pre with rfl | rfl <;> simp [mkFr, SpecList.len]) (by rcases hb1_pre with rfl | rfl <;> rfl) hfunit hlay_unit (Prod.ext hrem3_U.1 rfl) rfl)
      inext; isplitl [Htok_u]; { iexact Htok_u }; isplitl [Hpt_u]; { iexact Hpt_u }
      let locs4 := (locs3.remove t_unit).2
      have hsorted4 := hrem3_U.2.1
      have hperm4 : List.Perm locs4.entries [(ret, ret_ptr), (a0, p0)] := (hrem3_U.2.2.symm.trans hperm3).cons_inv
      rw [show ({ mkFr locs3 b1 (↑b1_pre.length + 1) with locals := locs4, next_stmt := (mkFr locs3 b1 (↑b1_pre.length + 1)).next_stmt + 1 } : StackFrame (BasicMem T)) = mkFr locs4 b1 (b1_pre.length + 2) from by rcases hb1_pre with rfl | rfl <;> rfl]
      iapply (live_wp_assign_unit_tuple_uninit hwide pc.env TermPost tid (fun _ _ => iprop(False)) (callers ++ [caller_fr]) (mkFr locs4 b1 (b1_pre.length + 2)) up _ ret ret_ptr hbb1 (by rcases hb1_pre with rfl | rfl <;> simp [mkFr, SpecList.len]) (by rcases hb1_pre with rfl | rfl <;> rfl) hfret (specMap_get_of_perm_sorted hsorted4 hperm4 (by simp)) hwf_u)
      inext; isplitl [Hun_ret]; { iexact Hun_ret }; iintro Hpret
      let frEnd := mkFr locs4 b1 (b1_pre.length + 3)
      rw [show ({ mkFr locs4 b1 (↑b1_pre.length + 2) with next_stmt := (mkFr locs4 b1 (↑b1_pre.length + 2)).next_stmt + 1 } : StackFrame (BasicMem T)) = frEnd from by dsimp only [frEnd, mkFr]; rcases hb1_pre with rfl | rfl <;> rfl]
      have hperm_end : List.Perm frEnd.locals.entries ((frEnd.func.ret, ret_ptr) :: [(a0, p0)]) := by dsimp only [frEnd, mkFr]; rw [hret]; exact hperm4
      have hrl_end : frEnd.func.locals.get frEnd.func.ret = some unitTy := by dsimp only [frEnd, mkFr]; rw [hret]; exact hfret
      have hloc_end : frEnd.locals.get frEnd.func.ret = some ret_ptr := specMap_get_of_perm_sorted hsorted4 hperm_end (by simp)
      have hd_unit : (iprop(emp) : IProp GF) ⊢@{IProp GF} WPi (embedLangStep tid (pc.env.checkValueDerefLang unitValue unitTy).run) @> langH T (threadWP pc.env TermPost) NoErrPost; ⊤ {{ fun () => iprop(emp) }} := by
        iintro _; ihave Hdf := iwp_checkValueDerefLang_of_noSafePtrs (threadWP pc.env TermPost) NoErrPost tid (Ms := ⊤) pc.env unitValue unitTy hno_u $$ []; { unfold val_valid unitTy unitValue; dsimp only; unfold tuple_fields_valid; isplitr; { ipureintro; rfl }; itrivial }; iapply wpi_wand $$ Hdf; iintro %_ _; itrivial
      rw [show ({ stack := callers ++ [caller_fr] ++ [frEnd], state := .Enabled, unwind_payloads := up } : Thread (BasicMem T)) = { stack := callers ++ [caller_fr, frEnd], state := .Enabled, unwind_payloads := up } by simp [List.append_assoc]]
      iapply (arc_wp_return_ptr_live hwide pc.env TermPost tid (fun _ _ => iprop(False)) caller_fr frEnd callers up _ nb ub_c caller_ret_ptr ret_ptr unitTy unitValue id_ret Size.ZERO Align.ONE [(a0, p0)] iprop(emp)
        hbb1 (by rcases hb1_pre with rfl | rfl <;> simp [frEnd, mkFr, SpecList.len]) rfl rfl hrl_end hloc_end hperm_end hprov_ret hlay_unit hwf_u hd_unit)
      isplitr; { itrivial }; isplitl [Htok_ret]; { iexact Htok_ret }; isplitl [Hpret]; { iexact Hpret }
      isplitl [Htok0 Hp0]
      · dsimp only [listSep]; isplitl [Htok0 Hp0]
        · iapply (live_local_slot_res_of_pts pc.env frEnd.func a0 p0 id0 (Target.ptrSize T) (Target.ptrAlign T) (.Ptr p.ptr) (.Ptr callerPtrTy) hfa0 hlay_c hprov0); iframe Htok0 Hp0
        · itrivial
      isplitl [HdstU]; { iexact HdstU }; iintro _ Hcaller_pts; iapply threadWP_to_cfg_region_wp
      ihave Hdeinit := live_place_pts_to_uninit pc.env p (.own 1) (br.mkMrVal ptr') arcSem.resolvedTy.ty $$ Hpts_p'
      iapply Hcont $$ [] [Hdeinit Hpool'] Hcaller_pts; · ipureintro; exact Thread.jumpToBlock_append_singleton callers caller_fr .Enabled up nb
      · isplitl [Hdeinit]; { isplitr; { ipureintro; rfl }; dsimp only [HiTyRel.deinitPlace, arcHiTyRelWithSem, mkNoSafePtrHiTyRel]; iexact Hdeinit }; iexact Hpool'
    · iintro %bb %th' _ Hfalse; iexfalso; iexact Hfalse
  · simp only [List.length_cons, List.length_nil] at hlen2; omega

omit [ArcLibGS GF] in
private theorem arc_evalValue_load_arc_field0_own (TermPost : TerminationInfo → IProp GF) (tid : ThreadId)
    (_H_T : HiTyRel T GF Eff₀ pc) (arcSem : SemTyInterp T GF pc) (br : ArcPtrBridge pc arcSem)
    (p : MrPlace) (ptr : MrThinPtr) (th : Thread (BasicMem T)) (fr : StackFrame (BasicMem T))
    (a0 : LocalName) (p0 : ThinPointer (BasicProvenance Unit)) (arcPt : PointeeInfo) (rawPtrTy : Ty)
    (hcur : th.curFrame = .ret fr) (hfa0 : fr.func.locals.get a0 = some (.Ptr (.Ref .Mutable arcPt)))
    (hga0 : fr.locals.get a0 = some p0) (_hp_al : p.aligned = true) (hp_meta : p.ptr.metadata = none)
    (_hp_pos : 0 < p.ptr.thin_pointer.addr) (hp_align : (Target.ptrAlign T).isAligned p.ptr.thin_pointer.addr = true)
    (hp_inb : SpecInt.inBounds p.ptr.thin_pointer.addr .Unsigned (Target.ptrSize T) = true)
    (hwf_ref : (Ty.Ptr (.Ref .Mutable arcPt)).Wf T pc.env.prog)
    (harcPt_lay : arcPt.layout = .Sized (Target.ptrSize T) (Target.ptrAlign T))
    (hraw_ty : rawPtrTy = .Ptr (.Raw .None)) (harc_ty : arcSem.resolvedTy.ty = .Tuple [(Size.ZERO, rawPtrTy)] (arcTupleHead T) none)
    (harc_lay : arcSem.resolvedTy.ty.layout? T = some (.Sized (Target.ptrSize T) (Target.ptrAlign T)))
    (hmr : br.mkMrVal ptr = .Tuple [.Ptr (ptr.widen none)])
    (hd_arc : iprop(live_place_pts T pc.env p (.own 1) (br.mkMrVal ptr) arcSem.resolvedTy.ty ∗ live_place_inbounds T p (Target.ptrSize T)) ⊢@{IProp GF}
      WPi (embedLangStep tid (pc.env.checkValueDerefLang (.Ptr p.ptr) (.Ptr (.Ref .Mutable arcPt))).run) @> langH T (threadWP pc.env TermPost) NoErrPost; ⊤
        {{ fun () => iprop(live_place_pts T pc.env p (.own 1) (br.mkMrVal ptr) arcSem.resolvedTy.ty ∗ live_place_inbounds T p (Target.ptrSize T)) }}) :
    live_place_pts T pc.env { ptr := p0.widen none, aligned := true } (.own 1) (.Ptr p.ptr) (.Ptr (.Ref .Mutable arcPt)) ∗
      live_place_pts T pc.env p (.own 1) (br.mkMrVal ptr) arcSem.resolvedTy.ty ∗ live_place_inbounds T p (Target.ptrSize T) ⊢@{IProp GF}
      WPi (embedLangStep tid (th.evalValueLang pc.env (.Load (.Field (.Deref (.Load (.Local a0)) arcSem.resolvedTy.ty) 0))).run) @>
        langH T (threadWP pc.env TermPost) NoErrPost; ⊤
        {{ fun (res, th') => iprop(⌜res = (.Ptr (ptr.widen none), rawPtrTy) ∧ th' = th⌝ ∗
          live_place_pts T pc.env { ptr := p0.widen none, aligned := true } (.own 1) (.Ptr p.ptr) (.Ptr (.Ref .Mutable arcPt)) ∗
          live_place_pts T pc.env p (.own 1) (br.mkMrVal ptr) arcSem.resolvedTy.ty ∗ live_place_inbounds T p (Target.ptrSize T)) }} := by
  have hlay_raw : rawPtrTy.layout? T = some (.Sized (Target.ptrSize T) (Target.ptrAlign T)) := by rw [hraw_ty]; rfl
  have hno_raw : rawPtrTy.hasNoSafePtrs = true := by rw [hraw_ty]; simp [Ty.hasNoSafePtrs, PtrType.safePointee]
  have hwf_raw : rawPtrTy.Wf T pc.env.prog := by rw [hraw_ty]; exact (rawPtrResolvedTy_wf pc .None rfl).ty_wf
  have hptr_sz_pos : 0 < (Target.ptrSize T).raw := by
    unfold SpecInt.inBounds SpecInt.bringInBounds at hp_inb
    cases hz : (Target.ptrSize T).isZero
    · simp only [Size.isZero, beq_eq_false_iff_ne] at hz; omega
    · rw [hz] at hp_inb; cases hp_inb
  have hz_inb : SpecInt.inBounds Size.ZERO.bytes .Signed (Target.ptrSize T) = true := by
    have hnz : (Target.ptrSize T).isZero = false := by simp [Size.isZero]; omega
    have hp2 : (0 : Int) < (2 : Int) ^ ((Target.ptrSize T).raw * 8 - 1) := Int.pow_pos (by omega)
    unfold SpecInt.inBounds SpecInt.bringInBounds Size.ZERO Size.bytes
    simp only [hnz, Bool.not_false, Bool.false_eq_true, ↓reduceIte, Bool.true_and, beq_iff_eq]
    have h0m : (Int.ofNat 0).emod (Int.ofNat (2 ^ ((Target.ptrSize T).raw * 8))) = Int.ofNat 0 := rfl
    rw [h0m]; change Int.ofNat 0 = if (2 : Int) ^ ((Target.ptrSize T).raw * 8 - 1) ≤ (0 : Int) then _ else 0
    simp only [Int.not_le.mpr hp2, ↓reduceIte]; rfl
  have hp_raw : live_place_pts T pc.env p (.own 1) (br.mkMrVal ptr) arcSem.resolvedTy.ty ⊢@{IProp GF} live_place_pts T pc.env p (.own 1) (.Ptr (ptr.widen none)) rawPtrTy := by
    rw [hmr]; exact (arc_tuple1_zero_pts_iff pc.env p (.own 1) (.Ptr (ptr.widen none)) rawPtrTy arcSem.resolvedTy.ty (arcTupleHead T) (Target.ptrSize T) (Target.ptrAlign T) harc_ty hlay_raw harc_lay hp_align hp_meta).mp
  have hp_back : live_place_pts T pc.env p (.own 1) (.Ptr (ptr.widen none)) rawPtrTy ⊢@{IProp GF} live_place_pts T pc.env p (.own 1) (br.mkMrVal ptr) arcSem.resolvedTy.ty := by
    rw [hmr]; exact (arc_tuple1_zero_pts_iff pc.env p (.own 1) (.Ptr (ptr.widen none)) rawPtrTy arcSem.resolvedTy.ty (arcTupleHead T) (Target.ptrSize T) (Target.ptrAlign T) harc_ty hlay_raw harc_lay hp_align hp_meta).mpr
  apply (iwp_evalValue_load_noSafePtrs_live (threadWP pc.env TermPost) NoErrPost tid th pc.env)
  apply (iwp_evalPlace_field (threadWP pc.env TermPost) NoErrPost tid th pc.env)
  apply (iwp_evalPlace_deref_safe_live (threadWP pc.env TermPost) NoErrPost tid th pc.env)
  iintro ⟨Hp0, Hpts_p, #Hinb_p⟩
  ihave Hld0 := iwp_evalValue_load_local_live (threadWP pc.env TermPost) NoErrPost tid th pc.env fr a0 (.Ptr (.Ref .Mutable arcPt)) p0 (.own 1) (.Ptr p.ptr) _ hcur hfa0 hga0 hwf_ref hd_arc $$ [Hp0 Hpts_p]; { isplitl [Hp0]; { iexact Hp0 }; isplitl [Hpts_p]; { iexact Hpts_p }; iexact Hinb_p }
  iapply wpi_wand $$ Hld0; iintro %r0 ⟨%hr0, Hp0', Hpts_p', _⟩; subst hr0; dsimp only
  have hp_eq : ({ ptr := p.ptr, aligned := true } : MrPlace) = p := by cases p; dsimp only at _hp_al; subst _hp_al; rfl
  let tp0 : ThinPointer (BasicProvenance Unit) := { addr := p.ptr.thin_pointer.addr + Size.ZERO.bytes, provenance := p.ptr.thin_pointer.provenance }
  have hoff0_mr : ({ ptr := if (!(LayoutStrategy.Sized (Target.ptrSize T) (Target.ptrAlign T)).isSized) = true then tp0.widen p.ptr.metadata else tp0.widen none, aligned := true } : MrPlace) = p := by
    rcases p with ⟨⟨tp, md⟩, alg⟩; dsimp only at hp_meta _hp_al; subst hp_meta _hp_al; cases tp; simp [tp0, LayoutStrategy.isSized, Size.ZERO, Size.bytes, ThinPointer.widen]
  iexists p.ptr, (.Ref .Mutable arcPt), arcPt, (Target.ptrAlign T), (Target.ptrSize T), (.Sized (Target.ptrSize T) (Target.ptrAlign T)), (Target.ptrAlign T), (.own 1), (br.mkMrVal ptr), arcSem.resolvedTy.ty, (Target.ptrAlign T)
  isplitr; · ipureintro; refine ⟨rfl, rfl, rfl, by rw [harcPt_lay, hp_meta]; rfl, hp_align, by rw [harcPt_lay, hp_meta]; rfl, Ty.layout_eq_ret_of_layout? T _ _ harc_lay, by rw [hp_meta]; rfl, harc_lay⟩
  rw [hp_align, hp_eq]; isplitl [Hpts_p']; { iexact Hpts_p' }; isplitr; { iexact Hinb_p }; iintro Hpts_p''
  iexists [(Size.ZERO, rawPtrTy)], (arcTupleHead T), none, Size.ZERO, rawPtrTy, (.Sized (Target.ptrSize T) (Target.ptrAlign T)), (Target.ptrSize T), (.Sized (Target.ptrSize T) (Target.ptrAlign T)), (.own 1)
  isplitr; · ipureintro; refine ⟨harc_ty, by omega, by change (0 : Int) < 1; omega, rfl, Ty.layout_eq_ret_of_layout? T _ _ harc_lay, by rw [hp_meta]; rfl, by change (0 : Nat) ≤ (Target.ptrSize T).raw; omega, Ty.layout_eq_ret_of_layout? T _ _ hlay_raw, hz_inb, by simpa [Size.ZERO, Size.bytes, ThinPointer.widen] using hp_inb⟩
  isplitr; · unfold ptr_inbounds_alive; simp [Size.ZERO, Size.bytes]; itrivial
  iintro _; rw [hoff0_mr]; ihave Hpts_r' := hp_raw $$ Hpts_p''
  iexists (.own 1), (.Ptr (ptr.widen none)); isplitr; { ipureintro; exact ⟨hwf_raw, hno_raw⟩ }; isplitl [Hpts_r']; { iexact Hpts_r' }
  iintro Hpts_r''; ihave Hpts_p''' := hp_back $$ Hpts_r''
  isplitr; { ipureintro; exact ⟨rfl, rfl⟩ }; isplitl [Hp0']; { iexact Hp0' }; isplitl [Hpts_p''']; { iexact Hpts_p''' }; iexact Hinb_p

omit [LLBCBaseGS GF] [ArcLibGS GF] in
private theorem arc_step_call1_byValue_local_noSafe (hwide : Target.WidePtrWf T)
    (env : GlobalEnv (BasicMem T)) (TermPost : TerminationInfo → IProp GF) (tid : ThreadId)
    (exits : BbName → Thread (BasicMem T) → IProp GF) (callers : SpecList (StackFrame (BasicMem T)))
    (fr : StackFrame (BasicMem T)) (up : SpecList (ThinPointer (BasicProvenance Unit))) (blk : BasicBlock)
    (calleeName : FnName) (conv : CallingConvention) (a0Loc retLoc : LocalName) (nb : BbName) (ub : Option BbName)
    (callee : Function) (calleePtr : ThinPointer (BasicProvenance Unit)) (c_a0 : LocalName)
    (a0Ptr retPtr : ThinPointer (BasicProvenance Unit)) (a0Ty calA0Ty retTy : Ty) (a0Val : MrValue)
    (P_pre D_out : IProp GF) (Pre : SpecList (MrValue × Ty) → IProp GF) (Post : MrValue → IProp GF)
    (hblk : fr.func.blocks.get fr.next_block = some blk) (hlen : (fr.next_stmt == blk.statements.len) = true)
    (hterm : blk.terminator = .Call (.Constant (.FnPointer calleeName) (.Ptr .FnPtr)) conv [.ByValue (.Load (.Local a0Loc))] (.Local retLoc) (some nb) ub)
    (hfa0 : fr.func.locals.get a0Loc = some a0Ty) (hga0 : fr.locals.get a0Loc = some a0Ptr)
    (hwf_a0 : a0Ty.Wf T env.prog) (hno_a0 : a0Ty.hasNoSafePtrs = true)
    (hfret : fr.func.locals.get retLoc = some retTy) (hgret : fr.locals.get retLoc = some retPtr)
    (hCalPtr : env.fn_ptrs.get calleeName = some calleePtr) (hCalFrom : (env.fnFromPtr (.Ptr (calleePtr.widen none))).run = .ret (.ok callee))
    (hCalWf : Function.Wf T callee env.prog) (hCalLoc : callee.localsValidSize T = true) (hCalConv : conv = callee.calling_convention)
    (hCalRet : callee.locals.get callee.ret = some retTy) (hCalArgs : callee.args = [c_a0])
    (hCalA0 : callee.locals.get c_a0 = some calA0Ty) (hCompatRet : checkAbiCompatibility retTy retTy = .ret true)
    (hCompatArg : checkAbiCompatibility a0Ty calA0Ty = .ret true)
    (hPack : P_pre ⊢ Pre [(a0Val, a0Ty)] ∗ D_out) :
    ▷ (live_place_pts_uninit T env { ptr := retPtr.widen none, aligned := true } (.own 1) retTy ∗
        live_place_pts T env { ptr := a0Ptr.widen none, aligned := true } (.own 1) a0Val a0Ty ∗ P_pre ∗
        live_fn_spec env TermPost callee Pre Post ∗
        (∀ rv, D_out -∗ Post rv -∗ live_place_pts T env { ptr := retPtr.widen none, aligned := true } (.own 1) rv retTy -∗
          live_place_pts T env { ptr := a0Ptr.widen none, aligned := true } (.own 1) a0Val a0Ty -∗
          cfg_region_wp env TermPost tid exits { stack := callers ++ [fr.jumpToBlock nb], state := .Enabled, unwind_payloads := up })) ⊢
      cfg_region_wp env TermPost tid exits { stack := callers ++ [fr], state := .Enabled, unwind_payloads := up } := by
  iintro ⟨Hret, Ha0, HP, Hfn, Hk⟩
  iapply (live_wp_call_frame hwide env TermPost tid exits callers fr up blk calleeName (.Ptr .FnPtr) conv
    [.ByValue (.Load (.Local a0Loc))] retLoc nb ub callee calleePtr retPtr retTy retTy Pre Post
    hblk hlen hterm hfret hgret hCalPtr hCalFrom hCalWf hCalLoc hCalConv hCalRet rfl hCompatRet
    iprop(live_place_pts T env { ptr := a0Ptr.widen none, aligned := true } (.own 1) a0Val a0Ty ∗ P_pre)
    (iprop(live_place_pts T env { ptr := a0Ptr.widen none, aligned := true } (.own 1) a0Val a0Ty ∗ D_out)) [(a0Val, a0Ty)] ?_ (by simp [hCalArgs]) ?_)
  · iintro ⟨Ha0, HP⟩; dsimp only [evalArgsWP]
    refine iwp_evalArgumentLang_byValue (threadWP env TermPost) NoErrPost tid { stack := callers ++ [fr], state := .Enabled, unwind_payloads := up } env (.Load (.Local a0Loc)) _ _ ?_
    iintro ⟨Ha0, HP⟩
    ihave Hld := iwp_evalValue_load_local_noSafePtrs_live (threadWP env TermPost) NoErrPost tid { stack := callers ++ [fr], state := .Enabled, unwind_payloads := up } env fr a0Loc a0Ty a0Ptr (.own 1) a0Val (Thread.curFrame_append_singleton ..) hfa0 hga0 hwf_a0 hno_a0 $$ Ha0
    iapply wpi_wand $$ Hld; iintro %res ⟨%hres, Ha0'⟩; subst hres; dsimp only
    icases live_place_pts_extract_val_valid env { ptr := a0Ptr.widen none, aligned := true } (.own 1) a0Val a0Ty $$ Ha0' with ⟨Ha0', #Hv⟩
    isplitr; { ipureintro; exact ⟨rfl, rfl⟩ }; isplitr; { dsimp only [listSep]; isplitr; { iexact Hv }; itrivial }
    icases hPack $$ HP with ⟨Hpre, HD_out⟩
    isplitl [Hpre]; { iexact Hpre }; iframe Ha0' HD_out
  · intro loc cval cty hc; rw [hCalArgs] at hc; simp only [List.zip_cons_cons, List.zip_nil_left, List.mem_singleton, Prod.mk.injEq] at hc
    rcases hc with ⟨rfl, rfl, rfl⟩; exact ⟨calA0Ty, hCalA0, hCompatArg, hwf_a0⟩
  · inext; isplitl [Hret]; { iexact Hret }; isplitl [Ha0 HP]; { iframe Ha0 HP }; isplitl [Hfn]; { iexact Hfn }
    iintro %rv ⟨Ha0', HD_out⟩ Hpost Hpret; iapply Hk $$ HD_out Hpost Hpret Ha0'

/-- Parametric MiniRust CFG `lfn_wp` proof for `<Arc<T> as Drop>::drop(&mut self)`:
    atomic `fetch_sub(1, Release)` → fast path (`prev ≠ 1`) returns immediately; slow path
    (`prev = 1`) fires `fence(Acquire)` + `arc_hi_drop_unshare` (`↑syncN ⊆ ⊤`) + `[HiPureDrop H_T]`
    element uninit + `arc_hi_drop_reassemble_uninit` + `Box::from_raw` + `Box::drop_glue`. -/
theorem arcDrop_lfn_wp (hwide : Target.WidePtrWf T)
    (H_T : HiTyRel T GF Eff₀ pc) [HiSend H_T] [HiSync H_T] [HiPureDrop H_T]
    (L : ArcInnerLayout T) (arcSem : SemTyInterp T GF pc) (br : ArcPtrBridge pc arcSem)
    (arcPt boxPointee : PointeeInfo) (TermPost : TerminationInfo → IProp GF)
    (func fetchSubFn fenceFn boxFromRawFn boxDropGlueFn : Function)
    (fetchSubName fenceName boxFromRawName boxDropGlueName : FnName)
    (ret a0 t_ptr t_old t_cmp t_fret t_box t_dg c_fs c_fr c_dg : LocalName)
    (b0 b_ok b_fast b_slow b_drop b_dg b_ret : BbName) (ub_fs ub_fn ub_fr ub_dg : Option BbName)
    (b_ok_pre bdrop_pre bdg_pre bret_pre : List Statement)
    (rawPtrTy boxTy u8Ty : Ty) (uSz : Size) (uAl : Align)
    (p : MrPlace) (x : H_T.HiTy)
    (hdata_eq : L.dataTy = H_T.semInterp.resolvedTy.ty) (hsized : H_T.semInterp.resolvedTy.pointee.layout.isSized = true)
    (harcPt_lay : arcPt.layout = .Sized (Target.ptrSize T) (Target.ptrAlign T))
    (hraw_ty : rawPtrTy = .Ptr (.Raw .None))
    (harc_ty : arcSem.resolvedTy.ty = .Tuple [(Size.ZERO, rawPtrTy)] (arcTupleHead T) none)
    (harc_lay : arcSem.resolvedTy.ty.layout? T = some (.Sized (Target.ptrSize T) (Target.ptrAlign T)))
    (hlay_in : L.innerTy.layout? T = some (.Sized L.innerSize L.innerAlign))
    (hbox : boxTy = stdBoxTy boxPointee) (hbx_lay : boxPointee.layout = .Sized L.innerSize L.innerAlign)
    (hlay_u : (Ty.Int (IntType.usizeTy T)).layout? T = some (.Sized uSz uAl))
    (hlay_unit : unitTy.layout? T = some (.Sized Size.ZERO Align.ONE))
    (hmr : ∀ ptr : MrThinPtr, br.mkMrVal ptr = .Tuple [.Ptr (ptr.widen none)])
    (hno_raw : rawPtrTy.hasNoSafePtrs = true) (hu8_ty : u8Ty = .Int ⟨.Unsigned, Size.fromBytesConst 1⟩)
    (hcompat_u : checkAbiCompatibility (.Int (IntType.usizeTy T)) (.Int (IntType.usizeTy T)) = .ret true)
    (hcompat_raw : checkAbiCompatibility rawPtrTy rawPtrTy = .ret true)
    (hcompat_box : checkAbiCompatibility boxTy boxTy = .ret true)
    (hcompat_unit : checkAbiCompatibility unitTy unitTy = .ret true)
    (hwf : func.Wf T pc.env.prog) (hargs : func.args = [a0]) (hret : func.ret = ret) (hstart : func.start = b0)
    (hnd : [ret, a0, t_ptr, t_old, t_cmp, t_fret, t_box, t_dg].Nodup)
    (hfret : func.locals.get ret = some unitTy) (hfa0 : func.locals.get a0 = some (.Ptr (.Ref .Mutable arcPt)))
    (hfptr : func.locals.get t_ptr = some rawPtrTy) (hfold : func.locals.get t_old = some (.Int (IntType.usizeTy T)))
    (hfcmp : func.locals.get t_cmp = some .Bool) (hffret : func.locals.get t_fret = some unitTy)
    (hfbox : func.locals.get t_box = some boxTy) (hfdg : func.locals.get t_dg = some unitTy)
    (hbb0 : func.blocks.get b0 = some ⟨[.Validate (.Local a0) true, .StorageLive t_ptr,
      .Assign (.Local t_ptr) (.Load (.Field (.Deref (.Load (.Local a0)) arcSem.resolvedTy.ty) 0)), .StorageLive t_old],
      .Call (.Constant (.FnPointer fetchSubName) (.Ptr .FnPtr)) func.calling_convention [.ByValue (.Load (.Local t_ptr))] (.Local t_old) (some b_ok) ub_fs, .Regular⟩)
    (hbbOk : func.blocks.get b_ok = some ⟨b_ok_pre ++ [.StorageLive t_cmp,
      .Assign (.Local t_cmp) (.BinOp (.Rel .Eq) (.Load (.Local t_old)) (.Constant (.Int 1) (.Int (IntType.usizeTy T))))],
      .Switch (.UnOp (.Cast (.Transmute u8Ty)) (.Load (.Local t_cmp))) ⟨[(0, b_fast)]⟩ b_slow, .Regular⟩)
    (hb_ok_pre : b_ok_pre = [] ∨ b_ok_pre = [.Validate (.Local t_old) false])
    (hbbFast : func.blocks.get b_fast = some ⟨[.StorageDead t_cmp, .StorageDead t_old, .StorageDead t_ptr, .Assign (.Local ret) (.Tuple [] unitTy)], .Return, .Regular⟩)
    (hbbSlow : func.blocks.get b_slow = some ⟨[.StorageLive t_fret],
      .Call (.Constant (.FnPointer fenceName) (.Ptr .FnPtr)) func.calling_convention [] (.Local t_fret) (some b_drop) ub_fn, .Regular⟩)
    (hbbDrop : func.blocks.get b_drop = some ⟨bdrop_pre ++ [.StorageDead t_fret, .StorageLive t_box],
      .Call (.Constant (.FnPointer boxFromRawName) (.Ptr .FnPtr)) func.calling_convention [.InPlace (.Local t_ptr)] (.Local t_box) (some b_dg) ub_fr, .Regular⟩)
    (hbdrop_pre : bdrop_pre = [] ∨ bdrop_pre = [.Validate (.Local t_fret) false])
    (hbbDg : func.blocks.get b_dg = some ⟨bdg_pre ++ [.StorageDead t_ptr, .StorageLive t_dg],
      .Call (.Constant (.FnPointer boxDropGlueName) (.Ptr .FnPtr)) func.calling_convention [.InPlace (.Local t_box)] (.Local t_dg) (some b_ret) ub_dg, .Regular⟩)
    (hbdg_pre : bdg_pre = [] ∨ bdg_pre = [.Validate (.Local t_box) false])
    (hbbRet : func.blocks.get b_ret = some ⟨bret_pre ++ [.StorageDead t_dg, .StorageDead t_box, .StorageDead t_cmp, .StorageDead t_old, .Assign (.Local ret) (.Tuple [] unitTy)], .Return, .Regular⟩)
    (hbret_pre : bret_pre = [] ∨ bret_pre = [.Validate (.Local t_dg) false])
    (fsPtr fnPtr frPtr dgPtr : ThinPointer (BasicProvenance Unit))
    (hFsPtr : pc.env.fn_ptrs.get fetchSubName = some fsPtr) (hFsFrom : (pc.env.fnFromPtr (.Ptr (fsPtr.widen none))).run = .ret (.ok fetchSubFn))
    (hFsWf : Function.Wf T fetchSubFn pc.env.prog) (hFsLoc : fetchSubFn.localsValidSize T = true) (hFsConv : func.calling_convention = fetchSubFn.calling_convention)
    (hFsRet : fetchSubFn.locals.get fetchSubFn.ret = some (.Int (IntType.usizeTy T))) (hFsArgs : fetchSubFn.args = [c_fs]) (hFsA0 : fetchSubFn.locals.get c_fs = some rawPtrTy)
    (hFnPtr : pc.env.fn_ptrs.get fenceName = some fnPtr) (hFnFrom : (pc.env.fnFromPtr (.Ptr (fnPtr.widen none))).run = .ret (.ok fenceFn))
    (hFnWf : Function.Wf T fenceFn pc.env.prog) (hFnLoc : fenceFn.localsValidSize T = true) (hFnConv : func.calling_convention = fenceFn.calling_convention)
    (hFnRet : fenceFn.locals.get fenceFn.ret = some unitTy) (hFnArgs : fenceFn.args = [])
    (hFrPtr : pc.env.fn_ptrs.get boxFromRawName = some frPtr) (hFrFrom : (pc.env.fnFromPtr (.Ptr (frPtr.widen none))).run = .ret (.ok boxFromRawFn))
    (hFrWf : Function.Wf T boxFromRawFn pc.env.prog) (hFrLoc : boxFromRawFn.localsValidSize T = true) (hFrConv : func.calling_convention = boxFromRawFn.calling_convention)
    (hFrRet : boxFromRawFn.locals.get boxFromRawFn.ret = some boxTy) (hFrArgs : boxFromRawFn.args = [c_fr]) (hFrA0 : boxFromRawFn.locals.get c_fr = some rawPtrTy)
    (hDgPtr : pc.env.fn_ptrs.get boxDropGlueName = some dgPtr) (hDgFrom : (pc.env.fnFromPtr (.Ptr (dgPtr.widen none))).run = .ret (.ok boxDropGlueFn))
    (hDgWf : Function.Wf T boxDropGlueFn pc.env.prog) (hDgLoc : boxDropGlueFn.localsValidSize T = true) (hDgConv : func.calling_convention = boxDropGlueFn.calling_convention)
    (hDgRet : boxDropGlueFn.locals.get boxDropGlueFn.ret = some unitTy) (hDgArgs : boxDropGlueFn.args = [c_dg]) (hDgA0 : boxDropGlueFn.locals.get c_dg = some boxTy)
    (hFsSpec : ∀ γt (ptr : MrThinPtr), ⊢@{IProp GF} live_fn_spec pc.env TermPost fetchSubFn
      (fun args => iprop(⌜args = [(.Ptr (ptr.widen none), rawPtrTy)]⌝ ∗ arcOwnRel H_T L arcSem br γt x (br.mkVal ptr)))
      (fun rv => iprop(∃ (prev : Nat) (id : AllocId),
        ⌜rv = .Int (Int.ofNat prev) ∧ 1 ≤ prev ∧ (IntType.usizeTy T).canRepresent (Int.ofNat prev) = true ∧
          ptr.provenance = some (id, ()) ∧ L.innerTy.Wf T pc.env.prog ∧
          (∀ f ∈ L.sizedFields, ∀ fsz fal, f.2.layout? T = some (.Sized fsz fal) → fal.isAligned (ptr.addr + f.1.bytes) = true)⌝ ∗
        (if prev = 1 then ∃ w_in u_in, stackSlotTok T id .Heap ptr.addr L.innerSize L.innerAlign ∗
          place_meta T (L.innerPlace ptr) L.innerTy id Size.ZERO ∗
          ([∗list] g ∈ tuplePaddingGaps T L.headLay L.sizedFields, ∃ pad_bs : List _root_.MiniRust.Iris.ByteVal, ⌜pad_bs.length = g.2.bytesNat⌝ ∗ live_slice_pts (T := T) id g.1 (.own 1) pad_bs) ∗
          live_place_pts T pc.env (L.countPlace ptr) (.own 1) (.Int 0) (.Int (IntType.usizeTy T)) ∗
          H_T.shrHiPlace γt 1 (L.dataPlace ptr) x w_in u_in else emp))))
    (hFnSpec : ⊢@{IProp GF} live_fn_spec pc.env TermPost fenceFn (fun args => iprop(⌜args = []⌝)) (fun rv => iprop(⌜rv = unitValue⌝)))
    (hFrSpec : ∀ (ptr : MrThinPtr), RawPtrValid T pc.env .None (ptr.widen none) →
      ⊢@{IProp GF} live_fn_spec pc.env TermPost boxFromRawFn (fun args => iprop(⌜args = [(.Ptr (ptr.widen none), rawPtrTy)]⌝)) (fun rv => iprop(⌜rv = .Ptr (ptr.widen none)⌝)))
    (hDgSpec : ∀ (id : AllocId) (ptr : MrThinPtr),
      ⊢@{IProp GF} live_fn_spec pc.env TermPost boxDropGlueFn
        (fun args => iprop(⌜args = [(.Ptr (ptr.widen none), boxTy)]⌝ ∗ stackSlotTok T id .Heap ptr.addr L.innerSize L.innerAlign ∗ live_place_pts_uninit T pc.env (L.innerPlace ptr) (.own 1) L.innerTy))
        (fun rv => iprop(⌜rv = unitValue⌝))) :
    ⊢@{IProp GF} lfn_wp pc TermPost func (arcDropMutSpec H_T L arcSem br arcPt p x) := by
  refine arc_lfn_wp_of_pool_sub pc TermPost func _ _ ?_; intro γt F_all _
  have hwf_ret := (Function.wf_locals_get hwf hfret).1; have hwf_a0 := (Function.wf_locals_get hwf hfa0).1
  have hwf_raw := (Function.wf_locals_get hwf hfptr).1; have hwf_u := (Function.wf_locals_get hwf hfold).1
  have hwf_b := (Function.wf_locals_get hwf hfcmp).1; have hwf_box := (Function.wf_locals_get hwf hfbox).1
  have hlay_a0 : (Ty.Ptr (.Ref .Mutable arcPt)).layout? T = some (.Sized (Target.ptrSize T) (Target.ptrAlign T)) :=
    box_ptr_layout?_none (.Ref .Mutable arcPt) (by simp [PtrType.metaKind, LayoutStrategy.metaKind, harcPt_lay])
  have hlay_raw : rawPtrTy.layout? T = some (.Sized (Target.ptrSize T) (Target.ptrAlign T)) := by rw [hraw_ty]; rfl
  have hlay_box : boxTy.layout? T = some (.Sized (Target.ptrSize T) (Target.ptrAlign T)) := by rw [hbox]; exact box_ptr_layout?_none (.Box boxPointee) (by simp [PtrType.metaKind, LayoutStrategy.metaKind, hbx_lay])
  have hlay_b : Ty.Bool.layout? T = some (.Sized ⟨1⟩ ⟨0⟩) := rfl
  have hsz_raw := ty_wf_layout_sized_validSize T pc.env.prog rawPtrTy _ _ hwf_raw hlay_raw
  have hsz_u := ty_wf_layout_sized_validSize T pc.env.prog (.Int (IntType.usizeTy T)) _ _ hwf_u hlay_u
  have hsz_b := ty_wf_layout_sized_validSize T pc.env.prog .Bool ⟨1⟩ ⟨0⟩ hwf_b hlay_b
  have hsz_unit := ty_wf_layout_sized_validSize T pc.env.prog unitTy Size.ZERO Align.ONE hwf_ret hlay_unit
  have hsz_box := ty_wf_layout_sized_validSize T pc.env.prog boxTy _ _ hwf_box hlay_box
  have hno_u : (Ty.Int (IntType.usizeTy T)).hasNoSafePtrs = true := by simp [Ty.hasNoSafePtrs]
  have hno_unit : unitTy.hasNoSafePtrs = true := by simp [unitTy, Ty.hasNoSafePtrs, Ty.hasNoSafePtrsFields]
  have hne_ptr : t_ptr ≠ ret ∧ t_ptr ≠ a0 := ⟨by rintro rfl; simp at hnd, by rintro rfl; simp at hnd⟩
  have hne_old : t_old ≠ t_ptr ∧ t_old ≠ ret ∧ t_old ≠ a0 := ⟨by rintro rfl; simp at hnd, by rintro rfl; simp at hnd, by rintro rfl; simp at hnd⟩
  have hne_cmp : t_cmp ≠ t_old ∧ t_cmp ≠ t_ptr ∧ t_cmp ≠ ret ∧ t_cmp ≠ a0 := ⟨by rintro rfl; simp at hnd, by rintro rfl; simp at hnd, by rintro rfl; simp at hnd, by rintro rfl; simp at hnd⟩
  have hne_fret : t_fret ≠ t_cmp ∧ t_fret ≠ t_old ∧ t_fret ≠ t_ptr ∧ t_fret ≠ ret ∧ t_fret ≠ a0 := ⟨by rintro rfl; simp at hnd, by rintro rfl; simp at hnd, by rintro rfl; simp at hnd, by rintro rfl; simp at hnd, by rintro rfl; simp at hnd⟩
  have hne_box : t_box ≠ t_fret ∧ t_box ≠ t_cmp ∧ t_box ≠ t_old ∧ t_box ≠ t_ptr ∧ t_box ≠ ret ∧ t_box ≠ a0 := ⟨by rintro rfl; simp at hnd, by rintro rfl; simp at hnd, by rintro rfl; simp at hnd, by rintro rfl; simp at hnd, by rintro rfl; simp at hnd, by rintro rfl; simp at hnd⟩
  have hne_dg : t_dg ≠ t_box ∧ t_dg ≠ t_fret ∧ t_dg ≠ t_cmp ∧ t_dg ≠ t_old ∧ t_dg ≠ t_ptr ∧ t_dg ≠ ret ∧ t_dg ≠ a0 := ⟨by rintro rfl; simp at hnd, by rintro rfl; simp at hnd, by rintro rfl; simp at hnd, by rintro rfl; simp at hnd, by rintro rfl; simp at hnd, by rintro rfl; simp at hnd, by rintro rfl; simp at hnd⟩
  unfold live_fn_spec live_fn_wp; imodintro
  iintro %tid %callers %caller_fr %nb %ub %caller_ret_ptr %st %up %callee_fr %ret_ptr %arg_ptrs %args %callee_ret_ty %hp ⟨⟨%ptr, %⟨ha_eq, hp_al, hp_meta⟩, Hpts_p, #Hinb_p, Hown_arc⟩, Hpool⟩ Hret_fr Hargs_fr HdstU Hcont
  subst ha_eq; rcases hp with ⟨rfl, hret_ty, rfl, hspa, hnb_start, hns0, hex, hperm, _, hlen2, hsorted⟩
  rw [hret, hfret] at hret_ty; cases hret_ty
  rcases arg_ptrs with _ | ⟨p0, _ | _⟩
  · simp at hlen2
  · icases live_frame_ret_pts_unpack pc.env callee_fr ret_ptr unitTy Size.ZERO Align.ONE hlay_unit $$ Hret_fr with ⟨%id_ret, %⟨_, hprov_ret, _, _, _⟩, Htok_ret, Hun_ret⟩
    icases live_frame_args_pts_cons pc.env callee_fr callee_fr.func.args a0 [] hargs p0 [] (.Ptr p.ptr, .Ptr (.Ref .Mutable arcPt)) [] $$ Hargs_fr with ⟨Harg0, _⟩
    icases live_frame_arg_pts_unpack pc.env callee_fr a0 p0 (.Ptr p.ptr) (.Ptr (.Ref .Mutable arcPt)) (.Ptr (.Ref .Mutable arcPt)) (Target.ptrSize T) (Target.ptrAlign T) hfa0 hlay_a0 $$ Harg0 with ⟨%id0, %⟨_, _, hprov0, _, _, _⟩, Htok0, Hp0⟩
    icases live_place_pts_extract_layout pc.env p (.own 1) (br.mkMrVal ptr) arcSem.resolvedTy.ty $$ Hpts_p with ⟨%_, %_, %⟨hlay_p, _, hp_align, _⟩, Hpts_p⟩
    rw [harc_lay] at hlay_p; cases (LayoutStrategy.Sized.inj (Option.some.inj hlay_p)).2
    have h_valid_lem : live_place_pts T pc.env p (.own 1) (br.mkMrVal ptr) arcSem.resolvedTy.ty ⊢@{IProp GF}
        live_place_pts T pc.env p (.own 1) (br.mkMrVal ptr) arcSem.resolvedTy.ty ∗ ⌜RawPtrValid T pc.env .None (ptr.widen none)⌝ := by
      iintro H
      have hpts_raw := (arc_tuple1_zero_pts_iff (GF := GF) pc.env p (.own 1) (.Ptr (ptr.widen none)) rawPtrTy arcSem.resolvedTy.ty (arcTupleHead T) (Target.ptrSize T) (Target.ptrAlign T) harc_ty hlay_raw harc_lay hp_align hp_meta).mp
      have hpts_back := (arc_tuple1_zero_pts_iff (GF := GF) pc.env p (.own 1) (.Ptr (ptr.widen none)) rawPtrTy arcSem.resolvedTy.ty (arcTupleHead T) (Target.ptrSize T) (Target.ptrAlign T) harc_ty hlay_raw harc_lay hp_align hp_meta).mpr
      irevert H; rw [hmr ptr]; iintro H; ihave Hr := hpts_raw $$ H
      icases live_place_pts_extract_val_valid pc.env p (.own 1) (.Ptr (ptr.widen none)) rawPtrTy $$ Hr with ⟨Hr, #Hv⟩
      icases (show val_valid T pc.env (.Ptr (ptr.widen none)) rawPtrTy ⊢@{IProp GF} ⌜RawPtrValid T pc.env .None (ptr.widen none)⌝ from by
        rw [hraw_ty]; unfold val_valid ptr_valid PtrType.safePointee; iintro ⟨%h1, _⟩; ipureintro; exact ⟨h1, trivial⟩) $$ Hv with %hvalid
      isplitl [Hr]; { iapply hpts_back $$ Hr }; ipureintro; exact hvalid
    icases h_valid_lem $$ Hpts_p with ⟨Hpts_p, %hptr_valid⟩
    rw [show callers ++ [caller_fr, callee_fr] = (callers ++ [caller_fr]) ++ [callee_fr] by simp [List.append_assoc]]
    iapply (cfg_region_wp_adequacy pc.env TermPost tid (fun _ _ => iprop(False)) { stack := (callers ++ [caller_fr]) ++ [callee_fr], state := .Enabled, unwind_payloads := up })
    isplitr []
    · let mkFr (locs : SpecMap LocalName (ThinPointer (BasicProvenance Unit))) (bb : BbName) (ns : Int) : StackFrame (BasicMem T) :=
        ⟨callee_fr.func, locs, .BackToCaller (some nb) ub caller_ret_ptr, bb, ns, ()⟩
      have hnb_b0 : callee_fr.next_block = b0 := hnb_start.trans hstart
      have hfr0_eq : callee_fr = mkFr callee_fr.locals b0 0 := by cases callee_fr; dsimp only [mkFr] at hspa hnb_b0 hns0 hex ⊢; subst hspa hnb_b0 hns0 hex; rfl
      rw [hfr0_eq]
      have hperm0 : callee_fr.locals.entries.Perm [(ret, ret_ptr), (a0, p0)] := by rw [hret, hargs] at hperm; exact hperm
      have hget0_a0 : callee_fr.locals.get a0 = some p0 := specMap_get_of_perm_sorted hsorted hperm0 (by simp)
      icases live_place_pts_extract_val_valid pc.env { ptr := p0.widen none, aligned := true } (.own 1) (.Ptr p.ptr) (.Ptr (.Ref .Mutable arcPt)) $$ Hp0 with ⟨Hp0, #Hv_p0⟩
      icases (show val_valid T pc.env (.Ptr p.ptr) (.Ptr (.Ref .Mutable arcPt)) ⊢@{IProp GF} ⌜SpecInt.inBounds p.ptr.thin_pointer.addr .Unsigned (Target.ptrSize T) = true ∧ p.ptr.thin_pointer.addr ≠ 0⌝ from by
        unfold val_valid ptr_valid PtrType.safePointee; iintro ⟨%hinb, _, %_, %_, %⟨_, _, _, hnz, _, _⟩⟩; ipureintro; exact ⟨hinb, hnz⟩) $$ Hv_p0 with %⟨hp_inb, hp_nz⟩
      have hp_pos : 0 < p.ptr.thin_pointer.addr := Int.lt_iff_le_and_ne.mpr ⟨((specInt_inBounds_unsigned_iff (specInt_inBounds_pos_raw hp_inb)).mp hp_inb).1, Ne.symm hp_nz⟩
      have hd_arc : iprop(live_place_pts T pc.env p (.own 1) (br.mkMrVal ptr) arcSem.resolvedTy.ty ∗ live_place_inbounds T p (Target.ptrSize T)) ⊢@{IProp GF}
          WPi (embedLangStep tid (pc.env.checkValueDerefLang (.Ptr p.ptr) (.Ptr (.Ref .Mutable arcPt))).run) @> langH T (threadWP pc.env TermPost) NoErrPost; ⊤
            {{ fun () => iprop(live_place_pts T pc.env p (.own 1) (br.mkMrVal ptr) arcSem.resolvedTy.ty ∗ live_place_inbounds T p (Target.ptrSize T)) }} :=
        live_checkValueDeref_ptr_sized (threadWP pc.env TermPost) NoErrPost tid pc.env p (.own 1) (br.mkMrVal ptr) arcSem.resolvedTy.ty (.Ref .Mutable arcPt) arcPt (Target.ptrSize T) (Target.ptrAlign T) rfl (by rw [harcPt_lay, hp_meta]; rfl) harc_lay
      -- [b0.0] Validate a0
      iapply (live_wp_validate_local_ptr hwide pc.env TermPost tid (fun _ _ => iprop(False)) (callers ++ [caller_fr]) (mkFr callee_fr.locals b0 0) up _ a0 true (.Ptr (.Ref .Mutable arcPt)) p0 (.Ptr p.ptr) _ hbb0 rfl rfl hfa0 hget0_a0 hwf_a0 hd_arc)
      inext; isplitl [Hp0]; { iexact Hp0 }; isplitl [Hpts_p]; { isplitl [Hpts_p]; { iexact Hpts_p }; iexact Hinb_p }; iintro Hp0 ⟨Hpts_p, _⟩
      -- [b0.1] StorageLive t_ptr
      have hnone_ptr : callee_fr.locals.get t_ptr = none := specMap_get_none_of_perm_not_mem hsorted hperm0 fun v hm => by simp only [List.mem_cons, List.not_mem_nil, _root_.or_false, Prod.mk.injEq] at hm; rcases hm with ⟨rfl, _⟩ | ⟨rfl, _⟩; exact hne_ptr.1 rfl; exact hne_ptr.2 rfl
      rw [show ({ mkFr callee_fr.locals b0 0 with next_stmt := (mkFr callee_fr.locals b0 0).next_stmt + 1 } : StackFrame (BasicMem T)) = mkFr callee_fr.locals b0 1 from rfl]
      iapply (live_wp_storageLive_fresh pc.env TermPost tid (fun _ _ => iprop(False)) (callers ++ [caller_fr]) (mkFr callee_fr.locals b0 1) up _ t_ptr rawPtrTy (Target.ptrSize T) (Target.ptrAlign T) hbb0 rfl rfl hfptr hlay_raw hnone_ptr hsz_raw)
      inext; iintro %id_ptr %ba_ptr %_ Htok_ptr Hun_ptr
      let pt_ptr : ThinPointer (BasicProvenance Unit) := { addr := ba_ptr, provenance := some (id_ptr, ()) }
      let locs1 := callee_fr.locals.insertOnly t_ptr pt_ptr
      have hsorted1 := specMapSorted_insertOnly _ t_ptr pt_ptr hsorted
      have hperm1 := (LLBC.specMap_perm_insertOnly_of_get_none _ t_ptr pt_ptr hnone_ptr).trans (List.Perm.cons _ hperm0)
      rw [show ({ mkFr callee_fr.locals b0 1 with locals := locs1, next_stmt := (mkFr callee_fr.locals b0 1).next_stmt + 1 } : StackFrame (BasicMem T)) = mkFr locs1 b0 2 from rfl]
      -- [b0.2] t_ptr := Load (Field (Deref (Load a0)) 0)
      have hstep_ld_ptr : ▷ (live_place_pts_uninit T pc.env { ptr := pt_ptr.widen none, aligned := true } (.own 1) rawPtrTy ∗
          live_place_pts T pc.env { ptr := p0.widen none, aligned := true } (.own 1) (.Ptr p.ptr) (.Ptr (.Ref .Mutable arcPt)) ∗
          live_place_pts T pc.env p (.own 1) (br.mkMrVal ptr) arcSem.resolvedTy.ty ∗ live_place_inbounds T p (Target.ptrSize T) ∗
          (live_place_pts T pc.env { ptr := pt_ptr.widen none, aligned := true } (.own 1) (.Ptr (ptr.widen none)) rawPtrTy -∗
            live_place_pts T pc.env { ptr := p0.widen none, aligned := true } (.own 1) (.Ptr p.ptr) (.Ptr (.Ref .Mutable arcPt)) -∗
            live_place_pts T pc.env p (.own 1) (br.mkMrVal ptr) arcSem.resolvedTy.ty -∗
            cfg_region_wp pc.env TermPost tid (fun _ _ => iprop(False)) { stack := (callers ++ [caller_fr]) ++ [mkFr locs1 b0 3], state := .Enabled, unwind_payloads := up })) ⊢
          cfg_region_wp pc.env TermPost tid (fun _ _ => iprop(False)) { stack := (callers ++ [caller_fr]) ++ [mkFr locs1 b0 2], state := .Enabled, unwind_payloads := up } := by
        refine live_wp_assign_place_uninit pc.env TermPost tid (fun _ _ => iprop(False)) (callers ++ [caller_fr]) (mkFr locs1 b0 2) up _ (.Local t_ptr) (.Load (.Field (.Deref (.Load (.Local a0)) arcSem.resolvedTy.ty) 0)) _ hbb0 rfl rfl ?_
        iintro ⟨Hun_p, Hp0', Hpp', #Hinb_p', Hk⟩
        let th1 : Thread (BasicMem T) := { stack := (callers ++ [caller_fr]) ++ [mkFr locs1 b0 2], state := .Enabled, unwind_payloads := up }
        ihave Hpl := iwp_evalPlace_local (threadWP pc.env TermPost) NoErrPost tid (Ms := ⊤) th1 pc.env t_ptr (mkFr locs1 b0 2) rawPtrTy pt_ptr (Thread.curFrame_append_singleton ..) hfptr (specMap_get_of_perm_sorted hsorted1 hperm1 (by simp)) $$ []; { itrivial }
        iapply wpi_wand $$ Hpl; iintro %r1 %hr1; subst hr1; dsimp only
        ihave Hld := arc_evalValue_load_arc_field0_own TermPost tid H_T arcSem br p ptr th1 (mkFr locs1 b0 2) a0 p0 arcPt rawPtrTy (Thread.curFrame_append_singleton ..) hfa0 (specMap_get_of_perm_sorted hsorted1 hperm1 (by simp)) hp_al hp_meta hp_pos hp_align hp_inb hwf_a0 harcPt_lay hraw_ty harc_ty harc_lay (hmr ptr) hd_arc $$ [Hp0' Hpp']; { isplitl [Hp0']; { iexact Hp0' }; isplitl [Hpp']; { iexact Hpp' }; iexact Hinb_p' }
        iapply wpi_wand $$ Hld; iintro %r2 ⟨%hr2, Hp0'', Hpp'', _⟩; obtain ⟨hr2a, hr2b⟩ := hr2; rw [hr2a, hr2b]; dsimp only
        isplitr; { ipureintro; exact ⟨rfl, hwide, hwf_raw⟩ }; isplitl [Hun_p]; { iexact Hun_p }
        isplitr; { unfold val_valid ptr_valid PtrType.safePointee; rw [hraw_ty]; isplitr; { ipureintro; exact hptr_valid.1 }; isplitr; { ipureintro; exact hptr_valid.2 }; itrivial }
        iintro Hpt_ptr; iexists (callers ++ [caller_fr]), (mkFr locs1 b0 2); isplitr; { ipureintro; exact ⟨rfl, rfl⟩ }
        rw [show ({ mkFr locs1 b0 2 with next_stmt := (mkFr locs1 b0 2).next_stmt + 1 } : StackFrame (BasicMem T)) = mkFr locs1 b0 3 from rfl]
        iapply Hk $$ Hpt_ptr Hp0'' Hpp''
      iapply hstep_ld_ptr; inext; isplitl [Hun_ptr]; { iexact Hun_ptr }; isplitl [Hp0]; { iexact Hp0 }; isplitl [Hpts_p]; { iexact Hpts_p }; isplitr; { iexact Hinb_p }; iintro Hpt_ptr Hp0 Hpts_p
      -- [b0.3] StorageLive t_old
      have hnone_old : locs1.get t_old = none := specMap_get_none_of_perm_not_mem hsorted1 hperm1 fun v hm => by simp only [List.mem_cons, List.not_mem_nil, _root_.or_false, Prod.mk.injEq] at hm; rcases hm with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩; exact hne_old.1 rfl; exact hne_old.2.1 rfl; exact hne_old.2.2 rfl
      iapply (live_wp_storageLive_fresh pc.env TermPost tid (fun _ _ => iprop(False)) (callers ++ [caller_fr]) (mkFr locs1 b0 3) up _ t_old (.Int (IntType.usizeTy T)) uSz uAl hbb0 rfl rfl hfold hlay_u hnone_old hsz_u)
      inext; iintro %id_old %ba_old %_ Htok_old Hun_old
      let pt_old : ThinPointer (BasicProvenance Unit) := { addr := ba_old, provenance := some (id_old, ()) }
      let locs2 := locs1.insertOnly t_old pt_old
      have hsorted2 := specMapSorted_insertOnly _ t_old pt_old hsorted1
      have hperm2 := (LLBC.specMap_perm_insertOnly_of_get_none _ t_old pt_old hnone_old).trans (List.Perm.cons _ hperm1)
      rw [show ({ mkFr locs1 b0 3 with locals := locs2, next_stmt := (mkFr locs1 b0 3).next_stmt + 1 } : StackFrame (BasicMem T)) = mkFr locs2 b0 4 from rfl]
      -- [b0.call] t_old := fetchSub(Copy t_ptr)
      icases live_place_pts_extract_val_valid pc.env { ptr := pt_ptr.widen none, aligned := true } (.own 1) (.Ptr (ptr.widen none)) rawPtrTy $$ Hpt_ptr with ⟨Hpt_ptr, #Hv_raw⟩
      iapply (arc_step_call1_byValue_local_noSafe hwide pc.env TermPost tid (fun _ _ => iprop(False)) (callers ++ [caller_fr]) (mkFr locs2 b0 4) up _ fetchSubName callee_fr.func.calling_convention t_ptr t_old b_ok ub_fs fetchSubFn fsPtr c_fs pt_ptr pt_old rawPtrTy rawPtrTy (.Int (IntType.usizeTy T)) (.Ptr (ptr.widen none)) (arcOwnRel H_T L arcSem br γt x (br.mkVal ptr)) iprop(emp)
        (fun args => iprop(⌜args = [(.Ptr (ptr.widen none), rawPtrTy)]⌝ ∗ arcOwnRel H_T L arcSem br γt x (br.mkVal ptr)))
        (fun rv => iprop(∃ (prev : Nat) (id : AllocId),
          ⌜rv = .Int (Int.ofNat prev) ∧ 1 ≤ prev ∧ (IntType.usizeTy T).canRepresent (Int.ofNat prev) = true ∧ ptr.provenance = some (id, ()) ∧ L.innerTy.Wf T pc.env.prog ∧ (∀ f ∈ L.sizedFields, ∀ fsz fal, f.2.layout? T = some (.Sized fsz fal) → fal.isAligned (ptr.addr + f.1.bytes) = true)⌝ ∗
          (if prev = 1 then ∃ w_in u_in, stackSlotTok T id .Heap ptr.addr L.innerSize L.innerAlign ∗ place_meta T (L.innerPlace ptr) L.innerTy id Size.ZERO ∗
            ([∗list] g ∈ tuplePaddingGaps T L.headLay L.sizedFields, ∃ pad_bs : List _root_.MiniRust.Iris.ByteVal, ⌜pad_bs.length = g.2.bytesNat⌝ ∗ live_slice_pts (T := T) id g.1 (.own 1) pad_bs) ∗
            live_place_pts T pc.env (L.countPlace ptr) (.own 1) (.Int 0) (.Int (IntType.usizeTy T)) ∗ H_T.shrHiPlace γt 1 (L.dataPlace ptr) x w_in u_in else emp)))
        hbb0 rfl rfl hfptr (specMap_get_of_perm_sorted hsorted2 hperm2 (by simp)) hwf_raw hno_raw hfold (specMap_get_of_perm_sorted hsorted2 hperm2 (by simp))
        hFsPtr hFsFrom hFsWf hFsLoc hFsConv hFsRet hFsArgs hFsA0 hcompat_u hcompat_raw (by iintro Ho; isplitl [Ho]; { isplitr; { ipureintro; rfl }; iexact Ho }; itrivial))
      inext; isplitl [Hun_old]; { iexact Hun_old }; isplitl [Hpt_ptr]; { iexact Hpt_ptr }; isplitl [Hown_arc]; { iexact Hown_arc }; isplitr; { iapply hFsSpec γt ptr }
      iintro %rv_fs _ ⟨%prev, %id, %⟨hrv_fs, hle1, hprevRep, hprov, hwf_in, hal_fs⟩, Hres_opt⟩ Hpt_old Hpt_ptr; subst hrv_fs
      have hjbOk : (mkFr locs2 b0 4).jumpToBlock b_ok = mkFr locs2 b_ok 0 := rfl; rw [hjbOk]
      icases live_place_pts_extract_val_valid pc.env { ptr := pt_old.widen none, aligned := true } (.own 1) (.Int (Int.ofNat prev)) (.Int (IntType.usizeTy T)) $$ Hpt_old with ⟨Hpt_old, #Hv_old⟩
      have hd_old : (val_valid T pc.env (.Int (Int.ofNat prev)) (.Int (IntType.usizeTy T)) : IProp GF) ⊢@{IProp GF} WPi (embedLangStep tid (pc.env.checkValueDerefLang (.Int (Int.ofNat prev)) (.Int (IntType.usizeTy T))).run) @> langH T (threadWP pc.env TermPost) NoErrPost; ⊤ {{ fun () => val_valid T pc.env (.Int (Int.ofNat prev)) (.Int (IntType.usizeTy T)) }} := by
        iintro #Hv; ihave Hdf := iwp_checkValueDerefLang_of_noSafePtrs (threadWP pc.env TermPost) NoErrPost tid (Ms := ⊤) pc.env (.Int (Int.ofNat prev)) (.Int (IntType.usizeTy T)) hno_u $$ Hv; iapply wpi_wand $$ Hdf; iintro %_ _; iexact Hv
      have hstep_ok_pre : (live_place_pts T pc.env { ptr := pt_old.widen none, aligned := true } (.own 1) (.Int (Int.ofNat prev)) (.Int (IntType.usizeTy T)) ∗ val_valid T pc.env (.Int (Int.ofNat prev)) (.Int (IntType.usizeTy T)) ∗
          (live_place_pts T pc.env { ptr := pt_old.widen none, aligned := true } (.own 1) (.Int (Int.ofNat prev)) (.Int (IntType.usizeTy T)) -∗
            cfg_region_wp pc.env TermPost tid (fun _ _ => iprop(False)) { stack := (callers ++ [caller_fr]) ++ [mkFr locs2 b_ok b_ok_pre.length], state := .Enabled, unwind_payloads := up })) ⊢
          cfg_region_wp pc.env TermPost tid (fun _ _ => iprop(False)) { stack := (callers ++ [caller_fr]) ++ [mkFr locs2 b_ok 0], state := .Enabled, unwind_payloads := up } := by
        iintro ⟨Hp, #Hv, Hk⟩; rcases hb_ok_pre with rfl | rfl
        · iapply Hk $$ Hp
        · iapply (live_wp_validate_local_ptr hwide pc.env TermPost tid (fun _ _ => iprop(False)) (callers ++ [caller_fr]) (mkFr locs2 b_ok 0) up _ t_old false (.Int (IntType.usizeTy T)) pt_old (.Int (Int.ofNat prev)) (val_valid T pc.env (.Int (Int.ofNat prev)) (.Int (IntType.usizeTy T))) hbbOk rfl rfl hfold (specMap_get_of_perm_sorted hsorted2 hperm2 (by simp)) hwf_u hd_old)
          inext; isplitl [Hp]; { iexact Hp }; isplitr; { iexact Hv }; iintro Hp' _
          rw [show ({ mkFr locs2 b_ok 0 with next_stmt := (mkFr locs2 b_ok 0).next_stmt + 1 } : StackFrame (BasicMem T)) = mkFr locs2 b_ok [Statement.Validate (.Local t_old) false].length from rfl]
          iapply Hk $$ Hp'
      iapply hstep_ok_pre; isplitl [Hpt_old]; { iexact Hpt_old }; isplitr; { iexact Hv_old }; iintro Hpt_old
      -- [b_ok] StorageLive t_cmp, t_cmp := t_old == 1, Switch t_cmp
      have hnone_cmp : locs2.get t_cmp = none := specMap_get_none_of_perm_not_mem hsorted2 hperm2 fun v hm => by simp only [List.mem_cons, List.not_mem_nil, _root_.or_false, Prod.mk.injEq] at hm; rcases hm with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩; exact hne_cmp.1 rfl; exact hne_cmp.2.1 rfl; exact hne_cmp.2.2.1 rfl; exact hne_cmp.2.2.2 rfl
      iapply (live_wp_storageLive_fresh pc.env TermPost tid (fun _ _ => iprop(False)) (callers ++ [caller_fr]) (mkFr locs2 b_ok b_ok_pre.length) up _ t_cmp .Bool ⟨1⟩ ⟨0⟩ hbbOk (by rcases hb_ok_pre with rfl | rfl <;> simp [mkFr, SpecList.len]) (by rcases hb_ok_pre with rfl | rfl <;> rfl) hfcmp hlay_b hnone_cmp hsz_b)
      inext; iintro %id_cmp %ba_cmp %_ Htok_cmp Hun_cmp
      let pt_cmp : ThinPointer (BasicProvenance Unit) := { addr := ba_cmp, provenance := some (id_cmp, ()) }
      let locs3 := locs2.insertOnly t_cmp pt_cmp
      have hsorted3 := specMapSorted_insertOnly _ t_cmp pt_cmp hsorted2
      have hperm3 := (LLBC.specMap_perm_insertOnly_of_get_none _ t_cmp pt_cmp hnone_cmp).trans (List.Perm.cons _ hperm2)
      rw [show ({ mkFr locs2 b_ok ↑b_ok_pre.length with locals := locs3, next_stmt := (mkFr locs2 b_ok ↑b_ok_pre.length).next_stmt + 1 } : StackFrame (BasicMem T)) = mkFr locs3 b_ok (b_ok_pre.length + 1) from rfl]
      iapply (live_wp_assign_binop_rel_lc_uninit hwide pc.env TermPost tid (fun _ _ => iprop(False)) (callers ++ [caller_fr]) (mkFr locs3 b_ok (b_ok_pre.length + 1)) up _ t_cmp .Eq t_old 1 (IntType.usizeTy T) pt_cmp pt_old (.own 1) (Int.ofNat prev)
        hbbOk (by rcases hb_ok_pre with rfl | rfl <;> simp [mkFr, SpecList.len]) (by rcases hb_ok_pre with rfl | rfl <;> rfl) hfcmp hfold (specMap_get_of_perm_sorted hsorted3 hperm3 (by simp)) (specMap_get_of_perm_sorted hsorted3 hperm3 (by simp)) hwf_b hwf_u (by intro h; cases h))
      inext; isplitl [Hun_cmp]; { iexact Hun_cmp }; isplitl [Hpt_old]; { iexact Hpt_old }; iintro Hpt_cmp Hpt_old
      rw [show ({ mkFr locs3 b_ok (↑b_ok_pre.length + 1) with next_stmt := (mkFr locs3 b_ok (↑b_ok_pre.length + 1)).next_stmt + 1 } : StackFrame (BasicMem T)) = mkFr locs3 b_ok (b_ok_pre.length + 2) from by dsimp only [mkFr]; rcases hb_ok_pre with rfl | rfl <;> simp]
      have hbbOk_sw := hbbOk; rw [hu8_ty] at hbbOk_sw
      iapply (live_wp_switch_bool_transmute pc.env TermPost tid (fun _ _ => iprop(False)) (callers ++ [caller_fr]) (mkFr locs3 b_ok (b_ok_pre.length + 2)) up _ t_cmp ⟨[(0, b_fast)]⟩ b_slow b_slow b_fast pt_cmp (.own 1) (evalIntRelBool .Eq (Int.ofNat prev) 1)
        hbbOk_sw (by rcases hb_ok_pre with rfl | rfl <;> simp [mkFr, SpecList.len]) rfl rfl rfl hfcmp (specMap_get_of_perm_sorted hsorted3 hperm3 (by simp)) hwf_b)
      inext; isplitl [Hpt_cmp]; { iexact Hpt_cmp }
      isplit
      · -- Branch 1 (`prev = 1`, `b_slow`): fence(Acquire) + unshare + element uninit + reassemble + Box::from_raw + Box::drop_glue
        iintro %heval_t Hpt_cmp
        have hprev1 : prev = 1 := by
          have hb : evalIntRelBool .Eq (Int.ofNat prev) 1 = true := heval_t
          change decide ((Int.ofNat prev : Int) = 1) = true at hb; exact Int.ofNat.inj (of_decide_eq_true hb)
        subst hprev1; irevert Hres_opt; simp only [↓reduceIte]; iintro Hres_opt
        icases Hres_opt with ⟨%w_in, %u_in, Hslot, #Hmeta_in, Hpad_in, Hcnt0, Hshr_in⟩
        have hjbS : (mkFr locs3 b_ok (↑b_ok_pre.length + 2)).jumpToBlock b_slow = mkFr locs3 b_slow 0 := rfl; rw [hjbS]
        have hnone_fret : locs3.get t_fret = none := specMap_get_none_of_perm_not_mem hsorted3 hperm3 fun v hm => by simp only [List.mem_cons, List.not_mem_nil, _root_.or_false, Prod.mk.injEq] at hm; rcases hm with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩; exact hne_fret.1 rfl; exact hne_fret.2.1 rfl; exact hne_fret.2.2.1 rfl; exact hne_fret.2.2.2.1 rfl; exact hne_fret.2.2.2.2 rfl
        iapply (live_wp_storageLive_fresh pc.env TermPost tid (fun _ _ => iprop(False)) (callers ++ [caller_fr]) (mkFr locs3 b_slow 0) up _ t_fret unitTy Size.ZERO Align.ONE hbbSlow rfl rfl hffret hlay_unit hnone_fret hsz_unit)
        inext; iintro %id_fn %ba_fn %_ Htok_fn Hun_fn
        let pt_fn : ThinPointer (BasicProvenance Unit) := { addr := ba_fn, provenance := some (id_fn, ()) }
        let locs4 := locs3.insertOnly t_fret pt_fn
        have hsorted4 := specMapSorted_insertOnly _ t_fret pt_fn hsorted3
        have hperm4 := (LLBC.specMap_perm_insertOnly_of_get_none _ t_fret pt_fn hnone_fret).trans (List.Perm.cons _ hperm3)
        rw [show ({ mkFr locs3 b_slow 0 with locals := locs4, next_stmt := (mkFr locs3 b_slow 0).next_stmt + 1 } : StackFrame (BasicMem T)) = mkFr locs4 b_slow 1 from rfl]
        iapply (arc_step_call0_unit hwide pc.env TermPost tid (fun _ _ => iprop(False)) (callers ++ [caller_fr]) (mkFr locs4 b_slow 1) up _ fenceName callee_fr.func.calling_convention t_fret b_drop ub_fn fenceFn fnPtr pt_fn unitTy
          hbbSlow rfl rfl hffret (specMap_get_of_perm_sorted hsorted4 hperm4 (by simp)) hFnPtr hFnFrom hFnWf hFnLoc hFnConv hFnRet hFnArgs hcompat_unit)
        inext; isplitl [Hun_fn]; { iexact Hun_fn }; isplitr; { iapply hFnSpec }; iintro Hpt_fn
        have hjbD : (mkFr locs4 b_slow 1).jumpToBlock b_drop = mkFr locs4 b_drop 0 := rfl; rw [hjbD]
        obtain ⟨locs4', hlocs4'⟩ : ∃ l, l = locs4 := ⟨locs4, rfl⟩
        have hsorted4' : specMapSorted locs4' := hlocs4' ▸ hsorted4
        have hperm4' : List.Perm locs4'.entries ((t_fret, pt_fn) :: (t_cmp, pt_cmp) :: (t_old, pt_old) :: (t_ptr, pt_ptr) :: [(ret, ret_ptr), (a0, p0)]) := hlocs4' ▸ hperm4
        rw [show mkFr locs4 b_drop 0 = mkFr locs4' b_drop 0 by rw [hlocs4']]
        icases live_place_pts_extract_val_valid pc.env { ptr := pt_fn.widen none, aligned := true } (.own 1) unitValue unitTy $$ Hpt_fn with ⟨Hpt_fn, #Hv_fn⟩
        have hstep_drop_pre : (live_place_pts T pc.env { ptr := pt_fn.widen none, aligned := true } (.own 1) unitValue unitTy ∗ val_valid T pc.env unitValue unitTy ∗
            (live_place_pts T pc.env { ptr := pt_fn.widen none, aligned := true } (.own 1) unitValue unitTy -∗
              cfg_region_wp pc.env TermPost tid (fun _ _ => iprop(False)) { stack := (callers ++ [caller_fr]) ++ [mkFr locs4' b_drop bdrop_pre.length], state := .Enabled, unwind_payloads := up })) ⊢
            cfg_region_wp pc.env TermPost tid (fun _ _ => iprop(False)) { stack := (callers ++ [caller_fr]) ++ [mkFr locs4' b_drop 0], state := .Enabled, unwind_payloads := up } := by
          iintro ⟨Hp, #Hv, Hk⟩; rcases hbdrop_pre with rfl | rfl
          · iapply Hk $$ Hp
          · have hd_fn : (val_valid T pc.env unitValue unitTy : IProp GF) ⊢@{IProp GF} WPi (embedLangStep tid (pc.env.checkValueDerefLang unitValue unitTy).run) @> langH T (threadWP pc.env TermPost) NoErrPost; ⊤ {{ fun () => val_valid T pc.env unitValue unitTy }} := by
              iintro #Hv'; ihave Hdf := iwp_checkValueDerefLang_of_noSafePtrs (threadWP pc.env TermPost) NoErrPost tid (Ms := ⊤) pc.env unitValue unitTy hno_unit $$ Hv'; iapply wpi_wand $$ Hdf; iintro %_ _; iexact Hv'
            iapply (live_wp_validate_local_ptr hwide pc.env TermPost tid (fun _ _ => iprop(False)) (callers ++ [caller_fr]) (mkFr locs4' b_drop 0) up _ t_fret false unitTy pt_fn unitValue (val_valid T pc.env unitValue unitTy) hbbDrop rfl rfl hffret (specMap_get_of_perm_sorted hsorted4' hperm4' (by simp)) hwf_ret hd_fn)
            inext; isplitl [Hp]; { iexact Hp }; isplitr; { iexact Hv }; iintro Hp' _
            rw [show ({ mkFr locs4' b_drop 0 with next_stmt := (mkFr locs4' b_drop 0).next_stmt + 1 } : StackFrame (BasicMem T)) = mkFr locs4' b_drop [Statement.Validate (.Local t_fret) false].length from rfl]
            iapply Hk $$ Hp'
        iapply hstep_drop_pre; isplitl [Hpt_fn]; { iexact Hpt_fn }; isplitr; { iexact Hv_fn }; iintro Hpt_fn
        have hrem4_F := specMap_remove_perm_of_sorted locs4' t_fret pt_fn hsorted4' (specMap_get_of_perm_sorted hsorted4' hperm4' (by simp))
        iapply (live_wp_storageDead pc.env TermPost tid (fun _ _ => iprop(False)) (callers ++ [caller_fr]) (mkFr locs4' b_drop bdrop_pre.length) up _ t_fret unitTy Size.ZERO Align.ONE pt_fn (locs4'.remove t_fret).2 id_fn unitValue hbbDrop (by rcases hbdrop_pre with rfl | rfl <;> simp [mkFr, SpecList.len]) (by rcases hbdrop_pre with rfl | rfl <;> rfl) hffret hlay_unit (Prod.ext hrem4_F.1 rfl) rfl)
        inext; isplitl [Htok_fn]; { iexact Htok_fn }; isplitl [Hpt_fn]; { iexact Hpt_fn }
        let locs5 := (locs4'.remove t_fret).2
        have hsorted5 := hrem4_F.2.1
        have hperm5 : List.Perm locs5.entries ((t_cmp, pt_cmp) :: (t_old, pt_old) :: (t_ptr, pt_ptr) :: [(ret, ret_ptr), (a0, p0)]) := (hrem4_F.2.2.symm.trans hperm4').cons_inv
        have hnone_bx : locs5.get t_box = none := specMap_get_none_of_perm_not_mem hsorted5 hperm5 fun v hm => by simp only [List.mem_cons, List.not_mem_nil, _root_.or_false, Prod.mk.injEq] at hm; rcases hm with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩; exact hne_box.2.1 rfl; exact hne_box.2.2.1 rfl; exact hne_box.2.2.2.1 rfl; exact hne_box.2.2.2.2.1 rfl; exact hne_box.2.2.2.2.2 rfl
        iapply (live_wp_storageLive_fresh pc.env TermPost tid (fun _ _ => iprop(False)) (callers ++ [caller_fr]) (mkFr locs5 b_drop (bdrop_pre.length + 1)) up _ t_box boxTy (Target.ptrSize T) (Target.ptrAlign T) hbbDrop (by rcases hbdrop_pre with rfl | rfl <;> simp [mkFr, SpecList.len]) (by rcases hbdrop_pre with rfl | rfl <;> rfl) hfbox hlay_box hnone_bx hsz_box)
        inext; iintro %id_bx %ba_bx %_ Htok_bx Hun_bx
        let pt_bx : ThinPointer (BasicProvenance Unit) := { addr := ba_bx, provenance := some (id_bx, ()) }
        let locs6 := locs5.insertOnly t_box pt_bx
        have hsorted6 := specMapSorted_insertOnly _ t_box pt_bx hsorted5
        have hperm6 : List.Perm locs6.entries ((t_box, pt_bx) :: (t_cmp, pt_cmp) :: (t_old, pt_old) :: (t_ptr, pt_ptr) :: [(ret, ret_ptr), (a0, p0)]) := (LLBC.specMap_perm_insertOnly_of_get_none _ t_box pt_bx hnone_bx).trans (List.Perm.cons _ hperm5)
        -- Unshare `H_T.shrHiPlace` -> `H_T.ownHiPlace` -> `live_place_pts_uninit` on `L.dataPlace ptr` -> `arc_hi_drop_reassemble_uninit`!
        iapply cfg_region_wp_fupd
        imod (arc_hi_drop_unshare H_T L γt ptr x w_in u_in (E := ⊤) (F := F_all) CoPset.subseteq_top) $$ [Hshr_in Hpool] with ⟨%v_in', Hown_in, Hpool'⟩
        · iframe Hshr_in Hpool
        icases H_T.hi_load_val_hiPlace γt (L.dataPlace ptr) x v_in' hsized $$ Hown_in with ⟨%mv_d, Hpts_d, _, _⟩
        ihave Hun_d := live_place_pts_to_uninit pc.env (L.dataPlace ptr) (.own 1) mv_d H_T.semInterp.resolvedTy.ty $$ Hpts_d
        irevert Hun_d; rw [← hdata_eq]; iintro Hun_d
        ihave Hun_inner := arc_hi_drop_reassemble_uninit L ptr id hwf_in hal_fs $$ [Hpad_in Hcnt0 Hun_d]
        · isplitr; { iexact Hmeta_in }; iframe Hpad_in Hcnt0 Hun_d
        imodintro
        -- Call `boxFromRaw(t_ptr) -> t_box`
        have hd_raw : (val_valid T pc.env (.Ptr (ptr.widen none)) rawPtrTy : IProp GF) ⊢@{IProp GF} WPi (embedLangStep tid (pc.env.checkValueDerefLang (.Ptr (ptr.widen none)) rawPtrTy).run) @> langH T (threadWP pc.env TermPost) NoErrPost; ⊤ {{ fun () => val_valid T pc.env (.Ptr (ptr.widen none)) rawPtrTy }} := by
          iintro #Hv; ihave Hdf := iwp_checkValueDerefLang_of_noSafePtrs (threadWP pc.env TermPost) NoErrPost tid (Ms := ⊤) pc.env (.Ptr (ptr.widen none)) rawPtrTy hno_raw $$ Hv; iapply wpi_wand $$ Hdf; iintro %_ _; iexact Hv
        rw [show ({ mkFr locs5 b_drop (↑bdrop_pre.length + 1) with locals := locs6, next_stmt := (mkFr locs5 b_drop (↑bdrop_pre.length + 1)).next_stmt + 1 } : StackFrame (BasicMem T)) = mkFr locs6 b_drop (bdrop_pre.length + 2) from by rcases hbdrop_pre with rfl | rfl <;> rfl]
        iapply (arc_step_call1_ptr hwide pc.env TermPost tid (fun _ _ => iprop(False)) (callers ++ [caller_fr]) (mkFr locs6 b_drop (bdrop_pre.length + 2)) up _ boxFromRawName callee_fr.func.calling_convention t_ptr t_box b_dg ub_fr boxFromRawFn frPtr c_fr pt_ptr pt_bx rawPtrTy rawPtrTy boxTy (.Ptr (ptr.widen none)) (val_valid T pc.env (.Ptr (ptr.widen none)) rawPtrTy) iprop(emp) iprop(emp)
          (fun args => iprop(⌜args = [(.Ptr (ptr.widen none), rawPtrTy)]⌝)) (fun rv => iprop(⌜rv = .Ptr (ptr.widen none)⌝))
          hbbDrop (by rcases hbdrop_pre with rfl | rfl <;> simp [mkFr, SpecList.len]) (by rcases hbdrop_pre with rfl | rfl <;> rfl) hfptr (specMap_get_of_perm_sorted hsorted6 hperm6 (by simp)) hwf_raw hd_raw hfbox (specMap_get_of_perm_sorted hsorted6 hperm6 (by simp)) hFrPtr hFrFrom hFrWf hFrLoc hFrConv hFrRet hFrArgs hFrA0 hcompat_box hcompat_raw (by iintro ⟨_, _⟩; isplitr; { ipureintro; rfl }; itrivial))
        inext; isplitl [Hun_bx]; { iexact Hun_bx }; isplitl [Hpt_ptr]; { iexact Hpt_ptr }; isplitr; { iexact Hv_raw }; isplitr; { itrivial }; isplitr; { iapply hFrSpec ptr hptr_valid }
        iintro %rv_fr _ %hrv_fr Hpt_bx Hun_ptr; subst hrv_fr
        -- `[b_dg]` optional Validate t_box, StorageDead t_ptr, StorageLive t_dg, Call boxDropGlue(t_box)
        have hjbDg : (mkFr locs6 b_drop (↑bdrop_pre.length + 2)).jumpToBlock b_dg = mkFr locs6 b_dg 0 := rfl; rw [hjbDg]
        obtain ⟨locs6', hlocs6'⟩ : ∃ l, l = locs6 := ⟨locs6, rfl⟩
        have hsorted6' : specMapSorted locs6' := hlocs6' ▸ hsorted6
        have hperm6' : List.Perm locs6'.entries ((t_box, pt_bx) :: (t_cmp, pt_cmp) :: (t_old, pt_old) :: (t_ptr, pt_ptr) :: [(ret, ret_ptr), (a0, p0)]) := hlocs6' ▸ hperm6
        rw [show mkFr locs6 b_dg 0 = mkFr locs6' b_dg 0 by rw [hlocs6']]
        let D_box : IProp GF := iprop(stackSlotTok T id .Heap ptr.addr L.innerSize L.innerAlign ∗ live_place_pts_uninit T pc.env (L.innerPlace ptr) (.own 1) L.innerTy)
        have hd_box : D_box ⊢@{IProp GF} WPi (embedLangStep tid (pc.env.checkValueDerefLang (.Ptr (ptr.widen none)) boxTy).run) @> langH T (threadWP pc.env TermPost) NoErrPost; ⊤ {{ fun () => D_box }} := by
          rw [hbox]; refine iwp_checkValueDerefLang_ptr_inbounds_vs (threadWP pc.env TermPost) NoErrPost tid (E := ⊤) pc.env (ptr.widen none) (.Box boxPointee) boxPointee L.innerSize D_box D_box rfl (by rw [hbx_lay]; rfl) ?_
          iintro ⟨Hsl, Hun_i⟩
          icases ptr_inbounds_alive_of_stackSlotTok_uninit pc.env id .Heap (L.innerPlace ptr) (.own 1) L.innerTy L.innerSize L.innerAlign hprov rfl rfl hlay_in $$ [Hsl Hun_i] with ⟨Hsl', %dq_b, Hpi, Hback⟩
          · dsimp only [ArcInnerLayout.innerPlace, ThinPointer.widen]; isplitl [Hsl]; { iexact Hsl }; iexact Hun_i
          imodintro; iexists dq_b; isplitl [Hpi]; { irevert Hpi; dsimp only [ArcInnerLayout.innerPlace, ThinPointer.widen]; iintro Hpi; iexact Hpi }
          iintro Hpi'; imodintro; dsimp only [D_box]; isplitl [Hsl']; { irevert Hsl'; dsimp only [ArcInnerLayout.innerPlace, ThinPointer.widen]; iintro Hsl'; iexact Hsl' }
          iapply Hback; irevert Hpi'; dsimp only [ArcInnerLayout.innerPlace, ThinPointer.widen]; iintro Hpi'; iexact Hpi'
        have hstep_dg_pre : (live_place_pts T pc.env { ptr := pt_bx.widen none, aligned := true } (.own 1) (.Ptr (ptr.widen none)) boxTy ∗ D_box ∗
            (live_place_pts T pc.env { ptr := pt_bx.widen none, aligned := true } (.own 1) (.Ptr (ptr.widen none)) boxTy -∗ D_box -∗
              cfg_region_wp pc.env TermPost tid (fun _ _ => iprop(False)) { stack := (callers ++ [caller_fr]) ++ [mkFr locs6' b_dg bdg_pre.length], state := .Enabled, unwind_payloads := up })) ⊢
            cfg_region_wp pc.env TermPost tid (fun _ _ => iprop(False)) { stack := (callers ++ [caller_fr]) ++ [mkFr locs6' b_dg 0], state := .Enabled, unwind_payloads := up } := by
          iintro ⟨Hp, Hdb, Hk⟩; rcases hbdg_pre with rfl | rfl
          · iapply Hk $$ Hp Hdb
          · iapply (live_wp_validate_local_ptr hwide pc.env TermPost tid (fun _ _ => iprop(False)) (callers ++ [caller_fr]) (mkFr locs6' b_dg 0) up _ t_box false boxTy pt_bx (.Ptr (ptr.widen none)) D_box hbbDg rfl rfl hfbox (specMap_get_of_perm_sorted hsorted6' hperm6' (by simp)) hwf_box hd_box)
            inext; isplitl [Hp]; { iexact Hp }; isplitl [Hdb]; { iexact Hdb }; iintro Hp' Hdb'
            rw [show ({ mkFr locs6' b_dg 0 with next_stmt := (mkFr locs6' b_dg 0).next_stmt + 1 } : StackFrame (BasicMem T)) = mkFr locs6' b_dg [Statement.Validate (.Local t_box) false].length from rfl]
            iapply Hk $$ Hp' Hdb'
        iapply hstep_dg_pre; isplitl [Hpt_bx]; { iexact Hpt_bx }; isplitl [Hslot Hun_inner]; { dsimp only [D_box]; iframe Hslot Hun_inner }; iintro Hpt_bx Hdb
        have hperm6_P : List.Perm locs6'.entries ((t_ptr, pt_ptr) :: (t_box, pt_bx) :: (t_cmp, pt_cmp) :: (t_old, pt_old) :: [(ret, ret_ptr), (a0, p0)]) :=
          ((hperm6'.trans (List.Perm.cons _ (List.Perm.cons _ (List.Perm.swap ..)))).trans (List.Perm.cons _ (List.Perm.swap ..))).trans (List.Perm.swap ..)
        have hrem6_P := specMap_remove_perm_of_sorted locs6' t_ptr pt_ptr hsorted6' (specMap_get_of_perm_sorted hsorted6' hperm6' (by simp))
        iapply (live_wp_storageDead_uninit pc.env TermPost tid (fun _ _ => iprop(False)) (callers ++ [caller_fr]) (mkFr locs6' b_dg bdg_pre.length) up _ t_ptr rawPtrTy (Target.ptrSize T) (Target.ptrAlign T) pt_ptr (locs6'.remove t_ptr).2 id_ptr hbbDg (by rcases hbdg_pre with rfl | rfl <;> simp [mkFr, SpecList.len]) (by rcases hbdg_pre with rfl | rfl <;> rfl) hfptr hlay_raw (Prod.ext hrem6_P.1 rfl) rfl)
        inext; isplitl [Htok_ptr]; { iexact Htok_ptr }; isplitl [Hun_ptr]; { iexact Hun_ptr }
        let locs7 := (locs6'.remove t_ptr).2
        have hsorted7 := hrem6_P.2.1
        have hperm7 : List.Perm locs7.entries ((t_box, pt_bx) :: (t_cmp, pt_cmp) :: (t_old, pt_old) :: [(ret, ret_ptr), (a0, p0)]) := (hrem6_P.2.2.symm.trans hperm6_P).cons_inv
        have hnone_dg : locs7.get t_dg = none := specMap_get_none_of_perm_not_mem hsorted7 hperm7 fun v hm => by simp only [List.mem_cons, List.not_mem_nil, _root_.or_false, Prod.mk.injEq] at hm; rcases hm with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩; exact hne_dg.1 rfl; exact hne_dg.2.2.1 rfl; exact hne_dg.2.2.2.1 rfl; exact hne_dg.2.2.2.2.2.1 rfl; exact hne_dg.2.2.2.2.2.2 rfl
        iapply (live_wp_storageLive_fresh pc.env TermPost tid (fun _ _ => iprop(False)) (callers ++ [caller_fr]) (mkFr locs7 b_dg (bdg_pre.length + 1)) up _ t_dg unitTy Size.ZERO Align.ONE hbbDg (by rcases hbdg_pre with rfl | rfl <;> simp [mkFr, SpecList.len]) (by rcases hbdg_pre with rfl | rfl <;> rfl) hfdg hlay_unit hnone_dg hsz_unit)
        inext; iintro %id_dg %ba_dg %_ Htok_dg Hun_dg
        let pt_dg : ThinPointer (BasicProvenance Unit) := { addr := ba_dg, provenance := some (id_dg, ()) }
        let locs8 := locs7.insertOnly t_dg pt_dg
        have hsorted8 := specMapSorted_insertOnly _ t_dg pt_dg hsorted7
        have hperm8 : List.Perm locs8.entries ((t_dg, pt_dg) :: (t_box, pt_bx) :: (t_cmp, pt_cmp) :: (t_old, pt_old) :: [(ret, ret_ptr), (a0, p0)]) := (LLBC.specMap_perm_insertOnly_of_get_none _ t_dg pt_dg hnone_dg).trans (List.Perm.cons _ hperm7)
        rw [show ({ mkFr locs7 b_dg (↑bdg_pre.length + 1) with locals := locs8, next_stmt := (mkFr locs7 b_dg (↑bdg_pre.length + 1)).next_stmt + 1 } : StackFrame (BasicMem T)) = mkFr locs8 b_dg (bdg_pre.length + 2) from by rcases hbdg_pre with rfl | rfl <;> rfl]
        iapply (arc_step_call1_ptr hwide pc.env TermPost tid (fun _ _ => iprop(False)) (callers ++ [caller_fr]) (mkFr locs8 b_dg (bdg_pre.length + 2)) up _ boxDropGlueName callee_fr.func.calling_convention t_box t_dg b_ret ub_dg boxDropGlueFn dgPtr c_dg pt_bx pt_dg boxTy boxTy unitTy (.Ptr (ptr.widen none)) D_box iprop(emp) iprop(emp)
          (fun args => iprop(⌜args = [(.Ptr (ptr.widen none), boxTy)]⌝ ∗ stackSlotTok T id .Heap ptr.addr L.innerSize L.innerAlign ∗ live_place_pts_uninit T pc.env (L.innerPlace ptr) (.own 1) L.innerTy))
          (fun rv => iprop(⌜rv = unitValue⌝))
          hbbDg (by rcases hbdg_pre with rfl | rfl <;> simp [mkFr, SpecList.len]) (by rcases hbdg_pre with rfl | rfl <;> rfl) hfbox (specMap_get_of_perm_sorted hsorted8 hperm8 (by simp)) hwf_box hd_box hfdg (specMap_get_of_perm_sorted hsorted8 hperm8 (by simp)) hDgPtr hDgFrom hDgWf hDgLoc hDgConv hDgRet hDgArgs hDgA0 hcompat_unit hcompat_box (by iintro ⟨_, Hd⟩; isplitl [Hd]; { isplitr; { ipureintro; rfl }; dsimp only [D_box]; iexact Hd }; itrivial))
        inext; isplitl [Hun_dg]; { iexact Hun_dg }; isplitl [Hpt_bx]; { iexact Hpt_bx }; isplitl [Hdb]; { iexact Hdb }; isplitr; { itrivial }; isplitr; { iapply hDgSpec id ptr }
        iintro %rv_dg _ %hrv_dg Hpt_dg Hun_bx; subst hrv_dg
        -- `[b_ret]` optional Validate t_dg, StorageDead t_dg, StorageDead t_box, StorageDead t_cmp, StorageDead t_old, ret := (), Return
        have hjbR : (mkFr locs8 b_dg (↑bdg_pre.length + 2)).jumpToBlock b_ret = mkFr locs8 b_ret 0 := rfl; rw [hjbR]
        obtain ⟨locs8', hlocs8'⟩ : ∃ l, l = locs8 := ⟨locs8, rfl⟩
        have hsorted8' : specMapSorted locs8' := hlocs8' ▸ hsorted8
        have hperm8' : List.Perm locs8'.entries ((t_dg, pt_dg) :: (t_box, pt_bx) :: (t_cmp, pt_cmp) :: (t_old, pt_old) :: [(ret, ret_ptr), (a0, p0)]) := hlocs8' ▸ hperm8
        rw [show mkFr locs8 b_ret 0 = mkFr locs8' b_ret 0 by rw [hlocs8']]
        icases live_place_pts_extract_val_valid pc.env { ptr := pt_dg.widen none, aligned := true } (.own 1) unitValue unitTy $$ Hpt_dg with ⟨Hpt_dg, #Hv_dg⟩
        have hstep_r_pre : (live_place_pts T pc.env { ptr := pt_dg.widen none, aligned := true } (.own 1) unitValue unitTy ∗ val_valid T pc.env unitValue unitTy ∗
            (live_place_pts T pc.env { ptr := pt_dg.widen none, aligned := true } (.own 1) unitValue unitTy -∗
              cfg_region_wp pc.env TermPost tid (fun _ _ => iprop(False)) { stack := (callers ++ [caller_fr]) ++ [mkFr locs8' b_ret bret_pre.length], state := .Enabled, unwind_payloads := up })) ⊢
            cfg_region_wp pc.env TermPost tid (fun _ _ => iprop(False)) { stack := (callers ++ [caller_fr]) ++ [mkFr locs8' b_ret 0], state := .Enabled, unwind_payloads := up } := by
          iintro ⟨Hp, #Hv, Hk⟩; rcases hbret_pre with rfl | rfl
          · iapply Hk $$ Hp
          · have hd_dg : (val_valid T pc.env unitValue unitTy : IProp GF) ⊢@{IProp GF} WPi (embedLangStep tid (pc.env.checkValueDerefLang unitValue unitTy).run) @> langH T (threadWP pc.env TermPost) NoErrPost; ⊤ {{ fun () => val_valid T pc.env unitValue unitTy }} := by
              iintro #Hv'; ihave Hdf := iwp_checkValueDerefLang_of_noSafePtrs (threadWP pc.env TermPost) NoErrPost tid (Ms := ⊤) pc.env unitValue unitTy hno_unit $$ Hv'; iapply wpi_wand $$ Hdf; iintro %_ _; iexact Hv'
            iapply (live_wp_validate_local_ptr hwide pc.env TermPost tid (fun _ _ => iprop(False)) (callers ++ [caller_fr]) (mkFr locs8' b_ret 0) up _ t_dg false unitTy pt_dg unitValue (val_valid T pc.env unitValue unitTy) hbbRet rfl rfl hfdg (specMap_get_of_perm_sorted hsorted8' hperm8' (by simp)) hwf_ret hd_dg)
            inext; isplitl [Hp]; { iexact Hp }; isplitr; { iexact Hv }; iintro Hp' _
            rw [show ({ mkFr locs8' b_ret 0 with next_stmt := (mkFr locs8' b_ret 0).next_stmt + 1 } : StackFrame (BasicMem T)) = mkFr locs8' b_ret [Statement.Validate (.Local t_dg) false].length from rfl]
            iapply Hk $$ Hp'
        iapply hstep_r_pre; isplitl [Hpt_dg]; { iexact Hpt_dg }; isplitr; { iexact Hv_dg }; iintro Hpt_dg
        have hrem8_D := specMap_remove_perm_of_sorted locs8' t_dg pt_dg hsorted8' (specMap_get_of_perm_sorted hsorted8' hperm8' (by simp))
        iapply (live_wp_storageDead pc.env TermPost tid (fun _ _ => iprop(False)) (callers ++ [caller_fr]) (mkFr locs8' b_ret bret_pre.length) up _ t_dg unitTy Size.ZERO Align.ONE pt_dg (locs8'.remove t_dg).2 id_dg unitValue hbbRet (by rcases hbret_pre with rfl | rfl <;> simp [mkFr, SpecList.len]) (by rcases hbret_pre with rfl | rfl <;> rfl) hfdg hlay_unit (Prod.ext hrem8_D.1 rfl) rfl)
        inext; isplitl [Htok_dg]; { iexact Htok_dg }; isplitl [Hpt_dg]; { iexact Hpt_dg }
        let locs9 := (locs8'.remove t_dg).2
        have hsorted9 := hrem8_D.2.1
        have hperm9 : List.Perm locs9.entries ((t_box, pt_bx) :: (t_cmp, pt_cmp) :: (t_old, pt_old) :: [(ret, ret_ptr), (a0, p0)]) := (hrem8_D.2.2.symm.trans hperm8').cons_inv
        have hrem9_B := specMap_remove_perm_of_sorted locs9 t_box pt_bx hsorted9 (specMap_get_of_perm_sorted hsorted9 hperm9 (by simp))
        iapply (live_wp_storageDead_uninit pc.env TermPost tid (fun _ _ => iprop(False)) (callers ++ [caller_fr]) (mkFr locs9 b_ret (bret_pre.length + 1)) up _ t_box boxTy (Target.ptrSize T) (Target.ptrAlign T) pt_bx (locs9.remove t_box).2 id_bx hbbRet (by rcases hbret_pre with rfl | rfl <;> simp [mkFr, SpecList.len]) (by rcases hbret_pre with rfl | rfl <;> rfl) hfbox hlay_box (Prod.ext hrem9_B.1 rfl) rfl)
        inext; isplitl [Htok_bx]; { iexact Htok_bx }; isplitl [Hun_bx]; { iexact Hun_bx }
        let locs10 := (locs9.remove t_box).2
        have hsorted10 := hrem9_B.2.1
        have hperm10 : List.Perm locs10.entries ((t_cmp, pt_cmp) :: (t_old, pt_old) :: [(ret, ret_ptr), (a0, p0)]) := (hrem9_B.2.2.symm.trans hperm9).cons_inv
        have hrem10_C := specMap_remove_perm_of_sorted locs10 t_cmp pt_cmp hsorted10 (specMap_get_of_perm_sorted hsorted10 hperm10 (by simp))
        rw [show ({ mkFr locs9 b_ret (↑bret_pre.length + 1) with locals := locs10, next_stmt := (mkFr locs9 b_ret (↑bret_pre.length + 1)).next_stmt + 1 } : StackFrame (BasicMem T)) = mkFr locs10 b_ret (bret_pre.length + 2) from by rcases hbret_pre with rfl | rfl <;> rfl]
        iapply (live_wp_storageDead pc.env TermPost tid (fun _ _ => iprop(False)) (callers ++ [caller_fr]) (mkFr locs10 b_ret (bret_pre.length + 2)) up _ t_cmp .Bool ⟨1⟩ ⟨0⟩ pt_cmp (locs10.remove t_cmp).2 id_cmp (.Bool true) hbbRet (by rcases hbret_pre with rfl | rfl <;> simp [mkFr, SpecList.len]) (by rcases hbret_pre with rfl | rfl <;> rfl) hfcmp hlay_b (Prod.ext hrem10_C.1 rfl) rfl)
        inext; isplitl [Htok_cmp]; { iexact Htok_cmp }; isplitl [Hpt_cmp]; { iexact Hpt_cmp }
        let locs11 := (locs10.remove t_cmp).2
        have hsorted11 := hrem10_C.2.1
        have hperm11 : List.Perm locs11.entries ((t_old, pt_old) :: [(ret, ret_ptr), (a0, p0)]) := (hrem10_C.2.2.symm.trans hperm10).cons_inv
        have hrem11_O := specMap_remove_perm_of_sorted locs11 t_old pt_old hsorted11 (specMap_get_of_perm_sorted hsorted11 hperm11 (by simp))
        rw [show ({ mkFr locs10 b_ret (↑bret_pre.length + 2) with locals := locs11, next_stmt := (mkFr locs10 b_ret (↑bret_pre.length + 2)).next_stmt + 1 } : StackFrame (BasicMem T)) = mkFr locs11 b_ret (bret_pre.length + 3) from by rcases hbret_pre with rfl | rfl <;> rfl]
        iapply (live_wp_storageDead pc.env TermPost tid (fun _ _ => iprop(False)) (callers ++ [caller_fr]) (mkFr locs11 b_ret (bret_pre.length + 3)) up _ t_old (.Int (IntType.usizeTy T)) uSz uAl pt_old (locs11.remove t_old).2 id_old (.Int 1) hbbRet (by rcases hbret_pre with rfl | rfl <;> simp [mkFr, SpecList.len]) (by rcases hbret_pre with rfl | rfl <;> rfl) hfold hlay_u (Prod.ext hrem11_O.1 rfl) rfl)
        inext; isplitl [Htok_old]; { iexact Htok_old }; isplitl [Hpt_old]; { iexact Hpt_old }
        let locs12 := (locs11.remove t_old).2
        have hsorted12 := hrem11_O.2.1
        have hperm12 : List.Perm locs12.entries [(ret, ret_ptr), (a0, p0)] := (hrem11_O.2.2.symm.trans hperm11).cons_inv
        rw [show ({ mkFr locs11 b_ret (↑bret_pre.length + 3) with locals := locs12, next_stmt := (mkFr locs11 b_ret (↑bret_pre.length + 3)).next_stmt + 1 } : StackFrame (BasicMem T)) = mkFr locs12 b_ret (bret_pre.length + 4) from by rcases hbret_pre with rfl | rfl <;> rfl]
        iapply (live_wp_assign_unit_tuple_uninit hwide pc.env TermPost tid (fun _ _ => iprop(False)) (callers ++ [caller_fr]) (mkFr locs12 b_ret (bret_pre.length + 4)) up _ ret ret_ptr hbbRet (by rcases hbret_pre with rfl | rfl <;> simp [mkFr, SpecList.len]) (by rcases hbret_pre with rfl | rfl <;> rfl) hfret (specMap_get_of_perm_sorted hsorted12 hperm12 (by simp)) hwf_ret)
        inext; isplitl [Hun_ret]; { iexact Hun_ret }; iintro Hpret
        let frEnd := mkFr locs12 b_ret (bret_pre.length + 5)
        rw [show ({ mkFr locs12 b_ret (↑bret_pre.length + 4) with next_stmt := (mkFr locs12 b_ret (↑bret_pre.length + 4)).next_stmt + 1 } : StackFrame (BasicMem T)) = frEnd from by dsimp only [frEnd, mkFr]; rcases hbret_pre with rfl | rfl <;> rfl]
        have hperm_end : List.Perm frEnd.locals.entries ((frEnd.func.ret, ret_ptr) :: [(a0, p0)]) := by dsimp only [frEnd, mkFr]; rw [hret]; exact hperm12
        have hrl_end : frEnd.func.locals.get frEnd.func.ret = some unitTy := by dsimp only [frEnd, mkFr]; rw [hret]; exact hfret
        have hloc_end : frEnd.locals.get frEnd.func.ret = some ret_ptr := specMap_get_of_perm_sorted hsorted12 hperm_end (by simp)
        have hd_unit : (iprop(emp) : IProp GF) ⊢@{IProp GF} WPi (embedLangStep tid (pc.env.checkValueDerefLang unitValue unitTy).run) @> langH T (threadWP pc.env TermPost) NoErrPost; ⊤ {{ fun () => iprop(emp) }} := by
          iintro _; ihave Hdf := iwp_checkValueDerefLang_of_noSafePtrs (threadWP pc.env TermPost) NoErrPost tid (Ms := ⊤) pc.env unitValue unitTy hno_unit $$ []; { unfold val_valid unitTy unitValue; dsimp only; unfold tuple_fields_valid; isplitr; { ipureintro; rfl }; itrivial }; iapply wpi_wand $$ Hdf; iintro %_ _; itrivial
        rw [show ({ stack := callers ++ [caller_fr] ++ [frEnd], state := .Enabled, unwind_payloads := up } : Thread (BasicMem T)) = { stack := callers ++ [caller_fr, frEnd], state := .Enabled, unwind_payloads := up } by simp [List.append_assoc]]
        iapply (arc_wp_return_ptr_live hwide pc.env TermPost tid (fun _ _ => iprop(False)) caller_fr frEnd callers up _ nb ub caller_ret_ptr ret_ptr unitTy unitValue id_ret Size.ZERO Align.ONE [(a0, p0)] iprop(emp)
          hbbRet (by rcases hbret_pre with rfl | rfl <;> simp [frEnd, mkFr, SpecList.len]) rfl rfl hrl_end hloc_end hperm_end hprov_ret hlay_unit hwf_ret hd_unit)
        isplitr; { itrivial }; isplitl [Htok_ret]; { iexact Htok_ret }; isplitl [Hpret]; { iexact Hpret }
        isplitl [Htok0 Hp0]
        · dsimp only [listSep]; isplitl [Htok0 Hp0]
          · iapply (live_local_slot_res_of_pts pc.env frEnd.func a0 p0 id0 (Target.ptrSize T) (Target.ptrAlign T) (.Ptr p.ptr) (.Ptr (.Ref .Mutable arcPt)) hfa0 hlay_a0 hprov0); iframe Htok0 Hp0
          · itrivial
        isplitl [HdstU]; { iexact HdstU }; iintro _ Hcaller_pts; iapply threadWP_to_cfg_region_wp
        iapply Hcont $$ [] [Hpts_p Hpool'] Hcaller_pts; · ipureintro; exact Thread.jumpToBlock_append_singleton callers caller_fr .Enabled up nb
        · isplitl [Hpts_p]; { iexists ptr; isplitr; { ipureintro; rfl }; isplitl [Hpts_p]; { iexact Hpts_p }; iexact Hinb_p }; iexact Hpool'
      · -- Branch 2 (`prev ≠ 1`, `b_fast`): dead temps, ret := (), Return!
        iintro %heval_f Hpt_cmp
        have hjbF : (mkFr locs3 b_ok (↑b_ok_pre.length + 2)).jumpToBlock b_fast = mkFr locs3 b_fast 0 := rfl; rw [hjbF]
        have hrem3_C := specMap_remove_perm_of_sorted locs3 t_cmp pt_cmp hsorted3 (specMap_get_of_perm_sorted hsorted3 hperm3 (by simp))
        iapply (live_wp_storageDead pc.env TermPost tid (fun _ _ => iprop(False)) (callers ++ [caller_fr]) (mkFr locs3 b_fast 0) up _ t_cmp .Bool ⟨1⟩ ⟨0⟩ pt_cmp (locs3.remove t_cmp).2 id_cmp (.Bool false) hbbFast rfl rfl hfcmp hlay_b (Prod.ext hrem3_C.1 rfl) rfl)
        inext; isplitl [Htok_cmp]; { iexact Htok_cmp }; isplitl [Hpt_cmp]; { iexact Hpt_cmp }
        let locs4 := (locs3.remove t_cmp).2
        have hsorted4 := hrem3_C.2.1
        have hperm4 : List.Perm locs4.entries ((t_old, pt_old) :: (t_ptr, pt_ptr) :: [(ret, ret_ptr), (a0, p0)]) := (hrem3_C.2.2.symm.trans hperm3).cons_inv
        have hrem4_O := specMap_remove_perm_of_sorted locs4 t_old pt_old hsorted4 (specMap_get_of_perm_sorted hsorted4 hperm4 (by simp))
        rw [show ({ mkFr locs3 b_fast 0 with locals := (locs3.remove t_cmp).2, next_stmt := (mkFr locs3 b_fast 0).next_stmt + 1 } : StackFrame (BasicMem T)) = mkFr locs4 b_fast 1 from rfl]
        iapply (live_wp_storageDead pc.env TermPost tid (fun _ _ => iprop(False)) (callers ++ [caller_fr]) (mkFr locs4 b_fast 1) up _ t_old (.Int (IntType.usizeTy T)) uSz uAl pt_old (locs4.remove t_old).2 id_old (.Int (Int.ofNat prev)) hbbFast rfl rfl hfold hlay_u (Prod.ext hrem4_O.1 rfl) rfl)
        inext; isplitl [Htok_old]; { iexact Htok_old }; isplitl [Hpt_old]; { iexact Hpt_old }
        let locs5 := (locs4.remove t_old).2
        have hsorted5 := hrem4_O.2.1
        have hperm5 : List.Perm locs5.entries ((t_ptr, pt_ptr) :: [(ret, ret_ptr), (a0, p0)]) := (hrem4_O.2.2.symm.trans hperm4).cons_inv
        have hrem5_P := specMap_remove_perm_of_sorted locs5 t_ptr pt_ptr hsorted5 (specMap_get_of_perm_sorted hsorted5 hperm5 (by simp))
        rw [show ({ mkFr locs4 b_fast 1 with locals := (locs4.remove t_old).2, next_stmt := (mkFr locs4 b_fast 1).next_stmt + 1 } : StackFrame (BasicMem T)) = mkFr locs5 b_fast 2 from rfl]
        ihave Hun_ptr := live_place_pts_to_uninit pc.env { ptr := pt_ptr.widen none, aligned := true } (.own 1) (.Ptr (ptr.widen none)) rawPtrTy $$ Hpt_ptr
        iapply (live_wp_storageDead_uninit pc.env TermPost tid (fun _ _ => iprop(False)) (callers ++ [caller_fr]) (mkFr locs5 b_fast 2) up _ t_ptr rawPtrTy (Target.ptrSize T) (Target.ptrAlign T) pt_ptr (locs5.remove t_ptr).2 id_ptr hbbFast rfl rfl hfptr hlay_raw (Prod.ext hrem5_P.1 rfl) rfl)
        inext; isplitl [Htok_ptr]; { iexact Htok_ptr }; isplitl [Hun_ptr]; { iexact Hun_ptr }
        let locs6 := (locs5.remove t_ptr).2
        have hsorted6 := hrem5_P.2.1
        have hperm6 : List.Perm locs6.entries [(ret, ret_ptr), (a0, p0)] := (hrem5_P.2.2.symm.trans hperm5).cons_inv
        rw [show ({ mkFr locs5 b_fast 2 with locals := (locs5.remove t_ptr).2, next_stmt := (mkFr locs5 b_fast 2).next_stmt + 1 } : StackFrame (BasicMem T)) = mkFr locs6 b_fast 3 from rfl]
        iapply (live_wp_assign_unit_tuple_uninit hwide pc.env TermPost tid (fun _ _ => iprop(False)) (callers ++ [caller_fr]) (mkFr locs6 b_fast 3) up _ ret ret_ptr hbbFast rfl rfl hfret (specMap_get_of_perm_sorted hsorted6 hperm6 (by simp)) hwf_ret)
        inext; isplitl [Hun_ret]; { iexact Hun_ret }; iintro Hpret
        let frEnd := mkFr locs6 b_fast 4
        rw [show ({ mkFr locs6 b_fast 3 with next_stmt := (mkFr locs6 b_fast 3).next_stmt + 1 } : StackFrame (BasicMem T)) = frEnd from rfl]
        have hperm_end : List.Perm frEnd.locals.entries ((frEnd.func.ret, ret_ptr) :: [(a0, p0)]) := by dsimp only [frEnd, mkFr]; rw [hret]; exact hperm6
        have hrl_end : frEnd.func.locals.get frEnd.func.ret = some unitTy := by dsimp only [frEnd, mkFr]; rw [hret]; exact hfret
        have hloc_end : frEnd.locals.get frEnd.func.ret = some ret_ptr := specMap_get_of_perm_sorted hsorted6 hperm_end (by simp)
        have hd_unit : (iprop(emp) : IProp GF) ⊢@{IProp GF} WPi (embedLangStep tid (pc.env.checkValueDerefLang unitValue unitTy).run) @> langH T (threadWP pc.env TermPost) NoErrPost; ⊤ {{ fun () => iprop(emp) }} := by
          iintro _; ihave Hdf := iwp_checkValueDerefLang_of_noSafePtrs (threadWP pc.env TermPost) NoErrPost tid (Ms := ⊤) pc.env unitValue unitTy hno_unit $$ []; { unfold val_valid unitTy unitValue; dsimp only; unfold tuple_fields_valid; isplitr; { ipureintro; rfl }; itrivial }; iapply wpi_wand $$ Hdf; iintro %_ _; itrivial
        rw [show ({ stack := callers ++ [caller_fr] ++ [frEnd], state := .Enabled, unwind_payloads := up } : Thread (BasicMem T)) = { stack := callers ++ [caller_fr, frEnd], state := .Enabled, unwind_payloads := up } by simp [List.append_assoc]]
        iapply (arc_wp_return_ptr_live hwide pc.env TermPost tid (fun _ _ => iprop(False)) caller_fr frEnd callers up _ nb ub caller_ret_ptr ret_ptr unitTy unitValue id_ret Size.ZERO Align.ONE [(a0, p0)] iprop(emp)
          hbbFast rfl rfl rfl hrl_end hloc_end hperm_end hprov_ret hlay_unit hwf_ret hd_unit)
        isplitr; { itrivial }; isplitl [Htok_ret]; { iexact Htok_ret }; isplitl [Hpret]; { iexact Hpret }
        isplitl [Htok0 Hp0]
        · dsimp only [listSep]; isplitl [Htok0 Hp0]
          · iapply (live_local_slot_res_of_pts pc.env frEnd.func a0 p0 id0 (Target.ptrSize T) (Target.ptrAlign T) (.Ptr p.ptr) (.Ptr (.Ref .Mutable arcPt)) hfa0 hlay_a0 hprov0); iframe Htok0 Hp0
          · itrivial
        isplitl [HdstU]; { iexact HdstU }; iintro _ Hcaller_pts; iapply threadWP_to_cfg_region_wp
        iapply Hcont $$ [] [Hpts_p Hpool] Hcaller_pts; · ipureintro; exact Thread.jumpToBlock_append_singleton callers caller_fr .Enabled up nb
        · isplitl [Hpts_p]; { iexists ptr; isplitr; { ipureintro; rfl }; isplitl [Hpts_p]; { iexact Hpts_p }; iexact Hinb_p }; iexact Hpool
    · iintro %bb %th' _ Hfalse; iexfalso; iexact Hfalse
  · simp only [List.length_cons, List.length_nil] at hlen2; omega

omit [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF] [ArcLibGS GF] in
/-- Unshare `H_T.shrHiPlace` at `L.dataPlace ptr` (`prev = 1` in `Arc::drop`) together with
    persistent `live_place_inbounds T (L.dataPlace ptr) dSz` ready to invoke an arbitrary
    element destructor `dropGlueFnSpec` on `*mut T` (parametric `[P2-1]` hook). -/
theorem arc_hi_drop_elem_unshare_for_dropGlue (H_T : HiTyRel T GF Eff₀ pc)
    (L : ArcInnerLayout T) (γt : LLBCThreadId) (ptr : MrThinPtr) (id : AllocId)
    (x : H_T.HiTy) (w_in : H_T.ShrWit) (u_in : LLBCVal) (dSz : Size) {E F : CoPset}
    (hsub : ↑syncN ⊆ E) (hprov : ptr.provenance = some (id, ()))
    (hfit_data : L.dataOff.raw + dSz.raw ≤ L.innerSize.raw) :
    stackSlotTok T id .Heap ptr.addr L.innerSize L.innerAlign ∗
      H_T.shrHiPlace γt 1 (L.dataPlace ptr) x w_in u_in ∗ NaPool γt F ⊢@{IProp GF}
      |={E}=> ∃ v', stackSlotTok T id .Heap ptr.addr L.innerSize L.innerAlign ∗
        H_T.ownHiPlace γt (L.dataPlace ptr) x v' ∗
        live_place_inbounds T (L.dataPlace ptr) dSz ∗ NaPool γt F := by
  iintro ⟨Hslot, Hshr, Hpool⟩
  icases stackSlotTok_to_live_place_inbounds id .Heap ptr.addr L.innerSize L.innerAlign $$ Hslot with ⟨Hslot, #Hinb_in⟩
  have hp_in_eq : ({ ptr := ({ addr := ptr.addr, provenance := some (id, ()) } : MrThinPtr).widen none, aligned := true } : MrPlace) =
      L.innerPlace ptr := by
    dsimp only [ArcInnerLayout.innerPlace]; rcases ptr with ⟨_, _⟩; dsimp only at hprov; rw [hprov]
  irevert Hinb_in; rw [hp_in_eq]; iintro #Hinb_in
  ihave #Hinb_d := live_place_inbounds_offset (T := T) (GF := GF) (L.innerPlace ptr) L.innerSize L.dataOff dSz hfit_data $$ Hinb_in
  imod (arc_hi_drop_unshare H_T L γt ptr x w_in u_in hsub) $$ [Hshr Hpool] with ⟨%v', Hown, Hpool'⟩; · iframe Hshr Hpool
  imodintro; iexists v'; dsimp only [ArcInnerLayout.dataPlace]; iframe Hslot Hown Hinb_d Hpool'

omit [LLBCBaseGS GF] [ArcLibGS GF] in
/-- Composable MiniRust CFG step calling `*mut Box<ArcInner<T>>` / `&mut Box<ArcInner<T>>`
    `shallowBoxDropCoreSpec` (`BoxOpsWPCore` / `OwnStateSpecs.shallowBoxDropFnSpec`) on `pt_bx` (`[P2-1]`). -/
theorem arc_step_call_shallowBoxDrop (hwide : Target.WidePtrWf T)
    (TermPost : TerminationInfo → IProp GF) (tid : ThreadId)
    (exits : BbName → Thread (BasicMem T) → IProp GF) (callers : SpecList (StackFrame (BasicMem T)))
    (fr : StackFrame (BasicMem T)) (up : SpecList (ThinPointer (BasicProvenance Unit))) (blk : BasicBlock)
    (boxDropGlueName : FnName) (conv : CallingConvention) (t_bx_ptr retLoc : LocalName) (nb : BbName) (ub : Option BbName)
    (boxDropGlueFn : Function) (dgPtr : ThinPointer (BasicProvenance Unit)) (c_dg : LocalName)
    (pt_bx_ptr pt_bx retPtr : ThinPointer (BasicProvenance Unit))
    (callerBoxPtrTy : PtrType) (boxTy innerTy : Ty) (ptr : MrThinPtr) (id : AllocId)
    (inSz : Size) (inAl : Align)
    (hblk : fr.func.blocks.get fr.next_block = some blk) (hlen : (fr.next_stmt == blk.statements.len) = true)
    (hterm : blk.terminator = .Call (.Constant (.FnPointer boxDropGlueName) (.Ptr .FnPtr)) conv [.InPlace (.Local t_bx_ptr)] (.Local retLoc) (some nb) ub)
    (hfa0 : fr.func.locals.get t_bx_ptr = some (.Ptr callerBoxPtrTy)) (hga0 : fr.locals.get t_bx_ptr = some pt_bx_ptr)
    (hwf_ptr : (Ty.Ptr callerBoxPtrTy).Wf T pc.env.prog)
    (hcaller_raw : callerBoxPtrTy.safePointee = none)
    (hfret : fr.func.locals.get retLoc = some unitTy) (hgret : fr.locals.get retLoc = some retPtr)
    (hDgPtr : pc.env.fn_ptrs.get boxDropGlueName = some dgPtr)
    (hDgFrom : (pc.env.fnFromPtr (.Ptr (dgPtr.widen none))).run = .ret (.ok boxDropGlueFn))
    (hDgWf : Function.Wf T boxDropGlueFn pc.env.prog) (hDgLoc : boxDropGlueFn.localsValidSize T = true)
    (hDgConv : conv = boxDropGlueFn.calling_convention)
    (hDgRet : boxDropGlueFn.locals.get boxDropGlueFn.ret = some unitTy) (hDgArgs : boxDropGlueFn.args = [c_dg])
    (hDgA0 : boxDropGlueFn.locals.get c_dg = some (.Ptr callerBoxPtrTy))
    (hcompat_u : checkAbiCompatibility unitTy unitTy = .ret true)
    (hcompat_ptr : checkAbiCompatibility (.Ptr callerBoxPtrTy) (.Ptr callerBoxPtrTy) = .ret true)
    (hb_nz : pt_bx.addr ≠ 0) :
    let p_bx : MrPlace := { ptr := pt_bx.widen none, aligned := true }
    ▷ (live_place_pts_uninit T pc.env { ptr := retPtr.widen none, aligned := true } (.own 1) unitTy ∗
        live_place_pts T pc.env { ptr := pt_bx_ptr.widen none, aligned := true } (.own 1) (.Ptr p_bx.ptr) (.Ptr callerBoxPtrTy) ∗
        live_place_pts T pc.env p_bx (.own 1) (.Ptr (ptr.widen none)) boxTy ∗
        live_place_inbounds T p_bx (Target.ptrSize T) ∗
        stackSlotTok T id .Heap ptr.addr inSz inAl ∗
        live_place_pts_uninit T pc.env { ptr := ptr.widen none, aligned := true } (.own 1) innerTy ∗
        live_fn_spec pc.env TermPost boxDropGlueFn
          (fun args => iprop(⌜args = [(.Ptr p_bx.ptr, .Ptr callerBoxPtrTy)] ∧
              p_bx.ptr.metadata = none ∧ p_bx.aligned = true ∧ p_bx.ptr.thin_pointer.addr ≠ 0⌝ ∗
            live_place_pts T pc.env p_bx (.own 1) (.Ptr (ptr.widen none)) boxTy ∗
            live_place_inbounds T p_bx (Target.ptrSize T) ∗
            stackSlotTok T id .Heap ptr.addr inSz inAl ∗
            live_place_pts_uninit T pc.env { ptr := ptr.widen none, aligned := true } (.own 1) innerTy))
          (fun rv => iprop(⌜rv = .Tuple []⌝ ∗
            live_place_pts T pc.env p_bx (.own 1) (.Ptr (ptr.widen none)) boxTy ∗
            live_place_inbounds T p_bx (Target.ptrSize T))) ∗
        (live_place_pts T pc.env { ptr := retPtr.widen none, aligned := true } (.own 1) (.Tuple []) unitTy -∗
          live_place_pts_uninit T pc.env { ptr := pt_bx_ptr.widen none, aligned := true } (.own 1) (.Ptr callerBoxPtrTy) -∗
          live_place_pts T pc.env p_bx (.own 1) (.Ptr (ptr.widen none)) boxTy -∗
          live_place_inbounds T p_bx (Target.ptrSize T) -∗
          cfg_region_wp pc.env TermPost tid exits { stack := callers ++ [fr.jumpToBlock nb], state := .Enabled, unwind_payloads := up })) ⊢@{IProp GF}
      cfg_region_wp pc.env TermPost tid exits { stack := callers ++ [fr], state := .Enabled, unwind_payloads := up } := by
  intro p_bx
  have hno_p : (Ty.Ptr callerBoxPtrTy).hasNoSafePtrs = true := by simp [Ty.hasNoSafePtrs, hcaller_raw]
  have hd_p : (val_valid T pc.env (.Ptr p_bx.ptr) (.Ptr callerBoxPtrTy) : IProp GF) ⊢@{IProp GF}
      WPi (embedLangStep tid (pc.env.checkValueDerefLang (.Ptr p_bx.ptr) (.Ptr callerBoxPtrTy)).run) @> langH T (threadWP pc.env TermPost) NoErrPost; ⊤
        {{ fun () => val_valid T pc.env (.Ptr p_bx.ptr) (.Ptr callerBoxPtrTy) }} := by
    iintro #Hv; ihave Hdf := iwp_checkValueDerefLang_of_noSafePtrs (threadWP pc.env TermPost) NoErrPost tid (Ms := ⊤) pc.env (.Ptr p_bx.ptr) (.Ptr callerBoxPtrTy) hno_p $$ Hv
    iapply wpi_wand $$ Hdf; iintro %_ _; iexact Hv
  have hp_meta : p_bx.ptr.metadata = none := rfl
  have hp_al : p_bx.aligned = true := rfl
  have hp_nz : p_bx.ptr.thin_pointer.addr ≠ 0 := hb_nz
  let PreSub : SpecList (MrValue × Ty) → IProp GF := fun args =>
    iprop(⌜args = [(.Ptr p_bx.ptr, .Ptr callerBoxPtrTy)] ∧
        p_bx.ptr.metadata = none ∧ p_bx.aligned = true ∧ p_bx.ptr.thin_pointer.addr ≠ 0⌝ ∗
      live_place_pts T pc.env p_bx (.own 1) (.Ptr (ptr.widen none)) boxTy ∗
      live_place_inbounds T p_bx (Target.ptrSize T) ∗
      stackSlotTok T id .Heap ptr.addr inSz inAl ∗
      live_place_pts_uninit T pc.env { ptr := ptr.widen none, aligned := true } (.own 1) innerTy)
  let PostSub : MrValue → IProp GF := fun rv =>
    iprop(⌜rv = .Tuple []⌝ ∗
      live_place_pts T pc.env p_bx (.own 1) (.Ptr (ptr.widen none)) boxTy ∗
      live_place_inbounds T p_bx (Target.ptrSize T))
  have hpre_later :
      (live_place_pts_uninit T pc.env { ptr := retPtr.widen none, aligned := true } (.own 1) unitTy ∗
        live_place_pts T pc.env { ptr := pt_bx_ptr.widen none, aligned := true } (.own 1) (.Ptr p_bx.ptr) (.Ptr callerBoxPtrTy) ∗
        live_place_pts T pc.env p_bx (.own 1) (.Ptr (ptr.widen none)) boxTy ∗
        live_place_inbounds T p_bx (Target.ptrSize T) ∗
        stackSlotTok T id .Heap ptr.addr inSz inAl ∗
        live_place_pts_uninit T pc.env { ptr := ptr.widen none, aligned := true } (.own 1) innerTy ∗
        live_fn_spec pc.env TermPost boxDropGlueFn PreSub PostSub ∗
        (live_place_pts T pc.env { ptr := retPtr.widen none, aligned := true } (.own 1) (.Tuple []) unitTy -∗
          live_place_pts_uninit T pc.env { ptr := pt_bx_ptr.widen none, aligned := true } (.own 1) (.Ptr callerBoxPtrTy) -∗
          live_place_pts T pc.env p_bx (.own 1) (.Ptr (ptr.widen none)) boxTy -∗
          live_place_inbounds T p_bx (Target.ptrSize T) -∗
          cfg_region_wp pc.env TermPost tid exits { stack := callers ++ [fr.jumpToBlock nb], state := .Enabled, unwind_payloads := up })) ⊢@{IProp GF}
      (live_place_pts_uninit T pc.env { ptr := retPtr.widen none, aligned := true } (.own 1) unitTy ∗
        live_place_pts T pc.env { ptr := pt_bx_ptr.widen none, aligned := true } (.own 1) (.Ptr p_bx.ptr) (.Ptr callerBoxPtrTy) ∗
        val_valid T pc.env (.Ptr p_bx.ptr) (.Ptr callerBoxPtrTy) ∗
        (live_place_pts T pc.env p_bx (.own 1) (.Ptr (ptr.widen none)) boxTy ∗
          live_place_inbounds T p_bx (Target.ptrSize T) ∗
          stackSlotTok T id .Heap ptr.addr inSz inAl ∗
          live_place_pts_uninit T pc.env { ptr := ptr.widen none, aligned := true } (.own 1) innerTy) ∗
        live_fn_spec pc.env TermPost boxDropGlueFn PreSub PostSub ∗
        (∀ rv, emp -∗ PostSub rv -∗
          live_place_pts T pc.env { ptr := retPtr.widen none, aligned := true } (.own 1) rv unitTy -∗
          live_place_pts_uninit T pc.env { ptr := pt_bx_ptr.widen none, aligned := true } (.own 1) (.Ptr callerBoxPtrTy) -∗
          cfg_region_wp pc.env TermPost tid exits { stack := callers ++ [fr.jumpToBlock nb], state := .Enabled, unwind_payloads := up })) := by
    iintro ⟨Hret, Hptr, Hbx, #Hinb_bx, Htok, Hun_in, Hfn, Hk⟩
    icases live_place_pts_extract_val_valid pc.env { ptr := pt_bx_ptr.widen none, aligned := true } (.own 1) (.Ptr p_bx.ptr) (.Ptr callerBoxPtrTy) $$ Hptr with ⟨Hptr, #Hv⟩
    isplitl [Hret]; · iexact Hret
    isplitl [Hptr]; · iexact Hptr
    isplitr; · iexact Hv
    isplitl [Hbx Htok Hun_in]; · iframe Hbx Hinb_bx Htok Hun_in
    isplitl [Hfn]; · iexact Hfn
    iintro %rv _ ⟨%hrv, Hbx', #Hinb'⟩ Hpret Hpun; subst hrv
    iapply Hk $$ Hpret Hpun Hbx' Hinb'
  refine (BI.later_mono hpre_later).trans ?_
  exact arc_step_call1_ptr hwide pc.env TermPost tid exits callers fr up blk boxDropGlueName conv t_bx_ptr retLoc nb ub boxDropGlueFn dgPtr c_dg
    pt_bx_ptr retPtr (.Ptr callerBoxPtrTy) (.Ptr callerBoxPtrTy) unitTy (.Ptr p_bx.ptr)
    (val_valid T pc.env (.Ptr p_bx.ptr) (.Ptr callerBoxPtrTy))
    iprop(live_place_pts T pc.env p_bx (.own 1) (.Ptr (ptr.widen none)) boxTy ∗
      live_place_inbounds T p_bx (Target.ptrSize T) ∗ stackSlotTok T id .Heap ptr.addr inSz inAl ∗
      live_place_pts_uninit T pc.env { ptr := ptr.widen none, aligned := true } (.own 1) innerTy)
    iprop(emp) PreSub PostSub
    hblk hlen hterm hfa0 hga0 hwf_ptr hd_p hfret hgret hDgPtr hDgFrom hDgWf hDgLoc hDgConv hDgRet hDgArgs hDgA0 hcompat_u hcompat_ptr
    (by
      iintro ⟨⟨Hbx', #Hinb', Htok', Hun'⟩, _⟩
      dsimp only [PreSub]
      isplitl [Hbx' Htok' Hun']
      · isplitr; · ipureintro; exact ⟨rfl, hp_meta, hp_al, hp_nz⟩
        iframe Hbx' Hinb' Htok' Hun'
      · itrivial)

end ArcDropLayer2WP

/-! ## Section 2: Silent `Arc<T>` Drop Kernel Sanity Checks (`0` Banned Tokens) -/

section ArcDropSanityChecks

private example {T : Type} [Target T] {GF : BundledGFunctors} {hlc : HasLC}
    [InvGS_gen hlc GF] [BasicMemGS T GF] [LLBCBaseGS GF] [ArcLibGS GF]
    {Eff : _root_.ITree.Effect.{0}} {pc : ProgCtx T}
    (H_T : HiTyRel T GF Eff pc) (L : ArcInnerLayout T)
    (arcSem : SemTyInterp T GF pc) (br : ArcPtrBridge pc arcSem)
    {MSpecs : MagicSpecs GF Eff} {TermPost : TerminationInfo → IProp GF}
    (x : H_T.HiTy) (Φ : Unit → IProp GF) :
    Φ () ⊢@{IProp GF} wpWith MSpecs ⊤ TermPost (arc_hi_drop_itree H_T L arcSem br x) Φ :=
  wpWith_arc_hi_drop_itree H_T L arcSem br x Φ

end ArcDropSanityChecks

end Aeneas.Stdlib
