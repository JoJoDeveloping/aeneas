/-
  `Vec<T, Global>::clear` Weakest-Precondition Proofs & Silent Canaries (`Aeneas.Stdlib.VecClearWPCore`).

  Companion to `Proofs.Aeneas.Stdlib.VecCoreWPCore` (`M69a3`), providing:
  - `vec_live_wp_assign_field2_zero` & `vec_live_wp_assign_ptrOffset_local`
  - `lfn_spec_vecClear_pureDrop` (`[HiPureDrop H_T]`, unconditional ZST & non-ZST)
  - `lfn_spec_vecClear` (general element-drop loop over `vec_clear_itree`)
  - Section 5: Silent kernel sanity canaries (`VecCoreSanityCanaries`).
-/
import Proofs.Aeneas.Stdlib.VecCoreWPCore

set_option autoImplicit false
set_option relaxedAutoImplicit false

local stepindex Nat

namespace Aeneas.Stdlib

open _root_.Iris _root_.Iris.Std _root_.Iris.Algebra _root_.Iris.BI _root_.Iris.ProofMode
open _root_.IrisITree
open _root_.Specr _root_.MiniRust _root_.MiniRust.Poly _root_.MiniRust.Iris
open _root_.LLBC _root_.LLBC.Poly _root_.LLBC.IrisExt _root_.LLBC.Showcases
open _root_.Aeneas.Std _root_.Aeneas.HiRel _root_.Aeneas.ITree _root_.Aeneas.IrisWP

section VecClearSpecsAndWPs

variable {GF : BundledGFunctors} {hlc : HasLC}
  [InvGS_gen hlc GF] [BasicMemGS X86_64 GF] [LLBCBaseGS GF]
  [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF]
  {Eff : _root_.ITree.Effect.{0}} {pc : ProgCtx X86_64}

omit [LLBCBaseGS GF] in
private theorem vec_live_wp_assign_field2_zero
    (TermPost : TerminationInfo → IProp GF) (tid : ThreadId)
    (exits : BbName → Thread (BasicMem X86_64) → IProp GF)
    (callers : SpecList (StackFrame (BasicMem X86_64))) (fr : StackFrame (BasicMem X86_64))
    (up : SpecList (ThinPointer (BasicProvenance Unit))) (blk : BasicBlock)
    (callerPtrTy : PtrType) (vecPt : PointeeInfo)
    (hcaller : callerPtrTy = .Ref .Mutable vecPt) (hpt_lay : vecPt.layout = .Sized ⟨24⟩ ⟨3⟩)
    (a1 : LocalName) (pa1 : ThinPointer (BasicProvenance Unit))
    (p_vec : MrPlace) (ptr : MrPtr) (cap len : Int)
    (hblk : fr.func.blocks.get fr.next_block = some blk)
    (hne : (fr.next_stmt == blk.statements.len) = false)
    (hstmt : blk.statements.indexAtM fr.next_stmt =
      .ret (.Assign (.Field (.Deref (.Load (.Local a1)) (vecCanonTy X86_64)) 2) (.Constant (.Int 0) u64Ty)))
    (hfa1 : fr.func.locals.get a1 = some (.Ptr callerPtrTy))
    (ha1 : fr.locals.get a1 = some pa1)
    (hwfa1 : (Ty.Ptr callerPtrTy).Wf X86_64 pc.env.prog)
    (hmeta_v : p_vec.ptr.metadata = none) (hal_v : p_vec.aligned = true)
    (hpv_pos : 0 < p_vec.ptr.thin_pointer.addr)
    (hpv_inb : SpecInt.inBounds (p_vec.ptr.thin_pointer.addr + 24) .Unsigned (Target.ptrSize X86_64) = true)
    (hpv_al : (⟨3⟩ : Align).isAligned p_vec.ptr.thin_pointer.addr = true) :
    ▷ (live_place_pts X86_64 pc.env { ptr := pa1.widen none, aligned := true } (.own 1) (.Ptr p_vec.ptr) (.Ptr callerPtrTy) ∗
        live_place_pts X86_64 pc.env p_vec (.own 1) (vecCanonMrVal ptr cap len) (vecCanonTy X86_64) ∗
        live_place_inbounds X86_64 p_vec ⟨24⟩ ∗
        (live_place_pts X86_64 pc.env { ptr := pa1.widen none, aligned := true } (.own 1) (.Ptr p_vec.ptr) (.Ptr callerPtrTy) -∗
          live_place_pts X86_64 pc.env p_vec (.own 1) (vecCanonMrVal ptr cap 0) (vecCanonTy X86_64) -∗
          live_place_inbounds X86_64 p_vec ⟨24⟩ -∗
          cfg_region_wp pc.env TermPost tid exits
            { stack := callers ++ [{ fr with next_stmt := fr.next_stmt + 1 }], state := .Enabled, unwind_payloads := up })) ⊢
      cfg_region_wp pc.env TermPost tid exits { stack := callers ++ [fr], state := .Enabled, unwind_payloads := up } := by
  subst callerPtrTy
  have hwf_vec : (vecCanonTy X86_64).Wf X86_64 pc.env.prog := vecCanonTy_wf pc.env.prog
  have hwf_u64 : (Ty.Int (IntType.usizeTy X86_64)).Wf X86_64 pc.env.prog := ty_wf_u64_X86_64 pc.env.prog
  have hsz_pt : pc.env.computeSize vecPt.layout p_vec.ptr.metadata = .ret ⟨24⟩ := by
    unfold GlobalEnv.computeSize LayoutStrategy.computeSizeAndAlign; rw [hpt_lay, hmeta_v]; rfl
  have hal_pt : pc.env.computeAlign vecPt.layout p_vec.ptr.metadata = .ret ⟨3⟩ := by
    unfold GlobalEnv.computeAlign LayoutStrategy.computeSizeAndAlign; rw [hpt_lay, hmeta_v]; rfl
  have hp_vec_eq : ({ ptr := p_vec.ptr, aligned := true } : MrPlace) = p_vec := by
    rcases p_vec with ⟨p, a⟩; dsimp only at hal_v; subst hal_v; rfl
  have hsafe : (PtrType.Ref .Mutable vecPt).safePointee = some vecPt := rfl
  have hlay_fld : (Ty.Int (IntType.usizeTy X86_64)).layout? X86_64 =
      some (.Sized ⟨8⟩ (min ⟨3⟩ (Target.intMaxAlign X86_64))) := ty_layout_u64_X86_64
  have hfield : ([(Size.ZERO, Ty.Ptr (.Raw .None)), (Target.ptrSize X86_64, .Int (IntType.usizeTy X86_64)),
      ((Target.ptrSize X86_64).mulNat 2, .Int (IntType.usizeTy X86_64))])[2]? =
      some ((Target.ptrSize X86_64).mulNat 2, .Int (IntType.usizeTy X86_64)) := rfl
  have hinbs := vecCanonTy_field_inbounds p_vec.ptr.thin_pointer hpv_pos hpv_inb
  have hal_flds := vecCanonTy_field_aligned p_vec.ptr.thin_pointer hpv_al
  refine live_wp_assign_place pc.env TermPost tid exits callers fr up blk
    (.Field (.Deref (.Load (.Local a1)) (vecCanonTy X86_64)) 2) (.Constant (.Int 0) u64Ty) _ hblk hne hstmt ?_
  iintro ⟨Ha1, Hpvec, #Hinb, Hk⟩
  ihave Hld := iwp_evalValue_load_local_live (threadWP pc.env TermPost) _root_.MiniRust.Iris.NoErrPost tid
    { stack := callers ++ [fr], state := .Enabled, unwind_payloads := up } pc.env fr a1 (.Ptr (.Ref .Mutable vecPt)) pa1 (.own 1)
    (.Ptr p_vec.ptr) iprop(live_place_pts X86_64 pc.env p_vec (.own 1) (vecCanonMrVal ptr cap len) (vecCanonTy X86_64) ∗
      live_place_inbounds X86_64 p_vec ⟨24⟩)
    (Thread.curFrame_append_singleton callers fr .Enabled up) hfa1 ha1 hwfa1
    (live_checkValueDeref_ptr_sized (threadWP pc.env TermPost) _root_.MiniRust.Iris.NoErrPost tid pc.env p_vec (.own 1)
      (vecCanonMrVal ptr cap len) (vecCanonTy X86_64) (.Ref .Mutable vecPt) vecPt ⟨24⟩ ⟨3⟩
      hsafe hsz_pt vecCanonTy_layout?) $$ [Ha1 Hpvec]
  · iframe Ha1 Hpvec Hinb
  apply (iwp_evalPlace_field (threadWP pc.env TermPost) _root_.MiniRust.Iris.NoErrPost tid)
  apply (iwp_evalPlace_deref_safe_live (threadWP pc.env TermPost) _root_.MiniRust.Iris.NoErrPost tid)
  iintro ⟨⟨#Hinb0, Hk⟩, Hld⟩
  iapply IrisITree.wpi_wand $$ Hld; iintro %res_r ⟨%hres_r, Ha1', ⟨Hpvec', #Hinb'⟩⟩; subst hres_r; dsimp only
  iexists p_vec.ptr, (.Ref .Mutable vecPt), vecPt, ⟨3⟩, ⟨24⟩,
    (.Sized ⟨24⟩ ⟨3⟩), ⟨3⟩, (.own 1), (vecCanonMrVal ptr cap len), (vecCanonTy X86_64), ⟨3⟩
  have hal_sz24 : pc.env.computeAlign (.Sized ⟨24⟩ ⟨3⟩) p_vec.ptr.metadata = .ret ⟨3⟩ := by
    unfold GlobalEnv.computeAlign LayoutStrategy.computeSizeAndAlign; rw [hmeta_v]; rfl
  isplitr; · ipureintro; exact ⟨rfl, rfl, hsafe, hal_pt, hpv_al, hsz_pt, rfl, hal_sz24, vecCanonTy_layout?⟩
  rw [hpv_al, hp_vec_eq]
  isplitl [Hpvec']; · iexact Hpvec'
  isplitr; · iexact Hinb'
  iintro Hpvec''
  have hacc_off := live_place_pts_to_ptr_inbounds_offset_acc (GF := GF) pc.env p_vec (.own 1)
    (vecCanonMrVal ptr cap len) (vecCanonTy X86_64) ⟨24⟩ ⟨3⟩ Size.ZERO ((Target.ptrSize X86_64).mulNat 2)
    vecCanonTy_layout? (by decide)
  have hp_z : (placeOffset p_vec Size.ZERO).ptr.thin_pointer = p_vec.ptr.thin_pointer := by
    simp [placeOffset, Size.ZERO, Size.bytes, ThinPointer.widen]
  rw [hp_z] at hacc_off
  icases hacc_off $$ [Hpvec'' Hinb'] with ⟨%dq_a, Hraw, Halive, Hclose_off⟩; · iframe Hpvec'' Hinb'
  have hsz_z : pc.env.computeSize (.Sized ⟨24⟩ ⟨3⟩) p_vec.ptr.metadata = .ret ⟨24⟩ := by
    simp [GlobalEnv.computeSize, hmeta_v]; rfl
  iexists [(Size.ZERO, Ty.Ptr (.Raw .None)), (Target.ptrSize X86_64, .Int (IntType.usizeTy X86_64)),
      ((Target.ptrSize X86_64).mulNat 2, .Int (IntType.usizeTy X86_64))],
    ⟨(Target.ptrSize X86_64).mulNat 3, Target.ptrAlign X86_64, none⟩, none,
    ((Target.ptrSize X86_64).mulNat 2), (.Int (IntType.usizeTy X86_64)), (.Sized ⟨24⟩ ⟨3⟩), ⟨24⟩,
    (.Sized ⟨8⟩ (min ⟨3⟩ (Target.intMaxAlign X86_64))), dq_a
  isplitr
  · ipureintro; refine ⟨rfl, by decide, by decide, rfl, rfl, hsz_z, by decide, ?_, by decide, hinbs.2.2⟩
    exact Ty.layout_eq_ret_of_layout? X86_64 (.Int (IntType.usizeTy X86_64)) _ hlay_fld
  isplitl [Halive]; · iexact Halive
  iintro Halive'; simp only [show (!(LayoutStrategy.Sized ⟨8⟩ (min ⟨3⟩ (Target.intMaxAlign X86_64))).isSized) = false from rfl, Bool.false_eq_true, ↓reduceIte]
  ihave Hpvec''' := Hclose_off $$ Hraw Halive'
  icases (show live_place_pts (GF := GF) X86_64 pc.env p_vec (.own 1) (vecCanonMrVal ptr cap len) (vecCanonTy X86_64) ⊢
      _ from live_place_pts_tuple_field_acc_write (GF := GF) pc.env p_vec [.Ptr ptr, .Int cap, .Int len]
      [(Size.ZERO, Ty.Ptr (.Raw .None)), (Target.ptrSize X86_64, .Int (IntType.usizeTy X86_64)),
        ((Target.ptrSize X86_64).mulNat 2, .Int (IntType.usizeTy X86_64))]
      ⟨(Target.ptrSize X86_64).mulNat 3, Target.ptrAlign X86_64, none⟩
      2 ((Target.ptrSize X86_64).mulNat 2) (.Int (IntType.usizeTy X86_64)) hwf_vec hal_flds hfield) $$
    Hpvec''' with ⟨%vi, _, Hfld, Hclose_fld⟩
  have hfld_p : ({ ptr := (ThinPointer.widen { addr := p_vec.ptr.thin_pointer.addr + ((Target.ptrSize X86_64).mulNat 2).bytes, provenance := p_vec.ptr.thin_pointer.provenance } none), aligned := true } : MrPlace) =
      placeOffset p_vec ((Target.ptrSize X86_64).mulNat 2) := by
    simp [placeOffset, ThinPointer.widen, hal_v]
  rw [hfld_p]
  ihave Hc0 := iwp_evalValue_constant_int (threadWP pc.env TermPost) _root_.MiniRust.Iris.NoErrPost tid (Ms := ⊤)
    { stack := callers ++ [fr], state := .Enabled, unwind_payloads := up } pc.env 0 u64Ty
  iapply IrisITree.wpi_wand $$ [Hc0]; · iapply Hc0; itrivial
  iintro %r0 %hr0; subst hr0; dsimp only
  iexists vi; isplitr; · ipureintro; exact ⟨rfl, widePtrWf_X86_64, hwf_u64⟩
  isplitl [Hfld]; · iexact Hfld
  isplitr; · unfold val_valid; ipureintro; exact x86_64_usize_canRepresent_ofNat (by decide)
  iintro Hfld'
  ihave Hp_back := Hclose_fld $$ %(.Int 0) Hfld'
  ihave Hp_back' : live_place_pts X86_64 pc.env p_vec (.own 1) (vecCanonMrVal ptr cap 0) (vecCanonTy X86_64) $$ [Hp_back]
  · iapply (show live_place_pts (GF := GF) X86_64 pc.env p_vec (.own 1)
      (Value.Tuple ([.Ptr ptr, .Int cap, .Int len].set 2 (.Int 0)))
      (Ty.Tuple [(Size.ZERO, Ty.Ptr (.Raw .None)), (Target.ptrSize X86_64, .Int (IntType.usizeTy X86_64)),
        ((Target.ptrSize X86_64).mulNat 2, .Int (IntType.usizeTy X86_64))]
        ⟨(Target.ptrSize X86_64).mulNat 3, Target.ptrAlign X86_64, none⟩ none) ⊢
      live_place_pts X86_64 pc.env p_vec (.own 1) (vecCanonMrVal ptr cap 0) (vecCanonTy X86_64) from .rfl)
    iexact Hp_back
  iexists callers, fr; isplitr; · ipureintro; exact ⟨rfl, rfl⟩
  iapply Hk $$ Ha1' Hp_back' Hinb'

omit [LLBCBaseGS GF] in
private theorem vec_live_wp_assign_ptrOffset_local
    (TermPost : TerminationInfo → IProp GF) (tid : ThreadId)
    (exits : BbName → Thread (BasicMem X86_64) → IProp GF)
    (callers : SpecList (StackFrame (BasicMem X86_64))) (fr : StackFrame (BasicMem X86_64))
    (up : SpecList (ThinPointer (BasicProvenance Unit))) (blk : BasicBlock)
    (ptrLoc : LocalName) (slotPtr curPtr : ThinPointer (BasicProvenance Unit)) (stepBytes : Int)
    (hblk : fr.func.blocks.get fr.next_block = some blk)
    (hne : (fr.next_stmt == blk.statements.len) = false)
    (hstmt : blk.statements.indexAtM fr.next_stmt =
      .ret (.Assign (.Local ptrLoc) (.BinOp (.PtrOffset false) (.Load (.Local ptrLoc)) (.Constant (.Int stepBytes) u64Ty))))
    (hf : fr.func.locals.get ptrLoc = some (.Ptr (.Raw .None)))
    (hl : fr.locals.get ptrLoc = some slotPtr)
    (hwf : (Ty.Ptr (.Raw .None)).Wf X86_64 pc.env.prog)
    (hinb_next : SpecInt.inBounds (curPtr.addr + stepBytes) .Unsigned (Target.ptrSize X86_64) = true) :
    let nextPtr : ThinPointer (BasicProvenance Unit) :=
      { addr := curPtr.addr + stepBytes, provenance := curPtr.provenance }
    ▷ (live_place_pts X86_64 pc.env { ptr := slotPtr.widen none, aligned := true } (.own 1)
          (.Ptr (curPtr.widen none)) (.Ptr (.Raw .None)) ∗
        (live_place_pts X86_64 pc.env { ptr := slotPtr.widen none, aligned := true } (.own 1)
          (.Ptr (nextPtr.widen none)) (.Ptr (.Raw .None)) -∗
          cfg_region_wp pc.env TermPost tid exits
            { stack := callers ++ [{ fr with next_stmt := fr.next_stmt + 1 }], state := .Enabled, unwind_payloads := up })) ⊢
      cfg_region_wp pc.env TermPost tid exits { stack := callers ++ [fr], state := .Enabled, unwind_payloads := up } := by
  intro nextPtr
  refine live_wp_assign_place pc.env TermPost tid exits callers fr up blk (.Local ptrLoc)
    (.BinOp (.PtrOffset false) (.Load (.Local ptrLoc)) (.Constant (.Int stepBytes) u64Ty)) _ hblk hne hstmt ?_
  iintro ⟨Hp, Hk⟩
  ihave Hpl := iwp_evalPlace_local (threadWP pc.env TermPost) _root_.MiniRust.Iris.NoErrPost tid (Ms := ⊤)
    { stack := callers ++ [fr], state := .Enabled, unwind_payloads := up } pc.env ptrLoc fr
    (.Ptr (.Raw .None)) slotPtr (Thread.curFrame_append_singleton callers fr .Enabled up) hf hl
  iapply IrisITree.wpi_wand $$ [Hpl]; · iapply Hpl; itrivial
  iintro %r0 %hr0; subst hr0; dsimp only
  apply (iwp_evalValue_ptrOffset_wrapping (threadWP pc.env TermPost) _root_.MiniRust.Iris.NoErrPost tid)
  iintro ⟨⟨Hp, Hk⟩, _⟩
  ihave Hld := iwp_evalValue_load_local_noSafePtrs_live (threadWP pc.env TermPost) _root_.MiniRust.Iris.NoErrPost tid
    { stack := callers ++ [fr], state := .Enabled, unwind_payloads := up } pc.env fr ptrLoc (.Ptr (.Raw .None))
    slotPtr (.own 1) (.Ptr (curPtr.widen none)) (Thread.curFrame_append_singleton callers fr .Enabled up)
    hf hl hwf (ty_hasNoSafePtrs_rawPtr .None) $$ Hp
  iapply IrisITree.wpi_wand $$ Hld; iintro %r1 ⟨%hr1, Hp'⟩; subst hr1; dsimp only
  ihave Hc := iwp_evalValue_constant_int (threadWP pc.env TermPost) _root_.MiniRust.Iris.NoErrPost tid (Ms := ⊤)
    { stack := callers ++ [fr], state := .Enabled, unwind_payloads := up } pc.env stepBytes u64Ty
  iapply IrisITree.wpi_wand $$ [Hc]; · iapply Hc; itrivial
  iintro %r2 %hr2; subst hr2; dsimp only
  iexists curPtr, stepBytes; isplitr; · ipureintro; exact ⟨rfl, rfl⟩
  rw [thinPointer_wrappingOffset_eq_add X86_64 curPtr stepBytes hinb_next]
  iexists (.Ptr (curPtr.widen none))
  isplitr; · ipureintro; exact ⟨rfl, widePtrWf_X86_64, hwf⟩
  isplitl [Hp']; · iexact Hp'
  isplitr; · unfold val_valid ptr_valid PtrType.safePointee; ipureintro; exact ⟨hinb_next, trivial, trivial⟩
  iintro Hp''; iexists callers, fr; isplitr; · ipureintro; exact ⟨rfl, rfl⟩
  iapply Hk $$ Hp''

omit [LLBCBaseGS GF] in
private theorem vec_live_wp_assign_add1_local_u64
    (TermPost : TerminationInfo → IProp GF) (tid : ThreadId)
    (exits : BbName → Thread (BasicMem X86_64) → IProp GF)
    (callers : SpecList (StackFrame (BasicMem X86_64))) (fr : StackFrame (BasicMem X86_64))
    (up : SpecList (ThinPointer (BasicProvenance Unit))) (blk : BasicBlock)
    (loc : LocalName) (slotPtr : ThinPointer (BasicProvenance Unit)) (v1 : Int)
    (hblk : fr.func.blocks.get fr.next_block = some blk)
    (hne : (fr.next_stmt == blk.statements.len) = false)
    (hstmt : blk.statements.indexAtM fr.next_stmt =
      .ret (.Assign (.Local loc) (.BinOp (.Int .Add) (.Load (.Local loc)) (.Constant (.Int 1) u64Ty))))
    (hf : fr.func.locals.get loc = some u64Ty)
    (hl : fr.locals.get loc = some slotPtr)
    (hwf : u64Ty.Wf X86_64 pc.env.prog)
    (hrep : u64IntTy.canRepresent (v1 + 1) = true) :
    ▷ (live_place_pts X86_64 pc.env { ptr := slotPtr.widen none, aligned := true } (.own 1) (.Int v1) u64Ty ∗
        (live_place_pts X86_64 pc.env { ptr := slotPtr.widen none, aligned := true } (.own 1) (.Int (v1 + 1)) u64Ty -∗
          cfg_region_wp pc.env TermPost tid exits
            { stack := callers ++ [{ fr with next_stmt := fr.next_stmt + 1 }], state := .Enabled, unwind_payloads := up })) ⊢
      cfg_region_wp pc.env TermPost tid exits { stack := callers ++ [fr], state := .Enabled, unwind_payloads := up } := by
  refine live_wp_assign_place pc.env TermPost tid exits callers fr up blk (.Local loc)
    (.BinOp (.Int .Add) (.Load (.Local loc)) (.Constant (.Int 1) u64Ty)) _ hblk hne hstmt ?_
  iintro ⟨Hp, Hk⟩
  ihave Hpl := iwp_evalPlace_local (threadWP pc.env TermPost) _root_.MiniRust.Iris.NoErrPost tid (Ms := ⊤)
    { stack := callers ++ [fr], state := .Enabled, unwind_payloads := up } pc.env loc fr
    u64Ty slotPtr (Thread.curFrame_append_singleton callers fr .Enabled up) hf hl
  iapply IrisITree.wpi_wand $$ [Hpl]; · iapply Hpl; itrivial
  iintro %r0 %hr0; subst hr0; dsimp only
  apply (iwp_evalValue_binOp_int (threadWP pc.env TermPost) _root_.MiniRust.Iris.NoErrPost tid)
  iintro ⟨⟨Hp, Hk⟩, _⟩
  ihave Hld := iwp_evalValue_load_local_noSafePtrs_live (threadWP pc.env TermPost) _root_.MiniRust.Iris.NoErrPost tid
    { stack := callers ++ [fr], state := .Enabled, unwind_payloads := up } pc.env fr loc u64Ty
    slotPtr (.own 1) (.Int v1) (Thread.curFrame_append_singleton callers fr .Enabled up)
    hf hl hwf ty_hasNoSafePtrs_u64 $$ Hp
  iapply IrisITree.wpi_wand $$ Hld; iintro %r1 ⟨%hr1, Hp'⟩; subst hr1; dsimp only
  ihave Hc := iwp_evalValue_constant_int (threadWP pc.env TermPost) _root_.MiniRust.Iris.NoErrPost tid (Ms := ⊤)
    { stack := callers ++ [fr], state := .Enabled, unwind_payloads := up } pc.env 1 u64Ty
  iapply IrisITree.wpi_wand $$ [Hc]; · iapply Hc; itrivial
  iintro %r2 %hr2; subst hr2; dsimp only
  iexists v1, 1, (v1 + 1), u64IntTy
  isplitr; · ipureintro; exact ⟨rfl, rfl, rfl, rfl⟩
  rw [bringInBounds_eq_of_canRepresent u64IntTy (v1 + 1) hrep]
  iexists (.Int v1)
  isplitr; · ipureintro; exact ⟨rfl, widePtrWf_X86_64, hwf⟩
  isplitl [Hp']; · iexact Hp'
  isplitr; · unfold val_valid IntType.canRepresent; dsimp only; ipureintro; exact hrep
  iintro Hp''; iexists callers, fr; isplitr; · ipureintro; exact ⟨rfl, rfl⟩
  iapply Hk $$ Hp''

/-- End-to-end CFG verification of `Vec::<T>::clear(&mut self)` under `[HiPureDrop H_T]`
    (`vecClearPureDropLFnSpec`), covering both ZST `Vec<()>` and non-ZST `Vec<T>`. -/
theorem lfn_spec_vecClear_pureDrop (TermPost : TerminationInfo → IProp GF)
    (H_T : HiTyRel X86_64 GF Eff pc) [HiPureDrop H_T]
    (elemSz : Size) (elemAl : Align)
    (vecSem : SemTyInterp X86_64 GF pc) (br : VecSemBridge pc vecSem)
    (h_own : ∀ γt p v', vecSem.ownPlace γt p v' ⊣⊢@{IProp GF} (vecSemTyInterp_x86_64 pc).ownPlace γt p v')
    (hZst : elemSz.bytesNat = 0 → VecZstShareSpec H_T)
    (hlay_el : H_T.semInterp.resolvedTy.ty.layout? X86_64 = some (.Sized elemSz elemAl))
    (hsized : H_T.semInterp.resolvedTy.pointee.layout.isSized = true)
    (callerPtrTy : PtrType) (vecPt : PointeeInfo)
    (hcaller : callerPtrTy = .Ref .Mutable vecPt) (hpt_lay : vecPt.layout = .Sized ⟨24⟩ ⟨3⟩)
    (p_vec : MrPlace) (xs : List H_T.HiTy) (v : LLBCVal)
    (hpv_pos : 0 < p_vec.ptr.thin_pointer.addr)
    (hpv_inb : SpecInt.inBounds (p_vec.ptr.thin_pointer.addr + 24) .Unsigned (Target.ptrSize X86_64) = true)
    (func : Function) (a1 : LocalName) (b0 : BbName) (pre_stmts : List Statement)
    (hwf_fn : Function.Wf X86_64 func pc.env.prog) (hstart : func.start = b0)
    (hargs : func.args = [a1]) (hret : func.ret = ln 0) (ha1_lt : compare a1 (ln 1) = .lt) (hne01 : ln 0 ≠ a1)
    (hf0 : func.locals.get (ln 0) = some _root_.MiniRust.unitTy) (hfa1 : func.locals.get a1 = some (.Ptr callerPtrTy))
    (hbb0 : func.blocks.get b0 = some ⟨pre_stmts ++
      [.Assign (.Field (.Deref (.Load (.Local a1)) (vecCanonTy X86_64)) 2) (.Constant (.Int 0) u64Ty),
       .Assign (.Local (ln 0)) (.Tuple [] _root_.MiniRust.unitTy)], .Return, .Regular⟩)
    (hpre : pre_stmts = [] ∨ pre_stmts = [.Validate (.Local a1) true]) :
    ⊢@{IProp GF} lfn_spec pc TermPost func (vecClearPureDropLFnSpec H_T elemSz elemAl vecSem br hZst callerPtrTy p_vec xs v) := by
  subst callerPtrTy
  unfold vecClearPureDropLFnSpec lfn_spec lfn_wp live_fn_wp; dsimp only
  imodintro
  iintro %γt %F %tid %callers %caller_fr %nb %ub %caller_ret_ptr %st %up
  have hwf0 : _root_.MiniRust.unitTy.Wf X86_64 pc.env.prog := (Function.wf_locals_get hwf_fn hf0).1
  have hwfa1 : (Ty.Ptr (.Ref .Mutable vecPt)).Wf X86_64 pc.env.prog := (Function.wf_locals_get hwf_fn hfa1).1
  have hlay_ref : (Ty.Ptr (.Ref .Mutable vecPt)).layout? X86_64 = some (.Sized (Target.ptrSize X86_64) (Target.ptrAlign X86_64)) := by
    unfold Ty.layout?; rw [ite_eq_left (by simp [PtrType.metaKind, hpt_lay, LayoutStrategy.metaKind])]
  iintro %callee_fr %ret_ptr %arg_ptrs %args %callee_ret_ty %hp ⟨⟨%⟨hargs_eq, hmeta_v, hal_v, _⟩, Hna, Hown, #Hinb⟩, Hpool⟩ Hret Hargs Hdst Hcont
  have hown_conv : ∀ xs' v',
      (vecHiTyRelWithSem H_T elemSz elemAl vecSem br hZst).ownHiPlace γt p_vec xs' v' ⊣⊢@{IProp GF}
        (vecHiTyRel H_T elemSz elemAl hZst).ownHiPlace γt p_vec xs' v' := fun xs' v' => by
    unfold HiTyRel.ownHiPlace; dsimp only [vecHiTyRelWithSem, vecHiTyRel, mkNoSafePtrHiTyRel]
    isplit <;> iintro ⟨Hr, Hp⟩ <;> isplitl [Hr]
    · iexact Hr
    · iapply (h_own γt p_vec v').mp; iexact Hp
    · iexact Hr
    · iapply (h_own γt p_vec v').mpr; iexact Hp
  have hlive_spec : ⊢@{IProp GF} live_fn_spec pc.env TermPost func
      (fun a => iprop(((⌜a = [(.Ptr p_vec.ptr, .Ptr (.Ref .Mutable vecPt))]⌝ ∗
          (vecHiTyRelWithSem H_T elemSz elemAl vecSem br hZst).ownHiPlace γt p_vec xs v ∗
          live_place_inbounds X86_64 p_vec ⟨24⟩) ∗ NaPool γt (↑unsyncN)) ∗ NaPool γt F))
      (fun rv => iprop((⌜rv = .Tuple []⌝ ∗
          (∃ v' : LLBCVal, (vecHiTyRelWithSem H_T elemSz elemAl vecSem br hZst).ownHiPlace γt p_vec [] v') ∗
          live_place_inbounds X86_64 p_vec ⟨24⟩) ∗ NaPool γt (↑unsyncN) ∗ NaPool γt F)) := by
    refine std_enter_fn_1 pc.env TermPost func (ln 1) a1 _root_.MiniRust.unitTy (.Ptr (.Ref .Mutable vecPt))
      Size.ZERO (Target.ptrSize X86_64) Align.ONE (Target.ptrAlign X86_64) _ _
      hargs (by rw [hret]; exact hf0) hfa1 (by rw [hret]; decide) ha1_lt (by rw [hret]; exact hne01)
      ty_layout_unit_X86_64 hlay_ref ?_
    intro tid' callers' caller_fr' nb' ub' caller_ret_ptr' up' fr_locals ret_ptr' pa1 id0 ida1 _ _ fr' hlive hprova0 hprovaa1 _ _ _ _
    iintro ⟨⟨⟨⟨%ha1_eq, Hown', #Hinb'⟩, Hna'⟩, Hpool'⟩, Htok0, Hun0, Htoka1, Hpa1, Hdst', Hcont'⟩
    injection ha1_eq with ha1_hd; cases ha1_hd
    dsimp only [fr']; rw [hstart]; rw [hret] at hlive
    icases (hown_conv xs v).mp $$ Hown' with Hown'
    icases vecHiTyRel_ownHiPlace_split_rel H_T elemSz elemAl hZst γt p_vec xs v $$ Hown' with
      ⟨%ptr, %cap, %len, %⟨hex, hhdr, _, hptr_inb⟩, Hown_r, Hpvec⟩
    icases vec_live_place_pts_extract_aligned pc.env p_vec (.own 1) ptr cap len $$ Hpvec with ⟨%hpv_al, Hpvec⟩
    iapply (vec_opt_validate_ref_local TermPost func tid' callers' caller_fr' up' fr_locals nb' ub' caller_ret_ptr'
      b0 pre_stmts _ .Return a1 pa1 .Mutable vecPt hpt_lay (.own 1) p_vec (vecCanonMrVal ptr cap len)
      hbb0 hpre hfa1 hwfa1 (hlive.get (by live_mem)) hmeta_v)
    isplitl [Hpa1]; · iexact Hpa1
    isplitl [Hpvec]; · iexact Hpvec
    isplitr; · iexact Hinb'
    iintro Ha1 Hpvec _
    have hne0 : (Int.ofNat pre_stmts.length == SpecList.len (pre_stmts ++
        [.Assign (.Field (.Deref (.Load (.Local a1)) (vecCanonTy X86_64)) 2) (.Constant (.Int 0) u64Ty),
         .Assign (.Local (ln 0)) (.Tuple [] _root_.MiniRust.unitTy)])) = false := by
      simp only [SpecList.len, List.length_append, List.length_cons, List.length_nil, Int.ofNat_eq_natCast]
      exact beq_false_of_ne (by omega)
    have hne1 : ((Int.ofNat pre_stmts.length + 1) == SpecList.len (pre_stmts ++
        [.Assign (.Field (.Deref (.Load (.Local a1)) (vecCanonTy X86_64)) 2) (.Constant (.Int 0) u64Ty),
         .Assign (.Local (ln 0)) (.Tuple [] _root_.MiniRust.unitTy)])) = false := by
      simp only [SpecList.len, List.length_append, List.length_cons, List.length_nil, Int.ofNat_eq_natCast]
      exact beq_false_of_ne (by omega)
    have hlen_end : ((Int.ofNat pre_stmts.length + 1 + 1) == SpecList.len (pre_stmts ++
        [.Assign (.Field (.Deref (.Load (.Local a1)) (vecCanonTy X86_64)) 2) (.Constant (.Int 0) u64Ty),
         .Assign (.Local (ln 0)) (.Tuple [] _root_.MiniRust.unitTy)])) = true := by
      simp only [SpecList.len, List.length_append, List.length_cons, List.length_nil, Int.ofNat_eq_natCast]
      exact beq_iff_eq.mpr (by omega)
    have hst0 : SpecList.indexAtM (pre_stmts ++
        [.Assign (.Field (.Deref (.Load (.Local a1)) (vecCanonTy X86_64)) 2) (.Constant (.Int 0) u64Ty),
         .Assign (.Local (ln 0)) (.Tuple [] _root_.MiniRust.unitTy)]) (Int.ofNat pre_stmts.length) =
        .ret (.Assign (.Field (.Deref (.Load (.Local a1)) (vecCanonTy X86_64)) 2) (.Constant (.Int 0) u64Ty)) := by
      rw [← Int.add_zero (Int.ofNat pre_stmts.length)]; exact vec_indexAtM_append_add _ _ 0
    have hst1 : SpecList.indexAtM (pre_stmts ++
        [.Assign (.Field (.Deref (.Load (.Local a1)) (vecCanonTy X86_64)) 2) (.Constant (.Int 0) u64Ty),
         .Assign (.Local (ln 0)) (.Tuple [] _root_.MiniRust.unitTy)]) (Int.ofNat pre_stmts.length + 1) =
        .ret (.Assign (.Local (ln 0)) (.Tuple [] _root_.MiniRust.unitTy)) := by
      change SpecList.indexAtM (pre_stmts ++ _) (Int.ofNat pre_stmts.length + Int.ofNat 1) = _
      rw [vec_indexAtM_append_add]; rfl
    let fr_cur : StackFrame (BasicMem X86_64) :=
      { func := func, locals := fr_locals, stack_pop_action := .BackToCaller (some nb') ub' caller_ret_ptr',
        next_block := b0, next_stmt := Int.ofNat pre_stmts.length, extra := () }
    rw [show StackFrame.mk func fr_locals (.BackToCaller (some nb') ub' caller_ret_ptr') b0 (Int.ofNat pre_stmts.length) () =
      fr_cur from rfl]
    have hp_vec_eq : ({ ptr := p_vec.ptr, aligned := true } : MrPlace) = p_vec := by
      rcases p_vec with ⟨p, a⟩; dsimp only at hal_v; subst hal_v; rfl
    iapply (vec_live_wp_assign_field2_zero TermPost tid' (fun _ _ => iprop(False))
      (callers' ++ [caller_fr']) fr_cur up' _ (.Ref .Mutable vecPt) vecPt rfl hpt_lay a1 pa1 p_vec ptr cap len
      hbb0 hne0 hst0 hfa1 (hlive.get (by live_mem)) hwfa1 hmeta_v hal_v hpv_pos hpv_inb hpv_al)
    inext; isplitl [Ha1]; { iexact Ha1 }
    isplitl [Hpvec]; { rw [← hp_vec_eq]; iexact Hpvec }
    isplitr; { iexact Hinb' }
    iintro Ha1 Hpvec _
    iapply (live_wp_assign_unit_tuple_uninit widePtrWf_X86_64 pc.env TermPost tid' (fun _ _ => iprop(False))
      (callers' ++ [caller_fr']) { fr_cur with next_stmt := fr_cur.next_stmt + 1 } up' _ (ln 0) ret_ptr' hbb0 hne1 hst1 hf0 (hlive.get (by live_mem)) hwf0)
    inext; isplitl [Hun0]; { iexact Hun0 }
    iintro Hp0; dsimp only
    have hex_new : extractVecFields? (vecCanonLLBCVal ptr cap 0) = some (ptr, cap, 0) := rfl
    have hhdr0 : VecHeaderPure X86_64 elemAl ptr cap 0 0 :=
      ⟨rfl, hhdr.2.1, x86_64_usize_canRepresent_ofNat (by decide), hhdr.2.2.2.1, hhdr.2.2.2.2⟩
    ihave Hown_new := vecOwnRel_clear_pureDrop H_T elemSz elemAl hlay_el hsized γt xs hex hex_new $$ Hown_r
    ihave Hhi_new : (vecHiTyRelWithSem H_T elemSz elemAl vecSem br hZst).ownHiPlace γt p_vec [] (vecCanonLLBCVal ptr cap 0) $$
        [Hown_new Hpvec]
    · iapply (hown_conv [] (vecCanonLLBCVal ptr cap 0)).mpr
      iapply (vecHiTyRel_ownHiPlace_join_rel H_T elemSz elemAl hZst γt p_vec [] (vecCanonLLBCVal ptr cap 0) hex_new hhdr0 hptr_inb)
      iframe Hown_new Hpvec
    ihave Hslot_a1 : live_local_slot_res X86_64 pc.env func (a1, pa1) $$ [Htoka1 Ha1]
    · iapply (live_local_slot_res_of_pts pc.env func a1 pa1 ida1 (Target.ptrSize X86_64) (Target.ptrAlign X86_64)
        (.Ptr p_vec.ptr) (.Ptr (.Ref .Mutable vecPt)) hfa1 hlay_ref hprovaa1)
      iframe Htoka1 Ha1
    iapply (live_wp_return_fn_live widePtrWf_X86_64 (ret_sz := Size.ZERO) (ret_al := Align.ONE)
      (Post := fun rv => iprop((⌜rv = .Tuple []⌝ ∗
        (∃ v' : LLBCVal, (vecHiTyRelWithSem H_T elemSz elemAl vecSem br hZst).ownHiPlace γt p_vec [] v') ∗
        live_place_inbounds X86_64 p_vec ⟨24⟩) ∗ NaPool γt (↑unsyncN) ∗ NaPool γt F)))
    { exact hbb0 }; { exact hlen_end }; { rfl }; { rfl }; { dsimp only; rw [hret]; exact hf0 }
    { dsimp only; rw [hret]; exact hlive.get (by live_mem) }
    { dsimp only; rw [hret]; exact hlive.perm_ret [(a1, pa1)] (by live_mem) (by rw [std_removeLocal_cons_eq, std_removeLocal_cons_ne hne01.symm, std_removeLocal_nil]) }
    { exact hprova0 }; { exact ty_layout_unit_X86_64 }; { exact hwf0 }; { exact ty_hasNoSafePtrs_unit }
    isplitl [Htok0]; { iexact Htok0 }; isplitl [Hp0]; { iexact Hp0 }
    isplitl [Hdst']; { iexact Hdst' }; isplitl [Hcont']; { iexact Hcont' }
    isplitl [Hslot_a1]; · (unfold listSep; isplitl [Hslot_a1]; { iexact Hslot_a1 }; unfold listSep; itrivial)
    isplitl [Hhi_new]
    · isplitr; { ipureintro; rfl }
      isplitl [Hhi_new]; { iexists vecCanonLLBCVal ptr cap 0; iexact Hhi_new }
      iexact Hinb'
    iframe Hna' Hpool'
  ihave Henter := hlive_spec
  iunfold live_fn_spec at Henter; iunfold live_fn_wp at Henter
  iapply Henter $$ %tid %callers %caller_fr %nb %ub %caller_ret_ptr %st %up
    %callee_fr %ret_ptr %arg_ptrs %args %callee_ret_ty [] [Hown Hna Hpool] Hret Hargs Hdst [Hcont]
  · ipureintro; exact hp
  · isplitr [Hpool]
    · isplitr [Hna]
      · isplitr; · ipureintro; exact hargs_eq
        iframe Hown Hinb
      · iexact Hna
    · iexact Hpool
  · iintro %rv %cth %hj ⟨⟨%hrv, Hhi', #Hi'⟩, Hna', Hp'⟩ Hpt
    iapply Hcont $$ %rv %cth [] [Hhi' Hna' Hp'] Hpt
    · ipureintro; exact hj
    · isplitr [Hp']
      · isplitr; · ipureintro; exact hrv
        iframe Hna' Hhi' Hi'
      · iexact Hp'

omit [LLBCBaseGS GF] [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF] in
private theorem vec_clear_nodup_rem (l : List (LocalName × ThinPointer (BasicProvenance Unit)))
    (x : LocalName) (px : ThinPointer (BasicProvenance Unit))
    (h : ∀ q ∈ l, q.1 ≠ x) : removeLocal x ((x, px) :: l) = l := by
  rw [std_removeLocal_cons_eq]
  induction l with
  | nil => rfl
  | cons hd tl ih =>
    rw [std_removeLocal_cons_ne (h hd (by simp))]
    exact congrArg (hd :: ·) (ih (fun q hqm => h q (by simp [hqm])))

/-- End-to-end CFG verification of `Vec::<T>::clear(&mut self)` with an explicit element-drop loop
    for non-ZST `T` (`hnz : elemSz.bytesNat ≠ 0`), proving `vecClearLFnSpec` coupled to
    `vec_clear_itree H_T.dropItree xs`. -/
theorem lfn_spec_vecClear (MSpecs : LLBCThreadId → MagicSpecs GF Eff)
    (TermPost : TerminationInfo → IProp GF)
    (H_T : HiTyRel X86_64 GF Eff pc) (elemSz : Size) (elemAl : Align)
    (vecSem : SemTyInterp X86_64 GF pc) (br : VecSemBridge pc vecSem)
    (h_own : ∀ γt p v', vecSem.ownPlace γt p v' ⊣⊢@{IProp GF} (vecSemTyInterp_x86_64 pc).ownPlace γt p v')
    (hZst : elemSz.bytesNat = 0 → VecZstShareSpec H_T) (hnz : elemSz.bytesNat ≠ 0)
    (hlay_el : H_T.semInterp.resolvedTy.ty.layout? X86_64 = some (.Sized elemSz elemAl))
    (hdeinit : ∀ p', H_T.deinitPlace p' ⊢@{IProp GF}
      live_place_pts_uninit X86_64 pc.env p' (.own 1) H_T.semInterp.resolvedTy.ty)
    (callerPtrTy : PtrType) (vecPt : PointeeInfo)
    (hcaller : callerPtrTy = .Ref .Mutable vecPt) (hpt_lay : vecPt.layout = .Sized ⟨24⟩ ⟨3⟩)
    (p_vec : MrPlace) (xs : List H_T.HiTy) (v : LLBCVal) (Ψ : Unit × List H_T.HiTy → IProp GF)
    (hpv_pos : 0 < p_vec.ptr.thin_pointer.addr)
    (hpv_inb : SpecInt.inBounds (p_vec.ptr.thin_pointer.addr + 24) .Unsigned (Target.ptrSize X86_64) = true)
    (func dropElemFn : Function) (dropElemName : FnName) (dropElemPtr : ThinPointer (BasicProvenance Unit))
    (a1 t_ptr t_len t_idx t_cmp t_unit c_drop : LocalName)
    (b0 b_hdr b_body w_drop b_step b_exit : BbName)
    (w_stmts : List Statement) (uw_drop : Option BbName) (pre_stmts : List Statement)
    (hwf_fn : Function.Wf X86_64 func pc.env.prog) (hstart : func.start = b0)
    (hargs : func.args = [a1]) (hret : func.ret = ln 0) (ha1_lt : compare a1 (ln 2) = .lt) (hne01 : ln 0 ≠ a1)
    (ht_ge : ∀ t ∈ [t_ptr, t_len, t_idx, t_cmp, t_unit], compare (ln 2) t ≠ .gt)
    (ht_nodup : [ln 0, a1, t_ptr, t_len, t_idx, t_cmp, t_unit].Nodup)
    (hf0 : func.locals.get (ln 0) = some _root_.MiniRust.unitTy) (hfa1 : func.locals.get a1 = some (.Ptr callerPtrTy))
    (hf_ptr : func.locals.get t_ptr = some (.Ptr (.Raw .None))) (hf_len : func.locals.get t_len = some u64Ty)
    (hf_idx : func.locals.get t_idx = some u64Ty) (hf_cmp : func.locals.get t_cmp = some .Bool)
    (hf_unit : func.locals.get t_unit = some _root_.MiniRust.unitTy)
    (hbb0 : func.blocks.get b0 = some ⟨pre_stmts ++
      [.StorageLive t_ptr, .StorageLive t_len, .StorageLive t_idx, .StorageLive t_cmp,
       .Assign (.Local t_ptr) (.Load (.Field (.Deref (.Load (.Local a1)) (vecCanonTy X86_64)) 0)),
       .Assign (.Local t_len) (.Load (.Field (.Deref (.Load (.Local a1)) (vecCanonTy X86_64)) 2)),
       .Assign (.Field (.Deref (.Load (.Local a1)) (vecCanonTy X86_64)) 2) (.Constant (.Int 0) u64Ty),
       .Assign (.Local t_idx) (.Constant (.Int 0) u64Ty),
       .Assign (.Local t_cmp) (.Constant (.Bool false) .Bool)], .Goto b_hdr, .Regular⟩)
    (hpre : pre_stmts = [] ∨ pre_stmts = [.Validate (.Local a1) true])
    (hbbHdr : func.blocks.get b_hdr = some ⟨
      [.Assign (.Local t_cmp) (.BinOp (.Rel .Lt) (.Load (.Local t_idx)) (.Load (.Local t_len)))],
      .Switch (.UnOp (.Cast (.Transmute (.Int ⟨.Unsigned, Size.fromBytesConst 1⟩))) (.Load (.Local t_cmp)))
        ⟨[(0, b_exit)]⟩ b_body, .Regular⟩)
    (hbbBody : func.blocks.get b_body = some ⟨[.StorageLive t_unit],
      .Call (.Constant (.FnPointer dropElemName) (.Ptr .FnPtr)) func.calling_convention
        [.ByValue (.Load (.Local t_ptr))] (.Local t_unit) (some w_drop) uw_drop, .Regular⟩)
    (hbbW : func.blocks.get w_drop = some ⟨w_stmts, .Goto b_step, .Regular⟩)
    (hw : w_stmts = [] ∨ w_stmts = [.Validate (.Local t_unit) false])
    (hbbStep : func.blocks.get b_step = some ⟨
      [.StorageDead t_unit,
       .Assign (.Local t_ptr) (.BinOp (.PtrOffset false) (.Load (.Local t_ptr)) (.Constant (.Int elemSz.bytes) u64Ty)),
       .Assign (.Local t_idx) (.BinOp (.Int .Add) (.Load (.Local t_idx)) (.Constant (.Int 1) u64Ty))],
      .Goto b_hdr, .Regular⟩)
    (hbbExit : func.blocks.get b_exit = some ⟨
      [.StorageDead t_cmp, .StorageDead t_idx, .StorageDead t_len, .StorageDead t_ptr,
       .Assign (.Local (ln 0)) (.Tuple [] _root_.MiniRust.unitTy)], .Return, .Regular⟩)
    (hd_ptr : pc.env.fn_ptrs.get dropElemName = some dropElemPtr)
    (hd_from : (pc.env.fnFromPtr (.Ptr (dropElemPtr.widen none))).run = .ret (.ok dropElemFn))
    (hd_wf : Function.Wf X86_64 dropElemFn pc.env.prog) (hd_vsz : dropElemFn.localsValidSize X86_64 = true)
    (hd_conv : func.calling_convention = dropElemFn.calling_convention)
    (hd_ret : dropElemFn.locals.get dropElemFn.ret = some _root_.MiniRust.unitTy)
    (hd_args : dropElemFn.args = [c_drop]) (hd_a0 : dropElemFn.locals.get c_drop = some (.Ptr (.Raw .None))) :
    (∀ (γt : LLBCThreadId) (p_el : MrPlace) (x : H_T.HiTy) (Φ_el : Unit → IProp GF),
      lfn_spec pc TermPost dropElemFn
        { Pre := fun γt' args => iprop(⌜γt' = γt ∧ args = [(.Ptr p_el.ptr, .Ptr (.Raw .None))]⌝ ∗
            (∃ v_el : LLBCVal, H_T.ownHiPlace γt p_el x v_el) ∗
            NaPool γt (↑unsyncN) ∗ wpWith (MSpecs γt) ⊤ TermPost (H_T.dropItree x) Φ_el)
          Post := fun _ rv => iprop(⌜rv = .Tuple []⌝ ∗
            H_T.deinitPlace p_el ∗ NaPool γt (↑unsyncN) ∗ Φ_el ()) }) ⊢@{IProp GF}
      lfn_spec pc TermPost func (vecClearLFnSpec MSpecs TermPost H_T elemSz elemAl vecSem br hZst callerPtrTy p_vec xs v Ψ) := by
  subst callerPtrTy
  iintro #HdropSpec
  unfold vecClearLFnSpec lfn_spec lfn_wp live_fn_wp; dsimp only
  imodintro
  iintro %γt %F %tid %callers %caller_fr %nb %ub %caller_ret_ptr %st %up
  iintro %callee_fr %ret_ptr %arg_ptrs %args %callee_ret_ty %hp ⟨⟨%⟨hargs_eq, hmeta_v, hal_v, _⟩, Hna, Hown, #Hinb, Hwp⟩, Hpool⟩ Hret Hargs Hdst Hcont
  have hwf0 : _root_.MiniRust.unitTy.Wf X86_64 pc.env.prog := (Function.wf_locals_get hwf_fn hf0).1
  have hwfa1 : (Ty.Ptr (.Ref .Mutable vecPt)).Wf X86_64 pc.env.prog := (Function.wf_locals_get hwf_fn hfa1).1
  have hwfp : (Ty.Ptr (.Raw .None)).Wf X86_64 pc.env.prog := (Function.wf_locals_get hwf_fn hf_ptr).1
  have hwfl : u64Ty.Wf X86_64 pc.env.prog := (Function.wf_locals_get hwf_fn hf_len).1
  have hwfb : Ty.Bool.Wf X86_64 pc.env.prog := (Function.wf_locals_get hwf_fn hf_cmp).1
  have hwf_vec : (vecCanonTy X86_64).Wf X86_64 pc.env.prog := vecCanonTy_wf pc.env.prog
  have hlay_ref : (Ty.Ptr (.Ref .Mutable vecPt)).layout? X86_64 = some (.Sized (Target.ptrSize X86_64) (Target.ptrAlign X86_64)) := by
    unfold Ty.layout?; rw [ite_eq_left (by simp [PtrType.metaKind, hpt_lay, LayoutStrategy.metaKind])]
  have hlay_raw : (Ty.Ptr (.Raw .None)).layout? X86_64 = some (.Sized (Target.ptrSize X86_64) (Target.ptrAlign X86_64)) := rfl
  have hsz_ptr : Target.validSize X86_64 (Target.ptrSize X86_64) = true := by decide
  have hsz_8 : Target.validSize X86_64 ⟨8⟩ = true := by decide
  have hsz_1 : Target.validSize X86_64 ⟨1⟩ = true := by decide
  have hsz_0 : Target.validSize X86_64 Size.ZERO = true := by decide
  have hne : ∀ (i j : Nat) (hi : i < 7) (hj : j < 7), i ≠ j →
      ([ln 0, a1, t_ptr, t_len, t_idx, t_cmp, t_unit][i]'hi) ≠
      ([ln 0, a1, t_ptr, t_len, t_idx, t_cmp, t_unit][j]'hj) :=
    fun i j hi hj hij => vec_nodup_get_ne ht_nodup i j hi hj hij
  have hown_conv : ∀ xs' v',
      (vecHiTyRelWithSem H_T elemSz elemAl vecSem br hZst).ownHiPlace γt p_vec xs' v' ⊣⊢@{IProp GF}
        (vecHiTyRel H_T elemSz elemAl hZst).ownHiPlace γt p_vec xs' v' := fun xs' v' => by
    unfold HiTyRel.ownHiPlace; dsimp only [vecHiTyRelWithSem, vecHiTyRel, mkNoSafePtrHiTyRel]
    isplit <;> iintro ⟨Hr, Hp⟩ <;> isplitl [Hr]
    · iexact Hr
    · iapply (h_own γt p_vec v').mp; iexact Hp
    · iexact Hr
    · iapply (h_own γt p_vec v').mpr; iexact Hp
  have hlive_spec : ⊢@{IProp GF} live_fn_spec pc.env TermPost func
      (fun a => iprop((((⌜a = [(.Ptr p_vec.ptr, .Ptr (.Ref .Mutable vecPt))]⌝ ∗
          (vecHiTyRelWithSem H_T elemSz elemAl vecSem br hZst).ownHiPlace γt p_vec xs v ∗
          live_place_inbounds X86_64 p_vec ⟨24⟩ ∗
          wpWith (MSpecs γt) ⊤ TermPost (vec_clear_itree H_T.dropItree xs) Ψ) ∗
          NaPool γt (↑unsyncN)) ∗ NaPool γt F) ∗
          (∀ (γt : LLBCThreadId) (p_el : MrPlace) (x : H_T.HiTy) (Φ_el : Unit → IProp GF),
            lfn_spec pc TermPost dropElemFn
              { Pre := fun γt' args => iprop(⌜γt' = γt ∧ args = [(.Ptr p_el.ptr, .Ptr (.Raw .None))]⌝ ∗
                  (∃ v_el : LLBCVal, H_T.ownHiPlace γt p_el x v_el) ∗
                  NaPool γt (↑unsyncN) ∗ wpWith (MSpecs γt) ⊤ TermPost (H_T.dropItree x) Φ_el)
                Post := fun _ rv => iprop(⌜rv = .Tuple []⌝ ∗
                  H_T.deinitPlace p_el ∗ NaPool γt (↑unsyncN) ∗ Φ_el ()) })))
      (fun rv => iprop((⌜rv = .Tuple []⌝ ∗
          (∃ v' : LLBCVal, (vecHiTyRelWithSem H_T elemSz elemAl vecSem br hZst).ownHiPlace γt p_vec [] v') ∗
          live_place_inbounds X86_64 p_vec ⟨24⟩ ∗ Ψ ((), [])) ∗ NaPool γt (↑unsyncN) ∗ NaPool γt F)) := by
    refine std_enter_fn_1 pc.env TermPost func (ln 2) a1 _root_.MiniRust.unitTy (.Ptr (.Ref .Mutable vecPt))
      Size.ZERO (Target.ptrSize X86_64) Align.ONE (Target.ptrAlign X86_64) _ _
      hargs (by rw [hret]; exact hf0) hfa1 (by rw [hret]; decide) ha1_lt (by rw [hret]; exact hne01)
      ty_layout_unit_X86_64 hlay_ref ?_
    intro tid' callers' caller_fr' nb' ub' caller_ret_ptr' up' fr_locals ret_ptr' pa1 id0 ida1 _ _ fr' hlive hprova0 hprovaa1 _ _ _ _
    iintro ⟨⟨⟨⟨⟨%ha1_eq, Hown', #Hinb', Hwp'⟩, Hna'⟩, Hpool'⟩, #HdropSpec⟩, Htok0, Hun0, Htoka1, Hpa1, Hdst', Hcont'⟩
    injection ha1_eq with ha1_hd; cases ha1_hd
    dsimp only [fr']; rw [hstart]; rw [hret] at hlive
    icases (hown_conv xs v).mp $$ Hown' with Hown'
    icases vecHiTyRel_ownHiPlace_split_rel H_T elemSz elemAl hZst γt p_vec xs v $$ Hown' with
      ⟨%ptr, %cap, %len, %⟨hex, hhdr, hbr, hptr_inb⟩, Hown_r, Hpvec⟩
    have hle : len ≤ cap := by simpa [beq_false_of_ne hnz] using hbr
    icases vec_live_place_pts_extract_aligned pc.env p_vec (.own 1) ptr cap len $$ Hpvec with ⟨%hpv_al, Hpvec⟩
    iapply (vec_opt_validate_ref_local TermPost func tid' callers' caller_fr' up' fr_locals nb' ub' caller_ret_ptr'
      b0 pre_stmts _ (.Goto b_hdr) a1 pa1 .Mutable vecPt hpt_lay (.own 1) p_vec (vecCanonMrVal ptr cap len)
      hbb0 hpre hfa1 hwfa1 (hlive.get (by live_mem)) hmeta_v)
    isplitl [Hpa1]; · iexact Hpa1
    isplitl [Hpvec]; · iexact Hpvec
    isplitr; · iexact Hinb'
    iintro Ha1 Hpvec _
    have hne_b0 : ∀ k : Nat, k < 9 → (Int.ofNat pre_stmts.length + Int.ofNat k == SpecList.len (pre_stmts ++
        ([.StorageLive t_ptr, .StorageLive t_len, .StorageLive t_idx, .StorageLive t_cmp,
          .Assign (.Local t_ptr) (.Load (.Field (.Deref (.Load (.Local a1)) (vecCanonTy X86_64)) 0)),
          .Assign (.Local t_len) (.Load (.Field (.Deref (.Load (.Local a1)) (vecCanonTy X86_64)) 2)),
          .Assign (.Field (.Deref (.Load (.Local a1)) (vecCanonTy X86_64)) 2) (.Constant (.Int 0) u64Ty),
          .Assign (.Local t_idx) (.Constant (.Int 0) u64Ty),
          .Assign (.Local t_cmp) (.Constant (.Bool false) .Bool)] : SpecList Statement))) = false := by
      intro k hk; simp only [SpecList.len, List.length_append, List.length_cons, List.length_nil, Int.ofNat_eq_natCast]; exact beq_false_of_ne (by omega)
    have hlen_b0 : ((Int.ofNat pre_stmts.length + Int.ofNat 9) == SpecList.len (pre_stmts ++
        ([.StorageLive t_ptr, .StorageLive t_len, .StorageLive t_idx, .StorageLive t_cmp,
          .Assign (.Local t_ptr) (.Load (.Field (.Deref (.Load (.Local a1)) (vecCanonTy X86_64)) 0)),
          .Assign (.Local t_len) (.Load (.Field (.Deref (.Load (.Local a1)) (vecCanonTy X86_64)) 2)),
          .Assign (.Field (.Deref (.Load (.Local a1)) (vecCanonTy X86_64)) 2) (.Constant (.Int 0) u64Ty),
          .Assign (.Local t_idx) (.Constant (.Int 0) u64Ty),
          .Assign (.Local t_cmp) (.Constant (.Bool false) .Bool)] : SpecList Statement))) = true := by
      simp only [SpecList.len, List.length_append, List.length_cons, List.length_nil, Int.ofNat_eq_natCast]; exact beq_iff_eq.mpr (by omega)
    have hst : ∀ k : Nat, Int.ofNat pre_stmts.length + Int.ofNat k + 1 = Int.ofNat pre_stmts.length + Int.ofNat (k + 1) := by
      intro k; simp only [Int.ofNat_eq_natCast]; omega
    let fr0 (k : Nat) (locs : SpecMap LocalName (ThinPointer (BasicProvenance Unit))) : StackFrame (BasicMem X86_64) :=
      { func := func, locals := locs, stack_pop_action := .BackToCaller (some nb') ub' caller_ret_ptr',
        next_block := b0, next_stmt := Int.ofNat pre_stmts.length + Int.ofNat k, extra := () }
    rw [show Int.ofNat pre_stmts.length = Int.ofNat pre_stmts.length + Int.ofNat 0 from (Int.add_zero _).symm]
    rw [show StackFrame.mk func fr_locals (.BackToCaller (some nb') ub' caller_ret_ptr') b0
        (Int.ofNat pre_stmts.length + Int.ofNat 0) () = fr0 0 fr_locals from rfl]
    have htp_ge := ht_ge t_ptr (by simp); have htl_ge := ht_ge t_len (by simp)
    have hti_ge := ht_ge t_idx (by simp); have htc_ge := ht_ge t_cmp (by simp); have htu_ge := ht_ge t_unit (by simp)
    iapply (live_wp_storageLive_fresh pc.env TermPost tid' (fun _ _ => iprop(False))
      (callers' ++ [caller_fr']) (fr0 0 fr_locals) up' _ t_ptr (.Ptr (.Raw .None)) (Target.ptrSize X86_64) (Target.ptrAlign X86_64))
    { exact hbb0 }; { exact hne_b0 0 (by omega) }; { dsimp only [fr0]; rw [vec_indexAtM_append_add]; rfl }
    { exact hf_ptr }; { exact hlay_raw }; { exact hlive.get_none (std_hasLocal_cons_ne (hne 0 2 (by decide) (by decide) (by decide)) (std_hasLocal_cons_ne (hne 1 2 (by decide) (by decide) (by decide)) (std_hasLocal_nil _))) }; { exact hsz_ptr }
    inext; iintro %id_p %addr_p %hb_p Htok_p Hun_p
    let pt_p : ThinPointer (BasicProvenance Unit) := { addr := addr_p, provenance := some (id_p, ()) }
    have hl1 := (hlive.insert_fresh (loc := t_ptr) pt_p htp_ge (std_hasLocal_cons_ne (hne 0 2 (by decide) (by decide) (by decide)) (std_hasLocal_cons_ne (hne 1 2 (by decide) (by decide) (by decide)) (std_hasLocal_nil _)))).2
    rw [show ({ fr0 0 fr_locals with locals := fr_locals.insertOnly t_ptr pt_p, next_stmt := (fr0 0 fr_locals).next_stmt + 1 } : StackFrame (BasicMem X86_64)) = fr0 1 (fr_locals.insertOnly t_ptr pt_p) by dsimp only [fr0]; rw [hst 0]]
    iapply (live_wp_storageLive_fresh pc.env TermPost tid' (fun _ _ => iprop(False))
      (callers' ++ [caller_fr']) _ up' _ t_len u64Ty ⟨8⟩ ⟨3⟩)
    { exact hbb0 }; { exact hne_b0 1 (by omega) }; { dsimp only [fr0]; rw [vec_indexAtM_append_add]; rfl }
    { exact hf_len }; { exact ty_layout_u64_X86_64 }; { exact hl1.get_none (std_hasLocal_cons_ne (hne 2 3 (by decide) (by decide) (by decide)) (std_hasLocal_cons_ne (hne 0 3 (by decide) (by decide) (by decide)) (std_hasLocal_cons_ne (hne 1 3 (by decide) (by decide) (by decide)) (std_hasLocal_nil _)))) }; { exact hsz_8 }
    inext; iintro %id_l %addr_l %hb_l Htok_l Hun_l
    let pt_l : ThinPointer (BasicProvenance Unit) := { addr := addr_l, provenance := some (id_l, ()) }
    have hl2 := (hl1.insert_fresh (loc := t_len) pt_l htl_ge (std_hasLocal_cons_ne (hne 2 3 (by decide) (by decide) (by decide)) (std_hasLocal_cons_ne (hne 0 3 (by decide) (by decide) (by decide)) (std_hasLocal_cons_ne (hne 1 3 (by decide) (by decide) (by decide)) (std_hasLocal_nil _))))).2
    rw [show ({ fr0 1 (fr_locals.insertOnly t_ptr pt_p) with locals := (fr_locals.insertOnly t_ptr pt_p).insertOnly t_len pt_l, next_stmt := (fr0 1 (fr_locals.insertOnly t_ptr pt_p)).next_stmt + 1 } : StackFrame (BasicMem X86_64)) = fr0 2 ((fr_locals.insertOnly t_ptr pt_p).insertOnly t_len pt_l) by dsimp only [fr0]; rw [hst 1]]
    iapply (live_wp_storageLive_fresh pc.env TermPost tid' (fun _ _ => iprop(False))
      (callers' ++ [caller_fr']) _ up' _ t_idx u64Ty ⟨8⟩ ⟨3⟩)
    { exact hbb0 }; { exact hne_b0 2 (by omega) }; { dsimp only [fr0]; rw [vec_indexAtM_append_add]; rfl }
    { exact hf_idx }; { exact ty_layout_u64_X86_64 }; { exact hl2.get_none (std_hasLocal_cons_ne (hne 3 4 (by decide) (by decide) (by decide)) (std_hasLocal_cons_ne (hne 2 4 (by decide) (by decide) (by decide)) (std_hasLocal_cons_ne (hne 0 4 (by decide) (by decide) (by decide)) (std_hasLocal_cons_ne (hne 1 4 (by decide) (by decide) (by decide)) (std_hasLocal_nil _))))) }; { exact hsz_8 }
    inext; iintro %id_i %addr_i %hb_i Htok_i Hun_i
    let pt_i : ThinPointer (BasicProvenance Unit) := { addr := addr_i, provenance := some (id_i, ()) }
    have hl3 := (hl2.insert_fresh (loc := t_idx) pt_i hti_ge (std_hasLocal_cons_ne (hne 3 4 (by decide) (by decide) (by decide)) (std_hasLocal_cons_ne (hne 2 4 (by decide) (by decide) (by decide)) (std_hasLocal_cons_ne (hne 0 4 (by decide) (by decide) (by decide)) (std_hasLocal_cons_ne (hne 1 4 (by decide) (by decide) (by decide)) (std_hasLocal_nil _)))))).2
    rw [show ({ fr0 2 ((fr_locals.insertOnly t_ptr pt_p).insertOnly t_len pt_l) with locals := ((fr_locals.insertOnly t_ptr pt_p).insertOnly t_len pt_l).insertOnly t_idx pt_i, next_stmt := (fr0 2 ((fr_locals.insertOnly t_ptr pt_p).insertOnly t_len pt_l)).next_stmt + 1 } : StackFrame (BasicMem X86_64)) = fr0 3 (((fr_locals.insertOnly t_ptr pt_p).insertOnly t_len pt_l).insertOnly t_idx pt_i) by dsimp only [fr0]; rw [hst 2]]
    iapply (live_wp_storageLive_fresh pc.env TermPost tid' (fun _ _ => iprop(False))
      (callers' ++ [caller_fr']) _ up' _ t_cmp .Bool ⟨1⟩ ⟨0⟩)
    { exact hbb0 }; { exact hne_b0 3 (by omega) }; { dsimp only [fr0]; rw [vec_indexAtM_append_add]; rfl }
    { exact hf_cmp }; { exact ty_layout_bool_X86_64 }; { exact hl3.get_none (std_hasLocal_cons_ne (hne 4 5 (by decide) (by decide) (by decide)) (std_hasLocal_cons_ne (hne 3 5 (by decide) (by decide) (by decide)) (std_hasLocal_cons_ne (hne 2 5 (by decide) (by decide) (by decide)) (std_hasLocal_cons_ne (hne 0 5 (by decide) (by decide) (by decide)) (std_hasLocal_cons_ne (hne 1 5 (by decide) (by decide) (by decide)) (std_hasLocal_nil _)))))) }; { exact hsz_1 }
    inext; iintro %id_c %addr_c %hb_c Htok_c Hun_c
    let pt_c : ThinPointer (BasicProvenance Unit) := { addr := addr_c, provenance := some (id_c, ()) }
    let locs_hdr := (((fr_locals.insertOnly t_ptr pt_p).insertOnly t_len pt_l).insertOnly t_idx pt_i).insertOnly t_cmp pt_c
    have hl4 : LiveLocals (ln 2) locs_hdr [(t_cmp, pt_c), (t_idx, pt_i), (t_len, pt_l), (t_ptr, pt_p), (ln 0, ret_ptr'), (a1, pa1)] :=
      (hl3.insert_fresh (loc := t_cmp) pt_c htc_ge (std_hasLocal_cons_ne (hne 4 5 (by decide) (by decide) (by decide)) (std_hasLocal_cons_ne (hne 3 5 (by decide) (by decide) (by decide)) (std_hasLocal_cons_ne (hne 2 5 (by decide) (by decide) (by decide)) (std_hasLocal_cons_ne (hne 0 5 (by decide) (by decide) (by decide)) (std_hasLocal_cons_ne (hne 1 5 (by decide) (by decide) (by decide)) (std_hasLocal_nil _))))))).2
    rw [show ({ fr0 3 (((fr_locals.insertOnly t_ptr pt_p).insertOnly t_len pt_l).insertOnly t_idx pt_i) with locals := locs_hdr, next_stmt := (fr0 3 (((fr_locals.insertOnly t_ptr pt_p).insertOnly t_len pt_l).insertOnly t_idx pt_i)).next_stmt + 1 } : StackFrame (BasicMem X86_64)) = fr0 4 locs_hdr by dsimp only [fr0]; rw [hst 3]]
    have hinbs_f := vecCanonTy_field_inbounds p_vec.ptr.thin_pointer hpv_pos hpv_inb
    have hp_vec_eq : ({ ptr := p_vec.ptr, aligned := true } : MrPlace) = p_vec := by
      rcases p_vec with ⟨p, a⟩; dsimp only at hal_v; subst hal_v; rfl
    have hsz_pt : pc.env.computeSize vecPt.layout p_vec.ptr.metadata = .ret ⟨24⟩ := by
      unfold GlobalEnv.computeSize LayoutStrategy.computeSizeAndAlign; rw [hpt_lay, hmeta_v]; rfl
    have hal_pt : pc.env.computeAlign vecPt.layout p_vec.ptr.metadata = .ret ⟨3⟩ := by
      unfold GlobalEnv.computeAlign LayoutStrategy.computeSizeAndAlign; rw [hpt_lay, hmeta_v]; rfl
    iapply (std_live_wp_assign_field_load_deref_local_uninit widePtrWf_X86_64 (dst := t_ptr) (r := a1)
      (ptr_ty := .Ref .Mutable vecPt) (pointee := vecPt)
      (sized_fields := [(Size.ZERO, Ty.Ptr (.Raw .None)), (Target.ptrSize X86_64, .Int (IntType.usizeTy X86_64)),
        ((Target.ptrSize X86_64).mulNat 2, .Int (IntType.usizeTy X86_64))])
      (headLay := ⟨(Target.ptrSize X86_64).mulNat 3, Target.ptrAlign X86_64, none⟩) (field := 0) (foff := Size.ZERO) (field_ty := .Ptr (.Raw .None))
      (totalSz := ⟨24⟩) (fieldSz := Target.ptrSize X86_64) (totalAl := ⟨3⟩) (fieldAl := Target.ptrAlign X86_64)
      (dq_r := .own 1) (dq_p := .own 1) (vals := [.Ptr ptr, .Int cap, .Int len]) (v_f := .Ptr ptr))
    { exact hbb0 }; { exact hne_b0 4 (by omega) }; { dsimp only [fr0]; rw [vec_indexAtM_append_add]; rfl }
    { exact hf_ptr }; { exact hl4.get (by live_mem) }; { exact hfa1 }; { exact hl4.get (by live_mem) }
    { exact hwfa1 }; { exact hwf_vec }; { exact hwfp }; { exact ty_hasNoSafePtrs_rawPtr .None }; { rfl }; { exact hmeta_v }
    { exact vecCanonTy_layout? }; { exact hsz_pt }; { exact hal_pt }; { exact hpv_al }; { rfl }; { rfl }; { exact hlay_raw }; { decide }; { decide }; { exact hinbs_f.1 }
    { exact vecCanonTy_field_aligned p_vec.ptr.thin_pointer hpv_al }
    inext; isplitl [Hun_p]; { iexact Hun_p }; isplitl [Ha1]; { iexact Ha1 }; isplitl [Hpvec]; { dsimp only [vecCanonMrVal, vecCanonTy]; rw [hp_vec_eq]; iexact Hpvec }; isplitr; { rw [hp_vec_eq]; iexact Hinb' }
    iintro Hp_ptr Ha1 Hpvec _
    rw [show ({ fr0 4 locs_hdr with next_stmt := (fr0 4 locs_hdr).next_stmt + 1 } : StackFrame (BasicMem X86_64)) = fr0 5 locs_hdr by dsimp only [fr0]; rw [hst 4]]
    iapply (std_live_wp_assign_field_load_deref_local_uninit widePtrWf_X86_64 (dst := t_len) (r := a1)
      (ptr_ty := .Ref .Mutable vecPt) (pointee := vecPt)
      (sized_fields := [(Size.ZERO, Ty.Ptr (.Raw .None)), (Target.ptrSize X86_64, .Int (IntType.usizeTy X86_64)),
        ((Target.ptrSize X86_64).mulNat 2, .Int (IntType.usizeTy X86_64))])
      (headLay := ⟨(Target.ptrSize X86_64).mulNat 3, Target.ptrAlign X86_64, none⟩) (field := 2) (foff := (Target.ptrSize X86_64).mulNat 2) (field_ty := .Int (IntType.usizeTy X86_64))
      (totalSz := ⟨24⟩) (fieldSz := ⟨8⟩) (totalAl := ⟨3⟩) (fieldAl := min ⟨3⟩ (Target.intMaxAlign X86_64))
      (dq_r := .own 1) (dq_p := .own 1) (vals := [.Ptr ptr, .Int cap, .Int len]) (v_f := .Int len))
    { exact hbb0 }; { exact hne_b0 5 (by omega) }; { dsimp only [fr0]; rw [vec_indexAtM_append_add]; rfl }
    { exact hf_len }; { exact hl4.get (by live_mem) }; { exact hfa1 }; { exact hl4.get (by live_mem) }
    { exact hwfa1 }; { exact hwf_vec }; { exact hwfl }; { exact ty_hasNoSafePtrs_u64 }; { rfl }; { exact hmeta_v }
    { exact vecCanonTy_layout? }; { exact hsz_pt }; { exact hal_pt }; { exact hpv_al }; { rfl }; { rfl }; { exact ty_layout_u64_X86_64 }; { decide }; { decide }; { exact hinbs_f.2.2 }
    { exact vecCanonTy_field_aligned p_vec.ptr.thin_pointer hpv_al }
    inext; isplitl [Hun_l]; { rw [show (.Int (IntType.usizeTy X86_64) : Ty) = u64Ty from rfl]; iexact Hun_l }
    isplitl [Ha1]; { iexact Ha1 }; isplitl [Hpvec]; { iexact Hpvec }; isplitr; { rw [hp_vec_eq]; iexact Hinb' }
    iintro Hp_len Ha1 Hpvec _
    rw [show ({ fr0 5 locs_hdr with next_stmt := (fr0 5 locs_hdr).next_stmt + 1 } : StackFrame (BasicMem X86_64)) = fr0 6 locs_hdr by dsimp only [fr0]; rw [hst 5]]
    iapply (vec_live_wp_assign_field2_zero TermPost tid' (fun _ _ => iprop(False)) (callers' ++ [caller_fr']) (fr0 6 locs_hdr) up' _
      (.Ref .Mutable vecPt) vecPt rfl hpt_lay a1 pa1 p_vec ptr cap len
      hbb0 (hne_b0 6 (by omega)) (by dsimp only [fr0]; rw [vec_indexAtM_append_add]; rfl) hfa1 (hl4.get (by live_mem)) hwfa1 hmeta_v hal_v hpv_pos hpv_inb hpv_al)
    inext; isplitl [Ha1]; { iexact Ha1 }
    isplitl [Hpvec]; { dsimp only [vecCanonMrVal, vecCanonTy]; rw [← hp_vec_eq]; iexact Hpvec }
    isplitr; { iexact Hinb' }
    iintro Ha1 Hpvec _
    rw [show ({ fr0 6 locs_hdr with next_stmt := (fr0 6 locs_hdr).next_stmt + 1 } : StackFrame (BasicMem X86_64)) = fr0 7 locs_hdr by dsimp only [fr0]; rw [hst 6]]
    have hrep0 : u64IntTy.canRepresent 0 = true := x86_64_usize_canRepresent_ofNat (by decide)
    iapply (live_wp_assign_const_int_uninit widePtrWf_X86_64)
    { exact hbb0 }; { exact hne_b0 7 (by omega) }; { dsimp only [fr0]; rw [vec_indexAtM_append_add]; rfl }; { exact hf_idx }; { exact hl4.get (by live_mem) }; { exact hwfl }; { exact hrep0 }
    inext; isplitl [Hun_i]; { iexact Hun_i }; iintro Hp_idx
    rw [show ({ fr0 7 locs_hdr with next_stmt := (fr0 7 locs_hdr).next_stmt + 1 } : StackFrame (BasicMem X86_64)) = fr0 8 locs_hdr by dsimp only [fr0]; rw [hst 7]]
    iapply (live_wp_assign_const_bool_uninit widePtrWf_X86_64)
    { exact hbb0 }; { exact hne_b0 8 (by omega) }; { dsimp only [fr0]; rw [vec_indexAtM_append_add]; rfl }; { exact hf_cmp }; { exact hl4.get (by live_mem) }; { exact hwfb }
    inext; isplitl [Hun_c]; { iexact Hun_c }; iintro Hp_cmp
    rw [show ({ fr0 8 locs_hdr with next_stmt := (fr0 8 locs_hdr).next_stmt + 1 } : StackFrame (BasicMem X86_64)) = fr0 9 locs_hdr by dsimp only [fr0]; rw [hst 8]]
    iapply (live_wp_goto pc.env TermPost tid' (fun _ _ => iprop(False)) (callers' ++ [caller_fr']) (fr0 9 locs_hdr) up' _ b_hdr)
    { exact hbb0 }; { exact hlen_b0 }; { rfl }
    inext
    let mkHdr (ls : SpecMap LocalName (ThinPointer (BasicProvenance Unit))) : StackFrame (BasicMem X86_64) :=
      { func := func, locals := ls, stack_pop_action := .BackToCaller (some nb') ub' caller_ret_ptr',
        next_block := b_hdr, next_stmt := 0, extra := () }
    rw [show (fr0 9 locs_hdr).jumpToBlock b_hdr = mkHdr locs_hdr from rfl]
    have hexit_wp : ∀ (ls : SpecMap LocalName (ThinPointer (BasicProvenance Unit)))
        (hls : LiveLocals (ln 2) ls [(t_cmp, pt_c), (t_idx, pt_i), (t_len, pt_l), (t_ptr, pt_p), (ln 0, ret_ptr'), (a1, pa1)])
        (b_c : Bool) (idxVal : Int) (v' : LLBCVal),
        live_place_pts X86_64 pc.env { ptr := pa1.widen none, aligned := true } (.own 1) (.Ptr p_vec.ptr) (.Ptr (.Ref .Mutable vecPt)) ∗
        live_place_pts X86_64 pc.env { ptr := pt_p.widen none, aligned := true } (.own 1) (.Ptr ((elemPlace ptr elemSz xs.length).ptr)) (.Ptr (.Raw .None)) ∗
        live_place_pts X86_64 pc.env { ptr := pt_l.widen none, aligned := true } (.own 1) (.Int len) u64Ty ∗
        live_place_pts X86_64 pc.env { ptr := pt_i.widen none, aligned := true } (.own 1) (.Int idxVal) u64Ty ∗
        live_place_pts X86_64 pc.env { ptr := pt_c.widen none, aligned := true } (.own 1) (.Bool b_c) .Bool ∗
        (vecHiTyRelWithSem H_T elemSz elemAl vecSem br hZst).ownHiPlace γt p_vec [] v' ∗
        live_place_inbounds X86_64 p_vec ⟨24⟩ ∗
        NaPool γt (↑unsyncN) ∗ NaPool γt F ∗ Ψ ((), []) ∗
        stackSlotTok X86_64 id0 .Stack ret_ptr'.addr Size.ZERO Align.ONE ∗
        live_place_pts_uninit X86_64 pc.env { ptr := ret_ptr'.widen none, aligned := true } (.own 1) _root_.MiniRust.unitTy ∗
        stackSlotTok X86_64 ida1 .Stack pa1.addr (Target.ptrSize X86_64) (Target.ptrAlign X86_64) ∗
        stackSlotTok X86_64 id_p .Stack pt_p.addr (Target.ptrSize X86_64) (Target.ptrAlign X86_64) ∗
        stackSlotTok X86_64 id_l .Stack pt_l.addr ⟨8⟩ ⟨3⟩ ∗ stackSlotTok X86_64 id_i .Stack pt_i.addr ⟨8⟩ ⟨3⟩ ∗
        stackSlotTok X86_64 id_c .Stack pt_c.addr ⟨1⟩ ⟨0⟩ ∗
        live_place_pts_uninit X86_64 pc.env { ptr := caller_ret_ptr'.widen none, aligned := true } (.own 1) _root_.MiniRust.unitTy ∗
        (∀ ret_val caller_th',
          ⌜({ stack := callers' ++ [caller_fr'], state := .Enabled, unwind_payloads := up' } : Thread (BasicMem X86_64)).jumpToBlock nb' = .ret caller_th'⌝ -∗
          (⌜ret_val = .Tuple []⌝ ∗ (∃ v'' : LLBCVal, (vecHiTyRelWithSem H_T elemSz elemAl vecSem br hZst).ownHiPlace γt p_vec [] v'') ∗
            live_place_inbounds X86_64 p_vec ⟨24⟩ ∗ Ψ ((), [])) ∗ NaPool γt (↑unsyncN) ∗ NaPool γt F -∗
          live_place_pts X86_64 pc.env { ptr := caller_ret_ptr'.widen none, aligned := true } (.own 1) ret_val _root_.MiniRust.unitTy -∗
          threadWP pc.env TermPost tid' caller_th') ⊢
        cfg_region_wp pc.env TermPost tid' (fun _ _ => iprop(False))
          { stack := (callers' ++ [caller_fr']) ++ [{ mkHdr ls with next_block := b_exit, next_stmt := 0 }], state := .Enabled, unwind_payloads := up' } := by
      intro ls hls b_c idxVal v'
      iintro ⟨Ha1', Hpp, Hpl, Hpi, Hpc, Hhi', Hinb_p, Hna'', Hpool'', Hψ, Htok0', Hun0', Htoka1', Htok_p', Htok_l', Htok_i', Htok_c', Hdst'', Hcont''⟩
      let frEx (k : Nat) (lcur : SpecMap LocalName (ThinPointer (BasicProvenance Unit))) : StackFrame (BasicMem X86_64) :=
        { func := func, locals := lcur, stack_pop_action := .BackToCaller (some nb') ub' caller_ret_ptr', next_block := b_exit, next_stmt := Int.ofNat k, extra := () }
      rw [show ({ mkHdr ls with next_block := b_exit, next_stmt := 0 } : StackFrame (BasicMem X86_64)) = frEx 0 ls from rfl]
      obtain ⟨l_3, hr_c, hl_3⟩ := hls.remove htc_ge (by live_mem)
      rw [vec_clear_nodup_rem _ t_cmp pt_c (fun q hq he => by
        simp only [List.mem_cons] at hq
        rcases hq with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | hq
        · exact hne 4 5 (by decide) (by decide) (by decide) he
        · exact hne 3 5 (by decide) (by decide) (by decide) he
        · exact hne 2 5 (by decide) (by decide) (by decide) he
        · exact hne 0 5 (by decide) (by decide) (by decide) he
        · exact hne 1 5 (by decide) (by decide) (by decide) he
        · cases hq)] at hl_3
      iapply (live_wp_storageDead (loc := t_cmp) (locals' := l_3)); { exact hbbExit }; { rfl }; { rfl }; { exact hf_cmp }; { exact ty_layout_bool_X86_64 }; { exact hr_c }; { rfl }
      inext; isplitl [Htok_c']; { iexact Htok_c' }; isplitl [Hpc]; { iexact Hpc }
      rw [show ({ frEx 0 ls with locals := l_3, next_stmt := (frEx 0 ls).next_stmt + 1 } : StackFrame (BasicMem X86_64)) = frEx 1 l_3 from rfl]
      obtain ⟨l_2, hr_i, hl_2⟩ := hl_3.remove hti_ge (by live_mem)
      rw [vec_clear_nodup_rem _ t_idx pt_i (fun q hq he => by
        simp only [List.mem_cons] at hq
        rcases hq with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | hq
        · exact hne 3 4 (by decide) (by decide) (by decide) he
        · exact hne 2 4 (by decide) (by decide) (by decide) he
        · exact hne 0 4 (by decide) (by decide) (by decide) he
        · exact hne 1 4 (by decide) (by decide) (by decide) he
        · cases hq)] at hl_2
      iapply (live_wp_storageDead (loc := t_idx) (locals' := l_2)); { exact hbbExit }; { rfl }; { rfl }; { exact hf_idx }; { exact ty_layout_u64_X86_64 }; { exact hr_i }; { rfl }
      inext; isplitl [Htok_i']; { iexact Htok_i' }; isplitl [Hpi]; { iexact Hpi }
      rw [show ({ frEx 1 l_3 with locals := l_2, next_stmt := (frEx 1 l_3).next_stmt + 1 } : StackFrame (BasicMem X86_64)) = frEx 2 l_2 from rfl]
      obtain ⟨l_1, hr_l, hl_1⟩ := hl_2.remove htl_ge (by live_mem)
      rw [vec_clear_nodup_rem _ t_len pt_l (fun q hq he => by
        simp only [List.mem_cons] at hq
        rcases hq with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | hq
        · exact hne 2 3 (by decide) (by decide) (by decide) he
        · exact hne 0 3 (by decide) (by decide) (by decide) he
        · exact hne 1 3 (by decide) (by decide) (by decide) he
        · cases hq)] at hl_1
      iapply (live_wp_storageDead (loc := t_len) (locals' := l_1)); { exact hbbExit }; { rfl }; { rfl }; { exact hf_len }; { exact ty_layout_u64_X86_64 }; { exact hr_l }; { rfl }
      inext; isplitl [Htok_l']; { iexact Htok_l' }; isplitl [Hpl]; { iexact Hpl }
      rw [show ({ frEx 2 l_2 with locals := l_1, next_stmt := (frEx 2 l_2).next_stmt + 1 } : StackFrame (BasicMem X86_64)) = frEx 3 l_1 from rfl]
      obtain ⟨l_0, hr_p, hl_0⟩ := hl_1.remove htp_ge (by live_mem)
      rw [vec_clear_nodup_rem _ t_ptr pt_p (fun q hq he => by
        simp only [List.mem_cons] at hq
        rcases hq with ⟨rfl, _⟩ | ⟨rfl, _⟩ | hq
        · exact hne 0 2 (by decide) (by decide) (by decide) he
        · exact hne 1 2 (by decide) (by decide) (by decide) he
        · cases hq)] at hl_0
      iapply (live_wp_storageDead (loc := t_ptr) (locals' := l_0)); { exact hbbExit }; { rfl }; { rfl }; { exact hf_ptr }; { exact hlay_raw }; { exact hr_p }; { rfl }
      inext; isplitl [Htok_p']; { iexact Htok_p' }; isplitl [Hpp]; { iexact Hpp }
      rw [show ({ frEx 3 l_1 with locals := l_0, next_stmt := (frEx 3 l_1).next_stmt + 1 } : StackFrame (BasicMem X86_64)) = frEx 4 l_0 from rfl]
      iapply (live_wp_assign_unit_tuple_uninit widePtrWf_X86_64 pc.env TermPost tid' (fun _ _ => iprop(False))
        (callers' ++ [caller_fr']) (frEx 4 l_0) up' _ (ln 0) ret_ptr' hbbExit rfl rfl hf0 (hl_0.get (by live_mem)) hwf0)
      inext; isplitl [Hun0']; { iexact Hun0' }
      iintro Hp0
      rw [show ({ frEx 4 l_0 with next_stmt := (frEx 4 l_0).next_stmt + 1 } : StackFrame (BasicMem X86_64)) = frEx 5 l_0 from rfl]
      ihave Hslot_a1 : live_local_slot_res X86_64 pc.env func (a1, pa1) $$ [Htoka1' Ha1']
      · iapply (live_local_slot_res_of_pts pc.env func a1 pa1 ida1 (Target.ptrSize X86_64) (Target.ptrAlign X86_64) (.Ptr p_vec.ptr) (.Ptr (.Ref .Mutable vecPt)) hfa1 hlay_ref hprovaa1); iframe Htoka1' Ha1'
      iapply (live_wp_return_fn_live widePtrWf_X86_64 (ret_sz := Size.ZERO) (ret_al := Align.ONE) (rest := [(a1, pa1)])
        (Post := fun rv => iprop((⌜rv = .Tuple []⌝ ∗ (∃ v'' : LLBCVal, (vecHiTyRelWithSem H_T elemSz elemAl vecSem br hZst).ownHiPlace γt p_vec [] v'') ∗
          live_place_inbounds X86_64 p_vec ⟨24⟩ ∗ Ψ ((), [])) ∗ NaPool γt (↑unsyncN) ∗ NaPool γt F)))
      { exact hbbExit }; { rfl }; { rfl }; { rfl }; { rw [hret]; exact hf0 }; { rw [hret]; exact hl_0.get (by live_mem) }
      { rw [hret]; exact hl_0.perm_ret [(a1, pa1)] (by live_mem) (by rw [std_removeLocal_cons_eq, std_removeLocal_cons_ne hne01.symm, std_removeLocal_nil]) }
      { exact hprova0 }; { exact ty_layout_unit_X86_64 }; { exact hwf0 }; { exact ty_hasNoSafePtrs_unit }
      isplitl [Htok0']; { iexact Htok0' }; isplitl [Hp0]; { iexact Hp0 }; isplitl [Hdst'']; { iexact Hdst'' }; isplitl [Hcont'']; { iexact Hcont'' }
      isplitl [Hslot_a1]; · (unfold listSep; isplitl [Hslot_a1]; { iexact Hslot_a1 }; unfold listSep; itrivial)
      isplitl [Hhi' Hinb_p Hψ]
      · isplitr; { ipureintro; rfl }
        isplitl [Hhi']; { iexists v'; iexact Hhi' }
        isplitl [Hinb_p]; { iexact Hinb_p }; iexact Hψ
      iframe Hna'' Hpool''
    have hex_new : extractVecFields? (vecCanonLLBCVal ptr cap 0) = some (ptr, cap, 0) := rfl
    have hhdr0 : VecHeaderPure X86_64 elemAl ptr cap 0 0 :=
      ⟨rfl, hhdr.2.1, x86_64_usize_canRepresent_ofNat (by decide), hhdr.2.2.2.1, hhdr.2.2.2.2⟩
    have hown_unfold : vecOwnRel (GF := GF) H_T elemSz elemAl γt xs v =
        (iprop(⌜VecHeaderPure X86_64 elemAl ptr cap len xs.length⌝ ∗ ⌜len ≤ cap⌝ ∗
          if cap == 0 then iprop(⌜xs = []⌝)
          else iprop(∃ (aid : AllocId) (allocSz : Size),
            ⌜VecAllocPure X86_64 elemSz elemAl ptr cap aid allocSz⌝ ∗
            alloc_info (T := X86_64) aid .Heap ptr.thin_pointer.addr allocSz elemAl ∗
            liveSlicePtsUninit (T := X86_64) aid ⟨xs.length * elemSz.bytesNat⟩ (.own 1) ((cap.toNat - xs.length) * elemSz.bytesNat) ∗
            [∗list] i ↦ x_i ∈ xs, iprop(∃ v_i : LLBCVal, H_T.ownHiPlace γt (elemPlace ptr elemSz i) x_i v_i)))) := by
      unfold vecOwnRel; rw [hex]; dsimp only; simp only [beq_false_of_ne hnz, Bool.false_eq_true, ↓reduceIte]
    rw [hown_unfold]
    by_cases hcap0 : cap == 0
    · simp only [hcap0, ↓reduceIte]
      icases Hown_r with ⟨_, _, %hxs⟩; subst hxs
      have hlen0 : len = 0 := hhdr.1
      have hwp_0 : wpWith (MSpecs γt) ⊤ TermPost (vec_clear_itree H_T.dropItree ([] : List H_T.HiTy)) Ψ ⊢@{IProp GF} |={⊤}=> Ψ ((), []) := by
        unfold vec_clear_itree vec_drop_elems_itree; rw [pure_bind, wpWith_pure]
      iapply cfg_region_wp_fupd
      imod hwp_0 $$ Hwp' with Hψ; imodintro
      iapply (live_wp_assign_binop_rel_ll widePtrWf_X86_64 (it := u64IntTy))
      { exact hbbHdr }; { rfl }; { rfl }; { exact hf_cmp }; { exact hf_idx }; { exact hf_len }
      { exact hl4.get (by live_mem) }; { exact hl4.get (by live_mem) }; { exact hl4.get (by live_mem) }; { exact hwfb }; { exact hwfl }; { decide }
      inext; isplitl [Hp_cmp]; { iexact Hp_cmp }; isplitl [Hp_idx]; { iexact Hp_idx }
      isplitl [Hp_len]; { rw [show (.Int u64IntTy : Ty) = .Int (IntType.usizeTy X86_64) from rfl]; iexact Hp_len }
      iintro Hp_cmp Hp_idx Hp_len
      rw [show evalIntRelBool .Lt 0 len = false from by rw [hlen0]; rfl]
      rw [show ({ mkHdr locs_hdr with next_stmt := (mkHdr locs_hdr).next_stmt + 1 } : StackFrame (BasicMem X86_64)) = { mkHdr locs_hdr with next_stmt := 1 } from rfl]
      iapply (live_wp_switch_bool_transmute pc.env TermPost tid' (fun _ _ => iprop(False)) (callers' ++ [caller_fr'])
        { mkHdr locs_hdr with next_stmt := 1 } up' _ t_cmp ⟨[(0, b_exit)]⟩ b_body b_body b_exit pt_c (.own 1) false)
      { exact hbbHdr }; { rfl }; { rfl }; { rfl }; { rfl }; { exact hf_cmp }; { exact hl4.get (by live_mem) }; { exact hwfb }
      inext; isplitl [Hp_cmp]; { iexact Hp_cmp }
      isplit
      · iintro %hf _; cases hf
      · iintro _ Hp_cmp
        let fr1 : StackFrame (BasicMem X86_64) := { mkHdr locs_hdr with next_stmt := 1 }
        rw [show fr1.jumpToBlock b_exit = { mkHdr locs_hdr with next_block := b_exit, next_stmt := 0 } from rfl]
        have hown0 : ⊢@{IProp GF} vecOwnRel H_T elemSz elemAl γt [] (vecCanonLLBCVal ptr cap 0) := by
          unfold vecOwnRel; rw [hex_new]; dsimp only; simp only [beq_false_of_ne hnz, Bool.false_eq_true, ↓reduceIte, hcap0]
          isplitr; · ipureintro; exact hhdr0
          isplitr; · ipureintro; exact hhdr.2.1
          ipureintro; trivial
        ihave Hhi0 : (vecHiTyRelWithSem H_T elemSz elemAl vecSem br hZst).ownHiPlace γt p_vec [] (vecCanonLLBCVal ptr cap 0) $$ [Hpvec]
        · iapply (hown_conv [] (vecCanonLLBCVal ptr cap 0)).mpr
          iapply (vecHiTyRel_ownHiPlace_join_rel H_T elemSz elemAl hZst γt p_vec [] (vecCanonLLBCVal ptr cap 0) hex_new hhdr0 hptr_inb)
          isplitr [Hpvec]; · iapply hown0
          iexact Hpvec
        iapply (hexit_wp locs_hdr hl4 false 0 (vecCanonLLBCVal ptr cap 0))
        have hp_el0 : (elemPlace ptr elemSz ([] : List H_T.HiTy).length).ptr = ptr := by
          rcases ptr with ⟨tp, m⟩; have hm := hhdr.2.2.2.2.2.1; dsimp only at hm; subst hm; simp [elemPlace, ThinPointer.widen]
        rw [hp_el0]
        isplitl [Ha1]; { iexact Ha1 }
        isplitl [Hp_ptr]; { iexact Hp_ptr }
        isplitl [Hp_len]; { iexact Hp_len }
        iframe Hp_idx Hp_cmp Hhi0 Hinb' Hna' Hpool' Hψ Htok0 Hun0 Htoka1 Htok_p Htok_l Htok_i Htok_c Hdst' Hcont'
    · simp only [hcap0, Bool.false_eq_true, ↓reduceIte]
      icases Hown_r with ⟨_, _, %aid, %allocSz, %halloc, #Hi_al, Hun_tail, Helems⟩
      have hcap_pos : 0 < cap := by
        have hne_cap : cap ≠ 0 := by intro h; subst h; simp at hcap0
        have := hhdr.2.1; omega
      have hlen_cap : xs.length ≤ cap.toNat := by have h1 := hhdr.1; have h2 := hhdr.2.1; simp only [Int.ofNat_eq_natCast] at h1 h2 hle; omega
      have hwp_unfold : wpWith (MSpecs γt) ⊤ TermPost (vec_clear_itree H_T.dropItree xs) Ψ ⊢@{IProp GF}
          wpWith (MSpecs γt) ⊤ TermPost (vec_drop_elems_itree H_T.dropItree xs)
            (fun () => wpWith (MSpecs γt) ⊤ TermPost (pure ((), [])) Ψ) := by
        unfold vec_clear_itree; rw [wpWith_bind_eq]
      ihave Hwp_drop := hwp_unfold $$ Hwp'
      have hloop : ∀ (rem k : Nat) (b_c : Bool) (ls : SpecMap LocalName (ThinPointer (BasicProvenance Unit))),
          LiveLocals (ln 2) ls [(t_cmp, pt_c), (t_idx, pt_i), (t_len, pt_l), (t_ptr, pt_p), (ln 0, ret_ptr'), (a1, pa1)] →
          k ≤ xs.length → xs.length - k = rem →
          live_place_pts X86_64 pc.env { ptr := pa1.widen none, aligned := true } (.own 1) (.Ptr p_vec.ptr) (.Ptr (.Ref .Mutable vecPt)) ∗
          live_place_pts X86_64 pc.env p_vec (.own 1) (vecCanonMrVal ptr cap 0) (vecCanonTy X86_64) ∗
          live_place_pts X86_64 pc.env { ptr := pt_p.widen none, aligned := true } (.own 1) (.Ptr ((elemPlace ptr elemSz k).ptr)) (.Ptr (.Raw .None)) ∗
          live_place_pts X86_64 pc.env { ptr := pt_l.widen none, aligned := true } (.own 1) (.Int len) u64Ty ∗
          live_place_pts X86_64 pc.env { ptr := pt_i.widen none, aligned := true } (.own 1) (.Int (Int.ofNat k)) u64Ty ∗
          live_place_pts X86_64 pc.env { ptr := pt_c.widen none, aligned := true } (.own 1) (.Bool b_c) .Bool ∗
          ([∗list] i ∈ List.range k, H_T.deinitPlace (elemPlace ptr elemSz i)) ∗
          ([∗list] j ↦ x ∈ xs.drop k, iprop(∃ v_j : LLBCVal, H_T.ownHiPlace γt (elemPlace ptr elemSz (k + j)) x v_j)) ∗
          alloc_info (T := X86_64) aid .Heap ptr.thin_pointer.addr allocSz elemAl ∗
          liveSlicePtsUninit (T := X86_64) aid ⟨xs.length * elemSz.bytesNat⟩ (.own 1) ((cap.toNat - xs.length) * elemSz.bytesNat) ∗
          live_place_inbounds X86_64 p_vec ⟨24⟩ ∗
          (∀ (γt : LLBCThreadId) (p_el : MrPlace) (x : H_T.HiTy) (Φ_el : Unit → IProp GF),
            lfn_spec pc TermPost dropElemFn
              { Pre := fun γt' args => iprop(⌜γt' = γt ∧ args = [(.Ptr p_el.ptr, .Ptr (.Raw .None))]⌝ ∗
                  (∃ v_el : LLBCVal, H_T.ownHiPlace γt p_el x v_el) ∗
                  NaPool γt (↑unsyncN) ∗ wpWith (MSpecs γt) ⊤ TermPost (H_T.dropItree x) Φ_el)
                Post := fun _ rv => iprop(⌜rv = .Tuple []⌝ ∗
                  H_T.deinitPlace p_el ∗ NaPool γt (↑unsyncN) ∗ Φ_el ()) }) ∗
          NaPool γt (↑unsyncN) ∗ NaPool γt F ∗
          wpWith (MSpecs γt) ⊤ TermPost (vec_drop_elems_itree H_T.dropItree (xs.drop k))
            (fun () => wpWith (MSpecs γt) ⊤ TermPost (pure ((), [])) Ψ) ∗
          stackSlotTok X86_64 id0 .Stack ret_ptr'.addr Size.ZERO Align.ONE ∗
          live_place_pts_uninit X86_64 pc.env { ptr := ret_ptr'.widen none, aligned := true } (.own 1) _root_.MiniRust.unitTy ∗
          stackSlotTok X86_64 ida1 .Stack pa1.addr (Target.ptrSize X86_64) (Target.ptrAlign X86_64) ∗
          stackSlotTok X86_64 id_p .Stack pt_p.addr (Target.ptrSize X86_64) (Target.ptrAlign X86_64) ∗
          stackSlotTok X86_64 id_l .Stack pt_l.addr ⟨8⟩ ⟨3⟩ ∗ stackSlotTok X86_64 id_i .Stack pt_i.addr ⟨8⟩ ⟨3⟩ ∗
          stackSlotTok X86_64 id_c .Stack pt_c.addr ⟨1⟩ ⟨0⟩ ∗
          live_place_pts_uninit X86_64 pc.env { ptr := caller_ret_ptr'.widen none, aligned := true } (.own 1) _root_.MiniRust.unitTy ∗
          (∀ ret_val caller_th',
            ⌜({ stack := callers' ++ [caller_fr'], state := .Enabled, unwind_payloads := up' } : Thread (BasicMem X86_64)).jumpToBlock nb' = .ret caller_th'⌝ -∗
            (⌜ret_val = .Tuple []⌝ ∗ (∃ v'' : LLBCVal, (vecHiTyRelWithSem H_T elemSz elemAl vecSem br hZst).ownHiPlace γt p_vec [] v'') ∗
              live_place_inbounds X86_64 p_vec ⟨24⟩ ∗ Ψ ((), [])) ∗ NaPool γt (↑unsyncN) ∗ NaPool γt F -∗
            live_place_pts X86_64 pc.env { ptr := caller_ret_ptr'.widen none, aligned := true } (.own 1) ret_val _root_.MiniRust.unitTy -∗
            threadWP pc.env TermPost tid' caller_th') ⊢
          cfg_region_wp pc.env TermPost tid' (fun _ _ => iprop(False))
            { stack := (callers' ++ [caller_fr']) ++ [mkHdr ls], state := .Enabled, unwind_payloads := up' } := by
        intro rem
        induction rem with
        | zero =>
          intro k b_c ls hls hk hrem
          have hk_eq : k = xs.length := by omega
          subst hk_eq; rw [List.drop_of_length_le (Nat.le_refl _)]
          iintro ⟨Ha1', Hpvec', Hpp, Hpl, Hpi, Hpc, Hde, _, #Hi_al_p, Hun_t, #Hinb_p, _, Hna'', Hpool'', Hwp_rem, Htok0', Hun0', Htoka1', Htok_p', Htok_l', Htok_i', Htok_c', Hdst'', Hcont''⟩
          iapply cfg_region_wp_fupd
          have hwp_fin : wpWith (MSpecs γt) ⊤ TermPost (vec_drop_elems_itree H_T.dropItree ([] : List H_T.HiTy))
                (fun () => wpWith (MSpecs γt) ⊤ TermPost (pure ((), [])) Ψ) ⊢@{IProp GF} |={⊤}=> Ψ ((), []) := by
            unfold vec_drop_elems_itree; rw [wpWith_pure, wpWith_pure]; exact fupd_trans
          imod hwp_fin $$ Hwp_rem with Hψ; imodintro
          iapply (live_wp_assign_binop_rel_ll widePtrWf_X86_64 (it := u64IntTy))
          { exact hbbHdr }; { rfl }; { rfl }; { exact hf_cmp }; { exact hf_idx }; { exact hf_len }
          { exact hls.get (by live_mem) }; { exact hls.get (by live_mem) }; { exact hls.get (by live_mem) }; { exact hwfb }; { exact hwfl }; { decide }
          inext; isplitl [Hpc]; { iexact Hpc }; isplitl [Hpi]; { iexact Hpi }
          isplitl [Hpl]; { iexact Hpl }
          iintro Hp_cmp Hp_idx Hp_len
          rw [show evalIntRelBool .Lt (Int.ofNat xs.length) len = false from by rw [hhdr.1]; exact decide_eq_false (Int.lt_irrefl _)]
          rw [show ({ mkHdr ls with next_stmt := (mkHdr ls).next_stmt + 1 } : StackFrame (BasicMem X86_64)) = { mkHdr ls with next_stmt := 1 } from rfl]
          iapply (live_wp_switch_bool_transmute pc.env TermPost tid' (fun _ _ => iprop(False)) (callers' ++ [caller_fr'])
            { mkHdr ls with next_stmt := 1 } up' _ t_cmp ⟨[(0, b_exit)]⟩ b_body b_body b_exit pt_c (.own 1) false)
          { exact hbbHdr }; { rfl }; { rfl }; { rfl }; { rfl }; { exact hf_cmp }; { exact hls.get (by live_mem) }; { exact hwfb }
          inext; isplitl [Hp_cmp]; { iexact Hp_cmp }
          isplit
          · iintro %hf _; cases hf
          · iintro _ Hp_cmp
            let fr1 : StackFrame (BasicMem X86_64) := { mkHdr ls with next_stmt := 1 }
            rw [show fr1.jumpToBlock b_exit = { mkHdr ls with next_block := b_exit, next_stmt := 0 } from rfl]
            ihave Hown_fin : vecOwnRel H_T elemSz elemAl γt [] (vecCanonLLBCVal ptr cap 0) $$ [Hde Hun_t]
            · iapply (vecOwnRel_recombine_cleared_nonZst H_T elemSz elemAl hnz hlay_el hdeinit γt hex_new hhdr0 hhdr.2.1 aid allocSz xs.length halloc hlen_cap hcap_pos)
              isplitr; · iexact Hi_al_p
              iframe Hde Hun_t
            ihave Hhi_fin : (vecHiTyRelWithSem H_T elemSz elemAl vecSem br hZst).ownHiPlace γt p_vec [] (vecCanonLLBCVal ptr cap 0) $$ [Hown_fin Hpvec']
            · iapply (hown_conv [] (vecCanonLLBCVal ptr cap 0)).mpr
              iapply (vecHiTyRel_ownHiPlace_join_rel H_T elemSz elemAl hZst γt p_vec [] (vecCanonLLBCVal ptr cap 0) hex_new hhdr0 hptr_inb)
              iframe Hown_fin Hpvec'
            iapply (hexit_wp ls hls false (Int.ofNat xs.length) (vecCanonLLBCVal ptr cap 0))
            iframe Ha1' Hpp Hp_len Hp_idx Hp_cmp Hhi_fin Hinb_p Hna'' Hpool'' Hψ Htok0' Hun0' Htoka1' Htok_p' Htok_l' Htok_i' Htok_c' Hdst'' Hcont''
        | succ rem' ih =>
          intro k b_c ls hls hk hrem
          have hk_lt : k < xs.length := by omega
          rw [List.drop_eq_getElem_cons hk_lt, BigSepL.bigSepL_cons.to_eq]
          iintro ⟨Ha1', Hpvec', Hpp, Hpl, Hpi, Hpc, Hde, ⟨⟨%v_k, Hk_elem⟩, Hrem_elems⟩, #Hi_al_p, Hun_t, #Hinb_p, #HdropSpec_r, Hna'', Hpool'', Hwp_rem, Htok0', Hun0', Htoka1', Htok_p', Htok_l', Htok_i', Htok_c', Hdst'', Hcont''⟩
          have hshift_rem : ([∗list] j ↦ y ∈ xs.drop (k + 1), iprop(∃ v_j : LLBCVal, H_T.ownHiPlace γt (elemPlace ptr elemSz (k + (j + 1))) y v_j) : IProp GF) =
              ([∗list] j ↦ y ∈ xs.drop (k + 1), iprop(∃ v_j : LLBCVal, H_T.ownHiPlace γt (elemPlace ptr elemSz ((k + 1) + j)) y v_j)) := by
            apply BigSepL.bigSepL_eq; intro j y _; rw [show k + (j + 1) = k + 1 + j by omega]
          rw [hshift_rem]
          have hdrop_itree_eq : vec_drop_elems_itree H_T.dropItree (xs[k]'hk_lt :: xs.drop (k + 1)) =
              (do H_T.dropItree (xs[k]'hk_lt); vec_drop_elems_itree H_T.dropItree (xs.drop (k + 1))) := rfl
          rw [hdrop_itree_eq, wpWith_bind_eq]
          iapply (live_wp_assign_binop_rel_ll widePtrWf_X86_64 (it := u64IntTy))
          { exact hbbHdr }; { rfl }; { rfl }; { exact hf_cmp }; { exact hf_idx }; { exact hf_len }
          { exact hls.get (by live_mem) }; { exact hls.get (by live_mem) }; { exact hls.get (by live_mem) }; { exact hwfb }; { exact hwfl }; { decide }
          inext; isplitl [Hpc]; { iexact Hpc }; isplitl [Hpi]; { iexact Hpi }
          isplitl [Hpl]; { iexact Hpl }
          iintro Hp_cmp Hp_idx Hp_len
          rw [show evalIntRelBool .Lt (Int.ofNat k) len = true from by rw [hhdr.1]; exact decide_eq_true (Int.ofNat_lt.mpr hk_lt)]
          rw [show ({ mkHdr ls with next_stmt := (mkHdr ls).next_stmt + 1 } : StackFrame (BasicMem X86_64)) = { mkHdr ls with next_stmt := 1 } from rfl]
          iapply (live_wp_switch_bool_transmute pc.env TermPost tid' (fun _ _ => iprop(False)) (callers' ++ [caller_fr'])
            { mkHdr ls with next_stmt := 1 } up' _ t_cmp ⟨[(0, b_exit)]⟩ b_body b_body b_exit pt_c (.own 1) true)
          { exact hbbHdr }; { rfl }; { rfl }; { rfl }; { rfl }; { exact hf_cmp }; { exact hls.get (by live_mem) }; { exact hwfb }
          inext; isplitl [Hp_cmp]; { iexact Hp_cmp }
          isplit
          · iintro _ Hp_cmp
            let fr1 : StackFrame (BasicMem X86_64) := { mkHdr ls with next_stmt := 1 }
            rw [show fr1.jumpToBlock b_body = { mkHdr ls with next_block := b_body, next_stmt := 0 } from rfl]
            let frBody : StackFrame (BasicMem X86_64) := { mkHdr ls with next_block := b_body, next_stmt := 0 }
            iapply (live_wp_storageLive_fresh pc.env TermPost tid' (fun _ _ => iprop(False))
              (callers' ++ [caller_fr']) frBody up' _ t_unit _root_.MiniRust.unitTy Size.ZERO Align.ONE)
            { exact hbbBody }; { rfl }; { rfl }; { exact hf_unit }; { exact ty_layout_unit_X86_64 }
            { exact hls.get_none (std_hasLocal_cons_ne (hne 5 6 (by decide) (by decide) (by decide)) (std_hasLocal_cons_ne (hne 4 6 (by decide) (by decide) (by decide)) (std_hasLocal_cons_ne (hne 3 6 (by decide) (by decide) (by decide)) (std_hasLocal_cons_ne (hne 2 6 (by decide) (by decide) (by decide)) (std_hasLocal_cons_ne (hne 0 6 (by decide) (by decide) (by decide)) (std_hasLocal_cons_ne (hne 1 6 (by decide) (by decide) (by decide)) (std_hasLocal_nil _))))))) }; { exact hsz_0 }
            inext; iintro %id_u %addr_u %hb_u Htok_u Hun_u
            let pt_u : ThinPointer (BasicProvenance Unit) := { addr := addr_u, provenance := some (id_u, ()) }
            let locs_body := ls.insertOnly t_unit pt_u
            have hl_body := (hls.insert_fresh (loc := t_unit) pt_u htu_ge (std_hasLocal_cons_ne (hne 5 6 (by decide) (by decide) (by decide)) (std_hasLocal_cons_ne (hne 4 6 (by decide) (by decide) (by decide)) (std_hasLocal_cons_ne (hne 3 6 (by decide) (by decide) (by decide)) (std_hasLocal_cons_ne (hne 2 6 (by decide) (by decide) (by decide)) (std_hasLocal_cons_ne (hne 0 6 (by decide) (by decide) (by decide)) (std_hasLocal_cons_ne (hne 1 6 (by decide) (by decide) (by decide)) (std_hasLocal_nil _)))))))).2
            rw [show ({ frBody with locals := locs_body, next_stmt := frBody.next_stmt + 1 } : StackFrame (BasicMem X86_64)) = { frBody with locals := locs_body, next_stmt := 1 } from rfl]
            let elPlace := elemPlace ptr elemSz k
            let Φ_el : Unit → IProp GF := fun () => wpWith (MSpecs γt) ⊤ TermPost (vec_drop_elems_itree H_T.dropItree (xs.drop (k + 1))) (fun () => wpWith (MSpecs γt) ⊤ TermPost (pure ((), [])) Ψ)
            let dropSpec : LFnSpec GF :=
              { Pre := fun γt' args => iprop(⌜γt' = γt ∧ args = [(.Ptr elPlace.ptr, .Ptr (.Raw .None))]⌝ ∗
                  (∃ v_el : LLBCVal, H_T.ownHiPlace γt elPlace (xs[k]'hk_lt) v_el) ∗
                  NaPool γt (↑unsyncN) ∗ wpWith (MSpecs γt) ⊤ TermPost (H_T.dropItree (xs[k]'hk_lt)) Φ_el)
                Post := fun _ rv => iprop(⌜rv = .Tuple []⌝ ∗ H_T.deinitPlace elPlace ∗ NaPool γt (↑unsyncN) ∗ Φ_el ()) }
            ihave #Hdrop_live : live_fn_spec pc.env TermPost dropElemFn
                (fun a => iprop((⌜a = [(.Ptr elPlace.ptr, .Ptr (.Raw .None))]⌝ ∗
                  (∃ v_el : LLBCVal, H_T.ownHiPlace γt elPlace (xs[k]'hk_lt) v_el) ∗ NaPool γt (↑unsyncN) ∗
                  wpWith (MSpecs γt) ⊤ TermPost (H_T.dropItree (xs[k]'hk_lt)) Φ_el) ∗ NaPool γt F))
                (fun rv => iprop((⌜rv = .Tuple []⌝ ∗ H_T.deinitPlace elPlace ∗ NaPool γt (↑unsyncN) ∗ Φ_el ()) ∗ NaPool γt F)) $$ []
            · iapply (lfn_spec_to_live_fn_spec_frame (pc := pc) TermPost dropElemFn dropSpec γt F
                (fun a => iprop(⌜a = [(.Ptr elPlace.ptr, .Ptr (.Raw .None))]⌝ ∗
                  (∃ v_el : LLBCVal, H_T.ownHiPlace γt elPlace (xs[k]'hk_lt) v_el) ∗ NaPool γt (↑unsyncN) ∗
                  wpWith (MSpecs γt) ⊤ TermPost (H_T.dropItree (xs[k]'hk_lt)) Φ_el))
                (fun rv => iprop(⌜rv = .Tuple []⌝ ∗ H_T.deinitPlace elPlace ∗ NaPool γt (↑unsyncN) ∗ Φ_el ()))
                (fun _ => by iintro ⟨%ha, H⟩; isplitr; { ipureintro; exact ⟨rfl, ha⟩ }; iexact H) (fun _ => .rfl))
              iapply HdropSpec_r $$ %γt %elPlace %(xs[k]'hk_lt) %Φ_el
            have hinb_el_m : ∀ m : Nat, m ≤ xs.length →
                SpecInt.inBounds (ptr.thin_pointer.addr + Int.ofNat m * elemSz.bytes) .Unsigned (Target.ptrSize X86_64) = true := by
              intro m hm
              have hle_m : ptr.thin_pointer.addr + Int.ofNat m * elemSz.bytes ≤ ptr.thin_pointer.addr + allocSz.bytes := by
                have hsz_eq : allocSz.bytesNat = cap.toNat * elemSz.bytesNat := halloc.2.1
                have hm1 : Int.ofNat m * Int.ofNat elemSz.bytesNat = Int.ofNat (m * elemSz.bytesNat) := (Int.natCast_mul _ _).symm
                have hc1 : Int.ofNat allocSz.bytesNat = Int.ofNat (cap.toNat * elemSz.bytesNat) := congrArg Int.ofNat hsz_eq
                change ptr.thin_pointer.addr + Int.ofNat m * Int.ofNat elemSz.bytesNat ≤ ptr.thin_pointer.addr + Int.ofNat allocSz.bytesNat
                rw [hm1, hc1]
                exact Int.add_le_add_left (Int.ofNat_le.mpr (Nat.mul_le_mul_right _ (Nat.le_trans hm hlen_cap))) _
              exact specInt_inBounds_unsigned_le
                (Int.add_nonneg (Int.le_of_lt hhdr.2.2.2.2.1) (Int.mul_nonneg (Int.natCast_nonneg m) (Int.natCast_nonneg elemSz.raw)))
                hle_m halloc.2.2.2
            have hinb_el_k : SpecInt.inBounds elPlace.ptr.thin_pointer.addr .Unsigned (Target.ptrSize X86_64) = true := by
              simpa [elPlace, elemPlace_addr] using hinb_el_m k (Nat.le_of_lt hk_lt)
            have hinb_el_k1 : SpecInt.inBounds (elPlace.ptr.thin_pointer.addr + elemSz.bytes) .Unsigned (Target.ptrSize X86_64) = true := by
              have hk1_int : (Int.ofNat (k + 1) : Int) = Int.ofNat k + 1 := by
                rw [Int.ofNat_eq_natCast, Int.ofNat_eq_natCast, Int.natCast_add]; rfl
              have hadd_eq : elPlace.ptr.thin_pointer.addr + elemSz.bytes = ptr.thin_pointer.addr + Int.ofNat (k + 1) * elemSz.bytes := by
                dsimp only [elPlace]; rw [elemPlace_addr, hk1_int, Int.add_mul, Int.one_mul, Int.add_assoc]
              rw [hadd_eq]; exact hinb_el_m (k + 1) hk_lt
            have habi_raw : checkAbiCompatibility (.Ptr (.Raw .None)) (.Ptr (.Raw .None)) = .ret true := by rw [checkAbiCompatibility.eq_def]; rfl
            let P_rest : IProp GF := iprop(
              live_place_pts X86_64 pc.env { ptr := pa1.widen none, aligned := true } (.own 1) (.Ptr p_vec.ptr) (.Ptr (.Ref .Mutable vecPt)) ∗
              live_place_pts X86_64 pc.env p_vec (.own 1) (vecCanonMrVal ptr cap 0) (vecCanonTy X86_64) ∗
              live_place_pts X86_64 pc.env { ptr := pt_l.widen none, aligned := true } (.own 1) (.Int len) u64Ty ∗
              live_place_pts X86_64 pc.env { ptr := pt_i.widen none, aligned := true } (.own 1) (.Int (Int.ofNat k)) u64Ty ∗
              live_place_pts X86_64 pc.env { ptr := pt_c.widen none, aligned := true } (.own 1) (.Bool true) .Bool ∗
              ([∗list] i ∈ List.range k, H_T.deinitPlace (elemPlace ptr elemSz i)) ∗
              ([∗list] j ↦ y ∈ xs.drop (k + 1), iprop(∃ v_j : LLBCVal, H_T.ownHiPlace γt (elemPlace ptr elemSz ((k + 1) + j)) y v_j)) ∗
              alloc_info (T := X86_64) aid .Heap ptr.thin_pointer.addr allocSz elemAl ∗
              liveSlicePtsUninit (T := X86_64) aid ⟨xs.length * elemSz.bytesNat⟩ (.own 1) ((cap.toNat - xs.length) * elemSz.bytesNat) ∗
              live_place_inbounds X86_64 p_vec ⟨24⟩ ∗
              (∀ (γt : LLBCThreadId) (p_el : MrPlace) (x : H_T.HiTy) (Φ_el : Unit → IProp GF),
                lfn_spec pc TermPost dropElemFn
                  { Pre := fun γt' args => iprop(⌜γt' = γt ∧ args = [(.Ptr p_el.ptr, .Ptr (.Raw .None))]⌝ ∗
                      (∃ v_el : LLBCVal, H_T.ownHiPlace γt p_el x v_el) ∗
                      NaPool γt (↑unsyncN) ∗ wpWith (MSpecs γt) ⊤ TermPost (H_T.dropItree x) Φ_el)
                    Post := fun _ rv => iprop(⌜rv = .Tuple []⌝ ∗
                      H_T.deinitPlace p_el ∗ NaPool γt (↑unsyncN) ∗ Φ_el ()) }) ∗
              stackSlotTok X86_64 id_u .Stack addr_u Size.ZERO Align.ONE ∗
              stackSlotTok X86_64 id0 .Stack ret_ptr'.addr Size.ZERO Align.ONE ∗
              live_place_pts_uninit X86_64 pc.env { ptr := ret_ptr'.widen none, aligned := true } (.own 1) _root_.MiniRust.unitTy ∗
              stackSlotTok X86_64 ida1 .Stack pa1.addr (Target.ptrSize X86_64) (Target.ptrAlign X86_64) ∗
              stackSlotTok X86_64 id_p .Stack pt_p.addr (Target.ptrSize X86_64) (Target.ptrAlign X86_64) ∗
              stackSlotTok X86_64 id_l .Stack pt_l.addr ⟨8⟩ ⟨3⟩ ∗ stackSlotTok X86_64 id_i .Stack pt_i.addr ⟨8⟩ ⟨3⟩ ∗
              stackSlotTok X86_64 id_c .Stack pt_c.addr ⟨1⟩ ⟨0⟩ ∗
              live_place_pts_uninit X86_64 pc.env { ptr := caller_ret_ptr'.widen none, aligned := true } (.own 1) _root_.MiniRust.unitTy ∗
              (∀ ret_val caller_th',
                ⌜({ stack := callers' ++ [caller_fr'], state := .Enabled, unwind_payloads := up' } : Thread (BasicMem X86_64)).jumpToBlock nb' = .ret caller_th'⌝ -∗
                (⌜ret_val = .Tuple []⌝ ∗ (∃ v'' : LLBCVal, (vecHiTyRelWithSem H_T elemSz elemAl vecSem br hZst).ownHiPlace γt p_vec [] v'') ∗
                  live_place_inbounds X86_64 p_vec ⟨24⟩ ∗ Ψ ((), [])) ∗ NaPool γt (↑unsyncN) ∗ NaPool γt F -∗
                live_place_pts X86_64 pc.env { ptr := caller_ret_ptr'.widen none, aligned := true } (.own 1) ret_val _root_.MiniRust.unitTy -∗
                threadWP pc.env TermPost tid' caller_th'))
            let P_call : IProp GF := iprop(
              live_fn_spec pc.env TermPost dropElemFn
                (fun a => iprop((⌜a = [(.Ptr elPlace.ptr, .Ptr (.Raw .None))]⌝ ∗
                  (∃ v_el : LLBCVal, H_T.ownHiPlace γt elPlace (xs[k]'hk_lt) v_el) ∗ NaPool γt (↑unsyncN) ∗
                  wpWith (MSpecs γt) ⊤ TermPost (H_T.dropItree (xs[k]'hk_lt)) Φ_el) ∗ NaPool γt F))
                (fun rv => iprop((⌜rv = .Tuple []⌝ ∗ H_T.deinitPlace elPlace ∗ NaPool γt (↑unsyncN) ∗ Φ_el ()) ∗ NaPool γt F)) ∗
              live_place_pts X86_64 pc.env { ptr := pt_p.widen none, aligned := true } (.own 1) (.Ptr elPlace.ptr) (.Ptr (.Raw .None)) ∗
              H_T.ownHiPlace γt elPlace (xs[k]'hk_lt) v_k ∗
              NaPool γt (↑unsyncN) ∗ NaPool γt F ∗
              wpWith (MSpecs γt) ⊤ TermPost (H_T.dropItree (xs[k]'hk_lt)) Φ_el ∗
              P_rest)
            iapply (live_wp_call_live widePtrWf_X86_64 pc.env TermPost tid' (fun _ _ => iprop(False))
              (callers' ++ [caller_fr']) { frBody with locals := locs_body, next_stmt := 1 } up' _
              dropElemName (.Ptr .FnPtr) func.calling_convention [.ByValue (.Load (.Local t_ptr))] t_unit w_drop uw_drop
              dropElemFn dropElemPtr pt_u _root_.MiniRust.unitTy _root_.MiniRust.unitTy
              (fun a => iprop((⌜a = [(.Ptr elPlace.ptr, .Ptr (.Raw .None))]⌝ ∗
                (∃ v_el : LLBCVal, H_T.ownHiPlace γt elPlace (xs[k]'hk_lt) v_el) ∗ NaPool γt (↑unsyncN) ∗
                wpWith (MSpecs γt) ⊤ TermPost (H_T.dropItree (xs[k]'hk_lt)) Φ_el) ∗ NaPool γt F))
              (fun rv => iprop((⌜rv = .Tuple []⌝ ∗ H_T.deinitPlace elPlace ∗ NaPool γt (↑unsyncN) ∗ Φ_el ()) ∗ NaPool γt F))
              hbbBody rfl rfl hf_unit (hl_body.get (by live_mem))
              hd_ptr hd_from hd_wf hd_vsz hd_conv hd_ret rfl checkAbiCompatibility_unit P_call)
            · unfold evalArgsWP
              apply (iwp_evalArgumentLang_byValue (threadWP pc.env TermPost) _root_.MiniRust.Iris.NoErrPost tid')
              iintro ⟨#Hdrop_live_g, Hpp, Hk_el, Hna'', Hpool'', Hwp_rem, Hrest⟩
              ihave Hld_p := iwp_evalValue_load_local_noSafePtrs_live (threadWP pc.env TermPost) _root_.MiniRust.Iris.NoErrPost tid'
                { stack := (callers' ++ [caller_fr']) ++ [{ frBody with locals := locs_body, next_stmt := 1 }], state := .Enabled, unwind_payloads := up' }
                pc.env { frBody with locals := locs_body, next_stmt := 1 } t_ptr (.Ptr (.Raw .None)) pt_p (.own 1) (.Ptr elPlace.ptr)
                (Thread.curFrame_append_singleton (callers' ++ [caller_fr']) { frBody with locals := locs_body, next_stmt := 1 } .Enabled up')
                hf_ptr (hl_body.get (by live_mem)) hwfp (ty_hasNoSafePtrs_rawPtr .None) $$ Hpp
              iapply IrisITree.wpi_wand $$ Hld_p; iintro %rp ⟨%hrp, Hpp'⟩; subst hrp; dsimp only; unfold evalArgsWP
              iexists (callers' ++ [caller_fr']), { frBody with locals := locs_body, next_stmt := 1 }, up'
              isplitr
              · ipureintro; refine ⟨by simp [hd_args], ?_, rfl⟩
                intro loc cval cty hmem; rw [hd_args] at hmem; simp at hmem; rcases hmem with ⟨rfl, rfl, rfl⟩; exact ⟨_, hd_a0, habi_raw, hwfp⟩
              isplitr
              · unfold listSep; isplitr; { unfold val_valid ptr_valid PtrType.safePointee; ipureintro; exact ⟨hinb_el_k, trivial, trivial⟩ }
                unfold listSep; itrivial
              isplitr; · iexact Hdrop_live_g
              isplitl [Hk_el Hna'' Hwp_rem Hpool'']
              · isplitr [Hpool'']
                · isplitr; { ipureintro; rfl }
                  isplitl [Hk_el]; { iexists v_k; iexact Hk_el }
                  iframe Hna'' Hwp_rem
                · iexact Hpool''
              · iintro %rv ⟨⟨%hrv, Hde_el, Hna''', Hwp_next⟩, Hpool'''⟩ Hp_u
                subst hrv; dsimp only [StackFrame.jumpToBlock]
                icases Hrest with ⟨Ha1', Hpvec', Hpl, Hpi, Hpc, Hde, Hrem_elems, #Hi_al_r, Hun_t_r, #Hinb_r, #Hdrop_r, Htok_u, Htok0', Hun0', Htoka1', Htok_p', Htok_l', Htok_i', Htok_c', Hdst'', Hcont''⟩
                std_opt_val_goto widePtrWf_X86_64 hl_body hwf0 Hp_u ty_hasNoSafePtrs_unit at hbbW, hf_unit, hw
                let frStep (s : Nat) (lcur : SpecMap LocalName (ThinPointer (BasicProvenance Unit))) : StackFrame (BasicMem X86_64) :=
                  { func := func, locals := lcur, stack_pop_action := .BackToCaller (some nb') ub' caller_ret_ptr', next_block := b_step, next_stmt := Int.ofNat s, extra := () }
                obtain ⟨l_step, hr_u, hl_step⟩ := hl_body.remove htu_ge (by live_mem)
                rw [vec_clear_nodup_rem _ t_unit pt_u (fun q hq he => by
                  simp only [List.mem_cons] at hq
                  rcases hq with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | hq
                  · exact hne 5 6 (by decide) (by decide) (by decide) he
                  · exact hne 4 6 (by decide) (by decide) (by decide) he
                  · exact hne 3 6 (by decide) (by decide) (by decide) he
                  · exact hne 2 6 (by decide) (by decide) (by decide) he
                  · exact hne 0 6 (by decide) (by decide) (by decide) he
                  · exact hne 1 6 (by decide) (by decide) (by decide) he
                  · cases hq)] at hl_step
                iapply (live_wp_storageDead (fr := frStep 0 locs_body) (loc := t_unit) (locals' := l_step)); { exact hbbStep }; { rfl }; { rfl }; { exact hf_unit }; { exact ty_layout_unit_X86_64 }; { exact hr_u }; { rfl }
                inext; isplitl [Htok_u]; { iapply (show stackSlotTok (GF := GF) X86_64 id_u .Stack addr_u Size.ZERO Align.ONE ⊢ stackSlotTok X86_64 id_u .Stack pt_u.addr ⟨0⟩ ⟨0⟩ from .rfl); iexact Htok_u }; isplitl [Hp_u]; { iexact Hp_u }
                rw [show ({ frStep 0 locs_body with locals := l_step, next_stmt := (frStep 0 locs_body).next_stmt + 1 } : StackFrame (BasicMem X86_64)) = frStep 1 l_step from rfl]
                have hnext_eq : ({ addr := elPlace.ptr.thin_pointer.addr + elemSz.bytes, provenance := elPlace.ptr.thin_pointer.provenance } : ThinPointer (BasicProvenance Unit)).widen none = (elemPlace ptr elemSz (k + 1)).ptr := by
                  have hk1_int : (Int.ofNat (k + 1) : Int) = Int.ofNat k + 1 := by
                    rw [Int.ofNat_eq_natCast, Int.ofNat_eq_natCast, Int.natCast_add]; rfl
                  dsimp only [elPlace]; rw [elemPlace_addr, elemPlace_provenance]
                  simp only [elemPlace, ThinPointer.widen, hk1_int, Int.add_mul, Int.one_mul, Int.add_assoc]
                iapply (vec_live_wp_assign_ptrOffset_local TermPost tid' (fun _ _ => iprop(False))
                  (callers' ++ [caller_fr']) (frStep 1 l_step) up' _ t_ptr pt_p elPlace.ptr.thin_pointer elemSz.bytes hbbStep rfl rfl hf_ptr (hl_step.get (by live_mem)) hwfp hinb_el_k1)
                inext; isplitl [Hpp']; { iapply (show live_place_pts (GF := GF) X86_64 pc.env { ptr := pt_p.widen none, aligned := true } (.own 1) (.Ptr elPlace.ptr) (.Ptr (.Raw .None)) ⊢ live_place_pts X86_64 pc.env { ptr := pt_p.widen none, aligned := true } (.own 1) (.Ptr (elPlace.ptr.thin_pointer.widen none)) (.Ptr (.Raw .None)) from .rfl); iexact Hpp' }
                iintro Hpp''; rw [hnext_eq]
                rw [show ({ frStep 1 l_step with next_stmt := (frStep 1 l_step).next_stmt + 1 } : StackFrame (BasicMem X86_64)) = frStep 2 l_step from rfl]
                have hk1_lt : k + 1 < 2^64 := by
                  have hrep_len := hhdr.2.2.1; rw [hhdr.1] at hrep_len
                  have hlt_len : xs.length < 2^64 := (x86_64_usize_canRepresent_toNat_lt hrep_len).2
                  omega
                have hrep_k1 : u64IntTy.canRepresent (Int.ofNat k + 1) = true := by
                  have hk1_int : Int.ofNat k + 1 = Int.ofNat (k + 1) := by
                    rw [Int.ofNat_eq_natCast, Int.ofNat_eq_natCast, Int.natCast_add]; rfl
                  rw [hk1_int]; exact x86_64_usize_canRepresent_ofNat hk1_lt
                iapply (vec_live_wp_assign_add1_local_u64 TermPost tid' (fun _ _ => iprop(False))
                  (callers' ++ [caller_fr']) (frStep 2 l_step) up' _ t_idx pt_i (Int.ofNat k) hbbStep rfl rfl hf_idx (hl_step.get (by live_mem)) hwfl hrep_k1)
                inext; isplitl [Hpi]; { iexact Hpi }
                iintro Hpi'
                have hk1_int : Int.ofNat k + 1 = Int.ofNat (k + 1) := by
                  rw [Int.ofNat_eq_natCast, Int.ofNat_eq_natCast, Int.natCast_add]; rfl
                rw [hk1_int, show ({ frStep 2 l_step with next_stmt := (frStep 2 l_step).next_stmt + 1 } : StackFrame (BasicMem X86_64)) = frStep 3 l_step from rfl]
                iapply (live_wp_goto pc.env TermPost tid' (fun _ _ => iprop(False)) (callers' ++ [caller_fr']) (frStep 3 l_step) up' _ b_hdr)
                { exact hbbStep }; { rfl }; { rfl }
                inext
                iapply (show cfg_region_wp (GF := GF) pc.env TermPost tid' (fun _ _ => iprop(False))
                    { stack := (callers' ++ [caller_fr']) ++ [mkHdr l_step], state := .Enabled, unwind_payloads := up' } ⊢
                  cfg_region_wp pc.env TermPost tid' (fun _ _ => iprop(False))
                    { stack := (callers' ++ [caller_fr']) ++ [(frStep 3 l_step).jumpToBlock b_hdr], state := .Enabled, unwind_payloads := up' } from .rfl)
                ihave Hde' : [∗list] i ∈ List.range (k + 1), H_T.deinitPlace (elemPlace ptr elemSz i) $$ [Hde Hde_el]
                · rw [List.range_succ, BigSepL.bigSepL_append.to_eq, BigSepL.bigSepL_singleton.to_eq]; iframe Hde Hde_el
                iapply (ih (k + 1) true l_step hl_step hk_lt (by omega))
                iframe Ha1' Hpvec' Hpp'' Hpl Hpi' Hpc Hde' Hrem_elems Hi_al_r Hun_t_r Hinb_r Hdrop_r Hna''' Hpool''' Hwp_next Htok0' Hun0' Htoka1' Htok_p' Htok_l' Htok_i' Htok_c' Hdst'' Hcont''
            · inext; isplitl [Hun_u]; { iexact Hun_u }
              dsimp only [P_call, P_rest, elPlace]
              iframe Hdrop_live Hpp Hk_elem Hna'' Hpool'' Hwp_rem Ha1' Hpvec' Hp_len Hp_idx Hp_cmp Hde Hrem_elems Hi_al_p Hun_t Hinb_p HdropSpec_r Htok_u Htok0' Hun0' Htoka1' Htok_p' Htok_l' Htok_i' Htok_c' Hdst'' Hcont''
          · iintro %hf _; cases hf
      iapply (hloop xs.length 0 false locs_hdr hl4 (Nat.zero_le _) rfl)
      have hp_el0 : (elemPlace ptr elemSz 0).ptr = ptr := by
        rcases ptr with ⟨tp, m⟩; have hm := hhdr.2.2.2.2.2.1; dsimp only at hm; subst hm; simp [elemPlace, ThinPointer.widen]
      have hshift0 : ([∗list] i ↦ x_i ∈ xs, iprop(∃ v_i : LLBCVal, H_T.ownHiPlace γt (elemPlace ptr elemSz i) x_i v_i) : IProp GF) =
          ([∗list] i ↦ x_i ∈ xs, iprop(∃ v_i : LLBCVal, H_T.ownHiPlace γt (elemPlace ptr elemSz (0 + i)) x_i v_i)) := by
        apply BigSepL.bigSepL_eq; intro i x _; simp
      rw [hp_el0, List.range_zero, BigSepL.bigSepL_nil.to_eq, List.drop_zero, hshift0]
      isplitl [Ha1]; { iexact Ha1 }; isplitl [Hpvec]; { iexact Hpvec }; isplitl [Hp_ptr]; { iexact Hp_ptr }
      isplitl [Hp_len]; { rw [show u64Ty = .Int (IntType.usizeTy X86_64) from rfl]; iexact Hp_len }; isplitl [Hp_idx]; { iexact Hp_idx }; isplitl [Hp_cmp]; { iexact Hp_cmp }
      isplitr; { itrivial }; isplitl [Helems]; { iexact Helems }
      iframe Hi_al Hun_tail Hinb' HdropSpec Hna' Hpool' Hwp_drop Htok0 Hun0 Htoka1 Htok_p Htok_l Htok_i Htok_c Hdst' Hcont'
  ihave Henter := hlive_spec
  iunfold live_fn_spec at Henter; iunfold live_fn_wp at Henter
  iapply Henter $$ %tid %callers %caller_fr %nb %ub %caller_ret_ptr %st %up
    %callee_fr %ret_ptr %arg_ptrs %args %callee_ret_ty [] [Hown Hna Hwp Hpool] Hret Hargs Hdst [Hcont]
  · ipureintro; exact hp
  · isplitl [Hown Hna Hwp Hpool]
    · isplitr [Hpool]
      · isplitr [Hna]
        · isplitr; { ipureintro; exact hargs_eq }
          iframe Hown Hinb Hwp
        · iexact Hna
      · iexact Hpool
    · unfold lfn_spec lfn_wp live_fn_wp; iexact HdropSpec
  · iintro %rv %cth %hj ⟨⟨%hrv, Hhi', #Hi', Hψ⟩, Hna', Hp'⟩ Hpt
    iapply Hcont $$ %rv %cth [] [Hhi' Hψ Hna' Hp'] Hpt
    · ipureintro; exact hj
    · isplitr [Hp']
      · isplitr; { ipureintro; exact hrv }
        iframe Hna' Hhi' Hi' Hψ
      · iexact Hp'

/-- End-to-end CFG verification of `Vec::<T>::clear(&mut self)` with an explicit element-drop loop
    for ZST `T` (`hz : elemSz.bytesNat = 0`, where `cap = 0` can have `xs ≠ []` and
    `elemPlace ptr 0 k = ptr`), proving `vecClearLFnSpec` coupled to `vec_clear_itree H_T.dropItree xs`. -/
theorem lfn_spec_vecClear_zst (MSpecs : LLBCThreadId → MagicSpecs GF Eff)
    (TermPost : TerminationInfo → IProp GF)
    (H_T : HiTyRel X86_64 GF Eff pc) (elemSz : Size) (elemAl : Align)
    (vecSem : SemTyInterp X86_64 GF pc) (br : VecSemBridge pc vecSem)
    (h_own : ∀ γt p v', vecSem.ownPlace γt p v' ⊣⊢@{IProp GF} (vecSemTyInterp_x86_64 pc).ownPlace γt p v')
    (hZst : elemSz.bytesNat = 0 → VecZstShareSpec H_T) (hz : elemSz.bytesNat = 0)
    (callerPtrTy : PtrType) (vecPt : PointeeInfo)
    (hcaller : callerPtrTy = .Ref .Mutable vecPt) (hpt_lay : vecPt.layout = .Sized ⟨24⟩ ⟨3⟩)
    (p_vec : MrPlace) (xs : List H_T.HiTy) (v : LLBCVal) (Ψ : Unit × List H_T.HiTy → IProp GF)
    (hpv_pos : 0 < p_vec.ptr.thin_pointer.addr)
    (hpv_inb : SpecInt.inBounds (p_vec.ptr.thin_pointer.addr + 24) .Unsigned (Target.ptrSize X86_64) = true)
    (func dropElemFn : Function) (dropElemName : FnName) (dropElemPtr : ThinPointer (BasicProvenance Unit))
    (a1 t_ptr t_len t_idx t_cmp t_unit c_drop : LocalName)
    (b0 b_hdr b_body w_drop b_step b_exit : BbName)
    (w_stmts : List Statement) (uw_drop : Option BbName) (pre_stmts : List Statement)
    (hwf_fn : Function.Wf X86_64 func pc.env.prog) (hstart : func.start = b0)
    (hargs : func.args = [a1]) (hret : func.ret = ln 0) (ha1_lt : compare a1 (ln 2) = .lt) (hne01 : ln 0 ≠ a1)
    (ht_ge : ∀ t ∈ [t_ptr, t_len, t_idx, t_cmp, t_unit], compare (ln 2) t ≠ .gt)
    (ht_nodup : [ln 0, a1, t_ptr, t_len, t_idx, t_cmp, t_unit].Nodup)
    (hf0 : func.locals.get (ln 0) = some _root_.MiniRust.unitTy) (hfa1 : func.locals.get a1 = some (.Ptr callerPtrTy))
    (hf_ptr : func.locals.get t_ptr = some (.Ptr (.Raw .None))) (hf_len : func.locals.get t_len = some u64Ty)
    (hf_idx : func.locals.get t_idx = some u64Ty) (hf_cmp : func.locals.get t_cmp = some .Bool)
    (hf_unit : func.locals.get t_unit = some _root_.MiniRust.unitTy)
    (hbb0 : func.blocks.get b0 = some ⟨pre_stmts ++
      [.StorageLive t_ptr, .StorageLive t_len, .StorageLive t_idx, .StorageLive t_cmp,
       .Assign (.Local t_ptr) (.Load (.Field (.Deref (.Load (.Local a1)) (vecCanonTy X86_64)) 0)),
       .Assign (.Local t_len) (.Load (.Field (.Deref (.Load (.Local a1)) (vecCanonTy X86_64)) 2)),
       .Assign (.Field (.Deref (.Load (.Local a1)) (vecCanonTy X86_64)) 2) (.Constant (.Int 0) u64Ty),
       .Assign (.Local t_idx) (.Constant (.Int 0) u64Ty),
       .Assign (.Local t_cmp) (.Constant (.Bool false) .Bool)], .Goto b_hdr, .Regular⟩)
    (hpre : pre_stmts = [] ∨ pre_stmts = [.Validate (.Local a1) true])
    (hbbHdr : func.blocks.get b_hdr = some ⟨
      [.Assign (.Local t_cmp) (.BinOp (.Rel .Lt) (.Load (.Local t_idx)) (.Load (.Local t_len)))],
      .Switch (.UnOp (.Cast (.Transmute (.Int ⟨.Unsigned, Size.fromBytesConst 1⟩))) (.Load (.Local t_cmp)))
        ⟨[(0, b_exit)]⟩ b_body, .Regular⟩)
    (hbbBody : func.blocks.get b_body = some ⟨[.StorageLive t_unit],
      .Call (.Constant (.FnPointer dropElemName) (.Ptr .FnPtr)) func.calling_convention
        [.ByValue (.Load (.Local t_ptr))] (.Local t_unit) (some w_drop) uw_drop, .Regular⟩)
    (hbbW : func.blocks.get w_drop = some ⟨w_stmts, .Goto b_step, .Regular⟩)
    (hw : w_stmts = [] ∨ w_stmts = [.Validate (.Local t_unit) false])
    (hbbStep : func.blocks.get b_step = some ⟨
      [.StorageDead t_unit,
       .Assign (.Local t_ptr) (.BinOp (.PtrOffset false) (.Load (.Local t_ptr)) (.Constant (.Int elemSz.bytes) u64Ty)),
       .Assign (.Local t_idx) (.BinOp (.Int .Add) (.Load (.Local t_idx)) (.Constant (.Int 1) u64Ty))],
      .Goto b_hdr, .Regular⟩)
    (hbbExit : func.blocks.get b_exit = some ⟨
      [.StorageDead t_cmp, .StorageDead t_idx, .StorageDead t_len, .StorageDead t_ptr,
       .Assign (.Local (ln 0)) (.Tuple [] _root_.MiniRust.unitTy)], .Return, .Regular⟩)
    (hd_ptr : pc.env.fn_ptrs.get dropElemName = some dropElemPtr)
    (hd_from : (pc.env.fnFromPtr (.Ptr (dropElemPtr.widen none))).run = .ret (.ok dropElemFn))
    (hd_wf : Function.Wf X86_64 dropElemFn pc.env.prog) (hd_vsz : dropElemFn.localsValidSize X86_64 = true)
    (hd_conv : func.calling_convention = dropElemFn.calling_convention)
    (hd_ret : dropElemFn.locals.get dropElemFn.ret = some _root_.MiniRust.unitTy)
    (hd_args : dropElemFn.args = [c_drop]) (hd_a0 : dropElemFn.locals.get c_drop = some (.Ptr (.Raw .None))) :
    (∀ (γt : LLBCThreadId) (p_el : MrPlace) (x : H_T.HiTy) (Φ_el : Unit → IProp GF),
      lfn_spec pc TermPost dropElemFn
        { Pre := fun γt' args => iprop(⌜γt' = γt ∧ args = [(.Ptr p_el.ptr, .Ptr (.Raw .None))] ∧
            p_el.ptr.metadata = none ∧ p_el.aligned = true ∧
            0 < p_el.ptr.thin_pointer.addr ∧ elemAl.isAligned p_el.ptr.thin_pointer.addr = true ∧
            SpecInt.inBounds p_el.ptr.thin_pointer.addr .Unsigned (Target.ptrSize X86_64) = true⌝ ∗
            (∃ v_el mv_el, H_T.semInterp.concretizes v_el mv_el ∗
              H_T.semInterp.ownNoAddr γt v_el ∗ H_T.ownRel γt x v_el) ∗
            NaPool γt (↑unsyncN) ∗ wpWith (MSpecs γt) ⊤ TermPost (H_T.dropItree x) Φ_el)
          Post := fun _ rv => iprop(⌜rv = .Tuple []⌝ ∗ NaPool γt (↑unsyncN) ∗ Φ_el ()) }) ⊢@{IProp GF}
      lfn_spec pc TermPost func (vecClearLFnSpec MSpecs TermPost H_T elemSz elemAl vecSem br hZst callerPtrTy p_vec xs v Ψ) := by
  subst callerPtrTy
  have hel_bytes0 : elemSz.bytes = 0 := by cases elemSz; simp [Size.bytes, Size.bytesNat] at hz ⊢; exact hz
  have hz_b : (elemSz.bytesNat == 0) = true := beq_iff_eq.mpr hz
  iintro #HdropSpec
  unfold vecClearLFnSpec lfn_spec lfn_wp live_fn_wp; dsimp only
  imodintro
  iintro %γt %F %tid %callers %caller_fr %nb %ub %caller_ret_ptr %st %up
  iintro %callee_fr %ret_ptr %arg_ptrs %args %callee_ret_ty %hp ⟨⟨%⟨hargs_eq, hmeta_v, hal_v, _⟩, Hna, Hown, #Hinb, Hwp⟩, Hpool⟩ Hret Hargs Hdst Hcont
  have hwf0 : _root_.MiniRust.unitTy.Wf X86_64 pc.env.prog := (Function.wf_locals_get hwf_fn hf0).1
  have hwfa1 : (Ty.Ptr (.Ref .Mutable vecPt)).Wf X86_64 pc.env.prog := (Function.wf_locals_get hwf_fn hfa1).1
  have hwfp : (Ty.Ptr (.Raw .None)).Wf X86_64 pc.env.prog := (Function.wf_locals_get hwf_fn hf_ptr).1
  have hwfl : u64Ty.Wf X86_64 pc.env.prog := (Function.wf_locals_get hwf_fn hf_len).1
  have hwfb : Ty.Bool.Wf X86_64 pc.env.prog := (Function.wf_locals_get hwf_fn hf_cmp).1
  have hwf_vec : (vecCanonTy X86_64).Wf X86_64 pc.env.prog := vecCanonTy_wf pc.env.prog
  have hlay_ref : (Ty.Ptr (.Ref .Mutable vecPt)).layout? X86_64 = some (.Sized (Target.ptrSize X86_64) (Target.ptrAlign X86_64)) := by
    unfold Ty.layout?; rw [ite_eq_left (by simp [PtrType.metaKind, hpt_lay, LayoutStrategy.metaKind])]
  have hlay_raw : (Ty.Ptr (.Raw .None)).layout? X86_64 = some (.Sized (Target.ptrSize X86_64) (Target.ptrAlign X86_64)) := rfl
  have hsz_ptr : Target.validSize X86_64 (Target.ptrSize X86_64) = true := by decide
  have hsz_8 : Target.validSize X86_64 ⟨8⟩ = true := by decide
  have hsz_1 : Target.validSize X86_64 ⟨1⟩ = true := by decide
  have hsz_0 : Target.validSize X86_64 Size.ZERO = true := by decide
  have hne : ∀ (i j : Nat) (hi : i < 7) (hj : j < 7), i ≠ j →
      ([ln 0, a1, t_ptr, t_len, t_idx, t_cmp, t_unit][i]'hi) ≠
      ([ln 0, a1, t_ptr, t_len, t_idx, t_cmp, t_unit][j]'hj) :=
    fun i j hi hj hij => vec_nodup_get_ne ht_nodup i j hi hj hij
  have hown_conv : ∀ xs' v',
      (vecHiTyRelWithSem H_T elemSz elemAl vecSem br hZst).ownHiPlace γt p_vec xs' v' ⊣⊢@{IProp GF}
        (vecHiTyRel H_T elemSz elemAl hZst).ownHiPlace γt p_vec xs' v' := fun xs' v' => by
    unfold HiTyRel.ownHiPlace; dsimp only [vecHiTyRelWithSem, vecHiTyRel, mkNoSafePtrHiTyRel]
    isplit <;> iintro ⟨Hr, Hp⟩ <;> isplitl [Hr]
    · iexact Hr
    · iapply (h_own γt p_vec v').mp; iexact Hp
    · iexact Hr
    · iapply (h_own γt p_vec v').mpr; iexact Hp
  have hlive_spec : ⊢@{IProp GF} live_fn_spec pc.env TermPost func
      (fun a => iprop((((⌜a = [(.Ptr p_vec.ptr, .Ptr (.Ref .Mutable vecPt))]⌝ ∗
          (vecHiTyRelWithSem H_T elemSz elemAl vecSem br hZst).ownHiPlace γt p_vec xs v ∗
          live_place_inbounds X86_64 p_vec ⟨24⟩ ∗
          wpWith (MSpecs γt) ⊤ TermPost (vec_clear_itree H_T.dropItree xs) Ψ) ∗
          NaPool γt (↑unsyncN)) ∗ NaPool γt F) ∗
          (∀ (γt : LLBCThreadId) (p_el : MrPlace) (x : H_T.HiTy) (Φ_el : Unit → IProp GF),
            lfn_spec pc TermPost dropElemFn
              { Pre := fun γt' args => iprop(⌜γt' = γt ∧ args = [(.Ptr p_el.ptr, .Ptr (.Raw .None))] ∧
                  p_el.ptr.metadata = none ∧ p_el.aligned = true ∧
                  0 < p_el.ptr.thin_pointer.addr ∧ elemAl.isAligned p_el.ptr.thin_pointer.addr = true ∧
                  SpecInt.inBounds p_el.ptr.thin_pointer.addr .Unsigned (Target.ptrSize X86_64) = true⌝ ∗
                  (∃ v_el mv_el, H_T.semInterp.concretizes v_el mv_el ∗
                    H_T.semInterp.ownNoAddr γt v_el ∗ H_T.ownRel γt x v_el) ∗
                  NaPool γt (↑unsyncN) ∗ wpWith (MSpecs γt) ⊤ TermPost (H_T.dropItree x) Φ_el)
                Post := fun _ rv => iprop(⌜rv = .Tuple []⌝ ∗ NaPool γt (↑unsyncN) ∗ Φ_el ()) })))
      (fun rv => iprop((⌜rv = .Tuple []⌝ ∗
          (∃ v' : LLBCVal, (vecHiTyRelWithSem H_T elemSz elemAl vecSem br hZst).ownHiPlace γt p_vec [] v') ∗
          live_place_inbounds X86_64 p_vec ⟨24⟩ ∗ Ψ ((), [])) ∗ NaPool γt (↑unsyncN) ∗ NaPool γt F)) := by
    refine std_enter_fn_1 pc.env TermPost func (ln 2) a1 _root_.MiniRust.unitTy (.Ptr (.Ref .Mutable vecPt))
      Size.ZERO (Target.ptrSize X86_64) Align.ONE (Target.ptrAlign X86_64) _ _
      hargs (by rw [hret]; exact hf0) hfa1 (by rw [hret]; decide) ha1_lt (by rw [hret]; exact hne01)
      ty_layout_unit_X86_64 hlay_ref ?_
    intro tid' callers' caller_fr' nb' ub' caller_ret_ptr' up' fr_locals ret_ptr' pa1 id0 ida1 _ _ fr' hlive hprova0 hprovaa1 _ _ _ _
    iintro ⟨⟨⟨⟨⟨%ha1_eq, Hown', #Hinb', Hwp'⟩, Hna'⟩, Hpool'⟩, #HdropSpec⟩, Htok0, Hun0, Htoka1, Hpa1, Hdst', Hcont'⟩
    injection ha1_eq with ha1_hd; cases ha1_hd
    dsimp only [fr']; rw [hstart]; rw [hret] at hlive
    icases (hown_conv xs v).mp $$ Hown' with Hown'
    icases vecHiTyRel_ownHiPlace_split_rel H_T elemSz elemAl hZst γt p_vec xs v $$ Hown' with
      ⟨%ptr, %cap, %len, %⟨hex, hhdr, _, hptr_inb⟩, Hown_r, Hpvec⟩
    icases vec_live_place_pts_extract_aligned pc.env p_vec (.own 1) ptr cap len $$ Hpvec with ⟨%hpv_al, Hpvec⟩
    iapply (vec_opt_validate_ref_local TermPost func tid' callers' caller_fr' up' fr_locals nb' ub' caller_ret_ptr'
      b0 pre_stmts _ (.Goto b_hdr) a1 pa1 .Mutable vecPt hpt_lay (.own 1) p_vec (vecCanonMrVal ptr cap len)
      hbb0 hpre hfa1 hwfa1 (hlive.get (by live_mem)) hmeta_v)
    isplitl [Hpa1]; · iexact Hpa1
    isplitl [Hpvec]; · iexact Hpvec
    isplitr; · iexact Hinb'
    iintro Ha1 Hpvec _
    have hne_b0 : ∀ k : Nat, k < 9 → (Int.ofNat pre_stmts.length + Int.ofNat k == SpecList.len (pre_stmts ++
        ([.StorageLive t_ptr, .StorageLive t_len, .StorageLive t_idx, .StorageLive t_cmp,
          .Assign (.Local t_ptr) (.Load (.Field (.Deref (.Load (.Local a1)) (vecCanonTy X86_64)) 0)),
          .Assign (.Local t_len) (.Load (.Field (.Deref (.Load (.Local a1)) (vecCanonTy X86_64)) 2)),
          .Assign (.Field (.Deref (.Load (.Local a1)) (vecCanonTy X86_64)) 2) (.Constant (.Int 0) u64Ty),
          .Assign (.Local t_idx) (.Constant (.Int 0) u64Ty),
          .Assign (.Local t_cmp) (.Constant (.Bool false) .Bool)] : SpecList Statement))) = false := by
      intro k hk; simp only [SpecList.len, List.length_append, List.length_cons, List.length_nil, Int.ofNat_eq_natCast]; exact beq_false_of_ne (by omega)
    have hlen_b0 : ((Int.ofNat pre_stmts.length + Int.ofNat 9) == SpecList.len (pre_stmts ++
        ([.StorageLive t_ptr, .StorageLive t_len, .StorageLive t_idx, .StorageLive t_cmp,
          .Assign (.Local t_ptr) (.Load (.Field (.Deref (.Load (.Local a1)) (vecCanonTy X86_64)) 0)),
          .Assign (.Local t_len) (.Load (.Field (.Deref (.Load (.Local a1)) (vecCanonTy X86_64)) 2)),
          .Assign (.Field (.Deref (.Load (.Local a1)) (vecCanonTy X86_64)) 2) (.Constant (.Int 0) u64Ty),
          .Assign (.Local t_idx) (.Constant (.Int 0) u64Ty),
          .Assign (.Local t_cmp) (.Constant (.Bool false) .Bool)] : SpecList Statement))) = true := by
      simp only [SpecList.len, List.length_append, List.length_cons, List.length_nil, Int.ofNat_eq_natCast]; exact beq_iff_eq.mpr (by omega)
    have hst : ∀ k : Nat, Int.ofNat pre_stmts.length + Int.ofNat k + 1 = Int.ofNat pre_stmts.length + Int.ofNat (k + 1) := by
      intro k; simp only [Int.ofNat_eq_natCast]; omega
    let fr0 (k : Nat) (locs : SpecMap LocalName (ThinPointer (BasicProvenance Unit))) : StackFrame (BasicMem X86_64) :=
      { func := func, locals := locs, stack_pop_action := .BackToCaller (some nb') ub' caller_ret_ptr',
        next_block := b0, next_stmt := Int.ofNat pre_stmts.length + Int.ofNat k, extra := () }
    rw [show Int.ofNat pre_stmts.length = Int.ofNat pre_stmts.length + Int.ofNat 0 from (Int.add_zero _).symm]
    rw [show StackFrame.mk func fr_locals (.BackToCaller (some nb') ub' caller_ret_ptr') b0
        (Int.ofNat pre_stmts.length + Int.ofNat 0) () = fr0 0 fr_locals from rfl]
    have htp_ge := ht_ge t_ptr (by simp); have htl_ge := ht_ge t_len (by simp)
    have hti_ge := ht_ge t_idx (by simp); have htc_ge := ht_ge t_cmp (by simp); have htu_ge := ht_ge t_unit (by simp)
    iapply (live_wp_storageLive_fresh pc.env TermPost tid' (fun _ _ => iprop(False))
      (callers' ++ [caller_fr']) (fr0 0 fr_locals) up' _ t_ptr (.Ptr (.Raw .None)) (Target.ptrSize X86_64) (Target.ptrAlign X86_64))
    { exact hbb0 }; { exact hne_b0 0 (by omega) }; { dsimp only [fr0]; rw [vec_indexAtM_append_add]; rfl }
    { exact hf_ptr }; { exact hlay_raw }; { exact hlive.get_none (std_hasLocal_cons_ne (hne 0 2 (by decide) (by decide) (by decide)) (std_hasLocal_cons_ne (hne 1 2 (by decide) (by decide) (by decide)) (std_hasLocal_nil _))) }; { exact hsz_ptr }
    inext; iintro %id_p %addr_p %hb_p Htok_p Hun_p
    let pt_p : ThinPointer (BasicProvenance Unit) := { addr := addr_p, provenance := some (id_p, ()) }
    have hl1 := (hlive.insert_fresh (loc := t_ptr) pt_p htp_ge (std_hasLocal_cons_ne (hne 0 2 (by decide) (by decide) (by decide)) (std_hasLocal_cons_ne (hne 1 2 (by decide) (by decide) (by decide)) (std_hasLocal_nil _)))).2
    rw [show ({ fr0 0 fr_locals with locals := fr_locals.insertOnly t_ptr pt_p, next_stmt := (fr0 0 fr_locals).next_stmt + 1 } : StackFrame (BasicMem X86_64)) = fr0 1 (fr_locals.insertOnly t_ptr pt_p) by dsimp only [fr0]; rw [hst 0]]
    iapply (live_wp_storageLive_fresh pc.env TermPost tid' (fun _ _ => iprop(False))
      (callers' ++ [caller_fr']) _ up' _ t_len u64Ty ⟨8⟩ ⟨3⟩)
    { exact hbb0 }; { exact hne_b0 1 (by omega) }; { dsimp only [fr0]; rw [vec_indexAtM_append_add]; rfl }
    { exact hf_len }; { exact ty_layout_u64_X86_64 }; { exact hl1.get_none (std_hasLocal_cons_ne (hne 2 3 (by decide) (by decide) (by decide)) (std_hasLocal_cons_ne (hne 0 3 (by decide) (by decide) (by decide)) (std_hasLocal_cons_ne (hne 1 3 (by decide) (by decide) (by decide)) (std_hasLocal_nil _)))) }; { exact hsz_8 }
    inext; iintro %id_l %addr_l %hb_l Htok_l Hun_l
    let pt_l : ThinPointer (BasicProvenance Unit) := { addr := addr_l, provenance := some (id_l, ()) }
    have hl2 := (hl1.insert_fresh (loc := t_len) pt_l htl_ge (std_hasLocal_cons_ne (hne 2 3 (by decide) (by decide) (by decide)) (std_hasLocal_cons_ne (hne 0 3 (by decide) (by decide) (by decide)) (std_hasLocal_cons_ne (hne 1 3 (by decide) (by decide) (by decide)) (std_hasLocal_nil _))))).2
    rw [show ({ fr0 1 (fr_locals.insertOnly t_ptr pt_p) with locals := (fr_locals.insertOnly t_ptr pt_p).insertOnly t_len pt_l, next_stmt := (fr0 1 (fr_locals.insertOnly t_ptr pt_p)).next_stmt + 1 } : StackFrame (BasicMem X86_64)) = fr0 2 ((fr_locals.insertOnly t_ptr pt_p).insertOnly t_len pt_l) by dsimp only [fr0]; rw [hst 1]]
    iapply (live_wp_storageLive_fresh pc.env TermPost tid' (fun _ _ => iprop(False))
      (callers' ++ [caller_fr']) _ up' _ t_idx u64Ty ⟨8⟩ ⟨3⟩)
    { exact hbb0 }; { exact hne_b0 2 (by omega) }; { dsimp only [fr0]; rw [vec_indexAtM_append_add]; rfl }
    { exact hf_idx }; { exact ty_layout_u64_X86_64 }; { exact hl2.get_none (std_hasLocal_cons_ne (hne 3 4 (by decide) (by decide) (by decide)) (std_hasLocal_cons_ne (hne 2 4 (by decide) (by decide) (by decide)) (std_hasLocal_cons_ne (hne 0 4 (by decide) (by decide) (by decide)) (std_hasLocal_cons_ne (hne 1 4 (by decide) (by decide) (by decide)) (std_hasLocal_nil _))))) }; { exact hsz_8 }
    inext; iintro %id_i %addr_i %hb_i Htok_i Hun_i
    let pt_i : ThinPointer (BasicProvenance Unit) := { addr := addr_i, provenance := some (id_i, ()) }
    have hl3 := (hl2.insert_fresh (loc := t_idx) pt_i hti_ge (std_hasLocal_cons_ne (hne 3 4 (by decide) (by decide) (by decide)) (std_hasLocal_cons_ne (hne 2 4 (by decide) (by decide) (by decide)) (std_hasLocal_cons_ne (hne 0 4 (by decide) (by decide) (by decide)) (std_hasLocal_cons_ne (hne 1 4 (by decide) (by decide) (by decide)) (std_hasLocal_nil _)))))).2
    rw [show ({ fr0 2 ((fr_locals.insertOnly t_ptr pt_p).insertOnly t_len pt_l) with locals := ((fr_locals.insertOnly t_ptr pt_p).insertOnly t_len pt_l).insertOnly t_idx pt_i, next_stmt := (fr0 2 ((fr_locals.insertOnly t_ptr pt_p).insertOnly t_len pt_l)).next_stmt + 1 } : StackFrame (BasicMem X86_64)) = fr0 3 (((fr_locals.insertOnly t_ptr pt_p).insertOnly t_len pt_l).insertOnly t_idx pt_i) by dsimp only [fr0]; rw [hst 2]]
    iapply (live_wp_storageLive_fresh pc.env TermPost tid' (fun _ _ => iprop(False))
      (callers' ++ [caller_fr']) _ up' _ t_cmp .Bool ⟨1⟩ ⟨0⟩)
    { exact hbb0 }; { exact hne_b0 3 (by omega) }; { dsimp only [fr0]; rw [vec_indexAtM_append_add]; rfl }
    { exact hf_cmp }; { exact ty_layout_bool_X86_64 }; { exact hl3.get_none (std_hasLocal_cons_ne (hne 4 5 (by decide) (by decide) (by decide)) (std_hasLocal_cons_ne (hne 3 5 (by decide) (by decide) (by decide)) (std_hasLocal_cons_ne (hne 2 5 (by decide) (by decide) (by decide)) (std_hasLocal_cons_ne (hne 0 5 (by decide) (by decide) (by decide)) (std_hasLocal_cons_ne (hne 1 5 (by decide) (by decide) (by decide)) (std_hasLocal_nil _)))))) }; { exact hsz_1 }
    inext; iintro %id_c %addr_c %hb_c Htok_c Hun_c
    let pt_c : ThinPointer (BasicProvenance Unit) := { addr := addr_c, provenance := some (id_c, ()) }
    let locs_hdr := (((fr_locals.insertOnly t_ptr pt_p).insertOnly t_len pt_l).insertOnly t_idx pt_i).insertOnly t_cmp pt_c
    have hl4 : LiveLocals (ln 2) locs_hdr [(t_cmp, pt_c), (t_idx, pt_i), (t_len, pt_l), (t_ptr, pt_p), (ln 0, ret_ptr'), (a1, pa1)] :=
      (hl3.insert_fresh (loc := t_cmp) pt_c htc_ge (std_hasLocal_cons_ne (hne 4 5 (by decide) (by decide) (by decide)) (std_hasLocal_cons_ne (hne 3 5 (by decide) (by decide) (by decide)) (std_hasLocal_cons_ne (hne 2 5 (by decide) (by decide) (by decide)) (std_hasLocal_cons_ne (hne 0 5 (by decide) (by decide) (by decide)) (std_hasLocal_cons_ne (hne 1 5 (by decide) (by decide) (by decide)) (std_hasLocal_nil _))))))).2
    rw [show ({ fr0 3 (((fr_locals.insertOnly t_ptr pt_p).insertOnly t_len pt_l).insertOnly t_idx pt_i) with locals := locs_hdr, next_stmt := (fr0 3 (((fr_locals.insertOnly t_ptr pt_p).insertOnly t_len pt_l).insertOnly t_idx pt_i)).next_stmt + 1 } : StackFrame (BasicMem X86_64)) = fr0 4 locs_hdr by dsimp only [fr0]; rw [hst 3]]
    have hinbs_f := vecCanonTy_field_inbounds p_vec.ptr.thin_pointer hpv_pos hpv_inb
    have hp_vec_eq : ({ ptr := p_vec.ptr, aligned := true } : MrPlace) = p_vec := by
      rcases p_vec with ⟨p, a⟩; dsimp only at hal_v; subst hal_v; rfl
    have hsz_pt : pc.env.computeSize vecPt.layout p_vec.ptr.metadata = .ret ⟨24⟩ := by
      unfold GlobalEnv.computeSize LayoutStrategy.computeSizeAndAlign; rw [hpt_lay, hmeta_v]; rfl
    have hal_pt : pc.env.computeAlign vecPt.layout p_vec.ptr.metadata = .ret ⟨3⟩ := by
      unfold GlobalEnv.computeAlign LayoutStrategy.computeSizeAndAlign; rw [hpt_lay, hmeta_v]; rfl
    iapply (std_live_wp_assign_field_load_deref_local_uninit widePtrWf_X86_64 (dst := t_ptr) (r := a1)
      (ptr_ty := .Ref .Mutable vecPt) (pointee := vecPt)
      (sized_fields := [(Size.ZERO, Ty.Ptr (.Raw .None)), (Target.ptrSize X86_64, .Int (IntType.usizeTy X86_64)),
        ((Target.ptrSize X86_64).mulNat 2, .Int (IntType.usizeTy X86_64))])
      (headLay := ⟨(Target.ptrSize X86_64).mulNat 3, Target.ptrAlign X86_64, none⟩) (field := 0) (foff := Size.ZERO) (field_ty := .Ptr (.Raw .None))
      (totalSz := ⟨24⟩) (fieldSz := Target.ptrSize X86_64) (totalAl := ⟨3⟩) (fieldAl := Target.ptrAlign X86_64)
      (dq_r := .own 1) (dq_p := .own 1) (vals := [.Ptr ptr, .Int cap, .Int len]) (v_f := .Ptr ptr))
    { exact hbb0 }; { exact hne_b0 4 (by omega) }; { dsimp only [fr0]; rw [vec_indexAtM_append_add]; rfl }
    { exact hf_ptr }; { exact hl4.get (by live_mem) }; { exact hfa1 }; { exact hl4.get (by live_mem) }
    { exact hwfa1 }; { exact hwf_vec }; { exact hwfp }; { exact ty_hasNoSafePtrs_rawPtr .None }; { rfl }; { exact hmeta_v }
    { exact vecCanonTy_layout? }; { exact hsz_pt }; { exact hal_pt }; { exact hpv_al }; { rfl }; { rfl }; { exact hlay_raw }; { decide }; { decide }; { exact hinbs_f.1 }
    { exact vecCanonTy_field_aligned p_vec.ptr.thin_pointer hpv_al }
    inext; isplitl [Hun_p]; { iexact Hun_p }; isplitl [Ha1]; { iexact Ha1 }; isplitl [Hpvec]; { dsimp only [vecCanonMrVal, vecCanonTy]; rw [hp_vec_eq]; iexact Hpvec }; isplitr; { rw [hp_vec_eq]; iexact Hinb' }
    iintro Hp_ptr Ha1 Hpvec _
    rw [show ({ fr0 4 locs_hdr with next_stmt := (fr0 4 locs_hdr).next_stmt + 1 } : StackFrame (BasicMem X86_64)) = fr0 5 locs_hdr by dsimp only [fr0]; rw [hst 4]]
    iapply (std_live_wp_assign_field_load_deref_local_uninit widePtrWf_X86_64 (dst := t_len) (r := a1)
      (ptr_ty := .Ref .Mutable vecPt) (pointee := vecPt)
      (sized_fields := [(Size.ZERO, Ty.Ptr (.Raw .None)), (Target.ptrSize X86_64, .Int (IntType.usizeTy X86_64)),
        ((Target.ptrSize X86_64).mulNat 2, .Int (IntType.usizeTy X86_64))])
      (headLay := ⟨(Target.ptrSize X86_64).mulNat 3, Target.ptrAlign X86_64, none⟩) (field := 2) (foff := (Target.ptrSize X86_64).mulNat 2) (field_ty := .Int (IntType.usizeTy X86_64))
      (totalSz := ⟨24⟩) (fieldSz := ⟨8⟩) (totalAl := ⟨3⟩) (fieldAl := min ⟨3⟩ (Target.intMaxAlign X86_64))
      (dq_r := .own 1) (dq_p := .own 1) (vals := [.Ptr ptr, .Int cap, .Int len]) (v_f := .Int len))
    { exact hbb0 }; { exact hne_b0 5 (by omega) }; { dsimp only [fr0]; rw [vec_indexAtM_append_add]; rfl }
    { exact hf_len }; { exact hl4.get (by live_mem) }; { exact hfa1 }; { exact hl4.get (by live_mem) }
    { exact hwfa1 }; { exact hwf_vec }; { exact hwfl }; { exact ty_hasNoSafePtrs_u64 }; { rfl }; { exact hmeta_v }
    { exact vecCanonTy_layout? }; { exact hsz_pt }; { exact hal_pt }; { exact hpv_al }; { rfl }; { rfl }; { exact ty_layout_u64_X86_64 }; { decide }; { decide }; { exact hinbs_f.2.2 }
    { exact vecCanonTy_field_aligned p_vec.ptr.thin_pointer hpv_al }
    inext; isplitl [Hun_l]; { rw [show (.Int (IntType.usizeTy X86_64) : Ty) = u64Ty from rfl]; iexact Hun_l }
    isplitl [Ha1]; { iexact Ha1 }; isplitl [Hpvec]; { iexact Hpvec }; isplitr; { rw [hp_vec_eq]; iexact Hinb' }
    iintro Hp_len Ha1 Hpvec _
    rw [show ({ fr0 5 locs_hdr with next_stmt := (fr0 5 locs_hdr).next_stmt + 1 } : StackFrame (BasicMem X86_64)) = fr0 6 locs_hdr by dsimp only [fr0]; rw [hst 5]]
    iapply (vec_live_wp_assign_field2_zero TermPost tid' (fun _ _ => iprop(False)) (callers' ++ [caller_fr']) (fr0 6 locs_hdr) up' _
      (.Ref .Mutable vecPt) vecPt rfl hpt_lay a1 pa1 p_vec ptr cap len
      hbb0 (hne_b0 6 (by omega)) (by dsimp only [fr0]; rw [vec_indexAtM_append_add]; rfl) hfa1 (hl4.get (by live_mem)) hwfa1 hmeta_v hal_v hpv_pos hpv_inb hpv_al)
    inext; isplitl [Ha1]; { iexact Ha1 }
    isplitl [Hpvec]; { dsimp only [vecCanonMrVal, vecCanonTy]; rw [← hp_vec_eq]; iexact Hpvec }
    isplitr; { iexact Hinb' }
    iintro Ha1 Hpvec _
    rw [show ({ fr0 6 locs_hdr with next_stmt := (fr0 6 locs_hdr).next_stmt + 1 } : StackFrame (BasicMem X86_64)) = fr0 7 locs_hdr by dsimp only [fr0]; rw [hst 6]]
    have hrep0 : u64IntTy.canRepresent 0 = true := x86_64_usize_canRepresent_ofNat (by decide)
    iapply (live_wp_assign_const_int_uninit widePtrWf_X86_64)
    { exact hbb0 }; { exact hne_b0 7 (by omega) }; { dsimp only [fr0]; rw [vec_indexAtM_append_add]; rfl }; { exact hf_idx }; { exact hl4.get (by live_mem) }; { exact hwfl }; { exact hrep0 }
    inext; isplitl [Hun_i]; { iexact Hun_i }; iintro Hp_idx
    rw [show ({ fr0 7 locs_hdr with next_stmt := (fr0 7 locs_hdr).next_stmt + 1 } : StackFrame (BasicMem X86_64)) = fr0 8 locs_hdr by dsimp only [fr0]; rw [hst 7]]
    iapply (live_wp_assign_const_bool_uninit widePtrWf_X86_64)
    { exact hbb0 }; { exact hne_b0 8 (by omega) }; { dsimp only [fr0]; rw [vec_indexAtM_append_add]; rfl }; { exact hf_cmp }; { exact hl4.get (by live_mem) }; { exact hwfb }
    inext; isplitl [Hun_c]; { iexact Hun_c }; iintro Hp_cmp
    rw [show ({ fr0 8 locs_hdr with next_stmt := (fr0 8 locs_hdr).next_stmt + 1 } : StackFrame (BasicMem X86_64)) = fr0 9 locs_hdr by dsimp only [fr0]; rw [hst 8]]
    iapply (live_wp_goto pc.env TermPost tid' (fun _ _ => iprop(False)) (callers' ++ [caller_fr']) (fr0 9 locs_hdr) up' _ b_hdr)
    { exact hbb0 }; { exact hlen_b0 }; { rfl }
    inext
    let mkHdr (ls : SpecMap LocalName (ThinPointer (BasicProvenance Unit))) : StackFrame (BasicMem X86_64) :=
      { func := func, locals := ls, stack_pop_action := .BackToCaller (some nb') ub' caller_ret_ptr',
        next_block := b_hdr, next_stmt := 0, extra := () }
    rw [show (fr0 9 locs_hdr).jumpToBlock b_hdr = mkHdr locs_hdr from rfl]
    have hown_zst : vecOwnRel (GF := GF) H_T elemSz elemAl γt xs v =
        iprop(⌜VecHeaderPure X86_64 elemAl ptr cap len xs.length⌝ ∗ ⌜cap = 0⌝ ∗
          [∗list] x_i ∈ xs, iprop(∃ v_i mv_i,
            H_T.semInterp.concretizes v_i mv_i ∗ H_T.semInterp.ownNoAddr γt v_i ∗ H_T.ownRel γt x_i v_i)) := by
      unfold vecOwnRel; rw [hex]; dsimp only; simp only [hz_b, ↓reduceIte]
    rw [hown_zst]
    icases Hown_r with ⟨_, %hcap0, Helems⟩
    have hex_new : extractVecFields? (vecCanonLLBCVal ptr cap 0) = some (ptr, cap, 0) := rfl
    have hhdr0 : VecHeaderPure X86_64 elemAl ptr cap 0 0 :=
      ⟨rfl, hhdr.2.1, x86_64_usize_canRepresent_ofNat (by decide), hhdr.2.2.2.1, hhdr.2.2.2.2⟩
    have hown0 : ⊢@{IProp GF} vecOwnRel H_T elemSz elemAl γt [] (vecCanonLLBCVal ptr cap 0) := by
      unfold vecOwnRel; rw [hex_new]; dsimp only; simp only [hz_b, ↓reduceIte]
      isplitr; · ipureintro; exact hhdr0
      isplitr; · ipureintro; exact hcap0
      rw [BigSepL.bigSepL_nil.to_eq]; itrivial
    have hwp_unfold : wpWith (MSpecs γt) ⊤ TermPost (vec_clear_itree H_T.dropItree xs) Ψ ⊢@{IProp GF}
        wpWith (MSpecs γt) ⊤ TermPost (vec_drop_elems_itree H_T.dropItree xs)
          (fun () => wpWith (MSpecs γt) ⊤ TermPost (pure ((), [])) Ψ) := by
      unfold vec_clear_itree; rw [wpWith_bind_eq]
    ihave Hwp_drop := hwp_unfold $$ Hwp'
    have hloop : ∀ (rem k : Nat) (b_c : Bool) (ls : SpecMap LocalName (ThinPointer (BasicProvenance Unit))),
        LiveLocals (ln 2) ls [(t_cmp, pt_c), (t_idx, pt_i), (t_len, pt_l), (t_ptr, pt_p), (ln 0, ret_ptr'), (a1, pa1)] →
        k ≤ xs.length → xs.length - k = rem →
        live_place_pts X86_64 pc.env { ptr := pa1.widen none, aligned := true } (.own 1) (.Ptr p_vec.ptr) (.Ptr (.Ref .Mutable vecPt)) ∗
        live_place_pts X86_64 pc.env p_vec (.own 1) (vecCanonMrVal ptr cap 0) (vecCanonTy X86_64) ∗
        live_place_pts X86_64 pc.env { ptr := pt_p.widen none, aligned := true } (.own 1) (.Ptr ptr) (.Ptr (.Raw .None)) ∗
        live_place_pts X86_64 pc.env { ptr := pt_l.widen none, aligned := true } (.own 1) (.Int len) u64Ty ∗
        live_place_pts X86_64 pc.env { ptr := pt_i.widen none, aligned := true } (.own 1) (.Int (Int.ofNat k)) u64Ty ∗
        live_place_pts X86_64 pc.env { ptr := pt_c.widen none, aligned := true } (.own 1) (.Bool b_c) .Bool ∗
        ([∗list] x_i ∈ xs.drop k, iprop(∃ v_i mv_i,
          H_T.semInterp.concretizes v_i mv_i ∗ H_T.semInterp.ownNoAddr γt v_i ∗ H_T.ownRel γt x_i v_i)) ∗
        live_place_inbounds X86_64 p_vec ⟨24⟩ ∗
        (∀ (γt : LLBCThreadId) (p_el : MrPlace) (x : H_T.HiTy) (Φ_el : Unit → IProp GF),
          lfn_spec pc TermPost dropElemFn
            { Pre := fun γt' args => iprop(⌜γt' = γt ∧ args = [(.Ptr p_el.ptr, .Ptr (.Raw .None))] ∧
                p_el.ptr.metadata = none ∧ p_el.aligned = true ∧
                0 < p_el.ptr.thin_pointer.addr ∧ elemAl.isAligned p_el.ptr.thin_pointer.addr = true ∧
                SpecInt.inBounds p_el.ptr.thin_pointer.addr .Unsigned (Target.ptrSize X86_64) = true⌝ ∗
                (∃ v_el mv_el, H_T.semInterp.concretizes v_el mv_el ∗
                  H_T.semInterp.ownNoAddr γt v_el ∗ H_T.ownRel γt x v_el) ∗
                NaPool γt (↑unsyncN) ∗ wpWith (MSpecs γt) ⊤ TermPost (H_T.dropItree x) Φ_el)
              Post := fun _ rv => iprop(⌜rv = .Tuple []⌝ ∗ NaPool γt (↑unsyncN) ∗ Φ_el ()) }) ∗
        NaPool γt (↑unsyncN) ∗ NaPool γt F ∗
        wpWith (MSpecs γt) ⊤ TermPost (vec_drop_elems_itree H_T.dropItree (xs.drop k))
          (fun () => wpWith (MSpecs γt) ⊤ TermPost (pure ((), [])) Ψ) ∗
        stackSlotTok X86_64 id0 .Stack ret_ptr'.addr Size.ZERO Align.ONE ∗
        live_place_pts_uninit X86_64 pc.env { ptr := ret_ptr'.widen none, aligned := true } (.own 1) _root_.MiniRust.unitTy ∗
        stackSlotTok X86_64 ida1 .Stack pa1.addr (Target.ptrSize X86_64) (Target.ptrAlign X86_64) ∗
        stackSlotTok X86_64 id_p .Stack pt_p.addr (Target.ptrSize X86_64) (Target.ptrAlign X86_64) ∗
        stackSlotTok X86_64 id_l .Stack pt_l.addr ⟨8⟩ ⟨3⟩ ∗ stackSlotTok X86_64 id_i .Stack pt_i.addr ⟨8⟩ ⟨3⟩ ∗
        stackSlotTok X86_64 id_c .Stack pt_c.addr ⟨1⟩ ⟨0⟩ ∗
        live_place_pts_uninit X86_64 pc.env { ptr := caller_ret_ptr'.widen none, aligned := true } (.own 1) _root_.MiniRust.unitTy ∗
        (∀ ret_val caller_th',
          ⌜({ stack := callers' ++ [caller_fr'], state := .Enabled, unwind_payloads := up' } : Thread (BasicMem X86_64)).jumpToBlock nb' = .ret caller_th'⌝ -∗
          (⌜ret_val = .Tuple []⌝ ∗ (∃ v'' : LLBCVal, (vecHiTyRelWithSem H_T elemSz elemAl vecSem br hZst).ownHiPlace γt p_vec [] v'') ∗
            live_place_inbounds X86_64 p_vec ⟨24⟩ ∗ Ψ ((), [])) ∗ NaPool γt (↑unsyncN) ∗ NaPool γt F -∗
          live_place_pts X86_64 pc.env { ptr := caller_ret_ptr'.widen none, aligned := true } (.own 1) ret_val _root_.MiniRust.unitTy -∗
          threadWP pc.env TermPost tid' caller_th') ⊢
        cfg_region_wp pc.env TermPost tid' (fun _ _ => iprop(False))
          { stack := (callers' ++ [caller_fr']) ++ [mkHdr ls], state := .Enabled, unwind_payloads := up' } := by
      intro rem
      induction rem with
      | zero =>
        intro k b_c ls hls hk hrem
        have hk_eq : k = xs.length := by omega
        subst hk_eq; rw [List.drop_of_length_le (Nat.le_refl _)]
        iintro ⟨Ha1', Hpvec', Hpp, Hpl, Hpi, Hpc, _, #Hinb_p, _, Hna'', Hpool'', Hwp_rem, Htok0', Hun0', Htoka1', Htok_p', Htok_l', Htok_i', Htok_c', Hdst'', Hcont''⟩
        iapply cfg_region_wp_fupd
        have hwp_fin : wpWith (MSpecs γt) ⊤ TermPost (vec_drop_elems_itree H_T.dropItree ([] : List H_T.HiTy))
              (fun () => wpWith (MSpecs γt) ⊤ TermPost (pure ((), [])) Ψ) ⊢@{IProp GF} |={⊤}=> Ψ ((), []) := by
          unfold vec_drop_elems_itree; rw [wpWith_pure, wpWith_pure]; exact fupd_trans
        imod hwp_fin $$ Hwp_rem with Hψ; imodintro
        iapply (live_wp_assign_binop_rel_ll widePtrWf_X86_64 (it := u64IntTy))
        { exact hbbHdr }; { rfl }; { rfl }; { exact hf_cmp }; { exact hf_idx }; { exact hf_len }
        { exact hls.get (by live_mem) }; { exact hls.get (by live_mem) }; { exact hls.get (by live_mem) }; { exact hwfb }; { exact hwfl }; { decide }
        inext; isplitl [Hpc]; { iexact Hpc }; isplitl [Hpi]; { iexact Hpi }
        isplitl [Hpl]; { iexact Hpl }
        iintro Hp_cmp Hp_idx Hp_len
        rw [show evalIntRelBool .Lt (Int.ofNat xs.length) len = false from by rw [hhdr.1]; exact decide_eq_false (Int.lt_irrefl _)]
        rw [show ({ mkHdr ls with next_stmt := (mkHdr ls).next_stmt + 1 } : StackFrame (BasicMem X86_64)) = { mkHdr ls with next_stmt := 1 } from rfl]
        iapply (live_wp_switch_bool_transmute pc.env TermPost tid' (fun _ _ => iprop(False)) (callers' ++ [caller_fr'])
          { mkHdr ls with next_stmt := 1 } up' _ t_cmp ⟨[(0, b_exit)]⟩ b_body b_body b_exit pt_c (.own 1) false)
        { exact hbbHdr }; { rfl }; { rfl }; { rfl }; { rfl }; { exact hf_cmp }; { exact hls.get (by live_mem) }; { exact hwfb }
        inext; isplitl [Hp_cmp]; { iexact Hp_cmp }
        isplit
        · iintro %hf _; cases hf
        · iintro _ Hp_cmp
          let fr1 : StackFrame (BasicMem X86_64) := { mkHdr ls with next_stmt := 1 }
          rw [show fr1.jumpToBlock b_exit = { mkHdr ls with next_block := b_exit, next_stmt := 0 } from rfl]
          ihave Hhi_fin : (vecHiTyRelWithSem H_T elemSz elemAl vecSem br hZst).ownHiPlace γt p_vec [] (vecCanonLLBCVal ptr cap 0) $$ [Hpvec']
          · iapply (hown_conv [] (vecCanonLLBCVal ptr cap 0)).mpr
            iapply (vecHiTyRel_ownHiPlace_join_rel H_T elemSz elemAl hZst γt p_vec [] (vecCanonLLBCVal ptr cap 0) hex_new hhdr0 hptr_inb)
            isplitr [Hpvec']; · iapply hown0
            iexact Hpvec'
          let frEx (s : Nat) (lcur : SpecMap LocalName (ThinPointer (BasicProvenance Unit))) : StackFrame (BasicMem X86_64) :=
            { func := func, locals := lcur, stack_pop_action := .BackToCaller (some nb') ub' caller_ret_ptr', next_block := b_exit, next_stmt := Int.ofNat s, extra := () }
          rw [show ({ mkHdr ls with next_block := b_exit, next_stmt := 0 } : StackFrame (BasicMem X86_64)) = frEx 0 ls from rfl]
          obtain ⟨l_3, hr_c, hl_3⟩ := hls.remove htc_ge (by live_mem)
          rw [vec_clear_nodup_rem _ t_cmp pt_c (fun q hq he => by
            simp only [List.mem_cons] at hq
            rcases hq with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | hq
            · exact hne 4 5 (by decide) (by decide) (by decide) he
            · exact hne 3 5 (by decide) (by decide) (by decide) he
            · exact hne 2 5 (by decide) (by decide) (by decide) he
            · exact hne 0 5 (by decide) (by decide) (by decide) he
            · exact hne 1 5 (by decide) (by decide) (by decide) he
            · cases hq)] at hl_3
          iapply (live_wp_storageDead (loc := t_cmp) (locals' := l_3)); { exact hbbExit }; { rfl }; { rfl }; { exact hf_cmp }; { exact ty_layout_bool_X86_64 }; { exact hr_c }; { rfl }
          inext; isplitl [Htok_c']; { iexact Htok_c' }; isplitl [Hp_cmp]; { iexact Hp_cmp }
          rw [show ({ frEx 0 ls with locals := l_3, next_stmt := (frEx 0 ls).next_stmt + 1 } : StackFrame (BasicMem X86_64)) = frEx 1 l_3 from rfl]
          obtain ⟨l_2, hr_i, hl_2⟩ := hl_3.remove hti_ge (by live_mem)
          rw [vec_clear_nodup_rem _ t_idx pt_i (fun q hq he => by
            simp only [List.mem_cons] at hq
            rcases hq with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | hq
            · exact hne 3 4 (by decide) (by decide) (by decide) he
            · exact hne 2 4 (by decide) (by decide) (by decide) he
            · exact hne 0 4 (by decide) (by decide) (by decide) he
            · exact hne 1 4 (by decide) (by decide) (by decide) he
            · cases hq)] at hl_2
          iapply (live_wp_storageDead (loc := t_idx) (locals' := l_2)); { exact hbbExit }; { rfl }; { rfl }; { exact hf_idx }; { exact ty_layout_u64_X86_64 }; { exact hr_i }; { rfl }
          inext; isplitl [Htok_i']; { iexact Htok_i' }; isplitl [Hp_idx]; { iexact Hp_idx }
          rw [show ({ frEx 1 l_3 with locals := l_2, next_stmt := (frEx 1 l_3).next_stmt + 1 } : StackFrame (BasicMem X86_64)) = frEx 2 l_2 from rfl]
          obtain ⟨l_1, hr_l, hl_1⟩ := hl_2.remove htl_ge (by live_mem)
          rw [vec_clear_nodup_rem _ t_len pt_l (fun q hq he => by
            simp only [List.mem_cons] at hq
            rcases hq with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | hq
            · exact hne 2 3 (by decide) (by decide) (by decide) he
            · exact hne 0 3 (by decide) (by decide) (by decide) he
            · exact hne 1 3 (by decide) (by decide) (by decide) he
            · cases hq)] at hl_1
          iapply (live_wp_storageDead (loc := t_len) (locals' := l_1)); { exact hbbExit }; { rfl }; { rfl }; { exact hf_len }; { exact ty_layout_u64_X86_64 }; { exact hr_l }; { rfl }
          inext; isplitl [Htok_l']; { iexact Htok_l' }; isplitl [Hp_len]; { iexact Hp_len }
          rw [show ({ frEx 2 l_2 with locals := l_1, next_stmt := (frEx 2 l_2).next_stmt + 1 } : StackFrame (BasicMem X86_64)) = frEx 3 l_1 from rfl]
          obtain ⟨l_0, hr_p, hl_0⟩ := hl_1.remove htp_ge (by live_mem)
          rw [vec_clear_nodup_rem _ t_ptr pt_p (fun q hq he => by
            simp only [List.mem_cons] at hq
            rcases hq with ⟨rfl, _⟩ | ⟨rfl, _⟩ | hq
            · exact hne 0 2 (by decide) (by decide) (by decide) he
            · exact hne 1 2 (by decide) (by decide) (by decide) he
            · cases hq)] at hl_0
          iapply (live_wp_storageDead (loc := t_ptr) (locals' := l_0)); { exact hbbExit }; { rfl }; { rfl }; { exact hf_ptr }; { exact hlay_raw }; { exact hr_p }; { rfl }
          inext; isplitl [Htok_p']; { iexact Htok_p' }; isplitl [Hpp]; { iexact Hpp }
          rw [show ({ frEx 3 l_1 with locals := l_0, next_stmt := (frEx 3 l_1).next_stmt + 1 } : StackFrame (BasicMem X86_64)) = frEx 4 l_0 from rfl]
          iapply (live_wp_assign_unit_tuple_uninit widePtrWf_X86_64 pc.env TermPost tid' (fun _ _ => iprop(False))
            (callers' ++ [caller_fr']) (frEx 4 l_0) up' _ (ln 0) ret_ptr' hbbExit rfl rfl hf0 (hl_0.get (by live_mem)) hwf0)
          inext; isplitl [Hun0']; { iexact Hun0' }
          iintro Hp0
          rw [show ({ frEx 4 l_0 with next_stmt := (frEx 4 l_0).next_stmt + 1 } : StackFrame (BasicMem X86_64)) = frEx 5 l_0 from rfl]
          ihave Hslot_a1 : live_local_slot_res X86_64 pc.env func (a1, pa1) $$ [Htoka1' Ha1']
          · iapply (live_local_slot_res_of_pts pc.env func a1 pa1 ida1 (Target.ptrSize X86_64) (Target.ptrAlign X86_64) (.Ptr p_vec.ptr) (.Ptr (.Ref .Mutable vecPt)) hfa1 hlay_ref hprovaa1); iframe Htoka1' Ha1'
          iapply (live_wp_return_fn_live widePtrWf_X86_64 (ret_sz := Size.ZERO) (ret_al := Align.ONE) (rest := [(a1, pa1)])
            (Post := fun rv => iprop((⌜rv = .Tuple []⌝ ∗ (∃ v'' : LLBCVal, (vecHiTyRelWithSem H_T elemSz elemAl vecSem br hZst).ownHiPlace γt p_vec [] v'') ∗
              live_place_inbounds X86_64 p_vec ⟨24⟩ ∗ Ψ ((), [])) ∗ NaPool γt (↑unsyncN) ∗ NaPool γt F)))
          { exact hbbExit }; { rfl }; { rfl }; { rfl }; { rw [hret]; exact hf0 }; { rw [hret]; exact hl_0.get (by live_mem) }
          { rw [hret]; exact hl_0.perm_ret [(a1, pa1)] (by live_mem) (by rw [std_removeLocal_cons_eq, std_removeLocal_cons_ne hne01.symm, std_removeLocal_nil]) }
          { exact hprova0 }; { exact ty_layout_unit_X86_64 }; { exact hwf0 }; { exact ty_hasNoSafePtrs_unit }
          isplitl [Htok0']; { iexact Htok0' }; isplitl [Hp0]; { iexact Hp0 }; isplitl [Hdst'']; { iexact Hdst'' }; isplitl [Hcont'']; { iexact Hcont'' }
          isplitl [Hslot_a1]; · (unfold listSep; isplitl [Hslot_a1]; { iexact Hslot_a1 }; unfold listSep; itrivial)
          isplitl [Hhi_fin Hψ]
          · isplitr; { ipureintro; rfl }
            isplitl [Hhi_fin]; { iexists vecCanonLLBCVal ptr cap 0; iexact Hhi_fin }
            isplitr; { iexact Hinb_p }; iexact Hψ
          iframe Hna'' Hpool''
      | succ rem' ih =>
        intro k b_c ls hls hk hrem
        have hk_lt : k < xs.length := by omega
        rw [List.drop_eq_getElem_cons hk_lt, BigSepL.bigSepL_cons.to_eq]
        iintro ⟨Ha1', Hpvec', Hpp, Hpl, Hpi, Hpc, ⟨⟨%v_k, %mv_k, #Hck, Hnak, Hown_k⟩, Hrem_elems⟩, #Hinb_p, #HdropSpec_r, Hna'', Hpool'', Hwp_rem, Htok0', Hun0', Htoka1', Htok_p', Htok_l', Htok_i', Htok_c', Hdst'', Hcont''⟩
        have hdrop_itree_eq : vec_drop_elems_itree H_T.dropItree (xs[k]'hk_lt :: xs.drop (k + 1)) =
            (do H_T.dropItree (xs[k]'hk_lt); vec_drop_elems_itree H_T.dropItree (xs.drop (k + 1))) := rfl
        rw [hdrop_itree_eq, wpWith_bind_eq]
        iapply (live_wp_assign_binop_rel_ll widePtrWf_X86_64 (it := u64IntTy))
        { exact hbbHdr }; { rfl }; { rfl }; { exact hf_cmp }; { exact hf_idx }; { exact hf_len }
        { exact hls.get (by live_mem) }; { exact hls.get (by live_mem) }; { exact hls.get (by live_mem) }; { exact hwfb }; { exact hwfl }; { decide }
        inext; isplitl [Hpc]; { iexact Hpc }; isplitl [Hpi]; { iexact Hpi }
        isplitl [Hpl]; { iexact Hpl }
        iintro Hp_cmp Hp_idx Hp_len
        rw [show evalIntRelBool .Lt (Int.ofNat k) len = true from by rw [hhdr.1]; exact decide_eq_true (Int.ofNat_lt.mpr hk_lt)]
        rw [show ({ mkHdr ls with next_stmt := (mkHdr ls).next_stmt + 1 } : StackFrame (BasicMem X86_64)) = { mkHdr ls with next_stmt := 1 } from rfl]
        iapply (live_wp_switch_bool_transmute pc.env TermPost tid' (fun _ _ => iprop(False)) (callers' ++ [caller_fr'])
          { mkHdr ls with next_stmt := 1 } up' _ t_cmp ⟨[(0, b_exit)]⟩ b_body b_body b_exit pt_c (.own 1) true)
        { exact hbbHdr }; { rfl }; { rfl }; { rfl }; { rfl }; { exact hf_cmp }; { exact hls.get (by live_mem) }; { exact hwfb }
        inext; isplitl [Hp_cmp]; { iexact Hp_cmp }
        isplit
        · iintro _ Hp_cmp
          let fr1 : StackFrame (BasicMem X86_64) := { mkHdr ls with next_stmt := 1 }
          rw [show fr1.jumpToBlock b_body = { mkHdr ls with next_block := b_body, next_stmt := 0 } from rfl]
          let frBody : StackFrame (BasicMem X86_64) := { mkHdr ls with next_block := b_body, next_stmt := 0 }
          iapply (live_wp_storageLive_fresh pc.env TermPost tid' (fun _ _ => iprop(False))
            (callers' ++ [caller_fr']) frBody up' _ t_unit _root_.MiniRust.unitTy Size.ZERO Align.ONE)
          { exact hbbBody }; { rfl }; { rfl }; { exact hf_unit }; { exact ty_layout_unit_X86_64 }
          { exact hls.get_none (std_hasLocal_cons_ne (hne 5 6 (by decide) (by decide) (by decide)) (std_hasLocal_cons_ne (hne 4 6 (by decide) (by decide) (by decide)) (std_hasLocal_cons_ne (hne 3 6 (by decide) (by decide) (by decide)) (std_hasLocal_cons_ne (hne 2 6 (by decide) (by decide) (by decide)) (std_hasLocal_cons_ne (hne 0 6 (by decide) (by decide) (by decide)) (std_hasLocal_cons_ne (hne 1 6 (by decide) (by decide) (by decide)) (std_hasLocal_nil _))))))) }; { exact hsz_0 }
          inext; iintro %id_u %addr_u %hb_u Htok_u Hun_u
          let pt_u : ThinPointer (BasicProvenance Unit) := { addr := addr_u, provenance := some (id_u, ()) }
          let locs_body := ls.insertOnly t_unit pt_u
          have hl_body := (hls.insert_fresh (loc := t_unit) pt_u htu_ge (std_hasLocal_cons_ne (hne 5 6 (by decide) (by decide) (by decide)) (std_hasLocal_cons_ne (hne 4 6 (by decide) (by decide) (by decide)) (std_hasLocal_cons_ne (hne 3 6 (by decide) (by decide) (by decide)) (std_hasLocal_cons_ne (hne 2 6 (by decide) (by decide) (by decide)) (std_hasLocal_cons_ne (hne 0 6 (by decide) (by decide) (by decide)) (std_hasLocal_cons_ne (hne 1 6 (by decide) (by decide) (by decide)) (std_hasLocal_nil _)))))))).2
          rw [show ({ frBody with locals := locs_body, next_stmt := frBody.next_stmt + 1 } : StackFrame (BasicMem X86_64)) = { frBody with locals := locs_body, next_stmt := 1 } from rfl]
          let elPlace : MrPlace := { ptr := ptr, aligned := true }
          let Φ_el : Unit → IProp GF := fun () => wpWith (MSpecs γt) ⊤ TermPost (vec_drop_elems_itree H_T.dropItree (xs.drop (k + 1))) (fun () => wpWith (MSpecs γt) ⊤ TermPost (pure ((), [])) Ψ)
          let dropSpec : LFnSpec GF :=
            { Pre := fun γt' args => iprop(⌜γt' = γt ∧ args = [(.Ptr elPlace.ptr, .Ptr (.Raw .None))] ∧
                elPlace.ptr.metadata = none ∧ elPlace.aligned = true ∧
                0 < elPlace.ptr.thin_pointer.addr ∧ elemAl.isAligned elPlace.ptr.thin_pointer.addr = true ∧
                SpecInt.inBounds elPlace.ptr.thin_pointer.addr .Unsigned (Target.ptrSize X86_64) = true⌝ ∗
                (∃ v_el mv_el, H_T.semInterp.concretizes v_el mv_el ∗
                  H_T.semInterp.ownNoAddr γt v_el ∗ H_T.ownRel γt (xs[k]'hk_lt) v_el) ∗
                NaPool γt (↑unsyncN) ∗ wpWith (MSpecs γt) ⊤ TermPost (H_T.dropItree (xs[k]'hk_lt)) Φ_el)
              Post := fun _ rv => iprop(⌜rv = .Tuple []⌝ ∗ NaPool γt (↑unsyncN) ∗ Φ_el ()) }
          ihave #Hdrop_live : live_fn_spec pc.env TermPost dropElemFn
              (fun a => iprop((⌜a = [(.Ptr elPlace.ptr, .Ptr (.Raw .None))]⌝ ∗
                (∃ v_el mv_el, H_T.semInterp.concretizes v_el mv_el ∗
                  H_T.semInterp.ownNoAddr γt v_el ∗ H_T.ownRel γt (xs[k]'hk_lt) v_el) ∗
                NaPool γt (↑unsyncN) ∗ wpWith (MSpecs γt) ⊤ TermPost (H_T.dropItree (xs[k]'hk_lt)) Φ_el) ∗ NaPool γt F))
              (fun rv => iprop((⌜rv = .Tuple []⌝ ∗ NaPool γt (↑unsyncN) ∗ Φ_el ()) ∗ NaPool γt F)) $$ []
          · iapply (lfn_spec_to_live_fn_spec_frame (pc := pc) TermPost dropElemFn dropSpec γt F
              (fun a => iprop(⌜a = [(.Ptr elPlace.ptr, .Ptr (.Raw .None))]⌝ ∗
                (∃ v_el mv_el, H_T.semInterp.concretizes v_el mv_el ∗
                  H_T.semInterp.ownNoAddr γt v_el ∗ H_T.ownRel γt (xs[k]'hk_lt) v_el) ∗
                NaPool γt (↑unsyncN) ∗ wpWith (MSpecs γt) ⊤ TermPost (H_T.dropItree (xs[k]'hk_lt)) Φ_el))
              (fun rv => iprop(⌜rv = .Tuple []⌝ ∗ NaPool γt (↑unsyncN) ∗ Φ_el ()))
              (fun _ => by
                iintro ⟨%ha, H⟩; isplitr
                · ipureintro; exact ⟨rfl, ha, hhdr.2.2.2.2.2.1, rfl, hhdr.2.2.2.2.1, hhdr.2.2.2.2.2.2.2, hptr_inb⟩
                · iexact H) (fun _ => .rfl))
            iapply HdropSpec_r $$ %γt %elPlace %(xs[k]'hk_lt) %Φ_el
          have habi_raw : checkAbiCompatibility (.Ptr (.Raw .None)) (.Ptr (.Raw .None)) = .ret true := by rw [checkAbiCompatibility.eq_def]; rfl
          let P_rest : IProp GF := iprop(
            live_place_pts X86_64 pc.env { ptr := pa1.widen none, aligned := true } (.own 1) (.Ptr p_vec.ptr) (.Ptr (.Ref .Mutable vecPt)) ∗
            live_place_pts X86_64 pc.env p_vec (.own 1) (vecCanonMrVal ptr cap 0) (vecCanonTy X86_64) ∗
            live_place_pts X86_64 pc.env { ptr := pt_l.widen none, aligned := true } (.own 1) (.Int len) u64Ty ∗
            live_place_pts X86_64 pc.env { ptr := pt_i.widen none, aligned := true } (.own 1) (.Int (Int.ofNat k)) u64Ty ∗
            live_place_pts X86_64 pc.env { ptr := pt_c.widen none, aligned := true } (.own 1) (.Bool true) .Bool ∗
            ([∗list] x_i ∈ xs.drop (k + 1), iprop(∃ v_i mv_i,
              H_T.semInterp.concretizes v_i mv_i ∗ H_T.semInterp.ownNoAddr γt v_i ∗ H_T.ownRel γt x_i v_i)) ∗
            live_place_inbounds X86_64 p_vec ⟨24⟩ ∗
            (∀ (γt : LLBCThreadId) (p_el : MrPlace) (x : H_T.HiTy) (Φ_el : Unit → IProp GF),
              lfn_spec pc TermPost dropElemFn
                { Pre := fun γt' args => iprop(⌜γt' = γt ∧ args = [(.Ptr p_el.ptr, .Ptr (.Raw .None))] ∧
                    p_el.ptr.metadata = none ∧ p_el.aligned = true ∧
                    0 < p_el.ptr.thin_pointer.addr ∧ elemAl.isAligned p_el.ptr.thin_pointer.addr = true ∧
                    SpecInt.inBounds p_el.ptr.thin_pointer.addr .Unsigned (Target.ptrSize X86_64) = true⌝ ∗
                    (∃ v_el mv_el, H_T.semInterp.concretizes v_el mv_el ∗
                      H_T.semInterp.ownNoAddr γt v_el ∗ H_T.ownRel γt x v_el) ∗
                    NaPool γt (↑unsyncN) ∗ wpWith (MSpecs γt) ⊤ TermPost (H_T.dropItree x) Φ_el)
                  Post := fun _ rv => iprop(⌜rv = .Tuple []⌝ ∗ NaPool γt (↑unsyncN) ∗ Φ_el ()) }) ∗
            stackSlotTok X86_64 id_u .Stack addr_u Size.ZERO Align.ONE ∗
            stackSlotTok X86_64 id0 .Stack ret_ptr'.addr Size.ZERO Align.ONE ∗
            live_place_pts_uninit X86_64 pc.env { ptr := ret_ptr'.widen none, aligned := true } (.own 1) _root_.MiniRust.unitTy ∗
            stackSlotTok X86_64 ida1 .Stack pa1.addr (Target.ptrSize X86_64) (Target.ptrAlign X86_64) ∗
            stackSlotTok X86_64 id_p .Stack pt_p.addr (Target.ptrSize X86_64) (Target.ptrAlign X86_64) ∗
            stackSlotTok X86_64 id_l .Stack pt_l.addr ⟨8⟩ ⟨3⟩ ∗ stackSlotTok X86_64 id_i .Stack pt_i.addr ⟨8⟩ ⟨3⟩ ∗
            stackSlotTok X86_64 id_c .Stack pt_c.addr ⟨1⟩ ⟨0⟩ ∗
            live_place_pts_uninit X86_64 pc.env { ptr := caller_ret_ptr'.widen none, aligned := true } (.own 1) _root_.MiniRust.unitTy ∗
            (∀ ret_val caller_th',
              ⌜({ stack := callers' ++ [caller_fr'], state := .Enabled, unwind_payloads := up' } : Thread (BasicMem X86_64)).jumpToBlock nb' = .ret caller_th'⌝ -∗
              (⌜ret_val = .Tuple []⌝ ∗ (∃ v'' : LLBCVal, (vecHiTyRelWithSem H_T elemSz elemAl vecSem br hZst).ownHiPlace γt p_vec [] v'') ∗
                live_place_inbounds X86_64 p_vec ⟨24⟩ ∗ Ψ ((), [])) ∗ NaPool γt (↑unsyncN) ∗ NaPool γt F -∗
              live_place_pts X86_64 pc.env { ptr := caller_ret_ptr'.widen none, aligned := true } (.own 1) ret_val _root_.MiniRust.unitTy -∗
              threadWP pc.env TermPost tid' caller_th'))
          let P_call : IProp GF := iprop(
            live_fn_spec pc.env TermPost dropElemFn
              (fun a => iprop((⌜a = [(.Ptr elPlace.ptr, .Ptr (.Raw .None))]⌝ ∗
                (∃ v_el mv_el, H_T.semInterp.concretizes v_el mv_el ∗
                  H_T.semInterp.ownNoAddr γt v_el ∗ H_T.ownRel γt (xs[k]'hk_lt) v_el) ∗
                NaPool γt (↑unsyncN) ∗ wpWith (MSpecs γt) ⊤ TermPost (H_T.dropItree (xs[k]'hk_lt)) Φ_el) ∗ NaPool γt F))
              (fun rv => iprop((⌜rv = .Tuple []⌝ ∗ NaPool γt (↑unsyncN) ∗ Φ_el ()) ∗ NaPool γt F)) ∗
            live_place_pts X86_64 pc.env { ptr := pt_p.widen none, aligned := true } (.own 1) (.Ptr elPlace.ptr) (.Ptr (.Raw .None)) ∗
            H_T.semInterp.concretizes v_k mv_k ∗ H_T.semInterp.ownNoAddr γt v_k ∗ H_T.ownRel γt (xs[k]'hk_lt) v_k ∗
            NaPool γt (↑unsyncN) ∗ NaPool γt F ∗
            wpWith (MSpecs γt) ⊤ TermPost (H_T.dropItree (xs[k]'hk_lt)) Φ_el ∗
            P_rest)
          iapply (live_wp_call_live widePtrWf_X86_64 pc.env TermPost tid' (fun _ _ => iprop(False))
            (callers' ++ [caller_fr']) { frBody with locals := locs_body, next_stmt := 1 } up' _
            dropElemName (.Ptr .FnPtr) func.calling_convention [.ByValue (.Load (.Local t_ptr))] t_unit w_drop uw_drop
            dropElemFn dropElemPtr pt_u _root_.MiniRust.unitTy _root_.MiniRust.unitTy
            (fun a => iprop((⌜a = [(.Ptr elPlace.ptr, .Ptr (.Raw .None))]⌝ ∗
              (∃ v_el mv_el, H_T.semInterp.concretizes v_el mv_el ∗
                H_T.semInterp.ownNoAddr γt v_el ∗ H_T.ownRel γt (xs[k]'hk_lt) v_el) ∗
              NaPool γt (↑unsyncN) ∗ wpWith (MSpecs γt) ⊤ TermPost (H_T.dropItree (xs[k]'hk_lt)) Φ_el) ∗ NaPool γt F))
            (fun rv => iprop((⌜rv = .Tuple []⌝ ∗ NaPool γt (↑unsyncN) ∗ Φ_el ()) ∗ NaPool γt F))
            hbbBody rfl rfl hf_unit (hl_body.get (by live_mem))
            hd_ptr hd_from hd_wf hd_vsz hd_conv hd_ret rfl checkAbiCompatibility_unit P_call)
          · unfold evalArgsWP
            apply (iwp_evalArgumentLang_byValue (threadWP pc.env TermPost) _root_.MiniRust.Iris.NoErrPost tid')
            iintro ⟨#Hdrop_live_g, Hpp, #Hck', Hnak', Hown_k', Hna'', Hpool'', Hwp_rem, Hrest⟩
            ihave Hld_p := iwp_evalValue_load_local_noSafePtrs_live (threadWP pc.env TermPost) _root_.MiniRust.Iris.NoErrPost tid'
              { stack := (callers' ++ [caller_fr']) ++ [{ frBody with locals := locs_body, next_stmt := 1 }], state := .Enabled, unwind_payloads := up' }
              pc.env { frBody with locals := locs_body, next_stmt := 1 } t_ptr (.Ptr (.Raw .None)) pt_p (.own 1) (.Ptr elPlace.ptr)
              (Thread.curFrame_append_singleton (callers' ++ [caller_fr']) { frBody with locals := locs_body, next_stmt := 1 } .Enabled up')
              hf_ptr (hl_body.get (by live_mem)) hwfp (ty_hasNoSafePtrs_rawPtr .None) $$ Hpp
            iapply IrisITree.wpi_wand $$ Hld_p; iintro %rp ⟨%hrp, Hpp'⟩; subst hrp; dsimp only; unfold evalArgsWP
            iexists (callers' ++ [caller_fr']), { frBody with locals := locs_body, next_stmt := 1 }, up'
            isplitr
            · ipureintro; refine ⟨by simp [hd_args], ?_, rfl⟩
              intro loc cval cty hmem; rw [hd_args] at hmem; simp at hmem; rcases hmem with ⟨rfl, rfl, rfl⟩; exact ⟨_, hd_a0, habi_raw, hwfp⟩
            isplitr
            · unfold listSep; isplitr
              · unfold val_valid ptr_valid PtrType.metaKind PtrType.safePointee
                dsimp only [elPlace]; rw [hhdr.2.2.2.2.2.1]; ipureintro; exact ⟨hptr_inb, trivial, trivial⟩
              · unfold listSep; itrivial
            isplitr; · iexact Hdrop_live_g
            isplitl [Hnak' Hown_k' Hna'' Hwp_rem Hpool'']
            · isplitr [Hpool'']
              · isplitr; { ipureintro; rfl }
                isplitl [Hnak' Hown_k']; { iexists v_k, mv_k; isplitr; { iexact Hck' }; iframe Hnak' Hown_k' }
                iframe Hna'' Hwp_rem
              · iexact Hpool''
            · iintro %rv ⟨⟨%hrv, Hna''', Hwp_next⟩, Hpool'''⟩ Hp_u
              subst hrv; dsimp only [StackFrame.jumpToBlock]
              icases Hrest with ⟨Ha1', Hpvec', Hpl, Hpi, Hpc, Hrem_elems, #Hinb_r, #Hdrop_r, Htok_u, Htok0', Hun0', Htoka1', Htok_p', Htok_l', Htok_i', Htok_c', Hdst'', Hcont''⟩
              std_opt_val_goto widePtrWf_X86_64 hl_body hwf0 Hp_u ty_hasNoSafePtrs_unit at hbbW, hf_unit, hw
              let frStep (s : Nat) (lcur : SpecMap LocalName (ThinPointer (BasicProvenance Unit))) : StackFrame (BasicMem X86_64) :=
                { func := func, locals := lcur, stack_pop_action := .BackToCaller (some nb') ub' caller_ret_ptr', next_block := b_step, next_stmt := Int.ofNat s, extra := () }
              obtain ⟨l_step, hr_u, hl_step⟩ := hl_body.remove htu_ge (by live_mem)
              rw [vec_clear_nodup_rem _ t_unit pt_u (fun q hq he => by
                simp only [List.mem_cons] at hq
                rcases hq with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | hq
                · exact hne 5 6 (by decide) (by decide) (by decide) he
                · exact hne 4 6 (by decide) (by decide) (by decide) he
                · exact hne 3 6 (by decide) (by decide) (by decide) he
                · exact hne 2 6 (by decide) (by decide) (by decide) he
                · exact hne 0 6 (by decide) (by decide) (by decide) he
                · exact hne 1 6 (by decide) (by decide) (by decide) he
                · cases hq)] at hl_step
              iapply (live_wp_storageDead (fr := frStep 0 locs_body) (loc := t_unit) (locals' := l_step)); { exact hbbStep }; { rfl }; { rfl }; { exact hf_unit }; { exact ty_layout_unit_X86_64 }; { exact hr_u }; { rfl }
              inext; isplitl [Htok_u]; { iapply (show stackSlotTok (GF := GF) X86_64 id_u .Stack addr_u Size.ZERO Align.ONE ⊢ stackSlotTok X86_64 id_u .Stack pt_u.addr ⟨0⟩ ⟨0⟩ from .rfl); iexact Htok_u }; isplitl [Hp_u]; { iexact Hp_u }
              rw [show ({ frStep 0 locs_body with locals := l_step, next_stmt := (frStep 0 locs_body).next_stmt + 1 } : StackFrame (BasicMem X86_64)) = frStep 1 l_step from rfl]
              have hnext_eq : ({ addr := ptr.thin_pointer.addr + elemSz.bytes, provenance := ptr.thin_pointer.provenance } : ThinPointer (BasicProvenance Unit)).widen none = ptr := by
                rcases ptr with ⟨tp, m⟩; have hm := hhdr.2.2.2.2.2.1; dsimp only at hm; subst hm
                simp [ThinPointer.widen, hel_bytes0]
              have hinb_next : SpecInt.inBounds (ptr.thin_pointer.addr + elemSz.bytes) .Unsigned (Target.ptrSize X86_64) = true := by
                rw [hel_bytes0, Int.add_zero]; exact hptr_inb
              iapply (vec_live_wp_assign_ptrOffset_local TermPost tid' (fun _ _ => iprop(False))
                (callers' ++ [caller_fr']) (frStep 1 l_step) up' _ t_ptr pt_p ptr.thin_pointer elemSz.bytes hbbStep rfl rfl hf_ptr (hl_step.get (by live_mem)) hwfp hinb_next)
              inext; isplitl [Hpp']; { iapply (show live_place_pts (GF := GF) X86_64 pc.env { ptr := pt_p.widen none, aligned := true } (.own 1) (.Ptr ptr) (.Ptr (.Raw .None)) ⊢ live_place_pts X86_64 pc.env { ptr := pt_p.widen none, aligned := true } (.own 1) (.Ptr (ptr.thin_pointer.widen none)) (.Ptr (.Raw .None)) from by rcases ptr with ⟨tp, m⟩; have hm := hhdr.2.2.2.2.2.1; dsimp only at hm; subst hm; exact .rfl); iexact Hpp' }
              iintro Hpp''; rw [hnext_eq]
              rw [show ({ frStep 1 l_step with next_stmt := (frStep 1 l_step).next_stmt + 1 } : StackFrame (BasicMem X86_64)) = frStep 2 l_step from rfl]
              have hk1_lt : k + 1 < 2^64 := by
                have hrep_len := hhdr.2.2.1; rw [hhdr.1] at hrep_len
                have hlt_len : xs.length < 2^64 := (x86_64_usize_canRepresent_toNat_lt hrep_len).2
                omega
              have hrep_k1 : u64IntTy.canRepresent (Int.ofNat k + 1) = true := by
                have hk1_int : Int.ofNat k + 1 = Int.ofNat (k + 1) := by
                  rw [Int.ofNat_eq_natCast, Int.ofNat_eq_natCast, Int.natCast_add]; rfl
                rw [hk1_int]; exact x86_64_usize_canRepresent_ofNat hk1_lt
              iapply (vec_live_wp_assign_add1_local_u64 TermPost tid' (fun _ _ => iprop(False))
                (callers' ++ [caller_fr']) (frStep 2 l_step) up' _ t_idx pt_i (Int.ofNat k) hbbStep rfl rfl hf_idx (hl_step.get (by live_mem)) hwfl hrep_k1)
              inext; isplitl [Hpi]; { iexact Hpi }
              iintro Hpi'
              have hk1_int : Int.ofNat k + 1 = Int.ofNat (k + 1) := by
                rw [Int.ofNat_eq_natCast, Int.ofNat_eq_natCast, Int.natCast_add]; rfl
              rw [hk1_int, show ({ frStep 2 l_step with next_stmt := (frStep 2 l_step).next_stmt + 1 } : StackFrame (BasicMem X86_64)) = frStep 3 l_step from rfl]
              iapply (live_wp_goto pc.env TermPost tid' (fun _ _ => iprop(False)) (callers' ++ [caller_fr']) (frStep 3 l_step) up' _ b_hdr)
              { exact hbbStep }; { rfl }; { rfl }
              inext
              iapply (show cfg_region_wp (GF := GF) pc.env TermPost tid' (fun _ _ => iprop(False))
                  { stack := (callers' ++ [caller_fr']) ++ [mkHdr l_step], state := .Enabled, unwind_payloads := up' } ⊢
                cfg_region_wp pc.env TermPost tid' (fun _ _ => iprop(False))
                  { stack := (callers' ++ [caller_fr']) ++ [(frStep 3 l_step).jumpToBlock b_hdr], state := .Enabled, unwind_payloads := up' } from .rfl)
              iapply (ih (k + 1) true l_step hl_step hk_lt (by omega))
              iframe Ha1' Hpvec' Hpp'' Hpl Hpi' Hpc Hrem_elems Hinb_r Hdrop_r Hna''' Hpool''' Hwp_next Htok0' Hun0' Htoka1' Htok_p' Htok_l' Htok_i' Htok_c' Hdst'' Hcont''
          · inext; isplitl [Hun_u]; { iexact Hun_u }
            dsimp only [P_call, P_rest, elPlace]
            iframe Hdrop_live Hpp Hck Hnak Hown_k Hna'' Hpool'' Hwp_rem Ha1' Hpvec' Hp_len Hp_idx Hp_cmp Hrem_elems Hinb_p HdropSpec_r Htok_u Htok0' Hun0' Htoka1' Htok_p' Htok_l' Htok_i' Htok_c' Hdst'' Hcont''
        · iintro %hf _; cases hf
    iapply (hloop xs.length 0 false locs_hdr hl4 (Nat.zero_le _) rfl)
    rw [List.drop_zero]
    isplitl [Ha1]; { iexact Ha1 }; isplitl [Hpvec]; { iexact Hpvec }; isplitl [Hp_ptr]; { iexact Hp_ptr }
    isplitl [Hp_len]; { rw [show u64Ty = .Int (IntType.usizeTy X86_64) from rfl]; iexact Hp_len }; isplitl [Hp_idx]; { iexact Hp_idx }; isplitl [Hp_cmp]; { iexact Hp_cmp }
    iframe Helems Hinb' HdropSpec Hna' Hpool' Hwp_drop Htok0 Hun0 Htoka1 Htok_p Htok_l Htok_i Htok_c Hdst' Hcont'
  ihave Henter := hlive_spec
  iunfold live_fn_spec at Henter; iunfold live_fn_wp at Henter
  iapply Henter $$ %tid %callers %caller_fr %nb %ub %caller_ret_ptr %st %up
    %callee_fr %ret_ptr %arg_ptrs %args %callee_ret_ty [] [Hown Hna Hwp Hpool] Hret Hargs Hdst [Hcont]
  · ipureintro; exact hp
  · isplitl [Hown Hna Hwp Hpool]
    · isplitr [Hpool]
      · isplitr [Hna]
        · isplitr; { ipureintro; exact hargs_eq }
          iframe Hown Hinb Hwp
        · iexact Hna
      · iexact Hpool
    · unfold lfn_spec lfn_wp live_fn_wp; iexact HdropSpec
  · iintro %rv %cth %hj ⟨⟨%hrv, Hhi', #Hi', Hψ⟩, Hna', Hp'⟩ Hpt
    iapply Hcont $$ %rv %cth [] [Hhi' Hψ Hna' Hp'] Hpt
    · ipureintro; exact hj
    · isplitr [Hp']
      · isplitr; { ipureintro; exact hrv }
        iframe Hna' Hhi' Hi' Hψ
      · iexact Hp'

/-- ZST `elemSz.bytesNat = 0` adapter lifting an `ownHiPlace`/`deinitPlace`-based `dropElemFn`
    spec (plus 0-byte ZST place materialization and `deinitPlace` absorption `hz_mat`) into
    `lfn_spec_vecClear_zst`'s `vecClearLFnSpec`. -/
theorem lfn_spec_vecClear_zst_of_ownHiPlace (MSpecs : LLBCThreadId → MagicSpecs GF Eff)
    (TermPost : TerminationInfo → IProp GF)
    (H_T : HiTyRel X86_64 GF Eff pc) (elemSz : Size) (elemAl : Align)
    (vecSem : SemTyInterp X86_64 GF pc) (br : VecSemBridge pc vecSem)
    (h_own : ∀ γt p v', vecSem.ownPlace γt p v' ⊣⊢@{IProp GF} (vecSemTyInterp_x86_64 pc).ownPlace γt p v')
    (hZst : elemSz.bytesNat = 0 → VecZstShareSpec H_T) (hz : elemSz.bytesNat = 0)
    (hz_mat : ∀ (γt : LLBCThreadId) (p_el : MrPlace) (x : H_T.HiTy) (v_el : LLBCVal) (mv_el : MrValue),
      p_el.ptr.metadata = none → p_el.aligned = true →
      0 < p_el.ptr.thin_pointer.addr → elemAl.isAligned p_el.ptr.thin_pointer.addr = true →
      SpecInt.inBounds p_el.ptr.thin_pointer.addr .Unsigned (Target.ptrSize X86_64) = true →
      H_T.semInterp.concretizes v_el mv_el ∗ H_T.semInterp.ownNoAddr γt v_el ∗ H_T.ownRel γt x v_el ⊢@{IProp GF}
        |={⊤}=> ∃ v', H_T.ownHiPlace γt p_el x v' ∗ (H_T.deinitPlace p_el ={⊤}=∗ emp))
    (callerPtrTy : PtrType) (vecPt : PointeeInfo)
    (hcaller : callerPtrTy = .Ref .Mutable vecPt) (hpt_lay : vecPt.layout = .Sized ⟨24⟩ ⟨3⟩)
    (p_vec : MrPlace) (xs : List H_T.HiTy) (v : LLBCVal) (Ψ : Unit × List H_T.HiTy → IProp GF)
    (hpv_pos : 0 < p_vec.ptr.thin_pointer.addr)
    (hpv_inb : SpecInt.inBounds (p_vec.ptr.thin_pointer.addr + 24) .Unsigned (Target.ptrSize X86_64) = true)
    (func dropElemFn : Function) (dropElemName : FnName) (dropElemPtr : ThinPointer (BasicProvenance Unit))
    (a1 t_ptr t_len t_idx t_cmp t_unit c_drop : LocalName)
    (b0 b_hdr b_body w_drop b_step b_exit : BbName)
    (w_stmts : List Statement) (uw_drop : Option BbName) (pre_stmts : List Statement)
    (hwf_fn : Function.Wf X86_64 func pc.env.prog) (hstart : func.start = b0)
    (hargs : func.args = [a1]) (hret : func.ret = ln 0) (ha1_lt : compare a1 (ln 2) = .lt) (hne01 : ln 0 ≠ a1)
    (ht_ge : ∀ t ∈ [t_ptr, t_len, t_idx, t_cmp, t_unit], compare (ln 2) t ≠ .gt)
    (ht_nodup : [ln 0, a1, t_ptr, t_len, t_idx, t_cmp, t_unit].Nodup)
    (hf0 : func.locals.get (ln 0) = some _root_.MiniRust.unitTy) (hfa1 : func.locals.get a1 = some (.Ptr callerPtrTy))
    (hf_ptr : func.locals.get t_ptr = some (.Ptr (.Raw .None))) (hf_len : func.locals.get t_len = some u64Ty)
    (hf_idx : func.locals.get t_idx = some u64Ty) (hf_cmp : func.locals.get t_cmp = some .Bool)
    (hf_unit : func.locals.get t_unit = some _root_.MiniRust.unitTy)
    (hbb0 : func.blocks.get b0 = some ⟨pre_stmts ++
      [.StorageLive t_ptr, .StorageLive t_len, .StorageLive t_idx, .StorageLive t_cmp,
       .Assign (.Local t_ptr) (.Load (.Field (.Deref (.Load (.Local a1)) (vecCanonTy X86_64)) 0)),
       .Assign (.Local t_len) (.Load (.Field (.Deref (.Load (.Local a1)) (vecCanonTy X86_64)) 2)),
       .Assign (.Field (.Deref (.Load (.Local a1)) (vecCanonTy X86_64)) 2) (.Constant (.Int 0) u64Ty),
       .Assign (.Local t_idx) (.Constant (.Int 0) u64Ty),
       .Assign (.Local t_cmp) (.Constant (.Bool false) .Bool)], .Goto b_hdr, .Regular⟩)
    (hpre : pre_stmts = [] ∨ pre_stmts = [.Validate (.Local a1) true])
    (hbbHdr : func.blocks.get b_hdr = some ⟨
      [.Assign (.Local t_cmp) (.BinOp (.Rel .Lt) (.Load (.Local t_idx)) (.Load (.Local t_len)))],
      .Switch (.UnOp (.Cast (.Transmute (.Int ⟨.Unsigned, Size.fromBytesConst 1⟩))) (.Load (.Local t_cmp)))
        ⟨[(0, b_exit)]⟩ b_body, .Regular⟩)
    (hbbBody : func.blocks.get b_body = some ⟨[.StorageLive t_unit],
      .Call (.Constant (.FnPointer dropElemName) (.Ptr .FnPtr)) func.calling_convention
        [.ByValue (.Load (.Local t_ptr))] (.Local t_unit) (some w_drop) uw_drop, .Regular⟩)
    (hbbW : func.blocks.get w_drop = some ⟨w_stmts, .Goto b_step, .Regular⟩)
    (hw : w_stmts = [] ∨ w_stmts = [.Validate (.Local t_unit) false])
    (hbbStep : func.blocks.get b_step = some ⟨
      [.StorageDead t_unit,
       .Assign (.Local t_ptr) (.BinOp (.PtrOffset false) (.Load (.Local t_ptr)) (.Constant (.Int elemSz.bytes) u64Ty)),
       .Assign (.Local t_idx) (.BinOp (.Int .Add) (.Load (.Local t_idx)) (.Constant (.Int 1) u64Ty))],
      .Goto b_hdr, .Regular⟩)
    (hbbExit : func.blocks.get b_exit = some ⟨
      [.StorageDead t_cmp, .StorageDead t_idx, .StorageDead t_len, .StorageDead t_ptr,
       .Assign (.Local (ln 0)) (.Tuple [] _root_.MiniRust.unitTy)], .Return, .Regular⟩)
    (hd_ptr : pc.env.fn_ptrs.get dropElemName = some dropElemPtr)
    (hd_from : (pc.env.fnFromPtr (.Ptr (dropElemPtr.widen none))).run = .ret (.ok dropElemFn))
    (hd_wf : Function.Wf X86_64 dropElemFn pc.env.prog) (hd_vsz : dropElemFn.localsValidSize X86_64 = true)
    (hd_conv : func.calling_convention = dropElemFn.calling_convention)
    (hd_ret : dropElemFn.locals.get dropElemFn.ret = some _root_.MiniRust.unitTy)
    (hd_args : dropElemFn.args = [c_drop]) (hd_a0 : dropElemFn.locals.get c_drop = some (.Ptr (.Raw .None))) :
    (∀ (γt : LLBCThreadId) (p_el : MrPlace) (x : H_T.HiTy) (Φ_el : Unit → IProp GF),
      lfn_spec pc TermPost dropElemFn
        { Pre := fun γt' args => iprop(⌜γt' = γt ∧ args = [(.Ptr p_el.ptr, .Ptr (.Raw .None))]⌝ ∗
            (∃ v_el : LLBCVal, H_T.ownHiPlace γt p_el x v_el) ∗
            NaPool γt (↑unsyncN) ∗ wpWith (MSpecs γt) ⊤ TermPost (H_T.dropItree x) Φ_el)
          Post := fun _ rv => iprop(⌜rv = .Tuple []⌝ ∗
            H_T.deinitPlace p_el ∗ NaPool γt (↑unsyncN) ∗ Φ_el ()) }) ⊢@{IProp GF}
      lfn_spec pc TermPost func (vecClearLFnSpec MSpecs TermPost H_T elemSz elemAl vecSem br hZst callerPtrTy p_vec xs v Ψ) := by
  iintro #Hdrop
  iapply (lfn_spec_vecClear_zst MSpecs TermPost H_T elemSz elemAl vecSem br h_own hZst hz
    callerPtrTy vecPt hcaller hpt_lay p_vec xs v Ψ hpv_pos hpv_inb
    func dropElemFn dropElemName dropElemPtr a1 t_ptr t_len t_idx t_cmp t_unit c_drop
    b0 b_hdr b_body w_drop b_step b_exit w_stmts uw_drop pre_stmts
    hwf_fn hstart hargs hret ha1_lt hne01 ht_ge ht_nodup hf0 hfa1 hf_ptr hf_len hf_idx hf_cmp hf_unit
    hbb0 hpre hbbHdr hbbBody hbbW hw hbbStep hbbExit hd_ptr hd_from hd_wf hd_vsz hd_conv hd_ret hd_args hd_a0)
  iintro %γt %p_el %x %Φ_el
  unfold lfn_spec lfn_wp live_fn_wp; imodintro
  iintro %γt' %F %tid %callers %caller_fr %nb %ub %caller_ret_ptr %st %up
    %callee_fr %ret_ptr %arg_ptrs %args %callee_ret_ty %hp ⟨⟨%⟨hgt, harg, hmeta, hal, hpos, hal_ok, hinb⟩, ⟨%v_el, %mv_el, #Hc, Hna, Hown⟩, Hpool_u, Hwp⟩, Hpool⟩
    Hret Hargs Hdst Hcont
  subst γt'
  iapply threadWP_fupd
  imod (hz_mat γt p_el x v_el mv_el hmeta hal hpos hal_ok hinb) $$ [Hna Hown] with ⟨%v', Hhi, Hclose⟩
  · iframe Hc Hna Hown
  imodintro
  ihave Hd := Hdrop $$ %γt %p_el %x %Φ_el
  iapply Hd $$ %γt %F %tid %callers %caller_fr %nb %ub %caller_ret_ptr %st %up
    %callee_fr %ret_ptr %arg_ptrs %args %callee_ret_ty [] [Hhi Hpool_u Hwp Hpool] Hret Hargs Hdst [Hclose Hcont]
  · ipureintro; exact hp
  · isplitr [Hpool]
    · isplitr; · ipureintro; exact ⟨rfl, harg⟩
      isplitl [Hhi]; · iexists v'; iexact Hhi
      iframe Hpool_u Hwp
    · iexact Hpool
  · iintro %rv %cth %hj ⟨⟨%hrv, Hde, Hpool_u', Hφ⟩, Hpool'⟩ Hpts
    iapply threadWP_fupd
    imod Hclose $$ Hde with _
    imodintro
    iapply Hcont $$ %rv %cth [] [Hpool_u' Hφ Hpool'] Hpts
    · ipureintro; exact hj
    · isplitr [Hpool']; · isplitr; { ipureintro; exact hrv }; iframe Hpool_u' Hφ
      iexact Hpool'

end VecClearSpecsAndWPs

/-! ## Section 5: Silent Kernel Sanity Canaries (`M69a`) -/

section VecCoreSanityCanaries

private theorem sanity_vecNew_type {GF : BundledGFunctors} {hlc : HasLC} [InvGS_gen hlc GF]
    [BasicMemGS X86_64 GF] [LLBCBaseGS GF] [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF]
    {Eff : _root_.ITree.Effect.{0}} {pc : ProgCtx X86_64}
    (H_T : HiTyRel X86_64 GF Eff pc) (elemSz : Size) (elemAl : Align)
    (vecSem : SemTyInterp X86_64 GF pc) (br : VecSemBridge pc vecSem)
    (hZst : elemSz.bytesNat = 0 → VecZstShareSpec H_T) :
    vecNewLFnSpec H_T elemSz elemAl vecSem br hZst = vecNewLFnSpec H_T elemSz elemAl vecSem br hZst := rfl

private theorem sanity_vecWithCap_type {GF : BundledGFunctors} {hlc : HasLC} [InvGS_gen hlc GF]
    [BasicMemGS X86_64 GF] [LLBCBaseGS GF] [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF]
    {Eff : _root_.ITree.Effect.{0}} {pc : ProgCtx X86_64}
    (MSpecs : LLBCThreadId → MagicSpecs GF Eff) (TermPost : TerminationInfo → IProp GF)
    (H_T : HiTyRel X86_64 GF Eff pc) (elemSz : Size) (elemAl : Align)
    (vecSem : SemTyInterp X86_64 GF pc) (br : VecSemBridge pc vecSem)
    (hZst : elemSz.bytesNat = 0 → VecZstShareSpec H_T) (cap : Usize64) (Ψ : List H_T.HiTy → IProp GF) :
    vecWithCapacityLFnSpec MSpecs TermPost H_T elemSz elemAl vecSem br hZst cap Ψ =
      vecWithCapacityLFnSpec MSpecs TermPost H_T elemSz elemAl vecSem br hZst cap Ψ := rfl

private theorem sanity_vecLen_isEmpty_cap_type {GF : BundledGFunctors} {hlc : HasLC} [InvGS_gen hlc GF]
    [BasicMemGS X86_64 GF] [LLBCBaseGS GF] [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF]
    {Eff : _root_.ITree.Effect.{0}} {pc : ProgCtx X86_64}
    (H_T : HiTyRel X86_64 GF Eff pc) (elemSz : Size) (elemAl : Align)
    (vecSem : SemTyInterp X86_64 GF pc) (br : VecSemBridge pc vecSem)
    (hZst : elemSz.bytesNat = 0 → VecZstShareSpec H_T)
    (callerPtrTy : PtrType) (q : Qp) (p_vec : MrPlace) (xs : List H_T.HiTy)
    (ws : List (LLBCVal × H_T.ShrWit)) (u : LLBCVal) :
    (vecLenLFnSpec H_T elemSz elemAl vecSem br hZst callerPtrTy q p_vec xs ws u =
      vecLenLFnSpec H_T elemSz elemAl vecSem br hZst callerPtrTy q p_vec xs ws u) ∧
    (vecIsEmptyLFnSpec H_T elemSz elemAl vecSem br hZst callerPtrTy q p_vec xs ws u =
      vecIsEmptyLFnSpec H_T elemSz elemAl vecSem br hZst callerPtrTy q p_vec xs ws u) ∧
    (vecCapacityLFnSpec H_T elemSz elemAl vecSem br hZst callerPtrTy q p_vec xs ws u =
      vecCapacityLFnSpec H_T elemSz elemAl vecSem br hZst callerPtrTy q p_vec xs ws u) := ⟨rfl, rfl, rfl⟩

private theorem sanity_vecSlice_clear_type {GF : BundledGFunctors} {hlc : HasLC} [InvGS_gen hlc GF]
    [BasicMemGS X86_64 GF] [LLBCBaseGS GF] [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF]
    {Eff : _root_.ITree.Effect.{0}} {pc : ProgCtx X86_64}
    (H_T : HiTyRel X86_64 GF Eff pc) (elemSz : Size) (elemAl : Align)
    (vecSem : SemTyInterp X86_64 GF pc) (br : VecSemBridge pc vecSem)
    (hZst : elemSz.bytesNat = 0 → VecZstShareSpec H_T)
    (sliceSem : SemTyInterp X86_64 GF pc) (sbr : SliceSemBridge pc H_T.semInterp sliceSem)
    (MSpecs : LLBCThreadId → MagicSpecs GF Eff) (TermPost : TerminationInfo → IProp GF)
    (callerPtrTy : PtrType) (q : Qp) (p_vec : MrPlace) (xs : List H_T.HiTy)
    (ws : List (LLBCVal × H_T.ShrWit)) (u v : LLBCVal)
    (Ψ_sl : List H_T.HiTy → IProp GF)
    (Ψ_msl : (List H_T.HiTy × (List H_T.HiTy → _root_.ITree.ITree (termE ⊕ₑ Eff) (List H_T.HiTy))) → IProp GF)
    (Ψ : Unit × List H_T.HiTy → IProp GF) :
    (vecAsSliceLFnSpec MSpecs TermPost H_T elemSz elemAl vecSem br hZst sliceSem sbr callerPtrTy q p_vec xs ws u Ψ_sl =
      vecAsSliceLFnSpec MSpecs TermPost H_T elemSz elemAl vecSem br hZst sliceSem sbr callerPtrTy q p_vec xs ws u Ψ_sl) ∧
    (vecAsMutSliceLFnSpec MSpecs TermPost H_T elemSz elemAl vecSem br hZst sliceSem sbr callerPtrTy p_vec xs v Ψ_msl =
      vecAsMutSliceLFnSpec MSpecs TermPost H_T elemSz elemAl vecSem br hZst sliceSem sbr callerPtrTy p_vec xs v Ψ_msl) ∧
    (vecClearPureDropLFnSpec H_T elemSz elemAl vecSem br hZst callerPtrTy p_vec xs v =
      vecClearPureDropLFnSpec H_T elemSz elemAl vecSem br hZst callerPtrTy p_vec xs v) ∧
    (vecClearLFnSpec MSpecs TermPost H_T elemSz elemAl vecSem br hZst callerPtrTy p_vec xs v Ψ =
      vecClearLFnSpec MSpecs TermPost H_T elemSz elemAl vecSem br hZst callerPtrTy p_vec xs v Ψ) := ⟨rfl, rfl, rfl, rfl⟩

end VecCoreSanityCanaries

end Aeneas.Stdlib
