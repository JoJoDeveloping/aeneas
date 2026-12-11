/-
  Standard Core & Alloc Layout / Allocation Specifications
  (`Showcases/StdAllocLayoutCoreWP.lean`).

  Companion module to `StdAllocPtrWP.lean` providing `StdLayout` and `StdAlloc`
  (`Layout`, `size_of_val_raw`, `align_of_val_raw`, `__rust_alloc`, `__rust_dealloc`,
  `alloc::alloc::alloc`, `dealloc_nonnull`, `Global::allocate`, `Global::deallocate`).
-/
import Proofs.LLBC.Showcases.StdAllocPtrWP

set_option autoImplicit false
set_option relaxedAutoImplicit false

local stepindex Nat

namespace LLBC.Showcases

open _root_.Iris _root_.Iris.Std _root_.Iris.Algebra _root_.Iris.BI _root_.Iris.ProofMode
open _root_.IrisITree
open _root_.Specr _root_.MiniRust _root_.MiniRust.Iris
open _root_.LLBC _root_.LLBC.IrisExt

/-! ## Section 2: Layout & Size/Align Intrinsics -/

section StdLayout

private theorem std_pow2_lt64_canRep {k : Nat} (hk : k < 64) : u64IntTy.canRepresent (Int.ofNat (2 ^ k)) = true := by
  rw [u64_canRepresent_iff]
  exact ⟨Int.natCast_nonneg _, Int.ofNat_lt.mpr (Nat.pow_lt_pow_right (by decide) hk)⟩

private theorem std_isAligned_eight_add_zero {addr : Int}
    (hal : (⟨3⟩ : Align).isAligned addr = true) : (⟨3⟩ : Align).isAligned (addr + 0) = true := by
  simpa using hal

private theorem std_isAligned_eight_add_eight {addr : Int}
    (hal : (⟨3⟩ : Align).isAligned addr = true) : (⟨3⟩ : Align).isAligned (addr + 8) = true := by
  dsimp only [Align.isAligned, Align.bytes, Align.bytesNat] at hal ⊢
  simp only [beq_iff_eq] at hal ⊢
  rw [show Int.ofNat (2 ^ 3) = 8 from rfl] at hal ⊢
  have h : (addr + 8).emod 8 = (addr.emod 8 + (8 : Int).emod 8).emod 8 := Int.add_emod addr 8 8
  rw [h, hal]; rfl

private theorem std_u64Al_isAligned_add_eight {T : Type} [Target T] {addr : Int}
    (hal : (⟨3⟩ : Align).isAligned addr = true) :
    (min (⟨3⟩ : Align) (Target.intMaxAlign T)).isAligned (addr + 8) = true := by
  have h8 : (⟨3⟩ : Align).isAligned (addr + 8) = true := std_isAligned_eight_add_eight hal
  dsimp only [Align.isAligned, Align.bytes, Align.bytesNat] at h8 ⊢
  simp only [beq_iff_eq] at h8 ⊢
  have hle : (min (⟨3⟩ : Align) (Target.intMaxAlign T)).log2 ≤ 3 := by
    change (if (⟨3⟩ : Align) ≤ Target.intMaxAlign T then (⟨3⟩ : Align) else Target.intMaxAlign T).log2 ≤ 3
    by_cases h : (⟨3⟩ : Align) ≤ Target.intMaxAlign T
    · simp [h]
    · simp [h]; exact Nat.le_of_not_ge h
  have hdvd : 2 ^ (min (⟨3⟩ : Align) (Target.intMaxAlign T)).log2 ∣ 2 ^ 3 := Nat.pow_dvd_pow 2 hle
  rcases hdvd with ⟨q, hq⟩
  have hq' : (8 : Int) = Int.ofNat (2 ^ (min (⟨3⟩ : Align) (Target.intMaxAlign T)).log2) * Int.ofNat q := by
    have hq_nat : (8 : Int) = Int.ofNat (2 ^ 3) := rfl
    have hmul : Int.ofNat (2 ^ (min (⟨3⟩ : Align) (Target.intMaxAlign T)).log2 * q) =
        Int.ofNat (2 ^ (min (⟨3⟩ : Align) (Target.intMaxAlign T)).log2) * Int.ofNat q := Int.natCast_mul _ _
    rw [hq_nat, hq, hmul]
  have hdiv : Int.emod (addr + 8) (Int.ofNat 8) = 0 := h8
  obtain ⟨k, hk⟩ := Int.dvd_of_emod_eq_zero hdiv
  apply Int.emod_eq_zero_of_dvd
  refine ⟨Int.ofNat q * k, ?_⟩
  calc addr + 8 = (8 : Int) * k := hk
    _ = (Int.ofNat (2 ^ (min (⟨3⟩ : Align) (Target.intMaxAlign T)).log2) * Int.ofNat q) * k := by rw [hq']
    _ = Int.ofNat (2 ^ (min (⟨3⟩ : Align) (Target.intMaxAlign T)).log2) * (Int.ofNat q * k) := Int.mul_assoc _ _ _

private theorem std_inBounds_add_le16 (a off : Int) (ha : 0 < a) (hoff0 : 0 ≤ off) (hoff16 : off ≤ 16)
    (hinb : SpecInt.inBounds (a + 16) .Unsigned ⟨8⟩ = true) :
    SpecInt.inBounds (a + off) .Unsigned ⟨8⟩ = true := by
  have hinb' : u64IntTy.canRepresent (a + 16) = true := hinb
  have hb := (u64_canRepresent_iff (a + 16)).mp hinb'
  exact (u64_canRepresent_iff (a + off)).mpr ⟨by omega, by omega⟩

/-- Evaluate `ComputeAlign elemTy (GetMetadata (Load p)) <= stdIsizeMax` to `.Bool true`. -/
theorem std_iwp_evalValue_computeAlign_getMetadata_le_isizeMax {T : Type} [Target T] {hlc : HasLC}
    {GF : BundledGFunctors} [InvGS_gen hlc GF] [BasicMemGS T GF] [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF]
    (env : GlobalEnv (BasicMem T)) (TermPost : TerminationInfo → IProp GF) (tid : ThreadId)
    (callers : SpecList (StackFrame (BasicMem T))) (fr : StackFrame (BasicMem T))
    (up : SpecList (ThinPointer (BasicProvenance Unit))) (p : LocalName) (elemTy : Ty) (ptr_ty : PtrType)
    (sz : Size) (al : Align) (p_ptr : ThinPointer (BasicProvenance Unit)) (dq : DFrac)
    (target_ptr : Pointer (BasicProvenance Unit))
    (hfp : fr.func.locals.get p = some (.Ptr ptr_ty)) (hp : fr.locals.get p = some p_ptr)
    (hwf_p : Ty.Wf T env.prog (.Ptr ptr_ty)) (hsafe : ptr_ty.safePointee = none)
    (hmk : ptr_ty.metaKind = .None) (hmeta : target_ptr.metadata = none)
    (hlay : elemTy.layout? T = some (.Sized sz al)) (hal_le : al.bytes ≤ stdIsizeMax)
    (_hrep_max : (IntType.usizeTy T).canRepresent stdIsizeMax = true) :
    let th : Thread (BasicMem T) := { stack := callers ++ [fr], state := .Enabled, unwind_payloads := up }
    let cond : ValueExpr := .BinOp (.Rel .Le) (.UnOp (.ComputeAlign elemTy) (.UnOp .GetMetadata (.Load (.Local p))))
      (.Constant (.Int stdIsizeMax) (.Int (IntType.usizeTy T)))
    live_place_pts T env { ptr := p_ptr.widen none, aligned := true } dq (.Ptr target_ptr) (.Ptr ptr_ty) ⊢
      WPi embedLangStep tid (ExceptT.run (th.evalValueLang env cond)) @> langH T (threadWP env TermPost) NoErrPost; ⊤{{ res,
        iprop(⌜res = ((.Bool true, .Bool), th)⌝ ∗
          live_place_pts T env { ptr := p_ptr.widen none, aligned := true } dq (.Ptr target_ptr) (.Ptr ptr_ty)) }} := by
  intro th cond; have hno_p : (Ty.Ptr ptr_ty).hasNoSafePtrs = true := by simp [Ty.hasNoSafePtrs, hsafe]
  iintro Hp; ihave Hld := iwp_evalValue_load_local_noSafePtrs_live (threadWP env TermPost) NoErrPost tid
    th env fr p (.Ptr ptr_ty) p_ptr dq (.Ptr target_ptr) (Thread.curFrame_append_singleton callers fr .Enabled up) hfp hp hwf_p hno_p $$ Hp
  apply (iwp_evalValue_binOp_rel_int (threadWP env TermPost) NoErrPost tid)
  apply (iwp_evalValue_unOp_computeAlign_sized (threadWP env TermPost) NoErrPost tid)
  apply (std_iwp_evalValue_getMetadata_none (threadWP env TermPost) NoErrPost tid)
  iintro Hld; iapply IrisITree.wpi_wand $$ Hld; iintro %res1 ⟨%hres1, Hp'⟩; subst hres1; dsimp only
  iexists target_ptr, ptr_ty; isplitr; · ipureintro; exact ⟨rfl, rfl, hmk, hmeta⟩
  iexists sz, al; isplitr; · ipureintro; exact ⟨rfl, Ty.layout_eq_ret_of_layout? T elemTy (.Sized sz al) hlay⟩
  ihave Hc := iwp_evalValue_constant_int (threadWP env TermPost) NoErrPost tid (Ms := ⊤) th env stdIsizeMax (.Int (IntType.usizeTy T))
  iapply IrisITree.wpi_wand $$ [Hc]; · iapply Hc; itrivial
  iintro %res2 %hres2; subst hres2; dsimp only
  iexists (IntType.usizeTy T), al.bytes, stdIsizeMax; isplitr; · ipureintro; exact ⟨rfl, rfl, rfl⟩
  have hle_b : (compare al.bytes stdIsizeMax != .gt) = true := by
    cases hc : compare al.bytes stdIsizeMax with | gt => have := Int.compare_eq_gt.mp hc; omega | lt | eq => rfl
  rw [show @GlobalEnv.evalRelOp (Memory.Provenance (BasicMem T)) .Le (compare al.bytes stdIsizeMax) = (.Bool true, .Bool) by simp [GlobalEnv.evalRelOp, hle_b]]
  isplitr; · ipureintro; rfl
  iexact Hp'

theorem std_enter_fn_3 {T : Type} [Target T] {hlc : HasLC} {GF : BundledGFunctors} [InvGS_gen hlc GF]
    [BasicMemGS T GF] [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF]
    (env : GlobalEnv (BasicMem T)) (TermPost : TerminationInfo → IProp GF)
    (func : Function) (bound a1 a2 a3 : LocalName) (ret_ty arg1_ty arg2_ty arg3_ty : Ty)
    (ret_sz arg1_sz arg2_sz arg3_sz : Size) (ret_al arg1_al arg2_al arg3_al : Align)
    (Pre : SpecList (MrValue × Ty) → IProp GF) (Post : MrValue → IProp GF)
    (hargs : func.args = [a1, a2, a3])
    (hret_ty : func.locals.get func.ret = some ret_ty)
    (ha1_ty : func.locals.get a1 = some arg1_ty) (ha2_ty : func.locals.get a2 = some arg2_ty)
    (ha3_ty : func.locals.get a3 = some arg3_ty)
    (hret_lt : compare func.ret bound = .lt) (ha1_lt : compare a1 bound = .lt)
    (ha2_lt : compare a2 bound = .lt) (ha3_lt : compare a3 bound = .lt)
    (hne01 : func.ret ≠ a1) (hne02 : func.ret ≠ a2) (hne03 : func.ret ≠ a3)
    (hne12 : a1 ≠ a2) (hne13 : a1 ≠ a3) (hne23 : a2 ≠ a3)
    (hlay_ret : ret_ty.layout? T = some (.Sized ret_sz ret_al))
    (hlay_a1 : arg1_ty.layout? T = some (.Sized arg1_sz arg1_al))
    (hlay_a2 : arg2_ty.layout? T = some (.Sized arg2_sz arg2_al))
    (hlay_a3 : arg3_ty.layout? T = some (.Sized arg3_sz arg3_al))
    (Hstep : ∀ (tid : ThreadId) (callers : List (StackFrame (BasicMem T))) (caller_fr : StackFrame (BasicMem T))
      (nb : BbName) (ub : Option BbName) (caller_ret_ptr : ThinPointer (Memory.Provenance (BasicMem T)))
      (up : SpecList (ThinPointer (Memory.Provenance (BasicMem T))))
      (fr_locals : SpecMap LocalName (ThinPointer (BasicProvenance Unit)))
      (ret_ptr p1 p2 p3 : ThinPointer (BasicProvenance Unit)) (id0 id1 id2 id3 : AllocId)
      (v1 v2 v3 : MrValue) (ty1 ty2 ty3 : Ty),
      let fr : StackFrame (BasicMem T) :=
        { func := func, locals := fr_locals,
          stack_pop_action := .BackToCaller (some nb) ub caller_ret_ptr,
          next_block := func.start, next_stmt := 0, extra := () }
      LiveLocals bound fr_locals [(func.ret, ret_ptr), (a1, p1), (a2, p2), (a3, p3)] →
      ret_ptr.provenance = some (id0, ()) → p1.provenance = some (id1, ()) →
      p2.provenance = some (id2, ()) → p3.provenance = some (id3, ()) →
      checkAbiCompatibility ty1 arg1_ty = .ret true → checkAbiCompatibility ty2 arg2_ty = .ret true →
      checkAbiCompatibility ty3 arg3_ty = .ret true →
      0 < p1.addr → arg1_al.isAligned p1.addr = true →
      SpecInt.inBounds (p1.addr + arg1_sz.bytes) .Unsigned (Target.ptrSize T) = true →
      0 < p2.addr → arg2_al.isAligned p2.addr = true →
      SpecInt.inBounds (p2.addr + arg2_sz.bytes) .Unsigned (Target.ptrSize T) = true →
      0 < p3.addr → arg3_al.isAligned p3.addr = true →
      SpecInt.inBounds (p3.addr + arg3_sz.bytes) .Unsigned (Target.ptrSize T) = true →
      (Pre [(v1, ty1), (v2, ty2), (v3, ty3)] ∗
        stackSlotTok T id0 .Stack ret_ptr.addr ret_sz ret_al ∗
        live_place_pts_uninit T env { ptr := ret_ptr.widen none, aligned := true } (.own 1) ret_ty ∗
        stackSlotTok T id1 .Stack p1.addr arg1_sz arg1_al ∗
        live_place_pts T env { ptr := p1.widen none, aligned := true } (.own 1) v1 ty1 ∗
        stackSlotTok T id2 .Stack p2.addr arg2_sz arg2_al ∗
        live_place_pts T env { ptr := p2.widen none, aligned := true } (.own 1) v2 ty2 ∗
        stackSlotTok T id3 .Stack p3.addr arg3_sz arg3_al ∗
        live_place_pts T env { ptr := p3.widen none, aligned := true } (.own 1) v3 ty3 ∗
        live_place_pts_uninit T env { ptr := caller_ret_ptr.widen none, aligned := true } (.own 1) ret_ty ∗
        (∀ ret_val caller_th',
          ⌜Thread.jumpToBlock { stack := callers ++ [caller_fr], state := .Enabled, unwind_payloads := up } nb = .ret caller_th'⌝ -∗
          Post ret_val -∗
          live_place_pts T env { ptr := caller_ret_ptr.widen none, aligned := true } (.own 1) ret_val ret_ty -∗
          threadWP env TermPost tid caller_th')) ⊢
        cfg_region_wp env TermPost tid (fun _ _ => iprop(False))
          { stack := callers ++ [caller_fr] ++ [fr], state := .Enabled, unwind_payloads := up }) :
    ⊢ live_fn_spec env TermPost func Pre Post := by
  unfold live_fn_spec; imodintro; iintro %tid %callers %caller_fr %nb %ub %caller_ret_ptr %st %up
  iapply live_fn_wp_enter_cfg; intro fr_locals ret_ptr arg_ptrs args_vals callee_ret_ty hret hperm hlen1 hlen2 _ callee_fr
  rcases args_vals with _ | ⟨⟨v1, ty1⟩, _ | ⟨⟨v2, ty2⟩, _ | ⟨⟨v3, ty3⟩, _ | _⟩⟩⟩ <;>
    simp [hargs] at hlen1 ; try contradiction
  rcases arg_ptrs with _ | ⟨p1, _ | ⟨p2, _ | ⟨p3, _ | _⟩⟩⟩ <;>
    simp at hlen2 ; try contradiction
  rw [hargs] at hperm
  rw [hret_ty] at hret; injection hret with hret_eq; subst hret_eq
  iintro ⟨Hpre, Hret_tok, Hargs_tok, Hdst, Hcont⟩
  icases live_frame_ret_pts_unpack env callee_fr ret_ptr ret_ty ret_sz ret_al hlay_ret $$ Hret_tok with ⟨%id0, %⟨hloc0, hprov0, _⟩, Htok0, Hun0⟩
  icases live_frame_args_pts_cons env callee_fr func.args a1 [a2, a3] hargs p1 [p2, p3] (v1, ty1) [(v2, ty2), (v3, ty3)] $$ Hargs_tok with ⟨Hs1, Hargs2⟩
  icases live_frame_args_pts_cons env callee_fr [a2, a3] a2 [a3] rfl p2 [p3] (v2, ty2) [(v3, ty3)] $$ Hargs2 with ⟨Hs2, Hargs3⟩
  icases live_frame_args_pts_cons env callee_fr [a3] a3 [] rfl p3 [] (v3, ty3) [] $$ Hargs3 with ⟨Hs3, _⟩
  icases live_frame_arg_pts_unpack env callee_fr a1 p1 v1 ty1 arg1_ty arg1_sz arg1_al ha1_ty hlay_a1 $$ Hs1 with ⟨%id1, %⟨hloc1, hc1, hprov1, hpos1, hal1, hinb1⟩, Htok1, Hp1⟩
  icases live_frame_arg_pts_unpack env callee_fr a2 p2 v2 ty2 arg2_ty arg2_sz arg2_al ha2_ty hlay_a2 $$ Hs2 with ⟨%id2, %⟨hloc2, hc2, hprov2, hpos2, hal2, hinb2⟩, Htok2, Hp2⟩
  icases live_frame_arg_pts_unpack env callee_fr a3 p3 v3 ty3 arg3_ty arg3_sz arg3_al ha3_ty hlay_a3 $$ Hs3 with ⟨%id3, %⟨hloc3, hc3, hprov3, hpos3, hal3, hinb3⟩, Htok3, Hp3⟩
  have hperm3 : List.Perm fr_locals.entries [(func.ret, ret_ptr), (a1, p1), (a2, p2), (a3, p3)] := by simpa [hargs] using hperm
  have hlive : LiveLocals bound fr_locals [(func.ret, ret_ptr), (a1, p1), (a2, p2), (a3, p3)] :=
    ⟨specMapSortedAbove_of_all_lt bound fr_locals (fun p hp => by
      have hp' := hperm3.mem_iff.mp hp
      simp only [List.mem_cons, List.not_mem_nil, _root_.or_false] at hp'
      rcases hp' with rfl | rfl | rfl | rfl <;> assumption),
     hperm3, by simp [hne01, hne02, hne03, hne12, hne13, hne23], fun p hp => by
      simp only [List.mem_cons, List.not_mem_nil, _root_.or_false] at hp
      rcases hp with rfl | rfl | rfl | rfl <;> assumption⟩
  iapply Hstep tid callers caller_fr nb ub caller_ret_ptr up fr_locals ret_ptr p1 p2 p3 id0 id1 id2 id3
    v1 v2 v3 ty1 ty2 ty3 hlive hprov0 hprov1 hprov2 hprov3 hc1 hc2 hc3 hpos1 hal1 hinb1 hpos2 hal2 hinb2 hpos3 hal3 hinb3
  isplitl [Hpre]; { iexact Hpre }
  isplitl [Htok0]; { iexact Htok0 }
  isplitl [Hun0]; { iexact Hun0 }
  isplitl [Htok1]; { iexact Htok1 }
  isplitl [Hp1]; { iexact Hp1 }
  isplitl [Htok2]; { iexact Htok2 }
  isplitl [Hp2]; { iexact Hp2 }
  isplitl [Htok3]; { iexact Htok3 }
  isplitl [Hp3]; { iexact Hp3 }
  isplitl [Hdst]; { iexact Hdst }
  iexact Hcont

theorem std_return_fn_2 {T : Type} [Target T] {hlc : HasLC} {GF : BundledGFunctors}
    [InvGS_gen hlc GF] [BasicMemGS T GF] [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF]
    (hwide : Target.WidePtrWf T) (env : GlobalEnv (BasicMem T)) (TermPost : TerminationInfo → IProp GF)
    (tid : ThreadId) (exits : BbName → Thread (BasicMem T) → IProp GF)
    (callers : SpecList (StackFrame (BasicMem T))) (caller_fr fr : StackFrame (BasicMem T))
    (up : SpecList (ThinPointer (BasicProvenance Unit))) (blk : BasicBlock)
    (nb : BbName) (ub : Option BbName) (caller_ret_ptr : ThinPointer (BasicProvenance Unit))
    (bound r a1 a2 : LocalName) (ret_ptr p1 p2 : ThinPointer (BasicProvenance Unit))
    (ret_ty ty1 ty2 : Ty) (ret_val v1 v2 : MrValue)
    (ret_id id1 id2 : AllocId) (ret_sz sz1 sz2 : Size) (ret_al al1 al2 : Align)
    (Post : MrValue → IProp GF)
    (hpop : fr.stack_pop_action = StackPopAction.BackToCaller (some nb) ub caller_ret_ptr)
    (hblk : fr.func.blocks.get fr.next_block = some blk)
    (heq : (fr.next_stmt == blk.statements.len) = true) (hterm : blk.terminator = .Return)
    (hr_eq : fr.func.ret = r) (hne01 : r ≠ a1) (hne02 : r ≠ a2)
    (hlive : LiveLocals bound fr.locals [(r, ret_ptr), (a1, p1), (a2, p2)])
    (hret : fr.func.locals.get r = some ret_ty) (hf1 : fr.func.locals.get a1 = some ty1) (hf2 : fr.func.locals.get a2 = some ty2)
    (hprov0 : ret_ptr.provenance = some (ret_id, ())) (hprov1 : p1.provenance = some (id1, ())) (hprov2 : p2.provenance = some (id2, ()))
    (hlay0 : ret_ty.layout? T = some (.Sized ret_sz ret_al)) (hlay1 : ty1.layout? T = some (.Sized sz1 al1)) (hlay2 : ty2.layout? T = some (.Sized sz2 al2))
    (hwf0 : ret_ty.Wf T env.prog) (hno0 : ret_ty.hasNoSafePtrs = true) :
    stackSlotTok T ret_id .Stack ret_ptr.addr ret_sz ret_al ∗
    live_place_pts T env { ptr := ret_ptr.widen none, aligned := true } (.own 1) ret_val ret_ty ∗
    stackSlotTok T id1 .Stack p1.addr sz1 al1 ∗
    live_place_pts T env { ptr := p1.widen none, aligned := true } (.own 1) v1 ty1 ∗
    stackSlotTok T id2 .Stack p2.addr sz2 al2 ∗
    live_place_pts T env { ptr := p2.widen none, aligned := true } (.own 1) v2 ty2 ∗
    live_place_pts_uninit T env { ptr := caller_ret_ptr.widen none, aligned := true } (.own 1) ret_ty ∗
    (∀ ret_val caller_th',
      ⌜Thread.jumpToBlock { stack := callers ++ [caller_fr], state := .Enabled, unwind_payloads := up } nb = .ret caller_th'⌝ -∗
      Post ret_val -∗
      live_place_pts T env { ptr := caller_ret_ptr.widen none, aligned := true } (.own 1) ret_val ret_ty -∗
      threadWP env TermPost tid caller_th') ∗
    Post ret_val ⊢
      cfg_region_wp env TermPost tid exits
        { stack := callers ++ [caller_fr] ++ [fr], state := .Enabled, unwind_payloads := up } := by
  have hloc0 : fr.locals.get r = some ret_ptr := hlive.get (by live_mem)
  have hperm := hlive.perm_ret (ret := r) (ptr := ret_ptr) [(a1, p1), (a2, p2)]
    (by simp) (by
      rw [std_removeLocal_cons_eq, std_removeLocal_cons_ne hne01.symm, std_removeLocal_cons_ne hne02.symm, std_removeLocal_nil])
  rw [← hr_eq] at hloc0 hret hperm
  iintro ⟨Htok0, Hp0, Htok1, Hp1, Htok2, Hp2, Hdst, Hcont, Hpost⟩
  iapply (live_wp_return_fn_live hwide env TermPost tid exits caller_fr fr callers up blk nb ub
    caller_ret_ptr ret_ptr ret_ty ret_val ret_id ret_sz ret_al [(a1, p1), (a2, p2)] Post
    hblk heq hterm hpop hret hloc0 hperm hprov0 hlay0 hwf0 hno0)
  isplitl [Htok0]; { iexact Htok0 }; isplitl [Hp0]; { iexact Hp0 }
  isplitl [Hdst]; { iexact Hdst }; isplitl [Hcont]; { iexact Hcont }
  isplitr [Hpost]; {
    dsimp only [listSep]
    isplitl [Htok1 Hp1]
    · iapply (live_local_slot_res_of_pts env fr.func a1 p1 id1 sz1 al1 v1 ty1 hf1 hlay1 hprov1)
      isplitl [Htok1]; { iexact Htok1 }; iexact Hp1
    isplitr []
    · iapply (live_local_slot_res_of_pts env fr.func a2 p2 id2 sz2 al2 v2 ty2 hf2 hlay2 hprov2)
      isplitl [Htok2]; { iexact Htok2 }; iexact Hp2
    · ipureintro; trivial
  }
  iexact Hpost

theorem std_return_fn_2_with1 {T : Type} [Target T] {hlc : HasLC} {GF : BundledGFunctors}
    [InvGS_gen hlc GF] [BasicMemGS T GF] [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF]
    (hwide : Target.WidePtrWf T) (env : GlobalEnv (BasicMem T)) (TermPost : TerminationInfo → IProp GF)
    (tid : ThreadId) (exits : BbName → Thread (BasicMem T) → IProp GF)
    (callers : SpecList (StackFrame (BasicMem T))) (caller_fr fr : StackFrame (BasicMem T))
    (up : SpecList (ThinPointer (BasicProvenance Unit))) (blk : BasicBlock)
    (nb : BbName) (ub : Option BbName) (caller_ret_ptr : ThinPointer (BasicProvenance Unit))
    (bound r a1 a2 tex : LocalName) (ret_ptr p1 p2 pex : ThinPointer (BasicProvenance Unit))
    (ret_ty ty1 ty2 tyex : Ty) (ret_val v1 v2 vex : MrValue)
    (ret_id id1 id2 idex : AllocId) (ret_sz sz1 sz2 szex : Size) (ret_al al1 al2 alex : Align)
    (Post : MrValue → IProp GF)
    (hpop : fr.stack_pop_action = StackPopAction.BackToCaller (some nb) ub caller_ret_ptr)
    (hblk : fr.func.blocks.get fr.next_block = some blk)
    (heq : (fr.next_stmt == blk.statements.len) = true) (hterm : blk.terminator = .Return)
    (hr_eq : fr.func.ret = r) (hne01 : r ≠ a1) (hne02 : r ≠ a2) (hne0ex : r ≠ tex)
    (hlive : LiveLocals bound fr.locals [(tex, pex), (r, ret_ptr), (a1, p1), (a2, p2)])
    (hret : fr.func.locals.get r = some ret_ty) (hf1 : fr.func.locals.get a1 = some ty1)
    (hf2 : fr.func.locals.get a2 = some ty2) (hfex : fr.func.locals.get tex = some tyex)
    (hprov0 : ret_ptr.provenance = some (ret_id, ())) (hprov1 : p1.provenance = some (id1, ()))
    (hprov2 : p2.provenance = some (id2, ())) (hprovex : pex.provenance = some (idex, ()))
    (hlay0 : ret_ty.layout? T = some (.Sized ret_sz ret_al)) (hlay1 : ty1.layout? T = some (.Sized sz1 al1))
    (hlay2 : ty2.layout? T = some (.Sized sz2 al2)) (hlayex : tyex.layout? T = some (.Sized szex alex))
    (hwf0 : ret_ty.Wf T env.prog) (hno0 : ret_ty.hasNoSafePtrs = true) :
    stackSlotTok T ret_id .Stack ret_ptr.addr ret_sz ret_al ∗
    live_place_pts T env { ptr := ret_ptr.widen none, aligned := true } (.own 1) ret_val ret_ty ∗
    stackSlotTok T id1 .Stack p1.addr sz1 al1 ∗
    live_place_pts T env { ptr := p1.widen none, aligned := true } (.own 1) v1 ty1 ∗
    stackSlotTok T id2 .Stack p2.addr sz2 al2 ∗
    live_place_pts T env { ptr := p2.widen none, aligned := true } (.own 1) v2 ty2 ∗
    stackSlotTok T idex .Stack pex.addr szex alex ∗
    live_place_pts T env { ptr := pex.widen none, aligned := true } (.own 1) vex tyex ∗
    live_place_pts_uninit T env { ptr := caller_ret_ptr.widen none, aligned := true } (.own 1) ret_ty ∗
    (∀ ret_val caller_th',
      ⌜Thread.jumpToBlock { stack := callers ++ [caller_fr], state := .Enabled, unwind_payloads := up } nb = .ret caller_th'⌝ -∗
      Post ret_val -∗
      live_place_pts T env { ptr := caller_ret_ptr.widen none, aligned := true } (.own 1) ret_val ret_ty -∗
      threadWP env TermPost tid caller_th') ∗
    Post ret_val ⊢
      cfg_region_wp env TermPost tid exits
        { stack := callers ++ [caller_fr] ++ [fr], state := .Enabled, unwind_payloads := up } := by
  have hloc0 : fr.locals.get r = some ret_ptr := hlive.get (by live_mem)
  have hperm := hlive.perm_ret (ret := r) (ptr := ret_ptr) [(tex, pex), (a1, p1), (a2, p2)]
    (by simp) (by
      rw [std_removeLocal_cons_ne hne0ex.symm, std_removeLocal_cons_eq, std_removeLocal_cons_ne hne01.symm, std_removeLocal_cons_ne hne02.symm, std_removeLocal_nil])
  rw [← hr_eq] at hloc0 hret hperm
  iintro ⟨Htok0, Hp0, Htok1, Hp1, Htok2, Hp2, Htokex, Hpex, Hdst, Hcont, Hpost⟩
  iapply (live_wp_return_fn_live hwide env TermPost tid exits caller_fr fr callers up blk nb ub
    caller_ret_ptr ret_ptr ret_ty ret_val ret_id ret_sz ret_al [(tex, pex), (a1, p1), (a2, p2)] Post
    hblk heq hterm hpop hret hloc0 hperm hprov0 hlay0 hwf0 hno0)
  isplitl [Htok0]; { iexact Htok0 }; isplitl [Hp0]; { iexact Hp0 }
  isplitl [Hdst]; { iexact Hdst }; isplitl [Hcont]; { iexact Hcont }
  isplitr [Hpost]; {
    dsimp only [listSep]
    isplitl [Htokex Hpex]
    · iapply (live_local_slot_res_of_pts env fr.func tex pex idex szex alex vex tyex hfex hlayex hprovex)
      isplitl [Htokex]; { iexact Htokex }; iexact Hpex
    isplitl [Htok1 Hp1]
    · iapply (live_local_slot_res_of_pts env fr.func a1 p1 id1 sz1 al1 v1 ty1 hf1 hlay1 hprov1)
      isplitl [Htok1]; { iexact Htok1 }; iexact Hp1
    isplitr []
    · iapply (live_local_slot_res_of_pts env fr.func a2 p2 id2 sz2 al2 v2 ty2 hf2 hlay2 hprov2)
      isplitl [Htok2]; { iexact Htok2 }; iexact Hp2
    · ipureintro; trivial
  }
  iexact Hpost

theorem std_return_fn_3 {T : Type} [Target T] {hlc : HasLC} {GF : BundledGFunctors}
    [InvGS_gen hlc GF] [BasicMemGS T GF] [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF]
    (hwide : Target.WidePtrWf T) (env : GlobalEnv (BasicMem T)) (TermPost : TerminationInfo → IProp GF)
    (tid : ThreadId) (exits : BbName → Thread (BasicMem T) → IProp GF)
    (callers : SpecList (StackFrame (BasicMem T))) (caller_fr fr : StackFrame (BasicMem T))
    (up : SpecList (ThinPointer (BasicProvenance Unit))) (blk : BasicBlock)
    (nb : BbName) (ub : Option BbName) (caller_ret_ptr : ThinPointer (BasicProvenance Unit))
    (bound r a1 a2 a3 : LocalName) (ret_ptr p1 p2 p3 : ThinPointer (BasicProvenance Unit))
    (ret_ty ty1 ty2 ty3 : Ty) (ret_val v1 v2 v3 : MrValue)
    (ret_id id1 id2 id3 : AllocId) (ret_sz sz1 sz2 sz3 : Size) (ret_al al1 al2 al3 : Align)
    (Post : MrValue → IProp GF)
    (hpop : fr.stack_pop_action = StackPopAction.BackToCaller (some nb) ub caller_ret_ptr)
    (hblk : fr.func.blocks.get fr.next_block = some blk)
    (heq : (fr.next_stmt == blk.statements.len) = true) (hterm : blk.terminator = .Return)
    (hr_eq : fr.func.ret = r) (hne01 : r ≠ a1) (hne02 : r ≠ a2) (hne03 : r ≠ a3)
    (hlive : LiveLocals bound fr.locals [(r, ret_ptr), (a1, p1), (a2, p2), (a3, p3)])
    (hret : fr.func.locals.get r = some ret_ty) (hf1 : fr.func.locals.get a1 = some ty1)
    (hf2 : fr.func.locals.get a2 = some ty2) (hf3 : fr.func.locals.get a3 = some ty3)
    (hprov0 : ret_ptr.provenance = some (ret_id, ())) (hprov1 : p1.provenance = some (id1, ()))
    (hprov2 : p2.provenance = some (id2, ())) (hprov3 : p3.provenance = some (id3, ()))
    (hlay0 : ret_ty.layout? T = some (.Sized ret_sz ret_al)) (hlay1 : ty1.layout? T = some (.Sized sz1 al1))
    (hlay2 : ty2.layout? T = some (.Sized sz2 al2)) (hlay3 : ty3.layout? T = some (.Sized sz3 al3))
    (hwf0 : ret_ty.Wf T env.prog) (hno0 : ret_ty.hasNoSafePtrs = true) :
    stackSlotTok T ret_id .Stack ret_ptr.addr ret_sz ret_al ∗
    live_place_pts T env { ptr := ret_ptr.widen none, aligned := true } (.own 1) ret_val ret_ty ∗
    stackSlotTok T id1 .Stack p1.addr sz1 al1 ∗
    live_place_pts T env { ptr := p1.widen none, aligned := true } (.own 1) v1 ty1 ∗
    stackSlotTok T id2 .Stack p2.addr sz2 al2 ∗
    live_place_pts T env { ptr := p2.widen none, aligned := true } (.own 1) v2 ty2 ∗
    stackSlotTok T id3 .Stack p3.addr sz3 al3 ∗
    live_place_pts T env { ptr := p3.widen none, aligned := true } (.own 1) v3 ty3 ∗
    live_place_pts_uninit T env { ptr := caller_ret_ptr.widen none, aligned := true } (.own 1) ret_ty ∗
    (∀ ret_val caller_th',
      ⌜Thread.jumpToBlock { stack := callers ++ [caller_fr], state := .Enabled, unwind_payloads := up } nb = .ret caller_th'⌝ -∗
      Post ret_val -∗
      live_place_pts T env { ptr := caller_ret_ptr.widen none, aligned := true } (.own 1) ret_val ret_ty -∗
      threadWP env TermPost tid caller_th') ∗
    Post ret_val ⊢
      cfg_region_wp env TermPost tid exits
        { stack := callers ++ [caller_fr] ++ [fr], state := .Enabled, unwind_payloads := up } := by
  have hloc0 : fr.locals.get r = some ret_ptr := hlive.get (by live_mem)
  have hperm := hlive.perm_ret (ret := r) (ptr := ret_ptr) [(a1, p1), (a2, p2), (a3, p3)]
    (by simp) (by
      rw [std_removeLocal_cons_eq, std_removeLocal_cons_ne hne01.symm, std_removeLocal_cons_ne hne02.symm, std_removeLocal_cons_ne hne03.symm, std_removeLocal_nil])
  rw [← hr_eq] at hloc0 hret hperm
  iintro ⟨Htok0, Hp0, Htok1, Hp1, Htok2, Hp2, Htok3, Hp3, Hdst, Hcont, Hpost⟩
  iapply (live_wp_return_fn_live hwide env TermPost tid exits caller_fr fr callers up blk nb ub
    caller_ret_ptr ret_ptr ret_ty ret_val ret_id ret_sz ret_al [(a1, p1), (a2, p2), (a3, p3)] Post
    hblk heq hterm hpop hret hloc0 hperm hprov0 hlay0 hwf0 hno0)
  isplitl [Htok0]; { iexact Htok0 }; isplitl [Hp0]; { iexact Hp0 }
  isplitl [Hdst]; { iexact Hdst }; isplitl [Hcont]; { iexact Hcont }
  isplitr [Hpost]; {
    dsimp only [listSep]
    isplitl [Htok1 Hp1]
    · iapply (live_local_slot_res_of_pts env fr.func a1 p1 id1 sz1 al1 v1 ty1 hf1 hlay1 hprov1)
      isplitl [Htok1]; { iexact Htok1 }; iexact Hp1
    isplitl [Htok2 Hp2]
    · iapply (live_local_slot_res_of_pts env fr.func a2 p2 id2 sz2 al2 v2 ty2 hf2 hlay2 hprov2)
      isplitl [Htok2]; { iexact Htok2 }; iexact Hp2
    isplitr []
    · iapply (live_local_slot_res_of_pts env fr.func a3 p3 id3 sz3 al3 v3 ty3 hf3 hlay3 hprov3)
      isplitl [Htok3]; { iexact Htok3 }; iexact Hp3
    · ipureintro; trivial
  }
  iexact Hpost

private theorem std_live_fn_spec_layoutField {T : Type} [Target T] (hwide : Target.WidePtrWf T)
    (hptrSize : Target.ptrSize T = ⟨8⟩)
    {hlc : HasLC} {GF : BundledGFunctors} [InvGS_gen hlc GF] [BasicMemGS T GF]
    [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF]
    (env : GlobalEnv (BasicMem T)) (TermPost : TerminationInfo → IProp GF)
    (func : Function) (b0 : BbName) (field : Nat) (foff : Offset)
    (field_ty : Ty) (fieldSz : Size) (fieldAl : Align)
    (p_ptr : Pointer (BasicProvenance Unit)) (dq : DFrac) (sz al : Int) (outVal : MrValue)
    (hstart : func.start = b0) (hargs : func.args = [ln 1]) (hret : func.ret = ln 0)
    (hwf_fn : Function.Wf T func env.prog) (hwf_lay : stdLayoutTy.Wf T env.prog)
    (hf0 : func.locals.get (ln 0) = some field_ty) (hf1 : func.locals.get (ln 1) = some stdLayoutRefTy)
    (hno_fld : field_ty.hasNoSafePtrs = true)
    (hfield : [(⟨8⟩, u64Ty), (⟨0⟩, stdAlignTy)][field]? = some (foff, field_ty))
    (hval_get : [.Int sz, stdAlignVal al][field]? = some outVal)
    (hlay_fld : field_ty.layout? T = some (.Sized fieldSz fieldAl))
    (hle : foff.raw ≤ 16) (hinb_off : SpecInt.inBounds foff.bytes .Signed ⟨8⟩ = true)
    (hbb0 : func.blocks.get b0 = some ⟨
      [.Validate (.Local (ln 1)) true,
       .Assign (.Local (ln 0)) (.Load (.Field (.Deref (.Load (.Local (ln 1))) stdLayoutTy) (Int.ofNat field)))],
      .Return, .Regular⟩) :
    let p : MrPlace := { ptr := p_ptr, aligned := true };
    ⊢ live_fn_spec env TermPost func
        (fun args => iprop(⌜args = [(.Ptr p_ptr, stdLayoutRefTy)] ∧ p_ptr.metadata = none ∧
            0 < p_ptr.thin_pointer.addr ∧ (⟨3⟩ : Align).isAligned p_ptr.thin_pointer.addr = true ∧
            SpecInt.inBounds (p_ptr.thin_pointer.addr + 16) .Unsigned (Target.ptrSize T) = true ∧
            IsValidStdAlign al⌝ ∗
          live_place_pts T env p dq (stdLayoutVal sz al) stdLayoutTy ∗ live_place_inbounds T p ⟨16⟩))
        (fun rv => iprop(⌜rv = outVal⌝ ∗
          live_place_pts T env p dq (stdLayoutVal sz al) stdLayoutTy ∗ live_place_inbounds T p ⟨16⟩)) := by
  intro p
  have hwf_fld : field_ty.Wf T env.prog := (Function.wf_locals_get hwf_fn hf0).1
  have hwf_ref : stdLayoutRefTy.Wf T env.prog := (Function.wf_locals_get hwf_fn hf1).1
  have hlay_ref : stdLayoutRefTy.layout? T = some (.Sized (Target.ptrSize T) (Target.ptrAlign T)) := rfl
  have hlay_tot : stdLayoutTy.layout? T = some (.Sized ⟨16⟩ ⟨3⟩) := stdLayoutTy_layout? T
  refine std_enter_fn_1 env TermPost func (ln 2) (ln 1) field_ty stdLayoutRefTy fieldSz (Target.ptrSize T)
    fieldAl (Target.ptrAlign T) _ _ hargs (by rw [hret]; exact hf0) hf1
    (by rw [hret]; decide) (by decide) (by rw [hret]; decide) hlay_fld hlay_ref ?_
  intro tid callers caller_fr nb ub caller_ret_ptr up fr_locals ret_ptr p1 id0 id1 v1 ty1
    fr hlive hprov0 hprov1 _ _ _ _
  iintro ⟨⟨%hpre, Hpt, #Hinb_lay⟩, Htok0, Hun0, Htok1, Hp1, Hdst, Hcont⟩
  rcases hpre with ⟨harg, hmeta, hpos_p, hal_p, hinb_p, hal_al⟩
  simp only [List.cons.injEq, Prod.mk.injEq, _root_.and_true] at harg
  rcases harg with ⟨rfl, rfl⟩
  dsimp only [fr]; rw [hstart]
  rw [hret] at hlive
  have hrl0 : func.locals.get func.ret = some field_ty := by rw [hret]; exact hf0
  have hinb_addr : SpecInt.inBounds (p_ptr.thin_pointer.addr + foff.bytes) .Unsigned (Target.ptrSize T) = true := by
    rw [hptrSize] at hinb_p ⊢
    exact std_inBounds_add_le16 p_ptr.thin_pointer.addr foff.bytes hpos_p
      (by simp [Size.bytes]) (by simp [Size.bytes]; exact Int.ofNat_le.mpr hle) hinb_p
  have haligned_flds : ∀ f ∈ ([(⟨8⟩, u64Ty), (⟨0⟩, stdAlignTy)] : List (Offset × Ty)), ∀ (fsz : Size) (fal : Align),
      f.2.layout? T = some (.Sized fsz fal) → fal.isAligned (p_ptr.thin_pointer.addr + f.1.bytes) = true := by
    intro f hfmem fsz fal hflay
    simp only [List.mem_cons, List.not_mem_nil, _root_.or_false] at hfmem
    rcases hfmem with rfl | rfl
    · simp only [Ty.layout?] at hflay
      have hfal : fal = min ⟨3⟩ (Target.intMaxAlign T) :=
        ((LayoutStrategy.Sized.injEq _ _ _ _).mp (Option.some.inj hflay)).2.symm
      subst hfal; exact std_u64Al_isAligned_add_eight hal_p
    · simp only [stdAlignTy_layout?] at hflay
      have hfal : fal = ⟨3⟩ := ((LayoutStrategy.Sized.injEq _ _ _ _).mp (Option.some.inj hflay)).2.symm
      subst hfal; exact std_isAligned_eight_add_zero hal_p
  iapply (live_wp_validate_local_ref_sized hwide (p := p))
  { exact hbb0 }; { rfl }; { rfl }; { exact hf1 }; { exact hlive.get (by live_mem) }; { exact hwf_ref }
  { rfl }; { simp only [p, stdLayoutPointee, hmeta]; rfl }; { exact hlay_tot }
  inext
  isplitl [Hp1]; { iexact Hp1 }
  isplitl [Hpt]; { iexact Hpt }
  isplitl []; { iexact Hinb_lay }
  iintro Hp1 Hpt _; dsimp only [StackFrame.jumpToBlock]
  have hinb_off' : SpecInt.inBounds foff.bytes .Signed (Target.ptrSize T) = true := by rw [hptrSize]; exact hinb_off
  iapply (std_live_wp_assign_field_load_deref_local_uninit hwide (dq_r := .own 1) (dq_p := dq))
  { exact hbb0 }; { rfl }; { rfl }; { exact hf0 }; { exact hlive.get (by live_mem) }; { exact hf1 }; { exact hlive.get (by live_mem) }
  { exact hwf_ref }; { exact hwf_lay }; { exact hwf_fld }; { exact hno_fld }; { rfl }; { exact hmeta }; { exact hlay_tot }
  { simp only [stdLayoutPointee, hmeta]; rfl }; { simp only [stdLayoutPointee, hmeta]; rfl }; { exact hal_p }
  { exact hfield }; { exact hval_get }; { exact hlay_fld }; { exact hle }; { exact hinb_off' }; { exact hinb_addr }; { exact haligned_flds }
  inext
  isplitl [Hun0]; { iexact Hun0 }
  isplitl [Hp1]; { iexact Hp1 }
  isplitl [Hpt]; { dsimp only [p, stdLayoutVal, stdLayoutTy]; iexact Hpt }
  isplitl []; { iexact Hinb_lay }
  iintro Hp0 Hp1 Hpt _
  std_ret1_hb hwide hlive Htok0 Hp0 Htok1 Hp1 Hdst Hcont with hbb0, hret, hrl0, hlay_fld, hwf_fld, hno_fld,
    id1, (.Ptr p_ptr), stdLayoutRefTy, hf1, hlay_ref, hprov1
  isplitr [Hpt]; · ipureintro; rfl
  isplitl [Hpt]; { dsimp only [p, stdLayoutVal, stdLayoutTy]; iexact Hpt }; iexact Hinb_lay

/-- `core::alloc::Layout::size`. -/
theorem std_live_fn_spec_layoutSize {T : Type} [Target T] (hwide : Target.WidePtrWf T)
    (hptrSize : Target.ptrSize T = ⟨8⟩)
    {hlc : HasLC} {GF : BundledGFunctors} [InvGS_gen hlc GF] [BasicMemGS T GF]
    [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF]
    (env : GlobalEnv (BasicMem T)) (TermPost : TerminationInfo → IProp GF)
    (func : Function) (b0 : BbName) (p_ptr : Pointer (BasicProvenance Unit)) (dq : DFrac) (sz al : Int)
    (hstart : func.start = b0) (hargs : func.args = [ln 1]) (hret : func.ret = ln 0)
    (hwf_fn : Function.Wf T func env.prog) (hwf_lay : stdLayoutTy.Wf T env.prog)
    (hf0 : func.locals.get (ln 0) = some u64Ty) (hf1 : func.locals.get (ln 1) = some stdLayoutRefTy)
    (hbb0 : func.blocks.get b0 = some ⟨
      [.Validate (.Local (ln 1)) true,
       .Assign (.Local (ln 0)) (.Load (.Field (.Deref (.Load (.Local (ln 1))) stdLayoutTy) 0))],
      .Return, .Regular⟩) :
    let p : MrPlace := { ptr := p_ptr, aligned := true };
    ⊢ live_fn_spec env TermPost func
        (fun args => iprop(⌜args = [(.Ptr p_ptr, stdLayoutRefTy)] ∧ p_ptr.metadata = none ∧
            0 < p_ptr.thin_pointer.addr ∧ (⟨3⟩ : Align).isAligned p_ptr.thin_pointer.addr = true ∧
            SpecInt.inBounds (p_ptr.thin_pointer.addr + 16) .Unsigned (Target.ptrSize T) = true ∧
            IsValidStdAlign al⌝ ∗
          live_place_pts T env p dq (stdLayoutVal sz al) stdLayoutTy ∗ live_place_inbounds T p ⟨16⟩))
        (fun rv => iprop(⌜rv = .Int sz⌝ ∗
          live_place_pts T env p dq (stdLayoutVal sz al) stdLayoutTy ∗ live_place_inbounds T p ⟨16⟩)) := by
  exact std_live_fn_spec_layoutField hwide hptrSize env TermPost func b0 0 ⟨8⟩ u64Ty ⟨8⟩ (min ⟨3⟩ (Target.intMaxAlign T))
    p_ptr dq sz al (.Int sz) hstart hargs hret hwf_fn hwf_lay hf0 hf1 (by simp [u64Ty, Ty.hasNoSafePtrs])
    rfl rfl rfl (by decide) (by decide) hbb0

/-- `core::alloc::Layout::alignment`. -/
theorem std_live_fn_spec_layoutAlignment {T : Type} [Target T] (hwide : Target.WidePtrWf T)
    (hptrSize : Target.ptrSize T = ⟨8⟩)
    {hlc : HasLC} {GF : BundledGFunctors} [InvGS_gen hlc GF] [BasicMemGS T GF]
    [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF]
    (env : GlobalEnv (BasicMem T)) (TermPost : TerminationInfo → IProp GF)
    (func : Function) (b0 : BbName) (p_ptr : Pointer (BasicProvenance Unit)) (dq : DFrac) (sz al : Int)
    (hstart : func.start = b0) (hargs : func.args = [ln 1]) (hret : func.ret = ln 0)
    (hwf_fn : Function.Wf T func env.prog) (hwf_lay : stdLayoutTy.Wf T env.prog)
    (hf0 : func.locals.get (ln 0) = some stdAlignTy) (hf1 : func.locals.get (ln 1) = some stdLayoutRefTy)
    (hbb0 : func.blocks.get b0 = some ⟨
      [.Validate (.Local (ln 1)) true,
       .Assign (.Local (ln 0)) (.Load (.Field (.Deref (.Load (.Local (ln 1))) stdLayoutTy) 1))],
      .Return, .Regular⟩) :
    let p : MrPlace := { ptr := p_ptr, aligned := true };
    ⊢ live_fn_spec env TermPost func
        (fun args => iprop(⌜args = [(.Ptr p_ptr, stdLayoutRefTy)] ∧ p_ptr.metadata = none ∧
            0 < p_ptr.thin_pointer.addr ∧ (⟨3⟩ : Align).isAligned p_ptr.thin_pointer.addr = true ∧
            SpecInt.inBounds (p_ptr.thin_pointer.addr + 16) .Unsigned (Target.ptrSize T) = true ∧
            IsValidStdAlign al⌝ ∗
          live_place_pts T env p dq (stdLayoutVal sz al) stdLayoutTy ∗ live_place_inbounds T p ⟨16⟩))
        (fun rv => iprop(⌜rv = stdAlignVal al⌝ ∗
          live_place_pts T env p dq (stdLayoutVal sz al) stdLayoutTy ∗ live_place_inbounds T p ⟨16⟩)) := by
  exact std_live_fn_spec_layoutField hwide hptrSize env TermPost func b0 1 ⟨0⟩ stdAlignTy ⟨8⟩ ⟨3⟩
    p_ptr dq sz al (stdAlignVal al) hstart hargs hret hwf_fn hwf_lay hf0 hf1 stdAlignTy_hasNoSafePtrs
    rfl rfl (stdAlignTy_layout? T) (by decide) (by decide) hbb0

/-- `core::intrinsics::size_of_val` for a sized `elemTy` with `sz.bytes ≤ stdIsizeMax`. -/
theorem std_live_fn_spec_intrinsicSizeOfVal {T : Type} [Target T] (hwide : Target.WidePtrWf T)
    (hptrSize : Target.ptrSize T = ⟨8⟩)
    {hlc : HasLC} {GF : BundledGFunctors} [InvGS_gen hlc GF] [BasicMemGS T GF]
    [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF]
    (env : GlobalEnv (BasicMem T)) (TermPost : TerminationInfo → IProp GF)
    (func : Function) (t2 : LocalName) (b0 b1 : BbName) (elemTy : Ty) (sz : Size) (al : Align)
    (ptr : Pointer (BasicProvenance Unit))
    (hwf_fn : Function.Wf T func env.prog) (hstart : func.start = b0)
    (hargs : func.args = [ln 1]) (hret : func.ret = ln 0)
    (ht2_ge : compare (ln 2) t2 ≠ .gt) (hne0t2 : ln 0 ≠ t2) (hne1t2 : ln 1 ≠ t2)
    (hf0 : func.locals.get (ln 0) = some u64Ty) (hf1 : func.locals.get (ln 1) = some stdThinRawTy)
    (hft2 : func.locals.get t2 = some unitTy)
    (hlay : elemTy.layout? T = some (.Sized sz al)) (hsz_le : sz.bytes ≤ stdIsizeMax)
    (hmeta : ptr.metadata = none)
    (hbb0 : func.blocks.get b0 = some ⟨
      [.Validate (.Local (ln 1)) true, .StorageLive t2],
      .Intrinsic .Assume [.BinOp (.Rel .Le) (.UnOp (.ComputeSize elemTy) (.UnOp .GetMetadata (.Load (.Local (ln 1)))))
        (.Constant (.Int stdIsizeMax) u64Ty)] (.Local t2) (some b1), .Regular⟩)
    (hbb1 : func.blocks.get b1 = some ⟨
      [.StorageDead t2,
       .Assign (.Local (ln 0)) (.UnOp (.ComputeSize elemTy) (.UnOp .GetMetadata (.Load (.Local (ln 1)))))],
      .Return, .Regular⟩) :
    ⊢ live_fn_spec env TermPost func
        (fun args => iprop(⌜args = [(.Ptr ptr, stdThinRawTy)]⌝))
        (fun rv => iprop(⌜rv = .Int sz.bytes⌝)) := by
  have hwf_u64 : u64Ty.Wf T env.prog := (Function.wf_locals_get hwf_fn hf0).1
  have hwf_ptr : stdThinRawTy.Wf T env.prog := (Function.wf_locals_get hwf_fn hf1).1
  have hwf_unit : unitTy.Wf T env.prog := (Function.wf_locals_get hwf_fn hft2).1
  have hno_u64 : u64Ty.hasNoSafePtrs = true := by simp [u64Ty, Ty.hasNoSafePtrs]
  have hno_ptr : stdThinRawTy.hasNoSafePtrs = true := by simp [Ty.hasNoSafePtrs, PtrType.safePointee]
  let u64Al : Align := min ⟨3⟩ (Target.intMaxAlign T)
  have hlay_u64 : u64Ty.layout? T = some (.Sized ⟨8⟩ u64Al) := rfl
  have hlay_ptr : stdThinRawTy.layout? T = some (.Sized (Target.ptrSize T) (Target.ptrAlign T)) := std_rawPtr_layout?_none T
  have hlay_unit : unitTy.layout? T = some (.Sized ⟨0⟩ ⟨0⟩) := rfl
  have hsz_unit := ty_wf_layout_sized_validSize T env.prog unitTy ⟨0⟩ ⟨0⟩ hwf_unit hlay_unit
  have hrep_sz : (IntType.usizeTy T).canRepresent sz.bytes = true := by
    rw [IntType.usizeTy, hptrSize]; change u64IntTy.canRepresent sz.bytes = true
    rw [u64_canRepresent_iff]; refine ⟨by simp [Size.bytes], ?_⟩
    unfold stdIsizeMax at hsz_le; simp only [Size.bytes] at hsz_le ⊢; omega
  have hrep_max : (IntType.usizeTy T).canRepresent stdIsizeMax = true := by
    rw [IntType.usizeTy, hptrSize]; decide
  have hu64_eq : u64Ty = .Int (IntType.usizeTy T) := by rw [IntType.usizeTy, hptrSize]; rfl
  refine std_enter_fn_1 env TermPost func (ln 2) (ln 1) u64Ty stdThinRawTy ⟨8⟩ (Target.ptrSize T)
    u64Al (Target.ptrAlign T) _ _ hargs (by rw [hret]; exact hf0) hf1
    (by rw [hret]; decide) (by decide) (by rw [hret]; decide) hlay_u64 hlay_ptr ?_
  intro tid callers caller_fr nb ub caller_ret_ptr up fr_locals ret_ptr p1 id0 id1 v1 ty1
    fr hlive hprov0 hprov1 _ _ _ _
  iintro ⟨%harg, Htok0, Hun0, Htok1, Hp1, Hdst, Hcont⟩
  simp only [List.cons.injEq, Prod.mk.injEq, _root_.and_true] at harg
  rcases harg with ⟨rfl, rfl⟩
  dsimp only [fr]; rw [hstart]; rw [hret] at hlive
  have hrl0 : func.locals.get func.ret = some u64Ty := by rw [hret]; exact hf0
  std_val_hb hwide hlive hwf_ptr Hp1 hno_ptr at hbb0, hf1
  std_sl_hl hlive pt2 idt2 hprov_t2 Htok_t2 Hun_t2 at t2 with hbb0, hft2, hsz_unit
  iapply (std_cfg_region_wp_assume_bool hwide)
  { exact hbb0 }; { rfl }; { rfl }; { exact hft2 }; { exact hlive.get (by live_mem) }; { exact hwf_unit }
  · simpa [hu64_eq] using std_iwp_evalValue_computeSize_getMetadata_le_isizeMax env TermPost tid (callers ++ [caller_fr]) _ up
      (ln 1) elemTy (.Raw .None) sz al p1 (.own 1) ptr hf1 (hlive.get (by live_mem)) hwf_ptr rfl rfl hmeta hlay hsz_le hrep_max
  inext
  isplitl [Hun_t2]; { iexact Hun_t2 }
  isplitl [Hp1]; { iexact Hp1 }
  iintro Hpt2 Hp1; dsimp only [StackFrame.jumpToBlock]
  std_sd_hb hlive Htok_t2 Hpt2 at t2 with hbb1, hft2
  iapply (std_live_wp_assign_computeSize_getMetadata_local_uninit hwide)
  { exact hbb1 }; { rfl }; { rfl }; { rw [← hu64_eq]; exact hf0 }; { exact hlive.get (by live_mem) }
  { exact hf1 }; { exact hlive.get (by live_mem) }; { rw [← hu64_eq]; exact hwf_u64 }; { exact hwf_ptr }
  { rfl }; { rfl }; { exact hmeta }; { exact hlay }; { exact hrep_sz }
  inext
  isplitl [Hun0]; { rw [← hu64_eq]; iexact Hun0 }
  isplitl [Hp1]; { iexact Hp1 }
  rw [← hu64_eq]; iintro Hp0 Hp1
  std_ret1_hb hwide hlive Htok0 Hp0 Htok1 Hp1 Hdst Hcont with hbb1, hret, hrl0, hlay_u64, hwf_u64, hno_u64,
    id1, (.Ptr ptr), stdThinRawTy, hf1, hlay_ptr, hprov1
  ipureintro; rfl

/-- `core::intrinsics::align_of_val` for a sized `elemTy` with `al.bytes ≤ stdIsizeMax`. -/
theorem std_live_fn_spec_intrinsicAlignOfVal {T : Type} [Target T] (hwide : Target.WidePtrWf T)
    (hptrSize : Target.ptrSize T = ⟨8⟩)
    {hlc : HasLC} {GF : BundledGFunctors} [InvGS_gen hlc GF] [BasicMemGS T GF]
    [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF]
    (env : GlobalEnv (BasicMem T)) (TermPost : TerminationInfo → IProp GF)
    (func : Function) (t2 : LocalName) (b0 b1 : BbName) (elemTy : Ty) (sz : Size) (al : Align)
    (ptr : Pointer (BasicProvenance Unit))
    (hwf_fn : Function.Wf T func env.prog) (hstart : func.start = b0)
    (hargs : func.args = [ln 1]) (hret : func.ret = ln 0)
    (ht2_ge : compare (ln 2) t2 ≠ .gt) (hne0t2 : ln 0 ≠ t2) (hne1t2 : ln 1 ≠ t2)
    (hf0 : func.locals.get (ln 0) = some u64Ty) (hf1 : func.locals.get (ln 1) = some stdThinRawTy)
    (hft2 : func.locals.get t2 = some unitTy)
    (assumeOp : UnOp)
    (hlay : elemTy.layout? T = some (.Sized sz al)) (hsz_le : sz.bytes ≤ stdIsizeMax) (hal_le : al.bytes ≤ stdIsizeMax)
    (hmeta : ptr.metadata = none) (hassume : assumeOp = .ComputeSize elemTy ∨ assumeOp = .ComputeAlign elemTy)
    (hbb0 : func.blocks.get b0 = some ⟨
      [.Validate (.Local (ln 1)) true, .StorageLive t2],
      .Intrinsic .Assume [.BinOp (.Rel .Le) (.UnOp assumeOp (.UnOp .GetMetadata (.Load (.Local (ln 1)))))
        (.Constant (.Int stdIsizeMax) u64Ty)] (.Local t2) (some b1), .Regular⟩)
    (hbb1 : func.blocks.get b1 = some ⟨
      [.StorageDead t2,
       .Assign (.Local (ln 0)) (.UnOp (.ComputeAlign elemTy) (.UnOp .GetMetadata (.Load (.Local (ln 1)))))],
      .Return, .Regular⟩) :
    ⊢ live_fn_spec env TermPost func
        (fun args => iprop(⌜args = [(.Ptr ptr, stdThinRawTy)]⌝))
        (fun rv => iprop(⌜rv = .Int al.bytes⌝)) := by
  have hwf_u64 : u64Ty.Wf T env.prog := (Function.wf_locals_get hwf_fn hf0).1
  have hwf_ptr : stdThinRawTy.Wf T env.prog := (Function.wf_locals_get hwf_fn hf1).1
  have hwf_unit : unitTy.Wf T env.prog := (Function.wf_locals_get hwf_fn hft2).1
  have hno_u64 : u64Ty.hasNoSafePtrs = true := by simp [u64Ty, Ty.hasNoSafePtrs]
  have hno_ptr : stdThinRawTy.hasNoSafePtrs = true := by simp [Ty.hasNoSafePtrs, PtrType.safePointee]
  let u64Al : Align := min ⟨3⟩ (Target.intMaxAlign T)
  have hlay_u64 : u64Ty.layout? T = some (.Sized ⟨8⟩ u64Al) := rfl
  have hlay_ptr : stdThinRawTy.layout? T = some (.Sized (Target.ptrSize T) (Target.ptrAlign T)) := std_rawPtr_layout?_none T
  have hlay_unit : unitTy.layout? T = some (.Sized ⟨0⟩ ⟨0⟩) := rfl
  have hsz_unit := ty_wf_layout_sized_validSize T env.prog unitTy ⟨0⟩ ⟨0⟩ hwf_unit hlay_unit
  have hrep_al : (IntType.usizeTy T).canRepresent al.bytes = true := by
    rw [IntType.usizeTy, hptrSize]; change u64IntTy.canRepresent al.bytes = true
    rw [u64_canRepresent_iff]
    have hpos : 0 ≤ al.bytes := by unfold Align.bytes; exact Int.natCast_nonneg _
    unfold stdIsizeMax at hal_le; exact ⟨hpos, by omega⟩
  have hrep_max : (IntType.usizeTy T).canRepresent stdIsizeMax = true := by
    rw [IntType.usizeTy, hptrSize]; decide
  have hu64_eq : u64Ty = .Int (IntType.usizeTy T) := by rw [IntType.usizeTy, hptrSize]; rfl
  refine std_enter_fn_1 env TermPost func (ln 2) (ln 1) u64Ty stdThinRawTy ⟨8⟩ (Target.ptrSize T)
    u64Al (Target.ptrAlign T) _ _ hargs (by rw [hret]; exact hf0) hf1
    (by rw [hret]; decide) (by decide) (by rw [hret]; decide) hlay_u64 hlay_ptr ?_
  intro tid callers caller_fr nb ub caller_ret_ptr up fr_locals ret_ptr p1 id0 id1 v1 ty1
    fr hlive hprov0 hprov1 _ _ _ _
  iintro ⟨%harg, Htok0, Hun0, Htok1, Hp1, Hdst, Hcont⟩
  simp only [List.cons.injEq, Prod.mk.injEq, _root_.and_true] at harg
  rcases harg with ⟨rfl, rfl⟩
  dsimp only [fr]; rw [hstart]; rw [hret] at hlive
  have hrl0 : func.locals.get func.ret = some u64Ty := by rw [hret]; exact hf0
  std_val_hb hwide hlive hwf_ptr Hp1 hno_ptr at hbb0, hf1
  std_sl_hl hlive pt2 idt2 hprov_t2 Htok_t2 Hun_t2 at t2 with hbb0, hft2, hsz_unit
  iapply (std_cfg_region_wp_assume_bool hwide)
  { exact hbb0 }; { rfl }; { rfl }; { exact hft2 }; { exact hlive.get (by live_mem) }; { exact hwf_unit }
  · rcases hassume with rfl | rfl
    · simpa [hu64_eq] using std_iwp_evalValue_computeSize_getMetadata_le_isizeMax env TermPost tid (callers ++ [caller_fr]) _ up
        (ln 1) elemTy (.Raw .None) sz al p1 (.own 1) ptr hf1 (hlive.get (by live_mem)) hwf_ptr rfl rfl hmeta hlay hsz_le hrep_max
    · simpa [hu64_eq] using std_iwp_evalValue_computeAlign_getMetadata_le_isizeMax env TermPost tid (callers ++ [caller_fr]) _ up
        (ln 1) elemTy (.Raw .None) sz al p1 (.own 1) ptr hf1 (hlive.get (by live_mem)) hwf_ptr rfl rfl hmeta hlay hal_le hrep_max
  inext
  isplitl [Hun_t2]; { iexact Hun_t2 }
  isplitl [Hp1]; { iexact Hp1 }
  iintro Hpt2 Hp1; dsimp only [StackFrame.jumpToBlock]
  std_sd_hb hlive Htok_t2 Hpt2 at t2 with hbb1, hft2
  iapply (std_live_wp_assign_computeAlign_getMetadata_local_uninit hwide)
  { exact hbb1 }; { rfl }; { rfl }; { rw [← hu64_eq]; exact hf0 }; { exact hlive.get (by live_mem) }
  { exact hf1 }; { exact hlive.get (by live_mem) }; { rw [← hu64_eq]; exact hwf_u64 }; { exact hwf_ptr }
  { rfl }; { rfl }; { exact hmeta }; { exact hlay }; { exact hrep_al }
  inext
  isplitl [Hun0]; { rw [← hu64_eq]; iexact Hun0 }
  isplitl [Hp1]; { iexact Hp1 }
  rw [← hu64_eq]; iintro Hp0 Hp1
  std_ret1_hb hwide hlive Htok0 Hp0 Htok1 Hp1 Hdst Hcont with hbb1, hret, hrl0, hlay_u64, hwf_u64, hno_u64,
    id1, (.Ptr ptr), stdThinRawTy, hf1, hlay_ptr, hprov1
  ipureintro; rfl

private theorem std_step_opt_validate_goto {T : Type} [Target T] (hwide : Target.WidePtrWf T)
    {hlc : HasLC} {GF : BundledGFunctors} [InvGS_gen hlc GF] [BasicMemGS T GF] [OutputGS GF]
    [ThreadStatusGS GF] [ParLockGS GF]
    (env : GlobalEnv (BasicMem T)) (TermPost : TerminationInfo → IProp GF) (tid : ThreadId)
    (exits : BbName → Thread (BasicMem T) → IProp GF) (callers : SpecList (StackFrame (BasicMem T)))
    (fr : StackFrame (BasicMem T)) (up : SpecList (ThinPointer (BasicProvenance Unit)))
    (blk : BasicBlock) (stmts : List Statement) (loc : LocalName) (b_next : BbName)
    (loc_ty : Ty) (loc_ptr : ThinPointer (BasicProvenance Unit)) (v : MrValue)
    (hbb : fr.func.blocks.get fr.next_block = some blk) (hstmts : blk.statements = stmts)
    (hnext0 : fr.next_stmt = 0) (hterm : blk.terminator = .Goto b_next)
    (hopt : stmts = [] ∨ stmts = [.Validate (.Local loc) false])
    (hfloc : fr.func.locals.get loc = some loc_ty) (hloc : fr.locals.get loc = some loc_ptr)
    (hwf : loc_ty.Wf T env.prog) (hno : loc_ty.hasNoSafePtrs = true) :
    ▷ (live_place_pts T env { ptr := loc_ptr.widen none, aligned := true } (.own 1) v loc_ty ∗
        (live_place_pts T env { ptr := loc_ptr.widen none, aligned := true } (.own 1) v loc_ty -∗
          cfg_region_wp env TermPost tid exits
            { stack := callers ++ [fr.jumpToBlock b_next], state := .Enabled, unwind_payloads := up })) ⊢
      cfg_region_wp env TermPost tid exits { stack := callers ++ [fr], state := .Enabled, unwind_payloads := up } := by
  iintro ⟨Hp, Hk⟩
  rcases hopt with rfl | rfl
  · iapply (live_wp_goto env TermPost tid exits callers fr up blk b_next hbb (by simp [hnext0, hstmts]; decide) hterm)
    inext; iapply Hk $$ Hp
  · iapply (live_wp_validate_local_noSafePtrs hwide env TermPost tid exits callers fr up blk loc false loc_ty loc_ptr v
      hbb (by rw [hnext0, hstmts]; simp [SpecList.len]) (by rw [hnext0, hstmts]; rfl) hfloc hloc hwf hno)
    inext; isplitl [Hp]; { iexact Hp }; iintro Hp
    iapply (live_wp_goto env TermPost tid exits callers { fr with next_stmt := fr.next_stmt + 1 } up blk b_next
      hbb (by rw [hnext0, hstmts]; simp [SpecList.len]) hterm)
    inext; dsimp only [StackFrame.jumpToBlock]; iapply Hk $$ Hp

macro "std_opt_val_goto" hwide:ident hlive:ident hwf:ident hpts:ident hno:term
    "at" hb:term "," hl:term "," hopt:term : tactic => `(tactic| (
  iapply (std_step_opt_validate_goto $hwide)
  { exact $hb }; { rfl }; { rfl }; { rfl }; { exact $hopt }
  { exact $hl }; { exact ($hlive).get (by live_mem) }; { exact $hwf }; { exact $hno }
  inext; isplitl [$hpts]; { iexact $hpts }; iintro $hpts:ident; dsimp only [StackFrame.jumpToBlock]))

/-- `core::mem::size_of_val_raw` and `core::mem::align_of_val_raw` wrapper calling the corresponding intrinsic. -/
theorem std_live_fn_spec_sizeOrAlignOfValRaw {T : Type} [Target T] (hwide : Target.WidePtrWf T)
    {hlc : HasLC} {GF : BundledGFunctors} [InvGS_gen hlc GF] [BasicMemGS T GF]
    [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF]
    (env : GlobalEnv (BasicMem T)) (TermPost : TerminationInfo → IProp GF)
    (func intrFn : Function) (intrName : FnName) (t2 : LocalName)
    (b0 b1 b3 : BbName) (b3_stmts : List Statement) (ub0 : Option BbName)
    (intrPtr : ThinPointer (BasicProvenance Unit)) (ptr : Pointer (BasicProvenance Unit)) (outVal : Int)
    (hwf_fn : Function.Wf T func env.prog) (hstart : func.start = b0)
    (hargs : func.args = [ln 1]) (hret : func.ret = ln 0)
    (ht2_ge : compare (ln 2) t2 ≠ .gt) (hne0t2 : ln 0 ≠ t2) (hne1t2 : ln 1 ≠ t2)
    (hf0 : func.locals.get (ln 0) = some u64Ty) (hf1 : func.locals.get (ln 1) = some stdThinRawTy)
    (hft2 : func.locals.get t2 = some stdThinRawTy)
    (hbb0 : func.blocks.get b0 = some ⟨
      [.Validate (.Local (ln 1)) true, .StorageLive t2, .Assign (.Local t2) (.Load (.Local (ln 1)))],
      .Call (.Constant (.FnPointer intrName) stdFnPtrTy) func.calling_convention
        [.InPlace (.Local t2)] (.Local (ln 0)) (some b3) ub0, .Regular⟩)
    (hbb3 : func.blocks.get b3 = some ⟨b3_stmts, .Goto b1, .Regular⟩)
    (hb3 : b3_stmts = [] ∨ b3_stmts = [.Validate (.Local (ln 0)) false])
    (hbb1 : func.blocks.get b1 = some ⟨[.StorageDead t2], .Return, .Regular⟩)
    (hintr_ptr : env.fn_ptrs.get intrName = some intrPtr)
    (hintr_from : (env.fnFromPtr (.Ptr (intrPtr.widen none))).run = .ret (.ok intrFn))
    (hintr_wf : Function.Wf T intrFn env.prog) (hintr_vsz : intrFn.localsValidSize T = true)
    (hintr_conv : func.calling_convention = intrFn.calling_convention)
    (hintr_ret : intrFn.locals.get intrFn.ret = some u64Ty)
    (hintr_args : intrFn.args = [ln 1]) (hintr_a1 : intrFn.locals.get (ln 1) = some stdThinRawTy) :
    live_fn_spec env TermPost intrFn
        (fun args => iprop(⌜args = [(.Ptr ptr, stdThinRawTy)]⌝))
        (fun rv => iprop(⌜rv = .Int outVal⌝)) ⊢
      live_fn_spec env TermPost func
        (fun args => iprop(⌜args = [(.Ptr ptr, stdThinRawTy)]⌝))
        (fun rv => iprop(⌜rv = .Int outVal⌝)) := by
  have hwf_u64 : u64Ty.Wf T env.prog := (Function.wf_locals_get hwf_fn hf0).1
  have hwf_ptr : stdThinRawTy.Wf T env.prog := (Function.wf_locals_get hwf_fn hf1).1
  have hno_u64 : u64Ty.hasNoSafePtrs = true := by simp [u64Ty, Ty.hasNoSafePtrs]
  have hno_ptr : stdThinRawTy.hasNoSafePtrs = true := by simp [Ty.hasNoSafePtrs, PtrType.safePointee]
  let u64Al : Align := min ⟨3⟩ (Target.intMaxAlign T)
  have hlay_u64 : u64Ty.layout? T = some (.Sized ⟨8⟩ u64Al) := rfl
  have hlay_ptr : stdThinRawTy.layout? T = some (.Sized (Target.ptrSize T) (Target.ptrAlign T)) := std_rawPtr_layout?_none T
  have hsz_ptr := ty_wf_layout_sized_validSize T env.prog stdThinRawTy _ _ hwf_ptr hlay_ptr
  apply std_live_fn_spec_ctx_intro
  refine std_enter_fn_1 env TermPost func (ln 2) (ln 1) u64Ty stdThinRawTy ⟨8⟩ (Target.ptrSize T)
    u64Al (Target.ptrAlign T) _ _ hargs (by rw [hret]; exact hf0) hf1
    (by rw [hret]; decide) (by decide) (by rw [hret]; decide) hlay_u64 hlay_ptr ?_
  intro tid callers caller_fr nb ub caller_ret_ptr up fr_locals ret_ptr p1 id0 id1 v1 ty1
    fr hlive hprov0 hprov1 _ _ _ _
  iintro ⟨⟨#Hintr, %harg⟩, Htok0, Hun0, Htok1, Hp1, Hdst, Hcont⟩
  simp only [List.cons.injEq, Prod.mk.injEq, _root_.and_true] at harg
  rcases harg with ⟨rfl, rfl⟩
  dsimp only [fr]; rw [hstart]; rw [hret] at hlive
  have hrl0 : func.locals.get func.ret = some u64Ty := by rw [hret]; exact hf0
  std_val_hb hwide hlive hwf_ptr Hp1 hno_ptr at hbb0, hf1
  std_sl_hl hlive pt2 idt2 hprov_t2 Htok_t2 Hun_t2 at t2 with hbb0, hft2, hsz_ptr
  std_load_un_hb hwide hlive Hun_t2 Hp1 Hpt2 with hbb0, hft2, hf1, hwf_ptr, hno_ptr
  iapply (std_live_wp_call_1 hwide env TermPost tid _ (callers ++ [caller_fr]) _ up _ intrName stdFnPtrTy
    func.calling_convention t2 (ln 0) b3 ub0 intrFn intrPtr pt2 ret_ptr stdThinRawTy stdThinRawTy u64Ty
    (ln 1) (.Ptr ptr)
    (fun args => iprop(⌜args = [(.Ptr ptr, stdThinRawTy)]⌝))
    (fun rv => iprop(⌜rv = .Int outVal⌝)))
  { exact hbb0 }; { rfl }; { rfl }; { exact hft2 }; { exact hlive.get (by live_mem) }; { exact hwf_ptr }; { exact hno_ptr }
  { exact hf0 }; { exact hlive.get (by live_mem) }; { exact hintr_ptr }; { exact hintr_from }; { exact hintr_wf }
  { exact hintr_vsz }; { exact hintr_conv }; { exact hintr_ret }; { exact std_abi_self_u64 }
  { exact hintr_args }; { exact hintr_a1 }; { exact std_abi_self_rawPtr .None (Or.inl rfl) }
  inext
  isplitl [Hun0]; { iexact Hun0 }
  isplitl [Hpt2]; { iexact Hpt2 }
  isplitl []; { ipureintro; rfl }
  isplitl [Hintr]; { iexact Hintr }
  iintro %rv %hrv _ Hp0 Hpt2; subst hrv; dsimp only [StackFrame.jumpToBlock]
  std_opt_val_goto hwide hlive hwf_u64 Hp0 hno_u64 at hbb3, hf0, hb3
  std_sd_un_hb hlive Htok_t2 Hpt2 at t2 with hbb1, hft2
  std_ret1_hb hwide hlive Htok0 Hp0 Htok1 Hp1 Hdst Hcont with hbb1, hret, hrl0, hlay_u64, hwf_u64, hno_u64,
    id1, (.Ptr ptr), stdThinRawTy, hf1, hlay_ptr, hprov1
  ipureintro; rfl

/-- `core::ptr::alignment::Alignment::new_unchecked` (`al` power of 2 `< 2^64`). -/
theorem std_live_fn_spec_alignmentNewUnchecked {T : Type} [Target T] (hwide : Target.WidePtrWf T)
    (hptrSize : Target.ptrSize T = ⟨8⟩)
    {hlc : HasLC} {GF : BundledGFunctors} [InvGS_gen hlc GF] [BasicMemGS T GF]
    [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF]
    (env : GlobalEnv (BasicMem T)) (TermPost : TerminationInfo → IProp GF)
    (func chkUbFn : Function) (chkUbName : FnName) (t2 t5 : LocalName)
    (b0 b1 b3 b4 b7 b8 : BbName) (ub0 : Option BbName)
    (chkUbPtr : ThinPointer (BasicProvenance Unit)) (al : Int)
    (hal : IsValidStdAlign al)
    (hwf_fn : Function.Wf T func env.prog) (hstart : func.start = b0)
    (hargs : func.args = [ln 1]) (hret : func.ret = ln 0)
    (ht2_ge : compare (ln 2) t2 ≠ .gt) (ht5_ge : compare (ln 2) t5 ≠ .gt)
    (hne0t2 : ln 0 ≠ t2) (hne1t2 : ln 1 ≠ t2)
    (hne0t5 : ln 0 ≠ t5) (hne1t5 : ln 1 ≠ t5) (_hnet52 : t5 ≠ t2)
    (hf0 : func.locals.get (ln 0) = some stdAlignTy) (hf1 : func.locals.get (ln 1) = some u64Ty)
    (hft2 : func.locals.get t2 = some .Bool) (hft5 : func.locals.get t5 = some u64Ty)
    (hbb0 : func.blocks.get b0 = some ⟨
      [.Validate (.Local (ln 1)) true, .StorageLive t2],
      .Call (.Constant (.FnPointer chkUbName) stdFnPtrTy) func.calling_convention
        [] (.Local t2) (some b8) ub0, .Regular⟩)
    (hbb8 : func.blocks.get b8 = some ⟨[.Validate (.Local t2) false], .Goto b1, .Regular⟩)
    (hbb1 : func.blocks.get b1 = some ⟨
      [], .Switch (.UnOp (.Cast (.Transmute u8Ty)) (.Load (.Local t2))) { entries := [(0, b4)] } b3, .Regular⟩)
    (hbb4 : func.blocks.get b4 = some ⟨[], .Goto b7, .Regular⟩)
    (hbb7 : func.blocks.get b7 = some ⟨
      [.StorageDead t2, .StorageLive t5, .Assign (.Local t5) (.Load (.Local (ln 1))),
       .Assign (.Local (ln 0)) (.UnOp (.Cast (.Transmute stdAlignTy)) (.Load (.Local t5))),
       .StorageDead t5], .Return, .Regular⟩)
    (hchk_ptr : env.fn_ptrs.get chkUbName = some chkUbPtr)
    (hchk_from : (env.fnFromPtr (.Ptr (chkUbPtr.widen none))).run = .ret (.ok chkUbFn))
    (hchk_wf : Function.Wf T chkUbFn env.prog) (hchk_vsz : chkUbFn.localsValidSize T = true)
    (hchk_conv : func.calling_convention = chkUbFn.calling_convention)
    (hchk_ret : chkUbFn.locals.get chkUbFn.ret = some .Bool) (hchk_args : chkUbFn.args = []) :
    live_fn_spec env TermPost chkUbFn (fun args => iprop(⌜args = []⌝)) (fun rv => iprop(⌜rv = .Bool false⌝)) ⊢
      live_fn_spec env TermPost func
        (fun args => iprop(⌜args = [(.Int al, u64Ty)]⌝))
        (fun rv => iprop(⌜rv = stdAlignVal al⌝)) := by
  have hwf_al : stdAlignTy.Wf T env.prog := (Function.wf_locals_get hwf_fn hf0).1
  have hwf_u64 : u64Ty.Wf T env.prog := (Function.wf_locals_get hwf_fn hf1).1
  have hwf_b : Ty.Bool.Wf T env.prog := (Function.wf_locals_get hwf_fn hft2).1
  have hno_al : stdAlignTy.hasNoSafePtrs = true := stdAlignTy_hasNoSafePtrs
  have hno_u64 : u64Ty.hasNoSafePtrs = true := by simp [u64Ty, Ty.hasNoSafePtrs]
  have hno_b : Ty.Bool.hasNoSafePtrs = true := by simp [Ty.hasNoSafePtrs]
  let u64Al : Align := min ⟨3⟩ (Target.intMaxAlign T)
  have hlay_al : stdAlignTy.layout? T = some (.Sized ⟨8⟩ ⟨3⟩) := stdAlignTy_layout? T
  have hlay_u64 : u64Ty.layout? T = some (.Sized ⟨8⟩ u64Al) := rfl
  have hlay_b : Ty.Bool.layout? T = some (.Sized ⟨1⟩ ⟨0⟩) := rfl
  have hsz_b := ty_wf_layout_sized_validSize T env.prog .Bool ⟨1⟩ ⟨0⟩ hwf_b hlay_b
  have hsz_u64 := ty_wf_layout_sized_validSize T env.prog u64Ty ⟨8⟩ u64Al hwf_u64 hlay_u64
  have hrep_al : (IntType.usizeTy T).canRepresent al = true := by
    rw [IntType.usizeTy, hptrSize]; change u64IntTy.canRepresent al = true
    rcases hal with ⟨k, hk, rfl⟩; exact std_pow2_lt64_canRep hk
  apply std_live_fn_spec_ctx_intro
  refine std_enter_fn_1 env TermPost func (ln 2) (ln 1) stdAlignTy u64Ty ⟨8⟩ ⟨8⟩ ⟨3⟩ u64Al _ _
    hargs (by rw [hret]; exact hf0) hf1 (by rw [hret]; decide) (by decide) (by rw [hret]; decide) hlay_al hlay_u64 ?_
  intro tid callers caller_fr nb ub caller_ret_ptr up fr_locals ret_ptr p1 id0 id1 v1 ty1
    fr hlive hprov0 hprov1 _ _ _ _
  iintro ⟨⟨#Hchk, %harg⟩, Htok0, Hun0, Htok1, Hp1, Hdst, Hcont⟩
  simp only [List.cons.injEq, Prod.mk.injEq, _root_.and_true] at harg
  rcases harg with ⟨rfl, rfl⟩
  dsimp only [fr]; rw [hstart]; rw [hret] at hlive
  have hrl0 : func.locals.get func.ret = some stdAlignTy := by rw [hret]; exact hf0
  std_val_hb hwide hlive hwf_u64 Hp1 hno_u64 at hbb0, hf1
  std_sl_hl hlive pt2 idt2 hprov_t2 Htok_t2 Hun_t2 at t2 with hbb0, hft2, hsz_b
  iapply (std_live_wp_call_0 hwide env TermPost tid _ (callers ++ [caller_fr]) _ up _ chkUbName stdFnPtrTy
    func.calling_convention t2 b8 ub0 chkUbFn chkUbPtr pt2 .Bool
    (fun args => iprop(⌜args = []⌝)) (fun rv => iprop(⌜rv = .Bool false⌝)))
  { exact hbb0 }; { rfl }; { rfl }; { exact hft2 }; { exact hlive.get (by live_mem) }
  { exact hchk_ptr }; { exact hchk_from }; { exact hchk_wf }; { exact hchk_vsz }; { exact hchk_conv }
  { exact hchk_ret }; { exact std_abi_self_bool }; { exact hchk_args }; { iintro _; ipureintro; rfl }
  inext
  isplitl [Hun_t2]; { iexact Hun_t2 }
  isplitr; { iexact Hchk }
  iintro %rv %hrv _ Hpt2; subst hrv; dsimp only [StackFrame.jumpToBlock]
  std_val_hb hwide hlive hwf_b Hpt2 hno_b at hbb8, hft2
  std_goto_hb hbb8
  iapply (std_live_wp_switch_bool_transmute (R := iprop(emp)))
  { exact hbb1 }; { rfl }; { rfl }; { exact hft2 }; { exact hlive.get (by live_mem) }; { exact hwf_b }
  inext; isplitl [Hpt2]; { iexact Hpt2 }; isplitl []; { iempintro }; iintro Hpt2 _; dsimp only [StackFrame.jumpToBlock]
  std_goto_hb hbb4
  std_sd_hb hlive Htok_t2 Hpt2 at t2 with hbb7, hft2
  std_sl_hl hlive pt5 idt5 hprov_t5 Htok_t5 Hun_t5 at t5 with hbb7, hft5, hsz_u64
  std_load_un_hb hwide hlive Hun_t5 Hp1 Hpt5 with hbb7, hft5, hf1, hwf_u64, hno_u64
  iapply (std_live_wp_assign_transmute_u64_to_align_uninit hwide)
  { exact hal }; { exact hbb7 }; { rfl }; { rfl }; { exact hf0 }; { exact hlive.get (by live_mem) }
  { exact hft5 }; { exact hlive.get (by live_mem) }; { exact hwf_al }; { exact hwf_u64 }
  inext
  isplitl [Hun0]; { iexact Hun0 }
  isplitl [Hpt5]; { iexact Hpt5 }
  iintro Hp0 Hpt5
  std_sd_hb hlive Htok_t5 Hpt5 at t5 with hbb7, hft5
  std_ret1_hb hwide hlive Htok0 Hp0 Htok1 Hp1 Hdst Hcont with hbb7, hret, hrl0, hlay_al, hwf_al, hno_al,
    id1, (.Int al), u64Ty, hf1, hlay_u64, hprov1
  ipureintro; rfl

/-- `core::alloc::Layout::from_size_align_unchecked` (debug-check false branch skipped; local `t10` stays live). -/
theorem std_live_fn_spec_layoutFromSizeAlignUnchecked {T : Type} [Target T] (hwide : Target.WidePtrWf T)
    (hptrSize : Target.ptrSize T = ⟨8⟩)
    {hlc : HasLC} {GF : BundledGFunctors} [InvGS_gen hlc GF] [BasicMemGS T GF]
    [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF]
    (env : GlobalEnv (BasicMem T)) (TermPost : TerminationInfo → IProp GF)
    (func : Function) (t3 t7 t8 t9 t10 : LocalName) (b0 b1 b2 b5 : BbName)
    (sz al : Int) (hsz_rep : (IntType.usizeTy T).canRepresent sz = true) (hal : IsValidStdAlign al)
    (hwf_fn : Function.Wf T func env.prog) (hstart : func.start = b0)
    (hargs : func.args = [ln 1, ln 2]) (hret : func.ret = ln 0)
    (ht3_ge : compare (ln 3) t3 ≠ .gt) (ht7_ge : compare (ln 3) t7 ≠ .gt)
    (ht8_ge : compare (ln 3) t8 ≠ .gt) (ht9_ge : compare (ln 3) t9 ≠ .gt) (ht10_ge : compare (ln 3) t10 ≠ .gt)
    (hne03 : ln 0 ≠ t3) (hne13 : ln 1 ≠ t3) (hne23 : ln 2 ≠ t3)
    (hne07 : ln 0 ≠ t7) (hne17 : ln 1 ≠ t7) (hne27 : ln 2 ≠ t7)
    (hne08 : ln 0 ≠ t8) (hne18 : ln 1 ≠ t8) (hne28 : ln 2 ≠ t8)
    (hne09 : ln 0 ≠ t9) (hne19 : ln 1 ≠ t9) (hne29 : ln 2 ≠ t9)
    (hne010 : ln 0 ≠ t10) (hne110 : ln 1 ≠ t10) (hne210 : ln 2 ≠ t10)
    (hne310 : t3 ≠ t10) (hne78 : t7 ≠ t8) (hne79 : t7 ≠ t9) (hne710 : t7 ≠ t10)
    (hne89 : t8 ≠ t9) (hne810 : t8 ≠ t10) (hne910 : t9 ≠ t10)
    (hf0 : func.locals.get (ln 0) = some stdLayoutTy)
    (hf1 : func.locals.get (ln 1) = some u64Ty) (hf2 : func.locals.get (ln 2) = some u64Ty)
    (hft3 : func.locals.get t3 = some .Bool) (hft7 : func.locals.get t7 = some u64Ty)
    (hft8 : func.locals.get t8 = some stdAlignTy) (hft9 : func.locals.get t9 = some u64Ty)
    (hft10 : func.locals.get t10 = some .Bool)
    (hbb0 : func.blocks.get b0 = some ⟨
      [.Validate (.Local (ln 1)) true, .Validate (.Local (ln 2)) true, .StorageLive t3, .StorageLive t10,
       .Assign (.Local t10) (.Constant (.Bool false) .Bool), .Assign (.Local t3) (.Load (.Local t10))],
      .Switch (.UnOp (.Cast (.Transmute u8Ty)) (.Load (.Local t3))) { entries := [(0, b2)] } b1, .Regular⟩)
    (hbb2 : func.blocks.get b2 = some ⟨[], .Goto b5, .Regular⟩)
    (hbb5 : func.blocks.get b5 = some ⟨
      [.StorageDead t3, .StorageLive t7, .Assign (.Local t7) (.Load (.Local (ln 1))),
       .StorageLive t8, .StorageLive t9, .Assign (.Local t9) (.Load (.Local (ln 2))),
       .Assign (.Local t8) (.UnOp (.Cast (.Transmute stdAlignTy)) (.Load (.Local t9))),
       .StorageDead t9, .Assign (.Local (ln 0)) (.Tuple [.Load (.Local t7), .Load (.Local t8)] stdLayoutTy),
       .StorageDead t8, .StorageDead t7], .Return, .Regular⟩) :
    ⊢ live_fn_spec env TermPost func
        (fun args => iprop(⌜args = [(.Int sz, u64Ty), (.Int al, u64Ty)]⌝))
        (fun rv => iprop(⌜rv = stdLayoutVal sz al⌝)) := by
  have hwf_lay : stdLayoutTy.Wf T env.prog := (Function.wf_locals_get hwf_fn hf0).1
  have hwf_u64 : u64Ty.Wf T env.prog := (Function.wf_locals_get hwf_fn hf1).1
  have hwf_al : stdAlignTy.Wf T env.prog := (Function.wf_locals_get hwf_fn hft8).1
  have hwf_b : Ty.Bool.Wf T env.prog := (Function.wf_locals_get hwf_fn hft3).1
  have hno_u64 : u64Ty.hasNoSafePtrs = true := by simp [u64Ty, Ty.hasNoSafePtrs]
  have hno_al : stdAlignTy.hasNoSafePtrs = true := stdAlignTy_hasNoSafePtrs
  have hno_b : Ty.Bool.hasNoSafePtrs = true := by simp [Ty.hasNoSafePtrs]
  have hno_lay : stdLayoutTy.hasNoSafePtrs = true := stdLayoutTy_hasNoSafePtrs
  let u64Al : Align := min ⟨3⟩ (Target.intMaxAlign T)
  have hlay_lay : stdLayoutTy.layout? T = some (.Sized ⟨16⟩ ⟨3⟩) := stdLayoutTy_layout? T
  have hlay_u64 : u64Ty.layout? T = some (.Sized ⟨8⟩ u64Al) := rfl
  have hlay_al : stdAlignTy.layout? T = some (.Sized ⟨8⟩ ⟨3⟩) := stdAlignTy_layout? T
  have hlay_b : Ty.Bool.layout? T = some (.Sized ⟨1⟩ ⟨0⟩) := rfl
  have hsz_b := ty_wf_layout_sized_validSize T env.prog .Bool ⟨1⟩ ⟨0⟩ hwf_b hlay_b
  have hsz_u64 := ty_wf_layout_sized_validSize T env.prog u64Ty ⟨8⟩ u64Al hwf_u64 hlay_u64
  have hsz_al := ty_wf_layout_sized_validSize T env.prog stdAlignTy ⟨8⟩ ⟨3⟩ hwf_al hlay_al
  have hrep_al : (IntType.usizeTy T).canRepresent al = true := by
    rw [IntType.usizeTy, hptrSize]; change u64IntTy.canRepresent al = true
    rcases hal with ⟨k, hk, rfl⟩; exact std_pow2_lt64_canRep hk
  have hsz_u64rep : u64IntTy.canRepresent sz = true := by rw [IntType.usizeTy, hptrSize] at hsz_rep; exact hsz_rep
  have hval_tup : val_valid (GF := GF) T env (.Int sz) u64Ty ∗ val_valid (GF := GF) T env (stdAlignVal al) stdAlignTy ⊢
      val_valid (GF := GF) T env (stdLayoutVal sz al) stdLayoutTy := by
    iintro ⟨_, _⟩; iapply (stdLayoutTy_val_valid env hsz_u64rep hal); itrivial
  refine std_enter_fn_2 env TermPost func (ln 3) (ln 1) (ln 2) stdLayoutTy u64Ty u64Ty
    ⟨16⟩ ⟨8⟩ ⟨8⟩ ⟨3⟩ u64Al u64Al _ _ hargs (by rw [hret]; exact hf0) hf1 hf2
    (by rw [hret]; decide) (by decide) (by decide) (by rw [hret]; decide) (by rw [hret]; decide) (by decide)
    hlay_lay hlay_u64 hlay_u64 ?_
  intro tid callers caller_fr nb ub caller_ret_ptr up fr_locals ret_ptr p1 p2 id0 id1 id2 v1 v2 ty1 ty2
    fr hlive hprov0 hprov1 hprov2 _ _ _ _ _ _ _ _
  iintro ⟨%harg, Htok0, Hun0, Htok1, Hp1, Htok2, Hp2, Hdst, Hcont⟩
  simp only [List.cons.injEq, Prod.mk.injEq, _root_.and_true] at harg
  rcases harg with ⟨⟨rfl, rfl⟩, rfl, rfl⟩
  dsimp only [fr]; rw [hstart]; rw [hret] at hlive
  have hrl0 : func.locals.get func.ret = some stdLayoutTy := by rw [hret]; exact hf0
  std_val_hb hwide hlive hwf_u64 Hp1 hno_u64 at hbb0, hf1
  std_val_hb hwide hlive hwf_u64 Hp2 hno_u64 at hbb0, hf2
  std_sl_hl hlive pt3 idt3 hprov_t3 Htok_t3 Hun_t3 at t3 with hbb0, hft3, hsz_b
  std_sl_hl hlive pt10 idt10 hprov_t10 Htok_t10 Hun_t10 at t10 with hbb0, hft10, hsz_b
  iapply (std_live_wp_assign_const_bool_uninit hwide)
  { exact hbb0 }; { rfl }; { rfl }; { exact hft10 }; { exact hlive.get (by live_mem) }; { exact hwf_b }
  inext; isplitl [Hun_t10]; { iexact Hun_t10 }; iintro Hpt10
  std_load_un_hb hwide hlive Hun_t3 Hpt10 Hpt3 with hbb0, hft3, hft10, hwf_b, hno_b
  iapply (std_live_wp_switch_bool_transmute (R := iprop(emp)))
  { exact hbb0 }; { rfl }; { rfl }; { exact hft3 }; { exact hlive.get (by live_mem) }; { exact hwf_b }
  inext; isplitl [Hpt3]; { iexact Hpt3 }; isplitl []; { iempintro }; iintro Hpt3 _; dsimp only [StackFrame.jumpToBlock]
  std_goto_hb hbb2
  std_sd_hb hlive Htok_t3 Hpt3 at t3 with hbb5, hft3
  std_sl_hl hlive pt7 idt7 hprov_t7 Htok_t7 Hun_t7 at t7 with hbb5, hft7, hsz_u64
  std_load_un_hb hwide hlive Hun_t7 Hp1 Hpt7 with hbb5, hft7, hf1, hwf_u64, hno_u64
  std_sl_hl hlive pt8 idt8 hprov_t8 Htok_t8 Hun_t8 at t8 with hbb5, hft8, hsz_al
  std_sl_hl hlive pt9 idt9 hprov_t9 Htok_t9 Hun_t9 at t9 with hbb5, hft9, hsz_u64
  std_load_un_hb hwide hlive Hun_t9 Hp2 Hpt9 with hbb5, hft9, hf2, hwf_u64, hno_u64
  iapply (std_live_wp_assign_transmute_u64_to_align_uninit hwide)
  { exact hal }; { exact hbb5 }; { rfl }; { rfl }; { exact hft8 }; { exact hlive.get (by live_mem) }
  { exact hft9 }; { exact hlive.get (by live_mem) }; { exact hwf_al }; { exact hwf_u64 }
  inext; isplitl [Hun_t8]; { iexact Hun_t8 }; isplitl [Hpt9]; { iexact Hpt9 }; iintro Hpt8 Hpt9
  std_sd_hb hlive Htok_t9 Hpt9 at t9 with hbb5, hft9
  iapply (std_live_wp_assign_tuple2_uninit hwide)
  { exact hbb5 }; { rfl }; { rfl }; { exact hf0 }; { exact hlive.get (by live_mem) }
  { exact hft7 }; { exact hlive.get (by live_mem) }; { exact hft8 }; { exact hlive.get (by live_mem) }
  { exact hwf_lay }; { exact hwf_u64 }; { exact hwf_al }; { exact hno_u64 }; { exact hno_al }; { exact hval_tup }
  inext; isplitl [Hun0]; { iexact Hun0 }; isplitl [Hpt7]; { iexact Hpt7 }; isplitl [Hpt8]; { iexact Hpt8 }
  iintro Hp0 Hpt7 Hpt8
  std_sd_hb hlive Htok_t8 Hpt8 at t8 with hbb5, hft8
  std_sd_hb hlive Htok_t7 Hpt7 at t7 with hbb5, hft7
  dsimp only [StackFrame.jumpToBlock]
  iapply (std_return_fn_2_with1 hwide (callers := callers) (caller_fr := caller_fr)
    (bound := ln 3) (r := ln 0) (a1 := ln 1) (a2 := ln 2) (tex := t10)
    (ret_ty := stdLayoutTy) (ty1 := u64Ty) (ty2 := u64Ty) (tyex := .Bool)
    (ret_val := .Tuple [.Int sz, stdAlignVal al]) (v1 := .Int sz) (v2 := .Int al) (vex := .Bool false))
  { rfl }; { exact hbb5 }; { rfl }; { rfl }; { exact hret }
  { decide }; { decide }; { exact hne010 }
  { exact hlive }; { exact hf0 }; { exact hf1 }; { exact hf2 }; { exact hft10 }
  { exact hprov0 }; { exact hprov1 }; { exact hprov2 }; { exact hprov_t10 }
  { exact hlay_lay }; { exact hlay_u64 }; { exact hlay_u64 }; { exact hlay_b }; { exact hwf_lay }; { exact hno_lay }
  isplitl [Htok0]; { iexact Htok0 }; isplitl [Hp0]; { iexact Hp0 }
  isplitl [Htok1]; { iexact Htok1 }; isplitl [Hp1]; { iexact Hp1 }
  isplitl [Htok2]; { iexact Htok2 }; isplitl [Hp2]; { iexact Hp2 }
  isplitl [Htok_t10]; { iexact Htok_t10 }; isplitl [Hpt10]; { iexact Hpt10 }
  isplitl [Hdst]; { iexact Hdst }; isplitl [Hcont]; { iexact Hcont }
  ipureintro; rfl

/-- `core::alloc::Layout::from_size_alignment_unchecked` (`usize × Alignment -> Layout`). -/
theorem std_live_fn_spec_layoutFromSizeAlignmentUnchecked {T : Type} [Target T] (hwide : Target.WidePtrWf T)
    {hlc : HasLC} {GF : BundledGFunctors} [InvGS_gen hlc GF] [BasicMemGS T GF]
    [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF]
    (env : GlobalEnv (BasicMem T)) (TermPost : TerminationInfo → IProp GF)
    (func : Function) (t3 t7 t8 t9 : LocalName) (b0 b1 b2 b5 : BbName)
    (sz al : Int) (hal : IsValidStdAlign al)
    (hwf_fn : Function.Wf T func env.prog) (hstart : func.start = b0)
    (hargs : func.args = [ln 1, ln 2]) (hret : func.ret = ln 0)
    (ht3_ge : compare (ln 3) t3 ≠ .gt) (ht7_ge : compare (ln 3) t7 ≠ .gt)
    (ht8_ge : compare (ln 3) t8 ≠ .gt) (ht9_ge : compare (ln 3) t9 ≠ .gt)
    (hne03 : ln 0 ≠ t3) (hne13 : ln 1 ≠ t3) (hne23 : ln 2 ≠ t3)
    (hne07 : ln 0 ≠ t7) (hne17 : ln 1 ≠ t7) (hne27 : ln 2 ≠ t7)
    (hne08 : ln 0 ≠ t8) (hne18 : ln 1 ≠ t8) (hne28 : ln 2 ≠ t8)
    (hne09 : ln 0 ≠ t9) (hne19 : ln 1 ≠ t9) (hne29 : ln 2 ≠ t9)
    (hne39 : t3 ≠ t9) (hne78 : t7 ≠ t8) (hne79 : t7 ≠ t9) (hne89 : t8 ≠ t9)
    (hf0 : func.locals.get (ln 0) = some stdLayoutTy)
    (hf1 : func.locals.get (ln 1) = some u64Ty) (hf2 : func.locals.get (ln 2) = some stdAlignTy)
    (hft3 : func.locals.get t3 = some .Bool) (hft7 : func.locals.get t7 = some u64Ty)
    (hft8 : func.locals.get t8 = some stdAlignTy) (hft9 : func.locals.get t9 = some .Bool)
    (hbb0 : func.blocks.get b0 = some ⟨
      [.Validate (.Local (ln 1)) true, .Validate (.Local (ln 2)) true, .StorageLive t3, .StorageLive t9,
       .Assign (.Local t9) (.Constant (.Bool false) .Bool), .Assign (.Local t3) (.Load (.Local t9))],
      .Switch (.UnOp (.Cast (.Transmute u8Ty)) (.Load (.Local t3))) { entries := [(0, b2)] } b1, .Regular⟩)
    (hbb2 : func.blocks.get b2 = some ⟨[], .Goto b5, .Regular⟩)
    (hbb5 : func.blocks.get b5 = some ⟨
      [.StorageDead t3, .StorageLive t7, .Assign (.Local t7) (.Load (.Local (ln 1))),
       .StorageLive t8, .Assign (.Local t8) (.Load (.Local (ln 2))),
       .Assign (.Local (ln 0)) (.Tuple [.Load (.Local t7), .Load (.Local t8)] stdLayoutTy),
       .StorageDead t8, .StorageDead t7], .Return, .Regular⟩) :
    ⊢ live_fn_spec env TermPost func
        (fun args => iprop(⌜args = [(.Int sz, u64Ty), (stdAlignVal al, stdAlignTy)]⌝))
        (fun rv => iprop(⌜rv = stdLayoutVal sz al⌝)) := by
  have hwf_lay : stdLayoutTy.Wf T env.prog := (Function.wf_locals_get hwf_fn hf0).1
  have hwf_u64 : u64Ty.Wf T env.prog := (Function.wf_locals_get hwf_fn hf1).1
  have hwf_al : stdAlignTy.Wf T env.prog := (Function.wf_locals_get hwf_fn hf2).1
  have hwf_b : Ty.Bool.Wf T env.prog := (Function.wf_locals_get hwf_fn hft3).1
  have hno_u64 : u64Ty.hasNoSafePtrs = true := by simp [u64Ty, Ty.hasNoSafePtrs]
  have hno_al : stdAlignTy.hasNoSafePtrs = true := stdAlignTy_hasNoSafePtrs
  have hno_b : Ty.Bool.hasNoSafePtrs = true := by simp [Ty.hasNoSafePtrs]
  have hno_lay : stdLayoutTy.hasNoSafePtrs = true := stdLayoutTy_hasNoSafePtrs
  let u64Al : Align := min ⟨3⟩ (Target.intMaxAlign T)
  have hlay_lay : stdLayoutTy.layout? T = some (.Sized ⟨16⟩ ⟨3⟩) := stdLayoutTy_layout? T
  have hlay_u64 : u64Ty.layout? T = some (.Sized ⟨8⟩ u64Al) := rfl
  have hlay_al : stdAlignTy.layout? T = some (.Sized ⟨8⟩ ⟨3⟩) := stdAlignTy_layout? T
  have hlay_b : Ty.Bool.layout? T = some (.Sized ⟨1⟩ ⟨0⟩) := rfl
  have hsz_b := ty_wf_layout_sized_validSize T env.prog .Bool ⟨1⟩ ⟨0⟩ hwf_b hlay_b
  have hsz_u64 := ty_wf_layout_sized_validSize T env.prog u64Ty ⟨8⟩ u64Al hwf_u64 hlay_u64
  have hsz_al := ty_wf_layout_sized_validSize T env.prog stdAlignTy ⟨8⟩ ⟨3⟩ hwf_al hlay_al
  have hval_tup : val_valid (GF := GF) T env (.Int sz) u64Ty ∗ val_valid (GF := GF) T env (stdAlignVal al) stdAlignTy ⊢
      val_valid (GF := GF) T env (stdLayoutVal sz al) stdLayoutTy := by
    rw [show val_valid (GF := GF) T env (.Int sz) u64Ty = iprop(⌜u64IntTy.canRepresent sz = true⌝) from by
      unfold val_valid; rfl]
    iintro ⟨%hsz_u64rep, _⟩
    iapply (stdLayoutTy_val_valid env hsz_u64rep hal); itrivial
  refine std_enter_fn_2 env TermPost func (ln 3) (ln 1) (ln 2) stdLayoutTy u64Ty stdAlignTy
    ⟨16⟩ ⟨8⟩ ⟨8⟩ ⟨3⟩ u64Al ⟨3⟩ _ _ hargs (by rw [hret]; exact hf0) hf1 hf2
    (by rw [hret]; decide) (by decide) (by decide) (by rw [hret]; decide) (by rw [hret]; decide) (by decide)
    hlay_lay hlay_u64 hlay_al ?_
  intro tid callers caller_fr nb ub caller_ret_ptr up fr_locals ret_ptr p1 p2 id0 id1 id2 v1 v2 ty1 ty2
    fr hlive hprov0 hprov1 hprov2 _ _ _ _ _ _ _ _
  iintro ⟨%harg, Htok0, Hun0, Htok1, Hp1, Htok2, Hp2, Hdst, Hcont⟩
  simp only [List.cons.injEq, Prod.mk.injEq, _root_.and_true] at harg
  rcases harg with ⟨⟨rfl, rfl⟩, rfl, rfl⟩
  dsimp only [fr]; rw [hstart]; rw [hret] at hlive
  have hrl0 : func.locals.get func.ret = some stdLayoutTy := by rw [hret]; exact hf0
  std_val_hb hwide hlive hwf_u64 Hp1 hno_u64 at hbb0, hf1
  std_val_hb hwide hlive hwf_al Hp2 hno_al at hbb0, hf2
  std_sl_hl hlive pt3 idt3 hprov_t3 Htok_t3 Hun_t3 at t3 with hbb0, hft3, hsz_b
  std_sl_hl hlive pt9 idt9 hprov_t9 Htok_t9 Hun_t9 at t9 with hbb0, hft9, hsz_b
  iapply (std_live_wp_assign_const_bool_uninit hwide)
  { exact hbb0 }; { rfl }; { rfl }; { exact hft9 }; { exact hlive.get (by live_mem) }; { exact hwf_b }
  inext; isplitl [Hun_t9]; { iexact Hun_t9 }; iintro Hpt9
  std_load_un_hb hwide hlive Hun_t3 Hpt9 Hpt3 with hbb0, hft3, hft9, hwf_b, hno_b
  iapply (std_live_wp_switch_bool_transmute (R := iprop(emp)))
  { exact hbb0 }; { rfl }; { rfl }; { exact hft3 }; { exact hlive.get (by live_mem) }; { exact hwf_b }
  inext; isplitl [Hpt3]; { iexact Hpt3 }; isplitl []; { iempintro }; iintro Hpt3 _; dsimp only [StackFrame.jumpToBlock]
  std_goto_hb hbb2
  std_sd_hb hlive Htok_t3 Hpt3 at t3 with hbb5, hft3
  std_sl_hl hlive pt7 idt7 hprov_t7 Htok_t7 Hun_t7 at t7 with hbb5, hft7, hsz_u64
  std_load_un_hb hwide hlive Hun_t7 Hp1 Hpt7 with hbb5, hft7, hf1, hwf_u64, hno_u64
  std_sl_hl hlive pt8 idt8 hprov_t8 Htok_t8 Hun_t8 at t8 with hbb5, hft8, hsz_al
  std_load_un_hb hwide hlive Hun_t8 Hp2 Hpt8 with hbb5, hft8, hf2, hwf_al, hno_al
  iapply (std_live_wp_assign_tuple2_uninit hwide)
  { exact hbb5 }; { rfl }; { rfl }; { exact hf0 }; { exact hlive.get (by live_mem) }
  { exact hft7 }; { exact hlive.get (by live_mem) }; { exact hft8 }; { exact hlive.get (by live_mem) }
  { exact hwf_lay }; { exact hwf_u64 }; { exact hwf_al }; { exact hno_u64 }; { exact hno_al }; { exact hval_tup }
  inext; isplitl [Hun0]; { iexact Hun0 }; isplitl [Hpt7]; { iexact Hpt7 }; isplitl [Hpt8]; { iexact Hpt8 }
  iintro Hp0 Hpt7 Hpt8
  std_sd_hb hlive Htok_t8 Hpt8 at t8 with hbb5, hft8
  std_sd_hb hlive Htok_t7 Hpt7 at t7 with hbb5, hft7
  dsimp only [StackFrame.jumpToBlock]
  iapply (std_return_fn_2_with1 hwide (callers := callers) (caller_fr := caller_fr)
    (bound := ln 3) (r := ln 0) (a1 := ln 1) (a2 := ln 2) (tex := t9)
    (ret_ty := stdLayoutTy) (ty1 := u64Ty) (ty2 := stdAlignTy) (tyex := .Bool)
    (ret_val := .Tuple [.Int sz, stdAlignVal al]) (v1 := .Int sz) (v2 := stdAlignVal al) (vex := .Bool false))
  { rfl }; { exact hbb5 }; { rfl }; { rfl }; { exact hret }
  { decide }; { decide }; { exact hne09 }
  { exact hlive }; { exact hf0 }; { exact hf1 }; { exact hf2 }; { exact hft9 }
  { exact hprov0 }; { exact hprov1 }; { exact hprov2 }; { exact hprov_t9 }
  { exact hlay_lay }; { exact hlay_u64 }; { exact hlay_al }; { exact hlay_b }; { exact hwf_lay }; { exact hno_lay }
  isplitl [Htok0]; { iexact Htok0 }; isplitl [Hp0]; { iexact Hp0 }
  isplitl [Htok1]; { iexact Htok1 }; isplitl [Hp1]; { iexact Hp1 }
  isplitl [Htok2]; { iexact Htok2 }; isplitl [Hp2]; { iexact Hp2 }
  isplitl [Htok_t9]; { iexact Htok_t9 }; isplitl [Hpt9]; { iexact Hpt9 }
  isplitl [Hdst]; { iexact Hdst }; isplitl [Hcont]; { iexact Hcont }
  ipureintro; rfl

/-- `core::ptr::alignment::Alignment::of_val_raw`: calls `align_of_val_raw` and `Alignment::new_unchecked`. -/
theorem std_live_fn_spec_alignmentOfValRaw
    {T : Type} [Target T] (hwide : Target.WidePtrWf T)
    {hlc : HasLC} {GF : BundledGFunctors} [InvGS_gen hlc GF] [BasicMemGS T GF] [OutputGS GF]
    [ThreadStatusGS GF] [ParLockGS GF]
    (env : GlobalEnv (BasicMem T)) (TermPost : TerminationInfo → IProp GF)
    (func alRawFn newUnchFn : Function) (alRawName newUnchName : FnName)
    (t2 t3 t4 a1_1 a2_1 : LocalName) (b0 b1 b2 b3 b4 : BbName) (ub1 ub2 : Option BbName)
    (a1_stmts a2_stmts : List Statement)
    (alRawPtr newUnchPtr : ThinPointer (BasicProvenance Unit))
    (ptr : Pointer (BasicProvenance Unit)) (al : Int)
    (hwf_fn : Function.Wf T func env.prog) (hstart : func.start = b0)
    (hargs : func.args = [ln 1]) (hret : func.ret = ln 0)
    (ht2_ge : compare (ln 2) t2 ≠ .gt) (ht3_ge : compare (ln 2) t3 ≠ .gt) (ht4_ge : compare (ln 2) t4 ≠ .gt)
    (hnodup : [ln 0, ln 1, t2, t3, t4].Nodup)
    (hf0 : func.locals.get (ln 0) = some stdAlignTy) (hf1 : func.locals.get (ln 1) = some stdThinRawTy)
    (hft2 : func.locals.get t2 = some u64Ty) (hft3 : func.locals.get t3 = some stdThinRawTy)
    (hft4 : func.locals.get t4 = some u64Ty)
    (hbb0 : func.blocks.get b0 = some ⟨
      [.Validate (.Local (ln 1)) true, .StorageLive t2, .StorageLive t3,
       .Assign (.Local t3) (.Load (.Local (ln 1)))],
      .Call (.Constant (.FnPointer alRawName) stdFnPtrTy) func.calling_convention
        [.InPlace (.Local t3)] (.Local t2) (some b3) ub1, .Regular⟩)
    (hbb3 : func.blocks.get b3 = some ⟨a1_stmts, .Goto b1, .Regular⟩)
    (ha1 : a1_stmts = [] ∨ a1_stmts = [.Validate (.Local t2) false])
    (hbb1 : func.blocks.get b1 = some ⟨
      [.StorageDead t3, .StorageLive t4, .Assign (.Local t4) (.Load (.Local t2))],
      .Call (.Constant (.FnPointer newUnchName) stdFnPtrTy) func.calling_convention
        [.InPlace (.Local t4)] (.Local (ln 0)) (some b4) ub2, .Regular⟩)
    (hbb4 : func.blocks.get b4 = some ⟨a2_stmts, .Goto b2, .Regular⟩)
    (ha2 : a2_stmts = [] ∨ a2_stmts = [.Validate (.Local (ln 0)) false])
    (hbb2 : func.blocks.get b2 = some ⟨[.StorageDead t4, .StorageDead t2], .Return, .Regular⟩)
    (hal_ptr : env.fn_ptrs.get alRawName = some alRawPtr)
    (hal_from : (env.fnFromPtr (.Ptr (alRawPtr.widen none))).run = .ret (.ok alRawFn))
    (hal_wf : Function.Wf T alRawFn env.prog) (hal_vsz : alRawFn.localsValidSize T = true)
    (hal_conv : func.calling_convention = alRawFn.calling_convention)
    (hal_ret : alRawFn.locals.get alRawFn.ret = some u64Ty)
    (hal_args : alRawFn.args = [a1_1]) (hal_a1 : alRawFn.locals.get a1_1 = some stdThinRawTy)
    (hnu_ptr : env.fn_ptrs.get newUnchName = some newUnchPtr)
    (hnu_from : (env.fnFromPtr (.Ptr (newUnchPtr.widen none))).run = .ret (.ok newUnchFn))
    (hnu_wf : Function.Wf T newUnchFn env.prog) (hnu_vsz : newUnchFn.localsValidSize T = true)
    (hnu_conv : func.calling_convention = newUnchFn.calling_convention)
    (hnu_ret : newUnchFn.locals.get newUnchFn.ret = some stdAlignTy)
    (hnu_args : newUnchFn.args = [a2_1]) (hnu_a1 : newUnchFn.locals.get a2_1 = some u64Ty) :
    (live_fn_spec env TermPost alRawFn
        (fun args => iprop(⌜args = [(.Ptr ptr, stdThinRawTy)]⌝))
        (fun rv => iprop(⌜rv = .Int al⌝)) ∗
      live_fn_spec env TermPost newUnchFn
        (fun args => iprop(⌜args = [(.Int al, u64Ty)]⌝))
        (fun rv => iprop(⌜rv = stdAlignVal al⌝))) ⊢
      live_fn_spec env TermPost func
        (fun args => iprop(⌜args = [(.Ptr ptr, stdThinRawTy)]⌝))
        (fun rv => iprop(⌜rv = stdAlignVal al⌝)) := by
  have hne01 : ln 0 ≠ ln 1 := by simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, not_false_eq_true, and_true, not_or] at hnodup; exact hnodup.1.1
  have hne02 : ln 0 ≠ t2 := by simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, not_false_eq_true, and_true, not_or] at hnodup; exact hnodup.1.2.1
  have hne12 : ln 1 ≠ t2 := by simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, not_false_eq_true, and_true, not_or] at hnodup; exact hnodup.2.1.1
  have hne03 : ln 0 ≠ t3 := by simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, not_false_eq_true, and_true, not_or] at hnodup; exact hnodup.1.2.2.1
  have hne13 : ln 1 ≠ t3 := by simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, not_false_eq_true, and_true, not_or] at hnodup; exact hnodup.2.1.2.1
  have hne23 : t2 ≠ t3 := by simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, not_false_eq_true, and_true, not_or] at hnodup; exact hnodup.2.2.1.1
  have hne04 : ln 0 ≠ t4 := by simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, not_false_eq_true, and_true, not_or] at hnodup; exact hnodup.1.2.2.2
  have hne14 : ln 1 ≠ t4 := by simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, not_false_eq_true, and_true, not_or] at hnodup; exact hnodup.2.1.2.2
  have hne24 : t2 ≠ t4 := by simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, not_false_eq_true, and_true, not_or] at hnodup; exact hnodup.2.2.1.2
  have hne34 : t3 ≠ t4 := by simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, not_false_eq_true, and_true, not_or] at hnodup; exact hnodup.2.2.2.1
  have hwf0 := std_fn_local_ty_wf hwf_fn hf0
  have hwf1 := std_fn_local_ty_wf hwf_fn hf1
  have hwf2 := std_fn_local_ty_wf hwf_fn hft2
  have hwf3 := std_fn_local_ty_wf hwf_fn hft3
  have hwf4 := std_fn_local_ty_wf hwf_fn hft4
  let u64Al : Align := min ⟨3⟩ (Target.intMaxAlign T)
  have hlay_al : stdAlignTy.layout? T = some (.Sized ⟨8⟩ ⟨3⟩) := stdAlignTy_layout? T
  have hlay_raw : stdThinRawTy.layout? T = some (.Sized (Target.ptrSize T) (Target.ptrAlign T)) :=
    std_rawPtr_layout?_none T
  have hlay_u64 : u64Ty.layout? T = some (.Sized ⟨8⟩ u64Al) := rfl
  have hsz_8 : Target.validSize T ⟨8⟩ = true := ty_wf_layout_sized_validSize T env.prog u64Ty ⟨8⟩ u64Al hwf2 hlay_u64
  have hsz_p : Target.validSize T (Target.ptrSize T) = true :=
    ty_wf_layout_sized_validSize T env.prog stdThinRawTy (Target.ptrSize T) (Target.ptrAlign T) hwf1 hlay_raw
  have hno_al : stdAlignTy.hasNoSafePtrs = true := stdAlignTy_hasNoSafePtrs
  have hno_raw : stdThinRawTy.hasNoSafePtrs = true := by simp [stdThinRawTy, Ty.hasNoSafePtrs, PtrType.safePointee]
  have hno_u64 : u64Ty.hasNoSafePtrs = true := by simp [u64Ty, Ty.hasNoSafePtrs]
  apply std_live_fn_spec_ctx_intro
  refine std_enter_fn_1 env TermPost func (ln 2) (ln 1) stdAlignTy stdThinRawTy ⟨8⟩ (Target.ptrSize T) ⟨3⟩ (Target.ptrAlign T)
    _ _ hargs (by rw [hret]; exact hf0) hf1 (by rw [hret]; decide) (by decide) (by rw [hret]; exact hne01) hlay_al hlay_raw ?_
  intro tid callers caller_fr nb ub caller_ret_ptr up fr_locals ret_ptr p1 id0 id1 v1 ty1 fr
    hlive hprov0 hprov1 _ _ _ _
  iintro ⟨⟨⟨#Hal_fn, #Hnu_fn⟩, %heq⟩, Htok0, Hun0, Htok1, Hp1, Hdst, Hcont⟩
  injection heq with h1 heq2
  have hpair := Prod.mk.inj h1; rcases hpair with ⟨rfl, rfl⟩
  clear heq2 h1
  dsimp only [fr]; rw [hstart]; rw [hret] at hlive
  have hrl0 : func.locals.get func.ret = some stdAlignTy := by rw [hret]; exact hf0
  std_val_hb hwide hlive hwf1 Hp1 hno_raw at hbb0, hf1
  std_sl_hl hlive pt2 id2 hprov2 Htok_t2 Hun_t2 at t2 with hbb0, hft2, hsz_8
  std_sl_hl hlive pt3 id3 hprov3 Htok_t3 Hun_t3 at t3 with hbb0, hft3, hsz_p
  std_load_un_hb hwide hlive Hun_t3 Hp1 Hpt3 with hbb0, hft3, hf1, hwf1, hno_raw
  iapply (std_live_wp_call_1 hwide (Pre := fun args => iprop(⌜args = [(.Ptr ptr, stdThinRawTy)]⌝))
    (Post := fun rv => iprop(⌜rv = .Int al⌝)))
  { exact hbb0 }; { rfl }; { rfl }; { exact hft3 }; { exact hlive.get (by live_mem) }; { exact hwf3 }; { exact hno_raw }
  { exact hft2 }; { exact hlive.get (by live_mem) }; { exact hal_ptr }; { exact hal_from }; { exact hal_wf }; { exact hal_vsz }
  { exact hal_conv }; { exact hal_ret }; { exact std_abi_self_u64 }; { exact hal_args }; { exact hal_a1 }
  { exact std_abi_self_rawPtr .None (Or.inl rfl) }
  inext; isplitl [Hun_t2]; { iexact Hun_t2 }; isplitl [Hpt3]; { iexact Hpt3 }
  isplitr; { ipureintro; rfl }; isplitr; { iexact Hal_fn }
  iintro %rv1 %hrv1 #Hv1 Hpt2 Hun_t3
  subst hrv1; dsimp only [StackFrame.jumpToBlock]
  iapply (std_step_opt_validate_goto hwide)
  { exact hbb3 }; { rfl }; { rfl }; { rfl }; { exact ha1 }; { exact hft2 }; { exact hlive.get (by live_mem) }; { exact hwf2 }; { exact hno_u64 }
  inext; isplitl [Hpt2]; { iexact Hpt2 }; iintro Hpt2; dsimp only [StackFrame.jumpToBlock]
  std_sd_un_hb hlive Htok_t3 Hun_t3 at t3 with hbb1, hft3
  std_sl_hl hlive pt4 id4 hprov4 Htok_t4 Hun_t4 at t4 with hbb1, hft4, hsz_8
  std_load_un_hb hwide hlive Hun_t4 Hpt2 Hpt4 with hbb1, hft4, hft2, hwf2, hno_u64
  iapply (std_live_wp_call_1 hwide (Pre := fun args => iprop(⌜args = [(.Int al, u64Ty)]⌝))
    (Post := fun rv => iprop(⌜rv = stdAlignVal al⌝)))
  { exact hbb1 }; { rfl }; { rfl }; { exact hft4 }; { exact hlive.get (by live_mem) }; { exact hwf4 }; { exact hno_u64 }
  { exact hf0 }; { exact hlive.get (by live_mem) }; { exact hnu_ptr }; { exact hnu_from }; { exact hnu_wf }; { exact hnu_vsz }
  { exact hnu_conv }; { exact hnu_ret }; { exact std_abi_self_align }; { exact hnu_args }; { exact hnu_a1 }
  { exact std_abi_self_u64 }
  inext; isplitl [Hun0]; { iexact Hun0 }; isplitl [Hpt4]; { iexact Hpt4 }
  isplitr; { ipureintro; rfl }; isplitr; { iexact Hnu_fn }
  iintro %rv2 %hrv2 #Hv2 Hp0 Hun_t4
  subst hrv2; dsimp only [StackFrame.jumpToBlock]
  iapply (std_step_opt_validate_goto hwide)
  { exact hbb4 }; { rfl }; { rfl }; { rfl }; { exact ha2 }; { exact hf0 }; { exact hlive.get (by live_mem) }; { exact hwf0 }; { exact hno_al }
  inext; isplitl [Hp0]; { iexact Hp0 }; iintro Hp0; dsimp only [StackFrame.jumpToBlock]
  std_sd_un_hb hlive Htok_t4 Hun_t4 at t4 with hbb2, hft4
  std_sd_hb hlive Htok_t2 Hpt2 at t2 with hbb2, hft2
  std_ret1_hb hwide hlive Htok0 Hp0 Htok1 Hp1 Hdst Hcont with
    hbb2, hret, hrl0, hlay_al, hwf0, hno_al, id1, (.Ptr ptr), stdThinRawTy, hf1, hlay_raw, hprov1
  ipureintro; rfl

/-- `core::alloc::Layout::for_value_raw`: queries `size_of_val_raw` and `Alignment::of_val_raw`,
    then packs via `Layout::from_size_alignment_unchecked`. -/
theorem std_live_fn_spec_layoutForValueRaw
    {T : Type} [Target T] (hwide : Target.WidePtrWf T) (hptrSize : Target.ptrSize T = ⟨8⟩)
    {hlc : HasLC} {GF : BundledGFunctors} [InvGS_gen hlc GF] [BasicMemGS T GF] [OutputGS GF]
    [ThreadStatusGS GF] [ParLockGS GF]
    (env : GlobalEnv (BasicMem T)) (TermPost : TerminationInfo → IProp GF)
    (func szFn alFn fromFn : Function) (szName alName fromName : FnName)
    (t2 t3 t4 t5 t6 t7 t8 t9 t10 a_sz a_al a_f1 a_f2 : LocalName)
    (b0 b1 b3 b5 b7 b8 b9 : BbName) (ub0 ub1 ub2 : Option BbName)
    (b7_stmts b8_stmts b9_stmts : List Statement)
    (szPtr alPtr fromPtr : ThinPointer (BasicProvenance Unit))
    (ptr : Pointer (BasicProvenance Unit)) (sz al : Int)
    (hwf_fn : Function.Wf T func env.prog) (hstart : func.start = b0)
    (hargs : func.args = [ln 1]) (hret : func.ret = ln 0)
    (ht2_ge : compare (ln 2) t2 ≠ .gt) (ht3_ge : compare (ln 2) t3 ≠ .gt) (ht4_ge : compare (ln 2) t4 ≠ .gt)
    (ht5_ge : compare (ln 2) t5 ≠ .gt) (ht6_ge : compare (ln 2) t6 ≠ .gt) (ht7_ge : compare (ln 2) t7 ≠ .gt)
    (ht8_ge : compare (ln 2) t8 ≠ .gt) (ht9_ge : compare (ln 2) t9 ≠ .gt) (ht10_ge : compare (ln 2) t10 ≠ .gt)
    (hnodup : [ln 0, ln 1, t2, t3, t4, t5, t6, t7, t8, t9, t10].Nodup)
    (hf0 : func.locals.get (ln 0) = some stdLayoutTy) (hf1 : func.locals.get (ln 1) = some stdThinRawTy)
    (hft2 : func.locals.get t2 = some u64Ty) (hft3 : func.locals.get t3 = some stdAlignTy)
    (hft4 : func.locals.get t4 = some stdPairUsizeAlignTy) (hft5 : func.locals.get t5 = some u64Ty)
    (hft6 : func.locals.get t6 = some stdThinRawTy) (hft7 : func.locals.get t7 = some stdAlignTy)
    (hft8 : func.locals.get t8 = some stdThinRawTy) (hft9 : func.locals.get t9 = some u64Ty)
    (hft10 : func.locals.get t10 = some stdAlignTy)
    (hbb0 : func.blocks.get b0 = some ⟨
      [.Validate (.Local (ln 1)) true, .StorageLive t4, .StorageLive t5, .StorageLive t6,
       .Assign (.Local t6) (.Load (.Local (ln 1)))],
      .Call (.Constant (.FnPointer szName) stdFnPtrTy) func.calling_convention
        [.InPlace (.Local t6)] (.Local t5) (some b7) ub0, .Regular⟩)
    (hbb7 : func.blocks.get b7 = some ⟨b7_stmts, .Goto b1, .Regular⟩)
    (hb7 : b7_stmts = [] ∨ b7_stmts = [.Validate (.Local t5) false])
    (hbb1 : func.blocks.get b1 = some ⟨
      [.StorageDead t6, .StorageLive t7, .StorageLive t8,
       .Assign (.Local t8) (.Load (.Local (ln 1)))],
      .Call (.Constant (.FnPointer alName) stdFnPtrTy) func.calling_convention
        [.InPlace (.Local t8)] (.Local t7) (some b8) ub1, .Regular⟩)
    (hbb8 : func.blocks.get b8 = some ⟨b8_stmts, .Goto b3, .Regular⟩)
    (hb8 : b8_stmts = [] ∨ b8_stmts = [.Validate (.Local t7) false])
    (hbb3 : func.blocks.get b3 = some ⟨
      [.StorageDead t8,
       .Assign (.Local t4) (.Tuple [.Load (.Local t5), .Load (.Local t7)] stdPairUsizeAlignTy),
       .StorageDead t7, .StorageDead t5, .StorageLive t2,
       .Assign (.Local t2) (.Load (.Field (.Local t4) 0)), .StorageLive t3,
       .Assign (.Local t3) (.Load (.Field (.Local t4) 1)), .StorageDead t4,
       .StorageLive t9, .Assign (.Local t9) (.Load (.Local t2)),
       .StorageLive t10, .Assign (.Local t10) (.Load (.Local t3))],
      .Call (.Constant (.FnPointer fromName) stdFnPtrTy) func.calling_convention
        [.InPlace (.Local t9), .InPlace (.Local t10)] (.Local (ln 0)) (some b9) ub2, .Regular⟩)
    (hbb9 : func.blocks.get b9 = some ⟨b9_stmts, .Goto b5, .Regular⟩)
    (hb9 : b9_stmts = [] ∨ b9_stmts = [.Validate (.Local (ln 0)) false])
    (hbb5 : func.blocks.get b5 = some ⟨
      [.StorageDead t10, .StorageDead t9, .StorageDead t3, .StorageDead t2], .Return, .Regular⟩)
    (hsz_ptr : env.fn_ptrs.get szName = some szPtr)
    (hsz_from : (env.fnFromPtr (.Ptr (szPtr.widen none))).run = .ret (.ok szFn))
    (hsz_wf : Function.Wf T szFn env.prog) (hsz_vsz : szFn.localsValidSize T = true)
    (hsz_conv : func.calling_convention = szFn.calling_convention)
    (hsz_ret : szFn.locals.get szFn.ret = some u64Ty)
    (hsz_args : szFn.args = [a_sz]) (hsz_a1 : szFn.locals.get a_sz = some stdThinRawTy)
    (hal_ptr : env.fn_ptrs.get alName = some alPtr)
    (hal_from : (env.fnFromPtr (.Ptr (alPtr.widen none))).run = .ret (.ok alFn))
    (hal_wf : Function.Wf T alFn env.prog) (hal_vsz : alFn.localsValidSize T = true)
    (hal_conv : func.calling_convention = alFn.calling_convention)
    (hal_ret : alFn.locals.get alFn.ret = some stdAlignTy)
    (hal_args : alFn.args = [a_al]) (hal_a1 : alFn.locals.get a_al = some stdThinRawTy)
    (hfr_ptr : env.fn_ptrs.get fromName = some fromPtr)
    (hfr_from : (env.fnFromPtr (.Ptr (fromPtr.widen none))).run = .ret (.ok fromFn))
    (hfr_wf : Function.Wf T fromFn env.prog) (hfr_vsz : fromFn.localsValidSize T = true)
    (hfr_conv : func.calling_convention = fromFn.calling_convention)
    (hfr_ret : fromFn.locals.get fromFn.ret = some stdLayoutTy)
    (hfr_args : fromFn.args = [a_f1, a_f2])
    (hfr_a1 : fromFn.locals.get a_f1 = some u64Ty)
    (hfr_a2 : fromFn.locals.get a_f2 = some stdAlignTy) :
    (live_fn_spec env TermPost szFn
        (fun args => iprop(⌜args = [(.Ptr ptr, stdThinRawTy)]⌝))
        (fun rv => iprop(⌜rv = .Int sz⌝)) ∗
      live_fn_spec env TermPost alFn
        (fun args => iprop(⌜args = [(.Ptr ptr, stdThinRawTy)]⌝))
        (fun rv => iprop(⌜rv = stdAlignVal al⌝)) ∗
      live_fn_spec env TermPost fromFn
        (fun args => iprop(⌜args = [(.Int sz, u64Ty), (stdAlignVal al, stdAlignTy)]⌝))
        (fun rv => iprop(⌜rv = stdLayoutVal sz al⌝))) ⊢
      live_fn_spec env TermPost func
        (fun args => iprop(⌜args = [(.Ptr ptr, stdThinRawTy)]⌝))
        (fun rv => iprop(⌜rv = stdLayoutVal sz al⌝)) := by
  have hne01 : ln 0 ≠ ln 1 := by simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, not_false_eq_true, and_true, not_or] at hnodup; exact hnodup.1.1
  have hne04 : ln 0 ≠ t4 := by simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, not_false_eq_true, and_true, not_or] at hnodup; exact hnodup.1.2.2.2.1
  have hne14 : ln 1 ≠ t4 := by simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, not_false_eq_true, and_true, not_or] at hnodup; exact hnodup.2.1.2.2.1
  have hne05 : ln 0 ≠ t5 := by simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, not_false_eq_true, and_true, not_or] at hnodup; exact hnodup.1.2.2.2.2.1
  have hne15 : ln 1 ≠ t5 := by simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, not_false_eq_true, and_true, not_or] at hnodup; exact hnodup.2.1.2.2.2.1
  have hne45 : t4 ≠ t5 := by simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, not_false_eq_true, and_true, not_or] at hnodup; exact hnodup.2.2.2.2.1.1
  have hne06 : ln 0 ≠ t6 := by simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, not_false_eq_true, and_true, not_or] at hnodup; exact hnodup.1.2.2.2.2.2.1
  have hne16 : ln 1 ≠ t6 := by simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, not_false_eq_true, and_true, not_or] at hnodup; exact hnodup.2.1.2.2.2.2.1
  have hne46 : t4 ≠ t6 := by simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, not_false_eq_true, and_true, not_or] at hnodup; exact hnodup.2.2.2.2.1.2.1
  have hne56 : t5 ≠ t6 := by simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, not_false_eq_true, and_true, not_or] at hnodup; exact hnodup.2.2.2.2.2.1.1
  have hne07 : ln 0 ≠ t7 := by simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, not_false_eq_true, and_true, not_or] at hnodup; exact hnodup.1.2.2.2.2.2.2.1
  have hne17 : ln 1 ≠ t7 := by simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, not_false_eq_true, and_true, not_or] at hnodup; exact hnodup.2.1.2.2.2.2.2.1
  have hne47 : t4 ≠ t7 := by simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, not_false_eq_true, and_true, not_or] at hnodup; exact hnodup.2.2.2.2.1.2.2.1
  have hne57 : t5 ≠ t7 := by simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, not_false_eq_true, and_true, not_or] at hnodup; exact hnodup.2.2.2.2.2.1.2.1
  have hne67 : t6 ≠ t7 := by simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, not_false_eq_true, and_true, not_or] at hnodup; exact hnodup.2.2.2.2.2.2.1.1
  have hne08 : ln 0 ≠ t8 := by simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, not_false_eq_true, and_true, not_or] at hnodup; exact hnodup.1.2.2.2.2.2.2.2.1
  have hne18 : ln 1 ≠ t8 := by simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, not_false_eq_true, and_true, not_or] at hnodup; exact hnodup.2.1.2.2.2.2.2.2.1
  have hne48 : t4 ≠ t8 := by simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, not_false_eq_true, and_true, not_or] at hnodup; exact hnodup.2.2.2.2.1.2.2.2.1
  have hne58 : t5 ≠ t8 := by simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, not_false_eq_true, and_true, not_or] at hnodup; exact hnodup.2.2.2.2.2.1.2.2.1
  have hne78 : t7 ≠ t8 := by simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, not_false_eq_true, and_true, not_or] at hnodup; exact hnodup.2.2.2.2.2.2.2.1.1
  have hne02 : ln 0 ≠ t2 := by simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, not_false_eq_true, and_true, not_or] at hnodup; exact hnodup.1.2.1
  have hne12 : ln 1 ≠ t2 := by simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, not_false_eq_true, and_true, not_or] at hnodup; exact hnodup.2.1.1
  have hne24 : t2 ≠ t4 := by simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, not_false_eq_true, and_true, not_or] at hnodup; exact hnodup.2.2.1.2.1
  have hne03 : ln 0 ≠ t3 := by simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, not_false_eq_true, and_true, not_or] at hnodup; exact hnodup.1.2.2.1
  have hne13 : ln 1 ≠ t3 := by simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, not_false_eq_true, and_true, not_or] at hnodup; exact hnodup.2.1.2.1
  have hne23 : t2 ≠ t3 := by simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, not_false_eq_true, and_true, not_or] at hnodup; exact hnodup.2.2.1.1
  have hne34 : t3 ≠ t4 := by simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, not_false_eq_true, and_true, not_or] at hnodup; exact hnodup.2.2.2.1.1
  have hne09 : ln 0 ≠ t9 := by simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, not_false_eq_true, and_true, not_or] at hnodup; exact hnodup.1.2.2.2.2.2.2.2.2.1
  have hne19 : ln 1 ≠ t9 := by simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, not_false_eq_true, and_true, not_or] at hnodup; exact hnodup.2.1.2.2.2.2.2.2.2.1
  have hne29 : t2 ≠ t9 := by simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, not_false_eq_true, and_true, not_or] at hnodup; exact hnodup.2.2.1.2.2.2.2.2.2.1
  have hne39 : t3 ≠ t9 := by simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, not_false_eq_true, and_true, not_or] at hnodup; exact hnodup.2.2.2.1.2.2.2.2.2.1
  have hne010 : ln 0 ≠ t10 := by simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, not_false_eq_true, and_true, not_or] at hnodup; exact hnodup.1.2.2.2.2.2.2.2.2.2
  have hne110 : ln 1 ≠ t10 := by simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, not_false_eq_true, and_true, not_or] at hnodup; exact hnodup.2.1.2.2.2.2.2.2.2.2
  have hne210 : t2 ≠ t10 := by simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, not_false_eq_true, and_true, not_or] at hnodup; exact hnodup.2.2.1.2.2.2.2.2.2.2
  have hne310 : t3 ≠ t10 := by simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, not_false_eq_true, and_true, not_or] at hnodup; exact hnodup.2.2.2.1.2.2.2.2.2.2
  have hne910 : t9 ≠ t10 := by simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, not_false_eq_true, and_true, not_or] at hnodup; exact hnodup.2.2.2.2.2.2.2.2.2.1
  have hwf0 := std_fn_local_ty_wf hwf_fn hf0
  have hwf1 := std_fn_local_ty_wf hwf_fn hf1
  have hwf2 := std_fn_local_ty_wf hwf_fn hft2
  have hwf3 := std_fn_local_ty_wf hwf_fn hft3
  have hwf4 := std_fn_local_ty_wf hwf_fn hft4
  have hwf5 := std_fn_local_ty_wf hwf_fn hft5
  have hwf6 := std_fn_local_ty_wf hwf_fn hft6
  have hwf7 := std_fn_local_ty_wf hwf_fn hft7
  have hwf8 := std_fn_local_ty_wf hwf_fn hft8
  have hwf9 := std_fn_local_ty_wf hwf_fn hft9
  have hwf10 := std_fn_local_ty_wf hwf_fn hft10
  let u64Al : Align := min ⟨3⟩ (Target.intMaxAlign T)
  have hlay_lay : stdLayoutTy.layout? T = some (.Sized ⟨16⟩ ⟨3⟩) := stdLayoutTy_layout? T
  have hlay_pair : stdPairUsizeAlignTy.layout? T = some (.Sized ⟨16⟩ ⟨3⟩) := stdPairUsizeAlignTy_layout? T
  have hlay_al : stdAlignTy.layout? T = some (.Sized ⟨8⟩ ⟨3⟩) := stdAlignTy_layout? T
  have hlay_u64 : u64Ty.layout? T = some (.Sized ⟨8⟩ u64Al) := rfl
  have hlay_raw : stdThinRawTy.layout? T = some (.Sized (Target.ptrSize T) (Target.ptrAlign T)) :=
    std_rawPtr_layout?_none T
  have hsz_8 : Target.validSize T ⟨8⟩ = true := ty_wf_layout_sized_validSize T env.prog u64Ty ⟨8⟩ u64Al hwf2 hlay_u64
  have hsz_p : Target.validSize T (Target.ptrSize T) = true :=
    ty_wf_layout_sized_validSize T env.prog stdThinRawTy (Target.ptrSize T) (Target.ptrAlign T) hwf1 hlay_raw
  have hsz_16 : Target.validSize T ⟨16⟩ = true := ty_wf_layout_sized_validSize T env.prog stdPairUsizeAlignTy ⟨16⟩ ⟨3⟩ hwf4 hlay_pair
  have hno_lay : stdLayoutTy.hasNoSafePtrs = true := stdLayoutTy_hasNoSafePtrs
  have hno_al : stdAlignTy.hasNoSafePtrs = true := stdAlignTy_hasNoSafePtrs
  have hno_u64 : u64Ty.hasNoSafePtrs = true := by simp [u64Ty, Ty.hasNoSafePtrs]
  have hno_raw : stdThinRawTy.hasNoSafePtrs = true := by simp [stdThinRawTy, Ty.hasNoSafePtrs, PtrType.safePointee]
  apply std_live_fn_spec_ctx_intro
  refine std_enter_fn_1 env TermPost func (ln 2) (ln 1) stdLayoutTy stdThinRawTy ⟨16⟩ (Target.ptrSize T) ⟨3⟩ (Target.ptrAlign T)
    _ _ hargs (by rw [hret]; exact hf0) hf1 (by rw [hret]; decide) (by decide) (by rw [hret]; exact hne01) hlay_lay hlay_raw ?_
  intro tid callers caller_fr nb ub caller_ret_ptr up fr_locals ret_ptr p1 id0 id1 v1 ty1 fr
    hlive hprov0 hprov1 _ _ _ _
  iintro ⟨⟨⟨#Hsz_fn, #Hal_fn, #Hfr_fn⟩, %heq⟩, Htok0, Hun0, Htok1, Hp1, Hdst, Hcont⟩
  injection heq with h1 heq2
  have hpair := Prod.mk.inj h1; rcases hpair with ⟨rfl, rfl⟩
  clear heq2 h1
  dsimp only [fr]; rw [hstart]; rw [hret] at hlive
  have hrl0 : func.locals.get func.ret = some stdLayoutTy := by rw [hret]; exact hf0
  std_val_hb hwide hlive hwf1 Hp1 hno_raw at hbb0, hf1
  std_sl_hl hlive pt4 id4 hprov4 Htok_t4 Hun_t4 at t4 with hbb0, hft4, hsz_16
  rename_i addr4 hbounds4
  std_sl_hl hlive pt5 id5 hprov5 Htok_t5 Hun_t5 at t5 with hbb0, hft5, hsz_8
  std_sl_hl hlive pt6 id6 hprov6 Htok_t6 Hun_t6 at t6 with hbb0, hft6, hsz_p
  std_load_un_hb hwide hlive Hun_t6 Hp1 Hpt6 with hbb0, hft6, hf1, hwf1, hno_raw
  iapply (std_live_wp_call_1 hwide (Pre := fun args => iprop(⌜args = [(.Ptr ptr, stdThinRawTy)]⌝))
    (Post := fun rv => iprop(⌜rv = .Int sz⌝)))
  { exact hbb0 }; { rfl }; { rfl }; { exact hft6 }; { exact hlive.get (by live_mem) }; { exact hwf6 }; { exact hno_raw }
  { exact hft5 }; { exact hlive.get (by live_mem) }; { exact hsz_ptr }; { exact hsz_from }; { exact hsz_wf }; { exact hsz_vsz }
  { exact hsz_conv }; { exact hsz_ret }; { exact std_abi_self_u64 }; { exact hsz_args }; { exact hsz_a1 }
  { exact std_abi_self_rawPtr .None (Or.inl rfl) }
  inext; isplitl [Hun_t5]; { iexact Hun_t5 }; isplitl [Hpt6]; { iexact Hpt6 }
  isplitr; { ipureintro; rfl }; isplitr; { iexact Hsz_fn }
  iintro %rv1 %hrv1 #Hv1 Hpt5 Hun_t6
  subst hrv1; dsimp only [StackFrame.jumpToBlock]
  iapply (std_step_opt_validate_goto hwide)
  { exact hbb7 }; { rfl }; { rfl }; { rfl }; { exact hb7 }; { exact hft5 }; { exact hlive.get (by live_mem) }; { exact hwf5 }; { exact hno_u64 }
  inext; isplitl [Hpt5]; { iexact Hpt5 }; iintro Hpt5; dsimp only [StackFrame.jumpToBlock]
  std_sd_un_hb hlive Htok_t6 Hun_t6 at t6 with hbb1, hft6
  std_sl_hl hlive pt7 id7 hprov7 Htok_t7 Hun_t7 at t7 with hbb1, hft7, hsz_8
  std_sl_hl hlive pt8 id8 hprov8 Htok_t8 Hun_t8 at t8 with hbb1, hft8, hsz_p
  std_load_un_hb hwide hlive Hun_t8 Hp1 Hpt8 with hbb1, hft8, hf1, hwf1, hno_raw
  iapply (std_live_wp_call_1 hwide (Pre := fun args => iprop(⌜args = [(.Ptr ptr, stdThinRawTy)]⌝))
    (Post := fun rv => iprop(⌜rv = stdAlignVal al⌝)))
  { exact hbb1 }; { rfl }; { rfl }; { exact hft8 }; { exact hlive.get (by live_mem) }; { exact hwf8 }; { exact hno_raw }
  { exact hft7 }; { exact hlive.get (by live_mem) }; { exact hal_ptr }; { exact hal_from }; { exact hal_wf }; { exact hal_vsz }
  { exact hal_conv }; { exact hal_ret }; { exact std_abi_self_align }; { exact hal_args }; { exact hal_a1 }
  { exact std_abi_self_rawPtr .None (Or.inl rfl) }
  inext; isplitl [Hun_t7]; { iexact Hun_t7 }; isplitl [Hpt8]; { iexact Hpt8 }
  isplitr; { ipureintro; rfl }; isplitr; { iexact Hal_fn }
  iintro %rv2 %hrv2 #Hv2 Hpt7 Hun_t8
  subst hrv2; dsimp only [StackFrame.jumpToBlock]
  iapply (std_step_opt_validate_goto hwide)
  { exact hbb8 }; { rfl }; { rfl }; { rfl }; { exact hb8 }; { exact hft7 }; { exact hlive.get (by live_mem) }; { exact hwf7 }; { exact hno_al }
  inext; isplitl [Hpt7]; { iexact Hpt7 }; iintro Hpt7; dsimp only [StackFrame.jumpToBlock]
  std_sd_un_hb hlive Htok_t8 Hun_t8 at t8 with hbb3, hft8
  have hval_tup : val_valid (GF := GF) T env (.Int sz) u64Ty ∗ val_valid (GF := GF) T env (stdAlignVal al) stdAlignTy ⊢
      val_valid (GF := GF) T env (.Tuple [.Int sz, stdAlignVal al]) stdPairUsizeAlignTy := by
    iintro ⟨Hval5, Hval7⟩
    conv => rhs; rw [val_valid.eq_def]; dsimp only [stdPairUsizeAlignTy]; unfold tuple_fields_valid; dsimp only; unfold tuple_fields_valid; dsimp only; unfold tuple_fields_valid
    isplitr; · ipureintro; rfl
    isplitl [Hval5]; · iexact Hval5
    isplitl [Hval7]; · iexact Hval7
    itrivial
  iapply (std_live_wp_assign_tuple2_uninit hwide)
  { exact hbb3 }; { rfl }; { rfl }; { exact hft4 }; { exact hlive.get (by live_mem) }
  { exact hft5 }; { exact hlive.get (by live_mem) }; { exact hft7 }; { exact hlive.get (by live_mem) }
  { exact hwf4 }; { exact hwf5 }; { exact hwf7 }; { exact hno_u64 }; { exact hno_al }; { exact hval_tup }
  inext; isplitl [Hun_t4]; { iexact Hun_t4 }; isplitl [Hpt5]; { iexact Hpt5 }; isplitl [Hpt7]; { iexact Hpt7 }
  iintro Hpt4 Hpt5 Hpt7
  std_sd_hb hlive Htok_t7 Hpt7 at t7 with hbb3, hft7
  std_sd_hb hlive Htok_t5 Hpt5 at t5 with hbb3, hft5
  have hpos4 : 0 < addr4 := hbounds4.1
  have hal4 : (⟨3⟩ : Align).isAligned addr4 = true := hbounds4.2.1
  have hinb4 : SpecInt.inBounds (addr4 + (⟨16⟩ : Size).bytes) .Unsigned (Target.ptrSize T) = true := hbounds4.2.2
  have hinb4_0 : SpecInt.inBounds addr4 .Unsigned (Target.ptrSize T) = true :=
    live_place_inbounds_of_stack (p := { ptr := pt4.widen none, aligned := true }) hpos4 hinb4
  have hinb4_8 : SpecInt.inBounds (addr4 + (⟨8⟩ : Offset).bytes) .Unsigned (Target.ptrSize T) = true :=
    specInt_inBounds_unsigned_le (by simp [Size.bytes]; omega) (by simp [Size.bytes]) hinb4
  have hal_flds4 : ∀ f ∈ ([(⟨0⟩, u64Ty), (⟨8⟩, stdAlignTy)] : List (Offset × Ty)),
      ∀ fsz fal, f.2.layout? T = some (.Sized fsz fal) → fal.isAligned (pt4.addr + f.1.bytes) = true := by
    intro f hf fsz fal hfl; rcases List.mem_cons.mp hf with rfl | hf
    · rw [hlay_u64] at hfl; cases hfl
      have hm8 : (⟨3⟩ : Align).isAligned (addr4 - 8) = true := by
        have h3 : (⟨3⟩ : Align).bytes = 8 := rfl
        have hal4' : addr4.emod 8 = 0 := by simpa [Align.isAligned, h3] using hal4
        have hsub : (addr4 - 8).emod 8 = 0 :=
          Eq.trans (by rw [show addr4 - 8 = addr4 + (-1) * 8 by omega]; exact Int.add_mul_emod_self_right addr4 (-1) 8) hal4'
        simpa [Align.isAligned, h3] using hsub
      simpa [pt4, Size.bytes] using std_u64Al_isAligned_add_eight (T := T) hm8
    · rcases List.mem_cons.mp hf with rfl | hf
      · rw [hlay_al] at hfl; cases hfl; exact std_isAligned_eight_add_eight hal4
      · simp at hf
  have hinb_off0 : SpecInt.inBounds (⟨0⟩ : Offset).bytes .Signed (Target.ptrSize T) = true := by
    rw [hptrSize]; decide
  have hinb_off8 : SpecInt.inBounds (⟨8⟩ : Offset).bytes .Signed (Target.ptrSize T) = true := by
    rw [hptrSize]; decide
  have hcast : ∀ p dq v, live_place_pts (GF := GF) T env p dq v stdPairUsizeAlignTy ⊢
      live_place_pts (GF := GF) T env p dq v (Ty.Tuple [(⟨0⟩, u64Ty), (⟨8⟩, stdAlignTy)] ⟨⟨16⟩, ⟨3⟩, none⟩ none) := by
    intro p dq v; dsimp only [stdPairUsizeAlignTy]; iintro H; iexact H
  have huncast : ∀ p dq v,
      live_place_pts (GF := GF) T env p dq v (Ty.Tuple [(⟨0⟩, u64Ty), (⟨8⟩, stdAlignTy)] ⟨⟨16⟩, ⟨3⟩, none⟩ none) ⊢
      live_place_pts (GF := GF) T env p dq v stdPairUsizeAlignTy := by
    intro p dq v; dsimp only [stdPairUsizeAlignTy]; iintro H; iexact H
  icases stackSlotTok_to_live_place_inbounds id4 .Stack addr4 ⟨16⟩ ⟨3⟩ $$ Htok_t4 with ⟨Htok_t4, #Hinb4⟩
  std_sl_hl hlive pt2 id2 hprov2 Htok_t2 Hun_t2 at t2 with hbb3, hft2, hsz_8
  iapply (live_wp_assign_field_load_local_uninit hwide (vals := [.Int sz, stdAlignVal al]) (dq := .own 1))
  { exact hbb3 }; { rfl }; { rfl }; { exact hft2 }; { exact hlive.get (by live_mem) }
  { exact hft4 }; { exact hlive.get (by live_mem) }; { exact hwf4 }; { exact hwf2 }; { exact hno_u64 }
  { rfl }; { rfl }; { exact hlay_pair }; { exact hlay_u64 }; { decide }
  { exact hinb_off0 }
  { simpa [pt4, Size.bytes] using hinb4_0 }
  { exact hal_flds4 }
  inext; isplitl [Hun_t2]; { iexact Hun_t2 }
  isplitl [Hpt4]; { iapply hcast; iexact Hpt4 }
  isplitr; { iexact Hinb4 }
  iintro Hpt2 Hpt4 _
  std_sl_hl hlive pt3 id3 hprov3 Htok_t3 Hun_t3 at t3 with hbb3, hft3, hsz_8
  iapply (live_wp_assign_field_load_local_uninit hwide (vals := [.Int sz, stdAlignVal al]) (dq := .own 1))
  { exact hbb3 }; { rfl }; { rfl }; { exact hft3 }; { exact hlive.get (by live_mem) }
  { exact hft4 }; { exact hlive.get (by live_mem) }; { exact hwf4 }; { exact hwf3 }; { exact hno_al }
  { rfl }; { rfl }; { exact hlay_pair }; { exact hlay_al }; { decide }
  { exact hinb_off8 }
  { exact hinb4_8 }
  { exact hal_flds4 }
  inext; isplitl [Hun_t3]; { iexact Hun_t3 }; isplitl [Hpt4]; { iexact Hpt4 }; isplitr; { iexact Hinb4 }
  iintro Hpt3 Hpt4 _
  ihave Hpt4 := huncast $$ Hpt4
  std_sd_hb hlive Htok_t4 Hpt4 at t4 with hbb3, hft4
  std_sl_hl hlive pt9 id9 hprov9 Htok_t9 Hun_t9 at t9 with hbb3, hft9, hsz_8
  std_load_un_hb hwide hlive Hun_t9 Hpt2 Hpt9 with hbb3, hft9, hft2, hwf2, hno_u64
  std_sl_hl hlive pt10 id10 hprov10 Htok_t10 Hun_t10 at t10 with hbb3, hft10, hsz_8
  std_load_un_hb hwide hlive Hun_t10 Hpt3 Hpt10 with hbb3, hft10, hft3, hwf3, hno_al
  iapply (std_live_wp_call_2 hwide (Pre := fun args => iprop(⌜args = [(.Int sz, u64Ty), (stdAlignVal al, stdAlignTy)]⌝))
    (Post := fun rv => iprop(⌜rv = stdLayoutVal sz al⌝)))
  { exact hbb3 }; { rfl }; { rfl }; { exact hft9 }; { exact hlive.get (by live_mem) }; { exact hwf9 }; { exact hno_u64 }
  { exact hft10 }; { exact hlive.get (by live_mem) }; { exact hwf10 }; { exact hno_al }
  { exact hf0 }; { exact hlive.get (by live_mem) }; { exact hfr_ptr }; { exact hfr_from }; { exact hfr_wf }; { exact hfr_vsz }
  { exact hfr_conv }; { exact hfr_ret }; { exact std_abi_self_layout }; { exact hfr_args }
  { exact hfr_a1 }; { exact hfr_a2 }; { exact std_abi_self_u64 }; { exact std_abi_self_align }
  inext; isplitl [Hun0]; { iexact Hun0 }; isplitl [Hpt9]; { iexact Hpt9 }; isplitl [Hpt10]; { iexact Hpt10 }
  isplitr; { ipureintro; rfl }; isplitr; { iexact Hfr_fn }
  iintro %rv3 %hrv3 #Hv3 Hp0 Hun_t9 Hun_t10
  subst hrv3; dsimp only [StackFrame.jumpToBlock]
  iapply (std_step_opt_validate_goto hwide)
  { exact hbb9 }; { rfl }; { rfl }; { rfl }; { exact hb9 }; { exact hf0 }; { exact hlive.get (by live_mem) }; { exact hwf0 }; { exact hno_lay }
  inext; isplitl [Hp0]; { iexact Hp0 }; iintro Hp0; dsimp only [StackFrame.jumpToBlock]
  std_sd_un_hb hlive Htok_t10 Hun_t10 at t10 with hbb5, hft10
  std_sd_un_hb hlive Htok_t9 Hun_t9 at t9 with hbb5, hft9
  std_sd_hb hlive Htok_t3 Hpt3 at t3 with hbb5, hft3
  std_sd_hb hlive Htok_t2 Hpt2 at t2 with hbb5, hft2
  std_ret1_hb hwide hlive Htok0 Hp0 Htok1 Hp1 Hdst Hcont with
    hbb5, hret, hrl0, hlay_lay, hwf0, hno_lay, id1, (.Ptr ptr), stdThinRawTy, hf1, hlay_raw, hprov1
  ipureintro; rfl

end StdLayout

/-! ## Section 3: Heap Alloc & Dealloc Chain -/

section StdAlloc

theorem std_abi_self_resultSliceNonNullAllocError :
    checkAbiCompatibility stdResultSliceNonNullAllocErrorTy stdResultSliceNonNullAllocErrorTy = .ret true := by
  refine std_abi_self_enum2 stdResultSliceNonNullAllocErrorTy _ _ stdI64IntTy _ ⟨16⟩ ⟨3⟩ rfl (by decide) ?_ ?_
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact std_abi_self_tuple1 stdNonNullSliceTy ⟨16⟩ ⟨3⟩ (std_abi_self_nonNull .ElementCount (Or.inr rfl)) (by decide) (by decide)
  · refine std_abi_self_tuple1 (.Tuple [] ⟨⟨0⟩, ⟨0⟩, none⟩ none) ⟨16⟩ ⟨3⟩ ?_ (by decide) (by decide)
    exact std_abi_self_unit

theorem std_align_isAligned_add (al1 al2 : Align) (a off : Int)
    (hal1 : al1.isAligned a = true) (hle : al2.log2 ≤ al1.log2) (hoff : al2.isAligned off = true) :
    al2.isAligned (a + off) = true := by
  dsimp only [Align.isAligned, Align.bytes, Align.bytesNat] at hal1 hoff ⊢
  simp only [beq_iff_eq] at hal1 hoff ⊢
  obtain ⟨k1, hk1⟩ := Int.dvd_of_emod_eq_zero hal1
  obtain ⟨k2, hk2⟩ := Int.dvd_of_emod_eq_zero hoff
  obtain ⟨q, hq⟩ := Nat.pow_dvd_pow 2 hle
  have hq' : (Int.ofNat (2 ^ al1.log2) : Int) = Int.ofNat (2 ^ al2.log2) * Int.ofNat q := by
    rw [hq]; exact Int.natCast_mul _ _
  apply Int.emod_eq_zero_of_dvd
  refine ⟨Int.ofNat q * k1 + k2, ?_⟩
  calc a + off = Int.ofNat (2 ^ al1.log2) * k1 + Int.ofNat (2 ^ al2.log2) * k2 := by rw [hk1, hk2]
    _ = (Int.ofNat (2 ^ al2.log2) * Int.ofNat q) * k1 + Int.ofNat (2 ^ al2.log2) * k2 := by rw [hq']
    _ = Int.ofNat (2 ^ al2.log2) * (Int.ofNat q * k1 + k2) := by
      rw [Int.mul_assoc, ← Int.mul_add]

theorem std_inBounds_u64_of_le (a b : Int) (ha : 0 ≤ a) (hle : a ≤ b)
    (hb : SpecInt.inBounds b .Unsigned ⟨8⟩ = true) :
    SpecInt.inBounds a .Unsigned ⟨8⟩ = true := by
  have hb' : u64IntTy.canRepresent b = true := hb
  have h := (u64_canRepresent_iff b).mp hb'
  exact (u64_canRepresent_iff a).mpr ⟨ha, by omega⟩

theorem std_live_wp_assign_unitTuple_uninit {T : Type} [Target T] {hlc : HasLC} {GF : BundledGFunctors}
    [InvGS_gen hlc GF] [BasicMemGS T GF] [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF] (hwide : Target.WidePtrWf T)
    (env : GlobalEnv (BasicMem T)) (TermPost : TerminationInfo → IProp GF) (tid : ThreadId)
    (exits : BbName → Thread (BasicMem T) → IProp GF) (callers : SpecList (StackFrame (BasicMem T)))
    (fr : StackFrame (BasicMem T)) (up : SpecList (ThinPointer (BasicProvenance Unit))) (blk : BasicBlock)
    (dst : LocalName) (dst_ptr : ThinPointer (BasicProvenance Unit))
    (hblk : fr.func.blocks.get fr.next_block = some blk) (hne : (fr.next_stmt == blk.statements.len) = false)
    (hstmt : blk.statements.indexAtM fr.next_stmt = .ret (.Assign (.Local dst) (.Tuple [] unitTy)))
    (hfdst : fr.func.locals.get dst = some unitTy) (hdst : fr.locals.get dst = some dst_ptr)
    (hwf_u : unitTy.Wf T env.prog) :
    ▷ (live_place_pts_uninit T env { ptr := dst_ptr.widen none, aligned := true } (.own 1) unitTy ∗
      (live_place_pts T env { ptr := dst_ptr.widen none, aligned := true } (.own 1) (.Tuple []) unitTy -∗
        cfg_region_wp env TermPost tid exits { stack := callers ++ [{ fr with next_stmt := fr.next_stmt + 1 }], state := .Enabled, unwind_payloads := up })) ⊢
      cfg_region_wp env TermPost tid exits { stack := callers ++ [fr], state := .Enabled, unwind_payloads := up } := by
  refine live_wp_assign_place_uninit env TermPost tid exits callers fr up blk (.Local dst) (.Tuple [] unitTy) _ hblk hne hstmt ?_
  iintro ⟨Hdst, Hk⟩
  ihave Hpl := iwp_evalPlace_local (threadWP env TermPost) NoErrPost tid (Ms := ⊤)
    { stack := callers ++ [fr], state := .Enabled, unwind_payloads := up } env dst fr unitTy dst_ptr
    (Thread.curFrame_append_singleton callers fr .Enabled up) hfdst hdst $$ []; · itrivial
  iapply IrisITree.wpi_wand $$ Hpl; iintro %res %hres; subst hres; dsimp only
  apply (iwp_evalValue_tuple (threadWP env TermPost) NoErrPost tid)
  ihave Hnil := iwp_evalValueList_nil (threadWP env TermPost) NoErrPost tid
    { stack := callers ++ [fr], state := .Enabled, unwind_payloads := up } env
  iintro ⟨Hdst, Hk⟩
  iapply IrisITree.wpi_wand $$ [Hnil]; · iapply Hnil; itrivial
  iintro %res2 %hres2; rcases res2 with ⟨vals, th1⟩; rcases Prod.mk.inj hres2 with ⟨hvals, rfl⟩
  have hnil : vals = [] := hvals
  subst hnil; dsimp only
  isplitr; · ipureintro; exact ⟨rfl, hwide, hwf_u⟩
  isplitl [Hdst]; · iexact Hdst
  isplitr; · unfold val_valid tuple_fields_valid; dsimp only [unitTy]; isplitr; (· ipureintro; rfl); iempintro
  iintro Hdst'; iexists callers, fr; isplitr; · ipureintro; exact ⟨rfl, rfl⟩
  iapply Hk $$ Hdst'

theorem std_iwp_evalValue_transmute_nonNull_to_rawPtr {T : Type} [Target T] {hlc : HasLC} {GF : BundledGFunctors}
    [InvGS_gen hlc GF] [BasicMemGS T GF] [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF]
    (env : GlobalEnv (BasicMem T)) (TermPost : TerminationInfo → IProp GF) (tid : ThreadId)
    (callers : SpecList (StackFrame (BasicMem T))) (fr : StackFrame (BasicMem T))
    (up : SpecList (ThinPointer (BasicProvenance Unit))) (ptrLoc : LocalName)
    (loc_ptr thin_ptr : ThinPointer (BasicProvenance Unit)) (dq : DFrac)
    (hf : fr.func.locals.get ptrLoc = some stdNonNullThinTy) (hget : fr.locals.get ptrLoc = some loc_ptr)
    (hwf_nn : stdNonNullThinTy.Wf T env.prog)
    (haddr : SpecInt.inBounds thin_ptr.addr .Unsigned (Target.ptrSize T) = true) :
    let th : Thread (BasicMem T) := { stack := callers ++ [fr], state := .Enabled, unwind_payloads := up }
    let v : MrValue := .Ptr (thin_ptr.widen none)
    live_place_pts T env { ptr := loc_ptr.widen none, aligned := true } dq v stdNonNullThinTy ⊢
      WPi embedLangStep tid (ExceptT.run (th.evalValueLang env (.UnOp (.Cast (.Transmute stdThinRawTy)) (.Load (.Local ptrLoc))))) @>
        langH T (threadWP env TermPost) NoErrPost; ⊤{{ res,
          iprop(⌜res = ((v, stdThinRawTy), th)⌝ ∗ live_place_pts T env { ptr := loc_ptr.widen none, aligned := true } dq v stdNonNullThinTy) }} := by
  intro th v; iintro Hp
  ihave Hld := iwp_evalValue_load_local_noSafePtrs_live (threadWP env TermPost) NoErrPost tid th env fr ptrLoc stdNonNullThinTy
    loc_ptr dq v (Thread.curFrame_append_singleton callers fr .Enabled up) hf hget hwf_nn stdNonNullThinTy_hasNoSafePtrs $$ Hp
  apply (iwp_evalValue_unOp_cast_transmute_noSafePtrs (threadWP env TermPost) NoErrPost tid) _ _ stdThinRawTy (.Load (.Local ptrLoc))
    (by simp [Ty.hasNoSafePtrs, PtrType.safePointee])
  iintro Hld; iapply IrisITree.wpi_wand $$ Hld; iintro %res1 ⟨%hres1, Hp'⟩; subst hres1; dsimp only
  obtain ⟨bs_u8, _, henc_raw, _⟩ := encodePtr_eq_ret T thin_ptr haddr
  let bs : SpecList (AbstractByte (BasicProvenance Unit)) :=
    SpecList.mapWithIdx bs_u8 fun i b => AbstractByte.Init b (thin_ptr.provenance.map fun p => ⟨p, i⟩)
  have hdec_ptr := decodePtr_encodePtr_ret T thin_ptr bs ((runPanic_eq_ok_iff _ _).mpr henc_raw)
  have hdec_new : OptionT.run (@Ty.decode T _ (BasicProvenance Unit) instBEqProd stdThinRawTy bs) = .ret (some v) := by
    unfold Ty.decode; have hwp : (PtrType.Raw .None).asWidePair T = .ret none := rfl
    simp only [OptionT.run_bind, hwp]
    change OptionT.run (do let ptr ← decodePtr T bs; return Value.Ptr (ptr.widen none)) = _
    simp only [OptionT.run_bind, hdec_ptr, Pure.pure, Option.elimM]; rfl
  have henc_old : Ty.encode T stdNonNullThinTy v = .ret bs := by
    unfold stdNonNullThinTy; rw [Ty.encode]; unfold Ty.encode
    have hwp0 : (PtrType.Raw .None).asWidePair T = .ret none := rfl
    simp only [v, hwp0, ThinPointer.widen, Option.isNone_none, assertM, ↓reduceIte, pure_bind]; exact henc_raw
  iexists Target.ptrAlign T, Target.ptrAlign T, Target.ptrSize T, bs, v
  isplitr
  · ipureintro; exact ⟨rfl, by simp [Ty.layout]; rfl, henc_old, std_ty_decode_basicProv_to_mem stdThinRawTy bs _ hdec_new⟩
  isplitr
  · unfold val_valid ptr_valid; dsimp only [ThinPointer.widen, PtrType.metaKind, PtrType.safePointee]
    isplitr; · ipureintro; exact haddr
    isplitr; · ipureintro; trivial
    iempintro
  iintro _; isplitr; · ipureintro; rfl
  iexact Hp'

theorem std_stackSlot_live_uninit_split_dealloc {T : Type} [Target T] {GF : BundledGFunctors} [BasicMemGS T GF]
    (env : GlobalEnv (BasicMem T)) (aid : AllocId) (ptr : ThinPointer (BasicProvenance Unit))
    (sz : Size) (al : Align) (ty : Ty)
    (hprov : ptr.provenance = some (aid, ())) (hlay : ty.layout? T = some (.Sized sz al)) (hpos : sz.bytesNat > 0) :
    stackSlotTok T aid .Heap ptr.addr sz al ∗
      live_place_pts_uninit T env { ptr := ptr.widen none, aligned := true } (.own 1) ty ⊢@{IProp GF}
      alloc_info (T := T) aid .Heap ptr.addr sz al ∗
      alloc_alive (T := T) aid .Heap sz (.own 1) ∗
      place_pts_uninit T env { ptr := ptr.widen none, aligned := true } (.own 1) ty := by
  iintro ⟨Htok, Hun⟩
  unfold stackSlotTok; have hne : sz.bytesNat ≠ 0 := by omega
  simp only [hne, ↓reduceIte]
  icases Htok with ⟨#Hi, _⟩
  icases (live_place_pts_uninit_to_raw_and_alive env { ptr := ptr.widen none, aligned := true } (.own 1) ty sz al hlay hpos).mp $$ Hun with
    ⟨%aid', %kind', %ba', %asz', %aal', %⟨hprov', hasz_pos⟩, #Hi', Hpu, Hal⟩
  have hid : aid' = aid := by
    dsimp only [ThinPointer.widen] at hprov'
    rw [hprov] at hprov'; injection hprov' with hp; exact (Prod.ext_iff.mp hp).1.symm
  subst aid'
  ihave %heq := alloc_info_agree (T := T) (id := aid) .Heap kind' ptr.addr ba' sz asz' al aal' $$ Hi Hi'
  rcases heq with ⟨rfl, rfl, rfl, rfl⟩
  have hsc : scaleDFrac (.own 1) (qpMulNat sz.bytesNat hpos (qp_nat_inv_default sz.bytesNat)) = .own 1 := by
    have hinv : qp_nat_inv_default sz.bytesNat = qp_nat_inv sz.bytesNat hpos := by
      unfold qp_nat_inv_default; simp [hpos]
    rw [hinv, qpMulNat_qp_nat_inv sz.bytesNat hpos, scaleDFrac_one]
  rw [hsc]
  iframe Hi Hal Hpu

theorem std_live_wp_call_3 {T : Type} [Target T] {hlc : HasLC} {GF : BundledGFunctors}
    [InvGS_gen hlc GF] [BasicMemGS T GF] [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF]
    (hwide : Target.WidePtrWf T)
    (env : GlobalEnv (BasicMem T)) (TermPost : TerminationInfo → IProp GF) (tid : ThreadId)
    (exits : BbName → Thread (BasicMem T) → IProp GF) (callers : SpecList (StackFrame (BasicMem T)))
    (caller_fr : StackFrame (BasicMem T)) (up : SpecList (ThinPointer (BasicProvenance Unit)))
    (blk : BasicBlock) (fnName : FnName) (fnPtrTy : Ty) (conv : CallingConvention)
    (arg1Loc arg2Loc arg3Loc retLoc : LocalName) (nb : BbName) (ub : Option BbName) (callee : Function)
    (fnPtr arg1Ptr arg2Ptr arg3Ptr retPtr : ThinPointer (BasicProvenance Unit))
    (arg1_ty arg2_ty arg3_ty cal_arg1_ty cal_arg2_ty cal_arg3_ty ret_ty : Ty)
    (arg1Cal arg2Cal arg3Cal : LocalName) (arg1Val arg2Val arg3Val : MrValue)
    (Pre : SpecList (MrValue × Ty) → IProp GF) (Post : MrValue → IProp GF)
    (hbb : caller_fr.func.blocks.get caller_fr.next_block = some blk)
    (hlen : (caller_fr.next_stmt == blk.statements.len) = true)
    (hterm : blk.terminator = .Call (.Constant (.FnPointer fnName) fnPtrTy) conv
      [.InPlace (.Local arg1Loc), .InPlace (.Local arg2Loc), .InPlace (.Local arg3Loc)] (.Local retLoc) (some nb) ub)
    (hfty_1 : caller_fr.func.locals.get arg1Loc = some arg1_ty) (hget_1 : caller_fr.locals.get arg1Loc = some arg1Ptr)
    (hwf_1 : arg1_ty.Wf T env.prog) (hno_1 : arg1_ty.hasNoSafePtrs = true)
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
    (hcal_3 : callee.locals.get arg3Cal = some cal_arg3_ty) (hcompat_3 : checkAbiCompatibility arg3_ty cal_arg3_ty = .ret true) :
    ▷ (live_place_pts_uninit T env { ptr := retPtr.widen none, aligned := true } (.own 1) ret_ty ∗
        live_place_pts T env { ptr := arg1Ptr.widen none, aligned := true } (.own 1) arg1Val arg1_ty ∗
        live_place_pts T env { ptr := arg2Ptr.widen none, aligned := true } (.own 1) arg2Val arg2_ty ∗
        live_place_pts T env { ptr := arg3Ptr.widen none, aligned := true } (.own 1) arg3Val arg3_ty ∗
        Pre [(arg1Val, arg1_ty), (arg2Val, arg2_ty), (arg3Val, arg3_ty)] ∗
        live_fn_spec env TermPost callee Pre Post ∗
        (∀ ret_val, Post ret_val -∗ val_valid T env ret_val ret_ty -∗
          live_place_pts T env { ptr := retPtr.widen none, aligned := true } (.own 1) ret_val ret_ty -∗
          live_place_pts_uninit T env { ptr := arg1Ptr.widen none, aligned := true } (.own 1) arg1_ty -∗
          live_place_pts_uninit T env { ptr := arg2Ptr.widen none, aligned := true } (.own 1) arg2_ty -∗
          live_place_pts_uninit T env { ptr := arg3Ptr.widen none, aligned := true } (.own 1) arg3_ty -∗
          cfg_region_wp env TermPost tid exits
            { stack := callers ++ [caller_fr.jumpToBlock nb], state := .Enabled, unwind_payloads := up })) ⊢
      cfg_region_wp env TermPost tid exits { stack := callers ++ [caller_fr], state := .Enabled, unwind_payloads := up } := by
  iintro ⟨Hret, Ha1, Ha2, Ha3, Hpre, Hfn, Hk⟩
  let Q : IProp GF :=
    iprop(live_place_pts_uninit T env { ptr := arg1Ptr.widen none, aligned := true } (.own 1) arg1_ty ∗
      live_place_pts_uninit T env { ptr := arg2Ptr.widen none, aligned := true } (.own 1) arg2_ty ∗
      live_place_pts_uninit T env { ptr := arg3Ptr.widen none, aligned := true } (.own 1) arg3_ty)
  iapply (live_wp_call_frame hwide env TermPost tid exits callers caller_fr up blk fnName fnPtrTy conv
    [.InPlace (.Local arg1Loc), .InPlace (.Local arg2Loc), .InPlace (.Local arg3Loc)]
    retLoc nb ub callee fnPtr retPtr ret_ty ret_ty Pre Post
    hbb hlen hterm hfty_ret hget_ret hfn_ptr hfn_from hwf_fn hvsz hconv hcal_ret rfl hret_compat
    iprop(live_place_pts T env { ptr := arg1Ptr.widen none, aligned := true } (.own 1) arg1Val arg1_ty ∗
      live_place_pts T env { ptr := arg2Ptr.widen none, aligned := true } (.own 1) arg2Val arg2_ty ∗
      live_place_pts T env { ptr := arg3Ptr.widen none, aligned := true } (.own 1) arg3Val arg3_ty ∗
      Pre [(arg1Val, arg1_ty), (arg2Val, arg2_ty), (arg3Val, arg3_ty)])
    Q [(arg1Val, arg1_ty), (arg2Val, arg2_ty), (arg3Val, arg3_ty)] ?_ (by rw [hargs]; rfl) ?_)
  · iintro ⟨Ha1, Ha2, Ha3, Hp⟩
    iapply (evalArgsWP_inPlace_local_noSafePtrs env TermPost tid arg1Loc _ callers caller_fr up arg1_ty arg1Ptr arg1Val hfty_1 hget_1 hwf_1 hno_1)
    isplitl [Ha1]; · iexact Ha1
    iintro Hu1 #Hv1
    iapply (evalArgsWP_inPlace_local_noSafePtrs env TermPost tid arg2Loc _ callers caller_fr up arg2_ty arg2Ptr arg2Val hfty_2 hget_2 hwf_2 hno_2)
    isplitl [Ha2]; · iexact Ha2
    iintro Hu2 #Hv2
    iapply (evalArgsWP_inPlace_local_noSafePtrs env TermPost tid arg3Loc [] callers caller_fr up arg3_ty arg3Ptr arg3Val hfty_3 hget_3 hwf_3 hno_3)
    isplitl [Ha3]; · iexact Ha3
    iintro Hu3 #Hv3; dsimp only [evalArgsWP, listSep]
    isplitr; · ipureintro; exact ⟨rfl, rfl⟩
    isplitr; · { isplitr; { iexact Hv1 }; isplitr; { iexact Hv2 }; isplitr; { iexact Hv3 }; iempintro }
    isplitl [Hp]; · iexact Hp
    dsimp only [Q]; iframe Hu1 Hu2 Hu3
  · intro loc cval cty hc; rw [hargs] at hc; simp at hc; rcases hc with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
    · exact ⟨cal_arg1_ty, hcal_1, hcompat_1, hwf_1⟩
    · exact ⟨cal_arg2_ty, hcal_2, hcompat_2, hwf_2⟩
    · exact ⟨cal_arg3_ty, hcal_3, hcompat_3, hwf_3⟩
  · inext; isplitl [Hret]; · iexact Hret
    isplitl [Ha1 Ha2 Ha3 Hpre]; · iframe Ha1 Ha2 Ha3 Hpre
    isplitl [Hfn]; · iexact Hfn
    iintro %rv ⟨Hu1, Hu2, Hu3⟩ Hp Hr
    icases live_place_pts_extract_val_valid env _ _ rv ret_ty $$ Hr with ⟨Hr, #Hv⟩
    iapply Hk $$ Hp Hv Hr Hu1 Hu2 Hu3

theorem evalArgsWP_byValue_const_bool {T : Type} [Target T] {hlc : HasLC} {GF : BundledGFunctors}
    [InvGS_gen hlc GF] [BasicMemGS T GF] [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF]
    (env : GlobalEnv (BasicMem T)) (TermPost : TerminationInfo → IProp GF) (tid : ThreadId)
    (b : Bool) (rest : SpecList ArgumentExpr) (th : Thread (BasicMem T))
    (Φ : SpecList (MrValue × Ty) × Thread (BasicMem T) → IProp GF) :
    evalArgsWP (threadWP env TermPost) tid env rest th (fun (vs, th') => Φ ((.Bool b, .Bool) :: vs, th')) ⊢
      evalArgsWP (threadWP env TermPost) tid env (.ByValue (.Constant (.Bool b) .Bool) :: rest) th Φ := by
  dsimp only [evalArgsWP]
  refine iwp_evalArgumentLang_byValue (threadWP env TermPost) NoErrPost tid th env (.Constant (.Bool b) .Bool)
    (fun (v, th1) => evalArgsWP (threadWP env TermPost) tid env rest th1 (fun (vs, th2) => Φ (v :: vs, th2)))
    (evalArgsWP (threadWP env TermPost) tid env rest th (fun (vs, th') => Φ ((.Bool b, .Bool) :: vs, th'))) ?_
  iintro Hrest
  ihave Hc := iwp_evalValue_constant_bool (threadWP env TermPost) NoErrPost tid (Ms := ⊤) th env b .Bool $$ []; · itrivial
  iapply IrisITree.wpi_wand $$ Hc; iintro %res %hres
  rcases res with ⟨⟨v, ty⟩, th1⟩; rcases Prod.mk.inj hres.symm with ⟨hvt, rfl⟩; rcases Prod.mk.inj hvt with ⟨rfl, rfl⟩
  iexact Hrest

theorem std_live_wp_call_3_constBool {T : Type} [Target T] {hlc : HasLC} {GF : BundledGFunctors}
    [InvGS_gen hlc GF] [BasicMemGS T GF] [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF]
    (hwide : Target.WidePtrWf T)
    (env : GlobalEnv (BasicMem T)) (TermPost : TerminationInfo → IProp GF) (tid : ThreadId)
    (exits : BbName → Thread (BasicMem T) → IProp GF) (callers : SpecList (StackFrame (BasicMem T)))
    (caller_fr : StackFrame (BasicMem T)) (up : SpecList (ThinPointer (BasicProvenance Unit)))
    (blk : BasicBlock) (fnName : FnName) (fnPtrTy : Ty) (conv : CallingConvention)
    (arg1Loc arg2Loc retLoc : LocalName) (b3 : Bool) (nb : BbName) (ub : Option BbName) (callee : Function)
    (fnPtr arg1Ptr arg2Ptr retPtr : ThinPointer (BasicProvenance Unit))
    (arg1_ty arg2_ty cal_arg1_ty cal_arg2_ty cal_arg3_ty ret_ty : Ty)
    (arg1Cal arg2Cal arg3Cal : LocalName) (arg1Val arg2Val : MrValue)
    (Pre : SpecList (MrValue × Ty) → IProp GF) (Post : MrValue → IProp GF)
    (hbb : caller_fr.func.blocks.get caller_fr.next_block = some blk)
    (hlen : (caller_fr.next_stmt == blk.statements.len) = true)
    (hterm : blk.terminator = .Call (.Constant (.FnPointer fnName) fnPtrTy) conv
      [.InPlace (.Local arg1Loc), .InPlace (.Local arg2Loc), .ByValue (.Constant (.Bool b3) .Bool)] (.Local retLoc) (some nb) ub)
    (hfty_1 : caller_fr.func.locals.get arg1Loc = some arg1_ty) (hget_1 : caller_fr.locals.get arg1Loc = some arg1Ptr)
    (hwf_1 : arg1_ty.Wf T env.prog) (hno_1 : arg1_ty.hasNoSafePtrs = true)
    (hfty_2 : caller_fr.func.locals.get arg2Loc = some arg2_ty) (hget_2 : caller_fr.locals.get arg2Loc = some arg2Ptr)
    (hwf_2 : arg2_ty.Wf T env.prog) (hno_2 : arg2_ty.hasNoSafePtrs = true)
    (hwf_b : Ty.Bool.Wf T env.prog)
    (hfty_ret : caller_fr.func.locals.get retLoc = some ret_ty) (hget_ret : caller_fr.locals.get retLoc = some retPtr)
    (hfn_ptr : env.fn_ptrs.get fnName = some fnPtr) (hfn_from : (env.fnFromPtr (.Ptr (fnPtr.widen none))).run = .ret (.ok callee))
    (hwf_fn : Function.Wf T callee env.prog) (hvsz : Function.localsValidSize T callee = true)
    (hconv : conv = callee.calling_convention) (hcal_ret : callee.locals.get callee.ret = some ret_ty)
    (hret_compat : checkAbiCompatibility ret_ty ret_ty = .ret true)
    (hargs : callee.args = [arg1Cal, arg2Cal, arg3Cal])
    (hcal_1 : callee.locals.get arg1Cal = some cal_arg1_ty) (hcompat_1 : checkAbiCompatibility arg1_ty cal_arg1_ty = .ret true)
    (hcal_2 : callee.locals.get arg2Cal = some cal_arg2_ty) (hcompat_2 : checkAbiCompatibility arg2_ty cal_arg2_ty = .ret true)
    (hcal_3 : callee.locals.get arg3Cal = some cal_arg3_ty) (hcompat_3 : checkAbiCompatibility .Bool cal_arg3_ty = .ret true) :
    ▷ (live_place_pts_uninit T env { ptr := retPtr.widen none, aligned := true } (.own 1) ret_ty ∗
        live_place_pts T env { ptr := arg1Ptr.widen none, aligned := true } (.own 1) arg1Val arg1_ty ∗
        live_place_pts T env { ptr := arg2Ptr.widen none, aligned := true } (.own 1) arg2Val arg2_ty ∗
        Pre [(arg1Val, arg1_ty), (arg2Val, arg2_ty), (.Bool b3, .Bool)] ∗
        live_fn_spec env TermPost callee Pre Post ∗
        (∀ ret_val, Post ret_val -∗ val_valid T env ret_val ret_ty -∗
          live_place_pts T env { ptr := retPtr.widen none, aligned := true } (.own 1) ret_val ret_ty -∗
          live_place_pts_uninit T env { ptr := arg1Ptr.widen none, aligned := true } (.own 1) arg1_ty -∗
          live_place_pts_uninit T env { ptr := arg2Ptr.widen none, aligned := true } (.own 1) arg2_ty -∗
          cfg_region_wp env TermPost tid exits
            { stack := callers ++ [caller_fr.jumpToBlock nb], state := .Enabled, unwind_payloads := up })) ⊢
      cfg_region_wp env TermPost tid exits { stack := callers ++ [caller_fr], state := .Enabled, unwind_payloads := up } := by
  iintro ⟨Hret, Ha1, Ha2, Hpre, Hfn, Hk⟩
  let Q : IProp GF :=
    iprop(live_place_pts_uninit T env { ptr := arg1Ptr.widen none, aligned := true } (.own 1) arg1_ty ∗
      live_place_pts_uninit T env { ptr := arg2Ptr.widen none, aligned := true } (.own 1) arg2_ty)
  iapply (live_wp_call_frame hwide env TermPost tid exits callers caller_fr up blk fnName fnPtrTy conv
    [.InPlace (.Local arg1Loc), .InPlace (.Local arg2Loc), .ByValue (.Constant (.Bool b3) .Bool)]
    retLoc nb ub callee fnPtr retPtr ret_ty ret_ty Pre Post
    hbb hlen hterm hfty_ret hget_ret hfn_ptr hfn_from hwf_fn hvsz hconv hcal_ret rfl hret_compat
    iprop(live_place_pts T env { ptr := arg1Ptr.widen none, aligned := true } (.own 1) arg1Val arg1_ty ∗
      live_place_pts T env { ptr := arg2Ptr.widen none, aligned := true } (.own 1) arg2Val arg2_ty ∗
      Pre [(arg1Val, arg1_ty), (arg2Val, arg2_ty), (.Bool b3, .Bool)])
    Q [(arg1Val, arg1_ty), (arg2Val, arg2_ty), (.Bool b3, .Bool)] ?_ (by rw [hargs]; rfl) ?_)
  · iintro ⟨Ha1, Ha2, Hp⟩
    iapply (evalArgsWP_inPlace_local_noSafePtrs env TermPost tid arg1Loc _ callers caller_fr up arg1_ty arg1Ptr arg1Val hfty_1 hget_1 hwf_1 hno_1)
    isplitl [Ha1]; · iexact Ha1
    iintro Hu1 #Hv1
    iapply (evalArgsWP_inPlace_local_noSafePtrs env TermPost tid arg2Loc _ callers caller_fr up arg2_ty arg2Ptr arg2Val hfty_2 hget_2 hwf_2 hno_2)
    isplitl [Ha2]; · iexact Ha2
    iintro Hu2 #Hv2
    iapply (evalArgsWP_byValue_const_bool env TermPost tid b3 []
      { stack := callers ++ [caller_fr], state := .Enabled, unwind_payloads := up })
    dsimp only [evalArgsWP, listSep]
    isplitr; · ipureintro; exact ⟨rfl, rfl⟩
    isplitr; · { isplitr; { iexact Hv1 }; isplitr; { iexact Hv2 }; iclear Hv1 Hv2; isplitr; { unfold val_valid; dsimp only; iempintro }; iempintro }
    isplitl [Hp]; · iexact Hp
    dsimp only [Q]; iframe Hu1 Hu2
  · intro loc cval cty hc; rw [hargs] at hc; simp at hc; rcases hc with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
    · exact ⟨cal_arg1_ty, hcal_1, hcompat_1, hwf_1⟩
    · exact ⟨cal_arg2_ty, hcal_2, hcompat_2, hwf_2⟩
    · exact ⟨cal_arg3_ty, hcal_3, hcompat_3, hwf_b⟩
  · inext; isplitl [Hret]; · iexact Hret
    isplitl [Ha1 Ha2 Hpre]; · iframe Ha1 Ha2 Hpre
    isplitl [Hfn]; · iexact Hfn
    iintro %rv ⟨Hu1, Hu2⟩ Hp Hr
    icases live_place_pts_extract_val_valid env _ _ rv ret_ty $$ Hr with ⟨Hr, #Hv⟩
    iapply Hk $$ Hp Hv Hr Hu1 Hu2

theorem std_live_place_pts_to_ptr_inbounds_alive_of_offset {T : Type} [Target T]
    {GF : BundledGFunctors} [BasicMemGS T GF]
    (env : GlobalEnv (BasicMem T)) (root : MrPlace) (totalSz : Size)
    (childOff : Offset) (childVal : MrValue) (childTy : Ty) (childSz : Size) (childAl : Align)
    (off : Offset) (hfit : off.raw ≤ totalSz.raw)
    (hlay : childTy.layout? T = some (.Sized childSz childAl)) (hpos : childSz.bytesNat > 0) :
    live_place_inbounds T root totalSz ∗ live_place_pts T env (placeOffset root childOff) (.own 1) childVal childTy ⊢@{IProp GF}
      ∃ dq_a,
        ptr_inbounds_alive T root.ptr.thin_pointer off.bytes dq_a ∗
        (ptr_inbounds_alive T root.ptr.thin_pointer off.bytes dq_a -∗
          live_place_pts T env (placeOffset root childOff) (.own 1) childVal childTy) := by
  by_cases hoz : off.bytes = 0
  · iintro ⟨_, Hc⟩; iexists (.own 1)
    isplitr; · unfold ptr_inbounds_alive; simp only [hoz, ↓reduceIte]; itrivial
    iintro _; iexact Hc
  · have hoff_pos : off.bytes > 0 := by
      change (off.raw : Int) > 0; change (off.raw : Int) ≠ 0 at hoz; omega
    iintro ⟨#Hinb, Hc⟩
    have hnz_pt : totalSz.bytesNat ≠ 0 := by
      have : off.raw > 0 := by change (off.raw : Int) ≠ 0 at hoz; omega
      change totalSz.raw ≠ 0; omega
    have hnb_eq : live_place_inbounds (T := T) (GF := GF) root totalSz =
        iprop(∃ aid kind ba asz aal,
          ⌜root.ptr.thin_pointer.provenance = some (aid, ()) ∧
            0 ≤ root.ptr.thin_pointer.addr - ba ∧
            (root.ptr.thin_pointer.addr - ba) + totalSz.bytes ≤ asz.bytes⌝ ∗
          alloc_info (T := T) aid kind ba asz aal) := by
      unfold live_place_inbounds; simp only [hnz_pt, ↓reduceIte]
    rw [hnb_eq]
    icases Hinb with ⟨%aid, %kind, %ba, %asz, %aal, %⟨hprov, hlo, hhi⟩, #Hi⟩
    icases (live_place_pts_to_raw_and_alive env (placeOffset root childOff) (.own 1) childVal childTy childSz childAl hlay hpos).mp $$ Hc with
      ⟨%aid2, %kind2, %ba2, %asz2, %aal2, %⟨hprov2, hasz2_pos⟩, #Hi2, Hraw, Hal⟩
    have hid : aid2 = aid := by
      dsimp only [placeOffset, ThinPointer.widen] at hprov2
      rw [hprov] at hprov2; injection hprov2 with hp; exact (Prod.ext_iff.mp hp).1.symm
    subst aid2
    ihave %heq := alloc_info_agree (T := T) (id := aid) kind kind2 ba ba2 asz asz2 aal aal2 $$ Hi Hi2
    rcases heq with ⟨rfl, rfl, rfl, rfl⟩
    let dq_f := scaleDFrac (.own 1) (qpMulNat childSz.bytesNat hpos (qp_nat_inv_default asz.bytesNat))
    let dq_h := scaleDFrac dq_f (Qp.half 1)
    have hsplit : alloc_alive (T := T) aid kind asz dq_f ⊢@{IProp GF}
        alloc_alive (T := T) aid kind asz dq_h ∗ alloc_alive (T := T) aid kind asz dq_h := by
      iintro H
      have hsc_eq : dq_f = dq_h • dq_h := by
        dsimp only [dq_h]; rw [← scaleDFrac_add_right, Qp.half_add_half, scaleDFrac_one]
      rw [hsc_eq]
      iapply (alloc_alive_op_iff (T := T) aid kind asz dq_h dq_h).mp $$ H
    have hjoin : alloc_alive (T := T) aid kind asz dq_h ∗ alloc_alive (T := T) aid kind asz dq_h ⊢@{IProp GF}
        alloc_alive (T := T) aid kind asz dq_f := by
      iintro H
      have hsc_eq : dq_f = dq_h • dq_h := by
        dsimp only [dq_h]; rw [← scaleDFrac_add_right, Qp.half_add_half, scaleDFrac_one]
      rw [hsc_eq]
      iapply (alloc_alive_op_iff (T := T) aid kind asz dq_h dq_h).mpr $$ H
    icases hsplit $$ Hal with ⟨Hal1, Hal2⟩
    iexists dq_h
    have hne_off : off.bytes ≠ 0 := hoz
    have hpi_eq : (ptr_inbounds_alive (T := T) (GF := GF) root.ptr.thin_pointer off.bytes dq_h : IProp GF) =
        iprop(∃ aid' kind' ba' asz' aal',
          ⌜root.ptr.thin_pointer.provenance = some (aid', ()) ∧
            0 ≤ root.ptr.thin_pointer.addr - ba' ∧
            (root.ptr.thin_pointer.addr - ba') + (off.bytes.natAbs : Int) ≤ asz'.bytes⌝ ∗
          alloc_info (T := T) (GF := GF) aid' kind' ba' asz' aal' ∗
          alloc_alive (T := T) (GF := GF) aid' kind' asz' dq_h) := by
      unfold ptr_inbounds_alive; simp only [hne_off, hoff_pos, ↓reduceIte]
    isplitl [Hal1]
    · rw [hpi_eq]
      iexists aid, kind, ba, asz, aal
      isplitr
      · ipureintro; refine ⟨hprov, hlo, ?_⟩
        change (root.ptr.thin_pointer.addr - ba) + ((Int.ofNat off.raw).natAbs : Int) ≤ asz.bytes
        have hnat : ((Int.ofNat off.raw).natAbs : Int) = Int.ofNat off.raw :=
          Int.natAbs_of_nonneg (Int.natCast_nonneg off.raw)
        rw [hnat]
        exact Int.le_trans (Int.add_le_add_left (Int.ofNat_le.mpr hfit) _) hhi
      isplitr; · iexact Hi
      iexact Hal1
    · rw [hpi_eq]
      iintro Hpa
      icases Hpa with ⟨%aid3, %kind3, %ba3, %asz3, %aal3, %⟨hprov3, _, _⟩, #Hi3, Hal1'⟩
      have hid3 : aid3 = aid := by rw [hprov] at hprov3; injection hprov3 with hp; exact (Prod.ext_iff.mp hp).1.symm
      subst aid3
      ihave %heq3 := alloc_info_agree (T := T) (id := aid) kind kind3 ba ba3 asz asz3 aal aal3 $$ Hi Hi3
      rcases heq3 with ⟨rfl, rfl, rfl, rfl⟩
      iapply (live_place_pts_to_raw_and_alive env (placeOffset root childOff) (.own 1) childVal childTy childSz childAl hlay hpos).mpr
      iexists aid, kind, ba, asz, aal
      isplitr; · ipureintro; exact ⟨by dsimp only [placeOffset, ThinPointer.widen]; exact hprov, hasz2_pos⟩
      isplitr; · iexact Hi
      isplitl [Hraw]; · iexact Hraw
      iapply hjoin; iframe Hal1' Hal2

theorem std_live_wp_call_2_tupleFields {T : Type} [Target T] {hlc : HasLC} {GF : BundledGFunctors}
    [InvGS_gen hlc GF] [BasicMemGS T GF] [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF]
    (hwide : Target.WidePtrWf T)
    (env : GlobalEnv (BasicMem T)) (TermPost : TerminationInfo → IProp GF) (tid : ThreadId)
    (exits : BbName → Thread (BasicMem T) → IProp GF) (callers : SpecList (StackFrame (BasicMem T)))
    (caller_fr : StackFrame (BasicMem T)) (up : SpecList (ThinPointer (BasicProvenance Unit)))
    (blk : BasicBlock) (fnName : FnName) (fnPtrTy : Ty) (conv : CallingConvention)
    (tupLoc retLoc : LocalName) (nb : BbName) (ub : Option BbName) (callee : Function)
    (fnPtr tupPtr retPtr : ThinPointer (BasicProvenance Unit))
    (off0 off1 : Offset) (f0Ty f1Ty cal_arg1_ty cal_arg2_ty ret_ty : Ty) (tupHead : TupleHeadLayout)
    (f0Sz f1Sz : Size) (f0Al f1Al : Align)
    (arg1Cal arg2Cal : LocalName) (v0 v1 : MrValue)
    (Pre : SpecList (MrValue × Ty) → IProp GF) (Post : MrValue → IProp GF)
    (hbb : caller_fr.func.blocks.get caller_fr.next_block = some blk)
    (hlen : (caller_fr.next_stmt == blk.statements.len) = true)
    (hterm : blk.terminator = .Call (.Constant (.FnPointer fnName) fnPtrTy) conv
      [.InPlace (.Field (.Local tupLoc) 0), .InPlace (.Field (.Local tupLoc) 1)] (.Local retLoc) (some nb) ub)
    (hfty_tup : caller_fr.func.locals.get tupLoc = some (.Tuple [(off0, f0Ty), (off1, f1Ty)] tupHead none))
    (hget_tup : caller_fr.locals.get tupLoc = some tupPtr)
    (hwf_tup : (Ty.Tuple [(off0, f0Ty), (off1, f1Ty)] tupHead none).Wf T env.prog)
    (hwf_0 : f0Ty.Wf T env.prog) (hno_0 : f0Ty.hasNoSafePtrs = true)
    (hwf_1 : f1Ty.Wf T env.prog) (hno_1 : f1Ty.hasNoSafePtrs = true)
    (hlay0 : f0Ty.layout? T = some (.Sized f0Sz f0Al))
    (hlay1 : f1Ty.layout? T = some (.Sized f1Sz f1Al))
    (hpos1 : f1Sz.bytesNat > 0)
    (hfit0 : off0.raw ≤ tupHead.headSizeAndAlign.1.raw)
    (hfit1 : off1.raw ≤ tupHead.headSizeAndAlign.1.raw)
    (hinb_off0 : SpecInt.inBounds off0.bytes .Signed (Target.ptrSize T) = true)
    (hinb_off1 : SpecInt.inBounds off1.bytes .Signed (Target.ptrSize T) = true)
    (hinb_addr0 : SpecInt.inBounds (tupPtr.addr + off0.bytes) .Unsigned (Target.ptrSize T) = true)
    (hinb_addr1 : SpecInt.inBounds (tupPtr.addr + off1.bytes) .Unsigned (Target.ptrSize T) = true)
    (haligned : ∀ f ∈ [(off0, f0Ty), (off1, f1Ty)], ∀ fsz fal, f.2.layout? T = some (.Sized fsz fal) →
      fal.isAligned (tupPtr.addr + f.1.bytes) = true)
    (hfty_ret : caller_fr.func.locals.get retLoc = some ret_ty) (hget_ret : caller_fr.locals.get retLoc = some retPtr)
    (hfn_ptr : env.fn_ptrs.get fnName = some fnPtr) (hfn_from : (env.fnFromPtr (.Ptr (fnPtr.widen none))).run = .ret (.ok callee))
    (hwf_fn : Function.Wf T callee env.prog) (hvsz : Function.localsValidSize T callee = true)
    (hconv : conv = callee.calling_convention) (hcal_ret : callee.locals.get callee.ret = some ret_ty)
    (hret_compat : checkAbiCompatibility ret_ty ret_ty = .ret true)
    (hargs : callee.args = [arg1Cal, arg2Cal])
    (hcal_1 : callee.locals.get arg1Cal = some cal_arg1_ty) (hcompat_1 : checkAbiCompatibility f0Ty cal_arg1_ty = .ret true)
    (hcal_2 : callee.locals.get arg2Cal = some cal_arg2_ty) (hcompat_2 : checkAbiCompatibility f1Ty cal_arg2_ty = .ret true) :
    let tupTy : Ty := .Tuple [(off0, f0Ty), (off1, f1Ty)] tupHead none
    let root : MrPlace := { ptr := tupPtr.widen none, aligned := true }
    ▷ (live_place_pts_uninit T env { ptr := retPtr.widen none, aligned := true } (.own 1) ret_ty ∗
        live_place_pts T env root (.own 1) (.Tuple [v0, v1]) tupTy ∗
        live_place_inbounds T root tupHead.headSizeAndAlign.1 ∗
        Pre [(v0, f0Ty), (v1, f1Ty)] ∗
        live_fn_spec env TermPost callee Pre Post ∗
        (∀ ret_val, Post ret_val -∗ val_valid T env ret_val ret_ty -∗
          live_place_pts T env { ptr := retPtr.widen none, aligned := true } (.own 1) ret_val ret_ty -∗
          live_place_pts_uninit T env root (.own 1) tupTy -∗
          cfg_region_wp env TermPost tid exits
            { stack := callers ++ [caller_fr.jumpToBlock nb], state := .Enabled, unwind_payloads := up })) ⊢
      cfg_region_wp env TermPost tid exits { stack := callers ++ [caller_fr], state := .Enabled, unwind_payloads := up } := by
  intro tupTy root
  iintro ⟨Hret, Htup, #Hinb, Hpre, Hfn, Hk⟩
  have hlay_tup : tupTy.layout? T = some (.Sized tupHead.headSizeAndAlign.1 tupHead.headSizeAndAlign.2) := rfl
  have hlay_tup_r : tupTy.layout T = .ret (.Sized tupHead.headSizeAndAlign.1 tupHead.headSizeAndAlign.2) :=
    Ty.layout_eq_ret_of_layout? T tupTy _ hlay_tup
  have hlay0_r : f0Ty.layout T = .ret (.Sized f0Sz f0Al) := Ty.layout_eq_ret_of_layout? T f0Ty _ hlay0
  have hlay1_r : f1Ty.layout T = .ret (.Sized f1Sz f1Al) := Ty.layout_eq_ret_of_layout? T f1Ty _ hlay1
  have hcomp_sz : env.computeSize (.Sized tupHead.headSizeAndAlign.1 tupHead.headSizeAndAlign.2) root.ptr.metadata =
      .ret tupHead.headSizeAndAlign.1 := by simp [GlobalEnv.computeSize, root, ThinPointer.widen]; rfl
  have hlt0 : (0 : Int) < SpecList.len [(off0, f0Ty), (off1, f1Ty)] := by simp [SpecList.len]
  have hlt1 : (1 : Int) < SpecList.len [(off0, f0Ty), (off1, f1Ty)] := by simp [SpecList.len]
  have hidx0 : SpecList.indexAtM [(off0, f0Ty), (off1, f1Ty)] 0 = .ret (off0, f0Ty) := rfl
  have hidx1 : SpecList.indexAtM [(off0, f0Ty), (off1, f1Ty)] 1 = .ret (off1, f1Ty) := rfl
  iapply (live_wp_call_frame hwide env TermPost tid exits callers caller_fr up blk fnName fnPtrTy conv
    [.InPlace (.Field (.Local tupLoc) 0), .InPlace (.Field (.Local tupLoc) 1)]
    retLoc nb ub callee fnPtr retPtr ret_ty ret_ty Pre Post
    hbb hlen hterm hfty_ret hget_ret hfn_ptr hfn_from hwf_fn hvsz hconv hcal_ret rfl hret_compat
    iprop(live_place_pts T env root (.own 1) (.Tuple [v0, v1]) tupTy ∗
      live_place_inbounds T root tupHead.headSizeAndAlign.1 ∗ Pre [(v0, f0Ty), (v1, f1Ty)])
    (live_place_pts_uninit T env root (.own 1) tupTy) [(v0, f0Ty), (v1, f1Ty)] ?_ (by rw [hargs]; rfl) ?_)
  · iintro ⟨Htup, #Hinb, Hp⟩
    icases (live_place_pts_tuple_split env root (.own 1) [v0, v1] [(off0, f0Ty), (off1, f1Ty)] tupHead hwf_tup haligned).mp $$ Htup with
      ⟨%aid, %off_t, Hmeta, %_, Hflds, Hpad⟩
    icases Hflds with ⟨Hf0, Hf1, Hnil⟩
    iclear Hnil
    dsimp only [evalArgsWP]
    let P_pad : IProp GF :=
      [∗list] g ∈ tuplePaddingGaps T tupHead [(off0, f0Ty), (off1, f1Ty)],
        iprop(∃ pad_bs, ⌜pad_bs.length = g.2.bytesNat⌝ ∗
          live_slice_pts T aid ⟨off_t.bytesNat + g.1.bytesNat⟩ (.own 1) pad_bs)
    let P0 : IProp GF := iprop(live_place_inbounds T root tupHead.headSizeAndAlign.1 ∗
      live_place_pts T env (placeOffset root off0) (.own 1) v0 f0Ty ∗
      live_place_pts T env (placeOffset root off1) (.own 1) v1 f1Ty ∗
      place_meta T root tupTy aid off_t ∗ P_pad ∗ Pre [(v0, f0Ty), (v1, f1Ty)])
    iapply (iwp_evalArgumentLang_inPlace_noSafePtrs_live (threadWP env TermPost) NoErrPost tid
      { stack := callers ++ [caller_fr], state := .Enabled, unwind_payloads := up } env (.Field (.Local tupLoc) 0) _ P0)
    · iintro ⟨#Hinb, Hf0, Hf1, Hmeta, Hpad, Hp⟩
      iapply (iwp_evalPlace_field (threadWP env TermPost) NoErrPost tid
        { stack := callers ++ [caller_fr], state := .Enabled, unwind_payloads := up } env (.Local tupLoc) 0 _ P0)
      · iintro ⟨#Hinb, Hf0, Hf1, Hmeta, Hpad, Hp⟩
        ihave Hpl0 := iwp_evalPlace_local (threadWP env TermPost) NoErrPost tid (Ms := ⊤)
          { stack := callers ++ [caller_fr], state := .Enabled, unwind_payloads := up } env tupLoc caller_fr tupTy tupPtr
          (Thread.curFrame_append_singleton callers caller_fr .Enabled up) hfty_tup hget_tup
        iapply IrisITree.wpi_wand
        · iapply Hpl0; iempintro
        iintro %res0 %hres0
        rcases res0 with ⟨⟨rp0, rty0⟩, th0⟩; rcases Prod.mk.inj hres0.symm with ⟨hrp0, rfl⟩; rcases Prod.mk.inj hrp0 with ⟨rfl, rfl⟩
        icases (std_live_place_pts_to_ptr_inbounds_alive_of_offset env root tupHead.headSizeAndAlign.1 off1 v1 f1Ty f1Sz f1Al
          off0 hfit0 hlay1 hpos1) $$ [Hf1] with ⟨%dq0, Hpa0, Hclose0⟩
        · iframe Hinb Hf1
        iexists [(off0, f0Ty), (off1, f1Ty)], tupHead, none, off0, f0Ty,
          (.Sized tupHead.headSizeAndAlign.1 tupHead.headSizeAndAlign.2), tupHead.headSizeAndAlign.1, (.Sized f0Sz f0Al), dq0
        isplitr; · ipureintro; exact ⟨rfl, by omega, hlt0, hidx0, hlay_tup_r, hcomp_sz, hfit0, hlay0_r, hinb_off0, hinb_addr0⟩
        isplitl [Hpa0]; · iexact Hpa0
        iintro Hpa0'; ihave Hf1 := Hclose0 $$ Hpa0'
        simp only [show (!(LayoutStrategy.Sized f0Sz f0Al).isSized) = false from rfl, Bool.false_eq_true, ↓reduceIte]
        have hfp0_eq : ({ root with ptr := ThinPointer.widen { addr := root.ptr.thin_pointer.addr + off0.bytes, provenance := root.ptr.thin_pointer.provenance } none } : MrPlace) =
            placeOffset root off0 := by simp [placeOffset, root, ThinPointer.widen]
        rw [hfp0_eq]
        iexists v0; isplitr; · ipureintro; exact ⟨hwf_0, hno_0⟩
        isplitl [Hf0]; · iexact Hf0
        iintro ⟨Hu0, #Hv0⟩
        let P1 : IProp GF := iprop(live_place_inbounds T root tupHead.headSizeAndAlign.1 ∗
          val_valid T env v0 f0Ty ∗
          live_place_pts T env (placeOffset root off1) (.own 1) v1 f1Ty ∗
          live_place_pts_uninit T env (placeOffset root off0) (.own 1) f0Ty ∗
          place_meta T root tupTy aid off_t ∗ P_pad ∗ Pre [(v0, f0Ty), (v1, f1Ty)])
        iapply (iwp_evalArgumentLang_inPlace_noSafePtrs_live (threadWP env TermPost) NoErrPost tid
          { stack := callers ++ [caller_fr], state := .Enabled, unwind_payloads := up } env (.Field (.Local tupLoc) 1) _ P1)
        · iintro ⟨#Hinb, #Hv0, Hf1, Hu0, Hmeta, Hpad, Hp⟩
          iapply (iwp_evalPlace_field (threadWP env TermPost) NoErrPost tid
            { stack := callers ++ [caller_fr], state := .Enabled, unwind_payloads := up } env (.Local tupLoc) 1 _ P1)
          · iintro ⟨#Hinb, #Hv0, Hf1, Hu0, Hmeta, Hpad, Hp⟩
            ihave Hpl1 := iwp_evalPlace_local (threadWP env TermPost) NoErrPost tid (Ms := ⊤)
              { stack := callers ++ [caller_fr], state := .Enabled, unwind_payloads := up } env tupLoc caller_fr tupTy tupPtr
              (Thread.curFrame_append_singleton callers caller_fr .Enabled up) hfty_tup hget_tup
            iapply IrisITree.wpi_wand
            · iapply Hpl1; iempintro
            iintro %res1 %hres1
            rcases res1 with ⟨⟨rp1, rty1⟩, th1⟩; rcases Prod.mk.inj hres1.symm with ⟨hrp1, rfl⟩; rcases Prod.mk.inj hrp1 with ⟨rfl, rfl⟩
            icases (std_live_place_pts_to_ptr_inbounds_alive_of_offset env root tupHead.headSizeAndAlign.1 off1 v1 f1Ty f1Sz f1Al
              off1 hfit1 hlay1 hpos1) $$ [Hf1] with ⟨%dq1, Hpa1, Hclose1⟩
            · iframe Hinb Hf1
            iexists [(off0, f0Ty), (off1, f1Ty)], tupHead, none, off1, f1Ty,
              (.Sized tupHead.headSizeAndAlign.1 tupHead.headSizeAndAlign.2), tupHead.headSizeAndAlign.1, (.Sized f1Sz f1Al), dq1
            isplitr; · ipureintro; exact ⟨rfl, by omega, hlt1, hidx1, hlay_tup_r, hcomp_sz, hfit1, hlay1_r, hinb_off1, hinb_addr1⟩
            isplitl [Hpa1]; · iexact Hpa1
            iintro Hpa1'; ihave Hf1 := Hclose1 $$ Hpa1'
            simp only [show (!(LayoutStrategy.Sized f1Sz f1Al).isSized) = false from rfl, Bool.false_eq_true, ↓reduceIte]
            have hfp1_eq : ({ root with ptr := ThinPointer.widen { addr := root.ptr.thin_pointer.addr + off1.bytes, provenance := root.ptr.thin_pointer.provenance } none } : MrPlace) =
                placeOffset root off1 := by simp [placeOffset, root, ThinPointer.widen]
            rw [hfp1_eq]
            iexists v1; isplitr; · ipureintro; exact ⟨hwf_1, hno_1⟩
            isplitl [Hf1]; · iexact Hf1
            iintro ⟨Hu1, #Hv1⟩
            dsimp only [listSep]
            isplitr; · ipureintro; simp
            isplitr; · { isplitr; { iexact Hv0 }; isplitr; { iexact Hv1 }; iclear Hv0 Hv1; iempintro }
            isplitl [Hp]; · iexact Hp
            iapply (live_place_pts_uninit_tuple_split env root (.own 1) [(off0, f0Ty), (off1, f1Ty)] tupHead hwf_tup haligned).mpr
            iexists aid, off_t; isplitl [Hmeta]; { iexact Hmeta }
            isplitl [Hu0 Hu1]; { isplitl [Hu0]; { iexact Hu0 }; isplitl [Hu1]; { iexact Hu1 }; iempintro }
            iexact Hpad
          · dsimp only [P1]; iframe Hinb Hv0 Hf1 Hu0 Hmeta Hpad Hp
        · dsimp only [P1]; iframe Hinb Hv0 Hf1 Hu0 Hmeta Hpad Hp
      · dsimp only [P0]; iframe Hinb Hf0 Hf1 Hmeta Hpad Hp
    · dsimp only [P0]; iframe Hinb Hf0 Hf1 Hmeta Hpad Hp
  · intro loc cval cty hc; rw [hargs] at hc; simp at hc; rcases hc with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
    · exact ⟨cal_arg1_ty, hcal_1, hcompat_1, hwf_0⟩
    · exact ⟨cal_arg2_ty, hcal_2, hcompat_2, hwf_1⟩
  · inext; isplitl [Hret]; { iexact Hret }
    isplitl [Htup Hpre]; { iframe Htup Hinb Hpre }
    isplitl [Hfn]; { iexact Hfn }
    iintro %rv Htup_un Hp Hr
    icases live_place_pts_extract_val_valid env _ _ rv ret_ty $$ Hr with ⟨Hr, #Hv⟩
    iapply Hk $$ Hp Hv Hr Htup_un

/-- `alloc::alloc::__rust_no_alloc_shim_is_unstable_v2` (no-op returning `()`). -/
theorem std_live_fn_spec_rustNoAllocShim {T : Type} [Target T] (hwide : Target.WidePtrWf T)
    {hlc : HasLC} {GF : BundledGFunctors} [InvGS_gen hlc GF] [BasicMemGS T GF] [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF]
    (env : GlobalEnv (BasicMem T)) (TermPost : TerminationInfo → IProp GF)
    (func : Function) (b0 : BbName)
    (hwf_fn : func.Wf T env.prog) (hstart : func.start = b0) (hargs : func.args = []) (hret : func.ret = ln 0)
    (hf0 : func.locals.get (ln 0) = some unitTy)
    (hbb0 : func.blocks.get b0 = some
      { statements := [.Assign (.Local (ln 0)) (.Tuple [] unitTy)], terminator := .Return, kind := .Regular }) :
    ⊢@{IProp GF} live_fn_spec env TermPost func
      (fun args => iprop(⌜args = []⌝))
      (fun rv => iprop(⌜rv = .Tuple []⌝)) := by
  have hwf0 : unitTy.Wf T env.prog := (Function.wf_locals_get hwf_fn hf0).1
  have hlay0 : unitTy.layout? T = some (.Sized ⟨0⟩ ⟨0⟩) := rfl
  have hno0 : unitTy.hasNoSafePtrs = true := by simp [unitTy, Ty.hasNoSafePtrs, Ty.hasNoSafePtrsFields]
  refine std_enter_fn_0 env TermPost func (ln 1) unitTy ⟨0⟩ ⟨0⟩ _ _ hargs (by rw [hret]; exact hf0) (by rw [hret]; decide) hlay0 ?_
  intro tid callers caller_fr nb ub caller_ret_ptr up fr_locals ret_ptr id0 fr hlive hprov0
  iintro ⟨%_, Htok0, Hun0, Hdst, Hcont⟩
  dsimp only [fr]; rw [hstart]; rw [hret] at hlive
  have hrl0 : func.locals.get func.ret = some unitTy := by rw [hret]; exact hf0
  iapply (std_live_wp_assign_unitTuple_uninit hwide)
  { exact hbb0 }; { rfl }; { rfl }; { exact hf0 }; { exact hlive.get (by live_mem) }; { exact hwf0 }
  inext; isplitl [Hun0]; { iexact Hun0 }; iintro Hp0
  std_ret0_hb hwide hlive Htok0 Hp0 Hdst Hcont with hbb0, hret, hrl0, hlay0, hwf0, hno0
  ipureintro; rfl

/-- `alloc::alloc::__rust_alloc` for non-zero valid size `sz` and valid power-of-two `Alignment` `d`. -/
theorem std_live_fn_spec_rustAlloc {T : Type} [Target T] (hwide : Target.WidePtrWf T)
    {hlc : HasLC} {GF : BundledGFunctors} [InvGS_gen hlc GF] [BasicMemGS T GF] [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF]
    (env : GlobalEnv (BasicMem T)) (TermPost : TerminationInfo → IProp GF)
    (func : Function) (unitLoc : LocalName) (b0 b1 b2 : BbName)
    (elemTy : Ty) (sz : Size) (al : Align) (d : Int)
    (hlay : elemTy.layout? T = some (.Sized sz al)) (hvalid : Target.validSize T sz = true)
    (hsz_pos : 0 < sz.bytes) (hsz_from : Size.fromBytes sz.bytes = some sz)
    (hal_d : al.bytes = d) (hal_from : Align.fromBytes d = some al)
    (hd : IsValidStdAlign d) (hd_max : d ≤ stdIsizeMax) (hsz_max : sz.bytes ≤ stdIsizeMax - (d - 1))
    (hwf_fn : func.Wf T env.prog) (hstart : func.start = b0) (hargs : func.args = [ln 1, ln 2]) (hret : func.ret = ln 0)
    (hu_ge : compare (ln 3) unitLoc ≠ .gt) (hne0u : ln 0 ≠ unitLoc) (hne1u : ln 1 ≠ unitLoc) (hne2u : ln 2 ≠ unitLoc)
    (hf0 : func.locals.get (ln 0) = some stdThinRawTy)
    (hf1 : func.locals.get (ln 1) = some u64Ty)
    (hf2 : func.locals.get (ln 2) = some stdAlignTy)
    (hfu : func.locals.get unitLoc = some unitTy)
    (hbb0 : func.blocks.get b0 = some
      { statements := [.Validate (.Local (ln 1)) true, .Validate (.Local (ln 2)) true, .StorageLive unitLoc],
        terminator := .Intrinsic .Assume [stdAllocAssumeExpr (ln 1) (ln 2)] (.Local unitLoc) (some b1), kind := .Regular })
    (hbb1 : func.blocks.get b1 = some
      { statements := [.StorageDead unitLoc],
        terminator := .Intrinsic .Allocate [.Load (.Local (ln 1)), .UnOp (.Cast (.Transmute u64Ty)) (.Load (.Local (ln 2)))]
          (.Local (ln 0)) (some b2), kind := .Regular })
    (hbb2 : func.blocks.get b2 = some { statements := [], terminator := .Return, kind := .Regular }) :
    ⊢@{IProp GF} live_fn_spec env TermPost func
      (fun args => iprop(⌜args = [(.Int sz.bytes, u64Ty), (stdAlignVal d, stdAlignTy)]⌝))
      (fun rv => iprop(∃ (aid : AllocId) (ptr : ThinPointer (BasicProvenance Unit)),
        ⌜rv = .Ptr (ptr.widen none) ∧ ptr.addr > 0 ∧ al.isAligned ptr.addr = true ∧
          SpecInt.inBounds (ptr.addr + sz.bytes) .Unsigned (Target.ptrSize T) = true ∧
          SpecInt.inBounds ptr.addr .Unsigned (Target.ptrSize T) = true ∧
          ptr.provenance = some (aid, ())⌝ ∗
        stackSlotTok T aid .Heap ptr.addr sz al ∗
        live_place_pts_uninit T env { ptr := ptr.widen none, aligned := true } (.own 1) elemTy)) := by
  have hwf0 : stdThinRawTy.Wf T env.prog := (Function.wf_locals_get hwf_fn hf0).1
  have hwf1 : u64Ty.Wf T env.prog := (Function.wf_locals_get hwf_fn hf1).1
  have hwf2 : stdAlignTy.Wf T env.prog := (Function.wf_locals_get hwf_fn hf2).1
  have hno0 : stdThinRawTy.hasNoSafePtrs = true := by simp [stdThinRawTy, Ty.hasNoSafePtrs, PtrType.safePointee]
  have hno1 : u64Ty.hasNoSafePtrs = true := by simp [u64Ty, Ty.hasNoSafePtrs]
  have hlay0 : stdThinRawTy.layout? T = some (.Sized (Target.ptrSize T) (Target.ptrAlign T)) := std_rawPtr_layout?_none T
  have hlay1 : u64Ty.layout? T = some (.Sized ⟨8⟩ (min ⟨3⟩ (Target.intMaxAlign T))) := rfl
  have hlay2 : stdAlignTy.layout? T = some (.Sized ⟨8⟩ ⟨3⟩) := rfl
  have hwf_u : unitTy.Wf T env.prog := (Function.wf_locals_get hwf_fn hfu).1
  have hsz_u : Target.validSize T ⟨0⟩ = true :=
    ty_wf_layout_sized_validSize T env.prog unitTy ⟨0⟩ ⟨0⟩ hwf_u rfl
  refine std_enter_fn_2 env TermPost func (ln 3) (ln 1) (ln 2) stdThinRawTy u64Ty stdAlignTy _ _ _ _ _ _ _ _
    hargs (by rw [hret]; exact hf0) hf1 hf2 (by rw [hret]; decide) (by decide) (by decide)
    (by rw [hret]; decide) (by rw [hret]; decide) (by decide) hlay0 hlay1 hlay2 ?_
  intro tid callers caller_fr nb ub caller_ret_ptr up fr_locals ret_ptr p1 p2 id0 id1 id2 v1 v2 ty1 ty2
    fr hlive hprov0 hprov1 hprov2 hcomp1 hcomp2 _ _ _ _ _ _
  iintro ⟨%hargs_eq, Htok0, Hun0, Htok1, Hp1, Htok2, Hp2, Hdst, Hcont⟩
  injection hargs_eq with hv1 hrest; injection hrest with hv2 _
  injection hv1 with hv1_eq hty1_eq; injection hv2 with hv2_eq hty2_eq
  subst hv1_eq; subst hty1_eq; subst hv2_eq; subst hty2_eq
  dsimp only [fr]; rw [hstart]; rw [hret] at hlive
  have hrl0 : func.locals.get func.ret = some stdThinRawTy := by rw [hret]; exact hf0
  std_val_hb hwide hlive hwf1 Hp1 hno1 at hbb0, hf1
  std_val_hb hwide hlive hwf2 Hp2 stdAlignTy_hasNoSafePtrs at hbb0, hf2
  std_sl_hl hlive pu idu hprov_u Htok_u Hun_u at unitLoc with hbb0, hfu, hsz_u
  let Psz : IProp GF := live_place_pts T env { ptr := p1.widen none, aligned := true } (.own 1) (.Int sz.bytes) u64Ty
  let Pal : IProp GF := live_place_pts T env { ptr := p2.widen none, aligned := true } (.own 1) (stdAlignVal d) stdAlignTy
  let PszPal : IProp GF := iprop(Psz ∗ Pal)
  iapply (std_cfg_region_wp_assume_bool hwide (cond := stdAllocAssumeExpr (ln 1) (ln 2)) (retLoc := unitLoc)
    (nb := b1) (ret_ptr := pu) (argTy := .Bool) (P := PszPal) (Q := PszPal))
  { exact hbb0 }; { rfl }; { rfl }; { exact hfu }; { exact hlive.get (by live_mem) }; { exact hwf_u }
  · exact std_iwp_evalValue_allocAssumeExpr env TermPost tid (callers ++ [caller_fr]) _ up (ln 1) (ln 2)
      p1 p2 (.own 1) (.own 1) sz.bytes d hf1 (hlive.get (by live_mem)) hf2 (hlive.get (by live_mem))
      hwf1 hwf2 hsz_pos hd hd_max hsz_max
  inext; isplitl [Hun_u]; { iexact Hun_u }
  isplitl [Hp1 Hp2]; { isplitl [Hp1]; { iexact Hp1 }; iexact Hp2 }
  iintro Hp_u ⟨Hp1, Hp2⟩
  dsimp only [StackFrame.jumpToBlock]
  std_sd_hb hlive Htok_u Hp_u at unitLoc with hbb1, hfu
  have hloc1_b1 := hlive.get (by live_mem : (ln 1, p1) ∈ [(ln 0, ret_ptr), (ln 1, p1), (ln 2, p2)])
  have hloc2_b1 := hlive.get (by live_mem : (ln 2, p2) ∈ [(ln 0, ret_ptr), (ln 1, p1), (ln 2, p2)])
  iapply (live_wp_allocate_box_local hwide (szExpr := .Load (.Local (ln 1)))
    (alExpr := .UnOp (.Cast (.Transmute u64Ty)) (.Load (.Local (ln 2)))) (retLoc := ln 0) (nb := b2)
    (ret_ptr := ret_ptr) (szTy := u64Ty) (alTy := u64Ty) (ty := elemTy) (sz := sz) (al := al)
    (Psz := Psz) (Qsz := Psz) (Pal := Pal) (Qal := Pal))
  { exact hbb1 }; { rfl }; { rfl }; { exact hwf0 }; { exact hf0 }; { exact hlive.get (by live_mem) }
  { exact hsz_from }; { rw [hal_d]; exact hal_from }; { exact hlay }; { exact hvalid }; { rfl }
  · iintro H1
    iapply (iwp_evalValue_load_local_noSafePtrs_live (threadWP env TermPost) NoErrPost tid
      _ env _ (ln 1) u64Ty p1 (.own 1) (.Int sz.bytes))
    · exact Thread.curFrame_append_singleton (callers ++ [caller_fr]) _ .Enabled up
    · exact hf1
    · exact hloc1_b1
    · exact hwf1
    · exact hno1
    · iexact H1
  · rw [hal_d]
    exact std_iwp_evalValue_transmute_align_to_u64 env TermPost tid (callers ++ [caller_fr]) _ up (ln 2) p2 (.own 1) d hd hf2 hloc2_b1 hwf2
  inext; isplitl [Hun0]; { iexact Hun0 }; isplitl [Hp1]; { iexact Hp1 }; isplitl [Hp2]; { iexact Hp2 }
  iintro %aid %addr %⟨haddr_pos, hal_al, hinb_end, hinb_addr⟩ Htok_heap Hun_heap Hp0 Hp1 Hp2
  dsimp only [StackFrame.jumpToBlock]
  let ptr : ThinPointer (BasicProvenance Unit) := { addr := addr, provenance := some (aid, ()) }
  let raPost : MrValue → IProp GF := fun rv => iprop(∃ (aid' : AllocId) (ptr' : ThinPointer (BasicProvenance Unit)),
    ⌜rv = .Ptr (ptr'.widen none) ∧ ptr'.addr > 0 ∧ al.isAligned ptr'.addr = true ∧
      SpecInt.inBounds (ptr'.addr + sz.bytes) .Unsigned (Target.ptrSize T) = true ∧
      SpecInt.inBounds ptr'.addr .Unsigned (Target.ptrSize T) = true ∧
      ptr'.provenance = some (aid', ())⌝ ∗
    stackSlotTok T aid' .Heap ptr'.addr sz al ∗
    live_place_pts_uninit T env { ptr := ptr'.widen none, aligned := true } (.own 1) elemTy)
  iapply (std_return_fn_2 hwide (callers := callers) (caller_fr := caller_fr)
    (bound := ln 3) (r := ln 0) (a1 := ln 1) (a2 := ln 2)
    (ret_ty := stdThinRawTy) (ty1 := u64Ty) (ty2 := stdAlignTy)
    (ret_val := .Ptr (ptr.widen none)) (v1 := .Int sz.bytes) (v2 := stdAlignVal d)
    (ret_id := id0) (id1 := id1) (id2 := id2)
    (ret_sz := Target.ptrSize T) (sz1 := ⟨8⟩) (sz2 := ⟨8⟩)
    (ret_al := Target.ptrAlign T) (al1 := min ⟨3⟩ (Target.intMaxAlign T)) (al2 := ⟨3⟩) (Post := raPost))
  { rfl }; { exact hbb2 }; { rfl }; { rfl }; { exact hret }
  { decide }; { decide }
  { exact hlive }; { exact hf0 }; { exact hf1 }; { exact hf2 }
  { exact hprov0 }; { exact hprov1 }; { exact hprov2 }
  { exact hlay0 }; { exact hlay1 }; { exact hlay2 }; { exact hwf0 }; { exact hno0 }
  isplitl [Htok0]; { iexact Htok0 }; isplitl [Hp0]; { iexact Hp0 }
  isplitl [Htok1]; { iexact Htok1 }; isplitl [Hp1]; { iexact Hp1 }
  isplitl [Htok2]; { iexact Htok2 }; isplitl [Hp2]; { iexact Hp2 }
  isplitl [Hdst]; { iexact Hdst }; isplitl [Hcont]; { iexact Hcont }
  iexists aid, ptr
  isplitr; · ipureintro; exact ⟨rfl, haddr_pos, hal_al, hinb_end, hinb_addr, rfl⟩
  iframe Htok_heap Hun_heap

theorem std_step_opt_validate_ref_sized {T : Type} [Target T] {hlc : HasLC} {GF : BundledGFunctors}
    [InvGS_gen hlc GF] [BasicMemGS T GF] [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF]
    (hwide : Target.WidePtrWf T) (env : GlobalEnv (BasicMem T)) (TermPost : TerminationInfo → IProp GF)
    (tid : ThreadId) (exits : BbName → Thread (BasicMem T) → IProp GF) (callers : SpecList (StackFrame (BasicMem T)))
    (fr : StackFrame (BasicMem T)) (up : SpecList (ThinPointer (BasicProvenance Unit)))
    (pref : List Statement) (term : Terminator) (kind : BbKind) (val : Bool)
    (loc : LocalName) (ptr_ty : PtrType) (pointee : PointeeInfo) (pt_ty : Ty) (sz : Size) (al : Align)
    (loc_ptr : ThinPointer (BasicProvenance Unit)) (p : MrPlace) (dq : DFrac) (v : MrValue)
    (hblk : fr.func.blocks.get fr.next_block = some
      { statements := pref ++ (if val then [.Validate (.Local loc) false] else []), terminator := term, kind := kind })
    (hst : fr.next_stmt = pref.length)
    (hfloc : fr.func.locals.get loc = some (.Ptr ptr_ty)) (hloc : fr.locals.get loc = some loc_ptr)
    (hwf_ptr : (Ty.Ptr ptr_ty).Wf T env.prog) (hsafe : ptr_ty.safePointee = some pointee)
    (hsz_pt : env.computeSize pointee.layout p.ptr.metadata = .ret sz) (hlay : pt_ty.layout? T = some (.Sized sz al))
    (P : IProp GF)
    (hcont : ∀ (fr' : StackFrame (BasicMem T)) (blk' : BasicBlock),
      fr'.func = fr.func → fr'.locals = fr.locals → fr'.stack_pop_action = fr.stack_pop_action →
      fr'.next_block = fr.next_block → fr'.extra = fr.extra →
      fr'.func.blocks.get fr'.next_block = some blk' →
      (fr'.next_stmt == blk'.statements.len) = true → blk'.terminator = term →
      live_place_pts T env { ptr := loc_ptr.widen none, aligned := true } (.own 1) (.Ptr p.ptr) (.Ptr ptr_ty) ∗
      live_place_pts T env p dq v pt_ty ∗ live_place_inbounds T p sz ∗ P ⊢
      cfg_region_wp env TermPost tid exits { stack := callers ++ [fr'], state := .Enabled, unwind_payloads := up }) :
    live_place_pts T env { ptr := loc_ptr.widen none, aligned := true } (.own 1) (.Ptr p.ptr) (.Ptr ptr_ty) ∗
    live_place_pts T env p dq v pt_ty ∗ live_place_inbounds T p sz ∗ P ⊢
      cfg_region_wp env TermPost tid exits { stack := callers ++ [fr], state := .Enabled, unwind_payloads := up } := by
  cases val
  · simp only [Bool.false_eq_true, ↓reduceIte, List.append_nil] at hblk
    have hlen : (fr.next_stmt == ({ statements := pref, terminator := term, kind := kind } : BasicBlock).statements.len) = true := by
      simp [hst, SpecList.len]
    exact hcont fr { statements := pref, terminator := term, kind := kind } rfl rfl rfl rfl rfl hblk hlen rfl
  · simp only [↓reduceIte] at hblk
    have hne : (fr.next_stmt == ({ statements := pref ++ [.Validate (.Local loc) false], terminator := term, kind := kind } : BasicBlock).statements.len) = false := by
      simp [hst, SpecList.len]; omega
    have hidx : ({ statements := pref ++ [.Validate (.Local loc) false], terminator := term, kind := kind } : BasicBlock).statements.indexAtM fr.next_stmt =
        .ret (.Validate (.Local loc) false) := by
      rw [hst]; simp [SpecList.indexAtM]; rfl
    iintro ⟨Hptr, Hp, #Hinb, HP⟩
    iapply (live_wp_validate_local_ref_sized hwide (p := p))
    { exact hblk }; { exact hne }; { exact hidx }; { exact hfloc }; { exact hloc }; { exact hwf_ptr }
    { exact hsafe }; { exact hsz_pt }; { exact hlay }
    inext; isplitl [Hptr]; { iexact Hptr }; isplitl [Hp]; { iexact Hp }; isplitl []; { iexact Hinb }
    iintro Hptr Hp _
    let fr' : StackFrame (BasicMem T) := { fr with next_stmt := fr.next_stmt + 1 }
    have hlen' : (fr'.next_stmt == ({ statements := pref ++ [.Validate (.Local loc) false], terminator := term, kind := kind } : BasicBlock).statements.len) = true := by
      simp [fr', hst, SpecList.len]
    iapply (hcont fr' { statements := pref ++ [.Validate (.Local loc) false], terminator := term, kind := kind }
      rfl rfl rfl rfl rfl hblk hlen' rfl)
    iframe Hptr Hp Hinb HP

theorem std_live_place_pts_split_half {T : Type} [Target T] {hlc : HasLC} {GF : BundledGFunctors}
    [InvGS_gen hlc GF] [BasicMemGS T GF] (env : GlobalEnv (BasicMem T)) (p : MrPlace) (v : MrValue) (ty : Ty) :
    live_place_pts T env p (.own 1) v ty ⊣⊢@{IProp GF}
      live_place_pts T env p (.own (Qp.half 1)) v ty ∗ live_place_pts T env p (.own (Qp.half 1)) v ty := by
  have h : DFrac.own (1 : Qp) = DFrac.own (Qp.half 1 + Qp.half 1) := congrArg DFrac.own (Qp.half_add_half 1).symm
  rw [h]; exact live_place_pts_split_iff env p (Qp.half 1) (Qp.half 1) v ty

theorem std_live_place_pts_split_qhalf {T : Type} [Target T] {hlc : HasLC} {GF : BundledGFunctors}
    [InvGS_gen hlc GF] [BasicMemGS T GF] (env : GlobalEnv (BasicMem T)) (p : MrPlace) (v : MrValue) (ty : Ty) :
    live_place_pts T env p (.own (Qp.half 1)) v ty ⊣⊢@{IProp GF}
      live_place_pts T env p (.own (Qp.half (Qp.half 1))) v ty ∗
      live_place_pts T env p (.own (Qp.half (Qp.half 1))) v ty := by
  have h : DFrac.own (Qp.half 1) = DFrac.own (Qp.half (Qp.half 1) + Qp.half (Qp.half 1)) :=
    congrArg DFrac.own (Qp.half_add_half (Qp.half 1)).symm
  rw [h]; exact live_place_pts_split_iff env p (Qp.half (Qp.half 1)) (Qp.half (Qp.half 1)) v ty

/-- `alloc::alloc::alloc` calling shim, `Layout::size`, `Layout::alignment`, and `__rust_alloc`. -/
theorem std_live_fn_spec_allocAlloc {T : Type} [Target T] (hwide : Target.WidePtrWf T)
    (hptrSize : Target.ptrSize T = Size.fromBytesConst 8)
    {hlc : HasLC} {GF : BundledGFunctors} [InvGS_gen hlc GF] [BasicMemGS T GF] [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF]
    (env : GlobalEnv (BasicMem T)) (TermPost : TerminationInfo → IProp GF)
    (func shimFn sizeFn alignFn rustAllocFn : Function)
    (shimName sizeName alignName rustAllocName : FnName)
    (shimPtr sizePtr alignPtr rustAllocPtr : ThinPointer (BasicProvenance Unit))
    (t2 t3 t4 t5 t6 : LocalName) (b0 w1 b1 w2 b2 w3 b3 w4 b4 : BbName)
    (w1_stmts w2_stmts w3_stmts w4_stmts : List Statement) (uw1 uw2 uw3 uw4 : Option BbName)
    (val4 val6 : Bool)
    (elemTy : Ty) (sz : Size) (al : Align) (d : Int) (hd : IsValidStdAlign d)
    (hwf_fn : func.Wf T env.prog) (hstart : func.start = b0) (hargs : func.args = [ln 1]) (hret : func.ret = ln 0)
    (ht2_ge : compare (ln 2) t2 ≠ .gt) (ht3_ge : compare (ln 2) t3 ≠ .gt) (ht4_ge : compare (ln 2) t4 ≠ .gt)
    (ht5_ge : compare (ln 2) t5 ≠ .gt) (ht6_ge : compare (ln 2) t6 ≠ .gt)
    (hne02 : ln 0 ≠ t2) (hne12 : ln 1 ≠ t2)
    (hne03 : ln 0 ≠ t3) (hne13 : ln 1 ≠ t3)
    (hne04 : ln 0 ≠ t4) (hne14 : ln 1 ≠ t4) (hne34 : t3 ≠ t4)
    (hne05 : ln 0 ≠ t5) (hne15 : ln 1 ≠ t5) (hne35 : t3 ≠ t5)
    (hne06 : ln 0 ≠ t6) (hne16 : ln 1 ≠ t6) (hne36 : t3 ≠ t6) (hne56 : t5 ≠ t6)
    (hf0 : func.locals.get (ln 0) = some stdThinRawTy)
    (hf1 : func.locals.get (ln 1) = some stdLayoutTy)
    (hf2 : func.locals.get t2 = some unitTy)
    (hf3 : func.locals.get t3 = some u64Ty)
    (hf4 : func.locals.get t4 = some stdLayoutRefTy)
    (hf5 : func.locals.get t5 = some stdAlignTy)
    (hf6 : func.locals.get t6 = some stdLayoutRefTy)
    (hbb0 : func.blocks.get b0 = some
      { statements := [.Validate (.Local (ln 1)) true, .StorageLive t2],
        terminator := .Call (.Constant (.FnPointer shimName) stdFnPtrTy) .Rust [] (.Local t2) (some w1) uw1, kind := .Regular })
    (hbbw1 : func.blocks.get w1 = some ⟨w1_stmts, .Goto b1, .Regular⟩)
    (hw1 : w1_stmts = [] ∨ w1_stmts = [.Validate (.Local t2) false])
    (hbb1 : func.blocks.get b1 = some
      { statements := [.StorageDead t2, .StorageLive t3, .StorageLive t4, .Assign (.Local t4) (.AddrOf (.Local (ln 1)) (.Ref .Immutable stdLayoutPointee))] ++
          (if val4 then [.Validate (.Local t4) false] else []),
        terminator := .Call (.Constant (.FnPointer sizeName) stdFnPtrTy) .Rust [.InPlace (.Local t4)] (.Local t3) (some w2) uw2, kind := .Regular })
    (hbbw2 : func.blocks.get w2 = some ⟨w2_stmts, .Goto b2, .Regular⟩)
    (hw2 : w2_stmts = [] ∨ w2_stmts = [.Validate (.Local t3) false])
    (hbb2 : func.blocks.get b2 = some
      { statements := [.StorageDead t4, .StorageLive t5, .StorageLive t6, .Assign (.Local t6) (.AddrOf (.Local (ln 1)) (.Ref .Immutable stdLayoutPointee))] ++
          (if val6 then [.Validate (.Local t6) false] else []),
        terminator := .Call (.Constant (.FnPointer alignName) stdFnPtrTy) .Rust [.InPlace (.Local t6)] (.Local t5) (some w3) uw3, kind := .Regular })
    (hbbw3 : func.blocks.get w3 = some ⟨w3_stmts, .Goto b3, .Regular⟩)
    (hw3 : w3_stmts = [] ∨ w3_stmts = [.Validate (.Local t5) false])
    (hbb3 : func.blocks.get b3 = some
      { statements := [.StorageDead t6],
        terminator := .Call (.Constant (.FnPointer rustAllocName) stdFnPtrTy) .Rust [.InPlace (.Local t3), .InPlace (.Local t5)]
          (.Local (ln 0)) (some w4) uw4, kind := .Regular })
    (hbbw4 : func.blocks.get w4 = some ⟨w4_stmts, .Goto b4, .Regular⟩)
    (hw4 : w4_stmts = [] ∨ w4_stmts = [.Validate (.Local (ln 0)) false])
    (hbb4 : func.blocks.get b4 = some
      { statements := [.StorageDead t5, .StorageDead t3], terminator := .Return, kind := .Regular })
    (hsh_ptr : env.fn_ptrs.get shimName = some shimPtr)
    (hsh_from : (env.fnFromPtr (.Ptr (shimPtr.widen none))).run = .ret (.ok shimFn))
    (hsh_wf : Function.Wf T shimFn env.prog) (hsh_vsz : Function.localsValidSize T shimFn = true)
    (hsh_conv : CallingConvention.Rust = shimFn.calling_convention)
    (hsh_ret : shimFn.locals.get shimFn.ret = some unitTy) (hsh_args : shimFn.args = [])
    (hsz_ptr : env.fn_ptrs.get sizeName = some sizePtr)
    (hsz_from : (env.fnFromPtr (.Ptr (sizePtr.widen none))).run = .ret (.ok sizeFn))
    (hsz_wf : Function.Wf T sizeFn env.prog) (hsz_vsz : Function.localsValidSize T sizeFn = true)
    (hsz_conv : CallingConvention.Rust = sizeFn.calling_convention)
    (hsz_ret : sizeFn.locals.get sizeFn.ret = some u64Ty)
    (hsz_args : ∃ a1, sizeFn.args = [a1] ∧ sizeFn.locals.get a1 = some stdLayoutRefTy)
    (hal_ptr : env.fn_ptrs.get alignName = some alignPtr)
    (hal_from : (env.fnFromPtr (.Ptr (alignPtr.widen none))).run = .ret (.ok alignFn))
    (hal_wf : Function.Wf T alignFn env.prog) (hal_vsz : Function.localsValidSize T alignFn = true)
    (hal_conv : CallingConvention.Rust = alignFn.calling_convention)
    (hal_ret : alignFn.locals.get alignFn.ret = some stdAlignTy)
    (hal_args : ∃ a1, alignFn.args = [a1] ∧ alignFn.locals.get a1 = some stdLayoutRefTy)
    (hra_ptr : env.fn_ptrs.get rustAllocName = some rustAllocPtr)
    (hra_from : (env.fnFromPtr (.Ptr (rustAllocPtr.widen none))).run = .ret (.ok rustAllocFn))
    (hra_wf : Function.Wf T rustAllocFn env.prog) (hra_vsz : Function.localsValidSize T rustAllocFn = true)
    (hra_conv : CallingConvention.Rust = rustAllocFn.calling_convention)
    (hra_ret : rustAllocFn.locals.get rustAllocFn.ret = some stdThinRawTy)
    (hra_args : ∃ a1 a2, rustAllocFn.args = [a1, a2] ∧ rustAllocFn.locals.get a1 = some u64Ty ∧
      rustAllocFn.locals.get a2 = some stdAlignTy) :
    let raPost : MrValue → IProp GF := fun rv => iprop(∃ (aid : AllocId) (ptr : ThinPointer (BasicProvenance Unit)),
      ⌜rv = .Ptr (ptr.widen none) ∧ ptr.addr > 0 ∧ al.isAligned ptr.addr = true ∧
        SpecInt.inBounds (ptr.addr + sz.bytes) .Unsigned (Target.ptrSize T) = true ∧
        SpecInt.inBounds ptr.addr .Unsigned (Target.ptrSize T) = true ∧
        ptr.provenance = some (aid, ())⌝ ∗
      stackSlotTok T aid .Heap ptr.addr sz al ∗
      live_place_pts_uninit T env { ptr := ptr.widen none, aligned := true } (.own 1) elemTy)
    live_fn_spec env TermPost shimFn (fun args => iprop(⌜args = []⌝)) (fun rv => iprop(⌜rv = .Tuple []⌝)) ∗
    (∀ (p : ThinPointer (BasicProvenance Unit)) (dq : DFrac),
      live_fn_spec env TermPost sizeFn
        (fun args => iprop(⌜args = [(.Ptr (p.widen none), stdLayoutRefTy)] ∧
            0 < p.addr ∧ (⟨3⟩ : Align).isAligned p.addr = true ∧
            SpecInt.inBounds (p.addr + 16) .Unsigned (Target.ptrSize T) = true ∧ IsValidStdAlign d⌝ ∗
          live_place_pts T env { ptr := p.widen none, aligned := true } dq (stdLayoutVal sz.bytes d) stdLayoutTy ∗
          live_place_inbounds T { ptr := p.widen none, aligned := true } ⟨16⟩))
        (fun rv => iprop(⌜rv = .Int sz.bytes⌝ ∗
          live_place_pts T env { ptr := p.widen none, aligned := true } dq (stdLayoutVal sz.bytes d) stdLayoutTy ∗
          live_place_inbounds T { ptr := p.widen none, aligned := true } ⟨16⟩))) ∗
    (∀ (p : ThinPointer (BasicProvenance Unit)) (dq : DFrac),
      live_fn_spec env TermPost alignFn
        (fun args => iprop(⌜args = [(.Ptr (p.widen none), stdLayoutRefTy)] ∧
            0 < p.addr ∧ (⟨3⟩ : Align).isAligned p.addr = true ∧
            SpecInt.inBounds (p.addr + 16) .Unsigned (Target.ptrSize T) = true ∧ IsValidStdAlign d⌝ ∗
          live_place_pts T env { ptr := p.widen none, aligned := true } dq (stdLayoutVal sz.bytes d) stdLayoutTy ∗
          live_place_inbounds T { ptr := p.widen none, aligned := true } ⟨16⟩))
        (fun rv => iprop(⌜rv = stdAlignVal d⌝ ∗
          live_place_pts T env { ptr := p.widen none, aligned := true } dq (stdLayoutVal sz.bytes d) stdLayoutTy ∗
          live_place_inbounds T { ptr := p.widen none, aligned := true } ⟨16⟩))) ∗
    live_fn_spec env TermPost rustAllocFn
      (fun args => iprop(⌜args = [(.Int sz.bytes, u64Ty), (stdAlignVal d, stdAlignTy)]⌝))
      raPost ⊢
      live_fn_spec env TermPost func
        (fun args => iprop(⌜args = [(stdLayoutVal sz.bytes d, stdLayoutTy)]⌝))
        raPost := by
  intro raPost
  have hwf0 : stdThinRawTy.Wf T env.prog := (Function.wf_locals_get hwf_fn hf0).1
  have hwf1 : stdLayoutTy.Wf T env.prog := (Function.wf_locals_get hwf_fn hf1).1
  have hwf2 : unitTy.Wf T env.prog := (Function.wf_locals_get hwf_fn hf2).1
  have hwf3 : u64Ty.Wf T env.prog := (Function.wf_locals_get hwf_fn hf3).1
  have hwf4 : stdLayoutRefTy.Wf T env.prog := (Function.wf_locals_get hwf_fn hf4).1
  have hwf5 : stdAlignTy.Wf T env.prog := (Function.wf_locals_get hwf_fn hf5).1
  have hwf6 : stdLayoutRefTy.Wf T env.prog := (Function.wf_locals_get hwf_fn hf6).1
  have hno0 : stdThinRawTy.hasNoSafePtrs = true := by simp [stdThinRawTy, Ty.hasNoSafePtrs, PtrType.safePointee]
  have hno2 : unitTy.hasNoSafePtrs = true := by simp [unitTy, Ty.hasNoSafePtrs, Ty.hasNoSafePtrsFields.eq_def]
  have hno3 : u64Ty.hasNoSafePtrs = true := by simp [u64Ty, Ty.hasNoSafePtrs]
  have hlay0 : stdThinRawTy.layout? T = some (.Sized (Target.ptrSize T) (Target.ptrAlign T)) := std_rawPtr_layout?_none T
  have hlay1 : stdLayoutTy.layout? T = some (.Sized ⟨16⟩ ⟨3⟩) := rfl
  have hsz_u := ty_wf_layout_sized_validSize T env.prog unitTy ⟨0⟩ ⟨0⟩ hwf2 rfl
  have hsz_8 := ty_wf_layout_sized_validSize T env.prog u64Ty ⟨8⟩ _ hwf3 rfl
  have hsz_ref := ty_wf_layout_sized_validSize T env.prog stdLayoutRefTy (Target.ptrSize T) (Target.ptrAlign T) hwf4 (by unfold stdLayoutRefTy shrRefTy Ty.layout?; rfl)
  have hsz_al := ty_wf_layout_sized_validSize T env.prog stdAlignTy ⟨8⟩ ⟨3⟩ hwf5 rfl
  rcases hsz_args with ⟨sa1, hsz_args, hsz_a1⟩
  rcases hal_args with ⟨aa1, hal_args, hal_a1⟩
  rcases hra_args with ⟨ra1, ra2, hra_args, hra_a1, hra_a2⟩
  apply std_live_fn_spec_ctx_intro
  refine std_enter_fn_1 env TermPost func (ln 2) (ln 1) stdThinRawTy stdLayoutTy _ _ _ _ _ _
    hargs (by rw [hret]; exact hf0) hf1 (by rw [hret]; decide) (by decide) (by rw [hret]; decide)
    hlay0 hlay1 ?_
  intro tid callers caller_fr nb ub caller_ret_ptr up fr_locals ret_ptr p1 id0 id1 v1 ty1
    fr hlive hprov0 hprov1 _ hp1_pos hp1_al hp1_inb
  iintro ⟨⟨⟨#Hshim, #Hsz_fn, #Hal_fn, #Hra_fn⟩, %hpre⟩, Htok0, Hun0, Htok1, Hp1, Hdst, Hcont⟩
  injection hpre with hv1 _; injection hv1 with hv1_eq hty1_eq
  subst hv1_eq; subst hty1_eq
  dsimp only [fr]; rw [hstart]; rw [hret] at hlive
  have hrl0 : func.locals.get func.ret = some stdThinRawTy := by rw [hret]; exact hf0
  std_val_hb hwide hlive hwf1 Hp1 stdLayoutTy_hasNoSafePtrs at hbb0, hf1
  std_sl_hl hlive pt2 id2 hprov2 Htok_t2 Hun_t2 at t2 with hbb0, hf2, hsz_u
  iapply (std_live_wp_call_0 hwide (Pre := fun args => iprop(⌜args = []⌝)) (Post := fun rv => iprop(⌜rv = .Tuple []⌝))
    (hpre := by iintro _; ipureintro; rfl))
  { exact hbb0 }; { rfl }; { rfl }; { exact hf2 }; { exact hlive.get (by live_mem) }; { exact hsh_ptr }; { exact hsh_from }
  { exact hsh_wf }; { exact hsh_vsz }; { exact hsh_conv }; { exact hsh_ret }; { exact std_abi_self_unit }; { exact hsh_args }
  inext; isplitl [Hun_t2]; { iexact Hun_t2 }; isplitr; { iexact Hshim }
  iintro %rv2 %hrv2 _ Hp_t2; subst hrv2; dsimp only [StackFrame.jumpToBlock]
  std_opt_val_goto hwide hlive hwf2 Hp_t2 hno2 at hbbw1, hf2, hw1
  std_sd_hb hlive Htok_t2 Hp_t2 at t2 with hbb1, hf2
  std_sl_hl hlive pt3 id3 hprov3 Htok_t3 Hun_t3 at t3 with hbb1, hf3, hsz_8
  std_sl_hl hlive pt4 id4 hprov4 Htok_t4 Hun_t4 at t4 with hbb1, hf4, hsz_ref
  have hal1_ref : (⟨3⟩ : Align).isAligned p1.addr = true := hp1_al
  have hp1_inb_ptr : SpecInt.inBounds p1.addr .Unsigned (Target.ptrSize T) = true := by
    rw [hptrSize]; exact std_inBounds_u64_of_le p1.addr (p1.addr + 16) (Int.le_of_lt hp1_pos) (by omega)
      (by simpa [hptrSize, Size.bytes, Size.fromBytesConst] using hp1_inb)
  have hpv1_ref : ⊢@{IProp GF} ptr_valid T env (p1.widen none) (.Ref .Immutable stdLayoutPointee) := by
    unfold ptr_valid
    isplitr; · ipureintro; simpa [ThinPointer.widen] using hp1_inb_ptr
    isplitr; · ipureintro; dsimp only [PtrType.metaKind, stdLayoutPointee, sizedPointee, ThinPointer.widen]; trivial
    dsimp only [PtrType.safePointee, stdLayoutPointee]
    iexists ⟨16⟩, ⟨3⟩
    ipureintro
    exact ⟨by simp [ThinPointer.widen]; rfl,
      by simp [ThinPointer.widen]; rfl,
      by rw [hptrSize]; decide, by simpa [ThinPointer.widen] using Int.ne_of_gt hp1_pos, hal1_ref, rfl⟩
  have hp1_thin : ({ addr := p1.addr, provenance := some (id1, ()) } : ThinPointer (BasicProvenance Unit)) = p1 := by
    cases p1; simp at hprov1; subst hprov1; rfl
  icases stackSlotTok_to_live_place_inbounds id1 .Stack p1.addr ⟨16⟩ ⟨3⟩ $$ Htok1 with ⟨Htok1, #Hinb1_raw⟩
  have hinb1_cast :
      live_place_inbounds (GF := GF) T { ptr := ({ addr := p1.addr, provenance := some (id1, ()) } : ThinPointer (BasicProvenance Unit)).widen none, aligned := true } ⟨16⟩ ⊢
      live_place_inbounds (GF := GF) T { ptr := p1.widen none, aligned := true } ⟨16⟩ := by
    rw [hp1_thin]
  ihave #Hinb1 := hinb1_cast $$ Hinb1_raw
  iapply (live_wp_assign_addrOf_shr_local_uninit hwide (src_ty := stdLayoutTy) (pointee := stdLayoutPointee) (sz := ⟨16⟩) (al := ⟨3⟩))
  { exact hbb1 }; { rfl }; { rfl }; { exact hf4 }; { exact hlive.get (by live_mem) }; { exact hf1 }; { exact hlive.get (by live_mem) }
  { exact hwf4 }; { simp [stdLayoutPointee, ThinPointer.widen]; rfl }; { exact hlay1 }; { exact hpv1_ref }
  inext; isplitl [Hun_t4]; { iexact Hun_t4 }; isplitl [Hp1]; { iexact Hp1 }; isplitl []; { iexact Hinb1 }
  iintro Hpt4 Hp1a Hp1b _
  let p_place : MrPlace := { ptr := p1.widen none, aligned := true }
  have hp1_split := (std_live_place_pts_split_half (GF := GF) env p_place (stdLayoutVal sz.bytes d) stdLayoutTy).mpr
  have hp1_half_split := (std_live_place_pts_split_qhalf (GF := GF) env p_place (stdLayoutVal sz.bytes d) stdLayoutTy).mp
  have hp1_half_join := (std_live_place_pts_split_qhalf (GF := GF) env p_place (stdLayoutVal sz.bytes d) stdLayoutTy).mpr
  let szFnSpec : IProp GF := iprop(∀ (p : ThinPointer (BasicProvenance Unit)) (dq : DFrac),
    live_fn_spec env TermPost sizeFn
      (fun args => iprop(⌜args = [(Value.Ptr (p.widen none), stdLayoutRefTy)] ∧
          0 < p.addr ∧ (⟨3⟩ : Align).isAligned p.addr = true ∧
          SpecInt.inBounds (p.addr + 16) .Unsigned (Target.ptrSize T) = true ∧ IsValidStdAlign d⌝ ∗
        live_place_pts T env { ptr := p.widen none, aligned := true } dq (stdLayoutVal sz.bytes d) stdLayoutTy ∗
        live_place_inbounds T { ptr := p.widen none, aligned := true } ⟨16⟩))
      (fun rv => iprop(⌜rv = .Int sz.bytes⌝ ∗
        live_place_pts T env { ptr := p.widen none, aligned := true } dq (stdLayoutVal sz.bytes d) stdLayoutTy ∗
        live_place_inbounds T { ptr := p.widen none, aligned := true } ⟨16⟩)))
  let alFnSpec : IProp GF := iprop(∀ (p : ThinPointer (BasicProvenance Unit)) (dq : DFrac),
    live_fn_spec env TermPost alignFn
      (fun args => iprop(⌜args = [(Value.Ptr (p.widen none), stdLayoutRefTy)] ∧
          0 < p.addr ∧ (⟨3⟩ : Align).isAligned p.addr = true ∧
          SpecInt.inBounds (p.addr + 16) .Unsigned (Target.ptrSize T) = true ∧ IsValidStdAlign d⌝ ∗
        live_place_pts T env { ptr := p.widen none, aligned := true } dq (stdLayoutVal sz.bytes d) stdLayoutTy ∗
        live_place_inbounds T { ptr := p.widen none, aligned := true } ⟨16⟩))
      (fun rv => iprop(⌜rv = stdAlignVal d⌝ ∗
        live_place_pts T env { ptr := p.widen none, aligned := true } dq (stdLayoutVal sz.bytes d) stdLayoutTy ∗
        live_place_inbounds T { ptr := p.widen none, aligned := true } ⟨16⟩)))
  let raFnSpec : IProp GF := live_fn_spec env TermPost rustAllocFn
    (fun args => iprop(⌜args = [(.Int sz.bytes, u64Ty), (stdAlignVal d, stdAlignTy)]⌝)) raPost
  let P1_rest : IProp GF := iprop(
    live_place_pts_uninit T env { ptr := ret_ptr.widen none, aligned := true } (.own 1) stdThinRawTy ∗
    stackSlotTok T id0 .Stack ret_ptr.addr (Target.ptrSize T) (Target.ptrAlign T) ∗
    stackSlotTok T id1 .Stack p1.addr ⟨16⟩ ⟨3⟩ ∗
    live_place_pts T env p_place (.own (Qp.half 1)) (stdLayoutVal sz.bytes d) stdLayoutTy ∗
    stackSlotTok T id3 .Stack pt3.addr (Size.fromBytesConst 8) (min { log2 := (Size.fromBytesConst 8).bytes.toNat.log2 } (Target.intMaxAlign T)) ∗
    live_place_pts_uninit T env { ptr := pt3.widen none, aligned := true } (.own 1) u64Ty ∗
    stackSlotTok T id4 .Stack pt4.addr (Target.ptrSize T) (Target.ptrAlign T) ∗
    live_place_pts_uninit T env { ptr := caller_ret_ptr.widen none, aligned := true } (.own 1) stdThinRawTy ∗
    (∀ ret_val caller_th',
      ⌜Thread.jumpToBlock { stack := callers ++ [caller_fr], state := .Enabled, unwind_payloads := up } nb = .ret caller_th'⌝ -∗
      raPost ret_val -∗
      live_place_pts T env { ptr := caller_ret_ptr.widen none, aligned := true } (.own 1) ret_val stdThinRawTy -∗
      threadWP env TermPost tid caller_th') ∗
    szFnSpec ∗ alFnSpec ∗ raFnSpec)
  iapply (std_step_opt_validate_ref_sized hwide
    (pref := [.StorageDead t2, .StorageLive t3, .StorageLive t4, .Assign (.Local t4) (.AddrOf (.Local (ln 1)) (.Ref .Immutable stdLayoutPointee))])
    (term := .Call (.Constant (.FnPointer sizeName) stdFnPtrTy) .Rust [.InPlace (.Local t4)] (.Local t3) (some w2) uw2)
    (kind := .Regular) (val := val4) (loc := t4)
    (ptr_ty := .Ref .Immutable stdLayoutPointee) (pointee := stdLayoutPointee) (pt_ty := stdLayoutTy)
    (sz := ⟨16⟩) (al := ⟨3⟩) (loc_ptr := pt4) (p := p_place) (dq := .own (Qp.half 1)) (v := stdLayoutVal sz.bytes d)
    (P := P1_rest))
  · exact hbb1
  · rfl
  · exact hf4
  · exact hlive.get (by live_mem)
  · exact hwf4
  · rfl
  · simp [stdLayoutPointee, p_place, ThinPointer.widen]; rfl
  · exact hlay1
  · intro fr1 blk1 hfr1_fn hfr1_loc hfr1_pop hfr1_nb hfr1_ex hbb1' hlen1' hterm1
    iintro ⟨Hpt4, Hp1a, #Hinb1_v, Hun0, Htok0, Htok1, Hp1b, Htok_t3, Hun_t3, Htok_t4, Hdst, Hcont, #Hsz_fn, #Hal_fn, #Hra_fn⟩
    icases hp1_half_split $$ Hp1a with ⟨Hp1a_d, Hp1a_p⟩
    let D1 : IProp GF := iprop(live_place_pts T env p_place (.own (Qp.half (Qp.half 1))) (stdLayoutVal sz.bytes d) stdLayoutTy ∗ live_place_inbounds T p_place ⟨16⟩)
    let PreSz : SpecList (MrValue × Ty) → IProp GF := fun args => iprop(⌜args = [(Value.Ptr (p1.widen none), stdLayoutRefTy)] ∧
        0 < p1.addr ∧ (⟨3⟩ : Align).isAligned p1.addr = true ∧
        SpecInt.inBounds (p1.addr + 16) .Unsigned (Target.ptrSize T) = true ∧ IsValidStdAlign d⌝ ∗
      live_place_pts T env p_place (.own (Qp.half (Qp.half 1))) (stdLayoutVal sz.bytes d) stdLayoutTy ∗
      live_place_inbounds T p_place ⟨16⟩)
    let PostSz : MrValue → IProp GF := fun rv => iprop(⌜rv = .Int sz.bytes⌝ ∗
      live_place_pts T env p_place (.own (Qp.half (Qp.half 1))) (stdLayoutVal sz.bytes d) stdLayoutTy ∗
      live_place_inbounds T p_place ⟨16⟩)
    iapply (std_live_wp_call_1_ptr hwide env TermPost tid (fun _ _ => iprop(False)) (callers ++ [caller_fr]) fr1 up blk1
      sizeName stdFnPtrTy .Rust t4 t3 w2 uw2 sizeFn sizePtr pt4 pt3 stdLayoutRefTy stdLayoutRefTy u64Ty sa1
      (.Ptr (p1.widen none)) D1 PreSz PostSz
      hbb1' hlen1' hterm1 (by rw [hfr1_fn]; exact hf4) (by rw [hfr1_loc]; exact hlive.get (by live_mem)) hwf4
      (by iintro ⟨Hd1, #Hinb_d⟩
          ihave Hchk := live_checkValueDeref_ptr_sized (threadWP env TermPost) NoErrPost tid env p_place (.own (Qp.half (Qp.half 1)))
            (stdLayoutVal sz.bytes d) stdLayoutTy (.Ref .Immutable stdLayoutPointee) stdLayoutPointee ⟨16⟩ ⟨3⟩
            rfl (by simp [GlobalEnv.computeSize, p_place, ThinPointer.widen]; rfl) rfl $$ [Hd1 Hinb_d]
          · iframe Hd1 Hinb_d
          iexact Hchk)
      (by rw [hfr1_fn]; exact hf3) (by rw [hfr1_loc]; exact hlive.get (by live_mem))
      hsz_ptr hsz_from hsz_wf hsz_vsz hsz_conv hsz_ret std_abi_self_u64 hsz_args hsz_a1 std_abi_self_ref_layout)
    inext; isplitl [Hun_t3]; { iexact Hun_t3 }; isplitl [Hpt4]; { iexact Hpt4 }
    isplitl [Hp1a_d]; { dsimp only [D1]; iframe Hp1a_d Hinb1_v }
    isplitl [Hp1a_p]
    · dsimp only [PreSz]; isplitr; { ipureintro; exact ⟨rfl, hp1_pos, hp1_al, hp1_inb, hd⟩ }
      iframe Hp1a_p Hinb1_v
    isplitr; { iapply Hsz_fn }
    iintro %rv3 ⟨%hrv3, Hp1a_p, _⟩ _ Hp_t3 Hun_t4 ⟨Hp1a_d, _⟩
    subst hrv3; dsimp only [StackFrame.jumpToBlock] at *
    rw [hfr1_fn, hfr1_loc, hfr1_pop, hfr1_ex] at *
    std_opt_val_goto hwide hlive hwf3 Hp_t3 hno3 at hbbw2, hf3, hw2
    ihave Hp1a := hp1_half_join $$ [Hp1a_d Hp1a_p]; · iframe Hp1a_d Hp1a_p
    ihave Hp1 := hp1_split $$ [Hp1a Hp1b]; · iframe Hp1a Hp1b
    std_sd_un_hb hlive Htok_t4 Hun_t4 at t4 with hbb2, hf4
    std_sl_hl hlive pt5 id5 hprov5 Htok_t5 Hun_t5 at t5 with hbb2, hf5, hsz_al
    std_sl_hl hlive pt6 id6 hprov6 Htok_t6 Hun_t6 at t6 with hbb2, hf6, hsz_ref
    iapply (live_wp_assign_addrOf_shr_local_uninit hwide (src_ty := stdLayoutTy) (pointee := stdLayoutPointee) (sz := ⟨16⟩) (al := ⟨3⟩))
    { exact hbb2 }; { rfl }; { rfl }; { exact hf6 }; { exact hlive.get (by live_mem) }; { exact hf1 }; { exact hlive.get (by live_mem) }
    { exact hwf6 }; { simp [stdLayoutPointee, ThinPointer.widen]; rfl }; { exact hlay1 }; { exact hpv1_ref }
    inext; isplitl [Hun_t6]; { iexact Hun_t6 }; isplitl [Hp1]; { iexact Hp1 }; isplitl []; { iexact Hinb1_v }
    iintro Hpt6 Hp1a Hp1b #Hinb1'
    let layAl : TupleHeadLayout := { «end» := ⟨8⟩, align := ⟨3⟩, packed_align := none }
    let P2_rest : IProp GF := iprop(
      live_place_pts_uninit T env { ptr := ret_ptr.widen none, aligned := true } (.own 1) stdThinRawTy ∗
      stackSlotTok T id0 .Stack ret_ptr.addr (Target.ptrSize T) (Target.ptrAlign T) ∗
      stackSlotTok T id1 .Stack p1.addr ⟨16⟩ ⟨3⟩ ∗
      live_place_pts T env p_place (.own (Qp.half 1)) (stdLayoutVal sz.bytes d) stdLayoutTy ∗
      stackSlotTok T id3 .Stack pt3.addr (Size.fromBytesConst 8) (min { log2 := (Size.fromBytesConst 8).bytes.toNat.log2 } (Target.intMaxAlign T)) ∗
      live_place_pts T env { ptr := pt3.widen none, aligned := true } (.own 1) (.Int sz.bytes) u64Ty ∗
      stackSlotTok T id5 .Stack pt5.addr (layAl.end.alignTo layAl.align) layAl.align ∗
      live_place_pts_uninit T env { ptr := pt5.widen none, aligned := true } (.own 1) stdAlignTy ∗
      stackSlotTok T id6 .Stack pt6.addr (Target.ptrSize T) (Target.ptrAlign T) ∗
      live_place_pts_uninit T env { ptr := caller_ret_ptr.widen none, aligned := true } (.own 1) stdThinRawTy ∗
      (∀ ret_val caller_th',
        ⌜Thread.jumpToBlock { stack := callers ++ [caller_fr], state := .Enabled, unwind_payloads := up } nb = .ret caller_th'⌝ -∗
        raPost ret_val -∗
        live_place_pts T env { ptr := caller_ret_ptr.widen none, aligned := true } (.own 1) ret_val stdThinRawTy -∗
        threadWP env TermPost tid caller_th') ∗
      alFnSpec ∗ raFnSpec)
    iapply (std_step_opt_validate_ref_sized hwide
      (pref := [.StorageDead t4, .StorageLive t5, .StorageLive t6, .Assign (.Local t6) (.AddrOf (.Local (ln 1)) (.Ref .Immutable stdLayoutPointee))])
      (term := .Call (.Constant (.FnPointer alignName) stdFnPtrTy) .Rust [.InPlace (.Local t6)] (.Local t5) (some w3) uw3)
      (kind := .Regular) (val := val6) (loc := t6)
      (ptr_ty := .Ref .Immutable stdLayoutPointee) (pointee := stdLayoutPointee) (pt_ty := stdLayoutTy)
      (sz := ⟨16⟩) (al := ⟨3⟩) (loc_ptr := pt6) (p := p_place) (dq := .own (Qp.half 1)) (v := stdLayoutVal sz.bytes d)
      (P := P2_rest))
    · exact hbb2
    · rfl
    · exact hf6
    · exact hlive.get (by live_mem)
    · exact hwf6
    · rfl
    · simp [stdLayoutPointee, p_place, ThinPointer.widen]; rfl
    · exact hlay1
    · intro fr2 blk2 hfr2_fn hfr2_loc hfr2_pop hfr2_nb hfr2_ex hbb2' hlen2' hterm2
      iintro ⟨Hpt6, Hp1a, #Hinb2_v, Hun0, Htok0, Htok1, Hp1b, Htok_t3, Hp_t3, Htok_t5, Hun_t5, Htok_t6, Hdst, Hcont, #Hal_fn, #Hra_fn⟩
      icases hp1_half_split $$ Hp1a with ⟨Hp1a_d, Hp1a_p⟩
      let PostAl : MrValue → IProp GF := fun rv => iprop(⌜rv = stdAlignVal d⌝ ∗
        live_place_pts T env p_place (.own (Qp.half (Qp.half 1))) (stdLayoutVal sz.bytes d) stdLayoutTy ∗
        live_place_inbounds T p_place ⟨16⟩)
      iapply (std_live_wp_call_1_ptr hwide env TermPost tid (fun _ _ => iprop(False)) (callers ++ [caller_fr]) fr2 up blk2
        alignName stdFnPtrTy .Rust t6 t5 w3 uw3 alignFn alignPtr pt6 pt5 stdLayoutRefTy stdLayoutRefTy stdAlignTy aa1
        (.Ptr (p1.widen none)) D1 PreSz PostAl
        hbb2' hlen2' hterm2 (by rw [hfr2_fn]; exact hf6) (by rw [hfr2_loc]; exact hlive.get (by live_mem)) hwf6
        (by iintro ⟨Hd1, #Hinb_d⟩
            ihave Hchk := live_checkValueDeref_ptr_sized (threadWP env TermPost) NoErrPost tid env p_place (.own (Qp.half (Qp.half 1)))
              (stdLayoutVal sz.bytes d) stdLayoutTy (.Ref .Immutable stdLayoutPointee) stdLayoutPointee ⟨16⟩ ⟨3⟩
              rfl (by simp [GlobalEnv.computeSize, p_place, ThinPointer.widen]; rfl) rfl $$ [Hd1 Hinb_d]
            · iframe Hd1 Hinb_d
            iexact Hchk)
        (by rw [hfr2_fn]; exact hf5) (by rw [hfr2_loc]; exact hlive.get (by live_mem))
        hal_ptr hal_from hal_wf hal_vsz hal_conv hal_ret std_abi_self_align hal_args hal_a1 std_abi_self_ref_layout)
      inext; isplitl [Hun_t5]; { iexact Hun_t5 }; isplitl [Hpt6]; { iexact Hpt6 }
      isplitl [Hp1a_d]; { dsimp only [D1]; iframe Hp1a_d Hinb2_v }
      isplitl [Hp1a_p]
      · dsimp only [PreSz]; isplitr; { ipureintro; exact ⟨rfl, hp1_pos, hp1_al, hp1_inb, hd⟩ }
        iframe Hp1a_p Hinb2_v
      isplitr; { iapply Hal_fn }
      iintro %rv5 ⟨%hrv5, Hp1a_p, _⟩ _ Hp_t5 Hun_t6 ⟨Hp1a_d, _⟩
      subst hrv5; dsimp only [StackFrame.jumpToBlock] at *
      rw [hfr2_fn, hfr2_loc, hfr2_pop, hfr2_ex] at *
      std_opt_val_goto hwide hlive hwf5 Hp_t5 stdAlignTy_hasNoSafePtrs at hbbw3, hf5, hw3
      ihave Hp1a := hp1_half_join $$ [Hp1a_d Hp1a_p]; · iframe Hp1a_d Hp1a_p
      ihave Hp1 := hp1_split $$ [Hp1a Hp1b]; · iframe Hp1a Hp1b
      std_sd_un_hb hlive Htok_t6 Hun_t6 at t6 with hbb3, hf6
      iapply (std_live_wp_call_2 hwide (Pre := fun args => iprop(⌜args = [(.Int sz.bytes, u64Ty), (stdAlignVal d, stdAlignTy)]⌝)) (Post := raPost))
      { exact hbb3 }; { rfl }; { rfl }; { exact hf3 }; { exact hlive.get (by live_mem) }; { exact hwf3 }; { exact hno3 }
      { exact hf5 }; { exact hlive.get (by live_mem) }; { exact hwf5 }; { exact stdAlignTy_hasNoSafePtrs }
      { exact hf0 }; { exact hlive.get (by live_mem) }; { exact hra_ptr }; { exact hra_from }; { exact hra_wf }; { exact hra_vsz }
      { exact hra_conv }; { exact hra_ret }; { exact std_abi_self_rawPtr .None (Or.inl rfl) }; { exact hra_args }
      { exact hra_a1 }; { exact hra_a2 }; { exact std_abi_self_u64 }; { exact std_abi_self_align }
      inext; isplitl [Hun0]; { iexact Hun0 }; isplitl [Hp_t3]; { iexact Hp_t3 }; isplitl [Hp_t5]; { iexact Hp_t5 }
      isplitr; { ipureintro; rfl }; isplitr; { iexact Hra_fn }
      iintro %rv0 Hra0 #Hv0 Hp0 Hun_t3 Hun_t5
      dsimp only [StackFrame.jumpToBlock]
      std_opt_val_goto hwide hlive hwf0 Hp0 hno0 at hbbw4, hf0, hw4
      std_sd_un_hb hlive Htok_t5 Hun_t5 at t5 with hbb4, hf5
      std_sd_un_hb hlive Htok_t3 Hun_t3 at t3 with hbb4, hf3
      std_ret1_hb hwide hlive Htok0 Hp0 Htok1 Hp1 Hdst Hcont with
        hbb4, hret, hrl0, hlay0, hwf0, hno0, id1, (stdLayoutVal sz.bytes d), stdLayoutTy, hf1, hlay1, hprov1
      iexact Hra0
    · dsimp only [P2_rest]; iframe Hpt6 Hp1a Hinb1_v Hun0 Htok0 Htok1 Hp1b Htok_t3 Hp_t3 Htok_t5 Hun_t5 Htok_t6 Hdst Hcont Hal_fn Hra_fn
  · dsimp only [P1_rest]; iframe Hpt4 Hp1a Hinb1 Hun0 Htok0 Htok1 Hp1b Htok_t3 Hun_t3 Htok_t4 Hdst Hcont Hsz_fn Hal_fn Hra_fn

/-- `core::ptr::NonNull::cast_slice` forwarding to `NonNull::slice_from_raw_parts`. -/
theorem std_live_fn_spec_nonNullCastSlice {T : Type} [Target T] (hwide : Target.WidePtrWf T)
    {hlc : HasLC} {GF : BundledGFunctors} [InvGS_gen hlc GF] [BasicMemGS T GF] [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF]
    (env : GlobalEnv (BasicMem T)) (TermPost : TerminationInfo → IProp GF)
    (func sfFn : Function) (sfName : FnName) (sfPtr : ThinPointer (BasicProvenance Unit))
    (t3 t4 : LocalName) (b0 w1 b1 : BbName) (w1_stmts : List Statement) (uw1 : Option BbName)
    (ptr : ThinPointer (BasicProvenance Unit)) (len : Int)
    (hwf_fn : func.Wf T env.prog) (hstart : func.start = b0) (hargs : func.args = [ln 1, ln 2]) (hret : func.ret = ln 0)
    (ht3_ge : compare (ln 3) t3 ≠ .gt) (ht4_ge : compare (ln 3) t4 ≠ .gt)
    (hne03 : ln 0 ≠ t3) (hne13 : ln 1 ≠ t3) (hne23 : ln 2 ≠ t3)
    (hne04 : ln 0 ≠ t4) (hne14 : ln 1 ≠ t4) (hne24 : ln 2 ≠ t4) (hne34 : t3 ≠ t4)
    (hf0 : func.locals.get (ln 0) = some stdNonNullSliceTy)
    (hf1 : func.locals.get (ln 1) = some stdNonNullThinTy)
    (hf2 : func.locals.get (ln 2) = some u64Ty)
    (hf3 : func.locals.get t3 = some stdNonNullThinTy)
    (hf4 : func.locals.get t4 = some u64Ty)
    (hbb0 : func.blocks.get b0 = some
      { statements := [.Validate (.Local (ln 1)) true, .Validate (.Local (ln 2)) true,
          .StorageLive t3, .Assign (.Local t3) (.Load (.Local (ln 1))),
          .StorageLive t4, .Assign (.Local t4) (.Load (.Local (ln 2)))],
        terminator := .Call (.Constant (.FnPointer sfName) stdFnPtrTy) .Rust [.InPlace (.Local t3), .InPlace (.Local t4)]
          (.Local (ln 0)) (some w1) uw1, kind := .Regular })
    (hbbw1 : func.blocks.get w1 = some ⟨w1_stmts, .Goto b1, .Regular⟩)
    (hw1 : w1_stmts = [] ∨ w1_stmts = [.Validate (.Local (ln 0)) false])
    (hbb1 : func.blocks.get b1 = some
      { statements := [.StorageDead t4, .StorageDead t3], terminator := .Return, kind := .Regular })
    (hsf_ptr : env.fn_ptrs.get sfName = some sfPtr)
    (hsf_from : (env.fnFromPtr (.Ptr (sfPtr.widen none))).run = .ret (.ok sfFn))
    (hsf_wf : Function.Wf T sfFn env.prog) (hsf_vsz : Function.localsValidSize T sfFn = true)
    (hsf_conv : CallingConvention.Rust = sfFn.calling_convention)
    (hsf_ret : sfFn.locals.get sfFn.ret = some stdNonNullSliceTy)
    (hsf_args : ∃ a1 a2, sfFn.args = [a1, a2] ∧ sfFn.locals.get a1 = some stdNonNullThinTy ∧ sfFn.locals.get a2 = some u64Ty) :
    live_fn_spec env TermPost sfFn
      (fun args => iprop(⌜args = [(.Ptr (ptr.widen none), stdNonNullThinTy), (.Int len, u64Ty)]⌝))
      (fun rv => iprop(⌜rv = .Ptr (ptr.widen (some (.ElementCount len)))⌝)) ⊢
      live_fn_spec env TermPost func
        (fun args => iprop(⌜args = [(.Ptr (ptr.widen none), stdNonNullThinTy), (.Int len, u64Ty)]⌝))
        (fun rv => iprop(⌜rv = .Ptr (ptr.widen (some (.ElementCount len)))⌝)) := by
  have hwf0 : stdNonNullSliceTy.Wf T env.prog := (Function.wf_locals_get hwf_fn hf0).1
  have hwf1 : stdNonNullThinTy.Wf T env.prog := (Function.wf_locals_get hwf_fn hf1).1
  have hwf2 : u64Ty.Wf T env.prog := (Function.wf_locals_get hwf_fn hf2).1
  have hwf3 : stdNonNullThinTy.Wf T env.prog := (Function.wf_locals_get hwf_fn hf3).1
  have hwf4 : u64Ty.Wf T env.prog := (Function.wf_locals_get hwf_fn hf4).1
  have hno2 : u64Ty.hasNoSafePtrs = true := by simp [u64Ty, Ty.hasNoSafePtrs]
  have hlay0 : stdNonNullSliceTy.layout? T = some (.Sized ((Target.ptrSize T).mulNat 2) (Target.ptrAlign T)) := by
    unfold stdNonNullSliceTy Ty.layout?; rfl
  have hlay1 : stdNonNullThinTy.layout? T = some (.Sized (Target.ptrSize T) (Target.ptrAlign T)) := rfl
  have hlay2 : u64Ty.layout? T = some (.Sized ⟨8⟩ (min ⟨3⟩ (Target.intMaxAlign T))) := rfl
  have hsz_nn := ty_wf_layout_sized_validSize T env.prog stdNonNullThinTy (Target.ptrSize T) (Target.ptrAlign T) hwf1 rfl
  have hsz_8 := ty_wf_layout_sized_validSize T env.prog u64Ty ⟨8⟩ _ hwf2 rfl
  rcases hsf_args with ⟨sa1, sa2, hsf_args, hsf_a1, hsf_a2⟩
  apply std_live_fn_spec_ctx_intro
  refine std_enter_fn_2 env TermPost func (ln 3) (ln 1) (ln 2) stdNonNullSliceTy stdNonNullThinTy u64Ty _ _ _ _ _ _ _ _
    hargs (by rw [hret]; exact hf0) hf1 hf2 (by rw [hret]; decide) (by decide) (by decide)
    (by rw [hret]; decide) (by rw [hret]; decide) (by decide) hlay0 hlay1 hlay2 ?_
  intro tid callers caller_fr nb ub caller_ret_ptr up fr_locals ret_ptr p1 p2 id0 id1 id2 v1 v2 ty1 ty2
    fr hlive hprov0 hprov1 hprov2 _ _ _ _ _ _ _ _
  iintro ⟨⟨#Hsf, %hpre⟩, Htok0, Hun0, Htok1, Hp1, Htok2, Hp2, Hdst, Hcont⟩
  injection hpre with hv1 hrest; injection hrest with hv2 _
  injection hv1 with hv1_eq hty1_eq; injection hv2 with hv2_eq hty2_eq
  subst hv1_eq; subst hty1_eq; subst hv2_eq; subst hty2_eq
  dsimp only [fr]; rw [hstart]; rw [hret] at hlive
  have hrl0 : func.locals.get func.ret = some stdNonNullSliceTy := by rw [hret]; exact hf0
  std_val_hb hwide hlive hwf1 Hp1 stdNonNullThinTy_hasNoSafePtrs at hbb0, hf1
  std_val_hb hwide hlive hwf2 Hp2 hno2 at hbb0, hf2
  std_sl_hl hlive pt3 id3 hprov3 Htok_t3 Hun_t3 at t3 with hbb0, hf3, hsz_nn
  std_load_un_hb hwide hlive Hun_t3 Hp1 Hpt3 with hbb0, hf3, hf1, hwf1, stdNonNullThinTy_hasNoSafePtrs
  std_sl_hl hlive pt4 id4 hprov4 Htok_t4 Hun_t4 at t4 with hbb0, hf4, hsz_8
  std_load_un_hb hwide hlive Hun_t4 Hp2 Hpt4 with hbb0, hf4, hf2, hwf2, hno2
  iapply (std_live_wp_call_2 hwide
    (Pre := fun args => iprop(⌜args = [(.Ptr (ptr.widen none), stdNonNullThinTy), (.Int len, u64Ty)]⌝))
    (Post := fun rv => iprop(⌜rv = .Ptr (ptr.widen (some (.ElementCount len)))⌝)))
  { exact hbb0 }; { rfl }; { rfl }; { exact hf3 }; { exact hlive.get (by live_mem) }; { exact hwf3 }; { exact stdNonNullThinTy_hasNoSafePtrs }
  { exact hf4 }; { exact hlive.get (by live_mem) }; { exact hwf4 }; { exact hno2 }
  { exact hf0 }; { exact hlive.get (by live_mem) }; { exact hsf_ptr }; { exact hsf_from }; { exact hsf_wf }; { exact hsf_vsz }
  { exact hsf_conv }; { exact hsf_ret }; { exact std_abi_self_nonNull .ElementCount (Or.inr rfl) }; { exact hsf_args }
  { exact hsf_a1 }; { exact hsf_a2 }; { exact std_abi_self_nonNull .None (Or.inl rfl) }; { exact std_abi_self_u64 }
  inext; isplitl [Hun0]; { iexact Hun0 }; isplitl [Hpt3]; { iexact Hpt3 }; isplitl [Hpt4]; { iexact Hpt4 }
  isplitr; { ipureintro; rfl }; isplitr; { iexact Hsf }
  iintro %rv0 %hrv0 _ Hp0 Hun_t3 Hun_t4
  subst hrv0; dsimp only [StackFrame.jumpToBlock]
  std_opt_val_goto hwide hlive hwf0 Hp0 stdNonNullSliceTy_hasNoSafePtrs at hbbw1, hf0, hw1
  std_sd_un_hb hlive Htok_t4 Hun_t4 at t4 with hbb1, hf4
  std_sd_un_hb hlive Htok_t3 Hun_t3 at t3 with hbb1, hf3
  iapply (std_return_fn_2 hwide (callers := callers) (caller_fr := caller_fr)
    (bound := ln 3) (r := ln 0) (a1 := ln 1) (a2 := ln 2)
    (ret_ty := stdNonNullSliceTy) (ty1 := stdNonNullThinTy) (ty2 := u64Ty)
    (ret_val := .Ptr (ptr.widen (some (.ElementCount len)))) (v1 := .Ptr (ptr.widen none)) (v2 := .Int len)
    (Post := fun rv => iprop(⌜rv = .Ptr (ptr.widen (some (.ElementCount len)))⌝)))
  { rfl }; { exact hbb1 }; { rfl }; { rfl }; { exact hret }
  { decide }; { decide }
  { exact hlive }; { exact hf0 }; { exact hf1 }; { exact hf2 }
  { exact hprov0 }; { exact hprov1 }; { exact hprov2 }
  { exact hlay0 }; { exact hlay1 }; { exact hlay2 }; { exact hwf0 }; { exact stdNonNullSliceTy_hasNoSafePtrs }
  isplitl [Htok0]; { iexact Htok0 }; isplitl [Hp0]; { iexact Hp0 }
  isplitl [Htok1]; { iexact Htok1 }; isplitl [Hp1]; { iexact Hp1 }
  isplitl [Htok2]; { iexact Htok2 }; isplitl [Hp2]; { iexact Hp2 }
  isplitl [Hdst]; { iexact Hdst }; isplitl [Hcont]; { iexact Hcont }
  ipureintro; rfl


end StdAlloc

end LLBC.Showcases
