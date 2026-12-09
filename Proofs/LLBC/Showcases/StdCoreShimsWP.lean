/-
  Standard Core & Alloc Shim Specifications (`Showcases/StdCoreShimsWP.lean`).

  Reusable, parametric `live_fn_spec` combinators matching the exact Charon `0.1.340`
  monomorphized MiniRust CFGs shared across `containers.llbc` and `arc.llbc`:

  - Section 1: Generic Core Helpers (1-BB value/transmute helpers, `NonNull`/raw-ptr
    `val_valid` and deref lemmas, discriminant-switch helpers).
  - Section 2: Multi-Cache `PromotedCache` Combinators (`SizedTypeProperties::LAYOUT`
    outer + inner, and `box_new_uninit::PromotedConst` `&()` outer + inner),
    parameterized over `caches : List (PromotedCacheEntry GF)` in `staticInitLockInv`.
  - Section 3: `NonNull` / Slice-Ptr / `ManuallyDrop` / `Box` Raw Shims.
  - Section 4: `containers` & `arc` `libcore` Shims (`NonZeroU64`, `Option::unwrap`,
    `slice::len`, `ptr::metadata`, `UnsafeCell`, `AtomicUsize`, `fence`, `fetch_add`,
    `fetch_sub`, `atomic_add`/`xadd`, `atomic_sub`/`xsub`).
-/
import Proofs.LLBC.LiveTacticsBorrows
import Proofs.LLBC.IrisExt.PromotedCacheWP
import Proofs.LLBC.IrisExt.LiveAtomicSpecialWP
import Proofs.LLBC.Lib.CellAndArc

local stepindex Nat

namespace LLBC.Showcases

open _root_.Iris _root_.Iris.Std _root_.Iris.Algebra _root_.Iris.BI _root_.Iris.ProofMode
open _root_.IrisITree
open _root_.Specr _root_.MiniRust _root_.MiniRust.Iris
open _root_.LLBC _root_.LLBC.IrisExt _root_.LLBC.Lib

/-! ## Section 1: Generic Core Helpers -/

section CoreHelpers

private theorem wpi_evalPlace_local_pure {T : Type} [Target T] {hlc : HasLC} {GF : BundledGFunctors} [InvGS_gen hlc GF]
    [BasicMemGS T GF] [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF]
    (env : GlobalEnv (BasicMem T)) (TermPost : TerminationInfo → IProp GF) (tid : ThreadId)
    (callers : SpecList (StackFrame (BasicMem T))) (fr : StackFrame (BasicMem T)) (up : SpecList (ThinPointer (BasicProvenance Unit)))
    (loc : LocalName) (ty : Ty) (ptr : ThinPointer (BasicProvenance Unit)) (hfty : fr.func.locals.get loc = some ty) (hloc : fr.locals.get loc = some ptr) :
    ⊢@{IProp GF} WPi embedLangStep tid (ExceptT.run (({ stack := callers ++ [fr], state := .Enabled, unwind_payloads := up } : Thread (BasicMem T)).evalPlaceLang env (.Local loc))) @>
      langH T (threadWP env TermPost) NoErrPost; ⊤{{ res, iprop(⌜res = (({ ptr := ptr.widen none, aligned := true }, ty), { stack := callers ++ [fr], state := .Enabled, unwind_payloads := up })⌝) }} :=
  iwp_evalPlace_local (threadWP env TermPost) NoErrPost tid (Ms := ⊤)
    { stack := callers ++ [fr], state := .Enabled, unwind_payloads := up } env loc fr ty ptr (Thread.curFrame_append_singleton callers fr .Enabled up) hfty hloc

theorem live_place_inbounds_persistent_check {T : Type} [Target T] {hlc : HasLC} {GF : BundledGFunctors} [InvGS_gen hlc GF] [BasicMemGS T GF]
    (p : MrPlace) (sz : Size) : Persistent (PROP := IProp GF) (live_place_inbounds T p sz) := by infer_instance

theorem live_place_pts_discard_persistent_check {T : Type} [Target T] {hlc : HasLC} {GF : BundledGFunctors} [InvGS_gen hlc GF] [BasicMemGS T GF]
    (env : GlobalEnv (BasicMem T)) (p : MrPlace) (v : MrValue) (ty : Ty) : Persistent (PROP := IProp GF) (live_place_pts T env p .discard v ty) := by infer_instance

/-- Step `Assign (.Local dst) (.UnOp (.Cast (.Transmute (.Ptr new_ptr_ty))) (.Load (.Local src)))` for thin raw pointers (`*const T ↔ *mut U`). -/
theorem live_wp_assign_transmute_rawPtr_uninit
    {T : Type} [Target T] {hlc : HasLC} {GF : BundledGFunctors} [InvGS_gen hlc GF]
    [BasicMemGS T GF] [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF] (hwide : Target.WidePtrWf T)
    (env : GlobalEnv (BasicMem T)) (TermPost : TerminationInfo → IProp GF) (tid : ThreadId)
    (exits : BbName → Thread (BasicMem T) → IProp GF) (callers : SpecList (StackFrame (BasicMem T)))
    (fr : StackFrame (BasicMem T)) (up : SpecList (ThinPointer (BasicProvenance Unit))) (blk : BasicBlock)
    (dst src : LocalName) (old_ptr_ty new_ptr_ty : PtrType) (dst_ptr src_ptr thin_ptr : ThinPointer (BasicProvenance Unit)) (dq_src : DFrac)
    (hblk : fr.func.blocks.get fr.next_block = some blk) (hne : (fr.next_stmt == blk.statements.len) = false)
    (hstmt : blk.statements.indexAtM fr.next_stmt = .ret (.Assign (.Local dst) (.UnOp (.Cast (.Transmute (.Ptr new_ptr_ty))) (.Load (.Local src)))))
    (hfdst : fr.func.locals.get dst = some (.Ptr new_ptr_ty)) (hdst : fr.locals.get dst = some dst_ptr)
    (hfsrc : fr.func.locals.get src = some (.Ptr old_ptr_ty)) (hsrc : fr.locals.get src = some src_ptr)
    (hwf_old : (Ty.Ptr old_ptr_ty).Wf T env.prog) (hwf_new : (Ty.Ptr new_ptr_ty).Wf T env.prog)
    (hold_mk : old_ptr_ty.metaKind = .None) (hold_safe : old_ptr_ty.safePointee = none)
    (hnew_mk : new_ptr_ty.metaKind = .None) (hnew_safe : new_ptr_ty.safePointee = none)
    (hnot_vt : ∀ tn, new_ptr_ty ≠ .VTablePtr tn) (hnot_fn : new_ptr_ty ≠ .FnPtr)
    (haddr : SpecInt.inBounds thin_ptr.addr .Unsigned (Target.ptrSize T) = true) :
    ▷ (live_place_pts_uninit T env { ptr := dst_ptr.widen none, aligned := true } (.own 1) (.Ptr new_ptr_ty) ∗
      live_place_pts T env { ptr := src_ptr.widen none, aligned := true } dq_src (.Ptr (thin_ptr.widen none)) (.Ptr old_ptr_ty) ∗
      (live_place_pts T env { ptr := dst_ptr.widen none, aligned := true } (.own 1) (.Ptr (thin_ptr.widen none)) (.Ptr new_ptr_ty) -∗
        live_place_pts T env { ptr := src_ptr.widen none, aligned := true } dq_src (.Ptr (thin_ptr.widen none)) (.Ptr old_ptr_ty) -∗
        cfg_region_wp env TermPost tid exits { stack := callers ++ [{ fr with next_stmt := fr.next_stmt + 1 }], state := .Enabled, unwind_payloads := up })) ⊢
      cfg_region_wp env TermPost tid exits { stack := callers ++ [fr], state := .Enabled, unwind_payloads := up } := by
  refine live_wp_assign_place_uninit env TermPost tid exits callers fr up blk (.Local dst) (.UnOp (.Cast (.Transmute (.Ptr new_ptr_ty))) (.Load (.Local src))) _ hblk hne hstmt ?_
  iintro ⟨Hdst, Hsrc, Hk⟩
  ihave Hpl := wpi_evalPlace_local_pure env TermPost tid callers fr up dst (.Ptr new_ptr_ty) dst_ptr hfdst hdst
  iapply (IrisITree.wpi_wand (Φ := fun res => iprop(⌜res = (({ ptr := dst_ptr.widen none, aligned := true }, .Ptr new_ptr_ty),
    { stack := callers ++ [fr], state := .Enabled, unwind_payloads := up })⌝))) $$ Hpl
  iintro %res %hres; subst hres; dsimp only
  have hno_old : (Ty.Ptr old_ptr_ty).hasNoSafePtrs = true := by simp [Ty.hasNoSafePtrs, hold_safe]
  have hno_new : (Ty.Ptr new_ptr_ty).hasNoSafePtrs = true := by simp [Ty.hasNoSafePtrs, hnew_safe]
  let P0 : IProp GF := iprop(live_place_pts_uninit T env { ptr := dst_ptr.widen none, aligned := true } (.own 1) (.Ptr new_ptr_ty) ∗
    live_place_pts T env { ptr := src_ptr.widen none, aligned := true } dq_src (.Ptr (thin_ptr.widen none)) (.Ptr old_ptr_ty) ∗
    (live_place_pts T env { ptr := dst_ptr.widen none, aligned := true } (.own 1) (.Ptr (thin_ptr.widen none)) (.Ptr new_ptr_ty) -∗
      live_place_pts T env { ptr := src_ptr.widen none, aligned := true } dq_src (.Ptr (thin_ptr.widen none)) (.Ptr old_ptr_ty) -∗
      cfg_region_wp env TermPost tid exits { stack := callers ++ [{ fr with next_stmt := fr.next_stmt + 1 }], state := .Enabled, unwind_payloads := up }))
  iapply (iwp_evalValue_unOp_cast_transmute_rawPtr (threadWP env TermPost) NoErrPost tid { stack := callers ++ [fr], state := .Enabled, unwind_payloads := up } env new_ptr_ty (.Load (.Local src))
    hnew_mk hnew_safe hnot_vt hnot_fn _ P0)
  · iintro ⟨Hdst, Hsrc, Hk⟩
    ihave Hld := iwp_evalValue_load_local_noSafePtrs_live (threadWP env TermPost) NoErrPost tid { stack := callers ++ [fr], state := .Enabled, unwind_payloads := up } env fr src (.Ptr old_ptr_ty)
      src_ptr dq_src (.Ptr (thin_ptr.widen none)) (Thread.curFrame_append_singleton callers fr .Enabled up) hfsrc hsrc hwf_old hno_old $$ Hsrc
    iapply IrisITree.wpi_wand $$ Hld; iintro %res2 ⟨%hres2, Hsrc'⟩; subst hres2; dsimp only
    iexists old_ptr_ty, thin_ptr
    isplitr; { ipureintro; exact ⟨rfl, rfl, hold_mk, haddr⟩ }; isplitr; { ipureintro; exact ⟨rfl, hwide, hwf_new⟩ }; isplitl [Hdst]; { iexact Hdst }
    isplitr
    · unfold val_valid ptr_valid; isplitr; { ipureintro; exact haddr }; isplitr; { ipureintro; rw [hnew_mk]; trivial }
      rw [hnew_safe]; cases new_ptr_ty with | VTablePtr tn => exact absurd rfl (hnot_vt tn) | FnPtr => exact absurd rfl hnot_fn | _ => itrivial
    iintro Hdst'; iexists callers, fr; isplitr; { ipureintro; exact ⟨rfl, rfl⟩ }; iapply Hk $$ Hdst' Hsrc'
  · dsimp only [P0]; iframe Hdst Hsrc Hk

/-- Step `Assign (.Local dst) (.UnOp (.Cast (.Transmute (.Ptr new_ptr_ty))) (.Load (.Local src)))` for wide slice raw pointers (`*const [T] ↔ *mut [U]`). -/
theorem live_wp_assign_transmute_rawSlicePtr_uninit
    {T : Type} [Target T] {hlc : HasLC} {GF : BundledGFunctors} [InvGS_gen hlc GF]
    [BasicMemGS T GF] [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF] (hwide : Target.WidePtrWf T)
    (env : GlobalEnv (BasicMem T)) (TermPost : TerminationInfo → IProp GF) (tid : ThreadId)
    (exits : BbName → Thread (BasicMem T) → IProp GF) (callers : SpecList (StackFrame (BasicMem T)))
    (fr : StackFrame (BasicMem T)) (up : SpecList (ThinPointer (BasicProvenance Unit))) (blk : BasicBlock)
    (dst src : LocalName) (old_ptr_ty new_ptr_ty : PtrType) (dst_ptr src_ptr thin_ptr : ThinPointer (BasicProvenance Unit)) (count : Int) (dq_src : DFrac)
    (hblk : fr.func.blocks.get fr.next_block = some blk) (hne : (fr.next_stmt == blk.statements.len) = false)
    (hstmt : blk.statements.indexAtM fr.next_stmt = .ret (.Assign (.Local dst) (.UnOp (.Cast (.Transmute (.Ptr new_ptr_ty))) (.Load (.Local src)))))
    (hfdst : fr.func.locals.get dst = some (.Ptr new_ptr_ty)) (hdst : fr.locals.get dst = some dst_ptr)
    (hfsrc : fr.func.locals.get src = some (.Ptr old_ptr_ty)) (hsrc : fr.locals.get src = some src_ptr)
    (hwf_old : (Ty.Ptr old_ptr_ty).Wf T env.prog) (hwf_new : (Ty.Ptr new_ptr_ty).Wf T env.prog) (hwf_raw : (Ty.Ptr (.Raw .ElementCount)).Wf T env.prog)
    (hold_mk : old_ptr_ty.metaKind = .ElementCount) (hold_safe : old_ptr_ty.safePointee = none)
    (hnew_mk : new_ptr_ty.metaKind = .ElementCount) (hnew_safe : new_ptr_ty.safePointee = none)
    (haddr : SpecInt.inBounds thin_ptr.addr .Unsigned (Target.ptrSize T) = true) (hcnt : (IntType.usizeTy T).canRepresent count = true) :
    let ptrVal : MrValue := .Ptr (thin_ptr.widen (some (.ElementCount count)))
    ▷ (live_place_pts_uninit T env { ptr := dst_ptr.widen none, aligned := true } (.own 1) (.Ptr new_ptr_ty) ∗
      live_place_pts T env { ptr := src_ptr.widen none, aligned := true } dq_src ptrVal (.Ptr old_ptr_ty) ∗
      (live_place_pts T env { ptr := dst_ptr.widen none, aligned := true } (.own 1) ptrVal (.Ptr new_ptr_ty) -∗
        live_place_pts T env { ptr := src_ptr.widen none, aligned := true } dq_src ptrVal (.Ptr old_ptr_ty) -∗
        cfg_region_wp env TermPost tid exits { stack := callers ++ [{ fr with next_stmt := fr.next_stmt + 1 }], state := .Enabled, unwind_payloads := up })) ⊢
      cfg_region_wp env TermPost tid exits { stack := callers ++ [fr], state := .Enabled, unwind_payloads := up } := by
  intro ptrVal
  refine live_wp_assign_place_uninit env TermPost tid exits callers fr up blk (.Local dst) (.UnOp (.Cast (.Transmute (.Ptr new_ptr_ty))) (.Load (.Local src))) _ hblk hne hstmt ?_
  iintro ⟨Hdst, Hsrc, Hk⟩
  ihave Hpl := wpi_evalPlace_local_pure env TermPost tid callers fr up dst (.Ptr new_ptr_ty) dst_ptr hfdst hdst
  iapply (IrisITree.wpi_wand (Φ := fun res => iprop(⌜res = (({ ptr := dst_ptr.widen none, aligned := true }, .Ptr new_ptr_ty),
    { stack := callers ++ [fr], state := .Enabled, unwind_payloads := up })⌝))) $$ Hpl
  iintro %res %hres; subst hres; dsimp only
  have hno_old : (Ty.Ptr old_ptr_ty).hasNoSafePtrs = true := by simp [Ty.hasNoSafePtrs, hold_safe]
  let P0 : IProp GF := iprop(live_place_pts_uninit T env { ptr := dst_ptr.widen none, aligned := true } (.own 1) (.Ptr new_ptr_ty) ∗
    live_place_pts T env { ptr := src_ptr.widen none, aligned := true } dq_src ptrVal (.Ptr old_ptr_ty) ∗
    (live_place_pts T env { ptr := dst_ptr.widen none, aligned := true } (.own 1) ptrVal (.Ptr new_ptr_ty) -∗
      live_place_pts T env { ptr := src_ptr.widen none, aligned := true } dq_src ptrVal (.Ptr old_ptr_ty) -∗
      cfg_region_wp env TermPost tid exits { stack := callers ++ [{ fr with next_stmt := fr.next_stmt + 1 }], state := .Enabled, unwind_payloads := up }))
  iapply (iwp_evalValue_unOp_cast_transmute_rawSlicePtr hwide (threadWP env TermPost) NoErrPost tid { stack := callers ++ [fr], state := .Enabled, unwind_payloads := up } env new_ptr_ty (.Load (.Local src))
    hwf_raw hnew_mk hnew_safe _ P0)
  · iintro ⟨Hdst, Hsrc, Hk⟩
    ihave Hld := iwp_evalValue_load_local_noSafePtrs_live (threadWP env TermPost) NoErrPost tid { stack := callers ++ [fr], state := .Enabled, unwind_payloads := up } env fr src (.Ptr old_ptr_ty)
      src_ptr dq_src ptrVal (Thread.curFrame_append_singleton callers fr .Enabled up) hfsrc hsrc hwf_old hno_old $$ Hsrc
    iapply IrisITree.wpi_wand $$ Hld; iintro %res2 ⟨%hres2, Hsrc'⟩; subst hres2; dsimp only
    iexists old_ptr_ty, thin_ptr, count
    isplitr; { ipureintro; exact ⟨rfl, rfl, hold_mk, hold_safe, haddr, hcnt⟩ }; isplitr; { ipureintro; exact ⟨rfl, hwide, hwf_new⟩ }; isplitl [Hdst]; { iexact Hdst }
    isplitr
    · unfold val_valid ptr_valid; isplitr; { ipureintro; exact haddr }; isplitr; { ipureintro; rw [hnew_mk]; exact hcnt }
      rw [hnew_safe]; cases new_ptr_ty with | Raw _ => itrivial | Ref _ _ | Box _ => simp [PtrType.safePointee] at hnew_safe | FnPtr | VTablePtr _ => simp [PtrType.metaKind] at hnew_mk
    iintro Hdst'; iexists callers, fr; isplitr; { ipureintro; exact ⟨rfl, rfl⟩ }; iapply Hk $$ Hdst' Hsrc'
  · dsimp only [P0]; iframe Hdst Hsrc Hk

/-- Step `Assign (.Local dst) (.BinOp (.ConstructWidePointer (.Raw .ElementCount)) (.Load (.Local src_ptr)) (.Load (.Local src_len)))`. -/
theorem live_wp_assign_constructWidePointer_rawSlice_uninit
    {T : Type} [Target T] {hlc : HasLC} {GF : BundledGFunctors} [InvGS_gen hlc GF]
    [BasicMemGS T GF] [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF] (hwide : Target.WidePtrWf T)
    (env : GlobalEnv (BasicMem T)) (TermPost : TerminationInfo → IProp GF) (tid : ThreadId)
    (exits : BbName → Thread (BasicMem T) → IProp GF) (callers : SpecList (StackFrame (BasicMem T)))
    (fr : StackFrame (BasicMem T)) (up : SpecList (ThinPointer (BasicProvenance Unit))) (blk : BasicBlock)
    (dst src_p src_len : LocalName) (in_ptr_ty : PtrType) (dst_ptr p_loc_ptr len_loc_ptr thin_ptr : ThinPointer (BasicProvenance Unit))
    (count : Int) (dq_p dq_len : DFrac)
    (hblk : fr.func.blocks.get fr.next_block = some blk) (hne : (fr.next_stmt == blk.statements.len) = false)
    (hstmt : blk.statements.indexAtM fr.next_stmt = .ret (.Assign (.Local dst) (.BinOp (.ConstructWidePointer (.Raw .ElementCount)) (.Load (.Local src_p)) (.Load (.Local src_len)))))
    (hfdst : fr.func.locals.get dst = some (.Ptr (.Raw .ElementCount))) (hdst : fr.locals.get dst = some dst_ptr)
    (hfsp : fr.func.locals.get src_p = some (.Ptr in_ptr_ty)) (hsp : fr.locals.get src_p = some p_loc_ptr)
    (hfsl : fr.func.locals.get src_len = some (.Int (IntType.usizeTy T))) (hsl : fr.locals.get src_len = some len_loc_ptr)
    (hwf_dst : (Ty.Ptr (.Raw .ElementCount)).Wf T env.prog) (hwf_in : (Ty.Ptr in_ptr_ty).Wf T env.prog) (hwf_usize : (Ty.Int (IntType.usizeTy T)).Wf T env.prog)
    (hno_in : in_ptr_ty.safePointee = none) (haddr : SpecInt.inBounds thin_ptr.addr .Unsigned (Target.ptrSize T) = true) (hcnt : (IntType.usizeTy T).canRepresent count = true) :
    let outVal : MrValue := .Ptr (thin_ptr.widen (some (.ElementCount count)))
    ▷ (live_place_pts_uninit T env { ptr := dst_ptr.widen none, aligned := true } (.own 1) (.Ptr (.Raw .ElementCount)) ∗
      live_place_pts T env { ptr := p_loc_ptr.widen none, aligned := true } dq_p (.Ptr (thin_ptr.widen none)) (.Ptr in_ptr_ty) ∗
      live_place_pts T env { ptr := len_loc_ptr.widen none, aligned := true } dq_len (.Int count) (.Int (IntType.usizeTy T)) ∗
      (live_place_pts T env { ptr := dst_ptr.widen none, aligned := true } (.own 1) outVal (.Ptr (.Raw .ElementCount)) -∗
        live_place_pts T env { ptr := p_loc_ptr.widen none, aligned := true } dq_p (.Ptr (thin_ptr.widen none)) (.Ptr in_ptr_ty) -∗
        live_place_pts T env { ptr := len_loc_ptr.widen none, aligned := true } dq_len (.Int count) (.Int (IntType.usizeTy T)) -∗
        cfg_region_wp env TermPost tid exits { stack := callers ++ [{ fr with next_stmt := fr.next_stmt + 1 }], state := .Enabled, unwind_payloads := up })) ⊢
      cfg_region_wp env TermPost tid exits { stack := callers ++ [fr], state := .Enabled, unwind_payloads := up } := by
  intro outVal
  refine live_wp_assign_place_uninit env TermPost tid exits callers fr up blk (.Local dst) (.BinOp (.ConstructWidePointer (.Raw .ElementCount)) (.Load (.Local src_p)) (.Load (.Local src_len))) _ hblk hne hstmt ?_
  iintro ⟨Hdst, Hp, Hlen, Hk⟩
  ihave Hpl := wpi_evalPlace_local_pure env TermPost tid callers fr up dst (.Ptr (.Raw .ElementCount)) dst_ptr hfdst hdst
  iapply (IrisITree.wpi_wand (Φ := fun res => iprop(⌜res = (({ ptr := dst_ptr.widen none, aligned := true }, .Ptr (.Raw .ElementCount)),
    { stack := callers ++ [fr], state := .Enabled, unwind_payloads := up })⌝))) $$ Hpl
  iintro %res %hres; subst hres; dsimp only
  have hno_in' : (Ty.Ptr in_ptr_ty).hasNoSafePtrs = true := by simp [Ty.hasNoSafePtrs, hno_in]
  have hno_u : (Ty.Int (IntType.usizeTy T)).hasNoSafePtrs = true := by simp [Ty.hasNoSafePtrs]
  let P0 : IProp GF := iprop(live_place_pts_uninit T env { ptr := dst_ptr.widen none, aligned := true } (.own 1) (.Ptr (.Raw .ElementCount)) ∗
    live_place_pts T env { ptr := p_loc_ptr.widen none, aligned := true } dq_p (.Ptr (thin_ptr.widen none)) (.Ptr in_ptr_ty) ∗
    live_place_pts T env { ptr := len_loc_ptr.widen none, aligned := true } dq_len (.Int count) (.Int (IntType.usizeTy T)) ∗
    (live_place_pts T env { ptr := dst_ptr.widen none, aligned := true } (.own 1) outVal (.Ptr (.Raw .ElementCount)) -∗
      live_place_pts T env { ptr := p_loc_ptr.widen none, aligned := true } dq_p (.Ptr (thin_ptr.widen none)) (.Ptr in_ptr_ty) -∗
      live_place_pts T env { ptr := len_loc_ptr.widen none, aligned := true } dq_len (.Int count) (.Int (IntType.usizeTy T)) -∗
      cfg_region_wp env TermPost tid exits { stack := callers ++ [{ fr with next_stmt := fr.next_stmt + 1 }], state := .Enabled, unwind_payloads := up }))
  iapply (iwp_evalValue_constructWidePointer_slice_raw (threadWP env TermPost) NoErrPost tid { stack := callers ++ [fr], state := .Enabled, unwind_payloads := up } env (.Raw .ElementCount)
    (.Load (.Local src_p)) (.Load (.Local src_len)) rfl rfl _ P0)
  · iintro ⟨Hdst, Hp, Hlen, Hk⟩
    ihave Hldp := iwp_evalValue_load_local_noSafePtrs_live (threadWP env TermPost) NoErrPost tid { stack := callers ++ [fr], state := .Enabled, unwind_payloads := up } env fr src_p (.Ptr in_ptr_ty)
      p_loc_ptr dq_p (.Ptr (thin_ptr.widen none)) (Thread.curFrame_append_singleton callers fr .Enabled up) hfsp hsp hwf_in hno_in' $$ Hp
    iapply IrisITree.wpi_wand $$ Hldp; iintro %res1 ⟨%hres1, Hp'⟩; subst hres1; dsimp only
    ihave Hldl := iwp_evalValue_load_local_noSafePtrs_live (threadWP env TermPost) NoErrPost tid { stack := callers ++ [fr], state := .Enabled, unwind_payloads := up } env fr src_len (.Int (IntType.usizeTy T))
      len_loc_ptr dq_len (.Int count) (Thread.curFrame_append_singleton callers fr .Enabled up) hfsl hsl hwf_usize hno_u $$ Hlen
    iapply IrisITree.wpi_wand $$ Hldl; iintro %res2 ⟨%hres2, Hlen'⟩; subst hres2; dsimp only
    iexists thin_ptr, count
    isplitr; { ipureintro; exact ⟨rfl, rfl, haddr, hcnt⟩ }; isplitr; { ipureintro; exact ⟨rfl, hwide, hwf_dst⟩ }; isplitl [Hdst]; { iexact Hdst }
    isplitr; { unfold val_valid ptr_valid; isplitr; { ipureintro; exact haddr }; isplitr; { ipureintro; exact hcnt }; dsimp only [PtrType.safePointee]; itrivial }
    iintro Hdst'; iexists callers, fr; isplitr; { ipureintro; exact ⟨rfl, rfl⟩ }; iapply Hk $$ Hdst' Hp' Hlen'
  · dsimp only [P0]; iframe Hdst Hp Hlen Hk

/-- Step `Assign (.Local dst) (.UnOp .GetMetadata (.Load (.Local src)))` into uninitialized `dst : usize`. -/
theorem live_wp_assign_getMetadata_local_uninit
    {T : Type} [Target T] {hlc : HasLC} {GF : BundledGFunctors} [InvGS_gen hlc GF]
    [BasicMemGS T GF] [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF] (hwide : Target.WidePtrWf T)
    (env : GlobalEnv (BasicMem T)) (TermPost : TerminationInfo → IProp GF) (tid : ThreadId)
    (exits : BbName → Thread (BasicMem T) → IProp GF) (callers : SpecList (StackFrame (BasicMem T)))
    (fr : StackFrame (BasicMem T)) (up : SpecList (ThinPointer (BasicProvenance Unit))) (blk : BasicBlock)
    (dst src : LocalName) (ptr_ty : PtrType) (dst_ptr src_ptr : ThinPointer (BasicProvenance Unit))
    (ptr : Pointer (BasicProvenance Unit)) (count : Int) (dq_src : DFrac) (D : IProp GF)
    (hblk : fr.func.blocks.get fr.next_block = some blk) (hne : (fr.next_stmt == blk.statements.len) = false)
    (hstmt : blk.statements.indexAtM fr.next_stmt = .ret (.Assign (.Local dst) (.UnOp .GetMetadata (.Load (.Local src)))))
    (hfdst : fr.func.locals.get dst = some (.Int (IntType.usizeTy T))) (hdst : fr.locals.get dst = some dst_ptr)
    (hfsrc : fr.func.locals.get src = some (.Ptr ptr_ty)) (hsrc : fr.locals.get src = some src_ptr)
    (hwf_usize : (Ty.Int (IntType.usizeTy T)).Wf T env.prog) (hwf_src : (Ty.Ptr ptr_ty).Wf T env.prog)
    (hmk : ptr_ty.metaKind = .ElementCount) (hmeta : ptr.metadata = some (.ElementCount count)) (hrep : (IntType.usizeTy T).canRepresent count = true)
    (hd : D ⊢ WPi embedLangStep tid (ExceptT.run (env.checkValueDerefLang (.Ptr ptr) (.Ptr ptr_ty))) @> langH T (threadWP env TermPost) NoErrPost; ⊤{{ _u, D }}) :
    ▷ (live_place_pts_uninit T env { ptr := dst_ptr.widen none, aligned := true } (.own 1) (.Int (IntType.usizeTy T)) ∗
      live_place_pts T env { ptr := src_ptr.widen none, aligned := true } dq_src (.Ptr ptr) (.Ptr ptr_ty) ∗ D ∗
      (live_place_pts T env { ptr := dst_ptr.widen none, aligned := true } (.own 1) (.Int count) (.Int (IntType.usizeTy T)) -∗
        live_place_pts T env { ptr := src_ptr.widen none, aligned := true } dq_src (.Ptr ptr) (.Ptr ptr_ty) -∗ D -∗
        cfg_region_wp env TermPost tid exits { stack := callers ++ [{ fr with next_stmt := fr.next_stmt + 1 }], state := .Enabled, unwind_payloads := up })) ⊢
      cfg_region_wp env TermPost tid exits { stack := callers ++ [fr], state := .Enabled, unwind_payloads := up } := by
  refine live_wp_assign_place_uninit env TermPost tid exits callers fr up blk (.Local dst) (.UnOp .GetMetadata (.Load (.Local src))) _ hblk hne hstmt ?_
  iintro ⟨Hdst, Hsrc, HD, Hk⟩
  ihave Hpl := wpi_evalPlace_local_pure env TermPost tid callers fr up dst (.Int (IntType.usizeTy T)) dst_ptr hfdst hdst
  iapply (IrisITree.wpi_wand (Φ := fun res => iprop(⌜res = (({ ptr := dst_ptr.widen none, aligned := true }, .Int (IntType.usizeTy T)),
    { stack := callers ++ [fr], state := .Enabled, unwind_payloads := up })⌝))) $$ Hpl
  iintro %res %hres; subst hres; dsimp only
  let P0 : IProp GF := iprop(live_place_pts_uninit T env { ptr := dst_ptr.widen none, aligned := true } (.own 1) (.Int (IntType.usizeTy T)) ∗
    live_place_pts T env { ptr := src_ptr.widen none, aligned := true } dq_src (.Ptr ptr) (.Ptr ptr_ty) ∗ D ∗
    (live_place_pts T env { ptr := dst_ptr.widen none, aligned := true } (.own 1) (.Int count) (.Int (IntType.usizeTy T)) -∗
      live_place_pts T env { ptr := src_ptr.widen none, aligned := true } dq_src (.Ptr ptr) (.Ptr ptr_ty) -∗ D -∗
      cfg_region_wp env TermPost tid exits { stack := callers ++ [{ fr with next_stmt := fr.next_stmt + 1 }], state := .Enabled, unwind_payloads := up }))
  iapply (iwp_evalValue_unOp_getMetadata (threadWP env TermPost) NoErrPost tid { stack := callers ++ [fr], state := .Enabled, unwind_payloads := up } env (.Load (.Local src)) _ P0)
  · iintro ⟨Hdst, Hsrc, HD, Hk⟩
    ihave Hld := iwp_evalValue_load_local_live (threadWP env TermPost) NoErrPost tid { stack := callers ++ [fr], state := .Enabled, unwind_payloads := up } env fr src (.Ptr ptr_ty)
      src_ptr dq_src (.Ptr ptr) D (Thread.curFrame_append_singleton callers fr .Enabled up) hfsrc hsrc hwf_src hd $$ [Hsrc HD]
    · iframe Hsrc HD
    iapply IrisITree.wpi_wand $$ Hld; iintro %res2 ⟨%hres2, Hsrc', HD'⟩; subst hres2; dsimp only
    iexists ptr, ptr_ty, count
    isplitr; { ipureintro; exact ⟨rfl, rfl, hmk, hmeta, hrep⟩ }; isplitr; { ipureintro; exact ⟨rfl, hwide, hwf_usize⟩ }
    isplitl [Hdst]; { iexact Hdst }; isplitr; { unfold val_valid; ipureintro; exact hrep }
    iintro Hdst'; iexists callers, fr; isplitr; { ipureintro; exact ⟨rfl, rfl⟩ }; iapply Hk $$ Hdst' Hsrc' HD'
  · dsimp only [P0]; iframe Hdst Hsrc HD Hk

/-- General `Terminator.Switch (.Load (.Local scrut)) cases defaultBb` over any integer type `it`. -/
theorem live_wp_switch_int
    {T : Type} [Target T] {hlc : HasLC} {GF : BundledGFunctors} [InvGS_gen hlc GF]
    [BasicMemGS T GF] [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF]
    (env : GlobalEnv (BasicMem T)) (TermPost : TerminationInfo → IProp GF) (tid : ThreadId)
    (exits : BbName → Thread (BasicMem T) → IProp GF) (callers : SpecList (StackFrame (BasicMem T)))
    (fr : StackFrame (BasicMem T)) (up : SpecList (ThinPointer (BasicProvenance Unit))) (blk : BasicBlock)
    (scrut : LocalName) (it : IntType) (scrut_ptr : ThinPointer (BasicProvenance Unit))
    (cases : SpecMap Int BbName) (defaultBb : BbName) (dq : DFrac) (c : Int) (R : IProp GF)
    (hblk : fr.func.blocks.get fr.next_block = some blk) (heq : (fr.next_stmt == blk.statements.len) = true)
    (hterm : blk.terminator = .Switch (.Load (.Local scrut)) cases defaultBb)
    (hfty : fr.func.locals.get scrut = some (.Int it)) (hloc : fr.locals.get scrut = some scrut_ptr) (hwf : (Ty.Int it).Wf T env.prog) :
    ▷ (live_place_pts T env { ptr := scrut_ptr.widen none, aligned := true } dq (.Int c) (.Int it) ∗ R ∗
      (live_place_pts T env { ptr := scrut_ptr.widen none, aligned := true } dq (.Int c) (.Int it) -∗
        R -∗ cfg_region_wp env TermPost tid exits { stack := callers ++ [fr.jumpToBlock ((cases.get c).getD defaultBb)], state := .Enabled, unwind_payloads := up })) ⊢
      cfg_region_wp env TermPost tid exits { stack := callers ++ [fr], state := .Enabled, unwind_payloads := up } := by
  refine cfg_region_wp_switch env TermPost tid exits callers fr up blk (.Load (.Local scrut)) cases defaultBb hblk heq hterm _ ?_
  iintro ⟨Hs, HR, Hk⟩
  ihave Hld := iwp_evalValue_load_local_noSafePtrs_live (threadWP env TermPost) NoErrPost tid { stack := callers ++ [fr], state := .Enabled, unwind_payloads := up } env fr scrut (.Int it)
    scrut_ptr dq (.Int c) (Thread.curFrame_append_singleton callers fr .Enabled up) hfty hloc hwf (by simp [Ty.hasNoSafePtrs]) $$ Hs
  iapply IrisITree.wpi_wand $$ Hld; iintro %res ⟨%hres, Hs'⟩; subst hres
  let th2 : Thread (BasicMem T) := { stack := callers ++ [fr.jumpToBlock ((cases.get c).getD defaultBb)], state := .Enabled, unwind_payloads := up }
  iexists c, th2; isplitr; { ipureintro; exact ⟨rfl, Thread.jumpToBlock_append_singleton callers fr .Enabled up ((cases.get c).getD defaultBb), rfl⟩ }; iapply Hk $$ Hs' HR

private theorem unitTy_layout?_here (T : Type) [Target T] : unitTy.layout? T = some (.Sized Size.ZERO Align.ONE) := rfl
private theorem align_one_isAligned (a : Int) : Align.ONE.isAligned a = true := by
  have h1 : Align.ONE.bytes = 1 := rfl; unfold Align.isAligned; rw [h1]; have h2 : a.emod 1 = 0 := Int.emod_one a; rw [h2]; rfl

private theorem hevp_deref_global_zst {T : Type} [Target T] {hlc : HasLC} {GF : BundledGFunctors} [InvGS_gen hlc GF]
    [BasicMemGS T GF] [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF]
    (env : GlobalEnv (BasicMem T)) (TermPost : TerminationInfo → IProp GF) (tid : ThreadId) (th : Thread (BasicMem T))
    (gName : GlobalName) (gPtr : ThinPointer (BasicProvenance Unit)) (hgetG : env.global_ptrs.get gName = some gPtr) (hinbG : SpecInt.inBounds gPtr.addr .Unsigned (Target.ptrSize T) = true) :
    (emp : IProp GF) ⊢ WPi embedLangStep tid (ExceptT.run (th.evalPlaceLang env (.Deref (.Constant (.GlobalPointer { name := gName, offset := Size.ZERO }) cacheRawPtrTy) unitTy))) @>
      langH T (threadWP env TermPost) NoErrPost; ⊤{{ res, iprop(⌜res = ((cachePlace gPtr, unitTy), th)⌝) }} := by
  have hty_lay : unitTy.layout T = .ret (.Sized Size.ZERO Align.ONE) := Ty.layout_eq_ret_of_layout? T unitTy (.Sized Size.ZERO Align.ONE) (unitTy_layout?_here T)
  have hal_g : env.computeAlign (.Sized Size.ZERO Align.ONE) (gPtr.widen none).metadata = .ret Align.ONE := rfl
  have halign_g : Align.ONE.isAligned gPtr.addr = true := align_one_isAligned gPtr.addr
  have hinb_off : SpecInt.inBounds (gPtr.addr + (Relocation.mk gName Size.ZERO).offset.bytes) .Unsigned (Target.ptrSize T) = true := by simpa [Size.bytes, Size.ZERO] using hinbG
  have heq_p : (ThinPointer.mk (gPtr.addr + (Relocation.mk gName Size.ZERO).offset.bytes) gPtr.provenance : ThinPointer (BasicProvenance Unit)) = gPtr := by
    rcases gPtr with ⟨a, p⟩; change ThinPointer.mk (a + Size.ZERO.bytes) p = ⟨a, p⟩; simp [Size.bytes, Size.ZERO]
  have hplace_eq : ({ ptr := { thin_pointer := gPtr, metadata := none }, aligned := true } : MrPlace) = cachePlace gPtr := by simp [cachePlace, ThinPointer.widen]
  iapply (iwp_evalPlace_deref_raw (threadWP env TermPost) NoErrPost tid th env (.Constant (.GlobalPointer { name := gName, offset := Size.ZERO }) cacheRawPtrTy) unitTy); iintro _
  iapply IrisITree.wpi_wand
  · iapply (iwp_evalValue_constant_globalPointer (threadWP env TermPost) NoErrPost tid (Ms := ⊤) th env { name := gName, offset := Size.ZERO } cacheRawPtrTy gPtr hgetG hinb_off); itrivial
  iintro %res %hres; subst hres; dsimp only; rw [heq_p]; iexists gPtr.widen none, .Raw .None, .Sized Size.ZERO Align.ONE, Align.ONE
  isplitr; { ipureintro; exact ⟨rfl, rfl, rfl, hty_lay, hal_g⟩ }; simp only [ThinPointer.widen, halign_g]; ipureintro; exact congrArg (fun p => ((p, unitTy), th)) hplace_eq

/-- Step `Assign (.Deref (.Constant (.GlobalPointer { name := g, offset := 0 }) ptrTy) unitTy) (.Tuple [] unitTy)`. -/
theorem live_wp_assign_zst_global_unit
    {T : Type} [Target T] {hlc : HasLC} {GF : BundledGFunctors} [InvGS_gen hlc GF]
    [BasicMemGS T GF] [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF] (hwide : Target.WidePtrWf T)
    (env : GlobalEnv (BasicMem T)) (TermPost : TerminationInfo → IProp GF) (tid : ThreadId)
    (exits : BbName → Thread (BasicMem T) → IProp GF) (callers : SpecList (StackFrame (BasicMem T)))
    (fr : StackFrame (BasicMem T)) (up : SpecList (ThinPointer (BasicProvenance Unit))) (blk : BasicBlock)
    (gName : GlobalName) (rawTy : Ty) (gPtr : ThinPointer (BasicProvenance Unit))
    (hblk : fr.func.blocks.get fr.next_block = some blk) (hne : (fr.next_stmt == blk.statements.len) = false)
    (hstmt : blk.statements.indexAtM fr.next_stmt = .ret (.Assign (.Deref (.Constant (.GlobalPointer { name := gName, offset := Size.ZERO }) rawTy) unitTy) (.Tuple [] unitTy)))
    (hraw : rawTy = cacheRawPtrTy) (hgetG : env.global_ptrs.get gName = some gPtr)
    (hinbG : SpecInt.inBounds gPtr.addr .Unsigned (Target.ptrSize T) = true) (hwf_unit : unitTy.Wf T env.prog) :
    ▷ (live_place_pts_uninit T env (cachePlace gPtr) (.own 1) unitTy ∗
      (live_place_pts T env (cachePlace gPtr) (.own 1) unitValue unitTy -∗ cfg_region_wp env TermPost tid exits { stack := callers ++ [{ fr with next_stmt := fr.next_stmt + 1 }], state := .Enabled, unwind_payloads := up })) ⊢
      cfg_region_wp env TermPost tid exits { stack := callers ++ [fr], state := .Enabled, unwind_payloads := up } := by
  subst hraw
  refine live_wp_assign_place_uninit env TermPost tid exits callers fr up blk (.Deref (.Constant (.GlobalPointer { name := gName, offset := Size.ZERO }) cacheRawPtrTy) unitTy) (.Tuple [] unitTy) _ hblk hne hstmt ?_
  iintro ⟨Hdst, Hk⟩; let th : Thread (BasicMem T) := { stack := callers ++ [fr], state := .Enabled, unwind_payloads := up }
  iapply IrisITree.wpi_wand; · iapply (hevp_deref_global_zst env TermPost tid th gName gPtr hgetG hinbG); itrivial
  iintro %res1 %hres1; subst hres1; dsimp only
  iapply IrisITree.wpi_wand
  · iapply (iwp_evalValue_tuple (threadWP env TermPost) NoErrPost tid (Ms := ⊤) th env [] unitTy (fun res => iprop(⌜res = ((unitValue, unitTy), th)⌝)) emp)
    · iintro _; rw [evalValueListLang_nil, embedLangStep_pure]; iapply wpi_pure; ipureintro; rfl
    · itrivial
  iintro %res2 %hres2; subst hres2; dsimp only
  isplitr; { ipureintro; exact ⟨rfl, hwide, hwf_unit⟩ }; isplitl [Hdst]; { iexact Hdst }
  isplitr; { unfold val_valid unitValue unitTy; isplitr; { ipureintro; rfl }; unfold tuple_fields_valid; itrivial }
  iintro Hpts; iexists callers, fr; isplitr; { ipureintro; exact ⟨rfl, rfl⟩ }; iapply Hk $$ Hpts

/-- Step `Assign (.Local dst) (.AddrOf (.Deref (.Constant (.GlobalPointer g) rawTy) unitTy) (.Ptr (.Ref .Immutable pointee)))`. -/
theorem live_wp_assign_addrOf_zst_global_shr_uninit
    {T : Type} [Target T] {hlc : HasLC} {GF : BundledGFunctors} [InvGS_gen hlc GF]
    [BasicMemGS T GF] [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF] (hwide : Target.WidePtrWf T)
    (env : GlobalEnv (BasicMem T)) (TermPost : TerminationInfo → IProp GF) (tid : ThreadId)
    (exits : BbName → Thread (BasicMem T) → IProp GF) (callers : SpecList (StackFrame (BasicMem T)))
    (fr : StackFrame (BasicMem T)) (up : SpecList (ThinPointer (BasicProvenance Unit))) (blk : BasicBlock)
    (dst : LocalName) (gName : GlobalName) (rawTy : Ty) (pointee : PointeeInfo) (dst_ptr gPtr : ThinPointer (BasicProvenance Unit))
    (hblk : fr.func.blocks.get fr.next_block = some blk) (hne : (fr.next_stmt == blk.statements.len) = false)
    (hstmt : blk.statements.indexAtM fr.next_stmt = .ret (.Assign (.Local dst) (.AddrOf (.Deref (.Constant (.GlobalPointer { name := gName, offset := Size.ZERO }) rawTy) unitTy) (.Ref .Immutable pointee))))
    (hfdst : fr.func.locals.get dst = some (.Ptr (.Ref .Immutable pointee))) (hdst : fr.locals.get dst = some dst_ptr)
    (hraw : rawTy = cacheRawPtrTy) (hgetG : env.global_ptrs.get gName = some gPtr)
    (hinbG : SpecInt.inBounds gPtr.addr .Unsigned (Target.ptrSize T) = true) (hgnz : gPtr.addr ≠ 0)
    (hlay_pt : pointee.layout = .Sized Size.ZERO Align.ONE) (hinh_pt : pointee.inhabited = true) (hwf_ref : (Ty.Ptr (.Ref .Immutable pointee)).Wf T env.prog) :
    ▷ (live_place_pts_uninit T env { ptr := dst_ptr.widen none, aligned := true } (.own 1) (.Ptr (.Ref .Immutable pointee)) ∗
      live_place_pts T env (cachePlace gPtr) .discard unitValue unitTy ∗ live_place_inbounds T (cachePlace gPtr) Size.ZERO ∗
      (live_place_pts T env { ptr := dst_ptr.widen none, aligned := true } (.own 1) (.Ptr (gPtr.widen none)) (.Ptr (.Ref .Immutable pointee)) -∗
        cfg_region_wp env TermPost tid exits { stack := callers ++ [{ fr with next_stmt := fr.next_stmt + 1 }], state := .Enabled, unwind_payloads := up })) ⊢
      cfg_region_wp env TermPost tid exits { stack := callers ++ [fr], state := .Enabled, unwind_payloads := up } := by
  subst hraw
  refine live_wp_assign_place_uninit env TermPost tid exits callers fr up blk (.Local dst) (.AddrOf (.Deref (.Constant (.GlobalPointer { name := gName, offset := Size.ZERO }) cacheRawPtrTy) unitTy) (.Ref .Immutable pointee)) _ hblk hne hstmt ?_
  iintro ⟨Hdst, #Hgpts, #Hinb, Hk⟩
  ihave Hpl := wpi_evalPlace_local_pure env TermPost tid callers fr up dst (.Ptr (.Ref .Immutable pointee)) dst_ptr hfdst hdst
  iapply (IrisITree.wpi_wand (Φ := fun res => iprop(⌜res = (({ ptr := dst_ptr.widen none, aligned := true }, .Ptr (.Ref .Immutable pointee)), { stack := callers ++ [fr], state := .Enabled, unwind_payloads := up })⌝))) $$ Hpl
  iintro %res %hres; subst hres; dsimp only
  let th : Thread (BasicMem T) := { stack := callers ++ [fr], state := .Enabled, unwind_payloads := up }
  have halign_g : Align.ONE.isAligned gPtr.addr = true := align_one_isAligned gPtr.addr
  have hsz_pt : env.computeSize pointee.layout (gPtr.widen none).metadata = .ret Size.ZERO := by unfold GlobalEnv.computeSize; rw [hlay_pt]; rfl
  have hpv : (emp : IProp GF) ⊢ ptr_valid T env (gPtr.widen none) (.Ref .Immutable pointee) := by
    iintro _; unfold ptr_valid; isplitr; { ipureintro; exact hinbG }; isplitr; { ipureintro; dsimp only [PtrType.metaKind]; rw [hlay_pt]; trivial }
    simp only [PtrType.safePointee]; iexists Size.ZERO, Align.ONE; ipureintro; refine ⟨hsz_pt, ?_, ?_, hgnz, halign_g, hinh_pt⟩
    · unfold GlobalEnv.computeAlign; rw [hlay_pt]; rfl
    · have hpos : 0 < (Target.ptrSize T).raw := specInt_inBounds_pos_raw hinbG
      have hnz : (Target.ptrSize T).isZero = false := by simp [Size.isZero]; omega
      have hpos2 : (0 : Int) < (2 : Int) ^ ((Target.ptrSize T).raw * 8 - 1) := Int.pow_pos (by omega)
      have h0m : (Int.ofNat 0).emod (Int.ofNat (2 ^ ((Target.ptrSize T).raw * 8))) = Int.ofNat 0 := rfl
      unfold SpecInt.inBounds SpecInt.bringInBounds Size.ZERO Size.bytes; simp only [hnz, Bool.not_false, Bool.false_eq_true, ↓reduceIte, Bool.true_and, beq_iff_eq]
      rw [h0m]; change Int.ofNat 0 = if (2 : Int) ^ ((Target.ptrSize T).raw * 8 - 1) ≤ (0 : Int) then _ else 0; simp only [Int.not_le.mpr hpos2, ↓reduceIte]; rfl
  have hplace_eq : ({ ptr := gPtr.widen none, aligned := true } : MrPlace) = cachePlace gPtr := by simp [cachePlace, ThinPointer.widen]
  let Q0 : IProp GF := iprop(live_place_pts T env (cachePlace gPtr) .discard unitValue unitTy ∗ live_place_inbounds T (cachePlace gPtr) Size.ZERO)
  let P0 : IProp GF := iprop(live_place_pts_uninit T env { ptr := dst_ptr.widen none, aligned := true } (.own 1) (.Ptr (.Ref .Immutable pointee)) ∗ Q0 ∗
    (live_place_pts T env { ptr := dst_ptr.widen none, aligned := true } (.own 1) (.Ptr (gPtr.widen none)) (.Ptr (.Ref .Immutable pointee)) -∗
      cfg_region_wp env TermPost tid exits { stack := callers ++ [{ fr with next_stmt := fr.next_stmt + 1 }], state := .Enabled, unwind_payloads := up }))
  iapply (iwp_evalValue_addrOf (threadWP env TermPost) NoErrPost tid (Ms := ⊤) th env (.Deref (.Constant (.GlobalPointer { name := gName, offset := Size.ZERO }) cacheRawPtrTy) unitTy) (.Ref .Immutable pointee) _ P0)
  · iintro ⟨Hdst, ⟨#Hgpts', #Hinb'⟩, Hk⟩
    iapply IrisITree.wpi_wand; · iapply (hevp_deref_global_zst env TermPost tid th gName gPtr hgetG hinbG); itrivial
    iintro %res1 %hres1; subst hres1; dsimp only; iexists callers, fr, Q0
    isplitr; { ipureintro; refine ⟨rfl, ?_⟩; dsimp only [Q0]; rw [← hplace_eq]; exact live_checkPtrDeref_ptr_sized (threadWP env TermPost) NoErrPost tid env { ptr := gPtr.widen none, aligned := true } .discard unitValue unitTy (.Ref .Immutable pointee) pointee Size.ZERO Align.ONE rfl hsz_pt (unitTy_layout?_here T) }
    isplitr; { iapply hpv; itrivial }; isplitl []; { isplitr; { iexact Hgpts' }; iexact Hinb' }
    iintro ⟨Hpv, _⟩; isplitr; { ipureintro; exact ⟨rfl, hwide, hwf_ref⟩ }; isplitl [Hdst]; { iexact Hdst }; isplitl [Hpv]; { iapply live_val_valid_ptr $$ Hpv }
    iintro Hdst'; iexists callers, fr; isplitr; { ipureintro; exact ⟨rfl, rfl⟩ }; iapply Hk $$ Hdst'
  · dsimp only [P0, Q0]; isplitl [Hdst]; { iexact Hdst }; isplitr; { isplitr; { iexact Hgpts }; iexact Hinb }; iexact Hk

end CoreHelpers

/-! ## Section 2: Multi-Cache `PromotedCache` Combinators -/

section PromotedCacheCombinators

/-- Multi-cache `live_fn_spec` for `SizedTypeProperties::LAYOUT` outer cache wrapper. -/
theorem live_fn_spec_sizedTypePropertiesLayout_outer
    {T : Type} [Target T] (hwide : Target.WidePtrWf T) {hlc : HasLC} {GF : BundledGFunctors}
    [InvGS_gen hlc GF] [BasicMemGS T GF] [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF]
    (env : GlobalEnv (BasicMem T)) (TermPost : TerminationInfo → IProp GF) (N : Namespace) (func : Function) (lockName : GlobalName)
    (caches : List (PromotedCacheEntry GF)) (entry : PromotedCacheEntry GF) (innerFnName : FnName) (innerFn : Function)
    (retLocal flagTmpLoc unitTmpLoc : LocalName) (postStartBb unlockBb : BbName)
    (hwf : PromotedCacheOuterWf func lockName entry.flagName entry.retBufName entry.retTy retLocal flagTmpLoc unitTmpLoc (cacheBb 6) postStartBb unlockBb [entry.flagName])
    (hmem : entry ∈ caches)
    (hbb6 : func.blocks.get (cacheBb 6) = some ⟨[], .Intrinsic .AtomicLoad [cachePtrExpr entry.flagName] (.Local flagTmpLoc) (some (cacheBb 7)), .Regular⟩)
    (hbb7 : func.blocks.get (cacheBb 7) = some ⟨[], .Switch (.Load (.Local flagTmpLoc)) (SpecMap.empty.insert 0 (cacheBb 8)).2 postStartBb, .Regular⟩)
    (hbb8 : func.blocks.get (cacheBb 8) = some ⟨[], .Call (.Constant (.FnPointer innerFnName) (.Ptr .FnPtr)) func.calling_convention [] (.Local retLocal) (some postStartBb) none, .Regular⟩)
    (hret_wf : entry.retTy.Wf T env.prog) (hu8_wf : (Ty.Int cacheU8IntTy).Wf T env.prog) (hunit_wf : unitTy.Wf T env.prog)
    (hLocalsValid : func.localsValidSize T = true) (hmax1 : ¬ (Size.fromBytesConst 1 > Target.maxAtomicSize T)) (hnoSafe : entry.retTy.hasNoSafePtrs = true)
    (innerFnPtr : ThinPointer (BasicProvenance Unit)) (hInnerPtr : env.fn_ptrs.get innerFnName = some innerFnPtr)
    (hInnerFrom : (env.fnFromPtr (.Ptr (innerFnPtr.widen none))).run = .ret (.ok innerFn))
    (hInnerWf : Function.Wf T innerFn env.prog) (hInnerLocalsValid : innerFn.localsValidSize T = true) (hInnerConv : func.calling_convention = innerFn.calling_convention)
    (hInnerRet : innerFn.locals.get innerFn.ret = some entry.retTy) (hAbi : checkAbiCompatibility entry.retTy entry.retTy = .ret true) (hInnerArgs : innerFn.args = []) :
    staticInitLockInv T N env lockName caches ∗
      live_fn_spec env TermPost innerFn (fun args => iprop(⌜args = []⌝ ∗ cacheEntryLockTok T env entry 0))
        (fun ret_val => iprop(entry.P ret_val ∗ ∃ fPub : Int, ⌜fPub = 1 ∨ fPub = 2⌝ ∗ cacheEntryLockTok T env entry fPub)) ⊢
      live_fn_spec env TermPost func (fun args => iprop(⌜args = []⌝)) entry.P := by
  iintro ⟨#Hinv, #Hinner⟩
  iapply (live_fn_spec_promotedCacheOuter_noDeps hwide env TermPost N func lockName caches entry innerFnName innerFn retLocal flagTmpLoc unitTmpLoc postStartBb unlockBb
    hwf hmem hbb6 hbb7 hbb8 hret_wf hu8_wf hunit_wf hLocalsValid hmax1 innerFnPtr hInnerPtr hInnerFrom hInnerWf hInnerLocalsValid hInnerConv hInnerRet hAbi hInnerArgs)
  isplitr; { iexact Hinv }; isplitr; { iapply (cacheCheckDerefProp_of_noSafePtrs env TermPost entry.retTy entry.P hnoSafe) }; iexact Hinner

/-- Multi-cache `live_fn_spec` for `SizedTypeProperties::LAYOUT` inner initializer calling `fromSizeAlignFn(szVal, alVal)`. -/
theorem live_fn_spec_sizedTypePropertiesLayout_inner
    {T : Type} [Target T] (hwide : Target.WidePtrWf T) {hlc : HasLC} {GF : BundledGFunctors}
    [InvGS_gen hlc GF] [BasicMemGS T GF] [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF]
    (env : GlobalEnv (BasicMem T)) (TermPost : TerminationInfo → IProp GF) (N : Namespace) (func : Function) (lockName : GlobalName)
    (caches : List (PromotedCacheEntry GF)) (entry : PromotedCacheEntry GF) (retLocal flagTmpLoc unitTmpLoc : LocalName)
    (entryBb checkBb goBb storeRetBb doneRetBb cachedBb innerStartBb afterCallBb postCallBb : BbName) (uwBb : Option BbName)
    (fromSizeAlignFnName : FnName) (fromSizeAlignFn : Function) (szVal alVal : Int)
    (hwf : PromotedCacheInnerWf func entry.flagName entry.retBufName entry.retTy retLocal flagTmpLoc unitTmpLoc entryBb checkBb goBb storeRetBb doneRetBb cachedBb innerStartBb)
    (hmem : entry ∈ caches) (hret_wf : entry.retTy.Wf T env.prog) (hu8_wf : (Ty.Int cacheU8IntTy).Wf T env.prog) (hunit_wf : unitTy.Wf T env.prog)
    (hLocalsValid : func.localsValidSize T = true) (hmax1 : ¬ (Size.fromBytesConst 1 > Target.maxAtomicSize T))
    (hnoSafe : entry.retTy.hasNoSafePtrs = true) (hInitDiscard : entry.InitRes ⊢@{IProp GF} emp)
    (hbb_inner : func.blocks.get innerStartBb = some ⟨[], .Call (.Constant (.FnPointer fromSizeAlignFnName) (.Ptr .FnPtr)) func.calling_convention
      [.ByValue (.Constant (.Int szVal) (.Int (IntType.usizeTy T))), .ByValue (.Constant (.Int alVal) (.Int (IntType.usizeTy T)))] (.Local retLocal) (some afterCallBb) uwBb, .Regular⟩)
    (hbb_after : func.blocks.get afterCallBb = some ⟨[.Validate (.Local retLocal) false], .Goto postCallBb, .Regular⟩)
    (hbb_post : func.blocks.get postCallBb = some ⟨[], .Goto storeRetBb, .Regular⟩)
    (hsz_rep : (IntType.usizeTy T).canRepresent szVal = true) (hal_rep : (IntType.usizeTy T).canRepresent alVal = true) (hwf_usize : (Ty.Int (IntType.usizeTy T)).Wf T env.prog)
    (fsaPtr : ThinPointer (BasicProvenance Unit)) (hFsaPtr : env.fn_ptrs.get fromSizeAlignFnName = some fsaPtr)
    (hFsaFrom : (env.fnFromPtr (.Ptr (fsaPtr.widen none))).run = .ret (.ok fromSizeAlignFn))
    (hFsaWf : Function.Wf T fromSizeAlignFn env.prog) (hFsaLocalsValid : fromSizeAlignFn.localsValidSize T = true) (hFsaConv : func.calling_convention = fromSizeAlignFn.calling_convention)
    (hFsaRet : fromSizeAlignFn.locals.get fromSizeAlignFn.ret = some entry.retTy) (hAbi : checkAbiCompatibility entry.retTy entry.retTy = .ret true)
    (a0 a1 : LocalName) (hFsaArgs : fromSizeAlignFn.args = [a0, a1])
    (hFsaA0 : fromSizeAlignFn.locals.get a0 = some (.Int (IntType.usizeTy T))) (hFsaA1 : fromSizeAlignFn.locals.get a1 = some (.Int (IntType.usizeTy T))) :
    staticInitLockInv T N env lockName caches ∗
      live_fn_spec env TermPost fromSizeAlignFn (fun args => iprop(⌜args = [(.Int szVal, .Int (IntType.usizeTy T)), (.Int alVal, .Int (IntType.usizeTy T))]⌝)) entry.P ⊢
      live_fn_spec env TermPost func (fun args => iprop(⌜args = []⌝ ∗ cacheEntryLockTok T env entry 0))
        (fun ret_val => iprop(entry.P ret_val ∗ ∃ fPub : Int, ⌜fPub = 1 ∨ fPub = 2⌝ ∗ cacheEntryLockTok T env entry fPub)) := by
  iintro ⟨#Hinv, #Hfsa⟩
  iapply (live_fn_spec_promotedCacheInner_fresh_noExtra hwide env TermPost N func lockName caches entry retLocal flagTmpLoc unitTmpLoc entryBb checkBb goBb storeRetBb doneRetBb cachedBb innerStartBb
    hwf hmem hret_wf hu8_wf hunit_wf hLocalsValid hmax1)
  isplitr; { iexact Hinv }; isplitr; { iapply (cacheCheckDerefProp_of_noSafePtrs env TermPost entry.retTy entry.P hnoSafe) }
  unfold livePromotedCacheInnerBody; imodintro
  iintro %tid %callers %caller_fr %fr_in %nb %ub %caller_ret_ptr %ret_ptr %up %rid %rsz %ral %exits
  iintro ⟨%hff, %hfspa, %hfbb, %hfstmt, %hfex, %hflocs, %hrprov, %hrpos, %hral, %hrlay⟩ #Hinv' HinitRes _ Hret_pts Hk
  ihave _ := hInitDiscard $$ HinitRes; ieval (unfold live_frame_ret_pts) at Hret_pts
  icases Hret_pts with ⟨%rid', %rsz', %ral', %⟨_, hrprov', _, _, hrlay', _⟩, Hrtok, Hrlive_uninit⟩
  have hblk_in : fr_in.func.blocks.get fr_in.next_block = some ⟨[], .Call (.Constant (.FnPointer fromSizeAlignFnName) (.Ptr .FnPtr)) func.calling_convention
      [.ByValue (.Constant (.Int szVal) (.Int (IntType.usizeTy T))), .ByValue (.Constant (.Int alVal) (.Int (IntType.usizeTy T)))] (.Local retLocal) (some afterCallBb) uwBb, .Regular⟩ := by rw [hff, hfbb]; exact hbb_inner
  have heq_in : (fr_in.next_stmt == ([] : List Statement).length) = true := by rw [hfstmt]; rfl
  let th_in : Thread (BasicMem T) := { stack := (callers ++ [caller_fr]) ++ [fr_in], state := .Enabled, unwind_payloads := up }
  have hcur_in : th_in.curFrame = .ret fr_in := Thread.curFrame_append_singleton _ _ _ _
  have hfty_ret : fr_in.func.locals.get retLocal = some entry.retTy := by rw [hff]; exact hwf.hloc_ret
  have hloc_ret : fr_in.locals.get retLocal = some ret_ptr := by rw [hflocs]; simp [SpecMap.get, Std.ReflOrd.compare_self]
  let Pre_fsa : SpecList (Value (BasicProvenance Unit) × Ty) → IProp GF := fun args => iprop(⌜args = [(.Int szVal, .Int (IntType.usizeTy T)), (.Int alVal, .Int (IntType.usizeTy T))]⌝)
  have hplace_eq0 : ({ ptr := ret_ptr.widen none, aligned := true } : MrPlace) = cachePlace ret_ptr := by simp [cachePlace, ThinPointer.widen]
  let P_in : IProp GF := iprop(live_fn_spec env TermPost fromSizeAlignFn Pre_fsa entry.P ∗ stackSlotTok T rid' .Stack ret_ptr.addr rsz' ral' ∗
    live_place_pts_uninit T env { ptr := ret_ptr.widen none, aligned := true } (.own 1) entry.retTy ∗
    (∀ fr' retVal, ⌜fr'.func = func ∧ fr'.stack_pop_action = .BackToCaller (some nb) ub caller_ret_ptr ∧
        fr'.next_block = storeRetBb ∧ fr'.next_stmt = 0 ∧ fr'.extra = () ∧ fr'.locals = ⟨[(retLocal, ret_ptr)]⟩⌝ ∗
      stackSlotTok T rid .Stack ret_ptr.addr rsz ral ∗ live_place_pts T env (cachePlace ret_ptr) (.own 1) retVal entry.retTy ∗ entry.P retVal ∗ emp -∗
      exits storeRetBb { stack := callers ++ [caller_fr, fr'], state := .Enabled, unwind_payloads := up }))
  rw [show (callers ++ [caller_fr, fr_in] : SpecList (StackFrame (BasicMem T))) = (callers ++ [caller_fr]) ++ [fr_in] by simp]
  iapply (cfg_region_wp_call_live hwide env TermPost tid exits (callers ++ [caller_fr]) fr_in up _ (.Constant (.FnPointer fromSizeAlignFnName) (.Ptr .FnPtr)) func.calling_convention
    [.ByValue (.Constant (.Int szVal) (.Int (IntType.usizeTy T))), .ByValue (.Constant (.Int alVal) (.Int (IntType.usizeTy T)))] (.Local retLocal) afterCallBb uwBb fromSizeAlignFn Pre_fsa entry.P P_in hblk_in heq_in rfl)
  · iintro HP_in
    iapply (wpi_apply_frame_emp P_in (iwp_evalPlace_local (threadWP env TermPost) NoErrPost tid (Ms := ⊤) th_in env retLocal fr_in entry.retTy ret_ptr hcur_in hfty_ret hloc_ret)) $$ HP_in
    intro ((rp, rt), th_a); iintro ⟨%hp_a, #Hfsa_a, Hrtok_a, Hrlive_a, Hk_a⟩; rcases Prod.mk.inj hp_a with ⟨hpt_a, rfl⟩; rcases Prod.mk.inj hpt_a with ⟨rfl, rfl⟩
    isplitl [Hrlive_a]; { iexact Hrlive_a }; iintro Hrlive_b
    iapply (wpi_apply_frame_emp P_in (iwp_evalValue_constant_fnPointer (threadWP env TermPost) NoErrPost tid (Ms := ⊤) th_in env fromSizeAlignFnName (.Ptr .FnPtr) fsaPtr hFsaPtr)) $$ [Hrtok_a Hrlive_b Hk_a]
    · intro ((fv, ft), th_b); iintro ⟨%hp_b, #Hfsa_b, Hrtok_b, Hrlive_b, Hk_b⟩; rcases Prod.mk.inj hp_b with ⟨hvt_b, rfl⟩; rcases Prod.mk.inj hvt_b with ⟨rfl, _⟩
      isplitr; { ipureintro; exact hFsaFrom }
      iapply evalArgsWP_byValue_const_int
      · iapply evalArgsWP_byValue_const_int
        iapply evalArgsWP_nil
        iexists entry.retTy, ret_ptr, (callers ++ [caller_fr]), fr_in, up; isplitr
        · ipureintro; refine ⟨hFsaWf, hFsaLocalsValid, hFsaConv, hFsaRet, hAbi, by simp [hFsaArgs], ?_, rfl, rfl⟩
          intro loc cval cty hmem_a; simp only [hFsaArgs, List.zip_cons_cons, List.zip_nil_left, List.mem_cons, List.not_mem_nil, or_false] at hmem_a
          have hAbiU : checkAbiCompatibility (.Int (IntType.usizeTy T)) (.Int (IntType.usizeTy T)) = .ret true := by
            unfold checkAbiCompatibility IntType.usizeTy; dsimp only [BEq.beq]; cases Target.ptrSize T with | mk raw =>
            change Pure.pure (Signedness.Unsigned == Signedness.Unsigned && ({ raw := raw } : Size) == { raw := raw }) = ITree.ret true; congr 1; exact (Bool.and_eq_true _ _).mpr ⟨rfl, Nat.beq_refl raw⟩
          rcases hmem_a with heq | heq
          · rcases Prod.mk.inj heq with ⟨rfl, heq2⟩; rcases Prod.mk.inj heq2 with ⟨rfl, rfl⟩; exact ⟨_, hFsaA0, hAbiU, hwf_usize⟩
          · rcases Prod.mk.inj heq with ⟨rfl, heq2⟩; rcases Prod.mk.inj heq2 with ⟨rfl, rfl⟩; exact ⟨_, hFsaA1, hAbiU, hwf_usize⟩
        isplitr; { simp only [listSep]; isplitr; { unfold val_valid; ipureintro; exact hsz_rep }; isplitr; { unfold val_valid; ipureintro; exact hal_rep }; itrivial }
        isplitr; { iexact Hfsa_b }; isplitr; { dsimp only [Pre_fsa]; ipureintro; rfl }; isplitl [Hrlive_b]; { iexact Hrlive_b }
        iintro %retVal %th_after %hjmp_after #HP_val Hret_live
        have hth_after_eq : th_after = { stack := callers ++ [caller_fr, fr_in.jumpToBlock afterCallBb], state := .Enabled, unwind_payloads := up } := by
          have hj := Thread.jumpToBlock_append_singleton (callers ++ [caller_fr]) fr_in .Enabled up afterCallBb; rw [hj] at hjmp_after; cases hjmp_after; simp
        rw [hth_after_eq, show (callers ++ [caller_fr, fr_in.jumpToBlock afterCallBb] : SpecList (StackFrame (BasicMem T))) = (callers ++ [caller_fr]) ++ [fr_in.jumpToBlock afterCallBb] by simp]
        let fr_ac : StackFrame (BasicMem T) := fr_in.jumpToBlock afterCallBb
        have hblk_ac : fr_ac.func.blocks.get fr_ac.next_block = some ⟨[.Validate (.Local retLocal) false], .Goto postCallBb, .Regular⟩ := by change fr_in.func.blocks.get afterCallBb = _; rw [hff]; exact hbb_after
        have hloc_ac : fr_ac.locals.get retLocal = some ret_ptr := by change fr_in.locals.get retLocal = _; exact hloc_ret
        iapply (live_wp_validate_local_noSafePtrs hwide env TermPost tid exits (callers ++ [caller_fr]) fr_ac up ⟨[.Validate (.Local retLocal) false], .Goto postCallBb, .Regular⟩
          retLocal false entry.retTy ret_ptr retVal hblk_ac rfl rfl hfty_ret hloc_ac hret_wf hnoSafe)
        inext; isplitl [Hret_live]; { iexact Hret_live }; iintro Hret_live'
        let fr_ac1 : StackFrame (BasicMem T) := { fr_ac with next_stmt := fr_ac.next_stmt + 1 }
        iapply (cfg_region_wp_goto env TermPost tid exits (callers ++ [caller_fr]) fr_ac1 up ⟨[.Validate (.Local retLocal) false], .Goto postCallBb, .Regular⟩ postCallBb hblk_ac rfl rfl)
        inext; let fr_p : StackFrame (BasicMem T) := fr_ac1.jumpToBlock postCallBb
        have hblk_p : fr_p.func.blocks.get fr_p.next_block = some ⟨[], .Goto storeRetBb, .Regular⟩ := by change fr_in.func.blocks.get postCallBb = _; rw [hff]; exact hbb_post
        iapply (cfg_region_wp_goto env TermPost tid exits (callers ++ [caller_fr]) fr_p up ⟨[], .Goto storeRetBb, .Regular⟩ storeRetBb hblk_p rfl rfl)
        inext; let fr_sr : StackFrame (BasicMem T) := fr_p.jumpToBlock storeRetBb
        have hrid_eq : rid' = rid := by have hp1 := hrprov'; rw [hrprov] at hp1; cases hp1; rfl
        have hsz_eq : rsz' = rsz := by have hl1 := hrlay'; rw [hrlay] at hl1; cases hl1; rfl
        have hal_eq : ral' = ral := by have hl1 := hrlay'; rw [hrlay] at hl1; cases hl1; rfl
        subst hrid_eq hsz_eq hal_eq
        ihave Hret_live'' := (show live_place_pts T env { ptr := ret_ptr.widen none, aligned := true } (.own 1) retVal entry.retTy ⊢@{IProp GF} live_place_pts T env (cachePlace ret_ptr) (.own 1) retVal entry.retTy from by rw [hplace_eq0]) $$ Hret_live'
        iapply (cfg_region_wp_exit env TermPost tid exits storeRetBb { stack := (callers ++ [caller_fr]) ++ [fr_sr], state := .Enabled, unwind_payloads := up })
        isplitr; { ipureintro; exact Thread.curBlock?_append_singleton (callers ++ [caller_fr]) fr_sr .Enabled up }
        rw [show ((callers ++ [caller_fr]) ++ [fr_sr] : SpecList (StackFrame (BasicMem T))) = callers ++ [caller_fr, fr_sr] by simp]
        iapply Hk_b $$ %fr_sr %retVal
        isplitr; { ipureintro; exact ⟨hff, hfspa, rfl, rfl, hfex, hflocs⟩ }; isplitl [Hrtok_b]; { iexact Hrtok_b }; isplitl [Hret_live'']; { iexact Hret_live'' }; isplitr; { iexact HP_val }; itrivial
    · dsimp only [P_in]; isplitr; { iexact Hfsa_a }; isplitl [Hrtok_a]; { iexact Hrtok_a }; isplitl [Hrlive_b]; { iexact Hrlive_b }; iexact Hk_a
  · inext; dsimp only [P_in]; isplitr; { iexact Hfsa }; isplitl [Hrtok]; { iexact Hrtok }; isplitl [Hrlive_uninit]; { iexact Hrlive_uninit }; iexact Hk

/-- Persistent postcondition for `box_new_uninit::PromotedConst` returning `&()` pointing to `zstGlobName`. -/
def promotedZstConstPred {T : Type} [Target T] {hlc : HasLC} {GF : BundledGFunctors} [InvGS_gen hlc GF] [BasicMemGS T GF]
    (env : GlobalEnv (BasicMem T)) (zstGlobName : GlobalName) (ret_val : Value (BasicProvenance Unit)) : IProp GF :=
  iprop(∃ zstPtr : ThinPointer (BasicProvenance Unit),
    ⌜ret_val = .Ptr (zstPtr.widen none) ∧ env.global_ptrs.get zstGlobName = some zstPtr ∧ SpecInt.inBounds zstPtr.addr .Unsigned (Target.ptrSize T) = true ∧ zstPtr.addr ≠ 0⌝ ∗
    live_place_pts T env (cachePlace zstPtr) .discard unitValue unitTy ∗ live_place_inbounds T (cachePlace zstPtr) Size.ZERO)

instance promotedZstConstPred_persistent {T : Type} [Target T] {hlc : HasLC} {GF : BundledGFunctors} [InvGS_gen hlc GF] [BasicMemGS T GF]
    (env : GlobalEnv (BasicMem T)) (zstGlobName : GlobalName) (ret_val : Value (BasicProvenance Unit)) :
    Persistent (PROP := IProp GF) (promotedZstConstPred env zstGlobName ret_val) := by unfold promotedZstConstPred; infer_instance

/-- Unconditional `cacheCheckDerefProp` for `retTy = &()` with `promotedZstConstPred`. -/
theorem promotedZstConst_cacheCheckDerefProp {T : Type} [Target T] {hlc : HasLC} {GF : BundledGFunctors}
    [InvGS_gen hlc GF] [BasicMemGS T GF] [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF]
    (env : GlobalEnv (BasicMem T)) (TermPost : TerminationInfo → IProp GF) (zstGlobName : GlobalName) (pointee : PointeeInfo) (hlay_pt : pointee.layout = .Sized Size.ZERO Align.ONE) :
    ⊢@{IProp GF} cacheCheckDerefProp T env TermPost (.Ptr (.Ref .Immutable pointee)) (promotedZstConstPred env zstGlobName) := by
  unfold cacheCheckDerefProp promotedZstConstPred; imodintro; iintro %tid' %v' ⟨#Hv, ⟨%zstPtr, %⟨hv, hgetZ, hinbZ, hnzZ⟩, #Hgpts, #Hinb⟩⟩; subst hv
  have hsz_pt : env.computeSize pointee.layout (zstPtr.widen none).metadata = .ret Size.ZERO := by unfold GlobalEnv.computeSize; rw [hlay_pt]; rfl
  have hplace_eq : ({ ptr := zstPtr.widen none, aligned := true } : MrPlace) = cachePlace zstPtr := by simp [cachePlace, ThinPointer.widen]
  iapply IrisITree.wpi_wand
  · iapply (live_checkValueDeref_ptr_sized (threadWP env TermPost) NoErrPost tid' (Ms := ⊤) env { ptr := zstPtr.widen none, aligned := true } .discard unitValue unitTy
      (.Ref .Immutable pointee) pointee Size.ZERO Align.ONE rfl hsz_pt (unitTy_layout?_here T))
    rw [hplace_eq]; isplitr; { iexact Hgpts }; iexact Hinb
  iintro %u _; cases u; itrivial

/-- Initialization resource required in `entry.InitRes` for `box_new_uninit::PromotedConst` `&()`. -/
def promotedZstConstInitRes {T : Type} [Target T] {hlc : HasLC} {GF : BundledGFunctors} [InvGS_gen hlc GF] [BasicMemGS T GF]
    (env : GlobalEnv (BasicMem T)) (zstGlobName : GlobalName) : IProp GF :=
  iprop(∃ (zstId : AllocId) (zstPtr : ThinPointer (BasicProvenance Unit)),
    ⌜env.global_ptrs.get zstGlobName = some zstPtr ∧ zstPtr.provenance = some (zstId, ()) ∧ SpecInt.inBounds zstPtr.addr .Unsigned (Target.ptrSize T) = true ∧ zstPtr.addr ≠ 0⌝ ∗
    live_place_pts_uninit T env (cachePlace zstPtr) (.own 1) unitTy ∗ live_place_inbounds T (cachePlace zstPtr) Size.ZERO)

/-- Multi-cache `live_fn_spec` for `box_new_uninit::PromotedConst` outer `&()` wrapper. -/
theorem live_fn_spec_promotedZstConst_outer
    {T : Type} [Target T] (hwide : Target.WidePtrWf T) {hlc : HasLC} {GF : BundledGFunctors}
    [InvGS_gen hlc GF] [BasicMemGS T GF] [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF]
    (env : GlobalEnv (BasicMem T)) (TermPost : TerminationInfo → IProp GF) (N : Namespace) (func : Function) (lockName zstGlobName : GlobalName)
    (caches : List (PromotedCacheEntry GF)) (entry : PromotedCacheEntry GF) (pointee : PointeeInfo) (innerFnName : FnName) (innerFn : Function)
    (retLocal flagTmpLoc unitTmpLoc : LocalName) (postStartBb unlockBb : BbName)
    (hlay_pt : pointee.layout = .Sized Size.ZERO Align.ONE) (hretTy : entry.retTy = .Ptr (.Ref .Immutable pointee)) (hP : entry.P = promotedZstConstPred env zstGlobName)
    (hwf : PromotedCacheOuterWf func lockName entry.flagName entry.retBufName entry.retTy retLocal flagTmpLoc unitTmpLoc (cacheBb 6) postStartBb unlockBb [entry.flagName])
    (hmem : entry ∈ caches)
    (hbb6 : func.blocks.get (cacheBb 6) = some ⟨[], .Intrinsic .AtomicLoad [cachePtrExpr entry.flagName] (.Local flagTmpLoc) (some (cacheBb 7)), .Regular⟩)
    (hbb7 : func.blocks.get (cacheBb 7) = some ⟨[], .Switch (.Load (.Local flagTmpLoc)) (SpecMap.empty.insert 0 (cacheBb 8)).2 postStartBb, .Regular⟩)
    (hbb8 : func.blocks.get (cacheBb 8) = some ⟨[], .Call (.Constant (.FnPointer innerFnName) (.Ptr .FnPtr)) func.calling_convention [] (.Local retLocal) (some postStartBb) none, .Regular⟩)
    (hret_wf : entry.retTy.Wf T env.prog) (hu8_wf : (Ty.Int cacheU8IntTy).Wf T env.prog) (hunit_wf : unitTy.Wf T env.prog)
    (hLocalsValid : func.localsValidSize T = true) (hmax1 : ¬ (Size.fromBytesConst 1 > Target.maxAtomicSize T))
    (innerFnPtr : ThinPointer (BasicProvenance Unit)) (hInnerPtr : env.fn_ptrs.get innerFnName = some innerFnPtr)
    (hInnerFrom : (env.fnFromPtr (.Ptr (innerFnPtr.widen none))).run = .ret (.ok innerFn))
    (hInnerWf : Function.Wf T innerFn env.prog) (hInnerLocalsValid : innerFn.localsValidSize T = true) (hInnerConv : func.calling_convention = innerFn.calling_convention)
    (hInnerRet : innerFn.locals.get innerFn.ret = some entry.retTy) (hAbi : checkAbiCompatibility entry.retTy entry.retTy = .ret true) (hInnerArgs : innerFn.args = []) :
    staticInitLockInv T N env lockName caches ∗
      live_fn_spec env TermPost innerFn (fun args => iprop(⌜args = []⌝ ∗ cacheEntryLockTok T env entry 0))
        (fun ret_val => iprop(entry.P ret_val ∗ ∃ fPub : Int, ⌜fPub = 1 ∨ fPub = 2⌝ ∗ cacheEntryLockTok T env entry fPub)) ⊢
      live_fn_spec env TermPost func (fun args => iprop(⌜args = []⌝)) entry.P := by
  iintro ⟨#Hinv, #Hinner⟩
  iapply (live_fn_spec_promotedCacheOuter_noDeps hwide env TermPost N func lockName caches entry innerFnName innerFn retLocal flagTmpLoc unitTmpLoc postStartBb unlockBb
    hwf hmem hbb6 hbb7 hbb8 hret_wf hu8_wf hunit_wf hLocalsValid hmax1 innerFnPtr hInnerPtr hInnerFrom hInnerWf hInnerLocalsValid hInnerConv hInnerRet hAbi hInnerArgs)
  isplitr; { iexact Hinv }; isplitr; { rw [hretTy, hP]; iapply (promotedZstConst_cacheCheckDerefProp env TermPost zstGlobName pointee hlay_pt) }; iexact Hinner

/-- Multi-cache `live_fn_spec` for `box_new_uninit::PromotedConst` inner `&()` initializer. -/
theorem live_fn_spec_promotedZstConst_inner
    {T : Type} [Target T] (hwide : Target.WidePtrWf T) {hlc : HasLC} {GF : BundledGFunctors}
    [InvGS_gen hlc GF] [BasicMemGS T GF] [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF]
    (env : GlobalEnv (BasicMem T)) (TermPost : TerminationInfo → IProp GF) (N : Namespace) (func : Function) (lockName zstGlobName : GlobalName)
    (caches : List (PromotedCacheEntry GF)) (entry : PromotedCacheEntry GF) (pointee : PointeeInfo) (rawTy : Ty)
    (retLocal flagTmpLoc unitTmpLoc : LocalName) (entryBb checkBb goBb storeRetBb doneRetBb cachedBb innerStartBb : BbName)
    (hlay_pt : pointee.layout = .Sized Size.ZERO Align.ONE) (hinh_pt : pointee.inhabited = true) (hraw : rawTy = cacheRawPtrTy)
    (hretTy : entry.retTy = .Ptr (.Ref .Immutable pointee)) (hInitRes : entry.InitRes = promotedZstConstInitRes env zstGlobName) (hP : entry.P = promotedZstConstPred env zstGlobName)
    (hwf : PromotedCacheInnerWf func entry.flagName entry.retBufName entry.retTy retLocal flagTmpLoc unitTmpLoc entryBb checkBb goBb storeRetBb doneRetBb cachedBb innerStartBb)
    (hmem : entry ∈ caches) (hret_wf : entry.retTy.Wf T env.prog) (hu8_wf : (Ty.Int cacheU8IntTy).Wf T env.prog) (hunit_wf : unitTy.Wf T env.prog)
    (hLocalsValid : func.localsValidSize T = true) (hmax1 : ¬ (Size.fromBytesConst 1 > Target.maxAtomicSize T))
    (hbb_inner : func.blocks.get innerStartBb = some ⟨
      [.Assign (.Deref (.Constant (.GlobalPointer { name := zstGlobName, offset := Size.ZERO }) rawTy) unitTy) (.Tuple [] unitTy),
       .Assign (.Local retLocal) (.AddrOf (.Deref (.Constant (.GlobalPointer { name := zstGlobName, offset := Size.ZERO }) rawTy) unitTy) (.Ref .Immutable pointee))],
      .Goto storeRetBb, .Regular⟩) :
    staticInitLockInv T N env lockName caches ⊢
      live_fn_spec env TermPost func (fun args => iprop(⌜args = []⌝ ∗ cacheEntryLockTok T env entry 0))
        (fun ret_val => iprop(entry.P ret_val ∗ ∃ fPub : Int, ⌜fPub = 1 ∨ fPub = 2⌝ ∗ cacheEntryLockTok T env entry fPub)) := by
  iintro #Hinv
  iapply (live_fn_spec_promotedCacheInner_fresh_noExtra hwide env TermPost N func lockName caches entry retLocal flagTmpLoc unitTmpLoc entryBb checkBb goBb storeRetBb doneRetBb cachedBb innerStartBb
    hwf hmem hret_wf hu8_wf hunit_wf hLocalsValid hmax1)
  isplitr; { iexact Hinv }; isplitr; { rw [hretTy, hP]; iapply (promotedZstConst_cacheCheckDerefProp env TermPost zstGlobName pointee hlay_pt) }
  unfold livePromotedCacheInnerBody; imodintro
  iintro %tid %callers %caller_fr %fr_in %nb %ub %caller_ret_ptr %ret_ptr %up %rid %rsz %ral %exits
  iintro ⟨%hff, %hfspa, %hfbb, %hfstmt, %hfex, %hflocs, %hrprov, %hrpos, %hral, %hrlay⟩ #Hinv' HinitRes _ Hret_pts Hk
  have hInitRes_ent : entry.InitRes ⊢@{IProp GF} promotedZstConstInitRes env zstGlobName := by rw [hInitRes]
  ihave HinitRes' := hInitRes_ent $$ HinitRes; ieval (unfold promotedZstConstInitRes) at HinitRes'
  icases HinitRes' with ⟨%zstId, %zstPtr, %⟨hgetZ, hzprov, hinbZ, hnzZ⟩, Hzuninit, #Hzinb⟩
  ieval (unfold live_frame_ret_pts) at Hret_pts
  icases Hret_pts with ⟨%rid', %rsz', %ral', %⟨_, hrprov', _, _, hrlay', _⟩, Hrtok, Hrlive_uninit⟩
  let blk0 : BasicBlock := ⟨
    [.Assign (.Deref (.Constant (.GlobalPointer { name := zstGlobName, offset := Size.ZERO }) rawTy) unitTy) (.Tuple [] unitTy),
     .Assign (.Local retLocal) (.AddrOf (.Deref (.Constant (.GlobalPointer { name := zstGlobName, offset := Size.ZERO }) rawTy) unitTy) (.Ref .Immutable pointee))], .Goto storeRetBb, .Regular⟩
  have hblk0 : fr_in.func.blocks.get fr_in.next_block = some blk0 := by rw [hff, hfbb]; exact hbb_inner
  have hne0 : (fr_in.next_stmt == blk0.statements.len) = false := by rw [hfstmt]; rfl
  have hst0 : blk0.statements.indexAtM fr_in.next_stmt = .ret (.Assign (.Deref (.Constant (.GlobalPointer { name := zstGlobName, offset := Size.ZERO }) rawTy) unitTy) (.Tuple [] unitTy)) := by rw [hfstmt]; rfl
  rw [show (callers ++ [caller_fr, fr_in] : SpecList (StackFrame (BasicMem T))) = (callers ++ [caller_fr]) ++ [fr_in] by simp]
  iapply (live_wp_assign_zst_global_unit hwide env TermPost tid exits (callers ++ [caller_fr]) fr_in up blk0 zstGlobName rawTy zstPtr hblk0 hne0 hst0 hraw hgetZ hinbZ hunit_wf)
  inext; isplitl [Hzuninit]; { iexact Hzuninit }; iintro Hzpts
  ihave #Hzpts_disc := (live_place_pts_zst_change_dfrac env (cachePlace zstPtr) (.own 1) .discard unitValue unitTy Align.ONE (unitTy_layout?_here T)).mp $$ Hzpts
  let fr1 : StackFrame (BasicMem T) := { fr_in with next_stmt := fr_in.next_stmt + 1 }
  have hne1 : (fr1.next_stmt == blk0.statements.len) = false := by change (fr_in.next_stmt + 1 == 2) = false; rw [hfstmt]; rfl
  have hst1 : blk0.statements.indexAtM fr1.next_stmt = .ret (.Assign (.Local retLocal) (.AddrOf (.Deref (.Constant (.GlobalPointer { name := zstGlobName, offset := Size.ZERO }) rawTy) unitTy) (.Ref .Immutable pointee))) := by change blk0.statements.indexAtM (fr_in.next_stmt + 1) = _; rw [hfstmt]; rfl
  have hfty_ret : fr1.func.locals.get retLocal = some (.Ptr (.Ref .Immutable pointee)) := by change fr_in.func.locals.get retLocal = _; rw [hff, ← hretTy]; exact hwf.hloc_ret
  have hloc_ret : fr1.locals.get retLocal = some ret_ptr := by change fr_in.locals.get retLocal = _; rw [hflocs]; simp [SpecMap.get, Std.ReflOrd.compare_self]
  have hwf_ref : (Ty.Ptr (.Ref .Immutable pointee)).Wf T env.prog := by rw [← hretTy]; exact hret_wf
  ihave Hrlive_uninit' := (show live_place_pts_uninit T env (cachePlace ret_ptr) (.own 1) entry.retTy ⊢@{IProp GF} live_place_pts_uninit T env { ptr := ret_ptr.widen none, aligned := true } (.own 1) (.Ptr (.Ref .Immutable pointee)) from by rw [hretTy]) $$ Hrlive_uninit
  iapply (live_wp_assign_addrOf_zst_global_shr_uninit hwide env TermPost tid exits (callers ++ [caller_fr]) fr1 up blk0 retLocal zstGlobName rawTy pointee ret_ptr zstPtr hblk0 hne1 hst1 hfty_ret hloc_ret hraw hgetZ hinbZ hnzZ hlay_pt hinh_pt hwf_ref)
  inext; isplitl [Hrlive_uninit']; { iexact Hrlive_uninit' }; isplitr; { iexact Hzpts_disc }; isplitr; { iexact Hzinb }; iintro Hret_pts1
  let fr2 : StackFrame (BasicMem T) := { fr1 with next_stmt := fr1.next_stmt + 1 }
  have heq2 : (fr2.next_stmt == blk0.statements.len) = true := by change (fr_in.next_stmt + 1 + 1 == 2) = true; rw [hfstmt]; rfl
  iapply (cfg_region_wp_goto env TermPost tid exits (callers ++ [caller_fr]) fr2 up blk0 storeRetBb hblk0 heq2 rfl)
  inext; let fr_sr : StackFrame (BasicMem T) := fr2.jumpToBlock storeRetBb
  have hrid_eq : rid' = rid := by have hp1 := hrprov'; rw [hrprov] at hp1; cases hp1; rfl
  have hsz_eq : rsz' = rsz := by have hl1 := hrlay'; rw [hrlay] at hl1; cases hl1; rfl
  have hal_eq : ral' = ral := by have hl1 := hrlay'; rw [hrlay] at hl1; cases hl1; rfl
  subst hrid_eq hsz_eq hal_eq
  have hplace_eq : ({ ptr := ret_ptr.widen none, aligned := true } : MrPlace) = cachePlace ret_ptr := by simp [cachePlace, ThinPointer.widen]
  ihave Hret_pts2 := (show live_place_pts T env { ptr := ret_ptr.widen none, aligned := true } (.own 1) (.Ptr (zstPtr.widen none)) (.Ptr (.Ref .Immutable pointee)) ⊢@{IProp GF} live_place_pts T env (cachePlace ret_ptr) (.own 1) (.Ptr (zstPtr.widen none)) entry.retTy from by rw [hplace_eq, ← hretTy]) $$ Hret_pts1
  iapply (cfg_region_wp_exit env TermPost tid exits storeRetBb { stack := (callers ++ [caller_fr]) ++ [fr_sr], state := .Enabled, unwind_payloads := up })
  isplitr; { ipureintro; exact Thread.curBlock?_append_singleton (callers ++ [caller_fr]) fr_sr .Enabled up }
  rw [show ((callers ++ [caller_fr]) ++ [fr_sr] : SpecList (StackFrame (BasicMem T))) = callers ++ [caller_fr, fr_sr] by simp]
  iapply Hk $$ %fr_sr %(.Ptr (zstPtr.widen none))
  isplitr; { ipureintro; exact ⟨hff, hfspa, rfl, rfl, hfex, hflocs⟩ }; isplitl [Hrtok]; { iexact Hrtok }; isplitl [Hret_pts2]; { iexact Hret_pts2 }
  isplitr; { rw [hP]; unfold promotedZstConstPred; iexists zstPtr; isplitr; { ipureintro; exact ⟨rfl, hgetZ, hinbZ, hnzZ⟩ }; isplitr; { iexact Hzpts_disc }; iexact Hzinb }; itrivial

end PromotedCacheCombinators

/-! ## Section 3: `NonNull` / Slice-Ptr / `ManuallyDrop` / `Box` Raw Shims -/

section NonNullAndPtrShims

private theorem beq_eq_of_lawful_shim {α : Type} (b1 b2 : BEq α) (l1 : @LawfulBEq α b1) (l2 : @LawfulBEq α b2) : b1 = b2 := by
  have hfn : b1.beq = b2.beq := by
    funext x y; apply Bool.eq_iff_iff.mpr; constructor
    · intro h; have heq := @eq_of_beq α b1 l1 x y h; subst heq; exact @beq_self_eq_true α b2 l2.toReflBEq x
    · intro h; have heq := @eq_of_beq α b2 l2 x y h; subst heq; exact @beq_self_eq_true α b1 l1.toReflBEq x
  cases b1; cases b2; cases hfn; rfl

private theorem ty_decode_basicProv_to_mem {T : Type} [Target T] (ty : Ty) (bytes : SpecList (AbstractByte (BasicProvenance Unit))) (v : MrValue)
    (h : @OptionT.run _ _ (@Ty.decode T _ (BasicProvenance Unit) instBEqProd ty bytes) = .ret (some v)) :
    @OptionT.run _ _ (@Ty.decode T _ (Memory.Provenance (BasicMem T)) (@instBEqOfDecidableEq (Memory.Provenance (BasicMem T)) (@Memory.provDecEq (BasicMem T) _)) ty bytes) = .ret (some v) := by
  have l2 : @LawfulBEq (BasicProvenance Unit) instBEqProd :=
    { rfl := fun {a} => by rcases a with ⟨⟨x⟩, ⟨⟩⟩; change (x == x && (() == ())) = true; simp
      eq_of_beq := fun {a b} h => by
        rcases a with ⟨⟨x⟩, ⟨⟩⟩; rcases b with ⟨⟨y⟩, ⟨⟩⟩; change (x == y && (() == ())) = true at h
        simp only [Bool.and_eq_true, beq_iff_eq] at h; rcases h with ⟨rfl, _⟩; rfl }
  have l1 : @LawfulBEq (Memory.Provenance (BasicMem T)) (@instBEqOfDecidableEq (Memory.Provenance (BasicMem T)) (@Memory.provDecEq (BasicMem T) _)) :=
    { rfl := fun {_} => @decide_eq_true _ _ rfl, eq_of_beq := fun {_ _} h => @of_decide_eq_true _ _ h }
  rw [beq_eq_of_lawful_shim _ _ l1 l2]; exact h

/-- `PatternedPrim (.Ptr (.Raw mk)) .PatternedPtrNonNull` type alias for `NonNull<T>` / `NonNull<[T]>`. -/
def nonNullTy (mk : PointerMetaKind) : Ty := .PatternedPrim (.Ptr (.Raw mk)) .PatternedPtrNonNull

/-- Valid metadata predicate for `NonNull<T>` / `NonNull<[T]>` and raw slice pointers. -/
def ptrMetaValid (T : Type) [Target T] (mk : PointerMetaKind) (ptrMeta : Option (PointerMeta (BasicProvenance Unit))) : Prop :=
  match mk with | .None => ptrMeta = none | .ElementCount => ∃ c, ptrMeta = some (.ElementCount c) ∧ (IntType.usizeTy T).canRepresent c = true | _ => False

private theorem rawPtrTy_elem_layout (T : Type) [Target T] :
    (Ty.Ptr (.Raw .ElementCount)).layout T = .ret (.Sized ((Target.ptrSize T).mulNat 2) (Target.ptrAlign T)) := by
  have hmul2 : (Target.ptrSize T).mulM 2 = .ret ((Target.ptrSize T).mulNat 2) := by
    unfold Size.mulM Size.fromBytes
    have hnn : ¬ ((Target.ptrSize T).bytes * 2 < 0) := Int.not_lt.mpr (Int.mul_nonneg (Int.natCast_nonneg _) (by omega))
    simp only [hnn, ↓reduceIte, Option.unwrapM, Pure.pure]; congr 1
  unfold Ty.layout; rw [ite_eq_right (by intro h; cases h)]; change Specr.ITree.bind ((Target.ptrSize T).mulM 2) _ = _; rw [hmul2]; rfl

private theorem val_valid_rawPtr_of_bounds {T : Type} [Target T] {hlc : HasLC} {GF : BundledGFunctors} [InvGS_gen hlc GF] [BasicMemGS T GF]
    (env : GlobalEnv (BasicMem T)) (mk : PointerMetaKind) (thin_ptr : ThinPointer (BasicProvenance Unit))
    (ptrMeta : Option (PointerMeta (BasicProvenance Unit))) (hmk : mk = .None ∨ mk = .ElementCount)
    (hmeta : ptrMetaValid T mk ptrMeta) (haddr : SpecInt.inBounds thin_ptr.addr .Unsigned (Target.ptrSize T) = true) :
    ⊢@{IProp GF} val_valid T env (Value.Ptr (thin_ptr.widen ptrMeta)) (.Ptr (.Raw mk)) := by
  unfold val_valid ptr_valid; isplitr; { ipureintro; exact haddr }; isplitr
  · rcases hmk with rfl | rfl
    · subst hmeta; ipureintro; trivial
    · rcases hmeta with ⟨_, rfl, hcnt⟩; ipureintro; exact hcnt
  dsimp only [PtrType.safePointee]; itrivial

private theorem val_valid_nonNull_of_bounds {T : Type} [Target T] {hlc : HasLC} {GF : BundledGFunctors} [InvGS_gen hlc GF] [BasicMemGS T GF]
    (env : GlobalEnv (BasicMem T)) (mk : PointerMetaKind) (thin_ptr : ThinPointer (BasicProvenance Unit))
    (ptrMeta : Option (PointerMeta (BasicProvenance Unit))) (hmk : mk = .None ∨ mk = .ElementCount)
    (hmeta : ptrMetaValid T mk ptrMeta) (haddr : SpecInt.inBounds thin_ptr.addr .Unsigned (Target.ptrSize T) = true) (hnz : thin_ptr.addr ≠ 0) :
    ⊢@{IProp GF} val_valid T env (Value.Ptr (thin_ptr.widen ptrMeta)) (nonNullTy mk) := by
  unfold val_valid nonNullTy; dsimp only; isplitr; { exact val_valid_rawPtr_of_bounds env mk thin_ptr ptrMeta hmk hmeta haddr }; ipureintro; exact hnz

private theorem rawPtr_encode_decode_exists (T : Type) [Target T] (hwide : Target.WidePtrWf T) (prog : Program) (mk : PointerMetaKind)
    (thin_ptr : ThinPointer (BasicProvenance Unit)) (ptrMeta : Option (PointerMeta (BasicProvenance Unit)))
    (hwf_raw : (Ty.Ptr (.Raw mk)).Wf T prog) (hmk : mk = .None ∨ mk = .ElementCount)
    (hmeta : ptrMetaValid T mk ptrMeta) (haddr : SpecInt.inBounds thin_ptr.addr .Unsigned (Target.ptrSize T) = true) :
    ∃ (sz : Size) (bs : SpecList (AbstractByte (Memory.Provenance (BasicMem T)))),
      (Ty.Ptr (.Raw mk)).encode T (.Ptr (thin_ptr.widen ptrMeta)) = .ret bs ∧
      OptionT.run (@Ty.decode T _ (BasicProvenance Unit) instBEqProd (.Ptr (.Raw mk)) bs) = .ret (some (.Ptr (thin_ptr.widen ptrMeta))) ∧
      (Ty.Ptr (.Raw mk)).layout T = .ret (.Sized sz (Target.ptrAlign T)) := by
  rcases hmk with rfl | rfl
  · subst hmeta; obtain ⟨bs_u8, _, henc_raw, _⟩ := encodePtr_eq_ret T thin_ptr haddr
    let bs : SpecList (AbstractByte (Memory.Provenance (BasicMem T))) := SpecList.mapWithIdx bs_u8 fun i b => AbstractByte.Init b (thin_ptr.provenance.map fun p => ⟨p, i⟩)
    have hlay : (Ty.Ptr (.Raw .None)).layout T = .ret (.Sized (Target.ptrSize T) (Target.ptrAlign T)) := by simp [Ty.layout]; rfl
    have henc1 : (Ty.Ptr (.Raw .None)).encode T (.Ptr (thin_ptr.widen none)) = .ret bs := by
      unfold Ty.encode; have hwp : (PtrType.Raw .None).asWidePair T = .ret none := rfl
      simp only [hwp, ThinPointer.widen, Option.isNone_none, assertM, ↓reduceIte, pure_bind]; exact henc_raw
    have hdec_ptr : OptionT.run (@decodePtr T _ (BasicProvenance Unit) instBEqProd bs) = .ret (some thin_ptr) :=
      decodePtr_encodePtr_ret T thin_ptr bs ((runPanic_eq_ok_iff _ _).mpr henc_raw)
    have hdec1 : OptionT.run (@Ty.decode T _ (BasicProvenance Unit) instBEqProd (.Ptr (.Raw .None)) bs) = .ret (some (.Ptr (thin_ptr.widen none))) := by
      unfold Ty.decode; have hwp : (PtrType.Raw .None).asWidePair T = .ret none := rfl; simp only [OptionT.run_bind, hwp]
      change OptionT.run (do let ptr ← @decodePtr T _ (BasicProvenance Unit) instBEqProd bs; return Value.Ptr (ptr.widen none)) = _
      simp only [OptionT.run_bind, hdec_ptr, Pure.pure, Option.elimM]; rfl
    exact ⟨Target.ptrSize T, bs, henc1, hdec1, hlay⟩
  · rcases hmeta with ⟨cnt, rfl, hcnt⟩
    have hvv : ValueValid T prog (.Ptr (thin_ptr.widen (some (.ElementCount cnt)))) (.Ptr (.Raw .ElementCount)) := by unfold ValueValid; exact ⟨haddr, hcnt, trivial⟩
    obtain ⟨bs, henc1⟩ := ty_encode_exists T hwide prog (.Ptr (.Raw .ElementCount)) _ hwf_raw hvv
    exact ⟨(Target.ptrSize T).mulNat 2, bs, henc1, Ty.decode_encode_roundtrip_ret prog (.Ptr (.Raw .ElementCount)) _ bs hwf_raw hvv (by rw [henc1]; rfl), rawPtrTy_elem_layout T⟩

/-- Transmute from `nonNullTy mk` (`NonNull<T>` or `NonNull<[T]>`) to `.Ptr (.Raw mk)`. -/
theorem live_wp_assign_transmute_nonNull_to_raw_uninit
    {T : Type} [Target T] {hlc : HasLC} {GF : BundledGFunctors} [InvGS_gen hlc GF]
    [BasicMemGS T GF] [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF] (hwide : Target.WidePtrWf T)
    (env : GlobalEnv (BasicMem T)) (TermPost : TerminationInfo → IProp GF) (tid : ThreadId)
    (exits : BbName → Thread (BasicMem T) → IProp GF) (callers : SpecList (StackFrame (BasicMem T)))
    (fr : StackFrame (BasicMem T)) (up : SpecList (ThinPointer (BasicProvenance Unit))) (blk : BasicBlock)
    (dst src : LocalName) (mk : PointerMetaKind) (dst_ty : Ty) (dst_ptr src_ptr thin_ptr : ThinPointer (BasicProvenance Unit))
    (ptrMeta : Option (PointerMeta (BasicProvenance Unit))) (dq_src : DFrac)
    (hdst_ty : dst_ty = .Ptr (.Raw mk)) (hmk : mk = .None ∨ mk = .ElementCount) (hmeta : ptrMetaValid T mk ptrMeta)
    (haddr : SpecInt.inBounds thin_ptr.addr .Unsigned (Target.ptrSize T) = true)
    (hblk : fr.func.blocks.get fr.next_block = some blk) (hne : (fr.next_stmt == blk.statements.len) = false)
    (hstmt : blk.statements.indexAtM fr.next_stmt = .ret (.Assign (.Local dst) (.UnOp (.Cast (.Transmute dst_ty)) (.Load (.Local src)))))
    (hfdst : fr.func.locals.get dst = some dst_ty) (hdst : fr.locals.get dst = some dst_ptr)
    (hfsrc : fr.func.locals.get src = some (nonNullTy mk)) (hsrc : fr.locals.get src = some src_ptr)
    (hwf_dst : dst_ty.Wf T env.prog) (hwf_src : (nonNullTy mk).Wf T env.prog) :
    let pVal : MrValue := .Ptr (thin_ptr.widen ptrMeta)
    ▷ (live_place_pts_uninit T env { ptr := dst_ptr.widen none, aligned := true } (.own 1) dst_ty ∗
      live_place_pts T env { ptr := src_ptr.widen none, aligned := true } dq_src pVal (nonNullTy mk) ∗
      (live_place_pts T env { ptr := dst_ptr.widen none, aligned := true } (.own 1) pVal dst_ty -∗
        live_place_pts T env { ptr := src_ptr.widen none, aligned := true } dq_src pVal (nonNullTy mk) -∗
        cfg_region_wp env TermPost tid exits { stack := callers ++ [{ fr with next_stmt := fr.next_stmt + 1 }], state := .Enabled, unwind_payloads := up })) ⊢
      cfg_region_wp env TermPost tid exits { stack := callers ++ [fr], state := .Enabled, unwind_payloads := up } := by
  intro pVal; subst hdst_ty
  refine live_wp_assign_place_uninit env TermPost tid exits callers fr up blk (.Local dst) (.UnOp (.Cast (.Transmute (.Ptr (.Raw mk)))) (.Load (.Local src))) _ hblk hne hstmt ?_
  iintro ⟨Hdst, Hsrc, Hk⟩
  ihave Hpl := wpi_evalPlace_local_pure env TermPost tid callers fr up dst (.Ptr (.Raw mk)) dst_ptr hfdst hdst
  iapply (IrisITree.wpi_wand (Φ := fun res => iprop(⌜res = (({ ptr := dst_ptr.widen none, aligned := true }, .Ptr (.Raw mk)),
    { stack := callers ++ [fr], state := .Enabled, unwind_payloads := up })⌝))) $$ Hpl
  iintro %res %hres; subst hres; dsimp only
  let th : Thread (BasicMem T) := { stack := callers ++ [fr], state := .Enabled, unwind_payloads := up }
  let P0 : IProp GF := iprop(live_place_pts_uninit T env { ptr := dst_ptr.widen none, aligned := true } (.own 1) (.Ptr (.Raw mk)) ∗
    live_place_pts T env { ptr := src_ptr.widen none, aligned := true } dq_src pVal (nonNullTy mk) ∗
    (live_place_pts T env { ptr := dst_ptr.widen none, aligned := true } (.own 1) pVal (.Ptr (.Raw mk)) -∗
      live_place_pts T env { ptr := src_ptr.widen none, aligned := true } dq_src pVal (nonNullTy mk) -∗
      cfg_region_wp env TermPost tid exits { stack := callers ++ [{ fr with next_stmt := fr.next_stmt + 1 }], state := .Enabled, unwind_payloads := up }))
  have hno_src : (nonNullTy mk).hasNoSafePtrs = true := by simp [nonNullTy, Ty.hasNoSafePtrs, PtrType.safePointee]
  have hno_dst : (Ty.Ptr (.Raw mk)).hasNoSafePtrs = true := by simp [Ty.hasNoSafePtrs, PtrType.safePointee]
  iapply (iwp_evalValue_unOp_cast_transmute_noSafePtrs (threadWP env TermPost) NoErrPost tid th env (.Ptr (.Raw mk)) (.Load (.Local src)) hno_dst _ P0)
  · iintro ⟨Hdst, Hsrc, Hk⟩
    ihave Hld := iwp_evalValue_load_local_noSafePtrs_live (threadWP env TermPost) NoErrPost tid th env fr src (nonNullTy mk) src_ptr dq_src pVal
      (Thread.curFrame_append_singleton callers fr .Enabled up) hfsrc hsrc hwf_src hno_src $$ Hsrc
    iapply IrisITree.wpi_wand $$ Hld; iintro %res2 ⟨%hres2, Hsrc'⟩; subst hres2; dsimp only
    obtain ⟨sz, bs, henc, hdec, hlay⟩ := rawPtr_encode_decode_exists T hwide env.prog mk thin_ptr ptrMeta hwf_dst hmk hmeta haddr
    have henc' : (nonNullTy mk).encode T pVal = .ret bs := by unfold nonNullTy Ty.encode; exact henc
    have hlay' : (nonNullTy mk).layout T = .ret (.Sized sz (Target.ptrAlign T)) := by unfold nonNullTy Ty.layout; exact hlay
    iexists (Target.ptrAlign T), (Target.ptrAlign T), sz, bs, pVal
    isplitr; { ipureintro; exact ⟨hlay', hlay, henc', ty_decode_basicProv_to_mem _ _ _ hdec⟩ }
    isplitr; { iapply (val_valid_rawPtr_of_bounds env mk thin_ptr ptrMeta hmk hmeta haddr) }; iintro _
    isplitr; { ipureintro; exact ⟨rfl, hwide, hwf_dst⟩ }; isplitl [Hdst]; { iexact Hdst }
    isplitr; { iapply (val_valid_rawPtr_of_bounds env mk thin_ptr ptrMeta hmk hmeta haddr) }
    iintro Hdst'; iexists callers, fr; isplitr; { ipureintro; exact ⟨rfl, rfl⟩ }; iapply Hk $$ Hdst' Hsrc'
  · dsimp only [P0]; iframe Hdst Hsrc Hk

/-- Transmute from `.Ptr (.Raw mk)` (with non-zero `thin_ptr.addr`) to `nonNullTy mk`. -/
theorem live_wp_assign_transmute_raw_to_nonNull_uninit
    {T : Type} [Target T] {hlc : HasLC} {GF : BundledGFunctors} [InvGS_gen hlc GF]
    [BasicMemGS T GF] [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF] (hwide : Target.WidePtrWf T)
    (env : GlobalEnv (BasicMem T)) (TermPost : TerminationInfo → IProp GF) (tid : ThreadId)
    (exits : BbName → Thread (BasicMem T) → IProp GF) (callers : SpecList (StackFrame (BasicMem T)))
    (fr : StackFrame (BasicMem T)) (up : SpecList (ThinPointer (BasicProvenance Unit))) (blk : BasicBlock)
    (dst src : LocalName) (mk : PointerMetaKind) (dst_ty : Ty) (dst_ptr src_ptr thin_ptr : ThinPointer (BasicProvenance Unit))
    (ptrMeta : Option (PointerMeta (BasicProvenance Unit))) (dq_src : DFrac)
    (hdst_ty : dst_ty = nonNullTy mk) (hmk : mk = .None ∨ mk = .ElementCount) (hmeta : ptrMetaValid T mk ptrMeta)
    (haddr : SpecInt.inBounds thin_ptr.addr .Unsigned (Target.ptrSize T) = true) (hnz : thin_ptr.addr ≠ 0)
    (hblk : fr.func.blocks.get fr.next_block = some blk) (hne : (fr.next_stmt == blk.statements.len) = false)
    (hstmt : blk.statements.indexAtM fr.next_stmt = .ret (.Assign (.Local dst) (.UnOp (.Cast (.Transmute dst_ty)) (.Load (.Local src)))))
    (hfdst : fr.func.locals.get dst = some dst_ty) (hdst : fr.locals.get dst = some dst_ptr)
    (hfsrc : fr.func.locals.get src = some (.Ptr (.Raw mk))) (hsrc : fr.locals.get src = some src_ptr)
    (hwf_dst : dst_ty.Wf T env.prog) (hwf_src : (Ty.Ptr (.Raw mk)).Wf T env.prog) :
    let pVal : MrValue := .Ptr (thin_ptr.widen ptrMeta)
    ▷ (live_place_pts_uninit T env { ptr := dst_ptr.widen none, aligned := true } (.own 1) dst_ty ∗
      live_place_pts T env { ptr := src_ptr.widen none, aligned := true } dq_src pVal (.Ptr (.Raw mk)) ∗
      (live_place_pts T env { ptr := dst_ptr.widen none, aligned := true } (.own 1) pVal dst_ty -∗
        live_place_pts T env { ptr := src_ptr.widen none, aligned := true } dq_src pVal (.Ptr (.Raw mk)) -∗
        cfg_region_wp env TermPost tid exits { stack := callers ++ [{ fr with next_stmt := fr.next_stmt + 1 }], state := .Enabled, unwind_payloads := up })) ⊢
      cfg_region_wp env TermPost tid exits { stack := callers ++ [fr], state := .Enabled, unwind_payloads := up } := by
  intro pVal; subst hdst_ty
  refine live_wp_assign_place_uninit env TermPost tid exits callers fr up blk (.Local dst) (.UnOp (.Cast (.Transmute (nonNullTy mk))) (.Load (.Local src))) _ hblk hne hstmt ?_
  iintro ⟨Hdst, Hsrc, Hk⟩
  ihave Hpl := wpi_evalPlace_local_pure env TermPost tid callers fr up dst (nonNullTy mk) dst_ptr hfdst hdst
  iapply (IrisITree.wpi_wand (Φ := fun res => iprop(⌜res = (({ ptr := dst_ptr.widen none, aligned := true }, nonNullTy mk),
    { stack := callers ++ [fr], state := .Enabled, unwind_payloads := up })⌝))) $$ Hpl
  iintro %res %hres; subst hres; dsimp only
  let th : Thread (BasicMem T) := { stack := callers ++ [fr], state := .Enabled, unwind_payloads := up }
  let P0 : IProp GF := iprop(live_place_pts_uninit T env { ptr := dst_ptr.widen none, aligned := true } (.own 1) (nonNullTy mk) ∗
    live_place_pts T env { ptr := src_ptr.widen none, aligned := true } dq_src pVal (.Ptr (.Raw mk)) ∗
    (live_place_pts T env { ptr := dst_ptr.widen none, aligned := true } (.own 1) pVal (nonNullTy mk) -∗
      live_place_pts T env { ptr := src_ptr.widen none, aligned := true } dq_src pVal (.Ptr (.Raw mk)) -∗
      cfg_region_wp env TermPost tid exits { stack := callers ++ [{ fr with next_stmt := fr.next_stmt + 1 }], state := .Enabled, unwind_payloads := up }))
  have hno_src : (Ty.Ptr (.Raw mk)).hasNoSafePtrs = true := by simp [Ty.hasNoSafePtrs, PtrType.safePointee]
  have hno_dst : (nonNullTy mk).hasNoSafePtrs = true := by simp [nonNullTy, Ty.hasNoSafePtrs, PtrType.safePointee]
  have hnz_b : ((thin_ptr.widen ptrMeta).thin_pointer.addr == 0) = false := by simp [ThinPointer.widen, hnz]
  iapply (iwp_evalValue_unOp_cast_transmute_noSafePtrs (threadWP env TermPost) NoErrPost tid th env (nonNullTy mk) (.Load (.Local src)) hno_dst _ P0)
  · iintro ⟨Hdst, Hsrc, Hk⟩
    ihave Hld := iwp_evalValue_load_local_noSafePtrs_live (threadWP env TermPost) NoErrPost tid th env fr src (.Ptr (.Raw mk)) src_ptr dq_src pVal
      (Thread.curFrame_append_singleton callers fr .Enabled up) hfsrc hsrc hwf_src hno_src $$ Hsrc
    iapply IrisITree.wpi_wand $$ Hld; iintro %res2 ⟨%hres2, Hsrc'⟩; subst hres2; dsimp only
    obtain ⟨sz, bs, henc, hdec_raw, hlay⟩ := rawPtr_encode_decode_exists T hwide env.prog mk thin_ptr ptrMeta hwf_src hmk hmeta haddr
    have hdec_nn : OptionT.run (@Ty.decode T _ (BasicProvenance Unit) instBEqProd (nonNullTy mk) bs) = .ret (some pVal) := by
      unfold nonNullTy Ty.decode; rw [OptionT.run_bind, hdec_raw]; dsimp only [pVal]
      simp only [Option.elimM, Option.elim, Bind.bind, Specr.ITree.bind, OptionT.run, OptionT.mk, OptionT.pure, Pure.pure, Specr.ITree.pure, hnz_b, Bool.false_eq_true, ↓reduceIte]
    iexists (Target.ptrAlign T), (Target.ptrAlign T), sz, bs, pVal
    isplitr; { ipureintro; exact ⟨hlay, hlay, henc, ty_decode_basicProv_to_mem _ _ _ hdec_nn⟩ }
    isplitr; { iapply (val_valid_nonNull_of_bounds env mk thin_ptr ptrMeta hmk hmeta haddr hnz) }; iintro _
    isplitr; { ipureintro; exact ⟨rfl, hwide, hwf_dst⟩ }; isplitl [Hdst]; { iexact Hdst }
    isplitr; { iapply (val_valid_nonNull_of_bounds env mk thin_ptr ptrMeta hmk hmeta haddr hnz) }
    iintro Hdst'; iexists callers, fr; isplitr; { ipureintro; exact ⟨rfl, rfl⟩ }; iapply Hk $$ Hdst' Hsrc'
  · dsimp only [P0]; iframe Hdst Hsrc Hk

private theorem checkAbiCompat_raw_self (mk : PointerMetaKind) (hmk : mk = .None ∨ mk = .ElementCount) :
    checkAbiCompatibility (.Ptr (.Raw mk)) (.Ptr (.Raw mk)) = .ret true := by rw [checkAbiCompatibility.eq_def]; rcases hmk with rfl | rfl <;> rfl

private theorem checkAbiCompat_nonNull_self (mk : PointerMetaKind) (hmk : mk = .None ∨ mk = .ElementCount) :
    checkAbiCompatibility (nonNullTy mk) (nonNullTy mk) = .ret true := by
  unfold nonNullTy; rw [checkAbiCompatibility.eq_def]; dsimp only; rw [checkAbiCompatibility.eq_def]; dsimp only; rw [checkAbiCompatibility.eq_def]; rcases hmk with rfl | rfl <;> rfl

private theorem checkAbiCompat_usize_self (T : Type) [Target T] :
    checkAbiCompatibility (.Int (IntType.usizeTy T)) (.Int (IntType.usizeTy T)) = .ret true := by
  unfold checkAbiCompatibility IntType.usizeTy; dsimp only [BEq.beq]; cases Target.ptrSize T with | mk raw =>
  change Pure.pure (Signedness.Unsigned == Signedness.Unsigned && ({ raw := raw } : Size) == { raw := raw }) = ITree.ret true; congr 1; exact (Bool.and_eq_true _ _).mpr ⟨rfl, Nat.beq_refl raw⟩

private theorem usizeTy_layout?_exists {T : Type} [Target T] {prog : Program} (hwf : (Ty.Int (IntType.usizeTy T)).Wf T prog) :
    ∃ al, (Ty.Int (IntType.usizeTy T)).layout? T = some (.Sized (Target.ptrSize T) al) := by
  have hok : (Ty.Int (IntType.usizeTy T)).checkWf T prog = .ok () := by unfold Ty.Wf at hwf; cases hc : (Ty.Int (IntType.usizeTy T)).checkWf T prog with | ok _ => rfl | error _ => rw [hc] at hwf; cases hwf
  unfold Ty.checkWf at hok; obtain ⟨_, _, hlay_ok⟩ := wf_bind_ok _ _ _ hok
  have hdo : (do
      let some layout := (Ty.Int (IntType.usizeTy T)).layout? T | throwWf "Type: invalid layout"
      layout.checkWf T prog; layout.checkAligned
      ensureWfPure (layout.metaKind == (Ty.Int (IntType.usizeTy T)).metaKind) "Type::meta_kind() must match the Type::layout()'s kind") = Except.ok () := hlay_ok
  cases h : (IntType.usizeTy T).align? T with
  | none => have hnone : (Ty.Int (IntType.usizeTy T)).layout? T = none := by unfold Ty.layout?; rw [h]
            rw [hnone] at hdo; cases hdo
  | some al => exact ⟨al, by unfold Ty.layout?; rw [h]; rfl⟩

private theorem raw_wf_of_nonNull {T : Type} [Target T] {prog : Program} {mk : PointerMetaKind} (hwf : (nonNullTy mk).Wf T prog) : (Ty.Ptr (.Raw mk)).Wf T prog :=
  Ty.wf_patternedPrim T prog (.Ptr (.Raw mk)) .PatternedPtrNonNull hwf

private theorem rawPtrTy_layout?_none (T : Type) [Target T] : (Ty.Ptr (.Raw .None)).layout? T = some (.Sized (Target.ptrSize T) (Target.ptrAlign T)) := rfl
private theorem rawPtrTy_layout?_elem (T : Type) [Target T] : (Ty.Ptr (.Raw .ElementCount)).layout? T = some (.Sized ((Target.ptrSize T).mulNat 2) (Target.ptrAlign T)) := by
  unfold Ty.layout?; rw [ite_eq_right (by intro h; cases h)]
private theorem nonNullTy_layout?_none (T : Type) [Target T] : (nonNullTy .None).layout? T = some (.Sized (Target.ptrSize T) (Target.ptrAlign T)) := rfl
private theorem nonNullTy_layout?_elem (T : Type) [Target T] : (nonNullTy .ElementCount).layout? T = some (.Sized ((Target.ptrSize T).mulNat 2) (Target.ptrAlign T)) := by
  unfold nonNullTy Ty.layout?; exact rawPtrTy_layout?_elem T

private theorem ord_then_eq_loc (o : Ordering) : o.then .eq = o := by cases o <;> rfl

private instance : Std.OrientedOrd LocalName where
  eq_swap {a b} := by cases a with | mk ar => cases b with | mk br =>
    change (compare ar br).then .eq = ((compare br ar).then .eq).swap
    rw [ord_then_eq_loc, ord_then_eq_loc]; exact Std.OrientedOrd.eq_swap

private instance : Std.TransOrd LocalName where
  isLE_trans {a b c} hab hbc := by
    cases a with | mk ar => cases b with | mk br => cases c with | mk cr =>
    change Ordering.isLE ((compare ar br).then .eq) = true at hab
    change Ordering.isLE ((compare br cr).then .eq) = true at hbc
    change Ordering.isLE ((compare ar cr).then .eq) = true
    rw [ord_then_eq_loc] at hab hbc ⊢; exact Std.TransCmp.isLE_trans (cmp := compare) hab hbc

private instance : Std.LawfulEqOrd LocalName where
  compare_self {a} := by cases a with | mk ar => change (compare ar ar).then .eq = .eq; rw [ord_then_eq_loc]; exact Std.ReflOrd.compare_self
  eq_of_compare {a b} h := by cases a with | mk ar => cases b with | mk br =>
    change (compare ar br).then .eq = .eq at h; rw [ord_then_eq_loc] at h; congr 1; exact Std.LawfulEqOrd.eq_of_compare h

private theorem sm_get_none_of_perm_not_mem {K V : Type} [Ord K] [Std.LawfulEqOrd K]
    {m : SpecMap K V} {k : K} {live : List (K × V)} (hperm : m.entries.Perm live) (hnot : ∀ v, (k, v) ∉ live) : m.get k = none := by
  unfold SpecMap.get; cases h : m.entries.find? (fun p => compare p.1 k == .eq) with
  | none => rfl
  | some p => exfalso; have hmem := List.mem_of_find?_eq_some h; have heq := Std.LawfulEqOrd.eq_of_compare (beq_iff_eq.mp (List.find?_some (p := fun q : K × V => compare q.1 k == .eq) h))
              exact hnot p.2 (by have := hperm.subset hmem; rwa [← heq])

private theorem sm_get_of_mem_sorted {K V : Type} [Ord K] [Std.TransOrd K] [Std.LawfulEqOrd K]
    {m : SpecMap K V} {k : K} {v : V} (hs : specMapSorted m) (hin : (k, v) ∈ m.entries) : m.get k = some v := by
  cases m with | mk entries => induction entries with
  | nil => cases hin
  | cons hd tl ih =>
    rcases hd with ⟨ek, ev⟩; obtain ⟨hhead, htl⟩ := List.pairwise_cons.mp hs; simp only [SpecMap.get, List.find?]
    rcases List.mem_cons.mp hin with hhd | htl_mem
    · obtain ⟨rfl, rfl⟩ := Prod.mk.inj hhd; simp [Std.ReflOrd.compare_self]
    · have hlt : compare ek k = .lt := beq_iff_eq.mp (hhead (k, v) htl_mem); simp only [hlt]; exact ih htl htl_mem

private theorem sm_get_of_perm_sorted {K V : Type} [Ord K] [Std.TransOrd K] [Std.LawfulEqOrd K]
    {m : SpecMap K V} {k : K} {v : V} {live : List (K × V)} (hs : specMapSorted m) (hperm : m.entries.Perm live) (hmem : (k, v) ∈ live) : m.get k = some v :=
  sm_get_of_mem_sorted hs (hperm.symm.subset hmem)

private theorem sm_remove_cons {K V : Type} [Ord K] (k ek : K) (ev : V) (tl : List (K × V)) :
    (SpecMap.mk ((ek, ev) :: tl)).remove k =
      match compare k ek with
      | .lt => (none, ⟨(ek, ev) :: tl⟩)
      | .eq => (some ev, ⟨tl⟩)
      | .gt => let res := (SpecMap.mk tl).remove k; (res.1, ⟨(ek, ev) :: res.2.entries⟩) := by
  unfold SpecMap.remove; dsimp only; conv => lhs; arg 1; arg 1; whnf
  conv => lhs; arg 2; arg 1; arg 1; whnf
  cases compare k ek <;> rfl

private theorem sm_remove_perm_of_sorted {K V : Type} [Ord K] [Std.OrientedOrd K] [Std.LawfulEqOrd K]
    (m : SpecMap K V) (k : K) (v : V) (hs : specMapSorted m) (hget : m.get k = some v) :
    (m.remove k).1 = some v ∧ specMapSorted (m.remove k).2 ∧ m.entries.Perm ((k, v) :: (m.remove k).2.entries) := by
  cases m with | mk entries => induction entries with
  | nil => simp [SpecMap.get] at hget
  | cons hd tl ih =>
    rcases hd with ⟨ek, ev⟩; obtain ⟨hhead, htl⟩ := List.pairwise_cons.mp hs; rw [sm_remove_cons]
    cases hcmp : compare k ek with
    | lt =>
      exfalso; cases hf : List.find? (fun p => compare p.1 k == .eq) ((ek, ev) :: tl) with
      | none => simp [SpecMap.get, hf] at hget
      | some p =>
        have hin := List.mem_of_find?_eq_some hf; have heq := Std.LawfulEqOrd.eq_of_compare (beq_iff_eq.mp (List.find?_some (p := fun q : K × V => compare q.1 k == .eq) hf))
        rcases List.mem_cons.mp hin with h0 | h1
        · subst h0; dsimp only at heq; subst heq; rw [Std.ReflOrd.compare_self] at hcmp; cases hcmp
        · have h2 : compare ek _ = .lt := beq_iff_eq.mp (hhead _ h1); rw [heq] at h2
          have hsw := Std.OrientedOrd.eq_swap (a := k) (b := ek); rw [hcmp] at hsw; rw [h2] at hsw; cases hsw
    | eq => have heq := Std.LawfulEqOrd.eq_of_compare hcmp; subst heq; simp only [SpecMap.get, List.find?, Std.ReflOrd.compare_self, beq_self_eq_true] at hget
            injection hget with hp; subst hp; exact ⟨rfl, htl, List.Perm.refl _⟩
    | gt =>
      have hne : (compare ek k == .eq) = false := by have hsw := Std.OrientedOrd.eq_swap (a := ek) (b := k); rw [hcmp] at hsw; simp [hsw]
      obtain ⟨h1, _, h3⟩ := ih htl (by simpa [SpecMap.get, List.find?, hne] using hget)
      refine ⟨h1, ?_, (List.Perm.cons (ek, ev) h3).trans (List.Perm.swap (k, v) (ek, ev) _)⟩
      have hsr := specMapSorted_remove (SpecMap.mk ((ek, ev) :: tl)) k hs; rw [sm_remove_cons, hcmp] at hsr; exact hsr

/-- Generic `StorageLive loc` step preserving `List.Perm` and `specMapSorted`. -/
private theorem step_storageLive_perm {T : Type} [Target T] {hlc : HasLC} {GF : BundledGFunctors} [InvGS_gen hlc GF]
    [BasicMemGS T GF] [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF]
    (env : GlobalEnv (BasicMem T)) (TermPost : TerminationInfo → IProp GF) (tid : ThreadId)
    (exits : BbName → Thread (BasicMem T) → IProp GF) (callers : SpecList (StackFrame (BasicMem T)))
    (fr : StackFrame (BasicMem T)) (up : SpecList (ThinPointer (BasicProvenance Unit)))
    (blk : BasicBlock) (loc : LocalName) (ty : Ty) (size : Size) (align : Align) (live : List (LocalName × ThinPointer (BasicProvenance Unit)))
    (hblk : fr.func.blocks.get fr.next_block = some blk) (hne : (fr.next_stmt == blk.statements.len) = false)
    (hstmt : blk.statements.indexAtM fr.next_stmt = .ret (.StorageLive loc)) (hfty : fr.func.locals.get loc = some ty)
    (hlay : ty.layout? T = some (.Sized size align)) (hsz : Target.validSize T size = true)
    (hsorted : specMapSorted fr.locals) (hperm : List.Perm fr.locals.entries live) (hnotmem : ∀ p, (loc, p) ∉ live) :
    iprop(▷ (∀ ptr id (locals' : SpecMap LocalName (ThinPointer (BasicProvenance Unit))),
        ⌜ptr.provenance = some (id, ()) ∧ ptr.addr > 0 ∧ align.isAligned ptr.addr = true ∧ SpecInt.inBounds (ptr.addr + size.bytes) .Unsigned (Target.ptrSize T) = true⌝ -∗
        ⌜specMapSorted locals' ∧ List.Perm locals'.entries ((loc, ptr) :: live)⌝ -∗
        stackSlotTok T id .Stack ptr.addr size align -∗ live_place_pts_uninit T env { ptr := ptr.widen none, aligned := true } (.own 1) ty -∗
        cfg_region_wp env TermPost tid exits { stack := callers ++ [{ fr with locals := locals', next_stmt := fr.next_stmt + 1 }], state := .Enabled, unwind_payloads := up })) ⊢@{IProp GF}
      cfg_region_wp env TermPost tid exits { stack := callers ++ [fr], state := .Enabled, unwind_payloads := up } := by
  have hnone : fr.locals.get loc = none := sm_get_none_of_perm_not_mem hperm hnotmem
  iintro Hcont; iapply (live_wp_storageLive_fresh env TermPost tid exits callers fr up blk loc ty size align hblk hne hstmt hfty hlay hnone hsz)
  inext; iintro %id %addr %⟨hgt, hal, hinb⟩ Htok Hun
  let ptr : ThinPointer (BasicProvenance Unit) := { addr := addr, provenance := some (id, ()) }
  iapply Hcont $$ %ptr %id %(fr.locals.insertOnly loc ptr) [] [] Htok Hun
  · ipureintro; exact ⟨rfl, hgt, hal, hinb⟩
  · ipureintro; exact ⟨specMapSorted_insertOnly fr.locals loc ptr hsorted, (specMap_perm_insertOnly_of_get_none fr.locals loc ptr hnone).trans (List.Perm.cons (loc, ptr) hperm)⟩

/-- Generic `StorageDead loc` step preserving `List.Perm` and `specMapSorted`. -/
private theorem step_storageDead_perm {T : Type} [Target T] {hlc : HasLC} {GF : BundledGFunctors} [InvGS_gen hlc GF]
    [BasicMemGS T GF] [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF]
    (env : GlobalEnv (BasicMem T)) (TermPost : TerminationInfo → IProp GF) (tid : ThreadId)
    (exits : BbName → Thread (BasicMem T) → IProp GF) (callers : SpecList (StackFrame (BasicMem T)))
    (fr : StackFrame (BasicMem T)) (up : SpecList (ThinPointer (BasicProvenance Unit)))
    (blk : BasicBlock) (loc : LocalName) (ptr : ThinPointer (BasicProvenance Unit)) (ty : Ty) (id : AllocId) (sz : Size) (al : Align)
    (live rest : List (LocalName × ThinPointer (BasicProvenance Unit)))
    (hblk : fr.func.blocks.get fr.next_block = some blk) (hne : (fr.next_stmt == blk.statements.len) = false)
    (hstmt : blk.statements.indexAtM fr.next_stmt = .ret (.StorageDead loc)) (hfty : fr.func.locals.get loc = some ty)
    (hlay : ty.layout? T = some (.Sized sz al)) (hprov : ptr.provenance = some (id, ()))
    (hsorted : specMapSorted fr.locals) (hperm : List.Perm fr.locals.entries live) (hperm_live : List.Perm live ((loc, ptr) :: rest)) :
    iprop(▷ (stackSlotTok T id .Stack ptr.addr sz al ∗ live_place_pts_uninit T env { ptr := ptr.widen none, aligned := true } (.own 1) ty ∗
        (∀ (locals' : SpecMap LocalName (ThinPointer (BasicProvenance Unit))), ⌜specMapSorted locals' ∧ List.Perm locals'.entries rest⌝ -∗
         cfg_region_wp env TermPost tid exits { stack := callers ++ [{ fr with locals := locals', next_stmt := fr.next_stmt + 1 }], state := .Enabled, unwind_payloads := up }))) ⊢@{IProp GF}
      cfg_region_wp env TermPost tid exits { stack := callers ++ [fr], state := .Enabled, unwind_payloads := up } := by
  have hget : fr.locals.get loc = some ptr := sm_get_of_perm_sorted hsorted hperm (hperm_live.mem_iff.mpr (List.mem_cons_self ..))
  obtain ⟨hrem1, hsorted', hperm_rem⟩ := sm_remove_perm_of_sorted fr.locals loc ptr hsorted hget
  let locals' := (fr.locals.remove loc).2
  iintro ⟨Htok, Hun, Hk⟩
  iapply (live_wp_storageDead_slot_res env TermPost tid exits callers fr up blk loc ptr locals' hblk hne hstmt (Prod.ext hrem1 rfl))
  inext; isplitl [Htok Hun]
  · iapply (live_local_slot_res_of_uninit env fr.func loc ptr id sz al ty hfty hlay hprov); iframe Htok Hun
  · iapply Hk $$ %locals'; ipureintro; exact ⟨hsorted', ((hperm_rem.symm.trans hperm).trans hperm_live).cons_inv⟩

private theorem enter_fn_spec {T : Type} [Target T] {hlc : HasLC} {GF : BundledGFunctors} [InvGS_gen hlc GF]
    [BasicMemGS T GF] [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF]
    (env : GlobalEnv (BasicMem T)) (TermPost : TerminationInfo → IProp GF) (func : Function)
    (Pre : SpecList (MrValue × Ty) → IProp GF) (Post : MrValue → IProp GF)
    (Henter : ∀ (tid : ThreadId) (callers : SpecList (StackFrame (BasicMem T))) (caller_fr : StackFrame (BasicMem T)) (nb : BbName) (ub : Option BbName)
      (caller_ret_ptr : ThinPointer (BasicProvenance Unit)) (up : SpecList (ThinPointer (BasicProvenance Unit)))
      (fr_locals : SpecMap LocalName (ThinPointer (BasicProvenance Unit))) (ret_ptr : ThinPointer (BasicProvenance Unit))
      (arg_ptrs : List (ThinPointer (BasicProvenance Unit))) (args : SpecList (MrValue × Ty)) (callee_ret_ty : Ty),
      func.locals.get func.ret = some callee_ret_ty → fr_locals.entries.Perm ((func.ret, ret_ptr) :: List.zip func.args arg_ptrs) →
        List.length func.args = List.length args → arg_ptrs.length = List.length args → specMapSorted fr_locals →
        have callee_fr : StackFrame (BasicMem T) := ⟨func, fr_locals, StackPopAction.BackToCaller (some nb) ub caller_ret_ptr, func.start, 0, ()⟩;
        (Pre args ∗ live_frame_ret_pts T env callee_fr ret_ptr callee_ret_ty ∗ live_frame_args_pts T env callee_fr func.args arg_ptrs args ∗
          live_place_pts_uninit T env { ptr := caller_ret_ptr.widen none, aligned := true } (.own 1) callee_ret_ty ∗
          ∀ ret_val caller_th', ⌜({ stack := callers ++ [caller_fr], state := .Enabled, unwind_payloads := up } : Thread (BasicMem T)).jumpToBlock nb = .ret caller_th'⌝ -∗
            Post ret_val -∗ live_place_pts T env { ptr := caller_ret_ptr.widen none, aligned := true } (.own 1) ret_val callee_ret_ty -∗ threadWP env TermPost tid caller_th') ⊢
          cfg_region_wp env TermPost tid (fun _ _ => iprop(False)) { stack := callers ++ [caller_fr] ++ [callee_fr], state := .Enabled, unwind_payloads := up }) :
    ⊢ live_fn_spec env TermPost func Pre Post := by
  unfold live_fn_spec; imodintro; iintro %tid %callers %caller_fr %nb %ub %caller_ret_ptr %st %up
  iapply live_fn_wp_enter_cfg; exact Henter tid callers caller_fr nb ub caller_ret_ptr up

private theorem enter_fn_spec_ctx {T : Type} [Target T] {hlc : HasLC} {GF : BundledGFunctors} [InvGS_gen hlc GF]
    [BasicMemGS T GF] [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF]
    (env : GlobalEnv (BasicMem T)) (TermPost : TerminationInfo → IProp GF) (func : Function)
    (Pre : SpecList (MrValue × Ty) → IProp GF) (Post : MrValue → IProp GF) (Δ : IProp GF) [Persistent Δ]
    (Henter : ∀ (tid : ThreadId) (callers : SpecList (StackFrame (BasicMem T))) (caller_fr : StackFrame (BasicMem T)) (nb : BbName) (ub : Option BbName)
      (caller_ret_ptr : ThinPointer (BasicProvenance Unit)) (up : SpecList (ThinPointer (BasicProvenance Unit)))
      (fr_locals : SpecMap LocalName (ThinPointer (BasicProvenance Unit))) (ret_ptr : ThinPointer (BasicProvenance Unit))
      (arg_ptrs : List (ThinPointer (BasicProvenance Unit))) (args : SpecList (MrValue × Ty)) (callee_ret_ty : Ty),
      func.locals.get func.ret = some callee_ret_ty → fr_locals.entries.Perm ((func.ret, ret_ptr) :: List.zip func.args arg_ptrs) →
        List.length func.args = List.length args → arg_ptrs.length = List.length args → specMapSorted fr_locals →
        have callee_fr : StackFrame (BasicMem T) := ⟨func, fr_locals, StackPopAction.BackToCaller (some nb) ub caller_ret_ptr, func.start, 0, ()⟩;
        (Δ ∗ Pre args ∗ live_frame_ret_pts T env callee_fr ret_ptr callee_ret_ty ∗ live_frame_args_pts T env callee_fr func.args arg_ptrs args ∗
          live_place_pts_uninit T env { ptr := caller_ret_ptr.widen none, aligned := true } (.own 1) callee_ret_ty ∗
          ∀ ret_val caller_th', ⌜({ stack := callers ++ [caller_fr], state := .Enabled, unwind_payloads := up } : Thread (BasicMem T)).jumpToBlock nb = .ret caller_th'⌝ -∗
            Post ret_val -∗ live_place_pts T env { ptr := caller_ret_ptr.widen none, aligned := true } (.own 1) ret_val callee_ret_ty -∗ threadWP env TermPost tid caller_th') ⊢
          cfg_region_wp env TermPost tid (fun _ _ => iprop(False)) { stack := callers ++ [caller_fr] ++ [callee_fr], state := .Enabled, unwind_payloads := up }) :
    Δ ⊢ live_fn_spec env TermPost func Pre Post := by
  iintro #HΔ
  have hbase : ⊢ live_fn_spec env TermPost func (fun args => iprop(Δ ∗ Pre args)) Post := by
    iapply enter_fn_spec; intro tid callers caller_fr nb ub caller_ret_ptr up fr_locals ret_ptr arg_ptrs args callee_ret_ty hret hperm hlen1 hlen2 hsorted
    iintro ⟨⟨HΔ', Hpre⟩, Hret, Hargs, HdstU, Hcont⟩
    iapply (Henter tid callers caller_fr nb ub caller_ret_ptr up fr_locals ret_ptr arg_ptrs args callee_ret_ty hret hperm hlen1 hlen2 hsorted)
    iframe HΔ' Hpre Hret Hargs HdstU Hcont
  ihave #H := hbase; unfold live_fn_spec live_fn_wp; imodintro
  iintro %tid %callers %caller_fr %nb %ub %caller_ret_ptr %st %up %callee_fr %ret_ptr %arg_ptrs %args %callee_ret_ty Hmeta Hpre Hret Hargs HdstU Hcont
  iapply H $$ Hmeta [Hpre] Hret Hargs HdstU Hcont; isplitr; · iexact HΔ
  iexact Hpre

/-- `core::ub_checks::check_language_ub::runtime` (`arc mono #152`, `bbs=6`): always returns `.Bool false`. -/
theorem live_fn_spec_checkLanguageUb_false
    {T : Type} [Target T] {hlc : HasLC} {GF : BundledGFunctors} [InvGS_gen hlc GF]
    [BasicMemGS T GF] [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF] (hwide : Target.WidePtrWf T)
    (env : GlobalEnv (BasicMem T)) (TermPost : TerminationInfo → IProp GF)
    (func : Function) (ret t1 : LocalName) (b0 b1 b2 b3 b4 b5 : BbName)
    (hwf : func.Wf T env.prog) (hargs : func.args = []) (hret : func.ret = ret) (hstart : func.start = b0)
    (hdist10 : t1 ≠ ret) (hfret : func.locals.get ret = some .Bool) (hft1 : func.locals.get t1 = some .Bool)
    (hbb0 : func.blocks.get b0 = some ⟨[], .Goto b1, .Regular⟩)
    (hbb1 : func.blocks.get b1 = some ⟨[.StorageLive t1, .Assign (.Local t1) (.Constant (.Bool true) .Bool)],
      .Switch (.UnOp (.Cast (.Transmute (.Int u8IntTy))) (.Load (.Local t1))) ⟨[(0, b3)]⟩ b2, .Regular⟩)
    (hbb2 : func.blocks.get b2 = some ⟨[], .Goto b4, .Regular⟩)
    (hbb4 : func.blocks.get b4 = some ⟨[.Assign (.Local ret) (.Constant (.Bool false) .Bool)], .Goto b5, .Regular⟩)
    (hbb5 : func.blocks.get b5 = some ⟨[.StorageDead t1], .Return, .Regular⟩) :
    ⊢ live_fn_spec env TermPost func (fun args => iprop(⌜args = []⌝)) (fun ret_val => iprop(⌜ret_val = .Bool false⌝)) := by
  iapply enter_fn_spec; intro tid callers caller_fr nb ub caller_ret_ptr up fr_locals ret_ptr arg_ptrs args callee_ret_ty hret_ty hperm hlen1 hlen2 hsorted callee_fr
  rw [hret, hfret] at hret_ty; cases hret_ty; iintro ⟨%hargs_eq, Hret_fr, _, HdstU, Hcont⟩; subst hargs_eq
  rcases arg_ptrs with _ | ⟨_, _⟩ <;> simp at hlen2
  have hwf_b : Ty.Wf T env.prog .Bool := (Function.wf_locals_get hwf hfret).1
  have hlay_b : Ty.layout? T .Bool = some (.Sized (Size.fromBytesConst 1) Align.ONE) := rfl
  have hsz_b : Target.validSize T (Size.fromBytesConst 1) = true := ty_wf_layout_sized_validSize T env.prog .Bool _ _ hwf_b hlay_b
  icases live_frame_ret_pts_unpack env callee_fr ret_ptr .Bool (Size.fromBytesConst 1) Align.ONE hlay_b $$ Hret_fr with ⟨%id0, %⟨_, hprov0, _, _⟩, Htok0, Hun0⟩
  have hperm0 : List.Perm fr_locals.entries [(ret, ret_ptr)] := by simpa [hret, hargs] using hperm
  dsimp only [callee_fr]; rw [hstart]
  iapply live_wp_goto <;> (first | exact hbb0 | rfl | skip)
  inext; dsimp only [StackFrame.jumpToBlock]
  iapply (step_storageLive_perm env TermPost _ _ _ _ up _ t1 .Bool (Size.fromBytesConst 1) Align.ONE [(ret, ret_ptr)]) <;>
    (first | exact hbb1 | rfl | exact hft1 | exact hlay_b | exact hsz_b | exact hsorted | exact hperm0 | (intro _ hm; simp [hdist10] at hm) | skip)
  inext; iintro %p1 %id1 %locs1 %⟨hprov1, _, _, _⟩ %⟨hsorted1, hperm1⟩ Htok1 Hun1; dsimp only
  iapply (live_wp_assign_const_bool_uninit hwide env TermPost _ _ _ _ up _ t1 true p1) <;>
    (first | exact hbb1 | rfl | exact hft1 | exact sm_get_of_perm_sorted hsorted1 hperm1 (by simp) | exact hwf_b | skip)
  inext; isplitl [Hun1]; { iexact Hun1 }; iintro Hp1; dsimp only
  iapply (live_wp_switch_bool_transmute env TermPost _ _ _ _ up _ t1 ⟨[(0, b3)]⟩ b2 b2 b3 p1 (.own 1) true) <;>
    (first | exact hbb1 | rfl | exact hft1 | exact sm_get_of_perm_sorted hsorted1 hperm1 (by simp) | exact hwf_b | skip)
  inext; isplitl [Hp1]; { iexact Hp1 }; isplit
  · iintro _ Hp1; dsimp only [StackFrame.jumpToBlock]
    iapply live_wp_goto <;> (first | exact hbb2 | rfl | skip)
    inext; dsimp only [StackFrame.jumpToBlock]
    iapply (live_wp_assign_const_bool_uninit hwide env TermPost _ _ _ _ up _ ret false ret_ptr) <;>
      (first | exact hbb4 | rfl | exact hfret | exact sm_get_of_perm_sorted hsorted1 hperm1 (by simp) | exact hwf_b | skip)
    inext; isplitl [Hun0]; { iexact Hun0 }; iintro Hp0; dsimp only
    iapply live_wp_goto <;> (first | exact hbb4 | rfl | skip)
    inext; dsimp only [StackFrame.jumpToBlock]
    iapply (step_storageDead_perm env TermPost _ _ _ _ up _ t1 p1 .Bool id1 (Size.fromBytesConst 1) Align.ONE [(t1, p1), (ret, ret_ptr)] [(ret, ret_ptr)]) <;>
      (first | exact hbb5 | rfl | exact hft1 | exact hlay_b | exact hprov1 | exact hsorted1 | exact hperm1 | exact List.Perm.refl _ | skip)
    inext; isplitl [Htok1]; · iexact Htok1
    isplitl [Hp1]; · iapply (live_place_pts_to_uninit env _ (.own 1) (.Bool true) .Bool) $$ Hp1
    iintro %locs2 %⟨hsorted2, hperm2⟩
    iapply (live_wp_return_fn_live hwide env TermPost _ _ caller_fr _ callers up _ _ _
      caller_ret_ptr ret_ptr .Bool (.Bool false) id0 (Size.fromBytesConst 1) Align.ONE [] (fun ret_val => iprop(⌜ret_val = .Bool false⌝))) <;>
      (first | exact hbb5 | rfl | (rw [hret]; exact hfret) | (rw [hret]; exact sm_get_of_perm_sorted hsorted2 hperm2 (by simp)) |
        (rw [hret]; exact hperm2) | exact hprov0 | exact hlay_b | exact hwf_b | (simp [Ty.hasNoSafePtrs]; done) | skip)
    iframe Htok0 Hp0 HdstU Hcont; isplitr; · simp only [listSep]; iempintro
    ipureintro; rfl
  · iintro %hfalse _; cases hfalse

private theorem enter_1arg_fn_spec_ctx {T : Type} [Target T] {hlc : HasLC} {GF : BundledGFunctors} [InvGS_gen hlc GF]
    [BasicMemGS T GF] [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF]
    (env : GlobalEnv (BasicMem T)) (TermPost : TerminationInfo → IProp GF)
    (func : Function) (ret a0 : LocalName) (b0 : BbName) (a0Ty retTy : Ty) (asz rsz : Size) (aal ral : Align)
    (inVal : MrValue) (Pre : SpecList (MrValue × Ty) → IProp GF) (Post : MrValue → IProp GF) (Δ Extra : IProp GF) [Persistent Δ]
    (hargs : func.args = [a0]) (hret : func.ret = ret) (hstart : func.start = b0)
    (hfret : func.locals.get ret = some retTy) (hfa0 : func.locals.get a0 = some a0Ty)
    (hlay_a : a0Ty.layout? T = some (.Sized asz aal)) (hlay_r : retTy.layout? T = some (.Sized rsz ral))
    (Hpre_link : ∀ args, Pre args ⊢ ⌜args = [(inVal, a0Ty)]⌝ ∗ Extra)
    (Henter : ∀ (tid : ThreadId) (callers : SpecList (StackFrame (BasicMem T))) (caller_fr : StackFrame (BasicMem T)) (nb : BbName) (ub : Option BbName)
      (caller_ret_ptr : ThinPointer (BasicProvenance Unit)) (up : SpecList (ThinPointer (BasicProvenance Unit)))
      (fr_locals : SpecMap LocalName (ThinPointer (BasicProvenance Unit))) (ret_ptr p0 : ThinPointer (BasicProvenance Unit)) (id_ret id0 : AllocId),
      ret_ptr.provenance = some (id_ret, ()) → p0.provenance = some (id0, ()) → specMapSorted fr_locals → List.Perm fr_locals.entries [(ret, ret_ptr), (a0, p0)] →
        (Δ ∗ Extra ∗ stackSlotTok T id_ret .Stack ret_ptr.addr rsz ral ∗ live_place_pts_uninit T env { ptr := ret_ptr.widen none, aligned := true } (.own 1) retTy ∗
          stackSlotTok T id0 .Stack p0.addr asz aal ∗ live_place_pts T env { ptr := p0.widen none, aligned := true } (.own 1) inVal a0Ty ∗
          live_place_pts_uninit T env { ptr := caller_ret_ptr.widen none, aligned := true } (.own 1) retTy ∗
          ∀ ret_val caller_th', ⌜({ stack := callers ++ [caller_fr], state := .Enabled, unwind_payloads := up } : Thread (BasicMem T)).jumpToBlock nb = .ret caller_th'⌝ -∗
            Post ret_val -∗ live_place_pts T env { ptr := caller_ret_ptr.widen none, aligned := true } (.own 1) ret_val retTy -∗ threadWP env TermPost tid caller_th') ⊢
          cfg_region_wp env TermPost tid (fun _ _ => iprop(False))
            { stack := callers ++ [caller_fr] ++ [⟨func, fr_locals, StackPopAction.BackToCaller (some nb) ub caller_ret_ptr, b0, 0, ()⟩], state := .Enabled, unwind_payloads := up }) :
    Δ ⊢ live_fn_spec env TermPost func Pre Post := by
  iapply enter_fn_spec_ctx; intro tid callers caller_fr nb ub caller_ret_ptr up fr_locals ret_ptr arg_ptrs args callee_ret_ty hret_ty hperm hlen1 hlen2 hsorted callee_fr
  rw [hret, hfret] at hret_ty; cases hret_ty; iintro ⟨#HΔ, Hpre, Hret_fr, Hargs_fr, HdstU, Hcont⟩
  icases (Hpre_link args) $$ Hpre with ⟨%hargs_eq, Hext⟩; subst hargs_eq
  rcases arg_ptrs with _ | ⟨p0, _ | _⟩
  · cases hlen2
  · icases live_frame_ret_pts_unpack env callee_fr ret_ptr retTy rsz ral hlay_r $$ Hret_fr with ⟨%id_ret, %⟨_, hprov_ret, _, _⟩, Htok_ret, Hun_ret⟩
    icases live_frame_args_pts_cons env callee_fr func.args a0 [] hargs p0 [] (inVal, a0Ty) [] $$ Hargs_fr with ⟨Harg0, _⟩
    icases live_frame_arg_pts_unpack env callee_fr a0 p0 inVal a0Ty a0Ty asz aal hfa0 hlay_a $$ Harg0 with ⟨%id0, %⟨_, _, hprov0, _, _, _⟩, Htok0, Hp0⟩
    dsimp only [callee_fr]; rw [hstart]
    iapply (Henter tid callers caller_fr nb ub caller_ret_ptr up fr_locals ret_ptr p0 id_ret id0 hprov_ret hprov0 hsorted (by simpa [hret, hargs] using hperm))
    iframe HΔ Hext Htok_ret Hun_ret Htok0 Hp0 HdstU Hcont
  · simp only [List.length_cons, List.length_nil] at hlen2; omega

private theorem step_dead_uninit {T : Type} [Target T] {hlc : HasLC} {GF : BundledGFunctors} [InvGS_gen hlc GF]
    [BasicMemGS T GF] [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF]
    (env : GlobalEnv (BasicMem T)) (TermPost : TerminationInfo → IProp GF) (tid : ThreadId)
    (callers : SpecList (StackFrame (BasicMem T))) (func : Function) (locs : SpecMap LocalName (ThinPointer (BasicProvenance Unit)))
    (spa : StackPopAction (BasicProvenance Unit)) (up : SpecList (ThinPointer (BasicProvenance Unit)))
    (tmp : LocalName) (ptmp : ThinPointer (BasicProvenance Unit)) (tmpTy : Ty) (idtmp : AllocId) (tsz : Size) (tal : Align)
    (b_cur : BbName) (next_stmt : Int) (rest : List (LocalName × ThinPointer (BasicProvenance Unit)))
    (blk : BasicBlock) (hbb : func.blocks.get b_cur = some blk) (hne : (next_stmt == blk.statements.len) = false)
    (hstmt : blk.statements.indexAtM next_stmt = .ret (.StorageDead tmp)) (hftmp : func.locals.get tmp = some tmpTy)
    (hlay : tmpTy.layout? T = some (.Sized tsz tal)) (hprov : ptmp.provenance = some (idtmp, ()))
    (hsorted : specMapSorted locs) (hperm : List.Perm locs.entries ((tmp, ptmp) :: rest)) :
    stackSlotTok T idtmp .Stack ptmp.addr tsz tal ∗ live_place_pts_uninit T env { ptr := ptmp.widen none, aligned := true } (.own 1) tmpTy ∗
    (∀ locs', ⌜specMapSorted locs' ∧ List.Perm locs'.entries rest⌝ -∗
      cfg_region_wp env TermPost tid (fun _ _ => iprop(False)) { stack := callers ++ [⟨func, locs', spa, b_cur, next_stmt + 1, ()⟩], state := .Enabled, unwind_payloads := up }) ⊢
      cfg_region_wp env TermPost tid (fun _ _ => iprop(False)) { stack := callers ++ [⟨func, locs, spa, b_cur, next_stmt, ()⟩], state := .Enabled, unwind_payloads := up } := by
  iintro ⟨Htok, Hunt, Hk⟩
  iapply (step_storageDead_perm env TermPost _ _ _ _ up _ tmp ptmp tmpTy idtmp tsz tal ((tmp, ptmp) :: rest) rest) <;>
    (first | exact hbb | rfl | exact hne | exact hstmt | exact hftmp | exact hlay | exact hprov | exact hsorted | exact hperm | exact List.Perm.refl _ | skip)
  inext; isplitl [Htok]; { iexact Htok }; isplitl [Hunt]; { iexact Hunt }; iintro %locs' %hp; iapply Hk; ipureintro; exact hp

private theorem step_dead_pts {T : Type} [Target T] {hlc : HasLC} {GF : BundledGFunctors} [InvGS_gen hlc GF]
    [BasicMemGS T GF] [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF]
    (env : GlobalEnv (BasicMem T)) (TermPost : TerminationInfo → IProp GF) (tid : ThreadId)
    (callers : SpecList (StackFrame (BasicMem T))) (func : Function) (locs : SpecMap LocalName (ThinPointer (BasicProvenance Unit)))
    (spa : StackPopAction (BasicProvenance Unit)) (up : SpecList (ThinPointer (BasicProvenance Unit)))
    (tmp : LocalName) (ptmp : ThinPointer (BasicProvenance Unit)) (tmpTy : Ty) (v : MrValue) (idtmp : AllocId) (tsz : Size) (tal : Align)
    (b_cur : BbName) (next_stmt : Int) (rest : List (LocalName × ThinPointer (BasicProvenance Unit)))
    (blk : BasicBlock) (hbb : func.blocks.get b_cur = some blk) (hne : (next_stmt == blk.statements.len) = false)
    (hstmt : blk.statements.indexAtM next_stmt = .ret (.StorageDead tmp)) (hftmp : func.locals.get tmp = some tmpTy)
    (hlay : tmpTy.layout? T = some (.Sized tsz tal)) (hprov : ptmp.provenance = some (idtmp, ()))
    (hsorted : specMapSorted locs) (hperm : List.Perm locs.entries ((tmp, ptmp) :: rest)) :
    stackSlotTok T idtmp .Stack ptmp.addr tsz tal ∗ live_place_pts T env { ptr := ptmp.widen none, aligned := true } (.own 1) v tmpTy ∗
    (∀ locs', ⌜specMapSorted locs' ∧ List.Perm locs'.entries rest⌝ -∗
      cfg_region_wp env TermPost tid (fun _ _ => iprop(False)) { stack := callers ++ [⟨func, locs', spa, b_cur, next_stmt + 1, ()⟩], state := .Enabled, unwind_payloads := up }) ⊢
      cfg_region_wp env TermPost tid (fun _ _ => iprop(False)) { stack := callers ++ [⟨func, locs, spa, b_cur, next_stmt, ()⟩], state := .Enabled, unwind_payloads := up } := by
  iintro ⟨Htok, Hpt, Hk⟩; ihave Hunt := (live_place_pts_to_uninit env _ (.own 1) v tmpTy) $$ Hpt
  iapply (step_dead_uninit env TermPost tid callers func locs spa up tmp ptmp tmpTy idtmp tsz tal b_cur next_stmt rest blk hbb hne hstmt hftmp hlay hprov hsorted hperm)
  iframe Htok Hunt Hk

private theorem step_ret_1arg {T : Type} [Target T] {hlc : HasLC} {GF : BundledGFunctors} [InvGS_gen hlc GF]
    [BasicMemGS T GF] [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF] (hwide : Target.WidePtrWf T)
    (env : GlobalEnv (BasicMem T)) (TermPost : TerminationInfo → IProp GF) (tid : ThreadId)
    (caller_fr : StackFrame (BasicMem T)) (func : Function) (callers : SpecList (StackFrame (BasicMem T)))
    (up : SpecList (ThinPointer (BasicProvenance Unit))) (ret a0 : LocalName) (ret_ptr p0 caller_ret_ptr : ThinPointer (BasicProvenance Unit))
    (nb : BbName) (ub : Option BbName) (a0Ty retTy : Ty) (inVal outVal : MrValue)
    (id_ret id0 : AllocId) (asz rsz : Size) (aal ral : Align) (b_cur : BbName) (next_stmt : Int)
    (locs : SpecMap LocalName (ThinPointer (BasicProvenance Unit)))
    (hret : func.ret = ret) (hfret : func.locals.get ret = some retTy) (hfa0 : func.locals.get a0 = some a0Ty)
    (hlay_a : a0Ty.layout? T = some (.Sized asz aal)) (hlay_r : retTy.layout? T = some (.Sized rsz ral))
    (hno_r : retTy.hasNoSafePtrs = true) (hwf_r : retTy.Wf T env.prog)
    (hprov_ret : ret_ptr.provenance = some (id_ret, ())) (hprov0 : p0.provenance = some (id0, ()))
    (hsorted : specMapSorted locs) (hperm : List.Perm locs.entries [(ret, ret_ptr), (a0, p0)])
    (blk : BasicBlock) (hbb : func.blocks.get b_cur = some blk) (heq_ret : (next_stmt == blk.statements.len) = true) (hterm : blk.terminator = .Return) :
    stackSlotTok T id_ret .Stack ret_ptr.addr rsz ral ∗ live_place_pts T env { ptr := ret_ptr.widen none, aligned := true } (.own 1) outVal retTy ∗
    stackSlotTok T id0 .Stack p0.addr asz aal ∗ live_place_pts T env { ptr := p0.widen none, aligned := true } (.own 1) inVal a0Ty ∗
    live_place_pts_uninit T env { ptr := caller_ret_ptr.widen none, aligned := true } (.own 1) retTy ∗
    (∀ ret_val caller_th', ⌜({ stack := callers ++ [caller_fr], state := .Enabled, unwind_payloads := up } : Thread (BasicMem T)).jumpToBlock nb = .ret caller_th'⌝ -∗
      ⌜ret_val = outVal⌝ -∗ live_place_pts T env { ptr := caller_ret_ptr.widen none, aligned := true } (.own 1) ret_val retTy -∗ threadWP env TermPost tid caller_th') ⊢
      cfg_region_wp env TermPost tid (fun _ _ => iprop(False))
        { stack := (callers ++ [caller_fr]) ++ [⟨func, locs, StackPopAction.BackToCaller (some nb) ub caller_ret_ptr, b_cur, next_stmt, ()⟩], state := .Enabled, unwind_payloads := up } := by
  iintro ⟨Htok_r, Hpr, Htok0, Hp0, HdstU, Hcont⟩
  iapply (live_wp_return_fn_live hwide env TermPost _ _ caller_fr _ callers up _ _ _ caller_ret_ptr ret_ptr retTy outVal id_ret rsz ral [(a0, p0)] (fun ret_val => iprop(⌜ret_val = outVal⌝))) <;>
    (first | exact hbb | exact heq_ret | exact hterm | rfl | (rw [hret]; exact hfret) |
      (rw [hret]; exact sm_get_of_perm_sorted hsorted hperm (by simp)) | (rw [hret]; exact hperm) | exact hprov_ret | exact hlay_r | exact hwf_r | exact hno_r | skip)
  iframe Htok_r Hpr HdstU Hcont; isplitl [Htok0 Hp0]
  · simp only [listSep]; isplitl [Htok0 Hp0]; · iapply (live_local_slot_res_of_pts env func a0 p0 id0 asz aal inVal a0Ty hfa0 hlay_a hprov0); iframe Htok0 Hp0
    iempintro
  · ipureintro; rfl

private theorem step_ret_2arg {T : Type} [Target T] {hlc : HasLC} {GF : BundledGFunctors} [InvGS_gen hlc GF]
    [BasicMemGS T GF] [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF] (hwide : Target.WidePtrWf T)
    (env : GlobalEnv (BasicMem T)) (TermPost : TerminationInfo → IProp GF) (tid : ThreadId)
    (caller_fr : StackFrame (BasicMem T)) (func : Function) (callers : SpecList (StackFrame (BasicMem T)))
    (up : SpecList (ThinPointer (BasicProvenance Unit))) (ret a0 a1 : LocalName) (ret_ptr p0 p1 caller_ret_ptr : ThinPointer (BasicProvenance Unit))
    (nb : BbName) (ub : Option BbName) (a0Ty a1Ty retTy : Ty) (inVal0 inVal1 outVal : MrValue)
    (id_ret id0 id1 : AllocId) (a0sz a1sz rsz : Size) (a0al a1al ral : Align) (b_cur : BbName) (next_stmt : Int)
    (locs : SpecMap LocalName (ThinPointer (BasicProvenance Unit)))
    (hret : func.ret = ret) (hfret : func.locals.get ret = some retTy) (hfa0 : func.locals.get a0 = some a0Ty) (hfa1 : func.locals.get a1 = some a1Ty)
    (hlay_a0 : a0Ty.layout? T = some (.Sized a0sz a0al)) (hlay_a1 : a1Ty.layout? T = some (.Sized a1sz a1al)) (hlay_r : retTy.layout? T = some (.Sized rsz ral))
    (hno_r : retTy.hasNoSafePtrs = true) (hwf_r : retTy.Wf T env.prog)
    (hprov_ret : ret_ptr.provenance = some (id_ret, ())) (hprov0 : p0.provenance = some (id0, ())) (hprov1 : p1.provenance = some (id1, ()))
    (hsorted : specMapSorted locs) (hperm : List.Perm locs.entries [(ret, ret_ptr), (a0, p0), (a1, p1)])
    (blk : BasicBlock) (hbb : func.blocks.get b_cur = some blk) (heq_ret : (next_stmt == blk.statements.len) = true) (hterm : blk.terminator = .Return) :
    stackSlotTok T id_ret .Stack ret_ptr.addr rsz ral ∗ live_place_pts T env { ptr := ret_ptr.widen none, aligned := true } (.own 1) outVal retTy ∗
    stackSlotTok T id0 .Stack p0.addr a0sz a0al ∗ live_place_pts T env { ptr := p0.widen none, aligned := true } (.own 1) inVal0 a0Ty ∗
    stackSlotTok T id1 .Stack p1.addr a1sz a1al ∗ live_place_pts T env { ptr := p1.widen none, aligned := true } (.own 1) inVal1 a1Ty ∗
    live_place_pts_uninit T env { ptr := caller_ret_ptr.widen none, aligned := true } (.own 1) retTy ∗
    (∀ ret_val caller_th', ⌜({ stack := callers ++ [caller_fr], state := .Enabled, unwind_payloads := up } : Thread (BasicMem T)).jumpToBlock nb = .ret caller_th'⌝ -∗
      ⌜ret_val = outVal⌝ -∗ live_place_pts T env { ptr := caller_ret_ptr.widen none, aligned := true } (.own 1) ret_val retTy -∗ threadWP env TermPost tid caller_th') ⊢
      cfg_region_wp env TermPost tid (fun _ _ => iprop(False))
        { stack := (callers ++ [caller_fr]) ++ [⟨func, locs, StackPopAction.BackToCaller (some nb) ub caller_ret_ptr, b_cur, next_stmt, ()⟩], state := .Enabled, unwind_payloads := up } := by
  iintro ⟨Htok_r, Hpr, Htok0, Hp0, Htok1, Hp1, HdstU, Hcont⟩
  iapply (live_wp_return_fn_live hwide env TermPost _ _ caller_fr _ callers up _ _ _ caller_ret_ptr ret_ptr retTy outVal id_ret rsz ral [(a0, p0), (a1, p1)] (fun ret_val => iprop(⌜ret_val = outVal⌝))) <;>
    (first | exact hbb | exact heq_ret | exact hterm | rfl | (rw [hret]; exact hfret) |
      (rw [hret]; exact sm_get_of_perm_sorted hsorted hperm (by simp)) | (rw [hret]; exact hperm) | exact hprov_ret | exact hlay_r | exact hwf_r | exact hno_r | skip)
  iframe Htok_r Hpr HdstU Hcont; isplitl [Htok0 Hp0 Htok1 Hp1]
  · simp only [listSep]
    isplitl [Htok0 Hp0]; · iapply (live_local_slot_res_of_pts env func a0 p0 id0 a0sz a0al inVal0 a0Ty hfa0 hlay_a0 hprov0); iframe Htok0 Hp0
    isplitl [Htok1 Hp1]; · iapply (live_local_slot_res_of_pts env func a1 p1 id1 a1sz a1al inVal1 a1Ty hfa1 hlay_a1 hprov1); iframe Htok1 Hp1
    iempintro
  · ipureintro; rfl

private theorem step_live_load_noSafe {T : Type} [Target T] {hlc : HasLC} {GF : BundledGFunctors} [InvGS_gen hlc GF]
    [BasicMemGS T GF] [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF] (hwide : Target.WidePtrWf T)
    (env : GlobalEnv (BasicMem T)) (TermPost : TerminationInfo → IProp GF) (tid : ThreadId)
    (callers : SpecList (StackFrame (BasicMem T))) (func : Function) (locs : SpecMap LocalName (ThinPointer (BasicProvenance Unit)))
    (spa : StackPopAction (BasicProvenance Unit)) (up : SpecList (ThinPointer (BasicProvenance Unit)))
    (tmp src : LocalName) (psrc : ThinPointer (BasicProvenance Unit)) (ty : Ty) (v : MrValue)
    (sz : Size) (al : Align) (b_cur : BbName) (next_stmt : Int) (entries : List (LocalName × ThinPointer (BasicProvenance Unit)))
    (blk : BasicBlock) (hbb : func.blocks.get b_cur = some blk) (hne1 : (next_stmt == blk.statements.len) = false)
    (hstmt1 : blk.statements.indexAtM next_stmt = .ret (.StorageLive tmp)) (hne2 : ((next_stmt + 1) == blk.statements.len) = false)
    (hstmt2 : blk.statements.indexAtM (next_stmt + 1) = .ret (.Assign (.Local tmp) (.Load (.Local src))))
    (hftmp : func.locals.get tmp = some ty) (hfsrc : func.locals.get src = some ty) (hlay : ty.layout? T = some (.Sized sz al))
    (hsz : Target.validSize T sz = true) (hwf : ty.Wf T env.prog) (hno : ty.hasNoSafePtrs = true)
    (hsorted : specMapSorted locs) (hperm : List.Perm locs.entries entries) (hfresh : ∀ p, (tmp, p) ∈ entries → False) (hsrc_mem : (src, psrc) ∈ entries) :
    live_place_pts T env { ptr := psrc.widen none, aligned := true } (.own 1) v ty ∗
    (∀ pt id locs', ⌜pt.provenance = some (id, ()) ∧ specMapSorted locs' ∧ List.Perm locs'.entries ((tmp, pt) :: entries)⌝ -∗
      stackSlotTok T id .Stack pt.addr sz al -∗ live_place_pts T env { ptr := pt.widen none, aligned := true } (.own 1) v ty -∗
      live_place_pts T env { ptr := psrc.widen none, aligned := true } (.own 1) v ty -∗
      cfg_region_wp env TermPost tid (fun _ _ => iprop(False)) { stack := callers ++ [⟨func, locs', spa, b_cur, next_stmt + 1 + 1, ()⟩], state := .Enabled, unwind_payloads := up }) ⊢
      cfg_region_wp env TermPost tid (fun _ _ => iprop(False)) { stack := callers ++ [⟨func, locs, spa, b_cur, next_stmt, ()⟩], state := .Enabled, unwind_payloads := up } := by
  iintro ⟨Hpsrc, Hk⟩
  iapply (step_storageLive_perm env TermPost _ _ _ _ up _ tmp ty sz al entries) <;>
    (first | exact hbb | rfl | exact hne1 | exact hstmt1 | exact hftmp | exact hlay | exact hsz | exact hsorted | exact hperm | exact hfresh | skip)
  inext; iintro %pt %id %locs' %⟨hprov, _, _, _⟩ %⟨hsorted', hperm'⟩ Htok Hun; dsimp only
  have hget_src : locs'.get src = some psrc := sm_get_of_mem_sorted hsorted' (hperm'.symm.subset (List.mem_cons_of_mem _ hsrc_mem))
  iapply (live_wp_assign_load_local_uninit hwide env TermPost _ _ _ _ up _ tmp src ty pt psrc (.own 1) v) <;>
    (first | exact hbb | rfl | exact hne2 | exact hstmt2 | exact hftmp | exact hfsrc | exact hget_src | exact sm_get_of_perm_sorted hsorted' hperm' (by simp) | exact hwf | exact hno | skip)
  inext; isplitl [Hun]; { iexact Hun }; isplitl [Hpsrc]; { iexact Hpsrc }; iintro Hpt Hpsrc
  iapply Hk $$ %pt %id %locs' %⟨hprov, hsorted', hperm'⟩ Htok Hpt Hpsrc

private theorem step_call_0arg_noSafe_ctx {T : Type} [Target T] {hlc : HasLC} {GF : BundledGFunctors} [InvGS_gen hlc GF]
    [BasicMemGS T GF] [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF] (hwide : Target.WidePtrWf T)
    (env : GlobalEnv (BasicMem T)) (TermPost : TerminationInfo → IProp GF) (tid : ThreadId)
    (caller_fr : StackFrame (BasicMem T)) (func : Function) (callers : SpecList (StackFrame (BasicMem T)))
    (up : SpecList (ThinPointer (BasicProvenance Unit))) (locs : SpecMap LocalName (ThinPointer (BasicProvenance Unit)))
    (caller_ret_ptr pdst : ThinPointer (BasicProvenance Unit)) (nb : BbName) (ub : Option BbName) (b_cur : BbName) (next_stmt : Int)
    (calleeFn : Function) (calleeName : FnName) (calleePtr : ThinPointer (BasicProvenance Unit))
    (dstLoc : LocalName) (ba b_next : BbName) (bu : Option BbName) (ba_stmts : List Statement)
    (dstTy : Ty) (Pre : SpecList (MrValue × Ty) → IProp GF) (Post : MrValue → IProp GF)
    (blk : BasicBlock) (hbb : func.blocks.get b_cur = some blk) (hlen_stmts : (next_stmt == blk.statements.len) = true)
    (hterm : blk.terminator = .Call (.Constant (.FnPointer calleeName) (.Ptr .FnPtr)) func.calling_convention [] (.Local dstLoc) (some ba) bu)
    (hfdst : func.locals.get dstLoc = some dstTy) (hgdst : locs.get dstLoc = some pdst) (hwf_dst : dstTy.Wf T env.prog) (hno_dst : dstTy.hasNoSafePtrs = true)
    (hCPtr : env.fn_ptrs.get calleeName = some calleePtr) (hCFrom : (env.fnFromPtr (.Ptr (calleePtr.widen none))).run = .ret (.ok calleeFn))
    (hCWf : Function.Wf T calleeFn env.prog) (hCLoc : calleeFn.localsValidSize T = true) (hCConv : func.calling_convention = calleeFn.calling_convention)
    (hCRet : calleeFn.locals.get calleeFn.ret = some dstTy) (hCArgs : calleeFn.args = []) (hcompat_r : checkAbiCompatibility dstTy dstTy = .ret true)
    (hbb_a : func.blocks.get ba = some ⟨ba_stmts, .Goto b_next, .Regular⟩) (hba : ba_stmts = [] ∨ ba_stmts = [.Validate (.Local dstLoc) false]) :
    ▷ (live_place_pts_uninit T env { ptr := pdst.widen none, aligned := true } (.own 1) dstTy ∗ Pre [] ∗ live_fn_spec env TermPost calleeFn Pre Post ∗
        (∀ ret_val, Post ret_val -∗ live_place_pts T env { ptr := pdst.widen none, aligned := true } (.own 1) ret_val dstTy -∗
          cfg_region_wp env TermPost tid (fun _ _ => iprop(False))
            { stack := (callers ++ [caller_fr]) ++ [⟨func, locs, StackPopAction.BackToCaller (some nb) ub caller_ret_ptr, b_next, 0, ()⟩], state := .Enabled, unwind_payloads := up })) ⊢
      cfg_region_wp env TermPost tid (fun _ _ => iprop(False))
        { stack := (callers ++ [caller_fr]) ++ [⟨func, locs, StackPopAction.BackToCaller (some nb) ub caller_ret_ptr, b_cur, next_stmt, ()⟩], state := .Enabled, unwind_payloads := up } := by
  iintro ⟨Hund, Hpre, #Hcal, Hcont⟩
  iapply (live_wp_call_frame hwide env TermPost tid (fun _ _ => iprop(False)) (callers ++ [caller_fr]) _ up blk calleeName (.Ptr .FnPtr) func.calling_convention [] dstLoc ba bu calleeFn calleePtr pdst
    dstTy dstTy Pre Post (Pargs := Pre []) (Qargs := iprop(emp)) (evalArgs := [])) <;>
    (first | exact hbb | exact hlen_stmts | exact hterm | exact hfdst | exact hgdst | exact hCPtr | exact hCFrom | exact hCWf | exact hCLoc | exact hCConv | exact hCRet | rfl | exact hcompat_r | skip)
  · iintro Hpre; iapply evalArgsWP_nil; isplitr; · ipureintro; exact ⟨rfl, rfl⟩
    isplitr; · simp [listSep]; iempintro
    isplitl [Hpre]; · iexact Hpre
    iempintro
  · simp [hCArgs]
  · intro loc cval cty hm; simp [hCArgs] at hm
  inext; isplitl [Hund]; { iexact Hund }; isplitl [Hpre]; { iexact Hpre }; isplitr; { iexact Hcal }; iintro %rv _ Hpost Hpdst
  rcases hba with rfl | rfl
  · iapply live_wp_goto <;> (first | exact hbb_a | rfl | skip)
    inext; dsimp only [StackFrame.jumpToBlock]; iapply Hcont $$ Hpost Hpdst
  · iapply (live_wp_validate_local_noSafePtrs hwide env TermPost _ _ _ _ up _ dstLoc false dstTy pdst rv) <;> (first | exact hbb_a | rfl | exact hfdst | exact hgdst | exact hwf_dst | exact hno_dst | skip)
    inext; isplitl [Hpdst]; { iexact Hpdst }; iintro Hpdst; iapply live_wp_goto <;> (first | exact hbb_a | rfl | skip)
    inext; dsimp only [StackFrame.jumpToBlock]; iapply Hcont $$ Hpost Hpdst

private theorem step_call_1arg_noSafe_ctx {T : Type} [Target T] {hlc : HasLC} {GF : BundledGFunctors} [InvGS_gen hlc GF]
    [BasicMemGS T GF] [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF] (hwide : Target.WidePtrWf T)
    (env : GlobalEnv (BasicMem T)) (TermPost : TerminationInfo → IProp GF) (tid : ThreadId)
    (caller_fr : StackFrame (BasicMem T)) (func : Function) (callers : SpecList (StackFrame (BasicMem T)))
    (up : SpecList (ThinPointer (BasicProvenance Unit))) (locs : SpecMap LocalName (ThinPointer (BasicProvenance Unit)))
    (caller_ret_ptr parg pdst : ThinPointer (BasicProvenance Unit)) (nb : BbName) (ub : Option BbName) (b_cur : BbName) (next_stmt : Int)
    (calleeFn : Function) (calleeName : FnName) (calleePtr : ThinPointer (BasicProvenance Unit))
    (argLoc dstLoc c0 : LocalName) (ba b_next : BbName) (bu : Option BbName) (ba_stmts : List Statement)
    (argTy dstTy c0Ty : Ty) (argVal : MrValue) (Pre : SpecList (MrValue × Ty) → IProp GF) (Post : MrValue → IProp GF)
    (blk : BasicBlock) (hbb : func.blocks.get b_cur = some blk) (hlen_stmts : (next_stmt == blk.statements.len) = true)
    (hterm : blk.terminator = .Call (.Constant (.FnPointer calleeName) (.Ptr .FnPtr)) func.calling_convention [.InPlace (.Local argLoc)] (.Local dstLoc) (some ba) bu)
    (hfarg : func.locals.get argLoc = some argTy) (hfdst : func.locals.get dstLoc = some dstTy) (hgarg : locs.get argLoc = some parg) (hgdst : locs.get dstLoc = some pdst)
    (hwf_arg : argTy.Wf T env.prog) (hwf_dst : dstTy.Wf T env.prog) (hno_arg : argTy.hasNoSafePtrs = true) (hno_dst : dstTy.hasNoSafePtrs = true)
    (hCPtr : env.fn_ptrs.get calleeName = some calleePtr) (hCFrom : (env.fnFromPtr (.Ptr (calleePtr.widen none))).run = .ret (.ok calleeFn))
    (hCWf : Function.Wf T calleeFn env.prog) (hCLoc : calleeFn.localsValidSize T = true) (hCConv : func.calling_convention = calleeFn.calling_convention)
    (hCRet : calleeFn.locals.get calleeFn.ret = some dstTy) (hCArgs : calleeFn.args = [c0]) (hCA0 : calleeFn.locals.get c0 = some c0Ty)
    (hcompat_r : checkAbiCompatibility dstTy dstTy = .ret true) (hcompat_a : checkAbiCompatibility argTy c0Ty = .ret true)
    (hbb_a : func.blocks.get ba = some ⟨ba_stmts, .Goto b_next, .Regular⟩) (hba : ba_stmts = [] ∨ ba_stmts = [.Validate (.Local dstLoc) false]) :
    ▷ (live_place_pts_uninit T env { ptr := pdst.widen none, aligned := true } (.own 1) dstTy ∗
        live_place_pts T env { ptr := parg.widen none, aligned := true } (.own 1) argVal argTy ∗ Pre [(argVal, argTy)] ∗ live_fn_spec env TermPost calleeFn Pre Post ∗
        (∀ ret_val, Post ret_val -∗ live_place_pts_uninit T env { ptr := parg.widen none, aligned := true } (.own 1) argTy -∗
          live_place_pts T env { ptr := pdst.widen none, aligned := true } (.own 1) ret_val dstTy -∗
          cfg_region_wp env TermPost tid (fun _ _ => iprop(False))
            { stack := (callers ++ [caller_fr]) ++ [⟨func, locs, StackPopAction.BackToCaller (some nb) ub caller_ret_ptr, b_next, 0, ()⟩], state := .Enabled, unwind_payloads := up })) ⊢
      cfg_region_wp env TermPost tid (fun _ _ => iprop(False))
        { stack := (callers ++ [caller_fr]) ++ [⟨func, locs, StackPopAction.BackToCaller (some nb) ub caller_ret_ptr, b_cur, next_stmt, ()⟩], state := .Enabled, unwind_payloads := up } := by
  iintro ⟨Hund, Hparg, Hpre, #Hcal, Hcont⟩
  iapply (live_wp_call_frame hwide env TermPost tid (fun _ _ => iprop(False)) (callers ++ [caller_fr]) _ up blk calleeName (.Ptr .FnPtr) func.calling_convention [.InPlace (.Local argLoc)] dstLoc ba bu calleeFn calleePtr pdst
    dstTy dstTy Pre Post (Pargs := iprop(live_place_pts T env { ptr := parg.widen none, aligned := true } (.own 1) argVal argTy ∗ Pre [(argVal, argTy)]))
    (Qargs := iprop(live_place_pts_uninit T env { ptr := parg.widen none, aligned := true } (.own 1) argTy)) (evalArgs := [(argVal, argTy)])) <;>
    (first | exact hbb | exact hlen_stmts | exact hterm | exact hfdst | exact hgdst | exact hCPtr | exact hCFrom | exact hCWf | exact hCLoc | exact hCConv | exact hCRet | rfl | exact hcompat_r | skip)
  · iintro ⟨Hparg, Hpre⟩
    iapply (evalArgsWP_inPlace_local_noSafePtrs env TermPost _ argLoc [] _ _ up argTy parg argVal) <;> (first | exact hfarg | exact hgarg | exact hwf_arg | exact hno_arg | skip)
    isplitl [Hparg]; · iexact Hparg
    iintro Hunarg' #Hv'; iapply evalArgsWP_nil; isplitr; · ipureintro; exact ⟨rfl, rfl⟩
    isplitr; · simp [listSep]; isplitr; · iexact Hv'
               iempintro
    isplitl [Hpre]; · iexact Hpre
    iexact Hunarg'
  · simp [hCArgs]
  · intro loc cval cty hm; simp only [hCArgs, List.zip_cons_cons, List.zip_nil_left, List.mem_cons, List.not_mem_nil, _root_.or_false] at hm; rcases hm with ⟨rfl, rfl, rfl⟩; exact ⟨c0Ty, hCA0, hcompat_a, hwf_arg⟩
  inext; isplitl [Hund]; { iexact Hund }; isplitl [Hparg Hpre]; · iframe Hparg Hpre
  isplitr; { iexact Hcal }; iintro %rv Hunarg' Hpost Hpdst
  rcases hba with rfl | rfl
  · iapply live_wp_goto <;> (first | exact hbb_a | rfl | skip)
    inext; dsimp only [StackFrame.jumpToBlock]; iapply Hcont $$ Hpost Hunarg' Hpdst
  · iapply (live_wp_validate_local_noSafePtrs hwide env TermPost _ _ _ _ up _ dstLoc false dstTy pdst rv) <;> (first | exact hbb_a | rfl | exact hfdst | exact hgdst | exact hwf_dst | exact hno_dst | skip)
    inext; isplitl [Hpdst]; { iexact Hpdst }; iintro Hpdst; iapply live_wp_goto <;> (first | exact hbb_a | rfl | skip)
    inext; dsimp only [StackFrame.jumpToBlock]; iapply Hcont $$ Hpost Hunarg' Hpdst

private theorem step_call_2arg_noSafe_ctx {T : Type} [Target T] {hlc : HasLC} {GF : BundledGFunctors} [InvGS_gen hlc GF]
    [BasicMemGS T GF] [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF] (hwide : Target.WidePtrWf T)
    (env : GlobalEnv (BasicMem T)) (TermPost : TerminationInfo → IProp GF) (tid : ThreadId)
    (caller_fr : StackFrame (BasicMem T)) (func : Function) (callers : SpecList (StackFrame (BasicMem T)))
    (up : SpecList (ThinPointer (BasicProvenance Unit))) (locs : SpecMap LocalName (ThinPointer (BasicProvenance Unit)))
    (caller_ret_ptr p0 p1 pdst : ThinPointer (BasicProvenance Unit)) (nb : BbName) (ub : Option BbName) (b_cur : BbName) (next_stmt : Int)
    (calleeFn : Function) (calleeName : FnName) (calleePtr : ThinPointer (BasicProvenance Unit))
    (arg0 arg1 dstLoc c0 c1 : LocalName) (ba b_next : BbName) (bu : Option BbName) (ba_stmts : List Statement)
    (ty0 ty1 dstTy c0Ty c1Ty : Ty) (v0 v1 : MrValue) (Pre : SpecList (MrValue × Ty) → IProp GF) (Post : MrValue → IProp GF)
    (blk : BasicBlock) (hbb : func.blocks.get b_cur = some blk) (hlen_stmts : (next_stmt == blk.statements.len) = true)
    (hterm : blk.terminator = .Call (.Constant (.FnPointer calleeName) (.Ptr .FnPtr)) func.calling_convention [.InPlace (.Local arg0), .InPlace (.Local arg1)] (.Local dstLoc) (some ba) bu)
    (hf0 : func.locals.get arg0 = some ty0) (hf1 : func.locals.get arg1 = some ty1) (hfdst : func.locals.get dstLoc = some dstTy)
    (hg0 : locs.get arg0 = some p0) (hg1 : locs.get arg1 = some p1) (hgdst : locs.get dstLoc = some pdst)
    (hwf0 : ty0.Wf T env.prog) (hwf1 : ty1.Wf T env.prog) (hwf_dst : dstTy.Wf T env.prog) (hno0 : ty0.hasNoSafePtrs = true) (hno1 : ty1.hasNoSafePtrs = true) (hno_dst : dstTy.hasNoSafePtrs = true)
    (hCPtr : env.fn_ptrs.get calleeName = some calleePtr) (hCFrom : (env.fnFromPtr (.Ptr (calleePtr.widen none))).run = .ret (.ok calleeFn))
    (hCWf : Function.Wf T calleeFn env.prog) (hCLoc : calleeFn.localsValidSize T = true) (hCConv : func.calling_convention = calleeFn.calling_convention)
    (hCRet : calleeFn.locals.get calleeFn.ret = some dstTy) (hCArgs : calleeFn.args = [c0, c1]) (hCA0 : calleeFn.locals.get c0 = some c0Ty) (hCA1 : calleeFn.locals.get c1 = some c1Ty)
    (hcompat_r : checkAbiCompatibility dstTy dstTy = .ret true) (hcompat0 : checkAbiCompatibility ty0 c0Ty = .ret true) (hcompat1 : checkAbiCompatibility ty1 c1Ty = .ret true)
    (hbb_a : func.blocks.get ba = some ⟨ba_stmts, .Goto b_next, .Regular⟩) (hba : ba_stmts = [] ∨ ba_stmts = [.Validate (.Local dstLoc) false]) :
    ▷ (live_place_pts_uninit T env { ptr := pdst.widen none, aligned := true } (.own 1) dstTy ∗
        live_place_pts T env { ptr := p0.widen none, aligned := true } (.own 1) v0 ty0 ∗ live_place_pts T env { ptr := p1.widen none, aligned := true } (.own 1) v1 ty1 ∗
        Pre [(v0, ty0), (v1, ty1)] ∗ live_fn_spec env TermPost calleeFn Pre Post ∗
        (∀ ret_val, Post ret_val -∗ live_place_pts_uninit T env { ptr := p0.widen none, aligned := true } (.own 1) ty0 -∗
          live_place_pts_uninit T env { ptr := p1.widen none, aligned := true } (.own 1) ty1 -∗ live_place_pts T env { ptr := pdst.widen none, aligned := true } (.own 1) ret_val dstTy -∗
          cfg_region_wp env TermPost tid (fun _ _ => iprop(False))
            { stack := (callers ++ [caller_fr]) ++ [⟨func, locs, StackPopAction.BackToCaller (some nb) ub caller_ret_ptr, b_next, 0, ()⟩], state := .Enabled, unwind_payloads := up })) ⊢
      cfg_region_wp env TermPost tid (fun _ _ => iprop(False))
        { stack := (callers ++ [caller_fr]) ++ [⟨func, locs, StackPopAction.BackToCaller (some nb) ub caller_ret_ptr, b_cur, next_stmt, ()⟩], state := .Enabled, unwind_payloads := up } := by
  iintro ⟨Hund, Hp0, Hp1, Hpre, #Hcal, Hcont⟩
  iapply (live_wp_call_frame hwide env TermPost tid (fun _ _ => iprop(False)) (callers ++ [caller_fr]) _ up blk calleeName (.Ptr .FnPtr) func.calling_convention
    [.InPlace (.Local arg0), .InPlace (.Local arg1)] dstLoc ba bu calleeFn calleePtr pdst dstTy dstTy Pre Post
    (Pargs := iprop(live_place_pts T env { ptr := p0.widen none, aligned := true } (.own 1) v0 ty0 ∗ live_place_pts T env { ptr := p1.widen none, aligned := true } (.own 1) v1 ty1 ∗ Pre [(v0, ty0), (v1, ty1)]))
    (Qargs := iprop(live_place_pts_uninit T env { ptr := p0.widen none, aligned := true } (.own 1) ty0 ∗ live_place_pts_uninit T env { ptr := p1.widen none, aligned := true } (.own 1) ty1))
    (evalArgs := [(v0, ty0), (v1, ty1)])) <;>
    (first | exact hbb | exact hlen_stmts | exact hterm | exact hfdst | exact hgdst | exact hCPtr | exact hCFrom | exact hCWf | exact hCLoc | exact hCConv | exact hCRet | rfl | exact hcompat_r | skip)
  · iintro ⟨Hp0, Hp1, Hpre⟩
    iapply (evalArgsWP_inPlace_local_noSafePtrs env TermPost _ arg0 [.InPlace (.Local arg1)] _ _ up ty0 p0 v0) <;> (first | exact hf0 | exact hg0 | exact hwf0 | exact hno0 | skip)
    isplitl [Hp0]; { iexact Hp0 }; iintro Hun0' #Hv0'
    iapply (evalArgsWP_inPlace_local_noSafePtrs env TermPost _ arg1 [] _ _ up ty1 p1 v1) <;> (first | exact hf1 | exact hg1 | exact hwf1 | exact hno1 | skip)
    isplitl [Hp1]; { iexact Hp1 }; iintro Hun1' #Hv1'; iapply evalArgsWP_nil; isplitr; · ipureintro; exact ⟨rfl, rfl⟩
    isplitr; · simp [listSep]; isplitr; · iexact Hv0'
               isplitr; · iexact Hv1'
               iempintro
    isplitl [Hpre]; { iexact Hpre }; isplitl [Hun0']; { iexact Hun0' }; iexact Hun1'
  · simp [hCArgs]
  · intro loc cval cty hm; simp only [hCArgs, List.zip_cons_cons, List.zip_nil_left, List.mem_cons, List.not_mem_nil, _root_.or_false] at hm
    rcases hm with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
    · exact ⟨c0Ty, hCA0, hcompat0, hwf0⟩
    · exact ⟨c1Ty, hCA1, hcompat1, hwf1⟩
  inext; isplitl [Hund]; { iexact Hund }; isplitl [Hp0 Hp1 Hpre]; { iframe Hp0 Hp1 Hpre }; isplitr; { iexact Hcal }; iintro %rv ⟨Hun0', Hun1'⟩ Hpost Hpdst
  rcases hba with rfl | rfl
  · iapply live_wp_goto <;> (first | exact hbb_a | rfl | skip)
    inext; dsimp only [StackFrame.jumpToBlock]; iapply Hcont $$ Hpost Hun0' Hun1' Hpdst
  · iapply (live_wp_validate_local_noSafePtrs hwide env TermPost _ _ _ _ up _ dstLoc false dstTy pdst rv) <;> (first | exact hbb_a | rfl | exact hfdst | exact hgdst | exact hwf_dst | exact hno_dst | skip)
    inext; isplitl [Hpdst]; { iexact Hpdst }; iintro Hpdst; iapply live_wp_goto <;> (first | exact hbb_a | rfl | skip)
    inext; dsimp only [StackFrame.jumpToBlock]; iapply Hcont $$ Hpost Hun0' Hun1' Hpdst

/-- `NonNull::as_ptr` (`arc mono #41` / `#73`, `bbs=1`): transmutes `nonNullTy mk` → `.Ptr (.Raw mk)`. -/
theorem live_fn_spec_nonNull_as_ptr
    {T : Type} [Target T] {hlc : HasLC} {GF : BundledGFunctors} [InvGS_gen hlc GF]
    [BasicMemGS T GF] [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF] (hwide : Target.WidePtrWf T)
    (env : GlobalEnv (BasicMem T)) (TermPost : TerminationInfo → IProp GF)
    (func : Function) (ret a0 tmp : LocalName) (b0 : BbName) (mk : PointerMetaKind)
    (thin_ptr : ThinPointer (BasicProvenance Unit)) (ptrMeta : Option (PointerMeta (BasicProvenance Unit)))
    (hmk : mk = .None ∨ mk = .ElementCount) (hwf : func.Wf T env.prog)
    (hargs : func.args = [a0]) (hret : func.ret = ret) (hstart : func.start = b0)
    (_hdist_ar : a0 ≠ ret) (hdist_tr : tmp ≠ ret) (hdist_ta : tmp ≠ a0)
    (hfret : func.locals.get ret = some (.Ptr (.Raw mk)))
    (hfa0 : func.locals.get a0 = some (nonNullTy mk)) (hftmp : func.locals.get tmp = some (nonNullTy mk))
    (hbb0 : func.blocks.get b0 = some ⟨[.Validate (.Local a0) true, .StorageLive tmp, .Assign (.Local tmp) (.Load (.Local a0)),
      .Assign (.Local ret) (.UnOp (.Cast (.Transmute (.Ptr (.Raw mk)))) (.Load (.Local tmp))), .StorageDead tmp], .Return, .Regular⟩) :
    ⊢ live_fn_spec env TermPost func
        (fun args => iprop(⌜args = [(.Ptr (thin_ptr.widen ptrMeta), nonNullTy mk)] ∧
          ptrMetaValid T mk ptrMeta ∧ SpecInt.inBounds thin_ptr.addr .Unsigned (Target.ptrSize T) = true⌝))
        (fun ret_val => iprop(⌜ret_val = .Ptr (thin_ptr.widen ptrMeta)⌝)) := by
  have hwf_nn : (nonNullTy mk).Wf T env.prog := (Function.wf_locals_get hwf hfa0).1
  have hwf_raw : (Ty.Ptr (.Raw mk)).Wf T env.prog := (Function.wf_locals_get hwf hfret).1
  obtain ⟨rsz, ral, hlay_nn, hlay_raw⟩ : ∃ rsz ral,
      (nonNullTy mk).layout? T = some (.Sized rsz ral) ∧ (Ty.Ptr (.Raw mk)).layout? T = some (.Sized rsz ral) := by
    rcases hmk with rfl | rfl
    · exact ⟨Target.ptrSize T, Target.ptrAlign T, nonNullTy_layout?_none T, rawPtrTy_layout?_none T⟩
    · exact ⟨(Target.ptrSize T).mulNat 2, Target.ptrAlign T, nonNullTy_layout?_elem T, rawPtrTy_layout?_elem T⟩
  have hsz_nn := ty_wf_layout_sized_validSize T env.prog (nonNullTy mk) rsz ral hwf_nn hlay_nn
  have hno_nn : (nonNullTy mk).hasNoSafePtrs = true := by simp [nonNullTy, Ty.hasNoSafePtrs, PtrType.safePointee]
  have hno_raw : (Ty.Ptr (.Raw mk)).hasNoSafePtrs = true := by simp [Ty.hasNoSafePtrs, PtrType.safePointee]
  iapply (enter_1arg_fn_spec_ctx env TermPost func ret a0 b0 (nonNullTy mk) (.Ptr (.Raw mk)) rsz rsz ral ral
    (.Ptr (thin_ptr.widen ptrMeta)) _ _ iprop(emp) iprop(⌜ptrMetaValid T mk ptrMeta ∧ SpecInt.inBounds thin_ptr.addr .Unsigned (Target.ptrSize T) = true⌝)
    hargs hret hstart hfret hfa0 hlay_nn hlay_raw (fun _ => by iintro %⟨h0, h1, h2⟩; subst h0; isplitr <;> (first | ipureintro; rfl | ipureintro; exact ⟨h1, h2⟩)))
  · intro tid callers caller_fr nb ub caller_ret_ptr up fr_locals ret_ptr p0 id_ret id0 hprov_ret hprov0 hsorted hperm0
    iintro ⟨_, %⟨hmeta, haddr⟩, Htok_ret, Hun_ret, Htok0, Hp0, HdstU, Hcont⟩
    iapply (live_wp_validate_local_noSafePtrs hwide env TermPost _ _ _ _ up _ a0 true (nonNullTy mk) p0 (.Ptr (thin_ptr.widen ptrMeta))) <;>
      (first | exact hbb0 | rfl | exact hfa0 | exact sm_get_of_perm_sorted hsorted hperm0 (by simp) | exact hwf_nn | exact hno_nn | skip)
    inext; isplitl [Hp0]; { iexact Hp0 }; iintro Hp0
    iapply (step_live_load_noSafe hwide env TermPost tid (callers ++ [caller_fr]) func fr_locals (.BackToCaller (some nb) ub caller_ret_ptr) up tmp a0 p0 (nonNullTy mk)
      (.Ptr (thin_ptr.widen ptrMeta)) rsz ral b0 _ [(ret, ret_ptr), (a0, p0)]) <;>
      (first | exact hbb0 | rfl | exact hftmp | exact hfa0 | exact hlay_nn | exact hsz_nn | exact hwf_nn | exact hno_nn |
        exact hsorted | exact hperm0 | (intro _ hm; simp [hdist_tr, hdist_ta] at hm) | (simp; done) | skip)
    isplitl [Hp0]; { iexact Hp0 }; iintro %ptmp %idtmp %locs1 %⟨hprov_tmp, hsorted1, hperm1⟩ Htok_tmp Hptmp Hp0
    iapply (live_wp_assign_transmute_nonNull_to_raw_uninit hwide env TermPost _ _ _ _ up _ ret tmp mk (.Ptr (.Raw mk)) ret_ptr ptmp thin_ptr ptrMeta (.own 1) rfl hmk hmeta haddr) <;>
      (first | exact hbb0 | rfl | exact hfret | exact hftmp | exact sm_get_of_perm_sorted hsorted1 hperm1 (by simp) | exact hwf_raw | exact hwf_nn | skip)
    inext; isplitl [Hun_ret]; { iexact Hun_ret }; isplitl [Hptmp]; { iexact Hptmp }; iintro Hpret Hptmp; dsimp only
    iapply (step_dead_pts env TermPost tid (callers ++ [caller_fr]) func locs1 (.BackToCaller (some nb) ub caller_ret_ptr) up tmp ptmp (nonNullTy mk) (.Ptr (thin_ptr.widen ptrMeta)) idtmp rsz ral b0 _ [(ret, ret_ptr), (a0, p0)]) <;>
      (first | exact hbb0 | rfl | exact hftmp | exact hlay_nn | exact hprov_tmp | exact hsorted1 | exact hperm1 | skip)
    isplitl [Htok_tmp]; { iexact Htok_tmp }; isplitl [Hptmp]; { iexact Hptmp }; iintro %locs2 %⟨hsorted2, hperm2⟩
    iapply (step_ret_1arg hwide env TermPost tid caller_fr func callers up ret a0 ret_ptr p0 caller_ret_ptr nb ub (nonNullTy mk) (.Ptr (.Raw mk))
      (.Ptr (thin_ptr.widen ptrMeta)) (.Ptr (thin_ptr.widen ptrMeta)) id_ret id0 rsz rsz ral ral b0 _ locs2 hret hfret hfa0 hlay_nn hlay_raw hno_raw hwf_raw hprov_ret hprov0 hsorted2 hperm2 _ hbb0 rfl rfl)
    iframe Htok_ret Hpret Htok0 Hp0 HdstU Hcont
  · iempintro

/-- `mut_ptr::cast` (2-temporary Charon lowering, `arc mono #45` / `#157`, `bbs=1`). -/
theorem live_fn_spec_mutPtr_cast_2tmp
    {T : Type} [Target T] {hlc : HasLC} {GF : BundledGFunctors} [InvGS_gen hlc GF]
    [BasicMemGS T GF] [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF] (hwide : Target.WidePtrWf T)
    (env : GlobalEnv (BasicMem T)) (TermPost : TerminationInfo → IProp GF)
    (func : Function) (ret a0 t1 t2 : LocalName) (b0 : BbName) (src_ptr_ty dst_ptr_ty : PtrType)
    (thin_ptr : ThinPointer (BasicProvenance Unit))
    (hsrc_mk : src_ptr_ty.metaKind = .None) (hsrc_safe : src_ptr_ty.safePointee = none)
    (hdst_mk : dst_ptr_ty.metaKind = .None) (hdst_safe : dst_ptr_ty.safePointee = none)
    (hnot_vt : ∀ tn, dst_ptr_ty ≠ .VTablePtr tn) (hnot_fn : dst_ptr_ty ≠ .FnPtr)
    (hwf : func.Wf T env.prog) (hargs : func.args = [a0]) (hret : func.ret = ret) (hstart : func.start = b0)
    (_hdist_ar : a0 ≠ ret) (hdist_1r : t1 ≠ ret) (hdist_1a : t1 ≠ a0)
    (hdist_2r : t2 ≠ ret) (hdist_2a : t2 ≠ a0) (hdist_21 : t2 ≠ t1)
    (hfret : func.locals.get ret = some (.Ptr dst_ptr_ty)) (hfa0 : func.locals.get a0 = some (.Ptr src_ptr_ty))
    (hft1 : func.locals.get t1 = some (.Ptr dst_ptr_ty)) (hft2 : func.locals.get t2 = some (.Ptr src_ptr_ty))
    (hbb0 : func.blocks.get b0 = some ⟨
      [.Validate (.Local a0) true, .StorageLive t1, .StorageLive t2, .Assign (.Local t2) (.Load (.Local a0)),
       .Assign (.Local t1) (.UnOp (.Cast (.Transmute (.Ptr dst_ptr_ty))) (.Load (.Local t2))),
       .Assign (.Local ret) (.Load (.Local t1)), .StorageDead t2, .StorageDead t1], .Return, .Regular⟩) :
    ⊢ live_fn_spec env TermPost func
        (fun args => iprop(⌜args = [(.Ptr (thin_ptr.widen none), .Ptr src_ptr_ty)] ∧
          SpecInt.inBounds thin_ptr.addr .Unsigned (Target.ptrSize T) = true⌝))
        (fun ret_val => iprop(⌜ret_val = .Ptr (thin_ptr.widen none)⌝)) := by
  have hwf_src : (Ty.Ptr src_ptr_ty).Wf T env.prog := (Function.wf_locals_get hwf hfa0).1
  have hwf_dst : (Ty.Ptr dst_ptr_ty).Wf T env.prog := (Function.wf_locals_get hwf hfret).1
  have hlay_src : (Ty.Ptr src_ptr_ty).layout? T = some (.Sized (Target.ptrSize T) (Target.ptrAlign T)) := by unfold Ty.layout?; rw [hsrc_mk]; rfl
  have hlay_dst : (Ty.Ptr dst_ptr_ty).layout? T = some (.Sized (Target.ptrSize T) (Target.ptrAlign T)) := by unfold Ty.layout?; rw [hdst_mk]; rfl
  have hsz_p := ty_wf_layout_sized_validSize T env.prog (.Ptr dst_ptr_ty) _ _ hwf_dst hlay_dst
  have hno_src : (Ty.Ptr src_ptr_ty).hasNoSafePtrs = true := by simp [Ty.hasNoSafePtrs, hsrc_safe]
  have hno_dst : (Ty.Ptr dst_ptr_ty).hasNoSafePtrs = true := by simp [Ty.hasNoSafePtrs, hdst_safe]
  iapply (enter_1arg_fn_spec_ctx env TermPost func ret a0 b0 (.Ptr src_ptr_ty) (.Ptr dst_ptr_ty)
    (Target.ptrSize T) (Target.ptrSize T) (Target.ptrAlign T) (Target.ptrAlign T)
    (.Ptr (thin_ptr.widen none)) _ _ iprop(emp) iprop(⌜SpecInt.inBounds thin_ptr.addr .Unsigned (Target.ptrSize T) = true⌝)
    hargs hret hstart hfret hfa0 hlay_src hlay_dst (fun _ => by iintro %⟨h0, h1⟩; subst h0; isplitr <;> (first | ipureintro; rfl | ipureintro; exact h1)))
  · intro tid callers caller_fr nb ub caller_ret_ptr up fr_locals ret_ptr p0 id_ret id0 hprov_ret hprov0 hsorted hperm0
    iintro ⟨_, %haddr, Htok_ret, Hun_ret, Htok0, Hp0, HdstU, Hcont⟩
    iapply (live_wp_validate_local_noSafePtrs hwide env TermPost _ _ _ _ up _ a0 true (.Ptr src_ptr_ty) p0 (.Ptr (thin_ptr.widen none))) <;>
      (first | exact hbb0 | rfl | exact hfa0 | exact sm_get_of_perm_sorted hsorted hperm0 (by simp) | exact hwf_src | exact hno_src | skip)
    inext; isplitl [Hp0]; { iexact Hp0 }; iintro Hp0
    iapply (step_storageLive_perm env TermPost _ _ _ _ up _ t1 (.Ptr dst_ptr_ty) (Target.ptrSize T) (Target.ptrAlign T) [(ret, ret_ptr), (a0, p0)]) <;>
      (first | exact hbb0 | rfl | exact hft1 | exact hlay_dst | exact hsz_p | exact hsorted | exact hperm0 | (intro _ hm; simp [hdist_1r, hdist_1a] at hm) | skip)
    inext; iintro %pt1 %id1 %locs1 %⟨hprov1, _, _, _⟩ %⟨hsorted1, hperm1⟩ Htok1 Hun1; dsimp only
    iapply (step_live_load_noSafe hwide env TermPost tid (callers ++ [caller_fr]) func locs1 (.BackToCaller (some nb) ub caller_ret_ptr) up t2 a0 p0 (.Ptr src_ptr_ty)
      (.Ptr (thin_ptr.widen none)) (Target.ptrSize T) (Target.ptrAlign T) b0 _ [(t1, pt1), (ret, ret_ptr), (a0, p0)]) <;>
      (first | exact hbb0 | rfl | exact hft2 | exact hfa0 | exact hlay_src | exact hsz_p | exact hwf_src | exact hno_src |
        exact hsorted1 | exact hperm1 | (intro _ hm; simp [hdist_21, hdist_2r, hdist_2a] at hm) | (simp; done) | skip)
    isplitl [Hp0]; { iexact Hp0 }; iintro %pt2 %id2 %locs2 %⟨hprov2, hsorted2, hperm2⟩ Htok2 Hpt2 Hp0
    iapply (live_wp_assign_transmute_rawPtr_uninit hwide env TermPost _ _ _ _ up _ t1 t2 src_ptr_ty dst_ptr_ty pt1 pt2 thin_ptr (.own 1)) <;>
      (first | exact hbb0 | rfl | exact hft1 | exact hft2 | exact sm_get_of_perm_sorted hsorted2 hperm2 (by simp) | exact hwf_src | exact hwf_dst |
        exact hsrc_mk | exact hsrc_safe | exact hdst_mk | exact hdst_safe | exact hnot_vt | exact hnot_fn | exact haddr | skip)
    inext; isplitl [Hun1]; { iexact Hun1 }; isplitl [Hpt2]; { iexact Hpt2 }; iintro Hpt1 Hpt2; dsimp only
    iapply (live_wp_assign_load_local_uninit hwide env TermPost _ _ _ _ up _ ret t1 (.Ptr dst_ptr_ty) ret_ptr pt1 (.own 1) (.Ptr (thin_ptr.widen none))) <;>
      (first | exact hbb0 | rfl | exact hfret | exact hft1 | exact sm_get_of_perm_sorted hsorted2 hperm2 (by simp) | exact hwf_dst | exact hno_dst | skip)
    inext; isplitl [Hun_ret]; { iexact Hun_ret }; isplitl [Hpt1]; { iexact Hpt1 }; iintro Hpret Hpt1; dsimp only
    iapply (step_dead_pts env TermPost tid (callers ++ [caller_fr]) func locs2 (.BackToCaller (some nb) ub caller_ret_ptr) up t2 pt2 (.Ptr src_ptr_ty) (.Ptr (thin_ptr.widen none)) id2 (Target.ptrSize T) (Target.ptrAlign T) b0 _ [(t1, pt1), (ret, ret_ptr), (a0, p0)]) <;>
      (first | exact hbb0 | rfl | exact hft2 | exact hlay_src | exact hprov2 | exact hsorted2 | exact hperm2 | skip)
    isplitl [Htok2]; { iexact Htok2 }; isplitl [Hpt2]; { iexact Hpt2 }; iintro %locs3 %⟨hsorted3, hperm3⟩
    iapply (step_dead_pts env TermPost tid (callers ++ [caller_fr]) func locs3 (.BackToCaller (some nb) ub caller_ret_ptr) up t1 pt1 (.Ptr dst_ptr_ty) (.Ptr (thin_ptr.widen none)) id1 (Target.ptrSize T) (Target.ptrAlign T) b0 _ [(ret, ret_ptr), (a0, p0)]) <;>
      (first | exact hbb0 | rfl | exact hft1 | exact hlay_dst | exact hprov1 | exact hsorted3 | exact hperm3 | skip)
    isplitl [Htok1]; { iexact Htok1 }; isplitl [Hpt1]; { iexact Hpt1 }; iintro %locs4 %⟨hsorted4, hperm4⟩
    iapply (step_ret_1arg hwide env TermPost tid caller_fr func callers up ret a0 ret_ptr p0 caller_ret_ptr nb ub (.Ptr src_ptr_ty) (.Ptr dst_ptr_ty)
      (.Ptr (thin_ptr.widen none)) (.Ptr (thin_ptr.widen none)) id_ret id0 (Target.ptrSize T) (Target.ptrSize T) (Target.ptrAlign T) (Target.ptrAlign T) b0 _ locs4
      hret hfret hfa0 hlay_src hlay_dst hno_dst hwf_dst hprov_ret hprov0 hsorted4 hperm4 _ hbb0 rfl rfl)
    iframe Htok_ret Hpret Htok0 Hp0 HdstU Hcont
  · iempintro

/-- `NonNull::new_unchecked` (`arc mono #72`, `bbs=10`), parameterized over `mk` and `check_language_ub`. -/
theorem live_fn_spec_nonNull_new_unchecked
    {T : Type} [Target T] {hlc : HasLC} {GF : BundledGFunctors} [InvGS_gen hlc GF]
    [BasicMemGS T GF] [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF] (hwide : Target.WidePtrWf T)
    (env : GlobalEnv (BasicMem T)) (TermPost : TerminationInfo → IProp GF)
    (func chkUbFn : Function) (chkUbName : FnName) (ret a0 t2 t6 : LocalName) (b0 b1 b2 b3 b4 b7 b8 : BbName)
    (mk : PointerMetaKind) (thin_ptr : ThinPointer (BasicProvenance Unit)) (ptrMeta : Option (PointerMeta (BasicProvenance Unit)))
    (hmk : mk = .None ∨ mk = .ElementCount) (hwf : func.Wf T env.prog)
    (hargs : func.args = [a0]) (hret : func.ret = ret) (hstart : func.start = b0)
    (_hdist_ar : a0 ≠ ret) (hdist_2r : t2 ≠ ret) (hdist_2a : t2 ≠ a0) (hdist_6r : t6 ≠ ret) (hdist_6a : t6 ≠ a0)
    (hfret : func.locals.get ret = some (nonNullTy mk)) (hfa0 : func.locals.get a0 = some (.Ptr (.Raw mk)))
    (hft2 : func.locals.get t2 = some .Bool) (hft6 : func.locals.get t6 = some (.Ptr (.Raw mk)))
    (hbb0 : func.blocks.get b0 = some ⟨[.Validate (.Local a0) true, .StorageLive t2],
      .Call (.Constant (.FnPointer chkUbName) (.Ptr .FnPtr)) func.calling_convention [] (.Local t2) (some b8) (some b2), .Regular⟩)
    (hbb8 : func.blocks.get b8 = some ⟨[.Validate (.Local t2) false], .Goto b1, .Regular⟩)
    (hbb1 : func.blocks.get b1 = some ⟨[], .Switch (.UnOp (.Cast (.Transmute (.Int u8IntTy))) (.Load (.Local t2))) ⟨[(0, b4)]⟩ b3, .Regular⟩)
    (hbb4 : func.blocks.get b4 = some ⟨[], .Goto b7, .Regular⟩)
    (hbb7 : func.blocks.get b7 = some ⟨[.StorageDead t2, .StorageLive t6, .Assign (.Local t6) (.Load (.Local a0)),
      .Assign (.Local ret) (.UnOp (.Cast (.Transmute (nonNullTy mk))) (.Load (.Local t6))), .StorageDead t6], .Return, .Regular⟩)
    (chkUbPtr : ThinPointer (BasicProvenance Unit))
    (hChkPtr : env.fn_ptrs.get chkUbName = some chkUbPtr) (hChkFrom : (env.fnFromPtr (.Ptr (chkUbPtr.widen none))).run = .ret (.ok chkUbFn))
    (hChkWf : Function.Wf T chkUbFn env.prog) (hChkLocals : chkUbFn.localsValidSize T = true)
    (hChkConv : func.calling_convention = chkUbFn.calling_convention)
    (hChkRet : chkUbFn.locals.get chkUbFn.ret = some .Bool) (hChkArgs : chkUbFn.args = []) :
    live_fn_spec env TermPost chkUbFn (fun args => iprop(⌜args = []⌝)) (fun v => iprop(⌜v = .Bool false⌝)) ⊢
      live_fn_spec env TermPost func
        (fun args => iprop(⌜args = [(.Ptr (thin_ptr.widen ptrMeta), .Ptr (.Raw mk))] ∧
          ptrMetaValid T mk ptrMeta ∧ SpecInt.inBounds thin_ptr.addr .Unsigned (Target.ptrSize T) = true ∧ thin_ptr.addr ≠ 0⌝))
        (fun ret_val => iprop(⌜ret_val = .Ptr (thin_ptr.widen ptrMeta)⌝)) := by
  have hwf_raw : (Ty.Ptr (.Raw mk)).Wf T env.prog := (Function.wf_locals_get hwf hfa0).1
  have hwf_nn : (nonNullTy mk).Wf T env.prog := (Function.wf_locals_get hwf hfret).1
  have hwf_b : Ty.Wf T env.prog .Bool := (Function.wf_locals_get hwf hft2).1
  obtain ⟨rsz, ral, hlay_raw, hlay_nn⟩ : ∃ rsz ral,
      (Ty.Ptr (.Raw mk)).layout? T = some (.Sized rsz ral) ∧ (nonNullTy mk).layout? T = some (.Sized rsz ral) := by
    rcases hmk with rfl | rfl
    · exact ⟨Target.ptrSize T, Target.ptrAlign T, rawPtrTy_layout?_none T, nonNullTy_layout?_none T⟩
    · exact ⟨(Target.ptrSize T).mulNat 2, Target.ptrAlign T, rawPtrTy_layout?_elem T, nonNullTy_layout?_elem T⟩
  have hsz_raw := ty_wf_layout_sized_validSize T env.prog (.Ptr (.Raw mk)) rsz ral hwf_raw hlay_raw
  have hlay_b : Ty.layout? T .Bool = some (.Sized (Size.fromBytesConst 1) Align.ONE) := rfl
  have hsz_b := ty_wf_layout_sized_validSize T env.prog .Bool _ _ hwf_b hlay_b
  have hno_raw : (Ty.Ptr (.Raw mk)).hasNoSafePtrs = true := by simp [Ty.hasNoSafePtrs, PtrType.safePointee]
  have hno_nn : (nonNullTy mk).hasNoSafePtrs = true := by simp [nonNullTy, Ty.hasNoSafePtrs, PtrType.safePointee]
  iapply (enter_1arg_fn_spec_ctx env TermPost func ret a0 b0 (.Ptr (.Raw mk)) (nonNullTy mk) rsz rsz ral ral
    (.Ptr (thin_ptr.widen ptrMeta)) _ _ _
    iprop(⌜ptrMetaValid T mk ptrMeta ∧ SpecInt.inBounds thin_ptr.addr .Unsigned (Target.ptrSize T) = true ∧ thin_ptr.addr ≠ 0⌝)
    hargs hret hstart hfret hfa0 hlay_raw hlay_nn
    (fun _ => by iintro %⟨h0, h1, h2, h3⟩; subst h0; isplitr <;> (first | ipureintro; rfl | ipureintro; exact ⟨h1, h2, h3⟩)))
  intro tid callers caller_fr nb ub caller_ret_ptr up fr_locals ret_ptr p0 id_ret id0 hprov_ret hprov0 hsorted hperm0
  iintro ⟨#Hchk, %⟨hmeta, haddr, hnz⟩, Htok_ret, Hun_ret, Htok0, Hp0, HdstU, Hcont⟩
  iapply (live_wp_validate_local_noSafePtrs hwide env TermPost _ _ _ _ up _ a0 true (.Ptr (.Raw mk)) p0 (.Ptr (thin_ptr.widen ptrMeta))) <;>
    (first | exact hbb0 | rfl | exact hfa0 | exact sm_get_of_perm_sorted hsorted hperm0 (by simp) | exact hwf_raw | exact hno_raw | skip)
  inext; isplitl [Hp0]; { iexact Hp0 }; iintro Hp0
  iapply (step_storageLive_perm env TermPost _ _ _ _ up _ t2 .Bool (Size.fromBytesConst 1) Align.ONE [(ret, ret_ptr), (a0, p0)]) <;>
    (first | exact hbb0 | rfl | exact hft2 | exact hlay_b | exact hsz_b | exact hsorted | exact hperm0 | (intro _ hm; simp [hdist_2r, hdist_2a] at hm) | skip)
  inext; iintro %pt2 %id2 %locs1 %⟨hprov2, _, _, _⟩ %⟨hsorted1, hperm1⟩ Htok2 Hun2; dsimp only
  iapply (step_call_0arg_noSafe_ctx hwide env TermPost tid caller_fr func callers up locs1 caller_ret_ptr pt2 nb ub
    b0 _ chkUbFn chkUbName chkUbPtr t2 b8 b1 (some b2) [.Validate (.Local t2) false] .Bool (fun args => iprop(⌜args = []⌝)) (fun v => iprop(⌜v = .Bool false⌝))) <;>
    (first | exact hbb0 | rfl | exact hft2 | exact sm_get_of_perm_sorted hsorted1 hperm1 (by simp) | exact hwf_b | (simp [Ty.hasNoSafePtrs]; done) |
      exact hChkPtr | exact hChkFrom | exact hChkWf | exact hChkLocals | exact hChkConv | exact hChkRet | exact hChkArgs |
      (rw [checkAbiCompatibility.eq_def]; rfl) | exact hbb8 | exact Or.inr rfl | skip)
  inext; isplitl [Hun2]; { iexact Hun2 }; isplitr; { ipureintro; rfl }; isplitr; { iexact Hchk }; iintro %rv %hrv Hpt2; subst rv
  iapply (live_wp_switch_bool_transmute env TermPost _ _ _ _ up _ t2 ⟨[(0, b4)]⟩ b3 b3 b4 pt2 (.own 1) false) <;>
    (first | exact hbb1 | rfl | exact hft2 | exact sm_get_of_perm_sorted hsorted1 hperm1 (by simp) | exact hwf_b | skip)
  inext; isplitl [Hpt2]; { iexact Hpt2 }; isplit
  · iintro %hfalse _; cases hfalse
  · iintro _ Hpt2; dsimp only [StackFrame.jumpToBlock]
    iapply live_wp_goto <;> (first | exact hbb4 | rfl | skip)
    inext; dsimp only [StackFrame.jumpToBlock]
    iapply (step_dead_pts env TermPost tid (callers ++ [caller_fr]) func locs1 (.BackToCaller (some nb) ub caller_ret_ptr) up t2 pt2 .Bool (.Bool false) id2 (Size.fromBytesConst 1) Align.ONE b7 _ [(ret, ret_ptr), (a0, p0)]) <;>
      (first | exact hbb7 | rfl | exact hft2 | exact hlay_b | exact hprov2 | exact hsorted1 | exact hperm1 | skip)
    isplitl [Htok2]; { iexact Htok2 }; isplitl [Hpt2]; { iexact Hpt2 }; iintro %locs2 %⟨hsorted2, hperm2⟩
    iapply (step_live_load_noSafe hwide env TermPost tid (callers ++ [caller_fr]) func locs2 (.BackToCaller (some nb) ub caller_ret_ptr) up t6 a0 p0 (.Ptr (.Raw mk)) (.Ptr (thin_ptr.widen ptrMeta)) rsz ral b7 _ [(ret, ret_ptr), (a0, p0)]) <;>
      (first | exact hbb7 | rfl | exact hft6 | exact hfa0 | exact hlay_raw | exact hsz_raw | exact hwf_raw | exact hno_raw |
        exact hsorted2 | exact hperm2 | (intro _ hm; simp [hdist_6r, hdist_6a] at hm) | (simp; done) | skip)
    isplitl [Hp0]; { iexact Hp0 }; iintro %pt6 %id6 %locs3 %⟨hprov6, hsorted3, hperm3⟩ Htok6 Hpt6 Hp0
    iapply (live_wp_assign_transmute_raw_to_nonNull_uninit hwide env TermPost _ _ _ _ up _ ret t6 mk (nonNullTy mk) ret_ptr pt6 thin_ptr ptrMeta (.own 1) rfl hmk hmeta haddr hnz) <;>
      (first | exact hbb7 | rfl | exact hfret | exact hft6 | exact sm_get_of_perm_sorted hsorted3 hperm3 (by simp) | exact hwf_nn | exact hwf_raw | skip)
    inext; isplitl [Hun_ret]; { iexact Hun_ret }; isplitl [Hpt6]; { iexact Hpt6 }; iintro Hpret Hpt6; dsimp only
    iapply (step_dead_pts env TermPost tid (callers ++ [caller_fr]) func locs3 (.BackToCaller (some nb) ub caller_ret_ptr) up t6 pt6 (.Ptr (.Raw mk)) (.Ptr (thin_ptr.widen ptrMeta)) id6 rsz ral b7 _ [(ret, ret_ptr), (a0, p0)]) <;>
      (first | exact hbb7 | rfl | exact hft6 | exact hlay_raw | exact hprov6 | exact hsorted3 | exact hperm3 | skip)
    isplitl [Htok6]; { iexact Htok6 }; isplitl [Hpt6]; { iexact Hpt6 }; iintro %locs4 %⟨hsorted4, hperm4⟩
    iapply (step_ret_1arg hwide env TermPost tid caller_fr func callers up ret a0 ret_ptr p0 caller_ret_ptr nb ub (.Ptr (.Raw mk)) (nonNullTy mk)
      (.Ptr (thin_ptr.widen ptrMeta)) (.Ptr (thin_ptr.widen ptrMeta)) id_ret id0 rsz rsz ral ral b7 _ locs4 hret hfret hfa0 hlay_raw hlay_nn hno_nn hwf_nn hprov_ret hprov0 hsorted4 hperm4 _ hbb7 rfl rfl)
    iframe Htok_ret Hpret Htok0 Hp0 HdstU Hcont

/-- `NonNull::cast` (`arc mono #77`, `bbs=4`): calls `NonNull::as_ptr` then transmutes to destination `NonNull<U>`. -/
theorem live_fn_spec_nonNull_cast
    {T : Type} [Target T] {hlc : HasLC} {GF : BundledGFunctors} [InvGS_gen hlc GF]
    [BasicMemGS T GF] [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF] (hwide : Target.WidePtrWf T)
    (env : GlobalEnv (BasicMem T)) (TermPost : TerminationInfo → IProp GF)
    (func asPtrFn : Function) (asPtrName : FnName) (ret a0 t2 t3 t4 t5 : LocalName) (b0 b1 b2 b3 : BbName)
    (thin_ptr : ThinPointer (BasicProvenance Unit)) (hwf : func.Wf T env.prog)
    (hargs : func.args = [a0]) (hret : func.ret = ret) (hstart : func.start = b0)
    (hdist_2r : t2 ≠ ret) (hdist_2a : t2 ≠ a0) (hdist_3r : t3 ≠ ret) (hdist_3a : t3 ≠ a0) (hdist_32 : t3 ≠ t2)
    (hdist_4r : t4 ≠ ret) (hdist_4a : t4 ≠ a0) (hdist_42 : t4 ≠ t2) (hdist_43 : t4 ≠ t3)
    (hdist_5r : t5 ≠ ret) (hdist_5a : t5 ≠ a0) (hdist_52 : t5 ≠ t2) (hdist_53 : t5 ≠ t3) (hdist_54 : t5 ≠ t4)
    (hfret : func.locals.get ret = some (nonNullTy .None)) (hfa0 : func.locals.get a0 = some (nonNullTy .None))
    (hft2 : func.locals.get t2 = some (.Ptr (.Raw .None))) (hft3 : func.locals.get t3 = some (.Ptr (.Raw .None)))
    (hft4 : func.locals.get t4 = some (.Ptr (.Raw .None))) (hft5 : func.locals.get t5 = some (nonNullTy .None))
    (hbb0 : func.blocks.get b0 = some ⟨[.Validate (.Local a0) true, .StorageLive t2, .StorageLive t3, .StorageLive t4, .StorageLive t5,
       .Assign (.Local t5) (.Load (.Local a0))], .Call (.Constant (.FnPointer asPtrName) (.Ptr .FnPtr)) func.calling_convention
        [.InPlace (.Local t5)] (.Local t4) (some b3) (some b2), .Regular⟩)
    (hbb3 : func.blocks.get b3 = some ⟨[], .Goto b1, .Regular⟩)
    (hbb1 : func.blocks.get b1 = some ⟨[.StorageDead t5, .Assign (.Local t3) (.UnOp (.Cast (.Transmute (.Ptr (.Raw .None)))) (.Load (.Local t4))),
       .Assign (.Local t2) (.Load (.Local t3)), .StorageDead t4, .Assign (.Local ret) (.UnOp (.Cast (.Transmute (nonNullTy .None))) (.Load (.Local t2))),
       .StorageDead t3, .StorageDead t2], .Return, .Regular⟩)
    (asPtrPtr : ThinPointer (BasicProvenance Unit)) (hAsPtr : env.fn_ptrs.get asPtrName = some asPtrPtr)
    (hAsFrom : (env.fnFromPtr (.Ptr (asPtrPtr.widen none))).run = .ret (.ok asPtrFn))
    (hAsWf : Function.Wf T asPtrFn env.prog) (hAsLocals : asPtrFn.localsValidSize T = true)
    (hAsConv : func.calling_convention = asPtrFn.calling_convention) (hAsRet : asPtrFn.locals.get asPtrFn.ret = some (.Ptr (.Raw .None)))
    (as0 : LocalName) (hAsArgs : asPtrFn.args = [as0]) (hAsA0 : asPtrFn.locals.get as0 = some (nonNullTy .None)) :
    live_fn_spec env TermPost asPtrFn
        (fun args => iprop(⌜args = [(.Ptr (thin_ptr.widen none), nonNullTy .None)] ∧ SpecInt.inBounds thin_ptr.addr .Unsigned (Target.ptrSize T) = true⌝))
        (fun ret_val => iprop(⌜ret_val = .Ptr (thin_ptr.widen none)⌝)) ⊢
      live_fn_spec env TermPost func
        (fun args => iprop(⌜args = [(.Ptr (thin_ptr.widen none), nonNullTy .None)] ∧ SpecInt.inBounds thin_ptr.addr .Unsigned (Target.ptrSize T) = true ∧ thin_ptr.addr ≠ 0⌝))
        (fun ret_val => iprop(⌜ret_val = .Ptr (thin_ptr.widen none)⌝)) := by
  have hwf_nn : (nonNullTy .None).Wf T env.prog := (Function.wf_locals_get hwf hfa0).1
  have hwf_raw : (Ty.Ptr (.Raw .None)).Wf T env.prog := (Function.wf_locals_get hwf hft4).1
  have hlay_nn : (nonNullTy .None).layout? T = some (.Sized (Target.ptrSize T) (Target.ptrAlign T)) := rfl
  have hlay_raw : (Ty.Ptr (.Raw .None)).layout? T = some (.Sized (Target.ptrSize T) (Target.ptrAlign T)) := rfl
  have hsz_p := ty_wf_layout_sized_validSize T env.prog (nonNullTy .None) _ _ hwf_nn hlay_nn
  have hno_nn : (nonNullTy .None).hasNoSafePtrs = true := by simp [nonNullTy, Ty.hasNoSafePtrs, PtrType.safePointee]
  have hno_raw : (Ty.Ptr (.Raw .None)).hasNoSafePtrs = true := by simp [Ty.hasNoSafePtrs, PtrType.safePointee]
  iapply (enter_1arg_fn_spec_ctx env TermPost func ret a0 b0 (nonNullTy .None) (nonNullTy .None)
    (Target.ptrSize T) (Target.ptrSize T) (Target.ptrAlign T) (Target.ptrAlign T) (.Ptr (thin_ptr.widen none)) _ _ _
    iprop(⌜SpecInt.inBounds thin_ptr.addr .Unsigned (Target.ptrSize T) = true ∧ thin_ptr.addr ≠ 0⌝)
    hargs hret hstart hfret hfa0 hlay_nn hlay_nn
    (fun _ => by iintro %⟨h0, h1, h2⟩; subst h0; isplitr <;> (first | ipureintro; rfl | ipureintro; exact ⟨h1, h2⟩)))
  intro tid callers caller_fr nb ub caller_ret_ptr up fr_locals ret_ptr p0 id_ret id0 hprov_ret hprov0 hsorted hperm0
  iintro ⟨#Has, %⟨haddr, hnz⟩, Htok_ret, Hun_ret, Htok0, Hp0, HdstU, Hcont⟩
  iapply (live_wp_validate_local_noSafePtrs hwide env TermPost _ _ _ _ up _ a0 true (nonNullTy .None) p0 (.Ptr (thin_ptr.widen none))) <;>
    (first | exact hbb0 | rfl | exact hfa0 | exact sm_get_of_perm_sorted hsorted hperm0 (by simp) | exact hwf_nn | exact hno_nn | skip)
  inext; isplitl [Hp0]; · iexact Hp0
  iintro Hp0
  iapply (step_storageLive_perm env TermPost _ _ _ _ up _ t2 (.Ptr (.Raw .None)) (Target.ptrSize T) (Target.ptrAlign T) [(ret, ret_ptr), (a0, p0)]) <;>
    (first | exact hbb0 | rfl | exact hft2 | exact hlay_raw | exact hsz_p | exact hsorted | exact hperm0 | (intro _ hm; simp [hdist_2r, hdist_2a] at hm) | skip)
  inext; iintro %pt2 %id2 %locs1 %⟨hprov2, _, _, _⟩ %⟨hsorted1, hperm1⟩ Htok2 Hun2; dsimp only
  iapply (step_storageLive_perm env TermPost _ _ _ _ up _ t3 (.Ptr (.Raw .None)) (Target.ptrSize T) (Target.ptrAlign T) [(t2, pt2), (ret, ret_ptr), (a0, p0)]) <;>
    (first | exact hbb0 | rfl | exact hft3 | exact hlay_raw | exact hsz_p | exact hsorted1 | exact hperm1 | (intro _ hm; simp [hdist_32, hdist_3r, hdist_3a] at hm) | skip)
  inext; iintro %pt3 %id3 %locs2 %⟨hprov3, _, _, _⟩ %⟨hsorted2, hperm2⟩ Htok3 Hun3; dsimp only
  iapply (step_storageLive_perm env TermPost _ _ _ _ up _ t4 (.Ptr (.Raw .None)) (Target.ptrSize T) (Target.ptrAlign T) [(t3, pt3), (t2, pt2), (ret, ret_ptr), (a0, p0)]) <;>
    (first | exact hbb0 | rfl | exact hft4 | exact hlay_raw | exact hsz_p | exact hsorted2 | exact hperm2 | (intro _ hm; simp [hdist_43, hdist_42, hdist_4r, hdist_4a] at hm) | skip)
  inext; iintro %pt4 %id4 %locs3 %⟨hprov4, _, _, _⟩ %⟨hsorted3, hperm3⟩ Htok4 Hun4; dsimp only
  iapply (step_live_load_noSafe hwide env TermPost tid (callers ++ [caller_fr]) func locs3
    (.BackToCaller (some nb) ub caller_ret_ptr) up t5 a0 p0 (nonNullTy .None) (.Ptr (thin_ptr.widen none))
    (Target.ptrSize T) (Target.ptrAlign T) b0 _ [(t4, pt4), (t3, pt3), (t2, pt2), (ret, ret_ptr), (a0, p0)]) <;>
    (first | exact hbb0 | rfl | exact hft5 | exact hfa0 | exact hlay_nn | exact hsz_p | exact hwf_nn | exact hno_nn |
      exact hsorted3 | exact hperm3 | (intro _ hm; simp [hdist_54, hdist_53, hdist_52, hdist_5r, hdist_5a] at hm) | (simp; done) | skip)
  isplitl [Hp0]; · iexact Hp0
  iintro %pt5 %id5 %locs4 %⟨hprov5, hsorted4, hperm4⟩ Htok5 Hpt5 Hp0
  iapply (step_call_1arg_noSafe_ctx hwide env TermPost tid caller_fr func callers up locs4 caller_ret_ptr pt5 pt4 nb ub
    b0 _ asPtrFn asPtrName asPtrPtr t5 t4 as0 b3 b1 (some b2) [] (nonNullTy .None) (.Ptr (.Raw .None)) (nonNullTy .None) (.Ptr (thin_ptr.widen none))
    (fun args => iprop(⌜args = [(.Ptr (thin_ptr.widen none), nonNullTy .None)] ∧ SpecInt.inBounds thin_ptr.addr .Unsigned (Target.ptrSize T) = true⌝))
    (fun rv => iprop(⌜rv = .Ptr (thin_ptr.widen none)⌝))) <;>
    (first | exact hbb0 | rfl | exact hft5 | exact hft4 | exact sm_get_of_perm_sorted hsorted4 hperm4 (by simp) |
      exact hwf_nn | exact hwf_raw | exact hno_nn | exact hno_raw | exact hAsPtr | exact hAsFrom | exact hAsWf |
      exact hAsLocals | exact hAsConv | exact hAsRet | exact hAsArgs | exact hAsA0 |
      exact checkAbiCompat_raw_self .None (Or.inl rfl) | exact checkAbiCompat_nonNull_self .None (Or.inl rfl) | exact hbb3 | exact Or.inl rfl | skip)
  inext; isplitl [Hun4]; · iexact Hun4
  isplitl [Hpt5]; · iexact Hpt5
  isplitr; · ipureintro; exact ⟨rfl, haddr⟩
  isplitr; · iexact Has
  iintro %rv %hrv Hun5' Hpt4; subst rv
  iapply (step_dead_uninit env TermPost tid (callers ++ [caller_fr]) func locs4 (.BackToCaller (some nb) ub caller_ret_ptr) up
    t5 pt5 (nonNullTy .None) id5 (Target.ptrSize T) (Target.ptrAlign T) b1 _ [(t4, pt4), (t3, pt3), (t2, pt2), (ret, ret_ptr), (a0, p0)]) <;>
    (first | exact hbb1 | rfl | exact hft5 | exact hlay_nn | exact hprov5 | exact hsorted4 | exact hperm4 | skip)
  isplitl [Htok5]; · iexact Htok5
  isplitl [Hun5']; · iexact Hun5'
  iintro %locs5 %⟨hsorted5, hperm5⟩
  iapply (live_wp_assign_transmute_rawPtr_uninit hwide env TermPost _ _ _ _ up _ t3 t4 (.Raw .None) (.Raw .None) pt3 pt4 thin_ptr (.own 1)) <;>
    (first | exact hbb1 | rfl | exact hft3 | exact hft4 | exact sm_get_of_perm_sorted hsorted5 hperm5 (by simp) | exact hwf_raw |
      exact (fun (_ : TraitName) (h : PtrType.Raw .None = PtrType.VTablePtr _) => PtrType.noConfusion h) |
      exact (fun (h : PtrType.Raw .None = PtrType.FnPtr) => PtrType.noConfusion h) | exact haddr | skip)
  inext; isplitl [Hun3]; · iexact Hun3
  isplitl [Hpt4]; · iexact Hpt4
  iintro Hpt3 Hpt4; dsimp only
  iapply (live_wp_assign_load_local_uninit hwide env TermPost _ _ _ _ up _ t2 t3 (.Ptr (.Raw .None)) pt2 pt3 (.own 1) (.Ptr (thin_ptr.widen none))) <;>
    (first | exact hbb1 | rfl | exact hft2 | exact hft3 | exact sm_get_of_perm_sorted hsorted5 hperm5 (by simp) | exact hwf_raw | exact hno_raw | skip)
  inext; isplitl [Hun2]; · iexact Hun2
  isplitl [Hpt3]; · iexact Hpt3
  iintro Hpt2 Hpt3; dsimp only
  iapply (step_dead_pts env TermPost tid (callers ++ [caller_fr]) func locs5 (.BackToCaller (some nb) ub caller_ret_ptr) up
    t4 pt4 (.Ptr (.Raw .None)) (.Ptr (thin_ptr.widen none)) id4 (Target.ptrSize T) (Target.ptrAlign T) b1 _ [(t3, pt3), (t2, pt2), (ret, ret_ptr), (a0, p0)]) <;>
    (first | exact hbb1 | rfl | exact hft4 | exact hlay_raw | exact hprov4 | exact hsorted5 | exact hperm5 | skip)
  isplitl [Htok4]; · iexact Htok4
  isplitl [Hpt4]; · iexact Hpt4
  iintro %locs6 %⟨hsorted6, hperm6⟩
  iapply (live_wp_assign_transmute_raw_to_nonNull_uninit hwide env TermPost _ _ _ _ up _ ret t2 .None (nonNullTy .None) ret_ptr pt2 thin_ptr none (.own 1) rfl (Or.inl rfl) rfl haddr hnz) <;>
    (first | exact hbb1 | rfl | exact hfret | exact hft2 | exact sm_get_of_perm_sorted hsorted6 hperm6 (by simp) | exact hwf_nn | exact hwf_raw | skip)
  inext; isplitl [Hun_ret]; · iexact Hun_ret
  isplitl [Hpt2]; · iexact Hpt2
  iintro Hpret Hpt2; dsimp only
  iapply (step_dead_pts env TermPost tid (callers ++ [caller_fr]) func locs6 (.BackToCaller (some nb) ub caller_ret_ptr) up
    t3 pt3 (.Ptr (.Raw .None)) (.Ptr (thin_ptr.widen none)) id3 (Target.ptrSize T) (Target.ptrAlign T) b1 _ [(t2, pt2), (ret, ret_ptr), (a0, p0)]) <;>
    (first | exact hbb1 | rfl | exact hft3 | exact hlay_raw | exact hprov3 | exact hsorted6 | exact hperm6 | skip)
  isplitl [Htok3]; · iexact Htok3
  isplitl [Hpt3]; · iexact Hpt3
  iintro %locs7 %⟨hsorted7, hperm7⟩
  iapply (step_dead_pts env TermPost tid (callers ++ [caller_fr]) func locs7 (.BackToCaller (some nb) ub caller_ret_ptr) up
    t2 pt2 (.Ptr (.Raw .None)) (.Ptr (thin_ptr.widen none)) id2 (Target.ptrSize T) (Target.ptrAlign T) b1 _ [(ret, ret_ptr), (a0, p0)]) <;>
    (first | exact hbb1 | rfl | exact hft2 | exact hlay_raw | exact hprov2 | exact hsorted7 | exact hperm7 | skip)
  isplitl [Htok2]; · iexact Htok2
  isplitl [Hpt2]; · iexact Hpt2
  iintro %locs8 %⟨hsorted8, hperm8⟩
  iapply (step_ret_1arg hwide env TermPost tid caller_fr func callers up ret a0 ret_ptr p0 caller_ret_ptr nb ub
    (nonNullTy .None) (nonNullTy .None) (.Ptr (thin_ptr.widen none)) (.Ptr (thin_ptr.widen none)) id_ret id0
    (Target.ptrSize T) (Target.ptrSize T) (Target.ptrAlign T) (Target.ptrAlign T) b1 _ locs8
    hret hfret hfa0 hlay_nn hlay_nn hno_nn hwf_nn hprov_ret hprov0 hsorted8 hperm8 _ hbb1 rfl rfl)
  iframe Htok_ret Hpret Htok0 Hp0 HdstU Hcont

/-- Generic 4-BB 1-arg `noSafePtrs` call wrapper. -/
theorem live_fn_spec_1arg_call_wrap
    {T : Type} [Target T] {hlc : HasLC} {GF : BundledGFunctors} [InvGS_gen hlc GF]
    [BasicMemGS T GF] [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF] (hwide : Target.WidePtrWf T)
    (env : GlobalEnv (BasicMem T)) (TermPost : TerminationInfo → IProp GF)
    (func calleeFn : Function) (calleeName : FnName) (ret a0 tmp c0 : LocalName) (b0 b1 b2 b3 : BbName)
    (a0Ty retTy c0Ty : Ty) (asz rsz : Size) (aal ral : Align) (inVal outVal : MrValue) (b3_stmts : List Statement)
    (Pre_fn Pre_c : SpecList (MrValue × Ty) → IProp GF) (Post_c : MrValue → IProp GF)
    (hwf : func.Wf T env.prog) (hargs : func.args = [a0]) (hret : func.ret = ret) (hstart : func.start = b0)
    (_hdist_ar : a0 ≠ ret) (hdist_tr : tmp ≠ ret) (hdist_ta : tmp ≠ a0)
    (hfret : func.locals.get ret = some retTy) (hfa0 : func.locals.get a0 = some a0Ty) (hftmp : func.locals.get tmp = some a0Ty)
    (hlay_a : a0Ty.layout? T = some (.Sized asz aal)) (hlay_r : retTy.layout? T = some (.Sized rsz ral))
    (hno_a : a0Ty.hasNoSafePtrs = true) (hno_r : retTy.hasNoSafePtrs = true)
    (hbb0 : func.blocks.get b0 = some ⟨[.Validate (.Local a0) true, .StorageLive tmp, .Assign (.Local tmp) (.Load (.Local a0))],
      .Call (.Constant (.FnPointer calleeName) (.Ptr .FnPtr)) func.calling_convention [.InPlace (.Local tmp)] (.Local ret) (some b3) (some b2), .Regular⟩)
    (hbb3 : func.blocks.get b3 = some ⟨b3_stmts, .Goto b1, .Regular⟩) (hb3 : b3_stmts = [] ∨ b3_stmts = [.Validate (.Local ret) false])
    (hbb1 : func.blocks.get b1 = some ⟨[.StorageDead tmp], .Return, .Regular⟩)
    (calleePtr : ThinPointer (BasicProvenance Unit)) (hCPtr : env.fn_ptrs.get calleeName = some calleePtr)
    (hCFrom : (env.fnFromPtr (.Ptr (calleePtr.widen none))).run = .ret (.ok calleeFn))
    (hCWf : Function.Wf T calleeFn env.prog) (hCLocals : calleeFn.localsValidSize T = true)
    (hCConv : func.calling_convention = calleeFn.calling_convention) (hCRet : calleeFn.locals.get calleeFn.ret = some retTy)
    (hCArgs : calleeFn.args = [c0]) (hCA0 : calleeFn.locals.get c0 = some c0Ty)
    (hcompat_r : checkAbiCompatibility retTy retTy = .ret true) (hcompat_a : checkAbiCompatibility a0Ty c0Ty = .ret true)
    (Hpre_link : ∀ args, Pre_fn args ⊢ ⌜args = [(inVal, a0Ty)]⌝ ∗ Pre_c [(inVal, a0Ty)])
    (Hpost_link : ∀ rv, Post_c rv ⊢ ⌜rv = outVal⌝) :
    live_fn_spec env TermPost calleeFn Pre_c Post_c ⊢
      live_fn_spec env TermPost func Pre_fn (fun ret_val => iprop(⌜ret_val = outVal⌝)) := by
  have hwf_a : a0Ty.Wf T env.prog := (Function.wf_locals_get hwf hfa0).1
  have hwf_r : retTy.Wf T env.prog := (Function.wf_locals_get hwf hfret).1
  have hsz_a := ty_wf_layout_sized_validSize T env.prog a0Ty asz aal hwf_a hlay_a
  iapply (enter_1arg_fn_spec_ctx env TermPost func ret a0 b0 a0Ty retTy asz rsz aal ral
    inVal Pre_fn (fun ret_val => iprop(⌜ret_val = outVal⌝)) (live_fn_spec env TermPost calleeFn Pre_c Post_c)
    (Pre_c [(inVal, a0Ty)]) hargs hret hstart hfret hfa0 hlay_a hlay_r Hpre_link)
  intro tid callers caller_fr nb ub caller_ret_ptr up fr_locals ret_ptr p0 id_ret id0 hprov_ret hprov0 hsorted hperm0
  iintro ⟨#Hcal, Hpre, Htok_ret, Hun_ret, Htok0, Hp0, HdstU, Hcont⟩
  iapply (live_wp_validate_local_noSafePtrs hwide env TermPost _ _ _ _ up _ a0 true a0Ty p0 inVal) <;>
    (first | exact hbb0 | rfl | exact hfa0 | exact sm_get_of_perm_sorted hsorted hperm0 (by simp) | exact hwf_a | exact hno_a | skip)
  inext; isplitl [Hp0]; { iexact Hp0 }; iintro Hp0
  iapply (step_live_load_noSafe hwide env TermPost tid (callers ++ [caller_fr]) func fr_locals (.BackToCaller (some nb) ub caller_ret_ptr) up tmp a0 p0 a0Ty inVal asz aal b0 _ [(ret, ret_ptr), (a0, p0)]) <;>
    (first | exact hbb0 | rfl | exact hftmp | exact hfa0 | exact hlay_a | exact hsz_a | exact hwf_a | exact hno_a |
      exact hsorted | exact hperm0 | (intro _ hm; simp [hdist_tr, hdist_ta] at hm) | (simp; done) | skip)
  isplitl [Hp0]; { iexact Hp0 }; iintro %ptmp %idtmp %locs1 %⟨hprov_tmp, hsorted1, hperm1⟩ Htok_tmp Hptmp Hp0
  iapply (step_call_1arg_noSafe_ctx hwide env TermPost tid caller_fr func callers up locs1 caller_ret_ptr ptmp ret_ptr nb ub
    b0 _ calleeFn calleeName calleePtr tmp ret c0 b3 b1 (some b2) b3_stmts a0Ty retTy c0Ty inVal Pre_c Post_c) <;>
    (first | exact hbb0 | rfl | exact hftmp | exact hfret | exact sm_get_of_perm_sorted hsorted1 hperm1 (by simp) | exact hwf_a | exact hwf_r | exact hno_a | exact hno_r |
      exact hCPtr | exact hCFrom | exact hCWf | exact hCLocals | exact hCConv | exact hCRet | exact hCArgs | exact hCA0 | exact hcompat_r | exact hcompat_a | exact hbb3 | exact hb3 | skip)
  inext; isplitl [Hun_ret]; { iexact Hun_ret }; isplitl [Hptmp]; { iexact Hptmp }; isplitl [Hpre]; { iexact Hpre }; isplitr; · iexact Hcal
  iintro %rv Hpost Huntmp' Hpret; ihave %hrv := Hpost_link rv $$ Hpost; subst rv
  iapply (step_dead_uninit env TermPost tid (callers ++ [caller_fr]) func locs1 (.BackToCaller (some nb) ub caller_ret_ptr) up tmp ptmp a0Ty idtmp asz aal b1 _ [(ret, ret_ptr), (a0, p0)]) <;>
    (first | exact hbb1 | rfl | exact hftmp | exact hlay_a | exact hprov_tmp | exact hsorted1 | exact hperm1 | skip)
  isplitl [Htok_tmp]; { iexact Htok_tmp }; isplitl [Huntmp']; { iexact Huntmp' }; iintro %locs2 %⟨hsorted2, hperm2⟩
  iapply (step_ret_1arg hwide env TermPost tid caller_fr func callers up ret a0 ret_ptr p0 caller_ret_ptr nb ub a0Ty retTy inVal outVal id_ret id0 asz rsz aal ral b1 _ locs2
    hret hfret hfa0 hlay_a hlay_r hno_r hwf_r hprov_ret hprov0 hsorted2 hperm2 _ hbb1 rfl rfl)
  iframe Htok_ret Hpret Htok0 Hp0 HdstU Hcont

/-- `NonNull::as_mut_ptr` (1-BB thin/slice transmute variant, identical CFG to `NonNull::as_ptr`). -/
theorem live_fn_spec_nonNull_as_mut_ptr
    {T : Type} [Target T] {hlc : HasLC} {GF : BundledGFunctors} [InvGS_gen hlc GF]
    [BasicMemGS T GF] [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF] (hwide : Target.WidePtrWf T)
    (env : GlobalEnv (BasicMem T)) (TermPost : TerminationInfo → IProp GF)
    (func : Function) (ret a0 tmp : LocalName) (b0 : BbName) (mk : PointerMetaKind)
    (thin_ptr : ThinPointer (BasicProvenance Unit)) (ptrMeta : Option (PointerMeta (BasicProvenance Unit)))
    (hmk : mk = .None ∨ mk = .ElementCount) (hwf : func.Wf T env.prog)
    (hargs : func.args = [a0]) (hret : func.ret = ret) (hstart : func.start = b0)
    (hdist_ar : a0 ≠ ret) (hdist_tr : tmp ≠ ret) (hdist_ta : tmp ≠ a0)
    (hfret : func.locals.get ret = some (.Ptr (.Raw mk)))
    (hfa0 : func.locals.get a0 = some (nonNullTy mk)) (hftmp : func.locals.get tmp = some (nonNullTy mk))
    (hbb0 : func.blocks.get b0 = some ⟨[.Validate (.Local a0) true, .StorageLive tmp, .Assign (.Local tmp) (.Load (.Local a0)),
       .Assign (.Local ret) (.UnOp (.Cast (.Transmute (.Ptr (.Raw mk)))) (.Load (.Local tmp))), .StorageDead tmp], .Return, .Regular⟩) :
    ⊢ live_fn_spec env TermPost func
        (fun args => iprop(⌜args = [(.Ptr (thin_ptr.widen ptrMeta), nonNullTy mk)] ∧
          ptrMetaValid T mk ptrMeta ∧ SpecInt.inBounds thin_ptr.addr .Unsigned (Target.ptrSize T) = true⌝))
        (fun ret_val => iprop(⌜ret_val = .Ptr (thin_ptr.widen ptrMeta)⌝)) :=
  live_fn_spec_nonNull_as_ptr hwide env TermPost func ret a0 tmp b0 mk thin_ptr ptrMeta hmk hwf hargs hret hstart hdist_ar hdist_tr hdist_ta hfret hfa0 hftmp hbb0

/-- `NonNull::as_mut_ptr` (4-BB call wrapper calling `NonNull::as_ptr`). -/
theorem live_fn_spec_nonNull_as_mut_ptr_call
    {T : Type} [Target T] {hlc : HasLC} {GF : BundledGFunctors} [InvGS_gen hlc GF]
    [BasicMemGS T GF] [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF] (hwide : Target.WidePtrWf T)
    (env : GlobalEnv (BasicMem T)) (TermPost : TerminationInfo → IProp GF)
    (func asPtrFn : Function) (asPtrName : FnName) (ret a0 tmp c0 : LocalName) (b0 b1 b2 b3 : BbName)
    (mk : PointerMetaKind) (thin_ptr : ThinPointer (BasicProvenance Unit))
    (ptrMeta : Option (PointerMeta (BasicProvenance Unit))) (b3_stmts : List Statement)
    (hmk : mk = .None ∨ mk = .ElementCount) (hwf : func.Wf T env.prog)
    (hargs : func.args = [a0]) (hret : func.ret = ret) (hstart : func.start = b0)
    (hdist_ar : a0 ≠ ret) (hdist_tr : tmp ≠ ret) (hdist_ta : tmp ≠ a0)
    (hfret : func.locals.get ret = some (.Ptr (.Raw mk)))
    (hfa0 : func.locals.get a0 = some (nonNullTy mk)) (hftmp : func.locals.get tmp = some (nonNullTy mk))
    (hbb0 : func.blocks.get b0 = some ⟨[.Validate (.Local a0) true, .StorageLive tmp, .Assign (.Local tmp) (.Load (.Local a0))],
      .Call (.Constant (.FnPointer asPtrName) (.Ptr .FnPtr)) func.calling_convention [.InPlace (.Local tmp)] (.Local ret) (some b3) (some b2), .Regular⟩)
    (hbb3 : func.blocks.get b3 = some ⟨b3_stmts, .Goto b1, .Regular⟩) (hb3 : b3_stmts = [] ∨ b3_stmts = [.Validate (.Local ret) false])
    (hbb1 : func.blocks.get b1 = some ⟨[.StorageDead tmp], .Return, .Regular⟩)
    (asPtrPtr : ThinPointer (BasicProvenance Unit)) (hPtr : env.fn_ptrs.get asPtrName = some asPtrPtr)
    (hFrom : (env.fnFromPtr (.Ptr (asPtrPtr.widen none))).run = .ret (.ok asPtrFn))
    (hWf : Function.Wf T asPtrFn env.prog) (hLoc : asPtrFn.localsValidSize T = true)
    (hConv : func.calling_convention = asPtrFn.calling_convention) (hCRet : asPtrFn.locals.get asPtrFn.ret = some (.Ptr (.Raw mk)))
    (hCArgs : asPtrFn.args = [c0]) (hCA0 : asPtrFn.locals.get c0 = some (nonNullTy mk)) :
    live_fn_spec env TermPost asPtrFn
        (fun args => iprop(⌜args = [(.Ptr (thin_ptr.widen ptrMeta), nonNullTy mk)] ∧ ptrMetaValid T mk ptrMeta ∧ SpecInt.inBounds thin_ptr.addr .Unsigned (Target.ptrSize T) = true⌝))
        (fun ret_val => iprop(⌜ret_val = .Ptr (thin_ptr.widen ptrMeta)⌝)) ⊢
      live_fn_spec env TermPost func
        (fun args => iprop(⌜args = [(.Ptr (thin_ptr.widen ptrMeta), nonNullTy mk)] ∧ ptrMetaValid T mk ptrMeta ∧ SpecInt.inBounds thin_ptr.addr .Unsigned (Target.ptrSize T) = true⌝))
        (fun ret_val => iprop(⌜ret_val = .Ptr (thin_ptr.widen ptrMeta)⌝)) := by
  obtain ⟨sz, hlay_nn, hlay_raw, hcompat_r, hcompat_a⟩ : ∃ sz,
      (nonNullTy mk).layout? T = some (.Sized sz (Target.ptrAlign T)) ∧ (Ty.Ptr (.Raw mk)).layout? T = some (.Sized sz (Target.ptrAlign T)) ∧
      checkAbiCompatibility (.Ptr (.Raw mk)) (.Ptr (.Raw mk)) = .ret true ∧ checkAbiCompatibility (nonNullTy mk) (nonNullTy mk) = .ret true := by
    rcases hmk with rfl | rfl
    · exact ⟨Target.ptrSize T, nonNullTy_layout?_none T, rawPtrTy_layout?_none T, checkAbiCompat_raw_self .None (Or.inl rfl), checkAbiCompat_nonNull_self .None (Or.inl rfl)⟩
    · exact ⟨(Target.ptrSize T).mulNat 2, nonNullTy_layout?_elem T, rawPtrTy_layout?_elem T, checkAbiCompat_raw_self .ElementCount (Or.inr rfl), checkAbiCompat_nonNull_self .ElementCount (Or.inr rfl)⟩
  exact live_fn_spec_1arg_call_wrap hwide env TermPost func asPtrFn asPtrName ret a0 tmp c0 b0 b1 b2 b3
    (nonNullTy mk) (.Ptr (.Raw mk)) (nonNullTy mk) sz sz (Target.ptrAlign T) (Target.ptrAlign T) (.Ptr (thin_ptr.widen ptrMeta)) (.Ptr (thin_ptr.widen ptrMeta)) b3_stmts
    _ _ _ hwf hargs hret hstart hdist_ar hdist_tr hdist_ta hfret hfa0 hftmp hlay_nn hlay_raw
    (by simp [nonNullTy, Ty.hasNoSafePtrs, PtrType.safePointee]) (by simp [Ty.hasNoSafePtrs, PtrType.safePointee])
    hbb0 hbb3 hb3 hbb1 asPtrPtr hPtr hFrom hWf hLoc hConv hCRet hCArgs hCA0 hcompat_r hcompat_a
    (fun _ => by iintro %⟨h0, h1, h2⟩; subst h0; isplitr <;> (first | ipureintro; rfl | ipureintro; exact ⟨rfl, h1, h2⟩)) (fun _ => .rfl)

/-- `NonNull::as_non_null_ptr` (`containers #45` / `arc #50`, `bbs=4`): calls `NonNull::cast`. -/
theorem live_fn_spec_nonNull_as_non_null_ptr
    {T : Type} [Target T] {hlc : HasLC} {GF : BundledGFunctors} [InvGS_gen hlc GF]
    [BasicMemGS T GF] [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF] (hwide : Target.WidePtrWf T)
    (env : GlobalEnv (BasicMem T)) (TermPost : TerminationInfo → IProp GF)
    (func castFn : Function) (castName : FnName) (ret a0 tmp c0 : LocalName) (b0 b1 b2 b3 : BbName)
    (thin_ptr : ThinPointer (BasicProvenance Unit)) (count : Int) (b3_stmts : List Statement)
    (hwf : func.Wf T env.prog) (hargs : func.args = [a0]) (hret : func.ret = ret) (hstart : func.start = b0)
    (hdist_ar : a0 ≠ ret) (hdist_tr : tmp ≠ ret) (hdist_ta : tmp ≠ a0)
    (hfret : func.locals.get ret = some (nonNullTy .None)) (hfa0 : func.locals.get a0 = some (nonNullTy .ElementCount)) (hftmp : func.locals.get tmp = some (nonNullTy .ElementCount))
    (hbb0 : func.blocks.get b0 = some ⟨[.Validate (.Local a0) true, .StorageLive tmp, .Assign (.Local tmp) (.Load (.Local a0))],
      .Call (.Constant (.FnPointer castName) (.Ptr .FnPtr)) func.calling_convention [.InPlace (.Local tmp)] (.Local ret) (some b3) (some b2), .Regular⟩)
    (hbb3 : func.blocks.get b3 = some ⟨b3_stmts, .Goto b1, .Regular⟩) (hb3 : b3_stmts = [] ∨ b3_stmts = [.Validate (.Local ret) false])
    (hbb1 : func.blocks.get b1 = some ⟨[.StorageDead tmp], .Return, .Regular⟩)
    (castPtr : ThinPointer (BasicProvenance Unit)) (hPtr : env.fn_ptrs.get castName = some castPtr)
    (hFrom : (env.fnFromPtr (.Ptr (castPtr.widen none))).run = .ret (.ok castFn))
    (hWf : Function.Wf T castFn env.prog) (hLoc : castFn.localsValidSize T = true)
    (hConv : func.calling_convention = castFn.calling_convention) (hCRet : castFn.locals.get castFn.ret = some (nonNullTy .None))
    (hCArgs : castFn.args = [c0]) (hCA0 : castFn.locals.get c0 = some (nonNullTy .ElementCount)) :
    live_fn_spec env TermPost castFn
        (fun args => iprop(⌜args = [(.Ptr (thin_ptr.widen (some (.ElementCount count))), nonNullTy .ElementCount)] ∧
          (IntType.usizeTy T).canRepresent count = true ∧ SpecInt.inBounds thin_ptr.addr .Unsigned (Target.ptrSize T) = true ∧ thin_ptr.addr ≠ 0⌝))
        (fun ret_val => iprop(⌜ret_val = .Ptr (thin_ptr.widen none)⌝)) ⊢
      live_fn_spec env TermPost func
        (fun args => iprop(⌜args = [(.Ptr (thin_ptr.widen (some (.ElementCount count))), nonNullTy .ElementCount)] ∧
          (IntType.usizeTy T).canRepresent count = true ∧ SpecInt.inBounds thin_ptr.addr .Unsigned (Target.ptrSize T) = true ∧ thin_ptr.addr ≠ 0⌝))
        (fun ret_val => iprop(⌜ret_val = .Ptr (thin_ptr.widen none)⌝)) :=
  live_fn_spec_1arg_call_wrap hwide env TermPost func castFn castName ret a0 tmp c0 b0 b1 b2 b3
    (nonNullTy .ElementCount) (nonNullTy .None) (nonNullTy .ElementCount) ((Target.ptrSize T).mulNat 2) (Target.ptrSize T) (Target.ptrAlign T) (Target.ptrAlign T)
    (.Ptr (thin_ptr.widen (some (.ElementCount count)))) (.Ptr (thin_ptr.widen none)) b3_stmts
    _ _ _ hwf hargs hret hstart hdist_ar hdist_tr hdist_ta hfret hfa0 hftmp (nonNullTy_layout?_elem T) (nonNullTy_layout?_none T)
    (by simp [nonNullTy, Ty.hasNoSafePtrs, PtrType.safePointee]) (by simp [nonNullTy, Ty.hasNoSafePtrs, PtrType.safePointee])
    hbb0 hbb3 hb3 hbb1 castPtr hPtr hFrom hWf hLoc hConv hCRet hCArgs hCA0
    (checkAbiCompat_nonNull_self .None (Or.inl rfl)) (checkAbiCompat_nonNull_self .ElementCount (Or.inr rfl))
    (fun _ => by iintro %⟨h0, h1, h2, h3⟩; subst h0; isplitr <;> (first | ipureintro; rfl | ipureintro; exact ⟨rfl, h1, h2, h3⟩)) (fun _ => .rfl)

/-- `NonNull::cast_slice` / `mut_ptr::cast_slice` (4-BB slice pointer cast wrapper). -/
theorem live_fn_spec_nonNull_cast_slice
    {T : Type} [Target T] {hlc : HasLC} {GF : BundledGFunctors} [InvGS_gen hlc GF]
    [BasicMemGS T GF] [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF] (hwide : Target.WidePtrWf T)
    (env : GlobalEnv (BasicMem T)) (TermPost : TerminationInfo → IProp GF)
    (func castFn : Function) (castName : FnName) (ret a0 tmp c0 : LocalName) (b0 b1 b2 b3 : BbName)
    (ptrTy : Ty) (mk_ok : ptrTy = nonNullTy .ElementCount ∨ ptrTy = .Ptr (.Raw .ElementCount))
    (thin_ptr : ThinPointer (BasicProvenance Unit)) (count : Int) (b3_stmts : List Statement)
    (hwf : func.Wf T env.prog) (hargs : func.args = [a0]) (hret : func.ret = ret) (hstart : func.start = b0)
    (hdist_ar : a0 ≠ ret) (hdist_tr : tmp ≠ ret) (hdist_ta : tmp ≠ a0)
    (hfret : func.locals.get ret = some ptrTy) (hfa0 : func.locals.get a0 = some ptrTy) (hftmp : func.locals.get tmp = some ptrTy)
    (hbb0 : func.blocks.get b0 = some ⟨[.Validate (.Local a0) true, .StorageLive tmp, .Assign (.Local tmp) (.Load (.Local a0))],
      .Call (.Constant (.FnPointer castName) (.Ptr .FnPtr)) func.calling_convention [.InPlace (.Local tmp)] (.Local ret) (some b3) (some b2), .Regular⟩)
    (hbb3 : func.blocks.get b3 = some ⟨b3_stmts, .Goto b1, .Regular⟩) (hb3 : b3_stmts = [] ∨ b3_stmts = [.Validate (.Local ret) false])
    (hbb1 : func.blocks.get b1 = some ⟨[.StorageDead tmp], .Return, .Regular⟩)
    (castPtr : ThinPointer (BasicProvenance Unit)) (hPtr : env.fn_ptrs.get castName = some castPtr)
    (hFrom : (env.fnFromPtr (.Ptr (castPtr.widen none))).run = .ret (.ok castFn))
    (hWf : Function.Wf T castFn env.prog) (hLoc : castFn.localsValidSize T = true)
    (hConv : func.calling_convention = castFn.calling_convention) (hCRet : castFn.locals.get castFn.ret = some ptrTy)
    (hCArgs : castFn.args = [c0]) (hCA0 : castFn.locals.get c0 = some ptrTy) :
    live_fn_spec env TermPost castFn
        (fun args => iprop(⌜args = [(.Ptr (thin_ptr.widen (some (.ElementCount count))), ptrTy)] ∧
          (IntType.usizeTy T).canRepresent count = true ∧ SpecInt.inBounds thin_ptr.addr .Unsigned (Target.ptrSize T) = true⌝))
        (fun ret_val => iprop(⌜ret_val = .Ptr (thin_ptr.widen (some (.ElementCount count)))⌝)) ⊢
      live_fn_spec env TermPost func
        (fun args => iprop(⌜args = [(.Ptr (thin_ptr.widen (some (.ElementCount count))), ptrTy)] ∧
          (IntType.usizeTy T).canRepresent count = true ∧ SpecInt.inBounds thin_ptr.addr .Unsigned (Target.ptrSize T) = true⌝))
        (fun ret_val => iprop(⌜ret_val = .Ptr (thin_ptr.widen (some (.ElementCount count)))⌝)) := by
  obtain ⟨hlay, hno, hcompat⟩ : ptrTy.layout? T = some (.Sized ((Target.ptrSize T).mulNat 2) (Target.ptrAlign T)) ∧
      ptrTy.hasNoSafePtrs = true ∧ checkAbiCompatibility ptrTy ptrTy = .ret true := by
    rcases mk_ok with rfl | rfl
    · exact ⟨nonNullTy_layout?_elem T, by simp [nonNullTy, Ty.hasNoSafePtrs, PtrType.safePointee], checkAbiCompat_nonNull_self .ElementCount (Or.inr rfl)⟩
    · exact ⟨rawPtrTy_layout?_elem T, by simp [Ty.hasNoSafePtrs, PtrType.safePointee], checkAbiCompat_raw_self .ElementCount (Or.inr rfl)⟩
  exact live_fn_spec_1arg_call_wrap hwide env TermPost func castFn castName ret a0 tmp c0 b0 b1 b2 b3
    ptrTy ptrTy ptrTy ((Target.ptrSize T).mulNat 2) ((Target.ptrSize T).mulNat 2) (Target.ptrAlign T) (Target.ptrAlign T)
    (.Ptr (thin_ptr.widen (some (.ElementCount count)))) (.Ptr (thin_ptr.widen (some (.ElementCount count)))) b3_stmts
    _ _ _ hwf hargs hret hstart hdist_ar hdist_tr hdist_ta hfret hfa0 hftmp hlay hlay hno hno
    hbb0 hbb3 hb3 hbb1 castPtr hPtr hFrom hWf hLoc hConv hCRet hCArgs hCA0 hcompat hcompat
    (fun _ => by iintro %⟨h0, h1, h2⟩; subst h0; isplitr <;> (first | ipureintro; rfl | ipureintro; exact ⟨rfl, h1, h2⟩)) (fun _ => .rfl)

private theorem enter_2arg_fn_spec_ctx
    {T : Type} [Target T] {hlc : HasLC} {GF : BundledGFunctors} [InvGS_gen hlc GF]
    [BasicMemGS T GF] [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF]
    (env : GlobalEnv (BasicMem T)) (TermPost : TerminationInfo → IProp GF)
    (func : Function) (ret a0 a1 : LocalName) (b0 : BbName)
    (a0Ty a1Ty retTy : Ty) (a0sz a1sz rsz : Size) (a0al a1al ral : Align)
    (inVal0 inVal1 : MrValue) (Pre : SpecList (MrValue × Ty) → IProp GF) (Post : MrValue → IProp GF)
    (Δ Extra : IProp GF) [Persistent Δ]
    (hargs : func.args = [a0, a1]) (hret : func.ret = ret) (hstart : func.start = b0)
    (hfret : func.locals.get ret = some retTy) (hfa0 : func.locals.get a0 = some a0Ty) (hfa1 : func.locals.get a1 = some a1Ty)
    (hlay_a0 : a0Ty.layout? T = some (.Sized a0sz a0al)) (hlay_a1 : a1Ty.layout? T = some (.Sized a1sz a1al))
    (hlay_r : retTy.layout? T = some (.Sized rsz ral))
    (Hpre_link : ∀ args, Pre args ⊢ ⌜args = [(inVal0, a0Ty), (inVal1, a1Ty)]⌝ ∗ Extra)
    (Henter : ∀ (tid : ThreadId) (callers : SpecList (StackFrame (BasicMem T)))
      (caller_fr : StackFrame (BasicMem T)) (nb : BbName) (ub : Option BbName)
      (caller_ret_ptr : ThinPointer (BasicProvenance Unit)) (up : SpecList (ThinPointer (BasicProvenance Unit)))
      (fr_locals : SpecMap LocalName (ThinPointer (BasicProvenance Unit)))
      (ret_ptr p0 p1 : ThinPointer (BasicProvenance Unit)) (id_ret id0 id1 : AllocId),
      ret_ptr.provenance = some (id_ret, ()) → p0.provenance = some (id0, ()) → p1.provenance = some (id1, ()) →
        specMapSorted fr_locals → List.Perm fr_locals.entries [(ret, ret_ptr), (a0, p0), (a1, p1)] →
        (Δ ∗ Extra ∗
          stackSlotTok T id_ret .Stack ret_ptr.addr rsz ral ∗
          live_place_pts_uninit T env { ptr := ret_ptr.widen none, aligned := true } (.own 1) retTy ∗
          stackSlotTok T id0 .Stack p0.addr a0sz a0al ∗
          live_place_pts T env { ptr := p0.widen none, aligned := true } (.own 1) inVal0 a0Ty ∗
          stackSlotTok T id1 .Stack p1.addr a1sz a1al ∗
          live_place_pts T env { ptr := p1.widen none, aligned := true } (.own 1) inVal1 a1Ty ∗
          live_place_pts_uninit T env { ptr := caller_ret_ptr.widen none, aligned := true } (.own 1) retTy ∗
          ∀ ret_val caller_th',
            ⌜({ stack := callers ++ [caller_fr], state := .Enabled, unwind_payloads := up } : Thread (BasicMem T)).jumpToBlock nb = .ret caller_th'⌝ -∗
            Post ret_val -∗
            live_place_pts T env { ptr := caller_ret_ptr.widen none, aligned := true } (.own 1) ret_val retTy -∗
            threadWP env TermPost tid caller_th') ⊢
          cfg_region_wp env TermPost tid (fun _ _ => iprop(False))
            { stack := callers ++ [caller_fr] ++ [⟨func, fr_locals, StackPopAction.BackToCaller (some nb) ub caller_ret_ptr, b0, 0, ()⟩],
              state := .Enabled, unwind_payloads := up }) :
    Δ ⊢ live_fn_spec env TermPost func Pre Post := by
  iapply enter_fn_spec_ctx
  intro tid callers caller_fr nb ub caller_ret_ptr up fr_locals ret_ptr arg_ptrs args callee_ret_ty hret_ty hperm hlen1 hlen2 hsorted callee_fr
  rw [hret, hfret] at hret_ty; cases hret_ty
  iintro ⟨#HΔ, Hpre, Hret_fr, Hargs_fr, HdstU, Hcont⟩
  icases (Hpre_link args) $$ Hpre with ⟨%hargs_eq, Hext⟩; subst hargs_eq
  rcases arg_ptrs with _ | ⟨p0, _ | ⟨p1, _ | _⟩⟩
  · cases hlen2
  · simp only [List.length_cons, List.length_nil] at hlen2; omega
  · icases live_frame_ret_pts_unpack env callee_fr ret_ptr retTy rsz ral hlay_r $$ Hret_fr with ⟨%id_ret, %⟨_, hprov_ret, _, _⟩, Htok_ret, Hun_ret⟩
    icases live_frame_args_pts_cons env callee_fr func.args a0 [a1] hargs p0 [p1] (inVal0, a0Ty) [(inVal1, a1Ty)] $$ Hargs_fr with ⟨Harg0, Hargs_tl⟩
    icases live_frame_args_pts_cons env callee_fr [a1] a1 [] rfl p1 [] (inVal1, a1Ty) [] $$ Hargs_tl with ⟨Harg1, _⟩
    icases live_frame_arg_pts_unpack env callee_fr a0 p0 inVal0 a0Ty a0Ty a0sz a0al hfa0 hlay_a0 $$ Harg0 with ⟨%id0, %⟨_, _, hprov0, _, _, _⟩, Htok0, Hp0⟩
    icases live_frame_arg_pts_unpack env callee_fr a1 p1 inVal1 a1Ty a1Ty a1sz a1al hfa1 hlay_a1 $$ Harg1 with ⟨%id1, %⟨_, _, hprov1, _, _, _⟩, Htok1, Hp1⟩
    have hperm0 : List.Perm fr_locals.entries [(ret, ret_ptr), (a0, p0), (a1, p1)] := by simpa [hret, hargs] using hperm
    dsimp only [callee_fr]; rw [hstart]
    iapply (Henter tid callers caller_fr nb ub caller_ret_ptr up fr_locals ret_ptr p0 p1 id_ret id0 id1 hprov_ret hprov0 hprov1 hsorted hperm0)
    iframe HΔ Hext Htok_ret Hun_ret Htok0 Hp0 Htok1 Hp1 HdstU Hcont
  · simp only [List.length_cons, List.length_nil] at hlen2; omega

/-- Generic 4-BB 2-arg `noSafePtrs` call wrapper. -/
theorem live_fn_spec_2arg_call_wrap
    {T : Type} [Target T] {hlc : HasLC} {GF : BundledGFunctors} [InvGS_gen hlc GF]
    [BasicMemGS T GF] [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF] (hwide : Target.WidePtrWf T)
    (env : GlobalEnv (BasicMem T)) (TermPost : TerminationInfo → IProp GF)
    (func calleeFn : Function) (calleeName : FnName) (ret a0 a1 t0 t1 c0 c1 : LocalName) (b0 b1 b2 b3 : BbName)
    (a0Ty a1Ty retTy c0Ty c1Ty : Ty) (a0sz a1sz rsz : Size) (a0al a1al ral : Align)
    (inVal0 inVal1 outVal : MrValue) (b3_stmts : List Statement)
    (Pre_fn Pre_c : SpecList (MrValue × Ty) → IProp GF) (Post_c : MrValue → IProp GF)
    (hwf : func.Wf T env.prog) (hargs : func.args = [a0, a1]) (hret : func.ret = ret) (hstart : func.start = b0)
    (hdist_0r : t0 ≠ ret) (hdist_0a0 : t0 ≠ a0) (hdist_0a1 : t0 ≠ a1)
    (hdist_1r : t1 ≠ ret) (hdist_1a0 : t1 ≠ a0) (hdist_1a1 : t1 ≠ a1) (hdist_10 : t1 ≠ t0)
    (hfret : func.locals.get ret = some retTy) (hfa0 : func.locals.get a0 = some a0Ty) (hfa1 : func.locals.get a1 = some a1Ty)
    (hft0 : func.locals.get t0 = some a0Ty) (hft1 : func.locals.get t1 = some a1Ty)
    (hlay_a0 : a0Ty.layout? T = some (.Sized a0sz a0al)) (hlay_a1 : a1Ty.layout? T = some (.Sized a1sz a1al))
    (hlay_r : retTy.layout? T = some (.Sized rsz ral))
    (hno_a0 : a0Ty.hasNoSafePtrs = true) (hno_a1 : a1Ty.hasNoSafePtrs = true) (hno_r : retTy.hasNoSafePtrs = true)
    (hbb0 : func.blocks.get b0 = some ⟨[.Validate (.Local a0) true, .Validate (.Local a1) true,
       .StorageLive t0, .Assign (.Local t0) (.Load (.Local a0)), .StorageLive t1, .Assign (.Local t1) (.Load (.Local a1))],
      .Call (.Constant (.FnPointer calleeName) (.Ptr .FnPtr)) func.calling_convention [.InPlace (.Local t0), .InPlace (.Local t1)] (.Local ret) (some b3) (some b2), .Regular⟩)
    (hbb3 : func.blocks.get b3 = some ⟨b3_stmts, .Goto b1, .Regular⟩) (hb3 : b3_stmts = [] ∨ b3_stmts = [.Validate (.Local ret) false])
    (hbb1 : func.blocks.get b1 = some ⟨[.StorageDead t1, .StorageDead t0], .Return, .Regular⟩)
    (calleePtr : ThinPointer (BasicProvenance Unit)) (hCPtr : env.fn_ptrs.get calleeName = some calleePtr)
    (hCFrom : (env.fnFromPtr (.Ptr (calleePtr.widen none))).run = .ret (.ok calleeFn))
    (hCWf : Function.Wf T calleeFn env.prog) (hCLocals : calleeFn.localsValidSize T = true)
    (hCConv : func.calling_convention = calleeFn.calling_convention) (hCRet : calleeFn.locals.get calleeFn.ret = some retTy)
    (hCArgs : calleeFn.args = [c0, c1]) (hCA0 : calleeFn.locals.get c0 = some c0Ty) (hCA1 : calleeFn.locals.get c1 = some c1Ty)
    (hcompat_r : checkAbiCompatibility retTy retTy = .ret true) (hcompat_a0 : checkAbiCompatibility a0Ty c0Ty = .ret true) (hcompat_a1 : checkAbiCompatibility a1Ty c1Ty = .ret true)
    (Hpre_link : ∀ args, Pre_fn args ⊢ ⌜args = [(inVal0, a0Ty), (inVal1, a1Ty)]⌝ ∗ Pre_c [(inVal0, a0Ty), (inVal1, a1Ty)])
    (Hpost_link : ∀ rv, Post_c rv ⊢ ⌜rv = outVal⌝) :
    live_fn_spec env TermPost calleeFn Pre_c Post_c ⊢
      live_fn_spec env TermPost func Pre_fn (fun ret_val => iprop(⌜ret_val = outVal⌝)) := by
  have hwf_a0 : a0Ty.Wf T env.prog := (Function.wf_locals_get hwf hfa0).1
  have hwf_a1 : a1Ty.Wf T env.prog := (Function.wf_locals_get hwf hfa1).1
  have hwf_r : retTy.Wf T env.prog := (Function.wf_locals_get hwf hfret).1
  have hsz_a0 := ty_wf_layout_sized_validSize T env.prog a0Ty a0sz a0al hwf_a0 hlay_a0
  have hsz_a1 := ty_wf_layout_sized_validSize T env.prog a1Ty a1sz a1al hwf_a1 hlay_a1
  iapply (enter_2arg_fn_spec_ctx env TermPost func ret a0 a1 b0 a0Ty a1Ty retTy a0sz a1sz rsz a0al a1al ral
    inVal0 inVal1 Pre_fn (fun ret_val => iprop(⌜ret_val = outVal⌝)) (live_fn_spec env TermPost calleeFn Pre_c Post_c)
    (Pre_c [(inVal0, a0Ty), (inVal1, a1Ty)]) hargs hret hstart hfret hfa0 hfa1 hlay_a0 hlay_a1 hlay_r Hpre_link)
  intro tid callers caller_fr nb ub caller_ret_ptr up fr_locals ret_ptr p0 p1 id_ret id0 id1 hprov_ret hprov0 hprov1 hsorted hperm0
  iintro ⟨#Hcal, Hpre, Htok_ret, Hun_ret, Htok0, Hp0, Htok1, Hp1, HdstU, Hcont⟩
  iapply (live_wp_validate_local_noSafePtrs hwide env TermPost _ _ _ _ up _ a0 true a0Ty p0 inVal0) <;>
    (first | exact hbb0 | rfl | exact hfa0 | exact sm_get_of_perm_sorted hsorted hperm0 (by simp) | exact hwf_a0 | exact hno_a0 | skip)
  inext; isplitl [Hp0]; { iexact Hp0 }; iintro Hp0
  iapply (live_wp_validate_local_noSafePtrs hwide env TermPost _ _ _ _ up _ a1 true a1Ty p1 inVal1) <;>
    (first | exact hbb0 | rfl | exact hfa1 | exact sm_get_of_perm_sorted hsorted hperm0 (by simp) | exact hwf_a1 | exact hno_a1 | skip)
  inext; isplitl [Hp1]; { iexact Hp1 }; iintro Hp1
  iapply (step_live_load_noSafe hwide env TermPost tid (callers ++ [caller_fr]) func fr_locals (.BackToCaller (some nb) ub caller_ret_ptr) up t0 a0 p0 a0Ty inVal0 a0sz a0al b0 _ [(ret, ret_ptr), (a0, p0), (a1, p1)]) <;>
    (first | exact hbb0 | rfl | exact hft0 | exact hfa0 | exact hlay_a0 | exact hsz_a0 | exact hwf_a0 | exact hno_a0 |
      exact hsorted | exact hperm0 | (intro _ hm; simp [hdist_0r, hdist_0a0, hdist_0a1] at hm) | (simp; done) | skip)
  isplitl [Hp0]; { iexact Hp0 }; iintro %pt0 %id_t0 %locs1 %⟨hprov_t0, hsorted1, hperm1⟩ Htok_t0 Hpt0 Hp0
  iapply (step_live_load_noSafe hwide env TermPost tid (callers ++ [caller_fr]) func locs1 (.BackToCaller (some nb) ub caller_ret_ptr) up t1 a1 p1 a1Ty inVal1 a1sz a1al b0 _ [(t0, pt0), (ret, ret_ptr), (a0, p0), (a1, p1)]) <;>
    (first | exact hbb0 | rfl | exact hft1 | exact hfa1 | exact hlay_a1 | exact hsz_a1 | exact hwf_a1 | exact hno_a1 |
      exact hsorted1 | exact hperm1 | (intro _ hm; simp [hdist_10, hdist_1r, hdist_1a0, hdist_1a1] at hm) | (simp; done) | skip)
  isplitl [Hp1]; { iexact Hp1 }; iintro %pt1 %id_t1 %locs2 %⟨hprov_t1, hsorted2, hperm2⟩ Htok_t1 Hpt1 Hp1
  iapply (step_call_2arg_noSafe_ctx hwide env TermPost tid caller_fr func callers up locs2 caller_ret_ptr pt0 pt1 ret_ptr nb ub
    b0 _ calleeFn calleeName calleePtr t0 t1 ret c0 c1 b3 b1 (some b2) b3_stmts a0Ty a1Ty retTy c0Ty c1Ty inVal0 inVal1 Pre_c Post_c) <;>
    (first | exact hbb0 | rfl | exact hft0 | exact hft1 | exact hfret | exact sm_get_of_perm_sorted hsorted2 hperm2 (by simp) | exact hwf_a0 | exact hwf_a1 | exact hwf_r | exact hno_a0 | exact hno_a1 | exact hno_r |
      exact hCPtr | exact hCFrom | exact hCWf | exact hCLocals | exact hCConv | exact hCRet | exact hCArgs | exact hCA0 | exact hCA1 | exact hcompat_r | exact hcompat_a0 | exact hcompat_a1 | exact hbb3 | exact hb3 | skip)
  inext; isplitl [Hun_ret]; { iexact Hun_ret }; isplitl [Hpt0]; { iexact Hpt0 }; isplitl [Hpt1]; { iexact Hpt1 }; isplitl [Hpre]; { iexact Hpre }; isplitr; · iexact Hcal
  iintro %rv Hpost Hunt0' Hunt1' Hpret; ihave %hrv := Hpost_link rv $$ Hpost; subst rv
  iapply (step_dead_uninit env TermPost tid (callers ++ [caller_fr]) func locs2 (.BackToCaller (some nb) ub caller_ret_ptr) up t1 pt1 a1Ty id_t1 a1sz a1al b1 _ [(t0, pt0), (ret, ret_ptr), (a0, p0), (a1, p1)]) <;>
    (first | exact hbb1 | rfl | exact hft1 | exact hlay_a1 | exact hprov_t1 | exact hsorted2 | exact hperm2 | skip)
  isplitl [Htok_t1]; { iexact Htok_t1 }; isplitl [Hunt1']; { iexact Hunt1' }; iintro %locs3 %⟨hsorted3, hperm3⟩
  iapply (step_dead_uninit env TermPost tid (callers ++ [caller_fr]) func locs3 (.BackToCaller (some nb) ub caller_ret_ptr) up t0 pt0 a0Ty id_t0 a0sz a0al b1 _ [(ret, ret_ptr), (a0, p0), (a1, p1)]) <;>
    (first | exact hbb1 | rfl | exact hft0 | exact hlay_a0 | exact hprov_t0 | exact hsorted3 | exact hperm3 | skip)
  isplitl [Htok_t0]; { iexact Htok_t0 }; isplitl [Hunt0']; { iexact Hunt0' }; iintro %locs4 %⟨hsorted4, hperm4⟩
  iapply (step_ret_2arg hwide env TermPost tid caller_fr func callers up ret a0 a1 ret_ptr p0 p1 caller_ret_ptr nb ub a0Ty a1Ty retTy inVal0 inVal1 outVal id_ret id0 id1 a0sz a1sz rsz a0al a1al ral b1 _ locs4
    hret hfret hfa0 hfa1 hlay_a0 hlay_a1 hlay_r hno_r hwf_r hprov_ret hprov0 hprov1 hsorted4 hperm4 _ hbb1 rfl rfl)
  iframe Htok_ret Hpret Htok0 Hp0 Htok1 Hp1 HdstU Hcont

/-- `mut_ptr::cast` (3-temporary Charon lowering, `bbs=1`). -/
theorem live_fn_spec_mutPtr_cast_3tmp
    {T : Type} [Target T] {hlc : HasLC} {GF : BundledGFunctors} [InvGS_gen hlc GF]
    [BasicMemGS T GF] [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF] (hwide : Target.WidePtrWf T)
    (env : GlobalEnv (BasicMem T)) (TermPost : TerminationInfo → IProp GF)
    (func : Function) (ret a0 t1 t2 t3 : LocalName) (b0 : BbName) (src_ptr_ty dst_ptr_ty : PtrType)
    (thin_ptr : ThinPointer (BasicProvenance Unit))
    (hsrc_mk : src_ptr_ty.metaKind = .None) (hsrc_safe : src_ptr_ty.safePointee = none)
    (hdst_mk : dst_ptr_ty.metaKind = .None) (hdst_safe : dst_ptr_ty.safePointee = none)
    (hnot_vt : ∀ tn, dst_ptr_ty ≠ .VTablePtr tn) (hnot_fn : dst_ptr_ty ≠ .FnPtr)
    (hwf : func.Wf T env.prog) (hargs : func.args = [a0]) (hret : func.ret = ret) (hstart : func.start = b0)
    (hdist_1r : t1 ≠ ret) (hdist_1a : t1 ≠ a0) (hdist_2r : t2 ≠ ret) (hdist_2a : t2 ≠ a0) (hdist_21 : t2 ≠ t1)
    (hdist_3r : t3 ≠ ret) (hdist_3a : t3 ≠ a0) (hdist_31 : t3 ≠ t1) (hdist_32 : t3 ≠ t2)
    (hfret : func.locals.get ret = some (.Ptr dst_ptr_ty)) (hfa0 : func.locals.get a0 = some (.Ptr src_ptr_ty))
    (hft1 : func.locals.get t1 = some (.Ptr dst_ptr_ty)) (hft2 : func.locals.get t2 = some (.Ptr dst_ptr_ty)) (hft3 : func.locals.get t3 = some (.Ptr src_ptr_ty))
    (hbb0 : func.blocks.get b0 = some ⟨[.Validate (.Local a0) true, .StorageLive t1, .StorageLive t2, .StorageLive t3,
       .Assign (.Local t3) (.Load (.Local a0)), .Assign (.Local t2) (.UnOp (.Cast (.Transmute (.Ptr dst_ptr_ty))) (.Load (.Local t3))),
       .Assign (.Local t1) (.Load (.Local t2)), .Assign (.Local ret) (.Load (.Local t1)),
       .StorageDead t3, .StorageDead t2, .StorageDead t1], .Return, .Regular⟩) :
    ⊢ live_fn_spec env TermPost func
        (fun args => iprop(⌜args = [(.Ptr (thin_ptr.widen none), .Ptr src_ptr_ty)] ∧ SpecInt.inBounds thin_ptr.addr .Unsigned (Target.ptrSize T) = true⌝))
        (fun ret_val => iprop(⌜ret_val = .Ptr (thin_ptr.widen none)⌝)) := by
  have hwf_src : (Ty.Ptr src_ptr_ty).Wf T env.prog := (Function.wf_locals_get hwf hfa0).1
  have hwf_dst : (Ty.Ptr dst_ptr_ty).Wf T env.prog := (Function.wf_locals_get hwf hfret).1
  have hlay_src : (Ty.Ptr src_ptr_ty).layout? T = some (.Sized (Target.ptrSize T) (Target.ptrAlign T)) := by unfold Ty.layout?; rw [hsrc_mk]; rfl
  have hlay_dst : (Ty.Ptr dst_ptr_ty).layout? T = some (.Sized (Target.ptrSize T) (Target.ptrAlign T)) := by unfold Ty.layout?; rw [hdst_mk]; rfl
  have hsz_p := ty_wf_layout_sized_validSize T env.prog (.Ptr dst_ptr_ty) _ _ hwf_dst hlay_dst
  have hno_src : (Ty.Ptr src_ptr_ty).hasNoSafePtrs = true := by simp [Ty.hasNoSafePtrs, hsrc_safe]
  have hno_dst : (Ty.Ptr dst_ptr_ty).hasNoSafePtrs = true := by simp [Ty.hasNoSafePtrs, hdst_safe]
  iapply (enter_1arg_fn_spec_ctx env TermPost func ret a0 b0 (.Ptr src_ptr_ty) (.Ptr dst_ptr_ty)
    (Target.ptrSize T) (Target.ptrSize T) (Target.ptrAlign T) (Target.ptrAlign T)
    (.Ptr (thin_ptr.widen none)) _ _ iprop(emp) iprop(⌜SpecInt.inBounds thin_ptr.addr .Unsigned (Target.ptrSize T) = true⌝)
    hargs hret hstart hfret hfa0 hlay_src hlay_dst (fun _ => by iintro %⟨h0, h1⟩; subst h0; isplitr <;> (first | ipureintro; rfl | ipureintro; exact h1)))
  · intro tid callers caller_fr nb ub caller_ret_ptr up fr_locals ret_ptr p0 id_ret id0 hprov_ret hprov0 hsorted hperm0
    iintro ⟨_, %haddr, Htok_ret, Hun_ret, Htok0, Hp0, HdstU, Hcont⟩
    iapply (live_wp_validate_local_noSafePtrs hwide env TermPost _ _ _ _ up _ a0 true (.Ptr src_ptr_ty) p0 (.Ptr (thin_ptr.widen none))) <;>
      (first | exact hbb0 | rfl | exact hfa0 | exact sm_get_of_perm_sorted hsorted hperm0 (by simp) | exact hwf_src | exact hno_src | skip)
    inext; isplitl [Hp0]; { iexact Hp0 }; iintro Hp0
    iapply (step_storageLive_perm env TermPost _ _ _ _ up _ t1 (.Ptr dst_ptr_ty) (Target.ptrSize T) (Target.ptrAlign T) [(ret, ret_ptr), (a0, p0)]) <;>
      (first | exact hbb0 | rfl | exact hft1 | exact hlay_dst | exact hsz_p | exact hsorted | exact hperm0 | (intro _ hm; simp [hdist_1r, hdist_1a] at hm) | skip)
    inext; iintro %pt1 %id1 %locs1 %⟨hprov1, _, _, _⟩ %⟨hsorted1, hperm1⟩ Htok1 Hun1; dsimp only
    iapply (step_storageLive_perm env TermPost _ _ _ _ up _ t2 (.Ptr dst_ptr_ty) (Target.ptrSize T) (Target.ptrAlign T) [(t1, pt1), (ret, ret_ptr), (a0, p0)]) <;>
      (first | exact hbb0 | rfl | exact hft2 | exact hlay_dst | exact hsz_p | exact hsorted1 | exact hperm1 | (intro _ hm; simp [hdist_21, hdist_2r, hdist_2a] at hm) | skip)
    inext; iintro %pt2 %id2 %locs2 %⟨hprov2, _, _, _⟩ %⟨hsorted2, hperm2⟩ Htok2 Hun2; dsimp only
    iapply (step_live_load_noSafe hwide env TermPost tid (callers ++ [caller_fr]) func locs2 (.BackToCaller (some nb) ub caller_ret_ptr) up t3 a0 p0 (.Ptr src_ptr_ty)
      (.Ptr (thin_ptr.widen none)) (Target.ptrSize T) (Target.ptrAlign T) b0 _ [(t2, pt2), (t1, pt1), (ret, ret_ptr), (a0, p0)]) <;>
      (first | exact hbb0 | rfl | exact hft3 | exact hfa0 | exact hlay_src | exact hsz_p | exact hwf_src | exact hno_src |
        exact hsorted2 | exact hperm2 | (intro _ hm; simp [hdist_32, hdist_31, hdist_3r, hdist_3a] at hm) | (simp; done) | skip)
    isplitl [Hp0]; { iexact Hp0 }; iintro %pt3 %id3 %locs3 %⟨hprov3, hsorted3, hperm3⟩ Htok3 Hpt3 Hp0
    iapply (live_wp_assign_transmute_rawPtr_uninit hwide env TermPost _ _ _ _ up _ t2 t3 src_ptr_ty dst_ptr_ty pt2 pt3 thin_ptr (.own 1)) <;>
      (first | exact hbb0 | rfl | exact hft2 | exact hft3 | exact sm_get_of_perm_sorted hsorted3 hperm3 (by simp) | exact hwf_src | exact hwf_dst |
        exact hsrc_mk | exact hsrc_safe | exact hdst_mk | exact hdst_safe | exact hnot_vt | exact hnot_fn | exact haddr | skip)
    inext; isplitl [Hun2]; { iexact Hun2 }; isplitl [Hpt3]; { iexact Hpt3 }; iintro Hpt2 Hpt3; dsimp only
    iapply (live_wp_assign_load_local_uninit hwide env TermPost _ _ _ _ up _ t1 t2 (.Ptr dst_ptr_ty) pt1 pt2 (.own 1) (.Ptr (thin_ptr.widen none))) <;>
      (first | exact hbb0 | rfl | exact hft1 | exact hft2 | exact sm_get_of_perm_sorted hsorted3 hperm3 (by simp) | exact hwf_dst | exact hno_dst | skip)
    inext; isplitl [Hun1]; { iexact Hun1 }; isplitl [Hpt2]; { iexact Hpt2 }; iintro Hpt1 Hpt2; dsimp only
    iapply (live_wp_assign_load_local_uninit hwide env TermPost _ _ _ _ up _ ret t1 (.Ptr dst_ptr_ty) ret_ptr pt1 (.own 1) (.Ptr (thin_ptr.widen none))) <;>
      (first | exact hbb0 | rfl | exact hfret | exact hft1 | exact sm_get_of_perm_sorted hsorted3 hperm3 (by simp) | exact hwf_dst | exact hno_dst | skip)
    inext; isplitl [Hun_ret]; { iexact Hun_ret }; isplitl [Hpt1]; { iexact Hpt1 }; iintro Hpret Hpt1; dsimp only
    iapply (step_dead_pts env TermPost tid (callers ++ [caller_fr]) func locs3 (.BackToCaller (some nb) ub caller_ret_ptr) up t3 pt3 (.Ptr src_ptr_ty) (.Ptr (thin_ptr.widen none)) id3 (Target.ptrSize T) (Target.ptrAlign T) b0 _ [(t2, pt2), (t1, pt1), (ret, ret_ptr), (a0, p0)]) <;>
      (first | exact hbb0 | rfl | exact hft3 | exact hlay_src | exact hprov3 | exact hsorted3 | exact hperm3 | skip)
    isplitl [Htok3]; { iexact Htok3 }; isplitl [Hpt3]; { iexact Hpt3 }; iintro %locs4 %⟨hsorted4, hperm4⟩
    iapply (step_dead_pts env TermPost tid (callers ++ [caller_fr]) func locs4 (.BackToCaller (some nb) ub caller_ret_ptr) up t2 pt2 (.Ptr dst_ptr_ty) (.Ptr (thin_ptr.widen none)) id2 (Target.ptrSize T) (Target.ptrAlign T) b0 _ [(t1, pt1), (ret, ret_ptr), (a0, p0)]) <;>
      (first | exact hbb0 | rfl | exact hft2 | exact hlay_dst | exact hprov2 | exact hsorted4 | exact hperm4 | skip)
    isplitl [Htok2]; { iexact Htok2 }; isplitl [Hpt2]; { iexact Hpt2 }; iintro %locs5 %⟨hsorted5, hperm5⟩
    iapply (step_dead_pts env TermPost tid (callers ++ [caller_fr]) func locs5 (.BackToCaller (some nb) ub caller_ret_ptr) up t1 pt1 (.Ptr dst_ptr_ty) (.Ptr (thin_ptr.widen none)) id1 (Target.ptrSize T) (Target.ptrAlign T) b0 _ [(ret, ret_ptr), (a0, p0)]) <;>
      (first | exact hbb0 | rfl | exact hft1 | exact hlay_dst | exact hprov1 | exact hsorted5 | exact hperm5 | skip)
    isplitl [Htok1]; { iexact Htok1 }; isplitl [Hpt1]; { iexact Hpt1 }; iintro %locs6 %⟨hsorted6, hperm6⟩
    iapply (step_ret_1arg hwide env TermPost tid caller_fr func callers up ret a0 ret_ptr p0 caller_ret_ptr nb ub (.Ptr src_ptr_ty) (.Ptr dst_ptr_ty)
      (.Ptr (thin_ptr.widen none)) (.Ptr (thin_ptr.widen none)) id_ret id0 (Target.ptrSize T) (Target.ptrSize T) (Target.ptrAlign T) (Target.ptrAlign T) b0 _ locs6
      hret hfret hfa0 hlay_src hlay_dst hno_dst hwf_dst hprov_ret hprov0 hsorted6 hperm6 _ hbb0 rfl rfl)
    iframe Htok_ret Hpret Htok0 Hp0 HdstU Hcont
  · iempintro

/-- `mut_ptr::cast_slice` (1-BB slice raw pointer transmute `*mut [T] -> *mut [U]`). -/
theorem live_fn_spec_mutPtr_cast_slice
    {T : Type} [Target T] {hlc : HasLC} {GF : BundledGFunctors} [InvGS_gen hlc GF]
    [BasicMemGS T GF] [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF] (hwide : Target.WidePtrWf T)
    (env : GlobalEnv (BasicMem T)) (TermPost : TerminationInfo → IProp GF)
    (func : Function) (ret a0 tmp : LocalName) (b0 : BbName) (old_ptr_ty new_ptr_ty : PtrType)
    (thin_ptr : ThinPointer (BasicProvenance Unit)) (count : Int)
    (hold_mk : old_ptr_ty.metaKind = .ElementCount) (hold_safe : old_ptr_ty.safePointee = none)
    (hnew_mk : new_ptr_ty.metaKind = .ElementCount) (hnew_safe : new_ptr_ty.safePointee = none)
    (hwf_raw : (Ty.Ptr (.Raw .ElementCount)).Wf T env.prog)
    (hwf : func.Wf T env.prog) (hargs : func.args = [a0]) (hret : func.ret = ret) (hstart : func.start = b0)
    (hdist_tr : tmp ≠ ret) (hdist_ta : tmp ≠ a0)
    (hfret : func.locals.get ret = some (.Ptr new_ptr_ty)) (hfa0 : func.locals.get a0 = some (.Ptr old_ptr_ty)) (hftmp : func.locals.get tmp = some (.Ptr old_ptr_ty))
    (hbb0 : func.blocks.get b0 = some ⟨[.Validate (.Local a0) true, .StorageLive tmp, .Assign (.Local tmp) (.Load (.Local a0)),
       .Assign (.Local ret) (.UnOp (.Cast (.Transmute (.Ptr new_ptr_ty))) (.Load (.Local tmp))), .StorageDead tmp], .Return, .Regular⟩) :
    ⊢ live_fn_spec env TermPost func
        (fun args => iprop(⌜args = [(.Ptr (thin_ptr.widen (some (.ElementCount count))), .Ptr old_ptr_ty)] ∧
          (IntType.usizeTy T).canRepresent count = true ∧ SpecInt.inBounds thin_ptr.addr .Unsigned (Target.ptrSize T) = true⌝))
        (fun ret_val => iprop(⌜ret_val = .Ptr (thin_ptr.widen (some (.ElementCount count)))⌝)) := by
  have hwf_old : (Ty.Ptr old_ptr_ty).Wf T env.prog := (Function.wf_locals_get hwf hfa0).1
  have hwf_new : (Ty.Ptr new_ptr_ty).Wf T env.prog := (Function.wf_locals_get hwf hfret).1
  have hlay_old : (Ty.Ptr old_ptr_ty).layout? T = some (.Sized ((Target.ptrSize T).mulNat 2) (Target.ptrAlign T)) := by unfold Ty.layout?; rw [hold_mk]; rfl
  have hlay_new : (Ty.Ptr new_ptr_ty).layout? T = some (.Sized ((Target.ptrSize T).mulNat 2) (Target.ptrAlign T)) := by unfold Ty.layout?; rw [hnew_mk]; rfl
  have hsz_2p := ty_wf_layout_sized_validSize T env.prog (.Ptr old_ptr_ty) _ _ hwf_old hlay_old
  have hno_old : (Ty.Ptr old_ptr_ty).hasNoSafePtrs = true := by simp [Ty.hasNoSafePtrs, hold_safe]
  have hno_new : (Ty.Ptr new_ptr_ty).hasNoSafePtrs = true := by simp [Ty.hasNoSafePtrs, hnew_safe]
  iapply (enter_1arg_fn_spec_ctx env TermPost func ret a0 b0 (.Ptr old_ptr_ty) (.Ptr new_ptr_ty)
    ((Target.ptrSize T).mulNat 2) ((Target.ptrSize T).mulNat 2) (Target.ptrAlign T) (Target.ptrAlign T)
    (.Ptr (thin_ptr.widen (some (.ElementCount count)))) _ _ iprop(emp)
    iprop(⌜(IntType.usizeTy T).canRepresent count = true ∧ SpecInt.inBounds thin_ptr.addr .Unsigned (Target.ptrSize T) = true⌝)
    hargs hret hstart hfret hfa0 hlay_old hlay_new
    (fun _ => by iintro %⟨h0, h1, h2⟩; subst h0; isplitr <;> (first | ipureintro; rfl | ipureintro; exact ⟨h1, h2⟩)))
  · intro tid callers caller_fr nb ub caller_ret_ptr up fr_locals ret_ptr p0 id_ret id0 hprov_ret hprov0 hsorted hperm0
    iintro ⟨_, %⟨hcnt, haddr⟩, Htok_ret, Hun_ret, Htok0, Hp0, HdstU, Hcont⟩
    iapply (live_wp_validate_local_noSafePtrs hwide env TermPost _ _ _ _ up _ a0 true (.Ptr old_ptr_ty) p0
      (.Ptr (thin_ptr.widen (some (.ElementCount count))))) <;>
      (first | exact hbb0 | rfl | exact hfa0 | exact sm_get_of_perm_sorted hsorted hperm0 (by simp) | exact hwf_old | exact hno_old | skip)
    inext; isplitl [Hp0]; { iexact Hp0 }; iintro Hp0
    iapply (step_live_load_noSafe hwide env TermPost tid (callers ++ [caller_fr]) func fr_locals (.BackToCaller (some nb) ub caller_ret_ptr) up tmp a0 p0 (.Ptr old_ptr_ty)
      (.Ptr (thin_ptr.widen (some (.ElementCount count)))) ((Target.ptrSize T).mulNat 2) (Target.ptrAlign T) b0 _ [(ret, ret_ptr), (a0, p0)]) <;>
      (first | exact hbb0 | rfl | exact hftmp | exact hfa0 | exact hlay_old | exact hsz_2p | exact hwf_old | exact hno_old |
        exact hsorted | exact hperm0 | (intro _ hm; simp [hdist_tr, hdist_ta] at hm) | (simp; done) | skip)
    isplitl [Hp0]; { iexact Hp0 }; iintro %ptmp %idtmp %locs1 %⟨hprov_tmp, hsorted1, hperm1⟩ Htok_tmp Hptmp Hp0
    iapply (live_wp_assign_transmute_rawSlicePtr_uninit hwide env TermPost _ _ _ _ up _ ret tmp old_ptr_ty new_ptr_ty ret_ptr ptmp thin_ptr count (.own 1)) <;>
      (first | exact hbb0 | rfl | exact hfret | exact hftmp | exact sm_get_of_perm_sorted hsorted1 hperm1 (by simp) |
        exact hwf_old | exact hwf_new | exact hwf_raw | exact hold_mk | exact hold_safe | exact hnew_mk | exact hnew_safe | exact haddr | exact hcnt | skip)
    inext; isplitl [Hun_ret]; { iexact Hun_ret }; isplitl [Hptmp]; { iexact Hptmp }; iintro Hpret Hptmp; dsimp only
    iapply (step_dead_pts env TermPost tid (callers ++ [caller_fr]) func locs1 (.BackToCaller (some nb) ub caller_ret_ptr) up tmp ptmp (.Ptr old_ptr_ty)
      (.Ptr (thin_ptr.widen (some (.ElementCount count)))) idtmp ((Target.ptrSize T).mulNat 2) (Target.ptrAlign T) b0 _ [(ret, ret_ptr), (a0, p0)]) <;>
      (first | exact hbb0 | rfl | exact hftmp | exact hlay_old | exact hprov_tmp | exact hsorted1 | exact hperm1 | skip)
    isplitl [Htok_tmp]; { iexact Htok_tmp }; isplitl [Hptmp]; { iexact Hptmp }; iintro %locs2 %⟨hsorted2, hperm2⟩
    iapply (step_ret_1arg hwide env TermPost tid caller_fr func callers up ret a0 ret_ptr p0 caller_ret_ptr nb ub (.Ptr old_ptr_ty) (.Ptr new_ptr_ty)
      (.Ptr (thin_ptr.widen (some (.ElementCount count)))) (.Ptr (thin_ptr.widen (some (.ElementCount count)))) id_ret id0 ((Target.ptrSize T).mulNat 2) ((Target.ptrSize T).mulNat 2) (Target.ptrAlign T) (Target.ptrAlign T)
      b0 _ locs2 hret hfret hfa0 hlay_old hlay_new hno_new hwf_new hprov_ret hprov0 hsorted2 hperm2 _ hbb0 rfl rfl)
    iframe Htok_ret Hpret Htok0 Hp0 HdstU Hcont
  · iempintro

/-- `core::ptr::from_raw_parts_mut` (`arc #156`, `bbs=1`, 2-arg `[ptr, len]`). -/
theorem live_fn_spec_from_raw_parts_mut
    {T : Type} [Target T] {hlc : HasLC} {GF : BundledGFunctors} [InvGS_gen hlc GF]
    [BasicMemGS T GF] [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF] (hwide : Target.WidePtrWf T)
    (env : GlobalEnv (BasicMem T)) (TermPost : TerminationInfo → IProp GF)
    (func : Function) (ret a0 a1 t3 t4 : LocalName) (b0 : BbName) (in_ptr_ty : PtrType)
    (thin_ptr : ThinPointer (BasicProvenance Unit)) (count : Int)
    (hin_mk : in_ptr_ty.metaKind = .None) (hin_safe : in_ptr_ty.safePointee = none)
    (hwf : func.Wf T env.prog) (hargs : func.args = [a0, a1]) (hret : func.ret = ret) (hstart : func.start = b0)
    (hdist_3r : t3 ≠ ret) (hdist_3a0 : t3 ≠ a0) (hdist_3a1 : t3 ≠ a1)
    (hdist_4r : t4 ≠ ret) (hdist_4a0 : t4 ≠ a0) (hdist_4a1 : t4 ≠ a1) (hdist_43 : t4 ≠ t3)
    (hfret : func.locals.get ret = some (.Ptr (.Raw .ElementCount)))
    (hfa0 : func.locals.get a0 = some (.Ptr in_ptr_ty)) (hfa1 : func.locals.get a1 = some (.Int (IntType.usizeTy T)))
    (hft3 : func.locals.get t3 = some (.Ptr in_ptr_ty)) (hft4 : func.locals.get t4 = some (.Int (IntType.usizeTy T)))
    (hbb0 : func.blocks.get b0 = some ⟨[.Validate (.Local a0) true, .Validate (.Local a1) true,
       .StorageLive t3, .Assign (.Local t3) (.Load (.Local a0)), .StorageLive t4, .Assign (.Local t4) (.Load (.Local a1)),
       .Assign (.Local ret) (.BinOp (.ConstructWidePointer (.Raw .ElementCount)) (.Load (.Local t3)) (.Load (.Local t4))),
       .StorageDead t4, .StorageDead t3], .Return, .Regular⟩) :
    ⊢ live_fn_spec env TermPost func
        (fun args => iprop(⌜args = [(.Ptr (thin_ptr.widen none), .Ptr in_ptr_ty), (.Int count, .Int (IntType.usizeTy T))] ∧
          SpecInt.inBounds thin_ptr.addr .Unsigned (Target.ptrSize T) = true ∧ (IntType.usizeTy T).canRepresent count = true⌝))
        (fun ret_val => iprop(⌜ret_val = .Ptr (thin_ptr.widen (some (.ElementCount count)))⌝)) := by
  have hwf_in : (Ty.Ptr in_ptr_ty).Wf T env.prog := (Function.wf_locals_get hwf hfa0).1
  have hwf_u : (Ty.Int (IntType.usizeTy T)).Wf T env.prog := (Function.wf_locals_get hwf hfa1).1
  have hwf_r : (Ty.Ptr (.Raw .ElementCount)).Wf T env.prog := (Function.wf_locals_get hwf hfret).1
  have hlay_in : (Ty.Ptr in_ptr_ty).layout? T = some (.Sized (Target.ptrSize T) (Target.ptrAlign T)) := by unfold Ty.layout?; rw [hin_mk]; rfl
  obtain ⟨ual, hlay_u⟩ := usizeTy_layout?_exists hwf_u
  have hlay_r : (Ty.Ptr (.Raw .ElementCount)).layout? T = some (.Sized ((Target.ptrSize T).mulNat 2) (Target.ptrAlign T)) := rfl
  have hsz_p := ty_wf_layout_sized_validSize T env.prog (.Ptr in_ptr_ty) _ _ hwf_in hlay_in
  have hno_in : (Ty.Ptr in_ptr_ty).hasNoSafePtrs = true := by simp [Ty.hasNoSafePtrs, hin_safe]
  have hno_u : (Ty.Int (IntType.usizeTy T)).hasNoSafePtrs = true := by simp [Ty.hasNoSafePtrs]
  have hno_r : (Ty.Ptr (.Raw .ElementCount)).hasNoSafePtrs = true := by simp [Ty.hasNoSafePtrs, PtrType.safePointee]
  iapply (enter_2arg_fn_spec_ctx env TermPost func ret a0 a1 b0 (.Ptr in_ptr_ty) (.Int (IntType.usizeTy T)) (.Ptr (.Raw .ElementCount))
    (Target.ptrSize T) (Target.ptrSize T) ((Target.ptrSize T).mulNat 2) (Target.ptrAlign T) ual (Target.ptrAlign T)
    (.Ptr (thin_ptr.widen none)) (.Int count) _ _ iprop(emp)
    iprop(⌜SpecInt.inBounds thin_ptr.addr .Unsigned (Target.ptrSize T) = true ∧ (IntType.usizeTy T).canRepresent count = true⌝)
    hargs hret hstart hfret hfa0 hfa1 hlay_in hlay_u hlay_r
    (fun _ => by iintro %⟨h0, h1, h2⟩; subst h0; isplitr <;> (first | ipureintro; rfl | ipureintro; exact ⟨h1, h2⟩)))
  · intro tid callers caller_fr nb ub caller_ret_ptr up fr_locals ret_ptr p0 p1 id_ret id0 id1 hprov_ret hprov0 hprov1 hsorted hperm0
    iintro ⟨_, %⟨haddr, hcnt⟩, Htok_ret, Hun_ret, Htok0, Hp0, Htok1, Hp1, HdstU, Hcont⟩
    iapply (live_wp_validate_local_noSafePtrs hwide env TermPost _ _ _ _ up _ a0 true (.Ptr in_ptr_ty) p0 (.Ptr (thin_ptr.widen none))) <;>
      (first | exact hbb0 | rfl | exact hfa0 | exact sm_get_of_perm_sorted hsorted hperm0 (by simp) | exact hwf_in | exact hno_in | skip)
    inext; isplitl [Hp0]; { iexact Hp0 }; iintro Hp0
    iapply (live_wp_validate_local_noSafePtrs hwide env TermPost _ _ _ _ up _ a1 true (.Int (IntType.usizeTy T)) p1 (.Int count)) <;>
      (first | exact hbb0 | rfl | exact hfa1 | exact sm_get_of_perm_sorted hsorted hperm0 (by simp) | exact hwf_u | exact hno_u | skip)
    inext; isplitl [Hp1]; { iexact Hp1 }; iintro Hp1
    iapply (step_live_load_noSafe hwide env TermPost tid (callers ++ [caller_fr]) func fr_locals (.BackToCaller (some nb) ub caller_ret_ptr) up t3 a0 p0 (.Ptr in_ptr_ty)
      (.Ptr (thin_ptr.widen none)) (Target.ptrSize T) (Target.ptrAlign T) b0 _ [(ret, ret_ptr), (a0, p0), (a1, p1)]) <;>
      (first | exact hbb0 | rfl | exact hft3 | exact hfa0 | exact hlay_in | exact hsz_p | exact hwf_in | exact hno_in |
        exact hsorted | exact hperm0 | (intro _ hm; simp [hdist_3r, hdist_3a0, hdist_3a1] at hm) | (simp; done) | skip)
    isplitl [Hp0]; { iexact Hp0 }; iintro %pt3 %id3 %locs1 %⟨hprov3, hsorted1, hperm1⟩ Htok3 Hpt3 Hp0
    iapply (step_live_load_noSafe hwide env TermPost tid (callers ++ [caller_fr]) func locs1 (.BackToCaller (some nb) ub caller_ret_ptr) up t4 a1 p1 (.Int (IntType.usizeTy T))
      (.Int count) (Target.ptrSize T) ual b0 _ [(t3, pt3), (ret, ret_ptr), (a0, p0), (a1, p1)]) <;>
      (first | exact hbb0 | rfl | exact hft4 | exact hfa1 | exact hlay_u | exact hsz_p | exact hwf_u | exact hno_u |
        exact hsorted1 | exact hperm1 | (intro _ hm; simp [hdist_43, hdist_4r, hdist_4a0, hdist_4a1] at hm) | (simp; done) | skip)
    isplitl [Hp1]; { iexact Hp1 }; iintro %pt4 %id4 %locs2 %⟨hprov4, hsorted2, hperm2⟩ Htok4 Hpt4 Hp1
    iapply (live_wp_assign_constructWidePointer_rawSlice_uninit hwide env TermPost _ _ _ _ up _ ret t3 t4 in_ptr_ty ret_ptr pt3 pt4 thin_ptr count (.own 1) (.own 1)) <;>
      (first | exact hbb0 | rfl | exact hfret | exact hft3 | exact hft4 | exact sm_get_of_perm_sorted hsorted2 hperm2 (by simp) |
        exact hwf_r | exact hwf_in | exact hwf_u | exact hin_safe | exact haddr | exact hcnt | skip)
    inext; isplitl [Hun_ret]; { iexact Hun_ret }; isplitl [Hpt3]; { iexact Hpt3 }; isplitl [Hpt4]; { iexact Hpt4 }; iintro Hpret Hpt3 Hpt4; dsimp only
    iapply (step_dead_pts env TermPost tid (callers ++ [caller_fr]) func locs2 (.BackToCaller (some nb) ub caller_ret_ptr) up t4 pt4 (.Int (IntType.usizeTy T)) (.Int count) id4 (Target.ptrSize T) ual b0 _ [(t3, pt3), (ret, ret_ptr), (a0, p0), (a1, p1)]) <;>
      (first | exact hbb0 | rfl | exact hft4 | exact hlay_u | exact hprov4 | exact hsorted2 | exact hperm2 | skip)
    isplitl [Htok4]; { iexact Htok4 }; isplitl [Hpt4]; { iexact Hpt4 }; iintro %locs3 %⟨hsorted3, hperm3⟩
    iapply (step_dead_pts env TermPost tid (callers ++ [caller_fr]) func locs3 (.BackToCaller (some nb) ub caller_ret_ptr) up t3 pt3 (.Ptr in_ptr_ty) (.Ptr (thin_ptr.widen none)) id3 (Target.ptrSize T) (Target.ptrAlign T) b0 _ [(ret, ret_ptr), (a0, p0), (a1, p1)]) <;>
      (first | exact hbb0 | rfl | exact hft3 | exact hlay_in | exact hprov3 | exact hsorted3 | exact hperm3 | skip)
    isplitl [Htok3]; { iexact Htok3 }; isplitl [Hpt3]; { iexact Hpt3 }; iintro %locs4 %⟨hsorted4, hperm4⟩
    iapply (step_ret_2arg hwide env TermPost tid caller_fr func callers up ret a0 a1 ret_ptr p0 p1 caller_ret_ptr nb ub (.Ptr in_ptr_ty) (.Int (IntType.usizeTy T)) (.Ptr (.Raw .ElementCount))
      (.Ptr (thin_ptr.widen none)) (.Int count) (.Ptr (thin_ptr.widen (some (.ElementCount count)))) id_ret id0 id1 (Target.ptrSize T) (Target.ptrSize T) ((Target.ptrSize T).mulNat 2) (Target.ptrAlign T) ual (Target.ptrAlign T)
      b0 _ locs4 hret hfret hfa0 hfa1 hlay_in hlay_u hlay_r hno_r hwf_r hprov_ret hprov0 hprov1 hsorted4 hperm4 _ hbb0 rfl rfl)
    iframe Htok_ret Hpret Htok0 Hp0 Htok1 Hp1 HdstU Hcont
  · iempintro

/-- `core::ptr::slice_from_raw_parts_mut` (`arc #147`, `bbs=4`) & `mut_ptr::cast_slice` (`C[528]` 2-arg). -/
theorem live_fn_spec_slice_from_raw_parts_mut
    {T : Type} [Target T] {hlc : HasLC} {GF : BundledGFunctors} [InvGS_gen hlc GF]
    [BasicMemGS T GF] [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF] (hwide : Target.WidePtrWf T)
    (env : GlobalEnv (BasicMem T)) (TermPost : TerminationInfo → IProp GF)
    (func calleeFn : Function) (calleeName : FnName) (ret a0 a1 t3 t4 c0 c1 : LocalName) (b0 b1 b2 b3 : BbName)
    (in_ptr_ty : PtrType) (thin_ptr : ThinPointer (BasicProvenance Unit)) (count : Int) (b3_stmts : List Statement)
    (hin_mk : in_ptr_ty.metaKind = .None) (hin_safe : in_ptr_ty.safePointee = none)
    (hwf : func.Wf T env.prog) (hargs : func.args = [a0, a1]) (hret : func.ret = ret) (hstart : func.start = b0)
    (hdist_3r : t3 ≠ ret) (hdist_3a0 : t3 ≠ a0) (hdist_3a1 : t3 ≠ a1)
    (hdist_4r : t4 ≠ ret) (hdist_4a0 : t4 ≠ a0) (hdist_4a1 : t4 ≠ a1) (hdist_43 : t4 ≠ t3)
    (hfret : func.locals.get ret = some (.Ptr (.Raw .ElementCount)))
    (hfa0 : func.locals.get a0 = some (.Ptr in_ptr_ty)) (hfa1 : func.locals.get a1 = some (.Int (IntType.usizeTy T)))
    (hft3 : func.locals.get t3 = some (.Ptr in_ptr_ty)) (hft4 : func.locals.get t4 = some (.Int (IntType.usizeTy T)))
    (hbb0 : func.blocks.get b0 = some ⟨[.Validate (.Local a0) true, .Validate (.Local a1) true,
       .StorageLive t3, .Assign (.Local t3) (.Load (.Local a0)), .StorageLive t4, .Assign (.Local t4) (.Load (.Local a1))],
      .Call (.Constant (.FnPointer calleeName) (.Ptr .FnPtr)) func.calling_convention [.InPlace (.Local t3), .InPlace (.Local t4)] (.Local ret) (some b3) (some b2), .Regular⟩)
    (hbb3 : func.blocks.get b3 = some ⟨b3_stmts, .Goto b1, .Regular⟩) (hb3 : b3_stmts = [] ∨ b3_stmts = [.Validate (.Local ret) false])
    (hbb1 : func.blocks.get b1 = some ⟨[.StorageDead t4, .StorageDead t3], .Return, .Regular⟩)
    (calleePtr : ThinPointer (BasicProvenance Unit)) (hPtr : env.fn_ptrs.get calleeName = some calleePtr)
    (hFrom : (env.fnFromPtr (.Ptr (calleePtr.widen none))).run = .ret (.ok calleeFn))
    (hWf : Function.Wf T calleeFn env.prog) (hLoc : calleeFn.localsValidSize T = true)
    (hConv : func.calling_convention = calleeFn.calling_convention) (hCRet : calleeFn.locals.get calleeFn.ret = some (.Ptr (.Raw .ElementCount)))
    (hCArgs : calleeFn.args = [c0, c1]) (hCA0 : calleeFn.locals.get c0 = some (.Ptr in_ptr_ty)) (hCA1 : calleeFn.locals.get c1 = some (.Int (IntType.usizeTy T))) :
    live_fn_spec env TermPost calleeFn
        (fun args => iprop(⌜args = [(.Ptr (thin_ptr.widen none), .Ptr in_ptr_ty), (.Int count, .Int (IntType.usizeTy T))] ∧
          SpecInt.inBounds thin_ptr.addr .Unsigned (Target.ptrSize T) = true ∧ (IntType.usizeTy T).canRepresent count = true⌝))
        (fun ret_val => iprop(⌜ret_val = .Ptr (thin_ptr.widen (some (.ElementCount count)))⌝)) ⊢
      live_fn_spec env TermPost func
        (fun args => iprop(⌜args = [(.Ptr (thin_ptr.widen none), .Ptr in_ptr_ty), (.Int count, .Int (IntType.usizeTy T))] ∧
          SpecInt.inBounds thin_ptr.addr .Unsigned (Target.ptrSize T) = true ∧ (IntType.usizeTy T).canRepresent count = true⌝))
        (fun ret_val => iprop(⌜ret_val = .Ptr (thin_ptr.widen (some (.ElementCount count)))⌝)) := by
  have hlay_in : (Ty.Ptr in_ptr_ty).layout? T = some (.Sized (Target.ptrSize T) (Target.ptrAlign T)) := by unfold Ty.layout?; rw [hin_mk]; rfl
  obtain ⟨ual, hlay_u⟩ := usizeTy_layout?_exists ((Function.wf_locals_get hwf hfa1).1)
  have hcomp_in : checkAbiCompatibility (.Ptr in_ptr_ty) (.Ptr in_ptr_ty) = .ret true := by rw [checkAbiCompatibility.eq_def]; simp [hin_mk]; rfl
  exact live_fn_spec_2arg_call_wrap hwide env TermPost func calleeFn calleeName ret a0 a1 t3 t4 c0 c1 b0 b1 b2 b3
    (.Ptr in_ptr_ty) (.Int (IntType.usizeTy T)) (.Ptr (.Raw .ElementCount)) (.Ptr in_ptr_ty) (.Int (IntType.usizeTy T))
    (Target.ptrSize T) (Target.ptrSize T) ((Target.ptrSize T).mulNat 2) (Target.ptrAlign T) ual (Target.ptrAlign T)
    (.Ptr (thin_ptr.widen none)) (.Int count) (.Ptr (thin_ptr.widen (some (.ElementCount count)))) b3_stmts
    _ _ _ hwf hargs hret hstart hdist_3r hdist_3a0 hdist_3a1 hdist_4r hdist_4a0 hdist_4a1 hdist_43
    hfret hfa0 hfa1 hft3 hft4 hlay_in hlay_u rfl (by simp [Ty.hasNoSafePtrs, hin_safe]) (by simp [Ty.hasNoSafePtrs])
    (by simp [Ty.hasNoSafePtrs, PtrType.safePointee]) hbb0 hbb3 hb3 hbb1 calleePtr hPtr hFrom hWf hLoc hConv hCRet hCArgs hCA0 hCA1
    (checkAbiCompat_raw_self .ElementCount (Or.inr rfl)) hcomp_in (checkAbiCompat_usize_self T)
    (fun _ => by iintro %⟨h0, h1, h2⟩; subst h0; isplitr <;> (first | ipureintro; rfl | ipureintro; exact ⟨rfl, h1, h2⟩)) (fun _ => .rfl)

/-- `NonNull::slice_from_raw_parts` (`C[315]`): calls `NonNull::as_ptr`, `slice_from_raw_parts_mut`, and `NonNull::new_unchecked`. -/
theorem live_fn_spec_nonNull_slice_from_raw_parts
    {T : Type} [Target T] {hlc : HasLC} {GF : BundledGFunctors} [InvGS_gen hlc GF]
    [BasicMemGS T GF] [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF] (hwide : Target.WidePtrWf T)
    (env : GlobalEnv (BasicMem T)) (TermPost : TerminationInfo → IProp GF)
    (func asPtrFn sliceFn newUnchFn : Function) (asPtrName sliceName newUnchName : FnName)
    (ret a0 a1 t3 t4 t5 t6 ap0 sl0 sl1 nu0 : LocalName) (b0 b1 b2 b3 ba1 ba2 ba3 bu1 bu2 bu3 : BbName)
    (a1_stmts a2_stmts a3_stmts : List Statement) (thin_ptr : ThinPointer (BasicProvenance Unit)) (count : Int)
    (hwf : func.Wf T env.prog) (hargs : func.args = [a0, a1]) (hret : func.ret = ret) (hstart : func.start = b0)
    (hdist_3r : t3 ≠ ret) (hdist_3a0 : t3 ≠ a0) (hdist_3a1 : t3 ≠ a1)
    (hdist_4r : t4 ≠ ret) (hdist_4a0 : t4 ≠ a0) (hdist_4a1 : t4 ≠ a1) (hdist_43 : t4 ≠ t3)
    (hdist_5r : t5 ≠ ret) (hdist_5a0 : t5 ≠ a0) (hdist_5a1 : t5 ≠ a1) (hdist_53 : t5 ≠ t3) (hdist_54 : t5 ≠ t4)
    (hdist_6r : t6 ≠ ret) (hdist_6a0 : t6 ≠ a0) (hdist_6a1 : t6 ≠ a1) (hdist_63 : t6 ≠ t3) (hdist_64 : t6 ≠ t4)
    (hfret : func.locals.get ret = some (nonNullTy .ElementCount)) (hfa0 : func.locals.get a0 = some (nonNullTy .None)) (hfa1 : func.locals.get a1 = some (.Int (IntType.usizeTy T)))
    (hft3 : func.locals.get t3 = some (.Ptr (.Raw .ElementCount))) (hft4 : func.locals.get t4 = some (.Ptr (.Raw .None)))
    (hft5 : func.locals.get t5 = some (nonNullTy .None)) (hft6 : func.locals.get t6 = some (.Int (IntType.usizeTy T)))
    (hbb0 : func.blocks.get b0 = some ⟨[.Validate (.Local a0) true, .Validate (.Local a1) true,
       .StorageLive t3, .StorageLive t4, .StorageLive t5, .Assign (.Local t5) (.Load (.Local a0))],
      .Call (.Constant (.FnPointer asPtrName) (.Ptr .FnPtr)) func.calling_convention [.InPlace (.Local t5)] (.Local t4) (some ba1) (some bu1), .Regular⟩)
    (hb_a1 : func.blocks.get ba1 = some ⟨a1_stmts, .Goto b1, .Regular⟩) (ha1 : a1_stmts = [] ∨ a1_stmts = [.Validate (.Local t4) false])
    (hbb1 : func.blocks.get b1 = some ⟨[.StorageDead t5, .StorageLive t6, .Assign (.Local t6) (.Load (.Local a1))],
      .Call (.Constant (.FnPointer sliceName) (.Ptr .FnPtr)) func.calling_convention [.InPlace (.Local t4), .InPlace (.Local t6)] (.Local t3) (some ba2) (some bu2), .Regular⟩)
    (hb_a2 : func.blocks.get ba2 = some ⟨a2_stmts, .Goto b2, .Regular⟩) (ha2 : a2_stmts = [] ∨ a2_stmts = [.Validate (.Local t3) false])
    (hbb2 : func.blocks.get b2 = some ⟨[.StorageDead t6, .StorageDead t4],
      .Call (.Constant (.FnPointer newUnchName) (.Ptr .FnPtr)) func.calling_convention [.InPlace (.Local t3)] (.Local ret) (some ba3) (some bu3), .Regular⟩)
    (hb_a3 : func.blocks.get ba3 = some ⟨a3_stmts, .Goto b3, .Regular⟩) (ha3 : a3_stmts = [] ∨ a3_stmts = [.Validate (.Local ret) false])
    (hbb3 : func.blocks.get b3 = some ⟨[.StorageDead t3], .Return, .Regular⟩)
    (apPtr slPtr nuPtr : ThinPointer (BasicProvenance Unit))
    (hApPtr : env.fn_ptrs.get asPtrName = some apPtr) (hApFrom : (env.fnFromPtr (.Ptr (apPtr.widen none))).run = .ret (.ok asPtrFn))
    (hApWf : Function.Wf T asPtrFn env.prog) (hApLoc : asPtrFn.localsValidSize T = true) (hApConv : func.calling_convention = asPtrFn.calling_convention)
    (hApRet : asPtrFn.locals.get asPtrFn.ret = some (.Ptr (.Raw .None))) (hApArgs : asPtrFn.args = [ap0]) (hApA0 : asPtrFn.locals.get ap0 = some (nonNullTy .None))
    (hSlPtr : env.fn_ptrs.get sliceName = some slPtr) (hSlFrom : (env.fnFromPtr (.Ptr (slPtr.widen none))).run = .ret (.ok sliceFn))
    (hSlWf : Function.Wf T sliceFn env.prog) (hSlLoc : sliceFn.localsValidSize T = true) (hSlConv : func.calling_convention = sliceFn.calling_convention)
    (hSlRet : sliceFn.locals.get sliceFn.ret = some (.Ptr (.Raw .ElementCount))) (hSlArgs : sliceFn.args = [sl0, sl1])
    (hSlA0 : sliceFn.locals.get sl0 = some (.Ptr (.Raw .None))) (hSlA1 : sliceFn.locals.get sl1 = some (.Int (IntType.usizeTy T)))
    (hNuPtr : env.fn_ptrs.get newUnchName = some nuPtr) (hNuFrom : (env.fnFromPtr (.Ptr (nuPtr.widen none))).run = .ret (.ok newUnchFn))
    (hNuWf : Function.Wf T newUnchFn env.prog) (hNuLoc : newUnchFn.localsValidSize T = true) (hNuConv : func.calling_convention = newUnchFn.calling_convention)
    (hNuRet : newUnchFn.locals.get newUnchFn.ret = some (nonNullTy .ElementCount)) (hNuArgs : newUnchFn.args = [nu0])
    (hNuA0 : newUnchFn.locals.get nu0 = some (.Ptr (.Raw .ElementCount))) :
    (live_fn_spec env TermPost asPtrFn
        (fun args => iprop(⌜args = [(.Ptr (thin_ptr.widen none), nonNullTy .None)] ∧ SpecInt.inBounds thin_ptr.addr .Unsigned (Target.ptrSize T) = true⌝))
        (fun rv => iprop(⌜rv = .Ptr (thin_ptr.widen none)⌝)) ∗
      live_fn_spec env TermPost sliceFn
        (fun args => iprop(⌜args = [(.Ptr (thin_ptr.widen none), .Ptr (.Raw .None)), (.Int count, .Int (IntType.usizeTy T))] ∧
          SpecInt.inBounds thin_ptr.addr .Unsigned (Target.ptrSize T) = true ∧ (IntType.usizeTy T).canRepresent count = true⌝))
        (fun rv => iprop(⌜rv = .Ptr (thin_ptr.widen (some (.ElementCount count)))⌝)) ∗
      live_fn_spec env TermPost newUnchFn
        (fun args => iprop(⌜args = [(.Ptr (thin_ptr.widen (some (.ElementCount count))), .Ptr (.Raw .ElementCount))] ∧
          (IntType.usizeTy T).canRepresent count = true ∧ SpecInt.inBounds thin_ptr.addr .Unsigned (Target.ptrSize T) = true ∧ thin_ptr.addr ≠ 0⌝))
        (fun rv => iprop(⌜rv = .Ptr (thin_ptr.widen (some (.ElementCount count)))⌝))) ⊢
      live_fn_spec env TermPost func
        (fun args => iprop(⌜args = [(.Ptr (thin_ptr.widen none), nonNullTy .None), (.Int count, .Int (IntType.usizeTy T))] ∧
          SpecInt.inBounds thin_ptr.addr .Unsigned (Target.ptrSize T) = true ∧ (IntType.usizeTy T).canRepresent count = true ∧ thin_ptr.addr ≠ 0⌝))
        (fun ret_val => iprop(⌜ret_val = .Ptr (thin_ptr.widen (some (.ElementCount count)))⌝)) := by
  have hwf_nn : (nonNullTy .None).Wf T env.prog := (Function.wf_locals_get hwf hfa0).1
  have hwf_u : (Ty.Int (IntType.usizeTy T)).Wf T env.prog := (Function.wf_locals_get hwf hfa1).1
  have hwf_r : (nonNullTy .ElementCount).Wf T env.prog := (Function.wf_locals_get hwf hfret).1
  have hwf_raw0 : (Ty.Ptr (.Raw .None)).Wf T env.prog := (Function.wf_locals_get hwf hft4).1
  have hwf_rawE : (Ty.Ptr (.Raw .ElementCount)).Wf T env.prog := (Function.wf_locals_get hwf hft3).1
  have hlay_nn : (nonNullTy .None).layout? T = some (.Sized (Target.ptrSize T) (Target.ptrAlign T)) := rfl
  obtain ⟨ual, hlay_u⟩ := usizeTy_layout?_exists hwf_u
  have hlay_r : (nonNullTy .ElementCount).layout? T = some (.Sized ((Target.ptrSize T).mulNat 2) (Target.ptrAlign T)) := rfl
  have hlay_raw0 : (Ty.Ptr (.Raw .None)).layout? T = some (.Sized (Target.ptrSize T) (Target.ptrAlign T)) := rfl
  have hlay_rawE : (Ty.Ptr (.Raw .ElementCount)).layout? T = some (.Sized ((Target.ptrSize T).mulNat 2) (Target.ptrAlign T)) := rfl
  have hsz_p := ty_wf_layout_sized_validSize T env.prog (nonNullTy .None) _ _ hwf_nn hlay_nn
  have hsz_2p := ty_wf_layout_sized_validSize T env.prog (nonNullTy .ElementCount) _ _ hwf_r hlay_r
  have hno_nn : (nonNullTy .None).hasNoSafePtrs = true := by simp [nonNullTy, Ty.hasNoSafePtrs, PtrType.safePointee]
  have hno_u : (Ty.Int (IntType.usizeTy T)).hasNoSafePtrs = true := by simp [Ty.hasNoSafePtrs]
  have hno_r : (nonNullTy .ElementCount).hasNoSafePtrs = true := by simp [nonNullTy, Ty.hasNoSafePtrs, PtrType.safePointee]
  have hno_raw0 : (Ty.Ptr (.Raw .None)).hasNoSafePtrs = true := by simp [Ty.hasNoSafePtrs, PtrType.safePointee]
  have hno_rawE : (Ty.Ptr (.Raw .ElementCount)).hasNoSafePtrs = true := by simp [Ty.hasNoSafePtrs, PtrType.safePointee]
  iapply (enter_2arg_fn_spec_ctx env TermPost func ret a0 a1 b0 (nonNullTy .None) (.Int (IntType.usizeTy T)) (nonNullTy .ElementCount)
    (Target.ptrSize T) (Target.ptrSize T) ((Target.ptrSize T).mulNat 2) (Target.ptrAlign T) ual (Target.ptrAlign T)
    (.Ptr (thin_ptr.widen none)) (.Int count) _ _ _
    iprop(⌜SpecInt.inBounds thin_ptr.addr .Unsigned (Target.ptrSize T) = true ∧ (IntType.usizeTy T).canRepresent count = true ∧ thin_ptr.addr ≠ 0⌝)
    hargs hret hstart hfret hfa0 hfa1 hlay_nn hlay_u hlay_r
    (fun _ => by iintro %⟨h0, h1, h2, h3⟩; subst h0; isplitr <;> (first | ipureintro; rfl | ipureintro; exact ⟨h1, h2, h3⟩)))
  intro tid callers caller_fr nb ub caller_ret_ptr up fr_locals ret_ptr p0 p1 id_ret id0 id1 hprov_ret hprov0 hprov1 hsorted hperm0
  iintro ⟨⟨#Hap, #Hsl, #Hnu⟩, %⟨haddr, hcnt, hnz⟩, Htok_ret, Hun_ret, Htok0, Hp0, Htok1, Hp1, HdstU, Hcont⟩
  iapply (live_wp_validate_local_noSafePtrs hwide env TermPost _ _ _ _ up _ a0 true (nonNullTy .None) p0 (.Ptr (thin_ptr.widen none))) <;>
    (first | exact hbb0 | rfl | exact hfa0 | exact sm_get_of_perm_sorted hsorted hperm0 (by simp) | exact hwf_nn | exact hno_nn | skip)
  inext; isplitl [Hp0]; { iexact Hp0 }; iintro Hp0
  iapply (live_wp_validate_local_noSafePtrs hwide env TermPost _ _ _ _ up _ a1 true (.Int (IntType.usizeTy T)) p1 (.Int count)) <;>
    (first | exact hbb0 | rfl | exact hfa1 | exact sm_get_of_perm_sorted hsorted hperm0 (by simp) | exact hwf_u | exact hno_u | skip)
  inext; isplitl [Hp1]; { iexact Hp1 }; iintro Hp1
  iapply (step_storageLive_perm env TermPost _ _ _ _ up _ t3 (.Ptr (.Raw .ElementCount)) ((Target.ptrSize T).mulNat 2) (Target.ptrAlign T) [(ret, ret_ptr), (a0, p0), (a1, p1)]) <;>
    (first | exact hbb0 | rfl | exact hft3 | exact hlay_rawE | exact hsz_2p | exact hsorted | exact hperm0 | (intro _ hm; simp [hdist_3r, hdist_3a0, hdist_3a1] at hm) | skip)
  inext; iintro %pt3 %id3 %locs1 %⟨hprov3, _, _, _⟩ %⟨hsorted1, hperm1⟩ Htok3 Hun3; dsimp only
  iapply (step_storageLive_perm env TermPost _ _ _ _ up _ t4 (.Ptr (.Raw .None)) (Target.ptrSize T) (Target.ptrAlign T) [(t3, pt3), (ret, ret_ptr), (a0, p0), (a1, p1)]) <;>
    (first | exact hbb0 | rfl | exact hft4 | exact hlay_raw0 | exact hsz_p | exact hsorted1 | exact hperm1 | (intro _ hm; simp [hdist_43, hdist_4r, hdist_4a0, hdist_4a1] at hm) | skip)
  inext; iintro %pt4 %id4 %locs2 %⟨hprov4, _, _, _⟩ %⟨hsorted2, hperm2⟩ Htok4 Hun4; dsimp only
  iapply (step_live_load_noSafe hwide env TermPost tid (callers ++ [caller_fr]) func locs2 (.BackToCaller (some nb) ub caller_ret_ptr) up t5 a0 p0 (nonNullTy .None)
    (.Ptr (thin_ptr.widen none)) (Target.ptrSize T) (Target.ptrAlign T) b0 _ [(t4, pt4), (t3, pt3), (ret, ret_ptr), (a0, p0), (a1, p1)]) <;>
    (first | exact hbb0 | rfl | exact hft5 | exact hfa0 | exact hlay_nn | exact hsz_p | exact hwf_nn | exact hno_nn |
      exact hsorted2 | exact hperm2 | (intro _ hm; simp [hdist_54, hdist_53, hdist_5r, hdist_5a0, hdist_5a1] at hm) | (simp; done) | skip)
  isplitl [Hp0]; { iexact Hp0 }; iintro %pt5 %id5 %locs3 %⟨hprov5, hsorted3, hperm3⟩ Htok5 Hpt5 Hp0
  iapply (step_call_1arg_noSafe_ctx hwide env TermPost tid caller_fr func callers up locs3 caller_ret_ptr pt5 pt4 nb ub
    b0 _ asPtrFn asPtrName apPtr t5 t4 ap0 ba1 b1 (some bu1) a1_stmts (nonNullTy .None) (.Ptr (.Raw .None)) (nonNullTy .None) (.Ptr (thin_ptr.widen none))
    (fun args => iprop(⌜args = [(.Ptr (thin_ptr.widen none), nonNullTy .None)] ∧ SpecInt.inBounds thin_ptr.addr .Unsigned (Target.ptrSize T) = true⌝)) (fun rv => iprop(⌜rv = .Ptr (thin_ptr.widen none)⌝))) <;>
    (first | exact hbb0 | rfl | exact hft5 | exact hft4 | exact sm_get_of_perm_sorted hsorted3 hperm3 (by simp) | exact hwf_nn | exact hwf_raw0 | exact hno_nn | exact hno_raw0 |
      exact hApPtr | exact hApFrom | exact hApWf | exact hApLoc | exact hApConv | exact hApRet | exact hApArgs | exact hApA0 |
      exact checkAbiCompat_raw_self .None (Or.inl rfl) | exact checkAbiCompat_nonNull_self .None (Or.inl rfl) | exact hb_a1 | exact ha1 | skip)
  inext; isplitl [Hun4]; { iexact Hun4 }; isplitl [Hpt5]; { iexact Hpt5 }; isplitr; { ipureintro; exact ⟨rfl, haddr⟩ }; isplitr; · iexact Hap
  iintro %rv1 %hrv1 Hun5' Hpt4; subst rv1
  iapply (step_dead_uninit env TermPost tid (callers ++ [caller_fr]) func locs3 (.BackToCaller (some nb) ub caller_ret_ptr) up t5 pt5 (nonNullTy .None) id5 (Target.ptrSize T) (Target.ptrAlign T) b1 _ [(t4, pt4), (t3, pt3), (ret, ret_ptr), (a0, p0), (a1, p1)]) <;>
    (first | exact hbb1 | rfl | exact hft5 | exact hlay_nn | exact hprov5 | exact hsorted3 | exact hperm3 | skip)
  isplitl [Htok5]; { iexact Htok5 }; isplitl [Hun5']; { iexact Hun5' }; iintro %locs4 %⟨hsorted4, hperm4⟩
  iapply (step_live_load_noSafe hwide env TermPost tid (callers ++ [caller_fr]) func locs4 (.BackToCaller (some nb) ub caller_ret_ptr) up t6 a1 p1 (.Int (IntType.usizeTy T))
    (.Int count) (Target.ptrSize T) ual b1 _ [(t4, pt4), (t3, pt3), (ret, ret_ptr), (a0, p0), (a1, p1)]) <;>
    (first | exact hbb1 | rfl | exact hft6 | exact hfa1 | exact hlay_u | exact hsz_p | exact hwf_u | exact hno_u |
      exact hsorted4 | exact hperm4 | (intro _ hm; simp [hdist_64, hdist_63, hdist_6r, hdist_6a0, hdist_6a1] at hm) | (simp; done) | skip)
  isplitl [Hp1]; { iexact Hp1 }; iintro %pt6 %id6 %locs5 %⟨hprov6, hsorted5, hperm5⟩ Htok6 Hpt6 Hp1
  iapply (step_call_2arg_noSafe_ctx hwide env TermPost tid caller_fr func callers up locs5 caller_ret_ptr pt4 pt6 pt3 nb ub
    b1 _ sliceFn sliceName slPtr t4 t6 t3 sl0 sl1 ba2 b2 (some bu2) a2_stmts (.Ptr (.Raw .None)) (.Int (IntType.usizeTy T)) (.Ptr (.Raw .ElementCount))
    (.Ptr (.Raw .None)) (.Int (IntType.usizeTy T)) (.Ptr (thin_ptr.widen none)) (.Int count)
    (fun args => iprop(⌜args = [(.Ptr (thin_ptr.widen none), .Ptr (.Raw .None)), (.Int count, .Int (IntType.usizeTy T))] ∧
      SpecInt.inBounds thin_ptr.addr .Unsigned (Target.ptrSize T) = true ∧ (IntType.usizeTy T).canRepresent count = true⌝))
    (fun rv => iprop(⌜rv = .Ptr (thin_ptr.widen (some (.ElementCount count)))⌝))) <;>
    (first | exact hbb1 | rfl | exact hft4 | exact hft6 | exact hft3 | exact sm_get_of_perm_sorted hsorted5 hperm5 (by simp) |
      exact hwf_raw0 | exact hwf_u | exact hwf_rawE | exact hno_raw0 | exact hno_u | exact hno_rawE |
      exact hSlPtr | exact hSlFrom | exact hSlWf | exact hSlLoc | exact hSlConv | exact hSlRet | exact hSlArgs | exact hSlA0 | exact hSlA1 |
      exact checkAbiCompat_raw_self .ElementCount (Or.inr rfl) | exact checkAbiCompat_raw_self .None (Or.inl rfl) | exact checkAbiCompat_usize_self T | exact hb_a2 | exact ha2 | skip)
  inext; isplitl [Hun3]; { iexact Hun3 }; isplitl [Hpt4]; { iexact Hpt4 }; isplitl [Hpt6]; { iexact Hpt6 }; isplitr; { ipureintro; exact ⟨rfl, haddr, hcnt⟩ }; isplitr; · iexact Hsl
  iintro %rv2 %hrv2 Hun4' Hun6' Hpt3; subst rv2
  iapply (step_dead_uninit env TermPost tid (callers ++ [caller_fr]) func locs5 (.BackToCaller (some nb) ub caller_ret_ptr) up t6 pt6 (.Int (IntType.usizeTy T)) id6 (Target.ptrSize T) ual b2 _ [(t4, pt4), (t3, pt3), (ret, ret_ptr), (a0, p0), (a1, p1)]) <;>
    (first | exact hbb2 | rfl | exact hft6 | exact hlay_u | exact hprov6 | exact hsorted5 | exact hperm5 | skip)
  isplitl [Htok6]; { iexact Htok6 }; isplitl [Hun6']; { iexact Hun6' }; iintro %locs6 %⟨hsorted6, hperm6⟩
  iapply (step_dead_uninit env TermPost tid (callers ++ [caller_fr]) func locs6 (.BackToCaller (some nb) ub caller_ret_ptr) up t4 pt4 (.Ptr (.Raw .None)) id4 (Target.ptrSize T) (Target.ptrAlign T) b2 _ [(t3, pt3), (ret, ret_ptr), (a0, p0), (a1, p1)]) <;>
    (first | exact hbb2 | rfl | exact hft4 | exact hlay_raw0 | exact hprov4 | exact hsorted6 | exact hperm6 | skip)
  isplitl [Htok4]; { iexact Htok4 }; isplitl [Hun4']; { iexact Hun4' }; iintro %locs7 %⟨hsorted7, hperm7⟩
  iapply (step_call_1arg_noSafe_ctx hwide env TermPost tid caller_fr func callers up locs7 caller_ret_ptr pt3 ret_ptr nb ub
    b2 _ newUnchFn newUnchName nuPtr t3 ret nu0 ba3 b3 (some bu3) a3_stmts (.Ptr (.Raw .ElementCount)) (nonNullTy .ElementCount) (.Ptr (.Raw .ElementCount))
    (.Ptr (thin_ptr.widen (some (.ElementCount count))))
    (fun args => iprop(⌜args = [(.Ptr (thin_ptr.widen (some (.ElementCount count))), .Ptr (.Raw .ElementCount))] ∧
      (IntType.usizeTy T).canRepresent count = true ∧ SpecInt.inBounds thin_ptr.addr .Unsigned (Target.ptrSize T) = true ∧ thin_ptr.addr ≠ 0⌝))
    (fun rv => iprop(⌜rv = .Ptr (thin_ptr.widen (some (.ElementCount count)))⌝))) <;>
    (first | exact hbb2 | rfl | exact hft3 | exact hfret | exact sm_get_of_perm_sorted hsorted7 hperm7 (by simp) | exact hwf_rawE | exact hwf_r | exact hno_rawE | exact hno_r |
      exact hNuPtr | exact hNuFrom | exact hNuWf | exact hNuLoc | exact hNuConv | exact hNuRet | exact hNuArgs | exact hNuA0 |
      exact checkAbiCompat_nonNull_self .ElementCount (Or.inr rfl) | exact checkAbiCompat_raw_self .ElementCount (Or.inr rfl) | exact hb_a3 | exact ha3 | skip)
  inext; isplitl [Hun_ret]; { iexact Hun_ret }; isplitl [Hpt3]; { iexact Hpt3 }; isplitr; { ipureintro; exact ⟨rfl, hcnt, haddr, hnz⟩ }; isplitr; · iexact Hnu
  iintro %rv3 %hrv3 Hun3' Hpret; subst rv3
  iapply (step_dead_uninit env TermPost tid (callers ++ [caller_fr]) func locs7 (.BackToCaller (some nb) ub caller_ret_ptr) up t3 pt3 (.Ptr (.Raw .ElementCount)) id3 ((Target.ptrSize T).mulNat 2) (Target.ptrAlign T) b3 _ [(ret, ret_ptr), (a0, p0), (a1, p1)]) <;>
    (first | exact hbb3 | rfl | exact hft3 | exact hlay_rawE | exact hprov3 | exact hsorted7 | exact hperm7 | skip)
  isplitl [Htok3]; { iexact Htok3 }; isplitl [Hun3']; { iexact Hun3' }; iintro %locs8 %⟨hsorted8, hperm8⟩
  iapply (step_ret_2arg hwide env TermPost tid caller_fr func callers up ret a0 a1 ret_ptr p0 p1 caller_ret_ptr nb ub (nonNullTy .None) (.Int (IntType.usizeTy T)) (nonNullTy .ElementCount)
    (.Ptr (thin_ptr.widen none)) (.Int count) (.Ptr (thin_ptr.widen (some (.ElementCount count)))) id_ret id0 id1 (Target.ptrSize T) (Target.ptrSize T) ((Target.ptrSize T).mulNat 2) (Target.ptrAlign T) ual (Target.ptrAlign T)
    b3 _ locs8 hret hfret hfa0 hfa1 hlay_nn hlay_u hlay_r hno_r hwf_r hprov_ret hprov0 hprov1 hsorted8 hperm8 _ hbb3 rfl rfl)
  iframe Htok_ret Hpret Htok0 Hp0 Htok1 Hp1 HdstU Hcont

end NonNullAndPtrShims

end LLBC.Showcases
