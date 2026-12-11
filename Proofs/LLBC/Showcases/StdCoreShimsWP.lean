/-
  Standard Core & Alloc Shim Specifications (`Showcases/StdCoreShimsWP.lean`).

  Reusable, parametric `live_fn_spec` combinators matching the exact Charon `0.1.340`
  monomorphized MiniRust CFGs shared across `containers.llbc` and `arc.llbc`:

  - Section 1: Generic Core Helpers (1-BB value/transmute helpers, `NonNull`/raw-ptr
    `val_valid` and deref lemmas, discriminant-switch helpers).
  - Section 2: Multi-Cache `PromotedCache` Combinators (`SizedTypeProperties::LAYOUT`
    outer + inner, and `box_new_uninit::PromotedConst` `&()` outer + inner),
    parameterized over `caches : List (PromotedCacheEntry GF)` in `staticInitLockInv`.
  - Section 3: `NonNull` / Slice-Ptr / `ManuallyDrop` / `Box` Raw Shims (`into_raw` `arc mono #15`,
    `from_raw` `arc mono #19`, `ManuallyDrop::new` `arc mono #23`).
  - Section 4: `containers` & `arc` `libcore` Shims (`NonZeroU64`, `Option::unwrap`, with
    slice/atomic shims provided in `Showcases/StdCoreAtomicWP.lean`).
-/
import Proofs.LLBC.LiveTacticsBorrows
import Proofs.LLBC.IrisExt.PromotedCacheWP
import Proofs.LLBC.IrisExt.LiveAtomicSpecialWP
import Proofs.LLBC.Lib.CellAndArc

set_option autoImplicit false
set_option relaxedAutoImplicit false

local stepindex Nat

namespace LLBC.Showcases

open _root_.Iris _root_.Iris.Std _root_.Iris.Algebra _root_.Iris.BI _root_.Iris.ProofMode
open _root_.IrisITree
open _root_.Specr _root_.MiniRust _root_.MiniRust.Iris
open _root_.LLBC _root_.LLBC.IrisExt _root_.LLBC.Lib

/-! ## Section 1: Generic Core Helpers -/

section CoreHelpers

private theorem wpi_evalPlace_local_pure {T : Type} [Target T] {hlc : HasLC} {GF : BundledGFunctors} [InvGS_gen hlc GF]
    [BasicMemGS T GF] [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF] (env : GlobalEnv (BasicMem T)) (TermPost : TerminationInfo → IProp GF) (tid : ThreadId) (callers : SpecList (StackFrame (BasicMem T))) (fr : StackFrame (BasicMem T)) (up : SpecList (ThinPointer (BasicProvenance Unit)))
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
    {T : Type} [Target T] {hlc : HasLC} {GF : BundledGFunctors} [InvGS_gen hlc GF] [BasicMemGS T GF] [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF] (hwide : Target.WidePtrWf T)
    (env : GlobalEnv (BasicMem T)) (TermPost : TerminationInfo → IProp GF) (tid : ThreadId) (exits : BbName → Thread (BasicMem T) → IProp GF) (callers : SpecList (StackFrame (BasicMem T))) (fr : StackFrame (BasicMem T)) (up : SpecList (ThinPointer (BasicProvenance Unit))) (blk : BasicBlock) (dst src : LocalName) (old_ptr_ty new_ptr_ty : PtrType) (dst_ptr src_ptr thin_ptr : ThinPointer (BasicProvenance Unit)) (dq_src : DFrac) (hblk : fr.func.blocks.get fr.next_block = some blk) (hne : (fr.next_stmt == blk.statements.len) = false)
    (hstmt : blk.statements.indexAtM fr.next_stmt = .ret (.Assign (.Local dst) (.UnOp (.Cast (.Transmute (.Ptr new_ptr_ty))) (.Load (.Local src))))) (hfdst : fr.func.locals.get dst = some (.Ptr new_ptr_ty)) (hdst : fr.locals.get dst = some dst_ptr) (hfsrc : fr.func.locals.get src = some (.Ptr old_ptr_ty)) (hsrc : fr.locals.get src = some src_ptr)
    (hwf_old : (Ty.Ptr old_ptr_ty).Wf T env.prog) (hwf_new : (Ty.Ptr new_ptr_ty).Wf T env.prog) (hold_mk : old_ptr_ty.metaKind = .None) (hold_safe : old_ptr_ty.safePointee = none) (hnew_mk : new_ptr_ty.metaKind = .None) (hnew_safe : new_ptr_ty.safePointee = none) (hnot_vt : ∀ tn, new_ptr_ty ≠ .VTablePtr tn) (hnot_fn : new_ptr_ty ≠ .FnPtr) (haddr : SpecInt.inBounds thin_ptr.addr .Unsigned (Target.ptrSize T) = true) :
    ▷ (live_place_pts_uninit T env { ptr := dst_ptr.widen none, aligned := true } (.own 1) (.Ptr new_ptr_ty) ∗
      live_place_pts T env { ptr := src_ptr.widen none, aligned := true } dq_src (.Ptr (thin_ptr.widen none)) (.Ptr old_ptr_ty) ∗
      (live_place_pts T env { ptr := dst_ptr.widen none, aligned := true } (.own 1) (.Ptr (thin_ptr.widen none)) (.Ptr new_ptr_ty) -∗
        live_place_pts T env { ptr := src_ptr.widen none, aligned := true } dq_src (.Ptr (thin_ptr.widen none)) (.Ptr old_ptr_ty) -∗
        cfg_region_wp env TermPost tid exits { stack := callers ++ [{ fr with next_stmt := fr.next_stmt + 1 }], state := .Enabled, unwind_payloads := up })) ⊢
      cfg_region_wp env TermPost tid exits { stack := callers ++ [fr], state := .Enabled, unwind_payloads := up } := by
  refine live_wp_assign_place_uninit env TermPost tid exits callers fr up blk (.Local dst) (.UnOp (.Cast (.Transmute (.Ptr new_ptr_ty))) (.Load (.Local src))) _ hblk hne hstmt ?_; iintro ⟨Hdst, Hsrc, Hk⟩; ihave Hpl := wpi_evalPlace_local_pure env TermPost tid callers fr up dst (.Ptr new_ptr_ty) dst_ptr hfdst hdst; iapply IrisITree.wpi_wand $$ Hpl; iintro %res %hres; subst hres; dsimp only; iclear Hpl
  have hno_old : (Ty.Ptr old_ptr_ty).hasNoSafePtrs = true := by simp [Ty.hasNoSafePtrs, hold_safe]
  let P0 : IProp GF := iprop(live_place_pts_uninit T env { ptr := dst_ptr.widen none, aligned := true } (.own 1) (.Ptr new_ptr_ty) ∗
    live_place_pts T env { ptr := src_ptr.widen none, aligned := true } dq_src (.Ptr (thin_ptr.widen none)) (.Ptr old_ptr_ty) ∗
    (live_place_pts T env { ptr := dst_ptr.widen none, aligned := true } (.own 1) (.Ptr (thin_ptr.widen none)) (.Ptr new_ptr_ty) -∗
      live_place_pts T env { ptr := src_ptr.widen none, aligned := true } dq_src (.Ptr (thin_ptr.widen none)) (.Ptr old_ptr_ty) -∗
      cfg_region_wp env TermPost tid exits { stack := callers ++ [{ fr with next_stmt := fr.next_stmt + 1 }], state := .Enabled, unwind_payloads := up }))
  iapply (iwp_evalValue_unOp_cast_transmute_rawPtr (threadWP env TermPost) NoErrPost tid { stack := callers ++ [fr], state := .Enabled, unwind_payloads := up } env new_ptr_ty (.Load (.Local src)) hnew_mk hnew_safe hnot_vt hnot_fn _ P0)
  · iintro ⟨Hdst, Hsrc, Hk⟩; ihave Hld := iwp_evalValue_load_local_noSafePtrs_live (threadWP env TermPost) NoErrPost tid { stack := callers ++ [fr], state := .Enabled, unwind_payloads := up } env fr src (.Ptr old_ptr_ty) src_ptr dq_src (.Ptr (thin_ptr.widen none)) (Thread.curFrame_append_singleton callers fr .Enabled up) hfsrc hsrc hwf_old hno_old $$ Hsrc
    iapply IrisITree.wpi_wand $$ Hld; iintro %res2 ⟨%hres2, Hsrc'⟩; subst hres2; dsimp only; iexists old_ptr_ty, thin_ptr; isplitr; { ipureintro; exact ⟨rfl, rfl, hold_mk, haddr⟩ }; isplitr; { ipureintro; exact ⟨rfl, hwide, hwf_new⟩ }; isplitl [Hdst]; { iexact Hdst }; isplitr
    · unfold val_valid ptr_valid; isplitr; { ipureintro; exact haddr }; isplitr; { ipureintro; rw [hnew_mk]; trivial }
      rw [hnew_safe]; cases new_ptr_ty with | VTablePtr tn => exact absurd rfl (hnot_vt tn) | FnPtr => exact absurd rfl hnot_fn | _ => itrivial
    iintro Hdst'; iexists callers, fr; isplitr; { ipureintro; exact ⟨rfl, rfl⟩ }; iapply Hk $$ Hdst' Hsrc'
  · dsimp only [P0]; iframe Hdst Hsrc Hk

/-- Step `Assign (.Local dst) (.UnOp (.Cast (.Transmute (.Ptr new_ptr_ty))) (.Load (.Local src)))` for wide slice raw pointers (`*const [T] ↔ *mut [U]`). -/
theorem live_wp_assign_transmute_rawSlicePtr_uninit
    {T : Type} [Target T] {hlc : HasLC} {GF : BundledGFunctors} [InvGS_gen hlc GF] [BasicMemGS T GF] [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF] (hwide : Target.WidePtrWf T)
    (env : GlobalEnv (BasicMem T)) (TermPost : TerminationInfo → IProp GF) (tid : ThreadId) (exits : BbName → Thread (BasicMem T) → IProp GF) (callers : SpecList (StackFrame (BasicMem T))) (fr : StackFrame (BasicMem T)) (up : SpecList (ThinPointer (BasicProvenance Unit))) (blk : BasicBlock) (dst src : LocalName) (old_ptr_ty new_ptr_ty : PtrType) (dst_ptr src_ptr thin_ptr : ThinPointer (BasicProvenance Unit)) (count : Int) (dq_src : DFrac) (hblk : fr.func.blocks.get fr.next_block = some blk) (hne : (fr.next_stmt == blk.statements.len) = false)
    (hstmt : blk.statements.indexAtM fr.next_stmt = .ret (.Assign (.Local dst) (.UnOp (.Cast (.Transmute (.Ptr new_ptr_ty))) (.Load (.Local src))))) (hfdst : fr.func.locals.get dst = some (.Ptr new_ptr_ty)) (hdst : fr.locals.get dst = some dst_ptr) (hfsrc : fr.func.locals.get src = some (.Ptr old_ptr_ty)) (hsrc : fr.locals.get src = some src_ptr)
    (hwf_old : (Ty.Ptr old_ptr_ty).Wf T env.prog) (hwf_new : (Ty.Ptr new_ptr_ty).Wf T env.prog) (hwf_raw : (Ty.Ptr (.Raw .ElementCount)).Wf T env.prog) (hold_mk : old_ptr_ty.metaKind = .ElementCount) (hold_safe : old_ptr_ty.safePointee = none) (hnew_mk : new_ptr_ty.metaKind = .ElementCount) (hnew_safe : new_ptr_ty.safePointee = none) (haddr : SpecInt.inBounds thin_ptr.addr .Unsigned (Target.ptrSize T) = true) (hcnt : (IntType.usizeTy T).canRepresent count = true) :
    let ptrVal : MrValue := .Ptr (thin_ptr.widen (some (.ElementCount count)))
    ▷ (live_place_pts_uninit T env { ptr := dst_ptr.widen none, aligned := true } (.own 1) (.Ptr new_ptr_ty) ∗
      live_place_pts T env { ptr := src_ptr.widen none, aligned := true } dq_src ptrVal (.Ptr old_ptr_ty) ∗
      (live_place_pts T env { ptr := dst_ptr.widen none, aligned := true } (.own 1) ptrVal (.Ptr new_ptr_ty) -∗
        live_place_pts T env { ptr := src_ptr.widen none, aligned := true } dq_src ptrVal (.Ptr old_ptr_ty) -∗
        cfg_region_wp env TermPost tid exits { stack := callers ++ [{ fr with next_stmt := fr.next_stmt + 1 }], state := .Enabled, unwind_payloads := up })) ⊢
      cfg_region_wp env TermPost tid exits { stack := callers ++ [fr], state := .Enabled, unwind_payloads := up } := by
  intro ptrVal; refine live_wp_assign_place_uninit env TermPost tid exits callers fr up blk (.Local dst) (.UnOp (.Cast (.Transmute (.Ptr new_ptr_ty))) (.Load (.Local src))) _ hblk hne hstmt ?_; iintro ⟨Hdst, Hsrc, Hk⟩; ihave Hpl := wpi_evalPlace_local_pure env TermPost tid callers fr up dst (.Ptr new_ptr_ty) dst_ptr hfdst hdst; iapply IrisITree.wpi_wand $$ Hpl; iintro %res %hres; subst hres; dsimp only; iclear Hpl
  have hno_old : (Ty.Ptr old_ptr_ty).hasNoSafePtrs = true := by simp [Ty.hasNoSafePtrs, hold_safe]
  let P0 : IProp GF := iprop(live_place_pts_uninit T env { ptr := dst_ptr.widen none, aligned := true } (.own 1) (.Ptr new_ptr_ty) ∗
    live_place_pts T env { ptr := src_ptr.widen none, aligned := true } dq_src ptrVal (.Ptr old_ptr_ty) ∗
    (live_place_pts T env { ptr := dst_ptr.widen none, aligned := true } (.own 1) ptrVal (.Ptr new_ptr_ty) -∗
      live_place_pts T env { ptr := src_ptr.widen none, aligned := true } dq_src ptrVal (.Ptr old_ptr_ty) -∗
      cfg_region_wp env TermPost tid exits { stack := callers ++ [{ fr with next_stmt := fr.next_stmt + 1 }], state := .Enabled, unwind_payloads := up }))
  iapply (iwp_evalValue_unOp_cast_transmute_rawSlicePtr hwide (threadWP env TermPost) NoErrPost tid { stack := callers ++ [fr], state := .Enabled, unwind_payloads := up } env new_ptr_ty (.Load (.Local src)) hwf_raw hnew_mk hnew_safe _ P0)
  · iintro ⟨Hdst, Hsrc, Hk⟩; ihave Hld := iwp_evalValue_load_local_noSafePtrs_live (threadWP env TermPost) NoErrPost tid { stack := callers ++ [fr], state := .Enabled, unwind_payloads := up } env fr src (.Ptr old_ptr_ty) src_ptr dq_src ptrVal (Thread.curFrame_append_singleton callers fr .Enabled up) hfsrc hsrc hwf_old hno_old $$ Hsrc
    iapply IrisITree.wpi_wand $$ Hld; iintro %res2 ⟨%hres2, Hsrc'⟩; subst hres2; dsimp only; iexists old_ptr_ty, thin_ptr, count; isplitr; { ipureintro; exact ⟨rfl, rfl, hold_mk, hold_safe, haddr, hcnt⟩ }; isplitr; { ipureintro; exact ⟨rfl, hwide, hwf_new⟩ }; isplitl [Hdst]; { iexact Hdst }; isplitr
    · unfold val_valid ptr_valid; isplitr; { ipureintro; exact haddr }; isplitr; { ipureintro; rw [hnew_mk]; exact hcnt }
      rw [hnew_safe]; cases new_ptr_ty with | Raw _ => itrivial | Ref _ _ | Box _ => simp [PtrType.safePointee] at hnew_safe | FnPtr | VTablePtr _ => simp [PtrType.metaKind] at hnew_mk
    iintro Hdst'; iexists callers, fr; isplitr; { ipureintro; exact ⟨rfl, rfl⟩ }; iapply Hk $$ Hdst' Hsrc'
  · dsimp only [P0]; iframe Hdst Hsrc Hk

/-- Step `Assign (.Local dst) (.BinOp (.ConstructWidePointer (.Raw .ElementCount)) (.Load (.Local src_ptr)) (.Load (.Local src_len)))`. -/
theorem live_wp_assign_constructWidePointer_rawSlice_uninit
    {T : Type} [Target T] {hlc : HasLC} {GF : BundledGFunctors} [InvGS_gen hlc GF] [BasicMemGS T GF] [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF] (hwide : Target.WidePtrWf T)
    (env : GlobalEnv (BasicMem T)) (TermPost : TerminationInfo → IProp GF) (tid : ThreadId) (exits : BbName → Thread (BasicMem T) → IProp GF) (callers : SpecList (StackFrame (BasicMem T))) (fr : StackFrame (BasicMem T)) (up : SpecList (ThinPointer (BasicProvenance Unit))) (blk : BasicBlock) (dst src_p src_len : LocalName) (in_ptr_ty : PtrType) (dst_ptr p_loc_ptr len_loc_ptr thin_ptr : ThinPointer (BasicProvenance Unit)) (count : Int) (dq_p dq_len : DFrac) (hblk : fr.func.blocks.get fr.next_block = some blk) (hne : (fr.next_stmt == blk.statements.len) = false)
    (hstmt : blk.statements.indexAtM fr.next_stmt = .ret (.Assign (.Local dst) (.BinOp (.ConstructWidePointer (.Raw .ElementCount)) (.Load (.Local src_p)) (.Load (.Local src_len))))) (hfdst : fr.func.locals.get dst = some (.Ptr (.Raw .ElementCount))) (hdst : fr.locals.get dst = some dst_ptr) (hfsp : fr.func.locals.get src_p = some (.Ptr in_ptr_ty)) (hsp : fr.locals.get src_p = some p_loc_ptr) (hfsl : fr.func.locals.get src_len = some (.Int (IntType.usizeTy T))) (hsl : fr.locals.get src_len = some len_loc_ptr)
    (hwf_dst : (Ty.Ptr (.Raw .ElementCount)).Wf T env.prog) (hwf_in : (Ty.Ptr in_ptr_ty).Wf T env.prog) (hwf_usize : (Ty.Int (IntType.usizeTy T)).Wf T env.prog) (hno_in : in_ptr_ty.safePointee = none) (haddr : SpecInt.inBounds thin_ptr.addr .Unsigned (Target.ptrSize T) = true) (hcnt : (IntType.usizeTy T).canRepresent count = true) :
    let outVal : MrValue := .Ptr (thin_ptr.widen (some (.ElementCount count)))
    ▷ (live_place_pts_uninit T env { ptr := dst_ptr.widen none, aligned := true } (.own 1) (.Ptr (.Raw .ElementCount)) ∗
      live_place_pts T env { ptr := p_loc_ptr.widen none, aligned := true } dq_p (.Ptr (thin_ptr.widen none)) (.Ptr in_ptr_ty) ∗
      live_place_pts T env { ptr := len_loc_ptr.widen none, aligned := true } dq_len (.Int count) (.Int (IntType.usizeTy T)) ∗
      (live_place_pts T env { ptr := dst_ptr.widen none, aligned := true } (.own 1) outVal (.Ptr (.Raw .ElementCount)) -∗
        live_place_pts T env { ptr := p_loc_ptr.widen none, aligned := true } dq_p (.Ptr (thin_ptr.widen none)) (.Ptr in_ptr_ty) -∗
        live_place_pts T env { ptr := len_loc_ptr.widen none, aligned := true } dq_len (.Int count) (.Int (IntType.usizeTy T)) -∗
        cfg_region_wp env TermPost tid exits { stack := callers ++ [{ fr with next_stmt := fr.next_stmt + 1 }], state := .Enabled, unwind_payloads := up })) ⊢
      cfg_region_wp env TermPost tid exits { stack := callers ++ [fr], state := .Enabled, unwind_payloads := up } := by
  intro outVal; refine live_wp_assign_place_uninit env TermPost tid exits callers fr up blk (.Local dst) (.BinOp (.ConstructWidePointer (.Raw .ElementCount)) (.Load (.Local src_p)) (.Load (.Local src_len))) _ hblk hne hstmt ?_; iintro ⟨Hdst, Hp, Hlen, Hk⟩; ihave Hpl := wpi_evalPlace_local_pure env TermPost tid callers fr up dst (.Ptr (.Raw .ElementCount)) dst_ptr hfdst hdst; iapply IrisITree.wpi_wand $$ Hpl; iintro %res %hres; subst hres; dsimp only; iclear Hpl
  have hno_in' : (Ty.Ptr in_ptr_ty).hasNoSafePtrs = true := by simp [Ty.hasNoSafePtrs, hno_in]
  have hno_u : (Ty.Int (IntType.usizeTy T)).hasNoSafePtrs = true := by simp [Ty.hasNoSafePtrs]
  let P0 : IProp GF := iprop(live_place_pts_uninit T env { ptr := dst_ptr.widen none, aligned := true } (.own 1) (.Ptr (.Raw .ElementCount)) ∗
    live_place_pts T env { ptr := p_loc_ptr.widen none, aligned := true } dq_p (.Ptr (thin_ptr.widen none)) (.Ptr in_ptr_ty) ∗
    live_place_pts T env { ptr := len_loc_ptr.widen none, aligned := true } dq_len (.Int count) (.Int (IntType.usizeTy T)) ∗
    (live_place_pts T env { ptr := dst_ptr.widen none, aligned := true } (.own 1) outVal (.Ptr (.Raw .ElementCount)) -∗
      live_place_pts T env { ptr := p_loc_ptr.widen none, aligned := true } dq_p (.Ptr (thin_ptr.widen none)) (.Ptr in_ptr_ty) -∗
      live_place_pts T env { ptr := len_loc_ptr.widen none, aligned := true } dq_len (.Int count) (.Int (IntType.usizeTy T)) -∗
      cfg_region_wp env TermPost tid exits { stack := callers ++ [{ fr with next_stmt := fr.next_stmt + 1 }], state := .Enabled, unwind_payloads := up }))
  iapply (iwp_evalValue_constructWidePointer_slice_raw (threadWP env TermPost) NoErrPost tid { stack := callers ++ [fr], state := .Enabled, unwind_payloads := up } env (.Raw .ElementCount) (.Load (.Local src_p)) (.Load (.Local src_len)) rfl rfl _ P0)
  · iintro ⟨Hdst, Hp, Hlen, Hk⟩; ihave Hldp := iwp_evalValue_load_local_noSafePtrs_live (threadWP env TermPost) NoErrPost tid { stack := callers ++ [fr], state := .Enabled, unwind_payloads := up } env fr src_p (.Ptr in_ptr_ty) p_loc_ptr dq_p (.Ptr (thin_ptr.widen none)) (Thread.curFrame_append_singleton callers fr .Enabled up) hfsp hsp hwf_in hno_in' $$ Hp; iapply IrisITree.wpi_wand $$ Hldp; iintro %res1 ⟨%hres1, Hp'⟩; subst hres1; dsimp only
    ihave Hldl := iwp_evalValue_load_local_noSafePtrs_live (threadWP env TermPost) NoErrPost tid { stack := callers ++ [fr], state := .Enabled, unwind_payloads := up } env fr src_len (.Int (IntType.usizeTy T)) len_loc_ptr dq_len (.Int count) (Thread.curFrame_append_singleton callers fr .Enabled up) hfsl hsl hwf_usize hno_u $$ Hlen
    iapply IrisITree.wpi_wand $$ Hldl; iintro %res2 ⟨%hres2, Hlen'⟩; subst hres2; dsimp only; iexists thin_ptr, count; isplitr; { ipureintro; exact ⟨rfl, rfl, haddr, hcnt⟩ }; isplitr; { ipureintro; exact ⟨rfl, hwide, hwf_dst⟩ }; isplitl [Hdst]; { iexact Hdst }; isplitr; { unfold val_valid ptr_valid; isplitr; { ipureintro; exact haddr }; isplitr; { ipureintro; exact hcnt }; dsimp only [PtrType.safePointee]; itrivial }; iintro Hdst'; iexists callers, fr; isplitr; { ipureintro; exact ⟨rfl, rfl⟩ }; iapply Hk $$ Hdst' Hp' Hlen'
  · dsimp only [P0]; iframe Hdst Hp Hlen Hk

/-- Step `Assign (.Local dst) (.UnOp .GetMetadata (.Load (.Local src)))` into uninitialized `dst : usize`. -/
theorem live_wp_assign_getMetadata_local_uninit
    {T : Type} [Target T] {hlc : HasLC} {GF : BundledGFunctors} [InvGS_gen hlc GF] [BasicMemGS T GF] [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF] (hwide : Target.WidePtrWf T)
    (env : GlobalEnv (BasicMem T)) (TermPost : TerminationInfo → IProp GF) (tid : ThreadId) (exits : BbName → Thread (BasicMem T) → IProp GF) (callers : SpecList (StackFrame (BasicMem T))) (fr : StackFrame (BasicMem T)) (up : SpecList (ThinPointer (BasicProvenance Unit))) (blk : BasicBlock) (dst src : LocalName) (ptr_ty : PtrType) (dst_ptr src_ptr : ThinPointer (BasicProvenance Unit))
    (ptr : Pointer (BasicProvenance Unit)) (count : Int) (dq_src : DFrac) (D : IProp GF) (hblk : fr.func.blocks.get fr.next_block = some blk) (hne : (fr.next_stmt == blk.statements.len) = false) (hstmt : blk.statements.indexAtM fr.next_stmt = .ret (.Assign (.Local dst) (.UnOp .GetMetadata (.Load (.Local src))))) (hfdst : fr.func.locals.get dst = some (.Int (IntType.usizeTy T))) (hdst : fr.locals.get dst = some dst_ptr) (hfsrc : fr.func.locals.get src = some (.Ptr ptr_ty)) (hsrc : fr.locals.get src = some src_ptr) (hwf_usize : (Ty.Int (IntType.usizeTy T)).Wf T env.prog) (hwf_src : (Ty.Ptr ptr_ty).Wf T env.prog)
    (hmk : ptr_ty.metaKind = .ElementCount) (hmeta : ptr.metadata = some (.ElementCount count)) (hrep : (IntType.usizeTy T).canRepresent count = true) (hd : D ⊢ WPi embedLangStep tid (ExceptT.run (env.checkValueDerefLang (.Ptr ptr) (.Ptr ptr_ty))) @> langH T (threadWP env TermPost) NoErrPost; ⊤{{ _u, D }}) :
    ▷ (live_place_pts_uninit T env { ptr := dst_ptr.widen none, aligned := true } (.own 1) (.Int (IntType.usizeTy T)) ∗
      live_place_pts T env { ptr := src_ptr.widen none, aligned := true } dq_src (.Ptr ptr) (.Ptr ptr_ty) ∗ D ∗
      (live_place_pts T env { ptr := dst_ptr.widen none, aligned := true } (.own 1) (.Int count) (.Int (IntType.usizeTy T)) -∗
        live_place_pts T env { ptr := src_ptr.widen none, aligned := true } dq_src (.Ptr ptr) (.Ptr ptr_ty) -∗ D -∗
        cfg_region_wp env TermPost tid exits { stack := callers ++ [{ fr with next_stmt := fr.next_stmt + 1 }], state := .Enabled, unwind_payloads := up })) ⊢
      cfg_region_wp env TermPost tid exits { stack := callers ++ [fr], state := .Enabled, unwind_payloads := up } := by
  refine live_wp_assign_place_uninit env TermPost tid exits callers fr up blk (.Local dst) (.UnOp .GetMetadata (.Load (.Local src))) _ hblk hne hstmt ?_; iintro ⟨Hdst, Hsrc, HD, Hk⟩; ihave Hpl := wpi_evalPlace_local_pure env TermPost tid callers fr up dst (.Int (IntType.usizeTy T)) dst_ptr hfdst hdst; iapply IrisITree.wpi_wand $$ Hpl; iintro %res %hres; subst hres; dsimp only; iclear Hpl
  let P0 : IProp GF := iprop(live_place_pts_uninit T env { ptr := dst_ptr.widen none, aligned := true } (.own 1) (.Int (IntType.usizeTy T)) ∗
    live_place_pts T env { ptr := src_ptr.widen none, aligned := true } dq_src (.Ptr ptr) (.Ptr ptr_ty) ∗ D ∗
    (live_place_pts T env { ptr := dst_ptr.widen none, aligned := true } (.own 1) (.Int count) (.Int (IntType.usizeTy T)) -∗
      live_place_pts T env { ptr := src_ptr.widen none, aligned := true } dq_src (.Ptr ptr) (.Ptr ptr_ty) -∗ D -∗
      cfg_region_wp env TermPost tid exits { stack := callers ++ [{ fr with next_stmt := fr.next_stmt + 1 }], state := .Enabled, unwind_payloads := up }))
  iapply (iwp_evalValue_unOp_getMetadata (threadWP env TermPost) NoErrPost tid { stack := callers ++ [fr], state := .Enabled, unwind_payloads := up } env (.Load (.Local src)) _ P0)
  · iintro ⟨Hdst, Hsrc, HD, Hk⟩
    ihave Hld := iwp_evalValue_load_local_live (threadWP env TermPost) NoErrPost tid { stack := callers ++ [fr], state := .Enabled, unwind_payloads := up } env fr src (.Ptr ptr_ty) src_ptr dq_src (.Ptr ptr) D (Thread.curFrame_append_singleton callers fr .Enabled up) hfsrc hsrc hwf_src hd $$ [Hsrc HD]; · iframe Hsrc HD
    iapply IrisITree.wpi_wand $$ Hld; iintro %res2 ⟨%hres2, Hsrc', HD'⟩; subst hres2; dsimp only; iexists ptr, ptr_ty, count; isplitr; { ipureintro; exact ⟨rfl, rfl, hmk, hmeta, hrep⟩ }; isplitr; { ipureintro; exact ⟨rfl, hwide, hwf_usize⟩ }; isplitl [Hdst]; { iexact Hdst }; isplitr; { unfold val_valid; ipureintro; exact hrep }; iintro Hdst'; iexists callers, fr; isplitr; { ipureintro; exact ⟨rfl, rfl⟩ }; iapply Hk $$ Hdst' Hsrc' HD'
  · dsimp only [P0]; iframe Hdst Hsrc HD Hk

/-- General `Terminator.Switch (.Load (.Local scrut)) cases defaultBb` over any integer type `it`. -/
theorem live_wp_switch_int
    {T : Type} [Target T] {hlc : HasLC} {GF : BundledGFunctors} [InvGS_gen hlc GF] [BasicMemGS T GF] [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF] (env : GlobalEnv (BasicMem T)) (TermPost : TerminationInfo → IProp GF) (tid : ThreadId) (exits : BbName → Thread (BasicMem T) → IProp GF) (callers : SpecList (StackFrame (BasicMem T)))
    (fr : StackFrame (BasicMem T)) (up : SpecList (ThinPointer (BasicProvenance Unit))) (blk : BasicBlock) (scrut : LocalName) (it : IntType) (scrut_ptr : ThinPointer (BasicProvenance Unit)) (cases : SpecMap Int BbName) (defaultBb : BbName) (dq : DFrac) (c : Int) (R : IProp GF) (hblk : fr.func.blocks.get fr.next_block = some blk) (heq : (fr.next_stmt == blk.statements.len) = true) (hterm : blk.terminator = .Switch (.Load (.Local scrut)) cases defaultBb) (hfty : fr.func.locals.get scrut = some (.Int it)) (hloc : fr.locals.get scrut = some scrut_ptr) (hwf : (Ty.Int it).Wf T env.prog) :
    ▷ (live_place_pts T env { ptr := scrut_ptr.widen none, aligned := true } dq (.Int c) (.Int it) ∗ R ∗
      (live_place_pts T env { ptr := scrut_ptr.widen none, aligned := true } dq (.Int c) (.Int it) -∗
        R -∗ cfg_region_wp env TermPost tid exits { stack := callers ++ [fr.jumpToBlock ((cases.get c).getD defaultBb)], state := .Enabled, unwind_payloads := up })) ⊢
      cfg_region_wp env TermPost tid exits { stack := callers ++ [fr], state := .Enabled, unwind_payloads := up } := by
  refine cfg_region_wp_switch env TermPost tid exits callers fr up blk (.Load (.Local scrut)) cases defaultBb hblk heq hterm _ ?_
  iintro ⟨Hs, HR, Hk⟩; ihave Hld := iwp_evalValue_load_local_noSafePtrs_live (threadWP env TermPost) NoErrPost tid { stack := callers ++ [fr], state := .Enabled, unwind_payloads := up } env fr scrut (.Int it)
    scrut_ptr dq (.Int c) (Thread.curFrame_append_singleton callers fr .Enabled up) hfty hloc hwf (by simp [Ty.hasNoSafePtrs]) $$ Hs
  iapply IrisITree.wpi_wand $$ Hld; iintro %res ⟨%hres, Hs'⟩; subst hres; let th2 : Thread (BasicMem T) := { stack := callers ++ [fr.jumpToBlock ((cases.get c).getD defaultBb)], state := .Enabled, unwind_payloads := up }; iexists c, th2; isplitr; { ipureintro; exact ⟨rfl, Thread.jumpToBlock_append_singleton callers fr .Enabled up ((cases.get c).getD defaultBb), rfl⟩ }; iapply Hk $$ Hs' HR

private theorem unitTy_layout?_here (T : Type) [Target T] : unitTy.layout? T = some (.Sized Size.ZERO Align.ONE) := rfl
private theorem align_one_isAligned (a : Int) : Align.ONE.isAligned a = true := by have h1 : Align.ONE.bytes = 1 := rfl; unfold Align.isAligned; rw [h1]; have h2 : a.emod 1 = 0 := Int.emod_one a; rw [h2]; rfl

private theorem hevp_deref_global_zst {T : Type} [Target T] {hlc : HasLC} {GF : BundledGFunctors} [InvGS_gen hlc GF]
    [BasicMemGS T GF] [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF] (env : GlobalEnv (BasicMem T)) (TermPost : TerminationInfo → IProp GF) (tid : ThreadId) (th : Thread (BasicMem T))
    (gName : GlobalName) (gPtr : ThinPointer (BasicProvenance Unit)) (hgetG : env.global_ptrs.get gName = some gPtr) (hinbG : SpecInt.inBounds gPtr.addr .Unsigned (Target.ptrSize T) = true) : (emp : IProp GF) ⊢ WPi embedLangStep tid (ExceptT.run (th.evalPlaceLang env (.Deref (.Constant (.GlobalPointer { name := gName, offset := Size.ZERO }) cacheRawPtrTy) unitTy))) @>
      langH T (threadWP env TermPost) NoErrPost; ⊤{{ res, iprop(⌜res = ((cachePlace gPtr, unitTy), th)⌝) }} := by
  have hty_lay : unitTy.layout T = .ret (.Sized Size.ZERO Align.ONE) := Ty.layout_eq_ret_of_layout? T unitTy (.Sized Size.ZERO Align.ONE) (unitTy_layout?_here T); have hal_g : env.computeAlign (.Sized Size.ZERO Align.ONE) (gPtr.widen none).metadata = .ret Align.ONE := rfl; have halign_g : Align.ONE.isAligned gPtr.addr = true := align_one_isAligned gPtr.addr
  have hinb_off : SpecInt.inBounds (gPtr.addr + (Relocation.mk gName Size.ZERO).offset.bytes) .Unsigned (Target.ptrSize T) = true := by simpa [Size.bytes, Size.ZERO] using hinbG
  have heq_p : (ThinPointer.mk (gPtr.addr + (Relocation.mk gName Size.ZERO).offset.bytes) gPtr.provenance : ThinPointer (BasicProvenance Unit)) = gPtr := by rcases gPtr with ⟨a, p⟩; change ThinPointer.mk (a + Size.ZERO.bytes) p = ⟨a, p⟩; simp [Size.bytes, Size.ZERO]
  have hplace_eq : ({ ptr := { thin_pointer := gPtr, metadata := none }, aligned := true } : MrPlace) = cachePlace gPtr := by simp [cachePlace, ThinPointer.widen]
  iapply (iwp_evalPlace_deref_raw (threadWP env TermPost) NoErrPost tid th env (.Constant (.GlobalPointer { name := gName, offset := Size.ZERO }) cacheRawPtrTy) unitTy); iintro _; iapply IrisITree.wpi_wand
  · iapply (iwp_evalValue_constant_globalPointer (threadWP env TermPost) NoErrPost tid (Ms := ⊤) th env { name := gName, offset := Size.ZERO } cacheRawPtrTy gPtr hgetG hinb_off); itrivial
  iintro %res %hres; subst hres; dsimp only; rw [heq_p]; iexists gPtr.widen none, .Raw .None, .Sized Size.ZERO Align.ONE, Align.ONE; isplitr; { ipureintro; exact ⟨rfl, rfl, rfl, hty_lay, hal_g⟩ }; simp only [ThinPointer.widen, halign_g]; ipureintro; exact congrArg (fun p => ((p, unitTy), th)) hplace_eq

/-- Step `Assign (.Deref (.Constant (.GlobalPointer { name := g, offset := 0 }) ptrTy) unitTy) (.Tuple [] unitTy)`. -/
theorem live_wp_assign_zst_global_unit
    {T : Type} [Target T] {hlc : HasLC} {GF : BundledGFunctors} [InvGS_gen hlc GF] [BasicMemGS T GF] [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF] (hwide : Target.WidePtrWf T)
    (env : GlobalEnv (BasicMem T)) (TermPost : TerminationInfo → IProp GF) (tid : ThreadId) (exits : BbName → Thread (BasicMem T) → IProp GF) (callers : SpecList (StackFrame (BasicMem T))) (fr : StackFrame (BasicMem T)) (up : SpecList (ThinPointer (BasicProvenance Unit))) (blk : BasicBlock) (gName : GlobalName) (rawTy : Ty) (gPtr : ThinPointer (BasicProvenance Unit)) (hblk : fr.func.blocks.get fr.next_block = some blk) (hne : (fr.next_stmt == blk.statements.len) = false)
    (hstmt : blk.statements.indexAtM fr.next_stmt = .ret (.Assign (.Deref (.Constant (.GlobalPointer { name := gName, offset := Size.ZERO }) rawTy) unitTy) (.Tuple [] unitTy))) (hraw : rawTy = cacheRawPtrTy) (hgetG : env.global_ptrs.get gName = some gPtr) (hinbG : SpecInt.inBounds gPtr.addr .Unsigned (Target.ptrSize T) = true) (hwf_unit : unitTy.Wf T env.prog) :
    ▷ (live_place_pts_uninit T env (cachePlace gPtr) (.own 1) unitTy ∗
      (live_place_pts T env (cachePlace gPtr) (.own 1) unitValue unitTy -∗ cfg_region_wp env TermPost tid exits { stack := callers ++ [{ fr with next_stmt := fr.next_stmt + 1 }], state := .Enabled, unwind_payloads := up })) ⊢
      cfg_region_wp env TermPost tid exits { stack := callers ++ [fr], state := .Enabled, unwind_payloads := up } := by
  subst hraw; refine live_wp_assign_place_uninit env TermPost tid exits callers fr up blk (.Deref (.Constant (.GlobalPointer { name := gName, offset := Size.ZERO }) cacheRawPtrTy) unitTy) (.Tuple [] unitTy) _ hblk hne hstmt ?_; iintro ⟨Hdst, Hk⟩; let th : Thread (BasicMem T) := { stack := callers ++ [fr], state := .Enabled, unwind_payloads := up }
  iapply IrisITree.wpi_wand; · iapply (hevp_deref_global_zst env TermPost tid th gName gPtr hgetG hinbG); itrivial
  iintro %res1 %hres1; subst hres1; dsimp only; iapply IrisITree.wpi_wand
  · iapply (iwp_evalValue_tuple (threadWP env TermPost) NoErrPost tid (Ms := ⊤) th env [] unitTy (fun res => iprop(⌜res = ((unitValue, unitTy), th)⌝)) emp)
    · iintro _; rw [evalValueListLang_nil, embedLangStep_pure]; iapply wpi_pure; ipureintro; rfl
    · itrivial
  iintro %res2 %hres2; subst hres2; dsimp only; isplitr; { ipureintro; exact ⟨rfl, hwide, hwf_unit⟩ }; isplitl [Hdst]; { iexact Hdst }; isplitr; { unfold val_valid unitValue unitTy; isplitr; { ipureintro; rfl }; unfold tuple_fields_valid; itrivial }; iintro Hpts; iexists callers, fr; isplitr; { ipureintro; exact ⟨rfl, rfl⟩ }; iapply Hk $$ Hpts

/-- Step `Assign (.Local dst) (.AddrOf (.Deref (.Constant (.GlobalPointer g) rawTy) unitTy) (.Ptr (.Ref .Immutable pointee)))`. -/
theorem live_wp_assign_addrOf_zst_global_shr_uninit
    {T : Type} [Target T] {hlc : HasLC} {GF : BundledGFunctors} [InvGS_gen hlc GF] [BasicMemGS T GF] [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF] (hwide : Target.WidePtrWf T)
    (env : GlobalEnv (BasicMem T)) (TermPost : TerminationInfo → IProp GF) (tid : ThreadId) (exits : BbName → Thread (BasicMem T) → IProp GF) (callers : SpecList (StackFrame (BasicMem T))) (fr : StackFrame (BasicMem T)) (up : SpecList (ThinPointer (BasicProvenance Unit))) (blk : BasicBlock) (dst : LocalName) (gName : GlobalName) (rawTy : Ty) (pointee : PointeeInfo) (dst_ptr gPtr : ThinPointer (BasicProvenance Unit)) (hblk : fr.func.blocks.get fr.next_block = some blk) (hne : (fr.next_stmt == blk.statements.len) = false)
    (hstmt : blk.statements.indexAtM fr.next_stmt = .ret (.Assign (.Local dst) (.AddrOf (.Deref (.Constant (.GlobalPointer { name := gName, offset := Size.ZERO }) rawTy) unitTy) (.Ref .Immutable pointee)))) (hfdst : fr.func.locals.get dst = some (.Ptr (.Ref .Immutable pointee))) (hdst : fr.locals.get dst = some dst_ptr) (hraw : rawTy = cacheRawPtrTy) (hgetG : env.global_ptrs.get gName = some gPtr) (hinbG : SpecInt.inBounds gPtr.addr .Unsigned (Target.ptrSize T) = true) (hgnz : gPtr.addr ≠ 0) (hlay_pt : pointee.layout = .Sized Size.ZERO Align.ONE) (hinh_pt : pointee.inhabited = true) (hwf_ref : (Ty.Ptr (.Ref .Immutable pointee)).Wf T env.prog) :
    ▷ (live_place_pts_uninit T env { ptr := dst_ptr.widen none, aligned := true } (.own 1) (.Ptr (.Ref .Immutable pointee)) ∗
      live_place_pts T env (cachePlace gPtr) .discard unitValue unitTy ∗ live_place_inbounds T (cachePlace gPtr) Size.ZERO ∗
      (live_place_pts T env { ptr := dst_ptr.widen none, aligned := true } (.own 1) (.Ptr (gPtr.widen none)) (.Ptr (.Ref .Immutable pointee)) -∗
        cfg_region_wp env TermPost tid exits { stack := callers ++ [{ fr with next_stmt := fr.next_stmt + 1 }], state := .Enabled, unwind_payloads := up })) ⊢
      cfg_region_wp env TermPost tid exits { stack := callers ++ [fr], state := .Enabled, unwind_payloads := up } := by
  subst hraw; refine live_wp_assign_place_uninit env TermPost tid exits callers fr up blk (.Local dst) (.AddrOf (.Deref (.Constant (.GlobalPointer { name := gName, offset := Size.ZERO }) cacheRawPtrTy) unitTy) (.Ref .Immutable pointee)) _ hblk hne hstmt ?_
  iintro ⟨Hdst, #Hgpts, #Hinb, Hk⟩; ihave Hpl := wpi_evalPlace_local_pure env TermPost tid callers fr up dst (.Ptr (.Ref .Immutable pointee)) dst_ptr hfdst hdst; iapply IrisITree.wpi_wand $$ Hpl; iintro %res %hres; subst hres; dsimp only; iclear Hpl; let th : Thread (BasicMem T) := { stack := callers ++ [fr], state := .Enabled, unwind_payloads := up }; have halign_g : Align.ONE.isAligned gPtr.addr = true := align_one_isAligned gPtr.addr
  have hsz_pt : env.computeSize pointee.layout (gPtr.widen none).metadata = .ret Size.ZERO := by unfold GlobalEnv.computeSize; rw [hlay_pt]; rfl
  have hpv : (emp : IProp GF) ⊢ ptr_valid T env (gPtr.widen none) (.Ref .Immutable pointee) := by
    iintro _; unfold ptr_valid; isplitr; { ipureintro; exact hinbG }; isplitr; { ipureintro; dsimp only [PtrType.metaKind]; rw [hlay_pt]; trivial }; simp only [PtrType.safePointee]; iexists Size.ZERO, Align.ONE; ipureintro; refine ⟨hsz_pt, ?_, ?_, hgnz, halign_g, hinh_pt⟩
    · unfold GlobalEnv.computeAlign; rw [hlay_pt]; rfl
    · have hpos : 0 < (Target.ptrSize T).raw := specInt_inBounds_pos_raw hinbG
      have hnz : (Target.ptrSize T).isZero = false := by simp [Size.isZero]; omega
      have hpos2 : (0 : Int) < (2 : Int) ^ ((Target.ptrSize T).raw * 8 - 1) := Int.pow_pos (by omega); have h0m : (Int.ofNat 0).emod (Int.ofNat (2 ^ ((Target.ptrSize T).raw * 8))) = Int.ofNat 0 := rfl; unfold SpecInt.inBounds SpecInt.bringInBounds Size.ZERO Size.bytes; simp only [hnz, Bool.not_false, Bool.false_eq_true, ↓reduceIte, Bool.true_and, beq_iff_eq]; rw [h0m]; change Int.ofNat 0 = if (2 : Int) ^ ((Target.ptrSize T).raw * 8 - 1) ≤ (0 : Int) then _ else 0; simp only [Int.not_le.mpr hpos2, ↓reduceIte]; rfl
  have hplace_eq : ({ ptr := gPtr.widen none, aligned := true } : MrPlace) = cachePlace gPtr := by simp [cachePlace, ThinPointer.widen]
  let Q0 : IProp GF := iprop(live_place_pts T env (cachePlace gPtr) .discard unitValue unitTy ∗ live_place_inbounds T (cachePlace gPtr) Size.ZERO)
  let P0 : IProp GF := iprop(live_place_pts_uninit T env { ptr := dst_ptr.widen none, aligned := true } (.own 1) (.Ptr (.Ref .Immutable pointee)) ∗ Q0 ∗
    (live_place_pts T env { ptr := dst_ptr.widen none, aligned := true } (.own 1) (.Ptr (gPtr.widen none)) (.Ptr (.Ref .Immutable pointee)) -∗
      cfg_region_wp env TermPost tid exits { stack := callers ++ [{ fr with next_stmt := fr.next_stmt + 1 }], state := .Enabled, unwind_payloads := up }))
  iapply (iwp_evalValue_addrOf (threadWP env TermPost) NoErrPost tid (Ms := ⊤) th env (.Deref (.Constant (.GlobalPointer { name := gName, offset := Size.ZERO }) cacheRawPtrTy) unitTy) (.Ref .Immutable pointee) _ P0)
  · iintro ⟨Hdst, ⟨#Hgpts', #Hinb'⟩, Hk⟩
    iapply IrisITree.wpi_wand; · iapply (hevp_deref_global_zst env TermPost tid th gName gPtr hgetG hinbG); itrivial
    iintro %res1 %hres1; subst hres1; dsimp only; iexists callers, fr, Q0; isplitr; { ipureintro; refine ⟨rfl, ?_⟩; dsimp only [Q0]; rw [← hplace_eq]; exact live_checkPtrDeref_ptr_sized (threadWP env TermPost) NoErrPost tid env { ptr := gPtr.widen none, aligned := true } .discard unitValue unitTy (.Ref .Immutable pointee) pointee Size.ZERO Align.ONE rfl hsz_pt (unitTy_layout?_here T) }
    isplitr; { iapply hpv; itrivial }; isplitl []; { isplitr; { iexact Hgpts' }; iexact Hinb' }; iintro ⟨Hpv, _⟩; isplitr; { ipureintro; exact ⟨rfl, hwide, hwf_ref⟩ }; isplitl [Hdst]; { iexact Hdst }; isplitl [Hpv]; { iapply live_val_valid_ptr $$ Hpv }; iintro Hdst'; iexists callers, fr; isplitr; { ipureintro; exact ⟨rfl, rfl⟩ }; iapply Hk $$ Hdst'
  · dsimp only [P0, Q0]; isplitl [Hdst]; { iexact Hdst }; isplitr; { isplitr; { iexact Hgpts }; iexact Hinb }; iexact Hk

end CoreHelpers

/-! ## Section 2: Multi-Cache `PromotedCache` Combinators -/

section PromotedCacheCombinators

/-- Multi-cache `live_fn_spec` for `SizedTypeProperties::LAYOUT` outer cache wrapper. -/
theorem live_fn_spec_sizedTypePropertiesLayout_outer
    {T : Type} [Target T] (hwide : Target.WidePtrWf T) {hlc : HasLC} {GF : BundledGFunctors} [InvGS_gen hlc GF] [BasicMemGS T GF] [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF] (env : GlobalEnv (BasicMem T)) (TermPost : TerminationInfo → IProp GF) (N : Namespace) (func : Function) (lockName : GlobalName)
    (caches : List (PromotedCacheEntry GF)) (entry : PromotedCacheEntry GF) (innerFnName : FnName) (innerFn : Function) (retLocal flagTmpLoc unitTmpLoc : LocalName) (postStartBb unlockBb : BbName) (hwf : PromotedCacheOuterWf func lockName entry.flagName entry.retBufName entry.retTy retLocal flagTmpLoc unitTmpLoc (cacheBb 6) postStartBb unlockBb [entry.flagName]) (hmem : entry ∈ caches)
    (hbb6 : func.blocks.get (cacheBb 6) = some ⟨[], .Intrinsic .AtomicLoad [cachePtrExpr entry.flagName] (.Local flagTmpLoc) (some (cacheBb 7)), .Regular⟩) (hbb7 : func.blocks.get (cacheBb 7) = some ⟨[], .Switch (.Load (.Local flagTmpLoc)) (SpecMap.empty.insert 0 (cacheBb 8)).2 postStartBb, .Regular⟩)
    (hbb8 : func.blocks.get (cacheBb 8) = some ⟨[], .Call (.Constant (.FnPointer innerFnName) (.Ptr .FnPtr)) func.calling_convention [] (.Local retLocal) (some postStartBb) none, .Regular⟩) (hret_wf : entry.retTy.Wf T env.prog) (hu8_wf : (Ty.Int cacheU8IntTy).Wf T env.prog) (hunit_wf : unitTy.Wf T env.prog) (hLocalsValid : func.localsValidSize T = true) (hmax1 : ¬ (Size.fromBytesConst 1 > Target.maxAtomicSize T)) (hnoSafe : entry.retTy.hasNoSafePtrs = true)
    (innerFnPtr : ThinPointer (BasicProvenance Unit)) (hInnerPtr : env.fn_ptrs.get innerFnName = some innerFnPtr) (hInnerFrom : (env.fnFromPtr (.Ptr (innerFnPtr.widen none))).run = .ret (.ok innerFn)) (hInnerWf : Function.Wf T innerFn env.prog) (hInnerLocalsValid : innerFn.localsValidSize T = true) (hInnerConv : func.calling_convention = innerFn.calling_convention) (hInnerRet : innerFn.locals.get innerFn.ret = some entry.retTy) (hAbi : checkAbiCompatibility entry.retTy entry.retTy = .ret true) (hInnerArgs : innerFn.args = []) :
    staticInitLockInv T N env lockName caches ∗
      live_fn_spec env TermPost innerFn (fun args => iprop(⌜args = []⌝ ∗ cacheEntryLockTok T env entry 0))
        (fun ret_val => iprop(entry.P ret_val ∗ ∃ fPub : Int, ⌜fPub = 1 ∨ fPub = 2⌝ ∗ cacheEntryLockTok T env entry fPub)) ⊢
      live_fn_spec env TermPost func (fun args => iprop(⌜args = []⌝)) entry.P := by
  iintro ⟨#Hinv, #Hinner⟩; iapply (live_fn_spec_promotedCacheOuter_noDeps hwide env TermPost N func lockName caches entry innerFnName innerFn retLocal flagTmpLoc unitTmpLoc postStartBb unlockBb hwf hmem hbb6 hbb7 hbb8 hret_wf hu8_wf hunit_wf hLocalsValid hmax1 innerFnPtr hInnerPtr hInnerFrom hInnerWf hInnerLocalsValid hInnerConv hInnerRet hAbi hInnerArgs); isplitr; { iexact Hinv }; isplitr; { iapply (cacheCheckDerefProp_of_noSafePtrs env TermPost entry.retTy entry.P hnoSafe) }; iexact Hinner

/-- Multi-cache `live_fn_spec` for `SizedTypeProperties::LAYOUT` inner initializer calling `fromSizeAlignFn(szVal, alVal)`. -/
theorem live_fn_spec_sizedTypePropertiesLayout_inner
    {T : Type} [Target T] (hwide : Target.WidePtrWf T) {hlc : HasLC} {GF : BundledGFunctors} [InvGS_gen hlc GF] [BasicMemGS T GF] [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF] (env : GlobalEnv (BasicMem T)) (TermPost : TerminationInfo → IProp GF) (N : Namespace) (func : Function) (lockName : GlobalName)
    (caches : List (PromotedCacheEntry GF)) (entry : PromotedCacheEntry GF) (retLocal flagTmpLoc unitTmpLoc : LocalName) (entryBb checkBb goBb storeRetBb doneRetBb cachedBb innerStartBb afterCallBb postCallBb : BbName) (uwBb : Option BbName) (fromSizeAlignFnName : FnName) (fromSizeAlignFn : Function) (szVal alVal : Int) (hwf : PromotedCacheInnerWf func entry.flagName entry.retBufName entry.retTy retLocal flagTmpLoc unitTmpLoc entryBb checkBb goBb storeRetBb doneRetBb cachedBb innerStartBb) (hmem : entry ∈ caches) (hret_wf : entry.retTy.Wf T env.prog) (hu8_wf : (Ty.Int cacheU8IntTy).Wf T env.prog) (hunit_wf : unitTy.Wf T env.prog)
    (hLocalsValid : func.localsValidSize T = true) (hmax1 : ¬ (Size.fromBytesConst 1 > Target.maxAtomicSize T)) (hnoSafe : entry.retTy.hasNoSafePtrs = true) (hInitDiscard : entry.InitRes ⊢@{IProp GF} emp)
    (hbb_inner : func.blocks.get innerStartBb = some ⟨[], .Call (.Constant (.FnPointer fromSizeAlignFnName) (.Ptr .FnPtr)) func.calling_convention
      [.ByValue (.Constant (.Int szVal) (.Int (IntType.usizeTy T))), .ByValue (.Constant (.Int alVal) (.Int (IntType.usizeTy T)))] (.Local retLocal) (some afterCallBb) uwBb, .Regular⟩)
    (hbb_after : func.blocks.get afterCallBb = some ⟨[.Validate (.Local retLocal) false], .Goto postCallBb, .Regular⟩) (hbb_post : func.blocks.get postCallBb = some ⟨[], .Goto storeRetBb, .Regular⟩) (hsz_rep : (IntType.usizeTy T).canRepresent szVal = true) (hal_rep : (IntType.usizeTy T).canRepresent alVal = true) (hwf_usize : (Ty.Int (IntType.usizeTy T)).Wf T env.prog) (fsaPtr : ThinPointer (BasicProvenance Unit)) (hFsaPtr : env.fn_ptrs.get fromSizeAlignFnName = some fsaPtr) (hFsaFrom : (env.fnFromPtr (.Ptr (fsaPtr.widen none))).run = .ret (.ok fromSizeAlignFn))
    (hFsaWf : Function.Wf T fromSizeAlignFn env.prog) (hFsaLocalsValid : fromSizeAlignFn.localsValidSize T = true) (hFsaConv : func.calling_convention = fromSizeAlignFn.calling_convention) (hFsaRet : fromSizeAlignFn.locals.get fromSizeAlignFn.ret = some entry.retTy) (hAbi : checkAbiCompatibility entry.retTy entry.retTy = .ret true) (a0 a1 : LocalName) (hFsaArgs : fromSizeAlignFn.args = [a0, a1]) (hFsaA0 : fromSizeAlignFn.locals.get a0 = some (.Int (IntType.usizeTy T))) (hFsaA1 : fromSizeAlignFn.locals.get a1 = some (.Int (IntType.usizeTy T))) :
    staticInitLockInv T N env lockName caches ∗
      live_fn_spec env TermPost fromSizeAlignFn (fun args => iprop(⌜args = [(.Int szVal, .Int (IntType.usizeTy T)), (.Int alVal, .Int (IntType.usizeTy T))]⌝)) entry.P ⊢
      live_fn_spec env TermPost func (fun args => iprop(⌜args = []⌝ ∗ cacheEntryLockTok T env entry 0))
        (fun ret_val => iprop(entry.P ret_val ∗ ∃ fPub : Int, ⌜fPub = 1 ∨ fPub = 2⌝ ∗ cacheEntryLockTok T env entry fPub)) := by
  iintro ⟨#Hinv, #Hfsa⟩; iapply (live_fn_spec_promotedCacheInner_fresh_noExtra hwide env TermPost N func lockName caches entry retLocal flagTmpLoc unitTmpLoc entryBb checkBb goBb storeRetBb doneRetBb cachedBb innerStartBb hwf hmem hret_wf hu8_wf hunit_wf hLocalsValid hmax1); isplitr; { iexact Hinv }; isplitr; { iapply (cacheCheckDerefProp_of_noSafePtrs env TermPost entry.retTy entry.P hnoSafe) }; unfold livePromotedCacheInnerBody; imodintro
  iintro %tid %callers %caller_fr %fr_in %nb %ub %caller_ret_ptr %ret_ptr %up %rid %rsz %ral %exits ⟨%hff, %hfspa, %hfbb, %hfstmt, %hfex, %hflocs, %hrprov, %hrpos, %hral, %hrlay⟩ #Hinv' HinitRes _ Hret_pts Hk; ihave _ := hInitDiscard $$ HinitRes; ieval (unfold live_frame_ret_pts) at Hret_pts; icases Hret_pts with ⟨%rid', %rsz', %ral', %⟨_, hrprov', _, _, hrlay', _⟩, Hrtok, Hrlive_uninit⟩
  have hblk_in : fr_in.func.blocks.get fr_in.next_block = some ⟨[], .Call (.Constant (.FnPointer fromSizeAlignFnName) (.Ptr .FnPtr)) func.calling_convention
      [.ByValue (.Constant (.Int szVal) (.Int (IntType.usizeTy T))), .ByValue (.Constant (.Int alVal) (.Int (IntType.usizeTy T)))] (.Local retLocal) (some afterCallBb) uwBb, .Regular⟩ := by rw [hff, hfbb]; exact hbb_inner
  have heq_in : (fr_in.next_stmt == ([] : List Statement).length) = true := by rw [hfstmt]; rfl
  let th_in : Thread (BasicMem T) := { stack := (callers ++ [caller_fr]) ++ [fr_in], state := .Enabled, unwind_payloads := up }; have hcur_in : th_in.curFrame = .ret fr_in := Thread.curFrame_append_singleton _ _ _ _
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
  rw [show (callers ++ [caller_fr, fr_in] : SpecList (StackFrame (BasicMem T))) = (callers ++ [caller_fr]) ++ [fr_in] by simp]; iapply (cfg_region_wp_call_live hwide env TermPost tid exits (callers ++ [caller_fr]) fr_in up _ (.Constant (.FnPointer fromSizeAlignFnName) (.Ptr .FnPtr)) func.calling_convention [.ByValue (.Constant (.Int szVal) (.Int (IntType.usizeTy T))), .ByValue (.Constant (.Int alVal) (.Int (IntType.usizeTy T)))] (.Local retLocal) afterCallBb uwBb fromSizeAlignFn Pre_fsa entry.P P_in hblk_in heq_in rfl)
  · iintro HP_in; iapply (wpi_apply_frame_emp P_in (iwp_evalPlace_local (threadWP env TermPost) NoErrPost tid (Ms := ⊤) th_in env retLocal fr_in entry.retTy ret_ptr hcur_in hfty_ret hloc_ret)) $$ HP_in; intro ((rp, rt), th_a); iintro ⟨%hp_a, #Hfsa_a, Hrtok_a, Hrlive_a, Hk_a⟩; rcases Prod.mk.inj hp_a with ⟨hpt_a, rfl⟩; rcases Prod.mk.inj hpt_a with ⟨rfl, rfl⟩
    isplitl [Hrlive_a]; { iexact Hrlive_a }; iintro Hrlive_b; iapply (wpi_apply_frame_emp P_in (iwp_evalValue_constant_fnPointer (threadWP env TermPost) NoErrPost tid (Ms := ⊤) th_in env fromSizeAlignFnName (.Ptr .FnPtr) fsaPtr hFsaPtr)) $$ [Hrtok_a Hrlive_b Hk_a]
    · intro ((fv, ft), th_b); iintro ⟨%hp_b, #Hfsa_b, Hrtok_b, Hrlive_b, Hk_b⟩; rcases Prod.mk.inj hp_b with ⟨hvt_b, rfl⟩; rcases Prod.mk.inj hvt_b with ⟨rfl, _⟩; isplitr; { ipureintro; exact hFsaFrom }; iapply evalArgsWP_byValue_const_int
      · iapply evalArgsWP_byValue_const_int; iapply evalArgsWP_nil; iexists entry.retTy, ret_ptr, (callers ++ [caller_fr]), fr_in, up; isplitr
        · ipureintro; refine ⟨hFsaWf, hFsaLocalsValid, hFsaConv, hFsaRet, hAbi, by simp [hFsaArgs], ?_, rfl, rfl⟩; intro loc cval cty hmem_a; simp only [hFsaArgs, List.zip_cons_cons, List.zip_nil_left, List.mem_cons, List.not_mem_nil, or_false] at hmem_a
          have hAbiU : checkAbiCompatibility (.Int (IntType.usizeTy T)) (.Int (IntType.usizeTy T)) = .ret true := by
            unfold checkAbiCompatibility IntType.usizeTy; dsimp only [BEq.beq]; cases Target.ptrSize T with | mk raw =>
            change Pure.pure (Signedness.Unsigned == Signedness.Unsigned && ({ raw := raw } : Size) == { raw := raw }) = ITree.ret true; congr 1; exact (Bool.and_eq_true _ _).mpr ⟨rfl, Nat.beq_refl raw⟩
          rcases hmem_a with heq | heq
          · rcases Prod.mk.inj heq with ⟨rfl, heq2⟩; rcases Prod.mk.inj heq2 with ⟨rfl, rfl⟩; exact ⟨_, hFsaA0, hAbiU, hwf_usize⟩
          · rcases Prod.mk.inj heq with ⟨rfl, heq2⟩; rcases Prod.mk.inj heq2 with ⟨rfl, rfl⟩; exact ⟨_, hFsaA1, hAbiU, hwf_usize⟩
        isplitr; { simp only [listSep]; isplitr; { unfold val_valid; ipureintro; exact hsz_rep }; isplitr; { unfold val_valid; ipureintro; exact hal_rep }; itrivial }; isplitr; { iexact Hfsa_b }; isplitr; { dsimp only [Pre_fsa]; ipureintro; rfl }; isplitl [Hrlive_b]; { iexact Hrlive_b }; iintro %retVal %th_after %hjmp_after #HP_val Hret_live
        have hth_after_eq : th_after = { stack := callers ++ [caller_fr, fr_in.jumpToBlock afterCallBb], state := .Enabled, unwind_payloads := up } := by have hj := Thread.jumpToBlock_append_singleton (callers ++ [caller_fr]) fr_in .Enabled up afterCallBb; rw [hj] at hjmp_after; cases hjmp_after; simp
        rw [hth_after_eq, show (callers ++ [caller_fr, fr_in.jumpToBlock afterCallBb] : SpecList (StackFrame (BasicMem T))) = (callers ++ [caller_fr]) ++ [fr_in.jumpToBlock afterCallBb] by simp]; let fr_ac : StackFrame (BasicMem T) := fr_in.jumpToBlock afterCallBb
        have hblk_ac : fr_ac.func.blocks.get fr_ac.next_block = some ⟨[.Validate (.Local retLocal) false], .Goto postCallBb, .Regular⟩ := by change fr_in.func.blocks.get afterCallBb = _; rw [hff]; exact hbb_after
        have hloc_ac : fr_ac.locals.get retLocal = some ret_ptr := by change fr_in.locals.get retLocal = _; exact hloc_ret
        iapply (live_wp_validate_local_noSafePtrs hwide env TermPost tid exits (callers ++ [caller_fr]) fr_ac up ⟨[.Validate (.Local retLocal) false], .Goto postCallBb, .Regular⟩ retLocal false entry.retTy ret_ptr retVal hblk_ac rfl rfl hfty_ret hloc_ac hret_wf hnoSafe); inext; isplitl [Hret_live]; { iexact Hret_live }; iintro Hret_live'
        let fr_ac1 : StackFrame (BasicMem T) := { fr_ac with next_stmt := fr_ac.next_stmt + 1 }; iapply (cfg_region_wp_goto env TermPost tid exits (callers ++ [caller_fr]) fr_ac1 up ⟨[.Validate (.Local retLocal) false], .Goto postCallBb, .Regular⟩ postCallBb hblk_ac rfl rfl); inext; let fr_p : StackFrame (BasicMem T) := fr_ac1.jumpToBlock postCallBb
        have hblk_p : fr_p.func.blocks.get fr_p.next_block = some ⟨[], .Goto storeRetBb, .Regular⟩ := by change fr_in.func.blocks.get postCallBb = _; rw [hff]; exact hbb_post
        iapply (cfg_region_wp_goto env TermPost tid exits (callers ++ [caller_fr]) fr_p up ⟨[], .Goto storeRetBb, .Regular⟩ storeRetBb hblk_p rfl rfl); inext; let fr_sr : StackFrame (BasicMem T) := fr_p.jumpToBlock storeRetBb
        have hrid_eq : rid' = rid := by have hp1 := hrprov'; rw [hrprov] at hp1; cases hp1; rfl
        have hsz_eq : rsz' = rsz := by have hl1 := hrlay'; rw [hrlay] at hl1; cases hl1; rfl
        have hal_eq : ral' = ral := by have hl1 := hrlay'; rw [hrlay] at hl1; cases hl1; rfl
        subst hrid_eq hsz_eq hal_eq; ihave Hret_live'' := (show live_place_pts T env { ptr := ret_ptr.widen none, aligned := true } (.own 1) retVal entry.retTy ⊢@{IProp GF} live_place_pts T env (cachePlace ret_ptr) (.own 1) retVal entry.retTy from by rw [hplace_eq0]) $$ Hret_live'
        iapply (cfg_region_wp_exit env TermPost tid exits storeRetBb { stack := (callers ++ [caller_fr]) ++ [fr_sr], state := .Enabled, unwind_payloads := up }); isplitr; { ipureintro; exact Thread.curBlock?_append_singleton (callers ++ [caller_fr]) fr_sr .Enabled up }; rw [show ((callers ++ [caller_fr]) ++ [fr_sr] : SpecList (StackFrame (BasicMem T))) = callers ++ [caller_fr, fr_sr] by simp]
        iapply Hk_b $$ %fr_sr %retVal; isplitr; { ipureintro; exact ⟨hff, hfspa, rfl, rfl, hfex, hflocs⟩ }; isplitl [Hrtok_b]; { iexact Hrtok_b }; isplitl [Hret_live'']; { iexact Hret_live'' }; isplitr; { iexact HP_val }; itrivial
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
    [InvGS_gen hlc GF] [BasicMemGS T GF] [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF] (env : GlobalEnv (BasicMem T)) (TermPost : TerminationInfo → IProp GF) (zstGlobName : GlobalName) (pointee : PointeeInfo) (hlay_pt : pointee.layout = .Sized Size.ZERO Align.ONE) :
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
    {T : Type} [Target T] (hwide : Target.WidePtrWf T) {hlc : HasLC} {GF : BundledGFunctors} [InvGS_gen hlc GF] [BasicMemGS T GF] [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF] (env : GlobalEnv (BasicMem T)) (TermPost : TerminationInfo → IProp GF) (N : Namespace) (func : Function) (lockName zstGlobName : GlobalName)
    (caches : List (PromotedCacheEntry GF)) (entry : PromotedCacheEntry GF) (pointee : PointeeInfo) (innerFnName : FnName) (innerFn : Function) (retLocal flagTmpLoc unitTmpLoc : LocalName) (postStartBb unlockBb : BbName) (hlay_pt : pointee.layout = .Sized Size.ZERO Align.ONE) (hretTy : entry.retTy = .Ptr (.Ref .Immutable pointee)) (hP : entry.P = promotedZstConstPred env zstGlobName)
    (hwf : PromotedCacheOuterWf func lockName entry.flagName entry.retBufName entry.retTy retLocal flagTmpLoc unitTmpLoc (cacheBb 6) postStartBb unlockBb [entry.flagName]) (hmem : entry ∈ caches) (hbb6 : func.blocks.get (cacheBb 6) = some ⟨[], .Intrinsic .AtomicLoad [cachePtrExpr entry.flagName] (.Local flagTmpLoc) (some (cacheBb 7)), .Regular⟩) (hbb7 : func.blocks.get (cacheBb 7) = some ⟨[], .Switch (.Load (.Local flagTmpLoc)) (SpecMap.empty.insert 0 (cacheBb 8)).2 postStartBb, .Regular⟩) (hbb8 : func.blocks.get (cacheBb 8) = some ⟨[], .Call (.Constant (.FnPointer innerFnName) (.Ptr .FnPtr)) func.calling_convention [] (.Local retLocal) (some postStartBb) none, .Regular⟩)
    (hret_wf : entry.retTy.Wf T env.prog) (hu8_wf : (Ty.Int cacheU8IntTy).Wf T env.prog) (hunit_wf : unitTy.Wf T env.prog) (hLocalsValid : func.localsValidSize T = true) (hmax1 : ¬ (Size.fromBytesConst 1 > Target.maxAtomicSize T)) (innerFnPtr : ThinPointer (BasicProvenance Unit)) (hInnerPtr : env.fn_ptrs.get innerFnName = some innerFnPtr) (hInnerFrom : (env.fnFromPtr (.Ptr (innerFnPtr.widen none))).run = .ret (.ok innerFn))
    (hInnerWf : Function.Wf T innerFn env.prog) (hInnerLocalsValid : innerFn.localsValidSize T = true) (hInnerConv : func.calling_convention = innerFn.calling_convention) (hInnerRet : innerFn.locals.get innerFn.ret = some entry.retTy) (hAbi : checkAbiCompatibility entry.retTy entry.retTy = .ret true) (hInnerArgs : innerFn.args = []) :
    staticInitLockInv T N env lockName caches ∗
      live_fn_spec env TermPost innerFn (fun args => iprop(⌜args = []⌝ ∗ cacheEntryLockTok T env entry 0))
        (fun ret_val => iprop(entry.P ret_val ∗ ∃ fPub : Int, ⌜fPub = 1 ∨ fPub = 2⌝ ∗ cacheEntryLockTok T env entry fPub)) ⊢
      live_fn_spec env TermPost func (fun args => iprop(⌜args = []⌝)) entry.P := by
  iintro ⟨#Hinv, #Hinner⟩; iapply (live_fn_spec_promotedCacheOuter_noDeps hwide env TermPost N func lockName caches entry innerFnName innerFn retLocal flagTmpLoc unitTmpLoc postStartBb unlockBb hwf hmem hbb6 hbb7 hbb8 hret_wf hu8_wf hunit_wf hLocalsValid hmax1 innerFnPtr hInnerPtr hInnerFrom hInnerWf hInnerLocalsValid hInnerConv hInnerRet hAbi hInnerArgs); isplitr; { iexact Hinv }; isplitr; { rw [hretTy, hP]; iapply (promotedZstConst_cacheCheckDerefProp env TermPost zstGlobName pointee hlay_pt) }; iexact Hinner

/-- Multi-cache `live_fn_spec` for `box_new_uninit::PromotedConst` inner `&()` initializer. -/
theorem live_fn_spec_promotedZstConst_inner
    {T : Type} [Target T] (hwide : Target.WidePtrWf T) {hlc : HasLC} {GF : BundledGFunctors} [InvGS_gen hlc GF] [BasicMemGS T GF] [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF] (env : GlobalEnv (BasicMem T)) (TermPost : TerminationInfo → IProp GF) (N : Namespace) (func : Function) (lockName zstGlobName : GlobalName)
    (caches : List (PromotedCacheEntry GF)) (entry : PromotedCacheEntry GF) (pointee : PointeeInfo) (rawTy : Ty) (retLocal flagTmpLoc unitTmpLoc : LocalName) (entryBb checkBb goBb storeRetBb doneRetBb cachedBb innerStartBb : BbName) (hlay_pt : pointee.layout = .Sized Size.ZERO Align.ONE) (hinh_pt : pointee.inhabited = true) (hraw : rawTy = cacheRawPtrTy) (hretTy : entry.retTy = .Ptr (.Ref .Immutable pointee)) (hInitRes : entry.InitRes = promotedZstConstInitRes env zstGlobName) (hP : entry.P = promotedZstConstPred env zstGlobName)
    (hwf : PromotedCacheInnerWf func entry.flagName entry.retBufName entry.retTy retLocal flagTmpLoc unitTmpLoc entryBb checkBb goBb storeRetBb doneRetBb cachedBb innerStartBb) (hmem : entry ∈ caches) (hret_wf : entry.retTy.Wf T env.prog) (hu8_wf : (Ty.Int cacheU8IntTy).Wf T env.prog) (hunit_wf : unitTy.Wf T env.prog) (hLocalsValid : func.localsValidSize T = true) (hmax1 : ¬ (Size.fromBytesConst 1 > Target.maxAtomicSize T))
    (hbb_inner : func.blocks.get innerStartBb = some ⟨
      [.Assign (.Deref (.Constant (.GlobalPointer { name := zstGlobName, offset := Size.ZERO }) rawTy) unitTy) (.Tuple [] unitTy),
       .Assign (.Local retLocal) (.AddrOf (.Deref (.Constant (.GlobalPointer { name := zstGlobName, offset := Size.ZERO }) rawTy) unitTy) (.Ref .Immutable pointee))],
      .Goto storeRetBb, .Regular⟩) :
    staticInitLockInv T N env lockName caches ⊢
      live_fn_spec env TermPost func (fun args => iprop(⌜args = []⌝ ∗ cacheEntryLockTok T env entry 0))
        (fun ret_val => iprop(entry.P ret_val ∗ ∃ fPub : Int, ⌜fPub = 1 ∨ fPub = 2⌝ ∗ cacheEntryLockTok T env entry fPub)) := by
  iintro ⟨#Hinv⟩; iapply (live_fn_spec_promotedCacheInner_fresh_noExtra hwide env TermPost N func lockName caches entry retLocal flagTmpLoc unitTmpLoc entryBb checkBb goBb storeRetBb doneRetBb cachedBb innerStartBb hwf hmem hret_wf hu8_wf hunit_wf hLocalsValid hmax1); isplitr; { iexact Hinv }; isplitr; { rw [hretTy, hP]; iapply (promotedZstConst_cacheCheckDerefProp env TermPost zstGlobName pointee hlay_pt) }; unfold livePromotedCacheInnerBody; imodintro
  iintro %tid %callers %caller_fr %fr_in %nb %ub %caller_ret_ptr %ret_ptr %up %rid %rsz %ral %exits ⟨%hff, %hfspa, %hfbb, %hfstmt, %hfex, %hflocs, %hrprov, %hrpos, %hral, %hrlay⟩ #Hinv' HinitRes _ Hret_pts Hk
  have hInitRes_ent : entry.InitRes ⊢@{IProp GF} promotedZstConstInitRes env zstGlobName := by rw [hInitRes]
  ihave HinitRes' := hInitRes_ent $$ HinitRes; ieval (unfold promotedZstConstInitRes) at HinitRes'; icases HinitRes' with ⟨%zstId, %zstPtr, %⟨hgetZ, hzprov, hinbZ, hnzZ⟩, Hzuninit, #Hzinb⟩
  ieval (unfold live_frame_ret_pts) at Hret_pts; icases Hret_pts with ⟨%rid', %rsz', %ral', %⟨_, hrprov', _, _, hrlay', _⟩, Hrtok, Hrlive_uninit⟩
  let blk0 : BasicBlock := ⟨[.Assign (.Deref (.Constant (.GlobalPointer { name := zstGlobName, offset := Size.ZERO }) rawTy) unitTy) (.Tuple [] unitTy), .Assign (.Local retLocal) (.AddrOf (.Deref (.Constant (.GlobalPointer { name := zstGlobName, offset := Size.ZERO }) rawTy) unitTy) (.Ref .Immutable pointee))], .Goto storeRetBb, .Regular⟩
  have hblk0 : fr_in.func.blocks.get fr_in.next_block = some blk0 := by rw [hff, hfbb]; exact hbb_inner
  have hne0 : (fr_in.next_stmt == blk0.statements.len) = false := by rw [hfstmt]; rfl
  have hst0 : blk0.statements.indexAtM fr_in.next_stmt = .ret (.Assign (.Deref (.Constant (.GlobalPointer { name := zstGlobName, offset := Size.ZERO }) rawTy) unitTy) (.Tuple [] unitTy)) := by rw [hfstmt]; rfl
  rw [show (callers ++ [caller_fr, fr_in] : SpecList (StackFrame (BasicMem T))) = (callers ++ [caller_fr]) ++ [fr_in] by simp]; iapply (live_wp_assign_zst_global_unit hwide env TermPost tid exits (callers ++ [caller_fr]) fr_in up blk0 zstGlobName rawTy zstPtr hblk0 hne0 hst0 hraw hgetZ hinbZ hunit_wf); inext; isplitl [Hzuninit]; { iexact Hzuninit }; iintro Hzpts; ihave #Hzpts_disc := (live_place_pts_zst_change_dfrac env (cachePlace zstPtr) (.own 1) .discard unitValue unitTy Align.ONE (unitTy_layout?_here T)).mp $$ Hzpts
  let fr1 : StackFrame (BasicMem T) := { fr_in with next_stmt := fr_in.next_stmt + 1 }
  have hne1 : (fr1.next_stmt == blk0.statements.len) = false := by change (fr_in.next_stmt + 1 == 2) = false; rw [hfstmt]; rfl
  have hst1 : blk0.statements.indexAtM fr1.next_stmt = .ret (.Assign (.Local retLocal) (.AddrOf (.Deref (.Constant (.GlobalPointer { name := zstGlobName, offset := Size.ZERO }) rawTy) unitTy) (.Ref .Immutable pointee))) := by change blk0.statements.indexAtM (fr_in.next_stmt + 1) = _; rw [hfstmt]; rfl
  have hfty_ret : fr1.func.locals.get retLocal = some (.Ptr (.Ref .Immutable pointee)) := by change fr_in.func.locals.get retLocal = _; rw [hff, ← hretTy]; exact hwf.hloc_ret
  have hloc_ret : fr1.locals.get retLocal = some ret_ptr := by change fr_in.locals.get retLocal = _; rw [hflocs]; simp [SpecMap.get, Std.ReflOrd.compare_self]
  have hwf_ref : (Ty.Ptr (.Ref .Immutable pointee)).Wf T env.prog := by rw [← hretTy]; exact hret_wf
  ihave Hrlive_uninit' := (show live_place_pts_uninit T env (cachePlace ret_ptr) (.own 1) entry.retTy ⊢@{IProp GF} live_place_pts_uninit T env { ptr := ret_ptr.widen none, aligned := true } (.own 1) (.Ptr (.Ref .Immutable pointee)) from by rw [hretTy]) $$ Hrlive_uninit; iapply (live_wp_assign_addrOf_zst_global_shr_uninit hwide env TermPost tid exits (callers ++ [caller_fr]) fr1 up blk0 retLocal zstGlobName rawTy pointee ret_ptr zstPtr hblk0 hne1 hst1 hfty_ret hloc_ret hraw hgetZ hinbZ hnzZ hlay_pt hinh_pt hwf_ref)
  inext; isplitl [Hrlive_uninit']; { iexact Hrlive_uninit' }; isplitr; { iexact Hzpts_disc }; isplitr; { iexact Hzinb }; iintro Hret_pts1; let fr2 : StackFrame (BasicMem T) := { fr1 with next_stmt := fr1.next_stmt + 1 }
  have heq2 : (fr2.next_stmt == blk0.statements.len) = true := by change (fr_in.next_stmt + 1 + 1 == 2) = true; rw [hfstmt]; rfl
  iapply (cfg_region_wp_goto env TermPost tid exits (callers ++ [caller_fr]) fr2 up blk0 storeRetBb hblk0 heq2 rfl); inext; let fr_sr : StackFrame (BasicMem T) := fr2.jumpToBlock storeRetBb
  have hrid_eq : rid' = rid := by have hp1 := hrprov'; rw [hrprov] at hp1; cases hp1; rfl
  have hsz_eq : rsz' = rsz := by have hl1 := hrlay'; rw [hrlay] at hl1; cases hl1; rfl
  have hal_eq : ral' = ral := by have hl1 := hrlay'; rw [hrlay] at hl1; cases hl1; rfl
  subst hrid_eq hsz_eq hal_eq
  have hplace_eq : ({ ptr := ret_ptr.widen none, aligned := true } : MrPlace) = cachePlace ret_ptr := by simp [cachePlace, ThinPointer.widen]
  ihave Hret_pts2 := (show live_place_pts T env { ptr := ret_ptr.widen none, aligned := true } (.own 1) (.Ptr (zstPtr.widen none)) (.Ptr (.Ref .Immutable pointee)) ⊢@{IProp GF} live_place_pts T env (cachePlace ret_ptr) (.own 1) (.Ptr (zstPtr.widen none)) entry.retTy from by rw [hplace_eq, ← hretTy]) $$ Hret_pts1
  iapply (cfg_region_wp_exit env TermPost tid exits storeRetBb { stack := (callers ++ [caller_fr]) ++ [fr_sr], state := .Enabled, unwind_payloads := up }); isplitr; { ipureintro; exact Thread.curBlock?_append_singleton (callers ++ [caller_fr]) fr_sr .Enabled up }; rw [show ((callers ++ [caller_fr]) ++ [fr_sr] : SpecList (StackFrame (BasicMem T))) = callers ++ [caller_fr, fr_sr] by simp]
  iapply Hk $$ %fr_sr %(.Ptr (zstPtr.widen none)); isplitr; { ipureintro; exact ⟨hff, hfspa, rfl, rfl, hfex, hflocs⟩ }; isplitl [Hrtok]; { iexact Hrtok }; isplitl [Hret_pts2]; { iexact Hret_pts2 }; isplitr; { rw [hP]; unfold promotedZstConstPred; iexists zstPtr; isplitr; { ipureintro; exact ⟨rfl, hgetZ, hinbZ, hnzZ⟩ }; isplitr; { iexact Hzpts_disc }; iexact Hzinb }; itrivial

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
    unfold Size.mulM Size.fromBytes; have hnn : ¬ ((Target.ptrSize T).bytes * 2 < 0) := Int.not_lt.mpr (Int.mul_nonneg (Int.natCast_nonneg _) (by omega)); simp only [hnn, ↓reduceIte, Option.unwrapM, Pure.pure]; congr 1
  unfold Ty.layout; rw [ite_eq_right (by intro h; cases h)]; change Specr.ITree.bind ((Target.ptrSize T).mulM 2) _ = _; rw [hmul2]; rfl

private theorem val_valid_rawPtr_of_bounds {T : Type} [Target T] {hlc : HasLC} {GF : BundledGFunctors} [InvGS_gen hlc GF] [BasicMemGS T GF]
    (env : GlobalEnv (BasicMem T)) (mk : PointerMetaKind) (thin_ptr : ThinPointer (BasicProvenance Unit)) (ptrMeta : Option (PointerMeta (BasicProvenance Unit))) (hmk : mk = .None ∨ mk = .ElementCount) (hmeta : ptrMetaValid T mk ptrMeta) (haddr : SpecInt.inBounds thin_ptr.addr .Unsigned (Target.ptrSize T) = true) :
    ⊢@{IProp GF} val_valid T env (Value.Ptr (thin_ptr.widen ptrMeta)) (.Ptr (.Raw mk)) := by
  unfold val_valid ptr_valid; isplitr; { ipureintro; exact haddr }; isplitr
  · rcases hmk with rfl | rfl
    · subst hmeta; ipureintro; trivial
    · rcases hmeta with ⟨_, rfl, hcnt⟩; ipureintro; exact hcnt
  dsimp only [PtrType.safePointee]; itrivial

private theorem val_valid_nonNull_of_bounds {T : Type} [Target T] {hlc : HasLC} {GF : BundledGFunctors} [InvGS_gen hlc GF] [BasicMemGS T GF]
    (env : GlobalEnv (BasicMem T)) (mk : PointerMetaKind) (thin_ptr : ThinPointer (BasicProvenance Unit)) (ptrMeta : Option (PointerMeta (BasicProvenance Unit))) (hmk : mk = .None ∨ mk = .ElementCount) (hmeta : ptrMetaValid T mk ptrMeta) (haddr : SpecInt.inBounds thin_ptr.addr .Unsigned (Target.ptrSize T) = true) (hnz : thin_ptr.addr ≠ 0) :
    ⊢@{IProp GF} val_valid T env (Value.Ptr (thin_ptr.widen ptrMeta)) (nonNullTy mk) := by
  unfold val_valid nonNullTy; dsimp only; isplitr; { exact val_valid_rawPtr_of_bounds env mk thin_ptr ptrMeta hmk hmeta haddr }; ipureintro; exact hnz

private theorem rawPtr_encode_decode_exists (T : Type) [Target T] (hwide : Target.WidePtrWf T) (prog : Program) (mk : PointerMetaKind)
    (thin_ptr : ThinPointer (BasicProvenance Unit)) (ptrMeta : Option (PointerMeta (BasicProvenance Unit))) (hwf_raw : (Ty.Ptr (.Raw mk)).Wf T prog) (hmk : mk = .None ∨ mk = .ElementCount) (hmeta : ptrMetaValid T mk ptrMeta) (haddr : SpecInt.inBounds thin_ptr.addr .Unsigned (Target.ptrSize T) = true) :
    ∃ (sz : Size) (bs : SpecList (AbstractByte (Memory.Provenance (BasicMem T)))),
      (Ty.Ptr (.Raw mk)).encode T (.Ptr (thin_ptr.widen ptrMeta)) = .ret bs ∧
      OptionT.run (@Ty.decode T _ (BasicProvenance Unit) instBEqProd (.Ptr (.Raw mk)) bs) = .ret (some (.Ptr (thin_ptr.widen ptrMeta))) ∧
      (Ty.Ptr (.Raw mk)).layout T = .ret (.Sized sz (Target.ptrAlign T)) := by
  rcases hmk with rfl | rfl
  · subst hmeta; obtain ⟨bs_u8, _, henc_raw, _⟩ := encodePtr_eq_ret T thin_ptr haddr; let bs : SpecList (AbstractByte (Memory.Provenance (BasicMem T))) := SpecList.mapWithIdx bs_u8 fun i b => AbstractByte.Init b (thin_ptr.provenance.map fun p => ⟨p, i⟩)
    have hlay : (Ty.Ptr (.Raw .None)).layout T = .ret (.Sized (Target.ptrSize T) (Target.ptrAlign T)) := by simp [Ty.layout]; rfl
    have henc1 : (Ty.Ptr (.Raw .None)).encode T (.Ptr (thin_ptr.widen none)) = .ret bs := by
      unfold Ty.encode; have hwp : (PtrType.Raw .None).asWidePair T = .ret none := rfl; simp only [hwp, ThinPointer.widen, Option.isNone_none, assertM, ↓reduceIte, pure_bind]; exact henc_raw
    have hdec_ptr : OptionT.run (@decodePtr T _ (BasicProvenance Unit) instBEqProd bs) = .ret (some thin_ptr) :=
      decodePtr_encodePtr_ret T thin_ptr bs ((runPanic_eq_ok_iff _ _).mpr henc_raw)
    have hdec1 : OptionT.run (@Ty.decode T _ (BasicProvenance Unit) instBEqProd (.Ptr (.Raw .None)) bs) = .ret (some (.Ptr (thin_ptr.widen none))) := by
      unfold Ty.decode; have hwp : (PtrType.Raw .None).asWidePair T = .ret none := rfl; simp only [OptionT.run_bind, hwp]; change OptionT.run (do let ptr ← @decodePtr T _ (BasicProvenance Unit) instBEqProd bs; return Value.Ptr (ptr.widen none)) = _; simp only [OptionT.run_bind, hdec_ptr, Pure.pure, Option.elimM]; rfl
    exact ⟨Target.ptrSize T, bs, henc1, hdec1, hlay⟩
  · rcases hmeta with ⟨cnt, rfl, hcnt⟩
    have hvv : ValueValid T prog (.Ptr (thin_ptr.widen (some (.ElementCount cnt)))) (.Ptr (.Raw .ElementCount)) := by unfold ValueValid; exact ⟨haddr, hcnt, trivial⟩
    obtain ⟨bs, henc1⟩ := ty_encode_exists T hwide prog (.Ptr (.Raw .ElementCount)) _ hwf_raw hvv; exact ⟨(Target.ptrSize T).mulNat 2, bs, henc1, Ty.decode_encode_roundtrip_ret prog (.Ptr (.Raw .ElementCount)) _ bs hwf_raw hvv (by rw [henc1]; rfl), rawPtrTy_elem_layout T⟩

/-- Transmute from `nonNullTy mk` (`NonNull<T>` or `NonNull<[T]>`) to `.Ptr (.Raw mk)`. -/
theorem live_wp_assign_transmute_nonNull_to_raw_uninit
    {T : Type} [Target T] {hlc : HasLC} {GF : BundledGFunctors} [InvGS_gen hlc GF] [BasicMemGS T GF] [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF] (hwide : Target.WidePtrWf T)
    (env : GlobalEnv (BasicMem T)) (TermPost : TerminationInfo → IProp GF) (tid : ThreadId) (exits : BbName → Thread (BasicMem T) → IProp GF) (callers : SpecList (StackFrame (BasicMem T))) (fr : StackFrame (BasicMem T)) (up : SpecList (ThinPointer (BasicProvenance Unit))) (blk : BasicBlock) (dst src : LocalName) (mk : PointerMetaKind) (dst_ty : Ty) (dst_ptr src_ptr thin_ptr : ThinPointer (BasicProvenance Unit))
    (ptrMeta : Option (PointerMeta (BasicProvenance Unit))) (dq_src : DFrac) (hdst_ty : dst_ty = .Ptr (.Raw mk)) (hmk : mk = .None ∨ mk = .ElementCount) (hmeta : ptrMetaValid T mk ptrMeta) (haddr : SpecInt.inBounds thin_ptr.addr .Unsigned (Target.ptrSize T) = true) (hblk : fr.func.blocks.get fr.next_block = some blk) (hne : (fr.next_stmt == blk.statements.len) = false)
    (hstmt : blk.statements.indexAtM fr.next_stmt = .ret (.Assign (.Local dst) (.UnOp (.Cast (.Transmute dst_ty)) (.Load (.Local src))))) (hfdst : fr.func.locals.get dst = some dst_ty) (hdst : fr.locals.get dst = some dst_ptr) (hfsrc : fr.func.locals.get src = some (nonNullTy mk)) (hsrc : fr.locals.get src = some src_ptr) (hwf_dst : dst_ty.Wf T env.prog) (hwf_src : (nonNullTy mk).Wf T env.prog) :
    let pVal : MrValue := .Ptr (thin_ptr.widen ptrMeta)
    ▷ (live_place_pts_uninit T env { ptr := dst_ptr.widen none, aligned := true } (.own 1) dst_ty ∗
      live_place_pts T env { ptr := src_ptr.widen none, aligned := true } dq_src pVal (nonNullTy mk) ∗
      (live_place_pts T env { ptr := dst_ptr.widen none, aligned := true } (.own 1) pVal dst_ty -∗
        live_place_pts T env { ptr := src_ptr.widen none, aligned := true } dq_src pVal (nonNullTy mk) -∗
        cfg_region_wp env TermPost tid exits { stack := callers ++ [{ fr with next_stmt := fr.next_stmt + 1 }], state := .Enabled, unwind_payloads := up })) ⊢
      cfg_region_wp env TermPost tid exits { stack := callers ++ [fr], state := .Enabled, unwind_payloads := up } := by
  intro pVal; subst hdst_ty; refine live_wp_assign_place_uninit env TermPost tid exits callers fr up blk (.Local dst) (.UnOp (.Cast (.Transmute (.Ptr (.Raw mk)))) (.Load (.Local src))) _ hblk hne hstmt ?_; iintro ⟨Hdst, Hsrc, Hk⟩; ihave Hpl := wpi_evalPlace_local_pure env TermPost tid callers fr up dst (.Ptr (.Raw mk)) dst_ptr hfdst hdst; iapply IrisITree.wpi_wand $$ Hpl; iintro %res %hres; subst hres; dsimp only; iclear Hpl
  have hno_src : (nonNullTy mk).hasNoSafePtrs = true := by simp [nonNullTy, Ty.hasNoSafePtrs, PtrType.safePointee]
  have hno_dst : (Ty.Ptr (.Raw mk)).hasNoSafePtrs = true := by simp [Ty.hasNoSafePtrs, PtrType.safePointee]
  let P0 : IProp GF := iprop(live_place_pts_uninit T env { ptr := dst_ptr.widen none, aligned := true } (.own 1) (.Ptr (.Raw mk)) ∗
    live_place_pts T env { ptr := src_ptr.widen none, aligned := true } dq_src pVal (nonNullTy mk) ∗
    (live_place_pts T env { ptr := dst_ptr.widen none, aligned := true } (.own 1) pVal (.Ptr (.Raw mk)) -∗
      live_place_pts T env { ptr := src_ptr.widen none, aligned := true } dq_src pVal (nonNullTy mk) -∗
      cfg_region_wp env TermPost tid exits { stack := callers ++ [{ fr with next_stmt := fr.next_stmt + 1 }], state := .Enabled, unwind_payloads := up }))
  iapply (iwp_evalValue_unOp_cast_transmute_noSafePtrs (threadWP env TermPost) NoErrPost tid { stack := callers ++ [fr], state := .Enabled, unwind_payloads := up } env (.Ptr (.Raw mk)) (.Load (.Local src)) hno_dst _ P0)
  · iintro ⟨Hdst, Hsrc, Hk⟩; ihave Hld := iwp_evalValue_load_local_noSafePtrs_live (threadWP env TermPost) NoErrPost tid { stack := callers ++ [fr], state := .Enabled, unwind_payloads := up } env fr src (nonNullTy mk) src_ptr dq_src pVal (Thread.curFrame_append_singleton callers fr .Enabled up) hfsrc hsrc hwf_src hno_src $$ Hsrc; iapply IrisITree.wpi_wand $$ Hld; iintro %res2 ⟨%hres2, Hsrc'⟩; subst hres2; dsimp only; obtain ⟨sz, bs, henc, hdec, hlay⟩ := rawPtr_encode_decode_exists T hwide env.prog mk thin_ptr ptrMeta hwf_dst hmk hmeta haddr
    have henc' : (nonNullTy mk).encode T pVal = .ret bs := by unfold nonNullTy Ty.encode; exact henc
    have hlay' : (nonNullTy mk).layout T = .ret (.Sized sz (Target.ptrAlign T)) := by unfold nonNullTy Ty.layout; exact hlay
    iexists (Target.ptrAlign T), (Target.ptrAlign T), sz, bs, pVal; isplitr; { ipureintro; exact ⟨hlay', hlay, henc', ty_decode_basicProv_to_mem _ _ _ hdec⟩ }; isplitr; { iapply (val_valid_rawPtr_of_bounds env mk thin_ptr ptrMeta hmk hmeta haddr) }; iintro _; isplitr; { ipureintro; exact ⟨rfl, hwide, hwf_dst⟩ }; isplitl [Hdst]; { iexact Hdst }; isplitr; { iapply (val_valid_rawPtr_of_bounds env mk thin_ptr ptrMeta hmk hmeta haddr) }; iintro Hdst'; iexists callers, fr; isplitr; { ipureintro; exact ⟨rfl, rfl⟩ }; iapply Hk $$ Hdst' Hsrc'
  · dsimp only [P0]; iframe Hdst Hsrc Hk

/-- Transmute from `.Ptr (.Raw mk)` (with non-zero `thin_ptr.addr`) to `nonNullTy mk`. -/
theorem live_wp_assign_transmute_raw_to_nonNull_uninit
    {T : Type} [Target T] {hlc : HasLC} {GF : BundledGFunctors} [InvGS_gen hlc GF] [BasicMemGS T GF] [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF] (hwide : Target.WidePtrWf T)
    (env : GlobalEnv (BasicMem T)) (TermPost : TerminationInfo → IProp GF) (tid : ThreadId) (exits : BbName → Thread (BasicMem T) → IProp GF) (callers : SpecList (StackFrame (BasicMem T))) (fr : StackFrame (BasicMem T)) (up : SpecList (ThinPointer (BasicProvenance Unit))) (blk : BasicBlock) (dst src : LocalName) (mk : PointerMetaKind) (dst_ty : Ty) (dst_ptr src_ptr thin_ptr : ThinPointer (BasicProvenance Unit))
    (ptrMeta : Option (PointerMeta (BasicProvenance Unit))) (dq_src : DFrac) (hdst_ty : dst_ty = nonNullTy mk) (hmk : mk = .None ∨ mk = .ElementCount) (hmeta : ptrMetaValid T mk ptrMeta) (haddr : SpecInt.inBounds thin_ptr.addr .Unsigned (Target.ptrSize T) = true) (hnz : thin_ptr.addr ≠ 0) (hblk : fr.func.blocks.get fr.next_block = some blk) (hne : (fr.next_stmt == blk.statements.len) = false)
    (hstmt : blk.statements.indexAtM fr.next_stmt = .ret (.Assign (.Local dst) (.UnOp (.Cast (.Transmute dst_ty)) (.Load (.Local src))))) (hfdst : fr.func.locals.get dst = some dst_ty) (hdst : fr.locals.get dst = some dst_ptr) (hfsrc : fr.func.locals.get src = some (.Ptr (.Raw mk))) (hsrc : fr.locals.get src = some src_ptr) (hwf_dst : dst_ty.Wf T env.prog) (hwf_src : (Ty.Ptr (.Raw mk)).Wf T env.prog) :
    let pVal : MrValue := .Ptr (thin_ptr.widen ptrMeta)
    ▷ (live_place_pts_uninit T env { ptr := dst_ptr.widen none, aligned := true } (.own 1) dst_ty ∗
      live_place_pts T env { ptr := src_ptr.widen none, aligned := true } dq_src pVal (.Ptr (.Raw mk)) ∗
      (live_place_pts T env { ptr := dst_ptr.widen none, aligned := true } (.own 1) pVal dst_ty -∗
        live_place_pts T env { ptr := src_ptr.widen none, aligned := true } dq_src pVal (.Ptr (.Raw mk)) -∗
        cfg_region_wp env TermPost tid exits { stack := callers ++ [{ fr with next_stmt := fr.next_stmt + 1 }], state := .Enabled, unwind_payloads := up })) ⊢
      cfg_region_wp env TermPost tid exits { stack := callers ++ [fr], state := .Enabled, unwind_payloads := up } := by
  intro pVal; subst hdst_ty; refine live_wp_assign_place_uninit env TermPost tid exits callers fr up blk (.Local dst) (.UnOp (.Cast (.Transmute (nonNullTy mk))) (.Load (.Local src))) _ hblk hne hstmt ?_; iintro ⟨Hdst, Hsrc, Hk⟩; ihave Hpl := wpi_evalPlace_local_pure env TermPost tid callers fr up dst (nonNullTy mk) dst_ptr hfdst hdst; iapply IrisITree.wpi_wand $$ Hpl; iintro %res %hres; subst hres; dsimp only; iclear Hpl
  have hno_src : (Ty.Ptr (.Raw mk)).hasNoSafePtrs = true := by simp [Ty.hasNoSafePtrs, PtrType.safePointee]
  have hno_dst : (nonNullTy mk).hasNoSafePtrs = true := by simp [nonNullTy, Ty.hasNoSafePtrs, PtrType.safePointee]
  have hnz_b : ((thin_ptr.widen ptrMeta).thin_pointer.addr == 0) = false := by simp [ThinPointer.widen, hnz]
  let P0 : IProp GF := iprop(live_place_pts_uninit T env { ptr := dst_ptr.widen none, aligned := true } (.own 1) (nonNullTy mk) ∗
    live_place_pts T env { ptr := src_ptr.widen none, aligned := true } dq_src pVal (.Ptr (.Raw mk)) ∗
    (live_place_pts T env { ptr := dst_ptr.widen none, aligned := true } (.own 1) pVal (nonNullTy mk) -∗
      live_place_pts T env { ptr := src_ptr.widen none, aligned := true } dq_src pVal (.Ptr (.Raw mk)) -∗
      cfg_region_wp env TermPost tid exits { stack := callers ++ [{ fr with next_stmt := fr.next_stmt + 1 }], state := .Enabled, unwind_payloads := up }))
  iapply (iwp_evalValue_unOp_cast_transmute_noSafePtrs (threadWP env TermPost) NoErrPost tid { stack := callers ++ [fr], state := .Enabled, unwind_payloads := up } env (nonNullTy mk) (.Load (.Local src)) hno_dst _ P0)
  · iintro ⟨Hdst, Hsrc, Hk⟩; ihave Hld := iwp_evalValue_load_local_noSafePtrs_live (threadWP env TermPost) NoErrPost tid { stack := callers ++ [fr], state := .Enabled, unwind_payloads := up } env fr src (.Ptr (.Raw mk)) src_ptr dq_src pVal (Thread.curFrame_append_singleton callers fr .Enabled up) hfsrc hsrc hwf_src hno_src $$ Hsrc; iapply IrisITree.wpi_wand $$ Hld; iintro %res2 ⟨%hres2, Hsrc'⟩; subst hres2; dsimp only; obtain ⟨sz, bs, henc, hdec_raw, hlay⟩ := rawPtr_encode_decode_exists T hwide env.prog mk thin_ptr ptrMeta hwf_src hmk hmeta haddr
    have hdec_nn : OptionT.run (@Ty.decode T _ (BasicProvenance Unit) instBEqProd (nonNullTy mk) bs) = .ret (some pVal) := by
      unfold nonNullTy Ty.decode; rw [OptionT.run_bind, hdec_raw]; dsimp only [pVal]; simp only [Option.elimM, Option.elim, Bind.bind, Specr.ITree.bind, OptionT.run, OptionT.mk, OptionT.pure, Pure.pure, Specr.ITree.pure, hnz_b, Bool.false_eq_true, ↓reduceIte]
    iexists (Target.ptrAlign T), (Target.ptrAlign T), sz, bs, pVal; isplitr; { ipureintro; exact ⟨hlay, hlay, henc, ty_decode_basicProv_to_mem _ _ _ hdec_nn⟩ }; isplitr; { iapply (val_valid_nonNull_of_bounds env mk thin_ptr ptrMeta hmk hmeta haddr hnz) }; iintro _; isplitr; { ipureintro; exact ⟨rfl, hwide, hwf_dst⟩ }; isplitl [Hdst]; { iexact Hdst }; isplitr; { iapply (val_valid_nonNull_of_bounds env mk thin_ptr ptrMeta hmk hmeta haddr hnz) }; iintro Hdst'; iexists callers, fr; isplitr; { ipureintro; exact ⟨rfl, rfl⟩ }; iapply Hk $$ Hdst' Hsrc'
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
private theorem rawPtrTy_layout?_elem (T : Type) [Target T] : (Ty.Ptr (.Raw .ElementCount)).layout? T = some (.Sized ((Target.ptrSize T).mulNat 2) (Target.ptrAlign T)) := by unfold Ty.layout?; rw [ite_eq_right (by intro h; cases h)]
private theorem nonNullTy_layout?_none (T : Type) [Target T] : (nonNullTy .None).layout? T = some (.Sized (Target.ptrSize T) (Target.ptrAlign T)) := rfl
private theorem nonNullTy_layout?_elem (T : Type) [Target T] : (nonNullTy .ElementCount).layout? T = some (.Sized ((Target.ptrSize T).mulNat 2) (Target.ptrAlign T)) := by unfold nonNullTy Ty.layout?; exact rawPtrTy_layout?_elem T

private theorem ord_then_eq_loc (o : Ordering) : o.then .eq = o := by cases o <;> rfl

private instance : Std.OrientedOrd LocalName where
  eq_swap {a b} := by cases a with | mk ar => cases b with | mk br =>
    change (compare ar br).then .eq = ((compare br ar).then .eq).swap
    rw [ord_then_eq_loc, ord_then_eq_loc]; exact Std.OrientedOrd.eq_swap

private instance : Std.TransOrd LocalName where
  isLE_trans {a b c} hab hbc := by
    cases a with | mk ar => cases b with | mk br => cases c with | mk cr =>
    change Ordering.isLE ((compare ar br).then .eq) = true at hab; change Ordering.isLE ((compare br cr).then .eq) = true at hbc; change Ordering.isLE ((compare ar cr).then .eq) = true; rw [ord_then_eq_loc] at hab hbc ⊢; exact Std.TransCmp.isLE_trans (cmp := compare) hab hbc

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
    (m : SpecMap K V) (k : K) (v : V) (hs : specMapSorted m) (hget : m.get k = some v) : (m.remove k).1 = some v ∧ specMapSorted (m.remove k).2 ∧ m.entries.Perm ((k, v) :: (m.remove k).2.entries) := by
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
        · have h2 : compare ek _ = .lt := beq_iff_eq.mp (hhead _ h1); rw [heq] at h2; have hsw := Std.OrientedOrd.eq_swap (a := k) (b := ek); rw [hcmp] at hsw; rw [h2] at hsw; cases hsw
    | eq => have heq := Std.LawfulEqOrd.eq_of_compare hcmp; subst heq; simp only [SpecMap.get, List.find?, Std.ReflOrd.compare_self, beq_self_eq_true] at hget
            injection hget with hp; subst hp; exact ⟨rfl, htl, List.Perm.refl _⟩
    | gt =>
      have hne : (compare ek k == .eq) = false := by have hsw := Std.OrientedOrd.eq_swap (a := ek) (b := k); rw [hcmp] at hsw; simp [hsw]
      obtain ⟨h1, _, h3⟩ := ih htl (by simpa [SpecMap.get, List.find?, hne] using hget); refine ⟨h1, ?_, (List.Perm.cons (ek, ev) h3).trans (List.Perm.swap (k, v) (ek, ev) _)⟩; have hsr := specMapSorted_remove (SpecMap.mk ((ek, ev) :: tl)) k hs; rw [sm_remove_cons, hcmp] at hsr; exact hsr

/-- Generic `StorageLive loc` step preserving `List.Perm` and `specMapSorted`. -/
private theorem step_storageLive_perm {T : Type} [Target T] {hlc : HasLC} {GF : BundledGFunctors} [InvGS_gen hlc GF]
    [BasicMemGS T GF] [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF] (env : GlobalEnv (BasicMem T)) (TermPost : TerminationInfo → IProp GF) (tid : ThreadId) (exits : BbName → Thread (BasicMem T) → IProp GF) (callers : SpecList (StackFrame (BasicMem T))) (fr : StackFrame (BasicMem T)) (up : SpecList (ThinPointer (BasicProvenance Unit)))
    (blk : BasicBlock) (loc : LocalName) (ty : Ty) (size : Size) (align : Align) (live : List (LocalName × ThinPointer (BasicProvenance Unit))) (hblk : fr.func.blocks.get fr.next_block = some blk) (hne : (fr.next_stmt == blk.statements.len) = false) (hstmt : blk.statements.indexAtM fr.next_stmt = .ret (.StorageLive loc)) (hfty : fr.func.locals.get loc = some ty) (hlay : ty.layout? T = some (.Sized size align)) (hsz : Target.validSize T size = true) (hsorted : specMapSorted fr.locals) (hperm : List.Perm fr.locals.entries live) (hnotmem : ∀ p, (loc, p) ∉ live) :
    iprop(▷ (∀ ptr id (locals' : SpecMap LocalName (ThinPointer (BasicProvenance Unit))),
        ⌜ptr.provenance = some (id, ()) ∧ ptr.addr > 0 ∧ align.isAligned ptr.addr = true ∧ SpecInt.inBounds (ptr.addr + size.bytes) .Unsigned (Target.ptrSize T) = true⌝ -∗
        ⌜specMapSorted locals' ∧ List.Perm locals'.entries ((loc, ptr) :: live)⌝ -∗
        stackSlotTok T id .Stack ptr.addr size align -∗ live_place_pts_uninit T env { ptr := ptr.widen none, aligned := true } (.own 1) ty -∗
        cfg_region_wp env TermPost tid exits { stack := callers ++ [{ fr with locals := locals', next_stmt := fr.next_stmt + 1 }], state := .Enabled, unwind_payloads := up })) ⊢@{IProp GF}
      cfg_region_wp env TermPost tid exits { stack := callers ++ [fr], state := .Enabled, unwind_payloads := up } := by
  have hnone : fr.locals.get loc = none := sm_get_none_of_perm_not_mem hperm hnotmem; iintro Hcont; iapply (live_wp_storageLive_fresh env TermPost tid exits callers fr up blk loc ty size align hblk hne hstmt hfty hlay hnone hsz); inext; iintro %id %addr %⟨hgt, hal, hinb⟩ Htok Hun; let ptr : ThinPointer (BasicProvenance Unit) := { addr := addr, provenance := some (id, ()) }; iapply Hcont $$ %ptr %id %(fr.locals.insertOnly loc ptr) [] [] Htok Hun
  · ipureintro; exact ⟨rfl, hgt, hal, hinb⟩
  · ipureintro; exact ⟨specMapSorted_insertOnly fr.locals loc ptr hsorted, (specMap_perm_insertOnly_of_get_none fr.locals loc ptr hnone).trans (List.Perm.cons (loc, ptr) hperm)⟩

/-- Generic `StorageDead loc` step preserving `List.Perm` and `specMapSorted`. -/
private theorem step_storageDead_perm {T : Type} [Target T] {hlc : HasLC} {GF : BundledGFunctors} [InvGS_gen hlc GF]
    [BasicMemGS T GF] [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF] (env : GlobalEnv (BasicMem T)) (TermPost : TerminationInfo → IProp GF) (tid : ThreadId) (exits : BbName → Thread (BasicMem T) → IProp GF) (callers : SpecList (StackFrame (BasicMem T))) (fr : StackFrame (BasicMem T)) (up : SpecList (ThinPointer (BasicProvenance Unit)))
    (blk : BasicBlock) (loc : LocalName) (ptr : ThinPointer (BasicProvenance Unit)) (ty : Ty) (id : AllocId) (sz : Size) (al : Align) (live rest : List (LocalName × ThinPointer (BasicProvenance Unit))) (hblk : fr.func.blocks.get fr.next_block = some blk) (hne : (fr.next_stmt == blk.statements.len) = false) (hstmt : blk.statements.indexAtM fr.next_stmt = .ret (.StorageDead loc)) (hfty : fr.func.locals.get loc = some ty) (hlay : ty.layout? T = some (.Sized sz al)) (hprov : ptr.provenance = some (id, ())) (hsorted : specMapSorted fr.locals) (hperm : List.Perm fr.locals.entries live) (hperm_live : List.Perm live ((loc, ptr) :: rest)) :
    iprop(▷ (stackSlotTok T id .Stack ptr.addr sz al ∗ live_place_pts_uninit T env { ptr := ptr.widen none, aligned := true } (.own 1) ty ∗
        (∀ (locals' : SpecMap LocalName (ThinPointer (BasicProvenance Unit))), ⌜specMapSorted locals' ∧ List.Perm locals'.entries rest⌝ -∗
         cfg_region_wp env TermPost tid exits { stack := callers ++ [{ fr with locals := locals', next_stmt := fr.next_stmt + 1 }], state := .Enabled, unwind_payloads := up }))) ⊢@{IProp GF}
      cfg_region_wp env TermPost tid exits { stack := callers ++ [fr], state := .Enabled, unwind_payloads := up } := by
  have hget : fr.locals.get loc = some ptr := sm_get_of_perm_sorted hsorted hperm (hperm_live.mem_iff.mpr (List.mem_cons_self ..)); obtain ⟨hrem1, hsorted', hperm_rem⟩ := sm_remove_perm_of_sorted fr.locals loc ptr hsorted hget; let locals' := (fr.locals.remove loc).2; iintro ⟨Htok, Hun, Hk⟩; iapply (live_wp_storageDead_slot_res env TermPost tid exits callers fr up blk loc ptr locals' hblk hne hstmt (Prod.ext hrem1 rfl)); inext; isplitl [Htok Hun]
  · iapply (live_local_slot_res_of_uninit env fr.func loc ptr id sz al ty hfty hlay hprov); iframe Htok Hun
  · iapply Hk $$ %locals'; ipureintro; exact ⟨hsorted', ((hperm_rem.symm.trans hperm).trans hperm_live).cons_inv⟩

private theorem enter_fn_spec {T : Type} [Target T] {hlc : HasLC} {GF : BundledGFunctors} [InvGS_gen hlc GF]
    [BasicMemGS T GF] [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF] (env : GlobalEnv (BasicMem T)) (TermPost : TerminationInfo → IProp GF) (func : Function) (Pre : SpecList (MrValue × Ty) → IProp GF) (Post : MrValue → IProp GF)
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
  unfold live_fn_spec; imodintro; iintro %tid %callers %caller_fr %nb %ub %caller_ret_ptr %st %up; iapply live_fn_wp_enter_cfg; exact Henter tid callers caller_fr nb ub caller_ret_ptr up

private theorem enter_fn_spec_ctx {T : Type} [Target T] {hlc : HasLC} {GF : BundledGFunctors} [InvGS_gen hlc GF]
    [BasicMemGS T GF] [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF] (env : GlobalEnv (BasicMem T)) (TermPost : TerminationInfo → IProp GF) (func : Function) (Pre : SpecList (MrValue × Ty) → IProp GF) (Post : MrValue → IProp GF) (Δ : IProp GF) [Persistent Δ]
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
    iapply enter_fn_spec; intro tid callers caller_fr nb ub caller_ret_ptr up fr_locals ret_ptr arg_ptrs args callee_ret_ty hret hperm hlen1 hlen2 hsorted; iintro ⟨⟨HΔ', Hpre⟩, Hret, Hargs, HdstU, Hcont⟩; iapply (Henter tid callers caller_fr nb ub caller_ret_ptr up fr_locals ret_ptr arg_ptrs args callee_ret_ty hret hperm hlen1 hlen2 hsorted); iframe HΔ' Hpre Hret Hargs HdstU Hcont
  ihave #H := hbase; unfold live_fn_spec live_fn_wp; imodintro; iintro %tid %callers %caller_fr %nb %ub %caller_ret_ptr %st %up %callee_fr %ret_ptr %arg_ptrs %args %callee_ret_ty Hmeta Hpre Hret Hargs HdstU Hcont; iapply H $$ Hmeta [Hpre] Hret Hargs HdstU Hcont; isplitr; { iexact HΔ }; iexact Hpre

/-- `core::ub_checks::check_language_ub::runtime` (`arc mono #152`, `bbs=6`): always returns `.Bool false`. -/
theorem live_fn_spec_checkLanguageUb_false
    {T : Type} [Target T] {hlc : HasLC} {GF : BundledGFunctors} [InvGS_gen hlc GF] [BasicMemGS T GF] [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF] (hwide : Target.WidePtrWf T) (env : GlobalEnv (BasicMem T)) (TermPost : TerminationInfo → IProp GF) (func : Function) (ret t1 : LocalName) (b0 b1 b2 b3 b4 b5 : BbName)
    (hwf : func.Wf T env.prog) (hargs : func.args = []) (hret : func.ret = ret) (hstart : func.start = b0) (hdist10 : t1 ≠ ret) (hfret : func.locals.get ret = some .Bool) (hft1 : func.locals.get t1 = some .Bool) (hbb0 : func.blocks.get b0 = some ⟨[], .Goto b1, .Regular⟩)
    (hbb1 : func.blocks.get b1 = some ⟨[.StorageLive t1, .Assign (.Local t1) (.Constant (.Bool true) .Bool)],
      .Switch (.UnOp (.Cast (.Transmute (.Int u8IntTy))) (.Load (.Local t1))) ⟨[(0, b3)]⟩ b2, .Regular⟩)
    (hbb2 : func.blocks.get b2 = some ⟨[], .Goto b4, .Regular⟩) (hbb4 : func.blocks.get b4 = some ⟨[.Assign (.Local ret) (.Constant (.Bool false) .Bool)], .Goto b5, .Regular⟩) (hbb5 : func.blocks.get b5 = some ⟨[.StorageDead t1], .Return, .Regular⟩) :
    ⊢ live_fn_spec env TermPost func (fun args => iprop(⌜args = []⌝)) (fun ret_val => iprop(⌜ret_val = .Bool false⌝)) := by
  iapply enter_fn_spec; intro tid callers caller_fr nb ub caller_ret_ptr up fr_locals ret_ptr arg_ptrs args callee_ret_ty hret_ty hperm hlen1 hlen2 hsorted callee_fr; rw [hret, hfret] at hret_ty; cases hret_ty; iintro ⟨%hargs_eq, Hret_fr, _, HdstU, Hcont⟩; subst hargs_eq
  rcases arg_ptrs with _ | ⟨_, _⟩ <;> simp at hlen2
  have hwf_b : Ty.Wf T env.prog .Bool := (Function.wf_locals_get hwf hfret).1; have hlay_b : Ty.layout? T .Bool = some (.Sized (Size.fromBytesConst 1) Align.ONE) := rfl; have hsz_b : Target.validSize T (Size.fromBytesConst 1) = true := ty_wf_layout_sized_validSize T env.prog .Bool _ _ hwf_b hlay_b; icases live_frame_ret_pts_unpack env callee_fr ret_ptr .Bool (Size.fromBytesConst 1) Align.ONE hlay_b $$ Hret_fr with ⟨%id0, %⟨_, hprov0, _, _⟩, Htok0, Hun0⟩
  have hperm0 : List.Perm fr_locals.entries [(ret, ret_ptr)] := by simpa [hret, hargs] using hperm
  dsimp only [callee_fr]; rw [hstart]
  iapply live_wp_goto <;> (first | exact hbb0 | rfl | skip); inext; dsimp only [StackFrame.jumpToBlock]
  iapply (step_storageLive_perm env TermPost _ _ _ _ up _ t1 .Bool (Size.fromBytesConst 1) Align.ONE [(ret, ret_ptr)]) <;> (first | exact hbb1 | rfl | exact hft1 | exact hlay_b | exact hsz_b | exact hsorted | exact hperm0 | (intro _ hm; simp [hdist10] at hm) | skip)
  inext; iintro %p1 %id1 %locs1 %⟨hprov1, _, _, _⟩ %⟨hsorted1, hperm1⟩ Htok1 Hun1; dsimp only
  iapply (live_wp_assign_const_bool_uninit hwide env TermPost _ _ _ _ up _ t1 true p1) <;> (first | exact hbb1 | rfl | exact hft1 | exact sm_get_of_perm_sorted hsorted1 hperm1 (by simp) | exact hwf_b | skip)
  inext; isplitl [Hun1]; { iexact Hun1 }; iintro Hp1; dsimp only
  iapply (live_wp_switch_bool_transmute env TermPost _ _ _ _ up _ t1 ⟨[(0, b3)]⟩ b2 b2 b3 p1 (.own 1) true) <;> (first | exact hbb1 | rfl | exact hft1 | exact sm_get_of_perm_sorted hsorted1 hperm1 (by simp) | exact hwf_b | skip)
  inext; isplitl [Hp1]; { iexact Hp1 }; isplit
  · iintro _ Hp1; dsimp only [StackFrame.jumpToBlock]
    iapply live_wp_goto <;> (first | exact hbb2 | rfl | skip); inext; dsimp only [StackFrame.jumpToBlock]
    iapply (live_wp_assign_const_bool_uninit hwide env TermPost _ _ _ _ up _ ret false ret_ptr) <;> (first | exact hbb4 | rfl | exact hfret | exact sm_get_of_perm_sorted hsorted1 hperm1 (by simp) | exact hwf_b | skip)
    inext; isplitl [Hun0]; { iexact Hun0 }; iintro Hp0; dsimp only; iapply live_wp_goto <;> (first | exact hbb4 | rfl | skip); inext; dsimp only [StackFrame.jumpToBlock]
    iapply (step_storageDead_perm env TermPost _ _ _ _ up _ t1 p1 .Bool id1 (Size.fromBytesConst 1) Align.ONE [(t1, p1), (ret, ret_ptr)] [(ret, ret_ptr)]) <;> (first | exact hbb5 | rfl | exact hft1 | exact hlay_b | exact hprov1 | exact hsorted1 | exact hperm1 | exact List.Perm.refl _ | skip)
    inext; isplitl [Htok1]; { iexact Htok1 }; isplitl [Hp1]; { iapply (live_place_pts_to_uninit env _ (.own 1) (.Bool true) .Bool) $$ Hp1 }; iintro %locs2 %⟨hsorted2, hperm2⟩
    iapply (live_wp_return_fn_live hwide env TermPost _ _ caller_fr _ callers up _ _ _ caller_ret_ptr ret_ptr .Bool (.Bool false) id0 (Size.fromBytesConst 1) Align.ONE [] (fun ret_val => iprop(⌜ret_val = .Bool false⌝))) <;> (first | exact hbb5 | rfl | (rw [hret]; exact hfret) | (rw [hret]; exact sm_get_of_perm_sorted hsorted2 hperm2 (by simp)) | (rw [hret]; exact hperm2) | exact hprov0 | exact hlay_b | exact hwf_b | (simp [Ty.hasNoSafePtrs]; done) | skip)
    iframe Htok0 Hp0 HdstU Hcont; isplitr; { simp only [listSep]; iempintro }; ipureintro; rfl
  · iintro %hfalse _; cases hfalse

private theorem enter_1arg_fn_spec_ctx {T : Type} [Target T] {hlc : HasLC} {GF : BundledGFunctors} [InvGS_gen hlc GF]
    [BasicMemGS T GF] [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF] (env : GlobalEnv (BasicMem T)) (TermPost : TerminationInfo → IProp GF) (func : Function) (ret a0 : LocalName) (b0 : BbName) (a0Ty retTy : Ty) (asz rsz : Size) (aal ral : Align)
    (inVal : MrValue) (Pre : SpecList (MrValue × Ty) → IProp GF) (Post : MrValue → IProp GF) (Δ Extra : IProp GF) [Persistent Δ] (hargs : func.args = [a0]) (hret : func.ret = ret) (hstart : func.start = b0) (hfret : func.locals.get ret = some retTy) (hfa0 : func.locals.get a0 = some a0Ty) (hlay_a : a0Ty.layout? T = some (.Sized asz aal)) (hlay_r : retTy.layout? T = some (.Sized rsz ral)) (Hpre_link : ∀ args, Pre args ⊢ ⌜args = [(inVal, a0Ty)]⌝ ∗ Extra)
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
  iapply enter_fn_spec_ctx; intro tid callers caller_fr nb ub caller_ret_ptr up fr_locals ret_ptr arg_ptrs args callee_ret_ty hret_ty hperm hlen1 hlen2 hsorted callee_fr; rw [hret, hfret] at hret_ty; cases hret_ty; iintro ⟨#HΔ, Hpre, Hret_fr, Hargs_fr, HdstU, Hcont⟩; icases (Hpre_link args) $$ Hpre with ⟨%hargs_eq, Hext⟩; subst hargs_eq
  rcases arg_ptrs with _ | ⟨p0, _ | _⟩
  · cases hlen2
  · icases live_frame_ret_pts_unpack env callee_fr ret_ptr retTy rsz ral hlay_r $$ Hret_fr with ⟨%id_ret, %⟨_, hprov_ret, _, _⟩, Htok_ret, Hun_ret⟩
    icases live_frame_args_pts_cons env callee_fr func.args a0 [] hargs p0 [] (inVal, a0Ty) [] $$ Hargs_fr with ⟨Harg0, _⟩; icases live_frame_arg_pts_unpack env callee_fr a0 p0 inVal a0Ty a0Ty asz aal hfa0 hlay_a $$ Harg0 with ⟨%id0, %⟨_, _, hprov0, _, _, _⟩, Htok0, Hp0⟩; dsimp only [callee_fr]; rw [hstart]; iapply (Henter tid callers caller_fr nb ub caller_ret_ptr up fr_locals ret_ptr p0 id_ret id0 hprov_ret hprov0 hsorted (by simpa [hret, hargs] using hperm)); iframe HΔ Hext Htok_ret Hun_ret Htok0 Hp0 HdstU Hcont
  · simp only [List.length_cons, List.length_nil] at hlen2; omega

private theorem step_dead_uninit {T : Type} [Target T] {hlc : HasLC} {GF : BundledGFunctors} [InvGS_gen hlc GF]
    [BasicMemGS T GF] [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF] (env : GlobalEnv (BasicMem T)) (TermPost : TerminationInfo → IProp GF) (tid : ThreadId) (callers : SpecList (StackFrame (BasicMem T))) (func : Function) (locs : SpecMap LocalName (ThinPointer (BasicProvenance Unit)))
    (spa : StackPopAction (BasicProvenance Unit)) (up : SpecList (ThinPointer (BasicProvenance Unit))) (tmp : LocalName) (ptmp : ThinPointer (BasicProvenance Unit)) (tmpTy : Ty) (idtmp : AllocId) (tsz : Size) (tal : Align) (b_cur : BbName) (next_stmt : Int) (rest : List (LocalName × ThinPointer (BasicProvenance Unit))) (blk : BasicBlock) (hbb : func.blocks.get b_cur = some blk) (hne : (next_stmt == blk.statements.len) = false)
    (hstmt : blk.statements.indexAtM next_stmt = .ret (.StorageDead tmp)) (hftmp : func.locals.get tmp = some tmpTy) (hlay : tmpTy.layout? T = some (.Sized tsz tal)) (hprov : ptmp.provenance = some (idtmp, ())) (hsorted : specMapSorted locs) (hperm : List.Perm locs.entries ((tmp, ptmp) :: rest)) :
    stackSlotTok T idtmp .Stack ptmp.addr tsz tal ∗ live_place_pts_uninit T env { ptr := ptmp.widen none, aligned := true } (.own 1) tmpTy ∗
    (∀ locs', ⌜specMapSorted locs' ∧ List.Perm locs'.entries rest⌝ -∗
      cfg_region_wp env TermPost tid (fun _ _ => iprop(False)) { stack := callers ++ [⟨func, locs', spa, b_cur, next_stmt + 1, ()⟩], state := .Enabled, unwind_payloads := up }) ⊢
      cfg_region_wp env TermPost tid (fun _ _ => iprop(False)) { stack := callers ++ [⟨func, locs, spa, b_cur, next_stmt, ()⟩], state := .Enabled, unwind_payloads := up } := by
  iintro ⟨Htok, Hunt, Hk⟩
  iapply (step_storageDead_perm env TermPost _ _ _ _ up _ tmp ptmp tmpTy idtmp tsz tal ((tmp, ptmp) :: rest) rest) <;> (first | exact hbb | rfl | exact hne | exact hstmt | exact hftmp | exact hlay | exact hprov | exact hsorted | exact hperm | exact List.Perm.refl _ | skip)
  inext; isplitl [Htok]; { iexact Htok }; isplitl [Hunt]; { iexact Hunt }; iintro %locs' %hp; iapply Hk; ipureintro; exact hp

private theorem step_dead_pts {T : Type} [Target T] {hlc : HasLC} {GF : BundledGFunctors} [InvGS_gen hlc GF]
    [BasicMemGS T GF] [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF] (env : GlobalEnv (BasicMem T)) (TermPost : TerminationInfo → IProp GF) (tid : ThreadId) (callers : SpecList (StackFrame (BasicMem T))) (func : Function) (locs : SpecMap LocalName (ThinPointer (BasicProvenance Unit)))
    (spa : StackPopAction (BasicProvenance Unit)) (up : SpecList (ThinPointer (BasicProvenance Unit))) (tmp : LocalName) (ptmp : ThinPointer (BasicProvenance Unit)) (tmpTy : Ty) (v : MrValue) (idtmp : AllocId) (tsz : Size) (tal : Align) (b_cur : BbName) (next_stmt : Int) (rest : List (LocalName × ThinPointer (BasicProvenance Unit))) (blk : BasicBlock) (hbb : func.blocks.get b_cur = some blk) (hne : (next_stmt == blk.statements.len) = false)
    (hstmt : blk.statements.indexAtM next_stmt = .ret (.StorageDead tmp)) (hftmp : func.locals.get tmp = some tmpTy) (hlay : tmpTy.layout? T = some (.Sized tsz tal)) (hprov : ptmp.provenance = some (idtmp, ())) (hsorted : specMapSorted locs) (hperm : List.Perm locs.entries ((tmp, ptmp) :: rest)) :
    stackSlotTok T idtmp .Stack ptmp.addr tsz tal ∗ live_place_pts T env { ptr := ptmp.widen none, aligned := true } (.own 1) v tmpTy ∗
    (∀ locs', ⌜specMapSorted locs' ∧ List.Perm locs'.entries rest⌝ -∗
      cfg_region_wp env TermPost tid (fun _ _ => iprop(False)) { stack := callers ++ [⟨func, locs', spa, b_cur, next_stmt + 1, ()⟩], state := .Enabled, unwind_payloads := up }) ⊢
      cfg_region_wp env TermPost tid (fun _ _ => iprop(False)) { stack := callers ++ [⟨func, locs, spa, b_cur, next_stmt, ()⟩], state := .Enabled, unwind_payloads := up } := by
  iintro ⟨Htok, Hpt, Hk⟩; ihave Hunt := (live_place_pts_to_uninit env _ (.own 1) v tmpTy) $$ Hpt; iapply (step_dead_uninit env TermPost tid callers func locs spa up tmp ptmp tmpTy idtmp tsz tal b_cur next_stmt rest blk hbb hne hstmt hftmp hlay hprov hsorted hperm); iframe Htok Hunt Hk

private theorem step_ret_1arg {T : Type} [Target T] {hlc : HasLC} {GF : BundledGFunctors} [InvGS_gen hlc GF]
    [BasicMemGS T GF] [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF] (hwide : Target.WidePtrWf T) (env : GlobalEnv (BasicMem T)) (TermPost : TerminationInfo → IProp GF) (tid : ThreadId) (caller_fr : StackFrame (BasicMem T)) (func : Function) (callers : SpecList (StackFrame (BasicMem T)))
    (up : SpecList (ThinPointer (BasicProvenance Unit))) (ret a0 : LocalName) (ret_ptr p0 caller_ret_ptr : ThinPointer (BasicProvenance Unit)) (nb : BbName) (ub : Option BbName) (a0Ty retTy : Ty) (inVal outVal : MrValue) (id_ret id0 : AllocId) (asz rsz : Size) (aal ral : Align) (b_cur : BbName) (next_stmt : Int) (locs : SpecMap LocalName (ThinPointer (BasicProvenance Unit)))
    (hret : func.ret = ret) (hfret : func.locals.get ret = some retTy) (hfa0 : func.locals.get a0 = some a0Ty) (hlay_a : a0Ty.layout? T = some (.Sized asz aal)) (hlay_r : retTy.layout? T = some (.Sized rsz ral)) (hno_r : retTy.hasNoSafePtrs = true) (hwf_r : retTy.Wf T env.prog) (hprov_ret : ret_ptr.provenance = some (id_ret, ())) (hprov0 : p0.provenance = some (id0, ())) (hsorted : specMapSorted locs) (hperm : List.Perm locs.entries [(ret, ret_ptr), (a0, p0)]) (blk : BasicBlock) (hbb : func.blocks.get b_cur = some blk) (heq_ret : (next_stmt == blk.statements.len) = true) (hterm : blk.terminator = .Return) :
    stackSlotTok T id_ret .Stack ret_ptr.addr rsz ral ∗ live_place_pts T env { ptr := ret_ptr.widen none, aligned := true } (.own 1) outVal retTy ∗
    stackSlotTok T id0 .Stack p0.addr asz aal ∗ live_place_pts T env { ptr := p0.widen none, aligned := true } (.own 1) inVal a0Ty ∗
    live_place_pts_uninit T env { ptr := caller_ret_ptr.widen none, aligned := true } (.own 1) retTy ∗
    (∀ ret_val caller_th', ⌜({ stack := callers ++ [caller_fr], state := .Enabled, unwind_payloads := up } : Thread (BasicMem T)).jumpToBlock nb = .ret caller_th'⌝ -∗
      ⌜ret_val = outVal⌝ -∗ live_place_pts T env { ptr := caller_ret_ptr.widen none, aligned := true } (.own 1) ret_val retTy -∗ threadWP env TermPost tid caller_th') ⊢
      cfg_region_wp env TermPost tid (fun _ _ => iprop(False))
        { stack := (callers ++ [caller_fr]) ++ [⟨func, locs, StackPopAction.BackToCaller (some nb) ub caller_ret_ptr, b_cur, next_stmt, ()⟩], state := .Enabled, unwind_payloads := up } := by
  iintro ⟨Htok_r, Hpr, Htok0, Hp0, HdstU, Hcont⟩
  iapply (live_wp_return_fn_live hwide env TermPost _ _ caller_fr _ callers up _ _ _ caller_ret_ptr ret_ptr retTy outVal id_ret rsz ral [(a0, p0)] (fun ret_val => iprop(⌜ret_val = outVal⌝))) <;> (first | exact hbb | exact heq_ret | exact hterm | rfl | (rw [hret]; exact hfret) | (rw [hret]; exact sm_get_of_perm_sorted hsorted hperm (by simp)) | (rw [hret]; exact hperm) | exact hprov_ret | exact hlay_r | exact hwf_r | exact hno_r | skip)
  iframe Htok_r Hpr HdstU Hcont; isplitl [Htok0 Hp0]
  · simp only [listSep]; isplitl [Htok0 Hp0]
    · iapply (live_local_slot_res_of_pts env func a0 p0 id0 asz aal inVal a0Ty hfa0 hlay_a hprov0); iframe Htok0 Hp0
    iempintro
  · ipureintro; rfl

private theorem step_ret_2arg {T : Type} [Target T] {hlc : HasLC} {GF : BundledGFunctors} [InvGS_gen hlc GF]
    [BasicMemGS T GF] [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF] (hwide : Target.WidePtrWf T) (env : GlobalEnv (BasicMem T)) (TermPost : TerminationInfo → IProp GF) (tid : ThreadId) (caller_fr : StackFrame (BasicMem T)) (func : Function) (callers : SpecList (StackFrame (BasicMem T)))
    (up : SpecList (ThinPointer (BasicProvenance Unit))) (ret a0 a1 : LocalName) (ret_ptr p0 p1 caller_ret_ptr : ThinPointer (BasicProvenance Unit)) (nb : BbName) (ub : Option BbName) (a0Ty a1Ty retTy : Ty) (inVal0 inVal1 outVal : MrValue) (id_ret id0 id1 : AllocId) (a0sz a1sz rsz : Size) (a0al a1al ral : Align) (b_cur : BbName) (next_stmt : Int)
    (locs : SpecMap LocalName (ThinPointer (BasicProvenance Unit))) (hret : func.ret = ret) (hfret : func.locals.get ret = some retTy) (hfa0 : func.locals.get a0 = some a0Ty) (hfa1 : func.locals.get a1 = some a1Ty) (hlay_a0 : a0Ty.layout? T = some (.Sized a0sz a0al)) (hlay_a1 : a1Ty.layout? T = some (.Sized a1sz a1al)) (hlay_r : retTy.layout? T = some (.Sized rsz ral)) (hno_r : retTy.hasNoSafePtrs = true) (hwf_r : retTy.Wf T env.prog)
    (hprov_ret : ret_ptr.provenance = some (id_ret, ())) (hprov0 : p0.provenance = some (id0, ())) (hprov1 : p1.provenance = some (id1, ())) (hsorted : specMapSorted locs) (hperm : List.Perm locs.entries [(ret, ret_ptr), (a0, p0), (a1, p1)]) (blk : BasicBlock) (hbb : func.blocks.get b_cur = some blk) (heq_ret : (next_stmt == blk.statements.len) = true) (hterm : blk.terminator = .Return) :
    stackSlotTok T id_ret .Stack ret_ptr.addr rsz ral ∗ live_place_pts T env { ptr := ret_ptr.widen none, aligned := true } (.own 1) outVal retTy ∗
    stackSlotTok T id0 .Stack p0.addr a0sz a0al ∗ live_place_pts T env { ptr := p0.widen none, aligned := true } (.own 1) inVal0 a0Ty ∗
    stackSlotTok T id1 .Stack p1.addr a1sz a1al ∗ live_place_pts T env { ptr := p1.widen none, aligned := true } (.own 1) inVal1 a1Ty ∗
    live_place_pts_uninit T env { ptr := caller_ret_ptr.widen none, aligned := true } (.own 1) retTy ∗
    (∀ ret_val caller_th', ⌜({ stack := callers ++ [caller_fr], state := .Enabled, unwind_payloads := up } : Thread (BasicMem T)).jumpToBlock nb = .ret caller_th'⌝ -∗
      ⌜ret_val = outVal⌝ -∗ live_place_pts T env { ptr := caller_ret_ptr.widen none, aligned := true } (.own 1) ret_val retTy -∗ threadWP env TermPost tid caller_th') ⊢
      cfg_region_wp env TermPost tid (fun _ _ => iprop(False))
        { stack := (callers ++ [caller_fr]) ++ [⟨func, locs, StackPopAction.BackToCaller (some nb) ub caller_ret_ptr, b_cur, next_stmt, ()⟩], state := .Enabled, unwind_payloads := up } := by
  iintro ⟨Htok_r, Hpr, Htok0, Hp0, Htok1, Hp1, HdstU, Hcont⟩
  iapply (live_wp_return_fn_live hwide env TermPost _ _ caller_fr _ callers up _ _ _ caller_ret_ptr ret_ptr retTy outVal id_ret rsz ral [(a0, p0), (a1, p1)] (fun ret_val => iprop(⌜ret_val = outVal⌝))) <;> (first | exact hbb | exact heq_ret | exact hterm | rfl | (rw [hret]; exact hfret) | (rw [hret]; exact sm_get_of_perm_sorted hsorted hperm (by simp)) | (rw [hret]; exact hperm) | exact hprov_ret | exact hlay_r | exact hwf_r | exact hno_r | skip)
  iframe Htok_r Hpr HdstU Hcont; isplitl [Htok0 Hp0 Htok1 Hp1]
  · simp only [listSep]; isplitl [Htok0 Hp0]
    · iapply (live_local_slot_res_of_pts env func a0 p0 id0 a0sz a0al inVal0 a0Ty hfa0 hlay_a0 hprov0); iframe Htok0 Hp0
    isplitl [Htok1 Hp1]
    · iapply (live_local_slot_res_of_pts env func a1 p1 id1 a1sz a1al inVal1 a1Ty hfa1 hlay_a1 hprov1); iframe Htok1 Hp1
    iempintro
  · ipureintro; rfl

private theorem step_live_load_noSafe {T : Type} [Target T] {hlc : HasLC} {GF : BundledGFunctors} [InvGS_gen hlc GF]
    [BasicMemGS T GF] [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF] (hwide : Target.WidePtrWf T) (env : GlobalEnv (BasicMem T)) (TermPost : TerminationInfo → IProp GF) (tid : ThreadId) (callers : SpecList (StackFrame (BasicMem T))) (func : Function) (locs : SpecMap LocalName (ThinPointer (BasicProvenance Unit)))
    (spa : StackPopAction (BasicProvenance Unit)) (up : SpecList (ThinPointer (BasicProvenance Unit))) (tmp src : LocalName) (psrc : ThinPointer (BasicProvenance Unit)) (ty : Ty) (v : MrValue) (sz : Size) (al : Align) (b_cur : BbName) (next_stmt : Int) (entries : List (LocalName × ThinPointer (BasicProvenance Unit))) (blk : BasicBlock) (hbb : func.blocks.get b_cur = some blk) (hne1 : (next_stmt == blk.statements.len) = false) (hstmt1 : blk.statements.indexAtM next_stmt = .ret (.StorageLive tmp)) (hne2 : ((next_stmt + 1) == blk.statements.len) = false)
    (hstmt2 : blk.statements.indexAtM (next_stmt + 1) = .ret (.Assign (.Local tmp) (.Load (.Local src)))) (hftmp : func.locals.get tmp = some ty) (hfsrc : func.locals.get src = some ty) (hlay : ty.layout? T = some (.Sized sz al)) (hsz : Target.validSize T sz = true) (hwf : ty.Wf T env.prog) (hno : ty.hasNoSafePtrs = true) (hsorted : specMapSorted locs) (hperm : List.Perm locs.entries entries) (hfresh : ∀ p, (tmp, p) ∈ entries → False) (hsrc_mem : (src, psrc) ∈ entries) :
    live_place_pts T env { ptr := psrc.widen none, aligned := true } (.own 1) v ty ∗
    (∀ pt id locs', ⌜pt.provenance = some (id, ()) ∧ specMapSorted locs' ∧ List.Perm locs'.entries ((tmp, pt) :: entries)⌝ -∗
      stackSlotTok T id .Stack pt.addr sz al -∗ live_place_pts T env { ptr := pt.widen none, aligned := true } (.own 1) v ty -∗
      live_place_pts T env { ptr := psrc.widen none, aligned := true } (.own 1) v ty -∗
      cfg_region_wp env TermPost tid (fun _ _ => iprop(False)) { stack := callers ++ [⟨func, locs', spa, b_cur, next_stmt + 1 + 1, ()⟩], state := .Enabled, unwind_payloads := up }) ⊢
      cfg_region_wp env TermPost tid (fun _ _ => iprop(False)) { stack := callers ++ [⟨func, locs, spa, b_cur, next_stmt, ()⟩], state := .Enabled, unwind_payloads := up } := by
  iintro ⟨Hpsrc, Hk⟩
  iapply (step_storageLive_perm env TermPost _ _ _ _ up _ tmp ty sz al entries) <;> (first | exact hbb | rfl | exact hne1 | exact hstmt1 | exact hftmp | exact hlay | exact hsz | exact hsorted | exact hperm | exact hfresh | skip)
  inext; iintro %pt %id %locs' %⟨hprov, _, _, _⟩ %⟨hsorted', hperm'⟩ Htok Hun; dsimp only; have hget_src : locs'.get src = some psrc := sm_get_of_mem_sorted hsorted' (hperm'.symm.subset (List.mem_cons_of_mem _ hsrc_mem))
  iapply (live_wp_assign_load_local_uninit hwide env TermPost _ _ _ _ up _ tmp src ty pt psrc (.own 1) v) <;> (first | exact hbb | rfl | exact hne2 | exact hstmt2 | exact hftmp | exact hfsrc | exact hget_src | exact sm_get_of_perm_sorted hsorted' hperm' (by simp) | exact hwf | exact hno | skip)
  inext; isplitl [Hun]; { iexact Hun }; isplitl [Hpsrc]; { iexact Hpsrc }; iintro Hpt Hpsrc; iapply Hk $$ %pt %id %locs' %⟨hprov, hsorted', hperm'⟩ Htok Hpt Hpsrc

private theorem step_call_0arg_noSafe_ctx {T : Type} [Target T] {hlc : HasLC} {GF : BundledGFunctors} [InvGS_gen hlc GF]
    [BasicMemGS T GF] [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF] (hwide : Target.WidePtrWf T) (env : GlobalEnv (BasicMem T)) (TermPost : TerminationInfo → IProp GF) (tid : ThreadId)
    (caller_fr : StackFrame (BasicMem T)) (func : Function) (callers : SpecList (StackFrame (BasicMem T))) (up : SpecList (ThinPointer (BasicProvenance Unit))) (locs : SpecMap LocalName (ThinPointer (BasicProvenance Unit))) (caller_ret_ptr pdst : ThinPointer (BasicProvenance Unit)) (nb : BbName) (ub : Option BbName) (b_cur : BbName) (next_stmt : Int) (calleeFn : Function) (calleeName : FnName) (calleePtr : ThinPointer (BasicProvenance Unit))
    (dstLoc : LocalName) (ba b_next : BbName) (bu : Option BbName) (ba_stmts : List Statement) (dstTy : Ty) (Pre : SpecList (MrValue × Ty) → IProp GF) (Post : MrValue → IProp GF) (blk : BasicBlock) (hbb : func.blocks.get b_cur = some blk) (hlen_stmts : (next_stmt == blk.statements.len) = true) (hterm : blk.terminator = .Call (.Constant (.FnPointer calleeName) (.Ptr .FnPtr)) func.calling_convention [] (.Local dstLoc) (some ba) bu) (hfdst : func.locals.get dstLoc = some dstTy) (hgdst : locs.get dstLoc = some pdst) (hwf_dst : dstTy.Wf T env.prog) (hno_dst : dstTy.hasNoSafePtrs = true)
    (hCPtr : env.fn_ptrs.get calleeName = some calleePtr) (hCFrom : (env.fnFromPtr (.Ptr (calleePtr.widen none))).run = .ret (.ok calleeFn)) (hCWf : Function.Wf T calleeFn env.prog) (hCLoc : calleeFn.localsValidSize T = true) (hCConv : func.calling_convention = calleeFn.calling_convention) (hCRet : calleeFn.locals.get calleeFn.ret = some dstTy) (hCArgs : calleeFn.args = []) (hcompat_r : checkAbiCompatibility dstTy dstTy = .ret true) (hbb_a : func.blocks.get ba = some ⟨ba_stmts, .Goto b_next, .Regular⟩) (hba : ba_stmts = [] ∨ ba_stmts = [.Validate (.Local dstLoc) false]) :
    ▷ (live_place_pts_uninit T env { ptr := pdst.widen none, aligned := true } (.own 1) dstTy ∗ Pre [] ∗ live_fn_spec env TermPost calleeFn Pre Post ∗
        (∀ ret_val, Post ret_val -∗ live_place_pts T env { ptr := pdst.widen none, aligned := true } (.own 1) ret_val dstTy -∗
          cfg_region_wp env TermPost tid (fun _ _ => iprop(False))
            { stack := (callers ++ [caller_fr]) ++ [⟨func, locs, StackPopAction.BackToCaller (some nb) ub caller_ret_ptr, b_next, 0, ()⟩], state := .Enabled, unwind_payloads := up })) ⊢
      cfg_region_wp env TermPost tid (fun _ _ => iprop(False))
        { stack := (callers ++ [caller_fr]) ++ [⟨func, locs, StackPopAction.BackToCaller (some nb) ub caller_ret_ptr, b_cur, next_stmt, ()⟩], state := .Enabled, unwind_payloads := up } := by
  iintro ⟨Hund, Hpre, #Hcal, Hcont⟩
  iapply (live_wp_call_frame hwide env TermPost tid (fun _ _ => iprop(False)) (callers ++ [caller_fr]) _ up blk calleeName (.Ptr .FnPtr) func.calling_convention [] dstLoc ba bu calleeFn calleePtr pdst dstTy dstTy Pre Post (Pargs := Pre []) (Qargs := iprop(emp)) (evalArgs := [])) <;> (first | exact hbb | exact hlen_stmts | exact hterm | exact hfdst | exact hgdst | exact hCPtr | exact hCFrom | exact hCWf | exact hCLoc | exact hCConv | exact hCRet | rfl | exact hcompat_r | skip)
  · iintro Hpre; iapply evalArgsWP_nil; isplitr; { ipureintro; exact ⟨rfl, rfl⟩ }; isplitr; { simp [listSep]; iempintro }; isplitl [Hpre]; { iexact Hpre }; iempintro
  · simp [hCArgs]
  · intro loc cval cty hm; simp [hCArgs] at hm
  inext; isplitl [Hund]; { iexact Hund }; isplitl [Hpre]; { iexact Hpre }; isplitr; { iexact Hcal }; iintro %rv _ Hpost Hpdst
  rcases hba with rfl | rfl
  · iapply live_wp_goto <;> (first | exact hbb_a | rfl | skip)
    inext; dsimp only [StackFrame.jumpToBlock]; iapply Hcont $$ Hpost Hpdst
  · iapply (live_wp_validate_local_noSafePtrs hwide env TermPost _ _ _ _ up _ dstLoc false dstTy pdst rv) <;> (first | exact hbb_a | rfl | exact hfdst | exact hgdst | exact hwf_dst | exact hno_dst | skip)
    inext; isplitl [Hpdst]; { iexact Hpdst }; iintro Hpdst; iapply live_wp_goto <;> (first | exact hbb_a | rfl | skip); inext; dsimp only [StackFrame.jumpToBlock]; iapply Hcont $$ Hpost Hpdst

private theorem step_call_1arg_noSafe_ctx {T : Type} [Target T] {hlc : HasLC} {GF : BundledGFunctors} [InvGS_gen hlc GF]
    [BasicMemGS T GF] [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF] (hwide : Target.WidePtrWf T) (env : GlobalEnv (BasicMem T)) (TermPost : TerminationInfo → IProp GF) (tid : ThreadId)
    (caller_fr : StackFrame (BasicMem T)) (func : Function) (callers : SpecList (StackFrame (BasicMem T))) (up : SpecList (ThinPointer (BasicProvenance Unit))) (locs : SpecMap LocalName (ThinPointer (BasicProvenance Unit))) (caller_ret_ptr parg pdst : ThinPointer (BasicProvenance Unit)) (nb : BbName) (ub : Option BbName) (b_cur : BbName) (next_stmt : Int) (calleeFn : Function) (calleeName : FnName) (calleePtr : ThinPointer (BasicProvenance Unit))
    (argLoc dstLoc c0 : LocalName) (ba b_next : BbName) (bu : Option BbName) (ba_stmts : List Statement) (argTy dstTy c0Ty : Ty) (argVal : MrValue) (Pre : SpecList (MrValue × Ty) → IProp GF) (Post : MrValue → IProp GF) (blk : BasicBlock) (hbb : func.blocks.get b_cur = some blk) (hlen_stmts : (next_stmt == blk.statements.len) = true) (hterm : blk.terminator = .Call (.Constant (.FnPointer calleeName) (.Ptr .FnPtr)) func.calling_convention [.InPlace (.Local argLoc)] (.Local dstLoc) (some ba) bu) (hfarg : func.locals.get argLoc = some argTy) (hfdst : func.locals.get dstLoc = some dstTy) (hgarg : locs.get argLoc = some parg) (hgdst : locs.get dstLoc = some pdst)
    (hwf_arg : argTy.Wf T env.prog) (hwf_dst : dstTy.Wf T env.prog) (hno_arg : argTy.hasNoSafePtrs = true) (hno_dst : dstTy.hasNoSafePtrs = true) (hCPtr : env.fn_ptrs.get calleeName = some calleePtr) (hCFrom : (env.fnFromPtr (.Ptr (calleePtr.widen none))).run = .ret (.ok calleeFn)) (hCWf : Function.Wf T calleeFn env.prog) (hCLoc : calleeFn.localsValidSize T = true) (hCConv : func.calling_convention = calleeFn.calling_convention) (hCRet : calleeFn.locals.get calleeFn.ret = some dstTy) (hCArgs : calleeFn.args = [c0]) (hCA0 : calleeFn.locals.get c0 = some c0Ty)
    (hcompat_r : checkAbiCompatibility dstTy dstTy = .ret true) (hcompat_a : checkAbiCompatibility argTy c0Ty = .ret true) (hbb_a : func.blocks.get ba = some ⟨ba_stmts, .Goto b_next, .Regular⟩) (hba : ba_stmts = [] ∨ ba_stmts = [.Validate (.Local dstLoc) false]) :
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
    iapply (evalArgsWP_inPlace_local_noSafePtrs env TermPost _ argLoc [] _ _ up argTy parg argVal) <;> (first | exact hfarg | exact hgarg | exact hwf_arg | exact hno_arg | skip); isplitl [Hparg]; { iexact Hparg }; iintro Hunarg' #Hv'; iapply evalArgsWP_nil; isplitr; { ipureintro; exact ⟨rfl, rfl⟩ }
    isplitr; { simp [listSep]; isplitr; { iexact Hv' }; iempintro }; isplitl [Hpre]; { iexact Hpre }; iexact Hunarg'
  · simp [hCArgs]
  · intro loc cval cty hm; simp only [hCArgs, List.zip_cons_cons, List.zip_nil_left, List.mem_cons, List.not_mem_nil, _root_.or_false] at hm; rcases hm with ⟨rfl, rfl, rfl⟩; exact ⟨c0Ty, hCA0, hcompat_a, hwf_arg⟩
  inext; isplitl [Hund]; { iexact Hund }; isplitl [Hparg Hpre]; { iframe Hparg Hpre }; isplitr; { iexact Hcal }; iintro %rv Hunarg' Hpost Hpdst
  rcases hba with rfl | rfl
  · iapply live_wp_goto <;> (first | exact hbb_a | rfl | skip)
    inext; dsimp only [StackFrame.jumpToBlock]; iapply Hcont $$ Hpost Hunarg' Hpdst
  · iapply (live_wp_validate_local_noSafePtrs hwide env TermPost _ _ _ _ up _ dstLoc false dstTy pdst rv) <;> (first | exact hbb_a | rfl | exact hfdst | exact hgdst | exact hwf_dst | exact hno_dst | skip)
    inext; isplitl [Hpdst]; { iexact Hpdst }; iintro Hpdst; iapply live_wp_goto <;> (first | exact hbb_a | rfl | skip); inext; dsimp only [StackFrame.jumpToBlock]; iapply Hcont $$ Hpost Hunarg' Hpdst

private theorem step_call_2arg_noSafe_ctx {T : Type} [Target T] {hlc : HasLC} {GF : BundledGFunctors} [InvGS_gen hlc GF]
    [BasicMemGS T GF] [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF] (hwide : Target.WidePtrWf T) (env : GlobalEnv (BasicMem T)) (TermPost : TerminationInfo → IProp GF) (tid : ThreadId)
    (caller_fr : StackFrame (BasicMem T)) (func : Function) (callers : SpecList (StackFrame (BasicMem T))) (up : SpecList (ThinPointer (BasicProvenance Unit))) (locs : SpecMap LocalName (ThinPointer (BasicProvenance Unit))) (caller_ret_ptr p0 p1 pdst : ThinPointer (BasicProvenance Unit)) (nb : BbName) (ub : Option BbName) (b_cur : BbName) (next_stmt : Int) (calleeFn : Function) (calleeName : FnName) (calleePtr : ThinPointer (BasicProvenance Unit)) (arg0 arg1 dstLoc c0 c1 : LocalName) (ba b_next : BbName) (bu : Option BbName) (ba_stmts : List Statement)
    (ty0 ty1 dstTy c0Ty c1Ty : Ty) (v0 v1 : MrValue) (Pre : SpecList (MrValue × Ty) → IProp GF) (Post : MrValue → IProp GF) (blk : BasicBlock) (hbb : func.blocks.get b_cur = some blk) (hlen_stmts : (next_stmt == blk.statements.len) = true) (hterm : blk.terminator = .Call (.Constant (.FnPointer calleeName) (.Ptr .FnPtr)) func.calling_convention [.InPlace (.Local arg0), .InPlace (.Local arg1)] (.Local dstLoc) (some ba) bu) (hf0 : func.locals.get arg0 = some ty0) (hf1 : func.locals.get arg1 = some ty1) (hfdst : func.locals.get dstLoc = some dstTy)
    (hg0 : locs.get arg0 = some p0) (hg1 : locs.get arg1 = some p1) (hgdst : locs.get dstLoc = some pdst) (hwf0 : ty0.Wf T env.prog) (hwf1 : ty1.Wf T env.prog) (hwf_dst : dstTy.Wf T env.prog) (hno0 : ty0.hasNoSafePtrs = true) (hno1 : ty1.hasNoSafePtrs = true) (hno_dst : dstTy.hasNoSafePtrs = true) (hCPtr : env.fn_ptrs.get calleeName = some calleePtr) (hCFrom : (env.fnFromPtr (.Ptr (calleePtr.widen none))).run = .ret (.ok calleeFn)) (hCWf : Function.Wf T calleeFn env.prog) (hCLoc : calleeFn.localsValidSize T = true) (hCConv : func.calling_convention = calleeFn.calling_convention)
    (hCRet : calleeFn.locals.get calleeFn.ret = some dstTy) (hCArgs : calleeFn.args = [c0, c1]) (hCA0 : calleeFn.locals.get c0 = some c0Ty) (hCA1 : calleeFn.locals.get c1 = some c1Ty) (hcompat_r : checkAbiCompatibility dstTy dstTy = .ret true) (hcompat0 : checkAbiCompatibility ty0 c0Ty = .ret true) (hcompat1 : checkAbiCompatibility ty1 c1Ty = .ret true) (hbb_a : func.blocks.get ba = some ⟨ba_stmts, .Goto b_next, .Regular⟩) (hba : ba_stmts = [] ∨ ba_stmts = [.Validate (.Local dstLoc) false]) :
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
    iapply (evalArgsWP_inPlace_local_noSafePtrs env TermPost _ arg0 [.InPlace (.Local arg1)] _ _ up ty0 p0 v0) <;> (first | exact hf0 | exact hg0 | exact hwf0 | exact hno0 | skip); isplitl [Hp0]; { iexact Hp0 }; iintro Hun0' #Hv0'
    iapply (evalArgsWP_inPlace_local_noSafePtrs env TermPost _ arg1 [] _ _ up ty1 p1 v1) <;> (first | exact hf1 | exact hg1 | exact hwf1 | exact hno1 | skip); isplitl [Hp1]; { iexact Hp1 }; iintro Hun1' #Hv1'; iapply evalArgsWP_nil; isplitr; { ipureintro; exact ⟨rfl, rfl⟩ }
    isplitr; { simp [listSep]; isplitr; { iexact Hv0' }; isplitr; { iexact Hv1' }; iempintro }; isplitl [Hpre]; { iexact Hpre }; isplitl [Hun0']; { iexact Hun0' }; iexact Hun1'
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
    inext; isplitl [Hpdst]; { iexact Hpdst }; iintro Hpdst; iapply live_wp_goto <;> (first | exact hbb_a | rfl | skip); inext; dsimp only [StackFrame.jumpToBlock]; iapply Hcont $$ Hpost Hun0' Hun1' Hpdst

private theorem live_fn_spec_1arg_1bb_transmute {T : Type} [Target T] {hlc : HasLC} {GF : BundledGFunctors} [InvGS_gen hlc GF]
    [BasicMemGS T GF] [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF] (hwide : Target.WidePtrWf T) (env : GlobalEnv (BasicMem T)) (TermPost : TerminationInfo → IProp GF)
    (func : Function) (ret a0 tmp : LocalName) (b0 : BbName) (a0Ty retTy : Ty) (asz rsz : Size) (aal ral : Align) (inVal outVal : MrValue) (Pre : SpecList (MrValue × Ty) → IProp GF) (Extra : IProp GF) (hwf : func.Wf T env.prog) (hargs : func.args = [a0]) (hret : func.ret = ret) (hstart : func.start = b0) (hdist_tr : tmp ≠ ret) (hdist_ta : tmp ≠ a0) (hfret : func.locals.get ret = some retTy) (hfa0 : func.locals.get a0 = some a0Ty) (hftmp : func.locals.get tmp = some a0Ty) (hlay_a : a0Ty.layout? T = some (.Sized asz aal)) (hlay_r : retTy.layout? T = some (.Sized rsz ral)) (hno_a : a0Ty.hasNoSafePtrs = true) (hno_r : retTy.hasNoSafePtrs = true)
    (hbb0 : func.blocks.get b0 = some ⟨[.Validate (.Local a0) true, .StorageLive tmp, .Assign (.Local tmp) (.Load (.Local a0)),
      .Assign (.Local ret) (.UnOp (.Cast (.Transmute retTy)) (.Load (.Local tmp))), .StorageDead tmp], .Return, .Regular⟩)
    (Hpre_link : ∀ args, Pre args ⊢ ⌜args = [(inVal, a0Ty)]⌝ ∗ Extra)
    (Hstep : ∀ (tid : ThreadId) (callers : SpecList (StackFrame (BasicMem T))) (up : SpecList (ThinPointer (BasicProvenance Unit)))
      (spa : StackPopAction (BasicProvenance Unit)) (locs : SpecMap LocalName (ThinPointer (BasicProvenance Unit))) (ret_ptr ptmp : ThinPointer (BasicProvenance Unit)) (n3 : Int),
      locs.get ret = some ret_ptr → locs.get tmp = some ptmp → n3 = 3 →
      Extra ∗ live_place_pts_uninit T env { ptr := ret_ptr.widen none, aligned := true } (.own 1) retTy ∗
        live_place_pts T env { ptr := ptmp.widen none, aligned := true } (.own 1) inVal a0Ty ∗
        (live_place_pts T env { ptr := ret_ptr.widen none, aligned := true } (.own 1) outVal retTy -∗
          live_place_pts T env { ptr := ptmp.widen none, aligned := true } (.own 1) inVal a0Ty -∗
          cfg_region_wp env TermPost tid (fun _ _ => iprop(False)) { stack := callers ++ [⟨func, locs, spa, b0, n3 + 1, ()⟩], state := .Enabled, unwind_payloads := up }) ⊢
        cfg_region_wp env TermPost tid (fun _ _ => iprop(False)) { stack := callers ++ [⟨func, locs, spa, b0, n3, ()⟩], state := .Enabled, unwind_payloads := up }) :
    ⊢ live_fn_spec env TermPost func Pre (fun ret_val => iprop(⌜ret_val = outVal⌝)) := by
  have hwf_a := (Function.wf_locals_get hwf hfa0).1; have hwf_r := (Function.wf_locals_get hwf hfret).1; have hsz_a := ty_wf_layout_sized_validSize T env.prog a0Ty asz aal hwf_a hlay_a; iapply (enter_1arg_fn_spec_ctx env TermPost func ret a0 b0 a0Ty retTy asz rsz aal ral inVal Pre _ iprop(emp) Extra hargs hret hstart hfret hfa0 hlay_a hlay_r Hpre_link)
  · intro tid callers caller_fr nb ub caller_ret_ptr up fr_locals ret_ptr p0 id_ret id0 hprov_ret hprov0 hsorted hperm0; iintro ⟨_, Hext, Htok_ret, Hun_ret, Htok0, Hp0, HdstU, Hcont⟩
    iapply (live_wp_validate_local_noSafePtrs hwide env TermPost _ _ _ _ up _ a0 true a0Ty p0 inVal) <;> (first | exact hbb0 | rfl | exact hfa0 | exact sm_get_of_perm_sorted hsorted hperm0 (by simp) | exact hwf_a | exact hno_a | skip)
    inext; isplitl [Hp0]; { iexact Hp0 }; iintro Hp0
    iapply (step_live_load_noSafe hwide env TermPost tid (callers ++ [caller_fr]) func fr_locals (.BackToCaller (some nb) ub caller_ret_ptr) up tmp a0 p0 a0Ty inVal asz aal b0 _ [(ret, ret_ptr), (a0, p0)]) <;> (first | exact hbb0 | rfl | exact hftmp | exact hfa0 | exact hlay_a | exact hsz_a | exact hwf_a | exact hno_a | exact hsorted | exact hperm0 | (intro _ hm; simp [hdist_tr, hdist_ta] at hm) | (simp; done) | skip)
    isplitl [Hp0]; { iexact Hp0 }; iintro %ptmp %idtmp %locs1 %⟨hprov_tmp, hsorted1, hperm1⟩ Htok_tmp Hptmp Hp0; dsimp only; rw [show (0 + 1 + 1 + 1 : Int) = 3 from rfl]; iapply (Hstep tid (callers ++ [caller_fr]) up (.BackToCaller (some nb) ub caller_ret_ptr) locs1 ret_ptr ptmp 3 (sm_get_of_perm_sorted hsorted1 hperm1 (by simp)) (sm_get_of_perm_sorted hsorted1 hperm1 (by simp)) rfl); isplitl [Hext]; { iexact Hext }; isplitl [Hun_ret]; { iexact Hun_ret }; isplitl [Hptmp]; { iexact Hptmp }; iintro Hpret Hptmp
    iapply (step_dead_pts env TermPost tid (callers ++ [caller_fr]) func locs1 (.BackToCaller (some nb) ub caller_ret_ptr) up tmp ptmp a0Ty inVal idtmp asz aal b0 _ [(ret, ret_ptr), (a0, p0)]) <;> (first | exact hbb0 | rfl | exact hftmp | exact hlay_a | exact hprov_tmp | exact hsorted1 | exact hperm1 | skip)
    isplitl [Htok_tmp]; { iexact Htok_tmp }; isplitl [Hptmp]; { iexact Hptmp }; iintro %locs2 %⟨hsorted2, hperm2⟩; iapply (step_ret_1arg hwide env TermPost tid caller_fr func callers up ret a0 ret_ptr p0 caller_ret_ptr nb ub a0Ty retTy inVal outVal id_ret id0 asz rsz aal ral b0 _ locs2 hret hfret hfa0 hlay_a hlay_r hno_r hwf_r hprov_ret hprov0 hsorted2 hperm2 _ hbb0 rfl rfl); iframe Htok_ret Hpret Htok0 Hp0 HdstU Hcont
  · iempintro

/-- `NonNull::as_ptr` (`arc mono #41` / `#73`, `bbs=1`): transmutes `nonNullTy mk` → `.Ptr (.Raw mk)`. -/
theorem live_fn_spec_nonNull_as_ptr
    {T : Type} [Target T] {hlc : HasLC} {GF : BundledGFunctors} [InvGS_gen hlc GF] [BasicMemGS T GF] [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF] (hwide : Target.WidePtrWf T) (env : GlobalEnv (BasicMem T)) (TermPost : TerminationInfo → IProp GF) (func : Function) (ret a0 tmp : LocalName) (b0 : BbName) (mk : PointerMetaKind)
    (thin_ptr : ThinPointer (BasicProvenance Unit)) (ptrMeta : Option (PointerMeta (BasicProvenance Unit))) (hmk : mk = .None ∨ mk = .ElementCount) (hwf : func.Wf T env.prog) (hargs : func.args = [a0]) (hret : func.ret = ret) (hstart : func.start = b0) (_hdist_ar : a0 ≠ ret) (hdist_tr : tmp ≠ ret) (hdist_ta : tmp ≠ a0) (hfret : func.locals.get ret = some (.Ptr (.Raw mk))) (hfa0 : func.locals.get a0 = some (nonNullTy mk)) (hftmp : func.locals.get tmp = some (nonNullTy mk))
    (hbb0 : func.blocks.get b0 = some ⟨[.Validate (.Local a0) true, .StorageLive tmp, .Assign (.Local tmp) (.Load (.Local a0)),
      .Assign (.Local ret) (.UnOp (.Cast (.Transmute (.Ptr (.Raw mk)))) (.Load (.Local tmp))), .StorageDead tmp], .Return, .Regular⟩) :
    ⊢ live_fn_spec env TermPost func
        (fun args => iprop(⌜args = [(.Ptr (thin_ptr.widen ptrMeta), nonNullTy mk)] ∧
          ptrMetaValid T mk ptrMeta ∧ SpecInt.inBounds thin_ptr.addr .Unsigned (Target.ptrSize T) = true⌝))
        (fun ret_val => iprop(⌜ret_val = .Ptr (thin_ptr.widen ptrMeta)⌝)) := by
  have hwf_nn := (Function.wf_locals_get hwf hfa0).1; have hwf_raw := (Function.wf_locals_get hwf hfret).1
  obtain ⟨rsz, ral, hlay_nn, hlay_raw⟩ : ∃ rsz ral, (nonNullTy mk).layout? T = some (.Sized rsz ral) ∧ (Ty.Ptr (.Raw mk)).layout? T = some (.Sized rsz ral) := by
    rcases hmk with rfl | rfl
    · exact ⟨Target.ptrSize T, Target.ptrAlign T, nonNullTy_layout?_none T, rawPtrTy_layout?_none T⟩
    · exact ⟨(Target.ptrSize T).mulNat 2, Target.ptrAlign T, nonNullTy_layout?_elem T, rawPtrTy_layout?_elem T⟩
  iapply (live_fn_spec_1arg_1bb_transmute hwide env TermPost func ret a0 tmp b0 (nonNullTy mk) (.Ptr (.Raw mk)) rsz rsz ral ral (.Ptr (thin_ptr.widen ptrMeta)) (.Ptr (thin_ptr.widen ptrMeta)) _
    iprop(⌜ptrMetaValid T mk ptrMeta ∧ SpecInt.inBounds thin_ptr.addr .Unsigned (Target.ptrSize T) = true⌝) hwf hargs hret hstart hdist_tr hdist_ta hfret hfa0 hftmp hlay_nn hlay_raw
    (by simp [nonNullTy, Ty.hasNoSafePtrs, PtrType.safePointee]) (by simp [Ty.hasNoSafePtrs, PtrType.safePointee]) hbb0
    (fun _ => by iintro %⟨h0, h1, h2⟩; subst h0; isplitr <;> (first | ipureintro; rfl | ipureintro; exact ⟨h1, h2⟩)))
  intro tid callers up spa locs ret_ptr ptmp n3 hgr hgt hn3; subst hn3; iintro ⟨%⟨hmeta, haddr⟩, Hun_ret, Hptmp, Hk⟩
  iapply (live_wp_assign_transmute_nonNull_to_raw_uninit hwide env TermPost _ _ _ _ up _ ret tmp mk (.Ptr (.Raw mk)) ret_ptr ptmp thin_ptr ptrMeta (.own 1) rfl hmk hmeta haddr) <;> (first | exact hbb0 | rfl | exact hfret | exact hftmp | exact hgr | exact hgt | exact hwf_raw | exact hwf_nn | skip)
  inext; isplitl [Hun_ret]; { iexact Hun_ret }; isplitl [Hptmp]; { iexact Hptmp }; iintro Hpret Hptmp; iapply Hk $$ Hpret Hptmp

/-- `mut_ptr::cast` (2-temporary Charon lowering, `arc mono #45` / `#157`, `bbs=1`). -/
theorem live_fn_spec_mutPtr_cast_2tmp
    {T : Type} [Target T] {hlc : HasLC} {GF : BundledGFunctors} [InvGS_gen hlc GF] [BasicMemGS T GF] [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF] (hwide : Target.WidePtrWf T)
    (env : GlobalEnv (BasicMem T)) (TermPost : TerminationInfo → IProp GF) (func : Function) (ret a0 t1 t2 : LocalName) (b0 : BbName) (src_ptr_ty dst_ptr_ty : PtrType) (thin_ptr : ThinPointer (BasicProvenance Unit)) (hsrc_mk : src_ptr_ty.metaKind = .None) (hsrc_safe : src_ptr_ty.safePointee = none) (hdst_mk : dst_ptr_ty.metaKind = .None) (hdst_safe : dst_ptr_ty.safePointee = none)
    (hnot_vt : ∀ tn, dst_ptr_ty ≠ .VTablePtr tn) (hnot_fn : dst_ptr_ty ≠ .FnPtr) (hwf : func.Wf T env.prog) (hargs : func.args = [a0]) (hret : func.ret = ret) (hstart : func.start = b0) (_hdist_ar : a0 ≠ ret) (hdist_1r : t1 ≠ ret) (hdist_1a : t1 ≠ a0) (hdist_2r : t2 ≠ ret) (hdist_2a : t2 ≠ a0) (hdist_21 : t2 ≠ t1) (hfret : func.locals.get ret = some (.Ptr dst_ptr_ty)) (hfa0 : func.locals.get a0 = some (.Ptr src_ptr_ty)) (hft1 : func.locals.get t1 = some (.Ptr dst_ptr_ty)) (hft2 : func.locals.get t2 = some (.Ptr src_ptr_ty))
    (hbb0 : func.blocks.get b0 = some ⟨
      [.Validate (.Local a0) true, .StorageLive t1, .StorageLive t2, .Assign (.Local t2) (.Load (.Local a0)),
       .Assign (.Local t1) (.UnOp (.Cast (.Transmute (.Ptr dst_ptr_ty))) (.Load (.Local t2))),
       .Assign (.Local ret) (.Load (.Local t1)), .StorageDead t2, .StorageDead t1], .Return, .Regular⟩) :
    ⊢ live_fn_spec env TermPost func
        (fun args => iprop(⌜args = [(.Ptr (thin_ptr.widen none), .Ptr src_ptr_ty)] ∧ SpecInt.inBounds thin_ptr.addr .Unsigned (Target.ptrSize T) = true⌝))
        (fun ret_val => iprop(⌜ret_val = .Ptr (thin_ptr.widen none)⌝)) := by
  have hwf_src := (Function.wf_locals_get hwf hfa0).1; have hwf_dst := (Function.wf_locals_get hwf hfret).1
  have hlay_src : (Ty.Ptr src_ptr_ty).layout? T = some (.Sized (Target.ptrSize T) (Target.ptrAlign T)) := by unfold Ty.layout?; rw [hsrc_mk]; rfl
  have hlay_dst : (Ty.Ptr dst_ptr_ty).layout? T = some (.Sized (Target.ptrSize T) (Target.ptrAlign T)) := by unfold Ty.layout?; rw [hdst_mk]; rfl
  have hsz_p := ty_wf_layout_sized_validSize T env.prog (.Ptr dst_ptr_ty) _ _ hwf_dst hlay_dst
  have hno_src : (Ty.Ptr src_ptr_ty).hasNoSafePtrs = true := by simp [Ty.hasNoSafePtrs, hsrc_safe]
  have hno_dst : (Ty.Ptr dst_ptr_ty).hasNoSafePtrs = true := by simp [Ty.hasNoSafePtrs, hdst_safe]
  iapply (enter_1arg_fn_spec_ctx env TermPost func ret a0 b0 (.Ptr src_ptr_ty) (.Ptr dst_ptr_ty) (Target.ptrSize T) (Target.ptrSize T) (Target.ptrAlign T) (Target.ptrAlign T)
    (.Ptr (thin_ptr.widen none)) _ _ iprop(emp) iprop(⌜SpecInt.inBounds thin_ptr.addr .Unsigned (Target.ptrSize T) = true⌝)
    hargs hret hstart hfret hfa0 hlay_src hlay_dst (fun _ => by iintro %⟨h0, h1⟩; subst h0; isplitr <;> (first | ipureintro; rfl | ipureintro; exact h1)))
  · intro tid callers caller_fr nb ub caller_ret_ptr up fr_locals ret_ptr p0 id_ret id0 hprov_ret hprov0 hsorted hperm0; iintro ⟨_, %haddr, Htok_ret, Hun_ret, Htok0, Hp0, HdstU, Hcont⟩
    iapply (live_wp_validate_local_noSafePtrs hwide env TermPost _ _ _ _ up _ a0 true (.Ptr src_ptr_ty) p0 (.Ptr (thin_ptr.widen none))) <;> (first | exact hbb0 | rfl | exact hfa0 | exact sm_get_of_perm_sorted hsorted hperm0 (by simp) | exact hwf_src | exact hno_src | skip)
    inext; isplitl [Hp0]; { iexact Hp0 }; iintro Hp0
    iapply (step_storageLive_perm env TermPost _ _ _ _ up _ t1 (.Ptr dst_ptr_ty) (Target.ptrSize T) (Target.ptrAlign T) [(ret, ret_ptr), (a0, p0)]) <;> (first | exact hbb0 | rfl | exact hft1 | exact hlay_dst | exact hsz_p | exact hsorted | exact hperm0 | (intro _ hm; simp [hdist_1r, hdist_1a] at hm) | skip)
    inext; iintro %pt1 %id1 %locs1 %⟨hprov1, _, _, _⟩ %⟨hsorted1, hperm1⟩ Htok1 Hun1; dsimp only
    iapply (step_live_load_noSafe hwide env TermPost tid (callers ++ [caller_fr]) func locs1 (.BackToCaller (some nb) ub caller_ret_ptr) up t2 a0 p0 (.Ptr src_ptr_ty) (.Ptr (thin_ptr.widen none)) (Target.ptrSize T) (Target.ptrAlign T) b0 _ [(t1, pt1), (ret, ret_ptr), (a0, p0)]) <;> (first | exact hbb0 | rfl | exact hft2 | exact hfa0 | exact hlay_src | exact hsz_p | exact hwf_src | exact hno_src | exact hsorted1 | exact hperm1 | (intro _ hm; simp [hdist_21, hdist_2r, hdist_2a] at hm) | (simp; done) | skip)
    isplitl [Hp0]; { iexact Hp0 }; iintro %pt2 %id2 %locs2 %⟨hprov2, hsorted2, hperm2⟩ Htok2 Hpt2 Hp0
    iapply (live_wp_assign_transmute_rawPtr_uninit hwide env TermPost _ _ _ _ up _ t1 t2 src_ptr_ty dst_ptr_ty pt1 pt2 thin_ptr (.own 1)) <;> (first | exact hbb0 | rfl | exact hft1 | exact hft2 | exact sm_get_of_perm_sorted hsorted2 hperm2 (by simp) | exact hwf_src | exact hwf_dst | exact hsrc_mk | exact hsrc_safe | exact hdst_mk | exact hdst_safe | exact hnot_vt | exact hnot_fn | exact haddr | skip)
    inext; isplitl [Hun1]; { iexact Hun1 }; isplitl [Hpt2]; { iexact Hpt2 }; iintro Hpt1 Hpt2; dsimp only
    iapply (live_wp_assign_load_local_uninit hwide env TermPost _ _ _ _ up _ ret t1 (.Ptr dst_ptr_ty) ret_ptr pt1 (.own 1) (.Ptr (thin_ptr.widen none))) <;> (first | exact hbb0 | rfl | exact hfret | exact hft1 | exact sm_get_of_perm_sorted hsorted2 hperm2 (by simp) | exact hwf_dst | exact hno_dst | skip)
    inext; isplitl [Hun_ret]; { iexact Hun_ret }; isplitl [Hpt1]; { iexact Hpt1 }; iintro Hpret Hpt1; dsimp only
    iapply (step_dead_pts env TermPost tid (callers ++ [caller_fr]) func locs2 (.BackToCaller (some nb) ub caller_ret_ptr) up t2 pt2 (.Ptr src_ptr_ty) (.Ptr (thin_ptr.widen none)) id2 (Target.ptrSize T) (Target.ptrAlign T) b0 _ [(t1, pt1), (ret, ret_ptr), (a0, p0)]) <;> (first | exact hbb0 | rfl | exact hft2 | exact hlay_src | exact hprov2 | exact hsorted2 | exact hperm2 | skip)
    isplitl [Htok2]; { iexact Htok2 }; isplitl [Hpt2]; { iexact Hpt2 }; iintro %locs3 %⟨hsorted3, hperm3⟩
    iapply (step_dead_pts env TermPost tid (callers ++ [caller_fr]) func locs3 (.BackToCaller (some nb) ub caller_ret_ptr) up t1 pt1 (.Ptr dst_ptr_ty) (.Ptr (thin_ptr.widen none)) id1 (Target.ptrSize T) (Target.ptrAlign T) b0 _ [(ret, ret_ptr), (a0, p0)]) <;> (first | exact hbb0 | rfl | exact hft1 | exact hlay_dst | exact hprov1 | exact hsorted3 | exact hperm3 | skip)
    isplitl [Htok1]; { iexact Htok1 }; isplitl [Hpt1]; { iexact Hpt1 }; iintro %locs4 %⟨hsorted4, hperm4⟩; iapply (step_ret_1arg hwide env TermPost tid caller_fr func callers up ret a0 ret_ptr p0 caller_ret_ptr nb ub (.Ptr src_ptr_ty) (.Ptr dst_ptr_ty) (.Ptr (thin_ptr.widen none)) (.Ptr (thin_ptr.widen none)) id_ret id0 (Target.ptrSize T) (Target.ptrSize T) (Target.ptrAlign T) (Target.ptrAlign T) b0 _ locs4 hret hfret hfa0 hlay_src hlay_dst hno_dst hwf_dst hprov_ret hprov0 hsorted4 hperm4 _ hbb0 rfl rfl); iframe Htok_ret Hpret Htok0 Hp0 HdstU Hcont
  · iempintro

/-- `NonNull::new_unchecked` (`arc mono #72`, `bbs=10`), parameterized over `mk` and `check_language_ub`. -/
theorem live_fn_spec_nonNull_new_unchecked
    {T : Type} [Target T] {hlc : HasLC} {GF : BundledGFunctors} [InvGS_gen hlc GF] [BasicMemGS T GF] [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF] (hwide : Target.WidePtrWf T)
    (env : GlobalEnv (BasicMem T)) (TermPost : TerminationInfo → IProp GF) (func chkUbFn : Function) (chkUbName : FnName) (ret a0 t2 t6 : LocalName) (b0 b1 b2 b3 b4 b7 b8 : BbName) (mk : PointerMetaKind) (thin_ptr : ThinPointer (BasicProvenance Unit)) (ptrMeta : Option (PointerMeta (BasicProvenance Unit))) (hmk : mk = .None ∨ mk = .ElementCount) (hwf : func.Wf T env.prog)
    (hargs : func.args = [a0]) (hret : func.ret = ret) (hstart : func.start = b0) (_hdist_ar : a0 ≠ ret) (hdist_2r : t2 ≠ ret) (hdist_2a : t2 ≠ a0) (hdist_6r : t6 ≠ ret) (hdist_6a : t6 ≠ a0) (hfret : func.locals.get ret = some (nonNullTy mk)) (hfa0 : func.locals.get a0 = some (.Ptr (.Raw mk))) (hft2 : func.locals.get t2 = some .Bool) (hft6 : func.locals.get t6 = some (.Ptr (.Raw mk)))
    (hbb0 : func.blocks.get b0 = some ⟨[.Validate (.Local a0) true, .StorageLive t2],
      .Call (.Constant (.FnPointer chkUbName) (.Ptr .FnPtr)) func.calling_convention [] (.Local t2) (some b8) (some b2), .Regular⟩)
    (hbb8 : func.blocks.get b8 = some ⟨[.Validate (.Local t2) false], .Goto b1, .Regular⟩) (hbb1 : func.blocks.get b1 = some ⟨[], .Switch (.UnOp (.Cast (.Transmute (.Int u8IntTy))) (.Load (.Local t2))) ⟨[(0, b4)]⟩ b3, .Regular⟩) (hbb4 : func.blocks.get b4 = some ⟨[], .Goto b7, .Regular⟩)
    (hbb7 : func.blocks.get b7 = some ⟨[.StorageDead t2, .StorageLive t6, .Assign (.Local t6) (.Load (.Local a0)),
      .Assign (.Local ret) (.UnOp (.Cast (.Transmute (nonNullTy mk))) (.Load (.Local t6))), .StorageDead t6], .Return, .Regular⟩)
    (chkUbPtr : ThinPointer (BasicProvenance Unit)) (hChkPtr : env.fn_ptrs.get chkUbName = some chkUbPtr) (hChkFrom : (env.fnFromPtr (.Ptr (chkUbPtr.widen none))).run = .ret (.ok chkUbFn)) (hChkWf : Function.Wf T chkUbFn env.prog) (hChkLocals : chkUbFn.localsValidSize T = true) (hChkConv : func.calling_convention = chkUbFn.calling_convention) (hChkRet : chkUbFn.locals.get chkUbFn.ret = some .Bool) (hChkArgs : chkUbFn.args = []) :
    live_fn_spec env TermPost chkUbFn (fun args => iprop(⌜args = []⌝)) (fun v => iprop(⌜v = .Bool false⌝)) ⊢
      live_fn_spec env TermPost func
        (fun args => iprop(⌜args = [(.Ptr (thin_ptr.widen ptrMeta), .Ptr (.Raw mk))] ∧
          ptrMetaValid T mk ptrMeta ∧ SpecInt.inBounds thin_ptr.addr .Unsigned (Target.ptrSize T) = true ∧ thin_ptr.addr ≠ 0⌝))
        (fun ret_val => iprop(⌜ret_val = .Ptr (thin_ptr.widen ptrMeta)⌝)) := by
  have hwf_raw := (Function.wf_locals_get hwf hfa0).1; have hwf_nn := (Function.wf_locals_get hwf hfret).1; have hwf_b := (Function.wf_locals_get hwf hft2).1
  obtain ⟨rsz, ral, hlay_raw, hlay_nn⟩ : ∃ rsz ral, (Ty.Ptr (.Raw mk)).layout? T = some (.Sized rsz ral) ∧ (nonNullTy mk).layout? T = some (.Sized rsz ral) := by
    rcases hmk with rfl | rfl
    · exact ⟨Target.ptrSize T, Target.ptrAlign T, rawPtrTy_layout?_none T, nonNullTy_layout?_none T⟩
    · exact ⟨(Target.ptrSize T).mulNat 2, Target.ptrAlign T, rawPtrTy_layout?_elem T, nonNullTy_layout?_elem T⟩
  have hsz_raw := ty_wf_layout_sized_validSize T env.prog (.Ptr (.Raw mk)) rsz ral hwf_raw hlay_raw; have hlay_b : Ty.layout? T .Bool = some (.Sized (Size.fromBytesConst 1) Align.ONE) := rfl; have hsz_b := ty_wf_layout_sized_validSize T env.prog .Bool _ _ hwf_b hlay_b
  have hno_raw : (Ty.Ptr (.Raw mk)).hasNoSafePtrs = true := by simp [Ty.hasNoSafePtrs, PtrType.safePointee]
  have hno_nn : (nonNullTy mk).hasNoSafePtrs = true := by simp [nonNullTy, Ty.hasNoSafePtrs, PtrType.safePointee]
  iapply (enter_1arg_fn_spec_ctx env TermPost func ret a0 b0 (.Ptr (.Raw mk)) (nonNullTy mk) rsz rsz ral ral (.Ptr (thin_ptr.widen ptrMeta)) _ _ _
    iprop(⌜ptrMetaValid T mk ptrMeta ∧ SpecInt.inBounds thin_ptr.addr .Unsigned (Target.ptrSize T) = true ∧ thin_ptr.addr ≠ 0⌝)
    hargs hret hstart hfret hfa0 hlay_raw hlay_nn (fun _ => by iintro %⟨h0, h1, h2, h3⟩; subst h0; isplitr <;> (first | ipureintro; rfl | ipureintro; exact ⟨h1, h2, h3⟩)))
  intro tid callers caller_fr nb ub caller_ret_ptr up fr_locals ret_ptr p0 id_ret id0 hprov_ret hprov0 hsorted hperm0; iintro ⟨#Hchk, %⟨hmeta, haddr, hnz⟩, Htok_ret, Hun_ret, Htok0, Hp0, HdstU, Hcont⟩
  iapply (live_wp_validate_local_noSafePtrs hwide env TermPost _ _ _ _ up _ a0 true (.Ptr (.Raw mk)) p0 (.Ptr (thin_ptr.widen ptrMeta))) <;> (first | exact hbb0 | rfl | exact hfa0 | exact sm_get_of_perm_sorted hsorted hperm0 (by simp) | exact hwf_raw | exact hno_raw | skip)
  inext; isplitl [Hp0]; { iexact Hp0 }; iintro Hp0
  iapply (step_storageLive_perm env TermPost _ _ _ _ up _ t2 .Bool (Size.fromBytesConst 1) Align.ONE [(ret, ret_ptr), (a0, p0)]) <;> (first | exact hbb0 | rfl | exact hft2 | exact hlay_b | exact hsz_b | exact hsorted | exact hperm0 | (intro _ hm; simp [hdist_2r, hdist_2a] at hm) | skip)
  inext; iintro %pt2 %id2 %locs1 %⟨hprov2, _, _, _⟩ %⟨hsorted1, hperm1⟩ Htok2 Hun2; dsimp only
  iapply (step_call_0arg_noSafe_ctx hwide env TermPost tid caller_fr func callers up locs1 caller_ret_ptr pt2 nb ub b0 _ chkUbFn chkUbName chkUbPtr t2 b8 b1 (some b2) [.Validate (.Local t2) false] .Bool (fun args => iprop(⌜args = []⌝)) (fun v => iprop(⌜v = .Bool false⌝))) <;>
    (first | exact hbb0 | rfl | exact hft2 | exact sm_get_of_perm_sorted hsorted1 hperm1 (by simp) | exact hwf_b | (simp [Ty.hasNoSafePtrs]; done) | exact hChkPtr | exact hChkFrom | exact hChkWf | exact hChkLocals | exact hChkConv | exact hChkRet | exact hChkArgs | (rw [checkAbiCompatibility.eq_def]; rfl) | exact hbb8 | exact Or.inr rfl | skip)
  inext; isplitl [Hun2]; { iexact Hun2 }; isplitr; { ipureintro; rfl }; isplitr; { iexact Hchk }; iintro %rv %hrv Hpt2; subst rv
  iapply (live_wp_switch_bool_transmute env TermPost _ _ _ _ up _ t2 ⟨[(0, b4)]⟩ b3 b3 b4 pt2 (.own 1) false) <;> (first | exact hbb1 | rfl | exact hft2 | exact sm_get_of_perm_sorted hsorted1 hperm1 (by simp) | exact hwf_b | skip); inext; isplitl [Hpt2]; { iexact Hpt2 }; isplit
  · iintro %hfalse _; cases hfalse
  · iintro _ Hpt2; dsimp only [StackFrame.jumpToBlock]; iapply live_wp_goto <;> (first | exact hbb4 | rfl | skip); inext; dsimp only [StackFrame.jumpToBlock]
    iapply (step_dead_pts env TermPost tid (callers ++ [caller_fr]) func locs1 (.BackToCaller (some nb) ub caller_ret_ptr) up t2 pt2 .Bool (.Bool false) id2 (Size.fromBytesConst 1) Align.ONE b7 _ [(ret, ret_ptr), (a0, p0)]) <;> (first | exact hbb7 | rfl | exact hft2 | exact hlay_b | exact hprov2 | exact hsorted1 | exact hperm1 | skip)
    isplitl [Htok2]; { iexact Htok2 }; isplitl [Hpt2]; { iexact Hpt2 }; iintro %locs2 %⟨hsorted2, hperm2⟩
    iapply (step_live_load_noSafe hwide env TermPost tid (callers ++ [caller_fr]) func locs2 (.BackToCaller (some nb) ub caller_ret_ptr) up t6 a0 p0 (.Ptr (.Raw mk)) (.Ptr (thin_ptr.widen ptrMeta)) rsz ral b7 _ [(ret, ret_ptr), (a0, p0)]) <;> (first | exact hbb7 | rfl | exact hft6 | exact hfa0 | exact hlay_raw | exact hsz_raw | exact hwf_raw | exact hno_raw | exact hsorted2 | exact hperm2 | (intro _ hm; simp [hdist_6r, hdist_6a] at hm) | (simp; done) | skip)
    isplitl [Hp0]; { iexact Hp0 }; iintro %pt6 %id6 %locs3 %⟨hprov6, hsorted3, hperm3⟩ Htok6 Hpt6 Hp0
    iapply (live_wp_assign_transmute_raw_to_nonNull_uninit hwide env TermPost _ _ _ _ up _ ret t6 mk (nonNullTy mk) ret_ptr pt6 thin_ptr ptrMeta (.own 1) rfl hmk hmeta haddr hnz) <;> (first | exact hbb7 | rfl | exact hfret | exact hft6 | exact sm_get_of_perm_sorted hsorted3 hperm3 (by simp) | exact hwf_nn | exact hwf_raw | skip)
    inext; isplitl [Hun_ret]; { iexact Hun_ret }; isplitl [Hpt6]; { iexact Hpt6 }; iintro Hpret Hpt6; dsimp only
    iapply (step_dead_pts env TermPost tid (callers ++ [caller_fr]) func locs3 (.BackToCaller (some nb) ub caller_ret_ptr) up t6 pt6 (.Ptr (.Raw mk)) (.Ptr (thin_ptr.widen ptrMeta)) id6 rsz ral b7 _ [(ret, ret_ptr), (a0, p0)]) <;> (first | exact hbb7 | rfl | exact hft6 | exact hlay_raw | exact hprov6 | exact hsorted3 | exact hperm3 | skip)
    isplitl [Htok6]; { iexact Htok6 }; isplitl [Hpt6]; { iexact Hpt6 }; iintro %locs4 %⟨hsorted4, hperm4⟩; iapply (step_ret_1arg hwide env TermPost tid caller_fr func callers up ret a0 ret_ptr p0 caller_ret_ptr nb ub (.Ptr (.Raw mk)) (nonNullTy mk) (.Ptr (thin_ptr.widen ptrMeta)) (.Ptr (thin_ptr.widen ptrMeta)) id_ret id0 rsz rsz ral ral b7 _ locs4 hret hfret hfa0 hlay_raw hlay_nn hno_nn hwf_nn hprov_ret hprov0 hsorted4 hperm4 _ hbb7 rfl rfl); iframe Htok_ret Hpret Htok0 Hp0 HdstU Hcont

/-- `NonNull::cast` (`arc mono #77`, `bbs=4`): calls `NonNull::as_ptr` then transmutes to destination `NonNull<U>`. -/
theorem live_fn_spec_nonNull_cast {T : Type} [Target T] {hlc : HasLC} {GF : BundledGFunctors} [InvGS_gen hlc GF]
    [BasicMemGS T GF] [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF] (hwide : Target.WidePtrWf T) (env : GlobalEnv (BasicMem T)) (TermPost : TerminationInfo → IProp GF) (func asPtrFn : Function) (asPtrName : FnName) (ret a0 t2 t3 t4 t5 : LocalName) (b0 b1 b2 b3 : BbName) (thin_ptr : ThinPointer (BasicProvenance Unit))
    (hwf : func.Wf T env.prog) (hargs : func.args = [a0]) (hret : func.ret = ret) (hstart : func.start = b0) (hdist_2r : t2 ≠ ret) (hdist_2a : t2 ≠ a0) (hdist_3r : t3 ≠ ret) (hdist_3a : t3 ≠ a0) (hdist_32 : t3 ≠ t2) (hdist_4r : t4 ≠ ret) (hdist_4a : t4 ≠ a0) (hdist_42 : t4 ≠ t2) (hdist_43 : t4 ≠ t3) (hdist_5r : t5 ≠ ret) (hdist_5a : t5 ≠ a0) (hdist_52 : t5 ≠ t2) (hdist_53 : t5 ≠ t3) (hdist_54 : t5 ≠ t4)
    (hfret : func.locals.get ret = some (nonNullTy .None)) (hfa0 : func.locals.get a0 = some (nonNullTy .None)) (hft2 : func.locals.get t2 = some (.Ptr (.Raw .None))) (hft3 : func.locals.get t3 = some (.Ptr (.Raw .None))) (hft4 : func.locals.get t4 = some (.Ptr (.Raw .None))) (hft5 : func.locals.get t5 = some (nonNullTy .None))
    (hbb0 : func.blocks.get b0 = some ⟨[.Validate (.Local a0) true, .StorageLive t2, .StorageLive t3, .StorageLive t4, .StorageLive t5, .Assign (.Local t5) (.Load (.Local a0))],
      .Call (.Constant (.FnPointer asPtrName) (.Ptr .FnPtr)) func.calling_convention [.InPlace (.Local t5)] (.Local t4) (some b3) (some b2), .Regular⟩)
    (hbb3 : func.blocks.get b3 = some ⟨[], .Goto b1, .Regular⟩)
    (hbb1 : func.blocks.get b1 = some ⟨[.StorageDead t5, .Assign (.Local t3) (.UnOp (.Cast (.Transmute (.Ptr (.Raw .None)))) (.Load (.Local t4))),
      .Assign (.Local t2) (.Load (.Local t3)), .StorageDead t4, .Assign (.Local ret) (.UnOp (.Cast (.Transmute (nonNullTy .None))) (.Load (.Local t2))), .StorageDead t3, .StorageDead t2], .Return, .Regular⟩)
    (asPtrPtr : ThinPointer (BasicProvenance Unit)) (hAsPtr : env.fn_ptrs.get asPtrName = some asPtrPtr) (hAsFrom : (env.fnFromPtr (.Ptr (asPtrPtr.widen none))).run = .ret (.ok asPtrFn)) (hAsWf : Function.Wf T asPtrFn env.prog) (hAsLocals : asPtrFn.localsValidSize T = true) (hAsConv : func.calling_convention = asPtrFn.calling_convention) (hAsRet : asPtrFn.locals.get asPtrFn.ret = some (.Ptr (.Raw .None))) (as0 : LocalName) (hAsArgs : asPtrFn.args = [as0]) (hAsA0 : asPtrFn.locals.get as0 = some (nonNullTy .None)) :
    live_fn_spec env TermPost asPtrFn (fun args => iprop(⌜args = [(.Ptr (thin_ptr.widen none), nonNullTy .None)] ∧ SpecInt.inBounds thin_ptr.addr .Unsigned (Target.ptrSize T) = true⌝))
      (fun ret_val => iprop(⌜ret_val = .Ptr (thin_ptr.widen none)⌝)) ⊢
      live_fn_spec env TermPost func (fun args => iprop(⌜args = [(.Ptr (thin_ptr.widen none), nonNullTy .None)] ∧ SpecInt.inBounds thin_ptr.addr .Unsigned (Target.ptrSize T) = true ∧ thin_ptr.addr ≠ 0⌝))
        (fun ret_val => iprop(⌜ret_val = .Ptr (thin_ptr.widen none)⌝)) := by
  have hwf_nn := (Function.wf_locals_get hwf hfa0).1; have hwf_raw := (Function.wf_locals_get hwf hft4).1; have hlay_nn : (nonNullTy .None).layout? T = some (.Sized (Target.ptrSize T) (Target.ptrAlign T)) := rfl; have hlay_raw : (Ty.Ptr (.Raw .None)).layout? T = some (.Sized (Target.ptrSize T) (Target.ptrAlign T)) := rfl; have hsz_p := ty_wf_layout_sized_validSize T env.prog (nonNullTy .None) _ _ hwf_nn hlay_nn
  have hno_nn : (nonNullTy .None).hasNoSafePtrs = true := by simp [nonNullTy, Ty.hasNoSafePtrs, PtrType.safePointee]
  have hno_raw : (Ty.Ptr (.Raw .None)).hasNoSafePtrs = true := by simp [Ty.hasNoSafePtrs, PtrType.safePointee]
  iapply (enter_1arg_fn_spec_ctx env TermPost func ret a0 b0 (nonNullTy .None) (nonNullTy .None) (Target.ptrSize T) (Target.ptrSize T) (Target.ptrAlign T) (Target.ptrAlign T)
    (.Ptr (thin_ptr.widen none)) _ _ _ iprop(⌜SpecInt.inBounds thin_ptr.addr .Unsigned (Target.ptrSize T) = true ∧ thin_ptr.addr ≠ 0⌝)
    hargs hret hstart hfret hfa0 hlay_nn hlay_nn (fun _ => by iintro %⟨h0, h1, h2⟩; subst h0; isplitr <;> (first | ipureintro; rfl | ipureintro; exact ⟨h1, h2⟩)))
  intro tid callers caller_fr nb ub caller_ret_ptr up fr_locals ret_ptr p0 id_ret id0 hprov_ret hprov0 hsorted hperm0; iintro ⟨#Has, %⟨haddr, hnz⟩, Htok_ret, Hun_ret, Htok0, Hp0, HdstU, Hcont⟩
  iapply (live_wp_validate_local_noSafePtrs hwide env TermPost _ _ _ _ up _ a0 true (nonNullTy .None) p0 (.Ptr (thin_ptr.widen none))) <;> (first | exact hbb0 | rfl | exact hfa0 | exact sm_get_of_perm_sorted hsorted hperm0 (by simp) | exact hwf_nn | exact hno_nn | skip); inext; isplitl [Hp0]; { iexact Hp0 }; iintro Hp0
  iapply (step_storageLive_perm env TermPost _ _ _ _ up _ t2 (.Ptr (.Raw .None)) (Target.ptrSize T) (Target.ptrAlign T) [(ret, ret_ptr), (a0, p0)]) <;> (first | exact hbb0 | rfl | exact hft2 | exact hlay_raw | exact hsz_p | exact hsorted | exact hperm0 | (intro _ hm; simp [hdist_2r, hdist_2a] at hm) | skip)
  inext; iintro %pt2 %id2 %locs1 %⟨hprov2, _, _, _⟩ %⟨hsorted1, hperm1⟩ Htok2 Hun2; dsimp only
  iapply (step_storageLive_perm env TermPost _ _ _ _ up _ t3 (.Ptr (.Raw .None)) (Target.ptrSize T) (Target.ptrAlign T) [(t2, pt2), (ret, ret_ptr), (a0, p0)]) <;> (first | exact hbb0 | rfl | exact hft3 | exact hlay_raw | exact hsz_p | exact hsorted1 | exact hperm1 | (intro _ hm; simp [hdist_32, hdist_3r, hdist_3a] at hm) | skip)
  inext; iintro %pt3 %id3 %locs2 %⟨hprov3, _, _, _⟩ %⟨hsorted2, hperm2⟩ Htok3 Hun3; dsimp only
  iapply (step_storageLive_perm env TermPost _ _ _ _ up _ t4 (.Ptr (.Raw .None)) (Target.ptrSize T) (Target.ptrAlign T) [(t3, pt3), (t2, pt2), (ret, ret_ptr), (a0, p0)]) <;> (first | exact hbb0 | rfl | exact hft4 | exact hlay_raw | exact hsz_p | exact hsorted2 | exact hperm2 | (intro _ hm; simp [hdist_43, hdist_42, hdist_4r, hdist_4a] at hm) | skip)
  inext; iintro %pt4 %id4 %locs3 %⟨hprov4, _, _, _⟩ %⟨hsorted3, hperm3⟩ Htok4 Hun4; dsimp only
  iapply (step_live_load_noSafe hwide env TermPost tid (callers ++ [caller_fr]) func locs3 (.BackToCaller (some nb) ub caller_ret_ptr) up t5 a0 p0 (nonNullTy .None) (.Ptr (thin_ptr.widen none)) (Target.ptrSize T) (Target.ptrAlign T) b0 _ [(t4, pt4), (t3, pt3), (t2, pt2), (ret, ret_ptr), (a0, p0)]) <;> (first | exact hbb0 | rfl | exact hft5 | exact hfa0 | exact hlay_nn | exact hsz_p | exact hwf_nn | exact hno_nn | exact hsorted3 | exact hperm3 | (intro _ hm; simp [hdist_54, hdist_53, hdist_52, hdist_5r, hdist_5a] at hm) | (simp; done) | skip)
  isplitl [Hp0]; { iexact Hp0 }; iintro %pt5 %id5 %locs4 %⟨hprov5, hsorted4, hperm4⟩ Htok5 Hpt5 Hp0
  iapply (step_call_1arg_noSafe_ctx hwide env TermPost tid caller_fr func callers up locs4 caller_ret_ptr pt5 pt4 nb ub b0 _ asPtrFn asPtrName asPtrPtr t5 t4 as0 b3 b1 (some b2) [] (nonNullTy .None) (.Ptr (.Raw .None)) (nonNullTy .None) (.Ptr (thin_ptr.widen none)) (fun args => iprop(⌜args = [(.Ptr (thin_ptr.widen none), nonNullTy .None)] ∧ SpecInt.inBounds thin_ptr.addr .Unsigned (Target.ptrSize T) = true⌝)) (fun rv => iprop(⌜rv = .Ptr (thin_ptr.widen none)⌝))) <;>
    (first | exact hbb0 | rfl | exact hft5 | exact hft4 | exact sm_get_of_perm_sorted hsorted4 hperm4 (by simp) | exact hwf_nn | exact hwf_raw | exact hno_nn | exact hno_raw | exact hAsPtr | exact hAsFrom | exact hAsWf | exact hAsLocals | exact hAsConv | exact hAsRet | exact hAsArgs | exact hAsA0 | exact checkAbiCompat_raw_self .None (Or.inl rfl) | exact checkAbiCompat_nonNull_self .None (Or.inl rfl) | exact hbb3 | exact Or.inl rfl | skip)
  inext; isplitl [Hun4]; { iexact Hun4 }; isplitl [Hpt5]; { iexact Hpt5 }; isplitr; { ipureintro; exact ⟨rfl, haddr⟩ }; isplitr; { iexact Has }; iintro %rv %hrv Hun5' Hpt4; subst rv
  iapply (step_dead_uninit env TermPost tid (callers ++ [caller_fr]) func locs4 (.BackToCaller (some nb) ub caller_ret_ptr) up t5 pt5 (nonNullTy .None) id5 (Target.ptrSize T) (Target.ptrAlign T) b1 _ [(t4, pt4), (t3, pt3), (t2, pt2), (ret, ret_ptr), (a0, p0)]) <;> (first | exact hbb1 | rfl | exact hft5 | exact hlay_nn | exact hprov5 | exact hsorted4 | exact hperm4 | skip)
  isplitl [Htok5]; { iexact Htok5 }; isplitl [Hun5']; { iexact Hun5' }; iintro %locs5 %⟨hsorted5, hperm5⟩
  iapply (live_wp_assign_transmute_rawPtr_uninit hwide env TermPost _ _ _ _ up _ t3 t4 (.Raw .None) (.Raw .None) pt3 pt4 thin_ptr (.own 1)) <;> (first | exact hbb1 | rfl | exact hft3 | exact hft4 | exact sm_get_of_perm_sorted hsorted5 hperm5 (by simp) | exact hwf_raw | exact (fun (_ : TraitName) (h : PtrType.Raw .None = PtrType.VTablePtr _) => PtrType.noConfusion h) | exact (fun (h : PtrType.Raw .None = PtrType.FnPtr) => PtrType.noConfusion h) | exact haddr | skip)
  inext; isplitl [Hun3]; { iexact Hun3 }; isplitl [Hpt4]; { iexact Hpt4 }; iintro Hpt3 Hpt4; dsimp only
  iapply (live_wp_assign_load_local_uninit hwide env TermPost _ _ _ _ up _ t2 t3 (.Ptr (.Raw .None)) pt2 pt3 (.own 1) (.Ptr (thin_ptr.widen none))) <;> (first | exact hbb1 | rfl | exact hft2 | exact hft3 | exact sm_get_of_perm_sorted hsorted5 hperm5 (by simp) | exact hwf_raw | exact hno_raw | skip)
  inext; isplitl [Hun2]; { iexact Hun2 }; isplitl [Hpt3]; { iexact Hpt3 }; iintro Hpt2 Hpt3; dsimp only
  iapply (step_dead_pts env TermPost tid (callers ++ [caller_fr]) func locs5 (.BackToCaller (some nb) ub caller_ret_ptr) up t4 pt4 (.Ptr (.Raw .None)) (.Ptr (thin_ptr.widen none)) id4 (Target.ptrSize T) (Target.ptrAlign T) b1 _ [(t3, pt3), (t2, pt2), (ret, ret_ptr), (a0, p0)]) <;> (first | exact hbb1 | rfl | exact hft4 | exact hlay_raw | exact hprov4 | exact hsorted5 | exact hperm5 | skip)
  isplitl [Htok4]; { iexact Htok4 }; isplitl [Hpt4]; { iexact Hpt4 }; iintro %locs6 %⟨hsorted6, hperm6⟩
  iapply (live_wp_assign_transmute_raw_to_nonNull_uninit hwide env TermPost _ _ _ _ up _ ret t2 .None (nonNullTy .None) ret_ptr pt2 thin_ptr none (.own 1) rfl (Or.inl rfl) rfl haddr hnz) <;> (first | exact hbb1 | rfl | exact hfret | exact hft2 | exact sm_get_of_perm_sorted hsorted6 hperm6 (by simp) | exact hwf_nn | exact hwf_raw | skip)
  inext; isplitl [Hun_ret]; { iexact Hun_ret }; isplitl [Hpt2]; { iexact Hpt2 }; iintro Hpret Hpt2; dsimp only
  iapply (step_dead_pts env TermPost tid (callers ++ [caller_fr]) func locs6 (.BackToCaller (some nb) ub caller_ret_ptr) up t3 pt3 (.Ptr (.Raw .None)) (.Ptr (thin_ptr.widen none)) id3 (Target.ptrSize T) (Target.ptrAlign T) b1 _ [(t2, pt2), (ret, ret_ptr), (a0, p0)]) <;> (first | exact hbb1 | rfl | exact hft3 | exact hlay_raw | exact hprov3 | exact hsorted6 | exact hperm6 | skip)
  isplitl [Htok3]; { iexact Htok3 }; isplitl [Hpt3]; { iexact Hpt3 }; iintro %locs7 %⟨hsorted7, hperm7⟩
  iapply (step_dead_pts env TermPost tid (callers ++ [caller_fr]) func locs7 (.BackToCaller (some nb) ub caller_ret_ptr) up t2 pt2 (.Ptr (.Raw .None)) (.Ptr (thin_ptr.widen none)) id2 (Target.ptrSize T) (Target.ptrAlign T) b1 _ [(ret, ret_ptr), (a0, p0)]) <;> (first | exact hbb1 | rfl | exact hft2 | exact hlay_raw | exact hprov2 | exact hsorted7 | exact hperm7 | skip)
  isplitl [Htok2]; { iexact Htok2 }; isplitl [Hpt2]; { iexact Hpt2 }; iintro %locs8 %⟨hsorted8, hperm8⟩; iapply (step_ret_1arg hwide env TermPost tid caller_fr func callers up ret a0 ret_ptr p0 caller_ret_ptr nb ub (nonNullTy .None) (nonNullTy .None) (.Ptr (thin_ptr.widen none)) (.Ptr (thin_ptr.widen none)) id_ret id0 (Target.ptrSize T) (Target.ptrSize T) (Target.ptrAlign T) (Target.ptrAlign T) b1 _ locs8 hret hfret hfa0 hlay_nn hlay_nn hno_nn hwf_nn hprov_ret hprov0 hsorted8 hperm8 _ hbb1 rfl rfl); iframe Htok_ret Hpret Htok0 Hp0 HdstU Hcont

/-- Generic 4-BB 1-arg `noSafePtrs` call wrapper. -/
theorem live_fn_spec_1arg_call_wrap
    {T : Type} [Target T] {hlc : HasLC} {GF : BundledGFunctors} [InvGS_gen hlc GF] [BasicMemGS T GF] [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF] (hwide : Target.WidePtrWf T)
    (env : GlobalEnv (BasicMem T)) (TermPost : TerminationInfo → IProp GF) (func calleeFn : Function) (calleeName : FnName) (ret a0 tmp c0 : LocalName) (b0 b1 b2 b3 : BbName) (a0Ty retTy c0Ty : Ty) (asz rsz : Size) (aal ral : Align) (inVal outVal : MrValue) (b3_stmts : List Statement) (Pre_fn Pre_c : SpecList (MrValue × Ty) → IProp GF) (Post_c : MrValue → IProp GF)
    (hwf : func.Wf T env.prog) (hargs : func.args = [a0]) (hret : func.ret = ret) (hstart : func.start = b0) (_hdist_ar : a0 ≠ ret) (hdist_tr : tmp ≠ ret) (hdist_ta : tmp ≠ a0) (hfret : func.locals.get ret = some retTy) (hfa0 : func.locals.get a0 = some a0Ty) (hftmp : func.locals.get tmp = some a0Ty) (hlay_a : a0Ty.layout? T = some (.Sized asz aal)) (hlay_r : retTy.layout? T = some (.Sized rsz ral)) (hno_a : a0Ty.hasNoSafePtrs = true) (hno_r : retTy.hasNoSafePtrs = true)
    (hbb0 : func.blocks.get b0 = some ⟨[.Validate (.Local a0) true, .StorageLive tmp, .Assign (.Local tmp) (.Load (.Local a0))],
      .Call (.Constant (.FnPointer calleeName) (.Ptr .FnPtr)) func.calling_convention [.InPlace (.Local tmp)] (.Local ret) (some b3) (some b2), .Regular⟩)
    (hbb3 : func.blocks.get b3 = some ⟨b3_stmts, .Goto b1, .Regular⟩) (hb3 : b3_stmts = [] ∨ b3_stmts = [.Validate (.Local ret) false]) (hbb1 : func.blocks.get b1 = some ⟨[.StorageDead tmp], .Return, .Regular⟩) (calleePtr : ThinPointer (BasicProvenance Unit)) (hCPtr : env.fn_ptrs.get calleeName = some calleePtr) (hCFrom : (env.fnFromPtr (.Ptr (calleePtr.widen none))).run = .ret (.ok calleeFn)) (hCWf : Function.Wf T calleeFn env.prog) (hCLocals : calleeFn.localsValidSize T = true) (hCConv : func.calling_convention = calleeFn.calling_convention) (hCRet : calleeFn.locals.get calleeFn.ret = some retTy)
    (hCArgs : calleeFn.args = [c0]) (hCA0 : calleeFn.locals.get c0 = some c0Ty) (hcompat_r : checkAbiCompatibility retTy retTy = .ret true) (hcompat_a : checkAbiCompatibility a0Ty c0Ty = .ret true) (Hpre_link : ∀ args, Pre_fn args ⊢ ⌜args = [(inVal, a0Ty)]⌝ ∗ Pre_c [(inVal, a0Ty)]) (Hpost_link : ∀ rv, Post_c rv ⊢ ⌜rv = outVal⌝) :
    live_fn_spec env TermPost calleeFn Pre_c Post_c ⊢
      live_fn_spec env TermPost func Pre_fn (fun ret_val => iprop(⌜ret_val = outVal⌝)) := by
  have hwf_a := (Function.wf_locals_get hwf hfa0).1; have hwf_r := (Function.wf_locals_get hwf hfret).1; have hsz_a := ty_wf_layout_sized_validSize T env.prog a0Ty asz aal hwf_a hlay_a; iapply (enter_1arg_fn_spec_ctx env TermPost func ret a0 b0 a0Ty retTy asz rsz aal ral inVal Pre_fn (fun ret_val => iprop(⌜ret_val = outVal⌝)) (live_fn_spec env TermPost calleeFn Pre_c Post_c) (Pre_c [(inVal, a0Ty)]) hargs hret hstart hfret hfa0 hlay_a hlay_r Hpre_link)
  intro tid callers caller_fr nb ub caller_ret_ptr up fr_locals ret_ptr p0 id_ret id0 hprov_ret hprov0 hsorted hperm0
  iintro ⟨#Hcal, Hpre, Htok_ret, Hun_ret, Htok0, Hp0, HdstU, Hcont⟩; iapply (live_wp_validate_local_noSafePtrs hwide env TermPost _ _ _ _ up _ a0 true a0Ty p0 inVal) <;> (first | exact hbb0 | rfl | exact hfa0 | exact sm_get_of_perm_sorted hsorted hperm0 (by simp) | exact hwf_a | exact hno_a | skip)
  inext; isplitl [Hp0]; { iexact Hp0 }; iintro Hp0
  iapply (step_live_load_noSafe hwide env TermPost tid (callers ++ [caller_fr]) func fr_locals (.BackToCaller (some nb) ub caller_ret_ptr) up tmp a0 p0 a0Ty inVal asz aal b0 _ [(ret, ret_ptr), (a0, p0)]) <;> (first | exact hbb0 | rfl | exact hftmp | exact hfa0 | exact hlay_a | exact hsz_a | exact hwf_a | exact hno_a | exact hsorted | exact hperm0 | (intro _ hm; simp [hdist_tr, hdist_ta] at hm) | (simp; done) | skip)
  isplitl [Hp0]; { iexact Hp0 }; iintro %ptmp %idtmp %locs1 %⟨hprov_tmp, hsorted1, hperm1⟩ Htok_tmp Hptmp Hp0
  iapply (step_call_1arg_noSafe_ctx hwide env TermPost tid caller_fr func callers up locs1 caller_ret_ptr ptmp ret_ptr nb ub b0 _ calleeFn calleeName calleePtr tmp ret c0 b3 b1 (some b2) b3_stmts a0Ty retTy c0Ty inVal Pre_c Post_c) <;>
    (first | exact hbb0 | rfl | exact hftmp | exact hfret | exact sm_get_of_perm_sorted hsorted1 hperm1 (by simp) | exact hwf_a | exact hwf_r | exact hno_a | exact hno_r | exact hCPtr | exact hCFrom | exact hCWf | exact hCLocals | exact hCConv | exact hCRet | exact hCArgs | exact hCA0 | exact hcompat_r | exact hcompat_a | exact hbb3 | exact hb3 | skip)
  inext; isplitl [Hun_ret]; { iexact Hun_ret }; isplitl [Hptmp]; { iexact Hptmp }; isplitl [Hpre]; { iexact Hpre }; isplitr; { iexact Hcal }; iintro %rv Hpost Huntmp' Hpret; ihave %hrv := Hpost_link rv $$ Hpost; subst rv
  iapply (step_dead_uninit env TermPost tid (callers ++ [caller_fr]) func locs1 (.BackToCaller (some nb) ub caller_ret_ptr) up tmp ptmp a0Ty idtmp asz aal b1 _ [(ret, ret_ptr), (a0, p0)]) <;> (first | exact hbb1 | rfl | exact hftmp | exact hlay_a | exact hprov_tmp | exact hsorted1 | exact hperm1 | skip)
  isplitl [Htok_tmp]; { iexact Htok_tmp }; isplitl [Huntmp']; { iexact Huntmp' }; iintro %locs2 %⟨hsorted2, hperm2⟩; iapply (step_ret_1arg hwide env TermPost tid caller_fr func callers up ret a0 ret_ptr p0 caller_ret_ptr nb ub a0Ty retTy inVal outVal id_ret id0 asz rsz aal ral b1 _ locs2 hret hfret hfa0 hlay_a hlay_r hno_r hwf_r hprov_ret hprov0 hsorted2 hperm2 _ hbb1 rfl rfl); iframe Htok_ret Hpret Htok0 Hp0 HdstU Hcont

/-- `NonNull::as_non_null_ptr` (`containers #45` / `arc #50`, `bbs=4`): calls `NonNull::cast`. -/
theorem live_fn_spec_nonNull_as_non_null_ptr
    {T : Type} [Target T] {hlc : HasLC} {GF : BundledGFunctors} [InvGS_gen hlc GF] [BasicMemGS T GF] [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF] (hwide : Target.WidePtrWf T)
    (env : GlobalEnv (BasicMem T)) (TermPost : TerminationInfo → IProp GF) (func castFn : Function) (castName : FnName) (ret a0 tmp c0 : LocalName) (b0 b1 b2 b3 : BbName) (thin_ptr : ThinPointer (BasicProvenance Unit)) (count : Int) (b3_stmts : List Statement) (hwf : func.Wf T env.prog) (hargs : func.args = [a0]) (hret : func.ret = ret) (hstart : func.start = b0) (hdist_ar : a0 ≠ ret) (hdist_tr : tmp ≠ ret) (hdist_ta : tmp ≠ a0) (hfret : func.locals.get ret = some (nonNullTy .None)) (hfa0 : func.locals.get a0 = some (nonNullTy .ElementCount)) (hftmp : func.locals.get tmp = some (nonNullTy .ElementCount))
    (hbb0 : func.blocks.get b0 = some ⟨[.Validate (.Local a0) true, .StorageLive tmp, .Assign (.Local tmp) (.Load (.Local a0))],
      .Call (.Constant (.FnPointer castName) (.Ptr .FnPtr)) func.calling_convention [.InPlace (.Local tmp)] (.Local ret) (some b3) (some b2), .Regular⟩)
    (hbb3 : func.blocks.get b3 = some ⟨b3_stmts, .Goto b1, .Regular⟩) (hb3 : b3_stmts = [] ∨ b3_stmts = [.Validate (.Local ret) false]) (hbb1 : func.blocks.get b1 = some ⟨[.StorageDead tmp], .Return, .Regular⟩)
    (castPtr : ThinPointer (BasicProvenance Unit)) (hPtr : env.fn_ptrs.get castName = some castPtr) (hFrom : (env.fnFromPtr (.Ptr (castPtr.widen none))).run = .ret (.ok castFn)) (hWf : Function.Wf T castFn env.prog) (hLoc : castFn.localsValidSize T = true) (hConv : func.calling_convention = castFn.calling_convention) (hCRet : castFn.locals.get castFn.ret = some (nonNullTy .None)) (hCArgs : castFn.args = [c0]) (hCA0 : castFn.locals.get c0 = some (nonNullTy .ElementCount)) :
    live_fn_spec env TermPost castFn
        (fun args => iprop(⌜args = [(.Ptr (thin_ptr.widen (some (.ElementCount count))), nonNullTy .ElementCount)] ∧
          SpecInt.inBounds thin_ptr.addr .Unsigned (Target.ptrSize T) = true ∧ thin_ptr.addr ≠ 0⌝))
        (fun ret_val => iprop(⌜ret_val = .Ptr (thin_ptr.widen none)⌝)) ⊢
      live_fn_spec env TermPost func
        (fun args => iprop(⌜args = [(.Ptr (thin_ptr.widen (some (.ElementCount count))), nonNullTy .ElementCount)] ∧
          SpecInt.inBounds thin_ptr.addr .Unsigned (Target.ptrSize T) = true ∧ thin_ptr.addr ≠ 0⌝))
        (fun ret_val => iprop(⌜ret_val = .Ptr (thin_ptr.widen none)⌝)) :=
  live_fn_spec_1arg_call_wrap hwide env TermPost func castFn castName ret a0 tmp c0 b0 b1 b2 b3
    (nonNullTy .ElementCount) (nonNullTy .None) (nonNullTy .ElementCount) ((Target.ptrSize T).mulNat 2) (Target.ptrSize T) (Target.ptrAlign T) (Target.ptrAlign T) (.Ptr (thin_ptr.widen (some (.ElementCount count)))) (.Ptr (thin_ptr.widen none)) b3_stmts
    _ _ _ hwf hargs hret hstart hdist_ar hdist_tr hdist_ta hfret hfa0 hftmp (nonNullTy_layout?_elem T) (nonNullTy_layout?_none T)
    (by simp [nonNullTy, Ty.hasNoSafePtrs, PtrType.safePointee]) (by simp [nonNullTy, Ty.hasNoSafePtrs, PtrType.safePointee])
    hbb0 hbb3 hb3 hbb1 castPtr hPtr hFrom hWf hLoc hConv hCRet hCArgs hCA0
    (checkAbiCompat_nonNull_self .None (Or.inl rfl)) (checkAbiCompat_nonNull_self .ElementCount (Or.inr rfl)) (fun _ => by iintro %⟨h0, h1, h2⟩; subst h0; isplitr <;> (first | ipureintro; rfl | ipureintro; exact ⟨rfl, h1, h2⟩)) (fun _ => .rfl)

private theorem enter_2arg_fn_spec_ctx
    {T : Type} [Target T] {hlc : HasLC} {GF : BundledGFunctors} [InvGS_gen hlc GF] [BasicMemGS T GF] [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF] (env : GlobalEnv (BasicMem T)) (TermPost : TerminationInfo → IProp GF)
    (func : Function) (ret a0 a1 : LocalName) (b0 : BbName) (a0Ty a1Ty retTy : Ty) (a0sz a1sz rsz : Size) (a0al a1al ral : Align) (inVal0 inVal1 : MrValue) (Pre : SpecList (MrValue × Ty) → IProp GF) (Post : MrValue → IProp GF) (Δ Extra : IProp GF) [Persistent Δ] (hargs : func.args = [a0, a1]) (hret : func.ret = ret) (hstart : func.start = b0) (hfret : func.locals.get ret = some retTy) (hfa0 : func.locals.get a0 = some a0Ty) (hfa1 : func.locals.get a1 = some a1Ty)
    (hlay_a0 : a0Ty.layout? T = some (.Sized a0sz a0al)) (hlay_a1 : a1Ty.layout? T = some (.Sized a1sz a1al)) (hlay_r : retTy.layout? T = some (.Sized rsz ral)) (Hpre_link : ∀ args, Pre args ⊢ ⌜args = [(inVal0, a0Ty), (inVal1, a1Ty)]⌝ ∗ Extra)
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
  iapply enter_fn_spec_ctx; intro tid callers caller_fr nb ub caller_ret_ptr up fr_locals ret_ptr arg_ptrs args callee_ret_ty hret_ty hperm hlen1 hlen2 hsorted callee_fr; rw [hret, hfret] at hret_ty; cases hret_ty; iintro ⟨#HΔ, Hpre, Hret_fr, Hargs_fr, HdstU, Hcont⟩; icases (Hpre_link args) $$ Hpre with ⟨%hargs_eq, Hext⟩; subst hargs_eq
  rcases arg_ptrs with _ | ⟨p0, _ | ⟨p1, _ | _⟩⟩
  · cases hlen2
  · simp only [List.length_cons, List.length_nil] at hlen2; omega
  · icases live_frame_ret_pts_unpack env callee_fr ret_ptr retTy rsz ral hlay_r $$ Hret_fr with ⟨%id_ret, %⟨_, hprov_ret, _, _⟩, Htok_ret, Hun_ret⟩; icases live_frame_args_pts_cons env callee_fr func.args a0 [a1] hargs p0 [p1] (inVal0, a0Ty) [(inVal1, a1Ty)] $$ Hargs_fr with ⟨Harg0, Hargs_tl⟩; icases live_frame_args_pts_cons env callee_fr [a1] a1 [] rfl p1 [] (inVal1, a1Ty) [] $$ Hargs_tl with ⟨Harg1, _⟩
    icases live_frame_arg_pts_unpack env callee_fr a0 p0 inVal0 a0Ty a0Ty a0sz a0al hfa0 hlay_a0 $$ Harg0 with ⟨%id0, %⟨_, _, hprov0, _, _, _⟩, Htok0, Hp0⟩; icases live_frame_arg_pts_unpack env callee_fr a1 p1 inVal1 a1Ty a1Ty a1sz a1al hfa1 hlay_a1 $$ Harg1 with ⟨%id1, %⟨_, _, hprov1, _, _, _⟩, Htok1, Hp1⟩
    have hperm0 : List.Perm fr_locals.entries [(ret, ret_ptr), (a0, p0), (a1, p1)] := by simpa [hret, hargs] using hperm
    dsimp only [callee_fr]; rw [hstart]; iapply (Henter tid callers caller_fr nb ub caller_ret_ptr up fr_locals ret_ptr p0 p1 id_ret id0 id1 hprov_ret hprov0 hprov1 hsorted hperm0); iframe HΔ Hext Htok_ret Hun_ret Htok0 Hp0 Htok1 Hp1 HdstU Hcont
  · simp only [List.length_cons, List.length_nil] at hlen2; omega

/-- Generic 4-BB 2-arg `noSafePtrs` call wrapper. -/
theorem live_fn_spec_2arg_call_wrap
    {T : Type} [Target T] {hlc : HasLC} {GF : BundledGFunctors} [InvGS_gen hlc GF] [BasicMemGS T GF] [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF] (hwide : Target.WidePtrWf T)
    (env : GlobalEnv (BasicMem T)) (TermPost : TerminationInfo → IProp GF) (func calleeFn : Function) (calleeName : FnName) (ret a0 a1 t0 t1 c0 c1 : LocalName) (b0 b1 b2 b3 : BbName) (a0Ty a1Ty retTy c0Ty c1Ty : Ty) (a0sz a1sz rsz : Size) (a0al a1al ral : Align) (inVal0 inVal1 outVal : MrValue) (b3_stmts : List Statement) (Pre_fn Pre_c : SpecList (MrValue × Ty) → IProp GF) (Post_c : MrValue → IProp GF)
    (hwf : func.Wf T env.prog) (hargs : func.args = [a0, a1]) (hret : func.ret = ret) (hstart : func.start = b0) (hdist_0r : t0 ≠ ret) (hdist_0a0 : t0 ≠ a0) (hdist_0a1 : t0 ≠ a1) (hdist_1r : t1 ≠ ret) (hdist_1a0 : t1 ≠ a0) (hdist_1a1 : t1 ≠ a1) (hdist_10 : t1 ≠ t0) (hfret : func.locals.get ret = some retTy) (hfa0 : func.locals.get a0 = some a0Ty) (hfa1 : func.locals.get a1 = some a1Ty)
    (hft0 : func.locals.get t0 = some a0Ty) (hft1 : func.locals.get t1 = some a1Ty) (hlay_a0 : a0Ty.layout? T = some (.Sized a0sz a0al)) (hlay_a1 : a1Ty.layout? T = some (.Sized a1sz a1al)) (hlay_r : retTy.layout? T = some (.Sized rsz ral)) (hno_a0 : a0Ty.hasNoSafePtrs = true) (hno_a1 : a1Ty.hasNoSafePtrs = true) (hno_r : retTy.hasNoSafePtrs = true)
    (hbb0 : func.blocks.get b0 = some ⟨[.Validate (.Local a0) true, .Validate (.Local a1) true,
       .StorageLive t0, .Assign (.Local t0) (.Load (.Local a0)), .StorageLive t1, .Assign (.Local t1) (.Load (.Local a1))],
      .Call (.Constant (.FnPointer calleeName) (.Ptr .FnPtr)) func.calling_convention [.InPlace (.Local t0), .InPlace (.Local t1)] (.Local ret) (some b3) (some b2), .Regular⟩)
    (hbb3 : func.blocks.get b3 = some ⟨b3_stmts, .Goto b1, .Regular⟩) (hb3 : b3_stmts = [] ∨ b3_stmts = [.Validate (.Local ret) false]) (hbb1 : func.blocks.get b1 = some ⟨[.StorageDead t1, .StorageDead t0], .Return, .Regular⟩)
    (calleePtr : ThinPointer (BasicProvenance Unit)) (hCPtr : env.fn_ptrs.get calleeName = some calleePtr) (hCFrom : (env.fnFromPtr (.Ptr (calleePtr.widen none))).run = .ret (.ok calleeFn)) (hCWf : Function.Wf T calleeFn env.prog) (hCLocals : calleeFn.localsValidSize T = true) (hCConv : func.calling_convention = calleeFn.calling_convention) (hCRet : calleeFn.locals.get calleeFn.ret = some retTy) (hCArgs : calleeFn.args = [c0, c1]) (hCA0 : calleeFn.locals.get c0 = some c0Ty) (hCA1 : calleeFn.locals.get c1 = some c1Ty)
    (hcompat_r : checkAbiCompatibility retTy retTy = .ret true) (hcompat_a0 : checkAbiCompatibility a0Ty c0Ty = .ret true) (hcompat_a1 : checkAbiCompatibility a1Ty c1Ty = .ret true) (Hpre_link : ∀ args, Pre_fn args ⊢ ⌜args = [(inVal0, a0Ty), (inVal1, a1Ty)]⌝ ∗ Pre_c [(inVal0, a0Ty), (inVal1, a1Ty)]) (Hpost_link : ∀ rv, Post_c rv ⊢ ⌜rv = outVal⌝) :
    live_fn_spec env TermPost calleeFn Pre_c Post_c ⊢
      live_fn_spec env TermPost func Pre_fn (fun ret_val => iprop(⌜ret_val = outVal⌝)) := by
  have hwf_a0 := (Function.wf_locals_get hwf hfa0).1; have hwf_a1 := (Function.wf_locals_get hwf hfa1).1; have hwf_r := (Function.wf_locals_get hwf hfret).1; have hsz_a0 := ty_wf_layout_sized_validSize T env.prog a0Ty a0sz a0al hwf_a0 hlay_a0; have hsz_a1 := ty_wf_layout_sized_validSize T env.prog a1Ty a1sz a1al hwf_a1 hlay_a1
  iapply (enter_2arg_fn_spec_ctx env TermPost func ret a0 a1 b0 a0Ty a1Ty retTy a0sz a1sz rsz a0al a1al ral inVal0 inVal1 Pre_fn (fun ret_val => iprop(⌜ret_val = outVal⌝)) (live_fn_spec env TermPost calleeFn Pre_c Post_c) (Pre_c [(inVal0, a0Ty), (inVal1, a1Ty)]) hargs hret hstart hfret hfa0 hfa1 hlay_a0 hlay_a1 hlay_r Hpre_link); intro tid callers caller_fr nb ub caller_ret_ptr up fr_locals ret_ptr p0 p1 id_ret id0 id1 hprov_ret hprov0 hprov1 hsorted hperm0
  iintro ⟨#Hcal, Hpre, Htok_ret, Hun_ret, Htok0, Hp0, Htok1, Hp1, HdstU, Hcont⟩; iapply (live_wp_validate_local_noSafePtrs hwide env TermPost _ _ _ _ up _ a0 true a0Ty p0 inVal0) <;> (first | exact hbb0 | rfl | exact hfa0 | exact sm_get_of_perm_sorted hsorted hperm0 (by simp) | exact hwf_a0 | exact hno_a0 | skip)
  inext; isplitl [Hp0]; { iexact Hp0 }; iintro Hp0; iapply (live_wp_validate_local_noSafePtrs hwide env TermPost _ _ _ _ up _ a1 true a1Ty p1 inVal1) <;> (first | exact hbb0 | rfl | exact hfa1 | exact sm_get_of_perm_sorted hsorted hperm0 (by simp) | exact hwf_a1 | exact hno_a1 | skip)
  inext; isplitl [Hp1]; { iexact Hp1 }; iintro Hp1
  iapply (step_live_load_noSafe hwide env TermPost tid (callers ++ [caller_fr]) func fr_locals (.BackToCaller (some nb) ub caller_ret_ptr) up t0 a0 p0 a0Ty inVal0 a0sz a0al b0 _ [(ret, ret_ptr), (a0, p0), (a1, p1)]) <;> (first | exact hbb0 | rfl | exact hft0 | exact hfa0 | exact hlay_a0 | exact hsz_a0 | exact hwf_a0 | exact hno_a0 | exact hsorted | exact hperm0 | (intro _ hm; simp [hdist_0r, hdist_0a0, hdist_0a1] at hm) | (simp; done) | skip)
  isplitl [Hp0]; { iexact Hp0 }; iintro %pt0 %id_t0 %locs1 %⟨hprov_t0, hsorted1, hperm1⟩ Htok_t0 Hpt0 Hp0
  iapply (step_live_load_noSafe hwide env TermPost tid (callers ++ [caller_fr]) func locs1 (.BackToCaller (some nb) ub caller_ret_ptr) up t1 a1 p1 a1Ty inVal1 a1sz a1al b0 _ [(t0, pt0), (ret, ret_ptr), (a0, p0), (a1, p1)]) <;> (first | exact hbb0 | rfl | exact hft1 | exact hfa1 | exact hlay_a1 | exact hsz_a1 | exact hwf_a1 | exact hno_a1 | exact hsorted1 | exact hperm1 | (intro _ hm; simp [hdist_10, hdist_1r, hdist_1a0, hdist_1a1] at hm) | (simp; done) | skip)
  isplitl [Hp1]; { iexact Hp1 }; iintro %pt1 %id_t1 %locs2 %⟨hprov_t1, hsorted2, hperm2⟩ Htok_t1 Hpt1 Hp1
  iapply (step_call_2arg_noSafe_ctx hwide env TermPost tid caller_fr func callers up locs2 caller_ret_ptr pt0 pt1 ret_ptr nb ub b0 _ calleeFn calleeName calleePtr t0 t1 ret c0 c1 b3 b1 (some b2) b3_stmts a0Ty a1Ty retTy c0Ty c1Ty inVal0 inVal1 Pre_c Post_c) <;>
    (first | exact hbb0 | rfl | exact hft0 | exact hft1 | exact hfret | exact sm_get_of_perm_sorted hsorted2 hperm2 (by simp) | exact hwf_a0 | exact hwf_a1 | exact hwf_r | exact hno_a0 | exact hno_a1 | exact hno_r | exact hCPtr | exact hCFrom | exact hCWf | exact hCLocals | exact hCConv | exact hCRet | exact hCArgs | exact hCA0 | exact hCA1 | exact hcompat_r | exact hcompat_a0 | exact hcompat_a1 | exact hbb3 | exact hb3 | skip)
  inext; isplitl [Hun_ret]; { iexact Hun_ret }; isplitl [Hpt0]; { iexact Hpt0 }; isplitl [Hpt1]; { iexact Hpt1 }; isplitl [Hpre]; { iexact Hpre }; isplitr; { iexact Hcal }; iintro %rv Hpost Hunt0' Hunt1' Hpret; ihave %hrv := Hpost_link rv $$ Hpost; subst rv
  iapply (step_dead_uninit env TermPost tid (callers ++ [caller_fr]) func locs2 (.BackToCaller (some nb) ub caller_ret_ptr) up t1 pt1 a1Ty id_t1 a1sz a1al b1 _ [(t0, pt0), (ret, ret_ptr), (a0, p0), (a1, p1)]) <;> (first | exact hbb1 | rfl | exact hft1 | exact hlay_a1 | exact hprov_t1 | exact hsorted2 | exact hperm2 | skip)
  isplitl [Htok_t1]; { iexact Htok_t1 }; isplitl [Hunt1']; { iexact Hunt1' }; iintro %locs3 %⟨hsorted3, hperm3⟩
  iapply (step_dead_uninit env TermPost tid (callers ++ [caller_fr]) func locs3 (.BackToCaller (some nb) ub caller_ret_ptr) up t0 pt0 a0Ty id_t0 a0sz a0al b1 _ [(ret, ret_ptr), (a0, p0), (a1, p1)]) <;> (first | exact hbb1 | rfl | exact hft0 | exact hlay_a0 | exact hprov_t0 | exact hsorted3 | exact hperm3 | skip)
  isplitl [Htok_t0]; { iexact Htok_t0 }; isplitl [Hunt0']; { iexact Hunt0' }; iintro %locs4 %⟨hsorted4, hperm4⟩; iapply (step_ret_2arg hwide env TermPost tid caller_fr func callers up ret a0 a1 ret_ptr p0 p1 caller_ret_ptr nb ub a0Ty a1Ty retTy inVal0 inVal1 outVal id_ret id0 id1 a0sz a1sz rsz a0al a1al ral b1 _ locs4 hret hfret hfa0 hfa1 hlay_a0 hlay_a1 hlay_r hno_r hwf_r hprov_ret hprov0 hprov1 hsorted4 hperm4 _ hbb1 rfl rfl); iframe Htok_ret Hpret Htok0 Hp0 Htok1 Hp1 HdstU Hcont

/-- `mut_ptr::cast` (3-temporary Charon lowering, `bbs=1`). -/
theorem live_fn_spec_mutPtr_cast_3tmp
    {T : Type} [Target T] {hlc : HasLC} {GF : BundledGFunctors} [InvGS_gen hlc GF] [BasicMemGS T GF] [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF] (hwide : Target.WidePtrWf T)
    (env : GlobalEnv (BasicMem T)) (TermPost : TerminationInfo → IProp GF) (func : Function) (ret a0 t1 t2 t3 : LocalName) (b0 : BbName) (src_ptr_ty dst_ptr_ty : PtrType) (thin_ptr : ThinPointer (BasicProvenance Unit)) (hsrc_mk : src_ptr_ty.metaKind = .None) (hsrc_safe : src_ptr_ty.safePointee = none) (hdst_mk : dst_ptr_ty.metaKind = .None) (hdst_safe : dst_ptr_ty.safePointee = none)
    (hnot_vt : ∀ tn, dst_ptr_ty ≠ .VTablePtr tn) (hnot_fn : dst_ptr_ty ≠ .FnPtr) (hwf : func.Wf T env.prog) (hargs : func.args = [a0]) (hret : func.ret = ret) (hstart : func.start = b0) (hdist_1r : t1 ≠ ret) (hdist_1a : t1 ≠ a0) (hdist_2r : t2 ≠ ret) (hdist_2a : t2 ≠ a0) (hdist_21 : t2 ≠ t1) (hdist_3r : t3 ≠ ret) (hdist_3a : t3 ≠ a0) (hdist_31 : t3 ≠ t1) (hdist_32 : t3 ≠ t2) (hfret : func.locals.get ret = some (.Ptr dst_ptr_ty)) (hfa0 : func.locals.get a0 = some (.Ptr src_ptr_ty)) (hft1 : func.locals.get t1 = some (.Ptr dst_ptr_ty)) (hft2 : func.locals.get t2 = some (.Ptr dst_ptr_ty)) (hft3 : func.locals.get t3 = some (.Ptr src_ptr_ty))
    (hbb0 : func.blocks.get b0 = some ⟨[.Validate (.Local a0) true, .StorageLive t1, .StorageLive t2, .StorageLive t3,
       .Assign (.Local t3) (.Load (.Local a0)), .Assign (.Local t2) (.UnOp (.Cast (.Transmute (.Ptr dst_ptr_ty))) (.Load (.Local t3))),
       .Assign (.Local t1) (.Load (.Local t2)), .Assign (.Local ret) (.Load (.Local t1)),
       .StorageDead t3, .StorageDead t2, .StorageDead t1], .Return, .Regular⟩) :
    ⊢ live_fn_spec env TermPost func
        (fun args => iprop(⌜args = [(.Ptr (thin_ptr.widen none), .Ptr src_ptr_ty)] ∧ SpecInt.inBounds thin_ptr.addr .Unsigned (Target.ptrSize T) = true⌝))
        (fun ret_val => iprop(⌜ret_val = .Ptr (thin_ptr.widen none)⌝)) := by
  have hwf_src : (Ty.Ptr src_ptr_ty).Wf T env.prog := (Function.wf_locals_get hwf hfa0).1; have hwf_dst : (Ty.Ptr dst_ptr_ty).Wf T env.prog := (Function.wf_locals_get hwf hfret).1
  have hlay_src : (Ty.Ptr src_ptr_ty).layout? T = some (.Sized (Target.ptrSize T) (Target.ptrAlign T)) := by unfold Ty.layout?; rw [hsrc_mk]; rfl
  have hlay_dst : (Ty.Ptr dst_ptr_ty).layout? T = some (.Sized (Target.ptrSize T) (Target.ptrAlign T)) := by unfold Ty.layout?; rw [hdst_mk]; rfl
  have hsz_p := ty_wf_layout_sized_validSize T env.prog (.Ptr dst_ptr_ty) _ _ hwf_dst hlay_dst
  have hno_src : (Ty.Ptr src_ptr_ty).hasNoSafePtrs = true := by simp [Ty.hasNoSafePtrs, hsrc_safe]
  have hno_dst : (Ty.Ptr dst_ptr_ty).hasNoSafePtrs = true := by simp [Ty.hasNoSafePtrs, hdst_safe]
  iapply (enter_1arg_fn_spec_ctx env TermPost func ret a0 b0 (.Ptr src_ptr_ty) (.Ptr dst_ptr_ty) (Target.ptrSize T) (Target.ptrSize T) (Target.ptrAlign T) (Target.ptrAlign T)
    (.Ptr (thin_ptr.widen none)) _ _ iprop(emp) iprop(⌜SpecInt.inBounds thin_ptr.addr .Unsigned (Target.ptrSize T) = true⌝)
    hargs hret hstart hfret hfa0 hlay_src hlay_dst (fun _ => by iintro %⟨h0, h1⟩; subst h0; isplitr <;> (first | ipureintro; rfl | ipureintro; exact h1)))
  · intro tid callers caller_fr nb ub caller_ret_ptr up fr_locals ret_ptr p0 id_ret id0 hprov_ret hprov0 hsorted hperm0; iintro ⟨_, %haddr, Htok_ret, Hun_ret, Htok0, Hp0, HdstU, Hcont⟩
    iapply (live_wp_validate_local_noSafePtrs hwide env TermPost _ _ _ _ up _ a0 true (.Ptr src_ptr_ty) p0 (.Ptr (thin_ptr.widen none))) <;> (first | exact hbb0 | rfl | exact hfa0 | exact sm_get_of_perm_sorted hsorted hperm0 (by simp) | exact hwf_src | exact hno_src | skip)
    inext; isplitl [Hp0]; { iexact Hp0 }; iintro Hp0
    iapply (step_storageLive_perm env TermPost _ _ _ _ up _ t1 (.Ptr dst_ptr_ty) (Target.ptrSize T) (Target.ptrAlign T) [(ret, ret_ptr), (a0, p0)]) <;> (first | exact hbb0 | rfl | exact hft1 | exact hlay_dst | exact hsz_p | exact hsorted | exact hperm0 | (intro _ hm; simp [hdist_1r, hdist_1a] at hm) | skip)
    inext; iintro %pt1 %id1 %locs1 %⟨hprov1, _, _, _⟩ %⟨hsorted1, hperm1⟩ Htok1 Hun1; dsimp only
    iapply (step_storageLive_perm env TermPost _ _ _ _ up _ t2 (.Ptr dst_ptr_ty) (Target.ptrSize T) (Target.ptrAlign T) [(t1, pt1), (ret, ret_ptr), (a0, p0)]) <;> (first | exact hbb0 | rfl | exact hft2 | exact hlay_dst | exact hsz_p | exact hsorted1 | exact hperm1 | (intro _ hm; simp [hdist_21, hdist_2r, hdist_2a] at hm) | skip)
    inext; iintro %pt2 %id2 %locs2 %⟨hprov2, _, _, _⟩ %⟨hsorted2, hperm2⟩ Htok2 Hun2; dsimp only
    iapply (step_live_load_noSafe hwide env TermPost tid (callers ++ [caller_fr]) func locs2 (.BackToCaller (some nb) ub caller_ret_ptr) up t3 a0 p0 (.Ptr src_ptr_ty) (.Ptr (thin_ptr.widen none)) (Target.ptrSize T) (Target.ptrAlign T) b0 _ [(t2, pt2), (t1, pt1), (ret, ret_ptr), (a0, p0)]) <;> (first | exact hbb0 | rfl | exact hft3 | exact hfa0 | exact hlay_src | exact hsz_p | exact hwf_src | exact hno_src | exact hsorted2 | exact hperm2 | (intro _ hm; simp [hdist_32, hdist_31, hdist_3r, hdist_3a] at hm) | (simp; done) | skip)
    isplitl [Hp0]; { iexact Hp0 }; iintro %pt3 %id3 %locs3 %⟨hprov3, hsorted3, hperm3⟩ Htok3 Hpt3 Hp0
    iapply (live_wp_assign_transmute_rawPtr_uninit hwide env TermPost _ _ _ _ up _ t2 t3 src_ptr_ty dst_ptr_ty pt2 pt3 thin_ptr (.own 1)) <;> (first | exact hbb0 | rfl | exact hft2 | exact hft3 | exact sm_get_of_perm_sorted hsorted3 hperm3 (by simp) | exact hwf_src | exact hwf_dst | exact hsrc_mk | exact hsrc_safe | exact hdst_mk | exact hdst_safe | exact hnot_vt | exact hnot_fn | exact haddr | skip)
    inext; isplitl [Hun2]; { iexact Hun2 }; isplitl [Hpt3]; { iexact Hpt3 }; iintro Hpt2 Hpt3; dsimp only
    iapply (live_wp_assign_load_local_uninit hwide env TermPost _ _ _ _ up _ t1 t2 (.Ptr dst_ptr_ty) pt1 pt2 (.own 1) (.Ptr (thin_ptr.widen none))) <;> (first | exact hbb0 | rfl | exact hft1 | exact hft2 | exact sm_get_of_perm_sorted hsorted3 hperm3 (by simp) | exact hwf_dst | exact hno_dst | skip)
    inext; isplitl [Hun1]; { iexact Hun1 }; isplitl [Hpt2]; { iexact Hpt2 }; iintro Hpt1 Hpt2; dsimp only
    iapply (live_wp_assign_load_local_uninit hwide env TermPost _ _ _ _ up _ ret t1 (.Ptr dst_ptr_ty) ret_ptr pt1 (.own 1) (.Ptr (thin_ptr.widen none))) <;> (first | exact hbb0 | rfl | exact hfret | exact hft1 | exact sm_get_of_perm_sorted hsorted3 hperm3 (by simp) | exact hwf_dst | exact hno_dst | skip)
    inext; isplitl [Hun_ret]; { iexact Hun_ret }; isplitl [Hpt1]; { iexact Hpt1 }; iintro Hpret Hpt1; dsimp only
    iapply (step_dead_pts env TermPost tid (callers ++ [caller_fr]) func locs3 (.BackToCaller (some nb) ub caller_ret_ptr) up t3 pt3 (.Ptr src_ptr_ty) (.Ptr (thin_ptr.widen none)) id3 (Target.ptrSize T) (Target.ptrAlign T) b0 _ [(t2, pt2), (t1, pt1), (ret, ret_ptr), (a0, p0)]) <;> (first | exact hbb0 | rfl | exact hft3 | exact hlay_src | exact hprov3 | exact hsorted3 | exact hperm3 | skip)
    isplitl [Htok3]; { iexact Htok3 }; isplitl [Hpt3]; { iexact Hpt3 }; iintro %locs4 %⟨hsorted4, hperm4⟩
    iapply (step_dead_pts env TermPost tid (callers ++ [caller_fr]) func locs4 (.BackToCaller (some nb) ub caller_ret_ptr) up t2 pt2 (.Ptr dst_ptr_ty) (.Ptr (thin_ptr.widen none)) id2 (Target.ptrSize T) (Target.ptrAlign T) b0 _ [(t1, pt1), (ret, ret_ptr), (a0, p0)]) <;> (first | exact hbb0 | rfl | exact hft2 | exact hlay_dst | exact hprov2 | exact hsorted4 | exact hperm4 | skip)
    isplitl [Htok2]; { iexact Htok2 }; isplitl [Hpt2]; { iexact Hpt2 }; iintro %locs5 %⟨hsorted5, hperm5⟩
    iapply (step_dead_pts env TermPost tid (callers ++ [caller_fr]) func locs5 (.BackToCaller (some nb) ub caller_ret_ptr) up t1 pt1 (.Ptr dst_ptr_ty) (.Ptr (thin_ptr.widen none)) id1 (Target.ptrSize T) (Target.ptrAlign T) b0 _ [(ret, ret_ptr), (a0, p0)]) <;> (first | exact hbb0 | rfl | exact hft1 | exact hlay_dst | exact hprov1 | exact hsorted5 | exact hperm5 | skip)
    isplitl [Htok1]; { iexact Htok1 }; isplitl [Hpt1]; { iexact Hpt1 }; iintro %locs6 %⟨hsorted6, hperm6⟩; iapply (step_ret_1arg hwide env TermPost tid caller_fr func callers up ret a0 ret_ptr p0 caller_ret_ptr nb ub (.Ptr src_ptr_ty) (.Ptr dst_ptr_ty) (.Ptr (thin_ptr.widen none)) (.Ptr (thin_ptr.widen none)) id_ret id0 (Target.ptrSize T) (Target.ptrSize T) (Target.ptrAlign T) (Target.ptrAlign T) b0 _ locs6 hret hfret hfa0 hlay_src hlay_dst hno_dst hwf_dst hprov_ret hprov0 hsorted6 hperm6 _ hbb0 rfl rfl); iframe Htok_ret Hpret Htok0 Hp0 HdstU Hcont
  · iempintro

/-- `core::ptr::from_raw_parts_mut` (`arc #156`, `bbs=1`, 2-arg `[ptr, len]`). -/
theorem live_fn_spec_from_raw_parts_mut
    {T : Type} [Target T] {hlc : HasLC} {GF : BundledGFunctors} [InvGS_gen hlc GF] [BasicMemGS T GF] [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF] (hwide : Target.WidePtrWf T)
    (env : GlobalEnv (BasicMem T)) (TermPost : TerminationInfo → IProp GF) (func : Function) (ret a0 a1 t3 t4 : LocalName) (b0 : BbName) (in_ptr_ty : PtrType) (thin_ptr : ThinPointer (BasicProvenance Unit)) (count : Int) (hin_mk : in_ptr_ty.metaKind = .None) (hin_safe : in_ptr_ty.safePointee = none) (hwf : func.Wf T env.prog) (hargs : func.args = [a0, a1]) (hret : func.ret = ret) (hstart : func.start = b0)
    (hdist_3r : t3 ≠ ret) (hdist_3a0 : t3 ≠ a0) (hdist_3a1 : t3 ≠ a1) (hdist_4r : t4 ≠ ret) (hdist_4a0 : t4 ≠ a0) (hdist_4a1 : t4 ≠ a1) (hdist_43 : t4 ≠ t3) (hfret : func.locals.get ret = some (.Ptr (.Raw .ElementCount))) (hfa0 : func.locals.get a0 = some (.Ptr in_ptr_ty)) (hfa1 : func.locals.get a1 = some (.Int (IntType.usizeTy T))) (hft3 : func.locals.get t3 = some (.Ptr in_ptr_ty)) (hft4 : func.locals.get t4 = some (.Int (IntType.usizeTy T)))
    (hbb0 : func.blocks.get b0 = some ⟨[.Validate (.Local a0) true, .Validate (.Local a1) true,
       .StorageLive t3, .Assign (.Local t3) (.Load (.Local a0)), .StorageLive t4, .Assign (.Local t4) (.Load (.Local a1)),
       .Assign (.Local ret) (.BinOp (.ConstructWidePointer (.Raw .ElementCount)) (.Load (.Local t3)) (.Load (.Local t4))),
       .StorageDead t4, .StorageDead t3], .Return, .Regular⟩) :
    ⊢ live_fn_spec env TermPost func
        (fun args => iprop(⌜args = [(.Ptr (thin_ptr.widen none), .Ptr in_ptr_ty), (.Int count, .Int (IntType.usizeTy T))] ∧
          SpecInt.inBounds thin_ptr.addr .Unsigned (Target.ptrSize T) = true ∧ (IntType.usizeTy T).canRepresent count = true⌝))
        (fun ret_val => iprop(⌜ret_val = .Ptr (thin_ptr.widen (some (.ElementCount count)))⌝)) := by
  have hwf_in := (Function.wf_locals_get hwf hfa0).1; have hwf_u := (Function.wf_locals_get hwf hfa1).1; have hwf_r := (Function.wf_locals_get hwf hfret).1
  have hlay_in : (Ty.Ptr in_ptr_ty).layout? T = some (.Sized (Target.ptrSize T) (Target.ptrAlign T)) := by unfold Ty.layout?; rw [hin_mk]; rfl
  obtain ⟨ual, hlay_u⟩ := usizeTy_layout?_exists hwf_u; have hlay_r : (Ty.Ptr (.Raw .ElementCount)).layout? T = some (.Sized ((Target.ptrSize T).mulNat 2) (Target.ptrAlign T)) := rfl; have hsz_p := ty_wf_layout_sized_validSize T env.prog (.Ptr in_ptr_ty) _ _ hwf_in hlay_in
  have hno_in : (Ty.Ptr in_ptr_ty).hasNoSafePtrs = true := by simp [Ty.hasNoSafePtrs, hin_safe]
  have hno_u : (Ty.Int (IntType.usizeTy T)).hasNoSafePtrs = true := by simp [Ty.hasNoSafePtrs]
  have hno_r : (Ty.Ptr (.Raw .ElementCount)).hasNoSafePtrs = true := by simp [Ty.hasNoSafePtrs, PtrType.safePointee]
  iapply (enter_2arg_fn_spec_ctx env TermPost func ret a0 a1 b0 (.Ptr in_ptr_ty) (.Int (IntType.usizeTy T)) (.Ptr (.Raw .ElementCount))
    (Target.ptrSize T) (Target.ptrSize T) ((Target.ptrSize T).mulNat 2) (Target.ptrAlign T) ual (Target.ptrAlign T) (.Ptr (thin_ptr.widen none)) (.Int count) _ _ iprop(emp)
    iprop(⌜SpecInt.inBounds thin_ptr.addr .Unsigned (Target.ptrSize T) = true ∧ (IntType.usizeTy T).canRepresent count = true⌝)
    hargs hret hstart hfret hfa0 hfa1 hlay_in hlay_u hlay_r (fun _ => by iintro %⟨h0, h1, h2⟩; subst h0; isplitr <;> (first | ipureintro; rfl | ipureintro; exact ⟨h1, h2⟩)))
  · intro tid callers caller_fr nb ub caller_ret_ptr up fr_locals ret_ptr p0 p1 id_ret id0 id1 hprov_ret hprov0 hprov1 hsorted hperm0; iintro ⟨_, %⟨haddr, hcnt⟩, Htok_ret, Hun_ret, Htok0, Hp0, Htok1, Hp1, HdstU, Hcont⟩
    iapply (live_wp_validate_local_noSafePtrs hwide env TermPost _ _ _ _ up _ a0 true (.Ptr in_ptr_ty) p0 (.Ptr (thin_ptr.widen none))) <;> (first | exact hbb0 | rfl | exact hfa0 | exact sm_get_of_perm_sorted hsorted hperm0 (by simp) | exact hwf_in | exact hno_in | skip)
    inext; isplitl [Hp0]; { iexact Hp0 }; iintro Hp0; iapply (live_wp_validate_local_noSafePtrs hwide env TermPost _ _ _ _ up _ a1 true (.Int (IntType.usizeTy T)) p1 (.Int count)) <;> (first | exact hbb0 | rfl | exact hfa1 | exact sm_get_of_perm_sorted hsorted hperm0 (by simp) | exact hwf_u | exact hno_u | skip)
    inext; isplitl [Hp1]; { iexact Hp1 }; iintro Hp1
    iapply (step_live_load_noSafe hwide env TermPost tid (callers ++ [caller_fr]) func fr_locals (.BackToCaller (some nb) ub caller_ret_ptr) up t3 a0 p0 (.Ptr in_ptr_ty) (.Ptr (thin_ptr.widen none)) (Target.ptrSize T) (Target.ptrAlign T) b0 _ [(ret, ret_ptr), (a0, p0), (a1, p1)]) <;> (first | exact hbb0 | rfl | exact hft3 | exact hfa0 | exact hlay_in | exact hsz_p | exact hwf_in | exact hno_in | exact hsorted | exact hperm0 | (intro _ hm; simp [hdist_3r, hdist_3a0, hdist_3a1] at hm) | (simp; done) | skip)
    isplitl [Hp0]; { iexact Hp0 }; iintro %pt3 %id3 %locs1 %⟨hprov3, hsorted1, hperm1⟩ Htok3 Hpt3 Hp0
    iapply (step_live_load_noSafe hwide env TermPost tid (callers ++ [caller_fr]) func locs1 (.BackToCaller (some nb) ub caller_ret_ptr) up t4 a1 p1 (.Int (IntType.usizeTy T)) (.Int count) (Target.ptrSize T) ual b0 _ [(t3, pt3), (ret, ret_ptr), (a0, p0), (a1, p1)]) <;> (first | exact hbb0 | rfl | exact hft4 | exact hfa1 | exact hlay_u | exact hsz_p | exact hwf_u | exact hno_u | exact hsorted1 | exact hperm1 | (intro _ hm; simp [hdist_43, hdist_4r, hdist_4a0, hdist_4a1] at hm) | (simp; done) | skip)
    isplitl [Hp1]; { iexact Hp1 }; iintro %pt4 %id4 %locs2 %⟨hprov4, hsorted2, hperm2⟩ Htok4 Hpt4 Hp1
    iapply (live_wp_assign_constructWidePointer_rawSlice_uninit hwide env TermPost _ _ _ _ up _ ret t3 t4 in_ptr_ty ret_ptr pt3 pt4 thin_ptr count (.own 1) (.own 1)) <;> (first | exact hbb0 | rfl | exact hfret | exact hft3 | exact hft4 | exact sm_get_of_perm_sorted hsorted2 hperm2 (by simp) | exact hwf_r | exact hwf_in | exact hwf_u | exact hin_safe | exact haddr | exact hcnt | skip)
    inext; isplitl [Hun_ret]; { iexact Hun_ret }; isplitl [Hpt3]; { iexact Hpt3 }; isplitl [Hpt4]; { iexact Hpt4 }; iintro Hpret Hpt3 Hpt4; dsimp only
    iapply (step_dead_pts env TermPost tid (callers ++ [caller_fr]) func locs2 (.BackToCaller (some nb) ub caller_ret_ptr) up t4 pt4 (.Int (IntType.usizeTy T)) (.Int count) id4 (Target.ptrSize T) ual b0 _ [(t3, pt3), (ret, ret_ptr), (a0, p0), (a1, p1)]) <;> (first | exact hbb0 | rfl | exact hft4 | exact hlay_u | exact hprov4 | exact hsorted2 | exact hperm2 | skip)
    isplitl [Htok4]; { iexact Htok4 }; isplitl [Hpt4]; { iexact Hpt4 }; iintro %locs3 %⟨hsorted3, hperm3⟩
    iapply (step_dead_pts env TermPost tid (callers ++ [caller_fr]) func locs3 (.BackToCaller (some nb) ub caller_ret_ptr) up t3 pt3 (.Ptr in_ptr_ty) (.Ptr (thin_ptr.widen none)) id3 (Target.ptrSize T) (Target.ptrAlign T) b0 _ [(ret, ret_ptr), (a0, p0), (a1, p1)]) <;> (first | exact hbb0 | rfl | exact hft3 | exact hlay_in | exact hprov3 | exact hsorted3 | exact hperm3 | skip)
    isplitl [Htok3]; { iexact Htok3 }; isplitl [Hpt3]; { iexact Hpt3 }; iintro %locs4 %⟨hsorted4, hperm4⟩
    iapply (step_ret_2arg hwide env TermPost tid caller_fr func callers up ret a0 a1 ret_ptr p0 p1 caller_ret_ptr nb ub (.Ptr in_ptr_ty) (.Int (IntType.usizeTy T)) (.Ptr (.Raw .ElementCount))
      (.Ptr (thin_ptr.widen none)) (.Int count) (.Ptr (thin_ptr.widen (some (.ElementCount count)))) id_ret id0 id1 (Target.ptrSize T) (Target.ptrSize T) ((Target.ptrSize T).mulNat 2) (Target.ptrAlign T) ual (Target.ptrAlign T) b0 _ locs4 hret hfret hfa0 hfa1 hlay_in hlay_u hlay_r hno_r hwf_r hprov_ret hprov0 hprov1 hsorted4 hperm4 _ hbb0 rfl rfl); iframe Htok_ret Hpret Htok0 Hp0 Htok1 Hp1 HdstU Hcont
  · iempintro

/-- `core::ptr::slice_from_raw_parts_mut` (`arc #147`, `bbs=4`) & `mut_ptr::cast_slice` (`C[528]` 2-arg). -/
theorem live_fn_spec_slice_from_raw_parts_mut
    {T : Type} [Target T] {hlc : HasLC} {GF : BundledGFunctors} [InvGS_gen hlc GF] [BasicMemGS T GF] [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF] (hwide : Target.WidePtrWf T)
    (env : GlobalEnv (BasicMem T)) (TermPost : TerminationInfo → IProp GF) (func calleeFn : Function) (calleeName : FnName) (ret a0 a1 t3 t4 c0 c1 : LocalName) (b0 b1 b2 b3 : BbName) (in_ptr_ty : PtrType) (thin_ptr : ThinPointer (BasicProvenance Unit)) (count : Int) (b3_stmts : List Statement) (hin_mk : in_ptr_ty.metaKind = .None) (hin_safe : in_ptr_ty.safePointee = none)
    (hwf : func.Wf T env.prog) (hargs : func.args = [a0, a1]) (hret : func.ret = ret) (hstart : func.start = b0) (hdist_3r : t3 ≠ ret) (hdist_3a0 : t3 ≠ a0) (hdist_3a1 : t3 ≠ a1) (hdist_4r : t4 ≠ ret) (hdist_4a0 : t4 ≠ a0) (hdist_4a1 : t4 ≠ a1) (hdist_43 : t4 ≠ t3) (hfret : func.locals.get ret = some (.Ptr (.Raw .ElementCount))) (hfa0 : func.locals.get a0 = some (.Ptr in_ptr_ty)) (hfa1 : func.locals.get a1 = some (.Int (IntType.usizeTy T))) (hft3 : func.locals.get t3 = some (.Ptr in_ptr_ty)) (hft4 : func.locals.get t4 = some (.Int (IntType.usizeTy T)))
    (hbb0 : func.blocks.get b0 = some ⟨[.Validate (.Local a0) true, .Validate (.Local a1) true,
       .StorageLive t3, .Assign (.Local t3) (.Load (.Local a0)), .StorageLive t4, .Assign (.Local t4) (.Load (.Local a1))],
      .Call (.Constant (.FnPointer calleeName) (.Ptr .FnPtr)) func.calling_convention [.InPlace (.Local t3), .InPlace (.Local t4)] (.Local ret) (some b3) (some b2), .Regular⟩)
    (hbb3 : func.blocks.get b3 = some ⟨b3_stmts, .Goto b1, .Regular⟩) (hb3 : b3_stmts = [] ∨ b3_stmts = [.Validate (.Local ret) false]) (hbb1 : func.blocks.get b1 = some ⟨[.StorageDead t4, .StorageDead t3], .Return, .Regular⟩) (calleePtr : ThinPointer (BasicProvenance Unit)) (hPtr : env.fn_ptrs.get calleeName = some calleePtr) (hFrom : (env.fnFromPtr (.Ptr (calleePtr.widen none))).run = .ret (.ok calleeFn)) (hWf : Function.Wf T calleeFn env.prog) (hLoc : calleeFn.localsValidSize T = true) (hConv : func.calling_convention = calleeFn.calling_convention) (hCRet : calleeFn.locals.get calleeFn.ret = some (.Ptr (.Raw .ElementCount)))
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
    (.Ptr in_ptr_ty) (.Int (IntType.usizeTy T)) (.Ptr (.Raw .ElementCount)) (.Ptr in_ptr_ty) (.Int (IntType.usizeTy T)) (Target.ptrSize T) (Target.ptrSize T) ((Target.ptrSize T).mulNat 2) (Target.ptrAlign T) ual (Target.ptrAlign T) (.Ptr (thin_ptr.widen none)) (.Int count) (.Ptr (thin_ptr.widen (some (.ElementCount count)))) b3_stmts
    _ _ _ hwf hargs hret hstart hdist_3r hdist_3a0 hdist_3a1 hdist_4r hdist_4a0 hdist_4a1 hdist_43
    hfret hfa0 hfa1 hft3 hft4 hlay_in hlay_u rfl (by simp [Ty.hasNoSafePtrs, hin_safe]) (by simp [Ty.hasNoSafePtrs])
    (by simp [Ty.hasNoSafePtrs, PtrType.safePointee]) hbb0 hbb3 hb3 hbb1 calleePtr hPtr hFrom hWf hLoc hConv hCRet hCArgs hCA0 hCA1
    (checkAbiCompat_raw_self .ElementCount (Or.inr rfl)) hcomp_in (checkAbiCompat_usize_self T)
    (fun _ => by iintro %⟨h0, h1, h2⟩; subst h0; isplitr <;> (first | ipureintro; rfl | ipureintro; exact ⟨rfl, h1, h2⟩)) (fun _ => .rfl)

/-- `NonNull::slice_from_raw_parts` (`C[315]`): calls `NonNull::as_ptr`, `slice_from_raw_parts_mut`, and `NonNull::new_unchecked`. -/
theorem live_fn_spec_nonNull_slice_from_raw_parts {T : Type} [Target T] {hlc : HasLC} {GF : BundledGFunctors} [InvGS_gen hlc GF]
    [BasicMemGS T GF] [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF] (hwide : Target.WidePtrWf T) (env : GlobalEnv (BasicMem T)) (TermPost : TerminationInfo → IProp GF)
    (func asPtrFn sliceFn newUnchFn : Function) (asPtrName sliceName newUnchName : FnName) (ret a0 a1 t3 t4 t5 t6 ap0 sl0 sl1 nu0 : LocalName) (b0 b1 b2 b3 ba1 ba2 ba3 bu1 bu2 bu3 : BbName) (a1_stmts a2_stmts a3_stmts : List Statement) (thin_ptr : ThinPointer (BasicProvenance Unit)) (count : Int) (hwf : func.Wf T env.prog) (hargs : func.args = [a0, a1]) (hret : func.ret = ret) (hstart : func.start = b0)
    (hdist_3r : t3 ≠ ret) (hdist_3a0 : t3 ≠ a0) (hdist_3a1 : t3 ≠ a1) (hdist_4r : t4 ≠ ret) (hdist_4a0 : t4 ≠ a0) (hdist_4a1 : t4 ≠ a1) (hdist_43 : t4 ≠ t3) (hdist_5r : t5 ≠ ret) (hdist_5a0 : t5 ≠ a0) (hdist_5a1 : t5 ≠ a1) (hdist_53 : t5 ≠ t3) (hdist_54 : t5 ≠ t4) (hdist_6r : t6 ≠ ret) (hdist_6a0 : t6 ≠ a0) (hdist_6a1 : t6 ≠ a1) (hdist_63 : t6 ≠ t3) (hdist_64 : t6 ≠ t4)
    (hfret : func.locals.get ret = some (nonNullTy .ElementCount)) (hfa0 : func.locals.get a0 = some (nonNullTy .None)) (hfa1 : func.locals.get a1 = some (.Int (IntType.usizeTy T))) (hft3 : func.locals.get t3 = some (.Ptr (.Raw .ElementCount))) (hft4 : func.locals.get t4 = some (.Ptr (.Raw .None))) (hft5 : func.locals.get t5 = some (nonNullTy .None)) (hft6 : func.locals.get t6 = some (.Int (IntType.usizeTy T)))
    (hbb0 : func.blocks.get b0 = some ⟨[.Validate (.Local a0) true, .Validate (.Local a1) true, .StorageLive t3, .StorageLive t4, .StorageLive t5, .Assign (.Local t5) (.Load (.Local a0))],
      .Call (.Constant (.FnPointer asPtrName) (.Ptr .FnPtr)) func.calling_convention [.InPlace (.Local t5)] (.Local t4) (some ba1) (some bu1), .Regular⟩)
    (hb_a1 : func.blocks.get ba1 = some ⟨a1_stmts, .Goto b1, .Regular⟩) (ha1 : a1_stmts = [] ∨ a1_stmts = [.Validate (.Local t4) false])
    (hbb1 : func.blocks.get b1 = some ⟨[.StorageDead t5, .StorageLive t6, .Assign (.Local t6) (.Load (.Local a1))],
      .Call (.Constant (.FnPointer sliceName) (.Ptr .FnPtr)) func.calling_convention [.InPlace (.Local t4), .InPlace (.Local t6)] (.Local t3) (some ba2) (some bu2), .Regular⟩)
    (hb_a2 : func.blocks.get ba2 = some ⟨a2_stmts, .Goto b2, .Regular⟩) (ha2 : a2_stmts = [] ∨ a2_stmts = [.Validate (.Local t3) false])
    (hbb2 : func.blocks.get b2 = some ⟨[.StorageDead t6, .StorageDead t4],
      .Call (.Constant (.FnPointer newUnchName) (.Ptr .FnPtr)) func.calling_convention [.InPlace (.Local t3)] (.Local ret) (some ba3) (some bu3), .Regular⟩)
    (hb_a3 : func.blocks.get ba3 = some ⟨a3_stmts, .Goto b3, .Regular⟩) (ha3 : a3_stmts = [] ∨ a3_stmts = [.Validate (.Local ret) false]) (hbb3 : func.blocks.get b3 = some ⟨[.StorageDead t3], .Return, .Regular⟩) (apPtr slPtr nuPtr : ThinPointer (BasicProvenance Unit))
    (hApPtr : env.fn_ptrs.get asPtrName = some apPtr) (hApFrom : (env.fnFromPtr (.Ptr (apPtr.widen none))).run = .ret (.ok asPtrFn)) (hApWf : Function.Wf T asPtrFn env.prog) (hApLoc : asPtrFn.localsValidSize T = true) (hApConv : func.calling_convention = asPtrFn.calling_convention) (hApRet : asPtrFn.locals.get asPtrFn.ret = some (.Ptr (.Raw .None))) (hApArgs : asPtrFn.args = [ap0]) (hApA0 : asPtrFn.locals.get ap0 = some (nonNullTy .None))
    (hSlPtr : env.fn_ptrs.get sliceName = some slPtr) (hSlFrom : (env.fnFromPtr (.Ptr (slPtr.widen none))).run = .ret (.ok sliceFn)) (hSlWf : Function.Wf T sliceFn env.prog) (hSlLoc : sliceFn.localsValidSize T = true) (hSlConv : func.calling_convention = sliceFn.calling_convention) (hSlRet : sliceFn.locals.get sliceFn.ret = some (.Ptr (.Raw .ElementCount)))
    (hSlArgs : sliceFn.args = [sl0, sl1]) (hSlA0 : sliceFn.locals.get sl0 = some (.Ptr (.Raw .None))) (hSlA1 : sliceFn.locals.get sl1 = some (.Int (IntType.usizeTy T))) (hNuPtr : env.fn_ptrs.get newUnchName = some nuPtr) (hNuFrom : (env.fnFromPtr (.Ptr (nuPtr.widen none))).run = .ret (.ok newUnchFn)) (hNuWf : Function.Wf T newUnchFn env.prog) (hNuLoc : newUnchFn.localsValidSize T = true) (hNuConv : func.calling_convention = newUnchFn.calling_convention) (hNuRet : newUnchFn.locals.get newUnchFn.ret = some (nonNullTy .ElementCount)) (hNuArgs : newUnchFn.args = [nu0]) (hNuA0 : newUnchFn.locals.get nu0 = some (.Ptr (.Raw .ElementCount))) :
    (live_fn_spec env TermPost asPtrFn (fun args => iprop(⌜args = [(.Ptr (thin_ptr.widen none), nonNullTy .None)] ∧ SpecInt.inBounds thin_ptr.addr .Unsigned (Target.ptrSize T) = true⌝)) (fun rv => iprop(⌜rv = .Ptr (thin_ptr.widen none)⌝)) ∗
      live_fn_spec env TermPost sliceFn (fun args => iprop(⌜args = [(.Ptr (thin_ptr.widen none), .Ptr (.Raw .None)), (.Int count, .Int (IntType.usizeTy T))] ∧ SpecInt.inBounds thin_ptr.addr .Unsigned (Target.ptrSize T) = true ∧ (IntType.usizeTy T).canRepresent count = true⌝))
        (fun rv => iprop(⌜rv = .Ptr (thin_ptr.widen (some (.ElementCount count)))⌝)) ∗
      live_fn_spec env TermPost newUnchFn (fun args => iprop(⌜args = [(.Ptr (thin_ptr.widen (some (.ElementCount count))), .Ptr (.Raw .ElementCount))] ∧ (IntType.usizeTy T).canRepresent count = true ∧ SpecInt.inBounds thin_ptr.addr .Unsigned (Target.ptrSize T) = true ∧ thin_ptr.addr ≠ 0⌝))
        (fun rv => iprop(⌜rv = .Ptr (thin_ptr.widen (some (.ElementCount count)))⌝))) ⊢
      live_fn_spec env TermPost func
        (fun args => iprop(⌜args = [(.Ptr (thin_ptr.widen none), nonNullTy .None), (.Int count, .Int (IntType.usizeTy T))] ∧ SpecInt.inBounds thin_ptr.addr .Unsigned (Target.ptrSize T) = true ∧ (IntType.usizeTy T).canRepresent count = true ∧ thin_ptr.addr ≠ 0⌝))
        (fun ret_val => iprop(⌜ret_val = .Ptr (thin_ptr.widen (some (.ElementCount count)))⌝)) := by
  have hwf_nn := (Function.wf_locals_get hwf hfa0).1; have hwf_u := (Function.wf_locals_get hwf hfa1).1; have hwf_r := (Function.wf_locals_get hwf hfret).1; have hwf_raw0 := (Function.wf_locals_get hwf hft4).1; have hwf_rawE := (Function.wf_locals_get hwf hft3).1; have hlay_nn : (nonNullTy .None).layout? T = some (.Sized (Target.ptrSize T) (Target.ptrAlign T)) := rfl; obtain ⟨ual, hlay_u⟩ := usizeTy_layout?_exists hwf_u; have hlay_r : (nonNullTy .ElementCount).layout? T = some (.Sized ((Target.ptrSize T).mulNat 2) (Target.ptrAlign T)) := rfl
  have hlay_raw0 : (Ty.Ptr (.Raw .None)).layout? T = some (.Sized (Target.ptrSize T) (Target.ptrAlign T)) := rfl; have hlay_rawE : (Ty.Ptr (.Raw .ElementCount)).layout? T = some (.Sized ((Target.ptrSize T).mulNat 2) (Target.ptrAlign T)) := rfl; have hsz_p := ty_wf_layout_sized_validSize T env.prog (nonNullTy .None) _ _ hwf_nn hlay_nn; have hsz_2p := ty_wf_layout_sized_validSize T env.prog (nonNullTy .ElementCount) _ _ hwf_r hlay_r
  have hno_nn : (nonNullTy .None).hasNoSafePtrs = true := by simp [nonNullTy, Ty.hasNoSafePtrs, PtrType.safePointee]
  have hno_u : (Ty.Int (IntType.usizeTy T)).hasNoSafePtrs = true := by simp [Ty.hasNoSafePtrs]
  have hno_r : (nonNullTy .ElementCount).hasNoSafePtrs = true := by simp [nonNullTy, Ty.hasNoSafePtrs, PtrType.safePointee]
  have hno_raw0 : (Ty.Ptr (.Raw .None)).hasNoSafePtrs = true := by simp [Ty.hasNoSafePtrs, PtrType.safePointee]
  have hno_rawE : (Ty.Ptr (.Raw .ElementCount)).hasNoSafePtrs = true := by simp [Ty.hasNoSafePtrs, PtrType.safePointee]
  iapply (enter_2arg_fn_spec_ctx env TermPost func ret a0 a1 b0 (nonNullTy .None) (.Int (IntType.usizeTy T)) (nonNullTy .ElementCount) (Target.ptrSize T) (Target.ptrSize T) ((Target.ptrSize T).mulNat 2)
    (Target.ptrAlign T) ual (Target.ptrAlign T) (.Ptr (thin_ptr.widen none)) (.Int count) _ _ _ iprop(⌜SpecInt.inBounds thin_ptr.addr .Unsigned (Target.ptrSize T) = true ∧ (IntType.usizeTy T).canRepresent count = true ∧ thin_ptr.addr ≠ 0⌝)
    hargs hret hstart hfret hfa0 hfa1 hlay_nn hlay_u hlay_r (fun _ => by iintro %⟨h0, h1, h2, h3⟩; subst h0; isplitr <;> (first | ipureintro; rfl | ipureintro; exact ⟨h1, h2, h3⟩)))
  intro tid callers caller_fr nb ub caller_ret_ptr up fr_locals ret_ptr p0 p1 id_ret id0 id1 hprov_ret hprov0 hprov1 hsorted hperm0; iintro ⟨⟨#Hap, #Hsl, #Hnu⟩, %⟨haddr, hcnt, hnz⟩, Htok_ret, Hun_ret, Htok0, Hp0, Htok1, Hp1, HdstU, Hcont⟩
  iapply (live_wp_validate_local_noSafePtrs hwide env TermPost _ _ _ _ up _ a0 true (nonNullTy .None) p0 (.Ptr (thin_ptr.widen none))) <;> (first | exact hbb0 | rfl | exact hfa0 | exact sm_get_of_perm_sorted hsorted hperm0 (by simp) | exact hwf_nn | exact hno_nn | skip); inext; isplitl [Hp0]; { iexact Hp0 }; iintro Hp0
  iapply (live_wp_validate_local_noSafePtrs hwide env TermPost _ _ _ _ up _ a1 true (.Int (IntType.usizeTy T)) p1 (.Int count)) <;> (first | exact hbb0 | rfl | exact hfa1 | exact sm_get_of_perm_sorted hsorted hperm0 (by simp) | exact hwf_u | exact hno_u | skip); inext; isplitl [Hp1]; { iexact Hp1 }; iintro Hp1
  iapply (step_storageLive_perm env TermPost _ _ _ _ up _ t3 (.Ptr (.Raw .ElementCount)) ((Target.ptrSize T).mulNat 2) (Target.ptrAlign T) [(ret, ret_ptr), (a0, p0), (a1, p1)]) <;> (first | exact hbb0 | rfl | exact hft3 | exact hlay_rawE | exact hsz_2p | exact hsorted | exact hperm0 | (intro _ hm; simp [hdist_3r, hdist_3a0, hdist_3a1] at hm) | skip)
  inext; iintro %pt3 %id3 %locs1 %⟨hprov3, _, _, _⟩ %⟨hsorted1, hperm1⟩ Htok3 Hun3; dsimp only
  iapply (step_storageLive_perm env TermPost _ _ _ _ up _ t4 (.Ptr (.Raw .None)) (Target.ptrSize T) (Target.ptrAlign T) [(t3, pt3), (ret, ret_ptr), (a0, p0), (a1, p1)]) <;> (first | exact hbb0 | rfl | exact hft4 | exact hlay_raw0 | exact hsz_p | exact hsorted1 | exact hperm1 | (intro _ hm; simp [hdist_43, hdist_4r, hdist_4a0, hdist_4a1] at hm) | skip)
  inext; iintro %pt4 %id4 %locs2 %⟨hprov4, _, _, _⟩ %⟨hsorted2, hperm2⟩ Htok4 Hun4; dsimp only
  iapply (step_live_load_noSafe hwide env TermPost tid (callers ++ [caller_fr]) func locs2 (.BackToCaller (some nb) ub caller_ret_ptr) up t5 a0 p0 (nonNullTy .None) (.Ptr (thin_ptr.widen none)) (Target.ptrSize T) (Target.ptrAlign T) b0 _ [(t4, pt4), (t3, pt3), (ret, ret_ptr), (a0, p0), (a1, p1)]) <;> (first | exact hbb0 | rfl | exact hft5 | exact hfa0 | exact hlay_nn | exact hsz_p | exact hwf_nn | exact hno_nn | exact hsorted2 | exact hperm2 | (intro _ hm; simp [hdist_54, hdist_53, hdist_5r, hdist_5a0, hdist_5a1] at hm) | (simp; done) | skip)
  isplitl [Hp0]; { iexact Hp0 }; iintro %pt5 %id5 %locs3 %⟨hprov5, hsorted3, hperm3⟩ Htok5 Hpt5 Hp0
  iapply (step_call_1arg_noSafe_ctx hwide env TermPost tid caller_fr func callers up locs3 caller_ret_ptr pt5 pt4 nb ub b0 _ asPtrFn asPtrName apPtr t5 t4 ap0 ba1 b1 (some bu1) a1_stmts (nonNullTy .None) (.Ptr (.Raw .None)) (nonNullTy .None) (.Ptr (thin_ptr.widen none)) (fun args => iprop(⌜args = [(.Ptr (thin_ptr.widen none), nonNullTy .None)] ∧ SpecInt.inBounds thin_ptr.addr .Unsigned (Target.ptrSize T) = true⌝)) (fun rv => iprop(⌜rv = .Ptr (thin_ptr.widen none)⌝))) <;>
    (first | exact hbb0 | rfl | exact hft5 | exact hft4 | exact sm_get_of_perm_sorted hsorted3 hperm3 (by simp) | exact hwf_nn | exact hwf_raw0 | exact hno_nn | exact hno_raw0 | exact hApPtr | exact hApFrom | exact hApWf | exact hApLoc | exact hApConv | exact hApRet | exact hApArgs | exact hApA0 | exact checkAbiCompat_raw_self .None (Or.inl rfl) | exact checkAbiCompat_nonNull_self .None (Or.inl rfl) | exact hb_a1 | exact ha1 | skip)
  inext; isplitl [Hun4]; { iexact Hun4 }; isplitl [Hpt5]; { iexact Hpt5 }; isplitr; { ipureintro; exact ⟨rfl, haddr⟩ }; isplitr; { iexact Hap }; iintro %rv1 %hrv1 Hun5' Hpt4; subst rv1
  iapply (step_dead_uninit env TermPost tid (callers ++ [caller_fr]) func locs3 (.BackToCaller (some nb) ub caller_ret_ptr) up t5 pt5 (nonNullTy .None) id5 (Target.ptrSize T) (Target.ptrAlign T) b1 _ [(t4, pt4), (t3, pt3), (ret, ret_ptr), (a0, p0), (a1, p1)]) <;> (first | exact hbb1 | rfl | exact hft5 | exact hlay_nn | exact hprov5 | exact hsorted3 | exact hperm3 | skip)
  isplitl [Htok5]; { iexact Htok5 }; isplitl [Hun5']; { iexact Hun5' }; iintro %locs4 %⟨hsorted4, hperm4⟩
  iapply (step_live_load_noSafe hwide env TermPost tid (callers ++ [caller_fr]) func locs4 (.BackToCaller (some nb) ub caller_ret_ptr) up t6 a1 p1 (.Int (IntType.usizeTy T)) (.Int count) (Target.ptrSize T) ual b1 _ [(t4, pt4), (t3, pt3), (ret, ret_ptr), (a0, p0), (a1, p1)]) <;> (first | exact hbb1 | rfl | exact hft6 | exact hfa1 | exact hlay_u | exact hsz_p | exact hwf_u | exact hno_u | exact hsorted4 | exact hperm4 | (intro _ hm; simp [hdist_64, hdist_63, hdist_6r, hdist_6a0, hdist_6a1] at hm) | (simp; done) | skip)
  isplitl [Hp1]; { iexact Hp1 }; iintro %pt6 %id6 %locs5 %⟨hprov6, hsorted5, hperm5⟩ Htok6 Hpt6 Hp1
  iapply (step_call_2arg_noSafe_ctx hwide env TermPost tid caller_fr func callers up locs5 caller_ret_ptr pt4 pt6 pt3 nb ub b1 _ sliceFn sliceName slPtr t4 t6 t3 sl0 sl1 ba2 b2 (some bu2) a2_stmts (.Ptr (.Raw .None)) (.Int (IntType.usizeTy T)) (.Ptr (.Raw .ElementCount)) (.Ptr (.Raw .None)) (.Int (IntType.usizeTy T)) (.Ptr (thin_ptr.widen none)) (.Int count)
    (fun args => iprop(⌜args = [(.Ptr (thin_ptr.widen none), .Ptr (.Raw .None)), (.Int count, .Int (IntType.usizeTy T))] ∧ SpecInt.inBounds thin_ptr.addr .Unsigned (Target.ptrSize T) = true ∧ (IntType.usizeTy T).canRepresent count = true⌝)) (fun rv => iprop(⌜rv = .Ptr (thin_ptr.widen (some (.ElementCount count)))⌝))) <;>
    (first | exact hbb1 | rfl | exact hft4 | exact hft6 | exact hft3 | exact sm_get_of_perm_sorted hsorted5 hperm5 (by simp) | exact hwf_raw0 | exact hwf_u | exact hwf_rawE | exact hno_raw0 | exact hno_u | exact hno_rawE | exact hSlPtr | exact hSlFrom | exact hSlWf | exact hSlLoc | exact hSlConv | exact hSlRet | exact hSlArgs | exact hSlA0 | exact hSlA1 | exact checkAbiCompat_raw_self .ElementCount (Or.inr rfl) | exact checkAbiCompat_raw_self .None (Or.inl rfl) | exact checkAbiCompat_usize_self T | exact hb_a2 | exact ha2 | skip)
  inext; isplitl [Hun3]; { iexact Hun3 }; isplitl [Hpt4]; { iexact Hpt4 }; isplitl [Hpt6]; { iexact Hpt6 }; isplitr; { ipureintro; exact ⟨rfl, haddr, hcnt⟩ }; isplitr; { iexact Hsl }; iintro %rv2 %hrv2 Hun4' Hun6' Hpt3; subst rv2
  iapply (step_dead_uninit env TermPost tid (callers ++ [caller_fr]) func locs5 (.BackToCaller (some nb) ub caller_ret_ptr) up t6 pt6 (.Int (IntType.usizeTy T)) id6 (Target.ptrSize T) ual b2 _ [(t4, pt4), (t3, pt3), (ret, ret_ptr), (a0, p0), (a1, p1)]) <;> (first | exact hbb2 | rfl | exact hft6 | exact hlay_u | exact hprov6 | exact hsorted5 | exact hperm5 | skip)
  isplitl [Htok6]; { iexact Htok6 }; isplitl [Hun6']; { iexact Hun6' }; iintro %locs6 %⟨hsorted6, hperm6⟩
  iapply (step_dead_uninit env TermPost tid (callers ++ [caller_fr]) func locs6 (.BackToCaller (some nb) ub caller_ret_ptr) up t4 pt4 (.Ptr (.Raw .None)) id4 (Target.ptrSize T) (Target.ptrAlign T) b2 _ [(t3, pt3), (ret, ret_ptr), (a0, p0), (a1, p1)]) <;> (first | exact hbb2 | rfl | exact hft4 | exact hlay_raw0 | exact hprov4 | exact hsorted6 | exact hperm6 | skip)
  isplitl [Htok4]; { iexact Htok4 }; isplitl [Hun4']; { iexact Hun4' }; iintro %locs7 %⟨hsorted7, hperm7⟩
  iapply (step_call_1arg_noSafe_ctx hwide env TermPost tid caller_fr func callers up locs7 caller_ret_ptr pt3 ret_ptr nb ub b2 _ newUnchFn newUnchName nuPtr t3 ret nu0 ba3 b3 (some bu3) a3_stmts (.Ptr (.Raw .ElementCount)) (nonNullTy .ElementCount) (.Ptr (.Raw .ElementCount)) (.Ptr (thin_ptr.widen (some (.ElementCount count))))
    (fun args => iprop(⌜args = [(.Ptr (thin_ptr.widen (some (.ElementCount count))), .Ptr (.Raw .ElementCount))] ∧ (IntType.usizeTy T).canRepresent count = true ∧ SpecInt.inBounds thin_ptr.addr .Unsigned (Target.ptrSize T) = true ∧ thin_ptr.addr ≠ 0⌝)) (fun rv => iprop(⌜rv = .Ptr (thin_ptr.widen (some (.ElementCount count)))⌝))) <;>
    (first | exact hbb2 | rfl | exact hft3 | exact hfret | exact sm_get_of_perm_sorted hsorted7 hperm7 (by simp) | exact hwf_rawE | exact hwf_r | exact hno_rawE | exact hno_r | exact hNuPtr | exact hNuFrom | exact hNuWf | exact hNuLoc | exact hNuConv | exact hNuRet | exact hNuArgs | exact hNuA0 | exact checkAbiCompat_nonNull_self .ElementCount (Or.inr rfl) | exact checkAbiCompat_raw_self .ElementCount (Or.inr rfl) | exact hb_a3 | exact ha3 | skip)
  inext; isplitl [Hun_ret]; { iexact Hun_ret }; isplitl [Hpt3]; { iexact Hpt3 }; isplitr; { ipureintro; exact ⟨rfl, hcnt, haddr, hnz⟩ }; isplitr; { iexact Hnu }; iintro %rv3 %hrv3 Hun3' Hpret; subst rv3
  iapply (step_dead_uninit env TermPost tid (callers ++ [caller_fr]) func locs7 (.BackToCaller (some nb) ub caller_ret_ptr) up t3 pt3 (.Ptr (.Raw .ElementCount)) id3 ((Target.ptrSize T).mulNat 2) (Target.ptrAlign T) b3 _ [(ret, ret_ptr), (a0, p0), (a1, p1)]) <;> (first | exact hbb3 | rfl | exact hft3 | exact hlay_rawE | exact hprov3 | exact hsorted7 | exact hperm7 | skip)
  isplitl [Htok3]; { iexact Htok3 }; isplitl [Hun3']; { iexact Hun3' }; iintro %locs8 %⟨hsorted8, hperm8⟩
  iapply (step_ret_2arg hwide env TermPost tid caller_fr func callers up ret a0 a1 ret_ptr p0 p1 caller_ret_ptr nb ub (nonNullTy .None) (.Int (IntType.usizeTy T)) (nonNullTy .ElementCount)
    (.Ptr (thin_ptr.widen none)) (.Int count) (.Ptr (thin_ptr.widen (some (.ElementCount count)))) id_ret id0 id1 (Target.ptrSize T) (Target.ptrSize T) ((Target.ptrSize T).mulNat 2) (Target.ptrAlign T) ual (Target.ptrAlign T) b3 _ locs8 hret hfret hfa0 hfa1 hlay_nn hlay_u hlay_r hno_r hwf_r hprov_ret hprov0 hprov1 hsorted8 hperm8 _ hbb3 rfl rfl); iframe Htok_ret Hpret Htok0 Hp0 Htok1 Hp1 HdstU Hcont

/-! ### 3B. `ManuallyDrop`, `Box`, and `BoxRaw` Shims -/

private theorem live_wp_assign_tuple1_uninit
    {T : Type} [Target T] {hlc : HasLC} {GF : BundledGFunctors} [InvGS_gen hlc GF] [BasicMemGS T GF] [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF] (hwide : Target.WidePtrWf T)
    (env : GlobalEnv (BasicMem T)) (TermPost : TerminationInfo → IProp GF) (tid : ThreadId) (exits : BbName → Thread (BasicMem T) → IProp GF) (callers : SpecList (StackFrame (BasicMem T))) (fr : StackFrame (BasicMem T)) (up : SpecList (ThinPointer (BasicProvenance Unit))) (blk : BasicBlock) (dst src : LocalName) (innerTy wrapTy : Ty) (headLay : TupleHeadLayout)
    (dst_ptr src_ptr : ThinPointer (BasicProvenance Unit)) (dq_src : DFrac) (v : MrValue) (D : IProp GF) (hwrap : wrapTy = .Tuple [(Size.ZERO, innerTy)] headLay none) (hblk : fr.func.blocks.get fr.next_block = some blk) (hne : (fr.next_stmt == blk.statements.len) = false) (hstmt : blk.statements.indexAtM fr.next_stmt = .ret (.Assign (.Local dst) (.Tuple [.Load (.Local src)] wrapTy)))
    (hfdst : fr.func.locals.get dst = some wrapTy) (hdst : fr.locals.get dst = some dst_ptr) (hfsrc : fr.func.locals.get src = some innerTy) (hsrc : fr.locals.get src = some src_ptr) (hwf_dst : wrapTy.Wf T env.prog) (hwf_src : innerTy.Wf T env.prog) (hd : D ⊢ WPi embedLangStep tid (ExceptT.run (env.checkValueDerefLang v innerTy)) @> langH T (threadWP env TermPost) NoErrPost; ⊤{{ _u, D }}) :
    ▷ (live_place_pts_uninit T env { ptr := dst_ptr.widen none, aligned := true } (.own 1) wrapTy ∗
      live_place_pts T env { ptr := src_ptr.widen none, aligned := true } dq_src v innerTy ∗ D ∗
      (live_place_pts T env { ptr := dst_ptr.widen none, aligned := true } (.own 1) (.Tuple [v]) wrapTy -∗
        live_place_pts T env { ptr := src_ptr.widen none, aligned := true } dq_src v innerTy -∗ D -∗
        cfg_region_wp env TermPost tid exits { stack := callers ++ [{ fr with next_stmt := fr.next_stmt + 1 }], state := .Enabled, unwind_payloads := up })) ⊢
      cfg_region_wp env TermPost tid exits { stack := callers ++ [fr], state := .Enabled, unwind_payloads := up } := by
  subst hwrap; refine live_wp_assign_place_uninit env TermPost tid exits callers fr up blk (.Local dst) (.Tuple [.Load (.Local src)] (.Tuple [(Size.ZERO, innerTy)] headLay none)) _ hblk hne hstmt ?_
  iintro ⟨Hdst, Hsrc, HD, Hk⟩; ihave Hpl := wpi_evalPlace_local_pure env TermPost tid callers fr up dst (.Tuple [(Size.ZERO, innerTy)] headLay none) dst_ptr hfdst hdst; iapply IrisITree.wpi_wand $$ Hpl; iintro %res %hres; subst hres; dsimp only; iclear Hpl; apply (iwp_evalValue_tuple (threadWP env TermPost) NoErrPost tid); apply (iwp_evalValueList_cons (threadWP env TermPost) NoErrPost tid); iintro ⟨⟨⟨Hdst, Hsrc⟩, HD⟩, Hk⟩
  ihave Hld := iwp_evalValue_load_local_live (threadWP env TermPost) NoErrPost tid { stack := callers ++ [fr], state := .Enabled, unwind_payloads := up } env fr src innerTy src_ptr dq_src v D (Thread.curFrame_append_singleton callers fr .Enabled up) hfsrc hsrc hwf_src hd $$ [Hsrc HD]
  · iframe Hsrc HD
  iapply IrisITree.wpi_wand $$ Hld; iintro %res2 ⟨%hres2, Hsrc', HD'⟩; subst hres2; dsimp only
  ihave Hnil := iwp_evalValueList_nil (threadWP env TermPost) NoErrPost tid (Ms := ⊤) { stack := callers ++ [fr], state := .Enabled, unwind_payloads := up } env $$ []; · itrivial
  iapply IrisITree.wpi_wand $$ Hnil; iintro %res3 %hres3; rcases res3 with ⟨vs, th3⟩; rcases Prod.mk.inj hres3.symm with ⟨hvs, rfl⟩; subst hvs; dsimp only; icases live_place_pts_extract_val_valid env { ptr := src_ptr.widen none, aligned := true } dq_src v innerTy $$ Hsrc' with ⟨Hsrc', #Hv⟩; isplitr; { ipureintro; exact ⟨rfl, hwide, hwf_dst⟩ }; isplitl [Hdst]; { iexact Hdst }; isplitr; { iunfold val_valid; dsimp only; isplitr; { ipureintro; rfl }; iunfold tuple_fields_valid; isplitr; { iexact Hv }; iunfold tuple_fields_valid; iempintro }
  iintro Hdst'; iexists callers, fr; isplitr; { ipureintro; exact ⟨rfl, rfl⟩ }; iapply Hk $$ Hdst' Hsrc' HD'

private theorem live_wp_assign_tuple2_uninit
    {T : Type} [Target T] {hlc : HasLC} {GF : BundledGFunctors} [InvGS_gen hlc GF] [BasicMemGS T GF] [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF] (hwide : Target.WidePtrWf T)
    (env : GlobalEnv (BasicMem T)) (TermPost : TerminationInfo → IProp GF) (tid : ThreadId) (exits : BbName → Thread (BasicMem T) → IProp GF) (callers : SpecList (StackFrame (BasicMem T))) (fr : StackFrame (BasicMem T)) (up : SpecList (ThinPointer (BasicProvenance Unit))) (blk : BasicBlock) (dst s0 s1 : LocalName) (off0 off1 : Offset) (ty0 ty1 wrapTy : Ty) (headLay : TupleHeadLayout)
    (dst_ptr p0 p1 : ThinPointer (BasicProvenance Unit)) (dq0 dq1 : DFrac) (v0 v1 : MrValue) (hwrap : wrapTy = .Tuple [(off0, ty0), (off1, ty1)] headLay none) (hblk : fr.func.blocks.get fr.next_block = some blk) (hne : (fr.next_stmt == blk.statements.len) = false) (hstmt : blk.statements.indexAtM fr.next_stmt = .ret (.Assign (.Local dst) (.Tuple [.Load (.Local s0), .Load (.Local s1)] wrapTy))) (hfdst : fr.func.locals.get dst = some wrapTy) (hdst : fr.locals.get dst = some dst_ptr)
    (hfs0 : fr.func.locals.get s0 = some ty0) (hs0 : fr.locals.get s0 = some p0) (hfs1 : fr.func.locals.get s1 = some ty1) (hs1 : fr.locals.get s1 = some p1) (hwf_dst : wrapTy.Wf T env.prog) (hwf0 : ty0.Wf T env.prog) (hwf1 : ty1.Wf T env.prog) (hno0 : ty0.hasNoSafePtrs = true) (hno1 : ty1.hasNoSafePtrs = true) :
    ▷ (live_place_pts_uninit T env { ptr := dst_ptr.widen none, aligned := true } (.own 1) wrapTy ∗
      live_place_pts T env { ptr := p0.widen none, aligned := true } dq0 v0 ty0 ∗
      live_place_pts T env { ptr := p1.widen none, aligned := true } dq1 v1 ty1 ∗
      (live_place_pts T env { ptr := dst_ptr.widen none, aligned := true } (.own 1) (.Tuple [v0, v1]) wrapTy -∗
        live_place_pts T env { ptr := p0.widen none, aligned := true } dq0 v0 ty0 -∗
        live_place_pts T env { ptr := p1.widen none, aligned := true } dq1 v1 ty1 -∗
        cfg_region_wp env TermPost tid exits { stack := callers ++ [{ fr with next_stmt := fr.next_stmt + 1 }], state := .Enabled, unwind_payloads := up })) ⊢
      cfg_region_wp env TermPost tid exits { stack := callers ++ [fr], state := .Enabled, unwind_payloads := up } := by
  subst hwrap; refine live_wp_assign_place_uninit env TermPost tid exits callers fr up blk (.Local dst) (.Tuple [.Load (.Local s0), .Load (.Local s1)] (.Tuple [(off0, ty0), (off1, ty1)] headLay none)) _ hblk hne hstmt ?_
  iintro ⟨Hdst, Hp0, Hp1, Hk⟩; ihave Hpl := wpi_evalPlace_local_pure env TermPost tid callers fr up dst (.Tuple [(off0, ty0), (off1, ty1)] headLay none) dst_ptr hfdst hdst; iapply IrisITree.wpi_wand $$ Hpl; iintro %res %hres; subst hres; dsimp only; iclear Hpl; apply (iwp_evalValue_tuple (threadWP env TermPost) NoErrPost tid); apply (iwp_evalValueList_cons (threadWP env TermPost) NoErrPost tid); iintro ⟨⟨⟨Hdst, Hp0⟩, Hp1⟩, Hk⟩
  ihave Hld0 := iwp_evalValue_load_local_noSafePtrs_live (threadWP env TermPost) NoErrPost tid { stack := callers ++ [fr], state := .Enabled, unwind_payloads := up } env fr s0 ty0 p0 dq0 v0 (Thread.curFrame_append_singleton callers fr .Enabled up) hfs0 hs0 hwf0 hno0 $$ Hp0; iapply IrisITree.wpi_wand $$ Hld0; iintro %r0 ⟨%hr0, Hp0'⟩; subst hr0; dsimp only
  apply (iwp_evalValueList_cons (threadWP env TermPost) NoErrPost tid); iintro ⟨⟨⟨Hdst, Hp1⟩, Hk⟩, Hp0'⟩; ihave Hld1 := iwp_evalValue_load_local_noSafePtrs_live (threadWP env TermPost) NoErrPost tid { stack := callers ++ [fr], state := .Enabled, unwind_payloads := up } env fr s1 ty1 p1 dq1 v1 (Thread.curFrame_append_singleton callers fr .Enabled up) hfs1 hs1 hwf1 hno1 $$ Hp1; iapply IrisITree.wpi_wand $$ Hld1; iintro %r1 ⟨%hr1, Hp1'⟩; subst hr1; dsimp only
  ihave Hnil := iwp_evalValueList_nil (threadWP env TermPost) NoErrPost tid (Ms := ⊤) { stack := callers ++ [fr], state := .Enabled, unwind_payloads := up } env $$ []; · itrivial
  iapply IrisITree.wpi_wand $$ Hnil; iintro %r2 %hr2; rcases r2 with ⟨vs, th3⟩; rcases Prod.mk.inj hr2.symm with ⟨hvs, rfl⟩; subst hvs; dsimp only; icases live_place_pts_extract_val_valid env { ptr := p0.widen none, aligned := true } dq0 v0 ty0 $$ Hp0' with ⟨Hp0', #Hv0⟩; icases live_place_pts_extract_val_valid env { ptr := p1.widen none, aligned := true } dq1 v1 ty1 $$ Hp1' with ⟨Hp1', #Hv1⟩; isplitr; { ipureintro; exact ⟨rfl, hwide, hwf_dst⟩ }; isplitl [Hdst]; { iexact Hdst }
  isplitr; { iunfold val_valid; dsimp only; isplitr; { ipureintro; rfl }; iunfold tuple_fields_valid; isplitr; { iexact Hv0 }; iunfold tuple_fields_valid; isplitr; { iexact Hv1 }; iunfold tuple_fields_valid; iempintro }; iintro Hdst'; iexists callers, fr; isplitr; { ipureintro; exact ⟨rfl, rfl⟩ }; iapply Hk $$ Hdst' Hp0' Hp1'

private theorem step_opt_validate_local_ptr
    {T : Type} [Target T] {hlc : HasLC} {GF : BundledGFunctors} [InvGS_gen hlc GF] [BasicMemGS T GF] [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF] (hwide : Target.WidePtrWf T)
    (env : GlobalEnv (BasicMem T)) (TermPost : TerminationInfo → IProp GF) (tid : ThreadId) (exits : BbName → Thread (BasicMem T) → IProp GF) (callers : SpecList (StackFrame (BasicMem T))) (fr : StackFrame (BasicMem T)) (up : SpecList (ThinPointer (BasicProvenance Unit))) (retag : Bool) (pre post : SpecList Statement) (term : Terminator) (kind : BbKind) (loc : LocalName) (ty : Ty) (p : ThinPointer (BasicProvenance Unit)) (v : MrValue) (D : IProp GF)
    (hblk : fr.func.blocks.get fr.next_block = some ⟨pre ++ (if retag then [.Validate (.Local loc) false] else []) ++ post, term, kind⟩) (hn : fr.next_stmt = pre.length) (hfloc : fr.func.locals.get loc = some ty) (hloc : fr.locals.get loc = some p) (hwf : ty.Wf T env.prog) (hd : D ⊢ WPi embedLangStep tid (ExceptT.run (env.checkValueDerefLang v ty)) @> langH T (threadWP env TermPost) NoErrPost; ⊤{{ _u, D }}) :
    (live_place_pts T env { ptr := p.widen none, aligned := true } (.own 1) v ty ∗ D ∗
      (live_place_pts T env { ptr := p.widen none, aligned := true } (.own 1) v ty -∗ D -∗
        cfg_region_wp env TermPost tid exits { stack := callers ++ [{ fr with next_stmt := pre.length + (if retag then 1 else 0) }], state := .Enabled, unwind_payloads := up })) ⊢
      cfg_region_wp env TermPost tid exits { stack := callers ++ [fr], state := .Enabled, unwind_payloads := up } := by
  iintro ⟨Hp, HD, Hk⟩
  cases retag
  · have hfr : ({ fr with next_stmt := pre.length + 0 } : StackFrame (BasicMem T)) = fr := by cases fr; dsimp at hn ⊢; rw [hn]; rfl
    have hfr' : ({ fr with next_stmt := ↑pre.length + if false = true then 1 else 0 } : StackFrame (BasicMem T)) = fr := hfr; rw [hfr']; iapply Hk $$ Hp HD
  · simp only [ite_true] at hblk ⊢
    have hne : (fr.next_stmt == SpecList.len (pre ++ [Statement.Validate (PlaceExpr.Local loc) false] ++ post)) = false := by rw [hn]; simp [SpecList.len]; omega
    have hidx : SpecList.indexAtM (pre ++ [Statement.Validate (PlaceExpr.Local loc) false] ++ post) fr.next_stmt = ITree.ret (Statement.Validate (PlaceExpr.Local loc) false) := by rw [hn, List.append_assoc]; simp [SpecList.indexAtM, assertM, Option.unwrapM]; rfl
    iapply (live_wp_validate_local_ptr hwide env TermPost tid exits callers fr up _ loc false ty p v D hblk hne hidx hfloc hloc hwf hd); inext; isplitl [Hp]; { iexact Hp }; isplitl [HD]; { iexact HD }; iintro Hp HD; rw [← hn]; iapply Hk $$ Hp HD

private theorem live_fn_spec_tuple1_new
    {T : Type} [Target T] {hlc : HasLC} {GF : BundledGFunctors} [InvGS_gen hlc GF] [BasicMemGS T GF] [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF] (hwide : Target.WidePtrWf T)
    (env : GlobalEnv (BasicMem T)) (TermPost : TerminationInfo → IProp GF) (func : Function) (ret a0 tmp : LocalName) (b0 : BbName) (innerTy wrapTy : Ty) (headLay : TupleHeadLayout) (sz : Size) (al : Align) (inVal : MrValue) (D : IProp GF) (retagTmp retagRet : Bool) (hwrap : wrapTy = .Tuple [(Size.ZERO, innerTy)] headLay none) (hwf : func.Wf T env.prog) (hargs : func.args = [a0]) (hret : func.ret = ret) (hstart : func.start = b0) (hdist_tr : tmp ≠ ret) (hdist_ta : tmp ≠ a0) (hfret : func.locals.get ret = some wrapTy) (hfa0 : func.locals.get a0 = some innerTy) (hftmp : func.locals.get tmp = some innerTy)
    (hlay_in : innerTy.layout? T = some (.Sized sz al)) (hlay_w : wrapTy.layout? T = some (.Sized sz al))
    (hbb0 : func.blocks.get b0 = some ⟨
      [.Validate (.Local a0) true, .StorageLive tmp, .Assign (.Local tmp) (.Load (.Local a0))] ++
       (if retagTmp then [.Validate (.Local tmp) false] else []) ++
       [.Assign (.Local ret) (.Tuple [.Load (.Local tmp)] wrapTy)] ++
       (if retagRet then [.Validate (.Local ret) false] else []) ++ [.StorageDead tmp], .Return, .Regular⟩)
    (hd : ∀ tid, D ⊢ WPi embedLangStep tid (ExceptT.run (env.checkValueDerefLang inVal innerTy)) @> langH T (threadWP env TermPost) NoErrPost; ⊤{{ _u, D }}) :
    ⊢ live_fn_spec env TermPost func
        (fun args => iprop(⌜args = [(inVal, innerTy)]⌝ ∗ D))
        (fun ret_val => iprop(⌜ret_val = .Tuple [inVal]⌝ ∗ D)) := by
  have hwf_in := (Function.wf_locals_get hwf hfa0).1; have hwf_w := (Function.wf_locals_get hwf hfret).1; have hsz := ty_wf_layout_sized_validSize T env.prog innerTy sz al hwf_in hlay_in
  have hd_w : ∀ tid, D ⊢ WPi embedLangStep tid (ExceptT.run (env.checkValueDerefLang (.Tuple [inVal]) wrapTy)) @> langH T (threadWP env TermPost) NoErrPost; ⊤{{ _u, D }} := by intro tid; rw [hwrap]; simp [GlobalEnv.checkValueDerefLang, GlobalEnv.checkTupleFieldsDerefLang]; exact hd tid
  iapply (enter_1arg_fn_spec_ctx env TermPost func ret a0 b0 innerTy wrapTy sz sz al al inVal _ _ iprop(emp) D
    hargs hret hstart hfret hfa0 hlay_in hlay_w (fun _ => by iintro ⟨%h0, HD⟩; subst h0; isplitr; { ipureintro; rfl }; iexact HD))
  · intro tid callers caller_fr nb ub caller_ret_ptr up fr_locals ret_ptr p0 id_ret id0 hprov_ret hprov0 hsorted hperm0; iintro ⟨_, HD, Htok_ret, Hun_ret, Htok0, Hp0, HdstU, Hcont⟩; have hg_ret : fr_locals.get ret = some ret_ptr := sm_get_of_perm_sorted hsorted hperm0 (by simp); have hg_a0 : fr_locals.get a0 = some p0 := sm_get_of_perm_sorted hsorted hperm0 (by simp)
    iapply (live_wp_validate_local_ptr hwide env TermPost tid (fun _ _ => iprop(False)) _ _ up _ a0 true innerTy p0 inVal D) <;> (first | exact hbb0 | rfl | exact hfa0 | exact hg_a0 | exact hwf_in | exact hd tid | skip)
    inext; isplitl [Hp0]; { iexact Hp0 }; isplitl [HD]; { iexact HD }; iintro Hp0 HD
    iapply (step_storageLive_perm env TermPost tid _ _ _ up _ tmp innerTy sz al [(ret, ret_ptr), (a0, p0)]) <;> (first | exact hbb0 | rfl | exact hftmp | exact hlay_in | exact hsz | exact hsorted | exact hperm0 | (intro _ hm; simp [hdist_tr, hdist_ta] at hm) | skip)
    inext; iintro %ptmp %idtmp %locs1 %⟨hprov_tmp, _, _, _⟩ %⟨hsorted1, hperm1⟩ Htok_tmp Hun_tmp; dsimp only
    iapply (live_wp_assign_load_local_ptr_uninit hwide env TermPost tid _ _ _ up _ tmp a0 innerTy ptmp p0 (.own 1) inVal D) <;> (first | exact hbb0 | rfl | exact hftmp | exact sm_get_of_perm_sorted hsorted1 hperm1 (by simp) | exact hfa0 | exact sm_get_of_perm_sorted hsorted1 hperm1 (by simp) | exact hwf_in | exact hd tid | skip)
    inext; isplitl [Hun_tmp]; { iexact Hun_tmp }; isplitl [Hp0]; { iexact Hp0 }; isplitl [HD]; { iexact HD }; iintro Hptmp Hp0 HD; dsimp only
    let preTmp : SpecList Statement := [.Validate (.Local a0) true, .StorageLive tmp, .Assign (.Local tmp) (.Load (.Local a0))]
    let postTmp : SpecList Statement := [.Assign (.Local ret) (.Tuple [.Load (.Local tmp)] wrapTy)] ++ (if retagRet then [.Validate (.Local ret) false] else []) ++ [.StorageDead tmp]
    have hbb_tmp : func.blocks.get b0 = some ⟨preTmp ++ (if retagTmp then [.Validate (.Local tmp) false] else []) ++ postTmp, .Return, .Regular⟩ := by
      dsimp only [preTmp, postTmp]; rw [hbb0]; simp only [List.append_assoc]
    iapply (step_opt_validate_local_ptr hwide env TermPost tid (fun _ _ => iprop(False)) _ _ up retagTmp preTmp postTmp .Return .Regular tmp innerTy ptmp inVal D)
    { exact hbb_tmp }; { rfl }; { exact hftmp }; { exact sm_get_of_perm_sorted hsorted1 hperm1 (by simp) }; { exact hwf_in }; { exact hd tid }
    isplitl [Hptmp]; { iexact Hptmp }; isplitl [HD]; { iexact HD }; iintro Hptmp HD; dsimp only
    iapply (live_wp_assign_tuple1_uninit hwide env TermPost tid _ _ _ up _ ret tmp innerTy wrapTy headLay ret_ptr ptmp (.own 1) inVal D hwrap)
    { exact hbb0 }; { cases retagTmp <;> rfl }; { cases retagTmp <;> rfl }; { exact hfret }; { exact sm_get_of_perm_sorted hsorted1 hperm1 (by simp) }; { exact hftmp }; { exact sm_get_of_perm_sorted hsorted1 hperm1 (by simp) }; { exact hwf_w }; { exact hwf_in }; { exact hd tid }
    inext; isplitl [Hun_ret]; { iexact Hun_ret }; isplitl [Hptmp]; { iexact Hptmp }; isplitl [HD]; { iexact HD }; iintro Hpret Hptmp HD; dsimp only
    let preStmts : SpecList Statement := [.Validate (.Local a0) true, .StorageLive tmp, .Assign (.Local tmp) (.Load (.Local a0))] ++ (if retagTmp then [.Validate (.Local tmp) false] else []) ++ [.Assign (.Local ret) (.Tuple [.Load (.Local tmp)] wrapTy)]
    have hbb_ret : func.blocks.get b0 = some ⟨preStmts ++ (if retagRet then [.Validate (.Local ret) false] else []) ++ [.StorageDead tmp], .Return, .Regular⟩ := by
      dsimp only [preStmts]; exact hbb0
    have hn_ret : ((↑preTmp.length + if retagTmp = true then 1 else 0) + 1 : Int) = ↑preStmts.length := by
      dsimp only [preTmp, preStmts]; cases retagTmp <;> rfl
    iapply (step_opt_validate_local_ptr hwide env TermPost tid (fun _ _ => iprop(False)) _ _ up retagRet preStmts [.StorageDead tmp] .Return .Regular ret wrapTy ret_ptr (.Tuple [inVal]) D)
    { exact hbb_ret }; { exact hn_ret }; { exact hfret }; { exact sm_get_of_perm_sorted hsorted1 hperm1 (by simp) }; { exact hwf_w }; { exact hd_w tid }
    isplitl [Hpret]; { iexact Hpret }; isplitl [HD]; { iexact HD }; iintro Hpret HD; dsimp only
    iapply (step_dead_pts env TermPost tid (callers ++ [caller_fr]) func locs1 (.BackToCaller (some nb) ub caller_ret_ptr) up tmp ptmp innerTy inVal idtmp sz al b0 _ [(ret, ret_ptr), (a0, p0)])
    { exact hbb0 }; { cases retagTmp <;> cases retagRet <;> rfl }; { cases retagTmp <;> cases retagRet <;> rfl }; { exact hftmp }; { exact hlay_in }; { exact hprov_tmp }; { exact hsorted1 }; { exact hperm1 }
    isplitl [Htok_tmp]; { iexact Htok_tmp }; isplitl [Hptmp]; { iexact Hptmp }; iintro %locs2 %⟨hsorted2, hperm2⟩
    iapply (live_wp_return_fn_ptr_live hwide env TermPost tid _ caller_fr _ callers up _ nb ub caller_ret_ptr ret_ptr wrapTy (.Tuple [inVal]) id_ret sz al [(a0, p0)] D _)
    { exact hbb0 }; { cases retagTmp <;> cases retagRet <;> rfl }; { rfl }; { rfl }; { rw [hret]; exact hfret }; { rw [hret]; exact sm_get_of_perm_sorted hsorted2 hperm2 (by simp) }; { rw [hret]; exact hperm2 }; { exact hprov_ret }; { exact hlay_w }; { exact hwf_w }; { exact hd_w tid }
    isplitl [HD]; { iexact HD }; isplitl [Htok_ret]; { iexact Htok_ret }; isplitl [Hpret]; { iexact Hpret }; isplitl [HdstU]; { iexact HdstU }; isplitl [Hcont]; { iexact Hcont }; isplitl [Htok0 Hp0]
    · simp only [listSep]; isplitl [Htok0 Hp0]; { iapply (live_local_slot_res_of_pts env func a0 p0 id0 sz al inVal innerTy hfa0 hlay_in hprov0); iframe Htok0 Hp0 }; iempintro
    · iintro HD; isplitr; { ipureintro; rfl }; iexact HD
  · iempintro

/-- `ManuallyDrop::new` (`arc mono #23`): wraps any value `inVal : innerTy` (including `Box<T>`) into `ManuallyDrop<T>`. -/
theorem live_fn_spec_manuallyDrop_new
    {T : Type} [Target T] {hlc : HasLC} {GF : BundledGFunctors} [InvGS_gen hlc GF] [BasicMemGS T GF] [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF] (hwide : Target.WidePtrWf T)
    (env : GlobalEnv (BasicMem T)) (TermPost : TerminationInfo → IProp GF) (func : Function) (ret a0 tmp : LocalName) (b0 : BbName) (innerTy mdTy : Ty) (headLay : TupleHeadLayout) (sz : Size) (al : Align) (inVal : MrValue) (D : IProp GF) (retagTmp retagRet : Bool) (hmd : mdTy = .Tuple [(Size.ZERO, innerTy)] headLay none) (hwf : func.Wf T env.prog) (hargs : func.args = [a0]) (hret : func.ret = ret) (hstart : func.start = b0) (hdist_tr : tmp ≠ ret) (hdist_ta : tmp ≠ a0) (hfret : func.locals.get ret = some mdTy) (hfa0 : func.locals.get a0 = some innerTy) (hftmp : func.locals.get tmp = some innerTy)
    (hlay_in : innerTy.layout? T = some (.Sized sz al)) (hlay_md : mdTy.layout? T = some (.Sized sz al))
    (hbb0 : func.blocks.get b0 = some ⟨
      [.Validate (.Local a0) true, .StorageLive tmp, .Assign (.Local tmp) (.Load (.Local a0))] ++
       (if retagTmp then [.Validate (.Local tmp) false] else []) ++
       [.Assign (.Local ret) (.Tuple [.Load (.Local tmp)] mdTy)] ++
       (if retagRet then [.Validate (.Local ret) false] else []) ++ [.StorageDead tmp], .Return, .Regular⟩)
    (hd : ∀ tid, D ⊢ WPi embedLangStep tid (ExceptT.run (env.checkValueDerefLang inVal innerTy)) @> langH T (threadWP env TermPost) NoErrPost; ⊤{{ _u, D }}) :
    ⊢ live_fn_spec env TermPost func
        (fun args => iprop(⌜args = [(inVal, innerTy)]⌝ ∗ D))
        (fun ret_val => iprop(⌜ret_val = .Tuple [inVal]⌝ ∗ D)) :=
  live_fn_spec_tuple1_new hwide env TermPost func ret a0 tmp b0 innerTy mdTy headLay sz al inVal D retagTmp retagRet hmd hwf hargs hret hstart hdist_tr hdist_ta hfret hfa0 hftmp hlay_in hlay_md hbb0 hd

private theorem live_wp_assign_addrOf_deref_field0_handle_uninit
    {T : Type} [Target T] {hlc : HasLC} {GF : BundledGFunctors} [InvGS_gen hlc GF] [BasicMemGS T GF] [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF] (hwide : Target.WidePtrWf T)
    (env : GlobalEnv (BasicMem T)) (TermPost : TerminationInfo → IProp GF) (tid : ThreadId) (exits : BbName → Thread (BasicMem T) → IProp GF) (callers : SpecList (StackFrame (BasicMem T))) (fr : StackFrame (BasicMem T)) (up : SpecList (ThinPointer (BasicProvenance Unit))) (blk : BasicBlock) (dst r : LocalName) (mdPointee innerPointee : PointeeInfo) (mdTy innerTy : Ty) (headLay : TupleHeadLayout)
    (sz : Size) (al : Align) (dst_ptr r_ptr : ThinPointer (BasicProvenance Unit)) (p_ptr : Pointer (BasicProvenance Unit)) (dq_r : DFrac) (v : MrValue) (Back : MrValue → IProp GF) (hmd : mdTy = .Tuple [(Size.ZERO, innerTy)] headLay none) (hblk : fr.func.blocks.get fr.next_block = some blk) (hne : (fr.next_stmt == blk.statements.len) = false)
    (hstmt : blk.statements.indexAtM fr.next_stmt =
      .ret (.Assign (.Local dst) (.AddrOf (.Field (.Deref (.Load (.Local r)) mdTy) 0) (.Ref .Mutable innerPointee))))
    (hfdst : fr.func.locals.get dst = some (mutRefTy innerPointee)) (hdst : fr.locals.get dst = some dst_ptr) (hfr : fr.func.locals.get r = some (mutRefTy mdPointee)) (hr : fr.locals.get r = some r_ptr) (hwf_out : (mutRefTy innerPointee).Wf T env.prog) (hwf_in : (mutRefTy mdPointee).Wf T env.prog) (hwf_md : mdTy.Wf T env.prog) (hmeta : p_ptr.metadata = none) (hal_md : env.computeAlign mdPointee.layout p_ptr.metadata = .ret al) (hal_in : env.computeAlign innerPointee.layout p_ptr.metadata = .ret al) (hsz_md : env.computeSize mdPointee.layout p_ptr.metadata = .ret sz) (hsz_in : env.computeSize innerPointee.layout p_ptr.metadata = .ret sz)
    (hlay_md : mdTy.layout? T = some (.Sized sz al)) (hlay_in : innerTy.layout? T = some (.Sized sz al)) (haligned_md : al.isAligned p_ptr.thin_pointer.addr = true) (hinb_zero : SpecInt.inBounds Size.ZERO.bytes .Signed (Target.ptrSize T) = true) (hmk_in : innerPointee.layout.metaKind = .None) (hinh_in : innerPointee.inhabited = true) :
    let p : MrPlace := { ptr := p_ptr, aligned := true }
    ▷ (live_place_pts_uninit T env { ptr := dst_ptr.widen none, aligned := true } (.own 1) (mutRefTy innerPointee) ∗
      live_place_pts T env { ptr := r_ptr.widen none, aligned := true } dq_r (.Ptr p_ptr) (mutRefTy mdPointee) ∗
      liveMutRefD T env mdTy sz p (.Tuple [v]) Back ∗
      (live_place_pts T env { ptr := dst_ptr.widen none, aligned := true } (.own 1) (.Ptr p_ptr) (mutRefTy innerPointee) -∗
        live_place_pts T env { ptr := r_ptr.widen none, aligned := true } dq_r (.Ptr p_ptr) (mutRefTy mdPointee) -∗
        liveMutRefD T env innerTy sz p v (fun w => liveMutRefD T env mdTy sz p (.Tuple [w]) Back) -∗
        cfg_region_wp env TermPost tid exits { stack := callers ++ [{ fr with next_stmt := fr.next_stmt + 1 }], state := .Enabled, unwind_payloads := up })) ⊢
      cfg_region_wp env TermPost tid exits { stack := callers ++ [fr], state := .Enabled, unwind_payloads := up } := by
  intro p; subst hmd; refine live_wp_assign_place_uninit env TermPost tid exits callers fr up blk (.Local dst) (.AddrOf (.Field (.Deref (.Load (.Local r)) (.Tuple [(Size.ZERO, innerTy)] headLay none)) 0) (.Ref .Mutable innerPointee)) _ hblk hne hstmt ?_
  iintro ⟨Hdst, Hr, Hh, Hk⟩; ihave Hpl := wpi_evalPlace_local_pure env TermPost tid callers fr up dst (mutRefTy innerPointee) dst_ptr hfdst hdst; iapply IrisITree.wpi_wand $$ Hpl; iintro %res %hres; subst hres; dsimp only; iclear Hpl; have hty_lay := Ty.layout_eq_ret_of_layout? T (.Tuple [(Size.ZERO, innerTy)] headLay none) (.Sized sz al) hlay_md; have hfld_lay := Ty.layout_eq_ret_of_layout? T innerTy (.Sized sz al) hlay_in
  have hal_tup : ∀ f ∈ ([(Size.ZERO, innerTy)] : List (Offset × Ty)), ∀ fsz fal, f.2.layout? T = some (.Sized fsz fal) → fal.isAligned (p.ptr.thin_pointer.addr + f.1.bytes) = true := by intro f hf fsz fal hfl; simp at hf; rcases hf with ⟨rfl, rfl⟩; rw [hlay_in] at hfl; cases hfl; simp [Size.ZERO, Size.bytes, p, haligned_md]
  have hp_zero : placeOffset p Size.ZERO = p := by cases p_ptr; cases hmeta; simp [p, placeOffset, Size.ZERO, Size.bytes, ThinPointer.widen]
  apply (iwp_evalValue_addrOf (threadWP env TermPost) NoErrPost tid); apply (iwp_evalPlace_field (threadWP env TermPost) NoErrPost tid); apply (iwp_evalPlace_deref_safe_live (threadWP env TermPost) NoErrPost tid); iintro ⟨⟨⟨Hdst, Hr⟩, Hh⟩, Hk⟩; icases live_place_pts_extract_val_valid env { ptr := r_ptr.widen none, aligned := true } dq_r (.Ptr p_ptr) (mutRefTy mdPointee) $$ Hr with ⟨Hr, #Hv⟩; icases live_ptr_valid_of_val_valid env (.Ptr p_ptr) (.Ref .Mutable mdPointee) $$ Hv with ⟨%p_ptr', %heq_p, #Hpv_in⟩; cases heq_p
  icases (show ptr_valid T env p_ptr (.Ref .Mutable mdPointee) ⊢@{IProp GF} ⌜SpecInt.inBounds p_ptr.thin_pointer.addr .Unsigned (Target.ptrSize T) = true⌝ from by unfold ptr_valid; simp; iintro ⟨%haddr, _⟩; ipureintro; exact haddr) $$ Hpv_in with %haddr0
  have haddr_u : SpecInt.inBounds (p.ptr.thin_pointer.addr + Size.ZERO.bytes) .Unsigned (Target.ptrSize T) = true := by simpa [Size.ZERO, Size.bytes, p] using haddr0
  iunfold liveMutRefD at Hh
  ihave Hreb := mutRefHandle_reborrow (fun pl w => iprop(live_place_pts T env pl (.own 1) w (.Tuple [(Size.ZERO, innerTy)] headLay none) ∗ live_place_inbounds T pl sz)) p (.Tuple [v]) Back $$ Hh; iunfold mutRefHandle at Hreb; icases Hreb with ⟨⟨Hmd_pts, #Hinb⟩, Hback⟩
  ihave Hld := iwp_evalValue_load_local_live (threadWP env TermPost) NoErrPost tid { stack := callers ++ [fr], state := .Enabled, unwind_payloads := up }
    env fr r (mutRefTy mdPointee) r_ptr dq_r (.Ptr p_ptr) iprop(live_place_pts T env p (.own 1) (.Tuple [v]) (.Tuple [(Size.ZERO, innerTy)] headLay none) ∗ live_place_inbounds T p sz)
    (Thread.curFrame_append_singleton callers fr .Enabled up) hfr hr hwf_in (live_checkValueDeref_ptr_sized (threadWP env TermPost) NoErrPost tid env p (.own 1) (.Tuple [v]) (.Tuple [(Size.ZERO, innerTy)] headLay none) (.Ref .Mutable mdPointee) mdPointee sz al rfl hsz_md hlay_md) $$ [Hr Hmd_pts]; · iframe Hr Hmd_pts Hinb
  iapply IrisITree.wpi_wand $$ Hld; iintro %res_r ⟨%hres_r, Hr', ⟨Hmd', #Hinb'⟩⟩; subst hres_r; dsimp only; iexists p_ptr, (.Ref .Mutable mdPointee), mdPointee, al, sz, (.Sized sz al), al, (.own 1), (.Tuple [v]), (.Tuple [(Size.ZERO, innerTy)] headLay none), al; isplitr; { ipureintro; exact ⟨rfl, rfl, rfl, hal_md, haligned_md, hsz_md, hty_lay, (by rw [hmeta]; rfl), hlay_md⟩ }; simp only [haligned_md]; isplitl [Hmd']; { iexact Hmd' }; isplitr; { iexact Hinb' }; iintro Hmd''
  icases live_place_pts_to_ptr_inbounds_offset_acc (GF := GF) env p (.own 1) (.Tuple [v]) (.Tuple [(Size.ZERO, innerTy)] headLay none) sz al Size.ZERO Size.ZERO hlay_md (Nat.zero_le _) $$ [Hmd''] with ⟨%dq_a, Hraw, Halive, Hclose_raw⟩; · iframe Hmd'' Hinb'
  have hcomp_sz : env.computeSize (.Sized sz al) p.ptr.metadata = .ret sz := by rw [hmeta]; unfold GlobalEnv.computeSize LayoutStrategy.computeSizeAndAlign; rfl
  have hplace_zero : (placeOffset p Size.ZERO).ptr.thin_pointer = p.ptr.thin_pointer := by cases p_ptr; simp [p, placeOffset, Size.ZERO, Size.bytes, ThinPointer.widen]
  have hp_thin : ({ addr := p_ptr.thin_pointer.addr + Size.ZERO.bytes, provenance := p_ptr.thin_pointer.provenance : ThinPointer (BasicProvenance Unit) }.widen none) = p_ptr := by cases p_ptr; cases hmeta; simp [Size.ZERO, Size.bytes, ThinPointer.widen]
  iexists [(Size.ZERO, innerTy)], headLay, none, Size.ZERO, innerTy, (.Sized sz al), sz, (.Sized sz al), dq_a; isplitr; · ipureintro; refine ⟨rfl, by simp, by simp [SpecList.len], rfl, hty_lay, hcomp_sz, Nat.zero_le _, hfld_lay, hinb_zero, haddr_u⟩
  isplitl [Halive]; { rw [← hplace_zero]; iexact Halive }; iintro Halive'
  ihave Hmd''' := Hclose_raw $$ Hraw [Halive']; · rw [hplace_zero]; iexact Halive'
  icases live_place_pts_tuple_field_acc_write (GF := GF) env p [v] [(Size.ZERO, innerTy)] headLay 0 Size.ZERO innerTy hwf_md hal_tup rfl $$ Hmd''' with ⟨%vf, %hvf, Hfld, Hclose_w⟩; simp at hvf; subst vf; icases (show live_place_pts T env (placeOffset p Size.ZERO) (.own 1) v innerTy ⊢ live_place_pts T env p (.own 1) v innerTy from by rw [hp_zero]) $$ Hfld with Hfld; simp only [LayoutStrategy.isSized, Bool.not_true, Bool.false_eq_true, ↓reduceIte, hp_thin]
  iexists callers, fr, iprop(live_place_pts T env p (.own 1) v innerTy ∗ live_place_inbounds T p sz); isplitr; { ipureintro; exact ⟨rfl, live_checkPtrDeref_ptr_sized (threadWP env TermPost) NoErrPost tid env p (.own 1) v innerTy (.Ref .Mutable innerPointee) innerPointee sz al rfl hsz_in hlay_in⟩ }
  icases (show ptr_valid T env p_ptr (.Ref .Mutable mdPointee) ⊢@{IProp GF} ptr_valid T env p_ptr (.Ref .Mutable innerPointee) from by
    unfold ptr_valid; dsimp only [PtrType.safePointee, PtrType.metaKind]; rw [hmk_in, hmeta]
    iintro ⟨#H1, ⟨%_, %sz0, %al0, %hp0⟩⟩; have hsz0 := hp0.1; rw [← hmeta, hsz_md] at hsz0; cases hsz0
    isplitr; { iexact H1 }; isplitr; { ipureintro; trivial }; iexists sz, al; ipureintro; exact ⟨(by rw [← hmeta]; exact hsz_in), (by rw [← hmeta]; exact hal_in), hp0.2.2.1, hp0.2.2.2.1, haligned_md, hinh_in⟩) $$ Hpv_in with #Hpv_out
  isplitr; { iexact Hpv_out }; isplitl [Hfld]; { iframe Hfld Hinb' }; iintro ⟨#Hpv', ⟨Hfld', #Hinb''⟩⟩; isplitr; { ipureintro; exact ⟨trivial, hwide, hwf_out⟩ }; isplitl [Hdst]; { iexact Hdst }; isplitl [Hpv']; { iapply live_val_valid_ptr $$ Hpv' }; iintro Hdst'; iexists callers, fr; isplitr; { ipureintro; exact ⟨rfl, trivial⟩ }; iapply Hk $$ Hdst' Hr'; iunfold liveMutRefD; iunfold mutRefHandle; dsimp only [p]; isplitl [Hfld']; { iframe Hfld' Hinb'' }
  · iintro %w ⟨Hpw, #Hinbw⟩; icases (show live_place_pts T env p (.own 1) w innerTy ⊢ live_place_pts T env (placeOffset p Size.ZERO) (.own 1) w innerTy from by rw [hp_zero]) $$ Hpw with Hpw; ihave Hmd_w := Hclose_w $$ %w Hpw
    have hset : live_place_pts T env p (.own 1) (.Tuple ([v].set 0 w)) (.Tuple [(Size.ZERO, innerTy)] headLay none) ⊢@{IProp GF} live_place_pts T env p (.own 1) (.Tuple [w]) (.Tuple [(Size.ZERO, innerTy)] headLay none) := by have : ([v].set 0 w : List MrValue) = [w] := rfl; rw [this]
    ihave Hmd_w' := hset $$ Hmd_w; imod Hback $$ %(.Tuple [w]) [Hmd_w'] with ⟨Hmd_out, Hbk'⟩; · iframe Hmd_w' Hinbw
    imodintro; iframe Hmd_out Hbk'

private theorem live_wp_assign_transmute_boxRaw_to_box_uninit
    {T : Type} [Target T] {hlc : HasLC} {GF : BundledGFunctors} [InvGS_gen hlc GF] [BasicMemGS T GF] [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF] (hwide : Target.WidePtrWf T)
    (env : GlobalEnv (BasicMem T)) (TermPost : TerminationInfo → IProp GF) (tid : ThreadId) (exits : BbName → Thread (BasicMem T) → IProp GF) (callers : SpecList (StackFrame (BasicMem T))) (fr : StackFrame (BasicMem T)) (up : SpecList (ThinPointer (BasicProvenance Unit))) (blk : BasicBlock) (dst src : LocalName) (boxRawTy boxTy allocTy : Ty) (headLay : TupleHeadLayout)
    (off1 sz : Size) (al al_nn : Align) (pointee : PointeeInfo) (dst_ptr src_ptr : ThinPointer (BasicProvenance Unit)) (dq_src : DFrac) (ptr : Pointer (BasicProvenance Unit)) (allocVal : MrValue) (D : IProp GF) (hbr : boxRawTy = .Tuple [(Size.ZERO, nonNullTy .None), (off1, allocTy)] headLay none) (hbox : boxTy = .Ptr (.Box pointee)) (hmk : pointee.layout.metaKind = .None) (hblk : fr.func.blocks.get fr.next_block = some blk) (hne : (fr.next_stmt == blk.statements.len) = false)
    (hstmt : blk.statements.indexAtM fr.next_stmt = .ret (.Assign (.Local dst) (.UnOp (.Cast (.Transmute boxTy)) (.Load (.Local src))))) (hfdst : fr.func.locals.get dst = some boxTy) (hdst : fr.locals.get dst = some dst_ptr) (hfsrc : fr.func.locals.get src = some boxRawTy) (hsrc : fr.locals.get src = some src_ptr) (hwf_dst : boxTy.Wf T env.prog) (hwf_src : boxRawTy.Wf T env.prog) (hwf_nn : (nonNullTy .None).Wf T env.prog) (hlay_br : boxRawTy.layout? T = some (.Sized sz al)) (hlay_nn : (nonNullTy .None).layout? T = some (.Sized sz al_nn))
    (hno_al : allocTy.hasNoSafePtrs = true) (henc_al : allocTy.encode T allocVal = .ret []) (hoff1 : off1.bytesNat ≤ sz.bytesNat) (hd_box : D ⊢ WPi embedLangStep tid (ExceptT.run (env.checkValueDerefLang (.Ptr ptr) boxTy)) @> langH T (threadWP env TermPost) NoErrPost; ⊤{{ _u, D }}) :
    ▷ (live_place_pts_uninit T env { ptr := dst_ptr.widen none, aligned := true } (.own 1) boxTy ∗
      live_place_pts T env { ptr := src_ptr.widen none, aligned := true } dq_src (.Tuple [.Ptr ptr, allocVal]) boxRawTy ∗
      ptr_valid T env ptr (.Box pointee) ∗ D ∗
      (live_place_pts T env { ptr := dst_ptr.widen none, aligned := true } (.own 1) (.Ptr ptr) boxTy -∗
        live_place_pts T env { ptr := src_ptr.widen none, aligned := true } dq_src (.Tuple [.Ptr ptr, allocVal]) boxRawTy -∗ D -∗
        cfg_region_wp env TermPost tid exits { stack := callers ++ [{ fr with next_stmt := fr.next_stmt + 1 }], state := .Enabled, unwind_payloads := up })) ⊢
      cfg_region_wp env TermPost tid exits { stack := callers ++ [fr], state := .Enabled, unwind_payloads := up } := by
  subst hbr hbox; refine live_wp_assign_place_uninit env TermPost tid exits callers fr up blk (.Local dst) (.UnOp (.Cast (.Transmute (.Ptr (.Box pointee)))) (.Load (.Local src))) _ hblk hne hstmt ?_; iintro ⟨Hdst, Hsrc, #Hpv_box, HD, Hk⟩; ihave Hpl := wpi_evalPlace_local_pure env TermPost tid callers fr up dst (.Ptr (.Box pointee)) dst_ptr hfdst hdst; iapply IrisITree.wpi_wand $$ Hpl; iintro %res %hres; subst hres; dsimp only; iclear Hpl; have hwf_raw := raw_wf_of_nonNull hwf_nn
  have hno_src : (Ty.Tuple [(Size.ZERO, nonNullTy .None), (off1, allocTy)] headLay none).hasNoSafePtrs = true := by simp [Ty.hasNoSafePtrs, Ty.hasNoSafePtrsFields, nonNullTy, hno_al]; rfl
  apply (iwp_evalValue_unOp_cast_transmute (threadWP env TermPost) NoErrPost tid); apply (iwp_evalValue_load_noSafePtrs_live (threadWP env TermPost) NoErrPost tid); iintro ⟨⟨⟨⟨Hdst, Hsrc⟩, #Hpv_box⟩, HD⟩, Hk⟩; ihave Hpl_s := wpi_evalPlace_local_pure env TermPost tid callers fr up src (Ty.Tuple [(Size.ZERO, nonNullTy .None), (off1, allocTy)] headLay none) src_ptr hfsrc hsrc; iapply IrisITree.wpi_wand $$ Hpl_s; iintro %res_s %hres_s; subst hres_s; dsimp only; iclear Hpl_s
  iexists dq_src, (.Tuple [.Ptr ptr, allocVal]); isplitr; { ipureintro; exact ⟨hwf_src, hno_src⟩ }; isplitl [Hsrc]; { iexact Hsrc }; iintro Hsrc'; icases live_place_pts_extract_val_valid env { ptr := src_ptr.widen none, aligned := true } dq_src (.Tuple [.Ptr ptr, allocVal]) (Ty.Tuple [(Size.ZERO, nonNullTy .None), (off1, allocTy)] headLay none) $$ Hsrc' with ⟨Hsrc', #Hv_src⟩
  icases (show val_valid T env (.Tuple [.Ptr ptr, allocVal]) (Ty.Tuple [(Size.ZERO, nonNullTy .None), (off1, allocTy)] headLay none) ⊢@{IProp GF} ptr_valid T env ptr (.Raw .None) from by
    have hnn_eq : nonNullTy .None = .PatternedPrim (.Ptr (.Raw .None)) .PatternedPtrNonNull := rfl; rw [hnn_eq]; iunfold val_valid; iintro ⟨_, Htf⟩; iunfold tuple_fields_valid at Htf; icases Htf with ⟨Hv0, _⟩
    iunfold val_valid at Hv0; icases Hv0 with ⟨#Hv1, _⟩; iunfold val_valid at Hv1; iexact Hv1) $$ Hv_src with #Hpv_raw
  icases (show ptr_valid T env ptr (.Raw .None) ⊢@{IProp GF} ⌜SpecInt.inBounds ptr.thin_pointer.addr .Unsigned (Target.ptrSize T) = true ∧ ptrMetaValid T .None ptr.metadata⌝ from by
    unfold ptr_valid ptrMetaValid; iintro ⟨%ha, %hm, _⟩; ipureintro; refine ⟨ha, ?_⟩; cases hm_eq : ptr.metadata <;> simp [PtrType.metaKind, hm_eq] at hm; rfl) $$ Hpv_raw with ⟨%haddr, %hmeta⟩
  obtain ⟨sz0, bs, henc_raw, hdec_raw, hlay0⟩ := rawPtr_encode_decode_exists T hwide env.prog .None ptr.thin_pointer ptr.metadata hwf_raw (Or.inl rfl) hmeta haddr
  have hptr_eq : ptr.thin_pointer.widen ptr.metadata = ptr := by cases ptr; rfl
  rw [hptr_eq] at henc_raw hdec_raw
  have hsz_eq : sz0 = sz := by
    have hnn := nonNullTy_layout?_none T; rw [hnn] at hlay_nn; cases hlay_nn; have hl : (Ty.Ptr (.Raw .None)).layout T = .ret (.Sized (Target.ptrSize T) (Target.ptrAlign T)) := rfl; rw [hl] at hlay0; cases hlay0; rfl
  subst hsz_eq
  have henc_nn : (nonNullTy .None).encode T (.Ptr ptr) = .ret bs := by unfold nonNullTy Ty.encode; exact henc_raw
  have hbs_len : bs.length = sz0.bytesNat := Ty.encode_length env.prog (.Ptr (.Raw .None)) (.Ptr ptr) bs sz0 al_nn hwf_raw (by unfold nonNullTy at hlay_nn; exact hlay_nn) ((runPanic_eq_ok_iff _ _).mpr henc_raw)
  have henc_br : (Ty.Tuple [(Size.ZERO, nonNullTy .None), (off1, allocTy)] headLay none).encode T (.Tuple [.Ptr ptr, allocVal]) = .ret bs := by
    cases hhd0 : headLay.headSizeAndAlign with | mk sz_hd al_hd =>
    simp [Ty.layout?, hhd0] at hlay_br; rcases hlay_br with ⟨rfl, _⟩; have hw0 := writeSubsliceAtIndexM_eq_ret (List.replicate sz_hd.raw (AbstractByte.Uninit : AbstractByte (BasicProvenance Unit))) bs Size.ZERO.bytes (by simp [Size.ZERO, Size.bytes]) (by simp [Size.ZERO, hbs_len, Size.bytes, Size.bytesNat]); have hw1 := writeSubsliceAtIndexM_eq_ret bs ([] : List (AbstractByte (BasicProvenance Unit))) off1.bytes (Int.natCast_nonneg _) (by simpa [Size.bytesNat, hbs_len, Size.bytes] using hoff1)
    have hwb0 : SpecList.writeSubsliceAtIndexM (List.replicate sz_hd.raw (AbstractByte.Uninit : AbstractByte (BasicProvenance Unit))) Size.ZERO.bytes bs = .ret bs := by rw [hw0]; simp [Size.ZERO, Size.bytes, hbs_len, Size.bytesNat]
    have hwb1 : SpecList.writeSubsliceAtIndexM bs off1.bytes [] = .ret bs := by rw [hw1]; simp [List.take_append_drop]
    unfold Ty.encode; dsimp only; rw [hhd0]; dsimp only; rw [show (assertM (none : Option Ty).isNone "encode of Type::Tuple with unsized field") = .ret () by rfl]; rw [show (assertM (SpecList.len [Value.Ptr ptr, allocVal] == SpecList.len [(Size.ZERO, nonNullTy .None), (off1, allocTy)]) "encode of Type::Tuple: values/fields length mismatch") = .ret () by rfl]; simp only [Ty.encodeTupleFields, Size.bytesNat, henc_nn, henc_al, Bind.bind, Specr.ITree.bind, hwb0, hwb1, Pure.pure]; rfl
  have hwp_box : (PtrType.Box pointee).asWidePair T = .ret none := by simp [PtrType.asWidePair, PtrType.metaKind, hmk]; rfl
  have hdec_box : OptionT.run (@Ty.decode T _ (BasicProvenance Unit) instBEqProd (.Ptr (.Box pointee)) bs) = .ret (some (.Ptr ptr)) := by unfold Ty.decode; rw [OptionT.run_bind, hwp_box]; unfold Ty.decode at hdec_raw; rw [OptionT.run_bind, show (PtrType.Raw .None).asWidePair T = .ret none from rfl] at hdec_raw; exact hdec_raw
  have hlay_box : (Ty.Ptr (.Box pointee)).layout T = .ret (.Sized sz0 (Target.ptrAlign T)) := by simp only [Ty.layout, PtrType.metaKind, hmk] at hlay0 ⊢; exact hlay0
  iexists al, (Target.ptrAlign T), sz0, bs, (.Ptr ptr), D; isplitr; { ipureintro; exact ⟨Ty.layout_eq_ret_of_layout? T _ _ hlay_br, hlay_box, henc_br, ty_decode_basicProv_to_mem _ _ _ hdec_box, hd_box⟩ }; isplitr; { iunfold val_valid; iexact Hpv_box }; isplitl [HD]; { iexact HD }; iintro ⟨#Hv_out, HD⟩; isplitr; { ipureintro; exact ⟨rfl, hwide, hwf_dst⟩ }; isplitl [Hdst]; { iexact Hdst }; isplitr; { iexact Hv_out }; iintro Hdst'; iexists callers, fr; isplitr; { ipureintro; exact ⟨rfl, rfl⟩ }; iapply Hk $$ Hdst' Hsrc' HD

private theorem live_wp_assign_deref_handle_load_uninit_live
    {T : Type} [Target T] {hlc : HasLC} {GF : BundledGFunctors} [InvGS_gen hlc GF] [BasicMemGS T GF] [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF] (hwide : Target.WidePtrWf T)
    (env : GlobalEnv (BasicMem T)) (TermPost : TerminationInfo → IProp GF) (tid : ThreadId) (exits : BbName → Thread (BasicMem T) → IProp GF) (callers : SpecList (StackFrame (BasicMem T))) (fr : StackFrame (BasicMem T)) (up : SpecList (ThinPointer (BasicProvenance Unit))) (blk : BasicBlock) (dst r : LocalName) (ptr_ty : PtrType) (pointee : PointeeInfo) (pt_ty : Ty) (sz : Size) (al : Align) (dst_ptr r_ptr : ThinPointer (BasicProvenance Unit)) (p_ptr : Pointer (BasicProvenance Unit)) (dq_r : DFrac) (v : MrValue)
    (Back : MrValue → IProp GF) (D : IProp GF) (hblk : fr.func.blocks.get fr.next_block = some blk) (hne : (fr.next_stmt == blk.statements.len) = false) (hstmt : blk.statements.indexAtM fr.next_stmt = .ret (.Assign (.Local dst) (.Load (.Deref (.Load (.Local r)) pt_ty)))) (hfdst : fr.func.locals.get dst = some pt_ty) (hdst : fr.locals.get dst = some dst_ptr)
    (hfr : fr.func.locals.get r = some (.Ptr ptr_ty)) (hr : fr.locals.get r = some r_ptr) (hwf_r : (Ty.Ptr ptr_ty).Wf T env.prog) (hwf_pt : pt_ty.Wf T env.prog) (hsafe : ptr_ty.safePointee = some pointee) (hmeta : p_ptr.metadata = none) (hal_pt : env.computeAlign pointee.layout p_ptr.metadata = .ret al) (hsz_pt : env.computeSize pointee.layout p_ptr.metadata = .ret sz) (hlay : pt_ty.layout? T = some (.Sized sz al)) (haligned : al.isAligned p_ptr.thin_pointer.addr = true) (hd : D ⊢ WPi embedLangStep tid (ExceptT.run (env.checkValueDerefLang v pt_ty)) @> langH T (threadWP env TermPost) NoErrPost; ⊤{{ _u, D }}) :
    let p : MrPlace := { ptr := p_ptr, aligned := true }
    ▷ (live_place_pts_uninit T env { ptr := dst_ptr.widen none, aligned := true } (.own 1) pt_ty ∗
      live_place_pts T env { ptr := r_ptr.widen none, aligned := true } dq_r (.Ptr p_ptr) (.Ptr ptr_ty) ∗
      liveMutRefD T env pt_ty sz p v Back ∗ D ∗
      (live_place_pts T env { ptr := dst_ptr.widen none, aligned := true } (.own 1) v pt_ty -∗
        live_place_pts T env { ptr := r_ptr.widen none, aligned := true } dq_r (.Ptr p_ptr) (.Ptr ptr_ty) -∗
        liveMutRefD T env pt_ty sz p v Back -∗ D -∗
        cfg_region_wp env TermPost tid exits { stack := callers ++ [{ fr with next_stmt := fr.next_stmt + 1 }], state := .Enabled, unwind_payloads := up })) ⊢
      cfg_region_wp env TermPost tid exits { stack := callers ++ [fr], state := .Enabled, unwind_payloads := up } := by
  intro p; refine live_wp_assign_place_uninit env TermPost tid exits callers fr up blk (.Local dst) (.Load (.Deref (.Load (.Local r)) pt_ty)) _ hblk hne hstmt ?_; iintro ⟨Hdst, Hr, Hh, HD, Hk⟩; ihave Hpl := wpi_evalPlace_local_pure env TermPost tid callers fr up dst pt_ty dst_ptr hfdst hdst; iapply IrisITree.wpi_wand $$ Hpl; iintro %res %hres; subst hres; dsimp only; iclear Hpl; iunfold liveMutRefD at Hh; iunfold mutRefHandle at Hh; icases Hh with ⟨⟨Hp, #Hinb⟩, Hback⟩
  ihave Hld_r := iwp_evalValue_load_local_live (threadWP env TermPost) NoErrPost tid { stack := callers ++ [fr], state := .Enabled, unwind_payloads := up }
    env fr r (.Ptr ptr_ty) r_ptr dq_r (.Ptr p_ptr) iprop(live_place_pts T env p (.own 1) v pt_ty ∗ live_place_inbounds T p sz)
    (Thread.curFrame_append_singleton callers fr .Enabled up) hfr hr hwf_r (live_checkValueDeref_ptr_sized (threadWP env TermPost) NoErrPost tid env p (.own 1) v pt_ty ptr_ty pointee sz al hsafe hsz_pt hlay) $$ [Hr Hp]; · iframe Hr Hp Hinb
  iclear Hinb; apply (iwp_evalValue_load_live (threadWP env TermPost) NoErrPost tid); apply (iwp_evalPlace_deref_safe_live (threadWP env TermPost) NoErrPost tid); iintro ⟨⟨⟨⟨Hdst, HD⟩, Hk⟩, Hback⟩, Hld_r⟩; iapply IrisITree.wpi_wand $$ Hld_r; iintro %res_r ⟨%hres_r, Hr', ⟨Hp', #Hinb'⟩⟩; subst hres_r; dsimp only; have hty_lay := Ty.layout_eq_ret_of_layout? T pt_ty (.Sized sz al) hlay; iexists p_ptr, ptr_ty, pointee, al, sz, (.Sized sz al), al, (.own 1), v, pt_ty, al
  isplitr; { ipureintro; refine ⟨rfl, rfl, hsafe, hal_pt, haligned, hsz_pt, hty_lay, ?_, hlay⟩; rw [hmeta]; rfl }; simp only [haligned]; isplitl [Hp']; { iexact Hp' }; isplitr; { iexact Hinb' }; iintro Hp''; icases live_place_pts_extract_val_valid env p (.own 1) v pt_ty $$ Hp'' with ⟨Hp'', #Hv⟩; iexists (.own 1), v, D; isplitr; { ipureintro; exact ⟨hwf_pt, hd⟩ }; isplitl [Hp'']; { iexact Hp'' }; isplitl [HD]; { iexact HD }; iintro ⟨Hp''', HD⟩; isplitr; { ipureintro; exact ⟨trivial, hwide, hwf_pt⟩ }; isplitl [Hdst]; { iexact Hdst }; isplitr; { iexact Hv }
  iintro Hdst'; iexists callers, fr; isplitr; { ipureintro; exact ⟨rfl, trivial⟩ }; iapply Hk $$ Hdst' Hr' [Hp''' Hback] HD; iunfold liveMutRefD; iunfold mutRefHandle; dsimp only [p]; iframe Hp''' Hinb' Hback

private theorem live_wp_assign_addrOf_deref_raw_uninit
    {T : Type} [Target T] {hlc : HasLC} {GF : BundledGFunctors} [InvGS_gen hlc GF] [BasicMemGS T GF] [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF] (hwide : Target.WidePtrWf T)
    (env : GlobalEnv (BasicMem T)) (TermPost : TerminationInfo → IProp GF) (tid : ThreadId) (exits : BbName → Thread (BasicMem T) → IProp GF) (callers : SpecList (StackFrame (BasicMem T))) (fr : StackFrame (BasicMem T)) (up : SpecList (ThinPointer (BasicProvenance Unit))) (blk : BasicBlock) (dst r : LocalName) (rawTy : PtrType) (outPointee : PointeeInfo) (pt_ty : Ty) (sz : Size) (al : Align) (dst_ptr r_ptr : ThinPointer (BasicProvenance Unit)) (p_ptr : Pointer (BasicProvenance Unit)) (dq_r : DFrac) (v : MrValue)
    (hblk : fr.func.blocks.get fr.next_block = some blk) (hne : (fr.next_stmt == blk.statements.len) = false) (hstmt : blk.statements.indexAtM fr.next_stmt = .ret (.Assign (.Local dst) (.AddrOf (.Deref (.Load (.Local r)) pt_ty) (.Ref .Mutable outPointee)))) (hfdst : fr.func.locals.get dst = some (mutRefTy outPointee)) (hdst : fr.locals.get dst = some dst_ptr) (hfr : fr.func.locals.get r = some (.Ptr rawTy)) (hr : fr.locals.get r = some r_ptr)
    (hwf_out : (mutRefTy outPointee).Wf T env.prog) (hwf_in : (Ty.Ptr rawTy).Wf T env.prog) (hraw_none : rawTy.safePointee = none) (hmeta : p_ptr.metadata = none) (hsz_out : env.computeSize outPointee.layout p_ptr.metadata = .ret sz) (hlay : pt_ty.layout? T = some (.Sized sz al)) :
    let p : MrPlace := { ptr := p_ptr, aligned := true }
    ▷ (live_place_pts_uninit T env { ptr := dst_ptr.widen none, aligned := true } (.own 1) (mutRefTy outPointee) ∗
      live_place_pts T env { ptr := r_ptr.widen none, aligned := true } dq_r (.Ptr p_ptr) (.Ptr rawTy) ∗
      ptr_valid T env p_ptr (.Ref .Mutable outPointee) ∗
      live_place_pts T env p (.own 1) v pt_ty ∗ live_place_inbounds T p sz ∗
      (live_place_pts T env { ptr := dst_ptr.widen none, aligned := true } (.own 1) (.Ptr p_ptr) (mutRefTy outPointee) -∗
        live_place_pts T env { ptr := r_ptr.widen none, aligned := true } dq_r (.Ptr p_ptr) (.Ptr rawTy) -∗
        live_place_pts T env p (.own 1) v pt_ty -∗ live_place_inbounds T p sz -∗
        cfg_region_wp env TermPost tid exits { stack := callers ++ [{ fr with next_stmt := fr.next_stmt + 1 }], state := .Enabled, unwind_payloads := up })) ⊢
      cfg_region_wp env TermPost tid exits { stack := callers ++ [fr], state := .Enabled, unwind_payloads := up } := by
  intro p; refine live_wp_assign_place_uninit env TermPost tid exits callers fr up blk (.Local dst) (.AddrOf (.Deref (.Load (.Local r)) pt_ty) (.Ref .Mutable outPointee)) _ hblk hne hstmt ?_; iintro ⟨Hdst, Hr, #Hpv, Hp, #Hinb, Hk⟩; ihave Hpl := wpi_evalPlace_local_pure env TermPost tid callers fr up dst (mutRefTy outPointee) dst_ptr hfdst hdst; iapply IrisITree.wpi_wand $$ Hpl; iintro %res %hres; subst hres; dsimp only; iclear Hpl
  have hno_r : (Ty.Ptr rawTy).hasNoSafePtrs = true := by simp [Ty.hasNoSafePtrs, hraw_none]
  apply (iwp_evalValue_addrOf (threadWP env TermPost) NoErrPost tid); apply (iwp_evalPlace_deref_raw (threadWP env TermPost) NoErrPost tid); apply (iwp_evalValue_load_noSafePtrs_live (threadWP env TermPost) NoErrPost tid); iintro ⟨⟨⟨⟨⟨Hdst, Hr⟩, #Hpv⟩, Hp⟩, #Hinb⟩, Hk⟩; ihave Hpl_r := wpi_evalPlace_local_pure env TermPost tid callers fr up r (.Ptr rawTy) r_ptr hfr hr; iapply IrisITree.wpi_wand $$ Hpl_r; iintro %res_r %hres_r; subst hres_r; dsimp only; iclear Hpl_r
  iexists dq_r, (.Ptr p_ptr); isplitr; { ipureintro; exact ⟨hwf_in, hno_r⟩ }; isplitl [Hr]; { iexact Hr }; iintro Hr'; have hty_lay := Ty.layout_eq_ret_of_layout? T pt_ty (.Sized sz al) hlay
  have hcomp_al : env.computeAlign (.Sized sz al) p_ptr.metadata = .ret al := by rw [hmeta]; rfl
  iexists p_ptr, rawTy, (.Sized sz al), al; isplitr; { ipureintro; exact ⟨rfl, rfl, hraw_none, hty_lay, hcomp_al⟩ }; iexists callers, fr, iprop(live_place_pts T env p (.own 1) v pt_ty ∗ live_place_inbounds T p sz); isplitr; { ipureintro; exact ⟨rfl, live_checkPtrDeref_ptr_sized (threadWP env TermPost) NoErrPost tid env p (.own 1) v pt_ty (.Ref .Mutable outPointee) outPointee sz al rfl hsz_out hlay⟩ }; isplitr; { iexact Hpv }; isplitl [Hp]; { iframe Hp Hinb }; iintro ⟨_, ⟨Hp', #Hinb'⟩⟩
  isplitr; { ipureintro; exact ⟨rfl, hwide, hwf_out⟩ }; isplitl [Hdst]; { iexact Hdst }; isplitr; { iapply live_val_valid_ptr $$ Hpv }; iintro Hdst'; iexists callers, fr; isplitr; { ipureintro; exact ⟨rfl, rfl⟩ }; iapply Hk $$ Hdst' Hr' Hp' Hinb'

/-- `ManuallyDrop::deref_mut` (`arc mono #42`): unwraps `&mut ManuallyDrop<T>` into `&mut T` backed by `liveMutRefD`. -/
theorem live_fn_spec_manuallyDrop_deref_mut
    {T : Type} [Target T] {hlc : HasLC} {GF : BundledGFunctors} [InvGS_gen hlc GF] [BasicMemGS T GF] [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF] (hwide : Target.WidePtrWf T) (env : GlobalEnv (BasicMem T)) (TermPost : TerminationInfo → IProp GF) (func : Function) (ret a0 t2 t3 : LocalName) (b0 : BbName)
    (mdPointee innerPointee : PointeeInfo) (mdTy innerTy : Ty) (headLay : TupleHeadLayout) (sz : Size) (al : Align) (r_ptr : Pointer (BasicProvenance Unit)) (v : MrValue) (Back : MrValue → IProp GF) (hmd : mdTy = .Tuple [(Size.ZERO, innerTy)] headLay none) (hwf : func.Wf T env.prog) (hargs : func.args = [a0]) (hret : func.ret = ret) (hstart : func.start = b0) (hdist : t2 ≠ ret ∧ t2 ≠ a0 ∧ t3 ≠ ret ∧ t3 ≠ a0 ∧ t3 ≠ t2)
    (hfret : func.locals.get ret = some (mutRefTy innerPointee)) (hfa0 : func.locals.get a0 = some (mutRefTy mdPointee)) (hft2 : func.locals.get t2 = some (mutRefTy innerPointee)) (hft3 : func.locals.get t3 = some (mutRefTy innerPointee)) (hmeta : r_ptr.metadata = none) (hal_md : env.computeAlign mdPointee.layout r_ptr.metadata = .ret al) (hal_in : env.computeAlign innerPointee.layout r_ptr.metadata = .ret al) (hsz_md : env.computeSize mdPointee.layout r_ptr.metadata = .ret sz) (hsz_in : env.computeSize innerPointee.layout r_ptr.metadata = .ret sz) (hlay_md : mdTy.layout? T = some (.Sized sz al)) (hlay_in : innerTy.layout? T = some (.Sized sz al))
    (haligned : al.isAligned r_ptr.thin_pointer.addr = true) (hinb_zero : SpecInt.inBounds Size.ZERO.bytes .Signed (Target.ptrSize T) = true) (hmk_md : mdPointee.layout.metaKind = .None) (hmk_in : innerPointee.layout.metaKind = .None) (hinh_in : innerPointee.inhabited = true) (hwf_md : mdTy.Wf T env.prog)
    (hbb0 : func.blocks.get b0 = some ⟨
      [.Validate (.Local a0) true, .StorageLive t2, .StorageLive t3,
       .Assign (.Local t3) (.AddrOf (.Field (.Deref (.Load (.Local a0)) mdTy) 0) (.Ref .Mutable innerPointee)),
       .Assign (.Local t2) (.AddrOf (.Deref (.Load (.Local t3)) innerTy) (.Ref .Mutable innerPointee)),
       .StorageDead t3,
       .Assign (.Local ret) (.AddrOf (.Deref (.Load (.Local t2)) innerTy) (.Ref .Mutable innerPointee)),
       .StorageDead t2], .Return, .Regular⟩) :
    let rp : MrPlace := { ptr := r_ptr, aligned := true };
    ⊢ live_fn_spec env TermPost func
        (fun args => iprop(⌜args = [(.Ptr r_ptr, mutRefTy mdPointee)]⌝ ∗ liveMutRefD T env mdTy sz rp (.Tuple [v]) Back))
        (fun ret_val => iprop(⌜ret_val = .Ptr r_ptr⌝ ∗ liveMutRefD T env innerTy sz rp v (fun w => liveMutRefD T env mdTy sz rp (.Tuple [w]) Back))) := by
  intro rp; have hwf_md_ref := (Function.wf_locals_get hwf hfa0).1; have hwf_in_ref := (Function.wf_locals_get hwf hfret).1
  have hlay_ref_md : (mutRefTy mdPointee).layout? T = some (.Sized (Target.ptrSize T) (Target.ptrAlign T)) := by have hmk' : (PtrType.Ref .Mutable mdPointee).metaKind = .None := hmk_md; unfold Ty.layout?; rw [hmk']; rfl
  have hlay_ref_in : (mutRefTy innerPointee).layout? T = some (.Sized (Target.ptrSize T) (Target.ptrAlign T)) := by have hmk' : (PtrType.Ref .Mutable innerPointee).metaKind = .None := hmk_in; unfold Ty.layout?; rw [hmk']; rfl
  iapply (enter_1arg_fn_spec_ctx env TermPost func ret a0 b0 (mutRefTy mdPointee) (mutRefTy innerPointee)
    (Target.ptrSize T) (Target.ptrSize T) (Target.ptrAlign T) (Target.ptrAlign T) (.Ptr r_ptr) _ _ iprop(emp) (liveMutRefD T env mdTy sz rp (.Tuple [v]) Back) hargs hret hstart hfret hfa0 hlay_ref_md hlay_ref_in
    (fun _ => by iintro ⟨%h0, Hh⟩; subst h0; isplitr; { ipureintro; rfl }; iexact Hh))
  · intro tid callers caller_fr nb ub caller_ret_ptr up fr_locals ret_ptr p0 id_ret id0 hprov_ret hprov0 hsorted hperm0; iintro ⟨_, Hh, Htok_ret, Hun_ret, Htok0, Hp0, HdstU, Hcont⟩; let c0 := callers ++ [caller_fr]; let pop : StackPopAction (BasicProvenance Unit) := .BackToCaller (some nb) ub caller_ret_ptr
    let blk0 : BasicBlock := ⟨[.Validate (.Local a0) true, .StorageLive t2, .StorageLive t3,
       .Assign (.Local t3) (.AddrOf (.Field (.Deref (.Load (.Local a0)) mdTy) 0) (.Ref .Mutable innerPointee)),
       .Assign (.Local t2) (.AddrOf (.Deref (.Load (.Local t3)) innerTy) (.Ref .Mutable innerPointee)), .StorageDead t3,
       .Assign (.Local ret) (.AddrOf (.Deref (.Load (.Local t2)) innerTy) (.Ref .Mutable innerPointee)), .StorageDead t2], .Return, .Regular⟩
    let fr0 : StackFrame (BasicMem T) := { func := func, locals := fr_locals, stack_pop_action := pop, next_block := b0, next_stmt := 0, extra := () }; iapply (live_wp_validate_local_mutRefHandle hwide env TermPost tid (fun _ _ => iprop(False)) c0 fr0 up blk0 a0 true mdPointee mdTy sz al p0 rp (.Tuple [v]) Back hbb0 rfl rfl hfa0 (sm_get_of_perm_sorted hsorted hperm0 (by simp)) hwf_md_ref hsz_md hlay_md)
    inext; isplitl [Hp0]; { iexact Hp0 }; isplitl [Hh]; { iexact Hh }; iintro Hp0 Hh; dsimp only [fr0]; simp only [Int.reduceAdd]; have hsz_ptr : Target.validSize T (Target.ptrSize T) = true := ty_wf_layout_sized_validSize T env.prog (mutRefTy mdPointee) (Target.ptrSize T) (Target.ptrAlign T) hwf_md_ref hlay_ref_md; let fr1 : StackFrame (BasicMem T) := { func := func, locals := fr_locals, stack_pop_action := pop, next_block := b0, next_stmt := 1, extra := () }
    iapply (step_storageLive_perm env TermPost tid (fun _ _ => iprop(False)) c0 fr1 up blk0 t2 (mutRefTy innerPointee) (Target.ptrSize T) (Target.ptrAlign T) [(ret, ret_ptr), (a0, p0)] hbb0 rfl rfl hft2 hlay_ref_in hsz_ptr hsorted hperm0 (fun _ hm => by simp [hdist.1, hdist.2.1] at hm)); inext; iintro %p2 %id2 %locs1 %⟨hprov2, _, _, _⟩ %⟨hsorted1, hperm1⟩ Htok2 Hun2; dsimp only [fr1]; simp only [Int.reduceAdd]
    let fr2 : StackFrame (BasicMem T) := { func := func, locals := locs1, stack_pop_action := pop, next_block := b0, next_stmt := 2, extra := () }; iapply (step_storageLive_perm env TermPost tid (fun _ _ => iprop(False)) c0 fr2 up blk0 t3 (mutRefTy innerPointee) (Target.ptrSize T) (Target.ptrAlign T) ((t2, p2) :: [(ret, ret_ptr), (a0, p0)]) hbb0 rfl rfl hft3 hlay_ref_in hsz_ptr hsorted1 hperm1 (fun _ hm => by simp [hdist.2.2.1, hdist.2.2.2.1, hdist.2.2.2.2] at hm))
    inext; iintro %p3 %id3 %locs2 %⟨hprov3, _, _, _⟩ %⟨hsorted2, hperm2⟩ Htok3 Hun3; dsimp only [fr2]; simp only [Int.reduceAdd]; let fr3 : StackFrame (BasicMem T) := { func := func, locals := locs2, stack_pop_action := pop, next_block := b0, next_stmt := 3, extra := () }
    iapply (live_wp_assign_addrOf_deref_field0_handle_uninit hwide env TermPost tid (fun _ _ => iprop(False)) c0 fr3 up blk0 t3 a0 mdPointee innerPointee mdTy innerTy headLay sz al p3 p0 r_ptr (.own 1) v Back hmd hbb0 rfl rfl hft3 (sm_get_of_perm_sorted hsorted2 hperm2 (by simp)) hfa0 (sm_get_of_perm_sorted hsorted2 hperm2 (by simp)) hwf_in_ref hwf_md_ref hwf_md hmeta hal_md hal_in hsz_md hsz_in hlay_md hlay_in haligned hinb_zero hmk_in hinh_in)
    inext; isplitl [Hun3]; { iexact Hun3 }; isplitl [Hp0]; { iexact Hp0 }; isplitl [Hh]; { iexact Hh }; iintro Hp3 Hp0 Hh; dsimp only [fr3]; simp only [Int.reduceAdd]; let back1 : MrValue → IProp GF := fun w => liveMutRefD T env mdTy sz rp (.Tuple [w]) Back; let back2 : MrValue → IProp GF := fun w => liveMutRefD T env innerTy sz rp w back1; let fr4 : StackFrame (BasicMem T) := { func := func, locals := locs2, stack_pop_action := pop, next_block := b0, next_stmt := 4, extra := () }
    iapply (live_wp_assign_addrOf_deref_handle_uninit hwide env TermPost tid (fun _ _ => iprop(False)) c0 fr4 up blk0 t2 t3 innerPointee innerTy sz al p2 p3 r_ptr (.own 1) v back1 hbb0 rfl rfl hft2 (sm_get_of_perm_sorted hsorted2 hperm2 (by simp)) hft3 (sm_get_of_perm_sorted hsorted2 hperm2 (by simp)) hwf_in_ref hmeta hal_in hsz_in hlay_in); inext; isplitl [Hun2]; { iexact Hun2 }; isplitl [Hp3]; { iexact Hp3 }; isplitl [Hh]; { iexact Hh }; iintro Hp2 Hp3 Hh; dsimp only [fr4]; simp only [Int.reduceAdd]
    iapply (step_dead_pts env TermPost tid c0 func locs2 pop up t3 p3 (mutRefTy innerPointee) (.Ptr r_ptr) id3 (Target.ptrSize T) (Target.ptrAlign T) b0 5 ((t2, p2) :: [(ret, ret_ptr), (a0, p0)]) blk0 hbb0 rfl rfl hft3 hlay_ref_in hprov3 hsorted2 hperm2); isplitl [Htok3]; { iexact Htok3 }; isplitl [Hp3]; { iexact Hp3 }; iintro %locs3 %⟨hsorted3, hperm3⟩; simp only [Int.reduceAdd]
    let fr6 : StackFrame (BasicMem T) := { func := func, locals := locs3, stack_pop_action := pop, next_block := b0, next_stmt := 6, extra := () }; iapply (live_wp_assign_addrOf_deref_handle_uninit hwide env TermPost tid (fun _ _ => iprop(False)) c0 fr6 up blk0 ret t2 innerPointee innerTy sz al ret_ptr p2 r_ptr (.own 1) v back2 hbb0 rfl rfl hfret (sm_get_of_perm_sorted hsorted3 hperm3 (by simp)) hft2 (sm_get_of_perm_sorted hsorted3 hperm3 (by simp)) hwf_in_ref hmeta hal_in hsz_in hlay_in)
    inext; isplitl [Hun_ret]; { iexact Hun_ret }; isplitl [Hp2]; { iexact Hp2 }; isplitl [Hh]; { iexact Hh }; iintro Hpret Hp2 Hh; dsimp only [fr6]; simp only [Int.reduceAdd]; iapply (step_dead_pts env TermPost tid c0 func locs3 pop up t2 p2 (mutRefTy innerPointee) (.Ptr r_ptr) id2 (Target.ptrSize T) (Target.ptrAlign T) b0 7 [(ret, ret_ptr), (a0, p0)] blk0 hbb0 rfl rfl hft2 hlay_ref_in hprov2 hsorted3 hperm3)
    isplitl [Htok2]; { iexact Htok2 }; isplitl [Hp2]; { iexact Hp2 }; iintro %locs4 %⟨hsorted4, hperm4⟩; simp only [Int.reduceAdd]; ihave Hh1 := liveMutRefD_collapse (T := T) env innerTy sz rp v back2 $$ Hh; ihave Hh2 := liveMutRefD_collapse (T := T) env innerTy sz rp v back1 $$ Hh1; let fr8 : StackFrame (BasicMem T) := { func := func, locals := locs4, stack_pop_action := pop, next_block := b0, next_stmt := 8, extra := () }
    iapply (live_wp_return_fn_mutRefHandle_live hwide env TermPost tid (fun _ _ => iprop(False)) caller_fr fr8 callers up blk0 nb ub caller_ret_ptr ret_ptr
      innerPointee innerTy sz (Target.ptrSize T) al (Target.ptrAlign T) rp v back1 id_ret [(a0, p0)]
      (fun m => iprop(⌜m = .Ptr r_ptr⌝ ∗ liveMutRefD T env innerTy sz rp v back1))
      hbb0 rfl rfl rfl (by rw [hret]; exact hfret) (by rw [hret]; exact sm_get_of_perm_sorted hsorted4 hperm4 (by simp))
      (by rw [hret]; exact hperm4) hprov_ret hlay_ref_in hwf_in_ref hsz_in hlay_in)
    isplitl [Hh2]; { iexact Hh2 }; isplitl [Htok_ret]; { iexact Htok_ret }; isplitl [Hpret]; { iexact Hpret }; isplitl [HdstU]; { iexact HdstU }; isplitl [Hcont]; { iexact Hcont }; isplitl [Htok0 Hp0]
    · simp only [listSep]; isplitl [Htok0 Hp0]; { iapply (live_local_slot_res_of_pts env func a0 p0 id0 (Target.ptrSize T) (Target.ptrAlign T) (.Ptr r_ptr) (mutRefTy mdPointee) hfa0 hlay_ref_md hprov0); iframe Htok0 Hp0 }; iempintro
    · iintro Hh_out; isplitr; { ipureintro; rfl }; iexact Hh_out
  · iempintro

private theorem enter_1arg_fn_spec_ctx_aligned {T : Type} [Target T] {hlc : HasLC} {GF : BundledGFunctors} [InvGS_gen hlc GF] [BasicMemGS T GF] [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF]
    (env : GlobalEnv (BasicMem T)) (TermPost : TerminationInfo → IProp GF) (func : Function) (ret a0 : LocalName) (b0 : BbName) (a0Ty retTy : Ty) (asz rsz : Size) (aal ral : Align) (inVal : MrValue) (Pre : SpecList (MrValue × Ty) → IProp GF) (Post : MrValue → IProp GF) (Δ Extra : IProp GF) [Persistent Δ] (hargs : func.args = [a0]) (hret : func.ret = ret) (hstart : func.start = b0) (hfret : func.locals.get ret = some retTy) (hfa0 : func.locals.get a0 = some a0Ty) (hlay_a : a0Ty.layout? T = some (.Sized asz aal)) (hlay_r : retTy.layout? T = some (.Sized rsz ral)) (Hpre_link : ∀ args, Pre args ⊢ ⌜args = [(inVal, a0Ty)]⌝ ∗ Extra)
    (Henter : ∀ (tid : ThreadId) (callers : SpecList (StackFrame (BasicMem T))) (caller_fr : StackFrame (BasicMem T)) (nb : BbName) (ub : Option BbName)
      (caller_ret_ptr : ThinPointer (BasicProvenance Unit)) (up : SpecList (ThinPointer (BasicProvenance Unit)))
      (fr_locals : SpecMap LocalName (ThinPointer (BasicProvenance Unit))) (ret_ptr p0 : ThinPointer (BasicProvenance Unit)) (id_ret id0 : AllocId),
      ret_ptr.provenance = some (id_ret, ()) → p0.provenance = some (id0, ()) →
        (0 < p0.addr ∧ aal.isAligned p0.addr = true ∧ SpecInt.inBounds (p0.addr + asz.bytes) .Unsigned (Target.ptrSize T) = true) →
        specMapSorted fr_locals → List.Perm fr_locals.entries [(ret, ret_ptr), (a0, p0)] →
        (Δ ∗ Extra ∗ stackSlotTok T id_ret .Stack ret_ptr.addr rsz ral ∗ live_place_pts_uninit T env { ptr := ret_ptr.widen none, aligned := true } (.own 1) retTy ∗
          stackSlotTok T id0 .Stack p0.addr asz aal ∗ live_place_pts T env { ptr := p0.widen none, aligned := true } (.own 1) inVal a0Ty ∗
          live_place_pts_uninit T env { ptr := caller_ret_ptr.widen none, aligned := true } (.own 1) retTy ∗
          ∀ ret_val caller_th', ⌜({ stack := callers ++ [caller_fr], state := .Enabled, unwind_payloads := up } : Thread (BasicMem T)).jumpToBlock nb = .ret caller_th'⌝ -∗
            Post ret_val -∗ live_place_pts T env { ptr := caller_ret_ptr.widen none, aligned := true } (.own 1) ret_val retTy -∗ threadWP env TermPost tid caller_th') ⊢
          cfg_region_wp env TermPost tid (fun _ _ => iprop(False)) { stack := callers ++ [caller_fr] ++ [⟨func, fr_locals, StackPopAction.BackToCaller (some nb) ub caller_ret_ptr, b0, 0, ()⟩], state := .Enabled, unwind_payloads := up }) :
    Δ ⊢ live_fn_spec env TermPost func Pre Post := by
  iapply enter_fn_spec_ctx; intro tid callers caller_fr nb ub caller_ret_ptr up fr_locals ret_ptr arg_ptrs args callee_ret_ty hret_ty hperm hlen1 hlen2 hsorted callee_fr; rw [hret, hfret] at hret_ty; cases hret_ty; iintro ⟨#HΔ, Hpre, Hret_fr, Hargs_fr, HdstU, Hcont⟩; icases (Hpre_link args) $$ Hpre with ⟨%hargs_eq, Hext⟩; subst hargs_eq
  rcases arg_ptrs with _ | ⟨p0, _ | _⟩
  · cases hlen2
  · icases live_frame_ret_pts_unpack env callee_fr ret_ptr retTy rsz ral hlay_r $$ Hret_fr with ⟨%id_ret, %⟨_, hprov_ret, _, _⟩, Htok_ret, Hun_ret⟩
    icases live_frame_args_pts_cons env callee_fr func.args a0 [] hargs p0 [] (inVal, a0Ty) [] $$ Hargs_fr with ⟨Harg0, _⟩; icases live_frame_arg_pts_unpack env callee_fr a0 p0 inVal a0Ty a0Ty asz aal hfa0 hlay_a $$ Harg0 with ⟨%id0, %⟨_, _, hprov0, hpos0, hal0, hinb0⟩, Htok0, Hp0⟩; dsimp only [callee_fr]; rw [hstart]; iapply (Henter tid callers caller_fr nb ub caller_ret_ptr up fr_locals ret_ptr p0 id_ret id0 hprov_ret hprov0 ⟨hpos0, hal0, hinb0⟩ hsorted (by simpa [hret, hargs] using hperm)); iframe HΔ Hext Htok_ret Hun_ret Htok0 Hp0 HdstU Hcont
  · simp only [List.length_cons, List.length_nil] at hlen2; omega

private theorem live_wp_assign_unit_tuple_local_uninit {T : Type} [Target T] {hlc : HasLC} {GF : BundledGFunctors} [InvGS_gen hlc GF] [BasicMemGS T GF] [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF]
    (hwide : Target.WidePtrWf T) (env : GlobalEnv (BasicMem T)) (TermPost : TerminationInfo → IProp GF) (tid : ThreadId) (exits : BbName → Thread (BasicMem T) → IProp GF) (callers : SpecList (StackFrame (BasicMem T))) (fr : StackFrame (BasicMem T)) (up : SpecList (ThinPointer (BasicProvenance Unit))) (blk : BasicBlock) (dst : LocalName) (zstTy : Ty) (headLay : TupleHeadLayout) (dst_ptr : ThinPointer (BasicProvenance Unit)) (hzst : zstTy = .Tuple [] headLay none) (hblk : fr.func.blocks.get fr.next_block = some blk) (hne : (fr.next_stmt == blk.statements.len) = false)
    (hstmt : blk.statements.indexAtM fr.next_stmt = .ret (.Assign (.Local dst) (.Tuple [] zstTy))) (hfdst : fr.func.locals.get dst = some zstTy) (hdst : fr.locals.get dst = some dst_ptr) (hwf : zstTy.Wf T env.prog) :
    ▷ (live_place_pts_uninit T env { ptr := dst_ptr.widen none, aligned := true } (.own 1) zstTy ∗
      (live_place_pts T env { ptr := dst_ptr.widen none, aligned := true } (.own 1) (.Tuple []) zstTy -∗ cfg_region_wp env TermPost tid exits { stack := callers ++ [{ fr with next_stmt := fr.next_stmt + 1 }], state := .Enabled, unwind_payloads := up })) ⊢
      cfg_region_wp env TermPost tid exits { stack := callers ++ [fr], state := .Enabled, unwind_payloads := up } := by
  subst hzst; refine live_wp_assign_place_uninit env TermPost tid exits callers fr up blk (.Local dst) (.Tuple [] (.Tuple [] headLay none)) _ hblk hne hstmt ?_; iintro ⟨Hdst, Hk⟩; ihave Hpl := wpi_evalPlace_local_pure env TermPost tid callers fr up dst (.Tuple [] headLay none) dst_ptr hfdst hdst; iapply IrisITree.wpi_wand $$ Hpl; iintro %res %hres; subst hres; dsimp only; iclear Hpl; iapply IrisITree.wpi_wand
  · iapply (iwp_evalValue_tuple (threadWP env TermPost) NoErrPost tid (Ms := ⊤) { stack := callers ++ [fr], state := .Enabled, unwind_payloads := up } env [] (.Tuple [] headLay none)
      (fun res => iprop(⌜res = ((.Tuple [], .Tuple [] headLay none), { stack := callers ++ [fr], state := .Enabled, unwind_payloads := up })⌝)) emp)
    · iintro _; rw [evalValueListLang_nil, embedLangStep_pure]; iapply wpi_pure; ipureintro; rfl
    · itrivial
  iintro %res2 %hres2; subst hres2; dsimp only; isplitr; { ipureintro; exact ⟨rfl, hwide, hwf⟩ }; isplitl [Hdst]; { iexact Hdst }; isplitr; { unfold val_valid; isplitr; { ipureintro; rfl }; unfold tuple_fields_valid; itrivial }; iintro Hdst'; iexists callers, fr; isplitr; { ipureintro; exact ⟨rfl, rfl⟩ }; iapply Hk $$ Hdst'

private theorem step_call_1arg_ctx {T : Type} [Target T] {hlc : HasLC} {GF : BundledGFunctors} [InvGS_gen hlc GF] [BasicMemGS T GF] [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF]
    (hwide : Target.WidePtrWf T) (env : GlobalEnv (BasicMem T)) (TermPost : TerminationInfo → IProp GF) (tid : ThreadId) (caller_fr : StackFrame (BasicMem T)) (func : Function) (callers : SpecList (StackFrame (BasicMem T))) (up : SpecList (ThinPointer (BasicProvenance Unit))) (locs : SpecMap LocalName (ThinPointer (BasicProvenance Unit))) (caller_ret_ptr parg pdst : ThinPointer (BasicProvenance Unit))
    (nb : BbName) (ub : Option BbName) (b_cur : BbName) (next_stmt : Int) (calleeFn : Function) (calleeName : FnName) (calleePtr : ThinPointer (BasicProvenance Unit)) (argLoc dstLoc c0 : LocalName) (ba b_next : BbName) (bu : Option BbName) (ba_stmts : List Statement) (argTy dstTy c0Ty : Ty) (argVal : MrValue) (Pre : SpecList (MrValue × Ty) → IProp GF) (Post : MrValue → IProp GF) (D_arg D_dst : IProp GF) (blk : BasicBlock) (hbb : func.blocks.get b_cur = some blk) (hlen_stmts : (next_stmt == blk.statements.len) = true)
    (hterm : blk.terminator = .Call (.Constant (.FnPointer calleeName) (.Ptr .FnPtr)) func.calling_convention [.InPlace (.Local argLoc)] (.Local dstLoc) (some ba) bu) (hfarg : func.locals.get argLoc = some argTy) (hfdst : func.locals.get dstLoc = some dstTy) (hgarg : locs.get argLoc = some parg) (hgdst : locs.get dstLoc = some pdst) (hwf_arg : argTy.Wf T env.prog) (hwf_dst : dstTy.Wf T env.prog) (hCPtr : env.fn_ptrs.get calleeName = some calleePtr) (hCFrom : (env.fnFromPtr (.Ptr (calleePtr.widen none))).run = .ret (.ok calleeFn))
    (hCWf : Function.Wf T calleeFn env.prog) (hCLoc : calleeFn.localsValidSize T = true) (hCConv : func.calling_convention = calleeFn.calling_convention) (hCRet : calleeFn.locals.get calleeFn.ret = some dstTy) (hCArgs : calleeFn.args = [c0]) (hCA0 : calleeFn.locals.get c0 = some c0Ty) (hcompat_r : checkAbiCompatibility dstTy dstTy = .ret true) (hcompat_a : checkAbiCompatibility argTy c0Ty = .ret true)
    (hd_arg : D_arg ⊢ WPi embedLangStep tid (ExceptT.run (env.checkValueDerefLang argVal argTy)) @> langH T (threadWP env TermPost) NoErrPost; ⊤{{ _u, D_arg }}) (hd_dst : ∀ rv, Post rv ∗ D_dst ⊢ WPi embedLangStep tid (ExceptT.run (env.checkValueDerefLang rv dstTy)) @> langH T (threadWP env TermPost) NoErrPost; ⊤{{ _u, Post rv ∗ D_dst }}) (hbb_a : func.blocks.get ba = some ⟨ba_stmts, .Goto b_next, .Regular⟩) (hba : ba_stmts = [] ∨ ba_stmts = [.Validate (.Local dstLoc) false]) :
    ▷ (live_place_pts_uninit T env { ptr := pdst.widen none, aligned := true } (.own 1) dstTy ∗ live_place_pts T env { ptr := parg.widen none, aligned := true } (.own 1) argVal argTy ∗
        D_arg ∗ D_dst ∗ Pre [(argVal, argTy)] ∗ live_fn_spec env TermPost calleeFn Pre Post ∗
        (∀ ret_val, Post ret_val -∗ D_arg -∗ D_dst -∗ live_place_pts_uninit T env { ptr := parg.widen none, aligned := true } (.own 1) argTy -∗
          live_place_pts T env { ptr := pdst.widen none, aligned := true } (.own 1) ret_val dstTy -∗
          cfg_region_wp env TermPost tid (fun _ _ => iprop(False)) { stack := (callers ++ [caller_fr]) ++ [⟨func, locs, StackPopAction.BackToCaller (some nb) ub caller_ret_ptr, b_next, 0, ()⟩], state := .Enabled, unwind_payloads := up })) ⊢
      cfg_region_wp env TermPost tid (fun _ _ => iprop(False)) { stack := (callers ++ [caller_fr]) ++ [⟨func, locs, StackPopAction.BackToCaller (some nb) ub caller_ret_ptr, b_cur, next_stmt, ()⟩], state := .Enabled, unwind_payloads := up } := by
  iintro ⟨Hund, Hparg, Hda, Hdd, Hpre, #Hcal, Hcont⟩
  iapply (live_wp_call_frame hwide env TermPost tid (fun _ _ => iprop(False)) (callers ++ [caller_fr]) _ up blk calleeName (.Ptr .FnPtr) func.calling_convention [.InPlace (.Local argLoc)] dstLoc ba bu calleeFn calleePtr pdst
    dstTy dstTy Pre Post (Pargs := iprop(live_place_pts T env { ptr := parg.widen none, aligned := true } (.own 1) argVal argTy ∗ D_arg ∗ Pre [(argVal, argTy)]))
    (Qargs := iprop(live_place_pts_uninit T env { ptr := parg.widen none, aligned := true } (.own 1) argTy ∗ D_arg)) (evalArgs := [(argVal, argTy)])) <;>
    (first | exact hbb | exact hlen_stmts | exact hterm | exact hfdst | exact hgdst | exact hCPtr | exact hCFrom | exact hCWf | exact hCLoc | exact hCConv | exact hCRet | rfl | exact hcompat_r | skip)
  · iintro ⟨Hparg, Hda, Hpre⟩
    iapply (evalArgsWP_inPlace_local_ptr env TermPost _ argLoc [] _ _ up argTy parg argVal D_arg) <;> (first | exact hfarg | exact hgarg | exact hwf_arg | exact hd_arg | skip)
    isplitl [Hparg]; { iexact Hparg }; isplitl [Hda]; { iexact Hda }; iintro Hunarg' #Hv' Hda'; iapply evalArgsWP_nil; isplitr; { ipureintro; exact ⟨rfl, rfl⟩ }; isplitr; { simp [listSep]; isplitr; { iexact Hv' }; iempintro }; isplitl [Hpre]; { iexact Hpre }; iframe Hunarg' Hda'
  · simp [hCArgs]
  · intro loc cval cty hm; simp only [hCArgs, List.zip_cons_cons, List.zip_nil_left, List.mem_cons, List.not_mem_nil, _root_.or_false] at hm; rcases hm with ⟨rfl, rfl, rfl⟩; exact ⟨c0Ty, hCA0, hcompat_a, hwf_arg⟩
  inext; isplitl [Hund]; { iexact Hund }; isplitl [Hparg Hda Hpre]; { iframe Hparg Hda Hpre }; isplitr; { iexact Hcal }; iintro %rv ⟨Hunarg', Hda'⟩ Hpost Hpdst
  rcases hba with rfl | rfl
  · iapply live_wp_goto <;> (first | exact hbb_a | rfl | skip); inext; dsimp only [StackFrame.jumpToBlock]; iapply Hcont $$ Hpost Hda' Hdd Hunarg' Hpdst
  · iapply (live_wp_validate_local_ptr hwide env TermPost _ _ _ _ up _ dstLoc false dstTy pdst rv iprop(Post rv ∗ D_dst)) <;> (first | exact hbb_a | rfl | exact hfdst | exact hgdst | exact hwf_dst | exact hd_dst rv | skip)
    inext; isplitl [Hpdst]; { iexact Hpdst }; isplitl [Hpost Hdd]; { iframe Hpost Hdd }; iintro Hpdst ⟨Hpost', Hdd'⟩; iapply live_wp_goto <;> (first | exact hbb_a | rfl | skip); inext; dsimp only [StackFrame.jumpToBlock]; iapply Hcont $$ Hpost' Hda' Hdd' Hunarg' Hpdst

private theorem step_call_2arg_ctx {T : Type} [Target T] {hlc : HasLC} {GF : BundledGFunctors} [InvGS_gen hlc GF] [BasicMemGS T GF] [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF]
    (hwide : Target.WidePtrWf T) (env : GlobalEnv (BasicMem T)) (TermPost : TerminationInfo → IProp GF) (tid : ThreadId) (caller_fr : StackFrame (BasicMem T)) (func : Function) (callers : SpecList (StackFrame (BasicMem T))) (up : SpecList (ThinPointer (BasicProvenance Unit))) (locs : SpecMap LocalName (ThinPointer (BasicProvenance Unit))) (caller_ret_ptr p0 p1 pdst : ThinPointer (BasicProvenance Unit))
    (nb : BbName) (ub : Option BbName) (b_cur : BbName) (next_stmt : Int) (calleeFn : Function) (calleeName : FnName) (calleePtr : ThinPointer (BasicProvenance Unit)) (arg0 arg1 dstLoc c0 c1 : LocalName) (ba b_next : BbName) (bu : Option BbName) (ba_stmts : List Statement) (ty0 ty1 dstTy c0Ty c1Ty : Ty) (v0 v1 : MrValue) (Pre : SpecList (MrValue × Ty) → IProp GF) (Post : MrValue → IProp GF) (D0 D1 D_dst : IProp GF) (blk : BasicBlock) (hbb : func.blocks.get b_cur = some blk) (hlen_stmts : (next_stmt == blk.statements.len) = true)
    (hterm : blk.terminator = .Call (.Constant (.FnPointer calleeName) (.Ptr .FnPtr)) func.calling_convention [.InPlace (.Local arg0), .InPlace (.Local arg1)] (.Local dstLoc) (some ba) bu) (hf0 : func.locals.get arg0 = some ty0) (hf1 : func.locals.get arg1 = some ty1) (hfdst : func.locals.get dstLoc = some dstTy) (hg0 : locs.get arg0 = some p0) (hg1 : locs.get arg1 = some p1) (hgdst : locs.get dstLoc = some pdst) (hwf0 : ty0.Wf T env.prog) (hwf1 : ty1.Wf T env.prog) (hwf_dst : dstTy.Wf T env.prog) (hCPtr : env.fn_ptrs.get calleeName = some calleePtr) (hCFrom : (env.fnFromPtr (.Ptr (calleePtr.widen none))).run = .ret (.ok calleeFn))
    (hCWf : Function.Wf T calleeFn env.prog) (hCLoc : calleeFn.localsValidSize T = true) (hCConv : func.calling_convention = calleeFn.calling_convention) (hCRet : calleeFn.locals.get calleeFn.ret = some dstTy) (hCArgs : calleeFn.args = [c0, c1]) (hCA0 : calleeFn.locals.get c0 = some c0Ty) (hCA1 : calleeFn.locals.get c1 = some c1Ty) (hcompat_r : checkAbiCompatibility dstTy dstTy = .ret true) (hcompat0 : checkAbiCompatibility ty0 c0Ty = .ret true) (hcompat1 : checkAbiCompatibility ty1 c1Ty = .ret true)
    (hd0 : D0 ⊢ WPi embedLangStep tid (ExceptT.run (env.checkValueDerefLang v0 ty0)) @> langH T (threadWP env TermPost) NoErrPost; ⊤{{ _u, D0 }}) (hd1 : D1 ⊢ WPi embedLangStep tid (ExceptT.run (env.checkValueDerefLang v1 ty1)) @> langH T (threadWP env TermPost) NoErrPost; ⊤{{ _u, D1 }}) (hd_dst : ∀ rv, Post rv ∗ D_dst ⊢ WPi embedLangStep tid (ExceptT.run (env.checkValueDerefLang rv dstTy)) @> langH T (threadWP env TermPost) NoErrPost; ⊤{{ _u, Post rv ∗ D_dst }}) (hbb_a : func.blocks.get ba = some ⟨ba_stmts, .Goto b_next, .Regular⟩) (hba : ba_stmts = [] ∨ ba_stmts = [.Validate (.Local dstLoc) false]) :
    ▷ (live_place_pts_uninit T env { ptr := pdst.widen none, aligned := true } (.own 1) dstTy ∗ live_place_pts T env { ptr := p0.widen none, aligned := true } (.own 1) v0 ty0 ∗
        live_place_pts T env { ptr := p1.widen none, aligned := true } (.own 1) v1 ty1 ∗ D0 ∗ D1 ∗ D_dst ∗ Pre [(v0, ty0), (v1, ty1)] ∗ live_fn_spec env TermPost calleeFn Pre Post ∗
        (∀ ret_val, Post ret_val -∗ D0 -∗ D1 -∗ D_dst -∗ live_place_pts_uninit T env { ptr := p0.widen none, aligned := true } (.own 1) ty0 -∗
          live_place_pts_uninit T env { ptr := p1.widen none, aligned := true } (.own 1) ty1 -∗ live_place_pts T env { ptr := pdst.widen none, aligned := true } (.own 1) ret_val dstTy -∗
          cfg_region_wp env TermPost tid (fun _ _ => iprop(False)) { stack := (callers ++ [caller_fr]) ++ [⟨func, locs, StackPopAction.BackToCaller (some nb) ub caller_ret_ptr, b_next, 0, ()⟩], state := .Enabled, unwind_payloads := up })) ⊢
      cfg_region_wp env TermPost tid (fun _ _ => iprop(False)) { stack := (callers ++ [caller_fr]) ++ [⟨func, locs, StackPopAction.BackToCaller (some nb) ub caller_ret_ptr, b_cur, next_stmt, ()⟩], state := .Enabled, unwind_payloads := up } := by
  iintro ⟨Hund, Hp0, Hp1, Hd0, Hd1, Hdd, Hpre, #Hcal, Hcont⟩
  iapply (live_wp_call_frame hwide env TermPost tid (fun _ _ => iprop(False)) (callers ++ [caller_fr]) _ up blk calleeName (.Ptr .FnPtr) func.calling_convention
    [.InPlace (.Local arg0), .InPlace (.Local arg1)] dstLoc ba bu calleeFn calleePtr pdst dstTy dstTy Pre Post
    (Pargs := iprop(live_place_pts T env { ptr := p0.widen none, aligned := true } (.own 1) v0 ty0 ∗ live_place_pts T env { ptr := p1.widen none, aligned := true } (.own 1) v1 ty1 ∗ D0 ∗ D1 ∗ Pre [(v0, ty0), (v1, ty1)]))
    (Qargs := iprop(D0 ∗ D1 ∗ live_place_pts_uninit T env { ptr := p0.widen none, aligned := true } (.own 1) ty0 ∗ live_place_pts_uninit T env { ptr := p1.widen none, aligned := true } (.own 1) ty1))
    (evalArgs := [(v0, ty0), (v1, ty1)])) <;>
    (first | exact hbb | exact hlen_stmts | exact hterm | exact hfdst | exact hgdst | exact hCPtr | exact hCFrom | exact hCWf | exact hCLoc | exact hCConv | exact hCRet | rfl | exact hcompat_r | skip)
  · iintro ⟨Hp0, Hp1, Hd0, Hd1, Hpre⟩
    iapply (evalArgsWP_inPlace_local_ptr env TermPost _ arg0 [.InPlace (.Local arg1)] _ _ up ty0 p0 v0 D0) <;> (first | exact hf0 | exact hg0 | exact hwf0 | exact hd0 | skip); isplitl [Hp0]; { iexact Hp0 }; isplitl [Hd0]; { iexact Hd0 }; iintro Hun0' #Hv0' Hd0'
    iapply (evalArgsWP_inPlace_local_ptr env TermPost _ arg1 [] _ _ up ty1 p1 v1 D1) <;> (first | exact hf1 | exact hg1 | exact hwf1 | exact hd1 | skip); isplitl [Hp1]; { iexact Hp1 }; isplitl [Hd1]; { iexact Hd1 }; iintro Hun1' #Hv1' Hd1'
    iapply evalArgsWP_nil; isplitr; { ipureintro; exact ⟨rfl, rfl⟩ }; isplitr; { simp [listSep]; isplitr; { iexact Hv0' }; isplitr; { iexact Hv1' }; iempintro }; isplitl [Hpre]; { iexact Hpre }; iframe Hd0' Hd1' Hun0' Hun1'
  · simp [hCArgs]
  · intro loc cval cty hm; simp only [hCArgs, List.zip_cons_cons, List.zip_nil_left, List.mem_cons, List.not_mem_nil, _root_.or_false] at hm
    rcases hm with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
    · exact ⟨c0Ty, hCA0, hcompat0, hwf0⟩
    · exact ⟨c1Ty, hCA1, hcompat1, hwf1⟩
  inext; isplitl [Hund]; { iexact Hund }; isplitl [Hp0 Hp1 Hd0 Hd1 Hpre]; { iframe Hp0 Hp1 Hd0 Hd1 Hpre }; isplitr; { iexact Hcal }; iintro %rv ⟨Hd0', Hd1', Hun0', Hun1'⟩ Hpost Hpdst
  rcases hba with rfl | rfl
  · iapply live_wp_goto <;> (first | exact hbb_a | rfl | skip); inext; dsimp only [StackFrame.jumpToBlock]; iapply Hcont $$ Hpost Hd0' Hd1' Hdd Hun0' Hun1' Hpdst
  · iapply (live_wp_validate_local_ptr hwide env TermPost _ _ _ _ up _ dstLoc false dstTy pdst rv iprop(Post rv ∗ D_dst)) <;> (first | exact hbb_a | rfl | exact hfdst | exact hgdst | exact hwf_dst | exact hd_dst rv | skip)
    inext; isplitl [Hpdst]; { iexact Hpdst }; isplitl [Hpost Hdd]; { iframe Hpost Hdd }; iintro Hpdst ⟨Hpost', Hdd'⟩; iapply live_wp_goto <;> (first | exact hbb_a | rfl | skip); inext; dsimp only [StackFrame.jumpToBlock]; iapply Hcont $$ Hpost' Hd0' Hd1' Hdd' Hun0' Hun1' Hpdst

private theorem specInt_inBounds_zero {T : Type} [Target T] {x : Int} (hx : SpecInt.inBounds x .Unsigned (Target.ptrSize T) = true) :
    SpecInt.inBounds Size.ZERO.bytes .Signed (Target.ptrSize T) = true := by
  have hpos : 0 < (Target.ptrSize T).raw := specInt_inBounds_pos_raw hx
  have hnz_sz : (Target.ptrSize T).isZero = false := by simp [Size.isZero]; omega
  have hpos2 : (0 : Int) < (2 : Int) ^ ((Target.ptrSize T).raw * 8 - 1) := Int.pow_pos (by omega); have h0m : (Int.ofNat 0).emod (Int.ofNat (2 ^ ((Target.ptrSize T).raw * 8))) = Int.ofNat 0 := rfl; unfold SpecInt.inBounds SpecInt.bringInBounds Size.ZERO Size.bytes; simp only [hnz_sz, Bool.not_false, Bool.false_eq_true, ↓reduceIte, Bool.true_and, beq_iff_eq]; rw [h0m]; change Int.ofNat 0 = if (2 : Int) ^ ((Target.ptrSize T).raw * 8 - 1) ≤ (0 : Int) then _ else 0; simp only [Int.not_le.mpr hpos2, ↓reduceIte]; rfl

private theorem boxRaw_field0_aligned {T : Type} [Target T] {off1 : Offset} {allocTy : Ty}
    (hlay_al : allocTy.layout? T = some (.Sized Size.ZERO Align.ONE)) {addr : Int} (h0 : (Target.ptrAlign T).isAligned addr = true) :
    ∀ f ∈ ([(Size.ZERO, nonNullTy .None), (off1, allocTy)] : List (Offset × Ty)), ∀ fsz fal,
      f.2.layout? T = some (.Sized fsz fal) → fal.isAligned (addr + f.1.bytes) = true := by
  intro f hf fsz fal hfl; simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
  rcases hf with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · have hn := nonNullTy_layout?_none T; rw [hn] at hfl; cases hfl; simpa [Size.ZERO, Size.bytes] using h0
  · rw [hlay_al] at hfl; cases hfl; exact align_one_isAligned _

private theorem step_boxRaw_wrap_tail {T : Type} [Target T] {hlc : HasLC} {GF : BundledGFunctors} [InvGS_gen hlc GF] [BasicMemGS T GF] [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF]
    (hwide : Target.WidePtrWf T) (env : GlobalEnv (BasicMem T)) (TermPost : TerminationInfo → IProp GF) (tid : ThreadId) (caller_fr : StackFrame (BasicMem T)) (func calleeFn : Function) (calleeName : FnName) (callers : SpecList (StackFrame (BasicMem T))) (up : SpecList (ThinPointer (BasicProvenance Unit))) (locs2 : SpecMap LocalName (ThinPointer (BasicProvenance Unit))) (caller_ret_ptr ret_ptr p0 pt2 pt3 : ThinPointer (BasicProvenance Unit)) (id_ret id0 id2 id3 : AllocId) (nb : BbName) (ub : Option BbName)
    (ret a0 t2 t3 t4 c0 : LocalName) (b0 b1 b2 b3 : BbName) (a0Ty t3Ty dstBoxRawTy pdTy : Ty) (hdLay_d pdHead_d : TupleHeadLayout) (off_d : Offset) (b3_stmts : List Statement) (thin_ptr : ThinPointer (BasicProvenance Unit)) (inVal : MrValue) (stmts0 : SpecList Statement) (b0_term : Terminator) (hdst_br : dstBoxRawTy = .Tuple [(Size.ZERO, nonNullTy .None), (off_d, pdTy)] hdLay_d none) (hpd_d : pdTy = .Tuple [] pdHead_d none) (hdist : t4 ≠ ret ∧ t4 ≠ a0 ∧ t4 ≠ t2) (hret : func.ret = ret)
    (hfret : func.locals.get ret = some dstBoxRawTy) (hfa0 : func.locals.get a0 = some a0Ty) (hft2 : func.locals.get t2 = some (nonNullTy .None)) (hft3 : func.locals.get t3 = some t3Ty) (hft4 : func.locals.get t4 = some pdTy) (hlay_src : a0Ty.layout? T = some (.Sized (Target.ptrSize T) (Target.ptrAlign T))) (hlay_dst : dstBoxRawTy.layout? T = some (.Sized (Target.ptrSize T) (Target.ptrAlign T))) (hlay_t3 : t3Ty.layout? T = some (.Sized (Target.ptrSize T) (Target.ptrAlign T))) (hlay_pd : pdTy.layout? T = some (.Sized Size.ZERO Align.ONE))
    (hno_t3 : t3Ty.hasNoSafePtrs = true) (hno_r : dstBoxRawTy.hasNoSafePtrs = true) (hwf_r : dstBoxRawTy.Wf T env.prog) (hwf_t2 : (nonNullTy .None).Wf T env.prog) (hwf_t3 : t3Ty.Wf T env.prog) (hwf_t4 : pdTy.Wf T env.prog) (hprov_ret : ret_ptr.provenance = some (id_ret, ())) (hprov0 : p0.provenance = some (id0, ())) (hprov2 : pt2.provenance = some (id2, ())) (hprov3 : pt3.provenance = some (id3, ())) (hsorted2 : specMapSorted locs2) (hperm2 : List.Perm locs2.entries [(t3, pt3), (t2, pt2), (ret, ret_ptr), (a0, p0)])
    (hbb0 : func.blocks.get b0 = some ⟨stmts0, b0_term, .Regular⟩) (hlen0 : (4 == stmts0.len) = true) (hterm0 : b0_term = .Call (.Constant (.FnPointer calleeName) (.Ptr .FnPtr)) func.calling_convention [.InPlace (.Local t3)] (.Local t2) (some b3) (some b2)) (hbb3 : func.blocks.get b3 = some ⟨b3_stmts, .Goto b1, .Regular⟩) (hb3 : b3_stmts = [] ∨ b3_stmts = [.Validate (.Local t2) false])
    (hbb1 : func.blocks.get b1 = some ⟨[.StorageDead t3, .StorageLive t4, .Assign (.Local t4) (.Tuple [] pdTy),
       .Assign (.Local ret) (.Tuple [.Load (.Local t2), .Load (.Local t4)] dstBoxRawTy), .StorageDead t4, .StorageDead t2], .Return, .Regular⟩)
    (calleePtr : ThinPointer (BasicProvenance Unit)) (hCPtr : env.fn_ptrs.get calleeName = some calleePtr) (hCFrom : (env.fnFromPtr (.Ptr (calleePtr.widen none))).run = .ret (.ok calleeFn)) (hCWf : Function.Wf T calleeFn env.prog) (hCLoc : calleeFn.localsValidSize T = true) (hCConv : func.calling_convention = calleeFn.calling_convention) (hCRet : calleeFn.locals.get calleeFn.ret = some (nonNullTy .None)) (hCArgs : calleeFn.args = [c0]) (hCA0 : calleeFn.locals.get c0 = some t3Ty) (hcompat_a : checkAbiCompatibility t3Ty t3Ty = .ret true) :
    (live_fn_spec env TermPost calleeFn
      (fun args => iprop(⌜args = [(.Ptr (thin_ptr.widen none), t3Ty)] ∧ SpecInt.inBounds thin_ptr.addr .Unsigned (Target.ptrSize T) = true ∧ thin_ptr.addr ≠ 0⌝))
      (fun rv => iprop(⌜rv = .Ptr (thin_ptr.widen none)⌝)) ∗
      ⌜SpecInt.inBounds thin_ptr.addr .Unsigned (Target.ptrSize T) = true ∧ thin_ptr.addr ≠ 0⌝ ∗
      stackSlotTok T id_ret .Stack ret_ptr.addr (Target.ptrSize T) (Target.ptrAlign T) ∗ live_place_pts_uninit T env { ptr := ret_ptr.widen none, aligned := true } (.own 1) dstBoxRawTy ∗
      stackSlotTok T id0 .Stack p0.addr (Target.ptrSize T) (Target.ptrAlign T) ∗ live_place_pts T env { ptr := p0.widen none, aligned := true } (.own 1) inVal a0Ty ∗
      stackSlotTok T id2 .Stack pt2.addr (Target.ptrSize T) (Target.ptrAlign T) ∗ live_place_pts_uninit T env { ptr := pt2.widen none, aligned := true } (.own 1) (nonNullTy .None) ∗
      stackSlotTok T id3 .Stack pt3.addr (Target.ptrSize T) (Target.ptrAlign T) ∗ live_place_pts T env { ptr := pt3.widen none, aligned := true } (.own 1) (.Ptr (thin_ptr.widen none)) t3Ty ∗
      live_place_pts_uninit T env { ptr := caller_ret_ptr.widen none, aligned := true } (.own 1) dstBoxRawTy ∗
      ∀ ret_val caller_th', ⌜({ stack := callers ++ [caller_fr], state := .Enabled, unwind_payloads := up } : Thread (BasicMem T)).jumpToBlock nb = .ret caller_th'⌝ -∗
        ⌜ret_val = .Tuple [.Ptr (thin_ptr.widen none), .Tuple []]⌝ -∗ live_place_pts T env { ptr := caller_ret_ptr.widen none, aligned := true } (.own 1) ret_val dstBoxRawTy -∗ threadWP env TermPost tid caller_th') ⊢
      cfg_region_wp env TermPost tid (fun _ _ => iprop(False)) { stack := (callers ++ [caller_fr]) ++ [⟨func, locs2, .BackToCaller (some nb) ub caller_ret_ptr, b0, 4, ()⟩], state := .Enabled, unwind_payloads := up } := by
  have hno_nn : (nonNullTy .None).hasNoSafePtrs = true := by simp [nonNullTy, Ty.hasNoSafePtrs, PtrType.safePointee]
  have hsz_z : Target.validSize T Size.ZERO = true := ty_wf_layout_sized_validSize T env.prog pdTy _ _ hwf_t4 hlay_pd; subst hpd_d hdst_br; iintro ⟨#Hcal, %⟨haddr, hnz⟩, Htok_ret, Hun_ret, Htok0, Hp0, Htok2, Hun2, Htok3, Hpt3, HdstU, Hcont⟩
  iapply (step_call_1arg_noSafe_ctx hwide env TermPost tid caller_fr func callers up locs2 caller_ret_ptr pt3 pt2 nb ub b0 4 calleeFn calleeName calleePtr t3 t2 c0 b3 b1 (some b2) b3_stmts t3Ty (nonNullTy .None) t3Ty (.Ptr (thin_ptr.widen none)) (fun args => iprop(⌜args = [(.Ptr (thin_ptr.widen none), t3Ty)] ∧ SpecInt.inBounds thin_ptr.addr .Unsigned (Target.ptrSize T) = true ∧ thin_ptr.addr ≠ 0⌝)) (fun rv => iprop(⌜rv = .Ptr (thin_ptr.widen none)⌝))) <;>
    (first | exact hbb0 | exact hlen0 | exact hterm0 | exact hft3 | exact hft2 | exact sm_get_of_perm_sorted hsorted2 hperm2 (by simp) | exact hwf_t3 | exact hwf_t2 | exact hno_t3 | exact hno_nn | exact hCPtr | exact hCFrom | exact hCWf | exact hCLoc | exact hCConv | exact hCRet | exact hCArgs | exact hCA0 | exact checkAbiCompat_nonNull_self .None (Or.inl rfl) | exact hcompat_a | exact hbb3 | exact hb3 | skip)
  inext; isplitl [Hun2]; { iexact Hun2 }; isplitl [Hpt3]; { iexact Hpt3 }; isplitr; { ipureintro; exact ⟨rfl, haddr, hnz⟩ }; isplitr; { iexact Hcal }; iintro %rv %hrv Hun3' Hpt2; subst rv
  iapply (step_dead_uninit env TermPost tid (callers ++ [caller_fr]) func locs2 (.BackToCaller (some nb) ub caller_ret_ptr) up t3 pt3 t3Ty id3 (Target.ptrSize T) (Target.ptrAlign T) b1 _ [(t2, pt2), (ret, ret_ptr), (a0, p0)]) <;> (first | exact hbb1 | rfl | exact hft3 | exact hlay_t3 | exact hprov3 | exact hsorted2 | exact hperm2 | skip)
  isplitl [Htok3]; { iexact Htok3 }; isplitl [Hun3']; { iexact Hun3' }; iintro %locs3 %⟨hsorted3, hperm3⟩
  iapply (step_storageLive_perm env TermPost _ _ _ _ up _ t4 (.Tuple [] pdHead_d none) Size.ZERO Align.ONE [(t2, pt2), (ret, ret_ptr), (a0, p0)]) <;> (first | exact hbb1 | rfl | exact hft4 | exact hlay_pd | exact hsz_z | exact hsorted3 | exact hperm3 | (intro _ hm; simp [hdist.1, hdist.2.1, hdist.2.2] at hm) | skip)
  inext; iintro %pt4 %id4 %locs4 %⟨hprov4, _, _, _⟩ %⟨hsorted4, hperm4⟩ Htok4 Hun4; dsimp only
  iapply (live_wp_assign_unit_tuple_local_uninit hwide env TermPost _ _ _ _ up _ t4 (.Tuple [] pdHead_d none) pdHead_d pt4 rfl) <;> (first | exact hbb1 | rfl | exact hft4 | exact sm_get_of_perm_sorted hsorted4 hperm4 (by simp) | exact hwf_t4 | skip)
  inext; isplitl [Hun4]; { iexact Hun4 }; iintro Hpt4; dsimp only
  iapply (live_wp_assign_tuple2_uninit hwide env TermPost _ _ _ _ up _ ret t2 t4 Size.ZERO off_d (nonNullTy .None) (.Tuple [] pdHead_d none) (.Tuple [(Size.ZERO, nonNullTy .None), (off_d, .Tuple [] pdHead_d none)] hdLay_d none) hdLay_d ret_ptr pt2 pt4 (.own 1) (.own 1) (.Ptr (thin_ptr.widen none)) (.Tuple []) rfl) <;> (first | exact hbb1 | rfl | exact hfret | exact sm_get_of_perm_sorted hsorted4 hperm4 (by simp) | exact hft2 | exact hft4 | exact hwf_r | exact hwf_t2 | exact hwf_t4 | exact hno_nn | (simp [Ty.hasNoSafePtrs, Ty.hasNoSafePtrsFields]))
  inext; isplitl [Hun_ret]; { iexact Hun_ret }; isplitl [Hpt2]; { iexact Hpt2 }; isplitl [Hpt4]; { iexact Hpt4 }; iintro Hpret Hpt2 Hpt4; rw [show ∀ x : StackFrame (BasicMem T), callers ++ [caller_fr, x] = (callers ++ [caller_fr]) ++ [x] from fun _ => by simp]
  iapply (step_dead_pts env TermPost tid (callers ++ [caller_fr]) func locs4 (.BackToCaller (some nb) ub caller_ret_ptr) up t4 pt4 (.Tuple [] pdHead_d none) (.Tuple []) id4 Size.ZERO Align.ONE b1 _ [(t2, pt2), (ret, ret_ptr), (a0, p0)]) <;> (first | exact hbb1 | rfl | exact hft4 | exact hlay_pd | exact hprov4 | exact hsorted4 | exact hperm4 | skip)
  isplitl [Htok4]; { iexact Htok4 }; isplitl [Hpt4]; { iexact Hpt4 }; iintro %locs5 %⟨hsorted5, hperm5⟩
  iapply (step_dead_pts env TermPost tid (callers ++ [caller_fr]) func locs5 (.BackToCaller (some nb) ub caller_ret_ptr) up t2 pt2 (nonNullTy .None) (.Ptr (thin_ptr.widen none)) id2 (Target.ptrSize T) (Target.ptrAlign T) b1 _ [(ret, ret_ptr), (a0, p0)]) <;> (first | exact hbb1 | rfl | exact hft2 | exact nonNullTy_layout?_none T | exact hprov2 | exact hsorted5 | exact hperm5 | skip)
  isplitl [Htok2]; { iexact Htok2 }; isplitl [Hpt2]; { iexact Hpt2 }; iintro %locs6 %⟨hsorted6, hperm6⟩
  iapply (step_ret_1arg hwide env TermPost tid caller_fr func callers up ret a0 ret_ptr p0 caller_ret_ptr nb ub a0Ty (.Tuple [(Size.ZERO, nonNullTy .None), (off_d, .Tuple [] pdHead_d none)] hdLay_d none) inVal (.Tuple [.Ptr (thin_ptr.widen none), .Tuple []]) id_ret id0 (Target.ptrSize T) (Target.ptrSize T) (Target.ptrAlign T) (Target.ptrAlign T) b1 _ locs6 hret hfret hfa0 hlay_src hlay_dst hno_r hwf_r hprov_ret hprov0 hsorted6 hperm6 _ hbb1 rfl rfl); iframe Htok_ret Hpret Htok0 Hp0 HdstU Hcont

private theorem live_fn_spec_boxRaw_wrap_call {T : Type} [Target T] {hlc : HasLC} {GF : BundledGFunctors} [InvGS_gen hlc GF] [BasicMemGS T GF] [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF]
    (hwide : Target.WidePtrWf T) (env : GlobalEnv (BasicMem T)) (TermPost : TerminationInfo → IProp GF) (func calleeFn : Function) (calleeName : FnName) (ret a0 t2 t3 t4 c0 : LocalName) (b0 b1 b2 b3 : BbName) (useField0 : Bool) (a0Ty srcBoxRawTy dstBoxRawTy pdTy_d allocTy : Ty) (hdLay_s hdLay_d pdHead_d : TupleHeadLayout) (off_s off_d : Offset) (b3_stmts : List Statement) (thin_ptr : ThinPointer (BasicProvenance Unit)) (ha0Ty : a0Ty = if useField0 then srcBoxRawTy else .Ptr (.Raw .None))
    (hsrc_br : srcBoxRawTy = .Tuple [(Size.ZERO, nonNullTy .None), (off_s, allocTy)] hdLay_s none) (hlay_al : allocTy.layout? T = some (.Sized Size.ZERO Align.ONE)) (hdst_br : dstBoxRawTy = .Tuple [(Size.ZERO, nonNullTy .None), (off_d, pdTy_d)] hdLay_d none) (hpd_d : pdTy_d = .Tuple [] pdHead_d none) (hlay_pd : pdTy_d.layout? T = some (.Sized Size.ZERO Align.ONE)) (hwf : func.Wf T env.prog) (hargs : func.args = [a0]) (hret : func.ret = ret) (hstart : func.start = b0)
    (hdist : t2 ≠ ret ∧ t2 ≠ a0 ∧ t3 ≠ ret ∧ t3 ≠ a0 ∧ t3 ≠ t2 ∧ t4 ≠ ret ∧ t4 ≠ a0 ∧ t4 ≠ t2) (hfret : func.locals.get ret = some dstBoxRawTy) (hfa0 : func.locals.get a0 = some a0Ty) (hft2 : func.locals.get t2 = some (nonNullTy .None)) (hft3 : func.locals.get t3 = some (if useField0 then nonNullTy .None else .Ptr (.Raw .None))) (hft4 : func.locals.get t4 = some pdTy_d) (hlay_src : a0Ty.layout? T = some (.Sized (Target.ptrSize T) (Target.ptrAlign T))) (hlay_dst : dstBoxRawTy.layout? T = some (.Sized (Target.ptrSize T) (Target.ptrAlign T))) (hno_al : allocTy.hasNoSafePtrs = true)
    (hbb0 : func.blocks.get b0 = some ⟨[.Validate (.Local a0) true, .StorageLive t2, .StorageLive t3,
       .Assign (.Local t3) (if useField0 then .Load (.Field (.Local a0) 0) else .Load (.Local a0))],
      .Call (.Constant (.FnPointer calleeName) (.Ptr .FnPtr)) func.calling_convention [.InPlace (.Local t3)] (.Local t2) (some b3) (some b2), .Regular⟩)
    (hbb3 : func.blocks.get b3 = some ⟨b3_stmts, .Goto b1, .Regular⟩) (hb3 : b3_stmts = [] ∨ b3_stmts = [.Validate (.Local t2) false])
    (hbb1 : func.blocks.get b1 = some ⟨[.StorageDead t3, .StorageLive t4, .Assign (.Local t4) (.Tuple [] pdTy_d),
       .Assign (.Local ret) (.Tuple [.Load (.Local t2), .Load (.Local t4)] dstBoxRawTy), .StorageDead t4, .StorageDead t2], .Return, .Regular⟩)
    (calleePtr : ThinPointer (BasicProvenance Unit)) (hCPtr : env.fn_ptrs.get calleeName = some calleePtr) (hCFrom : (env.fnFromPtr (.Ptr (calleePtr.widen none))).run = .ret (.ok calleeFn)) (hCWf : Function.Wf T calleeFn env.prog) (hCLoc : calleeFn.localsValidSize T = true) (hCConv : func.calling_convention = calleeFn.calling_convention) (hCRet : calleeFn.locals.get calleeFn.ret = some (nonNullTy .None)) (hCArgs : calleeFn.args = [c0]) (hCA0 : calleeFn.locals.get c0 = some (if useField0 then nonNullTy .None else .Ptr (.Raw .None))) :
    live_fn_spec env TermPost calleeFn
      (fun args => iprop(⌜args = [(.Ptr (thin_ptr.widen none), if useField0 then nonNullTy .None else .Ptr (.Raw .None))] ∧ SpecInt.inBounds thin_ptr.addr .Unsigned (Target.ptrSize T) = true ∧ thin_ptr.addr ≠ 0⌝))
      (fun rv => iprop(⌜rv = .Ptr (thin_ptr.widen none)⌝)) ⊢
      live_fn_spec env TermPost func
        (fun args => iprop(⌜args = [(if useField0 then .Tuple [.Ptr (thin_ptr.widen none), .Tuple []] else .Ptr (thin_ptr.widen none), a0Ty)] ∧
          SpecInt.inBounds thin_ptr.addr .Unsigned (Target.ptrSize T) = true ∧ thin_ptr.addr ≠ 0⌝))
        (fun ret_val => iprop(⌜ret_val = .Tuple [.Ptr (thin_ptr.widen none), .Tuple []]⌝)) := by
  have hwf_a := (Function.wf_locals_get hwf hfa0).1; have hwf_r := (Function.wf_locals_get hwf hfret).1; have hwf_t2 := (Function.wf_locals_get hwf hft2).1; have hwf_t3 := (Function.wf_locals_get hwf hft3).1; have hwf_t4 := (Function.wf_locals_get hwf hft4).1; have hsz_p := ty_wf_layout_sized_validSize T env.prog (nonNullTy .None) _ _ hwf_t2 (nonNullTy_layout?_none T)
  have hlay_t3 : (if useField0 then nonNullTy .None else .Ptr (.Raw .None)).layout? T = some (.Sized (Target.ptrSize T) (Target.ptrAlign T)) := by cases useField0 <;> rfl
  have hno_a : a0Ty.hasNoSafePtrs = true := by
    subst ha0Ty; cases useField0 <;> simp only [↓reduceIte, Bool.false_eq_true]
    · simp [Ty.hasNoSafePtrs, PtrType.safePointee]
    · subst hsrc_br; simp [Ty.hasNoSafePtrs, Ty.hasNoSafePtrsFields, nonNullTy, PtrType.safePointee, hno_al]
  have hno_r : dstBoxRawTy.hasNoSafePtrs = true := by subst hdst_br hpd_d; simp [Ty.hasNoSafePtrs, Ty.hasNoSafePtrsFields, nonNullTy, PtrType.safePointee]
  have hno_t3 : (if useField0 then nonNullTy .None else .Ptr (.Raw .None)).hasNoSafePtrs = true := by cases useField0 <;> simp [nonNullTy, Ty.hasNoSafePtrs, PtrType.safePointee]
  have hcompat_a : checkAbiCompatibility (if useField0 then nonNullTy .None else .Ptr (.Raw .None)) (if useField0 then nonNullTy .None else .Ptr (.Raw .None)) = .ret true := by
    cases useField0 <;> simp only [↓reduceIte, Bool.false_eq_true]
    · exact checkAbiCompat_raw_self .None (Or.inl rfl)
    · exact checkAbiCompat_nonNull_self .None (Or.inl rfl)
  iapply (enter_1arg_fn_spec_ctx_aligned env TermPost func ret a0 b0 a0Ty dstBoxRawTy (Target.ptrSize T) (Target.ptrSize T) (Target.ptrAlign T) (Target.ptrAlign T)
    (if useField0 then .Tuple [.Ptr (thin_ptr.widen none), .Tuple []] else .Ptr (thin_ptr.widen none)) _ _ _
    iprop(⌜SpecInt.inBounds thin_ptr.addr .Unsigned (Target.ptrSize T) = true ∧ thin_ptr.addr ≠ 0⌝) hargs hret hstart hfret hfa0 hlay_src hlay_dst
    (fun _ => by iintro %⟨h0, h1, h2⟩; subst h0; isplitr <;> (first | ipureintro; rfl | ipureintro; exact ⟨h1, h2⟩)))
  intro tid callers caller_fr nb ub caller_ret_ptr up fr_locals ret_ptr p0 id_ret id0 hprov_ret hprov0 ⟨hpos0, hal0, hinb0⟩ hsorted hperm0
  iintro ⟨#Hcal, %⟨haddr, hnz⟩, Htok_ret, Hun_ret, Htok0, Hp0, HdstU, Hcont⟩; iapply (live_wp_validate_local_noSafePtrs hwide env TermPost _ _ _ _ up _ a0 true a0Ty p0 _) <;> (first | exact hbb0 | rfl | exact hfa0 | exact sm_get_of_perm_sorted hsorted hperm0 (by simp) | exact hwf_a | exact hno_a | skip)
  inext; isplitl [Hp0]; { iexact Hp0 }; iintro Hp0
  iapply (step_storageLive_perm env TermPost _ _ _ _ up _ t2 (nonNullTy .None) (Target.ptrSize T) (Target.ptrAlign T) [(ret, ret_ptr), (a0, p0)]) <;> (first | exact hbb0 | rfl | exact hft2 | exact nonNullTy_layout?_none T | exact hsz_p | exact hsorted | exact hperm0 | (intro _ hm; simp [hdist.1, hdist.2.1] at hm) | skip)
  inext; iintro %pt2 %id2 %locs1 %⟨hprov2, _, _, _⟩ %⟨hsorted1, hperm1⟩ Htok2 Hun2; dsimp only
  iapply (step_storageLive_perm env TermPost _ _ _ _ up _ t3 _ (Target.ptrSize T) (Target.ptrAlign T) [(t2, pt2), (ret, ret_ptr), (a0, p0)]) <;> (first | exact hbb0 | rfl | exact hft3 | exact hlay_t3 | exact hsz_p | exact hsorted1 | exact hperm1 | (intro _ hm; simp [hdist.2.2.1, hdist.2.2.2.1, hdist.2.2.2.2.1] at hm) | skip)
  inext; iintro %pt3 %id3 %locs2 %⟨hprov3, _, _, _⟩ %⟨hsorted2, hperm2⟩ Htok3 Hun3; dsimp only; subst ha0Ty
  cases useField0
  · simp only [Bool.false_eq_true, ↓reduceIte] at hfa0 hft3 hbb0 hCA0 hlay_src hlay_t3 hwf_a hwf_t3 hno_a hno_t3 hcompat_a ⊢
    iapply (live_wp_assign_load_local_uninit hwide env TermPost _ _ _ _ up _ t3 a0 (.Ptr (.Raw .None)) pt3 p0 (.own 1) (.Ptr (thin_ptr.widen none))) <;> (first | exact hbb0 | rfl | exact hft3 | exact sm_get_of_perm_sorted hsorted2 hperm2 (by simp) | exact hfa0 | exact hwf_a | exact hno_a | skip)
    inext; isplitl [Hun3]; { iexact Hun3 }; isplitl [Hp0]; { iexact Hp0 }; iintro Hpt3 Hp0; dsimp only; rw [show (0 + 1 + 1 + 1 + 1 : Int) = 4 from rfl]
    iapply (step_boxRaw_wrap_tail hwide env TermPost tid caller_fr func calleeFn calleeName callers up locs2 caller_ret_ptr ret_ptr p0 pt2 pt3 id_ret id0 id2 id3 nb ub ret a0 t2 t3 t4 c0 b0 b1 b2 b3 (.Ptr (.Raw .None)) (.Ptr (.Raw .None)) dstBoxRawTy pdTy_d hdLay_d pdHead_d off_d b3_stmts thin_ptr (.Ptr (thin_ptr.widen none)) _ _
      hdst_br hpd_d ⟨hdist.2.2.2.2.2.1, hdist.2.2.2.2.2.2.1, hdist.2.2.2.2.2.2.2⟩ hret hfret hfa0 hft2 hft3 hft4 hlay_src hlay_dst hlay_t3 hlay_pd hno_t3 hno_r hwf_r hwf_t2 hwf_t3 hwf_t4 hprov_ret hprov0 hprov2 hprov3 hsorted2 hperm2 hbb0 rfl rfl hbb3 hb3 hbb1 calleePtr hCPtr hCFrom hCWf hCLoc hCConv hCRet hCArgs hCA0 hcompat_a)
    iframe Hcal Htok_ret Hun_ret Htok0 Hp0 Htok2 Hun2 Htok3 Hpt3 HdstU Hcont; ipureintro; exact ⟨haddr, hnz⟩
  · simp only [↓reduceIte] at hfa0 hft3 hbb0 hCA0 hlay_src hlay_t3 hwf_a hwf_t3 hno_a hno_t3 hcompat_a ⊢
    subst hsrc_br
    have hpl_eq : ({ ptr := ({ addr := p0.addr, provenance := some (id0, ()) } : ThinPointer (BasicProvenance Unit)).widen none, aligned := true } : MrPlace) = { ptr := p0.widen none, aligned := true } := by cases p0; cases hprov0; rfl
    have hst_inb := stackSlotTok_to_live_place_inbounds (GF := GF) id0 .Stack p0.addr (Target.ptrSize T) (Target.ptrAlign T); rw [hpl_eq] at hst_inb; icases hst_inb $$ Htok0 with ⟨Htok0, #Hinb0_slot⟩; have hinb_zero : SpecInt.inBounds Size.ZERO.bytes .Signed (Target.ptrSize T) = true := specInt_inBounds_zero hinb0
    have hinb_addr0 : SpecInt.inBounds (p0.addr + Size.ZERO.bytes) .Unsigned (Target.ptrSize T) = true := by simpa [Size.ZERO, Size.bytes, ThinPointer.widen] using @live_place_inbounds_of_stack T _ { ptr := p0.widen none, aligned := true } (Target.ptrSize T) hpos0 hinb0
    iapply (live_wp_assign_field_load_local_uninit hwide env TermPost _ _ _ _ up _ t3 a0 [(Size.ZERO, nonNullTy .None), (off_s, allocTy)] hdLay_s 0 Size.ZERO (nonNullTy .None) (Target.ptrSize T) (Target.ptrSize T) (Target.ptrAlign T) (Target.ptrAlign T) pt3 p0 (.own 1) [.Ptr (thin_ptr.widen none), .Tuple []] (.Ptr (thin_ptr.widen none))) <;>
      (first | exact hbb0 | rfl | exact hft3 | exact sm_get_of_perm_sorted hsorted2 hperm2 (by simp) | exact hfa0 | exact hwf_a | exact hwf_t3 | exact hno_t3 | exact hlay_src | exact nonNullTy_layout?_none T | exact Nat.zero_le _ | exact hinb_zero | exact hinb_addr0 | exact boxRaw_field0_aligned hlay_al hal0 | skip)
    inext; isplitl [Hun3]; { iexact Hun3 }; isplitl [Hp0]; { iexact Hp0 }; isplitr; { iexact Hinb0_slot }; iintro Hpt3 Hp0 #_; dsimp only; rw [show (0 + 1 + 1 + 1 + 1 : Int) = 4 from rfl]
    iapply (step_boxRaw_wrap_tail hwide env TermPost tid caller_fr func calleeFn calleeName callers up locs2 caller_ret_ptr ret_ptr p0 pt2 pt3 id_ret id0 id2 id3 nb ub ret a0 t2 t3 t4 c0 b0 b1 b2 b3 (.Tuple [(Size.ZERO, nonNullTy .None), (off_s, allocTy)] hdLay_s none) (nonNullTy .None) dstBoxRawTy pdTy_d hdLay_d pdHead_d off_d b3_stmts thin_ptr (.Tuple [.Ptr (thin_ptr.widen none), .Tuple []]) _ _
      hdst_br hpd_d ⟨hdist.2.2.2.2.2.1, hdist.2.2.2.2.2.2.1, hdist.2.2.2.2.2.2.2⟩ hret hfret hfa0 hft2 hft3 hft4 hlay_src hlay_dst hlay_t3 hlay_pd hno_t3 hno_r hwf_r hwf_t2 hwf_t3 hwf_t4 hprov_ret hprov0 hprov2 hprov3 hsorted2 hperm2 hbb0 rfl rfl hbb3 hb3 hbb1 calleePtr hCPtr hCFrom hCWf hCLoc hCConv hCRet hCArgs hCA0 hcompat_a)
    iframe Hcal Htok_ret Hun_ret Htok0 Hp0 Htok2 Hun2 Htok3 Hpt3 HdstU Hcont; ipureintro; exact ⟨haddr, hnz⟩

/-- `BoxRaw::new_unchecked` (`arc mono #79`): wraps `*mut T` into `BoxRaw<T>`. -/
theorem live_fn_spec_box_new_unchecked {T : Type} [Target T] {hlc : HasLC} {GF : BundledGFunctors} [InvGS_gen hlc GF] [BasicMemGS T GF] [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF]
    (hwide : Target.WidePtrWf T) (env : GlobalEnv (BasicMem T)) (TermPost : TerminationInfo → IProp GF) (func newUnchFn : Function) (newUnchName : FnName) (ret a0 t2 t3 t4 c0 : LocalName) (b0 b1 b2 b3 : BbName) (dstBoxRawTy pdTy : Ty) (hdLay_d pdHead : TupleHeadLayout) (off_d : Offset) (b3_stmts : List Statement) (thin_ptr : ThinPointer (BasicProvenance Unit))
    (hdst_br : dstBoxRawTy = .Tuple [(Size.ZERO, nonNullTy .None), (off_d, pdTy)] hdLay_d none) (hpd : pdTy = .Tuple [] pdHead none) (hlay_pd : pdTy.layout? T = some (.Sized Size.ZERO Align.ONE)) (hwf : func.Wf T env.prog) (hargs : func.args = [a0]) (hret : func.ret = ret) (hstart : func.start = b0) (hdist : t2 ≠ ret ∧ t2 ≠ a0 ∧ t3 ≠ ret ∧ t3 ≠ a0 ∧ t3 ≠ t2 ∧ t4 ≠ ret ∧ t4 ≠ a0 ∧ t4 ≠ t2) (hfret : func.locals.get ret = some dstBoxRawTy) (hfa0 : func.locals.get a0 = some (.Ptr (.Raw .None))) (hft2 : func.locals.get t2 = some (nonNullTy .None))
    (hft3 : func.locals.get t3 = some (.Ptr (.Raw .None))) (hft4 : func.locals.get t4 = some pdTy) (hlay_dst : dstBoxRawTy.layout? T = some (.Sized (Target.ptrSize T) (Target.ptrAlign T)))
    (hbb0 : func.blocks.get b0 = some ⟨[.Validate (.Local a0) true, .StorageLive t2, .StorageLive t3, .Assign (.Local t3) (.Load (.Local a0))],
      .Call (.Constant (.FnPointer newUnchName) (.Ptr .FnPtr)) func.calling_convention [.InPlace (.Local t3)] (.Local t2) (some b3) (some b2), .Regular⟩)
    (hbb3 : func.blocks.get b3 = some ⟨b3_stmts, .Goto b1, .Regular⟩) (hb3 : b3_stmts = [] ∨ b3_stmts = [.Validate (.Local t2) false])
    (hbb1 : func.blocks.get b1 = some ⟨[.StorageDead t3, .StorageLive t4, .Assign (.Local t4) (.Tuple [] pdTy),
       .Assign (.Local ret) (.Tuple [.Load (.Local t2), .Load (.Local t4)] dstBoxRawTy), .StorageDead t4, .StorageDead t2], .Return, .Regular⟩)
    (nuPtr : ThinPointer (BasicProvenance Unit)) (hPtr : env.fn_ptrs.get newUnchName = some nuPtr) (hFrom : (env.fnFromPtr (.Ptr (nuPtr.widen none))).run = .ret (.ok newUnchFn)) (hCWf : Function.Wf T newUnchFn env.prog) (hCLoc : newUnchFn.localsValidSize T = true) (hCConv : func.calling_convention = newUnchFn.calling_convention) (hCRet : newUnchFn.locals.get newUnchFn.ret = some (nonNullTy .None)) (hCArgs : newUnchFn.args = [c0]) (hCA0 : newUnchFn.locals.get c0 = some (.Ptr (.Raw .None))) :
    live_fn_spec env TermPost newUnchFn
      (fun args => iprop(⌜args = [(.Ptr (thin_ptr.widen none), .Ptr (.Raw .None))] ∧ SpecInt.inBounds thin_ptr.addr .Unsigned (Target.ptrSize T) = true ∧ thin_ptr.addr ≠ 0⌝))
      (fun rv => iprop(⌜rv = .Ptr (thin_ptr.widen none)⌝)) ⊢
      live_fn_spec env TermPost func
        (fun args => iprop(⌜args = [(.Ptr (thin_ptr.widen none), .Ptr (.Raw .None))] ∧ SpecInt.inBounds thin_ptr.addr .Unsigned (Target.ptrSize T) = true ∧ thin_ptr.addr ≠ 0⌝))
        (fun ret_val => iprop(⌜ret_val = .Tuple [.Ptr (thin_ptr.widen none), .Tuple []]⌝)) :=
  live_fn_spec_boxRaw_wrap_call hwide env TermPost func newUnchFn newUnchName ret a0 t2 t3 t4 c0 b0 b1 b2 b3 false
    (.Ptr (.Raw .None)) dstBoxRawTy dstBoxRawTy pdTy pdTy hdLay_d hdLay_d pdHead off_d off_d b3_stmts thin_ptr
    rfl hdst_br hlay_pd hdst_br hpd hlay_pd hwf hargs hret hstart hdist hfret hfa0 hft2 hft3 hft4 (rawPtrTy_layout?_none T) hlay_dst (by subst hpd; simp [Ty.hasNoSafePtrs, Ty.hasNoSafePtrsFields])
    hbb0 hbb3 hb3 hbb1 nuPtr hPtr hFrom hCWf hCLoc hCConv hCRet hCArgs hCA0

/-- `boxed::cast` (`arc mono #121`): casts `BoxRaw<T>` to `BoxRaw<U>`. -/
theorem live_fn_spec_boxed_cast {T : Type} [Target T] {hlc : HasLC} {GF : BundledGFunctors} [InvGS_gen hlc GF] [BasicMemGS T GF] [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF]
    (hwide : Target.WidePtrWf T) (env : GlobalEnv (BasicMem T)) (TermPost : TerminationInfo → IProp GF) (func castFn : Function) (castName : FnName) (ret a0 t2 t3 t4 c0 : LocalName) (b0 b1 b2 b3 : BbName) (srcBoxRawTy dstBoxRawTy pdTy_s pdTy_d : Ty) (hdLay_s hdLay_d pdHead_s pdHead_d : TupleHeadLayout) (off_s off_d : Offset) (b3_stmts : List Statement) (thin_ptr : ThinPointer (BasicProvenance Unit))
    (hsrc_br : srcBoxRawTy = .Tuple [(Size.ZERO, nonNullTy .None), (off_s, pdTy_s)] hdLay_s none) (hpd_s : pdTy_s = .Tuple [] pdHead_s none) (hlay_ps : pdTy_s.layout? T = some (.Sized Size.ZERO Align.ONE)) (hdst_br : dstBoxRawTy = .Tuple [(Size.ZERO, nonNullTy .None), (off_d, pdTy_d)] hdLay_d none) (hpd_d : pdTy_d = .Tuple [] pdHead_d none) (hlay_pd : pdTy_d.layout? T = some (.Sized Size.ZERO Align.ONE)) (hwf : func.Wf T env.prog) (hargs : func.args = [a0]) (hret : func.ret = ret) (hstart : func.start = b0)
    (hdist : t2 ≠ ret ∧ t2 ≠ a0 ∧ t3 ≠ ret ∧ t3 ≠ a0 ∧ t3 ≠ t2 ∧ t4 ≠ ret ∧ t4 ≠ a0 ∧ t4 ≠ t2) (hfret : func.locals.get ret = some dstBoxRawTy) (hfa0 : func.locals.get a0 = some srcBoxRawTy) (hft2 : func.locals.get t2 = some (nonNullTy .None)) (hft3 : func.locals.get t3 = some (nonNullTy .None)) (hft4 : func.locals.get t4 = some pdTy_d) (hlay_src : srcBoxRawTy.layout? T = some (.Sized (Target.ptrSize T) (Target.ptrAlign T))) (hlay_dst : dstBoxRawTy.layout? T = some (.Sized (Target.ptrSize T) (Target.ptrAlign T)))
    (hbb0 : func.blocks.get b0 = some ⟨[.Validate (.Local a0) true, .StorageLive t2, .StorageLive t3, .Assign (.Local t3) (.Load (.Field (.Local a0) 0))],
      .Call (.Constant (.FnPointer castName) (.Ptr .FnPtr)) func.calling_convention [.InPlace (.Local t3)] (.Local t2) (some b3) (some b2), .Regular⟩)
    (hbb3 : func.blocks.get b3 = some ⟨b3_stmts, .Goto b1, .Regular⟩) (hb3 : b3_stmts = [] ∨ b3_stmts = [.Validate (.Local t2) false])
    (hbb1 : func.blocks.get b1 = some ⟨[.StorageDead t3, .StorageLive t4, .Assign (.Local t4) (.Tuple [] pdTy_d),
       .Assign (.Local ret) (.Tuple [.Load (.Local t2), .Load (.Local t4)] dstBoxRawTy), .StorageDead t4, .StorageDead t2], .Return, .Regular⟩)
    (castPtr : ThinPointer (BasicProvenance Unit)) (hPtr : env.fn_ptrs.get castName = some castPtr) (hFrom : (env.fnFromPtr (.Ptr (castPtr.widen none))).run = .ret (.ok castFn)) (hCWf : Function.Wf T castFn env.prog) (hCLoc : castFn.localsValidSize T = true) (hCConv : func.calling_convention = castFn.calling_convention) (hCRet : castFn.locals.get castFn.ret = some (nonNullTy .None)) (hCArgs : castFn.args = [c0]) (hCA0 : castFn.locals.get c0 = some (nonNullTy .None)) :
    live_fn_spec env TermPost castFn
      (fun args => iprop(⌜args = [(.Ptr (thin_ptr.widen none), nonNullTy .None)] ∧ SpecInt.inBounds thin_ptr.addr .Unsigned (Target.ptrSize T) = true ∧ thin_ptr.addr ≠ 0⌝))
      (fun rv => iprop(⌜rv = .Ptr (thin_ptr.widen none)⌝)) ⊢
      live_fn_spec env TermPost func
        (fun args => iprop(⌜args = [(.Tuple [.Ptr (thin_ptr.widen none), .Tuple []], srcBoxRawTy)] ∧ SpecInt.inBounds thin_ptr.addr .Unsigned (Target.ptrSize T) = true ∧ thin_ptr.addr ≠ 0⌝))
        (fun ret_val => iprop(⌜ret_val = .Tuple [.Ptr (thin_ptr.widen none), .Tuple []]⌝)) :=
  live_fn_spec_boxRaw_wrap_call hwide env TermPost func castFn castName ret a0 t2 t3 t4 c0 b0 b1 b2 b3 true
    srcBoxRawTy srcBoxRawTy dstBoxRawTy pdTy_d pdTy_s hdLay_s hdLay_d pdHead_d off_s off_d b3_stmts thin_ptr
    rfl hsrc_br hlay_ps hdst_br hpd_d hlay_pd hwf hargs hret hstart hdist hfret hfa0 hft2 hft3 hft4 hlay_src hlay_dst (by subst hpd_s; simp [Ty.hasNoSafePtrs, Ty.hasNoSafePtrsFields])
    hbb0 hbb3 hb3 hbb1 castPtr hPtr hFrom hCWf hCLoc hCConv hCRet hCArgs hCA0

/-- `boxed::as_non_null_ptr` (`arc mono #162`, `bbs=1`): extracts `NonNull<T>` field 0 from `BoxRaw<T>`. -/
theorem live_fn_spec_boxed_as_non_null_ptr {T : Type} [Target T] {hlc : HasLC} {GF : BundledGFunctors} [InvGS_gen hlc GF] [BasicMemGS T GF] [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF]
    (hwide : Target.WidePtrWf T) (env : GlobalEnv (BasicMem T)) (TermPost : TerminationInfo → IProp GF) (func : Function) (ret a0 : LocalName) (b0 : BbName) (boxRawTy allocTy : Ty) (hdLay : TupleHeadLayout) (off1 : Offset) (thin_ptr : ThinPointer (BasicProvenance Unit)) (allocVal : MrValue) (hbr : boxRawTy = .Tuple [(Size.ZERO, nonNullTy .None), (off1, allocTy)] hdLay none) (hlay_al : allocTy.layout? T = some (.Sized Size.ZERO Align.ONE)) (hno_al : allocTy.hasNoSafePtrs = true) (hwf : func.Wf T env.prog) (hargs : func.args = [a0]) (hret : func.ret = ret) (hstart : func.start = b0) (_hdist_ar : a0 ≠ ret)
    (hfret : func.locals.get ret = some (nonNullTy .None)) (hfa0 : func.locals.get a0 = some boxRawTy) (hlay_br : boxRawTy.layout? T = some (.Sized (Target.ptrSize T) (Target.ptrAlign T))) (hbb0 : func.blocks.get b0 = some ⟨[.Validate (.Local a0) true, .Assign (.Local ret) (.Load (.Field (.Local a0) 0))], .Return, .Regular⟩) :
    ⊢ live_fn_spec env TermPost func
        (fun args => iprop(⌜args = [(.Tuple [.Ptr (thin_ptr.widen none), allocVal], boxRawTy)] ∧ SpecInt.inBounds thin_ptr.addr .Unsigned (Target.ptrSize T) = true ∧ thin_ptr.addr ≠ 0⌝))
        (fun ret_val => iprop(⌜ret_val = .Ptr (thin_ptr.widen none)⌝)) := by
  have hwf_a := (Function.wf_locals_get hwf hfa0).1; have hwf_r := (Function.wf_locals_get hwf hfret).1
  have hno_br : boxRawTy.hasNoSafePtrs = true := by subst hbr; simp [Ty.hasNoSafePtrs, Ty.hasNoSafePtrsFields, nonNullTy, hno_al]; rfl
  have hno_r : (nonNullTy .None).hasNoSafePtrs = true := by simp [Ty.hasNoSafePtrs, nonNullTy, PtrType.safePointee]
  iapply (enter_1arg_fn_spec_ctx_aligned env TermPost func ret a0 b0 boxRawTy (nonNullTy .None) (Target.ptrSize T) (Target.ptrSize T) (Target.ptrAlign T) (Target.ptrAlign T)
    (.Tuple [.Ptr (thin_ptr.widen none), allocVal]) _ _ iprop(emp) iprop(⌜SpecInt.inBounds thin_ptr.addr .Unsigned (Target.ptrSize T) = true ∧ thin_ptr.addr ≠ 0⌝)
    hargs hret hstart hfret hfa0 hlay_br (nonNullTy_layout?_none T) (fun _ => by iintro %⟨h0, h1, h2⟩; subst h0; isplitr <;> (first | ipureintro; rfl | ipureintro; exact ⟨h1, h2⟩)))
  · intro tid callers caller_fr nb ub caller_ret_ptr up fr_locals ret_ptr p0 id_ret id0 hprov_ret hprov0 ⟨hpos0, hal0, hinb0⟩ hsorted hperm0; iintro ⟨_, _, Htok_ret, Hun_ret, Htok0, Hp0, HdstU, Hcont⟩; subst hbr
    iapply (live_wp_validate_local_noSafePtrs hwide env TermPost _ _ _ _ up _ a0 true _ p0 _) <;> (first | exact hbb0 | rfl | exact hfa0 | exact sm_get_of_perm_sorted hsorted hperm0 (by simp) | exact hwf_a | exact hno_br | skip)
    inext; isplitl [Hp0]; { iexact Hp0 }; iintro Hp0
    have hpl_eq : ({ ptr := ({ addr := p0.addr, provenance := some (id0, ()) } : ThinPointer (BasicProvenance Unit)).widen none, aligned := true } : MrPlace) = { ptr := p0.widen none, aligned := true } := by cases p0; cases hprov0; rfl
    have hst_inb := stackSlotTok_to_live_place_inbounds (GF := GF) id0 .Stack p0.addr (Target.ptrSize T) (Target.ptrAlign T); rw [hpl_eq] at hst_inb; icases hst_inb $$ Htok0 with ⟨Htok0, #Hinb0_slot⟩
    have hinb_addr0 : SpecInt.inBounds (p0.addr + Size.ZERO.bytes) .Unsigned (Target.ptrSize T) = true := by simpa [Size.ZERO, Size.bytes, ThinPointer.widen] using @live_place_inbounds_of_stack T _ { ptr := p0.widen none, aligned := true } (Target.ptrSize T) hpos0 hinb0
    iapply (live_wp_assign_field_load_local_uninit hwide env TermPost _ _ _ _ up _ ret a0 [(Size.ZERO, nonNullTy .None), (off1, allocTy)] hdLay 0 Size.ZERO (nonNullTy .None) (Target.ptrSize T) (Target.ptrSize T) (Target.ptrAlign T) (Target.ptrAlign T) ret_ptr p0 (.own 1) [.Ptr (thin_ptr.widen none), allocVal] (.Ptr (thin_ptr.widen none))) <;>
      (first | exact hbb0 | rfl | exact hfret | exact sm_get_of_perm_sorted hsorted hperm0 (by simp) | exact hfa0 | exact hwf_a | exact hwf_r | exact hno_r | exact hlay_br | exact nonNullTy_layout?_none T | exact Nat.zero_le _ | exact specInt_inBounds_zero hinb0 | exact hinb_addr0 | exact boxRaw_field0_aligned hlay_al hal0 | skip)
    inext; isplitl [Hun_ret]; { iexact Hun_ret }; isplitl [Hp0]; { iexact Hp0 }; isplitr; { iexact Hinb0_slot }; iintro Hpret Hp0 #_; dsimp only
    iapply (step_ret_1arg hwide env TermPost tid caller_fr func callers up ret a0 ret_ptr p0 caller_ret_ptr nb ub _ (nonNullTy .None) (.Tuple [.Ptr (thin_ptr.widen none), allocVal]) (.Ptr (thin_ptr.widen none)) id_ret id0 (Target.ptrSize T) (Target.ptrSize T) (Target.ptrAlign T) (Target.ptrAlign T) b0 _ fr_locals hret hfret hfa0 hlay_br (nonNullTy_layout?_none T) hno_r hwf_r hprov_ret hprov0 hsorted hperm0 _ hbb0 rfl rfl); iframe Htok_ret Hpret Htok0 Hp0 HdstU Hcont
  · iempintro

private theorem live_fn_spec_boxed_load_call {T : Type} [Target T] {hlc : HasLC} {GF : BundledGFunctors} [InvGS_gen hlc GF] [BasicMemGS T GF] [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF]
    (hwide : Target.WidePtrWf T) (env : GlobalEnv (BasicMem T)) (TermPost : TerminationInfo → IProp GF) (func calleeFn : Function) (calleeName : FnName) (ret a0 t2 c0 : LocalName) (b0 b1 b2 b3 : BbName) (useField0 : Bool) (boxRawTy allocTy retTy t2Ty : Ty) (hdLay : TupleHeadLayout) (off1 : Offset) (b3_stmts : List Statement) (thin_ptr : ThinPointer (BasicProvenance Unit)) (allocVal : MrValue)
    (hbr : boxRawTy = .Tuple [(Size.ZERO, nonNullTy .None), (off1, allocTy)] hdLay none) (ht2Ty : t2Ty = if useField0 then nonNullTy .None else boxRawTy) (hlay_al : allocTy.layout? T = some (.Sized Size.ZERO Align.ONE)) (hno_al : allocTy.hasNoSafePtrs = true) (hno_r : retTy.hasNoSafePtrs = true) (hwf : func.Wf T env.prog) (hargs : func.args = [a0]) (hret : func.ret = ret) (hstart : func.start = b0)
    (hdist : t2 ≠ ret ∧ t2 ≠ a0) (hfret : func.locals.get ret = some retTy) (hfa0 : func.locals.get a0 = some boxRawTy) (hft2 : func.locals.get t2 = some t2Ty) (hlay_br : boxRawTy.layout? T = some (.Sized (Target.ptrSize T) (Target.ptrAlign T))) (hlay_r : retTy.layout? T = some (.Sized (Target.ptrSize T) (Target.ptrAlign T))) (hlay_t2 : t2Ty.layout? T = some (.Sized (Target.ptrSize T) (Target.ptrAlign T)))
    (hbb0 : func.blocks.get b0 = some ⟨[.Validate (.Local a0) true, .StorageLive t2,
       .Assign (.Local t2) (if useField0 then .Load (.Field (.Local a0) 0) else .Load (.Local a0))],
      .Call (.Constant (.FnPointer calleeName) (.Ptr .FnPtr)) func.calling_convention [.InPlace (.Local t2)] (.Local ret) (some b3) (some b2), .Regular⟩)
    (hbb3 : func.blocks.get b3 = some ⟨b3_stmts, .Goto b1, .Regular⟩) (hb3 : b3_stmts = [] ∨ b3_stmts = [.Validate (.Local ret) false]) (hbb1 : func.blocks.get b1 = some ⟨[.StorageDead t2], .Return, .Regular⟩) (calleePtr : ThinPointer (BasicProvenance Unit)) (hCPtr : env.fn_ptrs.get calleeName = some calleePtr) (hCFrom : (env.fnFromPtr (.Ptr (calleePtr.widen none))).run = .ret (.ok calleeFn))
    (hCWf : Function.Wf T calleeFn env.prog) (hCLoc : calleeFn.localsValidSize T = true) (hCConv : func.calling_convention = calleeFn.calling_convention) (hCRet : calleeFn.locals.get calleeFn.ret = some retTy) (hCArgs : calleeFn.args = [c0]) (hCA0 : calleeFn.locals.get c0 = some t2Ty) (hcompat_r : checkAbiCompatibility retTy retTy = .ret true) (hcompat_a : checkAbiCompatibility t2Ty t2Ty = .ret true) :
    let t2Val : MrValue := if useField0 then .Ptr (thin_ptr.widen none) else .Tuple [.Ptr (thin_ptr.widen none), allocVal];
    live_fn_spec env TermPost calleeFn
        (fun args => iprop(⌜args = [(t2Val, t2Ty)] ∧ SpecInt.inBounds thin_ptr.addr .Unsigned (Target.ptrSize T) = true ∧ thin_ptr.addr ≠ 0⌝))
        (fun rv => iprop(⌜rv = .Ptr (thin_ptr.widen none)⌝)) ⊢
      live_fn_spec env TermPost func
        (fun args => iprop(⌜args = [(.Tuple [.Ptr (thin_ptr.widen none), allocVal], boxRawTy)] ∧ SpecInt.inBounds thin_ptr.addr .Unsigned (Target.ptrSize T) = true ∧ thin_ptr.addr ≠ 0⌝))
        (fun ret_val => iprop(⌜ret_val = .Ptr (thin_ptr.widen none)⌝)) := by
  intro t2Val; have hwf_a := (Function.wf_locals_get hwf hfa0).1; have hwf_r := (Function.wf_locals_get hwf hfret).1; have hwf_t2 := (Function.wf_locals_get hwf hft2).1; have hsz_p := ty_wf_layout_sized_validSize T env.prog retTy _ _ hwf_r hlay_r
  have hno_br : boxRawTy.hasNoSafePtrs = true := by subst hbr; simp [Ty.hasNoSafePtrs, Ty.hasNoSafePtrsFields, nonNullTy, hno_al]; rfl
  have hno_t2 : t2Ty.hasNoSafePtrs = true := by subst ht2Ty; cases useField0; exact hno_br; simp [Ty.hasNoSafePtrs, nonNullTy, PtrType.safePointee]
  iapply (enter_1arg_fn_spec_ctx_aligned env TermPost func ret a0 b0 boxRawTy retTy (Target.ptrSize T) (Target.ptrSize T) (Target.ptrAlign T) (Target.ptrAlign T)
    (.Tuple [.Ptr (thin_ptr.widen none), allocVal]) _ _ (live_fn_spec env TermPost calleeFn _ _) iprop(⌜SpecInt.inBounds thin_ptr.addr .Unsigned (Target.ptrSize T) = true ∧ thin_ptr.addr ≠ 0⌝)
    hargs hret hstart hfret hfa0 hlay_br hlay_r (fun _ => by iintro %⟨h0, h1, h2⟩; subst h0; isplitr <;> (first | ipureintro; rfl | ipureintro; exact ⟨h1, h2⟩)))
  · intro tid callers caller_fr nb ub caller_ret_ptr up fr_locals ret_ptr p0 id_ret id0 hprov_ret hprov0 ⟨hpos0, hal0, hinb0⟩ hsorted hperm0; iintro ⟨#Hcal, %⟨haddr, hnz⟩, Htok_ret, Hun_ret, Htok0, Hp0, HdstU, Hcont⟩
    iapply (live_wp_validate_local_noSafePtrs hwide env TermPost _ _ _ _ up _ a0 true boxRawTy p0 _) <;> (first | exact hbb0 | rfl | exact hfa0 | exact sm_get_of_perm_sorted hsorted hperm0 (by simp) | exact hwf_a | exact hno_br | skip)
    inext; isplitl [Hp0]; { iexact Hp0 }; iintro Hp0
    iapply (step_storageLive_perm env TermPost _ _ _ _ up _ t2 t2Ty (Target.ptrSize T) (Target.ptrAlign T) [(ret, ret_ptr), (a0, p0)]) <;> (first | exact hbb0 | rfl | exact hft2 | exact hlay_t2 | exact hsz_p | exact hsorted | exact hperm0 | (intro _ hm; simp [hdist.1, hdist.2] at hm) | skip)
    inext; iintro %pt2 %id2 %locs1 %⟨hprov2, _, _, _⟩ %⟨hsorted1, hperm1⟩ Htok2 Hun2; dsimp only
    cases useField0
    · subst t2Ty; dsimp only [Bool.false_eq_true, ↓reduceIte, t2Val] at hft2 hbb0 ⊢
      ieval (simp only [Bool.false_eq_true, ↓reduceIte]) at Hcal; ieval (simp only [Bool.false_eq_true, ↓reduceIte]) at Hun2
      iapply (live_wp_assign_load_local_uninit hwide env TermPost _ _ _ _ up _ t2 a0 boxRawTy pt2 p0 (.own 1) _) <;> (first | exact hbb0 | rfl | exact hft2 | exact sm_get_of_perm_sorted hsorted1 hperm1 (by simp) | exact hfa0 | exact hwf_a | exact hno_br | skip)
      inext; isplitl [Hun2]; { iexact Hun2 }; isplitl [Hp0]; { iexact Hp0 }; iintro Hpt2 Hp0; dsimp only; rw [show (0 + 1 + 1 + 1 : Int) = 3 from rfl]
      iapply (step_call_1arg_noSafe_ctx hwide env TermPost tid caller_fr func callers up locs1 caller_ret_ptr pt2 ret_ptr nb ub b0 3 calleeFn calleeName calleePtr t2 ret c0 b3 b1 b2 b3_stmts boxRawTy retTy boxRawTy (.Tuple [.Ptr (thin_ptr.widen none), allocVal])
        (fun args => iprop(⌜args = [(.Tuple [.Ptr (thin_ptr.widen none), allocVal], boxRawTy)] ∧ SpecInt.inBounds thin_ptr.addr .Unsigned (Target.ptrSize T) = true ∧ thin_ptr.addr ≠ 0⌝))
        (fun rv => iprop(⌜rv = .Ptr (thin_ptr.widen none)⌝))) <;>
        (first | exact hbb0 | rfl | exact hft2 | exact hfret | exact sm_get_of_perm_sorted hsorted1 hperm1 (by simp) | exact hwf_t2 | exact hwf_r | exact hno_br | exact hno_r | exact hCPtr | exact hCFrom | exact hCWf | exact hCLoc | exact hCConv | exact hCRet | exact hCArgs | exact hCA0 | exact hcompat_r | exact hcompat_a | exact hbb3 | exact hb3 | skip)
      inext; isplitl [Hun_ret]; { iexact Hun_ret }; isplitl [Hpt2]; { iexact Hpt2 }; isplitr; { ipureintro; exact ⟨rfl, haddr, hnz⟩ }; isplitr; { iexact Hcal }; iintro %rv %hrv Hun2' Hpret; subst hrv
      iapply (step_dead_uninit env TermPost tid (callers ++ [caller_fr]) func locs1 (.BackToCaller (some nb) ub caller_ret_ptr) up t2 pt2 boxRawTy id2 (Target.ptrSize T) (Target.ptrAlign T) b1 _ [(ret, ret_ptr), (a0, p0)]) <;> (first | exact hbb1 | rfl | exact hft2 | exact hlay_br | exact hprov2 | exact hsorted1 | exact hperm1 | skip)
      isplitl [Htok2]; { iexact Htok2 }; isplitl [Hun2']; { iexact Hun2' }; iintro %locs2 %⟨hsorted2, hperm2⟩; iapply (step_ret_1arg hwide env TermPost tid caller_fr func callers up ret a0 ret_ptr p0 caller_ret_ptr nb ub boxRawTy retTy (.Tuple [.Ptr (thin_ptr.widen none), allocVal]) (.Ptr (thin_ptr.widen none)) id_ret id0 (Target.ptrSize T) (Target.ptrSize T) (Target.ptrAlign T) (Target.ptrAlign T) b1 _ locs2 hret hfret hfa0 hlay_br hlay_r hno_r hwf_r hprov_ret hprov0 hsorted2 hperm2 _ hbb1 rfl rfl); iframe Htok_ret Hpret Htok0 Hp0 HdstU Hcont
    · subst t2Ty; subst hbr; dsimp only [↓reduceIte, t2Val] at hft2 hbb0 hwf_t2 ⊢
      ieval (simp only [↓reduceIte]) at Hcal; ieval (simp only [↓reduceIte]) at Hun2
      have hpl_eq : ({ ptr := ({ addr := p0.addr, provenance := some (id0, ()) } : ThinPointer (BasicProvenance Unit)).widen none, aligned := true } : MrPlace) = { ptr := p0.widen none, aligned := true } := by cases p0; cases hprov0; rfl
      have hst_inb := stackSlotTok_to_live_place_inbounds (GF := GF) id0 .Stack p0.addr (Target.ptrSize T) (Target.ptrAlign T); rw [hpl_eq] at hst_inb; icases hst_inb $$ Htok0 with ⟨Htok0, #Hinb0_slot⟩
      have hinb_addr0 : SpecInt.inBounds (p0.addr + Size.ZERO.bytes) .Unsigned (Target.ptrSize T) = true := by simpa [Size.ZERO, Size.bytes, ThinPointer.widen] using @live_place_inbounds_of_stack T _ { ptr := p0.widen none, aligned := true } (Target.ptrSize T) hpos0 hinb0
      iapply (live_wp_assign_field_load_local_uninit hwide env TermPost _ _ _ _ up _ t2 a0 [(Size.ZERO, nonNullTy .None), (off1, allocTy)] hdLay 0 Size.ZERO (nonNullTy .None) (Target.ptrSize T) (Target.ptrSize T) (Target.ptrAlign T) (Target.ptrAlign T) pt2 p0 (.own 1) [.Ptr (thin_ptr.widen none), allocVal] (.Ptr (thin_ptr.widen none))) <;>
        (first | exact hbb0 | rfl | exact hft2 | exact sm_get_of_perm_sorted hsorted1 hperm1 (by simp) | exact hfa0 | exact hwf_a | exact hwf_t2 | exact hno_t2 | exact hlay_br | exact nonNullTy_layout?_none T | exact Nat.zero_le _ | exact specInt_inBounds_zero hinb0 | exact hinb_addr0 | exact boxRaw_field0_aligned hlay_al hal0 | skip)
      inext; isplitl [Hun2]; { iexact Hun2 }; isplitl [Hp0]; { iexact Hp0 }; isplitr; { iexact Hinb0_slot }; iintro Hpt2 Hp0 #_; dsimp only; rw [show (0 + 1 + 1 + 1 : Int) = 3 from rfl]
      iapply (step_call_1arg_noSafe_ctx hwide env TermPost tid caller_fr func callers up locs1 caller_ret_ptr pt2 ret_ptr nb ub b0 3 calleeFn calleeName calleePtr t2 ret c0 b3 b1 b2 b3_stmts (nonNullTy .None) retTy (nonNullTy .None) (.Ptr (thin_ptr.widen none))
        (fun args => iprop(⌜args = [(.Ptr (thin_ptr.widen none), nonNullTy .None)] ∧ SpecInt.inBounds thin_ptr.addr .Unsigned (Target.ptrSize T) = true ∧ thin_ptr.addr ≠ 0⌝))
        (fun rv => iprop(⌜rv = .Ptr (thin_ptr.widen none)⌝))) <;>
        (first | exact hbb0 | rfl | exact hft2 | exact hfret | exact sm_get_of_perm_sorted hsorted1 hperm1 (by simp) | exact hwf_t2 | exact hwf_r | exact hno_t2 | exact hno_r | exact hCPtr | exact hCFrom | exact hCWf | exact hCLoc | exact hCConv | exact hCRet | exact hCArgs | exact hCA0 | exact hcompat_r | exact hcompat_a | exact hbb3 | exact hb3 | skip)
      inext; isplitl [Hun_ret]; { iexact Hun_ret }; isplitl [Hpt2]; { iexact Hpt2 }; isplitr; { ipureintro; exact ⟨rfl, haddr, hnz⟩ }; isplitr; { iexact Hcal }; iintro %rv %hrv Hun2' Hpret; subst hrv
      iapply (step_dead_uninit env TermPost tid (callers ++ [caller_fr]) func locs1 (.BackToCaller (some nb) ub caller_ret_ptr) up t2 pt2 (nonNullTy .None) id2 (Target.ptrSize T) (Target.ptrAlign T) b1 _ [(ret, ret_ptr), (a0, p0)]) <;> (first | exact hbb1 | rfl | exact hft2 | exact nonNullTy_layout?_none T | exact hprov2 | exact hsorted1 | exact hperm1 | skip)
      isplitl [Htok2]; { iexact Htok2 }; isplitl [Hun2']; { iexact Hun2' }; iintro %locs2 %⟨hsorted2, hperm2⟩; iapply (step_ret_1arg hwide env TermPost tid caller_fr func callers up ret a0 ret_ptr p0 caller_ret_ptr nb ub _ retTy (.Tuple [.Ptr (thin_ptr.widen none), allocVal]) (.Ptr (thin_ptr.widen none)) id_ret id0 (Target.ptrSize T) (Target.ptrSize T) (Target.ptrAlign T) (Target.ptrAlign T) b1 _ locs2 hret hfret hfa0 hlay_br hlay_r hno_r hwf_r hprov_ret hprov0 hsorted2 hperm2 _ hbb1 rfl rfl); iframe Htok_ret Hpret Htok0 Hp0 HdstU Hcont

/-- `boxed::as_ptr` (`arc mono #119`): extracts `*mut T` from `BoxRaw<T>` via `NonNull::as_ptr`. -/
theorem live_fn_spec_boxed_as_ptr {T : Type} [Target T] {hlc : HasLC} {GF : BundledGFunctors} [InvGS_gen hlc GF] [BasicMemGS T GF] [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF]
    (hwide : Target.WidePtrWf T) (env : GlobalEnv (BasicMem T)) (TermPost : TerminationInfo → IProp GF) (func calleeFn : Function) (calleeName : FnName) (ret a0 t2 c0 : LocalName) (b0 b1 b2 b3 : BbName) (boxRawTy allocTy : Ty) (hdLay : TupleHeadLayout) (off1 : Offset) (b3_stmts : List Statement) (thin_ptr : ThinPointer (BasicProvenance Unit)) (allocVal : MrValue)
    (hbr : boxRawTy = .Tuple [(Size.ZERO, nonNullTy .None), (off1, allocTy)] hdLay none) (hlay_al : allocTy.layout? T = some (.Sized Size.ZERO Align.ONE)) (hno_al : allocTy.hasNoSafePtrs = true) (hwf : func.Wf T env.prog) (hargs : func.args = [a0]) (hret : func.ret = ret) (hstart : func.start = b0) (hdist : t2 ≠ ret ∧ t2 ≠ a0) (hfret : func.locals.get ret = some (.Ptr (.Raw .None))) (hfa0 : func.locals.get a0 = some boxRawTy) (hft2 : func.locals.get t2 = some (nonNullTy .None)) (hlay_br : boxRawTy.layout? T = some (.Sized (Target.ptrSize T) (Target.ptrAlign T)))
    (hbb0 : func.blocks.get b0 = some ⟨[.Validate (.Local a0) true, .StorageLive t2, .Assign (.Local t2) (.Load (.Field (.Local a0) 0))],
      .Call (.Constant (.FnPointer calleeName) (.Ptr .FnPtr)) func.calling_convention [.InPlace (.Local t2)] (.Local ret) (some b3) (some b2), .Regular⟩)
    (hbb3 : func.blocks.get b3 = some ⟨b3_stmts, .Goto b1, .Regular⟩) (hb3 : b3_stmts = [] ∨ b3_stmts = [.Validate (.Local ret) false]) (hbb1 : func.blocks.get b1 = some ⟨[.StorageDead t2], .Return, .Regular⟩) (calleePtr : ThinPointer (BasicProvenance Unit)) (hCPtr : env.fn_ptrs.get calleeName = some calleePtr) (hCFrom : (env.fnFromPtr (.Ptr (calleePtr.widen none))).run = .ret (.ok calleeFn))
    (hCWf : Function.Wf T calleeFn env.prog) (hCLoc : calleeFn.localsValidSize T = true) (hCConv : func.calling_convention = calleeFn.calling_convention) (hCRet : calleeFn.locals.get calleeFn.ret = some (.Ptr (.Raw .None))) (hCArgs : calleeFn.args = [c0]) (hCA0 : calleeFn.locals.get c0 = some (nonNullTy .None)) :
    live_fn_spec env TermPost calleeFn
        (fun args => iprop(⌜args = [(.Ptr (thin_ptr.widen none), nonNullTy .None)] ∧ SpecInt.inBounds thin_ptr.addr .Unsigned (Target.ptrSize T) = true ∧ thin_ptr.addr ≠ 0⌝))
        (fun rv => iprop(⌜rv = .Ptr (thin_ptr.widen none)⌝)) ⊢
      live_fn_spec env TermPost func
        (fun args => iprop(⌜args = [(.Tuple [.Ptr (thin_ptr.widen none), allocVal], boxRawTy)] ∧ SpecInt.inBounds thin_ptr.addr .Unsigned (Target.ptrSize T) = true ∧ thin_ptr.addr ≠ 0⌝))
        (fun ret_val => iprop(⌜ret_val = .Ptr (thin_ptr.widen none)⌝)) :=
  live_fn_spec_boxed_load_call hwide env TermPost func calleeFn calleeName ret a0 t2 c0 b0 b1 b2 b3 true boxRawTy allocTy (.Ptr (.Raw .None)) (nonNullTy .None) hdLay off1 b3_stmts thin_ptr allocVal
    hbr rfl hlay_al hno_al (by simp [Ty.hasNoSafePtrs, PtrType.safePointee]) hwf hargs hret hstart hdist hfret hfa0 hft2 hlay_br (rawPtrTy_layout?_none T) (nonNullTy_layout?_none T)
    hbb0 hbb3 hb3 hbb1 calleePtr hCPtr hCFrom hCWf hCLoc hCConv hCRet hCArgs hCA0 (by rw [checkAbiCompatibility.eq_def]; rfl) (checkAbiCompat_nonNull_self .None (Or.inl rfl))

/-- `boxed::from` (`arc mono #122`): converts `BoxRaw<T>` into `NonNull<T>` via `BoxRaw::as_non_null_ptr`. -/
theorem live_fn_spec_boxed_from {T : Type} [Target T] {hlc : HasLC} {GF : BundledGFunctors} [InvGS_gen hlc GF] [BasicMemGS T GF] [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF]
    (hwide : Target.WidePtrWf T) (env : GlobalEnv (BasicMem T)) (TermPost : TerminationInfo → IProp GF) (func calleeFn : Function) (calleeName : FnName) (ret a0 t2 c0 : LocalName) (b0 b1 b2 b3 : BbName) (boxRawTy allocTy : Ty) (hdLay : TupleHeadLayout) (off1 : Offset) (b3_stmts : List Statement) (thin_ptr : ThinPointer (BasicProvenance Unit)) (allocVal : MrValue)
    (hbr : boxRawTy = .Tuple [(Size.ZERO, nonNullTy .None), (off1, allocTy)] hdLay none) (hlay_al : allocTy.layout? T = some (.Sized Size.ZERO Align.ONE)) (hno_al : allocTy.hasNoSafePtrs = true) (hwf : func.Wf T env.prog) (hargs : func.args = [a0]) (hret : func.ret = ret) (hstart : func.start = b0) (hdist : t2 ≠ ret ∧ t2 ≠ a0) (hfret : func.locals.get ret = some (nonNullTy .None)) (hfa0 : func.locals.get a0 = some boxRawTy) (hft2 : func.locals.get t2 = some boxRawTy) (hlay_br : boxRawTy.layout? T = some (.Sized (Target.ptrSize T) (Target.ptrAlign T)))
    (hbb0 : func.blocks.get b0 = some ⟨[.Validate (.Local a0) true, .StorageLive t2, .Assign (.Local t2) (.Load (.Local a0))],
      .Call (.Constant (.FnPointer calleeName) (.Ptr .FnPtr)) func.calling_convention [.InPlace (.Local t2)] (.Local ret) (some b3) (some b2), .Regular⟩)
    (hbb3 : func.blocks.get b3 = some ⟨b3_stmts, .Goto b1, .Regular⟩) (hb3 : b3_stmts = [] ∨ b3_stmts = [.Validate (.Local ret) false]) (hbb1 : func.blocks.get b1 = some ⟨[.StorageDead t2], .Return, .Regular⟩) (calleePtr : ThinPointer (BasicProvenance Unit)) (hCPtr : env.fn_ptrs.get calleeName = some calleePtr) (hCFrom : (env.fnFromPtr (.Ptr (calleePtr.widen none))).run = .ret (.ok calleeFn))
    (hCWf : Function.Wf T calleeFn env.prog) (hCLoc : calleeFn.localsValidSize T = true) (hCConv : func.calling_convention = calleeFn.calling_convention) (hCRet : calleeFn.locals.get calleeFn.ret = some (nonNullTy .None)) (hCArgs : calleeFn.args = [c0]) (hCA0 : calleeFn.locals.get c0 = some boxRawTy) (hcompat_a : checkAbiCompatibility boxRawTy boxRawTy = .ret true) :
    live_fn_spec env TermPost calleeFn
        (fun args => iprop(⌜args = [(.Tuple [.Ptr (thin_ptr.widen none), allocVal], boxRawTy)] ∧ SpecInt.inBounds thin_ptr.addr .Unsigned (Target.ptrSize T) = true ∧ thin_ptr.addr ≠ 0⌝))
        (fun rv => iprop(⌜rv = .Ptr (thin_ptr.widen none)⌝)) ⊢
      live_fn_spec env TermPost func
        (fun args => iprop(⌜args = [(.Tuple [.Ptr (thin_ptr.widen none), allocVal], boxRawTy)] ∧ SpecInt.inBounds thin_ptr.addr .Unsigned (Target.ptrSize T) = true ∧ thin_ptr.addr ≠ 0⌝))
        (fun ret_val => iprop(⌜ret_val = .Ptr (thin_ptr.widen none)⌝)) :=
  live_fn_spec_boxed_load_call hwide env TermPost func calleeFn calleeName ret a0 t2 c0 b0 b1 b2 b3 false boxRawTy allocTy (nonNullTy .None) boxRawTy hdLay off1 b3_stmts thin_ptr allocVal
    hbr rfl hlay_al hno_al (by simp [Ty.hasNoSafePtrs, nonNullTy, PtrType.safePointee]) hwf hargs hret hstart hdist hfret hfa0 hft2 hlay_br (nonNullTy_layout?_none T) hlay_br
    hbb0 hbb3 hb3 hbb1 calleePtr hCPtr hCFrom hCWf hCLoc hCConv hCRet hCArgs hCA0 (checkAbiCompat_nonNull_self .None (Or.inl rfl)) hcompat_a

private theorem live_wp_assign_transmute_box_to_raw_uninit
    {T : Type} [Target T] {hlc : HasLC} {GF : BundledGFunctors} [InvGS_gen hlc GF] [BasicMemGS T GF] [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF] (hwide : Target.WidePtrWf T)
    (env : GlobalEnv (BasicMem T)) (TermPost : TerminationInfo → IProp GF) (tid : ThreadId) (exits : BbName → Thread (BasicMem T) → IProp GF) (callers : SpecList (StackFrame (BasicMem T))) (fr : StackFrame (BasicMem T)) (up : SpecList (ThinPointer (BasicProvenance Unit))) (blk : BasicBlock) (dst src : LocalName) (boxTy rawTy : Ty) (pointee : PointeeInfo)
    (dst_ptr src_ptr : ThinPointer (BasicProvenance Unit)) (dq_src : DFrac) (ptr : Pointer (BasicProvenance Unit)) (D : IProp GF) (hbox : boxTy = .Ptr (.Box pointee)) (hraw : rawTy = .Ptr (.Raw .None)) (hmk : pointee.layout.metaKind = .None) (hblk : fr.func.blocks.get fr.next_block = some blk) (hne : (fr.next_stmt == blk.statements.len) = false)
    (hstmt : blk.statements.indexAtM fr.next_stmt = .ret (.Assign (.Local dst) (.UnOp (.Cast (.Transmute rawTy)) (.Load (.Local src))))) (hfdst : fr.func.locals.get dst = some rawTy) (hdst : fr.locals.get dst = some dst_ptr) (hfsrc : fr.func.locals.get src = some boxTy) (hsrc : fr.locals.get src = some src_ptr) (hwf_dst : rawTy.Wf T env.prog) (hwf_src : boxTy.Wf T env.prog) (hd_box : D ⊢ WPi embedLangStep tid (ExceptT.run (env.checkValueDerefLang (.Ptr ptr) boxTy)) @> langH T (threadWP env TermPost) NoErrPost; ⊤{{ _u, D }}) :
    ▷ (live_place_pts_uninit T env { ptr := dst_ptr.widen none, aligned := true } (.own 1) rawTy ∗
      live_place_pts T env { ptr := src_ptr.widen none, aligned := true } dq_src (.Ptr ptr) boxTy ∗ D ∗
      (live_place_pts T env { ptr := dst_ptr.widen none, aligned := true } (.own 1) (.Ptr ptr) rawTy -∗
        live_place_pts T env { ptr := src_ptr.widen none, aligned := true } dq_src (.Ptr ptr) boxTy -∗ D -∗
        cfg_region_wp env TermPost tid exits { stack := callers ++ [{ fr with next_stmt := fr.next_stmt + 1 }], state := .Enabled, unwind_payloads := up })) ⊢
      cfg_region_wp env TermPost tid exits { stack := callers ++ [fr], state := .Enabled, unwind_payloads := up } := by
  subst hbox hraw
  have hno_dst : (Ty.Ptr (.Raw .None)).hasNoSafePtrs = true := by simp [Ty.hasNoSafePtrs, PtrType.safePointee]
  iapply (live_wp_assign_place_uninit env TermPost tid exits callers fr up blk (.Local dst) (.UnOp (.Cast (.Transmute (.Ptr (.Raw .None)))) (.Load (.Local src))) _ hblk hne hstmt ?_); iintro ⟨Hdst, Hsrc, HD, Hk⟩; ihave Hpl := wpi_evalPlace_local_pure env TermPost tid callers fr up dst (.Ptr (.Raw .None)) dst_ptr hfdst hdst; iapply IrisITree.wpi_wand $$ Hpl; iintro %res %hres; subst hres; dsimp only; iclear Hpl
  iapply (iwp_evalValue_unOp_cast_transmute_noSafePtrs (threadWP env TermPost) NoErrPost tid { stack := callers ++ [fr], state := .Enabled, unwind_payloads := up } env (.Ptr (.Raw .None)) (.Load (.Local src)) hno_dst _ iprop(live_place_pts_uninit T env { ptr := dst_ptr.widen none, aligned := true } (.own 1) (.Ptr (.Raw .None)) ∗ live_place_pts T env { ptr := src_ptr.widen none, aligned := true } dq_src (.Ptr ptr) (.Ptr (.Box pointee)) ∗ D ∗ (live_place_pts T env { ptr := dst_ptr.widen none, aligned := true } (.own 1) (.Ptr ptr) (.Ptr (.Raw .None)) -∗ live_place_pts T env { ptr := src_ptr.widen none, aligned := true } dq_src (.Ptr ptr) (.Ptr (.Box pointee)) -∗ D -∗ cfg_region_wp env TermPost tid exits { stack := callers ++ [{ fr with next_stmt := fr.next_stmt + 1 }], state := .Enabled, unwind_payloads := up })))
  · iintro ⟨Hdst, Hsrc, HD, Hk⟩
    ihave Hld := iwp_evalValue_load_local_live (threadWP env TermPost) NoErrPost tid { stack := callers ++ [fr], state := .Enabled, unwind_payloads := up } env fr src (.Ptr (.Box pointee)) src_ptr dq_src (.Ptr ptr) D (Thread.curFrame_append_singleton callers fr .Enabled up) hfsrc hsrc hwf_src hd_box $$ [Hsrc HD]; · iframe Hsrc HD
    iapply IrisITree.wpi_wand $$ Hld; iintro %res2 ⟨%hres2, Hsrc', HD⟩; subst hres2; dsimp only; icases live_place_pts_extract_val_valid env { ptr := src_ptr.widen none, aligned := true } dq_src (.Ptr ptr) (.Ptr (.Box pointee)) $$ Hsrc' with ⟨Hsrc', #Hv_box⟩; icases live_ptr_valid_of_val_valid env (.Ptr ptr) (.Box pointee) $$ Hv_box with ⟨%p', %hp', #Hpv_box⟩; cases hp'
    icases (show ptr_valid T env ptr (.Box pointee) ⊢@{IProp GF} ⌜SpecInt.inBounds ptr.thin_pointer.addr .Unsigned (Target.ptrSize T) = true ∧ ptrMetaValid T .None ptr.metadata⌝ from by
      unfold ptr_valid ptrMetaValid; iintro ⟨%ha, %hm, _⟩; ipureintro; refine ⟨ha, ?_⟩; rw [PtrType.metaKind, hmk] at hm; cases hm_eq : ptr.metadata <;> simp [hm_eq] at hm; rfl) $$ Hpv_box with ⟨%haddr, %hmeta⟩
    obtain ⟨sz0, bs, henc_raw, hdec_raw, hlay0⟩ := rawPtr_encode_decode_exists T hwide env.prog .None ptr.thin_pointer ptr.metadata hwf_dst (Or.inl rfl) hmeta haddr
    have hptr_eq : ptr.thin_pointer.widen ptr.metadata = ptr := by cases ptr; rfl
    rw [hptr_eq] at henc_raw hdec_raw
    have hlay_box : (Ty.Ptr (.Box pointee)).layout T = .ret (.Sized sz0 (Target.ptrAlign T)) := by simp only [Ty.layout, PtrType.metaKind, hmk] at hlay0 ⊢; exact hlay0
    have hwp_box : (PtrType.Box pointee).asWidePair T = .ret none := by simp [PtrType.asWidePair, PtrType.metaKind, hmk]; rfl
    have henc_box : (Ty.Ptr (.Box pointee)).encode T (.Ptr ptr) = .ret bs := by unfold Ty.encode; dsimp only; rw [hwp_box]; unfold Ty.encode at henc_raw; rw [show (PtrType.Raw .None).asWidePair T = .ret none from rfl] at henc_raw; exact henc_raw
    iexists (Target.ptrAlign T), (Target.ptrAlign T), sz0, bs, (.Ptr ptr); isplitr; { ipureintro; exact ⟨hlay_box, hlay0, henc_box, ty_decode_basicProv_to_mem _ _ _ hdec_raw⟩ }; isplitr; { rw [← hptr_eq]; iapply (val_valid_rawPtr_of_bounds env .None ptr.thin_pointer ptr.metadata (Or.inl rfl) hmeta haddr) }; iintro _; isplitr; { ipureintro; exact ⟨rfl, hwide, hwf_dst⟩ }
    isplitl [Hdst]; { iexact Hdst }; isplitr; { rw [← hptr_eq]; iapply (val_valid_rawPtr_of_bounds env .None ptr.thin_pointer ptr.metadata (Or.inl rfl) hmeta haddr) }; iintro Hdst'; iexists callers, fr; isplitr; { ipureintro; exact ⟨rfl, rfl⟩ }; iapply Hk $$ Hdst' Hsrc' HD
  · iframe Hdst Hsrc HD Hk

private theorem live_wp_assign_addrOf_deref_ref_to_raw_uninit
    {T : Type} [Target T] {hlc : HasLC} {GF : BundledGFunctors} [InvGS_gen hlc GF] [BasicMemGS T GF] [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF] (hwide : Target.WidePtrWf T)
    (env : GlobalEnv (BasicMem T)) (TermPost : TerminationInfo → IProp GF) (tid : ThreadId) (exits : BbName → Thread (BasicMem T) → IProp GF) (callers : SpecList (StackFrame (BasicMem T))) (fr : StackFrame (BasicMem T)) (up : SpecList (ThinPointer (BasicProvenance Unit))) (blk : BasicBlock) (dst r : LocalName) (inPointee : PointeeInfo) (pt_ty : Ty) (sz : Size) (al : Align) (dst_ptr r_ptr : ThinPointer (BasicProvenance Unit)) (p_ptr : Pointer (BasicProvenance Unit)) (dq_r : DFrac) (v : MrValue)
    (hblk : fr.func.blocks.get fr.next_block = some blk) (hne : (fr.next_stmt == blk.statements.len) = false) (hstmt : blk.statements.indexAtM fr.next_stmt = .ret (.Assign (.Local dst) (.AddrOf (.Deref (.Load (.Local r)) pt_ty) (.Raw .None)))) (hfdst : fr.func.locals.get dst = some (.Ptr (.Raw .None))) (hdst : fr.locals.get dst = some dst_ptr) (hfr : fr.func.locals.get r = some (mutRefTy inPointee)) (hr : fr.locals.get r = some r_ptr)
    (hwf_out : (Ty.Ptr (.Raw .None)).Wf T env.prog) (hwf_in : (mutRefTy inPointee).Wf T env.prog) (hmeta : p_ptr.metadata = none) (hal : env.computeAlign inPointee.layout p_ptr.metadata = .ret al) (hsz : env.computeSize inPointee.layout p_ptr.metadata = .ret sz) (hlay : pt_ty.layout? T = some (.Sized sz al)) (haligned : al.isAligned p_ptr.thin_pointer.addr = true) :
    let p : MrPlace := { ptr := p_ptr, aligned := true }
    ▷ (live_place_pts_uninit T env { ptr := dst_ptr.widen none, aligned := true } (.own 1) (.Ptr (.Raw .None)) ∗
      live_place_pts T env { ptr := r_ptr.widen none, aligned := true } dq_r (.Ptr p_ptr) (mutRefTy inPointee) ∗
      ptr_valid T env p_ptr (.Raw .None) ∗
      live_place_pts T env p (.own 1) v pt_ty ∗ live_place_inbounds T p sz ∗
      (live_place_pts T env { ptr := dst_ptr.widen none, aligned := true } (.own 1) (.Ptr p_ptr) (.Ptr (.Raw .None)) -∗
        live_place_pts T env { ptr := r_ptr.widen none, aligned := true } dq_r (.Ptr p_ptr) (mutRefTy inPointee) -∗
        live_place_pts T env p (.own 1) v pt_ty -∗ live_place_inbounds T p sz -∗
        cfg_region_wp env TermPost tid exits { stack := callers ++ [{ fr with next_stmt := fr.next_stmt + 1 }], state := .Enabled, unwind_payloads := up })) ⊢
      cfg_region_wp env TermPost tid exits { stack := callers ++ [fr], state := .Enabled, unwind_payloads := up } := by
  intro p; refine live_wp_assign_place_uninit env TermPost tid exits callers fr up blk (.Local dst) (.AddrOf (.Deref (.Load (.Local r)) pt_ty) (.Raw .None)) _ hblk hne hstmt ?_; iintro ⟨Hdst, Hr, #Hpv, Hp, #Hinb, Hk⟩; ihave Hpl := wpi_evalPlace_local_pure env TermPost tid callers fr up dst (.Ptr (.Raw .None)) dst_ptr hfdst hdst; iapply IrisITree.wpi_wand $$ Hpl; iintro %res %hres; subst hres; dsimp only; iclear Hpl; have hty_lay := Ty.layout_eq_ret_of_layout? T pt_ty (.Sized sz al) hlay
  have hcomp_al : env.computeAlign (.Sized sz al) p_ptr.metadata = .ret al := by rw [hmeta]; rfl
  apply (iwp_evalValue_addrOf (threadWP env TermPost) NoErrPost tid); apply (iwp_evalPlace_deref_safe_live (threadWP env TermPost) NoErrPost tid); iintro ⟨⟨⟨⟨⟨Hdst, Hr⟩, #Hpv⟩, Hp⟩, #Hinb⟩, Hk⟩
  ihave Hld_r := iwp_evalValue_load_local_live (threadWP env TermPost) NoErrPost tid { stack := callers ++ [fr], state := .Enabled, unwind_payloads := up } env fr r (mutRefTy inPointee) r_ptr dq_r (.Ptr p_ptr) iprop(live_place_pts T env p (.own 1) v pt_ty ∗ live_place_inbounds T p sz)
    (Thread.curFrame_append_singleton callers fr .Enabled up) hfr hr hwf_in (live_checkValueDeref_ptr_sized (threadWP env TermPost) NoErrPost tid env p (.own 1) v pt_ty (.Ref .Mutable inPointee) inPointee sz al rfl hsz hlay) $$ [Hr Hp]; · iframe Hr Hp Hinb
  iapply IrisITree.wpi_wand $$ Hld_r; iintro %res_r ⟨%hres_r, Hr', ⟨Hp', #Hinb'⟩⟩; subst hres_r; dsimp only; iexists p_ptr, (.Ref .Mutable inPointee), inPointee, al, sz, (.Sized sz al), al, (.own 1), v, pt_ty, al; isplitr; { ipureintro; refine ⟨rfl, rfl, rfl, hal, haligned, hsz, hty_lay, ?_, hlay⟩; rw [hmeta]; rfl }; simp only [haligned]; isplitl [Hp']; { iexact Hp' }; isplitr; { iexact Hinb' }; iintro Hp''; have hchk_raw := iwp_checkPtrDerefLang_nonSafe (threadWP env TermPost) NoErrPost tid (Ms := ⊤) env p_ptr (.Raw .None) rfl
  iexists callers, fr, iprop(emp); isplitr; { ipureintro; exact ⟨rfl, hchk_raw⟩ }; isplitr; { iexact Hpv }; isplitr; { iempintro }; iintro ⟨_, _⟩; isplitr; { apply BI.pure_intro; exact ⟨trivial, hwide, hwf_out⟩ }; isplitl [Hdst]; { iexact Hdst }; isplitr; { iapply live_val_valid_ptr $$ Hpv }; iintro Hdst'; iexists callers, fr; isplitr; { apply BI.pure_intro; exact ⟨rfl, trivial⟩ }; iapply Hk $$ Hdst' Hr' Hp'' Hinb'

/-- `Box::from_raw_in` (`arc mono #47`): builds `Box<T, A>` from `*mut T` and ZST `A`. -/
theorem live_fn_spec_box_from_raw_in {T : Type} [Target T] {hlc : HasLC} {GF : BundledGFunctors} [InvGS_gen hlc GF] [BasicMemGS T GF] [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF]
    (hwide : Target.WidePtrWf T) (env : GlobalEnv (BasicMem T)) (TermPost : TerminationInfo → IProp GF) (func newUnchFn : Function) (newUnchName : FnName) (ret a0 a1 t3 t4 t5 ptrTmp extraTmp c0 : LocalName) (b0 b1 b4 b5 : BbName) (boxTy boxRawTy pdTy allocTy : Ty) (hdLay pdHead : TupleHeadLayout) (off1 : Offset) (pointee : PointeeInfo) (b5_stmts : List Statement) (ptr : Pointer (BasicProvenance Unit)) (allocVal : MrValue) (D_box : IProp GF)
    (hbox : boxTy = .Ptr (.Box pointee)) (hmk : pointee.layout.metaKind = .None) (hmeta : ptr.metadata = none) (hbr : boxRawTy = .Tuple [(Size.ZERO, nonNullTy .None), (off1, pdTy)] hdLay none) (hpd : pdTy = .Tuple [] pdHead none) (hlay_pd : pdTy.layout? T = some (.Sized Size.ZERO Align.ONE)) (hlay_al : allocTy.layout? T = some (.Sized Size.ZERO Align.ONE)) (hno_al : allocTy.hasNoSafePtrs = true) (henc_al : allocTy.encode T allocVal = .ret []) (hoff1 : off1.bytesNat ≤ (Target.ptrSize T).bytesNat) (hwf : func.Wf T env.prog) (hargs : func.args = [a0, a1]) (hret : func.ret = ret) (hstart : func.start = b0)
    (hdist : t3 ≠ ret ∧ t3 ≠ a0 ∧ t3 ≠ a1 ∧ t4 ≠ ret ∧ t4 ≠ a0 ∧ t4 ≠ a1 ∧ t4 ≠ t3 ∧ t5 ≠ ret ∧ t5 ≠ a0 ∧ t5 ≠ a1 ∧ t5 ≠ t3 ∧
      ptrTmp ≠ ret ∧ ptrTmp ≠ a0 ∧ ptrTmp ≠ a1 ∧ ptrTmp ≠ t3 ∧ ptrTmp ≠ t5 ∧ extraTmp ≠ ret ∧ extraTmp ≠ a0 ∧ extraTmp ≠ a1 ∧ extraTmp ≠ t3 ∧ extraTmp ≠ t5 ∧ extraTmp ≠ ptrTmp)
    (hfret : func.locals.get ret = some boxTy) (hfa0 : func.locals.get a0 = some (.Ptr (.Raw .None))) (hfa1 : func.locals.get a1 = some allocTy) (hft3 : func.locals.get t3 = some boxRawTy) (hft4 : func.locals.get t4 = some (.Ptr (.Raw .None))) (hft5 : func.locals.get t5 = some allocTy) (hfpt : func.locals.get ptrTmp = some boxRawTy) (hfex : func.locals.get extraTmp = some allocTy) (hlay_br : boxRawTy.layout? T = some (.Sized (Target.ptrSize T) (Target.ptrAlign T)))
    (hbb0 : func.blocks.get b0 = some ⟨[.Validate (.Local a0) true, .Validate (.Local a1) true, .StorageLive t3, .StorageLive t4, .Assign (.Local t4) (.Load (.Local a0))],
      .Call (.Constant (.FnPointer newUnchName) (.Ptr .FnPtr)) func.calling_convention [.InPlace (.Local t4)] (.Local t3) (some b5) (some b4), .Regular⟩)
    (hbb5 : func.blocks.get b5 = some ⟨b5_stmts, .Goto b1, .Regular⟩) (hb5 : b5_stmts = [] ∨ b5_stmts = [.Validate (.Local t3) false])
    (hbb1 : func.blocks.get b1 = some ⟨[.StorageDead t4, .StorageLive t5, .Assign (.Local t5) (.Load (.Local a1)), .StorageLive ptrTmp, .Assign (.Local ptrTmp) (.Load (.Local t3)),
       .StorageLive extraTmp, .Assign (.Local extraTmp) (.Load (.Local t5)), .Assign (.Local ret) (.UnOp (.Cast (.Transmute boxTy)) (.Load (.Local ptrTmp))),
       .StorageDead ptrTmp, .StorageDead extraTmp, .Validate (.Local ret) false, .StorageDead t5, .StorageDead t3], .Return, .Regular⟩)
    (nuPtr : ThinPointer (BasicProvenance Unit)) (hPtr : env.fn_ptrs.get newUnchName = some nuPtr) (hFrom : (env.fnFromPtr (.Ptr (nuPtr.widen none))).run = .ret (.ok newUnchFn)) (hCWf : Function.Wf T newUnchFn env.prog) (hCLoc : newUnchFn.localsValidSize T = true) (hCConv : func.calling_convention = newUnchFn.calling_convention) (hCRet : newUnchFn.locals.get newUnchFn.ret = some boxRawTy)
    (hCArgs : newUnchFn.args = [c0]) (hCA0 : newUnchFn.locals.get c0 = some (.Ptr (.Raw .None))) (hcompat_br : checkAbiCompatibility boxRawTy boxRawTy = .ret true) (hvalid : D_box ⊢ ptr_valid T env ptr (.Box pointee)) (hd_box : ∀ tid, D_box ⊢ WPi embedLangStep tid (ExceptT.run (env.checkValueDerefLang (.Ptr ptr) boxTy)) @> langH T (threadWP env TermPost) NoErrPost; ⊤{{ _u, D_box }}) :
    live_fn_spec env TermPost newUnchFn
        (fun args => iprop(⌜args = [(.Ptr ptr, .Ptr (.Raw .None))] ∧ SpecInt.inBounds ptr.thin_pointer.addr .Unsigned (Target.ptrSize T) = true ∧ ptr.thin_pointer.addr ≠ 0⌝))
        (fun rv => iprop(⌜rv = .Tuple [.Ptr ptr, .Tuple []]⌝)) ⊢
      live_fn_spec env TermPost func
        (fun args => iprop(⌜args = [(.Ptr ptr, .Ptr (.Raw .None)), (allocVal, allocTy)] ∧ SpecInt.inBounds ptr.thin_pointer.addr .Unsigned (Target.ptrSize T) = true ∧ ptr.thin_pointer.addr ≠ 0⌝ ∗ D_box))
        (fun ret_val => iprop(⌜ret_val = .Ptr ptr⌝ ∗ D_box)) := by
  have hwf_a0 := (Function.wf_locals_get hwf hfa0).1; have hwf_a1 := (Function.wf_locals_get hwf hfa1).1; have hwf_r := (Function.wf_locals_get hwf hfret).1; have hwf_t3 := (Function.wf_locals_get hwf hft3).1; obtain ⟨hf_wf, _⟩ := Ty.wf_tuple_none T env.prog [(Size.ZERO, nonNullTy .None), (off1, pdTy)] hdLay (by rw [← hbr]; exact hwf_t3); have hwf_nn : (nonNullTy .None).Wf T env.prog := (hf_wf (Size.ZERO, nonNullTy .None) (by simp)).1
  have hsz_p := ty_wf_layout_sized_validSize T env.prog (.Ptr (.Raw .None)) _ _ hwf_a0 (rawPtrTy_layout?_none T); have hsz_z := ty_wf_layout_sized_validSize T env.prog allocTy _ _ hwf_a1 hlay_al
  have hlay_box : boxTy.layout? T = some (.Sized (Target.ptrSize T) (Target.ptrAlign T)) := by subst hbox; unfold Ty.layout?; rw [PtrType.metaKind, hmk]; rfl
  have hno_raw : (Ty.Ptr (.Raw .None)).hasNoSafePtrs = true := by simp [Ty.hasNoSafePtrs, PtrType.safePointee]
  have hno_br : boxRawTy.hasNoSafePtrs = true := by subst hbr hpd; simp [Ty.hasNoSafePtrs, Ty.hasNoSafePtrsFields, nonNullTy, PtrType.safePointee]
  have hno_pd : pdTy.hasNoSafePtrs = true := by subst hpd; simp [Ty.hasNoSafePtrs, Ty.hasNoSafePtrsFields]
  have henc_pd : pdTy.encode T (.Tuple ([] : SpecList MrValue)) = .ret ([] : SpecList (AbstractByte (Memory.Provenance (BasicMem T)))) := by
    let _ := hmeta; let _ := henc_al
    subst hpd; cases hhd0 : pdHead.headSizeAndAlign with | mk szh alh =>
    simp [Ty.layout?, hhd0] at hlay_pd; rcases hlay_pd with ⟨rfl, _⟩; simp [Ty.encode, hhd0, Ty.encodeTupleFields, assertM, Size.ZERO, Size.bytesNat]; rfl
  iapply (enter_2arg_fn_spec_ctx env TermPost func ret a0 a1 b0 (.Ptr (.Raw .None)) allocTy boxTy (Target.ptrSize T) Size.ZERO (Target.ptrSize T) (Target.ptrAlign T) Align.ONE (Target.ptrAlign T)
    (.Ptr ptr) allocVal _ _ (live_fn_spec env TermPost newUnchFn _ _) iprop(⌜SpecInt.inBounds ptr.thin_pointer.addr .Unsigned (Target.ptrSize T) = true ∧ ptr.thin_pointer.addr ≠ 0⌝ ∗ D_box)
    hargs hret hstart hfret hfa0 hfa1 (rawPtrTy_layout?_none T) hlay_al hlay_box (fun _ => by iintro ⟨%⟨h0, h1, h2⟩, HD⟩; subst h0; isplitr; { ipureintro; rfl }; isplitr; { ipureintro; exact ⟨h1, h2⟩ }; iexact HD))
  · intro tid callers caller_fr nb ub caller_ret_ptr up fr_locals ret_ptr p0 p1 id_ret id0 id1 hprov_ret hprov0 hprov1 hsorted hperm0; iintro ⟨#Hcal, ⟨%⟨haddr, hnz⟩, HD⟩, Htok_ret, Hun_ret, Htok0, Hp0, Htok1, Hp1, HdstU, Hcont⟩
    iapply (live_wp_validate_local_noSafePtrs hwide env TermPost _ _ _ _ up _ a0 true (.Ptr (.Raw .None)) p0 _) <;> (first | exact hbb0 | rfl | exact hfa0 | exact sm_get_of_perm_sorted hsorted hperm0 (by simp) | exact hwf_a0 | exact hno_raw | skip)
    inext; isplitl [Hp0]; { iexact Hp0 }; iintro Hp0
    iapply (live_wp_validate_local_noSafePtrs hwide env TermPost _ _ _ _ up _ a1 true allocTy p1 _) <;> (first | exact hbb0 | rfl | exact hfa1 | exact sm_get_of_perm_sorted hsorted hperm0 (by simp) | exact hwf_a1 | exact hno_al | skip)
    inext; isplitl [Hp1]; { iexact Hp1 }; iintro Hp1
    iapply (step_storageLive_perm env TermPost _ _ _ _ up _ t3 boxRawTy (Target.ptrSize T) (Target.ptrAlign T) [(ret, ret_ptr), (a0, p0), (a1, p1)]) <;> (first | exact hbb0 | rfl | exact hft3 | exact hlay_br | exact hsz_p | exact hsorted | exact hperm0 | (intro _ hm; simp [hdist.1, hdist.2.1, hdist.2.2.1] at hm) | skip)
    inext; iintro %pt3 %id3 %locs1 %⟨hprov3, _, _, _⟩ %⟨hsorted1, hperm1⟩ Htok3 Hun3; dsimp only
    iapply (step_live_load_noSafe hwide env TermPost tid (callers ++ [caller_fr]) func locs1 (.BackToCaller (some nb) ub caller_ret_ptr) up t4 a0 p0 (.Ptr (.Raw .None)) (.Ptr ptr) (Target.ptrSize T) (Target.ptrAlign T) b0 _ [(t3, pt3), (ret, ret_ptr), (a0, p0), (a1, p1)]) <;> (first | exact hbb0 | rfl | exact hft4 | exact hfa0 | exact rawPtrTy_layout?_none T | exact hsz_p | exact hwf_a0 | exact hno_raw | exact hsorted1 | exact hperm1 | (intro _ hm; simp [hdist.2.2.2.2.2.2.1, hdist.2.2.2.1, hdist.2.2.2.2.1, hdist.2.2.2.2.2.1] at hm) | (simp; done) | skip)
    isplitl [Hp0]; { iexact Hp0 }; iintro %pt4 %id4 %locs2 %⟨hprov4, hsorted2, hperm2⟩ Htok4 Hpt4 Hp0; rw [show (0 + 1 + 1 + 1 + 1 + 1 : Int) = 5 from rfl]
    iapply (step_call_1arg_noSafe_ctx hwide env TermPost tid caller_fr func callers up locs2 caller_ret_ptr pt4 pt3 nb ub b0 5 newUnchFn newUnchName nuPtr t4 t3 c0 b5 b1 b4 b5_stmts (.Ptr (.Raw .None)) boxRawTy (.Ptr (.Raw .None)) (.Ptr ptr)
      (fun args => iprop(⌜args = [(.Ptr ptr, .Ptr (.Raw .None))] ∧ SpecInt.inBounds ptr.thin_pointer.addr .Unsigned (Target.ptrSize T) = true ∧ ptr.thin_pointer.addr ≠ 0⌝))
      (fun rv => iprop(⌜rv = .Tuple [.Ptr ptr, .Tuple []]⌝))) <;>
      (first | exact hbb0 | rfl | exact hft4 | exact hft3 | exact sm_get_of_perm_sorted hsorted2 hperm2 (by simp) | exact hwf_a0 | exact hwf_t3 | exact hno_raw | exact hno_br | exact hPtr | exact hFrom | exact hCWf | exact hCLoc | exact hCConv | exact hCRet | exact hCArgs | exact hCA0 | exact hcompat_br | (rw [checkAbiCompatibility.eq_def]; rfl) | exact hbb5 | exact hb5 | skip)
    inext; isplitl [Hun3]; { iexact Hun3 }; isplitl [Hpt4]; { iexact Hpt4 }; isplitr; { ipureintro; exact ⟨rfl, haddr, hnz⟩ }; isplitr; { iexact Hcal }; iintro %rv %hrv Hun4' Hpt3; subst hrv
    iapply (step_dead_uninit env TermPost tid (callers ++ [caller_fr]) func locs2 (.BackToCaller (some nb) ub caller_ret_ptr) up t4 pt4 (.Ptr (.Raw .None)) id4 (Target.ptrSize T) (Target.ptrAlign T) b1 _ [(t3, pt3), (ret, ret_ptr), (a0, p0), (a1, p1)]) <;> (first | exact hbb1 | rfl | exact hft4 | exact rawPtrTy_layout?_none T | exact hprov4 | exact hsorted2 | exact hperm2 | skip)
    isplitl [Htok4]; { iexact Htok4 }; isplitl [Hun4']; { iexact Hun4' }; iintro %locs3 %⟨hsorted3, hperm3⟩
    iapply (step_live_load_noSafe hwide env TermPost tid (callers ++ [caller_fr]) func locs3 (.BackToCaller (some nb) ub caller_ret_ptr) up t5 a1 p1 allocTy allocVal Size.ZERO Align.ONE b1 _ [(t3, pt3), (ret, ret_ptr), (a0, p0), (a1, p1)]) <;> (first | exact hbb1 | rfl | exact hft5 | exact hfa1 | exact hlay_al | exact hsz_z | exact hwf_a1 | exact hno_al | exact hsorted3 | exact hperm3 | (intro _ hm; simp [hdist.2.2.2.2.2.2.2.1, hdist.2.2.2.2.2.2.2.2.1, hdist.2.2.2.2.2.2.2.2.2.1, hdist.2.2.2.2.2.2.2.2.2.2.1] at hm) | (simp; done) | skip)
    isplitl [Hp1]; { iexact Hp1 }; iintro %pt5 %id5 %locs4 %⟨hprov5, hsorted4, hperm4⟩ Htok5 Hpt5 Hp1
    iapply (step_live_load_noSafe hwide env TermPost tid (callers ++ [caller_fr]) func locs4 (.BackToCaller (some nb) ub caller_ret_ptr) up ptrTmp t3 pt3 boxRawTy (.Tuple [.Ptr ptr, .Tuple []]) (Target.ptrSize T) (Target.ptrAlign T) b1 _ [(t5, pt5), (t3, pt3), (ret, ret_ptr), (a0, p0), (a1, p1)]) <;>
      (first | exact hbb1 | rfl | exact hfpt | exact hft3 | exact hlay_br | exact hsz_p | exact hwf_t3 | exact hno_br | exact hsorted4 | exact hperm4 | (intro _ hm; simp [hdist.2.2.2.2.2.2.2.2.2.2.2.1, hdist.2.2.2.2.2.2.2.2.2.2.2.2.1, hdist.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hdist.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hdist.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1] at hm) | (simp; done) | skip)
    isplitl [Hpt3]; { iexact Hpt3 }; iintro %ptP %idP %locs5 %⟨hprovP, hsorted5, hperm5⟩ HtokP HptP Hpt3
    iapply (step_live_load_noSafe hwide env TermPost tid (callers ++ [caller_fr]) func locs5 (.BackToCaller (some nb) ub caller_ret_ptr) up extraTmp t5 pt5 allocTy allocVal Size.ZERO Align.ONE b1 _ [(ptrTmp, ptP), (t5, pt5), (t3, pt3), (ret, ret_ptr), (a0, p0), (a1, p1)]) <;>
      (first | exact hbb1 | rfl | exact hfex | exact hft5 | exact hlay_al | exact hsz_z | exact hwf_a1 | exact hno_al | exact hsorted5 | exact hperm5 | (intro _ hm; simp [hdist.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hdist.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hdist.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hdist.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hdist.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hdist.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2] at hm) | (simp; done) | skip)
    isplitl [Hpt5]; { iexact Hpt5 }; iintro %ptE %idE %locs6 %⟨hprovE, hsorted6, hperm6⟩ HtokE HptE Hpt5; icases hvalid $$ HD with #Hpv_box
    iapply (live_wp_assign_transmute_boxRaw_to_box_uninit hwide env TermPost _ _ _ _ up _ ret ptrTmp boxRawTy boxTy pdTy hdLay off1 (Target.ptrSize T) (Target.ptrAlign T) (Target.ptrAlign T) pointee ret_ptr ptP (.own 1) ptr (.Tuple []) D_box hbr hbox hmk) <;> (first | exact hbb1 | rfl | exact hfret | exact sm_get_of_perm_sorted hsorted6 hperm6 (by simp) | exact hfpt | exact hwf_r | exact hwf_t3 | exact hwf_nn | exact hlay_br | exact nonNullTy_layout?_none T | exact hno_pd | exact henc_pd | exact hoff1 | exact hd_box tid | skip)
    inext; isplitl [Hun_ret]; { iexact Hun_ret }; isplitl [HptP]; { iexact HptP }; isplitr; { iexact Hpv_box }; isplitl [HD]; { iexact HD }; iintro Hpret HptP HD; dsimp only
    have hperm6' : locs6.entries.Perm [(ptrTmp, ptP), (extraTmp, ptE), (t5, pt5), (t3, pt3), (ret, ret_ptr), (a0, p0), (a1, p1)] :=
      hperm6.trans (List.Perm.swap _ _ _)
    iapply (step_dead_pts env TermPost tid (callers ++ [caller_fr]) func locs6 (.BackToCaller (some nb) ub caller_ret_ptr) up ptrTmp ptP boxRawTy (.Tuple [.Ptr ptr, .Tuple []]) idP (Target.ptrSize T) (Target.ptrAlign T) b1 _ [(extraTmp, ptE), (t5, pt5), (t3, pt3), (ret, ret_ptr), (a0, p0), (a1, p1)]) <;> (first | exact hbb1 | rfl | exact hfpt | exact hlay_br | exact hprovP | exact hsorted6 | exact hperm6' | skip)
    isplitl [HtokP]; { iexact HtokP }; isplitl [HptP]; { iexact HptP }; iintro %locs7 %⟨hsorted7, hperm7⟩
    iapply (step_dead_pts env TermPost tid (callers ++ [caller_fr]) func locs7 (.BackToCaller (some nb) ub caller_ret_ptr) up extraTmp ptE allocTy allocVal idE Size.ZERO Align.ONE b1 _ [(t5, pt5), (t3, pt3), (ret, ret_ptr), (a0, p0), (a1, p1)]) <;> (first | exact hbb1 | rfl | exact hfex | exact hlay_al | exact hprovE | exact hsorted7 | exact hperm7 | skip)
    isplitl [HtokE]; { iexact HtokE }; isplitl [HptE]; { iexact HptE }; iintro %locs8 %⟨hsorted8, hperm8⟩
    iapply (live_wp_validate_local_ptr hwide env TermPost _ _ _ _ up _ ret false boxTy ret_ptr (.Ptr ptr) D_box) <;> (first | exact hbb1 | rfl | exact hfret | exact sm_get_of_perm_sorted hsorted8 hperm8 (by simp) | exact hwf_r | exact hd_box tid | skip)
    inext; isplitl [Hpret]; { iexact Hpret }; isplitl [HD]; { iexact HD }; iintro Hpret HD; dsimp only
    iapply (step_dead_pts env TermPost tid (callers ++ [caller_fr]) func locs8 (.BackToCaller (some nb) ub caller_ret_ptr) up t5 pt5 allocTy allocVal id5 Size.ZERO Align.ONE b1 _ [(t3, pt3), (ret, ret_ptr), (a0, p0), (a1, p1)]) <;> (first | exact hbb1 | rfl | exact hft5 | exact hlay_al | exact hprov5 | exact hsorted8 | exact hperm8 | skip)
    isplitl [Htok5]; { iexact Htok5 }; isplitl [Hpt5]; { iexact Hpt5 }; iintro %locs9 %⟨hsorted9, hperm9⟩
    iapply (step_dead_pts env TermPost tid (callers ++ [caller_fr]) func locs9 (.BackToCaller (some nb) ub caller_ret_ptr) up t3 pt3 boxRawTy (.Tuple [.Ptr ptr, .Tuple []]) id3 (Target.ptrSize T) (Target.ptrAlign T) b1 _ [(ret, ret_ptr), (a0, p0), (a1, p1)]) <;> (first | exact hbb1 | rfl | exact hft3 | exact hlay_br | exact hprov3 | exact hsorted9 | exact hperm9 | skip)
    isplitl [Htok3]; { iexact Htok3 }; isplitl [Hpt3]; { iexact Hpt3 }; iintro %locs10 %⟨hsorted10, hperm10⟩
    iapply (live_wp_return_fn_ptr_live hwide env TermPost tid _ caller_fr _ callers up _ nb ub caller_ret_ptr ret_ptr boxTy (.Ptr ptr) id_ret (Target.ptrSize T) (Target.ptrAlign T) [(a0, p0), (a1, p1)] D_box _) <;> (first | exact hbb1 | rfl | (rw [hret]; exact hfret) | (rw [hret]; exact sm_get_of_perm_sorted hsorted10 hperm10 (by simp)) | (rw [hret]; exact hperm10) | exact hprov_ret | exact hlay_box | exact hwf_r | exact hd_box tid | skip)
    isplitl [HD]; { iexact HD }; isplitl [Htok_ret]; { iexact Htok_ret }; isplitl [Hpret]; { iexact Hpret }; isplitl [HdstU]; { iexact HdstU }; isplitl [Hcont]; { iexact Hcont }; isplitl [Htok0 Hp0 Htok1 Hp1]
    · simp only [listSep]; isplitl [Htok0 Hp0]; { iapply (live_local_slot_res_of_pts env func a0 p0 id0 (Target.ptrSize T) (Target.ptrAlign T) (.Ptr ptr) (.Ptr (.Raw .None)) hfa0 (rawPtrTy_layout?_none T) hprov0); iframe Htok0 Hp0 }; isplitl [Htok1 Hp1]; { iapply (live_local_slot_res_of_pts env func a1 p1 id1 Size.ZERO Align.ONE allocVal allocTy hfa1 hlay_al hprov1); iframe Htok1 Hp1 }; iempintro
    · iintro HD; isplitr; { ipureintro; rfl }; iexact HD

/-- `Box::from_raw` (`arc mono #19`): builds `Box<T>` from `*mut T` via `Box::from_raw_in`. -/
theorem live_fn_spec_box_from_raw {T : Type} [Target T] {hlc : HasLC} {GF : BundledGFunctors} [InvGS_gen hlc GF] [BasicMemGS T GF] [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF]
    (hwide : Target.WidePtrWf T) (env : GlobalEnv (BasicMem T)) (TermPost : TerminationInfo → IProp GF) (func fromInFn : Function) (fromInName : FnName) (ret a0 t2 t3 c0 c1 : LocalName) (b0 b1 b2 b3 : BbName) (boxTy allocTy : Ty) (allocHead : TupleHeadLayout) (pointee : PointeeInfo) (b3_stmts : List Statement) (ptr : Pointer (BasicProvenance Unit)) (D_box : IProp GF)
    (hbox : boxTy = .Ptr (.Box pointee)) (hmk : pointee.layout.metaKind = .None) (hal : allocTy = .Tuple [] allocHead none) (hlay_al : allocTy.layout? T = some (.Sized Size.ZERO Align.ONE)) (hwf : func.Wf T env.prog) (hargs : func.args = [a0]) (hret : func.ret = ret) (hstart : func.start = b0) (hdist : t2 ≠ ret ∧ t2 ≠ a0 ∧ t3 ≠ ret ∧ t3 ≠ a0 ∧ t3 ≠ t2) (hfret : func.locals.get ret = some boxTy) (hfa0 : func.locals.get a0 = some (.Ptr (.Raw .None))) (hft2 : func.locals.get t2 = some (.Ptr (.Raw .None))) (hft3 : func.locals.get t3 = some allocTy)
    (hbb0 : func.blocks.get b0 = some ⟨[.Validate (.Local a0) true, .StorageLive t2, .Assign (.Local t2) (.Load (.Local a0)), .StorageLive t3, .Assign (.Local t3) (.Tuple [] allocTy)],
      .Call (.Constant (.FnPointer fromInName) (.Ptr .FnPtr)) func.calling_convention [.InPlace (.Local t2), .InPlace (.Local t3)] (.Local ret) (some b3) (some b2), .Regular⟩)
    (hbb3 : func.blocks.get b3 = some ⟨b3_stmts, .Goto b1, .Regular⟩) (hb3 : b3_stmts = [] ∨ b3_stmts = [.Validate (.Local ret) false]) (hbb1 : func.blocks.get b1 = some ⟨[.StorageDead t3, .StorageDead t2], .Return, .Regular⟩) (fiPtr : ThinPointer (BasicProvenance Unit)) (hPtr : env.fn_ptrs.get fromInName = some fiPtr) (hFrom : (env.fnFromPtr (.Ptr (fiPtr.widen none))).run = .ret (.ok fromInFn)) (hCWf : Function.Wf T fromInFn env.prog) (hCLoc : fromInFn.localsValidSize T = true) (hCConv : func.calling_convention = fromInFn.calling_convention) (hCRet : fromInFn.locals.get fromInFn.ret = some boxTy)
    (hCArgs : fromInFn.args = [c0, c1]) (hCA0 : fromInFn.locals.get c0 = some (.Ptr (.Raw .None))) (hCA1 : fromInFn.locals.get c1 = some allocTy) (hcompat_al : checkAbiCompatibility allocTy allocTy = .ret true) (hd_box : ∀ tid, D_box ⊢ WPi embedLangStep tid (ExceptT.run (env.checkValueDerefLang (.Ptr ptr) boxTy)) @> langH T (threadWP env TermPost) NoErrPost; ⊤{{ _u, D_box }}) :
    live_fn_spec env TermPost fromInFn
        (fun args => iprop(⌜args = [(.Ptr ptr, .Ptr (.Raw .None)), (.Tuple [], allocTy)] ∧ SpecInt.inBounds ptr.thin_pointer.addr .Unsigned (Target.ptrSize T) = true ∧ ptr.thin_pointer.addr ≠ 0⌝ ∗ D_box))
        (fun rv => iprop(⌜rv = .Ptr ptr⌝ ∗ D_box)) ⊢
      live_fn_spec env TermPost func
        (fun args => iprop(⌜args = [(.Ptr ptr, .Ptr (.Raw .None))] ∧ SpecInt.inBounds ptr.thin_pointer.addr .Unsigned (Target.ptrSize T) = true ∧ ptr.thin_pointer.addr ≠ 0⌝ ∗ D_box))
        (fun ret_val => iprop(⌜ret_val = .Ptr ptr⌝ ∗ D_box)) := by
  have hwf_a0 := (Function.wf_locals_get hwf hfa0).1; have hwf_r := (Function.wf_locals_get hwf hfret).1; have hwf_t3 := (Function.wf_locals_get hwf hft3).1; have hsz_p := ty_wf_layout_sized_validSize T env.prog (.Ptr (.Raw .None)) _ _ hwf_a0 (rawPtrTy_layout?_none T); have hsz_z := ty_wf_layout_sized_validSize T env.prog allocTy _ _ hwf_t3 hlay_al
  have hlay_box : boxTy.layout? T = some (.Sized (Target.ptrSize T) (Target.ptrAlign T)) := by subst hbox; unfold Ty.layout?; rw [PtrType.metaKind, hmk]; rfl
  have hno_raw : (Ty.Ptr (.Raw .None)).hasNoSafePtrs = true := by simp [Ty.hasNoSafePtrs, PtrType.safePointee]
  have hno_al : allocTy.hasNoSafePtrs = true := by subst hal; simp [Ty.hasNoSafePtrs, Ty.hasNoSafePtrsFields]
  iapply (enter_1arg_fn_spec_ctx env TermPost func ret a0 b0 (.Ptr (.Raw .None)) boxTy (Target.ptrSize T) (Target.ptrSize T) (Target.ptrAlign T) (Target.ptrAlign T)
    (.Ptr ptr) _ _ (live_fn_spec env TermPost fromInFn _ _) iprop(⌜SpecInt.inBounds ptr.thin_pointer.addr .Unsigned (Target.ptrSize T) = true ∧ ptr.thin_pointer.addr ≠ 0⌝ ∗ D_box)
    hargs hret hstart hfret hfa0 (rawPtrTy_layout?_none T) hlay_box (fun _ => by iintro ⟨%⟨h0, h1, h2⟩, HD⟩; subst h0; isplitr; { ipureintro; rfl }; isplitr; { ipureintro; exact ⟨h1, h2⟩ }; iexact HD))
  · intro tid callers caller_fr nb ub caller_ret_ptr up fr_locals ret_ptr p0 id_ret id0 hprov_ret hprov0 hsorted hperm0; iintro ⟨#Hcal, ⟨%⟨haddr, hnz⟩, HD⟩, Htok_ret, Hun_ret, Htok0, Hp0, HdstU, Hcont⟩
    iapply (live_wp_validate_local_noSafePtrs hwide env TermPost _ _ _ _ up _ a0 true (.Ptr (.Raw .None)) p0 _) <;> (first | exact hbb0 | rfl | exact hfa0 | exact sm_get_of_perm_sorted hsorted hperm0 (by simp) | exact hwf_a0 | exact hno_raw | skip)
    inext; isplitl [Hp0]; { iexact Hp0 }; iintro Hp0
    iapply (step_live_load_noSafe hwide env TermPost tid (callers ++ [caller_fr]) func fr_locals (.BackToCaller (some nb) ub caller_ret_ptr) up t2 a0 p0 (.Ptr (.Raw .None)) (.Ptr ptr) (Target.ptrSize T) (Target.ptrAlign T) b0 _ [(ret, ret_ptr), (a0, p0)]) <;> (first | exact hbb0 | rfl | exact hft2 | exact hfa0 | exact rawPtrTy_layout?_none T | exact hsz_p | exact hwf_a0 | exact hno_raw | exact hsorted | exact hperm0 | (intro _ hm; simp [hdist.1, hdist.2.1] at hm) | (simp; done) | skip)
    isplitl [Hp0]; { iexact Hp0 }; iintro %pt2 %id2 %locs1 %⟨hprov2, hsorted1, hperm1⟩ Htok2 Hpt2 Hp0
    iapply (step_storageLive_perm env TermPost _ _ _ _ up _ t3 allocTy Size.ZERO Align.ONE [(t2, pt2), (ret, ret_ptr), (a0, p0)]) <;> (first | exact hbb0 | rfl | exact hft3 | exact hlay_al | exact hsz_z | exact hsorted1 | exact hperm1 | (intro _ hm; simp [hdist.2.2.1, hdist.2.2.2.1, hdist.2.2.2.2] at hm) | skip)
    inext; iintro %pt3 %id3 %locs2 %⟨hprov3, _, _, _⟩ %⟨hsorted2, hperm2⟩ Htok3 Hun3; dsimp only
    iapply (live_wp_assign_unit_tuple_local_uninit hwide env TermPost _ _ _ _ up _ t3 allocTy allocHead pt3 hal) <;> (first | exact hbb0 | rfl | exact hft3 | exact sm_get_of_perm_sorted hsorted2 hperm2 (by simp) | exact hwf_t3 | skip)
    inext; isplitl [Hun3]; { iexact Hun3 }; iintro Hpt3; dsimp only; rw [show (0 + 1 + 1 + 1 + 1 + 1 : Int) = 5 from rfl]
    have hcomp_box : checkAbiCompatibility boxTy boxTy = .ret true := by subst hbox; rw [checkAbiCompatibility.eq_def]; simp [PtrType.metaKind, hmk]; rfl
    have hcomp_raw : checkAbiCompatibility (.Ptr (.Raw .None)) (.Ptr (.Raw .None)) = .ret true := by rw [checkAbiCompatibility.eq_def]; rfl
    have hd_emp : iprop(emp) ⊢ WPi embedLangStep tid (ExceptT.run (env.checkValueDerefLang (.Ptr ptr) (.Ptr (.Raw .None)))) @> langH T (threadWP env TermPost) NoErrPost; ⊤{{ _u, iprop(emp) }} := by unfold GlobalEnv.checkValueDerefLang; exact iwp_checkPtrDerefLang_nonSafe (threadWP env TermPost) NoErrPost tid (Ms := ⊤) env ptr (.Raw .None) rfl
    have hd_emp1 : iprop(emp) ⊢ WPi embedLangStep tid (ExceptT.run (env.checkValueDerefLang (.Tuple []) allocTy)) @> langH T (threadWP env TermPost) NoErrPost; ⊤{{ _u, iprop(emp) }} := by
      subst hal; iintro H; simp only [GlobalEnv.checkValueDerefLang, GlobalEnv.checkTupleFieldsDerefLang, Pure.pure, ExceptT.pure, ExceptT.mk, ExceptT.run]; rw [show (ITree.pure (Except.ok ()) : _) = ITree.ret (Except.ok ()) from rfl, embedLangStep_ret_ok]; iapply wpi_pure; iexact H
    have hd_dst_box : ∀ rv, iprop(⌜rv = .Ptr ptr⌝ ∗ D_box) ∗ iprop(emp) ⊢ WPi embedLangStep tid (ExceptT.run (env.checkValueDerefLang rv boxTy)) @> langH T (threadWP env TermPost) NoErrPost; ⊤{{ _u, iprop(⌜rv = .Ptr ptr⌝ ∗ D_box) ∗ iprop(emp) }} := by
      intro rv; iintro ⟨⟨%hrv, Hdb⟩, _⟩; subst hrv; ihave Hw := (hd_box tid) $$ Hdb; iapply IrisITree.wpi_wand $$ Hw; iintro %r Hdb'; isplitl [Hdb']; { isplitr; { ipureintro; rfl }; iexact Hdb' }; iempintro
    iapply (step_call_2arg_ctx hwide env TermPost tid caller_fr func callers up locs2 caller_ret_ptr pt2 pt3 ret_ptr nb ub b0 5 fromInFn fromInName fiPtr t2 t3 ret c0 c1 b3 b1 b2 b3_stmts
      (.Ptr (.Raw .None)) allocTy boxTy (.Ptr (.Raw .None)) allocTy (.Ptr ptr) (.Tuple [])
      (fun args => iprop(⌜args = [(.Ptr ptr, .Ptr (.Raw .None)), (.Tuple [], allocTy)] ∧ SpecInt.inBounds ptr.thin_pointer.addr .Unsigned (Target.ptrSize T) = true ∧ ptr.thin_pointer.addr ≠ 0⌝ ∗ D_box))
      (fun rv => iprop(⌜rv = .Ptr ptr⌝ ∗ D_box)) iprop(emp) iprop(emp) iprop(emp)) <;>
      (first | exact hbb0 | rfl | exact hft2 | exact hft3 | exact hfret | exact sm_get_of_perm_sorted hsorted2 hperm2 (by simp) | exact hwf_a0 | exact hwf_t3 | exact hwf_r | exact hPtr | exact hFrom | exact hCWf | exact hCLoc | exact hCConv | exact hCRet | exact hCArgs | exact hCA0 | exact hCA1 | exact hcomp_box | exact hcomp_raw | exact hcompat_al | exact hd_emp | exact hd_emp1 | exact hd_dst_box | exact hbb3 | exact hb3 | skip)
    inext; isplitl [Hun_ret]; { iexact Hun_ret }; isplitl [Hpt2]; { iexact Hpt2 }; isplitl [Hpt3]; { iexact Hpt3 }; isplitr; { iempintro }; isplitr; { iempintro }; isplitr; { iempintro }; isplitl [HD]; { isplitr; { ipureintro; exact ⟨rfl, haddr, hnz⟩ }; iexact HD }; isplitr; { iexact Hcal }; iintro %rv ⟨%hrv, HD'⟩ _ _ _ Hun2 Hun3 Hpret; subst hrv
    iapply (step_dead_uninit env TermPost tid (callers ++ [caller_fr]) func locs2 (.BackToCaller (some nb) ub caller_ret_ptr) up t3 pt3 allocTy id3 Size.ZERO Align.ONE b1 _ [(t2, pt2), (ret, ret_ptr), (a0, p0)]) <;> (first | exact hbb1 | rfl | exact hft3 | exact hlay_al | exact hprov3 | exact hsorted2 | exact hperm2 | skip)
    isplitl [Htok3]; { iexact Htok3 }; isplitl [Hun3]; { iexact Hun3 }; iintro %locs3 %⟨hsorted3, hperm3⟩
    iapply (step_dead_uninit env TermPost tid (callers ++ [caller_fr]) func locs3 (.BackToCaller (some nb) ub caller_ret_ptr) up t2 pt2 (.Ptr (.Raw .None)) id2 (Target.ptrSize T) (Target.ptrAlign T) b1 _ [(ret, ret_ptr), (a0, p0)]) <;> (first | exact hbb1 | rfl | exact hft2 | exact rawPtrTy_layout?_none T | exact hprov2 | exact hsorted3 | exact hperm3 | skip)
    isplitl [Htok2]; { iexact Htok2 }; isplitl [Hun2]; { iexact Hun2 }; iintro %locs4 %⟨hsorted4, hperm4⟩
    iapply (live_wp_return_fn_ptr_live hwide env TermPost tid _ caller_fr _ callers up _ nb ub caller_ret_ptr ret_ptr boxTy (.Ptr ptr) id_ret (Target.ptrSize T) (Target.ptrAlign T) [(a0, p0)] D_box _) <;> (first | exact hbb1 | rfl | (rw [hret]; exact hfret) | (rw [hret]; exact sm_get_of_perm_sorted hsorted4 hperm4 (by simp)) | (rw [hret]; exact hperm4) | exact hprov_ret | exact hlay_box | exact hwf_r | exact hd_box tid | skip)
    isplitl [HD']; { iexact HD' }; isplitl [Htok_ret]; { iexact Htok_ret }; isplitl [Hpret]; { iexact Hpret }; isplitl [HdstU]; { iexact HdstU }; isplitl [Hcont]; { iexact Hcont }; isplitl [Htok0 Hp0]
    · simp only [listSep]; isplitl [Htok0 Hp0]; { iapply (live_local_slot_res_of_pts env func a0 p0 id0 (Target.ptrSize T) (Target.ptrAlign T) (.Ptr ptr) (.Ptr (.Raw .None)) hfa0 (rawPtrTy_layout?_none T) hprov0); iframe Htok0 Hp0 }; iempintro
    · iintro HD; isplitr; { ipureintro; rfl }; iexact HD

private theorem step_call_1arg_pre_ctx {T : Type} [Target T] {hlc : HasLC} {GF : BundledGFunctors} [InvGS_gen hlc GF] [BasicMemGS T GF] [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF]
    (hwide : Target.WidePtrWf T) (env : GlobalEnv (BasicMem T)) (TermPost : TerminationInfo → IProp GF) (tid : ThreadId) (caller_fr : StackFrame (BasicMem T)) (func : Function) (callers : SpecList (StackFrame (BasicMem T))) (up : SpecList (ThinPointer (BasicProvenance Unit))) (locs : SpecMap LocalName (ThinPointer (BasicProvenance Unit))) (caller_ret_ptr parg pdst : ThinPointer (BasicProvenance Unit))
    (nb : BbName) (ub : Option BbName) (b_cur : BbName) (next_stmt : Int) (calleeFn : Function) (calleeName : FnName) (calleePtr : ThinPointer (BasicProvenance Unit)) (argLoc dstLoc c0 : LocalName) (ba b_next : BbName) (bu : Option BbName) (ba_stmts : List Statement) (argTy dstTy c0Ty : Ty) (argVal : MrValue) (Pre : SpecList (MrValue × Ty) → IProp GF) (Post : MrValue → IProp GF) (D_dst : IProp GF) (blk : BasicBlock) (hbb : func.blocks.get b_cur = some blk) (hlen_stmts : (next_stmt == blk.statements.len) = true)
    (hterm : blk.terminator = .Call (.Constant (.FnPointer calleeName) (.Ptr .FnPtr)) func.calling_convention [.InPlace (.Local argLoc)] (.Local dstLoc) (some ba) bu) (hfarg : func.locals.get argLoc = some argTy) (hfdst : func.locals.get dstLoc = some dstTy) (hgarg : locs.get argLoc = some parg) (hgdst : locs.get dstLoc = some pdst) (hwf_arg : argTy.Wf T env.prog) (hwf_dst : dstTy.Wf T env.prog) (hCPtr : env.fn_ptrs.get calleeName = some calleePtr) (hCFrom : (env.fnFromPtr (.Ptr (calleePtr.widen none))).run = .ret (.ok calleeFn))
    (hCWf : Function.Wf T calleeFn env.prog) (hCLoc : calleeFn.localsValidSize T = true) (hCConv : func.calling_convention = calleeFn.calling_convention) (hCRet : calleeFn.locals.get calleeFn.ret = some dstTy) (hCArgs : calleeFn.args = [c0]) (hCA0 : calleeFn.locals.get c0 = some c0Ty) (hcompat_r : checkAbiCompatibility dstTy dstTy = .ret true) (hcompat_a : checkAbiCompatibility argTy c0Ty = .ret true)
    (hd_pre : Pre [(argVal, argTy)] ⊢ WPi embedLangStep tid (ExceptT.run (env.checkValueDerefLang argVal argTy)) @> langH T (threadWP env TermPost) NoErrPost; ⊤{{ _u, Pre [(argVal, argTy)] }}) (hd_dst : ∀ rv, Post rv ∗ D_dst ⊢ WPi embedLangStep tid (ExceptT.run (env.checkValueDerefLang rv dstTy)) @> langH T (threadWP env TermPost) NoErrPost; ⊤{{ _u, Post rv ∗ D_dst }}) (hbb_a : func.blocks.get ba = some ⟨ba_stmts, .Goto b_next, .Regular⟩) (hba : ba_stmts = [] ∨ ba_stmts = [.Validate (.Local dstLoc) false]) :
    ▷ (live_place_pts_uninit T env { ptr := pdst.widen none, aligned := true } (.own 1) dstTy ∗ live_place_pts T env { ptr := parg.widen none, aligned := true } (.own 1) argVal argTy ∗
        D_dst ∗ Pre [(argVal, argTy)] ∗ live_fn_spec env TermPost calleeFn Pre Post ∗
        (∀ ret_val, Post ret_val -∗ D_dst -∗ live_place_pts_uninit T env { ptr := parg.widen none, aligned := true } (.own 1) argTy -∗
          live_place_pts T env { ptr := pdst.widen none, aligned := true } (.own 1) ret_val dstTy -∗
          cfg_region_wp env TermPost tid (fun _ _ => iprop(False)) { stack := (callers ++ [caller_fr]) ++ [⟨func, locs, StackPopAction.BackToCaller (some nb) ub caller_ret_ptr, b_next, 0, ()⟩], state := .Enabled, unwind_payloads := up })) ⊢
      cfg_region_wp env TermPost tid (fun _ _ => iprop(False)) { stack := (callers ++ [caller_fr]) ++ [⟨func, locs, StackPopAction.BackToCaller (some nb) ub caller_ret_ptr, b_cur, next_stmt, ()⟩], state := .Enabled, unwind_payloads := up } := by
  iintro ⟨Hund, Hparg, Hdd, Hpre, #Hcal, Hcont⟩
  iapply (live_wp_call_frame hwide env TermPost tid (fun _ _ => iprop(False)) (callers ++ [caller_fr]) _ up blk calleeName (.Ptr .FnPtr) func.calling_convention [.InPlace (.Local argLoc)] dstLoc ba bu calleeFn calleePtr pdst
    dstTy dstTy Pre Post (Pargs := iprop(live_place_pts T env { ptr := parg.widen none, aligned := true } (.own 1) argVal argTy ∗ Pre [(argVal, argTy)]))
    (Qargs := iprop(live_place_pts_uninit T env { ptr := parg.widen none, aligned := true } (.own 1) argTy)) (evalArgs := [(argVal, argTy)])) <;>
    (first | exact hbb | exact hlen_stmts | exact hterm | exact hfdst | exact hgdst | exact hCPtr | exact hCFrom | exact hCWf | exact hCLoc | exact hCConv | exact hCRet | rfl | exact hcompat_r | skip)
  · iintro ⟨Hparg, Hpre⟩
    iapply (evalArgsWP_inPlace_local_ptr env TermPost _ argLoc [] _ _ up argTy parg argVal (Pre [(argVal, argTy)])) <;> (first | exact hfarg | exact hgarg | exact hwf_arg | exact hd_pre | skip)
    isplitl [Hparg]; { iexact Hparg }; isplitl [Hpre]; { iexact Hpre }; iintro Hunarg' #Hv' Hpre'; iapply evalArgsWP_nil; isplitr; { ipureintro; exact ⟨rfl, rfl⟩ }; isplitr; { simp [listSep]; isplitr; { iexact Hv' }; iempintro }; isplitl [Hpre']; { iexact Hpre' }; iexact Hunarg'
  · simp [hCArgs]
  · intro loc cval cty hm; simp only [hCArgs, List.zip_cons_cons, List.zip_nil_left, List.mem_cons, List.not_mem_nil, _root_.or_false] at hm; rcases hm with ⟨rfl, rfl, rfl⟩; exact ⟨c0Ty, hCA0, hcompat_a, hwf_arg⟩
  inext; isplitl [Hund]; { iexact Hund }; isplitl [Hparg Hpre]; { iframe Hparg Hpre }; isplitr; { iexact Hcal }; iintro %rv Hunarg' Hpost Hpdst
  rcases hba with rfl | rfl
  · iapply live_wp_goto <;> (first | exact hbb_a | rfl | skip); inext; dsimp only [StackFrame.jumpToBlock]; iapply Hcont $$ Hpost Hdd Hunarg' Hpdst
  · iapply (live_wp_validate_local_ptr hwide env TermPost _ _ _ _ up _ dstLoc false dstTy pdst rv iprop(Post rv ∗ D_dst)) <;> (first | exact hbb_a | rfl | exact hfdst | exact hgdst | exact hwf_dst | exact hd_dst rv | skip)
    inext; isplitl [Hpdst]; { iexact Hpdst }; isplitl [Hpost Hdd]; { iframe Hpost Hdd }; iintro Hpdst ⟨Hpost', Hdd'⟩; iapply live_wp_goto <;> (first | exact hbb_a | rfl | skip); inext; dsimp only [StackFrame.jumpToBlock]; iapply Hcont $$ Hpost' Hdd' Hunarg' Hpdst

private theorem step_box_into_raw_b3 {T : Type} [Target T] {hlc : HasLC} {GF : BundledGFunctors} [InvGS_gen hlc GF] [BasicMemGS T GF] [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF]
    (hwide : Target.WidePtrWf T) (env : GlobalEnv (BasicMem T)) (TermPost : TerminationInfo → IProp GF) (tid : ThreadId) (caller_fr : StackFrame (BasicMem T)) (func : Function) (callers : SpecList (StackFrame (BasicMem T))) (up : SpecList (ThinPointer (BasicProvenance Unit))) (locs9 : SpecMap LocalName (ThinPointer (BasicProvenance Unit))) (caller_ret_ptr ret_ptr p0 pt2 pt4 pt5 pt6 pt7 pt8 pt9 : ThinPointer (BasicProvenance Unit))
    (id_ret id0 id2 id4 id5 id6 id7 id8 id9 : AllocId) (nb : BbName) (ub : Option BbName) (ret a0 t2 t4 t5 t6 t7 t8 t9 : LocalName) (b3 : BbName) (boxTy mdTy pt_ty : Ty) (boxPointee mdPointee pointee : PointeeInfo) (ptr : Pointer (BasicProvenance Unit)) (ptVal : MrValue) (pt_sz : Size) (pt_al : Align) (hal2 : (Target.ptrAlign T).isAligned pt2.addr = true) (hbox : boxTy = .Ptr (.Box pointee)) (hmk : pointee.layout.metaKind = .None) (hbx_lay : boxPointee.layout = .Sized (Target.ptrSize T) (Target.ptrAlign T)) (hlay_box : boxTy.layout? T = some (.Sized (Target.ptrSize T) (Target.ptrAlign T))) (hlay_md : mdTy.layout? T = some (.Sized (Target.ptrSize T) (Target.ptrAlign T)))
    (hlay_ref_pt : (mutRefTy pointee).layout? T = some (.Sized (Target.ptrSize T) (Target.ptrAlign T))) (hlay_ref_bx : (mutRefTy boxPointee).layout? T = some (.Sized (Target.ptrSize T) (Target.ptrAlign T))) (hlay_ref_md : (mutRefTy mdPointee).layout? T = some (.Sized (Target.ptrSize T) (Target.ptrAlign T))) (hmeta : ptr.metadata = none)
    (hsz_pt : env.computeSize pointee.layout ptr.metadata = .ret pt_sz) (hal_pt : env.computeAlign pointee.layout ptr.metadata = .ret pt_al) (hlay_pt : pt_ty.layout? T = some (.Sized pt_sz pt_al)) (haligned_pt : pt_al.isAligned ptr.thin_pointer.addr = true) (hret : func.ret = ret) (hfret : func.locals.get ret = some (.Ptr (.Raw .None))) (hfa0 : func.locals.get a0 = some boxTy) (hft2 : func.locals.get t2 = some mdTy)
    (hft4 : func.locals.get t4 = some (.Ptr (.Raw .None))) (hft5 : func.locals.get t5 = some (mutRefTy pointee)) (hft6 : func.locals.get t6 = some (mutRefTy boxPointee)) (hft7 : func.locals.get t7 = some (mutRefTy mdPointee)) (hft8 : func.locals.get t8 = some boxTy) (hft9 : func.locals.get t9 = some (.Ptr (.Raw .None))) (hwf_a0 : boxTy.Wf T env.prog) (hwf_r : (Ty.Ptr (.Raw .None)).Wf T env.prog) (hwf_t5 : (mutRefTy pointee).Wf T env.prog) (hwf_t6 : (mutRefTy boxPointee).Wf T env.prog) (hprov_ret : ret_ptr.provenance = some (id_ret, ())) (hprov0 : p0.provenance = some (id0, ())) (hprov2 : pt2.provenance = some (id2, ())) (hprov4 : pt4.provenance = some (id4, ()))
    (hprov5 : pt5.provenance = some (id5, ())) (hprov6 : pt6.provenance = some (id6, ())) (hprov7 : pt7.provenance = some (id7, ())) (hprov8 : pt8.provenance = some (id8, ())) (hprov9 : pt9.provenance = some (id9, ())) (hsorted9 : specMapSorted locs9) (hperm9 : List.Perm locs9.entries [(t7, pt7), (t6, pt6), (t5, pt5), (t4, pt4), (t2, pt2), (t9, pt9), (t8, pt8), (ret, ret_ptr), (a0, p0)])
    (hbb3 : func.blocks.get b3 = some ⟨[.StorageDead t7, .Assign (.Local t8) (.Load (.Deref (.Load (.Local t6)) boxTy)),
       .Assign (.Local t9) (.UnOp (.Cast (.Transmute (.Ptr (.Raw .None)))) (.Load (.Local t8))),
       .Assign (.Local t5) (.AddrOf (.Deref (.Load (.Local t9)) pt_ty) (.Ref .Mutable pointee)),
       .Assign (.Local t4) (.AddrOf (.Deref (.Load (.Local t5)) pt_ty) (.Raw .None)),
       .Assign (.Local ret) (.Load (.Local t4)), .StorageDead t6, .StorageDead t5, .StorageDead t4, .StorageDead t2], .Return, .Regular⟩) :
    let ptPlace : MrPlace := { ptr := ptr, aligned := true }; let p_t2 : MrPlace := { ptr := pt2.widen none, aligned := true };
    let Back2 : MrValue → IProp GF := fun w => iprop(live_place_pts T env p_t2 (.own 1) w mdTy ∗ live_place_inbounds T p_t2 (Target.ptrSize T));
    let Back1 : MrValue → IProp GF := fun w => liveMutRefD T env mdTy (Target.ptrSize T) p_t2 (.Tuple [w]) Back2;
    let D_pt : IProp GF := iprop(live_place_pts T env ptPlace (.own 1) ptVal pt_ty ∗ live_place_inbounds T ptPlace pt_sz);
    ptr_valid T env ptr (.Ref .Mutable pointee) ∗ ptr_valid T env ptr (.Raw .None) ∗
      stackSlotTok T id_ret .Stack ret_ptr.addr (Target.ptrSize T) (Target.ptrAlign T) ∗ live_place_pts_uninit T env { ptr := ret_ptr.widen none, aligned := true } (.own 1) (.Ptr (.Raw .None)) ∗
      stackSlotTok T id9 .Stack pt9.addr (Target.ptrSize T) (Target.ptrAlign T) ∗ live_place_pts_uninit T env { ptr := pt9.widen none, aligned := true } (.own 1) (.Ptr (.Raw .None)) ∗
      stackSlotTok T id8 .Stack pt8.addr (Target.ptrSize T) (Target.ptrAlign T) ∗ live_place_pts_uninit T env { ptr := pt8.widen none, aligned := true } (.own 1) boxTy ∗
      stackSlotTok T id7 .Stack pt7.addr (Target.ptrSize T) (Target.ptrAlign T) ∗ live_place_pts_uninit T env { ptr := pt7.widen none, aligned := true } (.own 1) (mutRefTy mdPointee) ∗
      stackSlotTok T id6 .Stack pt6.addr (Target.ptrSize T) (Target.ptrAlign T) ∗ live_place_pts T env { ptr := pt6.widen none, aligned := true } (.own 1) (.Ptr p_t2.ptr) (mutRefTy boxPointee) ∗
      stackSlotTok T id5 .Stack pt5.addr (Target.ptrSize T) (Target.ptrAlign T) ∗ live_place_pts_uninit T env { ptr := pt5.widen none, aligned := true } (.own 1) (mutRefTy pointee) ∗
      stackSlotTok T id4 .Stack pt4.addr (Target.ptrSize T) (Target.ptrAlign T) ∗ live_place_pts_uninit T env { ptr := pt4.widen none, aligned := true } (.own 1) (.Ptr (.Raw .None)) ∗
      stackSlotTok T id2 .Stack pt2.addr (Target.ptrSize T) (Target.ptrAlign T) ∗ liveMutRefD T env boxTy (Target.ptrSize T) p_t2 (.Ptr ptr) Back1 ∗ D_pt ∗
      stackSlotTok T id0 .Stack p0.addr (Target.ptrSize T) (Target.ptrAlign T) ∗ live_place_pts T env { ptr := p0.widen none, aligned := true } (.own 1) (.Ptr ptr) boxTy ∗
      live_place_pts_uninit T env { ptr := caller_ret_ptr.widen none, aligned := true } (.own 1) (.Ptr (.Raw .None)) ∗
      (∀ rv caller_th', ⌜({ stack := callers ++ [caller_fr], state := .Enabled, unwind_payloads := up } : Thread (BasicMem T)).jumpToBlock nb = .ret caller_th'⌝ -∗
        iprop(⌜rv = .Ptr ptr⌝ ∗ D_pt) -∗ live_place_pts T env { ptr := caller_ret_ptr.widen none, aligned := true } (.own 1) rv (.Ptr (.Raw .None)) -∗ threadWP env TermPost tid caller_th') ⊢
      cfg_region_wp env TermPost tid (fun _ _ => iprop(False)) { stack := (callers ++ [caller_fr]) ++ [⟨func, locs9, StackPopAction.BackToCaller (some nb) ub caller_ret_ptr, b3, 0, ()⟩], state := .Enabled, unwind_payloads := up } := by
  intro ptPlace p_t2 Back2 Back1 D_pt; iintro ⟨#Hpv_mut, #Hpv_raw, Htok_ret, Hun_ret, Htok9, Hun9, Htok8, Hun8, Htok7, Hun7', Htok6, Hpt6, Htok5, Hun5, Htok4, Hun4, Htok2, Hh_box, Hpt, Htok0, Hp0, HdstU, Hcont⟩
  have hno_raw : (Ty.Ptr (.Raw .None)).hasNoSafePtrs = true := by simp [Ty.hasNoSafePtrs, PtrType.safePointee]
  have hd_box : D_pt ⊢ WPi embedLangStep tid (ExceptT.run (env.checkValueDerefLang (.Ptr ptr) boxTy)) @> langH T (threadWP env TermPost) NoErrPost; ⊤{{ _u, D_pt }} := by subst hbox; exact live_checkValueDeref_ptr_sized (threadWP env TermPost) NoErrPost tid env ptPlace (.own 1) ptVal pt_ty (.Box pointee) pointee pt_sz pt_al rfl hsz_pt hlay_pt
  iapply (step_dead_uninit env TermPost tid (callers ++ [caller_fr]) func locs9 (.BackToCaller (some nb) ub caller_ret_ptr) up t7 pt7 (mutRefTy mdPointee) id7 (Target.ptrSize T) (Target.ptrAlign T) b3 _ [(t6, pt6), (t5, pt5), (t4, pt4), (t2, pt2), (t9, pt9), (t8, pt8), (ret, ret_ptr), (a0, p0)]) <;> (first | exact hbb3 | rfl | exact hft7 | exact hlay_ref_md | exact hprov7 | exact hsorted9 | exact hperm9 | skip)
  isplitl [Htok7]; { iexact Htok7 }; isplitl [Hun7']; { iexact Hun7' }; iintro %locs10 %⟨hsorted10, hperm10⟩
  iapply (live_wp_assign_deref_handle_load_uninit_live hwide env TermPost _ _ _ _ up _ t8 t6 (.Ref .Mutable boxPointee) boxPointee boxTy (Target.ptrSize T) (Target.ptrAlign T) pt8 pt6 p_t2.ptr (.own 1) (.Ptr ptr) Back1 D_pt) <;> (first | exact hbb3 | rfl | exact hft8 | exact sm_get_of_perm_sorted hsorted10 hperm10 (by simp) | exact hft6 | exact hwf_t6 | exact hwf_a0 | (simp [hbx_lay]; rfl) | exact hlay_box | exact hal2 | exact hd_box | skip)
  inext; isplitl [Hun8]; { iexact Hun8 }; isplitl [Hpt6]; { iexact Hpt6 }; isplitl [Hh_box]; { iexact Hh_box }; isplitl [Hpt]; { iexact Hpt }; iintro Hpt8 Hpt6 Hh_box Hpt; dsimp only
  iapply (live_wp_assign_transmute_box_to_raw_uninit hwide env TermPost _ _ _ _ up _ t9 t8 boxTy (.Ptr (.Raw .None)) pointee pt9 pt8 (.own 1) ptr D_pt hbox rfl hmk) <;> (first | exact hbb3 | rfl | exact hft9 | exact sm_get_of_perm_sorted hsorted10 hperm10 (by simp) | exact hft8 | exact hwf_r | exact hwf_a0 | exact hd_box | skip)
  inext; isplitl [Hun9]; { iexact Hun9 }; isplitl [Hpt8]; { iexact Hpt8 }; isplitl [Hpt]; { iexact Hpt }; iintro Hpt9 Hpt8 Hpt; dsimp only
  iunfold D_pt at Hpt; icases Hpt with ⟨Hpt_pts, #Hpt_inb⟩
  iapply (live_wp_assign_addrOf_deref_raw_uninit hwide env TermPost _ _ _ _ up _ t5 t9 (.Raw .None) pointee pt_ty pt_sz pt_al pt5 pt9 ptr (.own 1) ptVal) <;> (first | exact hbb3 | rfl | exact hft5 | exact sm_get_of_perm_sorted hsorted10 hperm10 (by simp) | exact hft9 | exact hwf_t5 | exact hwf_r | exact hmeta | exact hsz_pt | exact hlay_pt | skip)
  inext; isplitl [Hun5]; { iexact Hun5 }; isplitl [Hpt9]; { iexact Hpt9 }; isplitr; { iexact Hpv_mut }; isplitl [Hpt_pts]; { iexact Hpt_pts }; isplitr; { iexact Hpt_inb }; iintro Hpt5 Hpt9 Hpt_pts #_; dsimp only
  iapply (live_wp_assign_addrOf_deref_ref_to_raw_uninit hwide env TermPost _ _ _ _ up _ t4 t5 pointee pt_ty pt_sz pt_al pt4 pt5 ptr (.own 1) ptVal) <;> (first | exact hbb3 | rfl | exact hft4 | exact sm_get_of_perm_sorted hsorted10 hperm10 (by simp) | exact hft5 | exact hwf_r | exact hwf_t5 | exact hmeta | exact hal_pt | exact hsz_pt | exact hlay_pt | exact haligned_pt | skip)
  inext; isplitl [Hun4]; { iexact Hun4 }; isplitl [Hpt5]; { iexact Hpt5 }; isplitr; { iexact Hpv_raw }; isplitl [Hpt_pts]; { iexact Hpt_pts }; isplitr; { iexact Hpt_inb }; iintro Hpt4 Hpt5 Hpt_pts #_; dsimp only
  iapply (live_wp_assign_load_local_uninit hwide env TermPost _ _ _ _ up _ ret t4 (.Ptr (.Raw .None)) ret_ptr pt4 (.own 1) (.Ptr ptr)) <;> (first | exact hbb3 | rfl | exact hfret | exact sm_get_of_perm_sorted hsorted10 hperm10 (by simp) | exact hft4 | exact hwf_r | exact hno_raw | skip)
  inext; isplitl [Hun_ret]; { iexact Hun_ret }; isplitl [Hpt4]; { iexact Hpt4 }; iintro Hpret Hpt4; dsimp only
  iapply (step_dead_pts env TermPost tid (callers ++ [caller_fr]) func locs10 (.BackToCaller (some nb) ub caller_ret_ptr) up t6 pt6 (mutRefTy boxPointee) (.Ptr p_t2.ptr) id6 (Target.ptrSize T) (Target.ptrAlign T) b3 _ [(t5, pt5), (t4, pt4), (t2, pt2), (t9, pt9), (t8, pt8), (ret, ret_ptr), (a0, p0)]) <;> (first | exact hbb3 | rfl | exact hft6 | exact hlay_ref_bx | exact hprov6 | exact hsorted10 | exact hperm10 | skip)
  isplitl [Htok6]; { iexact Htok6 }; isplitl [Hpt6]; { iexact Hpt6 }; iintro %locs11 %⟨hsorted11, hperm11⟩
  iapply (step_dead_pts env TermPost tid (callers ++ [caller_fr]) func locs11 (.BackToCaller (some nb) ub caller_ret_ptr) up t5 pt5 (mutRefTy pointee) (.Ptr ptr) id5 (Target.ptrSize T) (Target.ptrAlign T) b3 _ [(t4, pt4), (t2, pt2), (t9, pt9), (t8, pt8), (ret, ret_ptr), (a0, p0)]) <;> (first | exact hbb3 | rfl | exact hft5 | exact hlay_ref_pt | exact hprov5 | exact hsorted11 | exact hperm11 | skip)
  isplitl [Htok5]; { iexact Htok5 }; isplitl [Hpt5]; { iexact Hpt5 }; iintro %locs12 %⟨hsorted12, hperm12⟩
  iapply (step_dead_pts env TermPost tid (callers ++ [caller_fr]) func locs12 (.BackToCaller (some nb) ub caller_ret_ptr) up t4 pt4 (.Ptr (.Raw .None)) (.Ptr ptr) id4 (Target.ptrSize T) (Target.ptrAlign T) b3 _ [(t2, pt2), (t9, pt9), (t8, pt8), (ret, ret_ptr), (a0, p0)]) <;> (first | exact hbb3 | rfl | exact hft4 | exact rawPtrTy_layout?_none T | exact hprov4 | exact hsorted12 | exact hperm12 | skip)
  isplitl [Htok4]; { iexact Htok4 }; isplitl [Hpt4]; { iexact Hpt4 }; iintro %locs13 %⟨hsorted13, hperm13⟩
  iunfold liveMutRefD at Hh_box
  iapply cfg_region_wp_fupd; imod (mutRefHandle_end (fun pl w => iprop(live_place_pts T env pl (.own 1) w boxTy ∗ live_place_inbounds T pl (Target.ptrSize T))) p_t2 (.Ptr ptr) Back1) $$ Hh_box with Hh_md; imodintro
  ieval (dsimp only [Back1]) at Hh_md
  iunfold liveMutRefD at Hh_md
  iapply cfg_region_wp_fupd; imod (mutRefHandle_end (fun pl w => iprop(live_place_pts T env pl (.own 1) w mdTy ∗ live_place_inbounds T pl (Target.ptrSize T))) p_t2 (.Tuple [.Ptr ptr]) Back2) $$ Hh_md with ⟨Hpt2, _⟩; imodintro
  iapply (step_dead_pts env TermPost tid (callers ++ [caller_fr]) func locs13 (.BackToCaller (some nb) ub caller_ret_ptr) up t2 pt2 mdTy (.Tuple [.Ptr ptr]) id2 (Target.ptrSize T) (Target.ptrAlign T) b3 _ [(t9, pt9), (t8, pt8), (ret, ret_ptr), (a0, p0)]) <;> (first | exact hbb3 | rfl | exact hft2 | exact hlay_md | exact hprov2 | exact hsorted13 | exact hperm13 | skip)
  isplitl [Htok2]; { iexact Htok2 }; isplitl [Hpt2]; { iexact Hpt2 }; iintro %locs14 %⟨hsorted14, hperm14⟩
  have hperm_ret : locs14.entries.Perm ((func.ret, ret_ptr) :: [(t9, pt9), (t8, pt8), (a0, p0)]) := by rw [hret]; exact hperm14.trans ((List.Perm.cons _ (List.Perm.swap _ _ _)).trans (List.Perm.swap _ _ _))
  iapply (live_wp_return_fn_live hwide env TermPost _ _ caller_fr _ callers up _ _ _ caller_ret_ptr ret_ptr (.Ptr (.Raw .None)) (.Ptr ptr) id_ret (Target.ptrSize T) (Target.ptrAlign T) [(t9, pt9), (t8, pt8), (a0, p0)] (fun rv => iprop(⌜rv = .Ptr ptr⌝ ∗ D_pt))) <;> (first | exact hbb3 | rfl | (rw [hret]; exact hfret) | (rw [hret]; exact sm_get_of_perm_sorted hsorted14 hperm14 (by simp)) | exact hperm_ret | exact hprov_ret | exact rawPtrTy_layout?_none T | exact hwf_r | exact hno_raw | skip)
  iframe Htok_ret Hpret HdstU Hcont; isplitl [Htok9 Hpt9 Htok8 Hpt8 Htok0 Hp0]
  · simp only [listSep]; isplitl [Htok9 Hpt9]; { iapply (live_local_slot_res_of_pts env func t9 pt9 id9 (Target.ptrSize T) (Target.ptrAlign T) (.Ptr ptr) (.Ptr (.Raw .None)) hft9 (rawPtrTy_layout?_none T) hprov9); iframe Htok9 Hpt9 }; isplitl [Htok8 Hpt8]; { iapply (live_local_slot_res_of_pts env func t8 pt8 id8 (Target.ptrSize T) (Target.ptrAlign T) (.Ptr ptr) boxTy hft8 hlay_box hprov8); iframe Htok8 Hpt8 }
    isplitl [Htok0 Hp0]; { iapply (live_local_slot_res_of_pts env func a0 p0 id0 (Target.ptrSize T) (Target.ptrAlign T) (.Ptr ptr) boxTy hfa0 hlay_box hprov0); iframe Htok0 Hp0 }; iempintro
  · isplitr; { ipureintro; rfl }; isplitl [Hpt_pts]; { iexact Hpt_pts }; iexact Hpt_inb

/-- `Box::into_raw` (`arc mono #15`): consumes `Box<T>` into `*mut T` without dropping the pointee. -/
theorem live_fn_spec_box_into_raw {T : Type} [Target T] {hlc : HasLC} {GF : BundledGFunctors} [InvGS_gen hlc GF] [BasicMemGS T GF] [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF]
    (hwide : Target.WidePtrWf T) (env : GlobalEnv (BasicMem T)) (TermPost : TerminationInfo → IProp GF) (func mdNewFn mdDerefFn : Function) (mdNewName mdDerefName : FnName) (ret a0 t2 t3 t4 t5 t6 t7 t8 t9 c_new c_dm : LocalName) (b0 b1 b2 b3 b4 b5 b6 : BbName) (boxTy mdTy pt_ty : Ty) (mdHead : TupleHeadLayout) (pointee boxPointee mdPointee : PointeeInfo) (retagArg : Bool) (b5_stmts b6_stmts : List Statement) (ptr : Pointer (BasicProvenance Unit)) (ptVal : MrValue) (pt_sz : Size) (pt_al : Align) (hbox : boxTy = .Ptr (.Box pointee)) (hmd : mdTy = .Tuple [(Size.ZERO, boxTy)] mdHead none) (hmk : pointee.layout.metaKind = .None)
    (hbx_lay : boxPointee.layout = .Sized (Target.ptrSize T) (Target.ptrAlign T)) (hbx_inh : boxPointee.inhabited = true) (hmd_lay : mdPointee.layout = .Sized (Target.ptrSize T) (Target.ptrAlign T)) (hmd_inh : mdPointee.inhabited = true) (hmeta : ptr.metadata = none) (hsz_pt : env.computeSize pointee.layout ptr.metadata = .ret pt_sz) (hal_pt : env.computeAlign pointee.layout ptr.metadata = .ret pt_al) (hlay_pt : pt_ty.layout? T = some (.Sized pt_sz pt_al)) (haligned_pt : pt_al.isAligned ptr.thin_pointer.addr = true) (hlay_md : mdTy.layout? T = some (.Sized (Target.ptrSize T) (Target.ptrAlign T)))
    (hwf : func.Wf T env.prog) (hargs : func.args = [a0]) (hret : func.ret = ret) (hstart : func.start = b0) (hdist_1 : t8 ≠ ret ∧ t8 ≠ a0 ∧ t9 ≠ ret ∧ t9 ≠ a0 ∧ t9 ≠ t8 ∧ t2 ≠ ret ∧ t2 ≠ a0 ∧ t2 ≠ t8 ∧ t2 ≠ t9 ∧ t3 ≠ ret ∧ t3 ≠ a0 ∧ t3 ≠ t8 ∧ t3 ≠ t9 ∧ t3 ≠ t2)
    (hdist_2 : t4 ≠ ret ∧ t4 ≠ a0 ∧ t4 ≠ t8 ∧ t4 ≠ t9 ∧ t4 ≠ t2 ∧ t5 ≠ ret ∧ t5 ≠ a0 ∧ t5 ≠ t8 ∧ t5 ≠ t9 ∧ t5 ≠ t2 ∧ t5 ≠ t4 ∧
      t6 ≠ ret ∧ t6 ≠ a0 ∧ t6 ≠ t8 ∧ t6 ≠ t9 ∧ t6 ≠ t2 ∧ t6 ≠ t4 ∧ t6 ≠ t5 ∧ t7 ≠ ret ∧ t7 ≠ a0 ∧ t7 ≠ t8 ∧ t7 ≠ t9 ∧ t7 ≠ t2 ∧ t7 ≠ t4 ∧ t7 ≠ t5 ∧ t7 ≠ t6)
    (hfret : func.locals.get ret = some (.Ptr (.Raw .None))) (hfa0 : func.locals.get a0 = some boxTy) (hft2 : func.locals.get t2 = some mdTy) (hft3 : func.locals.get t3 = some boxTy) (hft4 : func.locals.get t4 = some (.Ptr (.Raw .None))) (hft5 : func.locals.get t5 = some (mutRefTy pointee)) (hft6 : func.locals.get t6 = some (mutRefTy boxPointee)) (hft7 : func.locals.get t7 = some (mutRefTy mdPointee)) (hft8 : func.locals.get t8 = some boxTy) (hft9 : func.locals.get t9 = some (.Ptr (.Raw .None)))
    (hbb0 : func.blocks.get b0 = some ⟨[.Validate (.Local a0) true, .StorageLive t8, .StorageLive t9, .StorageLive t2, .StorageLive t3, .Assign (.Local t3) (.Load (.Local a0))] ++ (if retagArg then [.Validate (.Local t3) false] else []),
      .Call (.Constant (.FnPointer mdNewName) (.Ptr .FnPtr)) func.calling_convention [.InPlace (.Local t3)] (.Local t2) (some b5) (some b4), .Regular⟩)
    (hbb5 : func.blocks.get b5 = some ⟨b5_stmts, .Goto b1, .Regular⟩) (hb5 : b5_stmts = [] ∨ b5_stmts = [.Validate (.Local t2) false])
    (hbb1 : func.blocks.get b1 = some ⟨[.StorageDead t3, .StorageLive t4, .StorageLive t5, .StorageLive t6, .StorageLive t7, .Assign (.Local t7) (.AddrOf (.Local t2) (.Ref .Mutable mdPointee))],
      .Call (.Constant (.FnPointer mdDerefName) (.Ptr .FnPtr)) func.calling_convention [.InPlace (.Local t7)] (.Local t6) (some b6) (some b2), .Regular⟩)
    (hbb6 : func.blocks.get b6 = some ⟨b6_stmts, .Goto b3, .Regular⟩) (hb6 : b6_stmts = [] ∨ b6_stmts = [.Validate (.Local t6) false])
    (hbb3 : func.blocks.get b3 = some ⟨[.StorageDead t7, .Assign (.Local t8) (.Load (.Deref (.Load (.Local t6)) boxTy)),
       .Assign (.Local t9) (.UnOp (.Cast (.Transmute (.Ptr (.Raw .None)))) (.Load (.Local t8))),
       .Assign (.Local t5) (.AddrOf (.Deref (.Load (.Local t9)) pt_ty) (.Ref .Mutable pointee)),
       .Assign (.Local t4) (.AddrOf (.Deref (.Load (.Local t5)) pt_ty) (.Raw .None)),
       .Assign (.Local ret) (.Load (.Local t4)), .StorageDead t6, .StorageDead t5, .StorageDead t4, .StorageDead t2], .Return, .Regular⟩)
    (mnPtr dmPtr : ThinPointer (BasicProvenance Unit)) (hMnPtr : env.fn_ptrs.get mdNewName = some mnPtr) (hMnFrom : (env.fnFromPtr (.Ptr (mnPtr.widen none))).run = .ret (.ok mdNewFn)) (hMnWf : Function.Wf T mdNewFn env.prog) (hMnLoc : mdNewFn.localsValidSize T = true) (hMnConv : func.calling_convention = mdNewFn.calling_convention) (hMnRet : mdNewFn.locals.get mdNewFn.ret = some mdTy) (hMnArgs : mdNewFn.args = [c_new]) (hMnA0 : mdNewFn.locals.get c_new = some boxTy) (hDmPtr : env.fn_ptrs.get mdDerefName = some dmPtr) (hDmFrom : (env.fnFromPtr (.Ptr (dmPtr.widen none))).run = .ret (.ok mdDerefFn))
    (hDmWf : Function.Wf T mdDerefFn env.prog) (hDmLoc : mdDerefFn.localsValidSize T = true) (hDmConv : func.calling_convention = mdDerefFn.calling_convention) (hDmRet : mdDerefFn.locals.get mdDerefFn.ret = some (mutRefTy boxPointee)) (hDmArgs : mdDerefFn.args = [c_dm]) (hDmA0 : mdDerefFn.locals.get c_dm = some (mutRefTy mdPointee)) :
    let ptPlace : MrPlace := { ptr := ptr, aligned := true };
    live_fn_spec env TermPost mdNewFn (fun args => iprop(⌜args = [(.Ptr ptr, boxTy)]⌝ ∗ live_place_pts T env ptPlace (.own 1) ptVal pt_ty ∗ live_place_inbounds T ptPlace pt_sz))
        (fun rv => iprop(⌜rv = .Tuple [.Ptr ptr]⌝ ∗ live_place_pts T env ptPlace (.own 1) ptVal pt_ty ∗ live_place_inbounds T ptPlace pt_sz)) ∗
      (∀ (rp : MrPlace) (Back : MrValue → IProp GF),
        live_fn_spec env TermPost mdDerefFn (fun args => iprop(⌜args = [(.Ptr rp.ptr, mutRefTy mdPointee)]⌝ ∗ liveMutRefD T env mdTy (Target.ptrSize T) rp (.Tuple [.Ptr ptr]) Back))
          (fun rv => iprop(⌜rv = .Ptr rp.ptr⌝ ∗ liveMutRefD T env boxTy (Target.ptrSize T) rp (.Ptr ptr) (fun w => liveMutRefD T env mdTy (Target.ptrSize T) rp (.Tuple [w]) Back)))) ⊢
      live_fn_spec env TermPost func
        (fun args => iprop(⌜args = [(.Ptr ptr, boxTy)]⌝ ∗ live_place_pts T env ptPlace (.own 1) ptVal pt_ty ∗ live_place_inbounds T ptPlace pt_sz))
        (fun ret_val => iprop(⌜ret_val = .Ptr ptr⌝ ∗ live_place_pts T env ptPlace (.own 1) ptVal pt_ty ∗ live_place_inbounds T ptPlace pt_sz)) := by
  intro ptPlace; let _ := hbx_inh; have hwf_a0 := (Function.wf_locals_get hwf hfa0).1; have hwf_r := (Function.wf_locals_get hwf hfret).1; have hwf_t2 := (Function.wf_locals_get hwf hft2).1; have hwf_t5 := (Function.wf_locals_get hwf hft5).1; have hwf_t6 := (Function.wf_locals_get hwf hft6).1; have hwf_t7 := (Function.wf_locals_get hwf hft7).1; have hsz_p := ty_wf_layout_sized_validSize T env.prog (.Ptr (.Raw .None)) _ _ hwf_r (rawPtrTy_layout?_none T)
  have hlay_box : boxTy.layout? T = some (.Sized (Target.ptrSize T) (Target.ptrAlign T)) := by subst hbox; unfold Ty.layout?; rw [PtrType.metaKind, hmk]; rfl
  have hlay_ref_pt : (mutRefTy pointee).layout? T = some (.Sized (Target.ptrSize T) (Target.ptrAlign T)) := by unfold mutRefTy Ty.layout?; rw [PtrType.metaKind, hmk]; rfl
  have hlay_ref_bx : (mutRefTy boxPointee).layout? T = some (.Sized (Target.ptrSize T) (Target.ptrAlign T)) := by unfold mutRefTy Ty.layout?; simp [PtrType.metaKind, LayoutStrategy.metaKind, hbx_lay]; rw [show ((PointerMetaKind.None == PointerMetaKind.None) : Bool) = true from rfl]; simp
  have hlay_ref_md : (mutRefTy mdPointee).layout? T = some (.Sized (Target.ptrSize T) (Target.ptrAlign T)) := by unfold mutRefTy Ty.layout?; simp [PtrType.metaKind, LayoutStrategy.metaKind, hmd_lay]; rw [show ((PointerMetaKind.None == PointerMetaKind.None) : Bool) = true from rfl]; simp
  let D_pt : IProp GF := iprop(live_place_pts T env ptPlace (.own 1) ptVal pt_ty ∗ live_place_inbounds T ptPlace pt_sz)
  have hd_box : ∀ tid, D_pt ⊢ WPi embedLangStep tid (ExceptT.run (env.checkValueDerefLang (.Ptr ptr) boxTy)) @> langH T (threadWP env TermPost) NoErrPost; ⊤{{ _u, D_pt }} := by intro tid; subst hbox; exact live_checkValueDeref_ptr_sized (threadWP env TermPost) NoErrPost tid env ptPlace (.own 1) ptVal pt_ty (.Box pointee) pointee pt_sz pt_al rfl hsz_pt hlay_pt
  have hd_md : ∀ tid, D_pt ⊢ WPi embedLangStep tid (ExceptT.run (env.checkValueDerefLang (.Tuple [.Ptr ptr]) mdTy)) @> langH T (threadWP env TermPost) NoErrPost; ⊤{{ _u, D_pt }} := by intro tid; rw [hmd]; simp [GlobalEnv.checkValueDerefLang, GlobalEnv.checkTupleFieldsDerefLang]; exact hd_box tid
  iapply (enter_1arg_fn_spec_ctx env TermPost func ret a0 b0 boxTy (.Ptr (.Raw .None)) (Target.ptrSize T) (Target.ptrSize T) (Target.ptrAlign T) (Target.ptrAlign T) (.Ptr ptr) _ _
    (iprop(live_fn_spec env TermPost mdNewFn _ _ ∗ (∀ rp Back, live_fn_spec env TermPost mdDerefFn _ _))) D_pt hargs hret hstart hfret hfa0 hlay_box (rawPtrTy_layout?_none T)
    (fun _ => by iintro ⟨%h0, Hpt⟩; subst h0; isplitr; { ipureintro; rfl }; iexact Hpt))
  · intro tid callers caller_fr nb ub caller_ret_ptr up fr_locals ret_ptr p0 id_ret id0 hprov_ret hprov0 hsorted hperm0; iintro ⟨⟨#Hmn, #Hdm⟩, Hpt, Htok_ret, Hun_ret, Htok0, Hp0, HdstU, Hcont⟩; icases live_place_pts_extract_val_valid env { ptr := p0.widen none, aligned := true } (.own 1) (.Ptr ptr) boxTy $$ Hp0 with ⟨Hp0, #Hv_box⟩
    ihave #Hpv_box := (show val_valid T env (.Ptr ptr) boxTy ⊢@{IProp GF} ptr_valid T env ptr (.Box pointee) from by rw [hbox]; simp [val_valid]) $$ Hv_box; ihave #Hpv_mut := (show ptr_valid T env ptr (.Box pointee) ⊢@{IProp GF} ptr_valid T env ptr (.Ref .Mutable pointee) from by simp [ptr_valid, PtrType.metaKind, PtrType.safePointee]) $$ Hpv_box
    ihave #Hpv_raw := (show ptr_valid T env ptr (.Box pointee) ⊢@{IProp GF} ptr_valid T env ptr (.Raw .None) from by unfold ptr_valid; simp [PtrType.metaKind, hmk, PtrType.safePointee]; iintro ⟨%h1, %h2, _⟩; ipureintro; exact ⟨h1, h2, trivial⟩) $$ Hpv_box
    iapply (live_wp_validate_local_ptr hwide env TermPost _ _ _ _ up _ a0 true boxTy p0 (.Ptr ptr) D_pt) <;> (first | exact hbb0 | rfl | exact hfa0 | exact sm_get_of_perm_sorted hsorted hperm0 (by simp) | exact hwf_a0 | exact hd_box tid | skip)
    inext; isplitl [Hp0]; { iexact Hp0 }; isplitl [Hpt]; { iexact Hpt }; iintro Hp0 Hpt
    iapply (step_storageLive_perm env TermPost _ _ _ _ up _ t8 boxTy (Target.ptrSize T) (Target.ptrAlign T) [(ret, ret_ptr), (a0, p0)]) <;> (first | exact hbb0 | rfl | exact hft8 | exact hlay_box | exact hsz_p | exact hsorted | exact hperm0 | (intro _ hm; simp [hdist_1.1, hdist_1.2.1] at hm) | skip)
    inext; iintro %pt8 %id8 %locs1 %⟨hprov8, _, _, _⟩ %⟨hsorted1, hperm1⟩ Htok8 Hun8; dsimp only
    iapply (step_storageLive_perm env TermPost _ _ _ _ up _ t9 (.Ptr (.Raw .None)) (Target.ptrSize T) (Target.ptrAlign T) [(t8, pt8), (ret, ret_ptr), (a0, p0)]) <;> (first | exact hbb0 | rfl | exact hft9 | exact rawPtrTy_layout?_none T | exact hsz_p | exact hsorted1 | exact hperm1 | (intro _ hm; simp [hdist_1.2.2.1, hdist_1.2.2.2.1, hdist_1.2.2.2.2.1] at hm) | skip)
    inext; iintro %pt9 %id9 %locs2 %⟨hprov9, _, _, _⟩ %⟨hsorted2, hperm2⟩ Htok9 Hun9; dsimp only
    iapply (step_storageLive_perm env TermPost _ _ _ _ up _ t2 mdTy (Target.ptrSize T) (Target.ptrAlign T) [(t9, pt9), (t8, pt8), (ret, ret_ptr), (a0, p0)]) <;> (first | exact hbb0 | rfl | exact hft2 | exact hlay_md | exact hsz_p | exact hsorted2 | exact hperm2 | (intro _ hm; simp [hdist_1.2.2.2.2.2.1, hdist_1.2.2.2.2.2.2.1, hdist_1.2.2.2.2.2.2.2.1, hdist_1.2.2.2.2.2.2.2.2.1] at hm) | skip)
    inext; iintro %pt2 %id2 %locs3 %⟨hprov2, hpos2, hal2, hinb2⟩ %⟨hsorted3, hperm3⟩ Htok2 Hun2; dsimp only
    iapply (step_storageLive_perm env TermPost _ _ _ _ up _ t3 boxTy (Target.ptrSize T) (Target.ptrAlign T) [(t2, pt2), (t9, pt9), (t8, pt8), (ret, ret_ptr), (a0, p0)]) <;> (first | exact hbb0 | rfl | exact hft3 | exact hlay_box | exact hsz_p | exact hsorted3 | exact hperm3 | (intro _ hm; simp [hdist_1.2.2.2.2.2.2.2.2.2.1, hdist_1.2.2.2.2.2.2.2.2.2.2.1, hdist_1.2.2.2.2.2.2.2.2.2.2.2.1, hdist_1.2.2.2.2.2.2.2.2.2.2.2.2.1, hdist_1.2.2.2.2.2.2.2.2.2.2.2.2.2] at hm) | skip)
    inext; iintro %pt3 %id3 %locs4 %⟨hprov3, _, _, _⟩ %⟨hsorted4, hperm4⟩ Htok3 Hun3; dsimp only
    iapply (live_wp_assign_load_local_ptr_uninit hwide env TermPost _ _ _ _ up _ t3 a0 boxTy pt3 p0 (.own 1) (.Ptr ptr) D_pt) <;> (first | exact hbb0 | rfl | exact hft3 | exact sm_get_of_perm_sorted hsorted4 hperm4 (by simp) | exact hfa0 | exact hwf_a0 | exact hd_box tid | skip)
    inext; isplitl [Hun3]; { iexact Hun3 }; isplitl [Hp0]; { iexact Hp0 }; isplitl [Hpt]; { iexact Hpt }; iintro Hpt3 Hp0 Hpt; dsimp only
    let pre0 : SpecList Statement := [.Validate (.Local a0) true, .StorageLive t8, .StorageLive t9, .StorageLive t2, .StorageLive t3, .Assign (.Local t3) (.Load (.Local a0))]
    iapply (step_opt_validate_local_ptr hwide env TermPost tid (fun _ _ => iprop(False)) _ _ up retagArg pre0 [] (.Call (.Constant (.FnPointer mdNewName) (.Ptr .FnPtr)) func.calling_convention [.InPlace (.Local t3)] (.Local t2) (some b5) (some b4)) .Regular t3 boxTy pt3 (.Ptr ptr) D_pt) <;>
      (first | (exact (by dsimp only [pre0]; rw [hbb0]; cases retagArg <;> rfl)) | rfl | exact hft3 | exact sm_get_of_perm_sorted hsorted4 hperm4 (by simp) | exact hwf_a0 | exact hd_box tid | skip)
    isplitl [Hpt3]; { iexact Hpt3 }; isplitl [Hpt]; { iexact Hpt }; iintro Hpt3 Hpt; dsimp only; rw [show (pre0.length : Int) = 6 from rfl]
    have hcomp_mn0 : checkAbiCompatibility boxTy boxTy = .ret true := by subst hbox; rw [checkAbiCompatibility.eq_def]; simp [PtrType.metaKind, hmk]; rfl
    have hcomp_mn1 : checkAbiCompatibility mdTy mdTy = .ret true := by
      subst hmd; cases hhd : mdHead.headSizeAndAlign with | mk szh alh =>
      have hs : (szh == szh) = true := by rcases szh with ⟨n⟩; exact show (n == n) = true from beq_self_eq_true n
      have ha : (alh == alh) = true := by rcases alh with ⟨n⟩; exact show (n == n) = true from beq_self_eq_true n
      rw [checkAbiCompatibility.eq_def]; simp only [hhd, Option.isNone_none, assertM, List.length_cons, List.length_nil, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte, Bind.bind, Pure.pure]; rw [checkFieldsAbi.eq_def]; simp only [Bool.false_eq_true, ↓reduceIte, Bind.bind, Specr.ITree.bind, hcomp_mn0, Bool.not_true]; rw [checkFieldsAbi.eq_def]; simp only [Pure.pure, hs, ha]; rfl
    have hd_mn_arg : iprop(⌜([(Value.Ptr ptr, boxTy)] : SpecList (MrValue × Ty)) = [(Value.Ptr ptr, boxTy)]⌝ ∗ D_pt) ⊢ WPi embedLangStep tid (ExceptT.run (env.checkValueDerefLang (.Ptr ptr) boxTy)) @> langH T (threadWP env TermPost) NoErrPost; ⊤{{ _u, iprop(⌜([(Value.Ptr ptr, boxTy)] : SpecList (MrValue × Ty)) = [(Value.Ptr ptr, boxTy)]⌝ ∗ D_pt) }} := by
      iintro ⟨%h0, Hpt⟩; ihave Hw := (hd_box tid) $$ Hpt; iapply IrisITree.wpi_wand $$ Hw; iintro %r Hpt'; isplitr; { ipureintro; exact h0 }; iexact Hpt'
    have hd_mn_dst : ∀ rv, iprop(⌜rv = .Tuple [.Ptr ptr]⌝ ∗ D_pt) ∗ iprop(emp) ⊢ WPi embedLangStep tid (ExceptT.run (env.checkValueDerefLang rv mdTy)) @> langH T (threadWP env TermPost) NoErrPost; ⊤{{ _u, iprop(⌜rv = .Tuple [.Ptr ptr]⌝ ∗ D_pt) ∗ iprop(emp) }} := by
      intro rv; iintro ⟨⟨%hrv, Hpt⟩, _⟩; subst hrv; ihave Hw := (hd_md tid) $$ Hpt; iapply IrisITree.wpi_wand $$ Hw; iintro %r Hpt'; isplitl [Hpt']; { isplitr; { ipureintro; rfl }; iexact Hpt' }; iempintro
    iapply (step_call_1arg_pre_ctx hwide env TermPost tid caller_fr func callers up locs4 caller_ret_ptr pt3 pt2 nb ub b0 (6 + if retagArg then 1 else 0) mdNewFn mdNewName mnPtr t3 t2 c_new b5 b1 b4 b5_stmts boxTy mdTy boxTy (.Ptr ptr) (fun args => iprop(⌜args = [(.Ptr ptr, boxTy)]⌝ ∗ D_pt)) (fun rv => iprop(⌜rv = .Tuple [.Ptr ptr]⌝ ∗ D_pt)) iprop(emp)) <;>
      (first | exact hbb0 | (cases retagArg <;> rfl) | exact hft3 | exact hft2 | exact sm_get_of_perm_sorted hsorted4 hperm4 (by simp) | exact hwf_a0 | exact hwf_t2 | exact hMnPtr | exact hMnFrom | exact hMnWf | exact hMnLoc | exact hMnConv | exact hMnRet | exact hMnArgs | exact hMnA0 | exact hcomp_mn1 | exact hcomp_mn0 | exact hd_mn_arg | exact hd_mn_dst | exact hbb5 | exact hb5 | skip)
    inext; isplitl [Hun2]; { iexact Hun2 }; isplitl [Hpt3]; { iexact Hpt3 }; isplitr; { iempintro }; isplitl [Hpt]; { isplitr; { ipureintro; rfl }; iexact Hpt }; isplitr; { iexact Hmn }; iintro %rv ⟨%hrv, Hpt⟩ _ Hun3' Hpt2; subst hrv
    iapply (step_dead_uninit env TermPost tid (callers ++ [caller_fr]) func locs4 (.BackToCaller (some nb) ub caller_ret_ptr) up t3 pt3 boxTy id3 (Target.ptrSize T) (Target.ptrAlign T) b1 _ [(t2, pt2), (t9, pt9), (t8, pt8), (ret, ret_ptr), (a0, p0)]) <;> (first | exact hbb1 | rfl | exact hft3 | exact hlay_box | exact hprov3 | exact hsorted4 | exact hperm4 | skip)
    isplitl [Htok3]; { iexact Htok3 }; isplitl [Hun3']; { iexact Hun3' }; iintro %locs5 %⟨hsorted5, hperm5⟩
    have hf4 : ∀ p, (t4, p) ∈ [(t2, pt2), (t9, pt9), (t8, pt8), (ret, ret_ptr), (a0, p0)] → False := by simp [hdist_2.1, hdist_2.2.1, hdist_2.2.2.1, hdist_2.2.2.2.1, hdist_2.2.2.2.2.1]
    iapply (step_storageLive_perm env TermPost _ _ _ _ up _ t4 (.Ptr (.Raw .None)) (Target.ptrSize T) (Target.ptrAlign T) [(t2, pt2), (t9, pt9), (t8, pt8), (ret, ret_ptr), (a0, p0)]) <;> (first | exact hbb1 | rfl | exact hft4 | exact rawPtrTy_layout?_none T | exact hsz_p | exact hsorted5 | exact hperm5 | exact hf4 | skip)
    inext; iintro %pt4 %id4 %locs6 %⟨hprov4, _, _, _⟩ %⟨hsorted6, hperm6⟩ Htok4 Hun4; dsimp only
    have hf5 : ∀ p, (t5, p) ∈ [(t4, pt4), (t2, pt2), (t9, pt9), (t8, pt8), (ret, ret_ptr), (a0, p0)] → False := by simp [hdist_2.2.2.2.2.2.1, hdist_2.2.2.2.2.2.2.1, hdist_2.2.2.2.2.2.2.2.1, hdist_2.2.2.2.2.2.2.2.2.1, hdist_2.2.2.2.2.2.2.2.2.2.1, hdist_2.2.2.2.2.2.2.2.2.2.2.1]
    iapply (step_storageLive_perm env TermPost _ _ _ _ up _ t5 (mutRefTy pointee) (Target.ptrSize T) (Target.ptrAlign T) [(t4, pt4), (t2, pt2), (t9, pt9), (t8, pt8), (ret, ret_ptr), (a0, p0)]) <;> (first | exact hbb1 | rfl | exact hft5 | exact hlay_ref_pt | exact hsz_p | exact hsorted6 | exact hperm6 | exact hf5 | skip)
    inext; iintro %pt5 %id5 %locs7 %⟨hprov5, _, _, _⟩ %⟨hsorted7, hperm7⟩ Htok5 Hun5; dsimp only
    have hf6 : ∀ p, (t6, p) ∈ [(t5, pt5), (t4, pt4), (t2, pt2), (t9, pt9), (t8, pt8), (ret, ret_ptr), (a0, p0)] → False := by simp [hdist_2.2.2.2.2.2.2.2.2.2.2.2.1, hdist_2.2.2.2.2.2.2.2.2.2.2.2.2.1, hdist_2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hdist_2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hdist_2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hdist_2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hdist_2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1]
    iapply (step_storageLive_perm env TermPost _ _ _ _ up _ t6 (mutRefTy boxPointee) (Target.ptrSize T) (Target.ptrAlign T) [(t5, pt5), (t4, pt4), (t2, pt2), (t9, pt9), (t8, pt8), (ret, ret_ptr), (a0, p0)]) <;> (first | exact hbb1 | rfl | exact hft6 | exact hlay_ref_bx | exact hsz_p | exact hsorted7 | exact hperm7 | exact hf6 | skip)
    inext; iintro %pt6 %id6 %locs8 %⟨hprov6, _, _, _⟩ %⟨hsorted8, hperm8⟩ Htok6 Hun6; dsimp only
    have hf7 : ∀ p, (t7, p) ∈ [(t6, pt6), (t5, pt5), (t4, pt4), (t2, pt2), (t9, pt9), (t8, pt8), (ret, ret_ptr), (a0, p0)] → False := by
      simp [hdist_2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hdist_2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hdist_2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hdist_2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hdist_2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hdist_2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hdist_2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hdist_2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2]
    iapply (step_storageLive_perm env TermPost _ _ _ _ up _ t7 (mutRefTy mdPointee) (Target.ptrSize T) (Target.ptrAlign T) [(t6, pt6), (t5, pt5), (t4, pt4), (t2, pt2), (t9, pt9), (t8, pt8), (ret, ret_ptr), (a0, p0)]) <;> (first | exact hbb1 | rfl | exact hft7 | exact hlay_ref_md | exact hsz_p | exact hsorted8 | exact hperm8 | exact hf7 | skip)
    inext; iintro %pt7 %id7 %locs9 %⟨hprov7, _, _, _⟩ %⟨hsorted9, hperm9⟩ Htok7 Hun7; dsimp only; let p_t2 : MrPlace := { ptr := pt2.widen none, aligned := true }
    have hpl_t2 : ({ ptr := ({ addr := pt2.addr, provenance := some (id2, ()) } : ThinPointer (BasicProvenance Unit)).widen none, aligned := true } : MrPlace) = p_t2 := by cases pt2; cases hprov2; rfl
    have hst_inb2 := stackSlotTok_to_live_place_inbounds (GF := GF) id2 .Stack pt2.addr (Target.ptrSize T) (Target.ptrAlign T); rw [hpl_t2] at hst_inb2; icases hst_inb2 $$ Htok2 with ⟨Htok2, #Hinb2_slot⟩
    have hm_sz : SpecInt.inBounds (Target.ptrSize T).bytes .Signed (Target.ptrSize T) = true := by
      have hnsz : (Target.ptrSize T).isZero = false := by simp only [SpecInt.inBounds, Bool.and_eq_true, Bool.not_eq_true'] at hinb2; exact hinb2.1
      have hlt : ∀ k : Nat, k + 1 < 2 ^ ((k + 1) * 8 - 1) := by
        intro k; induction k with
        | zero => decide
        | succ k ih =>
          have hpow : 2 ^ ((k + 1 + 1) * 8 - 1) = 2 ^ ((k + 1) * 8 - 1) * 256 := by
            have he : (k + 1 + 1) * 8 - 1 = ((k + 1) * 8 - 1) + 8 := by omega
            rw [he, Nat.pow_add]
          omega
      rcases hraw_eq : (Target.ptrSize T).raw with _ | k
      · simp [Size.isZero, hraw_eq] at hnsz
      have hlt_k : k + 1 < 2 ^ ((k + 1) * 8 - 1) := hlt k; have hlt_full : 2 ^ ((k + 1) * 8 - 1) ≤ 2 ^ ((k + 1) * 8) := Nat.pow_le_pow_right (by omega) (by omega); simp only [SpecInt.inBounds, SpecInt.bringInBounds, hnsz, Bool.not_false, Bool.true_and, beq_iff_eq]; rw [Size.bytes, hraw_eq]; simp only [Bool.false_eq_true, ↓reduceIte]
      have he1 : Int.emod (Int.ofNat (k + 1)) (Int.ofNat (2 ^ ((k + 1) * 8))) = Int.ofNat (k + 1) :=
        Int.emod_eq_of_lt (Int.natCast_nonneg _) (Int.ofNat_lt.mpr (Nat.lt_of_lt_of_le hlt_k hlt_full))
      have hng : ¬ (Int.ofNat (k + 1) ≥ Int.ofNat (2 ^ ((k + 1) * 8 - 1))) :=
        fun h => absurd (Int.ofNat_le.mp h) (Nat.not_le_of_lt hlt_k)
      rw [he1, ite_eq_right (fun h => absurd h hng)]
    have hpv_t2 : ⊢@{IProp GF} ptr_valid T env (pt2.widen none) (.Ref .Mutable mdPointee) := by
      simp only [ptr_valid, PtrType.metaKind, PtrType.safePointee, hmd_lay, hmd_inh, LayoutStrategy.metaKind, ThinPointer.widen]
      isplitr; · exact BI.pure_intro (@live_place_inbounds_of_stack T _ p_t2 (Target.ptrSize T) hpos2 hinb2)
      isplitr; · exact BI.pure_intro trivial
      iexists (Target.ptrSize T), (Target.ptrAlign T); apply BI.pure_intro; exact ⟨rfl, rfl, hm_sz, Int.ne_of_gt hpos2, hal2, trivial⟩
    have hm_md : mdPointee.layout.metaKind = .None := by simp [hmd_lay]; rfl
    have hsz_md : env.computeSize mdPointee.layout (pt2.widen none).metadata = .ret (Target.ptrSize T) := by simp [hmd_lay]; rfl
    iapply (live_wp_assign_addrOf_mut_local_uninit hwide env TermPost _ _ _ _ up _ t7 t2 mdPointee mdTy (Target.ptrSize T) (Target.ptrAlign T) pt7 pt2 (.Tuple [.Ptr ptr])) <;> (first | exact hbb1 | rfl | exact hft7 | exact sm_get_of_perm_sorted hsorted9 hperm9 (by simp) | exact hft2 | exact hwf_t7 | exact hm_md | exact hsz_md | exact hlay_md | exact hpv_t2 | skip)
    inext; isplitl [Hun7]; { iexact Hun7 }; isplitl [Hpt2]; { iexact Hpt2 }; isplitr; { iexact Hinb2_slot }; iintro Hpt7 Hh_md; dsimp only; rw [show (0 + 1 + 1 + 1 + 1 + 1 + 1 : Int) = 6 from rfl]; let Back2 : MrValue → IProp GF := fun w => iprop(live_place_pts T env p_t2 (.own 1) w mdTy ∗ live_place_inbounds T p_t2 (Target.ptrSize T)); let Back1 : MrValue → IProp GF := fun w => liveMutRefD T env mdTy (Target.ptrSize T) p_t2 (.Tuple [w]) Back2
    have hcomp_dm1 : checkAbiCompatibility (mutRefTy boxPointee) (mutRefTy boxPointee) = .ret true := by rw [checkAbiCompatibility.eq_def]; simp [PtrType.metaKind, LayoutStrategy.metaKind, hbx_lay]; rfl
    have hcomp_dm0 : checkAbiCompatibility (mutRefTy mdPointee) (mutRefTy mdPointee) = .ret true := by rw [checkAbiCompatibility.eq_def]; simp [PtrType.metaKind, LayoutStrategy.metaKind, hmd_lay]; rfl
    have hd_dm_arg : iprop(⌜([(Value.Ptr p_t2.ptr, mutRefTy mdPointee)] : SpecList (MrValue × Ty)) = [(Value.Ptr p_t2.ptr, mutRefTy mdPointee)]⌝ ∗ liveMutRefD T env mdTy (Target.ptrSize T) p_t2 (.Tuple [.Ptr ptr]) Back2) ⊢ WPi embedLangStep tid (ExceptT.run (env.checkValueDerefLang (.Ptr p_t2.ptr) (mutRefTy mdPointee))) @> langH T (threadWP env TermPost) NoErrPost; ⊤{{ _u, iprop(⌜([(Value.Ptr p_t2.ptr, mutRefTy mdPointee)] : SpecList (MrValue × Ty)) = [(Value.Ptr p_t2.ptr, mutRefTy mdPointee)]⌝ ∗ liveMutRefD T env mdTy (Target.ptrSize T) p_t2 (.Tuple [.Ptr ptr]) Back2) }} := by
      iintro ⟨%h0, Hh⟩; ihave Hw := (live_checkValueDeref_mutRefHandle (threadWP env TermPost) NoErrPost tid env p_t2 (.Tuple [.Ptr ptr]) mdTy (.Ref .Mutable mdPointee) mdPointee (Target.ptrSize T) (Target.ptrAlign T) Back2 rfl hsz_md hlay_md) $$ Hh; iapply IrisITree.wpi_wand $$ Hw; iintro %r Hh'; isplitr; { ipureintro; exact h0 }; iexact Hh'
    have hd_dm_dst : ∀ rv, iprop(⌜rv = .Ptr p_t2.ptr⌝ ∗ liveMutRefD T env boxTy (Target.ptrSize T) p_t2 (.Ptr ptr) Back1) ∗ iprop(emp) ⊢ WPi embedLangStep tid (ExceptT.run (env.checkValueDerefLang rv (mutRefTy boxPointee))) @> langH T (threadWP env TermPost) NoErrPost; ⊤{{ _u, iprop(⌜rv = .Ptr p_t2.ptr⌝ ∗ liveMutRefD T env boxTy (Target.ptrSize T) p_t2 (.Ptr ptr) Back1) ∗ iprop(emp) }} := by
      have hsz_bx : env.computeSize boxPointee.layout p_t2.ptr.metadata = .ret (Target.ptrSize T) := by simp [hbx_lay]; rfl
      intro rv; iintro ⟨⟨%hrv, Hh⟩, _⟩; subst hrv; ihave Hw := (live_checkValueDeref_mutRefHandle (threadWP env TermPost) NoErrPost tid env p_t2 (.Ptr ptr) boxTy (.Ref .Mutable boxPointee) boxPointee (Target.ptrSize T) (Target.ptrAlign T) Back1 rfl hsz_bx hlay_box) $$ Hh; iapply IrisITree.wpi_wand $$ Hw; iintro %r Hh'; isplitl [Hh']; { isplitr; { ipureintro; rfl }; iexact Hh' }; iempintro
    iapply (step_call_1arg_pre_ctx hwide env TermPost tid caller_fr func callers up locs9 caller_ret_ptr pt7 pt6 nb ub b1 6 mdDerefFn mdDerefName dmPtr t7 t6 c_dm b6 b3 b2 b6_stmts (mutRefTy mdPointee) (mutRefTy boxPointee) (mutRefTy mdPointee) (.Ptr p_t2.ptr)
      (fun args => iprop(⌜args = [(.Ptr p_t2.ptr, mutRefTy mdPointee)]⌝ ∗ liveMutRefD T env mdTy (Target.ptrSize T) p_t2 (.Tuple [.Ptr ptr]) Back2))
      (fun rv => iprop(⌜rv = .Ptr p_t2.ptr⌝ ∗ liveMutRefD T env boxTy (Target.ptrSize T) p_t2 (.Ptr ptr) Back1)) iprop(emp)) <;>
      (first | exact hbb1 | rfl | exact hft7 | exact hft6 | exact sm_get_of_perm_sorted hsorted9 hperm9 (by simp) | exact hwf_t7 | exact hwf_t6 | exact hDmPtr | exact hDmFrom | exact hDmWf | exact hDmLoc | exact hDmConv | exact hDmRet | exact hDmArgs | exact hDmA0 | exact hcomp_dm1 | exact hcomp_dm0 | exact hd_dm_arg | exact hd_dm_dst | exact hbb6 | exact hb6 | skip)
    inext; isplitl [Hun6]; { iexact Hun6 }; isplitl [Hpt7]; { iexact Hpt7 }; isplitr; { iempintro }; isplitl [Hh_md]; { isplitr; { ipureintro; rfl }; iexact Hh_md }; isplitr; { iapply Hdm $$ %p_t2 %Back2 }; iintro %rv ⟨%hrv, Hh_box⟩ _ Hun7' Hpt6; subst hrv
    iapply (step_box_into_raw_b3 hwide env TermPost tid caller_fr func callers up locs9 caller_ret_ptr ret_ptr p0 pt2 pt4 pt5 pt6 pt7 pt8 pt9 id_ret id0 id2 id4 id5 id6 id7 id8 id9 nb ub ret a0 t2 t4 t5 t6 t7 t8 t9 b3 boxTy mdTy pt_ty boxPointee mdPointee pointee ptr ptVal pt_sz pt_al hal2 hbox hmk hbx_lay hlay_box hlay_md hlay_ref_pt hlay_ref_bx hlay_ref_md hmeta hsz_pt hal_pt hlay_pt haligned_pt hret hfret hfa0 hft2 hft4 hft5 hft6 hft7 hft8 hft9 hwf_a0 hwf_r hwf_t5 hwf_t6 hprov_ret hprov0 hprov2 hprov4 hprov5 hprov6 hprov7 hprov8 hprov9 hsorted9 hperm9 hbb3)
    iframe Hpv_mut Hpv_raw Htok_ret Hun_ret Htok9 Hun9 Htok8 Hun8 Htok7 Hun7' Htok6 Hpt6 Htok5 Hun5 Htok4 Hun4 Htok2 Hh_box Hpt Htok0 Hp0 HdstU Hcont

end NonNullAndPtrShims

section CoreAndAtomicShims

private theorem live_wp_assign_field_downcast_local_uninit {T : Type} [Target T] {hlc : HasLC} {GF : BundledGFunctors} [InvGS_gen hlc GF]
    [BasicMemGS T GF] [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF] (hwide : Target.WidePtrWf T) (env : GlobalEnv (BasicMem T)) (TermPost : TerminationInfo → IProp GF) (tid : ThreadId) (exits : BbName → Thread (BasicMem T) → IProp GF)
    (callers : SpecList (StackFrame (BasicMem T))) (fr : StackFrame (BasicMem T)) (up : SpecList (ThinPointer (BasicProvenance Unit))) (blk : BasicBlock) (dst s : LocalName)
    (variants : SpecMap Int Variant) (discr_ty : IntType) (disc : Discriminator) (totalSz fieldSz : Size) (totalAl fieldAl : Align) (var : Variant)
    (sized_fields : List (Offset × Ty)) (headLay : TupleHeadLayout) (field : Nat) (foff : Offset) (field_ty : Ty) (dst_ptr s_ptr : ThinPointer (BasicProvenance Unit))
    (dq : DFrac) (d : Int) (vals : List MrValue) (v_f : MrValue)
    (hblk : fr.func.blocks.get fr.next_block = some blk) (hne : (fr.next_stmt == blk.statements.len) = false)
    (hstmt : blk.statements.indexAtM fr.next_stmt = .ret (.Assign (.Local dst) (.Load (.Field (.Downcast (.Local s) d) (Int.ofNat field)))))
    (hfdst : fr.func.locals.get dst = some field_ty) (hdst : fr.locals.get dst = some dst_ptr)
    (hfs : fr.func.locals.get s = some (.Enum variants discr_ty disc totalSz totalAl)) (hs : fr.locals.get s = some s_ptr)
    (hwf_e : (Ty.Enum variants discr_ty disc totalSz totalAl).Wf T env.prog) (hget : variants.get d = some var) (hempty : var.tagger.entries = [])
    (hvar_ty : var.ty = .Tuple sized_fields headLay none) (hwf_fld : field_ty.Wf T env.prog) (hno : field_ty.hasNoSafePtrs = true)
    (hfield : sized_fields[field]? = some (foff, field_ty)) (hval_get : vals[field]? = some v_f) (hlay_fld : field_ty.layout? T = some (.Sized fieldSz fieldAl))
    (hle : foff.raw ≤ totalSz.raw) (hinb_off : SpecInt.inBounds foff.bytes .Signed (Target.ptrSize T) = true) (hinb_addr : SpecInt.inBounds (s_ptr.addr + foff.bytes) .Unsigned (Target.ptrSize T) = true)
    (haligned : ∀ f ∈ sized_fields, ∀ fsz fal, f.2.layout? T = some (.Sized fsz fal) → fal.isAligned (s_ptr.addr + f.1.bytes) = true) :
    let root : MrPlace := { ptr := s_ptr.widen none, aligned := true }; let ty := Ty.Enum variants discr_ty disc totalSz totalAl
    ▷ (live_place_pts_uninit T env { ptr := dst_ptr.widen none, aligned := true } (.own 1) field_ty ∗ live_place_pts T env root dq (.Variant d (.Tuple vals)) ty ∗ live_place_inbounds T root totalSz ∗
      (live_place_pts T env { ptr := dst_ptr.widen none, aligned := true } (.own 1) v_f field_ty -∗ live_place_pts T env root dq (.Variant d (.Tuple vals)) ty -∗
        cfg_region_wp env TermPost tid exits { stack := callers ++ [{ fr with next_stmt := fr.next_stmt + 1 }], state := .Enabled, unwind_payloads := up })) ⊢
      cfg_region_wp env TermPost tid exits { stack := callers ++ [fr], state := .Enabled, unwind_payloads := up } := by
  intro root ty; refine live_wp_assign_place_uninit env TermPost tid exits callers fr up blk (.Local dst) (.Load (.Field (.Downcast (.Local s) d) (Int.ofNat field))) _ hblk hne hstmt ?_
  iintro ⟨Hdst, Hs, #Hinb, Hk⟩; ihave Hpl := wpi_evalPlace_local_pure env TermPost tid callers fr up dst field_ty dst_ptr hfdst hdst; iapply IrisITree.wpi_wand $$ Hpl; iintro %res %hres; subst hres; dsimp only
  have hload : (live_place_pts T env root dq (.Variant d (.Tuple vals)) ty ∗ live_place_inbounds T root totalSz ⊢ WPi (embedLangStep tid (({ stack := callers ++ [fr], state := .Enabled, unwind_payloads := up } : Thread (BasicMem T)).evalValueLang env (.Load (.Field (.Downcast (.Local s) d) (Int.ofNat field)))).run) @> langH T (threadWP env TermPost) NoErrPost; ⊤ {{ fun ((val, th') : (Value (Memory.Provenance (BasicMem T)) × Ty) × Thread (BasicMem T)) => iprop(⌜val.1 = v_f ∧ val.2 = field_ty ∧ th' = { stack := callers ++ [fr], state := .Enabled, unwind_payloads := up }⌝ ∗ live_place_pts T env root dq (.Variant d (.Tuple vals)) ty ∗ val_valid T env v_f field_ty) }}) := by
    apply (iwp_evalValue_load_noSafePtrs_live (threadWP env TermPost) NoErrPost tid); apply (iwp_evalPlace_field (threadWP env TermPost) NoErrPost tid); apply (iwp_evalPlace_downcast_wf (threadWP env TermPost) NoErrPost tid)
    iintro ⟨Hs, #Hinb⟩; ihave Hpl_s := wpi_evalPlace_local_pure env TermPost tid callers fr up s ty s_ptr hfs hs; iapply IrisITree.wpi_wand $$ Hpl_s; iintro %res_s %hres_s; subst hres_s; dsimp only
    iexists variants, discr_ty, disc, totalSz, totalAl, var; isplitr; { ipureintro; exact ⟨rfl, hwf_e, hget⟩ }; iintro %var_al ⟨%hwf_v, %hlay_v, %_, %_⟩
    dsimp only [ty] at *; have hdn := live_place_pts_enum_downcast_read_no_tagger (GF := GF) env root dq d (.Tuple vals) variants discr_ty disc totalSz totalAl var hwf_e hget hempty
    have hvar_lay : var.ty.layout? T = some (.Sized totalSz var_al) := hlay_v
    have hlay_sf : var.ty.layout T = .ret (.Sized totalSz var_al) := Ty.layout_eq_ret_of_layout? T var.ty (.Sized totalSz var_al) hvar_lay
    rw [hvar_ty] at hdn hwf_v hvar_lay
    icases hdn $$ Hs with ⟨Htup, Hclose_e⟩
    icases live_place_pts_to_ptr_inbounds_offset_acc (GF := GF) env root dq (.Tuple vals) (.Tuple sized_fields headLay none) totalSz var_al Size.ZERO foff hvar_lay (by simpa [Size.ZERO] using hle) $$ [Htup] with ⟨%dq_a, Hraw, Hal, Hclose_a⟩
    · iframe Htup Hinb
    have hge0 : Int.ofNat field ≥ 0 := Int.natCast_nonneg field
    have hlt : Int.ofNat field < SpecList.len sized_fields := by have h1 := (List.getElem?_eq_some_iff.mp hfield).1; simp [SpecList.len, h1]
    have hidx : SpecList.indexAtM sized_fields (Int.ofNat field) = .ret (foff, field_ty) := by simp [SpecList.indexAtM, hfield]; rfl
    have hlay_fl := Ty.layout_eq_ret_of_layout? T field_ty (.Sized fieldSz fieldAl) hlay_fld
    have hplace_zero : (placeOffset root Size.ZERO).ptr.thin_pointer = root.ptr.thin_pointer := by simp [placeOffset, Size.ZERO, Size.bytes, root, ThinPointer.widen]
    have hsz_fld : (LayoutStrategy.Sized fieldSz fieldAl).isSized = true := rfl
    have hpoff_eq : ({ ptr := ({ addr := root.ptr.thin_pointer.addr + foff.bytes, provenance := root.ptr.thin_pointer.provenance : ThinPointer (BasicProvenance Unit) }.widen none), aligned := true } : MrPlace) = placeOffset root foff := by
      simp [placeOffset, root, ThinPointer.widen]
    iexists sized_fields, headLay, none, foff, field_ty, (.Sized totalSz var_al), totalSz, (.Sized fieldSz fieldAl), dq_a; isplitr
    · ipureintro; exact ⟨hvar_ty, hge0, hlt, hidx, hlay_sf, rfl, hle, hlay_fl, hinb_off, hinb_addr⟩
    isplitl [Hal]; { rw [← hplace_zero]; iexact Hal }; iintro Hal'; ihave Htup'' := Hclose_a $$ Hraw [Hal']; · rw [hplace_zero]; iexact Hal'
    icases (live_place_pts_tuple_field_acc_read (GF := GF) env root dq vals sized_fields headLay field foff field_ty hwf_v haligned hfield) $$ Htup'' with ⟨%vi, %hvi, Hfld, Hclose_f⟩
    have hveq : vi = v_f := by rw [hval_get] at hvi; cases hvi; rfl
    subst hveq; icases live_place_pts_extract_val_valid env (placeOffset root foff) dq vi field_ty $$ Hfld with ⟨Hfld', #Hv⟩; simp only [hsz_fld, Bool.not_true, Bool.false_eq_true, ↓reduceIte]; rw [hpoff_eq]
    iexists dq, vi; isplitr; { ipureintro; exact ⟨hwf_fld, hno⟩ }; isplitl [Hfld']; { iexact Hfld' }; iintro Hfld''
    ihave Htup''' := Hclose_f $$ Hfld''; ihave Hs' := Hclose_e $$ Htup'''
    isplitr; { apply BI.pure_intro; simp }; isplitl [Hs']; { iexact Hs' }; iexact Hv
  ihave Hld := hload $$ [Hs]; { iframe Hs Hinb }; iapply IrisITree.wpi_wand $$ Hld; iintro %⟨⟨res_v, res_ty⟩, res_th⟩ ⟨%⟨hres_v, hres_ty, hres_th⟩, Hs', #Hv⟩; dsimp only at hres_v hres_ty hres_th ⊢; subst hres_v hres_ty hres_th
  isplitr; { ipureintro; exact ⟨rfl, hwide, hwf_fld⟩ }; isplitl [Hdst]; { iexact Hdst }; isplitr; { iexact Hv }; iintro Hdst'; iexists callers, fr; isplitr; { ipureintro; exact ⟨rfl, rfl⟩ }; iapply Hk $$ Hdst' Hs'

private theorem step_call_1arg_pre_direct {T : Type} [Target T] {hlc : HasLC} {GF : BundledGFunctors} [InvGS_gen hlc GF] [BasicMemGS T GF] [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF]
    (hwide : Target.WidePtrWf T) (env : GlobalEnv (BasicMem T)) (TermPost : TerminationInfo → IProp GF) (tid : ThreadId) (caller_fr : StackFrame (BasicMem T)) (func : Function) (callers : SpecList (StackFrame (BasicMem T)))
    (up : SpecList (ThinPointer (BasicProvenance Unit))) (locs : SpecMap LocalName (ThinPointer (BasicProvenance Unit))) (caller_ret_ptr parg pdst : ThinPointer (BasicProvenance Unit)) (nb : BbName) (ub : Option BbName) (b_cur : BbName) (next_stmt : Int)
    (calleeFn : Function) (calleeName : FnName) (calleePtr : ThinPointer (BasicProvenance Unit)) (argLoc dstLoc c0 : LocalName) (ba : BbName) (bu : Option BbName) (argTy dstTy c0Ty : Ty) (argVal : MrValue)
    (Pre : SpecList (MrValue × Ty) → IProp GF) (Post : MrValue → IProp GF) (_D_dst : IProp GF) (blk : BasicBlock) (hbb : func.blocks.get b_cur = some blk) (hlen_stmts : (next_stmt == blk.statements.len) = true)
    (hterm : blk.terminator = .Call (.Constant (.FnPointer calleeName) (.Ptr .FnPtr)) func.calling_convention [.InPlace (.Local argLoc)] (.Local dstLoc) (some ba) bu) (hfarg : func.locals.get argLoc = some argTy) (hfdst : func.locals.get dstLoc = some dstTy) (hgarg : locs.get argLoc = some parg) (hgdst : locs.get dstLoc = some pdst)
    (hwf_arg : argTy.Wf T env.prog) (_hwf_dst : dstTy.Wf T env.prog) (hCPtr : env.fn_ptrs.get calleeName = some calleePtr) (hCFrom : (env.fnFromPtr (.Ptr (calleePtr.widen none))).run = .ret (.ok calleeFn)) (hCWf : Function.Wf T calleeFn env.prog) (hCLoc : calleeFn.localsValidSize T = true) (hCConv : func.calling_convention = calleeFn.calling_convention)
    (hCRet : calleeFn.locals.get calleeFn.ret = some dstTy) (hCArgs : calleeFn.args = [c0]) (hCA0 : calleeFn.locals.get c0 = some c0Ty) (hcompat_r : checkAbiCompatibility dstTy dstTy = .ret true) (hcompat_a : checkAbiCompatibility argTy c0Ty = .ret true)
    (hd_pre : Pre [(argVal, argTy)] ⊢ WPi embedLangStep tid (ExceptT.run (env.checkValueDerefLang argVal argTy)) @> langH T (threadWP env TermPost) NoErrPost; ⊤{{ _u, Pre [(argVal, argTy)] }}) :
    ▷ (live_place_pts_uninit T env { ptr := pdst.widen none, aligned := true } (.own 1) dstTy ∗ live_place_pts T env { ptr := parg.widen none, aligned := true } (.own 1) argVal argTy ∗
        Pre [(argVal, argTy)] ∗ live_fn_spec env TermPost calleeFn Pre Post ∗
        (∀ ret_val, Post ret_val -∗ live_place_pts_uninit T env { ptr := parg.widen none, aligned := true } (.own 1) argTy -∗ live_place_pts T env { ptr := pdst.widen none, aligned := true } (.own 1) ret_val dstTy -∗
          cfg_region_wp env TermPost tid (fun _ _ => iprop(False)) { stack := (callers ++ [caller_fr]) ++ [⟨func, locs, StackPopAction.BackToCaller (some nb) ub caller_ret_ptr, ba, 0, ()⟩], state := .Enabled, unwind_payloads := up })) ⊢
      cfg_region_wp env TermPost tid (fun _ _ => iprop(False)) { stack := (callers ++ [caller_fr]) ++ [⟨func, locs, StackPopAction.BackToCaller (some nb) ub caller_ret_ptr, b_cur, next_stmt, ()⟩], state := .Enabled, unwind_payloads := up } := by
  iintro ⟨Hund, Hparg, Hpre, #Hcal, Hcont⟩
  iapply (live_wp_call_frame hwide env TermPost tid (fun _ _ => iprop(False)) (callers ++ [caller_fr]) _ up blk calleeName (.Ptr .FnPtr) func.calling_convention [.InPlace (.Local argLoc)] dstLoc ba bu calleeFn calleePtr pdst
    dstTy dstTy Pre Post (Pargs := iprop(live_place_pts T env { ptr := parg.widen none, aligned := true } (.own 1) argVal argTy ∗ Pre [(argVal, argTy)])) (Qargs := iprop(live_place_pts_uninit T env { ptr := parg.widen none, aligned := true } (.own 1) argTy)) (evalArgs := [(argVal, argTy)])) <;>
    (first | exact hbb | exact hlen_stmts | exact hterm | exact hfdst | exact hgdst | exact hCPtr | exact hCFrom | exact hCWf | exact hCLoc | exact hCConv | exact hCRet | rfl | exact hcompat_r | skip)
  · iintro ⟨Hparg, Hpre⟩
    iapply (evalArgsWP_inPlace_local_ptr env TermPost _ argLoc [] _ _ up argTy parg argVal (Pre [(argVal, argTy)])) <;> (first | exact hfarg | exact hgarg | exact hwf_arg | exact hd_pre | skip)
    isplitl [Hparg]; { iexact Hparg }; isplitl [Hpre]; { iexact Hpre }; iintro Hunarg' #Hv' Hpre'; iapply evalArgsWP_nil; isplitr; { ipureintro; exact ⟨rfl, rfl⟩ }; isplitr; { simp [listSep]; isplitr; { iexact Hv' }; iempintro }; isplitl [Hpre']; { iexact Hpre' }; iexact Hunarg'
  · simp [hCArgs]
  · intro loc cval cty hm; simp only [hCArgs, List.zip_cons_cons, List.zip_nil_left, List.mem_cons, List.not_mem_nil, _root_.or_false] at hm; rcases hm with ⟨rfl, rfl, rfl⟩; exact ⟨c0Ty, hCA0, hcompat_a, hwf_arg⟩
  inext; isplitl [Hund]; { iexact Hund }; isplitl [Hparg Hpre]; { iframe Hparg Hpre }; isplitr; { iexact Hcal }; iintro %rv Hunarg' Hpost Hpdst; dsimp only [StackFrame.jumpToBlock]; iapply Hcont $$ Hpost Hunarg' Hpdst

private theorem step_call_2arg_noSafe_direct {T : Type} [Target T] {hlc : HasLC} {GF : BundledGFunctors} [InvGS_gen hlc GF] [BasicMemGS T GF] [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF]
    (hwide : Target.WidePtrWf T) (env : GlobalEnv (BasicMem T)) (TermPost : TerminationInfo → IProp GF) (tid : ThreadId) (caller_fr : StackFrame (BasicMem T)) (func : Function) (callers : SpecList (StackFrame (BasicMem T)))
    (up : SpecList (ThinPointer (BasicProvenance Unit))) (locs : SpecMap LocalName (ThinPointer (BasicProvenance Unit))) (caller_ret_ptr p0 p1 pdst : ThinPointer (BasicProvenance Unit)) (nb : BbName) (ub : Option BbName) (b_cur : BbName) (next_stmt : Int)
    (calleeFn : Function) (calleeName : FnName) (calleePtr : ThinPointer (BasicProvenance Unit)) (arg0 arg1 dstLoc c0 c1 : LocalName) (ba : BbName) (bu : Option BbName) (ty0 ty1 dstTy c0Ty c1Ty : Ty) (v0 v1 : MrValue)
    (Pre : SpecList (MrValue × Ty) → IProp GF) (Post : MrValue → IProp GF) (blk : BasicBlock) (hbb : func.blocks.get b_cur = some blk) (hlen_stmts : (next_stmt == blk.statements.len) = true)
    (hterm : blk.terminator = .Call (.Constant (.FnPointer calleeName) (.Ptr .FnPtr)) func.calling_convention [.InPlace (.Local arg0), .InPlace (.Local arg1)] (.Local dstLoc) (some ba) bu)
    (hf0 : func.locals.get arg0 = some ty0) (hf1 : func.locals.get arg1 = some ty1) (hfdst : func.locals.get dstLoc = some dstTy) (hg0 : locs.get arg0 = some p0) (hg1 : locs.get arg1 = some p1) (hgdst : locs.get dstLoc = some pdst)
    (hwf0 : ty0.Wf T env.prog) (hwf1 : ty1.Wf T env.prog) (hno0 : ty0.hasNoSafePtrs = true) (hno1 : ty1.hasNoSafePtrs = true)
    (hCPtr : env.fn_ptrs.get calleeName = some calleePtr) (hCFrom : (env.fnFromPtr (.Ptr (calleePtr.widen none))).run = .ret (.ok calleeFn)) (hCWf : Function.Wf T calleeFn env.prog) (hCLoc : calleeFn.localsValidSize T = true) (hCConv : func.calling_convention = calleeFn.calling_convention)
    (hCRet : calleeFn.locals.get calleeFn.ret = some dstTy) (hCArgs : calleeFn.args = [c0, c1]) (hCA0 : calleeFn.locals.get c0 = some c0Ty) (hCA1 : calleeFn.locals.get c1 = some c1Ty)
    (hcompat_r : checkAbiCompatibility dstTy dstTy = .ret true) (hcompat0 : checkAbiCompatibility ty0 c0Ty = .ret true) (hcompat1 : checkAbiCompatibility ty1 c1Ty = .ret true) :
    ▷ (live_place_pts_uninit T env { ptr := pdst.widen none, aligned := true } (.own 1) dstTy ∗ live_place_pts T env { ptr := p0.widen none, aligned := true } (.own 1) v0 ty0 ∗ live_place_pts T env { ptr := p1.widen none, aligned := true } (.own 1) v1 ty1 ∗
        Pre [(v0, ty0), (v1, ty1)] ∗ live_fn_spec env TermPost calleeFn Pre Post ∗
        (∀ ret_val, Post ret_val -∗ live_place_pts_uninit T env { ptr := p0.widen none, aligned := true } (.own 1) ty0 -∗ live_place_pts_uninit T env { ptr := p1.widen none, aligned := true } (.own 1) ty1 -∗ live_place_pts T env { ptr := pdst.widen none, aligned := true } (.own 1) ret_val dstTy -∗
          cfg_region_wp env TermPost tid (fun _ _ => iprop(False)) { stack := (callers ++ [caller_fr]) ++ [⟨func, locs, StackPopAction.BackToCaller (some nb) ub caller_ret_ptr, ba, 0, ()⟩], state := .Enabled, unwind_payloads := up })) ⊢
      cfg_region_wp env TermPost tid (fun _ _ => iprop(False)) { stack := (callers ++ [caller_fr]) ++ [⟨func, locs, StackPopAction.BackToCaller (some nb) ub caller_ret_ptr, b_cur, next_stmt, ()⟩], state := .Enabled, unwind_payloads := up } := by
  iintro ⟨Hund, Hp0, Hp1, Hpre, #Hcal, Hcont⟩
  iapply (live_wp_call_frame hwide env TermPost tid (fun _ _ => iprop(False)) (callers ++ [caller_fr]) _ up blk calleeName (.Ptr .FnPtr) func.calling_convention [.InPlace (.Local arg0), .InPlace (.Local arg1)] dstLoc ba bu calleeFn calleePtr pdst
    dstTy dstTy Pre Post (Pargs := iprop(live_place_pts T env { ptr := p0.widen none, aligned := true } (.own 1) v0 ty0 ∗ live_place_pts T env { ptr := p1.widen none, aligned := true } (.own 1) v1 ty1 ∗ Pre [(v0, ty0), (v1, ty1)]))
    (Qargs := iprop(live_place_pts_uninit T env { ptr := p0.widen none, aligned := true } (.own 1) ty0 ∗ live_place_pts_uninit T env { ptr := p1.widen none, aligned := true } (.own 1) ty1)) (evalArgs := [(v0, ty0), (v1, ty1)])) <;>
    (first | exact hbb | exact hlen_stmts | exact hterm | exact hfdst | exact hgdst | exact hCPtr | exact hCFrom | exact hCWf | exact hCLoc | exact hCConv | exact hCRet | rfl | exact hcompat_r | skip)
  · iintro ⟨Hp0, Hp1, Hpre⟩
    iapply (evalArgsWP_inPlace_local_noSafePtrs env TermPost _ arg0 [.InPlace (.Local arg1)] _ _ up ty0 p0 v0) <;> (first | exact hf0 | exact hg0 | exact hwf0 | exact hno0 | skip); isplitl [Hp0]; { iexact Hp0 }; iintro Hun0' #Hv0'
    iapply (evalArgsWP_inPlace_local_noSafePtrs env TermPost _ arg1 [] _ _ up ty1 p1 v1) <;> (first | exact hf1 | exact hg1 | exact hwf1 | exact hno1 | skip); isplitl [Hp1]; { iexact Hp1 }; iintro Hun1' #Hv1'; iapply evalArgsWP_nil; isplitr; { ipureintro; exact ⟨rfl, rfl⟩ }
    isplitr; { simp [listSep]; isplitr; { iexact Hv0' }; isplitr; { iexact Hv1' }; iempintro }; isplitl [Hpre]; { iexact Hpre }; isplitl [Hun0']; { iexact Hun0' }; iexact Hun1'
  · simp [hCArgs]
  · intro loc cval cty hm; simp only [hCArgs, List.zip_cons_cons, List.zip_nil_left, List.mem_cons, List.not_mem_nil, _root_.or_false] at hm; rcases hm with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
    · exact ⟨c0Ty, hCA0, hcompat0, hwf0⟩
    · exact ⟨c1Ty, hCA1, hcompat1, hwf1⟩
  inext; isplitl [Hund]; { iexact Hund }; isplitl [Hp0 Hp1 Hpre]; { iframe Hp0 Hp1 Hpre }; isplitr; { iexact Hcal }; iintro %rv ⟨Hun0', Hun1'⟩ Hpost Hpdst; dsimp only [StackFrame.jumpToBlock]; iapply Hcont $$ Hpost Hun0' Hun1' Hpdst

private theorem live_wp_assign_transmute_local_generic {T : Type} [Target T] {hlc : HasLC} {GF : BundledGFunctors} [InvGS_gen hlc GF] [BasicMemGS T GF] [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF]
    (hwide : Target.WidePtrWf T) (env : GlobalEnv (BasicMem T)) (TermPost : TerminationInfo → IProp GF) (tid : ThreadId) (exits : BbName → Thread (BasicMem T) → IProp GF) (callers : SpecList (StackFrame (BasicMem T)))
    (fr : StackFrame (BasicMem T)) (up : SpecList (ThinPointer (BasicProvenance Unit))) (blk : BasicBlock) (dst src : LocalName) (srcTy dstTy : Ty) (sz : Size) (al_s al_d : Align)
    (dst_ptr src_ptr : ThinPointer (BasicProvenance Unit)) (dq_src : DFrac) (inVal outVal : MrValue) (bs : List (AbstractByte (BasicProvenance Unit))) (D_src D_dst : IProp GF)
    (hblk : fr.func.blocks.get fr.next_block = some blk) (hne : (fr.next_stmt == blk.statements.len) = false)
    (hstmt : blk.statements.indexAtM fr.next_stmt = .ret (.Assign (.Local dst) (.UnOp (.Cast (.Transmute dstTy)) (.Load (.Local src)))))
    (hfdst : fr.func.locals.get dst = some dstTy) (hdst : fr.locals.get dst = some dst_ptr) (hfsrc : fr.func.locals.get src = some srcTy) (hsrc : fr.locals.get src = some src_ptr)
    (hwf_dst : dstTy.Wf T env.prog) (hwf_src : srcTy.Wf T env.prog) (hlay_s : srcTy.layout? T = some (.Sized sz al_s)) (hlay_d : dstTy.layout? T = some (.Sized sz al_d))
    (henc : srcTy.encode T inVal = .ret bs) (hdec : OptionT.run (@Ty.decode T _ (BasicProvenance Unit) instBEqProd dstTy bs) = .ret (some outVal))
    (hd_src : val_valid T env inVal srcTy ∗ D_src ⊢ WPi embedLangStep tid (ExceptT.run (env.checkValueDerefLang inVal srcTy)) @> langH T (threadWP env TermPost) NoErrPost; ⊤{{ _u, val_valid T env inVal srcTy ∗ D_src }})
    (hd_dst : D_dst ⊢ WPi embedLangStep tid (ExceptT.run (env.checkValueDerefLang outVal dstTy)) @> langH T (threadWP env TermPost) NoErrPost; ⊤{{ _u, D_dst }}) (hval_out : D_dst ⊢ val_valid T env outVal dstTy ∗ D_dst) :
    ▷ (live_place_pts_uninit T env { ptr := dst_ptr.widen none, aligned := true } (.own 1) dstTy ∗ live_place_pts T env { ptr := src_ptr.widen none, aligned := true } dq_src inVal srcTy ∗ D_src ∗ D_dst ∗
      (live_place_pts T env { ptr := dst_ptr.widen none, aligned := true } (.own 1) outVal dstTy -∗ live_place_pts T env { ptr := src_ptr.widen none, aligned := true } dq_src inVal srcTy -∗ D_src -∗ D_dst -∗
        cfg_region_wp env TermPost tid exits { stack := callers ++ [{ fr with next_stmt := fr.next_stmt + 1 }], state := .Enabled, unwind_payloads := up })) ⊢
      cfg_region_wp env TermPost tid exits { stack := callers ++ [fr], state := .Enabled, unwind_payloads := up } := by
  refine live_wp_assign_place_uninit env TermPost tid exits callers fr up blk (.Local dst) (.UnOp (.Cast (.Transmute dstTy)) (.Load (.Local src))) _ hblk hne hstmt ?_
  iintro ⟨Hdst, Hsrc, HDs, HDd, Hk⟩; ihave Hpl := wpi_evalPlace_local_pure env TermPost tid callers fr up dst dstTy dst_ptr hfdst hdst; iapply IrisITree.wpi_wand $$ Hpl; iintro %res %hres; subst hres; dsimp only; iclear Hpl
  apply (iwp_evalValue_unOp_cast_transmute (threadWP env TermPost) NoErrPost tid); iintro ⟨⟨⟨⟨Hdst, Hsrc⟩, HDs⟩, HDd⟩, Hk⟩
  icases live_place_pts_extract_val_valid env { ptr := src_ptr.widen none, aligned := true } dq_src inVal srcTy $$ Hsrc with ⟨Hsrc, #Hv_in⟩
  ihave Hld := iwp_evalValue_load_local_live (threadWP env TermPost) NoErrPost tid { stack := callers ++ [fr], state := .Enabled, unwind_payloads := up } env fr src srcTy src_ptr dq_src inVal iprop(val_valid T env inVal srcTy ∗ D_src) (Thread.curFrame_append_singleton callers fr .Enabled up) hfsrc hsrc hwf_src hd_src $$ [Hsrc HDs]; · iframe Hsrc Hv_in HDs
  iapply IrisITree.wpi_wand $$ Hld; iintro %res_s ⟨%hres_s, Hsrc', ⟨_, HDs'⟩⟩; subst hres_s; dsimp only; icases hval_out $$ HDd with ⟨#Hv_out, HDd'⟩
  iexists al_s, al_d, sz, bs, outVal, D_dst; isplitr; { ipureintro; exact ⟨Ty.layout_eq_ret_of_layout? T srcTy (.Sized sz al_s) hlay_s, Ty.layout_eq_ret_of_layout? T dstTy (.Sized sz al_d) hlay_d, henc, ty_decode_basicProv_to_mem _ _ _ hdec, hd_dst⟩ }
  isplitr; { iexact Hv_out }; isplitl [HDd']; { iexact HDd' }; iintro ⟨#Hv_out2, HDd''⟩; isplitr; { ipureintro; exact ⟨rfl, hwide, hwf_dst⟩ }; isplitl [Hdst]; { iexact Hdst }; isplitr; { iexact Hv_out2 }; iintro Hdst'; iexists callers, fr; isplitr; { ipureintro; exact ⟨rfl, rfl⟩ }; iapply Hk $$ Hdst' Hsrc' HDs' HDd''

private theorem step_opt_validate_local_noSafe
    {T : Type} [Target T] {hlc : HasLC} {GF : BundledGFunctors} [InvGS_gen hlc GF] [BasicMemGS T GF] [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF] (hwide : Target.WidePtrWf T)
    (env : GlobalEnv (BasicMem T)) (TermPost : TerminationInfo → IProp GF) (tid : ThreadId) (exits : BbName → Thread (BasicMem T) → IProp GF) (callers : SpecList (StackFrame (BasicMem T))) (fr : StackFrame (BasicMem T)) (up : SpecList (ThinPointer (BasicProvenance Unit))) (retag : Bool) (pre post : SpecList Statement) (term : Terminator) (kind : BbKind) (loc : LocalName) (ty : Ty) (p : ThinPointer (BasicProvenance Unit)) (v : MrValue)
    (hblk : fr.func.blocks.get fr.next_block = some ⟨pre ++ (if retag then [.Validate (.Local loc) false] else []) ++ post, term, kind⟩) (hn : fr.next_stmt = pre.length) (hfloc : fr.func.locals.get loc = some ty) (hloc : fr.locals.get loc = some p) (hwf : ty.Wf T env.prog) (hno : ty.hasNoSafePtrs = true) :
    (live_place_pts T env { ptr := p.widen none, aligned := true } (.own 1) v ty ∗
      (live_place_pts T env { ptr := p.widen none, aligned := true } (.own 1) v ty -∗
        cfg_region_wp env TermPost tid exits { stack := callers ++ [{ fr with next_stmt := pre.length + (if retag then 1 else 0) }], state := .Enabled, unwind_payloads := up })) ⊢
      cfg_region_wp env TermPost tid exits { stack := callers ++ [fr], state := .Enabled, unwind_payloads := up } := by
  have hd : val_valid T env v ty ⊢ WPi embedLangStep tid (ExceptT.run (env.checkValueDerefLang v ty)) @> langH T (threadWP env TermPost) NoErrPost; ⊤{{ _u, val_valid T env v ty }} := by
    iintro #Hv; ihave Hdf := iwp_checkValueDerefLang_of_noSafePtrs (threadWP env TermPost) NoErrPost tid (Ms := ⊤) env v ty hno $$ Hv; iapply IrisITree.wpi_wand $$ Hdf; iintro %_ _; iexact Hv
  iintro ⟨Hp, Hk⟩; icases live_place_pts_extract_val_valid env { ptr := p.widen none, aligned := true } (.own 1) v ty $$ Hp with ⟨Hp, #Hv⟩
  iapply (step_opt_validate_local_ptr hwide env TermPost tid exits callers fr up retag pre post term kind loc ty p v (val_valid T env v ty) hblk hn hfloc hloc hwf hd)
  isplitl [Hp]; { iexact Hp }; isplitr; { iexact Hv }; iintro Hp _; iapply Hk $$ Hp

private theorem live_wp_assign_intToInt_getDiscriminant_local_uninit
    {T : Type} [Target T] {hlc : HasLC} {GF : BundledGFunctors} [InvGS_gen hlc GF] [BasicMemGS T GF] [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF] (hwide : Target.WidePtrWf T)
    (env : GlobalEnv (BasicMem T)) (TermPost : TerminationInfo → IProp GF) (tid : ThreadId) (exits : BbName → Thread (BasicMem T) → IProp GF) (callers : SpecList (StackFrame (BasicMem T))) (fr : StackFrame (BasicMem T)) (up : SpecList (ThinPointer (BasicProvenance Unit))) (blk : BasicBlock) (dst src : LocalName)
    (variants : SpecMap Int Variant) (discr_ty : IntType) (disc : Discriminator) (size : Size) (align : Align) (dst_ptr src_ptr : ThinPointer (BasicProvenance Unit)) (dq : DFrac) (d : Int) (data : MrValue)
    (hblk : fr.func.blocks.get fr.next_block = some blk) (hne : (fr.next_stmt == blk.statements.len) = false)
    (hstmt : blk.statements.indexAtM fr.next_stmt = .ret (.Assign (.Local dst) (.UnOp (.Cast (.IntToInt discr_ty)) (.GetDiscriminant (.Local src)))))
    (hfdst : fr.func.locals.get dst = some (.Int discr_ty)) (hdst : fr.locals.get dst = some dst_ptr)
    (hfsrc : fr.func.locals.get src = some (.Enum variants discr_ty disc size align)) (hsrc : fr.locals.get src = some src_ptr)
    (hwf_dst : (Ty.Int discr_ty).Wf T env.prog) (hwf_src : (Ty.Enum variants discr_ty disc size align).Wf T env.prog)
    (hrep : discr_ty.canRepresent d = true) (hsz_s : SpecInt.inBounds size.bytes .Signed (Target.ptrSize T) = true)
    (haddr_u : SpecInt.inBounds src_ptr.addr .Unsigned (Target.ptrSize T) = true) (hend_u : SpecInt.inBounds (src_ptr.addr + size.bytes) .Unsigned (Target.ptrSize T) = true) :
    let src_p : MrPlace := { ptr := src_ptr.widen none, aligned := true }
    let enumTy := Ty.Enum variants discr_ty disc size align
    ▷ (live_place_pts_uninit T env { ptr := dst_ptr.widen none, aligned := true } (.own 1) (.Int discr_ty) ∗
      live_place_pts T env src_p dq (.Variant d data) enumTy ∗ live_place_inbounds T src_p size ∗
      (live_place_pts T env { ptr := dst_ptr.widen none, aligned := true } (.own 1) (.Int d) (.Int discr_ty) -∗
        live_place_pts T env src_p dq (.Variant d data) enumTy -∗ live_place_inbounds T src_p size -∗
        cfg_region_wp env TermPost tid exits { stack := callers ++ [{ fr with next_stmt := fr.next_stmt + 1 }], state := .Enabled, unwind_payloads := up })) ⊢
      cfg_region_wp env TermPost tid exits { stack := callers ++ [fr], state := .Enabled, unwind_payloads := up } := by
  intro src_p enumTy; refine live_wp_assign_place_uninit env TermPost tid exits callers fr up blk (.Local dst) (.UnOp (.Cast (.IntToInt discr_ty)) (.GetDiscriminant (.Local src))) _ hblk hne hstmt ?_
  iintro ⟨Hdst, Hsrc, #Hinb, Hk⟩; ihave Hpl := wpi_evalPlace_local_pure env TermPost tid callers fr up dst (.Int discr_ty) dst_ptr hfdst hdst; iapply IrisITree.wpi_wand $$ Hpl; iintro %res %hres; subst hres; dsimp only
  have hgd : (live_place_pts T env src_p dq (.Variant d data) enumTy ∗ live_place_inbounds T src_p size ⊢ WPi (embedLangStep tid (({ stack := callers ++ [fr], state := .Enabled, unwind_payloads := up } : Thread (BasicMem T)).evalValueLang env (.UnOp (.Cast (.IntToInt discr_ty)) (.GetDiscriminant (.Local src)))).run) @> langH T (threadWP env TermPost) NoErrPost; ⊤ {{ fun ((val, th') : (Value (Memory.Provenance (BasicMem T)) × Ty) × Thread (BasicMem T)) => iprop(⌜val.1 = .Int d ∧ val.2 = .Int discr_ty ∧ th' = { stack := callers ++ [fr], state := .Enabled, unwind_payloads := up }⌝ ∗ live_place_pts T env src_p dq (.Variant d data) enumTy) }}) := by
    apply (iwp_evalValue_unOp_cast_intToInt (threadWP env TermPost) NoErrPost tid); apply (iwp_evalValue_getDiscriminant_live (threadWP env TermPost) NoErrPost tid)
    iintro ⟨Hsrc, #Hinb⟩; ihave Hpl_s := wpi_evalPlace_local_pure env TermPost tid callers fr up src enumTy src_ptr hfsrc hsrc; iapply IrisITree.wpi_wand $$ Hpl_s; iintro %res_s %hres_s; subst hres_s; dsimp only
    iexists variants, discr_ty, disc, size, align, dq, d, data; isplitr; { apply BI.pure_intro; exact ⟨rfl, hwf_src, hsz_s, by simpa [src_p, ThinPointer.widen] using haddr_u, by simpa [src_p, ThinPointer.widen] using hend_u⟩ }
    isplitl [Hsrc]; { iexact Hsrc }; isplitr; { iexact Hinb }; iintro Hsrc'; iexists d; isplitr; { apply BI.pure_intro; rfl }
    rw [bringInBounds_eq_of_canRepresent discr_ty d hrep]; isplitr; { apply BI.pure_intro; simp }; iexact Hsrc'
  ihave Hld := hgd $$ [Hsrc]; { iframe Hsrc Hinb }; iapply IrisITree.wpi_wand $$ Hld; iintro %⟨⟨res_v, res_ty⟩, res_th⟩ ⟨%⟨hres_v, hres_ty, hres_th⟩, Hsrc'⟩; dsimp only at hres_v hres_ty hres_th ⊢; subst hres_v hres_ty hres_th
  isplitr; { ipureintro; exact ⟨rfl, hwide, hwf_dst⟩ }; isplitl [Hdst]; { iexact Hdst }; isplitr
  · unfold val_valid IntType.canRepresent; ipureintro; exact hrep
  · iintro Hdst'; iexists callers, fr; isplitr; { ipureintro; exact ⟨rfl, rfl⟩ }; iapply Hk $$ Hdst' Hsrc' Hinb

/-- `NonZeroU64::new` (`containers mono #2`, `bbs=1`): transmutes `u64` into `Option<NonZeroU64>` (with optional `.Validate (.Local ret) false`). -/
theorem live_fn_spec_nonZeroU64_new {T : Type} [Target T] {hlc : HasLC} {GF : BundledGFunctors} [InvGS_gen hlc GF] [BasicMemGS T GF] [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF]
    (hwide : Target.WidePtrWf T) (env : GlobalEnv (BasicMem T)) (TermPost : TerminationInfo → IProp GF) (func : Function) (ret a0 tmp : LocalName) (b0 : BbName) (u64Ty optNzTy : Ty) (sz : Size) (al_u al_o : Align)
    (n : Int) (outVal : MrValue) (bs : List (AbstractByte (BasicProvenance Unit))) (retagRet : Bool) (hwf : func.Wf T env.prog) (hargs : func.args = [a0]) (hret : func.ret = ret) (hstart : func.start = b0)
    (hdist_tr : tmp ≠ ret) (hdist_ta : tmp ≠ a0) (hfret : func.locals.get ret = some optNzTy) (hfa0 : func.locals.get a0 = some u64Ty) (hftmp : func.locals.get tmp = some u64Ty)
    (hlay_u : u64Ty.layout? T = some (.Sized sz al_u)) (hlay_o : optNzTy.layout? T = some (.Sized sz al_o)) (hno_u : u64Ty.hasNoSafePtrs = true) (hno_o : optNzTy.hasNoSafePtrs = true)
    (henc : u64Ty.encode T (.Int n) = .ret bs) (hdec : OptionT.run (@Ty.decode T _ (BasicProvenance Unit) instBEqProd optNzTy bs) = .ret (some outVal)) (hval_out : ⊢@{IProp GF} val_valid T env outVal optNzTy)
    (hbb0 : func.blocks.get b0 = some ⟨[.Validate (.Local a0) true, .StorageLive tmp, .Assign (.Local tmp) (.Load (.Local a0)), .Assign (.Local ret) (.UnOp (.Cast (.Transmute optNzTy)) (.Load (.Local tmp)))] ++ (if retagRet then [.Validate (.Local ret) false] else []) ++ [.StorageDead tmp], .Return, .Regular⟩) :
    ⊢ live_fn_spec env TermPost func (fun args => iprop(⌜args = [(.Int n, u64Ty)]⌝)) (fun ret_val => iprop(⌜ret_val = outVal⌝)) := by
  have hwf_u := (Function.wf_locals_get hwf hfa0).1; have hwf_o := (Function.wf_locals_get hwf hfret).1; have hsz_u := ty_wf_layout_sized_validSize T env.prog u64Ty sz al_u hwf_u hlay_u
  iapply (enter_1arg_fn_spec_ctx env TermPost func ret a0 b0 u64Ty optNzTy sz sz al_u al_o (.Int n) _ _ iprop(emp) iprop(emp) hargs hret hstart hfret hfa0 hlay_u hlay_o (fun _ => by iintro %h0; subst h0; isplitr; { ipureintro; rfl }; iempintro))
  · intro tid callers caller_fr nb ub caller_ret_ptr up fr_locals ret_ptr p0 id_ret id0 hprov_ret hprov0 hsorted hperm0; iintro ⟨_, _, Htok_ret, Hun_ret, Htok0, Hp0, HdstU, Hcont⟩
    iapply (live_wp_validate_local_noSafePtrs hwide env TermPost _ _ _ _ up _ a0 true u64Ty p0 (.Int n)) <;> (first | exact hbb0 | rfl | exact hfa0 | exact sm_get_of_perm_sorted hsorted hperm0 (by simp) | exact hwf_u | exact hno_u | skip)
    inext; isplitl [Hp0]; { iexact Hp0 }; iintro Hp0
    iapply (step_live_load_noSafe hwide env TermPost tid (callers ++ [caller_fr]) func fr_locals (.BackToCaller (some nb) ub caller_ret_ptr) up tmp a0 p0 u64Ty (.Int n) sz al_u b0 _ [(ret, ret_ptr), (a0, p0)]) <;> (first | exact hbb0 | rfl | exact hftmp | exact hfa0 | exact hlay_u | exact hsz_u | exact hwf_u | exact hno_u | exact hsorted | exact hperm0 | (intro _ hm; simp [hdist_tr, hdist_ta] at hm) | (simp; done) | skip)
    isplitl [Hp0]; { iexact Hp0 }; iintro %ptmp %idtmp %locs1 %⟨hprov_tmp, hsorted1, hperm1⟩ Htok_tmp Hptmp Hp0; dsimp only; rw [show (0 + 1 + 1 + 1 : Int) = 3 from rfl]
    have hd_u : val_valid T env (.Int n) u64Ty ∗ iprop(emp : IProp GF) ⊢ WPi embedLangStep tid (ExceptT.run (env.checkValueDerefLang (.Int n) u64Ty)) @> langH T (threadWP env TermPost) NoErrPost; ⊤{{ _u, val_valid T env (.Int n) u64Ty ∗ emp }} := by
      iintro ⟨#Hv, _⟩; ihave Hdf := iwp_checkValueDerefLang_of_noSafePtrs (threadWP env TermPost) NoErrPost tid (Ms := ⊤) env (.Int n) u64Ty hno_u $$ Hv; iapply IrisITree.wpi_wand $$ Hdf; iintro %_ _; isplitr; { iexact Hv }; iempintro
    have hd_o : iprop(emp : IProp GF) ⊢ WPi embedLangStep tid (ExceptT.run (env.checkValueDerefLang outVal optNzTy)) @> langH T (threadWP env TermPost) NoErrPost; ⊤{{ _u, emp }} := by
      iintro _; iapply (iwp_checkValueDerefLang_of_noSafePtrs (threadWP env TermPost) NoErrPost tid (Ms := ⊤) env outVal optNzTy hno_o); iapply hval_out
    have hv_o : iprop(emp : IProp GF) ⊢ val_valid T env outVal optNzTy ∗ emp := by iintro _; isplitr; { iapply hval_out }; iempintro
    iapply (live_wp_assign_transmute_local_generic hwide env TermPost _ _ _ _ up _ ret tmp u64Ty optNzTy sz al_u al_o ret_ptr ptmp (.own 1) (.Int n) outVal bs iprop(emp) iprop(emp)) <;>
      (first | exact hbb0 | rfl | exact hfret | exact sm_get_of_perm_sorted hsorted1 hperm1 (by simp) | exact hftmp | exact sm_get_of_perm_sorted hsorted1 hperm1 (by simp) | exact hwf_o | exact hwf_u | exact hlay_u | exact hlay_o | exact henc | exact hdec | exact hd_u | exact hd_o | exact hv_o | skip)
    inext; isplitl [Hun_ret]; { iexact Hun_ret }; isplitl [Hptmp]; { iexact Hptmp }; isplitr; { iempintro }; isplitr; { iempintro }; iintro Hpret Hptmp _ _; dsimp only
    let preStmts : SpecList Statement := [.Validate (.Local a0) true, .StorageLive tmp, .Assign (.Local tmp) (.Load (.Local a0)), .Assign (.Local ret) (.UnOp (.Cast (.Transmute optNzTy)) (.Load (.Local tmp)))]
    iapply (step_opt_validate_local_noSafe hwide env TermPost tid (fun _ _ => iprop(False)) _ _ up retagRet preStmts [.StorageDead tmp] .Return .Regular ret optNzTy ret_ptr outVal) <;>
      (first | exact (by simp [preStmts, List.append_assoc]; exact hbb0) | rfl | exact hfret | exact sm_get_of_perm_sorted hsorted1 hperm1 (by simp) | exact hwf_o | exact hno_o | skip)
    isplitl [Hpret]; { iexact Hpret }; iintro Hpret; dsimp only
    iapply (step_dead_pts env TermPost tid (callers ++ [caller_fr]) func locs1 (.BackToCaller (some nb) ub caller_ret_ptr) up tmp ptmp u64Ty (.Int n) idtmp sz al_u b0 _ [(ret, ret_ptr), (a0, p0)]) <;>
      (first | exact hbb0 | cases retagRet <;> rfl | exact hftmp | exact hlay_u | exact hprov_tmp | exact hsorted1 | exact hperm1 | skip)
    isplitl [Htok_tmp]; { iexact Htok_tmp }; isplitl [Hptmp]; { iexact Hptmp }; iintro %locs2 %⟨hsorted2, hperm2⟩
    iapply (step_ret_1arg hwide env TermPost tid caller_fr func callers up ret a0 ret_ptr p0 caller_ret_ptr nb ub u64Ty optNzTy (.Int n) outVal id_ret id0 sz sz al_u al_o b0 _ locs2 hret hfret hfa0 hlay_u hlay_o hno_o hwf_o hprov_ret hprov0 hsorted2 hperm2 _ hbb0 (by cases retagRet <;> rfl) rfl); iframe Htok_ret Hpret Htok0 Hp0 HdstU Hcont
  · iempintro

/-- `NonZeroU64::get` (`containers mono #4` / `arc #184`, `bbs=1`): transmutes `NonZeroU64` into `u64` (with optional `.Validate (.Local tmp) false`). -/
theorem live_fn_spec_nonZeroU64_get {T : Type} [Target T] {hlc : HasLC} {GF : BundledGFunctors} [InvGS_gen hlc GF] [BasicMemGS T GF] [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF]
    (hwide : Target.WidePtrWf T) (env : GlobalEnv (BasicMem T)) (TermPost : TerminationInfo → IProp GF) (func : Function) (ret a0 tmp : LocalName) (b0 : BbName) (nzTy u64Ty : Ty) (sz : Size) (al_n al_u : Align)
    (inVal : MrValue) (n : Int) (bs : List (AbstractByte (BasicProvenance Unit))) (retagTmp : Bool) (hwf : func.Wf T env.prog) (hargs : func.args = [a0]) (hret : func.ret = ret) (hstart : func.start = b0)
    (hdist_tr : tmp ≠ ret) (hdist_ta : tmp ≠ a0) (hfret : func.locals.get ret = some u64Ty) (hfa0 : func.locals.get a0 = some nzTy) (hftmp : func.locals.get tmp = some nzTy)
    (hlay_n : nzTy.layout? T = some (.Sized sz al_n)) (hlay_u : u64Ty.layout? T = some (.Sized sz al_u)) (hno_n : nzTy.hasNoSafePtrs = true) (hno_u : u64Ty.hasNoSafePtrs = true)
    (henc : nzTy.encode T inVal = .ret bs) (hdec : OptionT.run (@Ty.decode T _ (BasicProvenance Unit) instBEqProd u64Ty bs) = .ret (some (.Int n))) (hval_u : ⊢@{IProp GF} val_valid T env (.Int n) u64Ty)
    (hbb0 : func.blocks.get b0 = some ⟨[.Validate (.Local a0) true, .StorageLive tmp, .Assign (.Local tmp) (.Load (.Local a0))] ++ (if retagTmp then [.Validate (.Local tmp) false] else []) ++ [.Assign (.Local ret) (.UnOp (.Cast (.Transmute u64Ty)) (.Load (.Local tmp))), .StorageDead tmp], .Return, .Regular⟩) :
    ⊢ live_fn_spec env TermPost func (fun args => iprop(⌜args = [(inVal, nzTy)]⌝)) (fun ret_val => iprop(⌜ret_val = .Int n⌝)) := by
  have hwf_n := (Function.wf_locals_get hwf hfa0).1; have hwf_u := (Function.wf_locals_get hwf hfret).1; have hsz_n := ty_wf_layout_sized_validSize T env.prog nzTy sz al_n hwf_n hlay_n
  iapply (enter_1arg_fn_spec_ctx env TermPost func ret a0 b0 nzTy u64Ty sz sz al_n al_u inVal _ _ iprop(emp) iprop(emp) hargs hret hstart hfret hfa0 hlay_n hlay_u (fun _ => by iintro %h0; subst h0; isplitr; { ipureintro; rfl }; iempintro))
  · intro tid callers caller_fr nb ub caller_ret_ptr up fr_locals ret_ptr p0 id_ret id0 hprov_ret hprov0 hsorted hperm0; iintro ⟨_, _, Htok_ret, Hun_ret, Htok0, Hp0, HdstU, Hcont⟩
    iapply (live_wp_validate_local_noSafePtrs hwide env TermPost _ _ _ _ up _ a0 true nzTy p0 inVal) <;> (first | exact hbb0 | rfl | exact hfa0 | exact sm_get_of_perm_sorted hsorted hperm0 (by simp) | exact hwf_n | exact hno_n | skip)
    inext; isplitl [Hp0]; { iexact Hp0 }; iintro Hp0
    iapply (step_live_load_noSafe hwide env TermPost tid (callers ++ [caller_fr]) func fr_locals (.BackToCaller (some nb) ub caller_ret_ptr) up tmp a0 p0 nzTy inVal sz al_n b0 _ [(ret, ret_ptr), (a0, p0)]) <;> (first | exact hbb0 | rfl | exact hftmp | exact hfa0 | exact hlay_n | exact hsz_n | exact hwf_n | exact hno_n | exact hsorted | exact hperm0 | (intro _ hm; simp [hdist_tr, hdist_ta] at hm) | (simp; done) | skip)
    isplitl [Hp0]; { iexact Hp0 }; iintro %ptmp %idtmp %locs1 %⟨hprov_tmp, hsorted1, hperm1⟩ Htok_tmp Hptmp Hp0; dsimp only
    let preStmts : SpecList Statement := [.Validate (.Local a0) true, .StorageLive tmp, .Assign (.Local tmp) (.Load (.Local a0))]
    iapply (step_opt_validate_local_noSafe hwide env TermPost tid (fun _ _ => iprop(False)) _ _ up retagTmp preStmts [.Assign (.Local ret) (.UnOp (.Cast (.Transmute u64Ty)) (.Load (.Local tmp))), .StorageDead tmp] .Return .Regular tmp nzTy ptmp inVal) <;>
      (first | exact (by simp [preStmts, List.append_assoc]; exact hbb0) | rfl | exact hftmp | exact sm_get_of_perm_sorted hsorted1 hperm1 (by simp) | exact hwf_n | exact hno_n | skip)
    isplitl [Hptmp]; { iexact Hptmp }; iintro Hptmp; dsimp only
    have hd_n : val_valid T env inVal nzTy ∗ iprop(emp : IProp GF) ⊢ WPi embedLangStep tid (ExceptT.run (env.checkValueDerefLang inVal nzTy)) @> langH T (threadWP env TermPost) NoErrPost; ⊤{{ _u, val_valid T env inVal nzTy ∗ emp }} := by
      iintro ⟨#Hv, _⟩; ihave Hdf := iwp_checkValueDerefLang_of_noSafePtrs (threadWP env TermPost) NoErrPost tid (Ms := ⊤) env inVal nzTy hno_n $$ Hv; iapply IrisITree.wpi_wand $$ Hdf; iintro %_ _; isplitr; { iexact Hv }; iempintro
    have hd_u : iprop(emp : IProp GF) ⊢ WPi embedLangStep tid (ExceptT.run (env.checkValueDerefLang (.Int n) u64Ty)) @> langH T (threadWP env TermPost) NoErrPost; ⊤{{ _u, emp }} := by
      iintro _; iapply (iwp_checkValueDerefLang_of_noSafePtrs (threadWP env TermPost) NoErrPost tid (Ms := ⊤) env (.Int n) u64Ty hno_u); iapply hval_u
    have hv_u : iprop(emp : IProp GF) ⊢ val_valid T env (.Int n) u64Ty ∗ emp := by iintro _; isplitr; { iapply hval_u }; iempintro
    iapply (live_wp_assign_transmute_local_generic hwide env TermPost _ _ _ _ up _ ret tmp nzTy u64Ty sz al_n al_u ret_ptr ptmp (.own 1) inVal (.Int n) bs iprop(emp) iprop(emp)) <;>
      (first | exact hbb0 | (cases retagTmp <;> rfl) | exact hfret | exact sm_get_of_perm_sorted hsorted1 hperm1 (by simp) | exact hftmp | exact sm_get_of_perm_sorted hsorted1 hperm1 (by simp) | exact hwf_u | exact hwf_n | exact hlay_n | exact hlay_u | exact henc | exact hdec | exact hd_n | exact hd_u | exact hv_u | skip)
    inext; isplitl [Hun_ret]; { iexact Hun_ret }; isplitl [Hptmp]; { iexact Hptmp }; isplitr; { iempintro }; isplitr; { iempintro }; iintro Hpret Hptmp _ _; dsimp only
    iapply (step_dead_pts env TermPost tid (callers ++ [caller_fr]) func locs1 (.BackToCaller (some nb) ub caller_ret_ptr) up tmp ptmp nzTy inVal idtmp sz al_n b0 _ [(ret, ret_ptr), (a0, p0)]) <;>
      (first | exact hbb0 | cases retagTmp <;> rfl | exact hftmp | exact hlay_n | exact hprov_tmp | exact hsorted1 | exact hperm1 | skip)
    isplitl [Htok_tmp]; { iexact Htok_tmp }; isplitl [Hptmp]; { iexact Hptmp }; iintro %locs2 %⟨hsorted2, hperm2⟩
    iapply (step_ret_1arg hwide env TermPost tid caller_fr func callers up ret a0 ret_ptr p0 caller_ret_ptr nb ub nzTy u64Ty inVal (.Int n) id_ret id0 sz sz al_n al_u b0 _ locs2 hret hfret hfa0 hlay_n hlay_u hno_u hwf_u hprov_ret hprov0 hsorted2 hperm2 _ hbb0 (by cases retagTmp <;> rfl) rfl); iframe Htok_ret Hpret Htok0 Hp0 HdstU Hcont
  · iempintro

/-- `Option::unwrap` (`containers #12` / `arc #143`, `bbs=8`): unwraps `Some(v)`, handles `IntToInt (GetDiscriminant)` + direct `Switch` to `b_some` (keeping `t2` live until `.Return`) + optional `.Validate` steps, closing untaken `unwrap_failed` branch via `Switch` discriminant. -/
theorem live_fn_spec_option_unwrap {T : Type} [Target T] {hlc : HasLC} {GF : BundledGFunctors} [InvGS_gen hlc GF] [BasicMemGS T GF] [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF]
    (hwide : Target.WidePtrWf T) (env : GlobalEnv (BasicMem T)) (TermPost : TerminationInfo → IProp GF) (func : Function) (ret a0 t2 t3 : LocalName) (b0 b_some b_ub : BbName) (cases : SpecMap Int BbName)
    (variants : SpecMap Int Variant) (discr_ty : IntType) (disc : Discriminator) (optSz dsz valSz : Size) (optAl dal valAl : Align) (var : Variant) (headLay : TupleHeadLayout) (foff : Offset) (valTy : Ty)
    (someDisc : Int) (outVal : MrValue) (retagVal : Bool)
    (hwf : func.Wf T env.prog) (hargs : func.args = [a0]) (hret : func.ret = ret) (hstart : func.start = b0) (hdist : t2 ≠ ret ∧ t2 ≠ a0 ∧ t3 ≠ ret ∧ t3 ≠ a0 ∧ t3 ≠ t2)
    (hfret : func.locals.get ret = some valTy) (hfa0 : func.locals.get a0 = some (.Enum variants discr_ty disc optSz optAl)) (hft2 : func.locals.get t2 = some (.Int discr_ty)) (hft3 : func.locals.get t3 = some valTy)
    (hno_e : (Ty.Enum variants discr_ty disc optSz optAl).hasNoSafePtrs = true) (hno_v : valTy.hasNoSafePtrs = true) (hlay_d : (Ty.Int discr_ty).layout? T = some (.Sized dsz dal)) (hlay_v : valTy.layout? T = some (.Sized valSz valAl))
    (hget : variants.get someDisc = some var) (hempty : var.tagger.entries = []) (hvar_ty : var.ty = .Tuple [(foff, valTy)] headLay none)
    (hle : foff.raw ≤ optSz.raw) (hsz_s : SpecInt.inBounds optSz.bytes .Signed (Target.ptrSize T) = true) (hfoff_inb : SpecInt.inBounds foff.bytes .Signed (Target.ptrSize T) = true)
    (hfoff_al : ∀ addr : Int, optAl.isAligned addr = true → valAl.isAligned (addr + foff.bytes) = true) (hrep : discr_ty.canRepresent someDisc = true)
    (hbb0 : func.blocks.get b0 = some ⟨[.Validate (.Local a0) true, .StorageLive t2, .Assign (.Local t2) (.UnOp (.Cast (.IntToInt discr_ty)) (.GetDiscriminant (.Local a0)))], .Switch (.Load (.Local t2)) cases b_ub, .Regular⟩)
    (hcases : cases.get someDisc = some b_some)
    (hbb_some : func.blocks.get b_some = some ⟨[.StorageLive t3, .Assign (.Local t3) (.Load (.Field (.Downcast (.Local a0) someDisc) 0))] ++ (if retagVal then [.Validate (.Local t3) false] else []) ++ [.Assign (.Local ret) (.Load (.Local t3))] ++ (if retagVal then [.Validate (.Local ret) false] else []) ++ [.StorageDead t3], .Return, .Regular⟩) :
    let optTy := Ty.Enum variants discr_ty disc optSz optAl;
    ⊢ live_fn_spec env TermPost func (fun args => iprop(⌜args = [(.Variant someDisc (.Tuple [outVal]), optTy)]⌝)) (fun ret_val => iprop(⌜ret_val = outVal⌝)) := by
  intro optTy; have hwf_e := (Function.wf_locals_get hwf hfa0).1; have hwf_v := (Function.wf_locals_get hwf hfret).1; have hwf_d := (Function.wf_locals_get hwf hft2).1
  have hsz_d := ty_wf_layout_sized_validSize T env.prog (.Int discr_ty) dsz dal hwf_d hlay_d; have hsz_v := ty_wf_layout_sized_validSize T env.prog valTy valSz valAl hwf_v hlay_v
  iapply (enter_1arg_fn_spec_ctx_aligned env TermPost func ret a0 b0 optTy valTy optSz valSz optAl valAl (.Variant someDisc (.Tuple [outVal])) _ _ iprop(emp) iprop(emp) hargs hret hstart hfret hfa0 rfl hlay_v (fun _ => by iintro %h0; subst h0; isplitr; { ipureintro; rfl }; iempintro))
  intro tid callers caller_fr nb ub caller_ret_ptr up fr_locals ret_ptr p0 id_ret id0 hprov_ret hprov0 ⟨hpos0, hal0, hinb0⟩ hsorted hperm0
  iintro ⟨_, _, Htok_ret, Hun_ret, Htok0, Hp0, HdstU, Hcont⟩; iapply (live_wp_validate_local_noSafePtrs hwide env TermPost _ _ _ _ up _ a0 true optTy p0 _) <;> (first | exact hbb0 | rfl | exact hfa0 | exact sm_get_of_perm_sorted hsorted hperm0 (by simp) | exact hwf_e | exact hno_e | skip)
  inext; isplitl [Hp0]; { iexact Hp0 }; iintro Hp0
  iapply (step_storageLive_perm env TermPost _ _ _ _ up _ t2 (.Int discr_ty) dsz dal [(ret, ret_ptr), (a0, p0)]) <;> (first | exact hbb0 | rfl | exact hft2 | exact hlay_d | exact hsz_d | exact hsorted | exact hperm0 | (intro _ hm; simp [hdist.1, hdist.2.1] at hm) | skip)
  inext; iintro %pt2 %id2 %locs1 %⟨hprov2, _, _, _⟩ %⟨hsorted1, hperm1⟩ Htok2 Hun2; dsimp only
  have hpl_eq : ({ ptr := ({ addr := p0.addr, provenance := some (id0, ()) } : ThinPointer (BasicProvenance Unit)).widen none, aligned := true } : MrPlace) = { ptr := p0.widen none, aligned := true } := by cases p0; cases hprov0; rfl
  have hst_inb := stackSlotTok_to_live_place_inbounds (GF := GF) id0 .Stack p0.addr optSz optAl; rw [hpl_eq] at hst_inb; icases hst_inb $$ Htok0 with ⟨Htok0, #Hinb0_slot⟩
  have haddr_u : SpecInt.inBounds p0.addr .Unsigned (Target.ptrSize T) = true := by simpa [ThinPointer.widen] using @live_place_inbounds_of_stack T _ { ptr := p0.widen none, aligned := true } optSz hpos0 hinb0
  have hend_u : SpecInt.inBounds (p0.addr + optSz.bytes) .Unsigned (Target.ptrSize T) = true := hinb0
  iapply (live_wp_assign_intToInt_getDiscriminant_local_uninit hwide env TermPost _ _ _ _ up _ t2 a0 variants discr_ty disc optSz optAl pt2 p0 (.own 1) someDisc (.Tuple [outVal])) <;>
    (first | exact hbb0 | rfl | exact hft2 | exact sm_get_of_perm_sorted hsorted1 hperm1 (by simp) | exact hfa0 | exact sm_get_of_perm_sorted hsorted1 hperm1 (by simp) | exact hwf_d | exact hwf_e | exact hrep | exact hsz_s | exact haddr_u | exact hend_u | skip)
  inext; isplitl [Hun2]; { iexact Hun2 }; isplitl [Hp0]; { iexact Hp0 }; isplitr; { iexact Hinb0_slot }; iintro Hpt2 Hp0 #_; dsimp only; rw [show (0 + 1 + 1 + 1 : Int) = 3 from rfl]
  iapply (live_wp_switch_int env TermPost _ _ (callers ++ [caller_fr]) _ up _ t2 discr_ty pt2 cases b_ub (.own 1) someDisc) <;>
    (first | exact hbb0 | rfl | exact hft2 | exact sm_get_of_perm_sorted hsorted1 hperm1 (by simp) | exact hwf_d | skip)
  inext; isplitl [Hpt2]; { iexact Hpt2 }; isplitr; { iempintro }; iintro Hpt2 _; dsimp only [StackFrame.jumpToBlock]; rw [hcases, Option.getD_some]
  iapply (step_storageLive_perm env TermPost _ _ _ _ up _ t3 valTy valSz valAl [(t2, pt2), (ret, ret_ptr), (a0, p0)]) <;>
    (first | exact hbb_some | rfl | exact hft3 | exact hlay_v | exact hsz_v | exact hsorted1 | exact hperm1 | (intro _ hm; simp [hdist.2.2.1, hdist.2.2.2.1, hdist.2.2.2.2] at hm) | skip)
  inext; iintro %pt3 %id3 %locs2 %⟨hprov3, _, _, _⟩ %⟨hsorted2, hperm2⟩ Htok3 Hun3
  have hinb_faddr : SpecInt.inBounds (p0.addr + foff.bytes) .Unsigned (Target.ptrSize T) = true :=
    specInt_inBounds_unsigned_le (Int.add_nonneg (Int.le_of_lt hpos0) (by simp [Size.bytes])) (by simp [Size.bytes] at hle ⊢; omega) hend_u
  have hal_fields : ∀ f ∈ ([(foff, valTy)] : List (Offset × Ty)), ∀ fsz fal, f.2.layout? T = some (.Sized fsz fal) → fal.isAligned (p0.addr + f.1.bytes) = true := by
    intro f hf fsz fal hfl; simp at hf; rcases hf with ⟨rfl, rfl⟩; rw [hlay_v] at hfl; cases hfl; exact hfoff_al p0.addr hal0
  iapply (live_wp_assign_field_downcast_local_uninit hwide env TermPost _ _ _ _ up _ t3 a0 variants discr_ty disc optSz valSz optAl valAl var [(foff, valTy)] headLay 0 foff valTy pt3 p0 (.own 1) someDisc [outVal] outVal) <;>
    (first | exact hbb_some | rfl | exact hft3 | exact sm_get_of_perm_sorted hsorted2 hperm2 (by simp) | exact hfa0 | exact sm_get_of_perm_sorted hsorted2 hperm2 (by simp) | exact hwf_e | exact hget | exact hempty | exact hvar_ty | exact hwf_v | exact hno_v | rfl | exact hlay_v | exact hle | exact hfoff_inb | exact hinb_faddr | exact hal_fields | skip)
  inext; isplitl [Hun3]; { iexact Hun3 }; isplitl [Hp0]; { iexact Hp0 }; isplitr; { iexact Hinb0_slot }; iintro Hpt3 Hp0; dsimp only
  let pre1 : SpecList Statement := [.StorageLive t3, .Assign (.Local t3) (.Load (.Field (.Downcast (.Local a0) someDisc) 0))]
  let post1 : SpecList Statement := [.Assign (.Local ret) (.Load (.Local t3))] ++ (if retagVal then [.Validate (.Local ret) false] else []) ++ [.StorageDead t3]
  iapply (step_opt_validate_local_noSafe hwide env TermPost tid (fun _ _ => iprop(False)) _ _ up retagVal pre1 post1 .Return .Regular t3 valTy pt3 outVal
    (by dsimp only [pre1, post1]; rw [hbb_some]; cases retagVal <;> rfl) rfl hft3 (sm_get_of_perm_sorted hsorted2 hperm2 (by simp)) hwf_v hno_v)
  isplitl [Hpt3]; { iexact Hpt3 }; iintro Hpt3; dsimp only
  iapply (live_wp_assign_load_local_uninit hwide env TermPost tid (fun _ _ => iprop(False)) (callers ++ [caller_fr]) _ up _ ret t3 valTy ret_ptr pt3 (.own 1) outVal) <;>
    (first | exact hbb_some | (cases retagVal <;> rfl) | exact hfret | exact hft3 | exact sm_get_of_perm_sorted hsorted2 hperm2 (by simp) | exact hwf_v | exact hno_v | (simp; done) | skip)
  inext; isplitl [Hun_ret]; { iexact Hun_ret }; isplitl [Hpt3]; { iexact Hpt3 }; iintro Hpret Hpt3; dsimp only
  let pre2 : SpecList Statement := [.StorageLive t3, .Assign (.Local t3) (.Load (.Field (.Downcast (.Local a0) someDisc) 0))] ++ (if retagVal then [.Validate (.Local t3) false] else []) ++ [.Assign (.Local ret) (.Load (.Local t3))]
  iapply (step_opt_validate_local_noSafe hwide env TermPost tid (fun _ _ => iprop(False)) _ _ up retagVal pre2 [.StorageDead t3] .Return .Regular ret valTy ret_ptr outVal
    (by dsimp only [pre2]; rw [hbb_some]) (by dsimp only [pre1, pre2]; cases retagVal <;> rfl) hfret (sm_get_of_perm_sorted hsorted2 hperm2 (by simp)) hwf_v hno_v)
  isplitl [Hpret]; { iexact Hpret }; iintro Hpret; dsimp only
  iapply (step_dead_pts env TermPost _ _ _ _ _ up t3 pt3 valTy outVal id3 valSz valAl b_some _ [(t2, pt2), (ret, ret_ptr), (a0, p0)]) <;>
    (first | exact hbb_some | (cases retagVal <;> rfl) | exact hft3 | exact hlay_v | exact hprov3 | exact hsorted2 | exact hperm2 | skip)
  isplitl [Htok3]; { iexact Htok3 }; isplitl [Hpt3]; { iexact Hpt3 }; iintro %locs3 %⟨hsorted3, hperm3⟩
  iapply (live_wp_return_fn_live hwide env TermPost _ _ caller_fr _ callers up _ _ _ caller_ret_ptr ret_ptr valTy outVal id_ret valSz valAl [(t2, pt2), (a0, p0)] (fun rv => iprop(⌜rv = outVal⌝))) <;>
    (first | exact hbb_some | (cases retagVal <;> rfl) | (rw [hret]; exact hfret) | (rw [hret]; exact sm_get_of_perm_sorted hsorted3 hperm3 (by simp)) | (rw [hret]; exact hperm3.trans (List.Perm.swap _ _ _)) | exact hprov_ret | exact hlay_v | exact hwf_v | exact hno_v | skip)
  iframe Htok_ret Hpret HdstU Hcont; isplitl [Htok2 Hpt2 Htok0 Hp0]
  · simp only [listSep]
    isplitl [Htok2 Hpt2]; { iapply (live_local_slot_res_of_pts env func t2 pt2 id2 dsz dal (.Int someDisc) (.Int discr_ty) hft2 hlay_d hprov2); iframe Htok2 Hpt2 }
    isplitl [Htok0 Hp0]; { iapply (live_local_slot_res_of_pts env func a0 p0 id0 optSz optAl (.Variant someDisc (.Tuple [outVal])) optTy hfa0 rfl hprov0); iframe Htok0 Hp0 }; iempintro
  · ipureintro; rfl
  · iempintro

end CoreAndAtomicShims
