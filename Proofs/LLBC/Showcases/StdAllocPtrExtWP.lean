/-
  Proofs/LLBC/Showcases/StdAllocPtrExtWP.lean
  -------------------------------------------
  Extended pure Wave-1a `live_fn_spec` combinators supplementing `StdAllocPtrWP.lean`:
    1. Wide-slice-to-thin `NonNull::<[T]>::cast::<U>` (using `.UnOp .GetThinPointer`),
       `NonNull::<[T]>::as_non_null_ptr`, and 2-call `NonNull::<[T]>::as_mut_ptr`.
    2. Raw pointer writes `core::ptr::write` (1 BB) and `core::ptr::mut_ptr::write` (4 BBs)
       for both uninitialized heap targets (`Box::new` / `ArcInner` allocation) and
       already-initialized overwrites.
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

section StdPtrExt

private def stdSliceRawTy : Ty := .Ptr (.Raw .ElementCount)

private theorem std_rawPtr_layout?_elemCount (T : Type) [Target T] :
    stdSliceRawTy.layout? T = some (.Sized ((Target.ptrSize T).mulNat 2) (Target.ptrAlign T)) := by
  unfold stdSliceRawTy Ty.layout?; rfl

private theorem stdNonNullSliceTy_layout? (T : Type) [Target T] :
    stdNonNullSliceTy.layout? T = some (.Sized ((Target.ptrSize T).mulNat 2) (Target.ptrAlign T)) := by
  unfold stdNonNullSliceTy Ty.layout?
  exact std_rawPtr_layout?_elemCount T

private theorem std_nodup_get_ne {α : Type} : ∀ {xs : List α}, xs.Nodup →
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
    std_nodup_get_ne (List.nodup_cons.mp hnd).2 i j (Nat.lt_of_succ_lt_succ hi) (Nat.lt_of_succ_lt_succ hj) (by omega)

macro "std_ret2_hb" hwide:ident hlive:ident Htok0:ident Hp0:ident Htok1:ident Hp1:ident
    Htok2:ident Hp2:ident Hdst:ident Hcont:ident
    "with" hb:term "," hret:term "," hrl:term "," hlay:term "," hwf0:term "," hno0:term ","
    id1:term "," v1:term "," ty1:term "," hf1:term "," hlay1:term "," hprov1:term ","
    id2:term "," v2:term "," ty2:term "," hf2:term "," hlay2:term "," hprov2:term : tactic => `(tactic| (
  try dsimp only [StackFrame.jumpToBlock]
  iapply (live_wp_return_fn_live $hwide)
  { exact $hb }; { rfl }; { rfl }; { rfl }; { exact $hrl }
  { dsimp only; have hfr := $hret; rw [hfr]; exact ($hlive).get (by live_mem) }
  { dsimp only; have hfr := $hret; rw [hfr]; apply ($hlive).perm_ret [(ln 1, _), (ln 2, _)]; { live_mem }
    { repeat first
        | rw [std_removeLocal_nil]
        | rw [std_removeLocal_cons_eq]
        | rw [std_removeLocal_cons_ne (by first | assumption | exact Ne.symm (by assumption) | decide)] } }
  { first | assumption | rfl }; { exact $hlay }; { exact $hwf0 }; { exact $hno0 }
  isplitl [$Htok0]; { iexact $Htok0 }; isplitl [$Hp0]; { iexact $Hp0 }; isplitl [$Hdst]; { iexact $Hdst }; isplitl [$Hcont]; { iexact $Hcont }
  isplitl [$Htok1 $Hp1 $Htok2 $Hp2]
  { simp only [listSep]
    isplitl [$Htok1 $Hp1]
    { iapply (live_local_slot_res_of_pts _ _ (ln 1) _ $id1 _ _ $v1 $ty1 $hf1 $hlay1 $hprov1)
      isplitl [$Htok1]; { iexact $Htok1 }; (try dsimp only [stdOptionNonNullTy, stdResultNonNullUnitTy]); iexact $Hp1 }
    isplitl [$Htok2 $Hp2]
    { iapply (live_local_slot_res_of_pts _ _ (ln 2) _ $id2 _ _ $v2 $ty2 $hf2 $hlay2 $hprov2)
      isplitl [$Htok2]; { iexact $Htok2 }; (try dsimp only [stdOptionNonNullTy, stdResultNonNullUnitTy]); iexact $Hp2 }
    iempintro }))

/-! ## Section 1: Wide-Slice `NonNull` Methods -/

/-- `core::ptr::non_null::NonNull::<[T]>::cast::<U>` (`NonNull<[T]> -> NonNull<U>`):
    calls `NonNull::<[T]>::as_ptr`, projects `.UnOp .GetThinPointer`, and transmutes to `NonNull<U>`. -/
theorem std_live_fn_spec_nonNullCast_sliceToThin {T : Type} [Target T] (hwide : Target.WidePtrWf T)
    {hlc : HasLC} {GF : BundledGFunctors} [InvGS_gen hlc GF] [BasicMemGS T GF]
    [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF]
    (env : GlobalEnv (BasicMem T)) (TermPost : TerminationInfo → IProp GF)
    (func asPtrFn : Function) (asPtrName : FnName) (t2 t3 t4 t5 : LocalName)
    (b0 b1 b3 : BbName) (ub0 : Option BbName)
    (asPtrPtr thin_ptr : ThinPointer (BasicProvenance Unit)) (cnt : Int)
    (hwf_fn : Function.Wf T func env.prog) (hstart : func.start = b0)
    (hargs : func.args = [ln 1]) (hret : func.ret = ln 0)
    (ht_ge : ∀ t ∈ [t2, t3, t4, t5], compare (ln 2) t ≠ .gt)
    (ht_nodup : [ln 0, ln 1, t2, t3, t4, t5].Nodup)
    (hf0 : func.locals.get (ln 0) = some stdNonNullThinTy)
    (hf1 : func.locals.get (ln 1) = some stdNonNullSliceTy)
    (hft2 : func.locals.get t2 = some stdThinRawTy)
    (hft3 : func.locals.get t3 = some stdThinRawTy)
    (hft4 : func.locals.get t4 = some (.Ptr (.Raw .ElementCount)))
    (hft5 : func.locals.get t5 = some stdNonNullSliceTy)
    (hbb0 : func.blocks.get b0 = some ⟨
      [.Validate (.Local (ln 1)) true, .StorageLive t2, .StorageLive t3, .StorageLive t4, .StorageLive t5,
       .Assign (.Local t5) (.Load (.Local (ln 1)))],
      .Call (.Constant (.FnPointer asPtrName) stdFnPtrTy) func.calling_convention
        [.InPlace (.Local t5)] (.Local t4) (some b3) ub0, .Regular⟩)
    (hbb3 : func.blocks.get b3 = some ⟨[], .Goto b1, .Regular⟩)
    (hbb1 : func.blocks.get b1 = some ⟨
      [.StorageDead t5,
       .Assign (.Local t3) (.UnOp .GetThinPointer (.Load (.Local t4))),
       .Assign (.Local t2) (.Load (.Local t3)),
       .StorageDead t4,
       .Assign (.Local (ln 0)) (.UnOp (.Cast (.Transmute stdNonNullThinTy)) (.Load (.Local t2))),
       .StorageDead t3, .StorageDead t2], .Return, .Regular⟩)
    (has_ptr : env.fn_ptrs.get asPtrName = some asPtrPtr)
    (has_from : (env.fnFromPtr (.Ptr (asPtrPtr.widen none))).run = .ret (.ok asPtrFn))
    (has_wf : Function.Wf T asPtrFn env.prog) (has_vsz : asPtrFn.localsValidSize T = true)
    (has_conv : func.calling_convention = asPtrFn.calling_convention)
    (has_ret : asPtrFn.locals.get asPtrFn.ret = some (.Ptr (.Raw .ElementCount)))
    (has_args : asPtrFn.args = [ln 1]) (has_a1 : asPtrFn.locals.get (ln 1) = some stdNonNullSliceTy) :
    live_fn_spec env TermPost asPtrFn
        (fun args => iprop(⌜args = [(.Ptr (thin_ptr.widen (some (.ElementCount cnt))), stdNonNullSliceTy)] ∧
          SpecInt.inBounds thin_ptr.addr .Unsigned (Target.ptrSize T) = true ∧ thin_ptr.addr ≠ 0⌝))
        (fun rv => iprop(⌜rv = .Ptr (thin_ptr.widen (some (.ElementCount cnt)))⌝)) ⊢
      live_fn_spec env TermPost func
        (fun args => iprop(⌜args = [(.Ptr (thin_ptr.widen (some (.ElementCount cnt))), stdNonNullSliceTy)] ∧
          SpecInt.inBounds thin_ptr.addr .Unsigned (Target.ptrSize T) = true ∧ thin_ptr.addr ≠ 0⌝))
        (fun rv => iprop(⌜rv = .Ptr (thin_ptr.widen none)⌝)) := by
  have ht2_ge := ht_ge t2 (by simp); have ht3_ge := ht_ge t3 (by simp)
  have ht4_ge := ht_ge t4 (by simp); have ht5_ge := ht_ge t5 (by simp)
  have hne02 := std_nodup_get_ne ht_nodup 0 2; have hne12 := std_nodup_get_ne ht_nodup 1 2
  have hne03 := std_nodup_get_ne ht_nodup 0 3; have hne13 := std_nodup_get_ne ht_nodup 1 3; have hne23 := std_nodup_get_ne ht_nodup 2 3
  have hne04 := std_nodup_get_ne ht_nodup 0 4; have hne14 := std_nodup_get_ne ht_nodup 1 4; have hne24 := std_nodup_get_ne ht_nodup 2 4; have hne34 := std_nodup_get_ne ht_nodup 3 4
  have hne05 := std_nodup_get_ne ht_nodup 0 5; have hne15 := std_nodup_get_ne ht_nodup 1 5; have hne25 := std_nodup_get_ne ht_nodup 2 5; have hne35 := std_nodup_get_ne ht_nodup 3 5; have hne45 := std_nodup_get_ne ht_nodup 4 5
  have hwf_nn_thin : stdNonNullThinTy.Wf T env.prog := (Function.wf_locals_get hwf_fn hf0).1
  have hwf_nn_sl : stdNonNullSliceTy.Wf T env.prog := (Function.wf_locals_get hwf_fn hf1).1
  have hwf_raw_thin : stdThinRawTy.Wf T env.prog := (Function.wf_locals_get hwf_fn hft2).1
  have hwf_raw_sl : (Ty.Ptr (.Raw .ElementCount)).Wf T env.prog := (Function.wf_locals_get hwf_fn hft4).1
  have hno_nn_thin : stdNonNullThinTy.hasNoSafePtrs = true := stdNonNullThinTy_hasNoSafePtrs
  have hno_nn_sl : stdNonNullSliceTy.hasNoSafePtrs = true := stdNonNullSliceTy_hasNoSafePtrs
  have hno_raw_thin : stdThinRawTy.hasNoSafePtrs = true := by simp [Ty.hasNoSafePtrs, PtrType.safePointee]
  have hlay_nn_thin : stdNonNullThinTy.layout? T = some (.Sized (Target.ptrSize T) (Target.ptrAlign T)) := rfl
  have hlay_nn_sl : stdNonNullSliceTy.layout? T = some (.Sized ((Target.ptrSize T).mulNat 2) (Target.ptrAlign T)) :=
    stdNonNullSliceTy_layout? T
  have hlay_raw_thin : stdThinRawTy.layout? T = some (.Sized (Target.ptrSize T) (Target.ptrAlign T)) :=
    std_rawPtr_layout?_none T
  have hlay_raw_sl : (Ty.Ptr (.Raw .ElementCount)).layout? T = some (.Sized ((Target.ptrSize T).mulNat 2) (Target.ptrAlign T)) :=
    std_rawPtr_layout?_elemCount T
  have hsz_nn_thin := ty_wf_layout_sized_validSize T env.prog stdNonNullThinTy _ _ hwf_nn_thin hlay_nn_thin
  have hsz_nn_sl := ty_wf_layout_sized_validSize T env.prog stdNonNullSliceTy _ _ hwf_nn_sl hlay_nn_sl
  have hsz_raw_thin := ty_wf_layout_sized_validSize T env.prog stdThinRawTy _ _ hwf_raw_thin hlay_raw_thin
  have hsz_raw_sl := ty_wf_layout_sized_validSize T env.prog (.Ptr (.Raw .ElementCount)) _ _ hwf_raw_sl hlay_raw_sl
  apply std_live_fn_spec_ctx_intro
  refine std_enter_fn_1 env TermPost func (ln 2) (ln 1) stdNonNullThinTy stdNonNullSliceTy _ _ _ _ _ _
    hargs (by rw [hret]; exact hf0) hf1 (by rw [hret]; decide) (by decide) (by rw [hret]; decide)
    hlay_nn_thin hlay_nn_sl ?_
  intro tid callers caller_fr nb ub caller_ret_ptr up fr_locals ret_ptr p1 id0 id1 v1 ty1
    fr hlive hprov0 hprov1 _ _ _ _
  iintro ⟨⟨#Has, %hpre⟩, Htok0, Hun0, Htok1, Hp1, Hdst, Hcont⟩
  rcases hpre with ⟨harg, hinb, hnz⟩
  simp only [List.cons.injEq, Prod.mk.injEq, _root_.and_true] at harg
  rcases harg with ⟨rfl, rfl⟩
  dsimp only [fr]; rw [hstart]
  rw [hret] at hlive
  have hrl0 : func.locals.get func.ret = some stdNonNullThinTy := by rw [hret]; exact hf0
  std_val_hb hwide hlive hwf_nn_sl Hp1 hno_nn_sl at hbb0, hf1
  std_sl_hl hlive pt2 idt2 hprov_t2 Htok_t2 Hun_t2 at t2 with hbb0, hft2, hsz_raw_thin
  std_sl_hl hlive pt3 idt3 hprov_t3 Htok_t3 Hun_t3 at t3 with hbb0, hft3, hsz_raw_thin
  std_sl_hl hlive pt4 idt4 hprov_t4 Htok_t4 Hun_t4 at t4 with hbb0, hft4, hsz_raw_sl
  std_sl_hl hlive pt5 idt5 hprov_t5 Htok_t5 Hun_t5 at t5 with hbb0, hft5, hsz_nn_sl
  std_load_un_hb hwide hlive Hun_t5 Hp1 Hpt5 with hbb0, hft5, hf1, hwf_nn_sl, hno_nn_sl
  iapply (std_live_wp_call_1 hwide env TermPost tid _ (callers ++ [caller_fr]) _ up _ asPtrName stdFnPtrTy
    func.calling_convention t5 t4 b3 ub0 asPtrFn asPtrPtr pt5 pt4 stdNonNullSliceTy stdNonNullSliceTy (.Ptr (.Raw .ElementCount)) (ln 1) _
    (fun args => iprop(⌜args = [(.Ptr (thin_ptr.widen (some (.ElementCount cnt))), stdNonNullSliceTy)] ∧
      SpecInt.inBounds thin_ptr.addr .Unsigned (Target.ptrSize T) = true ∧ thin_ptr.addr ≠ 0⌝))
    (fun rv => iprop(⌜rv = .Ptr (thin_ptr.widen (some (.ElementCount cnt)))⌝)))
  { exact hbb0 }; { rfl }; { rfl }; { exact hft5 }; { exact hlive.get (by live_mem) }; { exact hwf_nn_sl }; { exact hno_nn_sl }
  { exact hft4 }; { exact hlive.get (by live_mem) }
  { exact has_ptr }; { exact has_from }; { exact has_wf }; { exact has_vsz }; { exact has_conv }; { exact has_ret }
  { exact std_abi_self_rawPtr .ElementCount (Or.inr rfl) }; { exact has_args }; { exact has_a1 }
  { exact std_abi_self_nonNull .ElementCount (Or.inr rfl) }
  inext; isplitl [Hun_t4]; { iexact Hun_t4 }; isplitl [Hpt5]; { iexact Hpt5 }
  isplitr; { ipureintro; exact ⟨rfl, hinb, hnz⟩ }; isplitr; { iexact Has }
  iintro %rv4 %hrv4 #Hvt4 Hpt4 Hpt5_un; subst hrv4
  dsimp only [StackFrame.jumpToBlock]
  std_goto_hb hbb3
  std_sd_un_hb hlive Htok_t5 Hpt5_un at t5 with hbb1, hft5
  iapply (std_live_wp_assign_getThinPointer_uninit hwide (ptr_ty := .Raw .ElementCount)
    (p := thin_ptr.widen (some (.ElementCount cnt))))
  { exact hbb1 }; { rfl }; { rfl }; { exact hft3 }; { exact hlive.get (by live_mem) }
  { exact hft4 }; { exact hlive.get (by live_mem) }; { exact hwf_raw_thin }; { exact hwf_raw_sl }
  { rfl }; { simpa [ThinPointer.widen] using hinb }
  inext; isplitl [Hun_t3]; { iexact Hun_t3 }; isplitl [Hpt4]; { iexact Hpt4 }; iintro Hpt3 Hpt4
  have hthin_eq : ({ thin_ptr.widen (some (.ElementCount cnt)) with metadata := none } : Pointer (BasicProvenance Unit)) =
      thin_ptr.widen none := rfl
  rw [hthin_eq]
  std_load_un_hb hwide hlive Hun_t2 Hpt3 Hpt2 with hbb1, hft2, hft3, hwf_raw_thin, hno_raw_thin
  std_sd_hb hlive Htok_t4 Hpt4 at t4 with hbb1, hft4
  iapply (std_live_wp_assign_transmute_rawPtr_to_nonNull_uninit hwide)
  { exact hbb1 }; { rfl }; { rfl }; { exact hf0 }; { exact hlive.get (by live_mem) }
  { exact hft2 }; { exact hlive.get (by live_mem) }; { exact hwf_nn_thin }; { exact hwf_raw_thin }
  { rfl }; { rfl }; { exact hinb }; { exact hnz }
  inext; isplitl [Hun0]; { iexact Hun0 }; isplitl [Hpt2]; { iexact Hpt2 }; iintro Hp0 Hpt2
  std_sd_hb hlive Htok_t3 Hpt3 at t3 with hbb1, hft3
  std_sd_hb hlive Htok_t2 Hpt2 at t2 with hbb1, hft2
  std_ret1_hb hwide hlive Htok0 Hp0 Htok1 Hp1 Hdst Hcont with hbb1, hret, hrl0, hlay_nn_thin, hwf_nn_thin, hno_nn_thin,
    id1, (.Ptr (thin_ptr.widen (some (.ElementCount cnt)))), stdNonNullSliceTy, hf1, hlay_nn_sl, hprov1
  ipureintro; rfl

/-- `core::ptr::non_null::NonNull::<[T]>::as_non_null_ptr` (`NonNull<[T]> -> NonNull<T>`, 3 BBs):
    calls `NonNull::<[T]>::cast::<T>` into `ln 0`, validates `ln 0`, drops temp `t2`, returns. -/
theorem std_live_fn_spec_nonNullAsNonNullPtr {T : Type} [Target T] (hwide : Target.WidePtrWf T)
    {hlc : HasLC} {GF : BundledGFunctors} [InvGS_gen hlc GF] [BasicMemGS T GF]
    [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF]
    (env : GlobalEnv (BasicMem T)) (TermPost : TerminationInfo → IProp GF)
    (func castFn : Function) (castName : FnName) (t2 : LocalName)
    (b0 b1 b3 : BbName) (ub0 : Option BbName)
    (castPtr thin_ptr : ThinPointer (BasicProvenance Unit)) (cnt : Int)
    (hwf_fn : Function.Wf T func env.prog) (hstart : func.start = b0)
    (hargs : func.args = [ln 1]) (hret : func.ret = ln 0)
    (ht2_ge : compare (ln 2) t2 ≠ .gt)
    (hne02 : ln 0 ≠ t2) (hne12 : ln 1 ≠ t2)
    (hf0 : func.locals.get (ln 0) = some stdNonNullThinTy)
    (hf1 : func.locals.get (ln 1) = some stdNonNullSliceTy)
    (hft2 : func.locals.get t2 = some stdNonNullSliceTy)
    (hbb0 : func.blocks.get b0 = some ⟨
      [.Validate (.Local (ln 1)) true, .StorageLive t2,
       .Assign (.Local t2) (.Load (.Local (ln 1)))],
      .Call (.Constant (.FnPointer castName) stdFnPtrTy) func.calling_convention
        [.InPlace (.Local t2)] (.Local (ln 0)) (some b3) ub0, .Regular⟩)
    (hbb3 : func.blocks.get b3 = some ⟨[.Validate (.Local (ln 0)) false], .Goto b1, .Regular⟩)
    (hbb1 : func.blocks.get b1 = some ⟨[.StorageDead t2], .Return, .Regular⟩)
    (hc_ptr : env.fn_ptrs.get castName = some castPtr)
    (hc_from : (env.fnFromPtr (.Ptr (castPtr.widen none))).run = .ret (.ok castFn))
    (hc_wf : Function.Wf T castFn env.prog) (hc_vsz : castFn.localsValidSize T = true)
    (hc_conv : func.calling_convention = castFn.calling_convention)
    (hc_ret : castFn.locals.get castFn.ret = some stdNonNullThinTy)
    (hc_args : castFn.args = [ln 1]) (hc_a1 : castFn.locals.get (ln 1) = some stdNonNullSliceTy) :
    live_fn_spec env TermPost castFn
        (fun args => iprop(⌜args = [(.Ptr (thin_ptr.widen (some (.ElementCount cnt))), stdNonNullSliceTy)] ∧
          SpecInt.inBounds thin_ptr.addr .Unsigned (Target.ptrSize T) = true ∧ thin_ptr.addr ≠ 0⌝))
        (fun rv => iprop(⌜rv = .Ptr (thin_ptr.widen none)⌝)) ⊢
      live_fn_spec env TermPost func
        (fun args => iprop(⌜args = [(.Ptr (thin_ptr.widen (some (.ElementCount cnt))), stdNonNullSliceTy)] ∧
          SpecInt.inBounds thin_ptr.addr .Unsigned (Target.ptrSize T) = true ∧ thin_ptr.addr ≠ 0⌝))
        (fun rv => iprop(⌜rv = .Ptr (thin_ptr.widen none)⌝)) := by
  have hwf_nn_thin : stdNonNullThinTy.Wf T env.prog := (Function.wf_locals_get hwf_fn hf0).1
  have hwf_nn_sl : stdNonNullSliceTy.Wf T env.prog := (Function.wf_locals_get hwf_fn hf1).1
  have hno_nn_thin : stdNonNullThinTy.hasNoSafePtrs = true := stdNonNullThinTy_hasNoSafePtrs
  have hno_nn_sl : stdNonNullSliceTy.hasNoSafePtrs = true := stdNonNullSliceTy_hasNoSafePtrs
  have hlay_nn_thin : stdNonNullThinTy.layout? T = some (.Sized (Target.ptrSize T) (Target.ptrAlign T)) := rfl
  have hlay_nn_sl : stdNonNullSliceTy.layout? T = some (.Sized ((Target.ptrSize T).mulNat 2) (Target.ptrAlign T)) :=
    stdNonNullSliceTy_layout? T
  have hsz_nn_sl := ty_wf_layout_sized_validSize T env.prog stdNonNullSliceTy _ _ hwf_nn_sl hlay_nn_sl
  apply std_live_fn_spec_ctx_intro
  refine std_enter_fn_1 env TermPost func (ln 2) (ln 1) stdNonNullThinTy stdNonNullSliceTy _ _ _ _ _ _
    hargs (by rw [hret]; exact hf0) hf1 (by rw [hret]; decide) (by decide) (by rw [hret]; decide)
    hlay_nn_thin hlay_nn_sl ?_
  intro tid callers caller_fr nb ub caller_ret_ptr up fr_locals ret_ptr p1 id0 id1 v1 ty1
    fr hlive hprov0 hprov1 _ _ _ _
  iintro ⟨⟨#Hcast, %hpre⟩, Htok0, Hun0, Htok1, Hp1, Hdst, Hcont⟩
  rcases hpre with ⟨harg, hinb, hnz⟩
  simp only [List.cons.injEq, Prod.mk.injEq, _root_.and_true] at harg
  rcases harg with ⟨rfl, rfl⟩
  dsimp only [fr]; rw [hstart]
  rw [hret] at hlive
  have hrl0 : func.locals.get func.ret = some stdNonNullThinTy := by rw [hret]; exact hf0
  std_val_hb hwide hlive hwf_nn_sl Hp1 hno_nn_sl at hbb0, hf1
  std_sl_hl hlive pt2 idt2 hprov_t2 Htok_t2 Hun_t2 at t2 with hbb0, hft2, hsz_nn_sl
  std_load_un_hb hwide hlive Hun_t2 Hp1 Hpt2 with hbb0, hft2, hf1, hwf_nn_sl, hno_nn_sl
  iapply (std_live_wp_call_1 hwide env TermPost tid _ (callers ++ [caller_fr]) _ up _ castName stdFnPtrTy
    func.calling_convention t2 (ln 0) b3 ub0 castFn castPtr pt2 ret_ptr stdNonNullSliceTy stdNonNullSliceTy stdNonNullThinTy (ln 1) _
    (fun args => iprop(⌜args = [(.Ptr (thin_ptr.widen (some (.ElementCount cnt))), stdNonNullSliceTy)] ∧
      SpecInt.inBounds thin_ptr.addr .Unsigned (Target.ptrSize T) = true ∧ thin_ptr.addr ≠ 0⌝))
    (fun rv => iprop(⌜rv = .Ptr (thin_ptr.widen none)⌝)))
  { exact hbb0 }; { rfl }; { rfl }; { exact hft2 }; { exact hlive.get (by live_mem) }; { exact hwf_nn_sl }; { exact hno_nn_sl }
  { exact hf0 }; { exact hlive.get (by live_mem) }
  { exact hc_ptr }; { exact hc_from }; { exact hc_wf }; { exact hc_vsz }; { exact hc_conv }; { exact hc_ret }
  { exact std_abi_self_nonNull .None (Or.inl rfl) }; { exact hc_args }; { exact hc_a1 }
  { exact std_abi_self_nonNull .ElementCount (Or.inr rfl) }
  inext; isplitl [Hun0]; { iexact Hun0 }; isplitl [Hpt2]; { iexact Hpt2 }
  isplitr; { ipureintro; exact ⟨rfl, hinb, hnz⟩ }; isplitr; { iexact Hcast }
  iintro %rv0 %hrv0 #Hv0 Hp0 Hpt2_un; subst hrv0
  dsimp only [StackFrame.jumpToBlock]
  std_val_hb hwide hlive hwf_nn_thin Hp0 hno_nn_thin at hbb3, hf0
  std_goto_hb hbb3
  std_sd_un_hb hlive Htok_t2 Hpt2_un at t2 with hbb1, hft2
  std_ret1_hb hwide hlive Htok0 Hp0 Htok1 Hp1 Hdst Hcont with hbb1, hret, hrl0, hlay_nn_thin, hwf_nn_thin, hno_nn_thin,
    id1, (.Ptr (thin_ptr.widen (some (.ElementCount cnt)))), stdNonNullSliceTy, hf1, hlay_nn_sl, hprov1
  ipureintro; rfl

/-- `core::ptr::non_null::NonNull::<[T]>::as_mut_ptr` (`NonNull<[T]> -> *mut T`, 5 BBs):
    calls `NonNull::<[T]>::as_non_null_ptr` into `t2`, validates `t2`, then calls `NonNull::<T>::as_ptr` into `ln 0`. -/
theorem std_live_fn_spec_nonNullAsMutPtr_slice {T : Type} [Target T] (hwide : Target.WidePtrWf T)
    {hlc : HasLC} {GF : BundledGFunctors} [InvGS_gen hlc GF] [BasicMemGS T GF]
    [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF]
    (env : GlobalEnv (BasicMem T)) (TermPost : TerminationInfo → IProp GF)
    (func asNnFn asPtrFn : Function) (asNnName asPtrName : FnName) (t2 t3 : LocalName)
    (b0 b1 b3 b4 b5 : BbName) (ub0 ub1 : Option BbName)
    (asNnPtr asPtrPtr thin_ptr : ThinPointer (BasicProvenance Unit)) (cnt : Int)
    (hwf_fn : Function.Wf T func env.prog) (hstart : func.start = b0)
    (hargs : func.args = [ln 1]) (hret : func.ret = ln 0)
    (ht2_ge : compare (ln 2) t2 ≠ .gt) (ht3_ge : compare (ln 2) t3 ≠ .gt)
    (hne02 : ln 0 ≠ t2) (hne12 : ln 1 ≠ t2)
    (hne03 : ln 0 ≠ t3) (hne13 : ln 1 ≠ t3) (hne23 : t2 ≠ t3)
    (hf0 : func.locals.get (ln 0) = some stdThinRawTy)
    (hf1 : func.locals.get (ln 1) = some stdNonNullSliceTy)
    (hft2 : func.locals.get t2 = some stdNonNullThinTy)
    (hft3 : func.locals.get t3 = some stdNonNullSliceTy)
    (hbb0 : func.blocks.get b0 = some ⟨
      [.Validate (.Local (ln 1)) true, .StorageLive t2, .StorageLive t3,
       .Assign (.Local t3) (.Load (.Local (ln 1)))],
      .Call (.Constant (.FnPointer asNnName) stdFnPtrTy) func.calling_convention
        [.InPlace (.Local t3)] (.Local t2) (some b4) ub0, .Regular⟩)
    (hbb4 : func.blocks.get b4 = some ⟨[.Validate (.Local t2) false], .Goto b1, .Regular⟩)
    (hbb1 : func.blocks.get b1 = some ⟨[.StorageDead t3],
      .Call (.Constant (.FnPointer asPtrName) stdFnPtrTy) func.calling_convention
        [.InPlace (.Local t2)] (.Local (ln 0)) (some b5) ub1, .Regular⟩)
    (hbb5 : func.blocks.get b5 = some ⟨[], .Goto b3, .Regular⟩)
    (hbb3 : func.blocks.get b3 = some ⟨[.StorageDead t2], .Return, .Regular⟩)
    (han_ptr : env.fn_ptrs.get asNnName = some asNnPtr)
    (han_from : (env.fnFromPtr (.Ptr (asNnPtr.widen none))).run = .ret (.ok asNnFn))
    (han_wf : Function.Wf T asNnFn env.prog) (han_vsz : asNnFn.localsValidSize T = true)
    (han_conv : func.calling_convention = asNnFn.calling_convention)
    (han_ret : asNnFn.locals.get asNnFn.ret = some stdNonNullThinTy)
    (han_args : asNnFn.args = [ln 1]) (han_a1 : asNnFn.locals.get (ln 1) = some stdNonNullSliceTy)
    (hap_ptr : env.fn_ptrs.get asPtrName = some asPtrPtr)
    (hap_from : (env.fnFromPtr (.Ptr (asPtrPtr.widen none))).run = .ret (.ok asPtrFn))
    (hap_wf : Function.Wf T asPtrFn env.prog) (hap_vsz : asPtrFn.localsValidSize T = true)
    (hap_conv : func.calling_convention = asPtrFn.calling_convention)
    (hap_ret : asPtrFn.locals.get asPtrFn.ret = some stdThinRawTy)
    (hap_args : asPtrFn.args = [ln 1]) (hap_a1 : asPtrFn.locals.get (ln 1) = some stdNonNullThinTy) :
    (live_fn_spec env TermPost asNnFn
        (fun args => iprop(⌜args = [(.Ptr (thin_ptr.widen (some (.ElementCount cnt))), stdNonNullSliceTy)] ∧
          SpecInt.inBounds thin_ptr.addr .Unsigned (Target.ptrSize T) = true ∧ thin_ptr.addr ≠ 0⌝))
        (fun rv => iprop(⌜rv = .Ptr (thin_ptr.widen none)⌝)) ∗
      live_fn_spec env TermPost asPtrFn
        (fun args => iprop(⌜args = [(.Ptr (thin_ptr.widen none), stdNonNullThinTy)] ∧
          SpecInt.inBounds thin_ptr.addr .Unsigned (Target.ptrSize T) = true ∧ thin_ptr.addr ≠ 0⌝))
        (fun rv => iprop(⌜rv = .Ptr (thin_ptr.widen none)⌝))) ⊢
      live_fn_spec env TermPost func
        (fun args => iprop(⌜args = [(.Ptr (thin_ptr.widen (some (.ElementCount cnt))), stdNonNullSliceTy)] ∧
          SpecInt.inBounds thin_ptr.addr .Unsigned (Target.ptrSize T) = true ∧ thin_ptr.addr ≠ 0⌝))
        (fun rv => iprop(⌜rv = .Ptr (thin_ptr.widen none)⌝)) := by
  have hwf_raw_thin : stdThinRawTy.Wf T env.prog := (Function.wf_locals_get hwf_fn hf0).1
  have hwf_nn_sl : stdNonNullSliceTy.Wf T env.prog := (Function.wf_locals_get hwf_fn hf1).1
  have hwf_nn_thin : stdNonNullThinTy.Wf T env.prog := (Function.wf_locals_get hwf_fn hft2).1
  have hno_raw_thin : stdThinRawTy.hasNoSafePtrs = true := by simp [Ty.hasNoSafePtrs, PtrType.safePointee]
  have hno_nn_sl : stdNonNullSliceTy.hasNoSafePtrs = true := stdNonNullSliceTy_hasNoSafePtrs
  have hno_nn_thin : stdNonNullThinTy.hasNoSafePtrs = true := stdNonNullThinTy_hasNoSafePtrs
  have hlay_raw_thin : stdThinRawTy.layout? T = some (.Sized (Target.ptrSize T) (Target.ptrAlign T)) :=
    std_rawPtr_layout?_none T
  have hlay_nn_sl : stdNonNullSliceTy.layout? T = some (.Sized ((Target.ptrSize T).mulNat 2) (Target.ptrAlign T)) :=
    stdNonNullSliceTy_layout? T
  have hlay_nn_thin : stdNonNullThinTy.layout? T = some (.Sized (Target.ptrSize T) (Target.ptrAlign T)) := rfl
  have hsz_nn_thin := ty_wf_layout_sized_validSize T env.prog stdNonNullThinTy _ _ hwf_nn_thin hlay_nn_thin
  have hsz_nn_sl := ty_wf_layout_sized_validSize T env.prog stdNonNullSliceTy _ _ hwf_nn_sl hlay_nn_sl
  apply std_live_fn_spec_ctx_intro
  refine std_enter_fn_1 env TermPost func (ln 2) (ln 1) stdThinRawTy stdNonNullSliceTy _ _ _ _ _ _
    hargs (by rw [hret]; exact hf0) hf1 (by rw [hret]; decide) (by decide) (by rw [hret]; decide)
    hlay_raw_thin hlay_nn_sl ?_
  intro tid callers caller_fr nb ub caller_ret_ptr up fr_locals ret_ptr p1 id0 id1 v1 ty1
    fr hlive hprov0 hprov1 _ _ _ _
  iintro ⟨⟨⟨#HasNn, #HasPtr⟩, %hpre⟩, Htok0, Hun0, Htok1, Hp1, Hdst, Hcont⟩
  rcases hpre with ⟨harg, hinb, hnz⟩
  simp only [List.cons.injEq, Prod.mk.injEq, _root_.and_true] at harg
  rcases harg with ⟨rfl, rfl⟩
  dsimp only [fr]; rw [hstart]
  rw [hret] at hlive
  have hrl0 : func.locals.get func.ret = some stdThinRawTy := by rw [hret]; exact hf0
  std_val_hb hwide hlive hwf_nn_sl Hp1 hno_nn_sl at hbb0, hf1
  std_sl_hl hlive pt2 idt2 hprov_t2 Htok_t2 Hun_t2 at t2 with hbb0, hft2, hsz_nn_thin
  std_sl_hl hlive pt3 idt3 hprov_t3 Htok_t3 Hun_t3 at t3 with hbb0, hft3, hsz_nn_sl
  std_load_un_hb hwide hlive Hun_t3 Hp1 Hpt3 with hbb0, hft3, hf1, hwf_nn_sl, hno_nn_sl
  iapply (std_live_wp_call_1 hwide env TermPost tid _ (callers ++ [caller_fr]) _ up _ asNnName stdFnPtrTy
    func.calling_convention t3 t2 b4 ub0 asNnFn asNnPtr pt3 pt2 stdNonNullSliceTy stdNonNullSliceTy stdNonNullThinTy (ln 1) _
    (fun args => iprop(⌜args = [(.Ptr (thin_ptr.widen (some (.ElementCount cnt))), stdNonNullSliceTy)] ∧
      SpecInt.inBounds thin_ptr.addr .Unsigned (Target.ptrSize T) = true ∧ thin_ptr.addr ≠ 0⌝))
    (fun rv => iprop(⌜rv = .Ptr (thin_ptr.widen none)⌝)))
  { exact hbb0 }; { rfl }; { rfl }; { exact hft3 }; { exact hlive.get (by live_mem) }; { exact hwf_nn_sl }; { exact hno_nn_sl }
  { exact hft2 }; { exact hlive.get (by live_mem) }
  { exact han_ptr }; { exact han_from }; { exact han_wf }; { exact han_vsz }; { exact han_conv }; { exact han_ret }
  { exact std_abi_self_nonNull .None (Or.inl rfl) }; { exact han_args }; { exact han_a1 }
  { exact std_abi_self_nonNull .ElementCount (Or.inr rfl) }
  inext; isplitl [Hun_t2]; { iexact Hun_t2 }; isplitl [Hpt3]; { iexact Hpt3 }
  isplitr; { ipureintro; exact ⟨rfl, hinb, hnz⟩ }; isplitr; { iexact HasNn }
  iintro %rv2 %hrv2 #Hv2 Hpt2 Hpt3_un; subst hrv2
  dsimp only [StackFrame.jumpToBlock]
  std_val_hb hwide hlive hwf_nn_thin Hpt2 hno_nn_thin at hbb4, hft2
  std_goto_hb hbb4
  std_sd_un_hb hlive Htok_t3 Hpt3_un at t3 with hbb1, hft3
  iapply (std_live_wp_call_1 hwide env TermPost tid _ (callers ++ [caller_fr]) _ up _ asPtrName stdFnPtrTy
    func.calling_convention t2 (ln 0) b5 ub1 asPtrFn asPtrPtr pt2 ret_ptr stdNonNullThinTy stdNonNullThinTy stdThinRawTy (ln 1) _
    (fun args => iprop(⌜args = [(.Ptr (thin_ptr.widen none), stdNonNullThinTy)] ∧
      SpecInt.inBounds thin_ptr.addr .Unsigned (Target.ptrSize T) = true ∧ thin_ptr.addr ≠ 0⌝))
    (fun rv => iprop(⌜rv = .Ptr (thin_ptr.widen none)⌝)))
  { exact hbb1 }; { rfl }; { rfl }; { exact hft2 }; { exact hlive.get (by live_mem) }; { exact hwf_nn_thin }; { exact hno_nn_thin }
  { exact hf0 }; { exact hlive.get (by live_mem) }
  { exact hap_ptr }; { exact hap_from }; { exact hap_wf }; { exact hap_vsz }; { exact hap_conv }; { exact hap_ret }
  { exact std_abi_self_rawPtr .None (Or.inl rfl) }; { exact hap_args }; { exact hap_a1 }
  { exact std_abi_self_nonNull .None (Or.inl rfl) }
  inext; isplitl [Hun0]; { iexact Hun0 }; isplitl [Hpt2]; { iexact Hpt2 }
  isplitr; { ipureintro; exact ⟨rfl, hinb, hnz⟩ }; isplitr; { iexact HasPtr }
  iintro %rv0 %hrv0 #Hv0 Hp0 Hpt2_un; subst hrv0
  dsimp only [StackFrame.jumpToBlock]
  std_goto_hb hbb5
  std_sd_un_hb hlive Htok_t2 Hpt2_un at t2 with hbb3, hft2
  std_ret1_hb hwide hlive Htok0 Hp0 Htok1 Hp1 Hdst Hcont with hbb3, hret, hrl0, hlay_raw_thin, hwf_raw_thin, hno_raw_thin,
    id1, (.Ptr (thin_ptr.widen (some (.ElementCount cnt)))), stdNonNullSliceTy, hf1, hlay_nn_sl, hprov1
  ipureintro; rfl

/-! ## Section 2: `core::ptr::write` and `core::ptr::mut_ptr::write` -/

private theorem std_live_wp_validate_deref_raw_local_noSafe {T : Type} [Target T] {hlc : HasLC} {GF : BundledGFunctors}
    [InvGS_gen hlc GF] [BasicMemGS T GF] [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF]
    (hwide : Target.WidePtrWf T) (env : GlobalEnv (BasicMem T)) (TermPost : TerminationInfo → IProp GF)
    (tid : ThreadId) (exits : BbName → Thread (BasicMem T) → IProp GF)
    (callers : SpecList (StackFrame (BasicMem T))) (fr : StackFrame (BasicMem T))
    (up : SpecList (ThinPointer (BasicProvenance Unit))) (blk : BasicBlock)
    (pLoc : LocalName) (elemTy : Ty) (p_loc_ptr : ThinPointer (BasicProvenance Unit))
    (dq_loc : DFrac) (ptr : Pointer (BasicProvenance Unit)) (v : MrValue) (sz : Size) (al : Align)
    (hblk : fr.func.blocks.get fr.next_block = some blk) (hne : (fr.next_stmt == blk.statements.len) = false)
    (hstmt : blk.statements.indexAtM fr.next_stmt =
      .ret (.Validate (.Deref (.Load (.Local pLoc)) elemTy) false))
    (hfp : fr.func.locals.get pLoc = some (.Ptr (.Raw .None)))
    (hp : fr.locals.get pLoc = some p_loc_ptr)
    (hwf_p : (Ty.Ptr (.Raw .None)).Wf T env.prog)
    (hwf_el : elemTy.Wf T env.prog) (hno_el : elemTy.hasNoSafePtrs = true)
    (hmeta : ptr.metadata = none)
    (hlay_el : elemTy.layout? T = some (.Sized sz al))
    (hal_el : al.isAligned ptr.thin_pointer.addr = true) :
    let pl : MrPlace := { ptr := ptr, aligned := true }
    ▷ (live_place_pts T env { ptr := p_loc_ptr.widen none, aligned := true } dq_loc (.Ptr ptr) (.Ptr (.Raw .None)) ∗
        live_place_pts T env pl (.own 1) v elemTy ∗
        (live_place_pts T env { ptr := p_loc_ptr.widen none, aligned := true } dq_loc (.Ptr ptr) (.Ptr (.Raw .None)) -∗
          live_place_pts T env pl (.own 1) v elemTy -∗
          cfg_region_wp env TermPost tid exits
            { stack := callers ++ [{ fr with next_stmt := fr.next_stmt + 1 }], state := .Enabled, unwind_payloads := up })) ⊢
      cfg_region_wp env TermPost tid exits { stack := callers ++ [fr], state := .Enabled, unwind_payloads := up } := by
  intro pl
  refine cfg_region_wp_stmt env TermPost tid exits callers fr up blk
    (.Validate (.Deref (.Load (.Local pLoc)) elemTy) false) hblk hne hstmt _ ?_
  apply (iwp_evalStatement_validate_live (threadWP env TermPost) NoErrPost tid)
  apply (iwp_evalPlace_deref_raw (threadWP env TermPost) NoErrPost tid)
  iintro ⟨Hp, Hpl, Hk⟩
  ihave Hld := iwp_evalValue_load_local_noSafePtrs_live (threadWP env TermPost) NoErrPost tid
    { stack := callers ++ [fr], state := .Enabled, unwind_payloads := up }
    env fr pLoc (.Ptr (.Raw .None)) p_loc_ptr dq_loc (.Ptr ptr)
    (Thread.curFrame_append_singleton callers fr .Enabled up) hfp hp hwf_p
    (by simp [Ty.hasNoSafePtrs, PtrType.safePointee]) $$ Hp
  iapply IrisITree.wpi_wand $$ Hld; iintro %res ⟨%hres, Hp'⟩; subst hres; dsimp only
  iexists ptr, (.Raw .None), (.Sized sz al), al
  isplitr
  · ipureintro; exact ⟨rfl, rfl, rfl, Ty.layout_eq_ret_of_layout? T elemTy (.Sized sz al) hlay_el,
      by rw [hmeta]; rfl⟩
  simp only [hal_el]
  icases live_place_pts_extract_val_valid env pl (.own 1) v elemTy $$ Hpl with ⟨Hpl, #Hv_el⟩
  iexists v, (val_valid T env v elemTy : IProp GF)
  isplitr
  · ipureintro; refine ⟨hwf_el, hwide, ⟨callers, fr, rfl⟩, ?_⟩
    iintro #Hv_in
    ihave Hchk := iwp_checkValueDerefLang_of_noSafePtrs (threadWP env TermPost) NoErrPost tid
      env v elemTy hno_el $$ Hv_in
    iapply IrisITree.wpi_wand $$ Hchk; iintro %_ _; iexact Hv_in
  isplitl [Hpl]; · iexact Hpl
  isplitr; · iexact Hv_el
  · iintro ⟨Hpl', _⟩
    iexists callers, fr; isplitr; · ipureintro; exact ⟨rfl, trivial⟩
    iapply Hk $$ Hp' Hpl'

/-- `core::ptr::write` writing `v : elemTy` through `dst : *mut elemTy` into an uninitialized
    destination (1 BB). Parametric over any `hasNoSafePtrs` element type (`u64`, `ArcInner<u64>`, etc.). -/
theorem std_live_fn_spec_ptrWrite_uninit {T : Type} [Target T] (hwide : Target.WidePtrWf T)
    {hlc : HasLC} {GF : BundledGFunctors} [InvGS_gen hlc GF] [BasicMemGS T GF]
    [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF]
    (env : GlobalEnv (BasicMem T)) (TermPost : TerminationInfo → IProp GF)
    (func : Function) (t3 : LocalName) (b0 : BbName)
    (elemTy : Ty) (sz : Size) (al : Align) (valDeref : Bool)
    (dst_ptr : ThinPointer (BasicProvenance Unit)) (v : MrValue)
    (hlay_elem : elemTy.layout? T = some (.Sized sz al))
    (hno_elem : elemTy.hasNoSafePtrs = true)
    (hwf_fn : Function.Wf T func env.prog) (hstart : func.start = b0)
    (hargs : func.args = [ln 1, ln 2]) (hret : func.ret = ln 0)
    (ht3_ge : compare (ln 3) t3 ≠ .gt)
    (hne03 : ln 0 ≠ t3) (hne13 : ln 1 ≠ t3) (hne23 : ln 2 ≠ t3)
    (hf0 : func.locals.get (ln 0) = some unitTy)
    (hf1 : func.locals.get (ln 1) = some stdThinRawTy)
    (hf2 : func.locals.get (ln 2) = some elemTy)
    (hft3 : func.locals.get t3 = some stdThinRawTy)
    (hbb0 : func.blocks.get b0 = some ⟨
      [.Validate (.Local (ln 1)) true, .Validate (.Local (ln 2)) true, .StorageLive t3,
       .Assign (.Local t3) (.Load (.Local (ln 1))),
       .Assign (.Deref (.Load (.Local t3)) elemTy) (.Load (.Local (ln 2)))] ++
        (if valDeref then [.Validate (.Deref (.Load (.Local t3)) elemTy) false] else []) ++
      [.Assign (.Local (ln 0)) (.Tuple [] unitTy),
       .StorageDead t3], .Return, .Regular⟩) :
    ⊢ live_fn_spec env TermPost func
        (fun args => iprop(⌜args = [(.Ptr (dst_ptr.widen none), stdThinRawTy), (v, elemTy)] ∧
            al.isAligned dst_ptr.addr = true⌝ ∗
          live_place_pts_uninit T env { ptr := dst_ptr.widen none, aligned := true } (.own 1) elemTy))
        (fun rv => iprop(⌜rv = unitValue⌝ ∗
          live_place_pts T env { ptr := dst_ptr.widen none, aligned := true } (.own 1) v elemTy)) := by
  have hwf_unit : unitTy.Wf T env.prog := (Function.wf_locals_get hwf_fn hf0).1
  have hwf_thin : stdThinRawTy.Wf T env.prog := (Function.wf_locals_get hwf_fn hf1).1
  have hwf_elem : elemTy.Wf T env.prog := (Function.wf_locals_get hwf_fn hf2).1
  have hno_unit : unitTy.hasNoSafePtrs = true := by unfold unitTy Ty.hasNoSafePtrs; rw [Ty.hasNoSafePtrsFields.eq_def]
  have hno_thin : stdThinRawTy.hasNoSafePtrs = true := by simp [Ty.hasNoSafePtrs, PtrType.safePointee]
  have hlay_unit : unitTy.layout? T = some (.Sized ⟨0⟩ ⟨0⟩) := rfl
  have hlay_thin : stdThinRawTy.layout? T = some (.Sized (Target.ptrSize T) (Target.ptrAlign T)) :=
    std_rawPtr_layout?_none T
  have hsz_thin := ty_wf_layout_sized_validSize T env.prog stdThinRawTy _ _ hwf_thin hlay_thin
  refine std_enter_fn_2 env TermPost func (ln 3) (ln 1) (ln 2) unitTy stdThinRawTy elemTy _ _ _ _ _ _ _ _
    hargs (by rw [hret]; exact hf0) hf1 hf2
    (by rw [hret]; decide) (by decide) (by decide) (by rw [hret]; decide) (by rw [hret]; decide) (by decide)
    hlay_unit hlay_thin hlay_elem ?_
  intro tid callers caller_fr nb ub caller_ret_ptr up fr_locals ret_ptr p1 p2 id0 id1 id2 v1 v2 ty1 ty2
    fr hlive hprov0 hprov1 hprov2 _ _ _ _ _ _ _ _
  iintro ⟨⟨%hpre, Hpt_un⟩, Htok0, Hun0, Htok1, Hp1, Htok2, Hp2, Hdst, Hcont⟩
  rcases hpre with ⟨harg, hal_dst⟩
  simp only [List.cons.injEq, Prod.mk.injEq, _root_.and_true] at harg
  rcases harg with ⟨⟨rfl, rfl⟩, ⟨rfl, rfl⟩⟩
  dsimp only [fr]; rw [hstart]
  rw [hret] at hlive
  have hrl0 : func.locals.get func.ret = some unitTy := by rw [hret]; exact hf0
  std_val_hb hwide hlive hwf_thin Hp1 hno_thin at hbb0, hf1
  std_val_hb hwide hlive hwf_elem Hp2 hno_elem at hbb0, hf2
  std_sl_hl hlive pt3 idt3 hprov_t3 Htok_t3 Hun_t3 at t3 with hbb0, hft3, hsz_thin
  std_load_un_hb hwide hlive Hun_t3 Hp1 Hpt3 with hbb0, hft3, hf1, hwf_thin, hno_thin
  iapply (live_wp_assign_raw_deref_store_local_uninit hwide env TermPost tid _ (callers ++ [caller_fr]) _ up _
    t3 (ln 2) (.Raw .None) ty2 sz al pt3 p2 (dst_ptr.widen none) (.own 1) (.own 1) v2)
  { exact hbb0 }; { rfl }; { rfl }; { exact hft3 }; { exact hlive.get (by live_mem) }
  { exact hf2 }; { exact hlive.get (by live_mem) }; { exact hwf_thin }; { exact hwf_elem }
  { exact hno_elem }; { rfl }; { rfl }; { exact hlay_elem }
  { simpa [ThinPointer.widen] using hal_dst }
  inext; isplitl [Hpt3]; { iexact Hpt3 }; isplitl [Hpt_un]; { iexact Hpt_un }; isplitl [Hp2]; { iexact Hp2 }
  iintro Hpt3 Hpt_val Hp2; dsimp only
  have hval_opt :
      ⊢@{IProp GF} live_place_pts T env { ptr := pt3.widen none, aligned := true } (.own 1) (.Ptr (dst_ptr.widen none)) (.Ptr (.Raw .None)) ∗
        live_place_pts T env { ptr := dst_ptr.widen none, aligned := true } (.own 1) v2 ty2 -∗
        (live_place_pts T env { ptr := pt3.widen none, aligned := true } (.own 1) (.Ptr (dst_ptr.widen none)) (.Ptr (.Raw .None)) -∗
          live_place_pts T env { ptr := dst_ptr.widen none, aligned := true } (.own 1) v2 ty2 -∗
          cfg_region_wp env TermPost tid (fun _ _ => iprop(False)) { stack := callers ++ [caller_fr] ++ [{ func := func, locals := fr_locals.insertOnly t3 pt3, stack_pop_action := .BackToCaller (some nb) ub caller_ret_ptr, next_block := b0, next_stmt := 0 + 1 + 1 + 1 + 1 + 1 + (if valDeref then 1 else 0), extra := () }], state := .Enabled, unwind_payloads := up }) -∗
        cfg_region_wp env TermPost tid (fun _ _ => iprop(False)) { stack := callers ++ [caller_fr] ++ [{ func := func, locals := fr_locals.insertOnly t3 pt3, stack_pop_action := .BackToCaller (some nb) ub caller_ret_ptr, next_block := b0, next_stmt := 0 + 1 + 1 + 1 + 1 + 1, extra := () }], state := .Enabled, unwind_payloads := up } := by
    iintro ⟨Hpt3, Hpt_val⟩ Hk; cases valDeref
    · simp only [Bool.false_eq_true, ↓reduceIte, Int.add_zero]; iapply Hk $$ Hpt3 Hpt_val
    · simp only [ite_true] at hbb0 ⊢
      iapply (std_live_wp_validate_deref_raw_local_noSafe hwide env TermPost tid _ (callers ++ [caller_fr]) _ up _ t3 ty2 pt3 (.own 1) (dst_ptr.widen none) v2 sz al)
      { exact hbb0 }; { rfl }; { rfl }; { exact hft3 }; { exact hlive.get (by live_mem) }; { exact hwf_thin }; { exact hwf_elem }; { exact hno_elem }; { rfl }; { exact hlay_elem }; { simpa [ThinPointer.widen] using hal_dst }
      inext; isplitl [Hpt3]; { iexact Hpt3 }; isplitl [Hpt_val]; { iexact Hpt_val }; iintro Hpt3 Hpt_val; iapply Hk $$ Hpt3 Hpt_val
  iapply hval_opt $$ [Hpt3 Hpt_val]; { isplitl [Hpt3]; { iexact Hpt3 }; iexact Hpt_val }; iintro Hpt3 Hpt_val
  cases valDeref <;> (
    simp only [Bool.false_eq_true, ↓reduceIte, List.nil_append, List.cons_append] at hbb0 ⊢
    iapply (live_wp_assign_unit_tuple_uninit hwide)
    { exact hbb0 }; { rfl }; { rfl }; { exact hf0 }; { exact hlive.get (by live_mem) }; { exact hwf_unit }
    inext; isplitl [Hun0]; { iexact Hun0 }; iintro Hp0
    std_sd_hb hlive Htok_t3 Hpt3 at t3 with hbb0, hft3
    std_ret2_hb hwide hlive Htok0 Hp0 Htok1 Hp1 Htok2 Hp2 Hdst Hcont with hbb0, hret, hrl0, hlay_unit, hwf_unit, hno_unit,
      id1, (.Ptr (dst_ptr.widen none)), stdThinRawTy, hf1, hlay_thin, hprov1,
      id2, v2, ty2, hf2, hlay_elem, hprov2
    isplitr; · ipureintro; rfl
    iexact Hpt_val)

/-- `core::ptr::write` overwriting an already-initialized destination `v_old : elemTy` with `v : elemTy` (1 BB). -/
theorem std_live_fn_spec_ptrWrite {T : Type} [Target T] (hwide : Target.WidePtrWf T)
    {hlc : HasLC} {GF : BundledGFunctors} [InvGS_gen hlc GF] [BasicMemGS T GF]
    [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF]
    (env : GlobalEnv (BasicMem T)) (TermPost : TerminationInfo → IProp GF)
    (func : Function) (t3 : LocalName) (b0 : BbName)
    (elemTy : Ty) (sz : Size) (al : Align) (valDeref : Bool)
    (dst_ptr : ThinPointer (BasicProvenance Unit)) (v_old v : MrValue)
    (hlay_elem : elemTy.layout? T = some (.Sized sz al))
    (hno_elem : elemTy.hasNoSafePtrs = true)
    (hwf_fn : Function.Wf T func env.prog) (hstart : func.start = b0)
    (hargs : func.args = [ln 1, ln 2]) (hret : func.ret = ln 0)
    (ht3_ge : compare (ln 3) t3 ≠ .gt)
    (hne03 : ln 0 ≠ t3) (hne13 : ln 1 ≠ t3) (hne23 : ln 2 ≠ t3)
    (hf0 : func.locals.get (ln 0) = some unitTy)
    (hf1 : func.locals.get (ln 1) = some stdThinRawTy)
    (hf2 : func.locals.get (ln 2) = some elemTy)
    (hft3 : func.locals.get t3 = some stdThinRawTy)
    (hbb0 : func.blocks.get b0 = some ⟨
      [.Validate (.Local (ln 1)) true, .Validate (.Local (ln 2)) true, .StorageLive t3,
       .Assign (.Local t3) (.Load (.Local (ln 1))),
       .Assign (.Deref (.Load (.Local t3)) elemTy) (.Load (.Local (ln 2)))] ++
        (if valDeref then [.Validate (.Deref (.Load (.Local t3)) elemTy) false] else []) ++
      [.Assign (.Local (ln 0)) (.Tuple [] unitTy),
       .StorageDead t3], .Return, .Regular⟩) :
    ⊢ live_fn_spec env TermPost func
        (fun args => iprop(⌜args = [(.Ptr (dst_ptr.widen none), stdThinRawTy), (v, elemTy)] ∧
            al.isAligned dst_ptr.addr = true⌝ ∗
          live_place_pts T env { ptr := dst_ptr.widen none, aligned := true } (.own 1) v_old elemTy))
        (fun rv => iprop(⌜rv = unitValue⌝ ∗
          live_place_pts T env { ptr := dst_ptr.widen none, aligned := true } (.own 1) v elemTy)) := by
  have hwf_unit : unitTy.Wf T env.prog := (Function.wf_locals_get hwf_fn hf0).1
  have hwf_thin : stdThinRawTy.Wf T env.prog := (Function.wf_locals_get hwf_fn hf1).1
  have hwf_elem : elemTy.Wf T env.prog := (Function.wf_locals_get hwf_fn hf2).1
  have hno_unit : unitTy.hasNoSafePtrs = true := by unfold unitTy Ty.hasNoSafePtrs; rw [Ty.hasNoSafePtrsFields.eq_def]
  have hno_thin : stdThinRawTy.hasNoSafePtrs = true := by simp [Ty.hasNoSafePtrs, PtrType.safePointee]
  have hlay_unit : unitTy.layout? T = some (.Sized ⟨0⟩ ⟨0⟩) := rfl
  have hlay_thin : stdThinRawTy.layout? T = some (.Sized (Target.ptrSize T) (Target.ptrAlign T)) :=
    std_rawPtr_layout?_none T
  have hsz_thin := ty_wf_layout_sized_validSize T env.prog stdThinRawTy _ _ hwf_thin hlay_thin
  refine std_enter_fn_2 env TermPost func (ln 3) (ln 1) (ln 2) unitTy stdThinRawTy elemTy _ _ _ _ _ _ _ _
    hargs (by rw [hret]; exact hf0) hf1 hf2
    (by rw [hret]; decide) (by decide) (by decide) (by rw [hret]; decide) (by rw [hret]; decide) (by decide)
    hlay_unit hlay_thin hlay_elem ?_
  intro tid callers caller_fr nb ub caller_ret_ptr up fr_locals ret_ptr p1 p2 id0 id1 id2 v1 v2 ty1 ty2
    fr hlive hprov0 hprov1 hprov2 _ _ _ _ _ _ _ _
  iintro ⟨⟨%hpre, Hpt_old⟩, Htok0, Hun0, Htok1, Hp1, Htok2, Hp2, Hdst, Hcont⟩
  rcases hpre with ⟨harg, hal_dst⟩
  simp only [List.cons.injEq, Prod.mk.injEq, _root_.and_true] at harg
  rcases harg with ⟨⟨rfl, rfl⟩, ⟨rfl, rfl⟩⟩
  dsimp only [fr]; rw [hstart]
  rw [hret] at hlive
  have hrl0 : func.locals.get func.ret = some unitTy := by rw [hret]; exact hf0
  std_val_hb hwide hlive hwf_thin Hp1 hno_thin at hbb0, hf1
  std_val_hb hwide hlive hwf_elem Hp2 hno_elem at hbb0, hf2
  std_sl_hl hlive pt3 idt3 hprov_t3 Htok_t3 Hun_t3 at t3 with hbb0, hft3, hsz_thin
  std_load_un_hb hwide hlive Hun_t3 Hp1 Hpt3 with hbb0, hft3, hf1, hwf_thin, hno_thin
  iapply (live_wp_assign_raw_deref_store_local hwide env TermPost tid _ (callers ++ [caller_fr]) _ up _
    t3 (ln 2) (.Raw .None) ty2 sz al pt3 p2 (dst_ptr.widen none) (.own 1) (.own 1) v_old v2)
  { exact hbb0 }; { rfl }; { rfl }; { exact hft3 }; { exact hlive.get (by live_mem) }
  { exact hf2 }; { exact hlive.get (by live_mem) }; { exact hwf_thin }; { exact hwf_elem }
  { exact hno_elem }; { rfl }; { rfl }; { exact hlay_elem }
  { simpa [ThinPointer.widen] using hal_dst }
  inext; isplitl [Hpt3]; { iexact Hpt3 }; isplitl [Hpt_old]; { iexact Hpt_old }; isplitl [Hp2]; { iexact Hp2 }
  iintro Hpt3 Hpt_val Hp2; dsimp only
  have hval_opt :
      ⊢@{IProp GF} live_place_pts T env { ptr := pt3.widen none, aligned := true } (.own 1) (.Ptr (dst_ptr.widen none)) (.Ptr (.Raw .None)) ∗
        live_place_pts T env { ptr := dst_ptr.widen none, aligned := true } (.own 1) v2 ty2 -∗
        (live_place_pts T env { ptr := pt3.widen none, aligned := true } (.own 1) (.Ptr (dst_ptr.widen none)) (.Ptr (.Raw .None)) -∗
          live_place_pts T env { ptr := dst_ptr.widen none, aligned := true } (.own 1) v2 ty2 -∗
          cfg_region_wp env TermPost tid (fun _ _ => iprop(False)) { stack := callers ++ [caller_fr] ++ [{ func := func, locals := fr_locals.insertOnly t3 pt3, stack_pop_action := .BackToCaller (some nb) ub caller_ret_ptr, next_block := b0, next_stmt := 0 + 1 + 1 + 1 + 1 + 1 + (if valDeref then 1 else 0), extra := () }], state := .Enabled, unwind_payloads := up }) -∗
        cfg_region_wp env TermPost tid (fun _ _ => iprop(False)) { stack := callers ++ [caller_fr] ++ [{ func := func, locals := fr_locals.insertOnly t3 pt3, stack_pop_action := .BackToCaller (some nb) ub caller_ret_ptr, next_block := b0, next_stmt := 0 + 1 + 1 + 1 + 1 + 1, extra := () }], state := .Enabled, unwind_payloads := up } := by
    iintro ⟨Hpt3, Hpt_val⟩ Hk; cases valDeref
    · simp only [Bool.false_eq_true, ↓reduceIte, Int.add_zero]; iapply Hk $$ Hpt3 Hpt_val
    · simp only [ite_true] at hbb0 ⊢
      iapply (std_live_wp_validate_deref_raw_local_noSafe hwide env TermPost tid _ (callers ++ [caller_fr]) _ up _ t3 ty2 pt3 (.own 1) (dst_ptr.widen none) v2 sz al)
      { exact hbb0 }; { rfl }; { rfl }; { exact hft3 }; { exact hlive.get (by live_mem) }; { exact hwf_thin }; { exact hwf_elem }; { exact hno_elem }; { rfl }; { exact hlay_elem }; { simpa [ThinPointer.widen] using hal_dst }
      inext; isplitl [Hpt3]; { iexact Hpt3 }; isplitl [Hpt_val]; { iexact Hpt_val }; iintro Hpt3 Hpt_val; iapply Hk $$ Hpt3 Hpt_val
  iapply hval_opt $$ [Hpt3 Hpt_val]; { isplitl [Hpt3]; { iexact Hpt3 }; iexact Hpt_val }; iintro Hpt3 Hpt_val
  cases valDeref <;> (
    simp only [Bool.false_eq_true, ↓reduceIte, List.nil_append, List.cons_append] at hbb0 ⊢
    iapply (live_wp_assign_unit_tuple_uninit hwide)
    { exact hbb0 }; { rfl }; { rfl }; { exact hf0 }; { exact hlive.get (by live_mem) }; { exact hwf_unit }
    inext; isplitl [Hun0]; { iexact Hun0 }; iintro Hp0
    std_sd_hb hlive Htok_t3 Hpt3 at t3 with hbb0, hft3
    std_ret2_hb hwide hlive Htok0 Hp0 Htok1 Hp1 Htok2 Hp2 Hdst Hcont with hbb0, hret, hrl0, hlay_unit, hwf_unit, hno_unit,
      id1, (.Ptr (dst_ptr.widen none)), stdThinRawTy, hf1, hlay_thin, hprov1,
      id2, v2, ty2, hf2, hlay_elem, hprov2
    isplitr; · ipureintro; rfl
    iexact Hpt_val)

private theorem std_live_fn_spec_mutPtrWrite_gen {T : Type} [Target T] (hwide : Target.WidePtrWf T)
    {hlc : HasLC} {GF : BundledGFunctors} [InvGS_gen hlc GF] [BasicMemGS T GF]
    [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF]
    (env : GlobalEnv (BasicMem T)) (TermPost : TerminationInfo → IProp GF)
    (func writeFn : Function) (writeName : FnName) (t3 t4 : LocalName)
    (b0 b1 bw : BbName) (ub0 : Option BbName)
    (elemTy : Ty) (sz : Size) (al : Align)
    (writePtr dst_ptr : ThinPointer (BasicProvenance Unit)) (v : MrValue)
    (Pmem Qmem : IProp GF)
    (hlay_elem : elemTy.layout? T = some (.Sized sz al))
    (hno_elem : elemTy.hasNoSafePtrs = true)
    (hcompat_elem : checkAbiCompatibility elemTy elemTy = .ret true)
    (hwf_fn : Function.Wf T func env.prog) (hstart : func.start = b0)
    (hargs : func.args = [ln 1, ln 2]) (hret : func.ret = ln 0)
    (ht3_ge : compare (ln 3) t3 ≠ .gt) (ht4_ge : compare (ln 3) t4 ≠ .gt)
    (hne03 : ln 0 ≠ t3) (hne13 : ln 1 ≠ t3) (hne23 : ln 2 ≠ t3)
    (hne04 : ln 0 ≠ t4) (hne14 : ln 1 ≠ t4) (hne24 : ln 2 ≠ t4) (hne34 : t3 ≠ t4)
    (hf0 : func.locals.get (ln 0) = some unitTy)
    (hf1 : func.locals.get (ln 1) = some stdThinRawTy)
    (hf2 : func.locals.get (ln 2) = some elemTy)
    (hft3 : func.locals.get t3 = some stdThinRawTy)
    (hft4 : func.locals.get t4 = some elemTy)
    (hbb0 : func.blocks.get b0 = some ⟨
      [.Validate (.Local (ln 1)) true, .Validate (.Local (ln 2)) true,
       .StorageLive t3, .Assign (.Local t3) (.Load (.Local (ln 1))),
       .StorageLive t4, .Assign (.Local t4) (.Load (.Local (ln 2)))],
      .Call (.Constant (.FnPointer writeName) stdFnPtrTy) func.calling_convention
        [.InPlace (.Local t3), .InPlace (.Local t4)] (.Local (ln 0)) (some bw) ub0, .Regular⟩)
    (hbbw : func.blocks.get bw = some ⟨[], .Goto b1, .Regular⟩)
    (hbb1 : func.blocks.get b1 = some ⟨[.StorageDead t4, .StorageDead t3], .Return, .Regular⟩)
    (hw_ptr : env.fn_ptrs.get writeName = some writePtr)
    (hw_from : (env.fnFromPtr (.Ptr (writePtr.widen none))).run = .ret (.ok writeFn))
    (hw_wf : Function.Wf T writeFn env.prog) (hw_vsz : writeFn.localsValidSize T = true)
    (hw_conv : func.calling_convention = writeFn.calling_convention)
    (hw_ret : writeFn.locals.get writeFn.ret = some unitTy)
    (hw_args : writeFn.args = [ln 1, ln 2])
    (hw_a1 : writeFn.locals.get (ln 1) = some stdThinRawTy)
    (hw_a2 : writeFn.locals.get (ln 2) = some elemTy) :
    live_fn_spec env TermPost writeFn
        (fun args => iprop(⌜args = [(.Ptr (dst_ptr.widen none), stdThinRawTy), (v, elemTy)] ∧
            al.isAligned dst_ptr.addr = true⌝ ∗ Pmem))
        (fun rv => iprop(⌜rv = unitValue⌝ ∗ Qmem)) ⊢
      live_fn_spec env TermPost func
        (fun args => iprop(⌜args = [(.Ptr (dst_ptr.widen none), stdThinRawTy), (v, elemTy)] ∧
            al.isAligned dst_ptr.addr = true⌝ ∗ Pmem))
        (fun rv => iprop(⌜rv = unitValue⌝ ∗ Qmem)) := by
  have hwf_unit : unitTy.Wf T env.prog := (Function.wf_locals_get hwf_fn hf0).1
  have hwf_thin : stdThinRawTy.Wf T env.prog := (Function.wf_locals_get hwf_fn hf1).1
  have hwf_elem : elemTy.Wf T env.prog := (Function.wf_locals_get hwf_fn hf2).1
  have hno_unit : unitTy.hasNoSafePtrs = true := by unfold unitTy Ty.hasNoSafePtrs; rw [Ty.hasNoSafePtrsFields.eq_def]
  have hno_thin : stdThinRawTy.hasNoSafePtrs = true := by simp [Ty.hasNoSafePtrs, PtrType.safePointee]
  have hlay_unit : unitTy.layout? T = some (.Sized ⟨0⟩ ⟨0⟩) := rfl
  have hlay_thin : stdThinRawTy.layout? T = some (.Sized (Target.ptrSize T) (Target.ptrAlign T)) :=
    std_rawPtr_layout?_none T
  have hsz_thin := ty_wf_layout_sized_validSize T env.prog stdThinRawTy _ _ hwf_thin hlay_thin
  have hsz_elem := ty_wf_layout_sized_validSize T env.prog elemTy _ _ hwf_elem hlay_elem
  apply std_live_fn_spec_ctx_intro
  refine std_enter_fn_2 env TermPost func (ln 3) (ln 1) (ln 2) unitTy stdThinRawTy elemTy _ _ _ _ _ _ _ _
    hargs (by rw [hret]; exact hf0) hf1 hf2
    (by rw [hret]; decide) (by decide) (by decide) (by rw [hret]; decide) (by rw [hret]; decide) (by decide)
    hlay_unit hlay_thin hlay_elem ?_
  intro tid callers caller_fr nb ub caller_ret_ptr up fr_locals ret_ptr p1 p2 id0 id1 id2 v1 v2 ty1 ty2
    fr hlive hprov0 hprov1 hprov2 _ _ _ _ _ _ _ _
  iintro ⟨⟨#Hwrite, %hpre, HP⟩, Htok0, Hun0, Htok1, Hp1, Htok2, Hp2, Hdst, Hcont⟩
  rcases hpre with ⟨harg, hal_dst⟩
  simp only [List.cons.injEq, Prod.mk.injEq, _root_.and_true] at harg
  rcases harg with ⟨⟨rfl, rfl⟩, ⟨rfl, rfl⟩⟩
  dsimp only [fr]; rw [hstart]
  rw [hret] at hlive
  have hrl0 : func.locals.get func.ret = some unitTy := by rw [hret]; exact hf0
  std_val_hb hwide hlive hwf_thin Hp1 hno_thin at hbb0, hf1
  std_val_hb hwide hlive hwf_elem Hp2 hno_elem at hbb0, hf2
  std_sl_hl hlive pt3 idt3 hprov_t3 Htok_t3 Hun_t3 at t3 with hbb0, hft3, hsz_thin
  std_load_un_hb hwide hlive Hun_t3 Hp1 Hpt3 with hbb0, hft3, hf1, hwf_thin, hno_thin
  std_sl_hl hlive pt4 idt4 hprov_t4 Htok_t4 Hun_t4 at t4 with hbb0, hft4, hsz_elem
  std_load_un_hb hwide hlive Hun_t4 Hp2 Hpt4 with hbb0, hft4, hf2, hwf_elem, hno_elem
  iapply (std_live_wp_call_2 hwide env TermPost tid _ (callers ++ [caller_fr]) _ up _ writeName stdFnPtrTy
    func.calling_convention t3 t4 (ln 0) bw ub0 writeFn writePtr pt3 pt4 ret_ptr
    stdThinRawTy ty2 stdThinRawTy ty2 unitTy (ln 1) (ln 2) _ _
    (fun args => iprop(⌜args = [(.Ptr (dst_ptr.widen none), stdThinRawTy), (v2, ty2)] ∧
        al.isAligned dst_ptr.addr = true⌝ ∗ Pmem))
    (fun rv => iprop(⌜rv = unitValue⌝ ∗ Qmem)))
  { exact hbb0 }; { rfl }; { rfl }
  { exact hft3 }; { exact hlive.get (by live_mem) }; { exact hwf_thin }; { exact hno_thin }
  { exact hft4 }; { exact hlive.get (by live_mem) }; { exact hwf_elem }; { exact hno_elem }
  { exact hf0 }; { exact hlive.get (by live_mem) }
  { exact hw_ptr }; { exact hw_from }; { exact hw_wf }; { exact hw_vsz }; { exact hw_conv }; { exact hw_ret }
  { exact std_abi_self_unit }; { exact hw_args }; { exact hw_a1 }; { exact hw_a2 }
  { exact std_abi_self_rawPtr .None (Or.inl rfl) }; { exact hcompat_elem }
  inext; isplitl [Hun0]; { iexact Hun0 }; isplitl [Hpt3]; { iexact Hpt3 }; isplitl [Hpt4]; { iexact Hpt4 }
  isplitl [HP]
  { isplitr; { ipureintro; exact ⟨rfl, hal_dst⟩ }; iexact HP }
  isplitr; { iexact Hwrite }
  iintro %rv0 ⟨%hrv0, HQ⟩ #Hv0 Hp0 Hpt3_un Hpt4_un; subst hrv0
  dsimp only [StackFrame.jumpToBlock]
  std_goto_hb hbbw
  std_sd_un_hb hlive Htok_t4 Hpt4_un at t4 with hbb1, hft4
  std_sd_un_hb hlive Htok_t3 Hpt3_un at t3 with hbb1, hft3
  std_ret2_hb hwide hlive Htok0 Hp0 Htok1 Hp1 Htok2 Hp2 Hdst Hcont with hbb1, hret, hrl0, hlay_unit, hwf_unit, hno_unit,
    id1, (.Ptr (dst_ptr.widen none)), stdThinRawTy, hf1, hlay_thin, hprov1,
    id2, v2, ty2, hf2, hlay_elem, hprov2
  isplitr; · ipureintro; rfl
  iexact HQ

/-- `core::ptr::mut_ptr::write` writing `v : elemTy` into an uninitialized heap target (4 BBs, calls `ptr::write`). -/
theorem std_live_fn_spec_mutPtrWrite_uninit {T : Type} [Target T] (hwide : Target.WidePtrWf T)
    {hlc : HasLC} {GF : BundledGFunctors} [InvGS_gen hlc GF] [BasicMemGS T GF]
    [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF]
    (env : GlobalEnv (BasicMem T)) (TermPost : TerminationInfo → IProp GF)
    (func writeFn : Function) (writeName : FnName) (t3 t4 : LocalName)
    (b0 b1 bw : BbName) (ub0 : Option BbName)
    (elemTy : Ty) (sz : Size) (al : Align)
    (writePtr dst_ptr : ThinPointer (BasicProvenance Unit)) (v : MrValue)
    (hlay_elem : elemTy.layout? T = some (.Sized sz al))
    (hno_elem : elemTy.hasNoSafePtrs = true)
    (hcompat_elem : checkAbiCompatibility elemTy elemTy = .ret true)
    (hwf_fn : Function.Wf T func env.prog) (hstart : func.start = b0)
    (hargs : func.args = [ln 1, ln 2]) (hret : func.ret = ln 0)
    (ht3_ge : compare (ln 3) t3 ≠ .gt) (ht4_ge : compare (ln 3) t4 ≠ .gt)
    (hne03 : ln 0 ≠ t3) (hne13 : ln 1 ≠ t3) (hne23 : ln 2 ≠ t3)
    (hne04 : ln 0 ≠ t4) (hne14 : ln 1 ≠ t4) (hne24 : ln 2 ≠ t4) (hne34 : t3 ≠ t4)
    (hf0 : func.locals.get (ln 0) = some unitTy)
    (hf1 : func.locals.get (ln 1) = some stdThinRawTy)
    (hf2 : func.locals.get (ln 2) = some elemTy)
    (hft3 : func.locals.get t3 = some stdThinRawTy)
    (hft4 : func.locals.get t4 = some elemTy)
    (hbb0 : func.blocks.get b0 = some ⟨
      [.Validate (.Local (ln 1)) true, .Validate (.Local (ln 2)) true,
       .StorageLive t3, .Assign (.Local t3) (.Load (.Local (ln 1))),
       .StorageLive t4, .Assign (.Local t4) (.Load (.Local (ln 2)))],
      .Call (.Constant (.FnPointer writeName) stdFnPtrTy) func.calling_convention
        [.InPlace (.Local t3), .InPlace (.Local t4)] (.Local (ln 0)) (some bw) ub0, .Regular⟩)
    (hbbw : func.blocks.get bw = some ⟨[], .Goto b1, .Regular⟩)
    (hbb1 : func.blocks.get b1 = some ⟨[.StorageDead t4, .StorageDead t3], .Return, .Regular⟩)
    (hw_ptr : env.fn_ptrs.get writeName = some writePtr)
    (hw_from : (env.fnFromPtr (.Ptr (writePtr.widen none))).run = .ret (.ok writeFn))
    (hw_wf : Function.Wf T writeFn env.prog) (hw_vsz : writeFn.localsValidSize T = true)
    (hw_conv : func.calling_convention = writeFn.calling_convention)
    (hw_ret : writeFn.locals.get writeFn.ret = some unitTy)
    (hw_args : writeFn.args = [ln 1, ln 2])
    (hw_a1 : writeFn.locals.get (ln 1) = some stdThinRawTy)
    (hw_a2 : writeFn.locals.get (ln 2) = some elemTy) :
    live_fn_spec env TermPost writeFn
        (fun args => iprop(⌜args = [(.Ptr (dst_ptr.widen none), stdThinRawTy), (v, elemTy)] ∧
            al.isAligned dst_ptr.addr = true⌝ ∗
          live_place_pts_uninit T env { ptr := dst_ptr.widen none, aligned := true } (.own 1) elemTy))
        (fun rv => iprop(⌜rv = unitValue⌝ ∗
          live_place_pts T env { ptr := dst_ptr.widen none, aligned := true } (.own 1) v elemTy)) ⊢
      live_fn_spec env TermPost func
        (fun args => iprop(⌜args = [(.Ptr (dst_ptr.widen none), stdThinRawTy), (v, elemTy)] ∧
            al.isAligned dst_ptr.addr = true⌝ ∗
          live_place_pts_uninit T env { ptr := dst_ptr.widen none, aligned := true } (.own 1) elemTy))
        (fun rv => iprop(⌜rv = unitValue⌝ ∗
          live_place_pts T env { ptr := dst_ptr.widen none, aligned := true } (.own 1) v elemTy)) :=
  std_live_fn_spec_mutPtrWrite_gen hwide env TermPost func writeFn writeName t3 t4 b0 b1 bw ub0
    elemTy sz al writePtr dst_ptr v _ _ hlay_elem hno_elem hcompat_elem hwf_fn hstart hargs hret
    ht3_ge ht4_ge hne03 hne13 hne23 hne04 hne14 hne24 hne34 hf0 hf1 hf2 hft3 hft4
    hbb0 hbbw hbb1 hw_ptr hw_from hw_wf hw_vsz hw_conv hw_ret hw_args hw_a1 hw_a2

/-- `core::ptr::mut_ptr::write` overwriting an already-initialized `v_old : elemTy` (4 BBs, calls `ptr::write`). -/
theorem std_live_fn_spec_mutPtrWrite {T : Type} [Target T] (hwide : Target.WidePtrWf T)
    {hlc : HasLC} {GF : BundledGFunctors} [InvGS_gen hlc GF] [BasicMemGS T GF]
    [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF]
    (env : GlobalEnv (BasicMem T)) (TermPost : TerminationInfo → IProp GF)
    (func writeFn : Function) (writeName : FnName) (t3 t4 : LocalName)
    (b0 b1 bw : BbName) (ub0 : Option BbName)
    (elemTy : Ty) (sz : Size) (al : Align)
    (writePtr dst_ptr : ThinPointer (BasicProvenance Unit)) (v_old v : MrValue)
    (hlay_elem : elemTy.layout? T = some (.Sized sz al))
    (hno_elem : elemTy.hasNoSafePtrs = true)
    (hcompat_elem : checkAbiCompatibility elemTy elemTy = .ret true)
    (hwf_fn : Function.Wf T func env.prog) (hstart : func.start = b0)
    (hargs : func.args = [ln 1, ln 2]) (hret : func.ret = ln 0)
    (ht3_ge : compare (ln 3) t3 ≠ .gt) (ht4_ge : compare (ln 3) t4 ≠ .gt)
    (hne03 : ln 0 ≠ t3) (hne13 : ln 1 ≠ t3) (hne23 : ln 2 ≠ t3)
    (hne04 : ln 0 ≠ t4) (hne14 : ln 1 ≠ t4) (hne24 : ln 2 ≠ t4) (hne34 : t3 ≠ t4)
    (hf0 : func.locals.get (ln 0) = some unitTy)
    (hf1 : func.locals.get (ln 1) = some stdThinRawTy)
    (hf2 : func.locals.get (ln 2) = some elemTy)
    (hft3 : func.locals.get t3 = some stdThinRawTy)
    (hft4 : func.locals.get t4 = some elemTy)
    (hbb0 : func.blocks.get b0 = some ⟨
      [.Validate (.Local (ln 1)) true, .Validate (.Local (ln 2)) true,
       .StorageLive t3, .Assign (.Local t3) (.Load (.Local (ln 1))),
       .StorageLive t4, .Assign (.Local t4) (.Load (.Local (ln 2)))],
      .Call (.Constant (.FnPointer writeName) stdFnPtrTy) func.calling_convention
        [.InPlace (.Local t3), .InPlace (.Local t4)] (.Local (ln 0)) (some bw) ub0, .Regular⟩)
    (hbbw : func.blocks.get bw = some ⟨[], .Goto b1, .Regular⟩)
    (hbb1 : func.blocks.get b1 = some ⟨[.StorageDead t4, .StorageDead t3], .Return, .Regular⟩)
    (hw_ptr : env.fn_ptrs.get writeName = some writePtr)
    (hw_from : (env.fnFromPtr (.Ptr (writePtr.widen none))).run = .ret (.ok writeFn))
    (hw_wf : Function.Wf T writeFn env.prog) (hw_vsz : writeFn.localsValidSize T = true)
    (hw_conv : func.calling_convention = writeFn.calling_convention)
    (hw_ret : writeFn.locals.get writeFn.ret = some unitTy)
    (hw_args : writeFn.args = [ln 1, ln 2])
    (hw_a1 : writeFn.locals.get (ln 1) = some stdThinRawTy)
    (hw_a2 : writeFn.locals.get (ln 2) = some elemTy) :
    live_fn_spec env TermPost writeFn
        (fun args => iprop(⌜args = [(.Ptr (dst_ptr.widen none), stdThinRawTy), (v, elemTy)] ∧
            al.isAligned dst_ptr.addr = true⌝ ∗
          live_place_pts T env { ptr := dst_ptr.widen none, aligned := true } (.own 1) v_old elemTy))
        (fun rv => iprop(⌜rv = unitValue⌝ ∗
          live_place_pts T env { ptr := dst_ptr.widen none, aligned := true } (.own 1) v elemTy)) ⊢
      live_fn_spec env TermPost func
        (fun args => iprop(⌜args = [(.Ptr (dst_ptr.widen none), stdThinRawTy), (v, elemTy)] ∧
            al.isAligned dst_ptr.addr = true⌝ ∗
          live_place_pts T env { ptr := dst_ptr.widen none, aligned := true } (.own 1) v_old elemTy))
        (fun rv => iprop(⌜rv = unitValue⌝ ∗
          live_place_pts T env { ptr := dst_ptr.widen none, aligned := true } (.own 1) v elemTy)) :=
  std_live_fn_spec_mutPtrWrite_gen hwide env TermPost func writeFn writeName t3 t4 b0 b1 bw ub0
    elemTy sz al writePtr dst_ptr v _ _ hlay_elem hno_elem hcompat_elem hwf_fn hstart hargs hret
    ht3_ge ht4_ge hne03 hne13 hne23 hne04 hne14 hne24 hne34 hf0 hf1 hf2 hft3 hft4
    hbb0 hbbw hbb1 hw_ptr hw_from hw_wf hw_vsz hw_conv hw_ret hw_args hw_a1 hw_a2

end StdPtrExt

end LLBC.Showcases
