/-
  Standard Core & Alloc Pointer Specifications
  (`Showcases/StdAllocPtrWP.lean`).

  Re-exports `Proofs.LLBC.Showcases.StdAllocPtrBaseWP` (Section 0 canonical std types
  and core `cfg_region_wp` helpers, plus Section 1 base entry/ABI combinators and
  `check_language_ub::runtime`) and provides the remaining Section 1 UB & raw-pointer
  `live_fn_spec` combinators matching the exact Charon `0.1.340` monomorphized MiniRust
  CFGs shared across `containers.llbc` (`Box<u64>`) and `arc.llbc` (`Box<ArcInner<u64>>`):

  - Compact call, `NonNull` validation, and return combinators (`std_live_wp_call_{0,1,2}`,
    `std_val_hb`, `std_ret{0,1}_hb`, etc.).
  - UB & Raw-Pointer Shims: `check_language_ub`, `mut_ptr::cast`, `mut_ptr::cast_const`,
    `const_ptr::cast`, `non_null::cast`, `const_ptr::addr`, `const_ptr::is_null::runtime`,
    `const_ptr::is_null`, `mut_ptr::is_null`, `NonNull::new_unchecked`, `NonNull::new`,
    `NonNull::as_ptr`, `Option::ok_or`, `Result::branch`.

  Companion modules:
  - `Showcases/StdAllocPtrBaseWP.lean`: Section 0 & Section 1 base combinators (re-exported here).
  - `Showcases/StdAllocPtrExtWP.lean`: wide-slice-to-thin `NonNull::<[T]>::cast::<U>`,
    2-call `NonNull::<[T]>::as_mut_ptr`, and `mut_ptr::write` / `ptr::write`.
  - `Showcases/StdAllocLayoutWP.lean`: Section 2 (`Layout` & size/align intrinsics) and
    Section 3 (`__rust_alloc`, `__rust_dealloc`, `Global::allocate`, `Global::deallocate`).
-/
import Proofs.LLBC.Showcases.StdAllocPtrBaseWP

set_option autoImplicit false
set_option relaxedAutoImplicit false

local stepindex Nat

namespace LLBC.Showcases

open _root_.Iris _root_.Iris.Std _root_.Iris.Algebra _root_.Iris.BI _root_.Iris.ProofMode
open _root_.IrisITree
open _root_.Specr _root_.MiniRust _root_.MiniRust.Iris
open _root_.LLBC _root_.LLBC.IrisExt

section StdUBPtr

/-! ### Compact Call, Validation & Return Helpers -/

theorem std_rawPtr_layout?_none (T : Type) [Target T] :
    (Ty.Ptr (.Raw .None)).layout? T = some (.Sized (Target.ptrSize T) (Target.ptrAlign T)) := by
  unfold Ty.layout?; rw [ite_eq_left (by decide)]

theorem std_nonNullThin_val_valid_unpack {T : Type} [Target T] {hlc : HasLC} {GF : BundledGFunctors}
    [InvGS_gen hlc GF] [BasicMemGS T GF] (env : GlobalEnv (BasicMem T)) (v : MrValue) :
    val_valid T env v stdNonNullThinTy ⊢@{IProp GF}
      ∃ (p : ThinPointer (BasicProvenance Unit)),
        ⌜v = .Ptr (p.widen none) ∧ p.addr ≠ 0⌝ ∗
        val_valid T env (.Ptr (p.widen none)) (.Ptr (.Raw .None)) := by
  have hrw : (val_valid T env v stdNonNullThinTy : IProp GF) =
      iprop(val_valid T env v (.Ptr (.Raw .None)) ∗ ⌜match v, PrimPattern.PatternedPtrNonNull with
        | .Int i, .PatternedInt niches => (List.any niches fun x => decide (x.fst ≤ i) && decide (i < x.snd)) = false
        | .Ptr ptr, .PatternedPtrNonNull => ptr.thin_pointer.addr ≠ 0
        | _, _ => False⌝) := by
    conv => lhs; unfold val_valid; dsimp only [stdNonNullThinTy]
    rfl
  rw [hrw]; iintro ⟨Hraw, %hnz⟩
  rcases v with _ | _ | ⟨tp, _ | ⟨cnt⟩ | _⟩ | _ | _ | _ <;> try (exfalso; exact hnz)
  · dsimp only [Pointer.thin_pointer] at hnz
    iexists tp; isplitr; · ipureintro; exact ⟨rfl, hnz⟩
    dsimp only [ThinPointer.widen]; iexact Hraw
  all_goals
    icases (show (val_valid T env (.Ptr ⟨tp, _⟩) (.Ptr (.Raw .None)) : IProp GF) ⊢ ⌜False⌝ by
      unfold val_valid ptr_valid; dsimp only; iintro ⟨_, %hm, _⟩; ipureintro; exact hm) $$ Hraw with %hf
    exfalso; exact hf

theorem std_nonNullSlice_val_valid_unpack {T : Type} [Target T] {hlc : HasLC} {GF : BundledGFunctors}
    [InvGS_gen hlc GF] [BasicMemGS T GF] (env : GlobalEnv (BasicMem T)) (v : MrValue) :
    val_valid T env v stdNonNullSliceTy ⊢@{IProp GF}
      ∃ (p : ThinPointer (BasicProvenance Unit)) (c : Int),
        ⌜v = .Ptr (p.widen (some (.ElementCount c))) ∧ p.addr ≠ 0⌝ ∗
        val_valid T env (.Ptr (p.widen (some (.ElementCount c)))) (.Ptr (.Raw .ElementCount)) := by
  have hrw : (val_valid T env v stdNonNullSliceTy : IProp GF) =
      iprop(val_valid T env v (.Ptr (.Raw .ElementCount)) ∗ ⌜match v, PrimPattern.PatternedPtrNonNull with
        | .Int i, .PatternedInt niches => (List.any niches fun x => decide (x.fst ≤ i) && decide (i < x.snd)) = false
        | .Ptr ptr, .PatternedPtrNonNull => ptr.thin_pointer.addr ≠ 0
        | _, _ => False⌝) := by
    conv => lhs; unfold val_valid; dsimp only [stdNonNullSliceTy]
    rfl
  rw [hrw]; iintro ⟨Hraw, %hnz⟩
  rcases v with _ | _ | ⟨tp, _ | ⟨cnt⟩ | _⟩ | _ | _ | _ <;> try (exfalso; exact hnz)
  · icases (show (val_valid T env (.Ptr ⟨tp, none⟩) (.Ptr (.Raw .ElementCount)) : IProp GF) ⊢ ⌜False⌝ by
      unfold val_valid ptr_valid; dsimp only; iintro ⟨_, %hm, _⟩; ipureintro; exact hm) $$ Hraw with %hf
    exfalso; exact hf
  · dsimp only [Pointer.thin_pointer] at hnz
    iexists tp, cnt; isplitr; · ipureintro; exact ⟨rfl, hnz⟩
    dsimp only [ThinPointer.widen]; iexact Hraw
  · icases (show (val_valid T env (.Ptr ⟨tp, some (.VTablePointer _)⟩) (.Ptr (.Raw .ElementCount)) : IProp GF) ⊢ ⌜False⌝ by
      unfold val_valid ptr_valid; dsimp only; iintro ⟨_, %hm, _⟩; ipureintro; exact hm) $$ Hraw with %hf
    exfalso; exact hf

theorem std_live_wp_call_0 {T : Type} [Target T] {hlc : HasLC} {GF : BundledGFunctors}
    [InvGS_gen hlc GF] [BasicMemGS T GF] [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF]
    (hwide : Target.WidePtrWf T)
    (env : GlobalEnv (BasicMem T)) (TermPost : TerminationInfo → IProp GF) (tid : ThreadId)
    (exits : BbName → Thread (BasicMem T) → IProp GF) (callers : SpecList (StackFrame (BasicMem T)))
    (caller_fr : StackFrame (BasicMem T)) (up : SpecList (ThinPointer (BasicProvenance Unit)))
    (blk : BasicBlock) (fnName : FnName) (fnPtrTy : Ty) (conv : CallingConvention) (retLoc : LocalName)
    (nb : BbName) (ub : Option BbName) (callee : Function) (fnPtr retPtr : ThinPointer (BasicProvenance Unit))
    (ret_ty : Ty) (Pre : SpecList (MrValue × Ty) → IProp GF) (Post : MrValue → IProp GF)
    (hbb : caller_fr.func.blocks.get caller_fr.next_block = some blk)
    (hlen : (caller_fr.next_stmt == blk.statements.len) = true)
    (hterm : blk.terminator = .Call (.Constant (.FnPointer fnName) fnPtrTy) conv [] (.Local retLoc) (some nb) ub)
    (hfty_ret : caller_fr.func.locals.get retLoc = some ret_ty) (hget_ret : caller_fr.locals.get retLoc = some retPtr)
    (hfn_ptr : env.fn_ptrs.get fnName = some fnPtr) (hfn_from : (env.fnFromPtr (.Ptr (fnPtr.widen none))).run = .ret (.ok callee))
    (hwf_fn : Function.Wf T callee env.prog) (hvsz : Function.localsValidSize T callee = true)
    (hconv : conv = callee.calling_convention) (hcal_ret : callee.locals.get callee.ret = some ret_ty)
    (hret_compat : checkAbiCompatibility ret_ty ret_ty = .ret true) (hargs_nil : callee.args = [])
    (hpre : (emp : IProp GF) ⊢ Pre []) :
    ▷ (live_place_pts_uninit T env { ptr := retPtr.widen none, aligned := true } (.own 1) ret_ty ∗
        live_fn_spec env TermPost callee Pre Post ∗
        (∀ ret_val, Post ret_val -∗ val_valid T env ret_val ret_ty -∗
          live_place_pts T env { ptr := retPtr.widen none, aligned := true } (.own 1) ret_val ret_ty -∗
          cfg_region_wp env TermPost tid exits
            { stack := callers ++ [caller_fr.jumpToBlock nb], state := .Enabled, unwind_payloads := up })) ⊢
      cfg_region_wp env TermPost tid exits { stack := callers ++ [caller_fr], state := .Enabled, unwind_payloads := up } := by
  iintro ⟨Hret, Hfn, Hk⟩
  iapply (live_wp_call_frame hwide env TermPost tid exits callers caller_fr up blk fnName fnPtrTy conv
    [] retLoc nb ub callee fnPtr retPtr ret_ty ret_ty Pre Post hbb hlen hterm hfty_ret hget_ret
    hfn_ptr hfn_from hwf_fn hvsz hconv hcal_ret rfl hret_compat emp emp [] ?_ (by rw [hargs_nil]; rfl) ?_)
  · iintro _; dsimp only [evalArgsWP, listSep]
    isplitr; · ipureintro; exact ⟨rfl, rfl⟩
    isplitr; · ipureintro; trivial
    isplitr; · iapply hpre; ipureintro; trivial
    ipureintro; trivial
  · intro loc cval cty hc; rw [hargs_nil] at hc; simp at hc
  · inext; isplitl [Hret]; · iexact Hret
    isplitr; · ipureintro; trivial
    isplitl [Hfn]; · iexact Hfn
    iintro %rv _ Hp Hr
    icases live_place_pts_extract_val_valid env _ _ rv ret_ty $$ Hr with ⟨Hr, #Hv⟩
    iapply Hk $$ Hp Hv Hr

theorem std_live_wp_call_1 {T : Type} [Target T] {hlc : HasLC} {GF : BundledGFunctors}
    [InvGS_gen hlc GF] [BasicMemGS T GF] [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF]
    (hwide : Target.WidePtrWf T)
    (env : GlobalEnv (BasicMem T)) (TermPost : TerminationInfo → IProp GF) (tid : ThreadId)
    (exits : BbName → Thread (BasicMem T) → IProp GF) (callers : SpecList (StackFrame (BasicMem T)))
    (caller_fr : StackFrame (BasicMem T)) (up : SpecList (ThinPointer (BasicProvenance Unit)))
    (blk : BasicBlock) (fnName : FnName) (fnPtrTy : Ty) (conv : CallingConvention)
    (argLoc retLoc : LocalName) (nb : BbName) (ub : Option BbName) (callee : Function)
    (fnPtr argPtr retPtr : ThinPointer (BasicProvenance Unit)) (arg_ty cal_arg_ty ret_ty : Ty)
    (argLocCal : LocalName) (argVal : MrValue)
    (Pre : SpecList (MrValue × Ty) → IProp GF) (Post : MrValue → IProp GF)
    (hbb : caller_fr.func.blocks.get caller_fr.next_block = some blk)
    (hlen : (caller_fr.next_stmt == blk.statements.len) = true)
    (hterm : blk.terminator = .Call (.Constant (.FnPointer fnName) fnPtrTy) conv [.InPlace (.Local argLoc)] (.Local retLoc) (some nb) ub)
    (hfty_arg : caller_fr.func.locals.get argLoc = some arg_ty) (hget_arg : caller_fr.locals.get argLoc = some argPtr)
    (hwf_arg : arg_ty.Wf T env.prog) (hno_arg : arg_ty.hasNoSafePtrs = true)
    (hfty_ret : caller_fr.func.locals.get retLoc = some ret_ty) (hget_ret : caller_fr.locals.get retLoc = some retPtr)
    (hfn_ptr : env.fn_ptrs.get fnName = some fnPtr) (hfn_from : (env.fnFromPtr (.Ptr (fnPtr.widen none))).run = .ret (.ok callee))
    (hwf_fn : Function.Wf T callee env.prog) (hvsz : Function.localsValidSize T callee = true)
    (hconv : conv = callee.calling_convention) (hcal_ret : callee.locals.get callee.ret = some ret_ty)
    (hret_compat : checkAbiCompatibility ret_ty ret_ty = .ret true)
    (hargs : callee.args = [argLocCal]) (hcal_arg : callee.locals.get argLocCal = some cal_arg_ty)
    (harg_compat : checkAbiCompatibility arg_ty cal_arg_ty = .ret true) :
    ▷ (live_place_pts_uninit T env { ptr := retPtr.widen none, aligned := true } (.own 1) ret_ty ∗
        live_place_pts T env { ptr := argPtr.widen none, aligned := true } (.own 1) argVal arg_ty ∗
        Pre [(argVal, arg_ty)] ∗
        live_fn_spec env TermPost callee Pre Post ∗
        (∀ ret_val, Post ret_val -∗ val_valid T env ret_val ret_ty -∗
          live_place_pts T env { ptr := retPtr.widen none, aligned := true } (.own 1) ret_val ret_ty -∗
          live_place_pts_uninit T env { ptr := argPtr.widen none, aligned := true } (.own 1) arg_ty -∗
          cfg_region_wp env TermPost tid exits
            { stack := callers ++ [caller_fr.jumpToBlock nb], state := .Enabled, unwind_payloads := up })) ⊢
      cfg_region_wp env TermPost tid exits { stack := callers ++ [caller_fr], state := .Enabled, unwind_payloads := up } := by
  iintro ⟨Hret, Harg, Hpre, Hfn, Hk⟩
  let Q : IProp GF := live_place_pts_uninit T env { ptr := argPtr.widen none, aligned := true } (.own 1) arg_ty
  iapply (live_wp_call_frame hwide env TermPost tid exits callers caller_fr up blk fnName fnPtrTy conv
    [.InPlace (.Local argLoc)] retLoc nb ub callee fnPtr retPtr ret_ty ret_ty Pre Post
    hbb hlen hterm hfty_ret hget_ret hfn_ptr hfn_from hwf_fn hvsz hconv hcal_ret rfl hret_compat
    iprop(live_place_pts T env { ptr := argPtr.widen none, aligned := true } (.own 1) argVal arg_ty ∗ Pre [(argVal, arg_ty)])
    Q [(argVal, arg_ty)] ?_ (by rw [hargs]; rfl) ?_)
  · iintro ⟨Ha, Hp⟩
    iapply (evalArgsWP_inPlace_local_noSafePtrs env TermPost tid argLoc [] callers caller_fr up arg_ty argPtr argVal hfty_arg hget_arg hwf_arg hno_arg)
    isplitl [Ha]; · iexact Ha
    iintro Hua #Hva; dsimp only [evalArgsWP, listSep]
    isplitr; · ipureintro; exact ⟨rfl, rfl⟩
    isplitr
    · isplitr; · iexact Hva
      ipureintro; trivial
    isplitl [Hp]; · iexact Hp
    iexact Hua
  · intro loc cval cty hc; rw [hargs] at hc; simp at hc; rcases hc with ⟨rfl, rfl, rfl⟩
    exact ⟨cal_arg_ty, hcal_arg, harg_compat, hwf_arg⟩
  · inext; isplitl [Hret]; · iexact Hret
    isplitl [Harg Hpre]
    · isplitl [Harg]; · iexact Harg
      iexact Hpre
    isplitl [Hfn]; · iexact Hfn
    iintro %rv Hq Hp Hr
    icases live_place_pts_extract_val_valid env _ _ rv ret_ty $$ Hr with ⟨Hr, #Hv⟩
    iapply Hk $$ Hp Hv Hr Hq

theorem std_live_wp_call_1_ptr {T : Type} [Target T] {hlc : HasLC} {GF : BundledGFunctors}
    [InvGS_gen hlc GF] [BasicMemGS T GF] [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF]
    (hwide : Target.WidePtrWf T)
    (env : GlobalEnv (BasicMem T)) (TermPost : TerminationInfo → IProp GF) (tid : ThreadId)
    (exits : BbName → Thread (BasicMem T) → IProp GF) (callers : SpecList (StackFrame (BasicMem T)))
    (caller_fr : StackFrame (BasicMem T)) (up : SpecList (ThinPointer (BasicProvenance Unit)))
    (blk : BasicBlock) (fnName : FnName) (fnPtrTy : Ty) (conv : CallingConvention)
    (argLoc retLoc : LocalName) (nb : BbName) (ub : Option BbName) (callee : Function)
    (fnPtr argPtr retPtr : ThinPointer (BasicProvenance Unit)) (arg_ty cal_arg_ty ret_ty : Ty)
    (argLocCal : LocalName) (argVal : MrValue) (D : IProp GF)
    (Pre : SpecList (MrValue × Ty) → IProp GF) (Post : MrValue → IProp GF)
    (hbb : caller_fr.func.blocks.get caller_fr.next_block = some blk)
    (hlen : (caller_fr.next_stmt == blk.statements.len) = true)
    (hterm : blk.terminator = .Call (.Constant (.FnPointer fnName) fnPtrTy) conv [.InPlace (.Local argLoc)] (.Local retLoc) (some nb) ub)
    (hfty_arg : caller_fr.func.locals.get argLoc = some arg_ty) (hget_arg : caller_fr.locals.get argLoc = some argPtr)
    (hwf_arg : arg_ty.Wf T env.prog)
    (hd : D ⊢ WPi embedLangStep tid (ExceptT.run (env.checkValueDerefLang argVal arg_ty)) @> langH T (threadWP env TermPost) NoErrPost; ⊤{{ _u, D }})
    (hfty_ret : caller_fr.func.locals.get retLoc = some ret_ty) (hget_ret : caller_fr.locals.get retLoc = some retPtr)
    (hfn_ptr : env.fn_ptrs.get fnName = some fnPtr) (hfn_from : (env.fnFromPtr (.Ptr (fnPtr.widen none))).run = .ret (.ok callee))
    (hwf_fn : Function.Wf T callee env.prog) (hvsz : Function.localsValidSize T callee = true)
    (hconv : conv = callee.calling_convention) (hcal_ret : callee.locals.get callee.ret = some ret_ty)
    (hret_compat : checkAbiCompatibility ret_ty ret_ty = .ret true)
    (hargs : callee.args = [argLocCal]) (hcal_arg : callee.locals.get argLocCal = some cal_arg_ty)
    (harg_compat : checkAbiCompatibility arg_ty cal_arg_ty = .ret true) :
    ▷ (live_place_pts_uninit T env { ptr := retPtr.widen none, aligned := true } (.own 1) ret_ty ∗
        live_place_pts T env { ptr := argPtr.widen none, aligned := true } (.own 1) argVal arg_ty ∗ D ∗
        Pre [(argVal, arg_ty)] ∗ live_fn_spec env TermPost callee Pre Post ∗
        (∀ ret_val, Post ret_val -∗ val_valid T env ret_val ret_ty -∗
          live_place_pts T env { ptr := retPtr.widen none, aligned := true } (.own 1) ret_val ret_ty -∗
          live_place_pts_uninit T env { ptr := argPtr.widen none, aligned := true } (.own 1) arg_ty -∗ D -∗
          cfg_region_wp env TermPost tid exits
            { stack := callers ++ [caller_fr.jumpToBlock nb], state := .Enabled, unwind_payloads := up })) ⊢
      cfg_region_wp env TermPost tid exits { stack := callers ++ [caller_fr], state := .Enabled, unwind_payloads := up } := by
  iintro ⟨Hret, Harg, HD, Hpre, Hfn, Hk⟩
  let Q : IProp GF := iprop(live_place_pts_uninit T env { ptr := argPtr.widen none, aligned := true } (.own 1) arg_ty ∗ D)
  iapply (live_wp_call_frame hwide env TermPost tid exits callers caller_fr up blk fnName fnPtrTy conv
    [.InPlace (.Local argLoc)] retLoc nb ub callee fnPtr retPtr ret_ty ret_ty Pre Post
    hbb hlen hterm hfty_ret hget_ret hfn_ptr hfn_from hwf_fn hvsz hconv hcal_ret rfl hret_compat
    iprop(live_place_pts T env { ptr := argPtr.widen none, aligned := true } (.own 1) argVal arg_ty ∗ D ∗ Pre [(argVal, arg_ty)])
    Q [(argVal, arg_ty)] ?_ (by rw [hargs]; rfl) ?_)
  · iintro ⟨Ha, Hd, Hp⟩
    iapply (evalArgsWP_inPlace_local_ptr env TermPost tid argLoc [] callers caller_fr up arg_ty argPtr argVal D hfty_arg hget_arg hwf_arg hd)
    isplitl [Ha]; · iexact Ha
    isplitl [Hd]; · iexact Hd
    iintro Hua #Hva Hd'; dsimp only [evalArgsWP, listSep]
    isplitr; · ipureintro; exact ⟨rfl, rfl⟩
    isplitr
    · isplitr; · iexact Hva
      ipureintro; trivial
    isplitl [Hp]; · iexact Hp
    isplitl [Hua]
    · iexact Hua
    · iexact Hd'
  · intro loc cval cty hc; rw [hargs] at hc; simp at hc; rcases hc with ⟨rfl, rfl, rfl⟩
    exact ⟨cal_arg_ty, hcal_arg, harg_compat, hwf_arg⟩
  · inext; isplitl [Hret]; · iexact Hret
    isplitl [Harg HD Hpre]
    · isplitl [Harg]; · iexact Harg
      isplitl [HD]; · iexact HD
      iexact Hpre
    isplitl [Hfn]; · iexact Hfn
    iintro %rv ⟨Hua, Hd'⟩ Hp Hr
    icases live_place_pts_extract_val_valid env _ _ rv ret_ty $$ Hr with ⟨Hr, #Hv⟩
    iapply Hk $$ Hp Hv Hr Hua Hd'

theorem std_live_wp_call_2 {T : Type} [Target T] {hlc : HasLC} {GF : BundledGFunctors}
    [InvGS_gen hlc GF] [BasicMemGS T GF] [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF]
    (hwide : Target.WidePtrWf T)
    (env : GlobalEnv (BasicMem T)) (TermPost : TerminationInfo → IProp GF) (tid : ThreadId)
    (exits : BbName → Thread (BasicMem T) → IProp GF) (callers : SpecList (StackFrame (BasicMem T)))
    (caller_fr : StackFrame (BasicMem T)) (up : SpecList (ThinPointer (BasicProvenance Unit)))
    (blk : BasicBlock) (fnName : FnName) (fnPtrTy : Ty) (conv : CallingConvention)
    (arg1 arg2 retLoc : LocalName) (nb : BbName) (ub : Option BbName) (callee : Function)
    (fnPtr p1 p2 retPtr : ThinPointer (BasicProvenance Unit)) (ty1 ty2 cal_ty1 cal_ty2 ret_ty : Ty)
    (cal1 cal2 : LocalName) (v1 v2 : MrValue)
    (Pre : SpecList (MrValue × Ty) → IProp GF) (Post : MrValue → IProp GF)
    (hbb : caller_fr.func.blocks.get caller_fr.next_block = some blk)
    (hlen : (caller_fr.next_stmt == blk.statements.len) = true)
    (hterm : blk.terminator = .Call (.Constant (.FnPointer fnName) fnPtrTy) conv [.InPlace (.Local arg1), .InPlace (.Local arg2)] (.Local retLoc) (some nb) ub)
    (hfty1 : caller_fr.func.locals.get arg1 = some ty1) (hget1 : caller_fr.locals.get arg1 = some p1)
    (hwf1 : ty1.Wf T env.prog) (hno1 : ty1.hasNoSafePtrs = true)
    (hfty2 : caller_fr.func.locals.get arg2 = some ty2) (hget2 : caller_fr.locals.get arg2 = some p2)
    (hwf2 : ty2.Wf T env.prog) (hno2 : ty2.hasNoSafePtrs = true)
    (hfty_ret : caller_fr.func.locals.get retLoc = some ret_ty) (hget_ret : caller_fr.locals.get retLoc = some retPtr)
    (hfn_ptr : env.fn_ptrs.get fnName = some fnPtr) (hfn_from : (env.fnFromPtr (.Ptr (fnPtr.widen none))).run = .ret (.ok callee))
    (hwf_fn : Function.Wf T callee env.prog) (hvsz : Function.localsValidSize T callee = true)
    (hconv : conv = callee.calling_convention) (hcal_ret : callee.locals.get callee.ret = some ret_ty)
    (hret_compat : checkAbiCompatibility ret_ty ret_ty = .ret true)
    (hargs : callee.args = [cal1, cal2]) (hcal1 : callee.locals.get cal1 = some cal_ty1) (hcal2 : callee.locals.get cal2 = some cal_ty2)
    (hcompat1 : checkAbiCompatibility ty1 cal_ty1 = .ret true) (hcompat2 : checkAbiCompatibility ty2 cal_ty2 = .ret true) :
    ▷ (live_place_pts_uninit T env { ptr := retPtr.widen none, aligned := true } (.own 1) ret_ty ∗
        live_place_pts T env { ptr := p1.widen none, aligned := true } (.own 1) v1 ty1 ∗
        live_place_pts T env { ptr := p2.widen none, aligned := true } (.own 1) v2 ty2 ∗
        Pre [(v1, ty1), (v2, ty2)] ∗ live_fn_spec env TermPost callee Pre Post ∗
        (∀ ret_val, Post ret_val -∗ val_valid T env ret_val ret_ty -∗
          live_place_pts T env { ptr := retPtr.widen none, aligned := true } (.own 1) ret_val ret_ty -∗
          live_place_pts_uninit T env { ptr := p1.widen none, aligned := true } (.own 1) ty1 -∗
          live_place_pts_uninit T env { ptr := p2.widen none, aligned := true } (.own 1) ty2 -∗
          cfg_region_wp env TermPost tid exits
            { stack := callers ++ [caller_fr.jumpToBlock nb], state := .Enabled, unwind_payloads := up })) ⊢
      cfg_region_wp env TermPost tid exits { stack := callers ++ [caller_fr], state := .Enabled, unwind_payloads := up } := by
  iintro ⟨Hret, H1, H2, Hpre, Hfn, Hk⟩
  let Q : IProp GF := iprop(live_place_pts_uninit T env { ptr := p1.widen none, aligned := true } (.own 1) ty1 ∗
    live_place_pts_uninit T env { ptr := p2.widen none, aligned := true } (.own 1) ty2)
  iapply (live_wp_call_frame hwide env TermPost tid exits callers caller_fr up blk fnName fnPtrTy conv
    [.InPlace (.Local arg1), .InPlace (.Local arg2)] retLoc nb ub callee fnPtr retPtr ret_ty ret_ty Pre Post
    hbb hlen hterm hfty_ret hget_ret hfn_ptr hfn_from hwf_fn hvsz hconv hcal_ret rfl hret_compat
    iprop(live_place_pts T env { ptr := p1.widen none, aligned := true } (.own 1) v1 ty1 ∗
      live_place_pts T env { ptr := p2.widen none, aligned := true } (.own 1) v2 ty2 ∗ Pre [(v1, ty1), (v2, ty2)])
    Q [(v1, ty1), (v2, ty2)] ?_ (by rw [hargs]; rfl) ?_)
  · iintro ⟨Ha1, Ha2, Hp⟩
    iapply (evalArgsWP_inPlace_local_noSafePtrs env TermPost tid arg1 [.InPlace (.Local arg2)] callers caller_fr up ty1 p1 v1 hfty1 hget1 hwf1 hno1)
    isplitl [Ha1]; · iexact Ha1
    iintro Hu1 #Hv1
    iapply (evalArgsWP_inPlace_local_noSafePtrs env TermPost tid arg2 [] callers caller_fr up ty2 p2 v2 hfty2 hget2 hwf2 hno2)
    isplitl [Ha2]; · iexact Ha2
    iintro Hu2 #Hv2; dsimp only [evalArgsWP, listSep]
    isplitr; · ipureintro; exact ⟨rfl, rfl⟩
    isplitr
    · isplitr; · iexact Hv1
      isplitr; · iexact Hv2
      ipureintro; trivial
    isplitl [Hp]; · iexact Hp
    isplitl [Hu1]
    · iexact Hu1
    · iexact Hu2
  · intro loc cval cty hc; rw [hargs] at hc; simp at hc; rcases hc with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
    · exact ⟨cal_ty1, hcal1, hcompat1, hwf1⟩
    · exact ⟨cal_ty2, hcal2, hcompat2, hwf2⟩
  · inext; isplitl [Hret]; · iexact Hret
    isplitl [H1 H2 Hpre]
    · isplitl [H1]; · iexact H1
      isplitl [H2]; · iexact H2
      iexact Hpre
    isplitl [Hfn]; · iexact Hfn
    iintro %rv ⟨Hu1, Hu2⟩ Hp Hr
    icases live_place_pts_extract_val_valid env _ _ rv ret_ty $$ Hr with ⟨Hr, #Hv⟩
    iapply Hk $$ Hp Hv Hr Hu1 Hu2

theorem std_abi_self_tuple1 (f : Ty) (sz : Size) (al : Align) (hf : checkAbiCompatibility f f = .ret true)
    (hsz : (sz.alignTo al == sz.alignTo al) = true) (hal : (al == al) = true) :
    checkAbiCompatibility (.Tuple [(⟨0⟩, f)] ⟨sz, al, none⟩ none) (.Tuple [(⟨0⟩, f)] ⟨sz, al, none⟩ none) = .ret true := by
  rw [checkAbiCompatibility.eq_def]; dsimp only
  simp only [Option.isNone_none, List.length_cons, List.length_nil, bne_self_eq_false,
    Bool.false_eq_true, ↓reduceIte, TupleHeadLayout.headSizeAndAlign, hsz, hal, Bool.and_true, assertM]
  change (Pure.pure () >>= fun _ => Pure.pure () >>= fun _ => checkFieldsAbi [(⟨0⟩, f)] [(⟨0⟩, f)] >>= fun ok => Pure.pure ok) = _
  dsimp only [Bind.bind, Specr.ITree.bind]; rw [checkFieldsAbi.eq_def]; dsimp only
  change (if false = true then Pure.pure false else checkAbiCompatibility f f >>= fun ok => if !ok = true then Pure.pure false else checkFieldsAbi [] []) >>= _ = _
  rw [ite_eq_right (fun h => absurd h Bool.false_ne_true), hf]; dsimp only [Bind.bind, Specr.ITree.bind]
  rw [ite_eq_right (by decide), checkFieldsAbi.eq_def]; rfl

theorem std_abi_self_enum2 (ty : Ty) (e0 e1 : Int × Variant) (dty : IntType) (disc : Discriminator) (sz : Size) (al : Align)
    (hty : ty = .Enum (SpecMap.mk [e0, e1]) dty disc sz al)
    (h01 : compare e0.1 e1.1 ≠ .eq)
    (ht0 : checkAbiCompatibility e0.2.ty e0.2.ty = .ret true) (ht1 : checkAbiCompatibility e1.2.ty e1.2.ty = .ret true)
    (hg0 : (e0.2.tagger == e0.2.tagger) = true) (hg1 : (e1.2.tagger == e1.2.tagger) = true)
    (hd : (disc == disc) = true) (ht : (dty == dty) = true) (hs : (sz == sz) = true) (ha : (al == al) = true) :
    checkAbiCompatibility ty ty = .ret true := by
  subst hty; rw [checkAbiCompatibility.eq_def]; dsimp only
  have hfind : ∀ p ∈ [e0, e1], [e0, e1].find? (fun (ek, _) => compare ek p.1 == .eq) = some p ∧
      checkAbiCompatibility p.2.ty p.2.ty = .ret true ∧ (p.2.tagger == p.2.tagger) = true := by
    intro p hp; simp only [List.mem_cons, List.not_mem_nil, or_false] at hp; rcases hp with rfl | rfl
    · refine ⟨by simp [List.find?], ht0, hg0⟩
    · refine ⟨by simp [List.find?, beq_false_of_ne h01], ht1, hg1⟩
  rw [show ([e0, e1].length != [e0, e1].length) = false from bne_self_eq_false _, ite_eq_right (fun h => absurd h Bool.false_ne_true)]
  change Specr.ITree.bind (checkVariantsAbi [e0, e1] [e0, e1]) _ = _
  rw [std_checkVariantsAbi_refl_all _ _ hfind]; dsimp only [Bind.bind, Specr.ITree.bind]
  rw [hd, ht, hs, ha]; rfl

theorem std_rawThin_inBounds {T : Type} [Target T] {GF : BundledGFunctors} [BasicMemGS T GF]
    (env : GlobalEnv (BasicMem T)) (p : ThinPointer (BasicProvenance Unit)) :
    val_valid T env (.Ptr (p.widen none)) stdThinRawTy ⊢@{IProp GF} ⌜SpecInt.inBounds p.addr .Unsigned (Target.ptrSize T) = true⌝ := by
  unfold val_valid ptr_valid; dsimp only [ThinPointer.widen]; iintro ⟨%h, _⟩; ipureintro; exact h

macro "std_val_hb" hwide:ident hlive:ident hwf:ident hpts:ident hno:term "at" hb:term "," hl:term : tactic => `(tactic| (
  iapply (live_wp_validate_local_noSafePtrs $hwide)
  { exact $hb }; { rfl }; { rfl }; { exact $hl }; { exact ($hlive).get (by live_mem) }; { exact $hwf }; { exact $hno }
  inext; isplitl [$hpts]; { iexact $hpts }
  iintro $hpts:ident))

macro "std_goto_hb" hb:term : tactic => `(tactic| (
  iapply live_wp_goto
  { exact $hb }; { rfl }; { rfl }
  inext))

theorem std_hasLocal_nil {α : Type} (loc : LocalName) : hasLocal (α := α) loc [] = false := rfl

theorem std_hasLocal_cons_ne {α : Type} {loc k : LocalName} {v : α}
    {tl : List (LocalName × α)} (hne : k ≠ loc) (h : hasLocal loc tl = false) :
    hasLocal loc ((k, v) :: tl) = false := by
  rcases k with ⟨⟨k⟩⟩; rcases loc with ⟨⟨l⟩⟩
  have hne' : k ≠ l := fun heq => hne (by subst heq; rfl)
  change (match (k == l) with | true => true | false => hasLocal ⟨⟨l⟩⟩ tl) = false
  rw [beq_false_of_ne hne']; exact h

theorem std_removeLocal_nil {α : Type} (loc : LocalName) :
    removeLocal (α := α) loc [] = [] := rfl

theorem std_removeLocal_cons_eq {α : Type} {loc : LocalName} (v : α)
    (tl : List (LocalName × α)) :
    removeLocal loc ((loc, v) :: tl) = removeLocal loc tl := by
  rcases loc with ⟨⟨l⟩⟩
  change (match (l == l) with | true => removeLocal ⟨⟨l⟩⟩ tl | false => _) = removeLocal ⟨⟨l⟩⟩ tl
  simp only [beq_self_eq_true]

theorem std_removeLocal_cons_ne {α : Type} {loc k : LocalName} (hne : k ≠ loc)
    (v : α) (tl : List (LocalName × α)) :
    removeLocal loc ((k, v) :: tl) = (k, v) :: removeLocal loc tl := by
  rcases k with ⟨⟨k⟩⟩; rcases loc with ⟨⟨l⟩⟩
  have hne' : k ≠ l := fun heq => hne (by subst heq; rfl)
  change (match (k == l) with | true => _ | false => (LocalName.mk ⟨k⟩, v) :: removeLocal ⟨⟨l⟩⟩ tl) = _
  rw [beq_false_of_ne hne']

macro "std_sl_hl" hlive:ident ptr:ident id:ident hprov:ident Htok:ident Hun:ident "at" loc:term "with" hb:term "," hl:term "," hsz:term : tactic => `(tactic| (
  iapply (live_wp_storageLive_fresh (loc := $loc))
  { exact $hb }; { rfl }; { rfl }; { exact $hl }; { first | assumption | rfl }
  { exact ($hlive).get_none (by repeat first | exact std_hasLocal_nil _ | apply std_hasLocal_cons_ne (by first | assumption | exact Ne.symm (by assumption) | decide)) }
  { exact $hsz }
  inext; iintro %$id %addr %_ $Htok:ident $Hun:ident
  let $ptr:ident : ThinPointer (BasicProvenance Unit) := { addr := addr, provenance := some ($id, ()) }
  have $hprov : ($ptr).provenance = some ($id, ()) := rfl
  have $hlive := (($hlive).insert_fresh (loc := $loc) $ptr (by first | assumption | decide)
    (by repeat first | exact std_hasLocal_nil _ | apply std_hasLocal_cons_ne (by first | assumption | exact Ne.symm (by assumption) | decide))).2
  try dsimp only))

macro "std_sd_hb" hlive:ident Htok:ident Hpts:ident "at" loc:term "with" hb:term "," hl:term : tactic => `(tactic| (
  obtain ⟨locals', hrem_sd, hlive_raw_sd⟩ := ($hlive).remove (loc := $loc) (by first | assumption | decide) (by live_mem)
  repeat first
    | rw [std_removeLocal_nil] at hlive_raw_sd
    | rw [std_removeLocal_cons_eq] at hlive_raw_sd
    | rw [std_removeLocal_cons_ne (by first | assumption | exact Ne.symm (by assumption) | decide)] at hlive_raw_sd
  have $hlive := hlive_raw_sd
  iapply (live_wp_storageDead (loc := $loc) (locals' := locals'))
  { exact $hb }; { rfl }; { rfl }; { exact $hl }; { first | assumption | rfl }; { exact hrem_sd }; { first | assumption | rfl }
  inext; isplitl [$Htok]; { iexact $Htok }; isplitl [$Hpts]; { iexact $Hpts }; try dsimp only))

macro "std_sd_un_hb" hlive:ident Htok:ident Hun:ident "at" loc:term "with" hb:term "," hl:term : tactic => `(tactic| (
  obtain ⟨locals', hrem_sd, hlive_raw_sd⟩ := ($hlive).remove (loc := $loc) (by first | assumption | decide) (by live_mem)
  repeat first
    | rw [std_removeLocal_nil] at hlive_raw_sd
    | rw [std_removeLocal_cons_eq] at hlive_raw_sd
    | rw [std_removeLocal_cons_ne (by first | assumption | exact Ne.symm (by assumption) | decide)] at hlive_raw_sd
  have $hlive := hlive_raw_sd
  iapply (live_wp_storageDead_uninit (loc := $loc) (locals' := locals'))
  { exact $hb }; { rfl }; { rfl }; { exact $hl }; { first | assumption | rfl }; { exact hrem_sd }; { first | assumption | rfl }
  inext; isplitl [$Htok]; { iexact $Htok }; isplitl [$Hun]; { iexact $Hun }; try dsimp only))

macro "std_load_un_hb" hwide:ident hlive:ident Hun:ident Hsrc:ident Hout:ident "with" hb:term "," hld:term "," hls:term "," hwfs:term "," hnos:term : tactic => `(tactic| (
  iapply (live_wp_assign_load_local_uninit $hwide)
  { exact $hb }; { rfl }; { rfl }; { exact $hld }; { exact $hls }
  { exact ($hlive).get (by live_mem) }; { exact ($hlive).get (by live_mem) }; { exact $hwfs }; { exact $hnos }
  inext; isplitl [$Hun]; { iexact $Hun }; isplitl [$Hsrc]; { iexact $Hsrc }; iintro $Hout:ident $Hsrc:ident))

macro "std_ret0_hb" hwide:ident hlive:ident Htok0:ident Hp0:ident Hdst:ident Hcont:ident "with" hb:term "," hret:term "," hrl:term "," hlay:term "," hwf0:term "," hno0:term : tactic => `(tactic| (
  try dsimp only [StackFrame.jumpToBlock]
  iapply (live_wp_return_fn_live $hwide)
  { exact $hb }; { rfl }; { rfl }; { rfl }; { exact $hrl }
  { dsimp only; have hfr := $hret; rw [hfr]; exact ($hlive).get (by live_mem) }
  { dsimp only; have hfr := $hret; rw [hfr]; apply ($hlive).perm_ret []; { live_mem }
    { repeat first
        | rw [std_removeLocal_nil]
        | rw [std_removeLocal_cons_eq]
        | rw [std_removeLocal_cons_ne (by first | assumption | exact Ne.symm (by assumption) | decide)] } }
  { first | assumption | rfl }; { exact $hlay }; { exact $hwf0 }; { exact $hno0 }
  isplitl [$Htok0]; { iexact $Htok0 }; isplitl [$Hp0]; { iexact $Hp0 }; isplitl [$Hdst]; { iexact $Hdst }; isplitl [$Hcont]; { iexact $Hcont }
  isplitl []; { simp only [listSep]; iempintro }))

macro "std_ret1_hb" hwide:ident hlive:ident Htok0:ident Hp0:ident Htok1:ident Hp1:ident Hdst:ident Hcont:ident "with" hb:term "," hret:term "," hrl:term "," hlay:term "," hwf0:term "," hno0:term "," id1:term "," v1:term "," ty1:term "," hf1:term "," hlay1:term "," hprov1:term : tactic => `(tactic| (
  try dsimp only [StackFrame.jumpToBlock]
  iapply (live_wp_return_fn_live $hwide)
  { exact $hb }; { rfl }; { rfl }; { rfl }; { exact $hrl }
  { dsimp only; have hfr := $hret; rw [hfr]; exact ($hlive).get (by live_mem) }
  { dsimp only; have hfr := $hret; rw [hfr]; apply ($hlive).perm_ret [(ln 1, _)]; { live_mem }
    { repeat first
        | rw [std_removeLocal_nil]
        | rw [std_removeLocal_cons_eq]
        | rw [std_removeLocal_cons_ne (by first | assumption | exact Ne.symm (by assumption) | decide)] } }
  { first | assumption | rfl }; { exact $hlay }; { exact $hwf0 }; { exact $hno0 }
  isplitl [$Htok0]; { iexact $Htok0 }; isplitl [$Hp0]; { iexact $Hp0 }; isplitl [$Hdst]; { iexact $Hdst }; isplitl [$Hcont]; { iexact $Hcont }
  isplitl [$Htok1 $Hp1]
  { simp only [listSep]
    isplitl [$Htok1 $Hp1]
    { iapply (live_local_slot_res_of_pts _ _ (ln 1) _ $id1 _ _ $v1 $ty1 $hf1 $hlay1 $hprov1)
      isplitl [$Htok1]; { iexact $Htok1 }; (try dsimp only [stdOptionNonNullTy, stdResultNonNullUnitTy]); iexact $Hp1 }
    iempintro }))

theorem std_live_fn_spec_ctx_intro {T : Type} [Target T] {hlc : HasLC} {GF : BundledGFunctors}
    [InvGS_gen hlc GF] [BasicMemGS T GF] [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF]
    (env : GlobalEnv (BasicMem T)) (TermPost : TerminationInfo → IProp GF)
    (func : Function) (Δ : IProp GF) [Persistent Δ]
    (Pre : SpecList (MrValue × Ty) → IProp GF) (Post : MrValue → IProp GF)
    (Hmain : ⊢ live_fn_spec env TermPost func (fun args => iprop(Δ ∗ Pre args)) Post) :
    Δ ⊢ live_fn_spec env TermPost func Pre Post := by
  iintro #HΔ
  have Hm : ⊢ live_fn_spec env TermPost func (fun args => iprop(Δ ∗ Pre args)) Post := Hmain
  unfold live_fn_spec live_fn_wp at Hm ⊢
  iintro !> %tid %callers %caller_fr %nb %ub %caller_ret_ptr %st %up
    %callee_fr %ret_ptr %arg_ptrs %args %callee_ret_ty
  iintro Hside Hpre Hret Hargs Hdst Hcont
  iapply Hm $$ [Hside] [Hpre] [Hret] [Hargs] [Hdst] [Hcont]
  · iexact Hside
  · isplitr; { iexact HΔ }; iexact Hpre
  · iexact Hret
  · iexact Hargs
  · iexact Hdst
  · iexact Hcont

/-- `core::ub_checks::check_language_ub` calling `check_language_ub::runtime`. -/
theorem std_live_fn_spec_checkLanguageUb {T : Type} [Target T] (hwide : Target.WidePtrWf T)
    {hlc : HasLC} {GF : BundledGFunctors} [InvGS_gen hlc GF] [BasicMemGS T GF]
    [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF]
    (env : GlobalEnv (BasicMem T)) (TermPost : TerminationInfo → IProp GF)
    (func rtFn : Function) (rtName : FnName) (b0 b1 b3 : BbName) (ub0 : Option BbName)
    (rtPtr : ThinPointer (BasicProvenance Unit))
    (hwf_fn : Function.Wf T func env.prog) (hstart : func.start = b0)
    (hargs : func.args = []) (hret : func.ret = ln 0)
    (hf0 : func.locals.get (ln 0) = some .Bool)
    (hbb0 : func.blocks.get b0 = some ⟨[],
      .Call (.Constant (.FnPointer rtName) stdFnPtrTy) func.calling_convention [] (.Local (ln 0)) (some b3) ub0, .Regular⟩)
    (hbb3 : func.blocks.get b3 = some ⟨[.Validate (.Local (ln 0)) false], .Goto b1, .Regular⟩)
    (hbb1 : func.blocks.get b1 = some ⟨[], .Return, .Regular⟩)
    (hrt_ptr : env.fn_ptrs.get rtName = some rtPtr)
    (hrt_from : (env.fnFromPtr (.Ptr (rtPtr.widen none))).run = .ret (.ok rtFn))
    (hrt_wf : Function.Wf T rtFn env.prog) (hrt_vsz : rtFn.localsValidSize T = true)
    (hrt_conv : func.calling_convention = rtFn.calling_convention)
    (hrt_ret : rtFn.locals.get rtFn.ret = some .Bool) (hrt_args : rtFn.args = []) :
    live_fn_spec env TermPost rtFn (fun args => iprop(⌜args = []⌝)) (fun rv => iprop(⌜rv = .Bool false⌝)) ⊢
      live_fn_spec env TermPost func (fun args => iprop(⌜args = []⌝)) (fun rv => iprop(⌜rv = .Bool false⌝)) := by
  have hwf_b : Ty.Wf T env.prog .Bool := (Function.wf_locals_get hwf_fn hf0).1
  have hlay_b : Ty.layout? T .Bool = some (.Sized (Size.fromBytesConst 1) Align.ONE) := rfl
  apply std_live_fn_spec_ctx_intro
  refine std_enter_fn_0 env TermPost func (ln 1) .Bool (Size.fromBytesConst 1) Align.ONE _ _
    hargs (by rw [hret]; exact hf0) (by rw [hret]; decide) hlay_b ?_
  intro tid callers caller_fr nb ub caller_ret_ptr up fr_locals ret_ptr id0 fr hlive hprov0
  iintro ⟨⟨#Hrt, _⟩, Htok0, Hun0, Hdst, Hcont⟩
  dsimp only [fr]; rw [hstart]
  rw [hret] at hlive
  have hrl0 : func.locals.get func.ret = some .Bool := by rw [hret]; exact hf0
  iapply (std_live_wp_call_0 hwide env TermPost tid _ (callers ++ [caller_fr]) _ up _ rtName stdFnPtrTy
    func.calling_convention (ln 0) b3 ub0 rtFn rtPtr ret_ptr .Bool
    (fun args => iprop(⌜args = []⌝)) (fun rv => iprop(⌜rv = .Bool false⌝)))
  { exact hbb0 }; { rfl }; { rfl }; { exact hf0 }; { exact hlive.get (by live_mem) }
  { exact hrt_ptr }; { exact hrt_from }; { exact hrt_wf }; { exact hrt_vsz }; { exact hrt_conv }; { exact hrt_ret }
  { exact std_abi_self_bool }; { exact hrt_args }; { iintro _; ipureintro; rfl }
  inext; isplitl [Hun0]; { iexact Hun0 }; isplitr; { iexact Hrt }
  iintro %rv %hrv #Hv0 Hp0; subst hrv
  dsimp only [StackFrame.jumpToBlock]
  std_val_hb hwide hlive hwf_b Hp0 (by simp [Ty.hasNoSafePtrs]) at hbb3, hf0
  std_goto_hb hbb3
  std_ret0_hb hwide hlive Htok0 Hp0 Hdst Hcont with hbb1, hret, hrl0, hlay_b, hwf_b, (by simp [Ty.hasNoSafePtrs])
  ipureintro; rfl

/-- `mut_ptr::cast` / `const_ptr::cast` (thin raw pointer 2-tmp transmute). -/
theorem std_live_fn_spec_rawPtrCast {T : Type} [Target T] (hwide : Target.WidePtrWf T)
    {hlc : HasLC} {GF : BundledGFunctors} [InvGS_gen hlc GF] [BasicMemGS T GF]
    [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF]
    (env : GlobalEnv (BasicMem T)) (TermPost : TerminationInfo → IProp GF)
    (func : Function) (t1 t2 : LocalName) (b0 : BbName)
    (src_ptr_ty dst_ptr_ty : PtrType) (thin_ptr : ThinPointer (BasicProvenance Unit))
    (hsrc_mk : src_ptr_ty.metaKind = .None) (hsrc_safe : src_ptr_ty.safePointee = none)
    (hdst_mk : dst_ptr_ty.metaKind = .None) (hdst_safe : dst_ptr_ty.safePointee = none)
    (hnot_vt : ∀ tn, dst_ptr_ty ≠ .VTablePtr tn) (hnot_fn : dst_ptr_ty ≠ .FnPtr)
    (hwf_fn : Function.Wf T func env.prog) (hstart : func.start = b0)
    (hargs : func.args = [ln 1]) (hret : func.ret = ln 0)
    (ht1_ge : compare (ln 2) t1 ≠ .gt) (ht2_ge : compare (ln 2) t2 ≠ .gt)
    (hne0t1 : ln 0 ≠ t1) (hne1t1 : ln 1 ≠ t1)
    (hne0t2 : ln 0 ≠ t2) (hne1t2 : ln 1 ≠ t2) (hnet12 : t1 ≠ t2)
    (hf0 : func.locals.get (ln 0) = some (.Ptr dst_ptr_ty))
    (hf1 : func.locals.get (ln 1) = some (.Ptr src_ptr_ty))
    (hft1 : func.locals.get t1 = some (.Ptr dst_ptr_ty))
    (hft2 : func.locals.get t2 = some (.Ptr src_ptr_ty))
    (hbb0 : func.blocks.get b0 = some ⟨
      [.Validate (.Local (ln 1)) true, .StorageLive t1, .StorageLive t2,
       .Assign (.Local t2) (.Load (.Local (ln 1))),
       .Assign (.Local t1) (.UnOp (.Cast (.Transmute (.Ptr dst_ptr_ty))) (.Load (.Local t2))),
       .Assign (.Local (ln 0)) (.Load (.Local t1)),
       .StorageDead t2, .StorageDead t1], .Return, .Regular⟩) :
    ⊢ live_fn_spec env TermPost func
        (fun args => iprop(⌜args = [(.Ptr (thin_ptr.widen none), .Ptr src_ptr_ty)] ∧
          SpecInt.inBounds thin_ptr.addr .Unsigned (Target.ptrSize T) = true⌝))
        (fun rv => iprop(⌜rv = .Ptr (thin_ptr.widen none)⌝)) := by
  have hwf_src : (Ty.Ptr src_ptr_ty).Wf T env.prog := (Function.wf_locals_get hwf_fn hf1).1
  have hwf_dst : (Ty.Ptr dst_ptr_ty).Wf T env.prog := (Function.wf_locals_get hwf_fn hf0).1
  have hno_src : (Ty.Ptr src_ptr_ty).hasNoSafePtrs = true := by simp only [Ty.hasNoSafePtrs, hsrc_safe]; rfl
  have hno_dst : (Ty.Ptr dst_ptr_ty).hasNoSafePtrs = true := by simp only [Ty.hasNoSafePtrs, hdst_safe]; rfl
  have hlay_src : (Ty.Ptr src_ptr_ty).layout? T = some (.Sized (Target.ptrSize T) (Target.ptrAlign T)) := by
    unfold Ty.layout?; rw [hsrc_mk]; rfl
  have hlay_dst : (Ty.Ptr dst_ptr_ty).layout? T = some (.Sized (Target.ptrSize T) (Target.ptrAlign T)) := by
    unfold Ty.layout?; rw [hdst_mk]; rfl
  have hsz_src := ty_wf_layout_sized_validSize T env.prog (.Ptr src_ptr_ty) _ _ hwf_src hlay_src
  have hsz_dst := ty_wf_layout_sized_validSize T env.prog (.Ptr dst_ptr_ty) _ _ hwf_dst hlay_dst
  have hcompat_src : checkAbiCompatibility (.Ptr src_ptr_ty) (.Ptr src_ptr_ty) = .ret true := by
    rw [checkAbiCompatibility.eq_def]; simp only [hsrc_mk]; rfl
  have hcompat_dst : checkAbiCompatibility (.Ptr dst_ptr_ty) (.Ptr dst_ptr_ty) = .ret true := by
    rw [checkAbiCompatibility.eq_def]; simp only [hdst_mk]; rfl
  refine std_enter_fn_1 env TermPost func (ln 2) (ln 1) (.Ptr dst_ptr_ty) (.Ptr src_ptr_ty) _ _ _ _ _ _
    hargs (by rw [hret]; exact hf0) hf1 (by rw [hret]; decide) (by decide) (by rw [hret]; decide)
    hlay_dst hlay_src ?_
  intro tid callers caller_fr nb ub caller_ret_ptr up fr_locals ret_ptr p1 id0 id1 v1 ty1
    fr hlive hprov0 hprov1 _ _ _ _
  iintro ⟨%hpre, Htok0, Hun0, Htok1, Hp1, Hdst, Hcont⟩
  rcases hpre with ⟨harg, hinb⟩
  simp only [List.cons.injEq, Prod.mk.injEq, _root_.and_true] at harg
  rcases harg with ⟨rfl, rfl⟩
  dsimp only [fr]; rw [hstart]
  rw [hret] at hlive
  have hrl0 : func.locals.get func.ret = some (.Ptr dst_ptr_ty) := by rw [hret]; exact hf0
  std_val_hb hwide hlive hwf_src Hp1 hno_src at hbb0, hf1
  std_sl_hl hlive pt1 idt1 hprov_t1 Htok_t1 Hun_t1 at t1 with hbb0, hft1, hsz_dst
  std_sl_hl hlive pt2 idt2 hprov_t2 Htok_t2 Hun_t2 at t2 with hbb0, hft2, hsz_src
  std_load_un_hb hwide hlive Hun_t2 Hp1 Hpt2 with hbb0, hft2, hf1, hwf_src, hno_src
  iapply (std_live_wp_assign_transmute_rawPtr_uninit hwide)
  { exact hbb0 }; { rfl }; { rfl }; { exact hft1 }; { exact hlive.get (by live_mem) }; { exact hft2 }; { exact hlive.get (by live_mem) }
  { exact hwf_dst }; { exact hwf_src }; { exact hsrc_mk }; { exact hsrc_safe }; { exact hdst_mk }; { exact hdst_safe }
  { exact hnot_vt }; { exact hnot_fn }; { exact hinb }
  inext; isplitl [Hun_t1]; { iexact Hun_t1 }; isplitl [Hpt2]; { iexact Hpt2 }; iintro Hpt1 Hpt2
  std_load_un_hb hwide hlive Hun0 Hpt1 Hp0 with hbb0, hf0, hft1, hwf_dst, hno_dst
  std_sd_hb hlive Htok_t2 Hpt2 at t2 with hbb0, hft2
  std_sd_hb hlive Htok_t1 Hpt1 at t1 with hbb0, hft1
  std_ret1_hb hwide hlive Htok0 Hp0 Htok1 Hp1 Hdst Hcont with hbb0, hret, hrl0, hlay_dst, hwf_dst, hno_dst,
    id1, (Value.Ptr (thin_ptr.widen none)), (.Ptr src_ptr_ty), hf1, hlay_src, hprov1
  ipureintro; rfl

/-- `mut_ptr::cast_const` (thin raw pointer 3-temporary dual-transmute). -/
theorem std_live_fn_spec_mutPtrCastConst {T : Type} [Target T] (hwide : Target.WidePtrWf T)
    {hlc : HasLC} {GF : BundledGFunctors} [InvGS_gen hlc GF] [BasicMemGS T GF]
    [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF]
    (env : GlobalEnv (BasicMem T)) (TermPost : TerminationInfo → IProp GF)
    (func : Function) (t1 t2 t3 : LocalName) (b0 : BbName)
    (src_ptr_ty dst_ptr_ty : PtrType) (thin_ptr : ThinPointer (BasicProvenance Unit))
    (hsrc_mk : src_ptr_ty.metaKind = .None) (hsrc_safe : src_ptr_ty.safePointee = none)
    (hdst_mk : dst_ptr_ty.metaKind = .None) (hdst_safe : dst_ptr_ty.safePointee = none)
    (hnot_vt : ∀ tn, dst_ptr_ty ≠ .VTablePtr tn) (hnot_fn : dst_ptr_ty ≠ .FnPtr)
    (hwf_fn : Function.Wf T func env.prog) (hstart : func.start = b0)
    (hargs : func.args = [ln 1]) (hret : func.ret = ln 0)
    (ht1_ge : compare (ln 2) t1 ≠ .gt) (ht2_ge : compare (ln 2) t2 ≠ .gt) (ht3_ge : compare (ln 2) t3 ≠ .gt)
    (hne0t1 : ln 0 ≠ t1) (hne1t1 : ln 1 ≠ t1)
    (hne0t2 : ln 0 ≠ t2) (hne1t2 : ln 1 ≠ t2) (hnet12 : t1 ≠ t2)
    (hne0t3 : ln 0 ≠ t3) (hne1t3 : ln 1 ≠ t3) (hnet13 : t1 ≠ t3) (hnet23 : t2 ≠ t3)
    (hf0 : func.locals.get (ln 0) = some (.Ptr dst_ptr_ty))
    (hf1 : func.locals.get (ln 1) = some (.Ptr src_ptr_ty))
    (hft1 : func.locals.get t1 = some (.Ptr dst_ptr_ty))
    (hft2 : func.locals.get t2 = some (.Ptr dst_ptr_ty))
    (hft3 : func.locals.get t3 = some (.Ptr src_ptr_ty))
    (hbb0 : func.blocks.get b0 = some ⟨
      [.Validate (.Local (ln 1)) true, .StorageLive t1, .StorageLive t2, .StorageLive t3,
       .Assign (.Local t3) (.Load (.Local (ln 1))),
       .Assign (.Local t2) (.UnOp (.Cast (.Transmute (.Ptr dst_ptr_ty))) (.Load (.Local t3))),
       .StorageDead t3,
       .Assign (.Local t1) (.UnOp (.Cast (.Transmute (.Ptr dst_ptr_ty))) (.Load (.Local t2))),
       .Assign (.Local (ln 0)) (.Load (.Local t1)),
       .StorageDead t2, .StorageDead t1], .Return, .Regular⟩) :
    ⊢ live_fn_spec env TermPost func
        (fun args => iprop(⌜args = [(.Ptr (thin_ptr.widen none), .Ptr src_ptr_ty)] ∧
          SpecInt.inBounds thin_ptr.addr .Unsigned (Target.ptrSize T) = true⌝))
        (fun rv => iprop(⌜rv = .Ptr (thin_ptr.widen none)⌝)) := by
  have hwf_src : (Ty.Ptr src_ptr_ty).Wf T env.prog := (Function.wf_locals_get hwf_fn hf1).1
  have hwf_dst : (Ty.Ptr dst_ptr_ty).Wf T env.prog := (Function.wf_locals_get hwf_fn hf0).1
  have hno_src : (Ty.Ptr src_ptr_ty).hasNoSafePtrs = true := by simp only [Ty.hasNoSafePtrs, hsrc_safe]; rfl
  have hno_dst : (Ty.Ptr dst_ptr_ty).hasNoSafePtrs = true := by simp only [Ty.hasNoSafePtrs, hdst_safe]; rfl
  have hlay_src : (Ty.Ptr src_ptr_ty).layout? T = some (.Sized (Target.ptrSize T) (Target.ptrAlign T)) := by
    unfold Ty.layout?; rw [hsrc_mk]; rfl
  have hlay_dst : (Ty.Ptr dst_ptr_ty).layout? T = some (.Sized (Target.ptrSize T) (Target.ptrAlign T)) := by
    unfold Ty.layout?; rw [hdst_mk]; rfl
  have hsz_src := ty_wf_layout_sized_validSize T env.prog (.Ptr src_ptr_ty) _ _ hwf_src hlay_src
  have hsz_dst := ty_wf_layout_sized_validSize T env.prog (.Ptr dst_ptr_ty) _ _ hwf_dst hlay_dst
  refine std_enter_fn_1 env TermPost func (ln 2) (ln 1) (.Ptr dst_ptr_ty) (.Ptr src_ptr_ty) _ _ _ _ _ _
    hargs (by rw [hret]; exact hf0) hf1 (by rw [hret]; decide) (by decide) (by rw [hret]; decide)
    hlay_dst hlay_src ?_
  intro tid callers caller_fr nb ub caller_ret_ptr up fr_locals ret_ptr p1 id0 id1 v1 ty1
    fr hlive hprov0 hprov1 _ _ _ _
  iintro ⟨%hpre, Htok0, Hun0, Htok1, Hp1, Hdst, Hcont⟩
  rcases hpre with ⟨harg, hinb⟩
  simp only [List.cons.injEq, Prod.mk.injEq, _root_.and_true] at harg
  rcases harg with ⟨rfl, rfl⟩
  dsimp only [fr]; rw [hstart]
  rw [hret] at hlive
  have hrl0 : func.locals.get func.ret = some (.Ptr dst_ptr_ty) := by rw [hret]; exact hf0
  std_val_hb hwide hlive hwf_src Hp1 hno_src at hbb0, hf1
  std_sl_hl hlive pt1 idt1 hprov_t1 Htok_t1 Hun_t1 at t1 with hbb0, hft1, hsz_dst
  std_sl_hl hlive pt2 idt2 hprov_t2 Htok_t2 Hun_t2 at t2 with hbb0, hft2, hsz_dst
  std_sl_hl hlive pt3 idt3 hprov_t3 Htok_t3 Hun_t3 at t3 with hbb0, hft3, hsz_src
  std_load_un_hb hwide hlive Hun_t3 Hp1 Hpt3 with hbb0, hft3, hf1, hwf_src, hno_src
  iapply (std_live_wp_assign_transmute_rawPtr_uninit hwide)
  { exact hbb0 }; { rfl }; { rfl }; { exact hft2 }; { exact hlive.get (by live_mem) }; { exact hft3 }; { exact hlive.get (by live_mem) }
  { exact hwf_dst }; { exact hwf_src }; { exact hsrc_mk }; { exact hsrc_safe }; { exact hdst_mk }; { exact hdst_safe }
  { exact hnot_vt }; { exact hnot_fn }; { exact hinb }
  inext; isplitl [Hun_t2]; { iexact Hun_t2 }; isplitl [Hpt3]; { iexact Hpt3 }; iintro Hpt2 Hpt3
  std_sd_hb hlive Htok_t3 Hpt3 at t3 with hbb0, hft3
  iapply (std_live_wp_assign_transmute_rawPtr_uninit hwide)
  { exact hbb0 }; { rfl }; { rfl }; { exact hft1 }; { exact hlive.get (by live_mem) }; { exact hft2 }; { exact hlive.get (by live_mem) }
  { exact hwf_dst }; { exact hwf_dst }; { exact hdst_mk }; { exact hdst_safe }; { exact hdst_mk }; { exact hdst_safe }
  { exact hnot_vt }; { exact hnot_fn }; { exact hinb }
  inext; isplitl [Hun_t1]; { iexact Hun_t1 }; isplitl [Hpt2]; { iexact Hpt2 }; iintro Hpt1 Hpt2
  std_load_un_hb hwide hlive Hun0 Hpt1 Hp0 with hbb0, hf0, hft1, hwf_dst, hno_dst
  std_sd_hb hlive Htok_t2 Hpt2 at t2 with hbb0, hft2
  std_sd_hb hlive Htok_t1 Hpt1 at t1 with hbb0, hft1
  std_ret1_hb hwide hlive Htok0 Hp0 Htok1 Hp1 Hdst Hcont with hbb0, hret, hrl0, hlay_dst, hwf_dst, hno_dst,
    id1, (Value.Ptr (thin_ptr.widen none)), (.Ptr src_ptr_ty), hf1, hlay_src, hprov1
  ipureintro; rfl

/-- `NonNull::as_ptr` (handles both thin `.None` and slice `.ElementCount` `NonNull<T>`). -/
theorem std_live_fn_spec_nonNullAsPtr {T : Type} [Target T] (hwide : Target.WidePtrWf T)
    {hlc : HasLC} {GF : BundledGFunctors} [InvGS_gen hlc GF] [BasicMemGS T GF]
    [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF]
    (env : GlobalEnv (BasicMem T)) (TermPost : TerminationInfo → IProp GF)
    (func : Function) (tmp : LocalName) (b0 : BbName) (mk : PointerMetaKind)
    (thin_ptr : ThinPointer (BasicProvenance Unit)) (ptrMeta : Option (PointerMeta (BasicProvenance Unit)))
    (hmk : mk = .None ∨ mk = .ElementCount)
    (hmeta : match mk with
      | .None => ptrMeta = none
      | .ElementCount => ∃ c, ptrMeta = some (.ElementCount c) ∧ (IntType.usizeTy T).canRepresent c = true
      | .VTablePointer _ => False)
    (hwf_fn : Function.Wf T func env.prog) (hstart : func.start = b0)
    (hargs : func.args = [ln 1]) (hret : func.ret = ln 0)
    (htmp_ge : compare (ln 2) tmp ≠ .gt) (hne0t : ln 0 ≠ tmp) (hne1t : ln 1 ≠ tmp)
    (hf0 : func.locals.get (ln 0) = some (.Ptr (.Raw mk)))
    (hf1 : func.locals.get (ln 1) = some (.PatternedPrim (.Ptr (.Raw mk)) .PatternedPtrNonNull))
    (hftmp : func.locals.get tmp = some (.PatternedPrim (.Ptr (.Raw mk)) .PatternedPtrNonNull))
    (hbb0 : func.blocks.get b0 = some ⟨
      [.Validate (.Local (ln 1)) true, .StorageLive tmp,
       .Assign (.Local tmp) (.Load (.Local (ln 1))),
       .Assign (.Local (ln 0)) (.UnOp (.Cast (.Transmute (.Ptr (.Raw mk)))) (.Load (.Local tmp))),
       .StorageDead tmp], .Return, .Regular⟩) :
    ⊢ live_fn_spec env TermPost func
        (fun args => iprop(⌜args = [(.Ptr (thin_ptr.widen ptrMeta),
            .PatternedPrim (.Ptr (.Raw mk)) .PatternedPtrNonNull)] ∧
          SpecInt.inBounds thin_ptr.addr .Unsigned (Target.ptrSize T) = true ∧ thin_ptr.addr ≠ 0⌝))
        (fun rv => iprop(⌜rv = .Ptr (thin_ptr.widen ptrMeta)⌝)) := by
  let nnTy : Ty := .PatternedPrim (.Ptr (.Raw mk)) .PatternedPtrNonNull
  have hwf_nn : nnTy.Wf T env.prog := (Function.wf_locals_get hwf_fn hf1).1
  have hwf_raw : (Ty.Ptr (.Raw mk)).Wf T env.prog := (Function.wf_locals_get hwf_fn hf0).1
  have hno_nn : nnTy.hasNoSafePtrs = true := by simp [nnTy, Ty.hasNoSafePtrs, PtrType.safePointee]
  have hno_raw : (Ty.Ptr (.Raw mk)).hasNoSafePtrs = true := by simp [Ty.hasNoSafePtrs, PtrType.safePointee]
  obtain ⟨rsz, ral, hlay_nn, hlay_raw⟩ : ∃ rsz ral,
      nnTy.layout? T = some (.Sized rsz ral) ∧ (Ty.Ptr (.Raw mk)).layout? T = some (.Sized rsz ral) := by
    rcases hmk with rfl | rfl
    { exact ⟨Target.ptrSize T, Target.ptrAlign T, rfl, std_rawPtr_layout?_none T⟩ }
    { exact ⟨(Target.ptrSize T).mulNat 2, Target.ptrAlign T, rfl, std_rawPtr_layout?_elem T⟩ }
  have hsz_nn := ty_wf_layout_sized_validSize T env.prog nnTy rsz ral hwf_nn hlay_nn
  refine std_enter_fn_1 env TermPost func (ln 2) (ln 1) (.Ptr (.Raw mk)) nnTy rsz rsz ral ral _ _
    hargs (by rw [hret]; exact hf0) hf1 (by rw [hret]; decide) (by decide) (by rw [hret]; decide)
    hlay_raw hlay_nn ?_
  intro tid callers caller_fr nb ub caller_ret_ptr up fr_locals ret_ptr p1 id0 id1 v1 ty1
    fr hlive hprov0 hprov1 _ _ _ _
  iintro ⟨%hpre, Htok0, Hun0, Htok1, Hp1, Hdst, Hcont⟩
  rcases hpre with ⟨harg, hinb, hnz⟩
  simp only [List.cons.injEq, Prod.mk.injEq, _root_.and_true] at harg
  rcases harg with ⟨rfl, rfl⟩
  dsimp only [fr]; rw [hstart]
  rw [hret] at hlive
  have hrl0 : func.locals.get func.ret = some (.Ptr (.Raw mk)) := by rw [hret]; exact hf0
  std_val_hb hwide hlive hwf_nn Hp1 hno_nn at hbb0, hf1
  std_sl_hl hlive ptmp idt hprov_t Htok_t Hun_t at tmp with hbb0, hftmp, hsz_nn
  std_load_un_hb hwide hlive Hun_t Hp1 Hptmp with hbb0, hftmp, hf1, hwf_nn, (by simp [Ty.hasNoSafePtrs, PtrType.safePointee])
  rcases hmk with rfl | rfl
  · dsimp only at hmeta; subst hmeta
    iapply (std_live_wp_assign_transmute_nonNull_to_rawPtr_uninit hwide)
    { exact hbb0 }; { rfl }; { rfl }; { exact hf0 }; { exact hlive.get (by live_mem) }
    { exact hftmp }; { exact hlive.get (by live_mem) }; { exact hwf_raw }; { exact hwf_nn }
    { rfl }; { rfl }; { intro tn; simp }; { simp }; { exact hinb }; { exact hnz }
    inext; isplitl [Hun0]; { iexact Hun0 }; isplitl [Hptmp]; { iexact Hptmp }; iintro Hp0 Hptmp
    std_sd_hb hlive Htok_t Hptmp at tmp with hbb0, hftmp
    std_ret1_hb hwide hlive Htok0 Hp0 Htok1 Hp1 Hdst Hcont with hbb0, hret, hrl0, hlay_raw, hwf_raw, hno_raw,
      id1, (Value.Ptr (thin_ptr.widen none)), nnTy, hf1, hlay_nn, hprov1
    ipureintro; rfl
  · rcases hmeta with ⟨cnt, rfl, hcnt⟩
    iapply (std_live_wp_assign_transmute_nonNullSlice_to_rawSlice_uninit hwide)
    { exact hbb0 }; { rfl }; { rfl }; { exact hf0 }; { exact hlive.get (by live_mem) }
    { exact hftmp }; { exact hlive.get (by live_mem) }; { exact hwf_raw }; { exact hwf_nn }
    { exact hinb }; { exact hcnt }
    inext; isplitl [Hun0]; { iexact Hun0 }; isplitl [Hptmp]; { iexact Hptmp }; iintro Hp0 Hptmp
    std_sd_hb hlive Htok_t Hptmp at tmp with hbb0, hftmp
    std_ret1_hb hwide hlive Htok0 Hp0 Htok1 Hp1 Hdst Hcont with hbb0, hret, hrl0, hlay_raw, hwf_raw, hno_raw,
      id1, (Value.Ptr (thin_ptr.widen (some (.ElementCount cnt)))), nnTy, hf1, hlay_nn, hprov1
    ipureintro; rfl

/-- `core::ptr::const_ptr::<impl *const T>::addr` calling `const_ptr::cast` then transmuting `*const () -> usize`. -/
theorem std_live_fn_spec_constPtrAddr {T : Type} [Target T] (hwide : Target.WidePtrWf T)
    (hptrSize : Target.ptrSize T = Size.fromBytesConst 8)
    {hlc : HasLC} {GF : BundledGFunctors} [InvGS_gen hlc GF] [BasicMemGS T GF]
    [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF]
    (env : GlobalEnv (BasicMem T)) (TermPost : TerminationInfo → IProp GF)
    (func castFn : Function) (castName : FnName) (t1 t2 : LocalName) (b0 b1 b3 : BbName) (ub0 : Option BbName)
    (src_ptr_ty cal_arg_ty : PtrType) (castPtr : ThinPointer (BasicProvenance Unit))
    (p : Pointer (BasicProvenance Unit))
    (_hmk : src_ptr_ty.metaKind = .None ∨ src_ptr_ty.metaKind = .ElementCount)
    (hsafe : src_ptr_ty.safePointee = none)
    (hlay_src : ∃ sz, (Ty.Ptr src_ptr_ty).layout? T = some (.Sized sz (Target.ptrAlign T)))
    (hwf_fn : Function.Wf T func env.prog) (hstart : func.start = b0)
    (hargs : func.args = [ln 1]) (hret : func.ret = ln 0)
    (ht1_ge : compare (ln 2) t1 ≠ .gt) (ht2_ge : compare (ln 2) t2 ≠ .gt)
    (hne0t1 : ln 0 ≠ t1) (hne1t1 : ln 1 ≠ t1)
    (hne0t2 : ln 0 ≠ t2) (hne1t2 : ln 1 ≠ t2) (hnet12 : t1 ≠ t2)
    (hf0 : func.locals.get (ln 0) = some u64Ty)
    (hf1 : func.locals.get (ln 1) = some (.Ptr src_ptr_ty))
    (hft1 : func.locals.get t1 = some stdThinRawTy)
    (hft2 : func.locals.get t2 = some (.Ptr src_ptr_ty))
    (hbb0 : func.blocks.get b0 = some ⟨
      [.Validate (.Local (ln 1)) true, .StorageLive t1, .StorageLive t2,
       .Assign (.Local t2) (.Load (.Local (ln 1)))],
      .Call (.Constant (.FnPointer castName) stdFnPtrTy) func.calling_convention
        [.InPlace (.Local t2)] (.Local t1) (some b3) ub0, .Regular⟩)
    (hbb3 : func.blocks.get b3 = some ⟨[], .Goto b1, .Regular⟩)
    (hbb1 : func.blocks.get b1 = some ⟨
      [.StorageDead t2,
       .Assign (.Local (ln 0)) (.UnOp (.Cast (.Transmute u64Ty)) (.Load (.Local t1))),
       .StorageDead t1], .Return, .Regular⟩)
    (hcast_ptr : env.fn_ptrs.get castName = some castPtr)
    (hcast_from : (env.fnFromPtr (.Ptr (castPtr.widen none))).run = .ret (.ok castFn))
    (hcast_wf : Function.Wf T castFn env.prog) (hcast_vsz : castFn.localsValidSize T = true)
    (hcast_conv : func.calling_convention = castFn.calling_convention)
    (hcast_ret : castFn.locals.get castFn.ret = some stdThinRawTy)
    (hcast_args : castFn.args = [ln 1]) (hcast_a1 : castFn.locals.get (ln 1) = some (.Ptr cal_arg_ty))
    (hcast_compat : checkAbiCompatibility (.Ptr src_ptr_ty) (.Ptr cal_arg_ty) = .ret true) :
    live_fn_spec env TermPost castFn
        (fun args => iprop(⌜args = [(.Ptr p, .Ptr src_ptr_ty)] ∧
          SpecInt.inBounds p.thin_pointer.addr .Unsigned (Target.ptrSize T) = true⌝))
        (fun rv => iprop(⌜rv = .Ptr (p.thin_pointer.widen none)⌝)) ⊢
      live_fn_spec env TermPost func
        (fun args => iprop(⌜args = [(.Ptr p, .Ptr src_ptr_ty)] ∧
          SpecInt.inBounds p.thin_pointer.addr .Unsigned (Target.ptrSize T) = true⌝))
        (fun rv => iprop(⌜rv = .Int p.thin_pointer.addr⌝)) := by
  have hwf_u64 : Ty.Wf T env.prog u64Ty := (Function.wf_locals_get hwf_fn hf0).1
  have hwf_src : (Ty.Ptr src_ptr_ty).Wf T env.prog := (Function.wf_locals_get hwf_fn hf1).1
  have hwf_thin : stdThinRawTy.Wf T env.prog := (Function.wf_locals_get hwf_fn hft1).1
  have hno_src : (Ty.Ptr src_ptr_ty).hasNoSafePtrs = true := by simp only [Ty.hasNoSafePtrs, hsafe]; rfl
  rcases hlay_src with ⟨ssz, hlay_src'⟩
  have hlay_u64 : u64Ty.layout? T = some (.Sized ⟨8⟩ (min ⟨3⟩ (Target.intMaxAlign T))) := rfl
  have hlay_thin : stdThinRawTy.layout? T = some (.Sized (Target.ptrSize T) (Target.ptrAlign T)) :=
    std_rawPtr_layout?_none T
  have hsz_src := ty_wf_layout_sized_validSize T env.prog (.Ptr src_ptr_ty) _ _ hwf_src hlay_src'
  have hsz_thin := ty_wf_layout_sized_validSize T env.prog stdThinRawTy _ _ hwf_thin hlay_thin
  apply std_live_fn_spec_ctx_intro
  refine std_enter_fn_1 env TermPost func (ln 2) (ln 1) u64Ty (.Ptr src_ptr_ty) _ _ _ _ _ _
    hargs (by rw [hret]; exact hf0) hf1 (by rw [hret]; decide) (by decide) (by rw [hret]; decide)
    hlay_u64 hlay_src' ?_
  intro tid callers caller_fr nb ub caller_ret_ptr up fr_locals ret_ptr p1 id0 id1 v1 ty1
    fr hlive hprov0 hprov1 _ _ _ _
  iintro ⟨⟨#Hcast, %hpre⟩, Htok0, Hun0, Htok1, Hp1, Hdst, Hcont⟩
  rcases hpre with ⟨harg, hinb⟩
  simp only [List.cons.injEq, Prod.mk.injEq, _root_.and_true] at harg
  rcases harg with ⟨rfl, rfl⟩
  dsimp only [fr]; rw [hstart]
  rw [hret] at hlive
  have hrl0 : func.locals.get func.ret = some u64Ty := by rw [hret]; exact hf0
  std_val_hb hwide hlive hwf_src Hp1 hno_src at hbb0, hf1
  std_sl_hl hlive pt1 idt1 hprov_t1 Htok_t1 Hun_t1 at t1 with hbb0, hft1, hsz_thin
  std_sl_hl hlive pt2 idt2 hprov_t2 Htok_t2 Hun_t2 at t2 with hbb0, hft2, hsz_src
  std_load_un_hb hwide hlive Hun_t2 Hp1 Hpt2 with hbb0, hft2, hf1, hwf_src, hno_src
  iapply (std_live_wp_call_1 hwide env TermPost tid _ (callers ++ [caller_fr]) _ up _ castName stdFnPtrTy
    func.calling_convention t2 t1 b3 ub0 castFn castPtr pt2 pt1 (.Ptr src_ptr_ty) (.Ptr cal_arg_ty) stdThinRawTy (ln 1) _
    (fun args => iprop(⌜args = [(.Ptr p, .Ptr src_ptr_ty)] ∧
      SpecInt.inBounds p.thin_pointer.addr .Unsigned (Target.ptrSize T) = true⌝))
    (fun rv => iprop(⌜rv = .Ptr (p.thin_pointer.widen none)⌝)))
  { exact hbb0 }; { rfl }; { rfl }; { exact hft2 }; { exact hlive.get (by live_mem) }; { exact hwf_src }; { exact hno_src }
  { exact hft1 }; { exact hlive.get (by live_mem) }
  { exact hcast_ptr }; { exact hcast_from }; { exact hcast_wf }; { exact hcast_vsz }; { exact hcast_conv }; { exact hcast_ret }
  { exact std_abi_self_rawPtr .None (Or.inl rfl) }; { exact hcast_args }; { exact hcast_a1 }; { exact hcast_compat }
  inext; isplitl [Hun_t1]; { iexact Hun_t1 }; isplitl [Hpt2]; { iexact Hpt2 }
  isplitr; { ipureintro; exact ⟨rfl, hinb⟩ }; isplitr; { iexact Hcast }
  iintro %rv %hrv #Hvt1 Hpt1 Hpt2_un; subst hrv
  dsimp only [StackFrame.jumpToBlock]
  std_goto_hb hbb3
  std_sd_un_hb hlive Htok_t2 Hpt2_un at t2 with hbb1, hft2
  iapply (std_live_wp_assign_transmute_rawPtr_to_u64_uninit hwide (hptrSize := hptrSize))
  { exact hbb1 }; { rfl }; { rfl }; { exact hf0 }; { exact hlive.get (by live_mem) }
  { exact hft1 }; { exact hlive.get (by live_mem) }; { exact hwf_u64 }; { exact hwf_thin }; { rfl }; { rfl }; { exact hinb }
  inext; isplitl [Hun0]; { iexact Hun0 }; isplitl [Hpt1]; { iexact Hpt1 }; iintro Hp0 Hpt1
  std_sd_hb hlive Htok_t1 Hpt1 at t1 with hbb1, hft1
  std_ret1_hb hwide hlive Htok0 Hp0 Htok1 Hp1 Hdst Hcont with hbb1, hret, hrl0, hlay_u64, hwf_u64, (by simp [Ty.hasNoSafePtrs]),
    id1, (Value.Ptr p), (.Ptr src_ptr_ty), hf1, hlay_src', hprov1
  ipureintro; rfl

/-- `core::ptr::const_ptr::is_null::runtime` calling `const_ptr::addr`. -/
theorem std_live_fn_spec_constPtrIsNullRuntime {T : Type} [Target T] (hwide : Target.WidePtrWf T)
    {hlc : HasLC} {GF : BundledGFunctors} [InvGS_gen hlc GF] [BasicMemGS T GF]
    [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF]
    (env : GlobalEnv (BasicMem T)) (TermPost : TerminationInfo → IProp GF)
    (func addrFn : Function) (addrName : FnName) (t1 t2 : LocalName) (b0 b1 b3 : BbName) (ub0 : Option BbName)
    (addrPtr : ThinPointer (BasicProvenance Unit))
    (thin_ptr : ThinPointer (BasicProvenance Unit))
    (hwf_fn : Function.Wf T func env.prog) (hstart : func.start = b0)
    (hargs : func.args = [ln 1]) (hret : func.ret = ln 0)
    (ht1_ge : compare (ln 2) t1 ≠ .gt) (ht2_ge : compare (ln 2) t2 ≠ .gt)
    (hne0t1 : ln 0 ≠ t1) (hne1t1 : ln 1 ≠ t1)
    (hne0t2 : ln 0 ≠ t2) (hne1t2 : ln 1 ≠ t2) (hnet12 : t1 ≠ t2)
    (hf0 : func.locals.get (ln 0) = some .Bool)
    (hf1 : func.locals.get (ln 1) = some stdThinRawTy)
    (hft1 : func.locals.get t1 = some u64Ty)
    (hft2 : func.locals.get t2 = some stdThinRawTy)
    (hbb0 : func.blocks.get b0 = some ⟨
      [.Validate (.Local (ln 1)) true, .StorageLive t1, .StorageLive t2,
       .Assign (.Local t2) (.Load (.Local (ln 1)))],
      .Call (.Constant (.FnPointer addrName) stdFnPtrTy) func.calling_convention
        [.InPlace (.Local t2)] (.Local t1) (some b3) ub0, .Regular⟩)
    (hbb3 : func.blocks.get b3 = some ⟨[], .Goto b1, .Regular⟩)
    (hbb1 : func.blocks.get b1 = some ⟨
      [.StorageDead t2,
       .Assign (.Local (ln 0)) (.BinOp (.Rel .Eq) (.Load (.Local t1)) (.Constant (.Int 0) u64Ty)),
       .StorageDead t1], .Return, .Regular⟩)
    (haddr_ptr : env.fn_ptrs.get addrName = some addrPtr)
    (haddr_from : (env.fnFromPtr (.Ptr (addrPtr.widen none))).run = .ret (.ok addrFn))
    (haddr_wf : Function.Wf T addrFn env.prog) (haddr_vsz : addrFn.localsValidSize T = true)
    (haddr_conv : func.calling_convention = addrFn.calling_convention)
    (haddr_ret : addrFn.locals.get addrFn.ret = some u64Ty)
    (haddr_args : addrFn.args = [ln 1]) (haddr_a1 : addrFn.locals.get (ln 1) = some stdThinRawTy) :
    live_fn_spec env TermPost addrFn
        (fun args => iprop(⌜args = [(.Ptr (thin_ptr.widen none), stdThinRawTy)] ∧
          SpecInt.inBounds thin_ptr.addr .Unsigned (Target.ptrSize T) = true⌝))
        (fun rv => iprop(⌜rv = .Int thin_ptr.addr⌝)) ⊢
      live_fn_spec env TermPost func
        (fun args => iprop(⌜args = [(.Ptr (thin_ptr.widen none), stdThinRawTy)] ∧
          SpecInt.inBounds thin_ptr.addr .Unsigned (Target.ptrSize T) = true⌝))
        (fun rv => iprop(⌜rv = .Bool (decide (thin_ptr.addr = 0))⌝)) := by
  have hwf_b : Ty.Wf T env.prog .Bool := (Function.wf_locals_get hwf_fn hf0).1
  have hwf_raw : stdThinRawTy.Wf T env.prog := (Function.wf_locals_get hwf_fn hf1).1
  have hwf_u64 : Ty.Wf T env.prog u64Ty := (Function.wf_locals_get hwf_fn hft1).1
  have hno_raw : stdThinRawTy.hasNoSafePtrs = true := by simp [Ty.hasNoSafePtrs, PtrType.safePointee]
  have hlay_b : Ty.layout? T .Bool = some (.Sized (Size.fromBytesConst 1) Align.ONE) := rfl
  have hlay_raw : stdThinRawTy.layout? T = some (.Sized (Target.ptrSize T) (Target.ptrAlign T)) :=
    std_rawPtr_layout?_none T
  have hlay_u64 : u64Ty.layout? T = some (.Sized ⟨8⟩ (min ⟨3⟩ (Target.intMaxAlign T))) := rfl
  have hsz_raw := ty_wf_layout_sized_validSize T env.prog stdThinRawTy _ _ hwf_raw hlay_raw
  have hsz_u64 := ty_wf_layout_sized_validSize T env.prog u64Ty _ _ hwf_u64 hlay_u64
  have hrep0 : u64IntTy.canRepresent 0 = true := by decide
  apply std_live_fn_spec_ctx_intro
  refine std_enter_fn_1 env TermPost func (ln 2) (ln 1) .Bool stdThinRawTy _ _ _ _ _ _
    hargs (by rw [hret]; exact hf0) hf1 (by rw [hret]; decide) (by decide) (by rw [hret]; decide)
    hlay_b hlay_raw ?_
  intro tid callers caller_fr nb ub caller_ret_ptr up fr_locals ret_ptr p1 id0 id1 v1 ty1
    fr hlive hprov0 hprov1 _ _ _ _
  iintro ⟨⟨#Haddr, %hpre⟩, Htok0, Hun0, Htok1, Hp1, Hdst, Hcont⟩
  rcases hpre with ⟨harg, hinb⟩
  simp only [List.cons.injEq, Prod.mk.injEq, _root_.and_true] at harg
  rcases harg with ⟨rfl, rfl⟩
  dsimp only [fr]; rw [hstart]
  rw [hret] at hlive
  have hrl0 : func.locals.get func.ret = some .Bool := by rw [hret]; exact hf0
  std_val_hb hwide hlive hwf_raw Hp1 hno_raw at hbb0, hf1
  std_sl_hl hlive pt1 idt1 hprov_t1 Htok_t1 Hun_t1 at t1 with hbb0, hft1, hsz_u64
  std_sl_hl hlive pt2 idt2 hprov_t2 Htok_t2 Hun_t2 at t2 with hbb0, hft2, hsz_raw
  std_load_un_hb hwide hlive Hun_t2 Hp1 Hpt2 with hbb0, hft2, hf1, hwf_raw, hno_raw
  iapply (std_live_wp_call_1 hwide env TermPost tid _ (callers ++ [caller_fr]) _ up _ addrName stdFnPtrTy
    func.calling_convention t2 t1 b3 ub0 addrFn addrPtr pt2 pt1 stdThinRawTy stdThinRawTy u64Ty (ln 1) _
    (fun args => iprop(⌜args = [(.Ptr (thin_ptr.widen none), stdThinRawTy)] ∧
      SpecInt.inBounds thin_ptr.addr .Unsigned (Target.ptrSize T) = true⌝))
    (fun rv => iprop(⌜rv = .Int thin_ptr.addr⌝)))
  { exact hbb0 }; { rfl }; { rfl }; { exact hft2 }; { exact hlive.get (by live_mem) }; { exact hwf_raw }; { exact hno_raw }
  { exact hft1 }; { exact hlive.get (by live_mem) }
  { exact haddr_ptr }; { exact haddr_from }; { exact haddr_wf }; { exact haddr_vsz }; { exact haddr_conv }; { exact haddr_ret }
  { exact std_abi_self_u64 }; { exact haddr_args }; { exact haddr_a1 }; { exact std_abi_self_rawPtr .None (Or.inl rfl) }
  inext; isplitl [Hun_t1]; { iexact Hun_t1 }; isplitl [Hpt2]; { iexact Hpt2 }
  isplitr; { ipureintro; exact ⟨rfl, hinb⟩ }; isplitr; { iexact Haddr }
  iintro %rv %hrv #Hvt1 Hpt1 Hpt2_un; subst hrv
  dsimp only [StackFrame.jumpToBlock]
  std_goto_hb hbb3
  std_sd_un_hb hlive Htok_t2 Hpt2_un at t2 with hbb1, hft2
  have hrel : @GlobalEnv.evalRelOp (BasicProvenance Unit) .Eq (compare thin_ptr.addr 0) =
      (Value.Bool (decide (thin_ptr.addr = 0)), Ty.Bool) := by
    by_cases h0 : thin_ptr.addr = 0
    { simp only [h0, Int.compare_eq_eq.mpr rfl, GlobalEnv.evalRelOp, decide_true]; rfl }
    { have hne : compare thin_ptr.addr 0 ≠ .eq := fun hc => h0 (Int.compare_eq_eq.mp hc)
      have hne_d : decide (thin_ptr.addr = 0) = false := decide_eq_false h0
      cases hcmp : compare thin_ptr.addr 0 with
      | lt => simp only [GlobalEnv.evalRelOp, hne_d]; rfl
      | eq => exact absurd hcmp hne
      | gt => simp only [GlobalEnv.evalRelOp, hne_d]; rfl }
  iapply (std_live_wp_assign_relop_int_zero_uninit hwide)
  { exact hbb1 }; { rfl }; { rfl }; { exact hf0 }; { exact hlive.get (by live_mem) }
  { exact hft1 }; { exact hlive.get (by live_mem) }; { exact hwf_b }; { exact hwf_u64 }; { exact hrep0 }; { exact hrel }
  inext; isplitl [Hun0]; { iexact Hun0 }; isplitl [Hpt1]; { iexact Hpt1 }; iintro Hp0 Hpt1
  std_sd_hb hlive Htok_t1 Hpt1 at t1 with hbb1, hft1
  std_ret1_hb hwide hlive Htok0 Hp0 Htok1 Hp1 Hdst Hcont with hbb1, hret, hrl0, hlay_b, hwf_b, (by simp [Ty.hasNoSafePtrs]),
    id1, (Value.Ptr (thin_ptr.widen none)), stdThinRawTy, hf1, hlay_raw, hprov1
  ipureintro; rfl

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

private theorem std_live_wp_call_1_field0_tuple1 {T : Type} [Target T] {hlc : HasLC} {GF : BundledGFunctors}
    [InvGS_gen hlc GF] [BasicMemGS T GF] [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF]
    (hwide : Target.WidePtrWf T) (hptrSize : Target.ptrSize T = Size.fromBytesConst 8)
    (_hptrAlign : Target.ptrAlign T = ⟨3⟩)
    (env : GlobalEnv (BasicMem T)) (TermPost : TerminationInfo → IProp GF) (tid : ThreadId)
    (exits : BbName → Thread (BasicMem T) → IProp GF) (callers : SpecList (StackFrame (BasicMem T)))
    (caller_fr : StackFrame (BasicMem T)) (up : SpecList (ThinPointer (BasicProvenance Unit)))
    (blk : BasicBlock) (fnName : FnName) (fnPtrTy : Ty) (conv : CallingConvention)
    (tupLoc retLoc : LocalName) (nb : BbName) (ub : Option BbName) (callee : Function)
    (fnPtr tupPtr retPtr : ThinPointer (BasicProvenance Unit)) (id_tup : AllocId)
    (ret_ty cal_arg_ty : Ty) (argVal : MrValue)
    (Pre : SpecList (MrValue × Ty) → IProp GF) (Post : MrValue → IProp GF)
    (hbb : caller_fr.func.blocks.get caller_fr.next_block = some blk)
    (hlen : (caller_fr.next_stmt == blk.statements.len) = true)
    (hterm : blk.terminator = .Call (.Constant (.FnPointer fnName) fnPtrTy) conv
      [.InPlace (.Field (.Local tupLoc) 0)] (.Local retLoc) (some nb) ub)
    (hfty_tup : caller_fr.func.locals.get tupLoc = some stdPtrTup1Ty)
    (hget_tup : caller_fr.locals.get tupLoc = some tupPtr)
    (hprov_tup : tupPtr.provenance = some (id_tup, ()))
    (hwf_tup : stdPtrTup1Ty.Wf T env.prog)
    (hwf_thin : stdThinRawTy.Wf T env.prog)
    (hal_tup : (Target.ptrAlign T).isAligned tupPtr.addr = true)
    (hinb_tup : SpecInt.inBounds tupPtr.addr .Unsigned (Target.ptrSize T) = true)
    (hfty_ret : caller_fr.func.locals.get retLoc = some ret_ty) (hget_ret : caller_fr.locals.get retLoc = some retPtr)
    (hfn_ptr : env.fn_ptrs.get fnName = some fnPtr)
    (hfn_from : (env.fnFromPtr (.Ptr (fnPtr.widen none))).run = .ret (.ok callee))
    (hwf_fn : Function.Wf T callee env.prog) (hvsz : Function.localsValidSize T callee = true)
    (hconv : conv = callee.calling_convention) (hcal_ret : callee.locals.get callee.ret = some ret_ty)
    (hret_compat : checkAbiCompatibility ret_ty ret_ty = .ret true)
    (hargs : callee.args = [ln 1]) (hcal_arg : callee.locals.get (ln 1) = some cal_arg_ty)
    (harg_compat : checkAbiCompatibility stdThinRawTy cal_arg_ty = .ret true) :
    let tupSz : Size := ⟨8⟩
    let tupAl : Align := ⟨3⟩
    ▷ (live_place_pts_uninit T env { ptr := retPtr.widen none, aligned := true } (.own 1) ret_ty ∗
        stackSlotTok T id_tup .Stack tupPtr.addr tupSz tupAl ∗
        live_place_pts T env { ptr := tupPtr.widen none, aligned := true } (.own 1) (.Tuple [argVal]) stdPtrTup1Ty ∗
        Pre [(argVal, stdThinRawTy)] ∗ live_fn_spec env TermPost callee Pre Post ∗
        (∀ ret_val, Post ret_val -∗ val_valid T env ret_val ret_ty -∗
          live_place_pts T env { ptr := retPtr.widen none, aligned := true } (.own 1) ret_val ret_ty -∗
          stackSlotTok T id_tup .Stack tupPtr.addr tupSz tupAl -∗
          live_place_pts_uninit T env { ptr := tupPtr.widen none, aligned := true } (.own 1) stdPtrTup1Ty -∗
          cfg_region_wp env TermPost tid exits
            { stack := callers ++ [caller_fr.jumpToBlock nb], state := .Enabled, unwind_payloads := up })) ⊢
      cfg_region_wp env TermPost tid exits { stack := callers ++ [caller_fr], state := .Enabled, unwind_payloads := up } := by
  intro tupSz tupAl
  have hno_thin : stdThinRawTy.hasNoSafePtrs = true := by simp [Ty.hasNoSafePtrs, PtrType.safePointee]
  have hlay_tup : stdPtrTup1Ty.layout? T = some (.Sized tupSz tupAl) := by dsimp only [stdPtrTup1Ty, Ty.layout?]; rfl
  have hlay_thin : stdThinRawTy.layout? T = some (.Sized (Target.ptrSize T) (Target.ptrAlign T)) := std_rawPtr_layout?_none T
  have hs_off : SpecInt.inBounds (0 : Int) .Signed (Target.ptrSize T) = true := by rw [hptrSize]; decide
  iintro ⟨Hret, Htok, Htup, Hpre, Hfn, Hk⟩
  let Q : IProp GF := iprop(stackSlotTok T id_tup .Stack tupPtr.addr tupSz tupAl ∗
    live_place_pts_uninit T env { ptr := tupPtr.widen none, aligned := true } (.own 1) stdPtrTup1Ty)
  iapply (live_wp_call_frame hwide env TermPost tid exits callers caller_fr up blk fnName fnPtrTy conv
    [.InPlace (.Field (.Local tupLoc) 0)] retLoc nb ub callee fnPtr retPtr ret_ty ret_ty Pre Post
    hbb hlen hterm hfty_ret hget_ret hfn_ptr hfn_from hwf_fn hvsz hconv hcal_ret rfl hret_compat
    iprop(stackSlotTok T id_tup .Stack tupPtr.addr tupSz tupAl ∗
      live_place_pts T env { ptr := tupPtr.widen none, aligned := true } (.own 1) (.Tuple [argVal]) stdPtrTup1Ty ∗
      Pre [(argVal, stdThinRawTy)])
    Q [(argVal, stdThinRawTy)] ?_ (by rw [hargs]; rfl) ?_)
  · iintro ⟨Htk, Hpt, Hp⟩
    iapply (evalArgsWP_inPlace_field0_tuple1_noSafePtrs env TermPost tid tupLoc [] callers caller_fr up
      stdThinRawTy ⟨⟨8⟩, ⟨3⟩, none⟩ tupPtr id_tup tupSz (Target.ptrSize T) tupAl (Target.ptrAlign T) argVal
      hfty_tup hget_tup hprov_tup hwf_tup hwf_thin hno_thin hlay_tup hlay_thin hal_tup hs_off hinb_tup)
    isplitl [Htk]; { iexact Htk }; isplitl [Hpt]; { iexact Hpt }
    iintro Htk' Hu #Hv; dsimp only [evalArgsWP, listSep]
    isplitr; { ipureintro; exact ⟨rfl, rfl⟩ }
    isplitr; { isplitr; { iexact Hv }; ipureintro; trivial }
    isplitl [Hp]; { iexact Hp }; isplitl [Htk']; { iexact Htk' }; iexact Hu
  · intro loc cval cty hc; rw [hargs] at hc; simp at hc; rcases hc with ⟨rfl, rfl, rfl⟩
    exact ⟨cal_arg_ty, hcal_arg, harg_compat, hwf_thin⟩
  · inext; isplitl [Hret]; { iexact Hret }
    isplitl [Htok Htup Hpre]; { isplitl [Htok]; { iexact Htok }; isplitl [Htup]; { iexact Htup }; iexact Hpre }
    isplitl [Hfn]; { iexact Hfn }
    iintro %rv ⟨Htk', Hu⟩ Hp Hr
    icases live_place_pts_extract_val_valid env _ _ rv ret_ty $$ Hr with ⟨Hr, #Hv⟩
    iapply Hk $$ Hp Hv Hr Htk' Hu

/-- `core::ptr::const_ptr::is_null` (6-local tuple-wrapped call to `const_ptr::is_null::runtime`). -/
theorem std_live_fn_spec_constPtrIsNull {T : Type} [Target T] (hwide : Target.WidePtrWf T)
    (hptrSize : Target.ptrSize T = Size.fromBytesConst 8) (hptrAlign : Target.ptrAlign T = ⟨3⟩)
    {hlc : HasLC} {GF : BundledGFunctors} [InvGS_gen hlc GF] [BasicMemGS T GF]
    [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF]
    (env : GlobalEnv (BasicMem T)) (TermPost : TerminationInfo → IProp GF)
    (func rtFn : Function) (rtName : FnName) (t2 t3 t4 t5 : LocalName) (b0 b1 b3 : BbName) (ub0 : Option BbName)
    (src_ptr_ty : PtrType) (rtPtr thin_ptr : ThinPointer (BasicProvenance Unit))
    (hsrc_mk : src_ptr_ty.metaKind = .None) (hsrc_safe : src_ptr_ty.safePointee = none)
    (hwf_fn : Function.Wf T func env.prog) (hstart : func.start = b0)
    (hargs : func.args = [ln 1]) (hret : func.ret = ln 0)
    (ht_ge : ∀ t ∈ [t2, t3, t4, t5], compare (ln 2) t ≠ .gt)
    (ht_nodup : [ln 0, ln 1, t2, t3, t4, t5].Nodup)
    (hf0 : func.locals.get (ln 0) = some .Bool)
    (hf1 : func.locals.get (ln 1) = some (.Ptr src_ptr_ty))
    (hft2 : func.locals.get t2 = some stdThinRawTy)
    (hft3 : func.locals.get t3 = some (.Ptr src_ptr_ty))
    (hft4 : func.locals.get t4 = some stdPtrTup1Ty)
    (hft5 : func.locals.get t5 = some stdThinRawTy)
    (hbb0 : func.blocks.get b0 = some ⟨
      [.Validate (.Local (ln 1)) true, .StorageLive t2, .StorageLive t3,
       .Assign (.Local t3) (.Load (.Local (ln 1))),
       .Assign (.Local t2) (.UnOp (.Cast (.Transmute stdThinRawTy)) (.Load (.Local t3))),
       .StorageDead t3, .StorageLive t4, .StorageLive t5,
       .Assign (.Local t5) (.Load (.Local t2)),
       .Assign (.Local t4) (.Tuple [.Load (.Local t5)] stdPtrTup1Ty),
       .StorageDead t5],
      .Call (.Constant (.FnPointer rtName) stdFnPtrTy) func.calling_convention
        [.InPlace (.Field (.Local t4) 0)] (.Local (ln 0)) (some b3) ub0, .Regular⟩)
    (hbb3 : func.blocks.get b3 = some ⟨[.Validate (.Local (ln 0)) false], .Goto b1, .Regular⟩)
    (hbb1 : func.blocks.get b1 = some ⟨[.StorageDead t4, .StorageDead t2], .Return, .Regular⟩)
    (hrt_ptr : env.fn_ptrs.get rtName = some rtPtr)
    (hrt_from : (env.fnFromPtr (.Ptr (rtPtr.widen none))).run = .ret (.ok rtFn))
    (hrt_wf : Function.Wf T rtFn env.prog) (hrt_vsz : rtFn.localsValidSize T = true)
    (hrt_conv : func.calling_convention = rtFn.calling_convention)
    (hrt_ret : rtFn.locals.get rtFn.ret = some .Bool)
    (hrt_args : rtFn.args = [ln 1]) (hrt_a1 : rtFn.locals.get (ln 1) = some stdThinRawTy) :
    live_fn_spec env TermPost rtFn
        (fun args => iprop(⌜args = [(.Ptr (thin_ptr.widen none), stdThinRawTy)] ∧
          SpecInt.inBounds thin_ptr.addr .Unsigned (Target.ptrSize T) = true⌝))
        (fun rv => iprop(⌜rv = .Bool (decide (thin_ptr.addr = 0))⌝)) ⊢
      live_fn_spec env TermPost func
        (fun args => iprop(⌜args = [(.Ptr (thin_ptr.widen none), .Ptr src_ptr_ty)] ∧
          SpecInt.inBounds thin_ptr.addr .Unsigned (Target.ptrSize T) = true⌝))
        (fun rv => iprop(⌜rv = .Bool (decide (thin_ptr.addr = 0))⌝)) := by
  have ht2_ge := ht_ge t2 (by simp); have ht3_ge := ht_ge t3 (by simp)
  have ht4_ge := ht_ge t4 (by simp); have ht5_ge := ht_ge t5 (by simp)
  have hne02 := std_nodup_get_ne ht_nodup 0 2; have hne12 := std_nodup_get_ne ht_nodup 1 2
  have hne03 := std_nodup_get_ne ht_nodup 0 3; have hne13 := std_nodup_get_ne ht_nodup 1 3; have hne23 := std_nodup_get_ne ht_nodup 2 3
  have hne04 := std_nodup_get_ne ht_nodup 0 4; have hne14 := std_nodup_get_ne ht_nodup 1 4; have hne24 := std_nodup_get_ne ht_nodup 2 4
  have hne05 := std_nodup_get_ne ht_nodup 0 5; have hne15 := std_nodup_get_ne ht_nodup 1 5; have hne25 := std_nodup_get_ne ht_nodup 2 5
  have hne45 := std_nodup_get_ne ht_nodup 4 5
  have hwf_b : Ty.Wf T env.prog .Bool := (Function.wf_locals_get hwf_fn hf0).1
  have hwf_src : (Ty.Ptr src_ptr_ty).Wf T env.prog := (Function.wf_locals_get hwf_fn hf1).1
  have hwf_thin : stdThinRawTy.Wf T env.prog := (Function.wf_locals_get hwf_fn hft2).1
  have hwf_tup : stdPtrTup1Ty.Wf T env.prog := (Function.wf_locals_get hwf_fn hft4).1
  have hno_src : (Ty.Ptr src_ptr_ty).hasNoSafePtrs = true := by simp only [Ty.hasNoSafePtrs, hsrc_safe]; rfl
  have hno_thin : stdThinRawTy.hasNoSafePtrs = true := by simp [Ty.hasNoSafePtrs, PtrType.safePointee]
  have hno_b : Ty.Bool.hasNoSafePtrs = true := by simp [Ty.hasNoSafePtrs]
  have hlay_b : Ty.layout? T .Bool = some (.Sized (Size.fromBytesConst 1) Align.ONE) := rfl
  have hlay_src : (Ty.Ptr src_ptr_ty).layout? T = some (.Sized (Target.ptrSize T) (Target.ptrAlign T)) := by
    unfold Ty.layout?; rw [hsrc_mk]; rfl
  have hlay_thin : stdThinRawTy.layout? T = some (.Sized (Target.ptrSize T) (Target.ptrAlign T)) :=
    std_rawPtr_layout?_none T
  have hlay_tup : stdPtrTup1Ty.layout? T = some (.Sized ⟨8⟩ ⟨3⟩) := by dsimp only [stdPtrTup1Ty, Ty.layout?]; rfl
  have hsz_src := ty_wf_layout_sized_validSize T env.prog (.Ptr src_ptr_ty) _ _ hwf_src hlay_src
  have hsz_thin := ty_wf_layout_sized_validSize T env.prog stdThinRawTy _ _ hwf_thin hlay_thin
  have hsz_tup := ty_wf_layout_sized_validSize T env.prog stdPtrTup1Ty _ _ hwf_tup hlay_tup
  apply std_live_fn_spec_ctx_intro
  refine std_enter_fn_1 env TermPost func (ln 2) (ln 1) .Bool (.Ptr src_ptr_ty) _ _ _ _ _ _
    hargs (by rw [hret]; exact hf0) hf1 (by rw [hret]; decide) (by decide) (by rw [hret]; decide)
    hlay_b hlay_src ?_
  intro tid callers caller_fr nb ub caller_ret_ptr up fr_locals ret_ptr p1 id0 id1 v1 ty1
    fr hlive hprov0 hprov1 _ _ _ _
  iintro ⟨⟨#Hrt, %hpre⟩, Htok0, Hun0, Htok1, Hp1, Hdst, Hcont⟩
  rcases hpre with ⟨harg, hinb⟩
  simp only [List.cons.injEq, Prod.mk.injEq, _root_.and_true] at harg
  rcases harg with ⟨rfl, rfl⟩
  dsimp only [fr]; rw [hstart]
  rw [hret] at hlive
  have hrl0 : func.locals.get func.ret = some .Bool := by rw [hret]; exact hf0
  std_val_hb hwide hlive hwf_src Hp1 hno_src at hbb0, hf1
  std_sl_hl hlive pt2 idt2 hprov_t2 Htok_t2 Hun_t2 at t2 with hbb0, hft2, hsz_thin
  std_sl_hl hlive pt3 idt3 hprov_t3 Htok_t3 Hun_t3 at t3 with hbb0, hft3, hsz_src
  std_load_un_hb hwide hlive Hun_t3 Hp1 Hpt3 with hbb0, hft3, hf1, hwf_src, hno_src
  iapply (std_live_wp_assign_transmute_rawPtr_uninit hwide)
  { exact hbb0 }; { rfl }; { rfl }; { exact hft2 }; { exact hlive.get (by live_mem) }
  { exact hft3 }; { exact hlive.get (by live_mem) }; { exact hwf_thin }; { exact hwf_src }
  { exact hsrc_mk }; { exact hsrc_safe }; { rfl }; { rfl }; { intro tn; simp }; { simp }; { exact hinb }
  inext; isplitl [Hun_t2]; { iexact Hun_t2 }; isplitl [Hpt3]; { iexact Hpt3 }; iintro Hpt2 Hpt3
  std_sd_hb hlive Htok_t3 Hpt3 at t3 with hbb0, hft3
  iapply (live_wp_storageLive_fresh (loc := t4))
  { exact hbb0 }; { rfl }; { rfl }; { exact hft4 }; { exact hlay_tup }
  { exact hlive.get_none (by repeat first | exact std_hasLocal_nil _ | apply std_hasLocal_cons_ne (by assumption)) }
  { exact hsz_tup }
  inext; iintro %idt4 %addr4 %⟨hgt_t4, hal_t4, hinb_t4⟩ Htok_t4 Hun_t4
  let pt4 : ThinPointer (BasicProvenance Unit) := { addr := addr4, provenance := some (idt4, ()) }
  have hprov_t4 : pt4.provenance = some (idt4, ()) := rfl
  have hlive := (hlive.insert_fresh (loc := t4) pt4 ht4_ge
    (by repeat first | exact std_hasLocal_nil _ | apply std_hasLocal_cons_ne (by assumption))).2
  try dsimp only
  std_sl_hl hlive pt5 idt5 hprov_t5 Htok_t5 Hun_t5 at t5 with hbb0, hft5, hsz_thin
  std_load_un_hb hwide hlive Hun_t5 Hpt2 Hpt5 with hbb0, hft5, hft2, hwf_thin, hno_thin
  iapply (std_live_wp_assign_tuple1_uninit hwide (tup_ty := stdPtrTup1Ty) (f_ty := stdThinRawTy) (v := Value.Ptr (thin_ptr.widen none)))
  { exact hbb0 }; { rfl }; { rfl }; { exact hft4 }; { exact hlive.get (by live_mem) }
  { exact hft5 }; { exact hlive.get (by live_mem) }; { exact hwf_tup }; { exact hwf_thin }; { exact hno_thin }
  { iintro _
    have hval_tup : (emp : IProp GF) ⊢ val_valid T env (.Tuple [Value.Ptr (thin_ptr.widen none)]) stdPtrTup1Ty := by
      iintro _; unfold val_valid tuple_fields_valid
      isplitr; · (ipureintro; rfl)
      isplitr
      · unfold val_valid ptr_valid; isplitr; · (ipureintro; exact hinb)
        isplitr; · (ipureintro; exact trivial)
        dsimp only [PtrType.safePointee]; itrivial
      unfold tuple_fields_valid; itrivial
    iapply hval_tup; itrivial }
  inext; isplitl [Hun_t4]; { iexact Hun_t4 }; isplitl [Hpt5]; { iexact Hpt5 }; iintro Hpt4 Hpt5
  std_sd_hb hlive Htok_t5 Hpt5 at t5 with hbb0, hft5
  iapply (std_live_wp_call_1_field0_tuple1 hwide hptrSize hptrAlign env TermPost tid _ (callers ++ [caller_fr]) _ up _
    rtName stdFnPtrTy func.calling_convention t4 (ln 0) b3 ub0 rtFn rtPtr pt4 ret_ptr idt4 .Bool stdThinRawTy (Value.Ptr (thin_ptr.widen none))
    (fun args => iprop(⌜args = [(.Ptr (thin_ptr.widen none), stdThinRawTy)] ∧
      SpecInt.inBounds thin_ptr.addr .Unsigned (Target.ptrSize T) = true⌝))
    (fun rv => iprop(⌜rv = .Bool (decide (thin_ptr.addr = 0))⌝)))
  { exact hbb0 }; { rfl }; { rfl }; { exact hft4 }; { exact hlive.get (by live_mem) }; { exact hprov_t4 }
  { exact hwf_tup }; { exact hwf_thin }; { exact hptrAlign ▸ hal_t4 }
  { exact specInt_inBounds_unsigned_le (Int.le_of_lt hgt_t4) (Int.le_add_of_nonneg_right (by decide)) hinb_t4 }
  { exact hf0 }; { exact hlive.get (by live_mem) }
  { exact hrt_ptr }; { exact hrt_from }; { exact hrt_wf }; { exact hrt_vsz }; { exact hrt_conv }; { exact hrt_ret }
  { exact std_abi_self_bool }; { exact hrt_args }; { exact hrt_a1 }; { exact std_abi_self_rawPtr .None (Or.inl rfl) }
  inext; isplitl [Hun0]; { iexact Hun0 }; isplitl [Htok_t4]; { iexact Htok_t4 }; isplitl [Hpt4]; { iexact Hpt4 }
  isplitr; { ipureintro; exact ⟨rfl, hinb⟩ }; isplitr; { iexact Hrt }
  iintro %rv %hrv #Hv0 Hp0 Htok_t4 Hun_t4; subst hrv
  dsimp only [StackFrame.jumpToBlock]
  std_val_hb hwide hlive hwf_b Hp0 hno_b at hbb3, hf0
  std_goto_hb hbb3
  std_sd_un_hb hlive Htok_t4 Hun_t4 at t4 with hbb1, hft4
  std_sd_hb hlive Htok_t2 Hpt2 at t2 with hbb1, hft2
  std_ret1_hb hwide hlive Htok0 Hp0 Htok1 Hp1 Hdst Hcont with hbb1, hret, hrl0, hlay_b, hwf_b, hno_b,
    id1, (Value.Ptr (thin_ptr.widen none)), (.Ptr src_ptr_ty), hf1, hlay_src, hprov1
  ipureintro; rfl

/-- `core::ptr::mut_ptr::is_null` calling `mut_ptr::cast_const` then `const_ptr::is_null` (7 BBs). -/
theorem std_live_fn_spec_mutPtrIsNull {T : Type} [Target T] (hwide : Target.WidePtrWf T)
    {hlc : HasLC} {GF : BundledGFunctors} [InvGS_gen hlc GF] [BasicMemGS T GF]
    [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF]
    (env : GlobalEnv (BasicMem T)) (TermPost : TerminationInfo → IProp GF)
    (func castConstFn isNullFn : Function) (castConstName isNullName : FnName)
    (t2 t3 : LocalName) (b0 b1 b3 b5 b6 : BbName) (ub0 ub1 : Option BbName)
    (src_ptr_ty dst_ptr_ty cal_cast_arg cal_is_arg : PtrType)
    (castConstPtr isNullPtr thin_ptr : ThinPointer (BasicProvenance Unit))
    (hsrc_mk : src_ptr_ty.metaKind = .None) (hsrc_safe : src_ptr_ty.safePointee = none)
    (hdst_mk : dst_ptr_ty.metaKind = .None) (hdst_safe : dst_ptr_ty.safePointee = none)
    (hwf_fn : Function.Wf T func env.prog) (hstart : func.start = b0)
    (hargs : func.args = [ln 1]) (hret : func.ret = ln 0)
    (ht2_ge : compare (ln 2) t2 ≠ .gt) (ht3_ge : compare (ln 2) t3 ≠ .gt)
    (hne02 : ln 0 ≠ t2) (hne12 : ln 1 ≠ t2)
    (hne03 : ln 0 ≠ t3) (hne13 : ln 1 ≠ t3) (hne23 : t2 ≠ t3)
    (hf0 : func.locals.get (ln 0) = some .Bool)
    (hf1 : func.locals.get (ln 1) = some (.Ptr src_ptr_ty))
    (hft2 : func.locals.get t2 = some (.Ptr dst_ptr_ty))
    (hft3 : func.locals.get t3 = some (.Ptr src_ptr_ty))
    (hbb0 : func.blocks.get b0 = some ⟨
      [.Validate (.Local (ln 1)) true, .StorageLive t2, .StorageLive t3,
       .Assign (.Local t3) (.Load (.Local (ln 1)))],
      .Call (.Constant (.FnPointer castConstName) stdFnPtrTy) func.calling_convention
        [.InPlace (.Local t3)] (.Local t2) (some b5) ub0, .Regular⟩)
    (hbb5 : func.blocks.get b5 = some ⟨[], .Goto b1, .Regular⟩)
    (hbb1 : func.blocks.get b1 = some ⟨[.StorageDead t3],
      .Call (.Constant (.FnPointer isNullName) stdFnPtrTy) func.calling_convention
        [.InPlace (.Local t2)] (.Local (ln 0)) (some b6) ub1, .Regular⟩)
    (hbb6 : func.blocks.get b6 = some ⟨[.Validate (.Local (ln 0)) false], .Goto b3, .Regular⟩)
    (hbb3 : func.blocks.get b3 = some ⟨[.StorageDead t2], .Return, .Regular⟩)
    (hcc_ptr : env.fn_ptrs.get castConstName = some castConstPtr)
    (hcc_from : (env.fnFromPtr (.Ptr (castConstPtr.widen none))).run = .ret (.ok castConstFn))
    (hcc_wf : Function.Wf T castConstFn env.prog) (hcc_vsz : castConstFn.localsValidSize T = true)
    (hcc_conv : func.calling_convention = castConstFn.calling_convention)
    (hcc_ret : castConstFn.locals.get castConstFn.ret = some (.Ptr dst_ptr_ty))
    (hcc_args : castConstFn.args = [ln 1]) (hcc_a1 : castConstFn.locals.get (ln 1) = some (.Ptr cal_cast_arg))
    (hcc_compat : checkAbiCompatibility (.Ptr src_ptr_ty) (.Ptr cal_cast_arg) = .ret true)
    (hin_ptr : env.fn_ptrs.get isNullName = some isNullPtr)
    (hin_from : (env.fnFromPtr (.Ptr (isNullPtr.widen none))).run = .ret (.ok isNullFn))
    (hin_wf : Function.Wf T isNullFn env.prog) (hin_vsz : isNullFn.localsValidSize T = true)
    (hin_conv : func.calling_convention = isNullFn.calling_convention)
    (hin_ret : isNullFn.locals.get isNullFn.ret = some .Bool)
    (hin_args : isNullFn.args = [ln 1]) (hin_a1 : isNullFn.locals.get (ln 1) = some (.Ptr cal_is_arg))
    (hin_compat : checkAbiCompatibility (.Ptr dst_ptr_ty) (.Ptr cal_is_arg) = .ret true) :
    live_fn_spec env TermPost castConstFn
        (fun args => iprop(⌜args = [(.Ptr (thin_ptr.widen none), .Ptr src_ptr_ty)] ∧
          SpecInt.inBounds thin_ptr.addr .Unsigned (Target.ptrSize T) = true⌝))
        (fun rv => iprop(⌜rv = .Ptr (thin_ptr.widen none)⌝)) ∗
      live_fn_spec env TermPost isNullFn
        (fun args => iprop(⌜args = [(.Ptr (thin_ptr.widen none), .Ptr dst_ptr_ty)] ∧
          SpecInt.inBounds thin_ptr.addr .Unsigned (Target.ptrSize T) = true⌝))
        (fun rv => iprop(⌜rv = .Bool (decide (thin_ptr.addr = 0))⌝)) ⊢
      live_fn_spec env TermPost func
        (fun args => iprop(⌜args = [(.Ptr (thin_ptr.widen none), .Ptr src_ptr_ty)] ∧
          SpecInt.inBounds thin_ptr.addr .Unsigned (Target.ptrSize T) = true⌝))
        (fun rv => iprop(⌜rv = .Bool (decide (thin_ptr.addr = 0))⌝)) := by
  have hwf_b : Ty.Wf T env.prog .Bool := (Function.wf_locals_get hwf_fn hf0).1
  have hwf_src : (Ty.Ptr src_ptr_ty).Wf T env.prog := (Function.wf_locals_get hwf_fn hf1).1
  have hwf_dst : (Ty.Ptr dst_ptr_ty).Wf T env.prog := (Function.wf_locals_get hwf_fn hft2).1
  have hno_src : (Ty.Ptr src_ptr_ty).hasNoSafePtrs = true := by simp only [Ty.hasNoSafePtrs, hsrc_safe]; rfl
  have hno_dst : (Ty.Ptr dst_ptr_ty).hasNoSafePtrs = true := by simp only [Ty.hasNoSafePtrs, hdst_safe]; rfl
  have hno_b : Ty.Bool.hasNoSafePtrs = true := by simp [Ty.hasNoSafePtrs]
  have hlay_b : Ty.layout? T .Bool = some (.Sized (Size.fromBytesConst 1) Align.ONE) := rfl
  have hlay_src : (Ty.Ptr src_ptr_ty).layout? T = some (.Sized (Target.ptrSize T) (Target.ptrAlign T)) := by
    unfold Ty.layout?; rw [hsrc_mk]; rfl
  have hlay_dst : (Ty.Ptr dst_ptr_ty).layout? T = some (.Sized (Target.ptrSize T) (Target.ptrAlign T)) := by
    unfold Ty.layout?; rw [hdst_mk]; rfl
  have hsz_src := ty_wf_layout_sized_validSize T env.prog (.Ptr src_ptr_ty) _ _ hwf_src hlay_src
  have hsz_dst := ty_wf_layout_sized_validSize T env.prog (.Ptr dst_ptr_ty) _ _ hwf_dst hlay_dst
  have hcompat_dd : checkAbiCompatibility (.Ptr dst_ptr_ty) (.Ptr dst_ptr_ty) = .ret true := by
    rw [checkAbiCompatibility.eq_def]; dsimp only; rw [hdst_mk]; rfl
  apply std_live_fn_spec_ctx_intro
  refine std_enter_fn_1 env TermPost func (ln 2) (ln 1) .Bool (.Ptr src_ptr_ty) _ _ _ _ _ _
    hargs (by rw [hret]; exact hf0) hf1 (by rw [hret]; decide) (by decide) (by rw [hret]; decide)
    hlay_b hlay_src ?_
  intro tid callers caller_fr nb ub caller_ret_ptr up fr_locals ret_ptr p1 id0 id1 v1 ty1
    fr hlive hprov0 hprov1 _ _ _ _
  iintro ⟨⟨⟨#Hcc, #Hin⟩, %hpre⟩, Htok0, Hun0, Htok1, Hp1, Hdst, Hcont⟩
  rcases hpre with ⟨harg, hinb⟩
  simp only [List.cons.injEq, Prod.mk.injEq, _root_.and_true] at harg
  rcases harg with ⟨rfl, rfl⟩
  dsimp only [fr]; rw [hstart]
  rw [hret] at hlive
  have hrl0 : func.locals.get func.ret = some .Bool := by rw [hret]; exact hf0
  std_val_hb hwide hlive hwf_src Hp1 hno_src at hbb0, hf1
  std_sl_hl hlive pt2 idt2 hprov_t2 Htok_t2 Hun_t2 at t2 with hbb0, hft2, hsz_dst
  std_sl_hl hlive pt3 idt3 hprov_t3 Htok_t3 Hun_t3 at t3 with hbb0, hft3, hsz_src
  std_load_un_hb hwide hlive Hun_t3 Hp1 Hpt3 with hbb0, hft3, hf1, hwf_src, hno_src
  iapply (std_live_wp_call_1 hwide env TermPost tid _ (callers ++ [caller_fr]) _ up _ castConstName stdFnPtrTy
    func.calling_convention t3 t2 b5 ub0 castConstFn castConstPtr pt3 pt2 (.Ptr src_ptr_ty) (.Ptr cal_cast_arg) (.Ptr dst_ptr_ty) (ln 1) _
    (fun args => iprop(⌜args = [(.Ptr (thin_ptr.widen none), .Ptr src_ptr_ty)] ∧
      SpecInt.inBounds thin_ptr.addr .Unsigned (Target.ptrSize T) = true⌝))
    (fun rv => iprop(⌜rv = .Ptr (thin_ptr.widen none)⌝)))
  { exact hbb0 }; { rfl }; { rfl }; { exact hft3 }; { exact hlive.get (by live_mem) }; { exact hwf_src }; { exact hno_src }
  { exact hft2 }; { exact hlive.get (by live_mem) }
  { exact hcc_ptr }; { exact hcc_from }; { exact hcc_wf }; { exact hcc_vsz }; { exact hcc_conv }; { exact hcc_ret }
  { exact hcompat_dd }; { exact hcc_args }; { exact hcc_a1 }; { exact hcc_compat }
  inext; isplitl [Hun_t2]; { iexact Hun_t2 }; isplitl [Hpt3]; { iexact Hpt3 }
  isplitr; { ipureintro; exact ⟨rfl, hinb⟩ }; isplitr; { iexact Hcc }
  iintro %rv2 %hrv2 #Hvt2 Hpt2 Hpt3_un; subst hrv2
  dsimp only [StackFrame.jumpToBlock]
  std_goto_hb hbb5
  std_sd_un_hb hlive Htok_t3 Hpt3_un at t3 with hbb1, hft3
  iapply (std_live_wp_call_1 hwide env TermPost tid _ (callers ++ [caller_fr]) _ up _ isNullName stdFnPtrTy
    func.calling_convention t2 (ln 0) b6 ub1 isNullFn isNullPtr pt2 ret_ptr (.Ptr dst_ptr_ty) (.Ptr cal_is_arg) .Bool (ln 1) _
    (fun args => iprop(⌜args = [(.Ptr (thin_ptr.widen none), .Ptr dst_ptr_ty)] ∧
      SpecInt.inBounds thin_ptr.addr .Unsigned (Target.ptrSize T) = true⌝))
    (fun rv => iprop(⌜rv = .Bool (decide (thin_ptr.addr = 0))⌝)))
  { exact hbb1 }; { rfl }; { rfl }; { exact hft2 }; { exact hlive.get (by live_mem) }; { exact hwf_dst }; { exact hno_dst }
  { exact hf0 }; { exact hlive.get (by live_mem) }
  { exact hin_ptr }; { exact hin_from }; { exact hin_wf }; { exact hin_vsz }; { exact hin_conv }; { exact hin_ret }
  { exact std_abi_self_bool }; { exact hin_args }; { exact hin_a1 }; { exact hin_compat }
  inext; isplitl [Hun0]; { iexact Hun0 }; isplitl [Hpt2]; { iexact Hpt2 }
  isplitr; { ipureintro; exact ⟨rfl, hinb⟩ }; isplitr; { iexact Hin }
  iintro %rv0 %hrv0 #Hv0 Hp0 Hpt2_un; subst hrv0
  dsimp only [StackFrame.jumpToBlock]
  std_val_hb hwide hlive hwf_b Hp0 hno_b at hbb6, hf0
  std_goto_hb hbb6
  std_sd_un_hb hlive Htok_t2 Hpt2_un at t2 with hbb3, hft2
  std_ret1_hb hwide hlive Htok0 Hp0 Htok1 Hp1 Hdst Hcont with hbb3, hret, hrl0, hlay_b, hwf_b, hno_b,
    id1, (Value.Ptr (thin_ptr.widen none)), (.Ptr src_ptr_ty), hf1, hlay_src, hprov1
  ipureintro; rfl

/-- `core::ptr::non_null::NonNull::new_unchecked` (handles both `.None` and `.ElementCount`). -/
theorem std_live_fn_spec_nonNullNewUnchecked {T : Type} [Target T] (hwide : Target.WidePtrWf T)
    {hlc : HasLC} {GF : BundledGFunctors} [InvGS_gen hlc GF] [BasicMemGS T GF]
    [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF]
    (env : GlobalEnv (BasicMem T)) (TermPost : TerminationInfo → IProp GF)
    (func chkUbFn : Function) (chkUbName : FnName) (t2 t6 : LocalName)
    (b0 b1 b3 b4 b7 b8 : BbName) (ub0 : Option BbName) (mk : PointerMetaKind)
    (chkUbPtr thin_ptr : ThinPointer (BasicProvenance Unit)) (ptrMeta : Option (PointerMeta (BasicProvenance Unit)))
    (hmk : mk = .None ∨ mk = .ElementCount)
    (hmeta : match mk with
      | .None => ptrMeta = none
      | .ElementCount => ∃ c, ptrMeta = some (.ElementCount c) ∧ (IntType.usizeTy T).canRepresent c = true
      | .VTablePointer _ => False)
    (hwf_fn : Function.Wf T func env.prog) (hstart : func.start = b0)
    (hargs : func.args = [ln 1]) (hret : func.ret = ln 0)
    (ht2_ge : compare (ln 2) t2 ≠ .gt) (ht6_ge : compare (ln 2) t6 ≠ .gt)
    (hne0t2 : ln 0 ≠ t2) (hne1t2 : ln 1 ≠ t2)
    (hne0t6 : ln 0 ≠ t6) (hne1t6 : ln 1 ≠ t6)
    (hf0 : func.locals.get (ln 0) = some (.PatternedPrim (.Ptr (.Raw mk)) .PatternedPtrNonNull))
    (hf1 : func.locals.get (ln 1) = some (.Ptr (.Raw mk)))
    (hft2 : func.locals.get t2 = some .Bool)
    (hft6 : func.locals.get t6 = some (.Ptr (.Raw mk)))
    (hbb0 : func.blocks.get b0 = some ⟨[.Validate (.Local (ln 1)) true, .StorageLive t2],
      .Call (.Constant (.FnPointer chkUbName) stdFnPtrTy) func.calling_convention [] (.Local t2) (some b8) ub0, .Regular⟩)
    (hbb8 : func.blocks.get b8 = some ⟨[.Validate (.Local t2) false], .Goto b1, .Regular⟩)
    (hbb1 : func.blocks.get b1 = some ⟨[],
      .Switch (.UnOp (.Cast (.Transmute (.Int u8IntTy))) (.Load (.Local t2))) ⟨[(0, b4)]⟩ b3, .Regular⟩)
    (hbb4 : func.blocks.get b4 = some ⟨[], .Goto b7, .Regular⟩)
    (hbb7 : func.blocks.get b7 = some ⟨[.StorageDead t2, .StorageLive t6,
      .Assign (.Local t6) (.Load (.Local (ln 1))),
      .Assign (.Local (ln 0)) (.UnOp (.Cast (.Transmute (.PatternedPrim (.Ptr (.Raw mk)) .PatternedPtrNonNull))) (.Load (.Local t6))),
      .StorageDead t6], .Return, .Regular⟩)
    (hchk_ptr : env.fn_ptrs.get chkUbName = some chkUbPtr)
    (hchk_from : (env.fnFromPtr (.Ptr (chkUbPtr.widen none))).run = .ret (.ok chkUbFn))
    (hchk_wf : Function.Wf T chkUbFn env.prog) (hchk_vsz : chkUbFn.localsValidSize T = true)
    (hchk_conv : func.calling_convention = chkUbFn.calling_convention)
    (hchk_ret : chkUbFn.locals.get chkUbFn.ret = some .Bool) (hchk_args : chkUbFn.args = []) :
    live_fn_spec env TermPost chkUbFn (fun args => iprop(⌜args = []⌝)) (fun rv => iprop(⌜rv = .Bool false⌝)) ⊢
      live_fn_spec env TermPost func
        (fun args => iprop(⌜args = [(.Ptr (thin_ptr.widen ptrMeta), .Ptr (.Raw mk))] ∧
          SpecInt.inBounds thin_ptr.addr .Unsigned (Target.ptrSize T) = true ∧ thin_ptr.addr ≠ 0⌝))
        (fun rv => iprop(⌜rv = .Ptr (thin_ptr.widen ptrMeta)⌝)) := by
  let nnTy : Ty := .PatternedPrim (.Ptr (.Raw mk)) .PatternedPtrNonNull
  have hwf_raw : (Ty.Ptr (.Raw mk)).Wf T env.prog := (Function.wf_locals_get hwf_fn hf1).1
  have hwf_nn : nnTy.Wf T env.prog := (Function.wf_locals_get hwf_fn hf0).1
  have hwf_b : Ty.Wf T env.prog .Bool := (Function.wf_locals_get hwf_fn hft2).1
  have hno_raw : (Ty.Ptr (.Raw mk)).hasNoSafePtrs = true := by simp [Ty.hasNoSafePtrs, PtrType.safePointee]
  have hno_nn : nnTy.hasNoSafePtrs = true := by simp [nnTy, Ty.hasNoSafePtrs, PtrType.safePointee]
  have hno_b : Ty.Bool.hasNoSafePtrs = true := by simp [Ty.hasNoSafePtrs]
  obtain ⟨rsz, ral, hlay_raw, hlay_nn⟩ : ∃ rsz ral,
      (Ty.Ptr (.Raw mk)).layout? T = some (.Sized rsz ral) ∧ nnTy.layout? T = some (.Sized rsz ral) := by
    rcases hmk with rfl | rfl
    { exact ⟨Target.ptrSize T, Target.ptrAlign T, std_rawPtr_layout?_none T, rfl⟩ }
    { exact ⟨(Target.ptrSize T).mulNat 2, Target.ptrAlign T, std_rawPtr_layout?_elem T, rfl⟩ }
  have hsz_raw := ty_wf_layout_sized_validSize T env.prog (.Ptr (.Raw mk)) rsz ral hwf_raw hlay_raw
  have hlay_b : Ty.layout? T .Bool = some (.Sized (Size.fromBytesConst 1) Align.ONE) := rfl
  have hsz_b := ty_wf_layout_sized_validSize T env.prog .Bool _ _ hwf_b hlay_b
  apply std_live_fn_spec_ctx_intro
  refine std_enter_fn_1 env TermPost func (ln 2) (ln 1) nnTy (.Ptr (.Raw mk)) rsz rsz ral ral _ _
    hargs (by rw [hret]; exact hf0) hf1 (by rw [hret]; decide) (by decide) (by rw [hret]; decide)
    hlay_nn hlay_raw ?_
  intro tid callers caller_fr nb ub caller_ret_ptr up fr_locals ret_ptr p1 id0 id1 v1 ty1
    fr hlive hprov0 hprov1 _ _ _ _
  iintro ⟨⟨#Hchk, %hpre⟩, Htok0, Hun0, Htok1, Hp1, Hdst, Hcont⟩
  rcases hpre with ⟨harg, hinb, hnz⟩
  simp only [List.cons.injEq, Prod.mk.injEq, _root_.and_true] at harg
  rcases harg with ⟨rfl, rfl⟩
  dsimp only [fr]; rw [hstart]
  rw [hret] at hlive
  have hrl0 : func.locals.get func.ret = some nnTy := by rw [hret]; exact hf0
  std_val_hb hwide hlive hwf_raw Hp1 hno_raw at hbb0, hf1
  std_sl_hl hlive pt2 idt2 hprov_t2 Htok_t2 Hun_t2 at t2 with hbb0, hft2, hsz_b
  iapply (std_live_wp_call_0 hwide env TermPost tid _ (callers ++ [caller_fr]) _ up _ chkUbName stdFnPtrTy
    func.calling_convention t2 b8 ub0 chkUbFn chkUbPtr pt2 .Bool
    (fun args => iprop(⌜args = []⌝)) (fun rv => iprop(⌜rv = .Bool false⌝)))
  { exact hbb0 }; { rfl }; { rfl }; { exact hft2 }; { exact hlive.get (by live_mem) }
  { exact hchk_ptr }; { exact hchk_from }; { exact hchk_wf }; { exact hchk_vsz }; { exact hchk_conv }; { exact hchk_ret }
  { exact std_abi_self_bool }; { exact hchk_args }; { iintro _; ipureintro; rfl }
  inext; isplitl [Hun_t2]; { iexact Hun_t2 }; isplitr; { iexact Hchk }
  iintro %rv %hrv #Hvt2 Hpt2; subst hrv
  dsimp only [StackFrame.jumpToBlock]
  std_val_hb hwide hlive hwf_b Hpt2 hno_b at hbb8, hft2
  std_goto_hb hbb8
  iapply (std_live_wp_switch_bool_transmute (R := iprop(emp)))
  { exact hbb1 }; { rfl }; { rfl }; { exact hft2 }; { exact hlive.get (by live_mem) }; { exact hwf_b }
  inext; isplitl [Hpt2]; { iexact Hpt2 }; isplitl []; { iempintro }
  iintro Hpt2 _; dsimp only [StackFrame.jumpToBlock]
  rw [show ((({ entries := [(0, b4)] } : SpecMap Int BbName).get (if false = true then 1 else 0)).getD b3) = b4 by
    simp [SpecMap.get, List.find?, compare, compareOfLessAndEq]]
  std_goto_hb hbb4
  std_sd_hb hlive Htok_t2 Hpt2 at t2 with hbb7, hft2
  std_sl_hl hlive pt6 idt6 hprov_t6 Htok_t6 Hun_t6 at t6 with hbb7, hft6, hsz_raw
  std_load_un_hb hwide hlive Hun_t6 Hp1 Hpt6 with hbb7, hft6, hf1, hwf_raw, hno_raw
  rcases hmk with rfl | rfl
  · dsimp only at hmeta; subst hmeta
    iapply (std_live_wp_assign_transmute_rawPtr_to_nonNull_uninit hwide)
    { exact hbb7 }; { rfl }; { rfl }; { exact hf0 }; { exact hlive.get (by live_mem) }
    { exact hft6 }; { exact hlive.get (by live_mem) }; { exact hwf_nn }; { exact hwf_raw }
    { rfl }; { rfl }; { exact hinb }; { exact hnz }
    inext; isplitl [Hun0]; { iexact Hun0 }; isplitl [Hpt6]; { iexact Hpt6 }; iintro Hp0 Hpt6
    std_sd_hb hlive Htok_t6 Hpt6 at t6 with hbb7, hft6
    std_ret1_hb hwide hlive Htok0 Hp0 Htok1 Hp1 Hdst Hcont with hbb7, hret, hrl0, hlay_nn, hwf_nn, hno_nn,
      id1, (Value.Ptr (thin_ptr.widen none)), (.Ptr (.Raw .None)), hf1, hlay_raw, hprov1
    ipureintro; rfl
  · rcases hmeta with ⟨cnt, rfl, hcnt⟩
    let v_sl : MrValue := .Ptr (thin_ptr.widen (some (.ElementCount cnt)))
    have hvv : ValueValid T env.prog v_sl (.Ptr (.Raw .ElementCount)) := by
      unfold ValueValid; exact ⟨hinb, hcnt, trivial⟩
    obtain ⟨bs, henc⟩ := ty_encode_exists T hwide env.prog (.Ptr (.Raw .ElementCount)) v_sl hwf_raw hvv
    have hdec' := Ty.decode_encode_roundtrip_ret env.prog (.Ptr (.Raw .ElementCount)) v_sl bs hwf_raw hvv (by rw [henc]; rfl)
    have hmul2 : (Target.ptrSize T).mulM 2 = .ret ((Target.ptrSize T).mulNat 2) := by
      unfold Size.mulM Size.fromBytes
      have hnn' : ¬ ((Target.ptrSize T).bytes * 2 < 0) := Int.not_lt.mpr (Int.mul_nonneg (Int.natCast_nonneg _) (by omega))
      simp only [hnn', ↓reduceIte, Option.unwrapM, Pure.pure]; congr 1
    have hlay_el : (Ty.Ptr (.Raw .ElementCount)).layout T = .ret (.Sized ((Target.ptrSize T).mulNat 2) (Target.ptrAlign T)) := by
      unfold Ty.layout; rw [ite_eq_right (by intro h; cases h)]; change Specr.ITree.bind ((Target.ptrSize T).mulM 2) _ = _; rw [hmul2]; rfl
    have hdec_nn : OptionT.run (Ty.decode T nnTy bs) = .ret (some v_sl) := by
      unfold OptionT.run at hdec'
      unfold nnTy OptionT.run Ty.decode
      change Specr.ITree.bind (Ty.decode T (.Ptr (.Raw .ElementCount)) bs) _ = _
      rw [hdec']; dsimp only [Bind.bind, OptionT.bind, Specr.ITree.bind, v_sl, ThinPointer.widen]
      rw [beq_false_of_ne hnz]; rfl
    iapply (std_live_wp_assign_transmute_local_core hwide env TermPost tid _ (callers ++ [caller_fr]) _ up _
      (ln 0) t6 (.Ptr (.Raw .ElementCount)) nnTy ret_ptr pt6 (.own 1) v_sl v_sl
      (Target.ptrAlign T) (Target.ptrAlign T) ((Target.ptrSize T).mulNat 2) bs)
    { exact hbb7 }; { rfl }; { rfl }; { exact hf0 }; { exact hlive.get (by live_mem) }
    { exact hft6 }; { exact hlive.get (by live_mem) }; { exact hwf_nn }; { exact hwf_raw }
    { exact hno_raw }; { exact hno_nn }; { exact hlay_el }; { unfold nnTy Ty.layout; exact hlay_el }
    { exact henc }; { exact hdec_nn }
    { iintro _; unfold nnTy val_valid; dsimp only; isplitr
      { unfold val_valid ptr_valid; isplitr; { ipureintro; exact hinb }
        isplitr; { ipureintro; exact hcnt }; dsimp only [PtrType.safePointee]; iempintro }
      ipureintro; exact hnz }
    inext; isplitl [Hun0]; { iexact Hun0 }; isplitl [Hpt6]; { iexact Hpt6 }; iintro Hp0 Hpt6
    std_sd_hb hlive Htok_t6 Hpt6 at t6 with hbb7, hft6
    std_ret1_hb hwide hlive Htok0 Hp0 Htok1 Hp1 Hdst Hcont with hbb7, hret, hrl0, hlay_nn, hwf_nn, hno_nn,
      id1, v_sl, (.Ptr (.Raw .ElementCount)), hf1, hlay_raw, hprov1
    ipureintro; rfl

/-- `core::ptr::non_null::NonNull::new` (non-null path returning `Some(NonNull)`, 12-BB CFG). -/
theorem std_live_fn_spec_nonNullNew {T : Type} [Target T] (hwide : Target.WidePtrWf T)
    {hlc : HasLC} {GF : BundledGFunctors} [InvGS_gen hlc GF] [BasicMemGS T GF]
    [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF]
    (env : GlobalEnv (BasicMem T)) (TermPost : TerminationInfo → IProp GF)
    (func isNullFn newUnchkFn : Function) (isNullName newUnchkName : FnName)
    (t1 t2 t3 t4 : LocalName) (b0 b1 b3 b5 b7 b9 b10 b11 : BbName) (ub0 ub2 : Option BbName)
    (cases : SpecMap Int BbName) (fallback : BbName)
    (arg_ptr_ty cal_arg_ty : PtrType) (tup_ty : Ty)
    (isNullPtr newUnchkPtr thin_ptr : ThinPointer (BasicProvenance Unit))
    (harg_mk : arg_ptr_ty.metaKind = .None) (harg_safe : arg_ptr_ty.safePointee = none)
    (hcompat_arg : checkAbiCompatibility (.Ptr arg_ptr_ty) (.Ptr cal_arg_ty) = .ret true)
    (hcompat_nu : checkAbiCompatibility (.Ptr arg_ptr_ty) stdThinRawTy = .ret true)
    (htgt : (cases.get 0).getD fallback = b5)
    (hwf_fn : Function.Wf T func env.prog) (hstart : func.start = b0)
    (hargs : func.args = [ln 1]) (hret : func.ret = ln 0)
    (ht_ge : ∀ t ∈ [t1, t2, t3, t4], compare (ln 2) t ≠ .gt)
    (ht_nodup : [ln 0, ln 1, t1, t2, t3, t4].Nodup)
    (hf0 : func.locals.get (ln 0) = some stdOptionNonNullTy)
    (hf1 : func.locals.get (ln 1) = some (.Ptr arg_ptr_ty))
    (hft1 : func.locals.get t1 = some .Bool)
    (hft2 : func.locals.get t2 = some (.Ptr arg_ptr_ty))
    (hft3 : func.locals.get t3 = some stdNonNullThinTy)
    (hft4 : func.locals.get t4 = some (.Ptr arg_ptr_ty))
    (hbb0 : func.blocks.get b0 = some ⟨
      [.Validate (.Local (ln 1)) true, .StorageLive t1, .StorageLive t2,
       .Assign (.Local t2) (.Load (.Local (ln 1)))],
      .Call (.Constant (.FnPointer isNullName) stdFnPtrTy) func.calling_convention
        [.InPlace (.Local t2)] (.Local t1) (some b10) ub0, .Regular⟩)
    (hbb10 : func.blocks.get b10 = some ⟨[.Validate (.Local t1) false], .Goto b1, .Regular⟩)
    (hbb1 : func.blocks.get b1 = some ⟨[], .Goto b3, .Regular⟩)
    (hbb3 : func.blocks.get b3 = some ⟨[],
      .Switch (.UnOp (.Cast (.Transmute (.Int u8IntTy))) (.Load (.Local t1))) cases fallback, .Regular⟩)
    (hbb5 : func.blocks.get b5 = some ⟨
      [.StorageDead t2, .StorageLive t3, .StorageLive t4, .Assign (.Local t4) (.Load (.Local (ln 1)))],
      .Call (.Constant (.FnPointer newUnchkName) stdFnPtrTy) func.calling_convention
        [.InPlace (.Local t4)] (.Local t3) (some b11) ub2, .Regular⟩)
    (hbb11 : func.blocks.get b11 = some ⟨[.Validate (.Local t3) false], .Goto b7, .Regular⟩)
    (hbb7 : func.blocks.get b7 = some ⟨
      [.StorageDead t4,
       .Assign (.Local (ln 0)) (.Variant 1 (.Tuple [.Load (.Local t3)] tup_ty) stdOptionNonNullTy),
       .StorageDead t3], .Goto b9, .Regular⟩)
    (hbb9 : func.blocks.get b9 = some ⟨[.StorageDead t1], .Return, .Regular⟩)
    (his_ptr : env.fn_ptrs.get isNullName = some isNullPtr)
    (his_from : (env.fnFromPtr (.Ptr (isNullPtr.widen none))).run = .ret (.ok isNullFn))
    (his_wf : Function.Wf T isNullFn env.prog) (his_vsz : isNullFn.localsValidSize T = true)
    (his_conv : func.calling_convention = isNullFn.calling_convention)
    (his_ret : isNullFn.locals.get isNullFn.ret = some .Bool)
    (his_args : isNullFn.args = [ln 1]) (his_a1 : isNullFn.locals.get (ln 1) = some (.Ptr cal_arg_ty))
    (hnu_ptr : env.fn_ptrs.get newUnchkName = some newUnchkPtr)
    (hnu_from : (env.fnFromPtr (.Ptr (newUnchkPtr.widen none))).run = .ret (.ok newUnchkFn))
    (hnu_wf : Function.Wf T newUnchkFn env.prog) (hnu_vsz : newUnchkFn.localsValidSize T = true)
    (hnu_conv : func.calling_convention = newUnchkFn.calling_convention)
    (hnu_ret : newUnchkFn.locals.get newUnchkFn.ret = some stdNonNullThinTy)
    (hnu_args : newUnchkFn.args = [ln 1]) (hnu_a1 : newUnchkFn.locals.get (ln 1) = some stdThinRawTy) :
    (live_fn_spec env TermPost isNullFn
        (fun args => iprop(⌜args = [(.Ptr (thin_ptr.widen none), .Ptr arg_ptr_ty)] ∧
          SpecInt.inBounds thin_ptr.addr .Unsigned (Target.ptrSize T) = true⌝))
        (fun rv => iprop(⌜rv = .Bool false⌝)) ∗
      live_fn_spec env TermPost newUnchkFn
        (fun args => iprop(⌜args = [(.Ptr (thin_ptr.widen none), .Ptr arg_ptr_ty)] ∧
          SpecInt.inBounds thin_ptr.addr .Unsigned (Target.ptrSize T) = true ∧ thin_ptr.addr ≠ 0⌝))
        (fun rv => iprop(⌜rv = .Ptr (thin_ptr.widen none)⌝))) ⊢
      live_fn_spec env TermPost func
        (fun args => iprop(⌜args = [(.Ptr (thin_ptr.widen none), .Ptr arg_ptr_ty)] ∧
          SpecInt.inBounds thin_ptr.addr .Unsigned (Target.ptrSize T) = true ∧ thin_ptr.addr ≠ 0⌝))
        (fun rv => iprop(⌜rv = .Variant 1 (.Tuple [.Ptr (thin_ptr.widen none)])⌝)) := by
  have ht1_ge := ht_ge t1 (by simp); have ht2_ge := ht_ge t2 (by simp)
  have ht3_ge := ht_ge t3 (by simp); have ht4_ge := ht_ge t4 (by simp)
  have hne0t1 := std_nodup_get_ne ht_nodup 0 2; have hne1t1 := std_nodup_get_ne ht_nodup 1 2
  have hne0t2 := std_nodup_get_ne ht_nodup 0 3; have hne1t2 := std_nodup_get_ne ht_nodup 1 3; have hnet12 := std_nodup_get_ne ht_nodup 2 3
  have hne0t3 := std_nodup_get_ne ht_nodup 0 4; have hne1t3 := std_nodup_get_ne ht_nodup 1 4; have hnet13 := std_nodup_get_ne ht_nodup 2 4
  have hne0t4 := std_nodup_get_ne ht_nodup 0 5; have hne1t4 := std_nodup_get_ne ht_nodup 1 5; have hnet14 := std_nodup_get_ne ht_nodup 2 5; have hnet34 := std_nodup_get_ne ht_nodup 4 5
  have hwf_opt : stdOptionNonNullTy.Wf T env.prog := (Function.wf_locals_get hwf_fn hf0).1
  have hwf_arg : (Ty.Ptr arg_ptr_ty).Wf T env.prog := (Function.wf_locals_get hwf_fn hf1).1
  have hwf_b : Ty.Wf T env.prog .Bool := (Function.wf_locals_get hwf_fn hft1).1
  have hwf_nn : stdNonNullThinTy.Wf T env.prog := (Function.wf_locals_get hwf_fn hft3).1
  have hno_arg : (Ty.Ptr arg_ptr_ty).hasNoSafePtrs = true := by simp only [Ty.hasNoSafePtrs, harg_safe]; rfl
  have hno_nn : stdNonNullThinTy.hasNoSafePtrs = true := stdNonNullThinTy_hasNoSafePtrs
  have hno_b : Ty.Bool.hasNoSafePtrs = true := by simp [Ty.hasNoSafePtrs]
  have hlay_opt : stdOptionNonNullTy.layout? T = some (.Sized ⟨8⟩ ⟨3⟩) := stdOptionNonNullTy_layout? T
  have hlay_arg : (Ty.Ptr arg_ptr_ty).layout? T = some (.Sized (Target.ptrSize T) (Target.ptrAlign T)) := by
    unfold Ty.layout?; rw [harg_mk]; rfl
  have hlay_b : Ty.layout? T .Bool = some (.Sized (Size.fromBytesConst 1) Align.ONE) := rfl
  have hlay_nn : stdNonNullThinTy.layout? T = some (.Sized (Target.ptrSize T) (Target.ptrAlign T)) := rfl
  have hsz_arg := ty_wf_layout_sized_validSize T env.prog (.Ptr arg_ptr_ty) _ _ hwf_arg hlay_arg
  have hsz_b := ty_wf_layout_sized_validSize T env.prog .Bool _ _ hwf_b hlay_b
  have hsz_nn := ty_wf_layout_sized_validSize T env.prog stdNonNullThinTy _ _ hwf_nn hlay_nn
  apply std_live_fn_spec_ctx_intro
  refine std_enter_fn_1 env TermPost func (ln 2) (ln 1) stdOptionNonNullTy (.Ptr arg_ptr_ty) _ _ _ _ _ _
    hargs (by rw [hret]; exact hf0) hf1 (by rw [hret]; decide) (by decide) (by rw [hret]; decide)
    hlay_opt hlay_arg ?_
  intro tid callers caller_fr nb ub caller_ret_ptr up fr_locals ret_ptr p1 id0 id1 v1 ty1
    fr hlive hprov0 hprov1 _ _ _ _
  iintro ⟨⟨⟨#HisNull, #Hnu⟩, %hpre⟩, Htok0, Hun0, Htok1, Hp1, Hdst, Hcont⟩
  rcases hpre with ⟨harg, hinb, hnz⟩
  simp only [List.cons.injEq, Prod.mk.injEq, _root_.and_true] at harg
  rcases harg with ⟨rfl, rfl⟩
  dsimp only [fr]; rw [hstart]
  rw [hret] at hlive
  have hrl0 : func.locals.get func.ret = some stdOptionNonNullTy := by rw [hret]; exact hf0
  std_val_hb hwide hlive hwf_arg Hp1 hno_arg at hbb0, hf1
  std_sl_hl hlive pt1 idt1 hprov_t1 Htok_t1 Hun_t1 at t1 with hbb0, hft1, hsz_b
  std_sl_hl hlive pt2 idt2 hprov_t2 Htok_t2 Hun_t2 at t2 with hbb0, hft2, hsz_arg
  std_load_un_hb hwide hlive Hun_t2 Hp1 Hpt2 with hbb0, hft2, hf1, hwf_arg, hno_arg
  iapply (std_live_wp_call_1 hwide env TermPost tid _ (callers ++ [caller_fr]) _ up _ isNullName stdFnPtrTy
    func.calling_convention t2 t1 b10 ub0 isNullFn isNullPtr pt2 pt1 (.Ptr arg_ptr_ty) (.Ptr cal_arg_ty) .Bool (ln 1) _
    (fun args => iprop(⌜args = [(.Ptr (thin_ptr.widen none), .Ptr arg_ptr_ty)] ∧
      SpecInt.inBounds thin_ptr.addr .Unsigned (Target.ptrSize T) = true⌝))
    (fun rv => iprop(⌜rv = .Bool false⌝)))
  { exact hbb0 }; { rfl }; { rfl }; { exact hft2 }; { exact hlive.get (by live_mem) }; { exact hwf_arg }; { exact hno_arg }
  { exact hft1 }; { exact hlive.get (by live_mem) }
  { exact his_ptr }; { exact his_from }; { exact his_wf }; { exact his_vsz }; { exact his_conv }; { exact his_ret }
  { exact std_abi_self_bool }; { exact his_args }; { exact his_a1 }; { exact hcompat_arg }
  inext; isplitl [Hun_t1]; { iexact Hun_t1 }; isplitl [Hpt2]; { iexact Hpt2 }
  isplitr; { ipureintro; exact ⟨rfl, hinb⟩ }; isplitr; { iexact HisNull }
  iintro %rv1 %hrv1 #Hvt1 Hpt1 Hpt2_un; subst hrv1
  dsimp only [StackFrame.jumpToBlock]
  std_val_hb hwide hlive hwf_b Hpt1 hno_b at hbb10, hft1
  std_goto_hb hbb10
  std_goto_hb hbb1
  iapply (std_live_wp_switch_bool_transmute (R := iprop(emp)))
  { exact hbb3 }; { rfl }; { rfl }; { exact hft1 }; { exact hlive.get (by live_mem) }; { exact hwf_b }
  inext; isplitl [Hpt1]; { iexact Hpt1 }; isplitl []; { iempintro }
  iintro Hpt1 _; dsimp only [StackFrame.jumpToBlock]
  rw [show ((cases.get (if false = true then 1 else 0)).getD fallback) = b5 from htgt]
  std_sd_un_hb hlive Htok_t2 Hpt2_un at t2 with hbb5, hft2
  std_sl_hl hlive pt3 idt3 hprov_t3 Htok_t3 Hun_t3 at t3 with hbb5, hft3, hsz_nn
  std_sl_hl hlive pt4 idt4 hprov_t4 Htok_t4 Hun_t4 at t4 with hbb5, hft4, hsz_arg
  std_load_un_hb hwide hlive Hun_t4 Hp1 Hpt4 with hbb5, hft4, hf1, hwf_arg, hno_arg
  iapply (std_live_wp_call_1 hwide env TermPost tid _ (callers ++ [caller_fr]) _ up _ newUnchkName stdFnPtrTy
    func.calling_convention t4 t3 b11 ub2 newUnchkFn newUnchkPtr pt4 pt3 (.Ptr arg_ptr_ty) stdThinRawTy stdNonNullThinTy (ln 1) _
    (fun args => iprop(⌜args = [(.Ptr (thin_ptr.widen none), .Ptr arg_ptr_ty)] ∧
      SpecInt.inBounds thin_ptr.addr .Unsigned (Target.ptrSize T) = true ∧ thin_ptr.addr ≠ 0⌝))
    (fun rv => iprop(⌜rv = .Ptr (thin_ptr.widen none)⌝)))
  { exact hbb5 }; { rfl }; { rfl }; { exact hft4 }; { exact hlive.get (by live_mem) }; { exact hwf_arg }; { exact hno_arg }
  { exact hft3 }; { exact hlive.get (by live_mem) }
  { exact hnu_ptr }; { exact hnu_from }; { exact hnu_wf }; { exact hnu_vsz }; { exact hnu_conv }; { exact hnu_ret }
  { exact std_abi_self_nonNull .None (Or.inl rfl) }; { exact hnu_args }; { exact hnu_a1 }; { exact hcompat_nu }
  inext; isplitl [Hun_t3]; { iexact Hun_t3 }; isplitl [Hpt4]; { iexact Hpt4 }
  isplitr; { ipureintro; exact ⟨rfl, hinb, hnz⟩ }; isplitr; { iexact Hnu }
  iintro %rv3 %hrv3 #Hvt3 Hpt3 Hpt4_un; subst hrv3
  dsimp only [StackFrame.jumpToBlock]
  std_val_hb hwide hlive hwf_nn Hpt3 hno_nn at hbb11, hft3
  std_goto_hb hbb11
  std_sd_un_hb hlive Htok_t4 Hpt4_un at t4 with hbb7, hft4
  iapply (std_live_wp_assign_variant_tuple1_uninit hwide (tup_ty := tup_ty) (v := Value.Ptr (thin_ptr.widen none)))
  { exact hbb7 }; { rfl }; { rfl }; { exact hf0 }; { exact hlive.get (by live_mem) }
  { exact hft3 }; { exact hlive.get (by live_mem) }; { exact hwf_opt }; { exact hwf_nn }; { exact hno_nn }
  { iintro _; iapply (stdOptionNonNullTy_some_val_valid env thin_ptr hinb hnz); iempintro }
  inext; isplitl [Hun0]; { iexact Hun0 }; isplitl [Hpt3]; { iexact Hpt3 }; iintro Hp0 Hpt3
  std_sd_hb hlive Htok_t3 Hpt3 at t3 with hbb7, hft3
  std_goto_hb hbb7
  std_sd_hb hlive Htok_t1 Hpt1 at t1 with hbb9, hft1
  std_ret1_hb hwide hlive Htok0 Hp0 Htok1 Hp1 Hdst Hcont with hbb9, hret, hrl0, hlay_opt, hwf_opt, stdOptionNonNullTy_hasNoSafePtrs,
    id1, (Value.Ptr (thin_ptr.widen none)), (.Ptr arg_ptr_ty), hf1, hlay_arg, hprov1
  ipureintro; rfl

theorem std_abi_self_optionNonNull : checkAbiCompatibility stdOptionNonNullTy stdOptionNonNullTy = .ret true := by
  refine std_abi_self_enum2 stdOptionNonNullTy _ _ stdI64IntTy _ ⟨8⟩ ⟨3⟩ rfl (by decide) ?_ ?_ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  { exact std_abi_self_emptyTuple }
  { exact std_abi_self_tuple1 stdNonNullThinTy ⟨8⟩ ⟨3⟩ (std_abi_self_nonNull .None (Or.inl rfl)) (by decide) (by decide) }

theorem std_abi_self_resultNonNullUnit : checkAbiCompatibility stdResultNonNullUnitTy stdResultNonNullUnitTy = .ret true := by
  refine std_abi_self_enum2 stdResultNonNullUnitTy _ _ stdI64IntTy _ ⟨8⟩ ⟨3⟩ rfl (by decide) ?_ ?_ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  { exact std_abi_self_tuple1 stdNonNullThinTy ⟨8⟩ ⟨3⟩ (std_abi_self_nonNull .None (Or.inl rfl)) (by decide) (by decide) }
  { exact std_abi_self_tuple1 unitTy ⟨8⟩ ⟨3⟩ std_abi_self_unit (by decide) (by decide) }

theorem std_abi_self_controlFlowUnitNonNull : checkAbiCompatibility stdControlFlowUnitNonNullTy stdControlFlowUnitNonNullTy = .ret true := by
  refine std_abi_self_enum2 stdControlFlowUnitNonNullTy _ _ stdI64IntTy _ ⟨8⟩ ⟨3⟩ rfl (by decide) ?_ ?_ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  { exact std_abi_self_tuple1 stdNonNullThinTy ⟨8⟩ ⟨3⟩ (std_abi_self_nonNull .None (Or.inl rfl)) (by decide) (by decide) }
  { refine std_abi_self_tuple1 stdResidualErrTy ⟨8⟩ ⟨3⟩ ?_ (by decide) (by decide)
    refine std_abi_self_enum2 stdResidualErrTy _ _ stdI64IntTy _ ⟨0⟩ ⟨0⟩ rfl (by decide) ?_ ?_ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    { refine std_abi_self_tuple1 stdInfallibleTy ⟨0⟩ ⟨0⟩ ?_ (by decide) (by decide)
      rw [checkAbiCompatibility.eq_def]; dsimp only [stdInfallibleTy]
      rw [show ([].length != [].length) = false from rfl, ite_eq_right (fun h => absurd h Bool.false_ne_true)]
      change Specr.ITree.bind (checkVariantsAbi [] []) _ = _
      rw [checkVariantsAbi.eq_def]; rfl }
    { exact std_abi_self_tuple1 unitTy ⟨0⟩ ⟨0⟩ std_abi_self_unit (by decide) (by decide) } }

/-- `core::option::Option::ok_or` (`Some(nn) -> Ok(nn)`, 12-BB CFG with drop-flag & live temps). -/
theorem std_live_fn_spec_optionOkOr_some {T : Type} [Target T] (hwide : Target.WidePtrWf T)
    (hptrSize : Target.ptrSize T = Size.fromBytesConst 8) (hptrAlign : Target.ptrAlign T = ⟨3⟩)
    {hlc : HasLC} {GF : BundledGFunctors} [InvGS_gen hlc GF] [BasicMemGS T GF]
    [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF]
    (env : GlobalEnv (BasicMem T)) (TermPost : TerminationInfo → IProp GF)
    (func : Function) (t3 t4 t5 t7 : LocalName) (b0 b3 b4 b5 b6 b8 b9 b10 : BbName)
    (dst_int_ty : IntType) (dsz : Size) (dal : Align)
    (cases : SpecMap Int BbName) (fallback : BbName)
    (cases7 : SpecMap Int BbName) (fallback7 : BbName)
    (tup_ty : Ty) (thin_ptr : ThinPointer (BasicProvenance Unit))
    (hlay_d : (Ty.Int dst_int_ty).layout? T = some (.Sized dsz dal))
    (hrep1 : dst_int_ty.canRepresent (dst_int_ty.bringInBounds 1) = true)
    (htgt : (cases.get (dst_int_ty.bringInBounds 1)).getD fallback = b3)
    (htgt7 : (cases7.get 1).getD fallback7 = b6)
    (hwf_fn : Function.Wf T func env.prog) (hstart : func.start = b0)
    (hargs : func.args = [ln 1, ln 2]) (hret : func.ret = ln 0)
    (ht_ge : ∀ t ∈ [t3, t4, t5, t7], compare (ln 3) t ≠ .gt)
    (ht_nodup : [ln 0, ln 1, ln 2, t3, t4, t5, t7].Nodup)
    (hf0 : func.locals.get (ln 0) = some stdResultNonNullUnitTy)
    (hf1 : func.locals.get (ln 1) = some stdOptionNonNullTy)
    (hf2 : func.locals.get (ln 2) = some unitTy)
    (hft3 : func.locals.get t3 = some (.Int dst_int_ty))
    (hft4 : func.locals.get t4 = some stdNonNullThinTy)
    (hft5 : func.locals.get t5 = some stdNonNullThinTy)
    (hft7 : func.locals.get t7 = some .Bool)
    (hbb0 : func.blocks.get b0 = some ⟨
      [.Validate (.Local (ln 1)) true, .Validate (.Local (ln 2)) true,
       .StorageLive t3, .StorageLive t7,
       .Assign (.Local t7) (.Constant (.Bool false) .Bool),
       .Assign (.Local t7) (.Constant (.Bool true) .Bool),
       .Assign (.Local t3) (.UnOp (.Cast (.IntToInt dst_int_ty)) (.GetDiscriminant (.Local (ln 1))))],
      .Switch (.Load (.Local t3)) cases fallback, .Regular⟩)
    (hbb3 : func.blocks.get b3 = some ⟨
      [.StorageLive t4,
       .Assign (.Local t4) (.Load (((PlaceExpr.Local (ln 1)).Downcast 1).Field 0)),
       .Validate (.Local t4) false,
       .StorageLive t5,
       .Assign (.Local t5) (.Load (.Local t4)),
       .Validate (.Local t5) false,
       .Assign (.Local (ln 0)) (.Variant 0 (.Tuple [.Load (.Local t5)] tup_ty) stdResultNonNullUnitTy),
       .Validate (.Local (ln 0)) false,
       .StorageDead t5, .StorageDead t4], .Goto b4, .Regular⟩)
    (hbb4 : func.blocks.get b4 = some ⟨[], .Goto b5, .Regular⟩)
    (hbb5 : func.blocks.get b5 = some ⟨[],
      .Switch (.UnOp (.Cast (.Transmute (.Int u8IntTy))) (.Load (.Local t7))) cases7 fallback7, .Regular⟩)
    (hbb6 : func.blocks.get b6 = some ⟨[], .Goto b8, .Regular⟩)
    (hbb8 : func.blocks.get b8 = some ⟨[.PlaceMention (.Local (ln 2))], .Goto b10, .Regular⟩)
    (hbb10 : func.blocks.get b10 = some ⟨[], .Goto b9, .Regular⟩)
    (hbb9 : func.blocks.get b9 = some ⟨[], .Return, .Regular⟩) :
    ⊢ live_fn_spec env TermPost func
        (fun args => iprop(⌜args = [
            (.Variant 1 (.Tuple [.Ptr (thin_ptr.widen none)]), stdOptionNonNullTy),
            (.Tuple [], unitTy)] ∧
          SpecInt.inBounds thin_ptr.addr .Unsigned (Target.ptrSize T) = true ∧ thin_ptr.addr ≠ 0⌝))
        (fun rv => iprop(⌜rv = .Variant 0 (.Tuple [.Ptr (thin_ptr.widen none)])⌝)) := by
  have ht3_ge := ht_ge t3 (by simp); have ht4_ge := ht_ge t4 (by simp)
  have ht5_ge := ht_ge t5 (by simp); have ht7_ge := ht_ge t7 (by simp)
  have hne03 := std_nodup_get_ne ht_nodup 0 3; have hne13 := std_nodup_get_ne ht_nodup 1 3; have hne23 := std_nodup_get_ne ht_nodup 2 3
  have hne04 := std_nodup_get_ne ht_nodup 0 4; have hne14 := std_nodup_get_ne ht_nodup 1 4; have hne24 := std_nodup_get_ne ht_nodup 2 4; have hne34 := std_nodup_get_ne ht_nodup 3 4
  have hne05 := std_nodup_get_ne ht_nodup 0 5; have hne15 := std_nodup_get_ne ht_nodup 1 5; have hne25 := std_nodup_get_ne ht_nodup 2 5; have hne35 := std_nodup_get_ne ht_nodup 3 5; have hne45 := std_nodup_get_ne ht_nodup 4 5
  have hne07 := std_nodup_get_ne ht_nodup 0 6; have hne17 := std_nodup_get_ne ht_nodup 1 6; have hne27 := std_nodup_get_ne ht_nodup 2 6
  have hne37 := std_nodup_get_ne ht_nodup 3 6; have hne47 := std_nodup_get_ne ht_nodup 4 6; have hne57 := std_nodup_get_ne ht_nodup 5 6
  have hwf_res : stdResultNonNullUnitTy.Wf T env.prog := (Function.wf_locals_get hwf_fn hf0).1
  have hwf_opt : stdOptionNonNullTy.Wf T env.prog := (Function.wf_locals_get hwf_fn hf1).1
  have hwf_unit : unitTy.Wf T env.prog := (Function.wf_locals_get hwf_fn hf2).1
  have hwf_d : (Ty.Int dst_int_ty).Wf T env.prog := (Function.wf_locals_get hwf_fn hft3).1
  have hwf_nn : stdNonNullThinTy.Wf T env.prog := (Function.wf_locals_get hwf_fn hft4).1
  have hwf_b : Ty.Wf T env.prog .Bool := (Function.wf_locals_get hwf_fn hft7).1
  have hno_opt : stdOptionNonNullTy.hasNoSafePtrs = true := stdOptionNonNullTy_hasNoSafePtrs
  have hno_unit : unitTy.hasNoSafePtrs = true := by
    unfold unitTy Ty.hasNoSafePtrs; rw [Ty.hasNoSafePtrsFields.eq_def]
  have hno_nn : stdNonNullThinTy.hasNoSafePtrs = true := stdNonNullThinTy_hasNoSafePtrs
  have hlay_res : stdResultNonNullUnitTy.layout? T = some (.Sized ⟨8⟩ ⟨3⟩) := stdResultNonNullUnitTy_layout? T
  have hlay_opt : stdOptionNonNullTy.layout? T = some (.Sized ⟨8⟩ ⟨3⟩) := stdOptionNonNullTy_layout? T
  have hlay_unit : unitTy.layout? T = some (.Sized ⟨0⟩ ⟨0⟩) := rfl
  have hlay_nn : stdNonNullThinTy.layout? T = some (.Sized (Target.ptrSize T) (Target.ptrAlign T)) := rfl
  have hlay_b : Ty.layout? T .Bool = some (.Sized (Size.fromBytesConst 1) Align.ONE) := rfl
  have hsz_d := ty_wf_layout_sized_validSize T env.prog (.Int dst_int_ty) dsz dal hwf_d hlay_d
  have hsz_nn := ty_wf_layout_sized_validSize T env.prog stdNonNullThinTy _ _ hwf_nn hlay_nn
  have hsz_b := ty_wf_layout_sized_validSize T env.prog .Bool _ _ hwf_b hlay_b
  refine std_enter_fn_2 env TermPost func (ln 3) (ln 1) (ln 2) stdResultNonNullUnitTy stdOptionNonNullTy unitTy _ _ _ _ _ _ _ _
    hargs (by rw [hret]; exact hf0) hf1 hf2 (by rw [hret]; decide) (by decide) (by decide)
    (by rw [hret]; decide) (by rw [hret]; decide) (by decide) hlay_res hlay_opt hlay_unit ?_
  intro tid callers caller_fr nb ub caller_ret_ptr up fr_locals ret_ptr p1 p2 id0 id1 id2 v1 v2 ty1 ty2
    fr hlive hprov0 hprov1 hprov2 _ _ hpos1 hal1 hinb1 _ _ _
  iintro ⟨%hpre, Htok0, Hun0, Htok1, Hp1, Htok2, Hp2, Hdst, Hcont⟩
  rcases hpre with ⟨harg, hinb, hnz⟩
  simp only [List.cons.injEq, Prod.mk.injEq, _root_.and_true] at harg
  rcases harg with ⟨⟨rfl, rfl⟩, ⟨rfl, rfl⟩⟩
  dsimp only [fr]; rw [hstart]
  rw [hret] at hlive
  have hrl0 : func.locals.get func.ret = some stdResultNonNullUnitTy := by rw [hret]; exact hf0
  std_val_hb hwide hlive hwf_opt Hp1 hno_opt at hbb0, hf1
  std_val_hb hwide hlive hwf_unit Hp2 hno_unit at hbb0, hf2
  std_sl_hl hlive pt3 idt3 hprov_t3 Htok_t3 Hun_t3 at t3 with hbb0, hft3, hsz_d
  std_sl_hl hlive pt7 idt7 hprov_t7 Htok_t7 Hun_t7 at t7 with hbb0, hft7, hsz_b
  iapply (std_live_wp_assign_const_bool_uninit hwide)
  { exact hbb0 }; { rfl }; { rfl }; { exact hft7 }; { exact hlive.get (by live_mem) }; { exact hwf_b }
  inext; isplitl [Hun_t7]; { iexact Hun_t7 }; iintro Hpt7
  iapply (std_live_wp_assign_const_bool hwide (v_old := .Bool false))
  { exact hbb0 }; { rfl }; { rfl }; { exact hft7 }; { exact hlive.get (by live_mem) }; { exact hwf_b }
  inext; isplitl [Hpt7]; { iexact Hpt7 }; iintro Hpt7
  have hinb_p1 := live_place_inbounds_of_stack (p := { ptr := p1.widen none, aligned := true }) hpos1 hinb1
  have hsz_s : SpecInt.inBounds (Size.bytes ⟨8⟩) .Signed (Target.ptrSize T) = true := by rw [hptrSize]; decide
  icases stackSlotTok_to_live_place_inbounds id1 .Stack p1.addr ⟨8⟩ ⟨3⟩ $$ Htok1 with ⟨Htok1, #Hinb1⟩
  have heq_p1 : ({ addr := p1.addr, provenance := some (id1, ()) } : ThinPointer (BasicProvenance Unit)) = p1 := by
    rcases p1 with ⟨addr1, prov1⟩; cases hprov1; rfl
  iapply (std_live_wp_assign_intToInt_getDiscriminant_local_uninit hwide
    (data := Value.Tuple [Value.Ptr (thin_ptr.widen none)]))
  { exact hbb0 }; { rfl }; { rfl }; { exact hft3 }; { exact hlive.get (by live_mem) }
  { exact hf1 }; { exact hlive.get (by live_mem) }; { exact hwf_d }; { exact hwf_opt }
  { exact hrep1 }; { exact hsz_s }; { exact hinb_p1 }; { exact hinb1 }
  inext; isplitl [Hun_t3]; { iexact Hun_t3 }; isplitl [Hp1]; { dsimp only [stdOptionNonNullTy]; iexact Hp1 }
  isplitl []; { rw [← heq_p1]; iexact Hinb1 }
  iintro Hpt3 Hp1 _
  iapply (std_live_wp_switch_int (fallback := fallback) (target := b3))
  { exact hbb0 }; { rfl }; { rfl }; { exact htgt }; { exact hft3 }; { exact hlive.get (by live_mem) }; { exact hwf_d }
  inext; isplitl [Hpt3]; { iexact Hpt3 }; iintro Hpt3; dsimp only [StackFrame.jumpToBlock]
  std_sl_hl hlive pt4 idt4 hprov_t4 Htok_t4 Hun_t4 at t4 with hbb3, hft4, hsz_nn
  have hinb_off : SpecInt.inBounds (Size.bytes ⟨0⟩) .Signed (Target.ptrSize T) = true := by rw [hptrSize]; decide
  iapply (std_live_wp_assign_field_load_downcast_local_uninit hwide (dq := .own 1)
    (vals := [Value.Ptr (thin_ptr.widen none)]) (v_f := Value.Ptr (thin_ptr.widen none)))
  { exact hbb3 }; { rfl }; { rfl }; { exact hft4 }; { exact hlive.get (by live_mem) }
  { exact hf1 }; { exact hlive.get (by live_mem) }; { exact hwf_opt }; { exact hwf_nn }; { exact hno_nn }
  { rfl }; { rfl }; { rfl }; { rfl }; { rfl }; { exact hlay_nn }; { decide }; { exact hinb_off }
  { simpa [ThinPointer.widen, Size.bytes, Int.add_zero] using hinb_p1 }
  { intro f hf fsz fal hlayf; simp only [List.mem_cons, List.not_mem_nil, _root_.or_false] at hf; subst hf
    rw [hlay_nn] at hlayf; cases hlayf; simpa [hptrAlign, Size.bytes, Int.add_zero] using hal1 }
  inext; isplitl [Hun_t4]; { iexact Hun_t4 }; isplitl [Hp1]; { iexact Hp1 }
  isplitl []; { rw [← heq_p1]; iexact Hinb1 }
  iintro Hpt4 Hp1 _
  std_val_hb hwide hlive hwf_nn Hpt4 hno_nn at hbb3, hft4
  std_sl_hl hlive pt5 idt5 hprov_t5 Htok_t5 Hun_t5 at t5 with hbb3, hft5, hsz_nn
  std_load_un_hb hwide hlive Hun_t5 Hpt4 Hpt5 with hbb3, hft5, hft4, hwf_nn, hno_nn
  std_val_hb hwide hlive hwf_nn Hpt5 hno_nn at hbb3, hft5
  iapply (std_live_wp_assign_variant_tuple1_uninit hwide (tup_ty := tup_ty) (v := Value.Ptr (thin_ptr.widen none)))
  { exact hbb3 }; { rfl }; { rfl }; { exact hf0 }; { exact hlive.get (by live_mem) }
  { exact hft5 }; { exact hlive.get (by live_mem) }; { exact hwf_res }; { exact hwf_nn }; { exact hno_nn }
  { iintro _; iapply (stdResultNonNullUnitTy_ok_val_valid env thin_ptr hinb hnz); iempintro }
  inext; isplitl [Hun0]; { iexact Hun0 }; isplitl [Hpt5]; { iexact Hpt5 }; iintro Hp0 Hpt5
  std_val_hb hwide hlive hwf_res Hp0 stdResultNonNullUnitTy_hasNoSafePtrs at hbb3, hf0
  std_sd_hb hlive Htok_t5 Hpt5 at t5 with hbb3, hft5
  std_sd_hb hlive Htok_t4 Hpt4 at t4 with hbb3, hft4
  std_goto_hb hbb3
  std_goto_hb hbb4
  iapply (std_live_wp_switch_bool_transmute (R := iprop(emp)))
  { exact hbb5 }; { rfl }; { rfl }; { exact hft7 }; { exact hlive.get (by live_mem) }; { exact hwf_b }
  inext; isplitl [Hpt7]; { iexact Hpt7 }; isplitl []; { iempintro }
  iintro Hpt7 _; dsimp only [StackFrame.jumpToBlock]
  rw [show ((cases7.get (if true = true then 1 else 0)).getD fallback7) = b6 from htgt7]
  std_goto_hb hbb6
  iapply (std_live_wp_placeMention_local env TermPost tid _ _ _ _ _ (ln 2))
  { exact hbb8 }; { rfl }; { rfl }; { exact hf2 }; { exact hlive.get (by live_mem) }
  inext
  std_goto_hb hbb8
  std_goto_hb hbb10
  simp only [StackFrame.jumpToBlock]
  iapply (live_wp_return_fn_live hwide)
  { exact hbb9 }; { rfl }; { rfl }; { rfl }; { exact hrl0 }
  { dsimp only [StackFrame.jumpToBlock]; rw [hret]; exact hlive.get (by live_mem) }
  { dsimp only [StackFrame.jumpToBlock]; rw [hret]; apply hlive.perm_ret [(t7, _), (t3, _), (ln 1, _), (ln 2, _)]; { live_mem }
    { repeat first
        | rw [std_removeLocal_nil]
        | rw [std_removeLocal_cons_eq]
        | rw [std_removeLocal_cons_ne (by first | assumption | exact Ne.symm (by assumption) | decide)] } }
  { exact hprov0 }; { exact hlay_res }; { exact hwf_res }; { exact stdResultNonNullUnitTy_hasNoSafePtrs }
  isplitl [Htok0]; { iexact Htok0 }; isplitl [Hp0]; { iexact Hp0 }; isplitl [Hdst]; { iexact Hdst }; isplitl [Hcont]; { iexact Hcont }
  isplitl [Htok1 Hp1 Htok2 Hp2 Htok_t3 Hpt3 Htok_t7 Hpt7]
  { dsimp only [StackFrame.jumpToBlock]
    simp only [listSep]
    isplitl [Htok_t7 Hpt7]
    { iapply (live_local_slot_res_of_pts _ _ t7 _ idt7 _ _ (.Bool true) .Bool hft7 hlay_b hprov_t7)
      isplitl [Htok_t7]; { iexact Htok_t7 }; iexact Hpt7 }
    isplitl [Htok_t3 Hpt3]
    { iapply (live_local_slot_res_of_pts _ _ t3 _ idt3 _ _
        (.Int (dst_int_ty.bringInBounds 1)) (.Int dst_int_ty) hft3 hlay_d hprov_t3)
      isplitl [Htok_t3]; { iexact Htok_t3 }; iexact Hpt3 }
    isplitl [Htok1 Hp1]
    { iapply (live_local_slot_res_of_pts _ _ (ln 1) _ id1 _ _
        (.Variant 1 (.Tuple [.Ptr (thin_ptr.widen none)])) stdOptionNonNullTy hf1 hlay_opt hprov1)
      isplitl [Htok1]; { iexact Htok1 }; dsimp only [stdOptionNonNullTy]; iexact Hp1 }
    isplitl [Htok2 Hp2]
    { iapply (live_local_slot_res_of_pts _ _ (ln 2) _ id2 _ _ (.Tuple []) unitTy hf2 hlay_unit hprov2)
      isplitl [Htok2]; { iexact Htok2 }; iexact Hp2 }
    iempintro }
  ipureintro; rfl

/-- `core::result::Result::branch` (`Ok(nn) -> ControlFlow::Continue(nn)`, 7-BB CFG with live discriminant). -/
theorem std_live_fn_spec_resultBranch_ok {T : Type} [Target T] (hwide : Target.WidePtrWf T)
    (hptrSize : Target.ptrSize T = Size.fromBytesConst 8) (hptrAlign : Target.ptrAlign T = ⟨3⟩)
    {hlc : HasLC} {GF : BundledGFunctors} [InvGS_gen hlc GF] [BasicMemGS T GF]
    [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF]
    (env : GlobalEnv (BasicMem T)) (TermPost : TerminationInfo → IProp GF)
    (func : Function) (t2 t3 t4 : LocalName) (b0 b1 b3 b5 b6 : BbName)
    (dst_int_ty : IntType) (dsz : Size) (dal : Align) (cases : SpecMap Int BbName) (fallback : BbName)
    (tup_ty : Ty) (thin_ptr : ThinPointer (BasicProvenance Unit))
    (hlay_d : (Ty.Int dst_int_ty).layout? T = some (.Sized dsz dal))
    (hrep0 : dst_int_ty.canRepresent (dst_int_ty.bringInBounds 0) = true)
    (htgt : (cases.get (dst_int_ty.bringInBounds 0)).getD fallback = b3)
    (hwf_fn : Function.Wf T func env.prog) (hstart : func.start = b0)
    (hargs : func.args = [ln 1]) (hret : func.ret = ln 0)
    (ht_ge : ∀ t ∈ [t2, t3, t4], compare (ln 2) t ≠ .gt)
    (ht_nodup : [ln 0, ln 1, t2, t3, t4].Nodup)
    (hf0 : func.locals.get (ln 0) = some stdControlFlowUnitNonNullTy)
    (hf1 : func.locals.get (ln 1) = some stdResultNonNullUnitTy)
    (hft2 : func.locals.get t2 = some (.Int dst_int_ty))
    (hft3 : func.locals.get t3 = some stdNonNullThinTy)
    (hft4 : func.locals.get t4 = some stdNonNullThinTy)
    (hbb0 : func.blocks.get b0 = some ⟨[.Validate (.Local (ln 1)) true], .Goto b1, .Regular⟩)
    (hbb1 : func.blocks.get b1 = some ⟨
      [.StorageLive t2,
       .Assign (.Local t2) (.UnOp (.Cast (.IntToInt dst_int_ty)) (.GetDiscriminant (.Local (ln 1))))],
      .Switch (.Load (.Local t2)) cases fallback, .Regular⟩)
    (hbb3 : func.blocks.get b3 = some ⟨[], .Goto b5, .Regular⟩)
    (hbb5 : func.blocks.get b5 = some ⟨
      [.StorageLive t3,
       .Assign (.Local t3) (.Load (((PlaceExpr.Local (ln 1)).Downcast 0).Field 0)),
       .Validate (.Local t3) false,
       .StorageLive t4,
       .Assign (.Local t4) (.Load (.Local t3)),
       .Validate (.Local t4) false,
       .Assign (.Local (ln 0)) (.Variant 0 (.Tuple [.Load (.Local t4)] tup_ty) stdControlFlowUnitNonNullTy),
       .Validate (.Local (ln 0)) false,
       .StorageDead t4, .StorageDead t3], .Goto b6, .Regular⟩)
    (hbb6 : func.blocks.get b6 = some ⟨[], .Return, .Regular⟩) :
    ⊢ live_fn_spec env TermPost func
        (fun args => iprop(⌜args = [(.Variant 0 (.Tuple [.Ptr (thin_ptr.widen none)]), stdResultNonNullUnitTy)] ∧
          SpecInt.inBounds thin_ptr.addr .Unsigned (Target.ptrSize T) = true ∧ thin_ptr.addr ≠ 0⌝))
        (fun rv => iprop(⌜rv = .Variant 0 (.Tuple [.Ptr (thin_ptr.widen none)])⌝)) := by
  have ht2_ge := ht_ge t2 (by simp); have ht3_ge := ht_ge t3 (by simp); have ht4_ge := ht_ge t4 (by simp)
  have hne02 := std_nodup_get_ne ht_nodup 0 2; have hne12 := std_nodup_get_ne ht_nodup 1 2
  have hne03 := std_nodup_get_ne ht_nodup 0 3; have hne13 := std_nodup_get_ne ht_nodup 1 3; have hne23 := std_nodup_get_ne ht_nodup 2 3
  have hne04 := std_nodup_get_ne ht_nodup 0 4; have hne14 := std_nodup_get_ne ht_nodup 1 4; have hne24 := std_nodup_get_ne ht_nodup 2 4; have hne34 := std_nodup_get_ne ht_nodup 3 4
  have hwf_cf : stdControlFlowUnitNonNullTy.Wf T env.prog := (Function.wf_locals_get hwf_fn hf0).1
  have hwf_res : stdResultNonNullUnitTy.Wf T env.prog := (Function.wf_locals_get hwf_fn hf1).1
  have hwf_d : (Ty.Int dst_int_ty).Wf T env.prog := (Function.wf_locals_get hwf_fn hft2).1
  have hwf_nn : stdNonNullThinTy.Wf T env.prog := (Function.wf_locals_get hwf_fn hft3).1
  have hno_res : stdResultNonNullUnitTy.hasNoSafePtrs = true := stdResultNonNullUnitTy_hasNoSafePtrs
  have hno_nn : stdNonNullThinTy.hasNoSafePtrs = true := stdNonNullThinTy_hasNoSafePtrs
  have hlay_cf : stdControlFlowUnitNonNullTy.layout? T = some (.Sized ⟨8⟩ ⟨3⟩) := stdControlFlowUnitNonNullTy_layout? T
  have hlay_res : stdResultNonNullUnitTy.layout? T = some (.Sized ⟨8⟩ ⟨3⟩) := stdResultNonNullUnitTy_layout? T
  have hlay_nn : stdNonNullThinTy.layout? T = some (.Sized (Target.ptrSize T) (Target.ptrAlign T)) := rfl
  have hsz_d := ty_wf_layout_sized_validSize T env.prog (.Int dst_int_ty) dsz dal hwf_d hlay_d
  have hsz_nn := ty_wf_layout_sized_validSize T env.prog stdNonNullThinTy _ _ hwf_nn hlay_nn
  refine std_enter_fn_1 env TermPost func (ln 2) (ln 1) stdControlFlowUnitNonNullTy stdResultNonNullUnitTy _ _ _ _ _ _
    hargs (by rw [hret]; exact hf0) hf1 (by rw [hret]; decide) (by decide) (by rw [hret]; decide)
    hlay_cf hlay_res ?_
  intro tid callers caller_fr nb ub caller_ret_ptr up fr_locals ret_ptr p1 id0 id1 v1 ty1
    fr hlive hprov0 hprov1 _ hpos1 hal1 hinb1
  iintro ⟨%hpre, Htok0, Hun0, Htok1, Hp1, Hdst, Hcont⟩
  rcases hpre with ⟨harg, hinb, hnz⟩
  simp only [List.cons.injEq, Prod.mk.injEq, _root_.and_true] at harg
  rcases harg with ⟨rfl, rfl⟩
  dsimp only [fr]; rw [hstart]
  rw [hret] at hlive
  have hrl0 : func.locals.get func.ret = some stdControlFlowUnitNonNullTy := by rw [hret]; exact hf0
  std_val_hb hwide hlive hwf_res Hp1 hno_res at hbb0, hf1
  std_goto_hb hbb0
  std_sl_hl hlive pt2 idt2 hprov_t2 Htok_t2 Hun_t2 at t2 with hbb1, hft2, hsz_d
  have hinb_p1 := live_place_inbounds_of_stack (p := { ptr := p1.widen none, aligned := true }) hpos1 hinb1
  have hsz_s : SpecInt.inBounds (Size.bytes ⟨8⟩) .Signed (Target.ptrSize T) = true := by rw [hptrSize]; decide
  icases stackSlotTok_to_live_place_inbounds id1 .Stack p1.addr ⟨8⟩ ⟨3⟩ $$ Htok1 with ⟨Htok1, #Hinb1⟩
  have heq_p1 : ({ addr := p1.addr, provenance := some (id1, ()) } : ThinPointer (BasicProvenance Unit)) = p1 := by
    rcases p1 with ⟨addr1, prov1⟩; cases hprov1; rfl
  iapply (std_live_wp_assign_intToInt_getDiscriminant_local_uninit hwide
    (data := Value.Tuple [Value.Ptr (thin_ptr.widen none)]))
  { exact hbb1 }; { rfl }; { rfl }; { exact hft2 }; { exact hlive.get (by live_mem) }
  { exact hf1 }; { exact hlive.get (by live_mem) }; { exact hwf_d }; { exact hwf_res }
  { exact hrep0 }; { exact hsz_s }; { exact hinb_p1 }; { exact hinb1 }
  inext; isplitl [Hun_t2]; { iexact Hun_t2 }; isplitl [Hp1]; { dsimp only [stdResultNonNullUnitTy]; iexact Hp1 }
  isplitl []; { rw [← heq_p1]; iexact Hinb1 }
  iintro Hpt2 Hp1 _
  iapply (std_live_wp_switch_int (fallback := fallback) (target := b3))
  { exact hbb1 }; { rfl }; { rfl }; { exact htgt }; { exact hft2 }; { exact hlive.get (by live_mem) }; { exact hwf_d }
  inext; isplitl [Hpt2]; { iexact Hpt2 }; iintro Hpt2; dsimp only [StackFrame.jumpToBlock]
  std_goto_hb hbb3
  std_sl_hl hlive pt3 idt3 hprov_t3 Htok_t3 Hun_t3 at t3 with hbb5, hft3, hsz_nn
  have hinb_off : SpecInt.inBounds (Size.bytes ⟨0⟩) .Signed (Target.ptrSize T) = true := by rw [hptrSize]; decide
  iapply (std_live_wp_assign_field_load_downcast_local_uninit hwide (dq := .own 1)
    (vals := [Value.Ptr (thin_ptr.widen none)]) (v_f := Value.Ptr (thin_ptr.widen none)))
  { exact hbb5 }; { rfl }; { rfl }; { exact hft3 }; { exact hlive.get (by live_mem) }
  { exact hf1 }; { exact hlive.get (by live_mem) }; { exact hwf_res }; { exact hwf_nn }; { exact hno_nn }
  { rfl }; { rfl }; { rfl }; { rfl }; { rfl }; { exact hlay_nn }; { decide }; { exact hinb_off }
  { simpa [ThinPointer.widen, Size.bytes, Int.add_zero] using hinb_p1 }
  { intro f hf fsz fal hlayf; simp only [List.mem_cons, List.not_mem_nil, _root_.or_false] at hf; subst hf
    rw [hlay_nn] at hlayf; cases hlayf; simpa [hptrAlign, Size.bytes, Int.add_zero] using hal1 }
  inext; isplitl [Hun_t3]; { iexact Hun_t3 }; isplitl [Hp1]; { iexact Hp1 }
  isplitl []; { rw [← heq_p1]; iexact Hinb1 }
  iintro Hpt3 Hp1 _
  std_val_hb hwide hlive hwf_nn Hpt3 hno_nn at hbb5, hft3
  std_sl_hl hlive pt4 idt4 hprov_t4 Htok_t4 Hun_t4 at t4 with hbb5, hft4, hsz_nn
  std_load_un_hb hwide hlive Hun_t4 Hpt3 Hpt4 with hbb5, hft4, hft3, hwf_nn, hno_nn
  std_val_hb hwide hlive hwf_nn Hpt4 hno_nn at hbb5, hft4
  iapply (std_live_wp_assign_variant_tuple1_uninit hwide (tup_ty := tup_ty) (v := Value.Ptr (thin_ptr.widen none)))
  { exact hbb5 }; { rfl }; { rfl }; { exact hf0 }; { exact hlive.get (by live_mem) }
  { exact hft4 }; { exact hlive.get (by live_mem) }; { exact hwf_cf }; { exact hwf_nn }; { exact hno_nn }
  { iintro _; iapply (stdControlFlowUnitNonNullTy_continue_val_valid env thin_ptr hinb hnz); iempintro }
  inext; isplitl [Hun0]; { iexact Hun0 }; isplitl [Hpt4]; { iexact Hpt4 }; iintro Hp0 Hpt4
  std_val_hb hwide hlive hwf_cf Hp0 stdControlFlowUnitNonNullTy_hasNoSafePtrs at hbb5, hf0
  std_sd_hb hlive Htok_t4 Hpt4 at t4 with hbb5, hft4
  std_sd_hb hlive Htok_t3 Hpt3 at t3 with hbb5, hft3
  std_goto_hb hbb5
  simp only [StackFrame.jumpToBlock]
  iapply (live_wp_return_fn_live hwide)
  { exact hbb6 }; { rfl }; { rfl }; { rfl }; { exact hrl0 }
  { dsimp only [StackFrame.jumpToBlock]; rw [hret]; exact hlive.get (by live_mem) }
  { dsimp only [StackFrame.jumpToBlock]; rw [hret]; apply hlive.perm_ret [(t2, _), (ln 1, _)]; { live_mem }
    { repeat first
        | rw [std_removeLocal_nil]
        | rw [std_removeLocal_cons_eq]
        | rw [std_removeLocal_cons_ne (by first | assumption | exact Ne.symm (by assumption) | decide)] } }
  { exact hprov0 }; { exact hlay_cf }; { exact hwf_cf }; { exact stdControlFlowUnitNonNullTy_hasNoSafePtrs }
  isplitl [Htok0]; { iexact Htok0 }; isplitl [Hp0]; { iexact Hp0 }; isplitl [Hdst]; { iexact Hdst }; isplitl [Hcont]; { iexact Hcont }
  isplitl [Htok_t2 Hpt2 Htok1 Hp1]
  { dsimp only [StackFrame.jumpToBlock]
    simp only [listSep]
    isplitl [Htok_t2 Hpt2]
    { iapply (live_local_slot_res_of_pts _ _ t2 _ idt2 _ _
        (.Int (dst_int_ty.bringInBounds 0)) (.Int dst_int_ty) hft2 hlay_d hprov_t2)
      isplitl [Htok_t2]; { iexact Htok_t2 }; iexact Hpt2 }
    isplitl [Htok1 Hp1]
    { iapply (live_local_slot_res_of_pts _ _ (ln 1) _ id1 _ _
        (.Variant 0 (.Tuple [.Ptr (thin_ptr.widen none)])) stdResultNonNullUnitTy hf1 hlay_res hprov1)
      isplitl [Htok1]; { iexact Htok1 }; dsimp only [stdResultNonNullUnitTy]; iexact Hp1 }
    iempintro }
  ipureintro; rfl

/-- `core::ptr::non_null::NonNull::cast` (`NonNull<T> -> NonNull<U>` calling `NonNull::as_ptr`). -/
theorem std_live_fn_spec_nonNullCast {T : Type} [Target T] (hwide : Target.WidePtrWf T)
    {hlc : HasLC} {GF : BundledGFunctors} [InvGS_gen hlc GF] [BasicMemGS T GF]
    [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF]
    (env : GlobalEnv (BasicMem T)) (TermPost : TerminationInfo → IProp GF)
    (func asPtrFn : Function) (asPtrName : FnName) (t2 t3 t4 t5 : LocalName)
    (b0 b1 b3 : BbName) (ub0 : Option BbName)
    (asPtrPtr thin_ptr : ThinPointer (BasicProvenance Unit))
    (hwf_fn : Function.Wf T func env.prog) (hstart : func.start = b0)
    (hargs : func.args = [ln 1]) (hret : func.ret = ln 0)
    (ht2_ge : compare (ln 2) t2 ≠ .gt) (ht3_ge : compare (ln 2) t3 ≠ .gt)
    (ht4_ge : compare (ln 2) t4 ≠ .gt) (ht5_ge : compare (ln 2) t5 ≠ .gt)
    (hne0t2 : ln 0 ≠ t2) (hne1t2 : ln 1 ≠ t2)
    (hne0t3 : ln 0 ≠ t3) (hne1t3 : ln 1 ≠ t3) (hnet32 : t3 ≠ t2)
    (hne0t4 : ln 0 ≠ t4) (hne1t4 : ln 1 ≠ t4) (hnet42 : t4 ≠ t2) (hnet43 : t4 ≠ t3)
    (hne0t5 : ln 0 ≠ t5) (hne1t5 : ln 1 ≠ t5) (_hnet52 : t5 ≠ t2) (hnet53 : t5 ≠ t3) (hnet54 : t5 ≠ t4)
    (hf0 : func.locals.get (ln 0) = some stdNonNullThinTy)
    (hf1 : func.locals.get (ln 1) = some stdNonNullThinTy)
    (hft2 : func.locals.get t2 = some stdThinRawTy)
    (hft3 : func.locals.get t3 = some stdThinRawTy)
    (hft4 : func.locals.get t4 = some stdThinRawTy)
    (hft5 : func.locals.get t5 = some stdNonNullThinTy)
    (hbb0 : func.blocks.get b0 = some ⟨
      [.Validate (.Local (ln 1)) true, .StorageLive t2, .StorageLive t3, .StorageLive t4, .StorageLive t5,
       .Assign (.Local t5) (.Load (.Local (ln 1)))],
      .Call (.Constant (.FnPointer asPtrName) stdFnPtrTy) func.calling_convention
        [.InPlace (.Local t5)] (.Local t4) (some b3) ub0, .Regular⟩)
    (hbb3 : func.blocks.get b3 = some ⟨[], .Goto b1, .Regular⟩)
    (hbb1 : func.blocks.get b1 = some ⟨
      [.StorageDead t5,
       .Assign (.Local t3) (.UnOp (.Cast (.Transmute stdThinRawTy)) (.Load (.Local t4))),
       .Assign (.Local t2) (.Load (.Local t3)),
       .StorageDead t4,
       .Assign (.Local (ln 0)) (.UnOp (.Cast (.Transmute stdNonNullThinTy)) (.Load (.Local t2))),
       .StorageDead t3, .StorageDead t2], .Return, .Regular⟩)
    (has_ptr : env.fn_ptrs.get asPtrName = some asPtrPtr)
    (has_from : (env.fnFromPtr (.Ptr (asPtrPtr.widen none))).run = .ret (.ok asPtrFn))
    (has_wf : Function.Wf T asPtrFn env.prog) (has_vsz : asPtrFn.localsValidSize T = true)
    (has_conv : func.calling_convention = asPtrFn.calling_convention)
    (has_ret : asPtrFn.locals.get asPtrFn.ret = some stdThinRawTy)
    (has_args : asPtrFn.args = [ln 1]) (has_a1 : asPtrFn.locals.get (ln 1) = some stdNonNullThinTy) :
    live_fn_spec env TermPost asPtrFn
        (fun args => iprop(⌜args = [(.Ptr (thin_ptr.widen none), stdNonNullThinTy)] ∧
          SpecInt.inBounds thin_ptr.addr .Unsigned (Target.ptrSize T) = true ∧ thin_ptr.addr ≠ 0⌝))
        (fun rv => iprop(⌜rv = .Ptr (thin_ptr.widen none)⌝)) ⊢
      live_fn_spec env TermPost func
        (fun args => iprop(⌜args = [(.Ptr (thin_ptr.widen none), stdNonNullThinTy)] ∧
          SpecInt.inBounds thin_ptr.addr .Unsigned (Target.ptrSize T) = true ∧ thin_ptr.addr ≠ 0⌝))
        (fun rv => iprop(⌜rv = .Ptr (thin_ptr.widen none)⌝)) := by
  have hwf_nn : stdNonNullThinTy.Wf T env.prog := (Function.wf_locals_get hwf_fn hf1).1
  have hwf_thin : stdThinRawTy.Wf T env.prog := (Function.wf_locals_get hwf_fn hft2).1
  have hno_nn : stdNonNullThinTy.hasNoSafePtrs = true := stdNonNullThinTy_hasNoSafePtrs
  have hno_thin : stdThinRawTy.hasNoSafePtrs = true := by simp [Ty.hasNoSafePtrs, PtrType.safePointee]
  have hlay_nn : stdNonNullThinTy.layout? T = some (.Sized (Target.ptrSize T) (Target.ptrAlign T)) := rfl
  have hlay_thin : stdThinRawTy.layout? T = some (.Sized (Target.ptrSize T) (Target.ptrAlign T)) :=
    std_rawPtr_layout?_none T
  have hsz_p := ty_wf_layout_sized_validSize T env.prog stdNonNullThinTy _ _ hwf_nn hlay_nn
  apply std_live_fn_spec_ctx_intro
  refine std_enter_fn_1 env TermPost func (ln 2) (ln 1) stdNonNullThinTy stdNonNullThinTy _ _ _ _ _ _
    hargs (by rw [hret]; exact hf0) hf1 (by rw [hret]; decide) (by decide) (by rw [hret]; decide)
    hlay_nn hlay_nn ?_
  intro tid callers caller_fr nb ub caller_ret_ptr up fr_locals ret_ptr p1 id0 id1 v1 ty1
    fr hlive hprov0 hprov1 _ _ _ _
  iintro ⟨⟨#Has, %hpre⟩, Htok0, Hun0, Htok1, Hp1, Hdst, Hcont⟩
  rcases hpre with ⟨harg, hinb, hnz⟩
  simp only [List.cons.injEq, Prod.mk.injEq, _root_.and_true] at harg
  rcases harg with ⟨rfl, rfl⟩
  dsimp only [fr]; rw [hstart]
  rw [hret] at hlive
  have hrl0 : func.locals.get func.ret = some stdNonNullThinTy := by rw [hret]; exact hf0
  std_val_hb hwide hlive hwf_nn Hp1 hno_nn at hbb0, hf1
  std_sl_hl hlive pt2 idt2 hprov_t2 Htok_t2 Hun_t2 at t2 with hbb0, hft2, hsz_p
  std_sl_hl hlive pt3 idt3 hprov_t3 Htok_t3 Hun_t3 at t3 with hbb0, hft3, hsz_p
  std_sl_hl hlive pt4 idt4 hprov_t4 Htok_t4 Hun_t4 at t4 with hbb0, hft4, hsz_p
  std_sl_hl hlive pt5 idt5 hprov_t5 Htok_t5 Hun_t5 at t5 with hbb0, hft5, hsz_p
  std_load_un_hb hwide hlive Hun_t5 Hp1 Hpt5 with hbb0, hft5, hf1, hwf_nn, hno_nn
  iapply (std_live_wp_call_1 hwide env TermPost tid _ (callers ++ [caller_fr]) _ up _ asPtrName stdFnPtrTy
    func.calling_convention t5 t4 b3 ub0 asPtrFn asPtrPtr pt5 pt4 stdNonNullThinTy stdNonNullThinTy stdThinRawTy (ln 1) _
    (fun args => iprop(⌜args = [(.Ptr (thin_ptr.widen none), stdNonNullThinTy)] ∧
      SpecInt.inBounds thin_ptr.addr .Unsigned (Target.ptrSize T) = true ∧ thin_ptr.addr ≠ 0⌝))
    (fun rv => iprop(⌜rv = .Ptr (thin_ptr.widen none)⌝)))
  { exact hbb0 }; { rfl }; { rfl }; { exact hft5 }; { exact hlive.get (by live_mem) }; { exact hwf_nn }; { exact hno_nn }
  { exact hft4 }; { exact hlive.get (by live_mem) }
  { exact has_ptr }; { exact has_from }; { exact has_wf }; { exact has_vsz }; { exact has_conv }; { exact has_ret }
  { exact std_abi_self_rawPtr .None (Or.inl rfl) }; { exact has_args }; { exact has_a1 }
  { exact std_abi_self_nonNull .None (Or.inl rfl) }
  inext; isplitl [Hun_t4]; { iexact Hun_t4 }; isplitl [Hpt5]; { iexact Hpt5 }
  isplitr; { ipureintro; exact ⟨rfl, hinb, hnz⟩ }; isplitr; { iexact Has }
  iintro %rv4 %hrv4 #Hvt4 Hpt4 Hpt5_un; subst hrv4
  dsimp only [StackFrame.jumpToBlock]
  std_goto_hb hbb3
  std_sd_un_hb hlive Htok_t5 Hpt5_un at t5 with hbb1, hft5
  iapply (std_live_wp_assign_transmute_rawPtr_uninit hwide)
  { exact hbb1 }; { rfl }; { rfl }; { exact hft3 }; { exact hlive.get (by live_mem) }
  { exact hft4 }; { exact hlive.get (by live_mem) }; { exact hwf_thin }; { exact hwf_thin }
  { rfl }; { rfl }; { rfl }; { rfl }; { intro tn; simp }; { simp }; { exact hinb }
  inext; isplitl [Hun_t3]; { iexact Hun_t3 }; isplitl [Hpt4]; { iexact Hpt4 }; iintro Hpt3 Hpt4
  std_load_un_hb hwide hlive Hun_t2 Hpt3 Hpt2 with hbb1, hft2, hft3, hwf_thin, hno_thin
  std_sd_hb hlive Htok_t4 Hpt4 at t4 with hbb1, hft4
  iapply (std_live_wp_assign_transmute_rawPtr_to_nonNull_uninit hwide)
  { exact hbb1 }; { rfl }; { rfl }; { exact hf0 }; { exact hlive.get (by live_mem) }
  { exact hft2 }; { exact hlive.get (by live_mem) }; { exact hwf_nn }; { exact hwf_thin }
  { rfl }; { rfl }; { exact hinb }; { exact hnz }
  inext; isplitl [Hun0]; { iexact Hun0 }; isplitl [Hpt2]; { iexact Hpt2 }; iintro Hp0 Hpt2
  std_sd_hb hlive Htok_t3 Hpt3 at t3 with hbb1, hft3
  std_sd_hb hlive Htok_t2 Hpt2 at t2 with hbb1, hft2
  std_ret1_hb hwide hlive Htok0 Hp0 Htok1 Hp1 Hdst Hcont with hbb1, hret, hrl0, hlay_nn, hwf_nn, hno_nn,
    id1, (Value.Ptr (thin_ptr.widen none)), stdNonNullThinTy, hf1, hlay_nn, hprov1
  ipureintro; rfl

end StdUBPtr

end LLBC.Showcases
