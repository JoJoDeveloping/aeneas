/-
  Standard Alloc `Box<T>` Drop & DropGlue WP Specifications (`Showcases/StdBoxWP.lean`).

  Re-exports `Proofs.LLBC.Showcases.StdBoxAllocWP` (`exchange_malloc`, `ManuallyDrop::new`,
  `Box::into_raw`, `Box::from_raw`, `Box::new`) and provides the `Drop` / `DropGlue`
  `live_fn_spec` combinators matching the exact Charon `0.1.340` monomorphized CFGs:

  - `Box::drop` (`arc mono #35`, `containers mono #36`, `bbs=24`).
  - `Box<T>::DropGlue` (`arc mono #20`, `containers mono #23`, `bbs=15`) for leaf non-`Drop`
    pointee types (`u64`, `ArcInner<u64>`).
-/

import Proofs.LLBC.Showcases.StdBoxAllocWP

set_option autoImplicit false
set_option relaxedAutoImplicit false

local stepindex Nat

namespace LLBC.Showcases

open _root_.Iris _root_.Iris.Std _root_.Iris.Algebra _root_.Iris.BI _root_.Iris.ProofMode
open _root_.IrisITree
open _root_.Specr _root_.MiniRust _root_.MiniRust.Iris
open _root_.LLBC _root_.LLBC.IrisExt

/-! ## Section 4: `Box::drop` & `Box<T>::DropGlue` -/

section DropAndDropGlue

private theorem box_abi_self_unit : checkAbiCompatibility unitTy unitTy = .ret true := by
  unfold unitTy; rw [checkAbiCompatibility.eq_def]; simp [TupleHeadLayout.headSizeAndAlign, checkFieldsAbi.eq_def]; rfl

private theorem box_abi_self_rawTuple
    (rawTy allocTy : Ty) (hdLay allocHead : TupleHeadLayout) (off1 : Offset)
    (hbr : rawTy = .Tuple [(Size.ZERO, nonNullTy .None), (off1, allocTy)] hdLay none)
    (hal : allocTy = .Tuple [] allocHead none) :
    checkAbiCompatibility rawTy rawTy = .ret true := by
  have hcomp_nn : checkAbiCompatibility (nonNullTy .None) (nonNullTy .None) = .ret true := by
    unfold nonNullTy; rw [checkAbiCompatibility.eq_def]; dsimp only; rw [checkAbiCompatibility.eq_def]; dsimp only; rw [checkAbiCompatibility.eq_def]; rfl
  have hcomp_al : checkAbiCompatibility allocTy allocTy = .ret true := by
    rw [hal]; cases ha : allocHead.headSizeAndAlign with | mk sa aa =>
    have hs : (sa == sa) = true := by rcases sa with ⟨n⟩; exact beq_self_eq_true n
    have halign : (aa == aa) = true := by rcases aa with ⟨n⟩; exact beq_self_eq_true n
    rw [checkAbiCompatibility.eq_def]; simp only [ha, Option.isNone_none, assertM, List.length_nil, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte, Bind.bind, Pure.pure]
    rw [checkFieldsAbi.eq_def]; simp only [Pure.pure, hs, halign]; rfl
  rw [hbr]; cases hb : hdLay.headSizeAndAlign with | mk sb ab =>
  have hs : (sb == sb) = true := by rcases sb with ⟨n⟩; exact beq_self_eq_true n
  have halign : (ab == ab) = true := by rcases ab with ⟨n⟩; exact beq_self_eq_true n
  have hsz_z : (Size.ZERO != Size.ZERO) = false := by decide
  have hoff_z : (off1 != off1) = false := by rw [bne]; rw [show (off1 == off1) = true from by rcases off1 with ⟨n⟩; exact beq_self_eq_true n]; rfl
  rw [checkAbiCompatibility.eq_def]; simp only [hb, Option.isNone_none, assertM, List.length_cons, List.length_nil, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte, Bind.bind, Pure.pure]
  rw [checkFieldsAbi.eq_def]; simp only [hsz_z, Bool.false_eq_true, ↓reduceIte, hcomp_nn, Bind.bind, Specr.ITree.bind, Bool.not_true]
  rw [checkFieldsAbi.eq_def]; simp only [hoff_z, Bool.false_eq_true, ↓reduceIte, hcomp_al, Bind.bind, Specr.ITree.bind, Bool.not_true]
  rw [checkFieldsAbi.eq_def]; simp only [Pure.pure, hs, halign]; rfl

private theorem box_call_3_ptr1 {T : Type} [Target T] {hlc : HasLC} {GF : BundledGFunctors}
    [InvGS_gen hlc GF] [BasicMemGS T GF] [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF] (hwide : Target.WidePtrWf T)
    (env : GlobalEnv (BasicMem T)) (TermPost : TerminationInfo → IProp GF) (tid : ThreadId) (exits : BbName → Thread (BasicMem T) → IProp GF)
    (callers : SpecList (StackFrame (BasicMem T))) (caller_fr : StackFrame (BasicMem T)) (up : SpecList (ThinPointer (BasicProvenance Unit)))
    (blk : BasicBlock) (fnName : FnName) (fnPtrTy : Ty) (conv : CallingConvention)
    (arg1Loc arg2Loc arg3Loc retLoc : LocalName) (nb : BbName) (ub : Option BbName) (callee : Function)
    (fnPtr arg1Ptr arg2Ptr arg3Ptr retPtr : ThinPointer (BasicProvenance Unit))
    (arg1_ty arg2_ty arg3_ty cal_arg1_ty cal_arg2_ty cal_arg3_ty ret_ty : Ty) (arg1Cal arg2Cal arg3Cal : LocalName) (arg1Val arg2Val arg3Val : MrValue)
    (D1 P_pre : IProp GF) (Pre : SpecList (MrValue × Ty) → IProp GF) (Post : MrValue → IProp GF)
    (hbb : caller_fr.func.blocks.get caller_fr.next_block = some blk) (hlen : (caller_fr.next_stmt == blk.statements.len) = true)
    (hterm : blk.terminator = .Call (.Constant (.FnPointer fnName) fnPtrTy) conv [.InPlace (.Local arg1Loc), .InPlace (.Local arg2Loc), .InPlace (.Local arg3Loc)] (.Local retLoc) (some nb) ub)
    (hfty_1 : caller_fr.func.locals.get arg1Loc = some arg1_ty) (hget_1 : caller_fr.locals.get arg1Loc = some arg1Ptr) (hwf_1 : arg1_ty.Wf T env.prog)
    (hd1 : D1 ⊢ WPi embedLangStep tid (ExceptT.run (env.checkValueDerefLang arg1Val arg1_ty)) @> langH T (threadWP env TermPost) NoErrPost; ⊤{{ _u, D1 }})
    (hfty_2 : caller_fr.func.locals.get arg2Loc = some arg2_ty) (hget_2 : caller_fr.locals.get arg2Loc = some arg2Ptr) (hwf_2 : arg2_ty.Wf T env.prog) (hno_2 : arg2_ty.hasNoSafePtrs = true)
    (hfty_3 : caller_fr.func.locals.get arg3Loc = some arg3_ty) (hget_3 : caller_fr.locals.get arg3Loc = some arg3Ptr) (hwf_3 : arg3_ty.Wf T env.prog) (hno_3 : arg3_ty.hasNoSafePtrs = true)
    (hfty_ret : caller_fr.func.locals.get retLoc = some ret_ty) (hget_ret : caller_fr.locals.get retLoc = some retPtr)
    (hfn_ptr : env.fn_ptrs.get fnName = some fnPtr) (hfn_from : (env.fnFromPtr (.Ptr (fnPtr.widen none))).run = .ret (.ok callee))
    (hwf_fn : Function.Wf T callee env.prog) (hvsz : Function.localsValidSize T callee = true) (hconv : conv = callee.calling_convention)
    (hcal_ret : callee.locals.get callee.ret = some ret_ty) (hret_compat : checkAbiCompatibility ret_ty ret_ty = .ret true) (hargs : callee.args = [arg1Cal, arg2Cal, arg3Cal])
    (hcal_1 : callee.locals.get arg1Cal = some cal_arg1_ty) (hcompat_1 : checkAbiCompatibility arg1_ty cal_arg1_ty = .ret true)
    (hcal_2 : callee.locals.get arg2Cal = some cal_arg2_ty) (hcompat_2 : checkAbiCompatibility arg2_ty cal_arg2_ty = .ret true)
    (hcal_3 : callee.locals.get arg3Cal = some cal_arg3_ty) (hcompat_3 : checkAbiCompatibility arg3_ty cal_arg3_ty = .ret true)
    (hpack : P_pre ∗ D1 ⊢ Pre [(arg1Val, arg1_ty), (arg2Val, arg2_ty), (arg3Val, arg3_ty)]) :
    ▷ (live_place_pts_uninit T env { ptr := retPtr.widen none, aligned := true } (.own 1) ret_ty ∗
        live_place_pts T env { ptr := arg1Ptr.widen none, aligned := true } (.own 1) arg1Val arg1_ty ∗ D1 ∗
        live_place_pts T env { ptr := arg2Ptr.widen none, aligned := true } (.own 1) arg2Val arg2_ty ∗
        live_place_pts T env { ptr := arg3Ptr.widen none, aligned := true } (.own 1) arg3Val arg3_ty ∗ P_pre ∗ live_fn_spec env TermPost callee Pre Post ∗
        (∀ ret_val, Post ret_val -∗ val_valid T env ret_val ret_ty -∗
          live_place_pts T env { ptr := retPtr.widen none, aligned := true } (.own 1) ret_val ret_ty -∗
          live_place_pts_uninit T env { ptr := arg1Ptr.widen none, aligned := true } (.own 1) arg1_ty -∗
          live_place_pts_uninit T env { ptr := arg2Ptr.widen none, aligned := true } (.own 1) arg2_ty -∗
          live_place_pts_uninit T env { ptr := arg3Ptr.widen none, aligned := true } (.own 1) arg3_ty -∗
          cfg_region_wp env TermPost tid exits { stack := callers ++ [caller_fr.jumpToBlock nb], state := .Enabled, unwind_payloads := up })) ⊢
      cfg_region_wp env TermPost tid exits { stack := callers ++ [caller_fr], state := .Enabled, unwind_payloads := up } := by
  iintro ⟨Hret, Ha1, HD1, Ha2, Ha3, HP, Hfn, Hk⟩
  let Q : IProp GF := iprop(live_place_pts_uninit T env { ptr := arg1Ptr.widen none, aligned := true } (.own 1) arg1_ty ∗ live_place_pts_uninit T env { ptr := arg2Ptr.widen none, aligned := true } (.own 1) arg2_ty ∗ live_place_pts_uninit T env { ptr := arg3Ptr.widen none, aligned := true } (.own 1) arg3_ty)
  iapply (live_wp_call_frame hwide env TermPost tid exits callers caller_fr up blk fnName fnPtrTy conv [.InPlace (.Local arg1Loc), .InPlace (.Local arg2Loc), .InPlace (.Local arg3Loc)] retLoc nb ub callee fnPtr retPtr ret_ty ret_ty Pre Post
    hbb hlen hterm hfty_ret hget_ret hfn_ptr hfn_from hwf_fn hvsz hconv hcal_ret rfl hret_compat iprop(live_place_pts T env { ptr := arg1Ptr.widen none, aligned := true } (.own 1) arg1Val arg1_ty ∗ D1 ∗ live_place_pts T env { ptr := arg2Ptr.widen none, aligned := true } (.own 1) arg2Val arg2_ty ∗ live_place_pts T env { ptr := arg3Ptr.widen none, aligned := true } (.own 1) arg3Val arg3_ty ∗ P_pre) Q [(arg1Val, arg1_ty), (arg2Val, arg2_ty), (arg3Val, arg3_ty)] ?_ (by rw [hargs]; rfl) ?_)
  · iintro ⟨Ha1, HD1, Ha2, Ha3, Hp⟩
    iapply (evalArgsWP_inPlace_local_ptr env TermPost tid arg1Loc [ArgumentExpr.InPlace (.Local arg2Loc), ArgumentExpr.InPlace (.Local arg3Loc)] callers caller_fr up arg1_ty arg1Ptr arg1Val D1 hfty_1 hget_1 hwf_1 hd1)
    isplitl [Ha1]; { iexact Ha1 }; isplitl [HD1]; { iexact HD1 }; iintro Hu1 #Hv1 HD1'
    iapply (evalArgsWP_inPlace_local_noSafePtrs env TermPost tid arg2Loc [ArgumentExpr.InPlace (.Local arg3Loc)] callers caller_fr up arg2_ty arg2Ptr arg2Val hfty_2 hget_2 hwf_2 hno_2)
    isplitl [Ha2]; { iexact Ha2 }; iintro Hu2 #Hv2
    iapply (evalArgsWP_inPlace_local_noSafePtrs env TermPost tid arg3Loc [] callers caller_fr up arg3_ty arg3Ptr arg3Val hfty_3 hget_3 hwf_3 hno_3)
    isplitl [Ha3]; { iexact Ha3 }; iintro Hu3 #Hv3; dsimp only [evalArgsWP, listSep]
    isplitr; · ipureintro; exact ⟨rfl, rfl⟩
    isplitr; · { isplitr; { iexact Hv1 }; isplitr; { iexact Hv2 }; isplitr; { iexact Hv3 }; iempintro }
    isplitl [Hp HD1']; · iapply hpack; iframe Hp HD1'
    dsimp only [Q]; iframe Hu1 Hu2 Hu3
  · intro loc cval cty hc; rw [hargs] at hc; simp at hc; rcases hc with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
    · exact ⟨cal_arg1_ty, hcal_1, hcompat_1, hwf_1⟩
    · exact ⟨cal_arg2_ty, hcal_2, hcompat_2, hwf_2⟩
    · exact ⟨cal_arg3_ty, hcal_3, hcompat_3, hwf_3⟩
  · inext; isplitl [Hret]; { iexact Hret }; isplitl [Ha1 HD1 Ha2 Ha3 HP]; { iframe Ha1 HD1 Ha2 Ha3 HP }; isplitl [Hfn]; { iexact Hfn }
    iintro %rv ⟨Hu1, Hu2, Hu3⟩ Hp Hr; icases live_place_pts_extract_val_valid env _ _ rv ret_ty $$ Hr with ⟨Hr, #Hv⟩; iapply Hk $$ Hp Hv Hr Hu1 Hu2 Hu3

private theorem box_pack_liveMutRefD {T : Type} [Target T] {hlc : HasLC} {GF : BundledGFunctors}
    [InvGS_gen hlc GF] [BasicMemGS T GF] (env : GlobalEnv (BasicMem T)) (boxTy : Ty) (sz : Size)
    (p : MrPlace) (v : MrValue) (Back : MrValue → IProp GF) :
    live_place_pts T env p (.own 1) v boxTy -∗ live_place_inbounds T p sz -∗
      (∀ v', live_place_pts T env p (.own 1) v' boxTy ∗ live_place_inbounds T p sz ={⊤}=∗ Back v') -∗
      liveMutRefD T env boxTy sz p v Back := by
  unfold liveMutRefD mutRefHandle; iintro Hp #Hi Hb
  isplitl [Hp]; { isplitl [Hp]; { iexact Hp }; iexact Hi }; iexact Hb

private theorem box_drop_opt_validate_noSafe {T : Type} [Target T] {hlc : HasLC} {GF : BundledGFunctors}
    [InvGS_gen hlc GF] [BasicMemGS T GF] [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF]
    (hwide : Target.WidePtrWf T) (env : GlobalEnv (BasicMem T)) (TermPost : TerminationInfo → IProp GF)
    (tid : ThreadId) (exits : BbName → Thread (BasicMem T) → IProp GF)
    (callers : SpecList (StackFrame (BasicMem T))) (fr : StackFrame (BasicMem T))
    (up : SpecList (ThinPointer (BasicProvenance Unit)))
    (retag : Bool) (pre post : SpecList Statement) (term : Terminator) (kind : BbKind)
    (loc : LocalName) (ty : Ty) (p : ThinPointer (BasicProvenance Unit)) (v : MrValue)
    (hblk : fr.func.blocks.get fr.next_block = some ⟨pre ++ (if retag then [.Validate (.Local loc) false] else []) ++ post, term, kind⟩)
    (hn : fr.next_stmt = pre.length) (hfloc : fr.func.locals.get loc = some ty) (hloc : fr.locals.get loc = some p)
    (hwf : ty.Wf T env.prog) (hno : ty.hasNoSafePtrs = true) :
    (live_place_pts T env { ptr := p.widen none, aligned := true } (.own 1) v ty ∗
      (live_place_pts T env { ptr := p.widen none, aligned := true } (.own 1) v ty -∗
        cfg_region_wp env TermPost tid exits { stack := callers ++ [{ fr with next_stmt := pre.length + (if retag then 1 else 0) }], state := .Enabled, unwind_payloads := up })) ⊢
      cfg_region_wp env TermPost tid exits { stack := callers ++ [fr], state := .Enabled, unwind_payloads := up } := by
  iintro ⟨Hp, Hk⟩; cases retag
  · have hfr : ({ fr with next_stmt := pre.length + if false = true then 1 else 0 } : StackFrame (BasicMem T)) = fr := by cases fr; dsimp at hn ⊢; rw [hn]; rfl
    rw [hfr]; iapply Hk $$ Hp
  · simp only [ite_true] at hblk ⊢
    have hne : (fr.next_stmt == SpecList.len (pre ++ [Statement.Validate (PlaceExpr.Local loc) false] ++ post)) = false := by rw [hn]; simp [SpecList.len]; omega
    have hidx : SpecList.indexAtM (pre ++ [Statement.Validate (PlaceExpr.Local loc) false] ++ post) fr.next_stmt = ITree.ret (Statement.Validate (PlaceExpr.Local loc) false) := by
      rw [hn, List.append_assoc]; simp [SpecList.indexAtM, assertM, Option.unwrapM]; rfl
    iapply (live_wp_validate_local_noSafePtrs hwide env TermPost tid exits callers fr up _ loc false ty p v hblk hne hidx hfloc hloc hwf hno)
    inext; isplitl [Hp]; { iexact Hp }; iintro Hp; rw [← hn]; iapply Hk $$ Hp

private theorem box_mutRefD_widen_eq {T : Type} [Target T] {hlc : HasLC} {GF : BundledGFunctors}
    [InvGS_gen hlc GF] [BasicMemGS T GF] (env : GlobalEnv (BasicMem T)) (boxTy : Ty) (sz : Size)
    (p : MrPlace) (tp : ThinPointer (BasicProvenance Unit)) (hp : Pointer (BasicProvenance Unit))
    (Back : MrValue → IProp GF) (heq : tp.widen none = hp) :
    liveMutRefD T env boxTy sz p (.Ptr (tp.widen none)) Back ⊢@{IProp GF} liveMutRefD T env boxTy sz p (.Ptr hp) Back := by
  rw [heq]

private theorem box_drop_dealloc_tail {T : Type} [Target T]
    {hlc : HasLC} {GF : BundledGFunctors} [InvGS_gen hlc GF] [BasicMemGS T GF] [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF]
    (hwide : Target.WidePtrWf T) (env : GlobalEnv (BasicMem T)) (TermPost : TerminationInfo → IProp GF) (func : Function)
    (t2 t3 t7 t10 t11 t12 t15 : LocalName) (b_dealloc b_ret nb : BbName) (ub : Option BbName)
    (boxTy boxRawTy : Ty) (boxPointee : PointeeInfo) (sz : Size) (d : Int)
    (tid : ThreadId) (callers : SpecList (StackFrame (BasicMem T))) (caller_fr : StackFrame (BasicMem T))
    (up : SpecList (ThinPointer (BasicProvenance Unit))) (caller_ret_ptr ret_ptr p1 pt2 pt3 pt7 pt10 pt11 pt12 pt15 : ThinPointer (BasicProvenance Unit))
    (p_box heapPtr : Pointer (BasicProvenance Unit)) (id0 id1 id2 id3 id7 id10 id11 id12 id15 : AllocId)
    (Back : MrValue → IProp GF) (locals : SpecMap LocalName (ThinPointer (BasicProvenance Unit)))
    (hwf : func.Wf T env.prog) (hret : func.ret = ln 0)
    (ht_ge : ∀ t ∈ [t2, t3, t7, t10, t11, t12, t15], compare (ln 2) t ≠ .gt)
    (ht_nodup : [ln 0, ln 1, t2, t3, t7, t10, t11, t12, t15].Nodup)
    (hf0 : func.locals.get (ln 0) = some unitTy) (hf1 : func.locals.get (ln 1) = some (mutRefTy boxPointee))
    (hft2 : func.locals.get t2 = some boxRawTy) (hft3 : func.locals.get t3 = some stdLayoutTy) (hft7 : func.locals.get t7 = some .Bool)
    (hft10 : func.locals.get t10 = some unitTy) (hft11 : func.locals.get t11 = some stdGlobalRefTy)
    (hft12 : func.locals.get t12 = some stdNonNullThinTy) (hft15 : func.locals.get t15 = some stdLayoutTy)
    (hbx_lay : boxPointee.layout = .Sized (Target.ptrSize T) (Target.ptrAlign T))
    (hlay_br : boxRawTy.layout? T = some (.Sized (Target.ptrSize T) (Target.ptrAlign T)))
    (hprov0 : ret_ptr.provenance = some (id0, ())) (hprov1 : p1.provenance = some (id1, ()))
    (hprov2 : pt2.provenance = some (id2, ())) (hprov3 : pt3.provenance = some (id3, ())) (hprov7 : pt7.provenance = some (id7, ()))
    (hprov10 : pt10.provenance = some (id10, ())) (hprov11 : pt11.provenance = some (id11, ()))
    (hprov12 : pt12.provenance = some (id12, ())) (hprov15 : pt15.provenance = some (id15, ()))
    (hbbDealloc : func.blocks.get b_dealloc = some ⟨[.StorageDead t15, .StorageDead t12, .StorageDead t11, .StorageDead t10, .Assign (.Local (ln 0)) (.Tuple [] unitTy)], .Goto b_ret, .Regular⟩)
    (hbbRet : func.blocks.get b_ret = some ⟨[.StorageDead t7, .StorageDead t3, .StorageDead t2], .Return, .Regular⟩)
    (hlive : LiveLocals (ln 2) locals [(t15, pt15), (t12, pt12), (t11, pt11), (t10, pt10), (t7, pt7), (t3, pt3), (t2, pt2), (ln 0, ret_ptr), (ln 1, p1)]) :
    let p_bx : MrPlace := { ptr := p_box, aligned := true }
    (stackSlotTok T id0 .Stack ret_ptr.addr Size.ZERO Align.ONE ∗ live_place_pts_uninit T env { ptr := ret_ptr.widen none, aligned := true } (.own 1) unitTy ∗
      stackSlotTok T id1 .Stack p1.addr (Target.ptrSize T) (Target.ptrAlign T) ∗ live_place_pts T env { ptr := p1.widen none, aligned := true } (.own 1) (.Ptr p_box) (mutRefTy boxPointee) ∗
      stackSlotTok T id2 .Stack pt2.addr (Target.ptrSize T) (Target.ptrAlign T) ∗ live_place_pts T env { ptr := pt2.widen none, aligned := true } (.own 1) (.Tuple [.Ptr (heapPtr.thin_pointer.widen none), .Tuple []]) boxRawTy ∗
      stackSlotTok T id3 .Stack pt3.addr ⟨16⟩ ⟨3⟩ ∗ live_place_pts T env { ptr := pt3.widen none, aligned := true } (.own 1) (stdLayoutVal sz.bytes d) stdLayoutTy ∗
      stackSlotTok T id7 .Stack pt7.addr ⟨1⟩ ⟨0⟩ ∗ live_place_pts T env { ptr := pt7.widen none, aligned := true } (.own 1) (.Bool true) .Bool ∗
      stackSlotTok T id10 .Stack pt10.addr Size.ZERO Align.ONE ∗ live_place_pts T env { ptr := pt10.widen none, aligned := true } (.own 1) (.Tuple []) unitTy ∗
      stackSlotTok T id11 .Stack pt11.addr (Target.ptrSize T) (Target.ptrAlign T) ∗ live_place_pts_uninit T env { ptr := pt11.widen none, aligned := true } (.own 1) stdGlobalRefTy ∗
      stackSlotTok T id12 .Stack pt12.addr (Target.ptrSize T) (Target.ptrAlign T) ∗ live_place_pts_uninit T env { ptr := pt12.widen none, aligned := true } (.own 1) stdNonNullThinTy ∗
      stackSlotTok T id15 .Stack pt15.addr ⟨16⟩ ⟨3⟩ ∗ live_place_pts_uninit T env { ptr := pt15.widen none, aligned := true } (.own 1) stdLayoutTy ∗
      liveMutRefD T env boxTy (Target.ptrSize T) p_bx (.Ptr heapPtr) Back ∗
      live_place_pts_uninit T env { ptr := caller_ret_ptr.widen none, aligned := true } (.own 1) unitTy ∗
      (∀ ret_val caller_th', ⌜({ stack := callers ++ [caller_fr], state := .Enabled, unwind_payloads := up } : Thread (BasicMem T)).jumpToBlock nb = .ret caller_th'⌝ -∗ (⌜ret_val = .Tuple []⌝ ∗ liveMutRefD T env boxTy (Target.ptrSize T) p_bx (.Ptr heapPtr) Back) -∗ live_place_pts T env { ptr := caller_ret_ptr.widen none, aligned := true } (.own 1) ret_val unitTy -∗ threadWP env TermPost tid caller_th')) ⊢
      cfg_region_wp env TermPost tid (fun _ _ => iprop(False)) { stack := (callers ++ [caller_fr]) ++ [⟨func, locals, .BackToCaller (some nb) ub caller_ret_ptr, b_dealloc, 0, ()⟩], state := .Enabled, unwind_payloads := up } := by
  intro p_bx
  have hne01 : ln 0 ≠ ln 1 := by decide
  have hne02 := box_nodup_get_ne ht_nodup 0 2 (by simp) (by simp) (by decide); have hne12 := box_nodup_get_ne ht_nodup 1 2 (by simp) (by simp) (by decide)
  have hne03 := box_nodup_get_ne ht_nodup 0 3 (by simp) (by simp) (by decide); have hne13 := box_nodup_get_ne ht_nodup 1 3 (by simp) (by simp) (by decide); have hne23 := box_nodup_get_ne ht_nodup 2 3 (by simp) (by simp) (by decide)
  have hne07 := box_nodup_get_ne ht_nodup 0 4 (by simp) (by simp) (by decide); have hne17 := box_nodup_get_ne ht_nodup 1 4 (by simp) (by simp) (by decide); have hne27 := box_nodup_get_ne ht_nodup 2 4 (by simp) (by simp) (by decide); have hne37 := box_nodup_get_ne ht_nodup 3 4 (by simp) (by simp) (by decide)
  have hne0_10 := box_nodup_get_ne ht_nodup 0 5 (by simp) (by simp) (by decide); have hne1_10 := box_nodup_get_ne ht_nodup 1 5 (by simp) (by simp) (by decide); have hne2_10 := box_nodup_get_ne ht_nodup 2 5 (by simp) (by simp) (by decide); have hne3_10 := box_nodup_get_ne ht_nodup 3 5 (by simp) (by simp) (by decide); have hne7_10 := box_nodup_get_ne ht_nodup 4 5 (by simp) (by simp) (by decide)
  have hne0_11 := box_nodup_get_ne ht_nodup 0 6 (by simp) (by simp) (by decide); have hne1_11 := box_nodup_get_ne ht_nodup 1 6 (by simp) (by simp) (by decide); have hne2_11 := box_nodup_get_ne ht_nodup 2 6 (by simp) (by simp) (by decide); have hne3_11 := box_nodup_get_ne ht_nodup 3 6 (by simp) (by simp) (by decide); have hne7_11 := box_nodup_get_ne ht_nodup 4 6 (by simp) (by simp) (by decide); have hne10_11 := box_nodup_get_ne ht_nodup 5 6 (by simp) (by simp) (by decide)
  have hne0_12 := box_nodup_get_ne ht_nodup 0 7 (by simp) (by simp) (by decide); have hne1_12 := box_nodup_get_ne ht_nodup 1 7 (by simp) (by simp) (by decide); have hne2_12 := box_nodup_get_ne ht_nodup 2 7 (by simp) (by simp) (by decide); have hne3_12 := box_nodup_get_ne ht_nodup 3 7 (by simp) (by simp) (by decide); have hne7_12 := box_nodup_get_ne ht_nodup 4 7 (by simp) (by simp) (by decide); have hne10_12 := box_nodup_get_ne ht_nodup 5 7 (by simp) (by simp) (by decide); have hne11_12 := box_nodup_get_ne ht_nodup 6 7 (by simp) (by simp) (by decide)
  have hne0_15 := box_nodup_get_ne ht_nodup 0 8 (by simp) (by simp) (by decide); have hne1_15 := box_nodup_get_ne ht_nodup 1 8 (by simp) (by simp) (by decide); have hne2_15 := box_nodup_get_ne ht_nodup 2 8 (by simp) (by simp) (by decide); have hne3_15 := box_nodup_get_ne ht_nodup 3 8 (by simp) (by simp) (by decide); have hne7_15 := box_nodup_get_ne ht_nodup 4 8 (by simp) (by simp) (by decide); have hne10_15 := box_nodup_get_ne ht_nodup 5 8 (by simp) (by simp) (by decide); have hne11_15 := box_nodup_get_ne ht_nodup 6 8 (by simp) (by simp) (by decide); have hne12_15 := box_nodup_get_ne ht_nodup 7 8 (by simp) (by simp) (by decide)
  have ht2_ge := ht_ge t2 (by simp); have ht3_ge := ht_ge t3 (by simp); have ht7_ge := ht_ge t7 (by simp); have ht10_ge := ht_ge t10 (by simp); have ht11_ge := ht_ge t11 (by simp); have ht12_ge := ht_ge t12 (by simp); have ht15_ge := ht_ge t15 (by simp)
  have hwf0 : unitTy.Wf T env.prog := (Function.wf_locals_get hwf hf0).1; have hwf1 : (mutRefTy boxPointee).Wf T env.prog := (Function.wf_locals_get hwf hf1).1
  have hno_u : unitTy.hasNoSafePtrs = true := by simp [unitTy, Ty.hasNoSafePtrs, Ty.hasNoSafePtrsFields]
  have hlay0 : unitTy.layout? T = some (.Sized Size.ZERO Align.ONE) := box_unitTy_layout? T
  have hlay1 : (mutRefTy boxPointee).layout? T = some (.Sized (Target.ptrSize T) (Target.ptrAlign T)) := by unfold mutRefTy Ty.layout?; simp [PtrType.metaKind, LayoutStrategy.metaKind, hbx_lay]; rw [show ((PointerMetaKind.None == PointerMetaKind.None) : Bool) = true from rfl]; simp
  have hlay3 : stdLayoutTy.layout? T = some (.Sized ⟨16⟩ ⟨3⟩) := stdLayoutTy_layout? T
  have hlay7 : Ty.Bool.layout? T = some (.Sized ⟨1⟩ ⟨0⟩) := rfl
  have hlay11 : stdGlobalRefTy.layout? T = some (.Sized (Target.ptrSize T) (Target.ptrAlign T)) := by unfold stdGlobalRefTy shrRefTy; exact box_ptr_layout?_none (.Ref .Immutable unitPointee) rfl
  have hlay12 : stdNonNullThinTy.layout? T = some (.Sized (Target.ptrSize T) (Target.ptrAlign T)) := rfl
  iintro ⟨Htok0, Hun0, Htok1, Hp1, Htok2, Hpt2, Htok3, Hpt3, Htok7, Hpt7, Htok10, Hpt10, Htok11, Hun11', Htok12, Hun12', Htok15, Hun15', Hbox, HdstU, Hcont⟩
  std_sd_un_hb hlive Htok15 Hun15' at t15 with hbbDealloc, hft15
  std_sd_un_hb hlive Htok12 Hun12' at t12 with hbbDealloc, hft12
  std_sd_un_hb hlive Htok11 Hun11' at t11 with hbbDealloc, hft11
  std_sd_hb hlive Htok10 Hpt10 at t10 with hbbDealloc, hft10
  iapply (std_live_wp_assign_unitTuple_uninit hwide env TermPost tid (fun _ _ => iprop(False)) (callers ++ [caller_fr]) _ up _ (ln 0) ret_ptr)
  { exact hbbDealloc }; { rfl }; { rfl }; { exact hf0 }; { exact hlive.get (by live_mem) }; { exact hwf0 }
  inext; isplitl [Hun0]; { iexact Hun0 }; iintro Hp0
  std_goto_hb hbbDealloc
  dsimp only [StackFrame.jumpToBlock]
  std_sd_hb hlive Htok7 Hpt7 at t7 with hbbRet, hft7
  std_sd_hb hlive Htok3 Hpt3 at t3 with hbbRet, hft3
  std_sd_hb hlive Htok2 Hpt2 at t2 with hbbRet, hft2
  have hperm_ret := hlive.perm_ret (ret := ln 0) (ptr := ret_ptr) [(ln 1, p1)] (by live_mem) (by rw [std_removeLocal_cons_eq, std_removeLocal_cons_ne hne01.symm, std_removeLocal_nil])
  rw [← hret] at hperm_ret
  let Post_bd : MrValue → IProp GF := fun rv => iprop(⌜rv = .Tuple []⌝ ∗ liveMutRefD T env boxTy (Target.ptrSize T) p_bx (.Ptr heapPtr) Back)
  iapply (live_wp_return_fn_live hwide env TermPost tid (fun _ _ => iprop(False)) caller_fr _ callers up _ nb ub caller_ret_ptr ret_ptr unitTy (.Tuple []) id0 Size.ZERO Align.ONE [(ln 1, p1)] Post_bd)
  { exact hbbRet }; { rfl }; { rfl }; { rfl }; { rw [hret]; exact hf0 }; { rw [hret]; exact hlive.get (by live_mem) }; { exact hperm_ret }; { exact hprov0 }; { exact hlay0 }; { exact hwf0 }; { exact hno_u }
  isplitl [Htok0]; { iexact Htok0 }; isplitl [Hp0]; { iexact Hp0 }; isplitl [HdstU]; { iexact HdstU }; isplitl [Hcont]; { iexact Hcont }
  isplitr [Hbox]
  · dsimp only [StackFrame.jumpToBlock, listSep]
    isplitl [Htok1 Hp1]; · iapply (live_local_slot_res_of_pts env func (ln 1) p1 id1 (Target.ptrSize T) (Target.ptrAlign T) (.Ptr p_box) (mutRefTy boxPointee) hf1 hlay1 hprov1); isplitl [Htok1]; { iexact Htok1 }; iexact Hp1
    · iempintro
  · isplitr; { ipureintro; rfl }; iexact Hbox

private theorem box_drop_from_tail {T : Type} [Target T]
    {hlc : HasLC} {GF : BundledGFunctors} [InvGS_gen hlc GF] [BasicMemGS T GF] [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF]
    (hwide : Target.WidePtrWf T) (env : GlobalEnv (BasicMem T)) (TermPost : TerminationInfo → IProp GF) (func deallocFn : Function) (deallocName : FnName)
    (t2 t3 t7 t10 t11 t12 t13 t15 c_da1 c_da2 c_da3 : LocalName)
    (b_from w6 b_dealloc b_ret nb : BbName) (uw6 ub : Option BbName) (w6_stmts : List Statement) (retagLay : Bool)
    (boxTy elemTy boxRawTy u8BoxRawTy : Ty) (boxPointee : PointeeInfo) (sz : Size) (al : Align) (d : Int)
    (tid : ThreadId) (callers : SpecList (StackFrame (BasicMem T))) (caller_fr : StackFrame (BasicMem T))
    (up : SpecList (ThinPointer (BasicProvenance Unit))) (caller_ret_ptr ret_ptr p1 pt2 pt3 pt7 pt10 pt11 pt12 pt13 : ThinPointer (BasicProvenance Unit))
    (p_box heapPtr : Pointer (BasicProvenance Unit)) (deallocPtr : ThinPointer (BasicProvenance Unit))
    (id0 id1 id2 id3 id7 id10 id11 id12 id13 aid : AllocId) (Back : MrValue → IProp GF) (locals : SpecMap LocalName (ThinPointer (BasicProvenance Unit)))
    (hwf : func.Wf T env.prog) (hret : func.ret = ln 0) (ht_ge : ∀ t ∈ [t2, t3, t7, t10, t11, t12, t13, t15], compare (ln 2) t ≠ .gt)
    (ht_nodup : [ln 0, ln 1, t2, t3, t7, t10, t11, t12, t13, t15].Nodup)
    (hf0 : func.locals.get (ln 0) = some unitTy) (hf1 : func.locals.get (ln 1) = some (mutRefTy boxPointee))
    (hft2 : func.locals.get t2 = some boxRawTy) (hft3 : func.locals.get t3 = some stdLayoutTy) (hft7 : func.locals.get t7 = some .Bool)
    (hft10 : func.locals.get t10 = some unitTy) (hft11 : func.locals.get t11 = some stdGlobalRefTy) (hft12 : func.locals.get t12 = some stdNonNullThinTy)
    (hft13 : func.locals.get t13 = some u8BoxRawTy) (hft15 : func.locals.get t15 = some stdLayoutTy)
    (hbx_lay : boxPointee.layout = .Sized (Target.ptrSize T) (Target.ptrAlign T))
    (hlay_br : boxRawTy.layout? T = some (.Sized (Target.ptrSize T) (Target.ptrAlign T)))
    (hlay_u8br : u8BoxRawTy.layout? T = some (.Sized (Target.ptrSize T) (Target.ptrAlign T)))
    (hprov0 : ret_ptr.provenance = some (id0, ())) (hprov1 : p1.provenance = some (id1, ()))
    (hprov2 : pt2.provenance = some (id2, ())) (hprov3 : pt3.provenance = some (id3, ())) (hprov7 : pt7.provenance = some (id7, ()))
    (hprov10 : pt10.provenance = some (id10, ())) (hprov11 : pt11.provenance = some (id11, ()))
    (hprov12 : pt12.provenance = some (id12, ())) (hprov13 : pt13.provenance = some (id13, ()))
    (hpbox_meta : p_box.metadata = none) (hheap_eq : heapPtr.thin_pointer.widen none = heapPtr)
    (hbbFrom : func.blocks.get b_from = some ⟨[.StorageDead t13, .StorageLive t15, .Assign (.Local t15) (.Load (.Local t3))] ++ (if retagLay then [.Validate (.Local t15) false] else []), .Call (.Constant (.FnPointer deallocName) stdFnPtrTy) func.calling_convention [.InPlace (.Local t11), .InPlace (.Local t12), .InPlace (.Local t15)] (.Local t10) (some w6) uw6, .Regular⟩)
    (hbbW6 : func.blocks.get w6 = some ⟨w6_stmts, .Goto b_dealloc, .Regular⟩) (hw6 : w6_stmts = [] ∨ w6_stmts = [.Validate (.Local t10) false])
    (hbbDealloc : func.blocks.get b_dealloc = some ⟨[.StorageDead t15, .StorageDead t12, .StorageDead t11, .StorageDead t10, .Assign (.Local (ln 0)) (.Tuple [] unitTy)], .Goto b_ret, .Regular⟩)
    (hbbRet : func.blocks.get b_ret = some ⟨[.StorageDead t7, .StorageDead t3, .StorageDead t2], .Return, .Regular⟩)
    (hda_ptr : env.fn_ptrs.get deallocName = some deallocPtr) (hda_from : (env.fnFromPtr (.Ptr (deallocPtr.widen none))).run = .ret (.ok deallocFn))
    (hda_wf : Function.Wf T deallocFn env.prog) (hda_vsz : deallocFn.localsValidSize T = true) (hda_conv : func.calling_convention = deallocFn.calling_convention)
    (hda_ret : deallocFn.locals.get deallocFn.ret = some unitTy) (hda_args : deallocFn.args = [c_da1, c_da2, c_da3])
    (hda_a1 : deallocFn.locals.get c_da1 = some stdGlobalRefTy) (hda_a2 : deallocFn.locals.get c_da2 = some stdNonNullThinTy) (hda_a3 : deallocFn.locals.get c_da3 = some stdLayoutTy)
    (hlive : LiveLocals (ln 2) locals [(t13, pt13), (t12, pt12), (t11, pt11), (t10, pt10), (t7, pt7), (t3, pt3), (t2, pt2), (ln 0, ret_ptr), (ln 1, p1)]) :
    let hpPlace : MrPlace := { ptr := heapPtr, aligned := true }; let p_bx : MrPlace := { ptr := p_box, aligned := true }
    ((∀ p_g, live_fn_spec env TermPost deallocFn (fun args => iprop(⌜args = [(.Ptr p_g, stdGlobalRefTy), (.Ptr (heapPtr.thin_pointer.widen none), stdNonNullThinTy), (stdLayoutVal sz.bytes d, stdLayoutTy)] ∧ p_g.metadata = none⌝ ∗ live_place_pts T env { ptr := p_g, aligned := true } (.own 1) (.Tuple []) unitTy ∗ live_place_inbounds T { ptr := p_g, aligned := true } ⟨0⟩ ∗ stackSlotTok T aid .Heap heapPtr.thin_pointer.addr sz al ∗ live_place_pts_uninit T env { ptr := heapPtr.thin_pointer.widen none, aligned := true } (.own 1) elemTy)) (fun rv => iprop(⌜rv = .Tuple []⌝ ∗ live_place_pts T env { ptr := p_g, aligned := true } (.own 1) (.Tuple []) unitTy ∗ live_place_inbounds T { ptr := p_g, aligned := true } ⟨0⟩))) ∗
      stackSlotTok T id0 .Stack ret_ptr.addr Size.ZERO Align.ONE ∗ live_place_pts_uninit T env { ptr := ret_ptr.widen none, aligned := true } (.own 1) unitTy ∗
      stackSlotTok T id1 .Stack p1.addr (Target.ptrSize T) (Target.ptrAlign T) ∗ live_place_pts T env { ptr := p1.widen none, aligned := true } (.own 1) (.Ptr p_box) (mutRefTy boxPointee) ∗
      stackSlotTok T id2 .Stack pt2.addr (Target.ptrSize T) (Target.ptrAlign T) ∗ live_place_pts T env { ptr := pt2.widen none, aligned := true } (.own 1) (.Tuple [.Ptr (heapPtr.thin_pointer.widen none), .Tuple []]) boxRawTy ∗
      stackSlotTok T id3 .Stack pt3.addr ⟨16⟩ ⟨3⟩ ∗ live_place_pts T env { ptr := pt3.widen none, aligned := true } (.own 1) (stdLayoutVal sz.bytes d) stdLayoutTy ∗
      stackSlotTok T id7 .Stack pt7.addr ⟨1⟩ ⟨0⟩ ∗ live_place_pts T env { ptr := pt7.widen none, aligned := true } (.own 1) (.Bool true) .Bool ∗
      stackSlotTok T id10 .Stack pt10.addr Size.ZERO Align.ONE ∗ live_place_pts_uninit T env { ptr := pt10.widen none, aligned := true } (.own 1) unitTy ∗
      stackSlotTok T id11 .Stack pt11.addr (Target.ptrSize T) (Target.ptrAlign T) ∗ live_place_pts T env { ptr := pt11.widen none, aligned := true } (.own 1) (.Ptr (p_box.thin_pointer.widen none)) stdGlobalRefTy ∗
      stackSlotTok T id12 .Stack pt12.addr (Target.ptrSize T) (Target.ptrAlign T) ∗ live_place_pts T env { ptr := pt12.widen none, aligned := true } (.own 1) (.Ptr (heapPtr.thin_pointer.widen none)) stdNonNullThinTy ∗
      stackSlotTok T id13 .Stack pt13.addr (Target.ptrSize T) (Target.ptrAlign T) ∗ live_place_pts_uninit T env { ptr := pt13.widen none, aligned := true } (.own 1) u8BoxRawTy ∗
      liveMutRefD T env boxTy (Target.ptrSize T) p_bx (.Ptr heapPtr) Back ∗ live_place_pts T env p_bx (.own 1) (.Tuple []) unitTy ∗
      stackSlotTok T aid .Heap heapPtr.thin_pointer.addr sz al ∗ live_place_pts_uninit T env hpPlace (.own 1) elemTy ∗
      live_place_pts_uninit T env { ptr := caller_ret_ptr.widen none, aligned := true } (.own 1) unitTy ∗
      (∀ ret_val caller_th', ⌜({ stack := callers ++ [caller_fr], state := .Enabled, unwind_payloads := up } : Thread (BasicMem T)).jumpToBlock nb = .ret caller_th'⌝ -∗ (⌜ret_val = .Tuple []⌝ ∗ liveMutRefD T env boxTy (Target.ptrSize T) p_bx (.Ptr heapPtr) Back) -∗ live_place_pts T env { ptr := caller_ret_ptr.widen none, aligned := true } (.own 1) ret_val unitTy -∗ threadWP env TermPost tid caller_th')) ⊢
      cfg_region_wp env TermPost tid (fun _ _ => iprop(False)) { stack := (callers ++ [caller_fr]) ++ [⟨func, locals, .BackToCaller (some nb) ub caller_ret_ptr, b_from, 0, ()⟩], state := .Enabled, unwind_payloads := up } := by
  intro hpPlace p_bx
  have hne01 : ln 0 ≠ ln 1 := by decide
  have hne02 := box_nodup_get_ne ht_nodup 0 2 (by simp) (by simp) (by decide); have hne12 := box_nodup_get_ne ht_nodup 1 2 (by simp) (by simp) (by decide)
  have hne03 := box_nodup_get_ne ht_nodup 0 3 (by simp) (by simp) (by decide); have hne13 := box_nodup_get_ne ht_nodup 1 3 (by simp) (by simp) (by decide); have hne23 := box_nodup_get_ne ht_nodup 2 3 (by simp) (by simp) (by decide)
  have hne07 := box_nodup_get_ne ht_nodup 0 4 (by simp) (by simp) (by decide); have hne17 := box_nodup_get_ne ht_nodup 1 4 (by simp) (by simp) (by decide); have hne27 := box_nodup_get_ne ht_nodup 2 4 (by simp) (by simp) (by decide); have hne37 := box_nodup_get_ne ht_nodup 3 4 (by simp) (by simp) (by decide)
  have hne0_10 := box_nodup_get_ne ht_nodup 0 5 (by simp) (by simp) (by decide); have hne1_10 := box_nodup_get_ne ht_nodup 1 5 (by simp) (by simp) (by decide); have hne2_10 := box_nodup_get_ne ht_nodup 2 5 (by simp) (by simp) (by decide); have hne3_10 := box_nodup_get_ne ht_nodup 3 5 (by simp) (by simp) (by decide); have hne7_10 := box_nodup_get_ne ht_nodup 4 5 (by simp) (by simp) (by decide)
  have hne0_11 := box_nodup_get_ne ht_nodup 0 6 (by simp) (by simp) (by decide); have hne1_11 := box_nodup_get_ne ht_nodup 1 6 (by simp) (by simp) (by decide); have hne2_11 := box_nodup_get_ne ht_nodup 2 6 (by simp) (by simp) (by decide); have hne3_11 := box_nodup_get_ne ht_nodup 3 6 (by simp) (by simp) (by decide); have hne7_11 := box_nodup_get_ne ht_nodup 4 6 (by simp) (by simp) (by decide); have hne10_11 := box_nodup_get_ne ht_nodup 5 6 (by simp) (by simp) (by decide)
  have hne0_12 := box_nodup_get_ne ht_nodup 0 7 (by simp) (by simp) (by decide); have hne1_12 := box_nodup_get_ne ht_nodup 1 7 (by simp) (by simp) (by decide); have hne2_12 := box_nodup_get_ne ht_nodup 2 7 (by simp) (by simp) (by decide); have hne3_12 := box_nodup_get_ne ht_nodup 3 7 (by simp) (by simp) (by decide); have hne7_12 := box_nodup_get_ne ht_nodup 4 7 (by simp) (by simp) (by decide); have hne10_12 := box_nodup_get_ne ht_nodup 5 7 (by simp) (by simp) (by decide); have hne11_12 := box_nodup_get_ne ht_nodup 6 7 (by simp) (by simp) (by decide)
  have hne0_13 := box_nodup_get_ne ht_nodup 0 8 (by simp) (by simp) (by decide); have hne1_13 := box_nodup_get_ne ht_nodup 1 8 (by simp) (by simp) (by decide); have hne2_13 := box_nodup_get_ne ht_nodup 2 8 (by simp) (by simp) (by decide); have hne3_13 := box_nodup_get_ne ht_nodup 3 8 (by simp) (by simp) (by decide); have hne7_13 := box_nodup_get_ne ht_nodup 4 8 (by simp) (by simp) (by decide); have hne10_13 := box_nodup_get_ne ht_nodup 5 8 (by simp) (by simp) (by decide); have hne11_13 := box_nodup_get_ne ht_nodup 6 8 (by simp) (by simp) (by decide); have hne12_13 := box_nodup_get_ne ht_nodup 7 8 (by simp) (by simp) (by decide)
  have hne0_15 := box_nodup_get_ne ht_nodup 0 9 (by simp) (by simp) (by decide); have hne1_15 := box_nodup_get_ne ht_nodup 1 9 (by simp) (by simp) (by decide); have hne2_15 := box_nodup_get_ne ht_nodup 2 9 (by simp) (by simp) (by decide); have hne3_15 := box_nodup_get_ne ht_nodup 3 9 (by simp) (by simp) (by decide); have hne7_15 := box_nodup_get_ne ht_nodup 4 9 (by simp) (by simp) (by decide); have hne10_15 := box_nodup_get_ne ht_nodup 5 9 (by simp) (by simp) (by decide); have hne11_15 := box_nodup_get_ne ht_nodup 6 9 (by simp) (by simp) (by decide); have hne12_15 := box_nodup_get_ne ht_nodup 7 9 (by simp) (by simp) (by decide)
  have ht2_ge := ht_ge t2 (by simp); have ht3_ge := ht_ge t3 (by simp); have ht7_ge := ht_ge t7 (by simp); have ht10_ge := ht_ge t10 (by simp); have ht11_ge := ht_ge t11 (by simp); have ht12_ge := ht_ge t12 (by simp); have ht13_ge := ht_ge t13 (by simp); have ht15_ge := ht_ge t15 (by simp)
  have hwf0 : unitTy.Wf T env.prog := (Function.wf_locals_get hwf hf0).1; have hwf1 : (mutRefTy boxPointee).Wf T env.prog := (Function.wf_locals_get hwf hf1).1
  have hwf3 : stdLayoutTy.Wf T env.prog := (Function.wf_locals_get hwf hft3).1; have hwf11 : stdGlobalRefTy.Wf T env.prog := (Function.wf_locals_get hwf hft11).1
  have hwf12 : stdNonNullThinTy.Wf T env.prog := (Function.wf_locals_get hwf hft12).1
  have hno_nn : stdNonNullThinTy.hasNoSafePtrs = true := stdNonNullThinTy_hasNoSafePtrs; have hno_lay : stdLayoutTy.hasNoSafePtrs = true := stdLayoutTy_hasNoSafePtrs
  have hno_u : unitTy.hasNoSafePtrs = true := by simp [unitTy, Ty.hasNoSafePtrs, Ty.hasNoSafePtrsFields]
  have hlay0 : unitTy.layout? T = some (.Sized Size.ZERO Align.ONE) := box_unitTy_layout? T
  have hlay1 : (mutRefTy boxPointee).layout? T = some (.Sized (Target.ptrSize T) (Target.ptrAlign T)) := by unfold mutRefTy Ty.layout?; simp [PtrType.metaKind, LayoutStrategy.metaKind, hbx_lay]; rw [show ((PointerMetaKind.None == PointerMetaKind.None) : Bool) = true from rfl]; simp
  have hlay3 : stdLayoutTy.layout? T = some (.Sized ⟨16⟩ ⟨3⟩) := stdLayoutTy_layout? T
  have hlay7 : Ty.Bool.layout? T = some (.Sized ⟨1⟩ ⟨0⟩) := rfl
  have hsz3 := ty_wf_layout_sized_validSize T env.prog stdLayoutTy _ _ hwf3 hlay3
  have hcompat_nn : checkAbiCompatibility stdNonNullThinTy stdNonNullThinTy = .ret true := by unfold stdNonNullThinTy; rw [checkAbiCompatibility.eq_def]; dsimp only; rw [checkAbiCompatibility.eq_def]; dsimp only; rw [checkAbiCompatibility.eq_def]; rfl
  have hcompat_g : checkAbiCompatibility stdGlobalRefTy stdGlobalRefTy = .ret true := std_abi_self_ref_global
  have hcompat_lay : checkAbiCompatibility stdLayoutTy stdLayoutTy = .ret true := std_abi_self_layout
  have hcompat_u : checkAbiCompatibility unitTy unitTy = .ret true := box_abi_self_unit
  iintro ⟨#HdaFn, Htok0, Hun0, Htok1, Hp1, Htok2, Hpt2, Htok3, Hpt3, Htok7, Hpt7, Htok10, Hun10, Htok11, Hpt11, Htok12, Hpt12, Htok13, Hun13', Hbox, Hp_u, Htok_heap, Hun_heap, HdstU, Hcont⟩
  have hp_u_inb : ⊢@{IProp GF} live_place_inbounds T p_bx ⟨0⟩ := by unfold live_place_inbounds; simp only [Size.bytesNat, ↓reduceIte]; itrivial
  have hbbFrom_l : func.blocks.get b_from = some ⟨([.StorageDead t13, .StorageLive t15, .Assign (.Local t15) (.Load (.Local t3))] ++ (if retagLay then [.Validate (.Local t15) false] else [])) ++ [], .Call (.Constant (.FnPointer deallocName) stdFnPtrTy) func.calling_convention [.InPlace (.Local t11), .InPlace (.Local t12), .InPlace (.Local t15)] (.Local t10) (some w6) uw6, .Regular⟩ := by simpa [List.append_nil] using hbbFrom
  std_sd_un_hb hlive Htok13 Hun13' at t13 with hbbFrom_l, hft13
  std_sl_hl hlive pt15 id15 hprov15 Htok15 Hun15 at t15 with hbbFrom_l, hft15, hsz3
  iapply (live_wp_assign_load_local_uninit hwide env TermPost tid (fun _ _ => iprop(False)) (callers ++ [caller_fr]) _ up _ t15 t3 stdLayoutTy pt15 pt3 (.own 1) (stdLayoutVal sz.bytes d))
  { exact hbbFrom_l }; { cases retagLay <;> rfl }; { cases retagLay <;> rfl }; { exact hft15 }; { exact hft3 }; { exact hlive.get (by live_mem) }; { exact hlive.get (by live_mem) }; { exact hwf3 }; { exact hno_lay }
  inext; isplitl [Hun15]; { iexact Hun15 }; isplitl [Hpt3]; { iexact Hpt3 }; iintro Hpt15 Hpt3; dsimp only
  iapply (box_drop_opt_validate_noSafe hwide env TermPost tid (fun _ _ => iprop(False)) (callers ++ [caller_fr]) _ up retagLay [.StorageDead t13, .StorageLive t15, .Assign (.Local t15) (.Load (.Local t3))] [] _ .Regular t15 stdLayoutTy pt15 (stdLayoutVal sz.bytes d))
  { simpa [List.append_nil] using hbbFrom }; { rfl }; { exact hft15 }; { exact hlive.get (by live_mem) }; { exact hwf3 }; { exact hno_lay }
  isplitl [Hpt15]; { iexact Hpt15 }; iintro Hpt15; dsimp only
  let D_da : IProp GF := iprop(live_place_pts T env { ptr := p_box.thin_pointer.widen none, aligned := true } (.own 1) (.Tuple []) unitTy ∗ live_place_inbounds T { ptr := p_box.thin_pointer.widen none, aligned := true } ⟨0⟩)
  let P_da : IProp GF := iprop(stackSlotTok T aid .Heap heapPtr.thin_pointer.addr sz al ∗ live_place_pts_uninit T env { ptr := heapPtr.thin_pointer.widen none, aligned := true } (.own 1) elemTy)
  let Pre_da : SpecList (MrValue × Ty) → IProp GF := fun args => iprop(⌜args = [(.Ptr (p_box.thin_pointer.widen none), stdGlobalRefTy), (.Ptr (heapPtr.thin_pointer.widen none), stdNonNullThinTy), (stdLayoutVal sz.bytes d, stdLayoutTy)] ∧ (p_box.thin_pointer.widen none).metadata = none⌝ ∗ live_place_pts T env { ptr := p_box.thin_pointer.widen none, aligned := true } (.own 1) (.Tuple []) unitTy ∗ live_place_inbounds T { ptr := p_box.thin_pointer.widen none, aligned := true } ⟨0⟩ ∗ stackSlotTok T aid .Heap heapPtr.thin_pointer.addr sz al ∗ live_place_pts_uninit T env { ptr := heapPtr.thin_pointer.widen none, aligned := true } (.own 1) elemTy)
  let Post_da : MrValue → IProp GF := fun rv => iprop(⌜rv = .Tuple []⌝ ∗ live_place_pts T env { ptr := p_box.thin_pointer.widen none, aligned := true } (.own 1) (.Tuple []) unitTy ∗ live_place_inbounds T { ptr := p_box.thin_pointer.widen none, aligned := true } ⟨0⟩)
  have hpbox_eq : ({ ptr := p_box.thin_pointer.widen none, aligned := true } : MrPlace) = p_bx := by dsimp [p_bx]; rcases p_box with ⟨tp, mt⟩; simp at hpbox_meta; subst hpbox_meta; rfl
  iapply (box_call_3_ptr1 hwide env TermPost tid (fun _ _ => iprop(False)) (callers ++ [caller_fr]) _ up _ deallocName stdFnPtrTy func.calling_convention t11 t12 t15 t10 w6 uw6 deallocFn deallocPtr pt11 pt12 pt15 pt10 stdGlobalRefTy stdNonNullThinTy stdLayoutTy stdGlobalRefTy stdNonNullThinTy stdLayoutTy unitTy c_da1 c_da2 c_da3 (.Ptr (p_box.thin_pointer.widen none)) (.Ptr (heapPtr.thin_pointer.widen none)) (stdLayoutVal sz.bytes d) D_da P_da Pre_da Post_da)
  { exact hbbFrom }; { cases retagLay <;> simp [SpecList.len] }; { rfl }; { exact hft11 }; { exact hlive.get (by live_mem) }; { exact hwf11 }
  · iintro ⟨Hp_u, #Hp_u_inb⟩; ihave Hchk := live_checkValueDeref_ptr_sized (threadWP env TermPost) NoErrPost (Ms := ⊤) tid env { ptr := p_box.thin_pointer.widen none, aligned := true } (.own 1) (.Tuple []) unitTy (.Ref .Immutable unitPointee) unitPointee ⟨0⟩ Align.ONE rfl rfl hlay0 $$ [Hp_u Hp_u_inb]
    · isplitl [Hp_u]; { iexact Hp_u }; iexact Hp_u_inb
    · unfold stdGlobalRefTy shrRefTy; dsimp only [D_da]; rw [show (⟨0⟩ : Size) = Size.ZERO from rfl]; iexact Hchk
  { exact hft12 }; { exact hlive.get (by live_mem) }; { exact hwf12 }; { exact hno_nn }
  { exact hft15 }; { exact hlive.get (by live_mem) }; { exact hwf3 }; { exact hno_lay }
  { exact hft10 }; { exact hlive.get (by live_mem) }; { exact hda_ptr }; { exact hda_from }; { exact hda_wf }; { exact hda_vsz }; { exact hda_conv }; { exact hda_ret }; { exact hcompat_u }; { exact hda_args }; { exact hda_a1 }; { exact hcompat_g }; { exact hda_a2 }; { exact hcompat_nn }; { exact hda_a3 }; { exact hcompat_lay }
  · iintro ⟨⟨Htk, Hel⟩, Hp, #Hi⟩; isplitr; { ipureintro; exact ⟨rfl, rfl⟩ }; isplitl [Hp]; { iexact Hp }; isplitr [Htk Hel]; { iexact Hi }; isplitl [Htk]; { iexact Htk }; iexact Hel
  inext; isplitl [Hun10]; { iexact Hun10 }; isplitl [Hpt11]; { iexact Hpt11 }
  isplitl [Hp_u]; · isplitl [Hp_u]; { rw [hpbox_eq]; iexact Hp_u }; rw [hpbox_eq]; iapply hp_u_inb
  isplitl [Hpt12]; { iexact Hpt12 }; isplitl [Hpt15]; { iexact Hpt15 }
  isplitl [Htok_heap Hun_heap]; · isplitl [Htok_heap]; { iexact Htok_heap }; rw [hheap_eq]; iexact Hun_heap
  isplitr; { iapply HdaFn $$ %(p_box.thin_pointer.widen none) }; iintro %rv_d ⟨%hrv_d, _⟩ _ Hpt10 Hun11' Hun12' Hun15'; subst hrv_d; dsimp only [StackFrame.jumpToBlock]
  iapply (box_step_opt_validate_noSafe_goto hwide env TermPost tid (fun _ _ => iprop(False)) (callers ++ [caller_fr]) func _ (.BackToCaller (some nb) ub caller_ret_ptr) up w6 b_dealloc w6_stmts t10 unitTy pt10 (.Tuple []) hbbW6 hw6 hft10 (hlive.get (by live_mem)) hwf0 hno_u)
  inext; isplitl [Hpt10]; { iexact Hpt10 }; iintro Hpt10
  have hnodup_d : [ln 0, ln 1, t2, t3, t7, t10, t11, t12, t15].Nodup := by
    have hsub : [ln 0, ln 1, t2, t3, t7, t10, t11, t12, t15].Sublist [ln 0, ln 1, t2, t3, t7, t10, t11, t12, t13, t15] := by
      repeat first | exact .refl _ | apply List.Sublist.cons_cons | apply List.Sublist.cons
    exact ht_nodup.sublist hsub
  iapply (box_drop_dealloc_tail hwide env TermPost func t2 t3 t7 t10 t11 t12 t15 b_dealloc b_ret nb ub boxTy boxRawTy boxPointee sz d tid callers caller_fr up caller_ret_ptr ret_ptr p1 pt2 pt3 pt7 pt10 pt11 pt12 pt15 p_box heapPtr id0 id1 id2 id3 id7 id10 id11 id12 id15 Back _)
  · exact hwf
  · exact hret
  · intro t ht; exact ht_ge t (by simp at ht ⊢; rcases ht with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp)
  · exact hnodup_d
  · exact hf0
  · exact hf1
  · exact hft2
  · exact hft3
  · exact hft7
  · exact hft10
  · exact hft11
  · exact hft12
  · exact hft15
  · exact hbx_lay
  · exact hlay_br
  · exact hprov0
  · exact hprov1
  · exact hprov2
  · exact hprov3
  · exact hprov7
  · exact hprov10
  · exact hprov11
  · exact hprov12
  · exact hprov15
  · exact hbbDealloc
  · exact hbbRet
  · exact hlive
  iframe Htok0 Hun0 Htok1 Hp1 Htok2 Hpt2 Htok3 Hpt3 Htok7 Hpt7 Htok10 Hpt10 Htok11 Hun11' Htok12 Hun12' Htok15 Hun15' Hbox HdstU Hcont

private theorem box_drop_join_tail {T : Type} [Target T] (hwide : Target.WidePtrWf T)
    {hlc : HasLC} {GF : BundledGFunctors} [InvGS_gen hlc GF] [BasicMemGS T GF] [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF]
    (env : GlobalEnv (BasicMem T)) (TermPost : TerminationInfo → IProp GF) (func castFn fromFn deallocFn : Function) (castName fromName deallocName : FnName)
    (t2 t3 t7 t8 t10 t11 t12 t13 t14 t15 c_cast c_from c_da1 c_da2 c_da3 : LocalName)
    (b_join w4 b_cast w5 b_from w6 b_dealloc b_ret nb : BbName) (uw4 uw5 uw6 ub : Option BbName) (w4_stmts w5_stmts w6_stmts : List Statement) (retagLay : Bool)
    (boxTy elemTy boxRawTy u8BoxRawTy allocTy allocTy_u8 : Ty) (elemPointee boxPointee : PointeeInfo) (hdLay hdLay_u8 allocHead allocHead_u8 : TupleHeadLayout) (off1 off_u8 : Offset)
    (sz : Size) (al : Align) (d : Int) (tid : ThreadId) (callers : SpecList (StackFrame (BasicMem T))) (caller_fr : StackFrame (BasicMem T))
    (up : SpecList (ThinPointer (BasicProvenance Unit))) (caller_ret_ptr ret_ptr p1 pt2 pt3 pt7 pt8 : ThinPointer (BasicProvenance Unit))
    (p_box heapPtr : Pointer (BasicProvenance Unit)) (castPtr fromPtr deallocPtr : ThinPointer (BasicProvenance Unit))
    (id0 id1 id2 id3 id7 id8 : AllocId) (aid : AllocId) (Back : MrValue → IProp GF) (locals : SpecMap LocalName (ThinPointer (BasicProvenance Unit)))
    (hbox : boxTy = stdBoxTy elemPointee) (hmk : elemPointee.layout.metaKind = .None) (hbx_lay : boxPointee.layout = .Sized (Target.ptrSize T) (Target.ptrAlign T))
    (hwf_bx : boxTy.Wf T env.prog)
    (hbr : boxRawTy = .Tuple [(Size.ZERO, nonNullTy .None), (off1, allocTy)] hdLay none) (hal_br : allocTy = .Tuple [] allocHead none)
    (hlay_br : boxRawTy.layout? T = some (.Sized (Target.ptrSize T) (Target.ptrAlign T)))
    (hu8br : u8BoxRawTy = .Tuple [(Size.ZERO, nonNullTy .None), (off_u8, allocTy_u8)] hdLay_u8 none) (hal_u8 : allocTy_u8 = .Tuple [] allocHead_u8 none)
    (hlay_u8br : u8BoxRawTy.layout? T = some (.Sized (Target.ptrSize T) (Target.ptrAlign T)))
    (hwf : func.Wf T env.prog) (hret : func.ret = ln 0) (ht_ge : ∀ t ∈ [t2, t3, t7, t8, t10, t11, t12, t13, t14, t15], compare (ln 2) t ≠ .gt)
    (ht_nodup : [ln 0, ln 1, t2, t3, t7, t8, t10, t11, t12, t13, t14, t15].Nodup)
    (hf0 : func.locals.get (ln 0) = some unitTy) (hf1 : func.locals.get (ln 1) = some (mutRefTy boxPointee))
    (hft2 : func.locals.get t2 = some boxRawTy) (hft3 : func.locals.get t3 = some stdLayoutTy) (hft7 : func.locals.get t7 = some .Bool) (hft8 : func.locals.get t8 = some u64Ty)
    (hft10 : func.locals.get t10 = some unitTy) (hft11 : func.locals.get t11 = some stdGlobalRefTy) (hft12 : func.locals.get t12 = some stdNonNullThinTy)
    (hft13 : func.locals.get t13 = some u8BoxRawTy) (hft14 : func.locals.get t14 = some boxRawTy) (hft15 : func.locals.get t15 = some stdLayoutTy)
    (hprov0 : ret_ptr.provenance = some (id0, ())) (hprov1 : p1.provenance = some (id1, ())) (hprov2 : pt2.provenance = some (id2, ()))
    (hprov3 : pt3.provenance = some (id3, ())) (hprov7 : pt7.provenance = some (id7, ())) (hprov8 : pt8.provenance = some (id8, ()))
    (hpbox_meta : p_box.metadata = none) (hpbox_al : (Target.ptrAlign T).isAligned p_box.thin_pointer.addr = true) (hbx_inh : boxPointee.inhabited = true)
    (hheap_meta : heapPtr.metadata = none) (hheap_pos : 0 < heapPtr.thin_pointer.addr)
    (hheap_al : al.isAligned heapPtr.thin_pointer.addr = true) (hheap_inb : SpecInt.inBounds heapPtr.thin_pointer.addr .Unsigned (Target.ptrSize T) = true)
    (hbbJoin : func.blocks.get b_join = some ⟨[.StorageDead t8, .StorageLive t10, .StorageLive t11, .Assign (.Local t11) (.AddrOf (.Deref (boxRawAddrExpr (ln 1) boxTy) unitTy) (.Ref .Immutable unitPointee)), .StorageLive t12, .StorageLive t13, .StorageLive t14, .Assign (.Local t14) (.Load (.Local t2))], .Call (.Constant (.FnPointer castName) stdFnPtrTy) func.calling_convention [.InPlace (.Local t14)] (.Local t13) (some w4) uw4, .Regular⟩)
    (hbbW4 : func.blocks.get w4 = some ⟨w4_stmts, .Goto b_cast, .Regular⟩) (hw4 : w4_stmts = [] ∨ w4_stmts = [.Validate (.Local t13) false])
    (hbbCast : func.blocks.get b_cast = some ⟨[.StorageDead t14], .Call (.Constant (.FnPointer fromName) stdFnPtrTy) func.calling_convention [.InPlace (.Local t13)] (.Local t12) (some w5) uw5, .Regular⟩)
    (hbbW5 : func.blocks.get w5 = some ⟨w5_stmts, .Goto b_from, .Regular⟩) (hw5 : w5_stmts = [] ∨ w5_stmts = [.Validate (.Local t12) false])
    (hbbFrom : func.blocks.get b_from = some ⟨[.StorageDead t13, .StorageLive t15, .Assign (.Local t15) (.Load (.Local t3))] ++ (if retagLay then [.Validate (.Local t15) false] else []), .Call (.Constant (.FnPointer deallocName) stdFnPtrTy) func.calling_convention [.InPlace (.Local t11), .InPlace (.Local t12), .InPlace (.Local t15)] (.Local t10) (some w6) uw6, .Regular⟩)
    (hbbW6 : func.blocks.get w6 = some ⟨w6_stmts, .Goto b_dealloc, .Regular⟩) (hw6 : w6_stmts = [] ∨ w6_stmts = [.Validate (.Local t10) false])
    (hbbDealloc : func.blocks.get b_dealloc = some ⟨[.StorageDead t15, .StorageDead t12, .StorageDead t11, .StorageDead t10, .Assign (.Local (ln 0)) (.Tuple [] unitTy)], .Goto b_ret, .Regular⟩)
    (hbbRet : func.blocks.get b_ret = some ⟨[.StorageDead t7, .StorageDead t3, .StorageDead t2], .Return, .Regular⟩)
    (hc_ptr : env.fn_ptrs.get castName = some castPtr) (hc_from : (env.fnFromPtr (.Ptr (castPtr.widen none))).run = .ret (.ok castFn))
    (hc_wf : Function.Wf T castFn env.prog) (hc_vsz : castFn.localsValidSize T = true) (hc_conv : func.calling_convention = castFn.calling_convention)
    (hc_ret : castFn.locals.get castFn.ret = some u8BoxRawTy) (hc_args : castFn.args = [c_cast]) (hc_a0 : castFn.locals.get c_cast = some boxRawTy)
    (hf_ptr : env.fn_ptrs.get fromName = some fromPtr) (hf_from : (env.fnFromPtr (.Ptr (fromPtr.widen none))).run = .ret (.ok fromFn))
    (hf_wf : Function.Wf T fromFn env.prog) (hf_vsz : fromFn.localsValidSize T = true) (hf_conv : func.calling_convention = fromFn.calling_convention)
    (hf_ret : fromFn.locals.get fromFn.ret = some stdNonNullThinTy) (hf_args : fromFn.args = [c_from]) (hf_a0 : fromFn.locals.get c_from = some u8BoxRawTy)
    (hda_ptr : env.fn_ptrs.get deallocName = some deallocPtr) (hda_from : (env.fnFromPtr (.Ptr (deallocPtr.widen none))).run = .ret (.ok deallocFn))
    (hda_wf : Function.Wf T deallocFn env.prog) (hda_vsz : deallocFn.localsValidSize T = true) (hda_conv : func.calling_convention = deallocFn.calling_convention)
    (hda_ret : deallocFn.locals.get deallocFn.ret = some unitTy) (hda_args : deallocFn.args = [c_da1, c_da2, c_da3])
    (hda_a1 : deallocFn.locals.get c_da1 = some stdGlobalRefTy) (hda_a2 : deallocFn.locals.get c_da2 = some stdNonNullThinTy) (hda_a3 : deallocFn.locals.get c_da3 = some stdLayoutTy)
    (hlive : LiveLocals (ln 2) locals [(t8, pt8), (t7, pt7), (t3, pt3), (t2, pt2), (ln 0, ret_ptr), (ln 1, p1)]) :
    let hpPlace : MrPlace := { ptr := heapPtr, aligned := true }; let p_bx : MrPlace := { ptr := p_box, aligned := true }
    (live_fn_spec env TermPost castFn (fun args => iprop(⌜args = [(.Tuple [.Ptr (heapPtr.thin_pointer.widen none), .Tuple []], boxRawTy)] ∧ SpecInt.inBounds heapPtr.thin_pointer.addr .Unsigned (Target.ptrSize T) = true ∧ heapPtr.thin_pointer.addr ≠ 0⌝)) (fun rv => iprop(⌜rv = .Tuple [.Ptr (heapPtr.thin_pointer.widen none), .Tuple []]⌝)) ∗
      live_fn_spec env TermPost fromFn (fun args => iprop(⌜args = [(.Tuple [.Ptr (heapPtr.thin_pointer.widen none), .Tuple []], u8BoxRawTy)] ∧ SpecInt.inBounds heapPtr.thin_pointer.addr .Unsigned (Target.ptrSize T) = true ∧ heapPtr.thin_pointer.addr ≠ 0⌝)) (fun rv => iprop(⌜rv = .Ptr (heapPtr.thin_pointer.widen none)⌝)) ∗
      (∀ p_g, live_fn_spec env TermPost deallocFn (fun args => iprop(⌜args = [(.Ptr p_g, stdGlobalRefTy), (.Ptr (heapPtr.thin_pointer.widen none), stdNonNullThinTy), (stdLayoutVal sz.bytes d, stdLayoutTy)] ∧ p_g.metadata = none⌝ ∗ live_place_pts T env { ptr := p_g, aligned := true } (.own 1) (.Tuple []) unitTy ∗ live_place_inbounds T { ptr := p_g, aligned := true } ⟨0⟩ ∗ stackSlotTok T aid .Heap heapPtr.thin_pointer.addr sz al ∗ live_place_pts_uninit T env { ptr := heapPtr.thin_pointer.widen none, aligned := true } (.own 1) elemTy)) (fun rv => iprop(⌜rv = .Tuple []⌝ ∗ live_place_pts T env { ptr := p_g, aligned := true } (.own 1) (.Tuple []) unitTy ∗ live_place_inbounds T { ptr := p_g, aligned := true } ⟨0⟩))) ∗
      stackSlotTok T id0 .Stack ret_ptr.addr Size.ZERO Align.ONE ∗ live_place_pts_uninit T env { ptr := ret_ptr.widen none, aligned := true } (.own 1) unitTy ∗
      stackSlotTok T id1 .Stack p1.addr (Target.ptrSize T) (Target.ptrAlign T) ∗ live_place_pts T env { ptr := p1.widen none, aligned := true } (.own 1) (.Ptr p_box) (mutRefTy boxPointee) ∗
      stackSlotTok T id2 .Stack pt2.addr (Target.ptrSize T) (Target.ptrAlign T) ∗ live_place_pts T env { ptr := pt2.widen none, aligned := true } (.own 1) (.Tuple [.Ptr (heapPtr.thin_pointer.widen none), .Tuple []]) boxRawTy ∗
      stackSlotTok T id3 .Stack pt3.addr ⟨16⟩ ⟨3⟩ ∗ live_place_pts T env { ptr := pt3.widen none, aligned := true } (.own 1) (stdLayoutVal sz.bytes d) stdLayoutTy ∗
      stackSlotTok T id7 .Stack pt7.addr ⟨1⟩ ⟨0⟩ ∗ live_place_pts T env { ptr := pt7.widen none, aligned := true } (.own 1) (.Bool true) .Bool ∗
      stackSlotTok T id8 .Stack pt8.addr ⟨8⟩ (min ⟨3⟩ (Target.intMaxAlign T)) ∗ live_place_pts T env { ptr := pt8.widen none, aligned := true } (.own 1) (.Int sz.bytes) u64Ty ∗
      liveMutRefD T env boxTy (Target.ptrSize T) p_bx (.Ptr heapPtr) Back ∗ stackSlotTok T aid .Heap heapPtr.thin_pointer.addr sz al ∗ live_place_pts_uninit T env hpPlace (.own 1) elemTy ∗
      live_place_pts_uninit T env { ptr := caller_ret_ptr.widen none, aligned := true } (.own 1) unitTy ∗
      (∀ ret_val caller_th', ⌜({ stack := callers ++ [caller_fr], state := .Enabled, unwind_payloads := up } : Thread (BasicMem T)).jumpToBlock nb = .ret caller_th'⌝ -∗ (⌜ret_val = .Tuple []⌝ ∗ liveMutRefD T env boxTy (Target.ptrSize T) p_bx (.Ptr heapPtr) Back) -∗ live_place_pts T env { ptr := caller_ret_ptr.widen none, aligned := true } (.own 1) ret_val unitTy -∗ threadWP env TermPost tid caller_th')) ⊢
      cfg_region_wp env TermPost tid (fun _ _ => iprop(False)) { stack := (callers ++ [caller_fr]) ++ [⟨func, locals, .BackToCaller (some nb) ub caller_ret_ptr, b_join, 0, ()⟩], state := .Enabled, unwind_payloads := up } := by
  intro hpPlace p_bx
  have hheap_eq : heapPtr.thin_pointer.widen none = heapPtr := by cases heapPtr; simp at hheap_meta; subst hheap_meta; rfl
  have hne01 : ln 0 ≠ ln 1 := by decide
  have hne02 := box_nodup_get_ne ht_nodup 0 2 (by simp) (by simp) (by decide); have hne12 := box_nodup_get_ne ht_nodup 1 2 (by simp) (by simp) (by decide); have hne03 := box_nodup_get_ne ht_nodup 0 3 (by simp) (by simp) (by decide); have hne13 := box_nodup_get_ne ht_nodup 1 3 (by simp) (by simp) (by decide); have hne23 := box_nodup_get_ne ht_nodup 2 3 (by simp) (by simp) (by decide)
  have hne07 := box_nodup_get_ne ht_nodup 0 4 (by simp) (by simp) (by decide); have hne17 := box_nodup_get_ne ht_nodup 1 4 (by simp) (by simp) (by decide); have hne27 := box_nodup_get_ne ht_nodup 2 4 (by simp) (by simp) (by decide); have hne37 := box_nodup_get_ne ht_nodup 3 4 (by simp) (by simp) (by decide); have hne08 := box_nodup_get_ne ht_nodup 0 5 (by simp) (by simp) (by decide)
  have hne18 := box_nodup_get_ne ht_nodup 1 5 (by simp) (by simp) (by decide); have hne28 := box_nodup_get_ne ht_nodup 2 5 (by simp) (by simp) (by decide); have hne38 := box_nodup_get_ne ht_nodup 3 5 (by simp) (by simp) (by decide); have hne78 := box_nodup_get_ne ht_nodup 4 5 (by simp) (by simp) (by decide); have hne0_10 := box_nodup_get_ne ht_nodup 0 6 (by simp) (by simp) (by decide)
  have hne1_10 := box_nodup_get_ne ht_nodup 1 6 (by simp) (by simp) (by decide); have hne2_10 := box_nodup_get_ne ht_nodup 2 6 (by simp) (by simp) (by decide); have hne3_10 := box_nodup_get_ne ht_nodup 3 6 (by simp) (by simp) (by decide); have hne7_10 := box_nodup_get_ne ht_nodup 4 6 (by simp) (by simp) (by decide); have hne0_11 := box_nodup_get_ne ht_nodup 0 7 (by simp) (by simp) (by decide)
  have hne1_11 := box_nodup_get_ne ht_nodup 1 7 (by simp) (by simp) (by decide); have hne2_11 := box_nodup_get_ne ht_nodup 2 7 (by simp) (by simp) (by decide); have hne3_11 := box_nodup_get_ne ht_nodup 3 7 (by simp) (by simp) (by decide); have hne7_11 := box_nodup_get_ne ht_nodup 4 7 (by simp) (by simp) (by decide); have hne10_11 := box_nodup_get_ne ht_nodup 6 7 (by simp) (by simp) (by decide)
  have hne0_12 := box_nodup_get_ne ht_nodup 0 8 (by simp) (by simp) (by decide); have hne1_12 := box_nodup_get_ne ht_nodup 1 8 (by simp) (by simp) (by decide); have hne2_12 := box_nodup_get_ne ht_nodup 2 8 (by simp) (by simp) (by decide); have hne3_12 := box_nodup_get_ne ht_nodup 3 8 (by simp) (by simp) (by decide); have hne7_12 := box_nodup_get_ne ht_nodup 4 8 (by simp) (by simp) (by decide)
  have hne10_12 := box_nodup_get_ne ht_nodup 6 8 (by simp) (by simp) (by decide); have hne11_12 := box_nodup_get_ne ht_nodup 7 8 (by simp) (by simp) (by decide); have hne0_13 := box_nodup_get_ne ht_nodup 0 9 (by simp) (by simp) (by decide); have hne1_13 := box_nodup_get_ne ht_nodup 1 9 (by simp) (by simp) (by decide); have hne2_13 := box_nodup_get_ne ht_nodup 2 9 (by simp) (by simp) (by decide)
  have hne3_13 := box_nodup_get_ne ht_nodup 3 9 (by simp) (by simp) (by decide); have hne7_13 := box_nodup_get_ne ht_nodup 4 9 (by simp) (by simp) (by decide); have hne10_13 := box_nodup_get_ne ht_nodup 6 9 (by simp) (by simp) (by decide); have hne11_13 := box_nodup_get_ne ht_nodup 7 9 (by simp) (by simp) (by decide); have hne12_13 := box_nodup_get_ne ht_nodup 8 9 (by simp) (by simp) (by decide)
  have hne0_14 := box_nodup_get_ne ht_nodup 0 10 (by simp) (by simp) (by decide); have hne1_14 := box_nodup_get_ne ht_nodup 1 10 (by simp) (by simp) (by decide); have hne2_14 := box_nodup_get_ne ht_nodup 2 10 (by simp) (by simp) (by decide); have hne3_14 := box_nodup_get_ne ht_nodup 3 10 (by simp) (by simp) (by decide); have hne7_14 := box_nodup_get_ne ht_nodup 4 10 (by simp) (by simp) (by decide)
  have hne10_14 := box_nodup_get_ne ht_nodup 6 10 (by simp) (by simp) (by decide); have hne11_14 := box_nodup_get_ne ht_nodup 7 10 (by simp) (by simp) (by decide); have hne12_14 := box_nodup_get_ne ht_nodup 8 10 (by simp) (by simp) (by decide); have hne13_14 := box_nodup_get_ne ht_nodup 9 10 (by simp) (by simp) (by decide); have hne0_15 := box_nodup_get_ne ht_nodup 0 11 (by simp) (by simp) (by decide)
  have hne1_15 := box_nodup_get_ne ht_nodup 1 11 (by simp) (by simp) (by decide); have hne2_15 := box_nodup_get_ne ht_nodup 2 11 (by simp) (by simp) (by decide); have hne3_15 := box_nodup_get_ne ht_nodup 3 11 (by simp) (by simp) (by decide); have hne7_15 := box_nodup_get_ne ht_nodup 4 11 (by simp) (by simp) (by decide); have hne10_15 := box_nodup_get_ne ht_nodup 6 11 (by simp) (by simp) (by decide)
  have hne11_15 := box_nodup_get_ne ht_nodup 7 11 (by simp) (by simp) (by decide); have hne12_15 := box_nodup_get_ne ht_nodup 8 11 (by simp) (by simp) (by decide)
  have ht2_ge := ht_ge t2 (by simp); have ht3_ge := ht_ge t3 (by simp); have ht7_ge := ht_ge t7 (by simp); have ht8_ge := ht_ge t8 (by simp)
  have ht10_ge := ht_ge t10 (by simp); have ht11_ge := ht_ge t11 (by simp); have ht12_ge := ht_ge t12 (by simp); have ht13_ge := ht_ge t13 (by simp); have ht14_ge := ht_ge t14 (by simp); have ht15_ge := ht_ge t15 (by simp)
  have hwf0 : unitTy.Wf T env.prog := (Function.wf_locals_get hwf hf0).1; have hwf1 : (mutRefTy boxPointee).Wf T env.prog := (Function.wf_locals_get hwf hf1).1
  have hwf2 : boxRawTy.Wf T env.prog := (Function.wf_locals_get hwf hft2).1; have hwf3 : stdLayoutTy.Wf T env.prog := (Function.wf_locals_get hwf hft3).1
  have hwf7 : Ty.Bool.Wf T env.prog := (Function.wf_locals_get hwf hft7).1; have hwf8 : u64Ty.Wf T env.prog := (Function.wf_locals_get hwf hft8).1
  have hwf10 : unitTy.Wf T env.prog := (Function.wf_locals_get hwf hft10).1; have hwf11 : stdGlobalRefTy.Wf T env.prog := (Function.wf_locals_get hwf hft11).1
  have hwf12 : stdNonNullThinTy.Wf T env.prog := (Function.wf_locals_get hwf hft12).1; have hwf13 : u8BoxRawTy.Wf T env.prog := (Function.wf_locals_get hwf hft13).1
  have hno_al : allocTy.hasNoSafePtrs = true := by rw [hal_br]; simp [Ty.hasNoSafePtrs, Ty.hasNoSafePtrsFields]
  have hno_alu8 : allocTy_u8.hasNoSafePtrs = true := by rw [hal_u8]; simp [Ty.hasNoSafePtrs, Ty.hasNoSafePtrsFields]
  have hno_br : boxRawTy.hasNoSafePtrs = true := by rw [hbr]; simp [Ty.hasNoSafePtrs, Ty.hasNoSafePtrsFields, nonNullTy, hno_al]; rfl
  have hno_u8br : u8BoxRawTy.hasNoSafePtrs = true := by rw [hu8br]; simp [Ty.hasNoSafePtrs, Ty.hasNoSafePtrsFields, nonNullTy, hno_alu8]; rfl
  have hno_nn : stdNonNullThinTy.hasNoSafePtrs = true := stdNonNullThinTy_hasNoSafePtrs
  have hno_lay : stdLayoutTy.hasNoSafePtrs = true := stdLayoutTy_hasNoSafePtrs
  have hno_u : unitTy.hasNoSafePtrs = true := by simp [unitTy, Ty.hasNoSafePtrs, Ty.hasNoSafePtrsFields]
  have hlay0 : unitTy.layout? T = some (.Sized Size.ZERO Align.ONE) := box_unitTy_layout? T
  have hlay1 : (mutRefTy boxPointee).layout? T = some (.Sized (Target.ptrSize T) (Target.ptrAlign T)) := by unfold mutRefTy Ty.layout?; simp [PtrType.metaKind, LayoutStrategy.metaKind, hbx_lay]; rw [show ((PointerMetaKind.None == PointerMetaKind.None) : Bool) = true from rfl]; simp
  have hlay3 : stdLayoutTy.layout? T = some (.Sized ⟨16⟩ ⟨3⟩) := stdLayoutTy_layout? T
  have hlay7 : Ty.Bool.layout? T = some (.Sized ⟨1⟩ ⟨0⟩) := rfl; have hlay8 : u64Ty.layout? T = some (.Sized ⟨8⟩ (min ⟨3⟩ (Target.intMaxAlign T))) := rfl
  have hlay11 : stdGlobalRefTy.layout? T = some (.Sized (Target.ptrSize T) (Target.ptrAlign T)) := by unfold stdGlobalRefTy shrRefTy; exact box_ptr_layout?_none (.Ref .Immutable unitPointee) rfl
  have hlay12 : stdNonNullThinTy.layout? T = some (.Sized (Target.ptrSize T) (Target.ptrAlign T)) := rfl
  have hlay_box : boxTy.layout? T = some (.Sized (Target.ptrSize T) (Target.ptrAlign T)) := by rw [hbox]; exact box_ptr_layout?_none (.Box elemPointee) hmk
  have hsz_u := ty_wf_layout_sized_validSize T env.prog unitTy _ _ hwf0 hlay0; have hsz11 := ty_wf_layout_sized_validSize T env.prog stdGlobalRefTy _ _ hwf11 hlay11
  have hsz12 := ty_wf_layout_sized_validSize T env.prog stdNonNullThinTy _ _ hwf12 hlay12; have hsz_u8br := ty_wf_layout_sized_validSize T env.prog u8BoxRawTy _ _ hwf13 hlay_u8br
  have hsz_br := ty_wf_layout_sized_validSize T env.prog boxRawTy _ _ hwf2 hlay_br; have hsz3 := ty_wf_layout_sized_validSize T env.prog stdLayoutTy _ _ hwf3 hlay3
  have hcompat_br : checkAbiCompatibility boxRawTy boxRawTy = .ret true := box_abi_self_rawTuple boxRawTy allocTy hdLay allocHead off1 hbr hal_br
  have hcompat_u8br : checkAbiCompatibility u8BoxRawTy u8BoxRawTy = .ret true := box_abi_self_rawTuple u8BoxRawTy allocTy_u8 hdLay_u8 allocHead_u8 off_u8 hu8br hal_u8
  have hcompat_nn : checkAbiCompatibility stdNonNullThinTy stdNonNullThinTy = .ret true := by unfold stdNonNullThinTy; rw [checkAbiCompatibility.eq_def]; dsimp only; rw [checkAbiCompatibility.eq_def]; dsimp only; rw [checkAbiCompatibility.eq_def]; rfl
  have hcompat_g : checkAbiCompatibility stdGlobalRefTy stdGlobalRefTy = .ret true := std_abi_self_ref_global
  have hcompat_lay : checkAbiCompatibility stdLayoutTy stdLayoutTy = .ret true := std_abi_self_layout
  have hcompat_u : checkAbiCompatibility unitTy unitTy = .ret true := box_abi_self_unit
  iintro ⟨#HcastFn, #HfromFn, #HdaFn, Htok0, Hun0, Htok1, Hp1, Htok2, Hpt2, Htok3, Hpt3, Htok7, Hpt7, Htok8, Hpt8, Hbox, Htok_heap, Hun_heap, HdstU, Hcont⟩
  std_sd_hb hlive Htok8 Hpt8 at t8 with hbbJoin, hft8
  std_sl_hl hlive pt10 id10 hprov10 Htok10 Hun10 at t10 with hbbJoin, hft10, hsz_u
  std_sl_hl hlive pt11 id11 hprov11 Htok11 Hun11 at t11 with hbbJoin, hft11, hsz11
  iapply (box_step_assign_addrOf_deref_unit_uninit hwide env TermPost tid (fun _ _ => iprop(False)) (callers ++ [caller_fr]) _ up _ t11 (ln 1) boxPointee boxTy pt11 p1 p_box (.own 1) (.Ptr heapPtr) Back)
  { exact hbbJoin }; { rfl }; { rfl }; { exact hft11 }; { exact hlive.get (by live_mem) }; { exact hf1 }; { exact hlive.get (by live_mem) }; { exact hwf11 }; { exact hwf1 }; { exact hwf_bx }; { exact hpbox_meta }; { exact hbx_lay }; { exact hbx_inh }; { exact hlay_box }; { exact hpbox_al }
  inext; isplitl [Hun11]; { iexact Hun11 }; isplitl [Hp1]; { iexact Hp1 }; isplitl [Hbox]; { iexact Hbox }; iintro Hpt11 Hp1 Hbox; dsimp only
  iunfold liveMutRefD at Hbox; iunfold mutRefHandle at Hbox; icases Hbox with ⟨⟨Hbox_pts, #Hbox_inb⟩, Hbox_back⟩; dsimp only
  icases box_live_place_pts_unit_of_pts env p_box (.own 1) (.Ptr heapPtr) boxTy hwf0 $$ Hbox_pts with ⟨Hbox_pts, Hp_u⟩
  ihave Hbox := box_pack_liveMutRefD env boxTy (Target.ptrSize T) p_bx (.Ptr heapPtr) Back $$ Hbox_pts Hbox_inb Hbox_back
  std_sl_hl hlive pt12 id12 hprov12 Htok12 Hun12 at t12 with hbbJoin, hft12, hsz12
  std_sl_hl hlive pt13 id13 hprov13 Htok13 Hun13 at t13 with hbbJoin, hft13, hsz_u8br
  std_sl_hl hlive pt14 id14 hprov14 Htok14 Hun14 at t14 with hbbJoin, hft14, hsz_br
  std_load_un_hb hwide hlive Hun14 Hpt2 Hpt14 with hbbJoin, hft14, hft2, hwf2, hno_br
  let Pre_cast : SpecList (MrValue × Ty) → IProp GF := fun args => iprop(⌜args = [(.Tuple [.Ptr (heapPtr.thin_pointer.widen none), .Tuple []], boxRawTy)] ∧ SpecInt.inBounds heapPtr.thin_pointer.addr .Unsigned (Target.ptrSize T) = true ∧ heapPtr.thin_pointer.addr ≠ 0⌝)
  let Post_cast : MrValue → IProp GF := fun rv => iprop(⌜rv = .Tuple [.Ptr (heapPtr.thin_pointer.widen none), .Tuple []]⌝)
  iapply (std_live_wp_call_1 hwide env TermPost tid (fun _ _ => iprop(False)) (callers ++ [caller_fr]) _ up _ castName stdFnPtrTy func.calling_convention t14 t13 w4 uw4 castFn castPtr pt14 pt13 boxRawTy boxRawTy u8BoxRawTy c_cast (.Tuple [.Ptr (heapPtr.thin_pointer.widen none), .Tuple []]) Pre_cast Post_cast)
  { exact hbbJoin }; { rfl }; { rfl }; { exact hft14 }; { exact hlive.get (by live_mem) }; { exact hwf2 }; { exact hno_br }; { exact hft13 }; { exact hlive.get (by live_mem) }; { exact hc_ptr }; { exact hc_from }; { exact hc_wf }; { exact hc_vsz }; { exact hc_conv }; { exact hc_ret }; { exact hcompat_u8br }; { exact hc_args }; { exact hc_a0 }; { exact hcompat_br }
  inext; isplitl [Hun13]; { iexact Hun13 }; isplitl [Hpt14]; { iexact Hpt14 }; isplitr; { ipureintro; exact ⟨rfl, hheap_inb, Int.ne_of_gt hheap_pos⟩ }; isplitr; { iapply HcastFn }; iintro %rv_c %hrv_c _ Hpt13 Hun14'; subst hrv_c; dsimp only [StackFrame.jumpToBlock]
  iapply (box_step_opt_validate_noSafe_goto hwide env TermPost tid (fun _ _ => iprop(False)) (callers ++ [caller_fr]) func _ (.BackToCaller (some nb) ub caller_ret_ptr) up w4 b_cast w4_stmts t13 u8BoxRawTy pt13 (.Tuple [.Ptr (heapPtr.thin_pointer.widen none), .Tuple []]) hbbW4 hw4 hft13 (hlive.get (by live_mem)) hwf13 hno_u8br)
  inext; isplitl [Hpt13]; { iexact Hpt13 }; iintro Hpt13
  std_sd_un_hb hlive Htok14 Hun14' at t14 with hbbCast, hft14
  let Pre_from : SpecList (MrValue × Ty) → IProp GF := fun args => iprop(⌜args = [(.Tuple [.Ptr (heapPtr.thin_pointer.widen none), .Tuple []], u8BoxRawTy)] ∧ SpecInt.inBounds heapPtr.thin_pointer.addr .Unsigned (Target.ptrSize T) = true ∧ heapPtr.thin_pointer.addr ≠ 0⌝)
  let Post_from : MrValue → IProp GF := fun rv => iprop(⌜rv = .Ptr (heapPtr.thin_pointer.widen none)⌝)
  iapply (std_live_wp_call_1 hwide env TermPost tid (fun _ _ => iprop(False)) (callers ++ [caller_fr]) _ up _ fromName stdFnPtrTy func.calling_convention t13 t12 w5 uw5 fromFn fromPtr pt13 pt12 u8BoxRawTy u8BoxRawTy stdNonNullThinTy c_from (.Tuple [.Ptr (heapPtr.thin_pointer.widen none), .Tuple []]) Pre_from Post_from)
  { exact hbbCast }; { rfl }; { rfl }; { exact hft13 }; { exact hlive.get (by live_mem) }; { exact hwf13 }; { exact hno_u8br }; { exact hft12 }; { exact hlive.get (by live_mem) }; { exact hf_ptr }; { exact hf_from }; { exact hf_wf }; { exact hf_vsz }; { exact hf_conv }; { exact hf_ret }; { exact hcompat_nn }; { exact hf_args }; { exact hf_a0 }; { exact hcompat_u8br }
  inext; isplitl [Hun12]; { iexact Hun12 }; isplitl [Hpt13]; { iexact Hpt13 }; isplitr; { ipureintro; exact ⟨rfl, hheap_inb, Int.ne_of_gt hheap_pos⟩ }; isplitr; { iapply HfromFn }; iintro %rv_f %hrv_f _ Hpt12 Hun13'; subst hrv_f; dsimp only [StackFrame.jumpToBlock]
  iapply (box_step_opt_validate_noSafe_goto hwide env TermPost tid (fun _ _ => iprop(False)) (callers ++ [caller_fr]) func _ (.BackToCaller (some nb) ub caller_ret_ptr) up w5 b_from w5_stmts t12 stdNonNullThinTy pt12 (.Ptr (heapPtr.thin_pointer.widen none)) hbbW5 hw5 hft12 (hlive.get (by live_mem)) hwf12 hno_nn)
  inext; isplitl [Hpt12]; { iexact Hpt12 }; iintro Hpt12
  have hnodup_from : [ln 0, ln 1, t2, t3, t7, t10, t11, t12, t13, t15].Nodup := by
    have hsub : [ln 0, ln 1, t2, t3, t7, t10, t11, t12, t13, t15].Sublist [ln 0, ln 1, t2, t3, t7, t8, t10, t11, t12, t13, t14, t15] := by
      repeat first | exact .refl _ | apply List.Sublist.cons_cons | apply List.Sublist.cons
    exact ht_nodup.sublist hsub
  iapply (box_drop_from_tail hwide env TermPost func deallocFn deallocName t2 t3 t7 t10 t11 t12 t13 t15 c_da1 c_da2 c_da3 b_from w6 b_dealloc b_ret nb uw6 ub w6_stmts retagLay boxTy elemTy boxRawTy u8BoxRawTy boxPointee sz al d tid callers caller_fr up caller_ret_ptr ret_ptr p1 pt2 pt3 pt7 pt10 pt11 pt12 pt13 p_box heapPtr deallocPtr id0 id1 id2 id3 id7 id10 id11 id12 id13 aid Back _ hwf hret)
  · intro t ht; exact ht_ge t (by simp at ht ⊢; rcases ht with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp)
  · exact hnodup_from
  · exact hf0
  · exact hf1
  · exact hft2
  · exact hft3
  · exact hft7
  · exact hft10
  · exact hft11
  · exact hft12
  · exact hft13
  · exact hft15
  · exact hbx_lay
  · exact hlay_br
  · exact hlay_u8br
  · exact hprov0
  · exact hprov1
  · exact hprov2
  · exact hprov3
  · exact hprov7
  · exact hprov10
  · exact hprov11
  · exact hprov12
  · exact hprov13
  · exact hpbox_meta
  · exact hheap_eq
  · exact hbbFrom
  · exact hbbW6
  · exact hw6
  · exact hbbDealloc
  · exact hbbRet
  · exact hda_ptr
  · exact hda_from
  · exact hda_wf
  · exact hda_vsz
  · exact hda_conv
  · exact hda_ret
  · exact hda_args
  · exact hda_a1
  · exact hda_a2
  · exact hda_a3
  · exact hlive
  isplitr; { iexact HdaFn }
  iframe Htok0 Hun0 Htok1 Hp1 Htok2 Hpt2 Htok3 Hpt3 Htok7 Hpt7 Htok10 Hun10 Htok11 Hpt11 Htok12 Hpt12 Htok13 Hun13' Hbox Hp_u Htok_heap Hun_heap HdstU Hcont

/-- `Box::drop` (`arc mono #35`, `containers mono #36`, `bbs=24`) for non-ZST sized `elemTy` (`0 < sz.bytes`). -/
theorem std_live_fn_spec_boxDrop {T : Type} [Target T] (hwide : Target.WidePtrWf T) (hptrSize : Target.ptrSize T = Size.fromBytesConst 8)
    {hlc : HasLC} {GF : BundledGFunctors} [InvGS_gen hlc GF] [BasicMemGS T GF] [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF]
    (env : GlobalEnv (BasicMem T)) (TermPost : TerminationInfo → IProp GF)
    (func asPtrFn forValFn sizeFn castFn fromFn deallocFn : Function) (asPtrName forValName sizeName castName fromName deallocName : FnName)
    (t2 t3 t4 t5 t6 t7 t8 t9 t10 t11 t12 t13 t14 t15 c_asPtr c_forVal c_cast c_from c_da1 c_da2 c_da3 : LocalName)
    (b0 w1 b_asPtr w2 b_lay w3 b_size b_loop b_zst b_nz b_join w4 b_cast w5 b_from w6 b_dealloc b_ret : BbName)
    (uw1 uw2 uw3 uw4 uw5 uw6 : Option BbName) (w1_stmts w2_stmts w3_stmts w4_stmts w5_stmts w6_stmts : List Statement) (retagLay : Bool)
    (boxTy elemTy boxRawTy u8BoxRawTy allocTy allocTy_u8 : Ty) (elemPointee boxPointee : PointeeInfo) (hdLay hdLay_u8 allocHead allocHead_u8 : TupleHeadLayout) (off1 off_u8 : Offset)
    (p_box heapPtr : Pointer (BasicProvenance Unit)) (sz : Size) (al : Align) (d : Int) (aid : AllocId) (Back : MrValue → IProp GF)
    (asPtrPtr forValPtr sizePtr castPtr fromPtr deallocPtr : ThinPointer (BasicProvenance Unit))
    (hbox : boxTy = stdBoxTy elemPointee) (hmk : elemPointee.layout.metaKind = .None) (hbx_lay : boxPointee.layout = .Sized (Target.ptrSize T) (Target.ptrAlign T))
    (hwf_bx : boxTy.Wf T env.prog) (hlay_pt : elemPointee.layout = .Sized sz al) (hsz_pos : 0 < sz.bytes) (hd : IsValidStdAlign d)
    (hbr : boxRawTy = .Tuple [(Size.ZERO, nonNullTy .None), (off1, allocTy)] hdLay none) (hal_br : allocTy = .Tuple [] allocHead none)
    (hlay_al : allocTy.layout? T = some (.Sized Size.ZERO Align.ONE)) (hoff1 : off1.bytesNat ≤ (Target.ptrSize T).bytesNat) (hlay_br : boxRawTy.layout? T = some (.Sized (Target.ptrSize T) (Target.ptrAlign T)))
    (hu8br : u8BoxRawTy = .Tuple [(Size.ZERO, nonNullTy .None), (off_u8, allocTy_u8)] hdLay_u8 none) (hal_u8 : allocTy_u8 = .Tuple [] allocHead_u8 none)
    (hlay_u8br : u8BoxRawTy.layout? T = some (.Sized (Target.ptrSize T) (Target.ptrAlign T)))
    (hwf : func.Wf T env.prog) (hargs : func.args = [ln 1]) (hret : func.ret = ln 0) (hstart : func.start = b0)
    (ht_ge : ∀ t ∈ [t2, t3, t4, t5, t6, t7, t8, t9, t10, t11, t12, t13, t14, t15], compare (ln 2) t ≠ .gt) (ht_nodup : [ln 0, ln 1, t2, t3, t4, t5, t6, t7, t8, t9, t10, t11, t12, t13, t14, t15].Nodup)
    (hf0 : func.locals.get (ln 0) = some unitTy) (hf1 : func.locals.get (ln 1) = some (mutRefTy boxPointee))
    (hft2 : func.locals.get t2 = some boxRawTy) (hft3 : func.locals.get t3 = some stdLayoutTy) (hft4 : func.locals.get t4 = some stdThinRawTy) (hft5 : func.locals.get t5 = some stdThinRawTy)
    (hft6 : func.locals.get t6 = some boxRawTy) (hft7 : func.locals.get t7 = some .Bool) (hft8 : func.locals.get t8 = some u64Ty) (hft9 : func.locals.get t9 = some stdLayoutRefTy)
    (hft10 : func.locals.get t10 = some unitTy) (hft11 : func.locals.get t11 = some stdGlobalRefTy) (hft12 : func.locals.get t12 = some stdNonNullThinTy)
    (hft13 : func.locals.get t13 = some u8BoxRawTy) (hft14 : func.locals.get t14 = some boxRawTy) (hft15 : func.locals.get t15 = some stdLayoutTy)
    (hbb0 : func.blocks.get b0 = some ⟨[.Validate (.Local (ln 1)) true, .StorageLive t2, .Assign (.Local t2) (.Load (.Deref (boxRawAddrExpr (ln 1) boxTy) boxRawTy)), .StorageLive t3, .StorageLive t4, .StorageLive t5, .StorageLive t6, .Assign (.Local t6) (.Load (.Local t2))], .Call (.Constant (.FnPointer asPtrName) stdFnPtrTy) func.calling_convention [.InPlace (.Local t6)] (.Local t5) (some w1) uw1, .Regular⟩)
    (hbbW1 : func.blocks.get w1 = some ⟨w1_stmts, .Goto b_asPtr, .Regular⟩) (hw1 : w1_stmts = [] ∨ w1_stmts = [.Validate (.Local t5) false])
    (hbbAsPtr : func.blocks.get b_asPtr = some ⟨[.Assign (.Local t4) (.UnOp (.Cast (.Transmute stdThinRawTy)) (.Load (.Local t5))), .StorageDead t6, .StorageDead t5], .Call (.Constant (.FnPointer forValName) stdFnPtrTy) func.calling_convention [.InPlace (.Local t4)] (.Local t3) (some w2) uw2, .Regular⟩)
    (hbbW2 : func.blocks.get w2 = some ⟨w2_stmts, .Goto b_lay, .Regular⟩) (hw2 : w2_stmts = [] ∨ w2_stmts = [.Validate (.Local t3) false])
    (hbbLay : func.blocks.get b_lay = some ⟨[.StorageDead t4, .StorageLive t7, .StorageLive t8, .StorageLive t9, .Assign (.Local t9) (.AddrOf (.Local t3) (.Ref .Immutable stdLayoutPointee))], .Call (.Constant (.FnPointer sizeName) stdFnPtrTy) func.calling_convention [.InPlace (.Local t9)] (.Local t8) (some w3) uw3, .Regular⟩)
    (hbbW3 : func.blocks.get w3 = some ⟨w3_stmts, .Goto b_size, .Regular⟩) (hw3 : w3_stmts = [] ∨ w3_stmts = [.Validate (.Local t8) false])
    (hbbSize : func.blocks.get b_size = some ⟨[], .Goto b_loop, .Regular⟩)
    (hbbLoop : func.blocks.get b_loop = some ⟨[.StorageDead t9, .Assign (.Local t7) (.BinOp (.Rel .Ne) (.Load (.Local t8)) (.Constant (.Int 0) u64Ty))], .Switch (.UnOp (.Cast (.Transmute stdU8Ty)) (.Load (.Local t7))) ⟨[(0, b_zst)]⟩ b_nz, .Regular⟩)
    (hbbNz : func.blocks.get b_nz = some ⟨[], .Goto b_join, .Regular⟩)
    (hbbJoin : func.blocks.get b_join = some ⟨[.StorageDead t8, .StorageLive t10, .StorageLive t11, .Assign (.Local t11) (.AddrOf (.Deref (boxRawAddrExpr (ln 1) boxTy) unitTy) (.Ref .Immutable unitPointee)), .StorageLive t12, .StorageLive t13, .StorageLive t14, .Assign (.Local t14) (.Load (.Local t2))], .Call (.Constant (.FnPointer castName) stdFnPtrTy) func.calling_convention [.InPlace (.Local t14)] (.Local t13) (some w4) uw4, .Regular⟩)
    (hbbW4 : func.blocks.get w4 = some ⟨w4_stmts, .Goto b_cast, .Regular⟩) (hw4 : w4_stmts = [] ∨ w4_stmts = [.Validate (.Local t13) false])
    (hbbCast : func.blocks.get b_cast = some ⟨[.StorageDead t14], .Call (.Constant (.FnPointer fromName) stdFnPtrTy) func.calling_convention [.InPlace (.Local t13)] (.Local t12) (some w5) uw5, .Regular⟩)
    (hbbW5 : func.blocks.get w5 = some ⟨w5_stmts, .Goto b_from, .Regular⟩) (hw5 : w5_stmts = [] ∨ w5_stmts = [.Validate (.Local t12) false])
    (hbbFrom : func.blocks.get b_from = some ⟨[.StorageDead t13, .StorageLive t15, .Assign (.Local t15) (.Load (.Local t3))] ++ (if retagLay then [.Validate (.Local t15) false] else []), .Call (.Constant (.FnPointer deallocName) stdFnPtrTy) func.calling_convention [.InPlace (.Local t11), .InPlace (.Local t12), .InPlace (.Local t15)] (.Local t10) (some w6) uw6, .Regular⟩)
    (hbbW6 : func.blocks.get w6 = some ⟨w6_stmts, .Goto b_dealloc, .Regular⟩) (hw6 : w6_stmts = [] ∨ w6_stmts = [.Validate (.Local t10) false])
    (hbbDealloc : func.blocks.get b_dealloc = some ⟨[.StorageDead t15, .StorageDead t12, .StorageDead t11, .StorageDead t10, .Assign (.Local (ln 0)) (.Tuple [] unitTy)], .Goto b_ret, .Regular⟩)
    (hbbRet : func.blocks.get b_ret = some ⟨[.StorageDead t7, .StorageDead t3, .StorageDead t2], .Return, .Regular⟩)
    (ha_ptr : env.fn_ptrs.get asPtrName = some asPtrPtr) (ha_from : (env.fnFromPtr (.Ptr (asPtrPtr.widen none))).run = .ret (.ok asPtrFn))
    (ha_wf : Function.Wf T asPtrFn env.prog) (ha_vsz : asPtrFn.localsValidSize T = true) (ha_conv : func.calling_convention = asPtrFn.calling_convention)
    (ha_ret : asPtrFn.locals.get asPtrFn.ret = some stdThinRawTy) (ha_args : asPtrFn.args = [c_asPtr]) (ha_a0 : asPtrFn.locals.get c_asPtr = some boxRawTy)
    (hfv_ptr : env.fn_ptrs.get forValName = some forValPtr) (hfv_from : (env.fnFromPtr (.Ptr (forValPtr.widen none))).run = .ret (.ok forValFn))
    (hfv_wf : Function.Wf T forValFn env.prog) (hfv_vsz : forValFn.localsValidSize T = true) (hfv_conv : func.calling_convention = forValFn.calling_convention)
    (hfv_ret : forValFn.locals.get forValFn.ret = some stdLayoutTy) (hfv_args : forValFn.args = [c_forVal]) (hfv_a0 : forValFn.locals.get c_forVal = some stdThinRawTy)
    (hsz_ptr : env.fn_ptrs.get sizeName = some sizePtr) (hsz_from : (env.fnFromPtr (.Ptr (sizePtr.widen none))).run = .ret (.ok sizeFn))
    (hsz_wf : Function.Wf T sizeFn env.prog) (hsz_vsz : sizeFn.localsValidSize T = true) (hsz_conv : func.calling_convention = sizeFn.calling_convention)
    (hsz_ret : sizeFn.locals.get sizeFn.ret = some u64Ty) (hsz_args : ∃ a, sizeFn.args = [a] ∧ sizeFn.locals.get a = some stdLayoutRefTy)
    (hc_ptr : env.fn_ptrs.get castName = some castPtr) (hc_from : (env.fnFromPtr (.Ptr (castPtr.widen none))).run = .ret (.ok castFn))
    (hc_wf : Function.Wf T castFn env.prog) (hc_vsz : castFn.localsValidSize T = true) (hc_conv : func.calling_convention = castFn.calling_convention)
    (hc_ret : castFn.locals.get castFn.ret = some u8BoxRawTy) (hc_args : castFn.args = [c_cast]) (hc_a0 : castFn.locals.get c_cast = some boxRawTy)
    (hf_ptr : env.fn_ptrs.get fromName = some fromPtr) (hf_from : (env.fnFromPtr (.Ptr (fromPtr.widen none))).run = .ret (.ok fromFn))
    (hf_wf : Function.Wf T fromFn env.prog) (hf_vsz : fromFn.localsValidSize T = true) (hf_conv : func.calling_convention = fromFn.calling_convention)
    (hf_ret : fromFn.locals.get fromFn.ret = some stdNonNullThinTy) (hf_args : fromFn.args = [c_from]) (hf_a0 : fromFn.locals.get c_from = some u8BoxRawTy)
    (hda_ptr : env.fn_ptrs.get deallocName = some deallocPtr) (hda_from : (env.fnFromPtr (.Ptr (deallocPtr.widen none))).run = .ret (.ok deallocFn))
    (hda_wf : Function.Wf T deallocFn env.prog) (hda_vsz : deallocFn.localsValidSize T = true) (hda_conv : func.calling_convention = deallocFn.calling_convention)
    (hda_ret : deallocFn.locals.get deallocFn.ret = some unitTy) (hda_args : deallocFn.args = [c_da1, c_da2, c_da3])
    (hda_a1 : deallocFn.locals.get c_da1 = some stdGlobalRefTy) (hda_a2 : deallocFn.locals.get c_da2 = some stdNonNullThinTy) (hda_a3 : deallocFn.locals.get c_da3 = some stdLayoutTy) :
    let hpPlace : MrPlace := { ptr := heapPtr, aligned := true }; let p_bx : MrPlace := { ptr := p_box, aligned := true }
    (live_fn_spec env TermPost asPtrFn (fun args => iprop(⌜args = [(.Tuple [.Ptr (heapPtr.thin_pointer.widen none), .Tuple []], boxRawTy)] ∧ SpecInt.inBounds heapPtr.thin_pointer.addr .Unsigned (Target.ptrSize T) = true ∧ heapPtr.thin_pointer.addr ≠ 0⌝)) (fun rv => iprop(⌜rv = .Ptr (heapPtr.thin_pointer.widen none)⌝)) ∗
      live_fn_spec env TermPost forValFn (fun args => iprop(⌜args = [(.Ptr (heapPtr.thin_pointer.widen none), stdThinRawTy)]⌝)) (fun rv => iprop(⌜rv = stdLayoutVal sz.bytes d⌝)) ∗
      (∀ p_lay, live_fn_spec env TermPost sizeFn (fun args => iprop(⌜args = [(.Ptr p_lay, stdLayoutRefTy)] ∧ p_lay.metadata = none ∧ 0 < p_lay.thin_pointer.addr ∧ (⟨3⟩ : Align).isAligned p_lay.thin_pointer.addr = true ∧ SpecInt.inBounds (p_lay.thin_pointer.addr + 16) .Unsigned (Target.ptrSize T) = true ∧ IsValidStdAlign d⌝ ∗ live_place_pts T env { ptr := p_lay, aligned := true } (.own (Qp.half 1)) (stdLayoutVal sz.bytes d) stdLayoutTy ∗ live_place_inbounds T { ptr := p_lay, aligned := true } ⟨16⟩)) (fun rv => iprop(⌜rv = .Int sz.bytes⌝ ∗ live_place_pts T env { ptr := p_lay, aligned := true } (.own (Qp.half 1)) (stdLayoutVal sz.bytes d) stdLayoutTy ∗ live_place_inbounds T { ptr := p_lay, aligned := true } ⟨16⟩))) ∗
      live_fn_spec env TermPost castFn (fun args => iprop(⌜args = [(.Tuple [.Ptr (heapPtr.thin_pointer.widen none), .Tuple []], boxRawTy)] ∧ SpecInt.inBounds heapPtr.thin_pointer.addr .Unsigned (Target.ptrSize T) = true ∧ heapPtr.thin_pointer.addr ≠ 0⌝)) (fun rv => iprop(⌜rv = .Tuple [.Ptr (heapPtr.thin_pointer.widen none), .Tuple []]⌝)) ∗
      live_fn_spec env TermPost fromFn (fun args => iprop(⌜args = [(.Tuple [.Ptr (heapPtr.thin_pointer.widen none), .Tuple []], u8BoxRawTy)] ∧ SpecInt.inBounds heapPtr.thin_pointer.addr .Unsigned (Target.ptrSize T) = true ∧ heapPtr.thin_pointer.addr ≠ 0⌝)) (fun rv => iprop(⌜rv = .Ptr (heapPtr.thin_pointer.widen none)⌝)) ∗
      (∀ p_g, live_fn_spec env TermPost deallocFn (fun args => iprop(⌜args = [(.Ptr p_g, stdGlobalRefTy), (.Ptr (heapPtr.thin_pointer.widen none), stdNonNullThinTy), (stdLayoutVal sz.bytes d, stdLayoutTy)] ∧ p_g.metadata = none⌝ ∗ live_place_pts T env { ptr := p_g, aligned := true } (.own 1) (.Tuple []) unitTy ∗ live_place_inbounds T { ptr := p_g, aligned := true } ⟨0⟩ ∗ stackSlotTok T aid .Heap heapPtr.thin_pointer.addr sz al ∗ live_place_pts_uninit T env { ptr := heapPtr.thin_pointer.widen none, aligned := true } (.own 1) elemTy)) (fun rv => iprop(⌜rv = .Tuple []⌝ ∗ live_place_pts T env { ptr := p_g, aligned := true } (.own 1) (.Tuple []) unitTy ∗ live_place_inbounds T { ptr := p_g, aligned := true } ⟨0⟩)))) ⊢
      live_fn_spec env TermPost func
        (fun args => iprop(⌜args = [(.Ptr p_box, mutRefTy boxPointee)] ∧ p_box.metadata = none⌝ ∗ liveMutRefD T env boxTy (Target.ptrSize T) p_bx (.Ptr heapPtr) Back ∗ stackSlotTok T aid .Heap heapPtr.thin_pointer.addr sz al ∗ live_place_pts_uninit T env hpPlace (.own 1) elemTy))
        (fun rv => iprop(⌜rv = .Tuple []⌝ ∗ liveMutRefD T env boxTy (Target.ptrSize T) p_bx (.Ptr heapPtr) Back)) := by
  intro hpPlace p_bx
  have hne01 : ln 0 ≠ ln 1 := by decide
  have hne02 := box_nodup_get_ne ht_nodup 0 2 (by simp) (by simp) (by decide); have hne12 := box_nodup_get_ne ht_nodup 1 2 (by simp) (by simp) (by decide); have hne03 := box_nodup_get_ne ht_nodup 0 3 (by simp) (by simp) (by decide); have hne13 := box_nodup_get_ne ht_nodup 1 3 (by simp) (by simp) (by decide); have hne23 := box_nodup_get_ne ht_nodup 2 3 (by simp) (by simp) (by decide)
  have hne04 := box_nodup_get_ne ht_nodup 0 4 (by simp) (by simp) (by decide); have hne14 := box_nodup_get_ne ht_nodup 1 4 (by simp) (by simp) (by decide); have hne24 := box_nodup_get_ne ht_nodup 2 4 (by simp) (by simp) (by decide); have hne34 := box_nodup_get_ne ht_nodup 3 4 (by simp) (by simp) (by decide); have hne05 := box_nodup_get_ne ht_nodup 0 5 (by simp) (by simp) (by decide)
  have hne15 := box_nodup_get_ne ht_nodup 1 5 (by simp) (by simp) (by decide); have hne25 := box_nodup_get_ne ht_nodup 2 5 (by simp) (by simp) (by decide); have hne35 := box_nodup_get_ne ht_nodup 3 5 (by simp) (by simp) (by decide); have hne45 := box_nodup_get_ne ht_nodup 4 5 (by simp) (by simp) (by decide); have hne06 := box_nodup_get_ne ht_nodup 0 6 (by simp) (by simp) (by decide)
  have hne16 := box_nodup_get_ne ht_nodup 1 6 (by simp) (by simp) (by decide); have hne26 := box_nodup_get_ne ht_nodup 2 6 (by simp) (by simp) (by decide); have hne36 := box_nodup_get_ne ht_nodup 3 6 (by simp) (by simp) (by decide); have hne46 := box_nodup_get_ne ht_nodup 4 6 (by simp) (by simp) (by decide); have hne56 := box_nodup_get_ne ht_nodup 5 6 (by simp) (by simp) (by decide)
  have hne07 := box_nodup_get_ne ht_nodup 0 7 (by simp) (by simp) (by decide); have hne17 := box_nodup_get_ne ht_nodup 1 7 (by simp) (by simp) (by decide); have hne27 := box_nodup_get_ne ht_nodup 2 7 (by simp) (by simp) (by decide); have hne37 := box_nodup_get_ne ht_nodup 3 7 (by simp) (by simp) (by decide); have hne08 := box_nodup_get_ne ht_nodup 0 8 (by simp) (by simp) (by decide)
  have hne18 := box_nodup_get_ne ht_nodup 1 8 (by simp) (by simp) (by decide); have hne28 := box_nodup_get_ne ht_nodup 2 8 (by simp) (by simp) (by decide); have hne38 := box_nodup_get_ne ht_nodup 3 8 (by simp) (by simp) (by decide); have hne78 := box_nodup_get_ne ht_nodup 7 8 (by simp) (by simp) (by decide); have hne09 := box_nodup_get_ne ht_nodup 0 9 (by simp) (by simp) (by decide)
  have hne19 := box_nodup_get_ne ht_nodup 1 9 (by simp) (by simp) (by decide); have hne29 := box_nodup_get_ne ht_nodup 2 9 (by simp) (by simp) (by decide); have hne39 := box_nodup_get_ne ht_nodup 3 9 (by simp) (by simp) (by decide); have hne79 := box_nodup_get_ne ht_nodup 7 9 (by simp) (by simp) (by decide); have hne89 := box_nodup_get_ne ht_nodup 8 9 (by simp) (by simp) (by decide)
  have ht2_ge := ht_ge t2 (by simp); have ht3_ge := ht_ge t3 (by simp); have ht4_ge := ht_ge t4 (by simp); have ht5_ge := ht_ge t5 (by simp); have ht6_ge := ht_ge t6 (by simp); have ht7_ge := ht_ge t7 (by simp); have ht8_ge := ht_ge t8 (by simp); have ht9_ge := ht_ge t9 (by simp)
  have hwf0 : unitTy.Wf T env.prog := (Function.wf_locals_get hwf hf0).1; have hwf1 : (mutRefTy boxPointee).Wf T env.prog := (Function.wf_locals_get hwf hf1).1
  have hwf2 : boxRawTy.Wf T env.prog := (Function.wf_locals_get hwf hft2).1; have hwf3 : stdLayoutTy.Wf T env.prog := (Function.wf_locals_get hwf hft3).1
  have hwf4 : stdThinRawTy.Wf T env.prog := (Function.wf_locals_get hwf hft4).1; have hwf7 : Ty.Bool.Wf T env.prog := (Function.wf_locals_get hwf hft7).1
  have hwf8 : u64Ty.Wf T env.prog := (Function.wf_locals_get hwf hft8).1; have hwf9 : stdLayoutRefTy.Wf T env.prog := (Function.wf_locals_get hwf hft9).1
  have hno_al : allocTy.hasNoSafePtrs = true := by rw [hal_br]; simp [Ty.hasNoSafePtrs, Ty.hasNoSafePtrsFields]
  have hno_br : boxRawTy.hasNoSafePtrs = true := by rw [hbr]; simp [Ty.hasNoSafePtrs, Ty.hasNoSafePtrsFields, nonNullTy, hno_al]; rfl
  have hno_raw : stdThinRawTy.hasNoSafePtrs = true := by simp [stdThinRawTy, Ty.hasNoSafePtrs, PtrType.safePointee]
  have hno_lay : stdLayoutTy.hasNoSafePtrs = true := stdLayoutTy_hasNoSafePtrs
  have hno_u64 : u64Ty.hasNoSafePtrs = true := by simp [u64Ty, Ty.hasNoSafePtrs]
  have hlay0 : unitTy.layout? T = some (.Sized Size.ZERO Align.ONE) := box_unitTy_layout? T
  have hlay1 : (mutRefTy boxPointee).layout? T = some (.Sized (Target.ptrSize T) (Target.ptrAlign T)) := by unfold mutRefTy Ty.layout?; simp [PtrType.metaKind, LayoutStrategy.metaKind, hbx_lay]; rw [show ((PointerMetaKind.None == PointerMetaKind.None) : Bool) = true from rfl]; simp
  have hlay3 : stdLayoutTy.layout? T = some (.Sized ⟨16⟩ ⟨3⟩) := stdLayoutTy_layout? T
  have hlay4 : stdThinRawTy.layout? T = some (.Sized (Target.ptrSize T) (Target.ptrAlign T)) := std_rawPtr_layout?_none T
  have hlay7 : Ty.Bool.layout? T = some (.Sized ⟨1⟩ ⟨0⟩) := rfl; have hlay8 : u64Ty.layout? T = some (.Sized ⟨8⟩ (min ⟨3⟩ (Target.intMaxAlign T))) := rfl
  have hlay9 : stdLayoutRefTy.layout? T = some (.Sized (Target.ptrSize T) (Target.ptrAlign T)) := by unfold stdLayoutRefTy shrRefTy; exact box_ptr_layout?_none (.Ref .Immutable stdLayoutPointee) rfl
  have hlay_box : boxTy.layout? T = some (.Sized (Target.ptrSize T) (Target.ptrAlign T)) := by rw [hbox]; exact box_ptr_layout?_none (.Box elemPointee) hmk
  have hsz_br := ty_wf_layout_sized_validSize T env.prog boxRawTy _ _ hwf2 hlay_br; have hsz3 := ty_wf_layout_sized_validSize T env.prog stdLayoutTy _ _ hwf3 hlay3
  have hsz4 := ty_wf_layout_sized_validSize T env.prog stdThinRawTy _ _ hwf4 hlay4; have hsz7 := ty_wf_layout_sized_validSize T env.prog Ty.Bool _ _ hwf7 hlay7
  have hsz8 := ty_wf_layout_sized_validSize T env.prog u64Ty _ _ hwf8 hlay8; have hsz9 := ty_wf_layout_sized_validSize T env.prog stdLayoutRefTy _ _ hwf9 hlay9
  have hcompat_br : checkAbiCompatibility boxRawTy boxRawTy = .ret true := box_abi_self_rawTuple boxRawTy allocTy hdLay allocHead off1 hbr hal_br
  have hcompat_raw : checkAbiCompatibility stdThinRawTy stdThinRawTy = .ret true := by rw [stdThinRawTy, checkAbiCompatibility.eq_def]; rfl
  obtain ⟨asz, hsz_args, hsz_a1⟩ := hsz_args
  apply std_live_fn_spec_ctx_intro
  refine std_enter_fn_1 env TermPost func (ln 2) (ln 1) unitTy (mutRefTy boxPointee) Size.ZERO (Target.ptrSize T) Align.ONE (Target.ptrAlign T) _ _ hargs (by rw [hret]; exact hf0) hf1 (by rw [hret]; decide) (by decide) (by rw [hret]; exact hne01) hlay0 hlay1 ?_
  intro tid callers caller_fr nb ub caller_ret_ptr up fr_locals ret_ptr p1 id0 id1 v1 ty1 fr hlive hprov0 hprov1 _ _ _ _
  iintro ⟨⟨⟨#HAsPtrFn, #HFVFn, #HSzFn, #HCastFn, #HFromFn, #HdaFn⟩, %⟨harg_eq, hpbox_meta⟩, Hbox, Htok_heap, Hun_heap⟩, Htok0, Hun0, Htok1, Hp1, HdstU, Hcont⟩
  injection harg_eq with hv1 _; injection hv1 with hv1_eq hty1_eq; subst v1; subst ty1; dsimp only [fr]; rw [hstart]; rw [hret] at hlive
  have hd_box : liveMutRefD T env boxTy (Target.ptrSize T) p_bx (.Ptr heapPtr) Back ⊢ WPi embedLangStep tid (ExceptT.run (env.checkValueDerefLang (.Ptr p_box) (mutRefTy boxPointee))) @> langH T (threadWP env TermPost) NoErrPost; ⊤{{ _u, liveMutRefD T env boxTy (Target.ptrSize T) p_bx (.Ptr heapPtr) Back }} :=
    live_checkValueDeref_mutRefHandle (threadWP env TermPost) NoErrPost tid env p_bx (.Ptr heapPtr) boxTy (.Ref .Mutable boxPointee) boxPointee (Target.ptrSize T) (Target.ptrAlign T) Back rfl (by rw [hbx_lay, hpbox_meta]; rfl) hlay_box
  icases live_place_pts_extract_val_valid env { ptr := p1.widen none, aligned := true } (.own 1) (.Ptr p_box) (mutRefTy boxPointee) $$ Hp1 with ⟨Hp1, #Hv_p1⟩
  have hpv_pbox : ptr_valid T env p_box (.Ref .Mutable boxPointee) ⊢@{IProp GF} ⌜(Target.ptrAlign T).isAligned p_box.thin_pointer.addr = true ∧ boxPointee.inhabited = true⌝ := by
    unfold ptr_valid; simp [PtrType.metaKind, PtrType.safePointee]; iintro ⟨%_, %_, %_, %al', %_, %hal', %_, %_, %hal_p, %hinh⟩
    have h2 : al' = Target.ptrAlign T := by rw [hbx_lay, hpbox_meta] at hal'; simp only [GlobalEnv.computeAlign] at hal'; cases hal'; rfl
    subst h2; ipureintro; exact ⟨hal_p, hinh⟩
  ihave #Hpv_pbox := (show val_valid T env (.Ptr p_box) (mutRefTy boxPointee) ⊢@{IProp GF} ptr_valid T env p_box (.Ref .Mutable boxPointee) from by simp [mutRefTy, val_valid]) $$ Hv_p1
  icases hpv_pbox $$ Hpv_pbox with %⟨hpbox_al, hbx_inh⟩
  iapply (live_wp_validate_local_ptr hwide env TermPost tid (fun _ _ => iprop(False)) (callers ++ [caller_fr]) _ up _ (ln 1) true (mutRefTy boxPointee) p1 (.Ptr p_box) (liveMutRefD T env boxTy (Target.ptrSize T) p_bx (.Ptr heapPtr) Back))
  { exact hbb0 }; { rfl }; { rfl }; { exact hf1 }; { exact hlive.get (by live_mem) }; { exact hwf1 }; { exact hd_box }
  inext; isplitl [Hp1]; { iexact Hp1 }; isplitl [Hbox]; { iexact Hbox }; iintro Hp1 Hbox
  iunfold liveMutRefD at Hbox; iunfold mutRefHandle at Hbox; icases Hbox with ⟨⟨Hbox_pts, #Hbox_inb⟩, Hbox_back⟩; dsimp only
  icases live_place_pts_extract_val_valid env p_bx (.own 1) (.Ptr heapPtr) boxTy $$ Hbox_pts with ⟨Hbox_pts, #Hv_box⟩
  ihave #Hpv_box := (show val_valid T env (.Ptr heapPtr) boxTy ⊢@{IProp GF} ptr_valid T env heapPtr (.Box elemPointee) from by rw [hbox]; simp [stdBoxTy, val_valid]) $$ Hv_box
  have hpv_pure : ptr_valid T env heapPtr (.Box elemPointee) ⊢@{IProp GF} ⌜heapPtr.metadata = none ∧ SpecInt.inBounds heapPtr.thin_pointer.addr .Unsigned (Target.ptrSize T) = true ∧ heapPtr.thin_pointer.addr ≠ 0 ∧ al.isAligned heapPtr.thin_pointer.addr = true ∧ SpecInt.inBounds sz.bytes .Signed (Target.ptrSize T) = true ∧ elemPointee.inhabited = true⌝ := by
    unfold ptr_valid; simp [PtrType.metaKind, hmk, PtrType.safePointee]; iintro ⟨%hinb, %hm, %sz', %al', %hsz', %hal', %hsz_s, %hnz', %hal_p, %hinh⟩
    rcases hmeta_eq : heapPtr.metadata with _ | md
    · rw [hlay_pt, hmeta_eq] at hsz' hal'; simp only [GlobalEnv.computeSize, GlobalEnv.computeAlign] at hsz' hal'; cases hsz'; cases hal'
      ipureintro; exact ⟨rfl, hinb, hnz', hal_p, hsz_s, hinh⟩
    · rw [hmeta_eq] at hm; exact False.elim hm
  icases hpv_pure $$ Hpv_box with %⟨hheap_meta, hheap_inb, hheap_nz, hheap_al, hsz_inb, hel_inh⟩
  have hheap_pos : 0 < heapPtr.thin_pointer.addr := by
    have hlo : (0 : Int) ≤ heapPtr.thin_pointer.addr := ((specInt_inBounds_unsigned_iff (specInt_inBounds_pos_raw hheap_inb)).mp hheap_inb).1
    exact Int.lt_iff_le_and_ne.mpr ⟨hlo, Ne.symm hheap_nz⟩
  have hheap_eq : heapPtr.thin_pointer.widen none = heapPtr := by cases heapPtr; simp at hheap_meta; subst hheap_meta; rfl
  have hval_box : ⊢@{IProp GF} val_valid T env (.Ptr (heapPtr.thin_pointer.widen none)) boxTy := by rw [hbox]; exact box_ptr_val_valid_box_of_alloc env elemPointee heapPtr.thin_pointer sz al hmk hlay_pt hel_inh hsz_inb hheap_inb hheap_nz hheap_al
  ihave Hbox := box_pack_liveMutRefD env boxTy (Target.ptrSize T) p_bx (.Ptr heapPtr) Back $$ Hbox_pts Hbox_inb Hbox_back
  std_sl_hl hlive pt2 id2 hprov2 Htok2 Hun2 at t2 with hbb0, hft2, hsz_br
  iapply (box_step_assign_load_deref_boxRawAddr_uninit hwide env TermPost tid (fun _ _ => iprop(False)) (callers ++ [caller_fr]) _ up _ t2 (ln 1) elemPointee boxPointee boxTy boxRawTy allocTy hdLay allocHead off1 pt2 p1 p_box heapPtr.thin_pointer (.own 1) Back)
  { exact hbox }; { exact hmk }; { exact hbr }; { exact hal_br }; { exact hlay_al }; { exact hlay_br }; { exact hoff1 }; { exact hno_al }; { exact hbb0 }; { rfl }; { rfl }; { exact hft2 }; { exact hlive.get (by live_mem) }; { exact hf1 }; { exact hlive.get (by live_mem) }; { exact hwf2 }; { exact hwf1 }; { exact hwf_bx }; { exact hpbox_meta }; { exact hbx_lay }; { exact hbx_inh }; { exact hpbox_al }; { exact hheap_inb }; { exact hheap_nz }; { exact hval_box }
  inext; isplitl [Hun2]; { iexact Hun2 }; isplitl [Hp1]; { iexact Hp1 }; isplitl [Hbox]; { rw [hheap_eq]; iexact Hbox }; iintro Hpt2 Hp1 Hbox
  ihave Hbox := box_mutRefD_widen_eq env boxTy (Target.ptrSize T) p_bx heapPtr.thin_pointer heapPtr Back hheap_eq $$ Hbox
  iapply (live_wp_storageLive_fresh (loc := t3)); { exact hbb0 }; { rfl }; { rfl }; { exact hft3 }; { exact hlay3 }
  { exact hlive.get_none (by repeat first | exact std_hasLocal_nil _ | apply std_hasLocal_cons_ne (by first | exact hne23 | exact hne13 | exact hne03)) }; { exact hsz3 }
  inext; iintro %id3 %addr3 %⟨hpt3_pos, hpt3_al, hpt3_end⟩ Htok3 Hun3; let pt3 : ThinPointer (BasicProvenance Unit) := { addr := addr3, provenance := some (id3, ()) }
  have hprov3 : pt3.provenance = some (id3, ()) := rfl
  have hlive := (hlive.insert_fresh (loc := t3) pt3 ht3_ge (by repeat first | exact std_hasLocal_nil _ | apply std_hasLocal_cons_ne (by first | exact hne23 | exact hne13 | exact hne03))).2; dsimp only
  std_sl_hl hlive pt4 id4 hprov4 Htok4 Hun4 at t4 with hbb0, hft4, hsz4
  std_sl_hl hlive pt5 id5 hprov5 Htok5 Hun5 at t5 with hbb0, hft5, hsz4
  std_sl_hl hlive pt6 id6 hprov6 Htok6 Hun6 at t6 with hbb0, hft6, hsz_br
  std_load_un_hb hwide hlive Hun6 Hpt2 Hpt6 with hbb0, hft6, hft2, hwf2, hno_br
  let Pre_ap : SpecList (MrValue × Ty) → IProp GF := fun args => iprop(⌜args = [(.Tuple [.Ptr (heapPtr.thin_pointer.widen none), .Tuple []], boxRawTy)] ∧ SpecInt.inBounds heapPtr.thin_pointer.addr .Unsigned (Target.ptrSize T) = true ∧ heapPtr.thin_pointer.addr ≠ 0⌝)
  let Post_ap : MrValue → IProp GF := fun rv => iprop(⌜rv = .Ptr (heapPtr.thin_pointer.widen none)⌝)
  iapply (std_live_wp_call_1 hwide env TermPost tid (fun _ _ => iprop(False)) (callers ++ [caller_fr]) _ up _ asPtrName stdFnPtrTy func.calling_convention t6 t5 w1 uw1 asPtrFn asPtrPtr pt6 pt5 boxRawTy boxRawTy stdThinRawTy c_asPtr (.Tuple [.Ptr (heapPtr.thin_pointer.widen none), .Tuple []]) Pre_ap Post_ap)
  { exact hbb0 }; { rfl }; { rfl }; { exact hft6 }; { exact hlive.get (by live_mem) }; { exact hwf2 }; { exact hno_br }; { exact hft5 }; { exact hlive.get (by live_mem) }; { exact ha_ptr }; { exact ha_from }; { exact ha_wf }; { exact ha_vsz }; { exact ha_conv }; { exact ha_ret }; { exact hcompat_raw }; { exact ha_args }; { exact ha_a0 }; { exact hcompat_br }
  inext; isplitl [Hun5]; { iexact Hun5 }; isplitl [Hpt6]; { iexact Hpt6 }; isplitr; { ipureintro; exact ⟨rfl, hheap_inb, hheap_nz⟩ }; isplitr; { iapply HAsPtrFn }; iintro %rv_ap %hrv_ap _ Hpt5 Hun6'; subst hrv_ap; dsimp only [StackFrame.jumpToBlock]
  iapply (box_step_opt_validate_noSafe_goto hwide env TermPost tid (fun _ _ => iprop(False)) (callers ++ [caller_fr]) func _ (.BackToCaller (some nb) ub caller_ret_ptr) up w1 b_asPtr w1_stmts t5 stdThinRawTy pt5 (.Ptr (heapPtr.thin_pointer.widen none)) hbbW1 hw1 hft5 (hlive.get (by live_mem)) hwf4 hno_raw)
  inext; isplitl [Hpt5]; { iexact Hpt5 }; iintro Hpt5
  iapply (std_live_wp_assign_transmute_rawPtr_uninit hwide env TermPost tid (fun _ _ => iprop(False)) (callers ++ [caller_fr]) _ up _ t4 t5 (.Raw .None) (.Raw .None) pt4 pt5 (.own 1) heapPtr.thin_pointer)
  { exact hbbAsPtr }; { rfl }; { rfl }; { exact hft4 }; { exact hlive.get (by live_mem) }; { exact hft5 }; { exact hlive.get (by live_mem) }; { exact hwf4 }; { exact hwf4 }; { rfl }; { rfl }; { rfl }; { rfl }; { intro _ h; cases h }; { intro h; cases h }; { exact hheap_inb }
  inext; isplitl [Hun4]; { iexact Hun4 }; isplitl [Hpt5]; { iexact Hpt5 }; iintro Hpt4 Hpt5; dsimp only
  std_sd_un_hb hlive Htok6 Hun6' at t6 with hbbAsPtr, hft6
  std_sd_hb hlive Htok5 Hpt5 at t5 with hbbAsPtr, hft5
  let Pre_fv : SpecList (MrValue × Ty) → IProp GF := fun args => iprop(⌜args = [(.Ptr (heapPtr.thin_pointer.widen none), stdThinRawTy)]⌝)
  let Post_fv : MrValue → IProp GF := fun rv => iprop(⌜rv = stdLayoutVal sz.bytes d⌝)
  iapply (std_live_wp_call_1 hwide env TermPost tid (fun _ _ => iprop(False)) (callers ++ [caller_fr]) _ up _ forValName stdFnPtrTy func.calling_convention t4 t3 w2 uw2 forValFn forValPtr pt4 pt3 stdThinRawTy stdThinRawTy stdLayoutTy c_forVal (.Ptr (heapPtr.thin_pointer.widen none)) Pre_fv Post_fv)
  { exact hbbAsPtr }; { rfl }; { rfl }; { exact hft4 }; { exact hlive.get (by live_mem) }; { exact hwf4 }; { exact hno_raw }; { exact hft3 }; { exact hlive.get (by live_mem) }; { exact hfv_ptr }; { exact hfv_from }; { exact hfv_wf }; { exact hfv_vsz }; { exact hfv_conv }; { exact hfv_ret }; { exact std_abi_self_layout }; { exact hfv_args }; { exact hfv_a0 }; { exact hcompat_raw }
  inext; isplitl [Hun3]; { iexact Hun3 }; isplitl [Hpt4]; { iexact Hpt4 }; isplitr; { ipureintro; rfl }; isplitr; { iapply HFVFn }; iintro %rv_fv %hrv_fv _ Hpt3 Hun4'; subst hrv_fv; dsimp only [StackFrame.jumpToBlock]
  iapply (box_step_opt_validate_noSafe_goto hwide env TermPost tid (fun _ _ => iprop(False)) (callers ++ [caller_fr]) func _ (.BackToCaller (some nb) ub caller_ret_ptr) up w2 b_lay w2_stmts t3 stdLayoutTy pt3 (stdLayoutVal sz.bytes d) hbbW2 hw2 hft3 (hlive.get (by live_mem)) hwf3 hno_lay)
  inext; isplitl [Hpt3]; { iexact Hpt3 }; iintro Hpt3
  std_sd_un_hb hlive Htok4 Hun4' at t4 with hbbLay, hft4
  std_sl_hl hlive pt7 id7 hprov7 Htok7 Hun7 at t7 with hbbLay, hft7, hsz7
  std_sl_hl hlive pt8 id8 hprov8 Htok8 Hun8 at t8 with hbbLay, hft8, hsz8
  std_sl_hl hlive pt9 id9 hprov9 Htok9 Hun9 at t9 with hbbLay, hft9, hsz9
  have hpt3_inb' : SpecInt.inBounds ((pt3.widen none).thin_pointer.addr + 16) .Unsigned (Target.ptrSize T) = true := by simpa [Size.bytes, ThinPointer.widen] using hpt3_end
  have hpt3_inb_ptr : SpecInt.inBounds pt3.addr .Unsigned (Target.ptrSize T) = true := by rw [hptrSize]; exact std_inBounds_u64_of_le addr3 (addr3 + 16) (Int.le_of_lt hpt3_pos) (by omega) (by simpa [hptrSize, Size.bytes, Size.fromBytesConst] using hpt3_end)
  have hst_inb3 := stackSlotTok_to_live_place_inbounds (GF := GF) id3 .Stack addr3 ⟨16⟩ ⟨3⟩
  icases hst_inb3 $$ Htok3 with ⟨Htok3, #Hinb3⟩
  have hpt3_eq : ({ addr := addr3, provenance := some (id3, ()) } : ThinPointer (BasicProvenance Unit)) = pt3 := rfl
  have hsz_lay_zero : env.computeSize stdLayoutPointee.layout (pt3.widen none).metadata = .ret ⟨16⟩ := rfl
  have hpv3_ref : ⊢@{IProp GF} ptr_valid T env (pt3.widen none) (.Ref .Immutable stdLayoutPointee) := by
    unfold ptr_valid; isplitr; · ipureintro; simpa [ThinPointer.widen] using hpt3_inb_ptr
    isplitr; · ipureintro; dsimp only [PtrType.metaKind, stdLayoutPointee, sizedPointee, ThinPointer.widen]; trivial
    dsimp only [PtrType.safePointee, stdLayoutPointee]; iexists ⟨16⟩, ⟨3⟩; ipureintro
    exact ⟨by simp [ThinPointer.widen]; rfl, by simp [ThinPointer.widen]; rfl, by rw [hptrSize]; decide, by simpa [ThinPointer.widen] using Int.ne_of_gt hpt3_pos, hpt3_al, rfl⟩
  iapply (live_wp_assign_addrOf_local_uninit hwide env TermPost tid (fun _ _ => iprop(False)) (callers ++ [caller_fr]) _ up _ t9 t3 (.Ref .Immutable stdLayoutPointee) stdLayoutPointee stdLayoutTy ⟨16⟩ ⟨3⟩ pt9 pt3 (.own 1) (stdLayoutVal sz.bytes d))
  { exact hbbLay }; { rfl }; { rfl }; { exact hft9 }; { exact hlive.get (by live_mem) }; { exact hft3 }; { exact hlive.get (by live_mem) }; { exact hwf9 }; { rfl }; { exact hsz_lay_zero }; { exact hlay3 }; { exact hpv3_ref }
  inext; isplitl [Hun9]; { iexact Hun9 }; isplitl [Hpt3]; { iexact Hpt3 }; isplitr; { rw [← hpt3_eq]; iexact Hinb3 }; iintro Hpt9 Hpt3 _; dsimp only
  have hpt3_split := live_place_pts_split_iff (GF := GF) env { ptr := pt3.widen none, aligned := true } (Qp.half 1) (Qp.half 1) (stdLayoutVal sz.bytes d) stdLayoutTy
  rw [show DFrac.own (Qp.half 1 + Qp.half 1) = DFrac.own 1 from congrArg DFrac.own (Qp.half_add_half 1)] at hpt3_split; icases hpt3_split.mp $$ Hpt3 with ⟨Hpt3a, Hpt3b⟩
  let D_sz : IProp GF := iprop(live_place_pts T env { ptr := pt3.widen none, aligned := true } (.own (Qp.half 1)) (stdLayoutVal sz.bytes d) stdLayoutTy ∗ live_place_inbounds T { ptr := pt3.widen none, aligned := true } ⟨16⟩)
  let Pre_sz : SpecList (MrValue × Ty) → IProp GF := fun args => iprop(⌜args = [(.Ptr (pt3.widen none), stdLayoutRefTy)] ∧ (pt3.widen none).metadata = none ∧ 0 < (pt3.widen none).thin_pointer.addr ∧ (⟨3⟩ : Align).isAligned (pt3.widen none).thin_pointer.addr = true ∧ SpecInt.inBounds ((pt3.widen none).thin_pointer.addr + 16) .Unsigned (Target.ptrSize T) = true ∧ IsValidStdAlign d⌝ ∗ D_sz)
  let Post_sz : MrValue → IProp GF := fun rv => iprop(⌜rv = .Int sz.bytes⌝ ∗ D_sz)
  iapply (std_live_wp_call_1_ptr hwide env TermPost tid (fun _ _ => iprop(False)) (callers ++ [caller_fr]) _ up _ sizeName stdFnPtrTy func.calling_convention t9 t8 w3 uw3 sizeFn sizePtr pt9 pt8 stdLayoutRefTy stdLayoutRefTy u64Ty asz (.Ptr (pt3.widen none)) D_sz Pre_sz Post_sz)
  { exact hbbLay }; { rfl }; { rfl }; { exact hft9 }; { exact hlive.get (by live_mem) }; { exact hwf9 }
  · iintro ⟨Hpt3_d, #Hinb3_d⟩; ihave Hchk := live_checkValueDeref_ptr_sized (threadWP env TermPost) NoErrPost tid env { ptr := pt3.widen none, aligned := true } (.own (Qp.half 1)) (stdLayoutVal sz.bytes d) stdLayoutTy (.Ref .Immutable stdLayoutPointee) stdLayoutPointee ⟨16⟩ ⟨3⟩ rfl hsz_lay_zero rfl $$ [Hpt3_d Hinb3_d]; · iframe Hpt3_d Hinb3_d
    iexact Hchk
  { exact hft8 }; { exact hlive.get (by live_mem) }; { exact hsz_ptr }; { exact hsz_from }; { exact hsz_wf }; { exact hsz_vsz }; { exact hsz_conv }; { exact hsz_ret }; { exact std_abi_self_u64 }; { exact hsz_args }; { exact hsz_a1 }; { exact std_abi_self_ref_layout }
  inext; isplitl [Hun8]; { iexact Hun8 }; isplitl [Hpt9]; { iexact Hpt9 }
  isplitl [Hpt3a]; · dsimp only [D_sz]; isplitl [Hpt3a]; { iexact Hpt3a }; rw [← hpt3_eq]; iexact Hinb3
  isplitl [Hpt3b]; · isplitr; · ipureintro; exact ⟨rfl, rfl, hpt3_pos, hpt3_al, hpt3_inb', hd⟩
                     dsimp only [D_sz]; isplitl [Hpt3b]; { iexact Hpt3b }; rw [← hpt3_eq]; iexact Hinb3
  isplitr; { iapply HSzFn $$ %(pt3.widen none) }; iintro %rv_sz ⟨%hrv_sz, Hpt3b, _⟩ _ Hpt8 Hun9' ⟨Hpt3a, _⟩; subst hrv_sz; dsimp only [StackFrame.jumpToBlock]
  ihave Hpt3 := hpt3_split.mpr $$ [Hpt3a Hpt3b]; · iframe Hpt3a Hpt3b
  iapply (box_step_opt_validate_noSafe_goto hwide env TermPost tid (fun _ _ => iprop(False)) (callers ++ [caller_fr]) func _ (.BackToCaller (some nb) ub caller_ret_ptr) up w3 b_size w3_stmts t8 u64Ty pt8 (.Int sz.bytes) hbbW3 hw3 hft8 (hlive.get (by live_mem)) hwf8 hno_u64)
  inext; isplitl [Hpt8]; { iexact Hpt8 }; iintro Hpt8
  std_goto_hb hbbSize; std_sd_un_hb hlive Htok9 Hun9' at t9 with hbbLoop, hft9
  have hrel_ne : @GlobalEnv.evalRelOp (BasicProvenance Unit) .Ne (compare sz.bytes 0) = (.Bool true, .Bool) := by simp [GlobalEnv.evalRelOp, Int.compare_eq_gt.mpr hsz_pos]
  iapply (std_live_wp_assign_relop_int_zero_uninit hwide env TermPost tid (fun _ _ => iprop(False)) (callers ++ [caller_fr]) _ up _ t7 t8 .Ne u64IntTy pt7 pt8 (.own 1) sz.bytes)
  { exact hbbLoop }; { rfl }; { rfl }; { exact hft7 }; { exact hlive.get (by live_mem) }; { exact hft8 }; { exact hlive.get (by live_mem) }; { exact hwf7 }; { exact hwf8 }; { decide }; { exact hrel_ne }
  inext; isplitl [Hun7]; { iexact Hun7 }; isplitl [Hpt8]; { iexact Hpt8 }; iintro Hpt7 Hpt8; dsimp only
  iapply (std_live_wp_switch_bool_transmute env TermPost tid (fun _ _ => iprop(False)) (callers ++ [caller_fr]) _ up _ t7 pt7 ⟨[(0, b_zst)]⟩ b_nz (.own 1) true emp)
  { exact hbbLoop }; { rfl }; { rfl }; { exact hft7 }; { exact hlive.get (by live_mem) }; { exact hwf7 }; inext; isplitl [Hpt7]; { iexact Hpt7 }; isplitr; { iempintro }; iintro Hpt7 _; dsimp only [StackFrame.jumpToBlock]
  rw [show ((⟨[(0, b_zst)]⟩ : SpecMap Int BbName).get (if true then 1 else 0)).getD b_nz = b_nz from rfl]
  std_goto_hb hbbNz
  dsimp only [StackFrame.jumpToBlock]
  iapply (box_drop_join_tail hwide env TermPost func castFn fromFn deallocFn castName fromName deallocName t2 t3 t7 t8 t10 t11 t12 t13 t14 t15 c_cast c_from c_da1 c_da2 c_da3 b_join w4 b_cast w5 b_from w6 b_dealloc b_ret nb uw4 uw5 uw6 ub w4_stmts w5_stmts w6_stmts retagLay boxTy elemTy boxRawTy u8BoxRawTy allocTy allocTy_u8 elemPointee boxPointee hdLay hdLay_u8 allocHead allocHead_u8 off1 off_u8 sz al d tid callers caller_fr up caller_ret_ptr ret_ptr p1 pt2 pt3 pt7 pt8 p_box heapPtr castPtr fromPtr deallocPtr id0 id1 id2 id3 id7 id8 aid Back _)
  · exact hbox
  · exact hmk
  · exact hbx_lay
  · exact hwf_bx
  · exact hbr
  · exact hal_br
  · exact hlay_br
  · exact hu8br
  · exact hal_u8
  · exact hlay_u8br
  · exact hwf
  · exact hret
  · intro t ht; exact ht_ge t (by simp at ht ⊢; rcases ht with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp)
  · have hsub : [ln 0, ln 1, t2, t3, t7, t8, t10, t11, t12, t13, t14, t15].Sublist [ln 0, ln 1, t2, t3, t4, t5, t6, t7, t8, t9, t10, t11, t12, t13, t14, t15] := by
      repeat first | exact .refl _ | apply List.Sublist.cons_cons | apply List.Sublist.cons
    exact ht_nodup.sublist hsub
  · exact hf0
  · exact hf1
  · exact hft2
  · exact hft3
  · exact hft7
  · exact hft8
  · exact hft10
  · exact hft11
  · exact hft12
  · exact hft13
  · exact hft14
  · exact hft15
  · exact hprov0
  · exact hprov1
  · exact hprov2
  · exact hprov3
  · exact hprov7
  · exact hprov8
  · exact hpbox_meta
  · exact hpbox_al
  · exact hbx_inh
  · exact hheap_meta
  · exact hheap_pos
  · exact hheap_al
  · exact hheap_inb
  · exact hbbJoin
  · exact hbbW4
  · exact hw4
  · exact hbbCast
  · exact hbbW5
  · exact hw5
  · exact hbbFrom
  · exact hbbW6
  · exact hw6
  · exact hbbDealloc
  · exact hbbRet
  · exact hc_ptr
  · exact hc_from
  · exact hc_wf
  · exact hc_vsz
  · exact hc_conv
  · exact hc_ret
  · exact hc_args
  · exact hc_a0
  · exact hf_ptr
  · exact hf_from
  · exact hf_wf
  · exact hf_vsz
  · exact hf_conv
  · exact hf_ret
  · exact hf_args
  · exact hf_a0
  · exact hda_ptr
  · exact hda_from
  · exact hda_wf
  · exact hda_vsz
  · exact hda_conv
  · exact hda_ret
  · exact hda_args
  · exact hda_a1
  · exact hda_a2
  · exact hda_a3
  · exact hlive
  isplitr; { iexact HCastFn }; isplitr; { iexact HFromFn }; isplitr; { iexact HdaFn }
  iframe Htok0 Hun0 Htok1 Hp1 Htok2 Hpt2 Htok3 Hpt3 Htok7 Hpt7 Htok8 Hpt8 Hbox Htok_heap Hun_heap HdstU Hcont

private theorem box_dropGlue_call_tail {T : Type} [Target T]
    {hlc : HasLC} {GF : BundledGFunctors} [InvGS_gen hlc GF] [BasicMemGS T GF] [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF]
    (hwide : Target.WidePtrWf T) (env : GlobalEnv (BasicMem T)) (TermPost : TerminationInfo → IProp GF) (func boxDropFn : Function) (boxDropName : FnName)
    (t2 t3 t4 t5 t6 c_bd : LocalName) (b_after6 w1 b_afterCall b_ret nb : BbName) (uw_call ub : Option BbName) (w1_stmts : List Statement)
    (boxTy : Ty) (elemTy : Ty) (boxPointee : PointeeInfo) (sz : Size) (al : Align) (aid : AllocId) (inVal : MrValue) (Back : MrValue → IProp GF)
    (caller_ret_ptr ret_ptr p1 pt2 pt3 pt4 pt5 pt6 : ThinPointer (BasicProvenance Unit)) (p_box heapPtr : Pointer (BasicProvenance Unit)) (boxDropPtr : ThinPointer (BasicProvenance Unit))
    (id0 id1 id2 id3 id4 id5 id6 : AllocId) (tid : ThreadId) (callers : SpecList (StackFrame (BasicMem T))) (caller_fr : StackFrame (BasicMem T))
    (up : SpecList (ThinPointer (BasicProvenance Unit))) (locals : SpecMap LocalName (ThinPointer (BasicProvenance Unit)))
    (hwf : func.Wf T env.prog) (hret : func.ret = ln 0) (ht_nodup : [ln 0, ln 1, t2, t3, t4, t5, t6].Nodup)
    (hf0 : func.locals.get (ln 0) = some unitTy) (hf1 : func.locals.get (ln 1) = some (mutRefTy boxPointee)) (hft2 : func.locals.get t2 = some (mutRefTy boxPointee))
    (hft3 : func.locals.get t3 = some unitTy) (hft4 : func.locals.get t4 = some (mutRefTy boxPointee)) (hft5 : func.locals.get t5 = some unitTy) (hft6 : func.locals.get t6 = some stdThinRawTy)
    (hwf_bx : boxTy.Wf T env.prog) (hpbox_meta : p_box.metadata = none) (hpbox_al : (Target.ptrAlign T).isAligned p_box.thin_pointer.addr = true)
    (hbx_lay : boxPointee.layout = .Sized (Target.ptrSize T) (Target.ptrAlign T)) (hbx_inh : boxPointee.inhabited = true) (hlay_box : boxTy.layout? T = some (.Sized (Target.ptrSize T) (Target.ptrAlign T)))
    (hprov0 : ret_ptr.provenance = some (id0, ())) (hprov1 : p1.provenance = some (id1, ())) (hprov2 : pt2.provenance = some (id2, ()))
    (hprov3 : pt3.provenance = some (id3, ())) (hprov4 : pt4.provenance = some (id4, ())) (hprov5 : pt5.provenance = some (id5, ())) (hprov6 : pt6.provenance = some (id6, ()))
    (hbbAfter6 : func.blocks.get b_after6 = some ⟨[.Assign (.Local t2) (.AddrOf (.Deref (.Load (.Local (ln 1))) boxTy) (.Ref .Mutable boxPointee))], .Call (.Constant (.FnPointer boxDropName) stdFnPtrTy) func.calling_convention [.InPlace (.Local t2)] (.Local t3) (some w1) uw_call, .Regular⟩)
    (hbbW1 : func.blocks.get w1 = some ⟨w1_stmts, .Goto b_afterCall, .Regular⟩) (hw1 : w1_stmts = [] ∨ w1_stmts = [.Validate (.Local t3) false])
    (hbbAfterCall : func.blocks.get b_afterCall = some ⟨[.PlaceMention (.Deref (boxRawAddrExpr (ln 1) boxTy) unitTy)], .Goto b_ret, .Regular⟩)
    (hbbRet : func.blocks.get b_ret = some ⟨[.Assign (.Local (ln 0)) (.Tuple [] unitTy)], .Return, .Regular⟩)
    (hbd_ptr : env.fn_ptrs.get boxDropName = some boxDropPtr) (hbd_from : (env.fnFromPtr (.Ptr (boxDropPtr.widen none))).run = .ret (.ok boxDropFn))
    (hbd_wf : Function.Wf T boxDropFn env.prog) (hbd_vsz : boxDropFn.localsValidSize T = true) (hbd_conv : func.calling_convention = boxDropFn.calling_convention)
    (hbd_ret : boxDropFn.locals.get boxDropFn.ret = some unitTy) (hbd_args : boxDropFn.args = [c_bd]) (hbd_a0 : boxDropFn.locals.get c_bd = some (mutRefTy boxPointee))
    (hlive : LiveLocals (ln 2) locals [(t6, pt6), (t5, pt5), (t4, pt4), (t3, pt3), (t2, pt2), (ln 0, ret_ptr), (ln 1, p1)]) :
    let hpPlace : MrPlace := { ptr := heapPtr, aligned := true }; let p_bx : MrPlace := { ptr := p_box, aligned := true }
    (live_fn_spec env TermPost boxDropFn (fun args => iprop(⌜args = [(.Ptr p_box, mutRefTy boxPointee)] ∧ p_box.metadata = none⌝ ∗ liveMutRefD T env boxTy (Target.ptrSize T) p_bx (.Ptr heapPtr) (fun w => liveMutRefD T env boxTy (Target.ptrSize T) p_bx w Back) ∗ stackSlotTok T aid .Heap heapPtr.thin_pointer.addr sz al ∗ live_place_pts_uninit T env hpPlace (.own 1) elemTy)) (fun rv => iprop(⌜rv = .Tuple []⌝ ∗ liveMutRefD T env boxTy (Target.ptrSize T) p_bx (.Ptr heapPtr) (fun w => liveMutRefD T env boxTy (Target.ptrSize T) p_bx w Back))) ∗
      stackSlotTok T id0 .Stack ret_ptr.addr Size.ZERO Align.ONE ∗ live_place_pts_uninit T env { ptr := ret_ptr.widen none, aligned := true } (.own 1) unitTy ∗
      stackSlotTok T id1 .Stack p1.addr (Target.ptrSize T) (Target.ptrAlign T) ∗ live_place_pts T env { ptr := p1.widen none, aligned := true } (.own 1) (.Ptr p_box) (mutRefTy boxPointee) ∗
      stackSlotTok T id2 .Stack pt2.addr (Target.ptrSize T) (Target.ptrAlign T) ∗ live_place_pts_uninit T env { ptr := pt2.widen none, aligned := true } (.own 1) (mutRefTy boxPointee) ∗
      stackSlotTok T id3 .Stack pt3.addr Size.ZERO Align.ONE ∗ live_place_pts_uninit T env { ptr := pt3.widen none, aligned := true } (.own 1) unitTy ∗
      stackSlotTok T id4 .Stack pt4.addr (Target.ptrSize T) (Target.ptrAlign T) ∗ live_place_pts_uninit T env { ptr := pt4.widen none, aligned := true } (.own 1) (mutRefTy boxPointee) ∗
      stackSlotTok T id5 .Stack pt5.addr Size.ZERO Align.ONE ∗ live_place_pts_uninit T env { ptr := pt5.widen none, aligned := true } (.own 1) unitTy ∗
      stackSlotTok T id6 .Stack pt6.addr (Target.ptrSize T) (Target.ptrAlign T) ∗ live_place_pts T env { ptr := pt6.widen none, aligned := true } (.own 1) (.Ptr (heapPtr.thin_pointer.widen none)) stdThinRawTy ∗
      liveMutRefD T env boxTy (Target.ptrSize T) p_bx (.Ptr heapPtr) Back ∗ stackSlotTok T aid .Heap heapPtr.thin_pointer.addr sz al ∗ live_place_pts T env hpPlace (.own 1) inVal elemTy ∗
      live_place_pts_uninit T env { ptr := caller_ret_ptr.widen none, aligned := true } (.own 1) unitTy ∗
      (∀ ret_val caller_th', ⌜({ stack := callers ++ [caller_fr], state := .Enabled, unwind_payloads := up } : Thread (BasicMem T)).jumpToBlock nb = .ret caller_th'⌝ -∗ (⌜ret_val = .Tuple []⌝ ∗ liveMutRefD T env boxTy (Target.ptrSize T) p_bx (.Ptr heapPtr) Back) -∗ live_place_pts T env { ptr := caller_ret_ptr.widen none, aligned := true } (.own 1) ret_val unitTy -∗ threadWP env TermPost tid caller_th')) ⊢
      cfg_region_wp env TermPost tid (fun _ _ => iprop(False)) { stack := (callers ++ [caller_fr]) ++ [⟨func, locals, .BackToCaller (some nb) ub caller_ret_ptr, b_after6, 0, ()⟩], state := .Enabled, unwind_payloads := up } := by
  intro hpPlace p_bx
  have hne01 : ln 0 ≠ ln 1 := by decide
  have hne02 := box_nodup_get_ne ht_nodup 0 2 (by simp) (by simp) (by decide); have hne03 := box_nodup_get_ne ht_nodup 0 3 (by simp) (by simp) (by decide)
  have hne04 := box_nodup_get_ne ht_nodup 0 4 (by simp) (by simp) (by decide); have hne05 := box_nodup_get_ne ht_nodup 0 5 (by simp) (by simp) (by decide); have hne06 := box_nodup_get_ne ht_nodup 0 6 (by simp) (by simp) (by decide)
  have hwf0 : unitTy.Wf T env.prog := (Function.wf_locals_get hwf hf0).1; have hwf1 : (mutRefTy boxPointee).Wf T env.prog := (Function.wf_locals_get hwf hf1).1
  have hwf2 : (mutRefTy boxPointee).Wf T env.prog := (Function.wf_locals_get hwf hft2).1; have hwf6 : stdThinRawTy.Wf T env.prog := (Function.wf_locals_get hwf hft6).1
  have hno_u : unitTy.hasNoSafePtrs = true := by simp [unitTy, Ty.hasNoSafePtrs, Ty.hasNoSafePtrsFields]
  have hlay0 : unitTy.layout? T = some (.Sized Size.ZERO Align.ONE) := box_unitTy_layout? T
  have hlay1 : (mutRefTy boxPointee).layout? T = some (.Sized (Target.ptrSize T) (Target.ptrAlign T)) := by unfold mutRefTy Ty.layout?; simp [PtrType.metaKind, LayoutStrategy.metaKind, hbx_lay]; rw [show ((PointerMetaKind.None == PointerMetaKind.None) : Bool) = true from rfl]; simp
  have hlay6 : stdThinRawTy.layout? T = some (.Sized (Target.ptrSize T) (Target.ptrAlign T)) := std_rawPtr_layout?_none T
  have hcompat_u : checkAbiCompatibility unitTy unitTy = .ret true := box_abi_self_unit
  have hcompat_ref : checkAbiCompatibility (mutRefTy boxPointee) (mutRefTy boxPointee) = .ret true := by rw [checkAbiCompatibility.eq_def]; simp [PtrType.metaKind, LayoutStrategy.metaKind, hbx_lay]; rfl
  iintro ⟨#HbdFn, Htok0, Hun0, Htok1, Hp1, Htok2, Hun2, Htok3, Hun3, Htok4, Hun4, Htok5, Hun5, Htok6, Hpt6, Hbox, Htok_heap, Hp_el, HdstU, Hcont⟩
  ihave Hun_el := live_place_pts_to_uninit env hpPlace (.own 1) inVal elemTy $$ Hp_el
  iapply (live_wp_assign_addrOf_deref_handle_uninit hwide env TermPost tid (fun _ _ => iprop(False)) (callers ++ [caller_fr]) _ up _ t2 (ln 1) boxPointee boxTy (Target.ptrSize T) (Target.ptrAlign T) pt2 p1 p_box (.own 1) (.Ptr heapPtr) Back)
  { exact hbbAfter6 }; { rfl }; { rfl }; { exact hft2 }; { exact hlive.get (by live_mem) }; { exact hf1 }; { exact hlive.get (by live_mem) }; { exact hwf2 }; { exact hpbox_meta }; { rw [hbx_lay, hpbox_meta]; rfl }; { rw [hbx_lay, hpbox_meta]; rfl }; { exact hlay_box }
  inext; isplitl [Hun2]; { iexact Hun2 }; isplitl [Hp1]; { iexact Hp1 }; isplitl [Hbox]; { iexact Hbox }; iintro Hpt2 Hp1 Hbox_reb; dsimp only
  let BackR : MrValue → IProp GF := fun w => liveMutRefD T env boxTy (Target.ptrSize T) p_bx w Back
  let Pre_bd : SpecList (MrValue × Ty) → IProp GF := fun args => iprop(⌜args = [(.Ptr p_box, mutRefTy boxPointee)] ∧ p_box.metadata = none⌝ ∗ liveMutRefD T env boxTy (Target.ptrSize T) p_bx (.Ptr heapPtr) BackR ∗ stackSlotTok T aid .Heap heapPtr.thin_pointer.addr sz al ∗ live_place_pts_uninit T env hpPlace (.own 1) elemTy)
  let Post_bd : MrValue → IProp GF := fun rv => iprop(⌜rv = .Tuple []⌝ ∗ liveMutRefD T env boxTy (Target.ptrSize T) p_bx (.Ptr heapPtr) BackR)
  iapply (box_call_1_ptr_pre hwide env TermPost tid (fun _ _ => iprop(False)) (callers ++ [caller_fr]) _ up _ boxDropName stdFnPtrTy func.calling_convention t2 t3 w1 uw_call boxDropFn boxDropPtr pt2 pt3 (mutRefTy boxPointee) (mutRefTy boxPointee) unitTy c_bd (.Ptr p_box) Pre_bd Post_bd)
  { exact hbbAfter6 }; { rfl }; { rfl }; { exact hft2 }; { exact hlive.get (by live_mem) }; { exact hwf2 }
  · iintro ⟨%_, Hreb, Htk, Hel⟩; ihave Hw := live_checkValueDeref_mutRefHandle (threadWP env TermPost) NoErrPost tid env p_bx (.Ptr heapPtr) boxTy (.Ref .Mutable boxPointee) boxPointee (Target.ptrSize T) (Target.ptrAlign T) BackR rfl (by rw [hbx_lay, hpbox_meta]; rfl) hlay_box $$ Hreb; iapply IrisITree.wpi_wand $$ Hw; iintro %_ Hreb'; isplitr; { ipureintro; exact ⟨rfl, hpbox_meta⟩ }; iframe Hreb' Htk Hel
  { exact hft3 }; { exact hlive.get (by live_mem) }; { exact hbd_ptr }; { exact hbd_from }; { exact hbd_wf }; { exact hbd_vsz }; { exact hbd_conv }; { exact hbd_ret }; { exact hcompat_u }; { exact hbd_args }; { exact hbd_a0 }; { exact hcompat_ref }
  inext; isplitl [Hun3]; { iexact Hun3 }; isplitl [Hpt2]; { iexact Hpt2 }; isplitl [Hbox_reb Htok_heap Hun_el]; { isplitr; { ipureintro; exact ⟨rfl, hpbox_meta⟩ }; iframe Hbox_reb Htok_heap Hun_el }
  isplitr; { iexact HbdFn }; iintro %rv_bd ⟨%hrv_bd, Hbox_reb⟩ _ Hpt3 Hun2'; subst hrv_bd; dsimp only [StackFrame.jumpToBlock]
  iapply (box_step_opt_validate_noSafe_goto hwide env TermPost tid (fun _ _ => iprop(False)) (callers ++ [caller_fr]) func _ (.BackToCaller (some nb) ub caller_ret_ptr) up w1 b_afterCall w1_stmts t3 unitTy pt3 (.Tuple []) hbbW1 hw1 hft3 (hlive.get (by live_mem)) hwf0 hno_u)
  inext; isplitl [Hpt3]; { iexact Hpt3 }; iintro Hpt3
  ihave Hbox := liveMutRefD_collapse env boxTy (Target.ptrSize T) p_bx (.Ptr heapPtr) Back $$ Hbox_reb
  iapply (box_step_placeMention_deref_boxUnit env TermPost tid (fun _ _ => iprop(False)) (callers ++ [caller_fr]) _ up _ (ln 1) boxPointee boxTy p1 p_box (.own 1) (.Ptr heapPtr) Back)
  { exact hbbAfterCall }; { rfl }; { rfl }; { exact hf1 }; { exact hlive.get (by live_mem) }; { exact hwf1 }; { exact hwf_bx }; { exact hpbox_meta }; { exact hbx_lay }; { exact hbx_inh }; { exact hlay_box }; { exact hpbox_al }
  inext; isplitl [Hp1]; { iexact Hp1 }; isplitl [Hbox]; { iexact Hbox }; iintro Hp1 Hbox; dsimp only
  std_goto_hb hbbAfterCall
  dsimp only [StackFrame.jumpToBlock]
  iapply (std_live_wp_assign_unitTuple_uninit hwide env TermPost tid (fun _ _ => iprop(False)) (callers ++ [caller_fr]) _ up _ (ln 0) ret_ptr)
  { exact hbbRet }; { rfl }; { rfl }; { exact hf0 }; { exact hlive.get (by live_mem) }; { exact hwf0 }
  inext; isplitl [Hun0]; { iexact Hun0 }; iintro Hp0; dsimp only
  have hperm_ret := hlive.perm_ret (ret := ln 0) (ptr := ret_ptr) [(t6, pt6), (t5, pt5), (t4, pt4), (t3, pt3), (t2, pt2), (ln 1, p1)] (by live_mem)
    (by simp only [List.getElem_cons_succ, List.getElem_cons_zero] at hne02 hne03 hne04 hne05 hne06; rw [std_removeLocal_cons_ne hne06.symm, std_removeLocal_cons_ne hne05.symm, std_removeLocal_cons_ne hne04.symm, std_removeLocal_cons_ne hne03.symm, std_removeLocal_cons_ne hne02.symm, std_removeLocal_cons_eq, std_removeLocal_cons_ne hne01.symm, std_removeLocal_nil])
  rw [← hret] at hperm_ret
  let Post_bd : MrValue → IProp GF := fun rv => iprop(⌜rv = .Tuple []⌝ ∗ liveMutRefD T env boxTy (Target.ptrSize T) p_bx (.Ptr heapPtr) Back)
  iapply (live_wp_return_fn_live hwide env TermPost tid (fun _ _ => iprop(False)) caller_fr _ callers up _ nb ub caller_ret_ptr ret_ptr unitTy (.Tuple []) id0 Size.ZERO Align.ONE [(t6, pt6), (t5, pt5), (t4, pt4), (t3, pt3), (t2, pt2), (ln 1, p1)] Post_bd)
  { exact hbbRet }; { rfl }; { rfl }; { rfl }; { rw [hret]; exact hf0 }; { rw [hret]; exact hlive.get (by live_mem) }; { exact hperm_ret }; { exact hprov0 }; { exact hlay0 }; { exact hwf0 }; { exact hno_u }
  isplitl [Htok0]; { iexact Htok0 }; isplitl [Hp0]; { iexact Hp0 }; isplitl [HdstU]; { iexact HdstU }; isplitl [Hcont]; { iexact Hcont }
  isplitr [Hbox]
  · dsimp only [StackFrame.jumpToBlock, listSep]
    isplitl [Htok6 Hpt6]; · iapply (live_local_slot_res_of_pts env func t6 pt6 id6 (Target.ptrSize T) (Target.ptrAlign T) (.Ptr (heapPtr.thin_pointer.widen none)) stdThinRawTy hft6 hlay6 hprov6); isplitl [Htok6]; { iexact Htok6 }; iexact Hpt6
    isplitl [Htok5 Hun5]; · iapply (live_local_slot_res_of_uninit env func t5 pt5 id5 Size.ZERO Align.ONE unitTy hft5 hlay0 hprov5); isplitl [Htok5]; { iexact Htok5 }; iexact Hun5
    isplitl [Htok4 Hun4]; · iapply (live_local_slot_res_of_uninit env func t4 pt4 id4 (Target.ptrSize T) (Target.ptrAlign T) (mutRefTy boxPointee) hft4 hlay1 hprov4); isplitl [Htok4]; { iexact Htok4 }; iexact Hun4
    isplitl [Htok3 Hpt3]; · iapply (live_local_slot_res_of_pts env func t3 pt3 id3 Size.ZERO Align.ONE (.Tuple []) unitTy hft3 hlay0 hprov3); isplitl [Htok3]; { iexact Htok3 }; iexact Hpt3
    isplitl [Htok2 Hun2']; · iapply (live_local_slot_res_of_uninit env func t2 pt2 id2 (Target.ptrSize T) (Target.ptrAlign T) (mutRefTy boxPointee) hft2 hlay1 hprov2); isplitl [Htok2]; { iexact Htok2 }; iexact Hun2'
    isplitl [Htok1 Hp1]; · iapply (live_local_slot_res_of_pts env func (ln 1) p1 id1 (Target.ptrSize T) (Target.ptrAlign T) (.Ptr p_box) (mutRefTy boxPointee) hf1 hlay1 hprov1); isplitl [Htok1]; { iexact Htok1 }; iexact Hp1
    iempintro
  · isplitr; { ipureintro; rfl }; iexact Hbox

/-- `Box<T>::DropGlue` (`arc mono #20`, `containers mono #23`, `bbs=15`) for leaf non-`Drop` `elemTy`. -/
theorem std_live_fn_spec_boxDropGlue {T : Type} [Target T] (hwide : Target.WidePtrWf T)
    {hlc : HasLC} {GF : BundledGFunctors} [InvGS_gen hlc GF] [BasicMemGS T GF] [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF]
    (env : GlobalEnv (BasicMem T)) (TermPost : TerminationInfo → IProp GF) (func boxDropFn : Function) (boxDropName : FnName)
    (t2 t3 t4 t5 t6 c_bd : LocalName) (b0 b1 b_after6 w1 b_afterCall b_ret : BbName) (uw_call : Option BbName) (w1_stmts : List Statement)
    (boxTy elemTy boxRawTy allocTy : Ty) (elemPointee boxPointee : PointeeInfo) (callerPtrTy : PtrType) (hdLay allocHead : TupleHeadLayout) (off1 : Offset)
    (p_box heapPtr : Pointer (BasicProvenance Unit)) (sz : Size) (al : Align) (aid : AllocId) (inVal : MrValue) (Back : MrValue → IProp GF)
    (boxDropPtr : ThinPointer (BasicProvenance Unit)) (hcaller_mk : callerPtrTy.metaKind = .None)
    (hpbox_nz : p_box.thin_pointer.addr ≠ 0) (hpbox_al : (Target.ptrAlign T).isAligned p_box.thin_pointer.addr = true) (hbx_inh : boxPointee.inhabited = true)
    (hbox : boxTy = stdBoxTy elemPointee) (hmk : elemPointee.layout.metaKind = .None) (hbx_lay : boxPointee.layout = .Sized (Target.ptrSize T) (Target.ptrAlign T))
    (hwf_bx : boxTy.Wf T env.prog) (hwf_br : boxRawTy.Wf T env.prog) (hwf_nn : (nonNullTy .None).Wf T env.prog) (hlay_pt : elemPointee.layout = .Sized sz al) (hlay_el : elemTy.layout? T = some (.Sized sz al))
    (hbr : boxRawTy = .Tuple [(Size.ZERO, nonNullTy .None), (off1, allocTy)] hdLay none) (hal_br : allocTy = .Tuple [] allocHead none)
    (hlay_al : allocTy.layout? T = some (.Sized Size.ZERO Align.ONE)) (hoff1 : off1.bytesNat ≤ (Target.ptrSize T).bytesNat) (hlay_br : boxRawTy.layout? T = some (.Sized (Target.ptrSize T) (Target.ptrAlign T)))
    (hwf : func.Wf T env.prog) (hargs : func.args = [ln 1]) (hret : func.ret = ln 0) (hstart : func.start = b0)
    (ht_ge : ∀ t ∈ [t2, t3, t4, t5, t6], compare (ln 2) t ≠ .gt) (ht_nodup : [ln 0, ln 1, t2, t3, t4, t5, t6].Nodup)
    (hf0 : func.locals.get (ln 0) = some unitTy) (hf1 : func.locals.get (ln 1) = some (mutRefTy boxPointee)) (hft2 : func.locals.get t2 = some (mutRefTy boxPointee))
    (hft3 : func.locals.get t3 = some unitTy) (hft4 : func.locals.get t4 = some (mutRefTy boxPointee)) (hft5 : func.locals.get t5 = some unitTy) (hft6 : func.locals.get t6 = some stdThinRawTy)
    (hbb0 : func.blocks.get b0 = some ⟨[.Validate (.Local (ln 1)) true], .Goto b1, .Regular⟩)
    (hbb1 : func.blocks.get b1 = some ⟨[.StorageLive t2, .StorageLive t3, .StorageLive t4, .StorageLive t5, .StorageLive t6, .Assign (.Local t6) (.UnOp (.Cast (.Transmute stdThinRawTy)) (.Load (.Field (.Deref (boxRawAddrExpr (ln 1) boxTy) boxRawTy) 0))), .PlaceMention (.Deref (.Load (.Local t6)) elemTy)], .Goto b_after6, .Regular⟩)
    (hbbAfter6 : func.blocks.get b_after6 = some ⟨[.Assign (.Local t2) (.AddrOf (.Deref (.Load (.Local (ln 1))) boxTy) (.Ref .Mutable boxPointee))], .Call (.Constant (.FnPointer boxDropName) stdFnPtrTy) func.calling_convention [.InPlace (.Local t2)] (.Local t3) (some w1) uw_call, .Regular⟩)
    (hbbW1 : func.blocks.get w1 = some ⟨w1_stmts, .Goto b_afterCall, .Regular⟩) (hw1 : w1_stmts = [] ∨ w1_stmts = [.Validate (.Local t3) false])
    (hbbAfterCall : func.blocks.get b_afterCall = some ⟨[.PlaceMention (.Deref (boxRawAddrExpr (ln 1) boxTy) unitTy)], .Goto b_ret, .Regular⟩)
    (hbbRet : func.blocks.get b_ret = some ⟨[.Assign (.Local (ln 0)) (.Tuple [] unitTy)], .Return, .Regular⟩)
    (hbd_ptr : env.fn_ptrs.get boxDropName = some boxDropPtr) (hbd_from : (env.fnFromPtr (.Ptr (boxDropPtr.widen none))).run = .ret (.ok boxDropFn))
    (hbd_wf : Function.Wf T boxDropFn env.prog) (hbd_vsz : boxDropFn.localsValidSize T = true) (hbd_conv : func.calling_convention = boxDropFn.calling_convention)
    (hbd_ret : boxDropFn.locals.get boxDropFn.ret = some unitTy) (hbd_args : boxDropFn.args = [c_bd]) (hbd_a0 : boxDropFn.locals.get c_bd = some (mutRefTy boxPointee)) :
    let hpPlace : MrPlace := { ptr := heapPtr, aligned := true }; let p_bx : MrPlace := { ptr := p_box, aligned := true }
    live_fn_spec env TermPost boxDropFn
      (fun args => iprop(⌜args = [(.Ptr p_box, mutRefTy boxPointee)] ∧ p_box.metadata = none⌝ ∗ liveMutRefD T env boxTy (Target.ptrSize T) p_bx (.Ptr heapPtr) (fun w => liveMutRefD T env boxTy (Target.ptrSize T) p_bx w Back) ∗ stackSlotTok T aid .Heap heapPtr.thin_pointer.addr sz al ∗ live_place_pts_uninit T env hpPlace (.own 1) elemTy))
      (fun rv => iprop(⌜rv = .Tuple []⌝ ∗ liveMutRefD T env boxTy (Target.ptrSize T) p_bx (.Ptr heapPtr) (fun w => liveMutRefD T env boxTy (Target.ptrSize T) p_bx w Back))) ⊢
      live_fn_spec env TermPost func
        (fun args => iprop(⌜args = [(.Ptr p_box, .Ptr callerPtrTy)] ∧ p_box.metadata = none⌝ ∗ liveMutRefD T env boxTy (Target.ptrSize T) p_bx (.Ptr heapPtr) Back ∗ stackSlotTok T aid .Heap heapPtr.thin_pointer.addr sz al ∗ live_place_pts T env hpPlace (.own 1) inVal elemTy))
        (fun rv => iprop(⌜rv = .Tuple []⌝ ∗ liveMutRefD T env boxTy (Target.ptrSize T) p_bx (.Ptr heapPtr) Back)) := by
  intro hpPlace p_bx
  have hne01 : ln 0 ≠ ln 1 := by decide
  have hne02 := box_nodup_get_ne ht_nodup 0 2 (by simp) (by simp) (by decide); have hne12 := box_nodup_get_ne ht_nodup 1 2 (by simp) (by simp) (by decide)
  have hne03 := box_nodup_get_ne ht_nodup 0 3 (by simp) (by simp) (by decide); have hne13 := box_nodup_get_ne ht_nodup 1 3 (by simp) (by simp) (by decide); have hne23 := box_nodup_get_ne ht_nodup 2 3 (by simp) (by simp) (by decide)
  have hne04 := box_nodup_get_ne ht_nodup 0 4 (by simp) (by simp) (by decide); have hne14 := box_nodup_get_ne ht_nodup 1 4 (by simp) (by simp) (by decide); have hne24 := box_nodup_get_ne ht_nodup 2 4 (by simp) (by simp) (by decide); have hne34 := box_nodup_get_ne ht_nodup 3 4 (by simp) (by simp) (by decide)
  have hne05 := box_nodup_get_ne ht_nodup 0 5 (by simp) (by simp) (by decide); have hne15 := box_nodup_get_ne ht_nodup 1 5 (by simp) (by simp) (by decide); have hne25 := box_nodup_get_ne ht_nodup 2 5 (by simp) (by simp) (by decide); have hne35 := box_nodup_get_ne ht_nodup 3 5 (by simp) (by simp) (by decide); have hne45 := box_nodup_get_ne ht_nodup 4 5 (by simp) (by simp) (by decide)
  have hne06 := box_nodup_get_ne ht_nodup 0 6 (by simp) (by simp) (by decide); have hne16 := box_nodup_get_ne ht_nodup 1 6 (by simp) (by simp) (by decide); have hne26 := box_nodup_get_ne ht_nodup 2 6 (by simp) (by simp) (by decide); have hne36 := box_nodup_get_ne ht_nodup 3 6 (by simp) (by simp) (by decide); have hne46 := box_nodup_get_ne ht_nodup 4 6 (by simp) (by simp) (by decide); have hne56 := box_nodup_get_ne ht_nodup 5 6 (by simp) (by simp) (by decide)
  have ht2_ge := ht_ge t2 (by simp); have ht3_ge := ht_ge t3 (by simp); have ht4_ge := ht_ge t4 (by simp); have ht5_ge := ht_ge t5 (by simp); have ht6_ge := ht_ge t6 (by simp)
  have hwf0 : unitTy.Wf T env.prog := (Function.wf_locals_get hwf hf0).1; have hwf1 : (mutRefTy boxPointee).Wf T env.prog := (Function.wf_locals_get hwf hf1).1
  have hwf2 : (mutRefTy boxPointee).Wf T env.prog := (Function.wf_locals_get hwf hft2).1; have hwf4 : (mutRefTy boxPointee).Wf T env.prog := (Function.wf_locals_get hwf hft4).1
  have hwf6 : stdThinRawTy.Wf T env.prog := (Function.wf_locals_get hwf hft6).1
  have hno_u : unitTy.hasNoSafePtrs = true := by simp [unitTy, Ty.hasNoSafePtrs, Ty.hasNoSafePtrsFields]
  have hlay0 : unitTy.layout? T = some (.Sized Size.ZERO Align.ONE) := box_unitTy_layout? T
  have hlay1 : (mutRefTy boxPointee).layout? T = some (.Sized (Target.ptrSize T) (Target.ptrAlign T)) := by unfold mutRefTy Ty.layout?; simp [PtrType.metaKind, LayoutStrategy.metaKind, hbx_lay]; rw [show ((PointerMetaKind.None == PointerMetaKind.None) : Bool) = true from rfl]; simp
  have hlay_c : (Ty.Ptr callerPtrTy).layout? T = some (.Sized (Target.ptrSize T) (Target.ptrAlign T)) := box_ptr_layout?_none callerPtrTy hcaller_mk
  have hlay6 : stdThinRawTy.layout? T = some (.Sized (Target.ptrSize T) (Target.ptrAlign T)) := std_rawPtr_layout?_none T
  have hlay_box : boxTy.layout? T = some (.Sized (Target.ptrSize T) (Target.ptrAlign T)) := by rw [hbox]; exact box_ptr_layout?_none (.Box elemPointee) hmk
  have hsz_u := ty_wf_layout_sized_validSize T env.prog unitTy _ _ hwf0 hlay0; have hsz1 := ty_wf_layout_sized_validSize T env.prog (mutRefTy boxPointee) _ _ hwf1 hlay1; have hsz6 := ty_wf_layout_sized_validSize T env.prog stdThinRawTy _ _ hwf6 hlay6
  have hcompat_u : checkAbiCompatibility unitTy unitTy = .ret true := box_abi_self_unit
  have hcompat_ref : checkAbiCompatibility (mutRefTy boxPointee) (mutRefTy boxPointee) = .ret true := by rw [checkAbiCompatibility.eq_def]; simp [PtrType.metaKind, LayoutStrategy.metaKind, hbx_lay]; rfl
  apply std_live_fn_spec_ctx_intro
  refine std_enter_fn_1 env TermPost func (ln 2) (ln 1) unitTy (mutRefTy boxPointee) Size.ZERO (Target.ptrSize T) Align.ONE (Target.ptrAlign T) _ _ hargs (by rw [hret]; exact hf0) hf1 (by rw [hret]; decide) (by decide) (by rw [hret]; exact hne01) hlay0 hlay1 ?_
  intro tid callers caller_fr nb ub caller_ret_ptr up fr_locals ret_ptr p1 id0 id1 v1 ty1 fr hlive hprov0 hprov1 _ _ hal1 hinb1
  iintro ⟨⟨#HbdFn, %⟨harg_eq, hpbox_meta⟩, Hbox, Htok_heap, Hp_el⟩, Htok0, Hun0, Htok1, Hp1, HdstU, Hcont⟩
  injection harg_eq with hv1 _; injection hv1 with hv1_eq hty1_eq; subst v1; subst ty1; dsimp only [fr]; rw [hstart]; rw [hret] at hlive
  have hd_box : liveMutRefD T env boxTy (Target.ptrSize T) p_bx (.Ptr heapPtr) Back ⊢ WPi embedLangStep tid (ExceptT.run (env.checkValueDerefLang (.Ptr p_box) (mutRefTy boxPointee))) @> langH T (threadWP env TermPost) NoErrPost; ⊤{{ _u, liveMutRefD T env boxTy (Target.ptrSize T) p_bx (.Ptr heapPtr) Back }} :=
    live_checkValueDeref_mutRefHandle (threadWP env TermPost) NoErrPost tid env p_bx (.Ptr heapPtr) boxTy (.Ref .Mutable boxPointee) boxPointee (Target.ptrSize T) (Target.ptrAlign T) Back rfl (by rw [hbx_lay, hpbox_meta]; rfl) hlay_box
  icases live_place_pts_extract_val_valid env { ptr := p1.widen none, aligned := true } (.own 1) (.Ptr p_box) (.Ptr callerPtrTy) $$ Hp1 with ⟨Hp1, #Hv_p1⟩
  ihave %hpbox_inb := (show val_valid T env (.Ptr p_box) (.Ptr callerPtrTy) ⊢@{IProp GF} ⌜SpecInt.inBounds p_box.thin_pointer.addr .Unsigned (Target.ptrSize T) = true⌝ from by unfold val_valid ptr_valid; iintro ⟨%hinb_p, _⟩; ipureintro; exact hinb_p) $$ Hv_p1
  have hm_sz : SpecInt.inBounds (Target.ptrSize T).bytes .Signed (Target.ptrSize T) = true := by
    have hnsz : (Target.ptrSize T).isZero = false := by simp only [SpecInt.inBounds, Bool.and_eq_true, Bool.not_eq_true'] at hinb1; exact hinb1.1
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
  have Hval_ref : ⊢@{IProp GF} val_valid T env (.Ptr p_box) (mutRefTy boxPointee) := by
    unfold mutRefTy val_valid ptr_valid PtrType.metaKind PtrType.safePointee
    isplitr; · ipureintro; exact hpbox_inb
    isplitr; · ipureintro; simp [hbx_lay, LayoutStrategy.metaKind, hpbox_meta]
    iexists (Target.ptrSize T), (Target.ptrAlign T); ipureintro
    refine ⟨?_, ?_, hm_sz, hpbox_nz, hpbox_al, hbx_inh⟩
    · rw [hbx_lay, hpbox_meta]; simp [GlobalEnv.computeSize]; rfl
    · rw [hbx_lay, hpbox_meta]; simp [GlobalEnv.computeAlign]; rfl
  icases live_place_pts_decode env { ptr := p1.widen none, aligned := true } (.own 1) (.Ptr p_box) (.Ptr callerPtrTy) $$ Hp1 with ⟨%bs_p1, %hdec_p1, Hraw_p1, _⟩
  have hdec_ref : OptionT.run (@Ty.decode T _ (BasicProvenance Unit) instBEqProd (mutRefTy boxPointee) bs_p1) = .ret (some (.Ptr p_box)) := by
    unfold mutRefTy
    rw [box_decode_ptr_none (.Ref .Mutable boxPointee) bs_p1 (by simp [PtrType.metaKind, hbx_lay, LayoutStrategy.metaKind])]
    rw [← box_decode_ptr_none callerPtrTy bs_p1 hcaller_mk]
    exact hdec_p1
  ihave Hp1 := live_place_pts_of_decode env { ptr := p1.widen none, aligned := true } (.own 1) (.Ptr p_box) bs_p1 (mutRefTy boxPointee) hdec_ref $$ [Hraw_p1] []
  · iapply (live_place_pts_raw_cast_ty env { ptr := p1.widen none, aligned := true } (.own 1) bs_p1 (.Ptr callerPtrTy) (mutRefTy boxPointee) (Target.ptrSize T) (Target.ptrAlign T) (Target.ptrAlign T) hlay_c hlay1 hal1); iexact Hraw_p1
  · iapply Hval_ref
  iapply (live_wp_validate_local_ptr hwide env TermPost tid (fun _ _ => iprop(False)) (callers ++ [caller_fr]) _ up _ (ln 1) true (mutRefTy boxPointee) p1 (.Ptr p_box) (liveMutRefD T env boxTy (Target.ptrSize T) p_bx (.Ptr heapPtr) Back))
  { exact hbb0 }; { rfl }; { rfl }; { exact hf1 }; { exact hlive.get (by live_mem) }; { exact hwf1 }; { exact hd_box }
  inext; isplitl [Hp1]; { iexact Hp1 }; isplitl [Hbox]; { iexact Hbox }; iintro Hp1 Hbox
  iunfold liveMutRefD at Hbox; iunfold mutRefHandle at Hbox; icases Hbox with ⟨⟨Hbox_pts, #Hbox_inb⟩, Hbox_back⟩; dsimp only
  icases live_place_pts_extract_val_valid env p_bx (.own 1) (.Ptr heapPtr) boxTy $$ Hbox_pts with ⟨Hbox_pts, #Hv_box⟩
  ihave #Hpv_box := (show val_valid T env (.Ptr heapPtr) boxTy ⊢@{IProp GF} ptr_valid T env heapPtr (.Box elemPointee) from by rw [hbox]; simp [stdBoxTy, val_valid]) $$ Hv_box
  have hpv_pure : ptr_valid T env heapPtr (.Box elemPointee) ⊢@{IProp GF} ⌜heapPtr.metadata = none ∧ SpecInt.inBounds heapPtr.thin_pointer.addr .Unsigned (Target.ptrSize T) = true ∧ heapPtr.thin_pointer.addr ≠ 0 ∧ al.isAligned heapPtr.thin_pointer.addr = true ∧ SpecInt.inBounds sz.bytes .Signed (Target.ptrSize T) = true ∧ elemPointee.inhabited = true⌝ := by
    unfold ptr_valid; simp [PtrType.metaKind, hmk, PtrType.safePointee]; iintro ⟨%hinb, %hm, %sz', %al', %hsz', %hal', %hsz_s, %hnz', %hal_p, %hinh⟩
    rcases hmeta_eq : heapPtr.metadata with _ | md
    · rw [hlay_pt, hmeta_eq] at hsz' hal'; simp only [GlobalEnv.computeSize, GlobalEnv.computeAlign] at hsz' hal'; cases hsz'; cases hal'
      ipureintro; exact ⟨rfl, hinb, hnz', hal_p, hsz_s, hinh⟩
    · rw [hmeta_eq] at hm; exact False.elim hm
  icases hpv_pure $$ Hpv_box with %⟨hheap_meta, hheap_inb, hheap_nz, hheap_al, hsz_inb, hel_inh⟩
  have hheap_pos : 0 < heapPtr.thin_pointer.addr := by
    have hlo : (0 : Int) ≤ heapPtr.thin_pointer.addr := ((specInt_inBounds_unsigned_iff (specInt_inBounds_pos_raw hheap_inb)).mp hheap_inb).1
    exact Int.lt_iff_le_and_ne.mpr ⟨hlo, Ne.symm hheap_nz⟩
  have hheap_eq : heapPtr.thin_pointer.widen none = heapPtr := by cases heapPtr; simp at hheap_meta; subst hheap_meta; rfl
  have hval_box : ⊢@{IProp GF} val_valid T env (.Ptr (heapPtr.thin_pointer.widen none)) boxTy := by rw [hbox]; exact box_ptr_val_valid_box_of_alloc env elemPointee heapPtr.thin_pointer sz al hmk hlay_pt hel_inh hsz_inb hheap_inb hheap_nz hheap_al
  ihave Hbox := box_pack_liveMutRefD env boxTy (Target.ptrSize T) p_bx (.Ptr heapPtr) Back $$ Hbox_pts Hbox_inb Hbox_back
  std_goto_hb hbb0
  std_sl_hl hlive pt2 id2 hprov2 Htok2 Hun2 at t2 with hbb1, hft2, hsz1
  std_sl_hl hlive pt3 id3 hprov3 Htok3 Hun3 at t3 with hbb1, hft3, hsz_u
  std_sl_hl hlive pt4 id4 hprov4 Htok4 Hun4 at t4 with hbb1, hft4, hsz1
  std_sl_hl hlive pt5 id5 hprov5 Htok5 Hun5 at t5 with hbb1, hft5, hsz_u
  std_sl_hl hlive pt6 id6 hprov6 Htok6 Hun6 at t6 with hbb1, hft6, hsz6
  iapply (box_step_assign_transmute_field0_deref_boxRawAddr_uninit hwide env TermPost tid (fun _ _ => iprop(False)) (callers ++ [caller_fr]) _ up _ t6 (ln 1) elemPointee boxPointee boxTy boxRawTy allocTy hdLay allocHead off1 pt6 p1 p_box heapPtr.thin_pointer (.own 1) Back)
  { exact hbox }; { exact hmk }; { exact hbr }; { exact hal_br }; { exact hlay_al }; { exact hlay_br }; { exact hoff1 }; { exact hbb1 }; { rfl }; { rfl }; { exact hft6 }; { exact hlive.get (by live_mem) }; { exact hf1 }; { exact hlive.get (by live_mem) }; { exact hwf6 }; { exact hwf_br }; { exact hwf_nn }; { exact hwf1 }; { exact hwf_bx }; { exact hpbox_meta }; { exact hbx_lay }; { exact hbx_inh }; { exact hpbox_al }; { exact hheap_inb }; { exact hheap_nz }; { exact hval_box }
  inext; isplitl [Hun6]; { iexact Hun6 }; isplitl [Hp1]; { iexact Hp1 }; isplitl [Hbox]; { rw [hheap_eq]; iexact Hbox }; iintro Hpt6 Hp1 Hbox
  ihave Hbox := box_mutRefD_widen_eq env boxTy (Target.ptrSize T) p_bx heapPtr.thin_pointer heapPtr Back hheap_eq $$ Hbox
  iapply (box_step_placeMention_deref_raw_local env TermPost tid (fun _ _ => iprop(False)) (callers ++ [caller_fr]) _ up _ t6 elemTy pt6 (.own 1) (heapPtr.thin_pointer.widen none) sz al)
  { exact hbb1 }; { rfl }; { rfl }; { exact hft6 }; { exact hlive.get (by live_mem) }; { exact hwf6 }; { rfl }; { exact hlay_el }; { exact hheap_al }
  inext; isplitl [Hpt6]; { iexact Hpt6 }; iintro Hpt6
  std_goto_hb hbb1
  dsimp only [StackFrame.jumpToBlock]
  iapply (box_dropGlue_call_tail hwide env TermPost func boxDropFn boxDropName t2 t3 t4 t5 t6 c_bd b_after6 w1 b_afterCall b_ret nb uw_call ub w1_stmts boxTy elemTy boxPointee sz al aid inVal Back caller_ret_ptr ret_ptr p1 pt2 pt3 pt4 pt5 pt6 p_box heapPtr boxDropPtr id0 id1 id2 id3 id4 id5 id6 tid callers caller_fr up _)
  · exact hwf
  · exact hret
  · exact ht_nodup
  · exact hf0
  · exact hf1
  · exact hft2
  · exact hft3
  · exact hft4
  · exact hft5
  · exact hft6
  · exact hwf_bx
  · exact hpbox_meta
  · exact hpbox_al
  · exact hbx_lay
  · exact hbx_inh
  · exact hlay_box
  · exact hprov0
  · exact hprov1
  · exact hprov2
  · exact hprov3
  · exact hprov4
  · exact hprov5
  · exact hprov6
  · exact hbbAfter6
  · exact hbbW1
  · exact hw1
  · exact hbbAfterCall
  · exact hbbRet
  · exact hbd_ptr
  · exact hbd_from
  · exact hbd_wf
  · exact hbd_vsz
  · exact hbd_conv
  · exact hbd_ret
  · exact hbd_args
  · exact hbd_a0
  · exact hlive
  isplitr; { iexact HbdFn }
  iframe Htok0 Hun0 Htok1 Hp1 Htok2 Hun2 Htok3 Hun3 Htok4 Hun4 Htok5 Hun5 Htok6 Hpt6 Hbox Htok_heap Hp_el HdstU Hcont

end DropAndDropGlue


end LLBC.Showcases
