/-
  Standard Core & Alloc Heap Alloc/Dealloc Specifications
  (`Showcases/StdAllocLayoutWP.lean`).

  Re-exports `Proofs.LLBC.Showcases.StdAllocLayoutCoreWP` (`StdLayout`, `__rust_alloc`,
  `alloc::alloc::alloc`, `NonNull::cast_slice`) and completes `Global::allocate`,
  `__rust_dealloc`, `dealloc_nonnull`, and `Global::deallocate`.
-/
import Proofs.LLBC.Showcases.StdAllocLayoutCoreWP

set_option autoImplicit false
set_option relaxedAutoImplicit false

local stepindex Nat

namespace LLBC.Showcases

open _root_.Iris _root_.Iris.Std _root_.Iris.Algebra _root_.Iris.BI _root_.Iris.ProofMode
open _root_.IrisITree
open _root_.Specr _root_.MiniRust _root_.MiniRust.Iris
open _root_.LLBC _root_.LLBC.IrisExt

section StdAlloc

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

theorem std_abi_compat_nonNull_rawPtr :
    checkAbiCompatibility stdNonNullThinTy stdThinRawTy = .ret true := by
  rw [checkAbiCompatibility.eq_def]; dsimp only; exact std_abi_self_rawPtr .None (Or.inl rfl)

private theorem std_ptr_valid_layoutRef {T : Type} [Target T] (hptrSize : Target.ptrSize T = Size.fromBytesConst 8)
    {hlc : HasLC} {GF : BundledGFunctors} [InvGS_gen hlc GF] [BasicMemGS T GF]
    (env : GlobalEnv (BasicMem T)) (p : ThinPointer (BasicProvenance Unit))
    (hp_pos : 0 < p.addr) (hp_al : (⟨3⟩ : Align).isAligned p.addr = true)
    (hp_inb : SpecInt.inBounds (p.addr + 16) .Unsigned (Target.ptrSize T) = true) :
    ⊢@{IProp GF} ptr_valid T env (p.widen none) (.Ref .Immutable stdLayoutPointee) := by
  have hp_inb_ptr : SpecInt.inBounds p.addr .Unsigned (Target.ptrSize T) = true := by
    rw [hptrSize]; exact std_inBounds_u64_of_le p.addr (p.addr + 16) (Int.le_of_lt hp_pos) (by omega)
      (by simpa [hptrSize, Size.bytes, Size.fromBytesConst] using hp_inb)
  unfold ptr_valid
  isplitr; · ipureintro; simpa [ThinPointer.widen] using hp_inb_ptr
  isplitr; · ipureintro; dsimp only [PtrType.metaKind, stdLayoutPointee, sizedPointee, ThinPointer.widen]; trivial
  dsimp only [PtrType.safePointee, stdLayoutPointee]
  iexists ⟨16⟩, ⟨3⟩
  ipureintro
  exact ⟨by simp [ThinPointer.widen]; rfl, by simp [ThinPointer.widen]; rfl,
    by rw [hptrSize]; decide, by simpa [ThinPointer.widen] using Int.ne_of_gt hp_pos, hp_al, rfl⟩

private theorem std_allocImplRuntime_part1 {T : Type} [Target T] (hwide : Target.WidePtrWf T)
    (hptrSize : Target.ptrSize T = Size.fromBytesConst 8)
    {hlc : HasLC} {GF : BundledGFunctors} [InvGS_gen hlc GF] [BasicMemGS T GF] [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF]
    (env : GlobalEnv (BasicMem T)) (TermPost : TerminationInfo → IProp GF)
    (func sizeFn allocFn : Function) (sizeName allocName : FnName)
    (sizePtr allocPtr : ThinPointer (BasicProvenance Unit))
    (t3 t4 t8 t9 t10 t12 t19 : LocalName)
    {t13 t14 t15 t16 t17 t18 t22 t23 t24 t25 : LocalName}
    (b0 wSize bLoopEnter bLoopHead bNz bAlloc wAlloc bAfterAlloc bJoinZeroed : BbName)
    (wSize_stmts wAlloc_stmts : List Statement)
    (uwSize uwAlloc : Option BbName) (szCases zeroedCases : SpecMap Int BbName) (szFallback zeroedFallback : BbName)
    (dst_int_ty : IntType) (dsz : Size) (dal : Align) (elemTy : Ty) (sz : Size) (al : Align) (d : Int)
    (hd : IsValidStdAlign d)
    (hsz_tgt : (szCases.get sz.bytes).getD szFallback = bNz)
    (hzeroed_tgt : (zeroedCases.get 0).getD zeroedFallback = bAlloc)
    (hwf_fn : Function.Wf T func env.prog)
    (ht_ge : ∀ t ∈ [t3, t4, t8, t9, t10, t12, t19], compare (ln 3) t ≠ .gt)
    (ht_nodup : [ln 0, ln 1, ln 2, t3, t4, t8, t9, t10, t12, t13, t14, t15, t16, t17, t18, t19, t22, t23, t24, t25].Nodup)
    (hf1 : func.locals.get (ln 1) = some stdLayoutTy) (hf2 : func.locals.get (ln 2) = some .Bool)
    (hf3 : func.locals.get t3 = some u64Ty) (hf4 : func.locals.get t4 = some stdLayoutRefTy)
    (hf8 : func.locals.get t8 = some u64Ty) (hf9 : func.locals.get t9 = some stdThinRawTy)
    (hf10 : func.locals.get t10 = some .Bool) (hf12 : func.locals.get t12 = some stdLayoutTy)
    (hf19 : func.locals.get t19 = some (.Int dst_int_ty))
    (hlay_d : (Ty.Int dst_int_ty).layout? T = some (.Sized dsz dal))
    (hbb0 : func.blocks.get b0 = some ⟨
      [.Validate (.Local (ln 1)) true, .Validate (.Local (ln 2)) true,
       .StorageLive t19, .StorageLive t3, .StorageLive t4,
       .Assign (.Local t4) (.AddrOf (.Local (ln 1)) (.Ref .Immutable stdLayoutPointee))],
      .Call (.Constant (.FnPointer sizeName) stdFnPtrTy) .Rust [.InPlace (.Local t4)] (.Local t3) (some wSize) uwSize, .Regular⟩)
    (hbbWSize : func.blocks.get wSize = some ⟨wSize_stmts, .Goto bLoopEnter, .Regular⟩)
    (hwSize : wSize_stmts = [] ∨ wSize_stmts = [.Validate (.Local t3) false])
    (hbbLoopEnter : func.blocks.get bLoopEnter = some ⟨[], .Goto bLoopHead, .Regular⟩)
    (hbbLoopHead : func.blocks.get bLoopHead = some ⟨[.StorageDead t4], .Switch (.Load (.Local t3)) szCases szFallback, .Regular⟩)
    (hbbNz : func.blocks.get bNz = some ⟨
      [.StorageLive t8, .Assign (.Local t8) (.Load (.Local t3)), .StorageLive t9, .StorageLive t10,
       .Assign (.Local t10) (.Load (.Local (ln 2)))],
      .Switch (.UnOp (.Cast (.Transmute (.Int u8IntTy))) (.Load (.Local t10))) zeroedCases zeroedFallback, .Regular⟩)
    (hbbAlloc : func.blocks.get bAlloc = some ⟨
      [.StorageLive t12, .Assign (.Local t12) (.Load (.Local (ln 1)))],
      .Call (.Constant (.FnPointer allocName) stdFnPtrTy) .Rust [.InPlace (.Local t12)] (.Local t9) (some wAlloc) uwAlloc, .Regular⟩)
    (hbbWAlloc : func.blocks.get wAlloc = some ⟨wAlloc_stmts, .Goto bAfterAlloc, .Regular⟩)
    (hwAlloc : wAlloc_stmts = [] ∨ wAlloc_stmts = [.Validate (.Local t9) false])
    (hbbAfterAlloc : func.blocks.get bAfterAlloc = some ⟨[.StorageDead t12], .Goto bJoinZeroed, .Regular⟩)
    (hsz_ptr : env.fn_ptrs.get sizeName = some sizePtr) (hsz_from : (env.fnFromPtr (.Ptr (sizePtr.widen none))).run = .ret (.ok sizeFn))
    (hsz_wf : Function.Wf T sizeFn env.prog) (hsz_vsz : sizeFn.localsValidSize T = true) (hsz_conv : CallingConvention.Rust = sizeFn.calling_convention)
    (hsz_ret : sizeFn.locals.get sizeFn.ret = some u64Ty) (sa_sz : LocalName)
    (hsz_args : sizeFn.args = [sa_sz]) (hsz_a1 : sizeFn.locals.get sa_sz = some stdLayoutRefTy)
    (halc_ptr : env.fn_ptrs.get allocName = some allocPtr) (halc_from : (env.fnFromPtr (.Ptr (allocPtr.widen none))).run = .ret (.ok allocFn))
    (halc_wf : Function.Wf T allocFn env.prog) (halc_vsz : allocFn.localsValidSize T = true) (halc_conv : CallingConvention.Rust = allocFn.calling_convention)
    (halc_ret : allocFn.locals.get allocFn.ret = some stdThinRawTy) (sa_alc : LocalName)
    (halc_args : allocFn.args = [sa_alc]) (halc_a1 : allocFn.locals.get sa_alc = some stdLayoutTy)
    (tid : ThreadId) (callers : List (StackFrame (BasicMem T))) (caller_fr : StackFrame (BasicMem T))
    (nb : BbName) (ub : Option BbName) (caller_ret_ptr : ThinPointer (BasicProvenance Unit))
    (up : SpecList (ThinPointer (BasicProvenance Unit)))
    (fr_locals : SpecMap LocalName (ThinPointer (BasicProvenance Unit)))
    (ret_ptr p1 p2 : ThinPointer (BasicProvenance Unit))
    (hlive : LiveLocals (ln 3) fr_locals [(ln 0, ret_ptr), (ln 1, p1), (ln 2, p2)])
    (hp1_pos : 0 < p1.addr) (hp1_al : (⟨3⟩ : Align).isAligned p1.addr = true)
    (hp1_inb : SpecInt.inBounds (p1.addr + 16) .Unsigned (Target.ptrSize T) = true)
    (id1 : AllocId) (hprov1 : p1.provenance = some (id1, ()))
    (Rest : IProp GF) :
    let raRawPost : MrValue → IProp GF := fun rv => iprop(∃ (aid : AllocId) (ptr : ThinPointer (BasicProvenance Unit)),
      ⌜rv = .Ptr (ptr.widen none) ∧ ptr.addr > 0 ∧ al.isAligned ptr.addr = true ∧
        SpecInt.inBounds (ptr.addr + sz.bytes) .Unsigned (Target.ptrSize T) = true ∧
        SpecInt.inBounds ptr.addr .Unsigned (Target.ptrSize T) = true ∧
        ptr.provenance = some (aid, ())⌝ ∗
      stackSlotTok T aid .Heap ptr.addr sz al ∗
      live_place_pts_uninit T env { ptr := ptr.widen none, aligned := true } (.own 1) elemTy)
    let K : ThinPointer (BasicProvenance Unit) → ThinPointer (BasicProvenance Unit) → ThinPointer (BasicProvenance Unit) →
        ThinPointer (BasicProvenance Unit) → ThinPointer (BasicProvenance Unit) →
        AllocId → AllocId → AllocId → AllocId → AllocId → AllocId → ThinPointer (BasicProvenance Unit) →
        SpecMap LocalName (ThinPointer (BasicProvenance Unit)) → IProp GF :=
      fun pt19 pt3 pt8 pt9 pt10 id19 id3 id8 id9 id10 aid_h ptr_h locals' => iprop(
        ⌜LiveLocals (ln 3) locals' [(t10, pt10), (t9, pt9), (t8, pt8), (t3, pt3), (t19, pt19), (ln 0, ret_ptr), (ln 1, p1), (ln 2, p2)] ∧
          pt19.provenance = some (id19, ()) ∧ pt3.provenance = some (id3, ()) ∧ pt8.provenance = some (id8, ()) ∧
          pt9.provenance = some (id9, ()) ∧ pt10.provenance = some (id10, ()) ∧
          ptr_h.addr > 0 ∧ al.isAligned ptr_h.addr = true ∧
          SpecInt.inBounds (ptr_h.addr + sz.bytes) .Unsigned (Target.ptrSize T) = true ∧
          SpecInt.inBounds ptr_h.addr .Unsigned (Target.ptrSize T) = true ∧
          ptr_h.provenance = some (aid_h, ())⌝ ∗
        stackSlotTok T id1 .Stack p1.addr ⟨16⟩ ⟨3⟩ ∗
        live_place_pts T env { ptr := p1.widen none, aligned := true } (.own 1) (stdLayoutVal sz.bytes d) stdLayoutTy ∗
        live_place_pts T env { ptr := p2.widen none, aligned := true } (.own 1) (.Bool false) .Bool ∗
        stackSlotTok T id19 .Stack pt19.addr dsz dal ∗
        live_place_pts_uninit T env { ptr := pt19.widen none, aligned := true } (.own 1) (.Int dst_int_ty) ∗
        stackSlotTok T id3 .Stack pt3.addr (Size.fromBytesConst 8) (min { log2 := (Size.fromBytesConst 8).bytes.toNat.log2 } (Target.intMaxAlign T)) ∗
        live_place_pts T env { ptr := pt3.widen none, aligned := true } (.own 1) (.Int sz.bytes) u64Ty ∗
        stackSlotTok T id8 .Stack pt8.addr (Size.fromBytesConst 8) (min { log2 := (Size.fromBytesConst 8).bytes.toNat.log2 } (Target.intMaxAlign T)) ∗
        live_place_pts T env { ptr := pt8.widen none, aligned := true } (.own 1) (.Int sz.bytes) u64Ty ∗
        stackSlotTok T id9 .Stack pt9.addr (Target.ptrSize T) (Target.ptrAlign T) ∗
        live_place_pts T env { ptr := pt9.widen none, aligned := true } (.own 1) (.Ptr (ptr_h.widen none)) stdThinRawTy ∗
        stackSlotTok T id10 .Stack pt10.addr (Size.fromBytesConst 1) Align.ONE ∗
        live_place_pts T env { ptr := pt10.widen none, aligned := true } (.own 1) (.Bool false) .Bool ∗
        stackSlotTok T aid_h .Heap ptr_h.addr sz al ∗
        live_place_pts_uninit T env { ptr := ptr_h.widen none, aligned := true } (.own 1) elemTy ∗
        Rest -∗
        cfg_region_wp env TermPost tid (fun _ _ => iprop(False))
          { stack := callers ++ [caller_fr] ++
              [{ func := func, locals := locals', stack_pop_action := .BackToCaller (some nb) ub caller_ret_ptr,
                 next_block := bJoinZeroed, next_stmt := 0, extra := () }],
            state := .Enabled, unwind_payloads := up })
    (∀ (p : ThinPointer (BasicProvenance Unit)) (dq : DFrac),
      live_fn_spec env TermPost sizeFn
        (fun args => iprop(⌜args = [(Value.Ptr (p.widen none), stdLayoutRefTy)] ∧
            0 < p.addr ∧ (⟨3⟩ : Align).isAligned p.addr = true ∧
            SpecInt.inBounds (p.addr + 16) .Unsigned (Target.ptrSize T) = true ∧ IsValidStdAlign d⌝ ∗
          live_place_pts T env { ptr := p.widen none, aligned := true } dq (stdLayoutVal sz.bytes d) stdLayoutTy ∗
          live_place_inbounds T { ptr := p.widen none, aligned := true } ⟨16⟩))
        (fun rv => iprop(⌜rv = .Int sz.bytes⌝ ∗
          live_place_pts T env { ptr := p.widen none, aligned := true } dq (stdLayoutVal sz.bytes d) stdLayoutTy ∗
          live_place_inbounds T { ptr := p.widen none, aligned := true } ⟨16⟩))) ∗
    live_fn_spec env TermPost allocFn (fun args => iprop(⌜args = [(stdLayoutVal sz.bytes d, stdLayoutTy)]⌝)) raRawPost ∗
    live_place_pts T env { ptr := p1.widen none, aligned := true } (.own 1) (stdLayoutVal sz.bytes d) stdLayoutTy ∗
    live_place_pts T env { ptr := p2.widen none, aligned := true } (.own 1) (.Bool false) .Bool ∗
    stackSlotTok T id1 .Stack p1.addr ⟨16⟩ ⟨3⟩ ∗
    Rest ∗
    (∀ pt19 pt3 pt8 pt9 pt10 id19 id3 id8 id9 id10 aid_h ptr_h locals', K pt19 pt3 pt8 pt9 pt10 id19 id3 id8 id9 id10 aid_h ptr_h locals') ⊢
      cfg_region_wp env TermPost tid (fun _ _ => iprop(False))
        { stack := callers ++ [caller_fr] ++
            [{ func := func, locals := fr_locals, stack_pop_action := .BackToCaller (some nb) ub caller_ret_ptr,
               next_block := b0, next_stmt := 0, extra := () }],
          state := .Enabled, unwind_payloads := up } := by
  intro raRawPost K
  have ht3_ge := ht_ge t3 (by simp); have ht4_ge := ht_ge t4 (by simp); have ht8_ge := ht_ge t8 (by simp)
  have ht9_ge := ht_ge t9 (by simp); have ht10_ge := ht_ge t10 (by simp); have ht12_ge := ht_ge t12 (by simp)
  have ht19_ge := ht_ge t19 (by simp)
  have hne019 := std_nodup_get_ne ht_nodup 0 15; have hne119 := std_nodup_get_ne ht_nodup 1 15; have hne219 := std_nodup_get_ne ht_nodup 2 15
  have hne03 := std_nodup_get_ne ht_nodup 0 3; have hne13 := std_nodup_get_ne ht_nodup 1 3; have hne23 := std_nodup_get_ne ht_nodup 2 3; have hne319 := std_nodup_get_ne ht_nodup 3 15
  have hne04 := std_nodup_get_ne ht_nodup 0 4; have hne14 := std_nodup_get_ne ht_nodup 1 4; have hne24 := std_nodup_get_ne ht_nodup 2 4; have hne34 := std_nodup_get_ne ht_nodup 3 4; have hne419 := std_nodup_get_ne ht_nodup 4 15
  have hne08 := std_nodup_get_ne ht_nodup 0 5; have hne18 := std_nodup_get_ne ht_nodup 1 5; have hne28 := std_nodup_get_ne ht_nodup 2 5; have hne38 := std_nodup_get_ne ht_nodup 3 5; have hne819 := std_nodup_get_ne ht_nodup 5 15
  have hne09 := std_nodup_get_ne ht_nodup 0 6; have hne19 := std_nodup_get_ne ht_nodup 1 6; have hne29 := std_nodup_get_ne ht_nodup 2 6; have hne39 := std_nodup_get_ne ht_nodup 3 6; have hne89 := std_nodup_get_ne ht_nodup 5 6; have hne919 := std_nodup_get_ne ht_nodup 6 15
  have hne010 := std_nodup_get_ne ht_nodup 0 7; have hne110 := std_nodup_get_ne ht_nodup 1 7; have hne210 := std_nodup_get_ne ht_nodup 2 7; have hne310 := std_nodup_get_ne ht_nodup 3 7; have hne810 := std_nodup_get_ne ht_nodup 5 7; have hne910 := std_nodup_get_ne ht_nodup 6 7; have hne1019 := std_nodup_get_ne ht_nodup 7 15
  have hne012 := std_nodup_get_ne ht_nodup 0 8; have hne112 := std_nodup_get_ne ht_nodup 1 8; have hne212 := std_nodup_get_ne ht_nodup 2 8; have hne312 := std_nodup_get_ne ht_nodup 3 8; have hne812 := std_nodup_get_ne ht_nodup 5 8; have hne912 := std_nodup_get_ne ht_nodup 6 8; have hne1012 := std_nodup_get_ne ht_nodup 7 8; have hne1219 := std_nodup_get_ne ht_nodup 8 15
  have hwf1 : stdLayoutTy.Wf T env.prog := (Function.wf_locals_get hwf_fn hf1).1
  have hwf2 : Ty.Bool.Wf T env.prog := (Function.wf_locals_get hwf_fn hf2).1
  have hwf3 : u64Ty.Wf T env.prog := (Function.wf_locals_get hwf_fn hf3).1
  have hwf4 : stdLayoutRefTy.Wf T env.prog := (Function.wf_locals_get hwf_fn hf4).1
  have hwf9 : stdThinRawTy.Wf T env.prog := (Function.wf_locals_get hwf_fn hf9).1
  have hwf19 : (Ty.Int dst_int_ty).Wf T env.prog := (Function.wf_locals_get hwf_fn hf19).1
  have hno2 : Ty.Bool.hasNoSafePtrs = true := by simp [Ty.hasNoSafePtrs]
  have hno3 : u64Ty.hasNoSafePtrs = true := by simp [u64Ty, Ty.hasNoSafePtrs]
  have hno9 : stdThinRawTy.hasNoSafePtrs = true := by simp [stdThinRawTy, Ty.hasNoSafePtrs, PtrType.safePointee]
  have hlay1 : stdLayoutTy.layout? T = some (.Sized ⟨16⟩ ⟨3⟩) := rfl
  have hlay2 : Ty.Bool.layout? T = some (.Sized ⟨1⟩ ⟨0⟩) := rfl
  have hsz_8 := ty_wf_layout_sized_validSize T env.prog u64Ty ⟨8⟩ _ hwf3 rfl
  have hsz_ref := ty_wf_layout_sized_validSize T env.prog stdLayoutRefTy (Target.ptrSize T) (Target.ptrAlign T) hwf4 (by unfold stdLayoutRefTy shrRefTy Ty.layout?; rfl)
  have hsz_raw := ty_wf_layout_sized_validSize T env.prog stdThinRawTy (Target.ptrSize T) (Target.ptrAlign T) hwf9 (std_rawPtr_layout?_none T)
  have hsz_16 := ty_wf_layout_sized_validSize T env.prog stdLayoutTy ⟨16⟩ ⟨3⟩ hwf1 hlay1
  have hsz_b := ty_wf_layout_sized_validSize T env.prog .Bool ⟨1⟩ ⟨0⟩ hwf2 hlay2
  have hsz_d := ty_wf_layout_sized_validSize T env.prog (.Int dst_int_ty) dsz dal hwf19 hlay_d
  iintro ⟨#Hsz_fn, #Halc_fn, Hp1, Hp2, Htok1, Hrest, Hk⟩
  std_val_hb hwide hlive hwf1 Hp1 stdLayoutTy_hasNoSafePtrs at hbb0, hf1
  std_val_hb hwide hlive hwf2 Hp2 hno2 at hbb0, hf2
  std_sl_hl hlive pt19 id19 hprov19 Htok_t19 Hun_t19 at t19 with hbb0, hf19, hsz_d
  std_sl_hl hlive pt3 id3 hprov3 Htok_t3 Hun_t3 at t3 with hbb0, hf3, hsz_8
  std_sl_hl hlive pt4 id4 hprov4 Htok_t4 Hun_t4 at t4 with hbb0, hf4, hsz_ref
  have hpv1_ref := std_ptr_valid_layoutRef (GF := GF) hptrSize env p1 hp1_pos hp1_al hp1_inb
  have hp1_thin : ({ addr := p1.addr, provenance := some (id1, ()) } : ThinPointer (BasicProvenance Unit)) = p1 := by
    cases p1; simp at hprov1; subst hprov1; rfl
  icases stackSlotTok_to_live_place_inbounds id1 .Stack p1.addr ⟨16⟩ ⟨3⟩ $$ Htok1 with ⟨Htok1, #Hinb1_raw⟩
  have hinb1_cast :
      live_place_inbounds (GF := GF) T { ptr := ({ addr := p1.addr, provenance := some (id1, ()) } : ThinPointer (BasicProvenance Unit)).widen none, aligned := true } ⟨16⟩ ⊢
      live_place_inbounds (GF := GF) T { ptr := p1.widen none, aligned := true } ⟨16⟩ := by rw [hp1_thin]
  ihave #Hinb1 := hinb1_cast $$ Hinb1_raw
  iapply (live_wp_assign_addrOf_shr_local_uninit hwide (src_ty := stdLayoutTy) (pointee := stdLayoutPointee) (sz := ⟨16⟩) (al := ⟨3⟩))
  { exact hbb0 }; { rfl }; { rfl }; { exact hf4 }; { exact hlive.get (by live_mem) }; { exact hf1 }; { exact hlive.get (by live_mem) }
  { exact hwf4 }; { simp [stdLayoutPointee, ThinPointer.widen]; rfl }; { exact hlay1 }; { exact hpv1_ref }
  inext; isplitl [Hun_t4]; { iexact Hun_t4 }; isplitl [Hp1]; { iexact Hp1 }; isplitl []; { iexact Hinb1 }
  iintro Hpt4 Hp1a Hp1b _
  let p_place : MrPlace := { ptr := p1.widen none, aligned := true }
  have hp1_split := (std_live_place_pts_split_half (GF := GF) env p_place (stdLayoutVal sz.bytes d) stdLayoutTy).mpr
  have hp1_half_split := (std_live_place_pts_split_qhalf (GF := GF) env p_place (stdLayoutVal sz.bytes d) stdLayoutTy).mp
  have hp1_half_join := (std_live_place_pts_split_qhalf (GF := GF) env p_place (stdLayoutVal sz.bytes d) stdLayoutTy).mpr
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
  iapply (std_live_wp_call_1_ptr hwide (fnPtr := sizePtr) (callee := sizeFn) (argLocCal := sa_sz)
    (argVal := .Ptr (p1.widen none)) (D := D1) (Pre := PreSz) (Post := PostSz))
  { exact hbb0 }; { rfl }; { rfl }; { exact hf4 }; { exact hlive.get (by live_mem) }; { exact hwf4 }
  { iintro ⟨Hd1, #Hinb_d⟩
    ihave Hchk := live_checkValueDeref_ptr_sized (threadWP env TermPost) NoErrPost tid env p_place (.own (Qp.half (Qp.half 1)))
      (stdLayoutVal sz.bytes d) stdLayoutTy (.Ref .Immutable stdLayoutPointee) stdLayoutPointee ⟨16⟩ ⟨3⟩
      rfl (by simp [GlobalEnv.computeSize, p_place, ThinPointer.widen]; rfl) rfl $$ [Hd1 Hinb_d]
    · iframe Hd1 Hinb_d
    iexact Hchk }
  { exact hf3 }; { exact hlive.get (by live_mem) }
  { exact hsz_ptr }; { exact hsz_from }; { exact hsz_wf }; { exact hsz_vsz }; { exact hsz_conv }; { exact hsz_ret }
  { exact std_abi_self_u64 }; { exact hsz_args }; { exact hsz_a1 }; { exact std_abi_self_ref_layout }
  inext; isplitl [Hun_t3]; { iexact Hun_t3 }; isplitl [Hpt4]; { iexact Hpt4 }
  isplitl [Hp1a_d]; { dsimp only [D1]; iframe Hp1a_d Hinb1 }
  isplitl [Hp1a_p]
  · dsimp only [PreSz]; isplitr; { ipureintro; exact ⟨rfl, hp1_pos, hp1_al, hp1_inb, hd⟩ }
    iframe Hp1a_p Hinb1
  isplitr; { iapply Hsz_fn }
  iintro %rv3 ⟨%hrv3, Hp1a_p, _⟩ _ Hp_t3 Hun_t4 ⟨Hp1a_d, _⟩
  subst hrv3; dsimp only [StackFrame.jumpToBlock] at *
  std_opt_val_goto hwide hlive hwf3 Hp_t3 hno3 at hbbWSize, hf3, hwSize
  ihave Hp1a := hp1_half_join $$ [Hp1a_d Hp1a_p]; · iframe Hp1a_d Hp1a_p
  ihave Hp1 := hp1_split $$ [Hp1a Hp1b]; · iframe Hp1a Hp1b
  std_goto_hb hbbLoopEnter
  std_sd_un_hb hlive Htok_t4 Hun_t4 at t4 with hbbLoopHead, hf4
  iapply (std_live_wp_switch_int (fallback := szFallback) (target := bNz))
  { exact hbbLoopHead }; { rfl }; { rfl }; { exact hsz_tgt }; { exact hf3 }; { exact hlive.get (by live_mem) }; { exact hwf3 }
  inext; isplitl [Hp_t3]; { iexact Hp_t3 }; iintro Hp_t3; dsimp only [StackFrame.jumpToBlock]
  std_sl_hl hlive pt8 id8 hprov8 Htok_t8 Hun_t8 at t8 with hbbNz, hf8, hsz_8
  std_load_un_hb hwide hlive Hun_t8 Hp_t3 Hpt8 with hbbNz, hf8, hf3, hwf3, hno3
  dsimp only
  std_sl_hl hlive pt9 id9 hprov9 Htok_t9 Hun_t9 at t9 with hbbNz, hf9, hsz_raw
  std_sl_hl hlive pt10 id10 hprov10 Htok_t10 Hun_t10 at t10 with hbbNz, hf10, hsz_b
  std_load_un_hb hwide hlive Hun_t10 Hp2 Hpt10 with hbbNz, hf10, hf2, hwf2, hno2
  dsimp only
  iapply (std_live_wp_switch_bool_transmute (R := iprop(emp)))
  { exact hbbNz }; { rfl }; { rfl }; { exact hf10 }; { exact hlive.get (by live_mem) }; { exact hwf2 }
  inext; isplitl [Hpt10]; { iexact Hpt10 }; isplitl []; { iempintro }
  iintro Hpt10 _; dsimp only [StackFrame.jumpToBlock]
  rw [show ((zeroedCases.get (if false then 1 else 0)).getD zeroedFallback) = bAlloc from hzeroed_tgt]
  std_sl_hl hlive pt12 id12 hprov12 Htok_t12 Hun_t12 at t12 with hbbAlloc, hf12, hsz_16
  std_load_un_hb hwide hlive Hun_t12 Hp1 Hpt12 with hbbAlloc, hf12, hf1, hwf1, stdLayoutTy_hasNoSafePtrs
  dsimp only
  iapply (std_live_wp_call_1 hwide (Pre := fun args => iprop(⌜args = [(stdLayoutVal sz.bytes d, stdLayoutTy)]⌝)) (Post := raRawPost))
  { exact hbbAlloc }; { rfl }; { rfl }; { exact hf12 }; { exact hlive.get (by live_mem) }; { exact hwf1 }; { exact stdLayoutTy_hasNoSafePtrs }
  { exact hf9 }; { exact hlive.get (by live_mem) }; { exact halc_ptr }; { exact halc_from }; { exact halc_wf }; { exact halc_vsz }
  { exact halc_conv }; { exact halc_ret }; { exact std_abi_self_rawPtr .None (Or.inl rfl) }; { exact halc_args }
  { exact halc_a1 }; { exact std_abi_self_layout }
  inext; isplitl [Hun_t9]; { iexact Hun_t9 }; isplitl [Hpt12]; { iexact Hpt12 }
  isplitr; { ipureintro; rfl }; isplitr; { iexact Halc_fn }
  iintro %rv9 ⟨%aid_h, %ptr_h, %hrv9, Htok_heap, Hun_heap⟩ _ Hp_t9 Hun_t12
  rcases hrv9 with ⟨rfl, hptr_pos, hptr_al, hinb_end, hinb_addr, hptr_prov⟩
  dsimp only [StackFrame.jumpToBlock]
  std_opt_val_goto hwide hlive hwf9 Hp_t9 hno9 at hbbWAlloc, hf9, hwAlloc
  std_sd_un_hb hlive Htok_t12 Hun_t12 at t12 with hbbAfterAlloc, hf12
  std_goto_hb hbbAfterAlloc
  dsimp only [StackFrame.jumpToBlock]
  ispecialize Hk $$ %pt19 %pt3 %pt8 %pt9 %pt10 %id19 %id3 %id8 %id9 %id10 %aid_h %ptr_h
  iapply Hk
  isplitr; { ipureintro; exact ⟨hlive, hprov19, hprov3, hprov8, hprov9, hprov10, hptr_pos, hptr_al, hinb_end, hinb_addr, hptr_prov⟩ }
  dsimp only [Size.fromBytesConst, Align.ONE]
  iframe Htok1 Hp1 Hp2 Htok_t19 Hun_t19 Htok_t3 Hp_t3 Htok_t8 Hpt8 Htok_t9 Hp_t9 Htok_t10 Hpt10 Htok_heap Hun_heap Hrest

private theorem std_allocImplRuntime_part2 {T : Type} [Target T] (hwide : Target.WidePtrWf T)
    (hptrSize : Target.ptrSize T = Size.fromBytesConst 8)
    {hlc : HasLC} {GF : BundledGFunctors} [InvGS_gen hlc GF] [BasicMemGS T GF] [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF]
    (env : GlobalEnv (BasicMem T)) (TermPost : TerminationInfo → IProp GF)
    (func nnNewFn okOrFn resBranchFn : Function) (nnNewName okOrName resBranchName : FnName)
    (nnNewPtr okOrPtr resBranchPtr : ThinPointer (BasicProvenance Unit))
    (t3 t8 t9 t10 t13 t14 t15 t16 t17 t18 t19 : LocalName)
    {t4 t12 t22 t23 t24 t25 : LocalName}
    (bJoinZeroed wNnNew bAfterNnNew wOkOr bAfterOkOr wBranch bAfterBranch bCont bJoinCf : BbName)
    (wNnNew_stmts wOkOr_stmts wBranch_stmts : List Statement)
    (uwNnNew uwOkOr uwBranch : Option BbName)
    (cfCases : SpecMap Int BbName) (cfFallback : BbName) (dst_int_ty : IntType) (dsz : Size) (dal : Align)
    (hrep0 : dst_int_ty.canRepresent (dst_int_ty.bringInBounds 0) = true)
    (hcf_tgt : (cfCases.get (dst_int_ty.bringInBounds 0)).getD cfFallback = bCont)
    (hwf_fn : Function.Wf T func env.prog)
    (ht_ge : ∀ t ∈ [t10, t13, t14, t15, t16, t17, t18], compare (ln 3) t ≠ .gt)
    (ht_nodup : [ln 0, ln 1, ln 2, t3, t4, t8, t9, t10, t12, t13, t14, t15, t16, t17, t18, t19, t22, t23, t24, t25].Nodup)
    (hf9 : func.locals.get t9 = some stdThinRawTy) (hf10 : func.locals.get t10 = some .Bool)
    (hf13 : func.locals.get t13 = some stdNonNullThinTy) (hf14 : func.locals.get t14 = some stdControlFlowUnitNonNullTy)
    (hf15 : func.locals.get t15 = some stdResultNonNullUnitTy) (hf16 : func.locals.get t16 = some stdOptionNonNullTy)
    (hf17 : func.locals.get t17 = some stdThinRawTy) (hf18 : func.locals.get t18 = some unitTy)
    (hf19 : func.locals.get t19 = some (.Int dst_int_ty))
    (hbbJoinZeroed : func.blocks.get bJoinZeroed = some ⟨
      [.StorageDead t10, .StorageLive t13, .StorageLive t14, .StorageLive t15, .StorageLive t16, .StorageLive t17,
       .Assign (.Local t17) (.Load (.Local t9))],
      .Call (.Constant (.FnPointer nnNewName) stdFnPtrTy) .Rust [.InPlace (.Local t17)] (.Local t16) (some wNnNew) uwNnNew, .Regular⟩)
    (hbbWNnNew : func.blocks.get wNnNew = some ⟨wNnNew_stmts, .Goto bAfterNnNew, .Regular⟩)
    (hwNnNew : wNnNew_stmts = [] ∨ wNnNew_stmts = [.Validate (.Local t16) false])
    (hbbAfterNnNew : func.blocks.get bAfterNnNew = some ⟨
      [.StorageDead t17, .StorageLive t18, .Assign (.Local t18) (.Tuple [] unitTy)],
      .Call (.Constant (.FnPointer okOrName) stdFnPtrTy) .Rust [.InPlace (.Local t16), .InPlace (.Local t18)] (.Local t15) (some wOkOr) uwOkOr, .Regular⟩)
    (hbbWOkOr : func.blocks.get wOkOr = some ⟨wOkOr_stmts, .Goto bAfterOkOr, .Regular⟩)
    (hwOkOr : wOkOr_stmts = [] ∨ wOkOr_stmts = [.Validate (.Local t15) false])
    (hbbAfterOkOr : func.blocks.get bAfterOkOr = some ⟨
      [.StorageDead t18, .StorageDead t16],
      .Call (.Constant (.FnPointer resBranchName) stdFnPtrTy) .Rust [.InPlace (.Local t15)] (.Local t14) (some wBranch) uwBranch, .Regular⟩)
    (hbbWBranch : func.blocks.get wBranch = some ⟨wBranch_stmts, .Goto bAfterBranch, .Regular⟩)
    (hwBranch : wBranch_stmts = [] ∨ wBranch_stmts = [.Validate (.Local t14) false])
    (hbbAfterBranch : func.blocks.get bAfterBranch = some ⟨
      [.StorageDead t15, .Assign (.Local t19) (.UnOp (.Cast (.IntToInt dst_int_ty)) (.GetDiscriminant (.Local t14)))],
      .Switch (.Load (.Local t19)) cfCases cfFallback, .Regular⟩)
    (hbbCont : func.blocks.get bCont = some ⟨[], .Goto bJoinCf, .Regular⟩)
    (hnn_ptr : env.fn_ptrs.get nnNewName = some nnNewPtr) (hnn_from : (env.fnFromPtr (.Ptr (nnNewPtr.widen none))).run = .ret (.ok nnNewFn))
    (hnn_wf : Function.Wf T nnNewFn env.prog) (hnn_vsz : nnNewFn.localsValidSize T = true) (hnn_conv : CallingConvention.Rust = nnNewFn.calling_convention)
    (hnn_ret : nnNewFn.locals.get nnNewFn.ret = some stdOptionNonNullTy) (sa_nn : LocalName)
    (hnn_args : nnNewFn.args = [sa_nn]) (hnn_a1 : nnNewFn.locals.get sa_nn = some stdThinRawTy)
    (hok_ptr : env.fn_ptrs.get okOrName = some okOrPtr) (hok_from : (env.fnFromPtr (.Ptr (okOrPtr.widen none))).run = .ret (.ok okOrFn))
    (hok_wf : Function.Wf T okOrFn env.prog) (hok_vsz : okOrFn.localsValidSize T = true) (hok_conv : CallingConvention.Rust = okOrFn.calling_convention)
    (hok_ret : okOrFn.locals.get okOrFn.ret = some stdResultNonNullUnitTy) (sa_ok1 sa_ok2 : LocalName)
    (hok_args : okOrFn.args = [sa_ok1, sa_ok2]) (hok_a1 : okOrFn.locals.get sa_ok1 = some stdOptionNonNullTy) (hok_a2 : okOrFn.locals.get sa_ok2 = some unitTy)
    (hbr_ptr : env.fn_ptrs.get resBranchName = some resBranchPtr) (hbr_from : (env.fnFromPtr (.Ptr (resBranchPtr.widen none))).run = .ret (.ok resBranchFn))
    (hbr_wf : Function.Wf T resBranchFn env.prog) (hbr_vsz : resBranchFn.localsValidSize T = true) (hbr_conv : CallingConvention.Rust = resBranchFn.calling_convention)
    (hbr_ret : resBranchFn.locals.get resBranchFn.ret = some stdControlFlowUnitNonNullTy) (sa_br : LocalName)
    (hbr_args : resBranchFn.args = [sa_br]) (hbr_a1 : resBranchFn.locals.get sa_br = some stdResultNonNullUnitTy)
    (tid : ThreadId) (callers : List (StackFrame (BasicMem T))) (caller_fr : StackFrame (BasicMem T))
    (nb : BbName) (ub : Option BbName) (caller_ret_ptr : ThinPointer (BasicProvenance Unit))
    (up : SpecList (ThinPointer (BasicProvenance Unit)))
    (fr_locals : SpecMap LocalName (ThinPointer (BasicProvenance Unit)))
    (ret_ptr p1 p2 pt19 pt3 pt8 pt9 pt10 ptr_h : ThinPointer (BasicProvenance Unit))
    (id19 id10 : AllocId)
    (hprov10 : pt10.provenance = some (id10, ()))
    (hlive : LiveLocals (ln 3) fr_locals [(t10, pt10), (t9, pt9), (t8, pt8), (t3, pt3), (t19, pt19), (ln 0, ret_ptr), (ln 1, p1), (ln 2, p2)])
    (hinb_addr : SpecInt.inBounds ptr_h.addr .Unsigned (Target.ptrSize T) = true) (hptr_nz : ptr_h.addr ≠ 0)
    (Rest : IProp GF) :
    let K : ThinPointer (BasicProvenance Unit) → ThinPointer (BasicProvenance Unit) → AllocId → AllocId →
        SpecMap LocalName (ThinPointer (BasicProvenance Unit)) → IProp GF :=
      fun pt14 pt13 id14 id13 locals' => iprop(
        ⌜LiveLocals (ln 3) locals' [(t14, pt14), (t13, pt13), (t9, pt9), (t8, pt8), (t3, pt3), (t19, pt19), (ln 0, ret_ptr), (ln 1, p1), (ln 2, p2)] ∧
          pt14.provenance = some (id14, ()) ∧ pt13.provenance = some (id13, ()) ∧
          0 < pt14.addr ∧ (⟨3⟩ : Align).isAligned pt14.addr = true ∧
          SpecInt.inBounds (pt14.addr + 8) .Unsigned (Target.ptrSize T) = true⌝ ∗
        stackSlotTok T id14 .Stack pt14.addr ⟨8⟩ ⟨3⟩ ∗
        live_place_pts T env { ptr := pt14.widen none, aligned := true } (.own 1) (.Variant 0 (.Tuple [.Ptr (ptr_h.widen none)])) stdControlFlowUnitNonNullTy ∗
        stackSlotTok T id13 .Stack pt13.addr (Target.ptrSize T) (Target.ptrAlign T) ∗
        live_place_pts_uninit T env { ptr := pt13.widen none, aligned := true } (.own 1) stdNonNullThinTy ∗
        live_place_pts T env { ptr := pt9.widen none, aligned := true } (.own 1) (.Ptr (ptr_h.widen none)) stdThinRawTy ∗
        stackSlotTok T id19 .Stack pt19.addr dsz dal ∗
        live_place_pts T env { ptr := pt19.widen none, aligned := true } (.own 1) (.Int (dst_int_ty.bringInBounds 0)) (.Int dst_int_ty) ∗
        Rest -∗
        cfg_region_wp env TermPost tid (fun _ _ => iprop(False))
          { stack := callers ++ [caller_fr] ++
              [{ func := func, locals := locals', stack_pop_action := .BackToCaller (some nb) ub caller_ret_ptr,
                 next_block := bJoinCf, next_stmt := 0, extra := () }],
            state := .Enabled, unwind_payloads := up })
    (∀ ptr : ThinPointer (BasicProvenance Unit),
      live_fn_spec env TermPost nnNewFn
        (fun args => iprop(⌜args = [(.Ptr (ptr.widen none), stdThinRawTy)] ∧
          SpecInt.inBounds ptr.addr .Unsigned (Target.ptrSize T) = true ∧ ptr.addr ≠ 0⌝))
        (fun rv => iprop(⌜rv = .Variant 1 (.Tuple [.Ptr (ptr.widen none)])⌝))) ∗
    (∀ ptr : ThinPointer (BasicProvenance Unit),
      live_fn_spec env TermPost okOrFn
        (fun args => iprop(⌜args = [(.Variant 1 (.Tuple [.Ptr (ptr.widen none)]), stdOptionNonNullTy), (.Tuple [], unitTy)] ∧
          SpecInt.inBounds ptr.addr .Unsigned (Target.ptrSize T) = true ∧ ptr.addr ≠ 0⌝))
        (fun rv => iprop(⌜rv = .Variant 0 (.Tuple [.Ptr (ptr.widen none)])⌝))) ∗
    (∀ ptr : ThinPointer (BasicProvenance Unit),
      live_fn_spec env TermPost resBranchFn
        (fun args => iprop(⌜args = [(.Variant 0 (.Tuple [.Ptr (ptr.widen none)]), stdResultNonNullUnitTy)] ∧
          SpecInt.inBounds ptr.addr .Unsigned (Target.ptrSize T) = true ∧ ptr.addr ≠ 0⌝))
        (fun rv => iprop(⌜rv = .Variant 0 (.Tuple [.Ptr (ptr.widen none)])⌝))) ∗
    stackSlotTok T id19 .Stack pt19.addr dsz dal ∗
    live_place_pts_uninit T env { ptr := pt19.widen none, aligned := true } (.own 1) (.Int dst_int_ty) ∗
    live_place_pts T env { ptr := pt9.widen none, aligned := true } (.own 1) (.Ptr (ptr_h.widen none)) stdThinRawTy ∗
    stackSlotTok T id10 .Stack pt10.addr (Size.fromBytesConst 1) Align.ONE ∗
    live_place_pts T env { ptr := pt10.widen none, aligned := true } (.own 1) (.Bool false) .Bool ∗
    Rest ∗
    (∀ pt14 pt13 id14 id13 locals', K pt14 pt13 id14 id13 locals') ⊢
      cfg_region_wp env TermPost tid (fun _ _ => iprop(False))
        { stack := callers ++ [caller_fr] ++
            [{ func := func, locals := fr_locals, stack_pop_action := .BackToCaller (some nb) ub caller_ret_ptr,
               next_block := bJoinZeroed, next_stmt := 0, extra := () }],
          state := .Enabled, unwind_payloads := up } := by
  intro K
  have ht10_ge := ht_ge t10 (by simp)
  have hne010 := std_nodup_get_ne ht_nodup 0 7; have hne110 := std_nodup_get_ne ht_nodup 1 7; have hne210 := std_nodup_get_ne ht_nodup 2 7; have hne310 := std_nodup_get_ne ht_nodup 3 7; have hne810 := std_nodup_get_ne ht_nodup 5 7; have hne910 := std_nodup_get_ne ht_nodup 6 7; have hne1019 := std_nodup_get_ne ht_nodup 7 15
  have ht13_ge := ht_ge t13 (by simp); have ht14_ge := ht_ge t14 (by simp); have ht15_ge := ht_ge t15 (by simp)
  have ht16_ge := ht_ge t16 (by simp); have ht17_ge := ht_ge t17 (by simp); have ht18_ge := ht_ge t18 (by simp)
  have hne013 := std_nodup_get_ne ht_nodup 0 9; have hne113 := std_nodup_get_ne ht_nodup 1 9; have hne213 := std_nodup_get_ne ht_nodup 2 9; have hne313 := std_nodup_get_ne ht_nodup 3 9; have hne813 := std_nodup_get_ne ht_nodup 5 9; have hne913 := std_nodup_get_ne ht_nodup 6 9; have hne1319 := std_nodup_get_ne ht_nodup 9 15
  have hne014 := std_nodup_get_ne ht_nodup 0 10; have hne114 := std_nodup_get_ne ht_nodup 1 10; have hne214 := std_nodup_get_ne ht_nodup 2 10; have hne314 := std_nodup_get_ne ht_nodup 3 10; have hne814 := std_nodup_get_ne ht_nodup 5 10; have hne914 := std_nodup_get_ne ht_nodup 6 10; have hne1314 := std_nodup_get_ne ht_nodup 9 10; have hne1419 := std_nodup_get_ne ht_nodup 10 15
  have hne015 := std_nodup_get_ne ht_nodup 0 11; have hne115 := std_nodup_get_ne ht_nodup 1 11; have hne215 := std_nodup_get_ne ht_nodup 2 11; have hne315 := std_nodup_get_ne ht_nodup 3 11; have hne815 := std_nodup_get_ne ht_nodup 5 11; have hne915 := std_nodup_get_ne ht_nodup 6 11; have hne1315 := std_nodup_get_ne ht_nodup 9 11; have hne1415 := std_nodup_get_ne ht_nodup 10 11; have hne1519 := std_nodup_get_ne ht_nodup 11 15
  have hne016 := std_nodup_get_ne ht_nodup 0 12; have hne116 := std_nodup_get_ne ht_nodup 1 12; have hne216 := std_nodup_get_ne ht_nodup 2 12; have hne316 := std_nodup_get_ne ht_nodup 3 12; have hne816 := std_nodup_get_ne ht_nodup 5 12; have hne916 := std_nodup_get_ne ht_nodup 6 12; have hne1316 := std_nodup_get_ne ht_nodup 9 12; have hne1416 := std_nodup_get_ne ht_nodup 10 12; have hne1516 := std_nodup_get_ne ht_nodup 11 12; have hne1619 := std_nodup_get_ne ht_nodup 12 15
  have hne017 := std_nodup_get_ne ht_nodup 0 13; have hne117 := std_nodup_get_ne ht_nodup 1 13; have hne217 := std_nodup_get_ne ht_nodup 2 13; have hne317 := std_nodup_get_ne ht_nodup 3 13; have hne817 := std_nodup_get_ne ht_nodup 5 13; have hne917 := std_nodup_get_ne ht_nodup 6 13; have hne1317 := std_nodup_get_ne ht_nodup 9 13; have hne1417 := std_nodup_get_ne ht_nodup 10 13; have hne1517 := std_nodup_get_ne ht_nodup 11 13; have hne1617 := std_nodup_get_ne ht_nodup 12 13; have hne1719 := std_nodup_get_ne ht_nodup 13 15
  have hne018 := std_nodup_get_ne ht_nodup 0 14; have hne118 := std_nodup_get_ne ht_nodup 1 14; have hne218 := std_nodup_get_ne ht_nodup 2 14; have hne318 := std_nodup_get_ne ht_nodup 3 14; have hne818 := std_nodup_get_ne ht_nodup 5 14; have hne918 := std_nodup_get_ne ht_nodup 6 14; have hne1318 := std_nodup_get_ne ht_nodup 9 14; have hne1418 := std_nodup_get_ne ht_nodup 10 14; have hne1518 := std_nodup_get_ne ht_nodup 11 14; have hne1618 := std_nodup_get_ne ht_nodup 12 14; have hne1819 := std_nodup_get_ne ht_nodup 14 15
  have hwf9 : stdThinRawTy.Wf T env.prog := (Function.wf_locals_get hwf_fn hf9).1
  have hwf13 : stdNonNullThinTy.Wf T env.prog := (Function.wf_locals_get hwf_fn hf13).1
  have hwf14 : stdControlFlowUnitNonNullTy.Wf T env.prog := (Function.wf_locals_get hwf_fn hf14).1
  dsimp only [stdControlFlowUnitNonNullTy] at hf14 hwf14
  have hwf15 : stdResultNonNullUnitTy.Wf T env.prog := (Function.wf_locals_get hwf_fn hf15).1
  have hwf16 : stdOptionNonNullTy.Wf T env.prog := (Function.wf_locals_get hwf_fn hf16).1
  have hwf18 : unitTy.Wf T env.prog := (Function.wf_locals_get hwf_fn hf18).1
  have hwf19 : (Ty.Int dst_int_ty).Wf T env.prog := (Function.wf_locals_get hwf_fn hf19).1
  have hno9 : stdThinRawTy.hasNoSafePtrs = true := by simp [stdThinRawTy, Ty.hasNoSafePtrs, PtrType.safePointee]
  have hno14 := stdControlFlowUnitNonNullTy_hasNoSafePtrs
  have hno15 := stdResultNonNullUnitTy_hasNoSafePtrs
  have hno16 := stdOptionNonNullTy_hasNoSafePtrs
  have hlay13 : stdNonNullThinTy.layout? T = some (.Sized (Target.ptrSize T) (Target.ptrAlign T)) := rfl
  have hlay14 := stdControlFlowUnitNonNullTy_layout? T
  have hlay15 := stdResultNonNullUnitTy_layout? T
  have hlay16 := stdOptionNonNullTy_layout? T
  have hsz_raw := ty_wf_layout_sized_validSize T env.prog stdThinRawTy (Target.ptrSize T) (Target.ptrAlign T) hwf9 (std_rawPtr_layout?_none T)
  have hsz_nn := ty_wf_layout_sized_validSize T env.prog stdNonNullThinTy (Target.ptrSize T) (Target.ptrAlign T) hwf13 hlay13
  have hsz_cf := ty_wf_layout_sized_validSize T env.prog stdControlFlowUnitNonNullTy ⟨8⟩ ⟨3⟩ hwf14 hlay14
  have hsz_res := ty_wf_layout_sized_validSize T env.prog stdResultNonNullUnitTy ⟨8⟩ ⟨3⟩ hwf15 hlay15
  have hsz_opt := ty_wf_layout_sized_validSize T env.prog stdOptionNonNullTy ⟨8⟩ ⟨3⟩ hwf16 hlay16
  have hsz_u := ty_wf_layout_sized_validSize T env.prog unitTy ⟨0⟩ ⟨0⟩ hwf18 rfl
  iintro ⟨#Hnn_fn, #Hok_fn, #Hbr_fn, Htok_t19, Hun_t19, Hp_t9, Htok_t10, Hpt10, Hrest, Hk⟩
  std_sd_hb hlive Htok_t10 Hpt10 at t10 with hbbJoinZeroed, hf10
  std_sl_hl hlive pt13 id13 hprov13 Htok_t13 Hun_t13 at t13 with hbbJoinZeroed, hf13, hsz_nn
  iapply (live_wp_storageLive_fresh (loc := t14))
  { exact hbbJoinZeroed }; { rfl }; { rfl }; { exact hf14 }; { exact hlay14 }
  { exact hlive.get_none (by repeat first | exact std_hasLocal_nil _ | apply std_hasLocal_cons_ne (by first | assumption | exact Ne.symm (by assumption))) }
  { exact hsz_cf }
  inext; iintro %id14 %addr14 %⟨hpt14_pos, hpt14_al, hpt14_inb⟩ Htok_t14 Hun_t14
  let pt14 : ThinPointer (BasicProvenance Unit) := { addr := addr14, provenance := some (id14, ()) }
  have hprov14 : pt14.provenance = some (id14, ()) := rfl
  have hlive := (hlive.insert_fresh (loc := t14) pt14 (by assumption)
    (by repeat first | exact std_hasLocal_nil _ | apply std_hasLocal_cons_ne (by first | assumption | exact Ne.symm (by assumption)))).2
  try dsimp only
  std_sl_hl hlive pt15 id15 hprov15 Htok_t15 Hun_t15 at t15 with hbbJoinZeroed, hf15, hsz_res
  std_sl_hl hlive pt16 id16 hprov16 Htok_t16 Hun_t16 at t16 with hbbJoinZeroed, hf16, hsz_opt
  std_sl_hl hlive pt17 id17 hprov17 Htok_t17 Hun_t17 at t17 with hbbJoinZeroed, hf17, hsz_raw
  std_load_un_hb hwide hlive Hun_t17 Hp_t9 Hpt17 with hbbJoinZeroed, hf17, hf9, hwf9, hno9
  dsimp only
  iapply (std_live_wp_call_1 hwide
    (Pre := fun args => iprop(⌜args = [(.Ptr (ptr_h.widen none), stdThinRawTy)] ∧
      SpecInt.inBounds ptr_h.addr .Unsigned (Target.ptrSize T) = true ∧ ptr_h.addr ≠ 0⌝))
    (Post := fun rv => iprop(⌜rv = .Variant 1 (.Tuple [.Ptr (ptr_h.widen none)])⌝)))
  { exact hbbJoinZeroed }; { rfl }; { rfl }; { exact hf17 }; { exact hlive.get (by live_mem) }; { exact hwf9 }; { exact hno9 }
  { exact hf16 }; { exact hlive.get (by live_mem) }; { exact hnn_ptr }; { exact hnn_from }; { exact hnn_wf }; { exact hnn_vsz }
  { exact hnn_conv }; { exact hnn_ret }; { exact std_abi_self_optionNonNull }; { exact hnn_args }; { exact hnn_a1 }
  { exact std_abi_self_rawPtr .None (Or.inl rfl) }
  inext; isplitl [Hun_t16]; { iexact Hun_t16 }; isplitl [Hpt17]; { iexact Hpt17 }
  isplitr; { ipureintro; exact ⟨rfl, hinb_addr, hptr_nz⟩ }; isplitr; { iapply Hnn_fn }
  iintro %rv16 %hrv16 _ Hp_t16 Hun_t17; subst hrv16
  dsimp only [StackFrame.jumpToBlock]
  std_opt_val_goto hwide hlive hwf16 Hp_t16 hno16 at hbbWNnNew, hf16, hwNnNew
  std_sd_un_hb hlive Htok_t17 Hun_t17 at t17 with hbbAfterNnNew, hf17
  std_sl_hl hlive pt18 id18 hprov18 Htok_t18 Hun_t18 at t18 with hbbAfterNnNew, hf18, hsz_u
  iapply (std_live_wp_assign_unitTuple_uninit hwide)
  { exact hbbAfterNnNew }; { rfl }; { rfl }; { exact hf18 }; { exact hlive.get (by live_mem) }; { exact hwf18 }
  inext; isplitl [Hun_t18]; { iexact Hun_t18 }; iintro Hp_t18
  iapply (std_live_wp_call_2 hwide
    (Pre := fun args => iprop(⌜args = [(.Variant 1 (.Tuple [.Ptr (ptr_h.widen none)]), stdOptionNonNullTy), (.Tuple [], unitTy)] ∧
      SpecInt.inBounds ptr_h.addr .Unsigned (Target.ptrSize T) = true ∧ ptr_h.addr ≠ 0⌝))
    (Post := fun rv => iprop(⌜rv = .Variant 0 (.Tuple [.Ptr (ptr_h.widen none)])⌝)))
  { exact hbbAfterNnNew }; { rfl }; { rfl }; { exact hf16 }; { exact hlive.get (by live_mem) }; { exact hwf16 }; { exact hno16 }
  { exact hf18 }; { exact hlive.get (by live_mem) }; { exact hwf18 }; { rw [unitTy, Ty.hasNoSafePtrs, Ty.hasNoSafePtrsFields.eq_def] }
  { exact hf15 }; { exact hlive.get (by live_mem) }; { exact hok_ptr }; { exact hok_from }; { exact hok_wf }; { exact hok_vsz }
  { exact hok_conv }; { exact hok_ret }; { exact std_abi_self_resultNonNullUnit }; { exact hok_args }; { exact hok_a1 }; { exact hok_a2 }
  { exact std_abi_self_optionNonNull }; { exact std_abi_self_unit }
  inext; isplitl [Hun_t15]; { iexact Hun_t15 }; isplitl [Hp_t16]; { iexact Hp_t16 }; isplitl [Hp_t18]; { iexact Hp_t18 }
  isplitr; { ipureintro; exact ⟨rfl, hinb_addr, hptr_nz⟩ }; isplitr; { iapply Hok_fn }
  iintro %rv15 %hrv15 _ Hp_t15 Hun_t16 Hun_t18; subst hrv15
  dsimp only [StackFrame.jumpToBlock]
  std_opt_val_goto hwide hlive hwf15 Hp_t15 hno15 at hbbWOkOr, hf15, hwOkOr
  std_sd_un_hb hlive Htok_t18 Hun_t18 at t18 with hbbAfterOkOr, hf18
  std_sd_un_hb hlive Htok_t16 Hun_t16 at t16 with hbbAfterOkOr, hf16
  iapply (std_live_wp_call_1 hwide
    (Pre := fun args => iprop(⌜args = [(.Variant 0 (.Tuple [.Ptr (ptr_h.widen none)]), stdResultNonNullUnitTy)] ∧
      SpecInt.inBounds ptr_h.addr .Unsigned (Target.ptrSize T) = true ∧ ptr_h.addr ≠ 0⌝))
    (Post := fun rv => iprop(⌜rv = .Variant 0 (.Tuple [.Ptr (ptr_h.widen none)])⌝)))
  { exact hbbAfterOkOr }; { rfl }; { rfl }; { exact hf15 }; { exact hlive.get (by live_mem) }; { exact hwf15 }; { exact hno15 }
  { exact hf14 }; { exact hlive.get (by live_mem) }; { exact hbr_ptr }; { exact hbr_from }; { exact hbr_wf }; { exact hbr_vsz }
  { exact hbr_conv }; { exact hbr_ret }; { exact std_abi_self_controlFlowUnitNonNull }; { exact hbr_args }; { exact hbr_a1 }
  { exact std_abi_self_resultNonNullUnit }
  inext; isplitl [Hun_t14]; { iexact Hun_t14 }; isplitl [Hp_t15]; { iexact Hp_t15 }
  isplitr; { ipureintro; exact ⟨rfl, hinb_addr, hptr_nz⟩ }; isplitr; { iapply Hbr_fn }
  iintro %rv14 %hrv14 _ Hp_t14 Hun_t15; subst hrv14
  dsimp only [StackFrame.jumpToBlock]
  std_opt_val_goto hwide hlive hwf14 Hp_t14 hno14 at hbbWBranch, hf14, hwBranch
  std_sd_un_hb hlive Htok_t15 Hun_t15 at t15 with hbbAfterBranch, hf15
  have hinb_p14 := live_place_inbounds_of_stack (p := { ptr := pt14.widen none, aligned := true })
    (by simpa [ThinPointer.widen] using hpt14_pos) (by dsimp only [ThinPointer.widen, Size.bytes, pt14]; exact hpt14_inb)
  have hsz_cf_s : SpecInt.inBounds (Size.bytes ⟨8⟩) .Signed (Target.ptrSize T) = true := by rw [hptrSize]; decide
  icases stackSlotTok_to_live_place_inbounds id14 .Stack pt14.addr ⟨8⟩ ⟨3⟩ $$ Htok_t14 with ⟨Htok_t14, #Hinb14_raw⟩
  have hpt14_eq : ({ addr := pt14.addr, provenance := some (id14, ()) } : ThinPointer (BasicProvenance Unit)) = pt14 := rfl
  iapply (std_live_wp_assign_intToInt_getDiscriminant_local_uninit hwide
    (data := Value.Tuple [Value.Ptr (ptr_h.widen none)]))
  { exact hbbAfterBranch }; { rfl }; { rfl }; { exact hf19 }; { exact hlive.get (by live_mem) }
  { exact hf14 }; { exact hlive.get (by live_mem) }; { exact hwf19 }; { exact hwf14 }
  { exact hrep0 }; { exact hsz_cf_s }; { exact hinb_p14 }; { exact hpt14_inb }
  inext; isplitl [Hun_t19]; { iexact Hun_t19 }; isplitl [Hp_t14]; { iexact Hp_t14 }
  isplitl []; { rw [← hpt14_eq]; iexact Hinb14_raw }
  iintro Hpt19 Hp_t14 _
  iapply (std_live_wp_switch_int (fallback := cfFallback) (target := bCont))
  { exact hbbAfterBranch }; { rfl }; { rfl }; { exact hcf_tgt }; { exact hf19 }; { exact hlive.get (by live_mem) }; { exact hwf19 }
  inext; isplitl [Hpt19]; { iexact Hpt19 }; iintro Hpt19; dsimp only [StackFrame.jumpToBlock]
  std_goto_hb hbbCont
  dsimp only [StackFrame.jumpToBlock]
  ispecialize Hk $$ %pt14 %pt13 %id14 %id13
  iapply Hk
  isplitr; { ipureintro; exact ⟨hlive, hprov14, hprov13, hpt14_pos, hpt14_al, hpt14_inb⟩ }
  dsimp only [stdControlFlowUnitNonNullTy]
  iframe Htok_t14 Hp_t14 Htok_t13 Hun_t13 Hp_t9 Htok_t19 Hpt19 Hrest

private theorem std_allocImplRuntime_part3 {T : Type} [Target T] (hwide : Target.WidePtrWf T)
    (hptrSize : Target.ptrSize T = Size.fromBytesConst 8) (hptrAlign : Target.ptrAlign T = ⟨3⟩)
    {hlc : HasLC} {GF : BundledGFunctors} [InvGS_gen hlc GF] [BasicMemGS T GF] [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF]
    (env : GlobalEnv (BasicMem T)) (TermPost : TerminationInfo → IProp GF)
    (func castSliceFn : Function) (castSliceName : FnName) (castSlicePtr : ThinPointer (BasicProvenance Unit))
    (t3 t8 t9 t13 t14 t19 t22 t23 t24 t25 : LocalName)
    {t4 t10 t12 t15 t16 t17 t18 : LocalName}
    (bJoinCf wCast bAfterCast bLoopBodyEnd bAfterLoop : BbName) (wCast_stmts bAfterLoop_stmts : List Statement)
    (uwCast : Option BbName)
    (dst_int_ty : IntType) (dsz : Size) (dal : Align) (tup_res_ty : Ty)
    (sz : Size) (d : Int) (hsz_pos : 0 < sz.bytes)
    (hlay_d : (Ty.Int dst_int_ty).layout? T = some (.Sized dsz dal))
    (hwf_fn : Function.Wf T func env.prog) (hret : func.ret = ln 0)
    (ht_ge : ∀ t ∈ [t3, t8, t9, t13, t14, t19, t22, t23, t24, t25], compare (ln 3) t ≠ .gt)
    (ht_nodup : [ln 0, ln 1, ln 2, t3, t4, t8, t9, t10, t12, t13, t14, t15, t16, t17, t18, t19, t22, t23, t24, t25].Nodup)
    (hf0 : func.locals.get (ln 0) = some stdResultSliceNonNullAllocErrorTy)
    (hf1 : func.locals.get (ln 1) = some stdLayoutTy) (hf2 : func.locals.get (ln 2) = some .Bool)
    (hf3 : func.locals.get t3 = some u64Ty) (hf8 : func.locals.get t8 = some u64Ty) (hf9 : func.locals.get t9 = some stdThinRawTy)
    (hf13 : func.locals.get t13 = some stdNonNullThinTy) (hf14 : func.locals.get t14 = some stdControlFlowUnitNonNullTy)
    (hf19 : func.locals.get t19 = some (.Int dst_int_ty)) (hf22 : func.locals.get t22 = some stdNonNullThinTy)
    (hf23 : func.locals.get t23 = some stdNonNullSliceTy) (hf24 : func.locals.get t24 = some stdNonNullThinTy)
    (hf25 : func.locals.get t25 = some u64Ty)
    (hbbJoinCf : func.blocks.get bJoinCf = some ⟨
      [.StorageLive t22, .Assign (.Local t22) (.Load (((PlaceExpr.Local t14).Downcast 0).Field 0)),
       .Assign (.Local t13) (.Load (.Local t22)), .StorageDead t22, .StorageDead t14,
       .StorageLive t23, .StorageLive t24, .Assign (.Local t24) (.Load (.Local t13)),
       .StorageLive t25, .Assign (.Local t25) (.Load (.Local t8))],
      .Call (.Constant (.FnPointer castSliceName) stdFnPtrTy) .Rust [.InPlace (.Local t24), .InPlace (.Local t25)] (.Local t23) (some wCast) uwCast, .Regular⟩)
    (hbbWCast : func.blocks.get wCast = some ⟨wCast_stmts, .Goto bAfterCast, .Regular⟩)
    (hwCast : wCast_stmts = [] ∨ wCast_stmts = [.Validate (.Local t23) false])
    (hbbAfterCast : func.blocks.get bAfterCast = some ⟨
      [.StorageDead t25, .StorageDead t24,
       .Assign (.Local (ln 0)) (.Variant 0 (.Tuple [.Load (.Local t23)] tup_res_ty) stdResultSliceNonNullAllocErrorTy),
       .StorageDead t23, .StorageDead t13, .StorageDead t9, .StorageDead t8],
      .Goto bLoopBodyEnd, .Regular⟩)
    (hbbLoopBodyEnd : func.blocks.get bLoopBodyEnd = some ⟨[.StorageDead t3], .Goto bAfterLoop, .Regular⟩)
    (hbbAfterLoop : func.blocks.get bAfterLoop = some ⟨bAfterLoop_stmts, .Return, .Regular⟩)
    (hbAfterLoop : bAfterLoop_stmts = [] ∨ bAfterLoop_stmts = [.StorageDead t19])
    (hcs_ptr : env.fn_ptrs.get castSliceName = some castSlicePtr) (hcs_from : (env.fnFromPtr (.Ptr (castSlicePtr.widen none))).run = .ret (.ok castSliceFn))
    (hcs_wf : Function.Wf T castSliceFn env.prog) (hcs_vsz : castSliceFn.localsValidSize T = true) (hcs_conv : CallingConvention.Rust = castSliceFn.calling_convention)
    (hcs_ret : castSliceFn.locals.get castSliceFn.ret = some stdNonNullSliceTy) (sa_cs1 sa_cs2 : LocalName)
    (hcs_args : castSliceFn.args = [sa_cs1, sa_cs2]) (hcs_a1 : castSliceFn.locals.get sa_cs1 = some stdNonNullThinTy)
    (hcs_a2 : castSliceFn.locals.get sa_cs2 = some u64Ty)
    (tid : ThreadId) (callers : List (StackFrame (BasicMem T))) (caller_fr : StackFrame (BasicMem T))
    (nb : BbName) (ub : Option BbName) (caller_ret_ptr : ThinPointer (BasicProvenance Unit))
    (up : SpecList (ThinPointer (BasicProvenance Unit)))
    (fr_locals : SpecMap LocalName (ThinPointer (BasicProvenance Unit)))
    (ret_ptr p1 p2 pt14 pt13 pt9 pt8 pt3 pt19 ptr_h : ThinPointer (BasicProvenance Unit))
    (id0 id1 id2 id14 id13 id9 id8 id3 id19 : AllocId)
    (hlive : LiveLocals (ln 3) fr_locals [(t14, pt14), (t13, pt13), (t9, pt9), (t8, pt8), (t3, pt3), (t19, pt19), (ln 0, ret_ptr), (ln 1, p1), (ln 2, p2)])
    (hprov0 : ret_ptr.provenance = some (id0, ())) (hprov1 : p1.provenance = some (id1, ())) (hprov2 : p2.provenance = some (id2, ()))
    (hprov14 : pt14.provenance = some (id14, ())) (hprov13 : pt13.provenance = some (id13, ()))
    (hprov9 : pt9.provenance = some (id9, ())) (hprov8 : pt8.provenance = some (id8, ()))
    (hprov3 : pt3.provenance = some (id3, ())) (hprov19 : pt19.provenance = some (id19, ()))
    (hpt14_pos : 0 < pt14.addr) (hpt14_al : (⟨3⟩ : Align).isAligned pt14.addr = true)
    (hpt14_inb : SpecInt.inBounds (pt14.addr + 8) .Unsigned (Target.ptrSize T) = true)
    (hptr_pos : ptr_h.addr > 0)
    (hinb_end : SpecInt.inBounds (ptr_h.addr + sz.bytes) .Unsigned (Target.ptrSize T) = true)
    (hinb_addr : SpecInt.inBounds ptr_h.addr .Unsigned (Target.ptrSize T) = true) (hptr_nz : ptr_h.addr ≠ 0)
    (Post : MrValue → IProp GF) (PostRest : IProp GF) :
    (∀ (ptr : ThinPointer (BasicProvenance Unit)) (len : Int),
      live_fn_spec env TermPost castSliceFn
        (fun args => iprop(⌜args = [(.Ptr (ptr.widen none), stdNonNullThinTy), (.Int len, u64Ty)]⌝))
        (fun rv => iprop(⌜rv = .Ptr (ptr.widen (some (.ElementCount len)))⌝))) ∗
    stackSlotTok T id0 .Stack ret_ptr.addr ⟨16⟩ ⟨3⟩ ∗
    live_place_pts_uninit T env { ptr := ret_ptr.widen none, aligned := true } (.own 1) stdResultSliceNonNullAllocErrorTy ∗
    stackSlotTok T id1 .Stack p1.addr ⟨16⟩ ⟨3⟩ ∗
    live_place_pts T env { ptr := p1.widen none, aligned := true } (.own 1) (stdLayoutVal sz.bytes d) stdLayoutTy ∗
    stackSlotTok T id2 .Stack p2.addr ⟨1⟩ ⟨0⟩ ∗
    live_place_pts T env { ptr := p2.widen none, aligned := true } (.own 1) (.Bool false) .Bool ∗
    live_place_pts_uninit T env { ptr := caller_ret_ptr.widen none, aligned := true } (.own 1) stdResultSliceNonNullAllocErrorTy ∗
    (∀ ret_val caller_th', ⌜({ stack := callers ++ [caller_fr], state := .Enabled, unwind_payloads := up } : Thread (BasicMem T)).jumpToBlock nb = .ret caller_th'⌝ -∗
      Post ret_val -∗ live_place_pts T env { ptr := caller_ret_ptr.widen none, aligned := true } (.own 1) ret_val stdResultSliceNonNullAllocErrorTy -∗ threadWP env TermPost tid caller_th') ∗
    stackSlotTok T id14 .Stack pt14.addr ⟨8⟩ ⟨3⟩ ∗
    live_place_pts T env { ptr := pt14.widen none, aligned := true } (.own 1) (.Variant 0 (.Tuple [.Ptr (ptr_h.widen none)])) stdControlFlowUnitNonNullTy ∗
    stackSlotTok T id13 .Stack pt13.addr (Target.ptrSize T) (Target.ptrAlign T) ∗
    live_place_pts_uninit T env { ptr := pt13.widen none, aligned := true } (.own 1) stdNonNullThinTy ∗
    stackSlotTok T id9 .Stack pt9.addr (Target.ptrSize T) (Target.ptrAlign T) ∗
    live_place_pts T env { ptr := pt9.widen none, aligned := true } (.own 1) (.Ptr (ptr_h.widen none)) stdThinRawTy ∗
    stackSlotTok T id8 .Stack pt8.addr (Size.fromBytesConst 8) (min { log2 := (Size.fromBytesConst 8).bytes.toNat.log2 } (Target.intMaxAlign T)) ∗
    live_place_pts T env { ptr := pt8.widen none, aligned := true } (.own 1) (.Int sz.bytes) u64Ty ∗
    stackSlotTok T id3 .Stack pt3.addr (Size.fromBytesConst 8) (min { log2 := (Size.fromBytesConst 8).bytes.toNat.log2 } (Target.intMaxAlign T)) ∗
    live_place_pts T env { ptr := pt3.widen none, aligned := true } (.own 1) (.Int sz.bytes) u64Ty ∗
    stackSlotTok T id19 .Stack pt19.addr dsz dal ∗
    live_place_pts T env { ptr := pt19.widen none, aligned := true } (.own 1) (.Int (dst_int_ty.bringInBounds 0)) (.Int dst_int_ty) ∗
    PostRest ∗
    (PostRest -∗ Post (.Variant 0 (.Tuple [.Ptr (ptr_h.widen (some (.ElementCount sz.bytes)))]))) ⊢
      cfg_region_wp env TermPost tid (fun _ _ => iprop(False))
        { stack := callers ++ [caller_fr] ++
            [{ func := func, locals := fr_locals, stack_pop_action := .BackToCaller (some nb) ub caller_ret_ptr,
               next_block := bJoinCf, next_stmt := 0, extra := () }],
          state := .Enabled, unwind_payloads := up } := by
  have ht3_ge := ht_ge t3 (by simp); have ht8_ge := ht_ge t8 (by simp); have ht9_ge := ht_ge t9 (by simp)
  have ht13_ge := ht_ge t13 (by simp); have ht14_ge := ht_ge t14 (by simp); have ht19_ge := ht_ge t19 (by simp)
  have ht22_ge := ht_ge t22 (by simp); have ht23_ge := ht_ge t23 (by simp)
  have ht24_ge := ht_ge t24 (by simp); have ht25_ge := ht_ge t25 (by simp)
  have hne022 := std_nodup_get_ne ht_nodup 0 16; have hne122 := std_nodup_get_ne ht_nodup 1 16; have hne222 := std_nodup_get_ne ht_nodup 2 16; have hne322 := std_nodup_get_ne ht_nodup 3 16; have hne822 := std_nodup_get_ne ht_nodup 5 16; have hne922 := std_nodup_get_ne ht_nodup 6 16; have hne1322 := std_nodup_get_ne ht_nodup 9 16; have hne1422 := std_nodup_get_ne ht_nodup 10 16; have hne1922 := std_nodup_get_ne ht_nodup 15 16
  have hne014 := std_nodup_get_ne ht_nodup 0 10; have hne114 := std_nodup_get_ne ht_nodup 1 10; have hne214 := std_nodup_get_ne ht_nodup 2 10; have hne314 := std_nodup_get_ne ht_nodup 3 10; have hne814 := std_nodup_get_ne ht_nodup 5 10; have hne914 := std_nodup_get_ne ht_nodup 6 10; have hne1314 := std_nodup_get_ne ht_nodup 9 10; have hne1419 := std_nodup_get_ne ht_nodup 10 15
  have hne023 := std_nodup_get_ne ht_nodup 0 17; have hne123 := std_nodup_get_ne ht_nodup 1 17; have hne223 := std_nodup_get_ne ht_nodup 2 17; have hne323 := std_nodup_get_ne ht_nodup 3 17; have hne823 := std_nodup_get_ne ht_nodup 5 17; have hne923 := std_nodup_get_ne ht_nodup 6 17; have hne1323 := std_nodup_get_ne ht_nodup 9 17; have hne1923 := std_nodup_get_ne ht_nodup 15 17
  have hne024 := std_nodup_get_ne ht_nodup 0 18; have hne124 := std_nodup_get_ne ht_nodup 1 18; have hne224 := std_nodup_get_ne ht_nodup 2 18; have hne324 := std_nodup_get_ne ht_nodup 3 18; have hne824 := std_nodup_get_ne ht_nodup 5 18; have hne924 := std_nodup_get_ne ht_nodup 6 18; have hne1324 := std_nodup_get_ne ht_nodup 9 18; have hne1924 := std_nodup_get_ne ht_nodup 15 18; have hne2324 := std_nodup_get_ne ht_nodup 17 18
  have hne025 := std_nodup_get_ne ht_nodup 0 19; have hne125 := std_nodup_get_ne ht_nodup 1 19; have hne225 := std_nodup_get_ne ht_nodup 2 19; have hne325 := std_nodup_get_ne ht_nodup 3 19; have hne825 := std_nodup_get_ne ht_nodup 5 19; have hne925 := std_nodup_get_ne ht_nodup 6 19; have hne1325 := std_nodup_get_ne ht_nodup 9 19; have hne1925 := std_nodup_get_ne ht_nodup 15 19; have hne2325 := std_nodup_get_ne ht_nodup 17 19; have hne2425 := std_nodup_get_ne ht_nodup 18 19
  have hne08 := std_nodup_get_ne ht_nodup 0 5; have hne18 := std_nodup_get_ne ht_nodup 1 5; have hne28 := std_nodup_get_ne ht_nodup 2 5; have hne38 := std_nodup_get_ne ht_nodup 3 5; have hne819 := std_nodup_get_ne ht_nodup 5 15
  have hne09 := std_nodup_get_ne ht_nodup 0 6; have hne19 := std_nodup_get_ne ht_nodup 1 6; have hne29 := std_nodup_get_ne ht_nodup 2 6; have hne39 := std_nodup_get_ne ht_nodup 3 6; have hne89 := std_nodup_get_ne ht_nodup 5 6; have hne919 := std_nodup_get_ne ht_nodup 6 15
  have hne013 := std_nodup_get_ne ht_nodup 0 9; have hne113 := std_nodup_get_ne ht_nodup 1 9; have hne213 := std_nodup_get_ne ht_nodup 2 9; have hne313 := std_nodup_get_ne ht_nodup 3 9; have hne813 := std_nodup_get_ne ht_nodup 5 9; have hne913 := std_nodup_get_ne ht_nodup 6 9; have hne1319 := std_nodup_get_ne ht_nodup 9 15
  have hne03 := std_nodup_get_ne ht_nodup 0 3; have hne13 := std_nodup_get_ne ht_nodup 1 3; have hne23 := std_nodup_get_ne ht_nodup 2 3; have hne319 := std_nodup_get_ne ht_nodup 3 15
  have hne019 := std_nodup_get_ne ht_nodup 0 15; have hne119 := std_nodup_get_ne ht_nodup 1 15; have hne219 := std_nodup_get_ne ht_nodup 2 15
  have hwf0 : stdResultSliceNonNullAllocErrorTy.Wf T env.prog := (Function.wf_locals_get hwf_fn hf0).1
  have hwf1 : stdLayoutTy.Wf T env.prog := (Function.wf_locals_get hwf_fn hf1).1
  have hwf2 : Ty.Bool.Wf T env.prog := (Function.wf_locals_get hwf_fn hf2).1
  have hwf3 : u64Ty.Wf T env.prog := (Function.wf_locals_get hwf_fn hf3).1
  have hwf13 : stdNonNullThinTy.Wf T env.prog := (Function.wf_locals_get hwf_fn hf13).1
  have hwf14 : stdControlFlowUnitNonNullTy.Wf T env.prog := (Function.wf_locals_get hwf_fn hf14).1
  dsimp only [stdControlFlowUnitNonNullTy] at hf14 hwf14
  have hwf23 : stdNonNullSliceTy.Wf T env.prog := (Function.wf_locals_get hwf_fn hf23).1
  have hno0 := stdResultSliceNonNullAllocErrorTy_hasNoSafePtrs
  have hno3 : u64Ty.hasNoSafePtrs = true := by simp [u64Ty, Ty.hasNoSafePtrs]
  have hno13 := stdNonNullThinTy_hasNoSafePtrs
  have hno23 := stdNonNullSliceTy_hasNoSafePtrs
  have hlay0 := stdResultSliceNonNullAllocErrorTy_layout? T
  have hlay1 : stdLayoutTy.layout? T = some (.Sized ⟨16⟩ ⟨3⟩) := rfl
  have hlay2 : Ty.Bool.layout? T = some (.Sized ⟨1⟩ ⟨0⟩) := rfl
  have hlay13 : stdNonNullThinTy.layout? T = some (.Sized (Target.ptrSize T) (Target.ptrAlign T)) := rfl
  have hlay23 : stdNonNullSliceTy.layout? T = some (.Sized ((Target.ptrSize T).mulNat 2) (Target.ptrAlign T)) := rfl
  have hsz_8 := ty_wf_layout_sized_validSize T env.prog u64Ty ⟨8⟩ _ hwf3 rfl
  have hsz_nn := ty_wf_layout_sized_validSize T env.prog stdNonNullThinTy (Target.ptrSize T) (Target.ptrAlign T) hwf13 hlay13
  have hsz_sl := ty_wf_layout_sized_validSize T env.prog stdNonNullSliceTy _ _ hwf23 hlay23
  iintro ⟨#Hcs_fn, Htok0, Hun0, Htok1, Hp1, Htok2, Hp2, Hdst, Hcont,
    Htok_t14, Hp_t14, Htok_t13, Hun_t13, Htok_t9, Hp_t9, Htok_t8, Hp_t8, Htok_t3, Hp_t3, Htok_t19, Hpt19, Hpost_rest, Hmk_post⟩
  have hinb_end' : SpecInt.inBounds (ptr_h.addr + sz.bytes) .Unsigned (Size.fromBytesConst 8) = true := by
    simpa [hptrSize] using hinb_end
  have hsz_inb : SpecInt.inBounds sz.bytes .Unsigned (Target.ptrSize T) = true := by
    rw [hptrSize]; exact std_inBounds_u64_of_le sz.bytes (ptr_h.addr + sz.bytes) (Int.le_of_lt hsz_pos)
      (Int.le_add_of_nonneg_left (Int.le_of_lt hptr_pos)) hinb_end'
  have hrl0 : func.locals.get func.ret = some stdResultSliceNonNullAllocErrorTy := by rw [hret]; exact hf0
  icases stackSlotTok_to_live_place_inbounds id14 .Stack pt14.addr ⟨8⟩ ⟨3⟩ $$ Htok_t14 with ⟨Htok_t14, #Hinb14_raw⟩
  have hpt14_eq : ({ addr := pt14.addr, provenance := some (id14, ()) } : ThinPointer (BasicProvenance Unit)) = pt14 := by
    cases pt14; simp at hprov14; subst hprov14; rfl
  have hinb_p14 := live_place_inbounds_of_stack (p := { ptr := pt14.widen none, aligned := true })
    (by simpa [ThinPointer.widen] using hpt14_pos) (by dsimp only [ThinPointer.widen, Size.bytes]; exact hpt14_inb)
  have hinb_off0 : SpecInt.inBounds (Size.bytes ⟨0⟩) .Signed (Target.ptrSize T) = true := by rw [hptrSize]; decide
  std_sl_hl hlive pt22 id22 hprov22 Htok_t22 Hun_t22 at t22 with hbbJoinCf, hf22, hsz_nn
  iapply (std_live_wp_assign_field_load_downcast_local_uninit hwide (dq := .own 1)
    (vals := [Value.Ptr (ptr_h.widen none)]) (v_f := Value.Ptr (ptr_h.widen none)))
  { exact hbbJoinCf }; { rfl }; { rfl }; { exact hf22 }; { exact hlive.get (by live_mem) }
  { exact hf14 }; { exact hlive.get (by live_mem) }; { exact hwf14 }; { exact hwf13 }; { exact hno13 }
  { rfl }; { rfl }; { rfl }; { rfl }; { rfl }; { exact hlay13 }; { decide }; { exact hinb_off0 }
  { simpa [ThinPointer.widen, Size.bytes, Int.add_zero] using hinb_p14 }
  { intro f hf fsz fal hlayf; simp only [List.mem_cons, List.not_mem_nil, _root_.or_false] at hf; subst hf
    rw [hlay13] at hlayf; cases hlayf; simpa [hptrAlign, Size.bytes, Int.add_zero] using hpt14_al }
  inext; isplitl [Hun_t22]; { iexact Hun_t22 }; isplitl [Hp_t14]; { dsimp only [stdControlFlowUnitNonNullTy]; iexact Hp_t14 }
  isplitl []; { rw [← hpt14_eq]; iexact Hinb14_raw }
  iintro Hpt22 Hp_t14 _
  std_load_un_hb hwide hlive Hun_t13 Hpt22 Hpt13 with hbbJoinCf, hf13, hf22, hwf13, hno13
  dsimp only
  std_sd_hb hlive Htok_t22 Hpt22 at t22 with hbbJoinCf, hf22
  std_sd_hb hlive Htok_t14 Hp_t14 at t14 with hbbJoinCf, hf14
  std_sl_hl hlive pt23 id23 hprov23 Htok_t23 Hun_t23 at t23 with hbbJoinCf, hf23, hsz_sl
  std_sl_hl hlive pt24 id24 hprov24 Htok_t24 Hun_t24 at t24 with hbbJoinCf, hf24, hsz_nn
  std_load_un_hb hwide hlive Hun_t24 Hpt13 Hpt24 with hbbJoinCf, hf24, hf13, hwf13, hno13
  dsimp only
  std_sl_hl hlive pt25 id25 hprov25 Htok_t25 Hun_t25 at t25 with hbbJoinCf, hf25, hsz_8
  std_load_un_hb hwide hlive Hun_t25 Hp_t8 Hpt25 with hbbJoinCf, hf25, hf8, hwf3, hno3
  dsimp only
  iapply (std_live_wp_call_2 hwide
    (Pre := fun args => iprop(⌜args = [(.Ptr (ptr_h.widen none), stdNonNullThinTy), (.Int sz.bytes, u64Ty)]⌝))
    (Post := fun rv => iprop(⌜rv = .Ptr (ptr_h.widen (some (.ElementCount sz.bytes)))⌝)))
  { exact hbbJoinCf }; { rfl }; { rfl }; { exact hf24 }; { exact hlive.get (by live_mem) }; { exact hwf13 }; { exact hno13 }
  { exact hf25 }; { exact hlive.get (by live_mem) }; { exact hwf3 }; { exact hno3 }
  { exact hf23 }; { exact hlive.get (by live_mem) }; { exact hcs_ptr }; { exact hcs_from }; { exact hcs_wf }; { exact hcs_vsz }
  { exact hcs_conv }; { exact hcs_ret }; { exact std_abi_self_nonNull .ElementCount (Or.inr rfl) }; { exact hcs_args }
  { exact hcs_a1 }; { exact hcs_a2 }; { exact std_abi_self_nonNull .None (Or.inl rfl) }; { exact std_abi_self_u64 }
  inext; isplitl [Hun_t23]; { iexact Hun_t23 }; isplitl [Hpt24]; { iexact Hpt24 }; isplitl [Hpt25]; { iexact Hpt25 }
  isplitr; { ipureintro; rfl }; isplitr; { iapply Hcs_fn }
  iintro %rv23 %hrv23 _ Hp_t23 Hun_t24 Hun_t25; subst hrv23
  dsimp only [StackFrame.jumpToBlock]
  std_opt_val_goto hwide hlive hwf23 Hp_t23 hno23 at hbbWCast, hf23, hwCast
  std_sd_un_hb hlive Htok_t25 Hun_t25 at t25 with hbbAfterCast, hf25
  std_sd_un_hb hlive Htok_t24 Hun_t24 at t24 with hbbAfterCast, hf24
  iapply (std_live_wp_assign_variant_tuple1_uninit hwide (tup_ty := tup_res_ty)
    (v := Value.Ptr (ptr_h.widen (some (.ElementCount sz.bytes)))))
  { exact hbbAfterCast }; { rfl }; { rfl }; { exact hf0 }; { exact hlive.get (by live_mem) }
  { exact hf23 }; { exact hlive.get (by live_mem) }; { exact hwf0 }; { exact hwf23 }; { exact hno23 }
  { iintro _; iapply (stdResultSliceNonNullAllocErrorTy_ok_val_valid env ptr_h sz.bytes hinb_addr hsz_inb hptr_nz); iempintro }
  inext; isplitl [Hun0]; { iexact Hun0 }; isplitl [Hp_t23]; { iexact Hp_t23 }; iintro Hp0 Hp_t23
  std_sd_hb hlive Htok_t23 Hp_t23 at t23 with hbbAfterCast, hf23
  std_sd_hb hlive Htok_t13 Hpt13 at t13 with hbbAfterCast, hf13
  std_sd_hb hlive Htok_t9 Hp_t9 at t9 with hbbAfterCast, hf9
  std_sd_hb hlive Htok_t8 Hp_t8 at t8 with hbbAfterCast, hf8
  std_goto_hb hbbAfterCast
  std_sd_hb hlive Htok_t3 Hp_t3 at t3 with hbbLoopBodyEnd, hf3
  std_goto_hb hbbLoopBodyEnd
  rcases hbAfterLoop with rfl | rfl
  · iapply (std_return_fn_2_with1 hwide (callers := callers) (caller_fr := caller_fr)
      (bound := ln 3) (r := ln 0) (a1 := ln 1) (a2 := ln 2) (tex := t19)
      (ret_ty := stdResultSliceNonNullAllocErrorTy) (ty1 := stdLayoutTy) (ty2 := .Bool) (tyex := .Int dst_int_ty)
      (ret_val := .Variant 0 (.Tuple [.Ptr (ptr_h.widen (some (.ElementCount sz.bytes)))]))
      (v1 := stdLayoutVal sz.bytes d) (v2 := .Bool false) (vex := .Int (dst_int_ty.bringInBounds 0))
      (ret_id := id0) (id1 := id1) (id2 := id2) (idex := id19)
      (ret_sz := ⟨16⟩) (sz1 := ⟨16⟩) (sz2 := ⟨1⟩) (szex := dsz)
      (ret_al := ⟨3⟩) (al1 := ⟨3⟩) (al2 := ⟨0⟩) (alex := dal) (Post := Post))
    { rfl }; { exact hbbAfterLoop }; { rfl }; { rfl }; { exact hret }
    { decide }; { decide }; { exact hne019 }
    { exact hlive }; { exact hf0 }; { exact hf1 }; { exact hf2 }; { exact hf19 }
    { exact hprov0 }; { exact hprov1 }; { exact hprov2 }; { exact hprov19 }
    { exact hlay0 }; { exact hlay1 }; { exact hlay2 }; { exact hlay_d }; { exact hwf0 }; { exact hno0 }
    isplitl [Htok0]; { iexact Htok0 }; isplitl [Hp0]; { iexact Hp0 }
    isplitl [Htok1]; { iexact Htok1 }; isplitl [Hp1]; { iexact Hp1 }
    isplitl [Htok2]; { iexact Htok2 }; isplitl [Hp2]; { iexact Hp2 }
    isplitl [Htok_t19]; { iexact Htok_t19 }; isplitl [Hpt19]; { iexact Hpt19 }
    isplitl [Hdst]; { iexact Hdst }; isplitl [Hcont]; { iexact Hcont }
    iapply Hmk_post $$ Hpost_rest
  · std_sd_hb hlive Htok_t19 Hpt19 at t19 with hbbAfterLoop, hf19
    iapply (std_return_fn_2 hwide (callers := callers) (caller_fr := caller_fr)
      (bound := ln 3) (r := ln 0) (a1 := ln 1) (a2 := ln 2)
      (ret_ty := stdResultSliceNonNullAllocErrorTy) (ty1 := stdLayoutTy) (ty2 := .Bool)
      (ret_val := .Variant 0 (.Tuple [.Ptr (ptr_h.widen (some (.ElementCount sz.bytes)))]))
      (v1 := stdLayoutVal sz.bytes d) (v2 := .Bool false)
      (ret_id := id0) (id1 := id1) (id2 := id2)
      (ret_sz := ⟨16⟩) (sz1 := ⟨16⟩) (sz2 := ⟨1⟩) (ret_al := ⟨3⟩) (al1 := ⟨3⟩) (al2 := ⟨0⟩) (Post := Post))
    { rfl }; { exact hbbAfterLoop }; { rfl }; { rfl }; { exact hret }
    { decide }; { decide }
    { exact hlive }; { exact hf0 }; { exact hf1 }; { exact hf2 }
    { exact hprov0 }; { exact hprov1 }; { exact hprov2 }
    { exact hlay0 }; { exact hlay1 }; { exact hlay2 }; { exact hwf0 }; { exact hno0 }
    isplitl [Htok0]; { iexact Htok0 }; isplitl [Hp0]; { iexact Hp0 }
    isplitl [Htok1]; { iexact Htok1 }; isplitl [Hp1]; { iexact Hp1 }
    isplitl [Htok2]; { iexact Htok2 }; isplitl [Hp2]; { iexact Hp2 }
    isplitl [Hdst]; { iexact Hdst }; isplitl [Hcont]; { iexact Hcont }
    iapply Hmk_post $$ Hpost_rest

/-- `Global::alloc_impl::alloc_impl_runtime` for non-ZST `sz > 0` and `zeroed = false`. -/
theorem std_live_fn_spec_allocImplRuntime {T : Type} [Target T] (hwide : Target.WidePtrWf T)
    (hptrSize : Target.ptrSize T = Size.fromBytesConst 8) (hptrAlign : Target.ptrAlign T = ⟨3⟩)
    {hlc : HasLC} {GF : BundledGFunctors} [InvGS_gen hlc GF] [BasicMemGS T GF] [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF]
    (env : GlobalEnv (BasicMem T)) (TermPost : TerminationInfo → IProp GF)
    (func sizeFn allocFn nnNewFn okOrFn resBranchFn castSliceFn : Function)
    (sizeName allocName nnNewName okOrName resBranchName castSliceName : FnName)
    (sizePtr allocPtr nnNewPtr okOrPtr resBranchPtr castSlicePtr : ThinPointer (BasicProvenance Unit))
    (t3 t4 t8 t9 t10 t12 t13 t14 t15 t16 t17 t18 t19 t22 t23 t24 t25 : LocalName)
    (b0 wSize bLoopEnter bLoopHead bNz bAlloc wAlloc bAfterAlloc bJoinZeroed wNnNew bAfterNnNew wOkOr bAfterOkOr
      wBranch bAfterBranch bCont bJoinCf wCast bAfterCast bLoopBodyEnd bAfterLoop : BbName)
    (wSize_stmts wAlloc_stmts wNnNew_stmts wOkOr_stmts wBranch_stmts wCast_stmts bAfterLoop_stmts : List Statement)
    (uwSize uwAlloc uwNnNew uwOkOr uwBranch uwCast : Option BbName)
    (szCases zeroedCases cfCases : SpecMap Int BbName) (szFallback zeroedFallback cfFallback : BbName)
    (dst_int_ty : IntType) (dsz : Size) (dal : Align) (tup_res_ty : Ty)
    (elemTy : Ty) (sz : Size) (al : Align) (d : Int)
    (hsz_pos : 0 < sz.bytes) (hd : IsValidStdAlign d)
    (hlay_d : (Ty.Int dst_int_ty).layout? T = some (.Sized dsz dal))
    (hrep0 : dst_int_ty.canRepresent (dst_int_ty.bringInBounds 0) = true)
    (hsz_tgt : (szCases.get sz.bytes).getD szFallback = bNz)
    (hzeroed_tgt : (zeroedCases.get 0).getD zeroedFallback = bAlloc)
    (hcf_tgt : (cfCases.get (dst_int_ty.bringInBounds 0)).getD cfFallback = bCont)
    (hwf_fn : Function.Wf T func env.prog) (hstart : func.start = b0)
    (hargs : func.args = [ln 1, ln 2]) (hret : func.ret = ln 0)
    (ht_ge : ∀ t ∈ [t3, t4, t8, t9, t10, t12, t13, t14, t15, t16, t17, t18, t19, t22, t23, t24, t25],
      compare (ln 3) t ≠ .gt)
    (ht_nodup : [ln 0, ln 1, ln 2, t3, t4, t8, t9, t10, t12, t13, t14, t15, t16, t17, t18, t19, t22, t23, t24, t25].Nodup)
    (hf0 : func.locals.get (ln 0) = some stdResultSliceNonNullAllocErrorTy)
    (hf1 : func.locals.get (ln 1) = some stdLayoutTy) (hf2 : func.locals.get (ln 2) = some .Bool)
    (hf3 : func.locals.get t3 = some u64Ty) (hf4 : func.locals.get t4 = some stdLayoutRefTy)
    (hf8 : func.locals.get t8 = some u64Ty) (hf9 : func.locals.get t9 = some stdThinRawTy)
    (hf10 : func.locals.get t10 = some .Bool) (hf12 : func.locals.get t12 = some stdLayoutTy)
    (hf13 : func.locals.get t13 = some stdNonNullThinTy) (hf14 : func.locals.get t14 = some stdControlFlowUnitNonNullTy)
    (hf15 : func.locals.get t15 = some stdResultNonNullUnitTy) (hf16 : func.locals.get t16 = some stdOptionNonNullTy)
    (hf17 : func.locals.get t17 = some stdThinRawTy) (hf18 : func.locals.get t18 = some unitTy)
    (hf19 : func.locals.get t19 = some (.Int dst_int_ty)) (hf22 : func.locals.get t22 = some stdNonNullThinTy)
    (hf23 : func.locals.get t23 = some stdNonNullSliceTy) (hf24 : func.locals.get t24 = some stdNonNullThinTy)
    (hf25 : func.locals.get t25 = some u64Ty)
    (hbb0 : func.blocks.get b0 = some ⟨
      [.Validate (.Local (ln 1)) true, .Validate (.Local (ln 2)) true,
       .StorageLive t19, .StorageLive t3, .StorageLive t4,
       .Assign (.Local t4) (.AddrOf (.Local (ln 1)) (.Ref .Immutable stdLayoutPointee))],
      .Call (.Constant (.FnPointer sizeName) stdFnPtrTy) .Rust [.InPlace (.Local t4)] (.Local t3) (some wSize) uwSize, .Regular⟩)
    (hbbWSize : func.blocks.get wSize = some ⟨wSize_stmts, .Goto bLoopEnter, .Regular⟩)
    (hwSize : wSize_stmts = [] ∨ wSize_stmts = [.Validate (.Local t3) false])
    (hbbLoopEnter : func.blocks.get bLoopEnter = some ⟨[], .Goto bLoopHead, .Regular⟩)
    (hbbLoopHead : func.blocks.get bLoopHead = some ⟨[.StorageDead t4], .Switch (.Load (.Local t3)) szCases szFallback, .Regular⟩)
    (hbbNz : func.blocks.get bNz = some ⟨
      [.StorageLive t8, .Assign (.Local t8) (.Load (.Local t3)), .StorageLive t9, .StorageLive t10,
       .Assign (.Local t10) (.Load (.Local (ln 2)))],
      .Switch (.UnOp (.Cast (.Transmute (.Int u8IntTy))) (.Load (.Local t10))) zeroedCases zeroedFallback, .Regular⟩)
    (hbbAlloc : func.blocks.get bAlloc = some ⟨
      [.StorageLive t12, .Assign (.Local t12) (.Load (.Local (ln 1)))],
      .Call (.Constant (.FnPointer allocName) stdFnPtrTy) .Rust [.InPlace (.Local t12)] (.Local t9) (some wAlloc) uwAlloc, .Regular⟩)
    (hbbWAlloc : func.blocks.get wAlloc = some ⟨wAlloc_stmts, .Goto bAfterAlloc, .Regular⟩)
    (hwAlloc : wAlloc_stmts = [] ∨ wAlloc_stmts = [.Validate (.Local t9) false])
    (hbbAfterAlloc : func.blocks.get bAfterAlloc = some ⟨[.StorageDead t12], .Goto bJoinZeroed, .Regular⟩)
    (hbbJoinZeroed : func.blocks.get bJoinZeroed = some ⟨
      [.StorageDead t10, .StorageLive t13, .StorageLive t14, .StorageLive t15, .StorageLive t16, .StorageLive t17,
       .Assign (.Local t17) (.Load (.Local t9))],
      .Call (.Constant (.FnPointer nnNewName) stdFnPtrTy) .Rust [.InPlace (.Local t17)] (.Local t16) (some wNnNew) uwNnNew, .Regular⟩)
    (hbbWNnNew : func.blocks.get wNnNew = some ⟨wNnNew_stmts, .Goto bAfterNnNew, .Regular⟩)
    (hwNnNew : wNnNew_stmts = [] ∨ wNnNew_stmts = [.Validate (.Local t16) false])
    (hbbAfterNnNew : func.blocks.get bAfterNnNew = some ⟨
      [.StorageDead t17, .StorageLive t18, .Assign (.Local t18) (.Tuple [] unitTy)],
      .Call (.Constant (.FnPointer okOrName) stdFnPtrTy) .Rust [.InPlace (.Local t16), .InPlace (.Local t18)] (.Local t15) (some wOkOr) uwOkOr, .Regular⟩)
    (hbbWOkOr : func.blocks.get wOkOr = some ⟨wOkOr_stmts, .Goto bAfterOkOr, .Regular⟩)
    (hwOkOr : wOkOr_stmts = [] ∨ wOkOr_stmts = [.Validate (.Local t15) false])
    (hbbAfterOkOr : func.blocks.get bAfterOkOr = some ⟨
      [.StorageDead t18, .StorageDead t16],
      .Call (.Constant (.FnPointer resBranchName) stdFnPtrTy) .Rust [.InPlace (.Local t15)] (.Local t14) (some wBranch) uwBranch, .Regular⟩)
    (hbbWBranch : func.blocks.get wBranch = some ⟨wBranch_stmts, .Goto bAfterBranch, .Regular⟩)
    (hwBranch : wBranch_stmts = [] ∨ wBranch_stmts = [.Validate (.Local t14) false])
    (hbbAfterBranch : func.blocks.get bAfterBranch = some ⟨
      [.StorageDead t15, .Assign (.Local t19) (.UnOp (.Cast (.IntToInt dst_int_ty)) (.GetDiscriminant (.Local t14)))],
      .Switch (.Load (.Local t19)) cfCases cfFallback, .Regular⟩)
    (hbbCont : func.blocks.get bCont = some ⟨[], .Goto bJoinCf, .Regular⟩)
    (hbbJoinCf : func.blocks.get bJoinCf = some ⟨
      [.StorageLive t22, .Assign (.Local t22) (.Load (((PlaceExpr.Local t14).Downcast 0).Field 0)),
       .Assign (.Local t13) (.Load (.Local t22)), .StorageDead t22, .StorageDead t14,
       .StorageLive t23, .StorageLive t24, .Assign (.Local t24) (.Load (.Local t13)),
       .StorageLive t25, .Assign (.Local t25) (.Load (.Local t8))],
      .Call (.Constant (.FnPointer castSliceName) stdFnPtrTy) .Rust [.InPlace (.Local t24), .InPlace (.Local t25)] (.Local t23) (some wCast) uwCast, .Regular⟩)
    (hbbWCast : func.blocks.get wCast = some ⟨wCast_stmts, .Goto bAfterCast, .Regular⟩)
    (hwCast : wCast_stmts = [] ∨ wCast_stmts = [.Validate (.Local t23) false])
    (hbbAfterCast : func.blocks.get bAfterCast = some ⟨
      [.StorageDead t25, .StorageDead t24,
       .Assign (.Local (ln 0)) (.Variant 0 (.Tuple [.Load (.Local t23)] tup_res_ty) stdResultSliceNonNullAllocErrorTy),
       .StorageDead t23, .StorageDead t13, .StorageDead t9, .StorageDead t8],
      .Goto bLoopBodyEnd, .Regular⟩)
    (hbbLoopBodyEnd : func.blocks.get bLoopBodyEnd = some ⟨[.StorageDead t3], .Goto bAfterLoop, .Regular⟩)
    (hbbAfterLoop : func.blocks.get bAfterLoop = some ⟨bAfterLoop_stmts, .Return, .Regular⟩)
    (hbAfterLoop : bAfterLoop_stmts = [] ∨ bAfterLoop_stmts = [.StorageDead t19])
    (hsz_ptr : env.fn_ptrs.get sizeName = some sizePtr) (hsz_from : (env.fnFromPtr (.Ptr (sizePtr.widen none))).run = .ret (.ok sizeFn))
    (hsz_wf : Function.Wf T sizeFn env.prog) (hsz_vsz : sizeFn.localsValidSize T = true) (hsz_conv : CallingConvention.Rust = sizeFn.calling_convention)
    (hsz_ret : sizeFn.locals.get sizeFn.ret = some u64Ty) (hsz_args : ∃ a1, sizeFn.args = [a1] ∧ sizeFn.locals.get a1 = some stdLayoutRefTy)
    (halc_ptr : env.fn_ptrs.get allocName = some allocPtr) (halc_from : (env.fnFromPtr (.Ptr (allocPtr.widen none))).run = .ret (.ok allocFn))
    (halc_wf : Function.Wf T allocFn env.prog) (halc_vsz : allocFn.localsValidSize T = true) (halc_conv : CallingConvention.Rust = allocFn.calling_convention)
    (halc_ret : allocFn.locals.get allocFn.ret = some stdThinRawTy) (halc_args : ∃ a1, allocFn.args = [a1] ∧ allocFn.locals.get a1 = some stdLayoutTy)
    (hnn_ptr : env.fn_ptrs.get nnNewName = some nnNewPtr) (hnn_from : (env.fnFromPtr (.Ptr (nnNewPtr.widen none))).run = .ret (.ok nnNewFn))
    (hnn_wf : Function.Wf T nnNewFn env.prog) (hnn_vsz : nnNewFn.localsValidSize T = true) (hnn_conv : CallingConvention.Rust = nnNewFn.calling_convention)
    (hnn_ret : nnNewFn.locals.get nnNewFn.ret = some stdOptionNonNullTy) (hnn_args : ∃ a1, nnNewFn.args = [a1] ∧ nnNewFn.locals.get a1 = some stdThinRawTy)
    (hok_ptr : env.fn_ptrs.get okOrName = some okOrPtr) (hok_from : (env.fnFromPtr (.Ptr (okOrPtr.widen none))).run = .ret (.ok okOrFn))
    (hok_wf : Function.Wf T okOrFn env.prog) (hok_vsz : okOrFn.localsValidSize T = true) (hok_conv : CallingConvention.Rust = okOrFn.calling_convention)
    (hok_ret : okOrFn.locals.get okOrFn.ret = some stdResultNonNullUnitTy)
    (hok_args : ∃ a1 a2, okOrFn.args = [a1, a2] ∧ okOrFn.locals.get a1 = some stdOptionNonNullTy ∧ okOrFn.locals.get a2 = some unitTy)
    (hbr_ptr : env.fn_ptrs.get resBranchName = some resBranchPtr) (hbr_from : (env.fnFromPtr (.Ptr (resBranchPtr.widen none))).run = .ret (.ok resBranchFn))
    (hbr_wf : Function.Wf T resBranchFn env.prog) (hbr_vsz : resBranchFn.localsValidSize T = true) (hbr_conv : CallingConvention.Rust = resBranchFn.calling_convention)
    (hbr_ret : resBranchFn.locals.get resBranchFn.ret = some stdControlFlowUnitNonNullTy)
    (hbr_args : ∃ a1, resBranchFn.args = [a1] ∧ resBranchFn.locals.get a1 = some stdResultNonNullUnitTy)
    (hcs_ptr : env.fn_ptrs.get castSliceName = some castSlicePtr) (hcs_from : (env.fnFromPtr (.Ptr (castSlicePtr.widen none))).run = .ret (.ok castSliceFn))
    (hcs_wf : Function.Wf T castSliceFn env.prog) (hcs_vsz : castSliceFn.localsValidSize T = true) (hcs_conv : CallingConvention.Rust = castSliceFn.calling_convention)
    (hcs_ret : castSliceFn.locals.get castSliceFn.ret = some stdNonNullSliceTy)
    (hcs_args : ∃ a1 a2, castSliceFn.args = [a1, a2] ∧ castSliceFn.locals.get a1 = some stdNonNullThinTy ∧ castSliceFn.locals.get a2 = some u64Ty) :
    let raRawPost : MrValue → IProp GF := fun rv => iprop(∃ (aid : AllocId) (ptr : ThinPointer (BasicProvenance Unit)),
      ⌜rv = .Ptr (ptr.widen none) ∧ ptr.addr > 0 ∧ al.isAligned ptr.addr = true ∧
        SpecInt.inBounds (ptr.addr + sz.bytes) .Unsigned (Target.ptrSize T) = true ∧
        SpecInt.inBounds ptr.addr .Unsigned (Target.ptrSize T) = true ∧
        ptr.provenance = some (aid, ())⌝ ∗
      stackSlotTok T aid .Heap ptr.addr sz al ∗
      live_place_pts_uninit T env { ptr := ptr.widen none, aligned := true } (.own 1) elemTy)
    let okPost : MrValue → IProp GF := fun rv => iprop(∃ (aid : AllocId) (ptr : ThinPointer (BasicProvenance Unit)),
      ⌜rv = .Variant 0 (.Tuple [.Ptr (ptr.widen (some (.ElementCount sz.bytes)))]) ∧
        ptr.addr > 0 ∧ al.isAligned ptr.addr = true ∧
        SpecInt.inBounds (ptr.addr + sz.bytes) .Unsigned (Target.ptrSize T) = true ∧
        SpecInt.inBounds ptr.addr .Unsigned (Target.ptrSize T) = true ∧
        ptr.provenance = some (aid, ())⌝ ∗
      stackSlotTok T aid .Heap ptr.addr sz al ∗
      live_place_pts_uninit T env { ptr := ptr.widen none, aligned := true } (.own 1) elemTy)
    (∀ (p : ThinPointer (BasicProvenance Unit)) (dq : DFrac),
      live_fn_spec env TermPost sizeFn
        (fun args => iprop(⌜args = [(Value.Ptr (p.widen none), stdLayoutRefTy)] ∧
            0 < p.addr ∧ (⟨3⟩ : Align).isAligned p.addr = true ∧
            SpecInt.inBounds (p.addr + 16) .Unsigned (Target.ptrSize T) = true ∧ IsValidStdAlign d⌝ ∗
          live_place_pts T env { ptr := p.widen none, aligned := true } dq (stdLayoutVal sz.bytes d) stdLayoutTy ∗
          live_place_inbounds T { ptr := p.widen none, aligned := true } ⟨16⟩))
        (fun rv => iprop(⌜rv = .Int sz.bytes⌝ ∗
          live_place_pts T env { ptr := p.widen none, aligned := true } dq (stdLayoutVal sz.bytes d) stdLayoutTy ∗
          live_place_inbounds T { ptr := p.widen none, aligned := true } ⟨16⟩))) ∗
    live_fn_spec env TermPost allocFn (fun args => iprop(⌜args = [(stdLayoutVal sz.bytes d, stdLayoutTy)]⌝)) raRawPost ∗
    (∀ ptr : ThinPointer (BasicProvenance Unit),
      live_fn_spec env TermPost nnNewFn
        (fun args => iprop(⌜args = [(.Ptr (ptr.widen none), stdThinRawTy)] ∧
          SpecInt.inBounds ptr.addr .Unsigned (Target.ptrSize T) = true ∧ ptr.addr ≠ 0⌝))
        (fun rv => iprop(⌜rv = .Variant 1 (.Tuple [.Ptr (ptr.widen none)])⌝))) ∗
    (∀ ptr : ThinPointer (BasicProvenance Unit),
      live_fn_spec env TermPost okOrFn
        (fun args => iprop(⌜args = [(.Variant 1 (.Tuple [.Ptr (ptr.widen none)]), stdOptionNonNullTy), (.Tuple [], unitTy)] ∧
          SpecInt.inBounds ptr.addr .Unsigned (Target.ptrSize T) = true ∧ ptr.addr ≠ 0⌝))
        (fun rv => iprop(⌜rv = .Variant 0 (.Tuple [.Ptr (ptr.widen none)])⌝))) ∗
    (∀ ptr : ThinPointer (BasicProvenance Unit),
      live_fn_spec env TermPost resBranchFn
        (fun args => iprop(⌜args = [(.Variant 0 (.Tuple [.Ptr (ptr.widen none)]), stdResultNonNullUnitTy)] ∧
          SpecInt.inBounds ptr.addr .Unsigned (Target.ptrSize T) = true ∧ ptr.addr ≠ 0⌝))
        (fun rv => iprop(⌜rv = .Variant 0 (.Tuple [.Ptr (ptr.widen none)])⌝))) ∗
    (∀ (ptr : ThinPointer (BasicProvenance Unit)) (len : Int),
      live_fn_spec env TermPost castSliceFn
        (fun args => iprop(⌜args = [(.Ptr (ptr.widen none), stdNonNullThinTy), (.Int len, u64Ty)]⌝))
        (fun rv => iprop(⌜rv = .Ptr (ptr.widen (some (.ElementCount len)))⌝))) ⊢
      live_fn_spec env TermPost func
        (fun args => iprop(⌜args = [(stdLayoutVal sz.bytes d, stdLayoutTy), (.Bool false, .Bool)]⌝))
        okPost := by
  intro raRawPost okPost
  have hlay0 := stdResultSliceNonNullAllocErrorTy_layout? T
  have hlay1 : stdLayoutTy.layout? T = some (.Sized ⟨16⟩ ⟨3⟩) := rfl
  have hlay2 : Ty.Bool.layout? T = some (.Sized ⟨1⟩ ⟨0⟩) := rfl
  obtain ⟨sa_sz, hsz_args, hsz_a1⟩ := hsz_args
  obtain ⟨sa_alc, halc_args, halc_a1⟩ := halc_args
  obtain ⟨sa_nn, hnn_args, hnn_a1⟩ := hnn_args
  obtain ⟨sa_ok1, sa_ok2, hok_args, hok_a1, hok_a2⟩ := hok_args
  obtain ⟨sa_br, hbr_args, hbr_a1⟩ := hbr_args
  obtain ⟨sa_cs1, sa_cs2, hcs_args, hcs_a1, hcs_a2⟩ := hcs_args
  apply std_live_fn_spec_ctx_intro
  refine std_enter_fn_2 env TermPost func (ln 3) (ln 1) (ln 2) stdResultSliceNonNullAllocErrorTy stdLayoutTy .Bool _ _ _ _ _ _ _ _
    hargs (by rw [hret]; exact hf0) hf1 hf2 (by rw [hret]; decide) (by decide) (by decide)
    (by rw [hret]; decide) (by rw [hret]; decide) (by decide) hlay0 hlay1 hlay2 ?_
  intro tid callers caller_fr nb ub caller_ret_ptr up fr_locals ret_ptr p1 p2 id0 id1 id2 v1 v2 ty1 ty2
    fr hlive hprov0 hprov1 hprov2 _ _ hp1_pos hp1_al hp1_inb _ _ _
  iintro ⟨⟨⟨#Hsz_fn, #Halc_fn, #Hnn_fn, #Hok_fn, #Hbr_fn, #Hcs_fn⟩, %harg_eq⟩, Htok0, Hun0, Htok1, Hp1, Htok2, Hp2, Hdst, Hcont⟩
  injection harg_eq with hv1 hrest; injection hrest with hv2 _
  injection hv1 with hv1_eq hty1_eq; injection hv2 with hv2_eq hty2_eq
  subst hv1_eq; subst hty1_eq; subst hv2_eq; subst hty2_eq
  dsimp only [fr]; rw [hstart]; rw [hret] at hlive
  iapply (std_allocImplRuntime_part1 hwide hptrSize env TermPost func sizeFn allocFn sizeName allocName sizePtr allocPtr
    t3 t4 t8 t9 t10 t12 t19 b0 wSize bLoopEnter bLoopHead bNz bAlloc wAlloc bAfterAlloc bJoinZeroed wSize_stmts wAlloc_stmts uwSize uwAlloc
    szCases zeroedCases szFallback zeroedFallback dst_int_ty dsz dal elemTy sz al d
    hd hsz_tgt hzeroed_tgt hwf_fn
    (fun t ht => ht_ge t (by simp only [List.mem_cons, List.not_mem_nil, _root_.or_false] at ht ⊢; rcases ht with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp))
    ht_nodup
    hf1 hf2 hf3 hf4 hf8 hf9 hf10 hf12 hf19 hlay_d hbb0 hbbWSize hwSize hbbLoopEnter hbbLoopHead hbbNz hbbAlloc hbbWAlloc hwAlloc hbbAfterAlloc
    hsz_ptr hsz_from hsz_wf hsz_vsz hsz_conv hsz_ret sa_sz hsz_args hsz_a1
    halc_ptr halc_from halc_wf halc_vsz halc_conv halc_ret sa_alc halc_args halc_a1
    tid callers caller_fr nb ub caller_ret_ptr up fr_locals ret_ptr p1 p2 hlive hp1_pos hp1_al hp1_inb id1 hprov1
    iprop(stackSlotTok T id0 .Stack ret_ptr.addr ⟨16⟩ ⟨3⟩ ∗
      live_place_pts_uninit T env { ptr := ret_ptr.widen none, aligned := true } (.own 1) stdResultSliceNonNullAllocErrorTy ∗
      stackSlotTok T id2 .Stack p2.addr ⟨1⟩ ⟨0⟩ ∗
      live_place_pts_uninit T env { ptr := caller_ret_ptr.widen none, aligned := true } (.own 1) stdResultSliceNonNullAllocErrorTy ∗
      (∀ ret_val caller_th', ⌜({ stack := callers ++ [caller_fr], state := .Enabled, unwind_payloads := up } : Thread (BasicMem T)).jumpToBlock nb = .ret caller_th'⌝ -∗
        okPost ret_val -∗ live_place_pts T env { ptr := caller_ret_ptr.widen none, aligned := true } (.own 1) ret_val stdResultSliceNonNullAllocErrorTy -∗ threadWP env TermPost tid caller_th')))
  isplitr; { iexact Hsz_fn }; isplitr; { iexact Halc_fn }
  isplitl [Hp1]; { iexact Hp1 }; isplitl [Hp2]; { iexact Hp2 }; isplitl [Htok1]; { iexact Htok1 }
  isplitl [Htok0 Hun0 Htok2 Hdst Hcont]; { iframe Htok0 Hun0 Htok2 Hdst Hcont }
  iintro %pt19 %pt3 %pt8 %pt9 %pt10 %id19 %id3 %id8 %id9 %id10 %aid_h %ptr_h %locals1
  iintro ⟨%⟨hlive1, hprov19, hprov3, hprov8, hprov9, hprov10, hptr_pos, hptr_al, hinb_end, hinb_addr, hptr_prov⟩,
    Htok1, Hp1, Hp2, Htok_t19, Hun_t19, Htok_t3, Hp_t3, Htok_t8, Hp_t8, Htok_t9, Hp_t9, Htok_t10, Hpt10, Htok_heap, Hun_heap, Htok0, Hun0, Htok2, Hdst, Hcont⟩
  have hptr_nz : ptr_h.addr ≠ 0 := Int.ne_of_gt hptr_pos
  iapply (std_allocImplRuntime_part2 hwide hptrSize env TermPost func nnNewFn okOrFn resBranchFn nnNewName okOrName resBranchName
    nnNewPtr okOrPtr resBranchPtr t3 t8 t9 t10 t13 t14 t15 t16 t17 t18 t19
    bJoinZeroed wNnNew bAfterNnNew wOkOr bAfterOkOr wBranch bAfterBranch bCont bJoinCf wNnNew_stmts wOkOr_stmts wBranch_stmts uwNnNew uwOkOr uwBranch cfCases cfFallback dst_int_ty dsz dal
    hrep0 hcf_tgt hwf_fn
    (fun t ht => ht_ge t (by simp only [List.mem_cons, List.not_mem_nil, _root_.or_false] at ht ⊢; rcases ht with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp))
    ht_nodup
    hf9 hf10 hf13 hf14 hf15 hf16 hf17 hf18 hf19 hbbJoinZeroed hbbWNnNew hwNnNew hbbAfterNnNew hbbWOkOr hwOkOr hbbAfterOkOr hbbWBranch hwBranch hbbAfterBranch hbbCont
    hnn_ptr hnn_from hnn_wf hnn_vsz hnn_conv hnn_ret sa_nn hnn_args hnn_a1
    hok_ptr hok_from hok_wf hok_vsz hok_conv hok_ret sa_ok1 sa_ok2 hok_args hok_a1 hok_a2
    hbr_ptr hbr_from hbr_wf hbr_vsz hbr_conv hbr_ret sa_br hbr_args hbr_a1
    tid callers caller_fr nb ub caller_ret_ptr up locals1 ret_ptr p1 p2 pt19 pt3 pt8 pt9 pt10 ptr_h id19 id10 hprov10 hlive1 hinb_addr hptr_nz
    iprop(stackSlotTok T id0 .Stack ret_ptr.addr ⟨16⟩ ⟨3⟩ ∗
      live_place_pts_uninit T env { ptr := ret_ptr.widen none, aligned := true } (.own 1) stdResultSliceNonNullAllocErrorTy ∗
      stackSlotTok T id1 .Stack p1.addr ⟨16⟩ ⟨3⟩ ∗
      live_place_pts T env { ptr := p1.widen none, aligned := true } (.own 1) (stdLayoutVal sz.bytes d) stdLayoutTy ∗
      stackSlotTok T id2 .Stack p2.addr ⟨1⟩ ⟨0⟩ ∗
      live_place_pts T env { ptr := p2.widen none, aligned := true } (.own 1) (.Bool false) .Bool ∗
      live_place_pts_uninit T env { ptr := caller_ret_ptr.widen none, aligned := true } (.own 1) stdResultSliceNonNullAllocErrorTy ∗
      (∀ ret_val caller_th', ⌜({ stack := callers ++ [caller_fr], state := .Enabled, unwind_payloads := up } : Thread (BasicMem T)).jumpToBlock nb = .ret caller_th'⌝ -∗
        okPost ret_val -∗ live_place_pts T env { ptr := caller_ret_ptr.widen none, aligned := true } (.own 1) ret_val stdResultSliceNonNullAllocErrorTy -∗ threadWP env TermPost tid caller_th') ∗
      stackSlotTok T id9 .Stack pt9.addr (Target.ptrSize T) (Target.ptrAlign T) ∗
      stackSlotTok T id8 .Stack pt8.addr (Size.fromBytesConst 8) (min { log2 := (Size.fromBytesConst 8).bytes.toNat.log2 } (Target.intMaxAlign T)) ∗
      live_place_pts T env { ptr := pt8.widen none, aligned := true } (.own 1) (.Int sz.bytes) u64Ty ∗
      stackSlotTok T id3 .Stack pt3.addr (Size.fromBytesConst 8) (min { log2 := (Size.fromBytesConst 8).bytes.toNat.log2 } (Target.intMaxAlign T)) ∗
      live_place_pts T env { ptr := pt3.widen none, aligned := true } (.own 1) (.Int sz.bytes) u64Ty ∗
      stackSlotTok T aid_h .Heap ptr_h.addr sz al ∗
      live_place_pts_uninit T env { ptr := ptr_h.widen none, aligned := true } (.own 1) elemTy))
  isplitr; { iexact Hnn_fn }; isplitr; { iexact Hok_fn }; isplitr; { iexact Hbr_fn }
  isplitl [Htok_t19]; { iexact Htok_t19 }; isplitl [Hun_t19]; { iexact Hun_t19 }; isplitl [Hp_t9]; { iexact Hp_t9 }
  isplitl [Htok_t10]; { iexact Htok_t10 }; isplitl [Hpt10]; { iexact Hpt10 }
  isplitl [Htok0 Hun0 Htok1 Hp1 Htok2 Hp2 Hdst Hcont Htok_t9 Htok_t8 Hp_t8 Htok_t3 Hp_t3 Htok_heap Hun_heap]
  · iframe Htok0 Hun0 Htok1 Hp1 Htok2 Hp2 Hdst Hcont Htok_t9 Htok_t8 Hp_t8 Htok_t3 Hp_t3 Htok_heap Hun_heap
  iintro %pt14 %pt13 %id14 %id13 %locals2
  iintro ⟨%⟨hlive2, hprov14, hprov13, hpt14_pos, hpt14_al, hpt14_inb⟩, Htok_t14, Hp_t14, Htok_t13, Hun_t13, Hp_t9, Htok_t19, Hpt19,
    Htok0, Hun0, Htok1, Hp1, Htok2, Hp2, Hdst, Hcont, Htok_t9, Htok_t8, Hp_t8, Htok_t3, Hp_t3, Htok_heap, Hun_heap⟩
  iapply (std_allocImplRuntime_part3 hwide hptrSize hptrAlign env TermPost func castSliceFn castSliceName castSlicePtr
    t3 t8 t9 t13 t14 t19 t22 t23 t24 t25 bJoinCf wCast bAfterCast bLoopBodyEnd bAfterLoop wCast_stmts bAfterLoop_stmts uwCast
    dst_int_ty dsz dal tup_res_ty sz d hsz_pos hlay_d hwf_fn hret
    (fun t ht => ht_ge t (by simp only [List.mem_cons, List.not_mem_nil, _root_.or_false] at ht ⊢; rcases ht with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp))
    ht_nodup
    hf0 hf1 hf2 hf3 hf8 hf9 hf13 hf14 hf19 hf22 hf23 hf24 hf25 hbbJoinCf hbbWCast hwCast hbbAfterCast hbbLoopBodyEnd hbbAfterLoop hbAfterLoop
    hcs_ptr hcs_from hcs_wf hcs_vsz hcs_conv hcs_ret sa_cs1 sa_cs2 hcs_args hcs_a1 hcs_a2
    tid callers caller_fr nb ub caller_ret_ptr up locals2 ret_ptr p1 p2 pt14 pt13 pt9 pt8 pt3 pt19 ptr_h
    id0 id1 id2 id14 id13 id9 id8 id3 id19 hlive2 hprov0 hprov1 hprov2 hprov14 hprov13 hprov9 hprov8 hprov3 hprov19
    hpt14_pos hpt14_al hpt14_inb hptr_pos hinb_end hinb_addr hptr_nz okPost iprop(stackSlotTok T aid_h .Heap ptr_h.addr sz al ∗
      live_place_pts_uninit T env { ptr := ptr_h.widen none, aligned := true } (.own 1) elemTy))
  isplitr; { iexact Hcs_fn }
  isplitl [Htok0]; { iexact Htok0 }; isplitl [Hun0]; { iexact Hun0 }
  isplitl [Htok1]; { iexact Htok1 }; isplitl [Hp1]; { iexact Hp1 }
  isplitl [Htok2]; { iexact Htok2 }; isplitl [Hp2]; { iexact Hp2 }
  isplitl [Hdst]; { iexact Hdst }; isplitl [Hcont]; { iexact Hcont }
  isplitl [Htok_t14]; { iexact Htok_t14 }; isplitl [Hp_t14]; { iexact Hp_t14 }
  isplitl [Htok_t13]; { iexact Htok_t13 }; isplitl [Hun_t13]; { iexact Hun_t13 }
  isplitl [Htok_t9]; { iexact Htok_t9 }; isplitl [Hp_t9]; { iexact Hp_t9 }
  isplitl [Htok_t8]; { iexact Htok_t8 }; isplitl [Hp_t8]; { iexact Hp_t8 }
  isplitl [Htok_t3]; { iexact Htok_t3 }; isplitl [Hp_t3]; { iexact Hp_t3 }
  isplitl [Htok_t19]; { iexact Htok_t19 }; isplitl [Hpt19]; { iexact Hpt19 }
  isplitl [Htok_heap Hun_heap]; { iframe Htok_heap Hun_heap }
  iintro ⟨Hth, Huh⟩
  iexists aid_h, ptr_h
  isplitr; · ipureintro; exact ⟨rfl, hptr_pos, hptr_al, hinb_end, hinb_addr, hptr_prov⟩
  iframe Hth Huh

private theorem std_live_wp_call_3_constBool_ptr1 {T : Type} [Target T] {hlc : HasLC} {GF : BundledGFunctors}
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
    (D1 P_pre : IProp GF) (Pre : SpecList (MrValue × Ty) → IProp GF) (Post : MrValue → IProp GF)
    (hbb : caller_fr.func.blocks.get caller_fr.next_block = some blk)
    (hlen : (caller_fr.next_stmt == blk.statements.len) = true)
    (hterm : blk.terminator = .Call (.Constant (.FnPointer fnName) fnPtrTy) conv
      [.InPlace (.Local arg1Loc), .InPlace (.Local arg2Loc), .ByValue (.Constant (.Bool b3) .Bool)] (.Local retLoc) (some nb) ub)
    (hfty_1 : caller_fr.func.locals.get arg1Loc = some arg1_ty) (hget_1 : caller_fr.locals.get arg1Loc = some arg1Ptr)
    (hwf_1 : arg1_ty.Wf T env.prog)
    (hd1 : D1 ⊢ WPi embedLangStep tid (ExceptT.run (env.checkValueDerefLang arg1Val arg1_ty)) @>
      langH T (threadWP env TermPost) NoErrPost; ⊤{{ _u, D1 }})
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
    (hcal_3 : callee.locals.get arg3Cal = some cal_arg3_ty) (hcompat_3 : checkAbiCompatibility .Bool cal_arg3_ty = .ret true)
    (hpack : P_pre ∗ D1 ⊢ Pre [(arg1Val, arg1_ty), (arg2Val, arg2_ty), (.Bool b3, .Bool)]) :
    ▷ (live_place_pts_uninit T env { ptr := retPtr.widen none, aligned := true } (.own 1) ret_ty ∗
        live_place_pts T env { ptr := arg1Ptr.widen none, aligned := true } (.own 1) arg1Val arg1_ty ∗ D1 ∗
        live_place_pts T env { ptr := arg2Ptr.widen none, aligned := true } (.own 1) arg2Val arg2_ty ∗
        P_pre ∗ live_fn_spec env TermPost callee Pre Post ∗
        (∀ ret_val, Post ret_val -∗ val_valid T env ret_val ret_ty -∗
          live_place_pts T env { ptr := retPtr.widen none, aligned := true } (.own 1) ret_val ret_ty -∗
          live_place_pts_uninit T env { ptr := arg1Ptr.widen none, aligned := true } (.own 1) arg1_ty -∗
          live_place_pts_uninit T env { ptr := arg2Ptr.widen none, aligned := true } (.own 1) arg2_ty -∗
          cfg_region_wp env TermPost tid exits
            { stack := callers ++ [caller_fr.jumpToBlock nb], state := .Enabled, unwind_payloads := up })) ⊢
      cfg_region_wp env TermPost tid exits { stack := callers ++ [caller_fr], state := .Enabled, unwind_payloads := up } := by
  iintro ⟨Hret, Ha1, HD1, Ha2, HP, Hfn, Hk⟩
  let Q : IProp GF :=
    iprop(live_place_pts_uninit T env { ptr := arg1Ptr.widen none, aligned := true } (.own 1) arg1_ty ∗
      live_place_pts_uninit T env { ptr := arg2Ptr.widen none, aligned := true } (.own 1) arg2_ty)
  iapply (live_wp_call_frame hwide env TermPost tid exits callers caller_fr up blk fnName fnPtrTy conv
    [.InPlace (.Local arg1Loc), .InPlace (.Local arg2Loc), .ByValue (.Constant (.Bool b3) .Bool)]
    retLoc nb ub callee fnPtr retPtr ret_ty ret_ty Pre Post
    hbb hlen hterm hfty_ret hget_ret hfn_ptr hfn_from hwf_fn hvsz hconv hcal_ret rfl hret_compat
    iprop(live_place_pts T env { ptr := arg1Ptr.widen none, aligned := true } (.own 1) arg1Val arg1_ty ∗ D1 ∗
      live_place_pts T env { ptr := arg2Ptr.widen none, aligned := true } (.own 1) arg2Val arg2_ty ∗ P_pre)
    Q [(arg1Val, arg1_ty), (arg2Val, arg2_ty), (.Bool b3, .Bool)] ?_ (by rw [hargs]; rfl) ?_)
  · iintro ⟨Ha1, HD1, Ha2, Hp⟩
    iapply (evalArgsWP_inPlace_local_ptr env TermPost tid arg1Loc _ callers caller_fr up arg1_ty arg1Ptr arg1Val D1 hfty_1 hget_1 hwf_1 hd1)
    isplitl [Ha1]; · iexact Ha1
    isplitl [HD1]; · iexact HD1
    iintro Hu1 #Hv1 HD1'
    iapply (evalArgsWP_inPlace_local_noSafePtrs env TermPost tid arg2Loc _ callers caller_fr up arg2_ty arg2Ptr arg2Val hfty_2 hget_2 hwf_2 hno_2)
    isplitl [Ha2]; · iexact Ha2
    iintro Hu2 #Hv2
    iapply (evalArgsWP_byValue_const_bool env TermPost tid b3 []
      { stack := callers ++ [caller_fr], state := .Enabled, unwind_payloads := up })
    dsimp only [evalArgsWP, listSep]
    isplitr; · ipureintro; exact ⟨rfl, rfl⟩
    isplitr; · { isplitr; { iexact Hv1 }; isplitr; { iexact Hv2 }; iclear Hv1 Hv2; isplitr; { unfold val_valid; dsimp only; iempintro }; iempintro }
    isplitl [Hp HD1']
    · iapply hpack; iframe Hp HD1'
    dsimp only [Q]; iframe Hu1 Hu2
  · intro loc cval cty hc; rw [hargs] at hc; simp at hc; rcases hc with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
    · exact ⟨cal_arg1_ty, hcal_1, hcompat_1, hwf_1⟩
    · exact ⟨cal_arg2_ty, hcal_2, hcompat_2, hwf_2⟩
    · exact ⟨cal_arg3_ty, hcal_3, hcompat_3, hwf_b⟩
  · inext; isplitl [Hret]; · iexact Hret
    isplitl [Ha1 HD1 Ha2 HP]; · iframe Ha1 HD1 Ha2 HP
    isplitl [Hfn]; · iexact Hfn
    iintro %rv ⟨Hu1, Hu2⟩ Hp Hr
    icases live_place_pts_extract_val_valid env _ _ rv ret_ty $$ Hr with ⟨Hr, #Hv⟩
    iapply Hk $$ Hp Hv Hr Hu1 Hu2

/-- `Global::alloc_impl` packing `(Layout, bool)` and forwarding to `alloc_impl_runtime`. -/
theorem std_live_fn_spec_allocImpl {T : Type} [Target T] (hwide : Target.WidePtrWf T)
    (hptrSize : Target.ptrSize T = Size.fromBytesConst 8)
    {hlc : HasLC} {GF : BundledGFunctors} [InvGS_gen hlc GF] [BasicMemGS T GF] [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF]
    (env : GlobalEnv (BasicMem T)) (TermPost : TerminationInfo → IProp GF)
    (func rtFn : Function) (rtName : FnName) (rtPtr : ThinPointer (BasicProvenance Unit))
    (t4 t5 t6 : LocalName) (b0 w1 b1 : BbName) (w1_stmts : List Statement) (uw1 : Option BbName)
    (off0 off1 : Offset) (tupHead : TupleHeadLayout)
    (p_g : Pointer (BasicProvenance Unit)) (dq_g : DFrac)
    (elemTy : Ty) (sz : Size) (al : Align) (d : Int) (_hd : IsValidStdAlign d)
    (hfit0 : off0.raw ≤ tupHead.headSizeAndAlign.1.raw) (hfit1 : off1.raw ≤ tupHead.headSizeAndAlign.1.raw)
    (hsz_bound0 : off0.bytes + 16 ≤ tupHead.headSizeAndAlign.1.bytes) (hsz_bound1 : off1.bytes + 1 ≤ tupHead.headSizeAndAlign.1.bytes)
    (hoff0_nonneg : 0 ≤ off0.bytes) (hoff1_nonneg : 0 ≤ off1.bytes)
    (hinb_off0 : SpecInt.inBounds off0.bytes .Signed (Target.ptrSize T) = true)
    (hinb_off1 : SpecInt.inBounds off1.bytes .Signed (Target.ptrSize T) = true)
    (hoff0_al : (⟨3⟩ : Align).isAligned off0.bytes = true) (hoff1_al : (⟨0⟩ : Align).isAligned off1.bytes = true)
    (hle_al0 : (3 : Nat) ≤ tupHead.headSizeAndAlign.2.log2) (hle_al1 : (0 : Nat) ≤ tupHead.headSizeAndAlign.2.log2)
    (hwf_fn : Function.Wf T func env.prog) (hstart : func.start = b0) (hargs : func.args = [ln 1, ln 2, ln 3]) (hret : func.ret = ln 0)
    (ht_ge : ∀ t ∈ [t4, t5, t6], compare (ln 4) t ≠ .gt)
    (ht_nodup : [ln 0, ln 1, ln 2, ln 3, t4, t5, t6].Nodup)
    (hf0 : func.locals.get (ln 0) = some stdResultSliceNonNullAllocErrorTy)
    (hf1 : func.locals.get (ln 1) = some stdGlobalRefTy) (hf2 : func.locals.get (ln 2) = some stdLayoutTy) (hf3 : func.locals.get (ln 3) = some .Bool)
    (hf4 : func.locals.get t4 = some (.Tuple [(off0, stdLayoutTy), (off1, .Bool)] tupHead none))
    (hf5 : func.locals.get t5 = some stdLayoutTy) (hf6 : func.locals.get t6 = some .Bool)
    (hbb0 : func.blocks.get b0 = some ⟨
      [.Validate (.Local (ln 1)) true, .Validate (.Local (ln 2)) true, .Validate (.Local (ln 3)) true,
       .StorageLive t4, .StorageLive t5, .Assign (.Local t5) (.Load (.Local (ln 2))),
       .StorageLive t6, .Assign (.Local t6) (.Load (.Local (ln 3))),
       .Assign (.Local t4) (.Tuple [.Load (.Local t5), .Load (.Local t6)] (.Tuple [(off0, stdLayoutTy), (off1, .Bool)] tupHead none)),
       .StorageDead t6, .StorageDead t5],
      .Call (.Constant (.FnPointer rtName) stdFnPtrTy) .Rust [.InPlace ((PlaceExpr.Local t4).Field 0), .InPlace ((PlaceExpr.Local t4).Field 1)]
        (.Local (ln 0)) (some w1) uw1, .Regular⟩)
    (hbbw1 : func.blocks.get w1 = some ⟨w1_stmts, .Goto b1, .Regular⟩)
    (hw1 : w1_stmts = [] ∨ w1_stmts = [.Validate (.Local (ln 0)) false])
    (hbb1 : func.blocks.get b1 = some ⟨[.StorageDead t4], .Return, .Regular⟩)
    (hrt_ptr : env.fn_ptrs.get rtName = some rtPtr) (hrt_from : (env.fnFromPtr (.Ptr (rtPtr.widen none))).run = .ret (.ok rtFn))
    (hrt_wf : Function.Wf T rtFn env.prog) (hrt_vsz : rtFn.localsValidSize T = true) (hrt_conv : CallingConvention.Rust = rtFn.calling_convention)
    (hrt_ret : rtFn.locals.get rtFn.ret = some stdResultSliceNonNullAllocErrorTy)
    (hrt_args : ∃ a1 a2, rtFn.args = [a1, a2] ∧ rtFn.locals.get a1 = some stdLayoutTy ∧ rtFn.locals.get a2 = some .Bool) :
    let okPost : MrValue → IProp GF := fun rv => iprop(∃ (aid : AllocId) (ptr : ThinPointer (BasicProvenance Unit)),
      ⌜rv = .Variant 0 (.Tuple [.Ptr (ptr.widen (some (.ElementCount sz.bytes)))]) ∧
        ptr.addr > 0 ∧ al.isAligned ptr.addr = true ∧
        SpecInt.inBounds (ptr.addr + sz.bytes) .Unsigned (Target.ptrSize T) = true ∧
        SpecInt.inBounds ptr.addr .Unsigned (Target.ptrSize T) = true ∧
        ptr.provenance = some (aid, ())⌝ ∗
      stackSlotTok T aid .Heap ptr.addr sz al ∗
      live_place_pts_uninit T env { ptr := ptr.widen none, aligned := true } (.own 1) elemTy)
    live_fn_spec env TermPost rtFn
      (fun args => iprop(⌜args = [(stdLayoutVal sz.bytes d, stdLayoutTy), (.Bool false, .Bool)]⌝)) okPost ⊢
      live_fn_spec env TermPost func
        (fun args => iprop(⌜args = [(.Ptr p_g, stdGlobalRefTy), (stdLayoutVal sz.bytes d, stdLayoutTy), (.Bool false, .Bool)] ∧
            p_g.metadata = none⌝ ∗
          live_place_pts T env { ptr := p_g, aligned := true } dq_g (.Tuple []) unitTy ∗
          live_place_inbounds T { ptr := p_g, aligned := true } ⟨0⟩))
        (fun rv => iprop(okPost rv ∗
          live_place_pts T env { ptr := p_g, aligned := true } dq_g (.Tuple []) unitTy ∗
          live_place_inbounds T { ptr := p_g, aligned := true } ⟨0⟩)) := by
  intro okPost
  let tupTy : Ty := .Tuple [(off0, stdLayoutTy), (off1, .Bool)] tupHead none
  have ht4_ge := ht_ge t4 (by simp); have ht5_ge := ht_ge t5 (by simp); have ht6_ge := ht_ge t6 (by simp)
  have hne04 := std_nodup_get_ne ht_nodup 0 4
  have hne14 := std_nodup_get_ne ht_nodup 1 4
  have hne24 := std_nodup_get_ne ht_nodup 2 4
  have hne34 := std_nodup_get_ne ht_nodup 3 4
  have hne05 := std_nodup_get_ne ht_nodup 0 5
  have hne15 := std_nodup_get_ne ht_nodup 1 5
  have hne25 := std_nodup_get_ne ht_nodup 2 5
  have hne35 := std_nodup_get_ne ht_nodup 3 5
  have hne45 := std_nodup_get_ne ht_nodup 4 5
  have hne06 := std_nodup_get_ne ht_nodup 0 6
  have hne16 := std_nodup_get_ne ht_nodup 1 6
  have hne26 := std_nodup_get_ne ht_nodup 2 6
  have hne36 := std_nodup_get_ne ht_nodup 3 6
  have hne46 := std_nodup_get_ne ht_nodup 4 6
  have hne56 := std_nodup_get_ne ht_nodup 5 6
  have hwf0 : stdResultSliceNonNullAllocErrorTy.Wf T env.prog := (Function.wf_locals_get hwf_fn hf0).1
  have hwf1 : stdGlobalRefTy.Wf T env.prog := (Function.wf_locals_get hwf_fn hf1).1
  have hwf2 : stdLayoutTy.Wf T env.prog := (Function.wf_locals_get hwf_fn hf2).1
  have hwf3 : Ty.Bool.Wf T env.prog := (Function.wf_locals_get hwf_fn hf3).1
  have hwf4 : tupTy.Wf T env.prog := (Function.wf_locals_get hwf_fn hf4).1
  have hno0 := stdResultSliceNonNullAllocErrorTy_hasNoSafePtrs
  have hno3 : Ty.Bool.hasNoSafePtrs = true := by simp [Ty.hasNoSafePtrs]
  have hlay0 := stdResultSliceNonNullAllocErrorTy_layout? T
  have hlay1 : stdGlobalRefTy.layout? T = some (.Sized (Target.ptrSize T) (Target.ptrAlign T)) := rfl
  have hlay2 : stdLayoutTy.layout? T = some (.Sized ⟨16⟩ ⟨3⟩) := rfl
  have hlay3 : Ty.Bool.layout? T = some (.Sized ⟨1⟩ ⟨0⟩) := rfl
  have hlay4 : tupTy.layout? T = some (.Sized tupHead.headSizeAndAlign.1 tupHead.headSizeAndAlign.2) := rfl
  have hlay_u : unitTy.layout? T = some (.Sized ⟨0⟩ ⟨0⟩) := rfl
  have hsz_lay := ty_wf_layout_sized_validSize T env.prog stdLayoutTy ⟨16⟩ ⟨3⟩ hwf2 hlay2
  have hsz_b := ty_wf_layout_sized_validSize T env.prog .Bool ⟨1⟩ ⟨0⟩ hwf3 hlay3
  have hsz_tup := ty_wf_layout_sized_validSize T env.prog tupTy _ _ hwf4 hlay4
  obtain ⟨sa1, sa2, hrt_args, hrt_a1, hrt_a2⟩ := hrt_args
  apply std_live_fn_spec_ctx_intro
  refine std_enter_fn_3 env TermPost func (ln 4) (ln 1) (ln 2) (ln 3)
    stdResultSliceNonNullAllocErrorTy stdGlobalRefTy stdLayoutTy .Bool _ _ _ _ _ _ _ _ _ _
    hargs (by rw [hret]; exact hf0) hf1 hf2 hf3
    (by rw [hret]; decide) (by decide) (by decide) (by decide) (by rw [hret]; decide) (by rw [hret]; decide) (by rw [hret]; decide) (by decide) (by decide) (by decide)
    hlay0 hlay1 hlay2 hlay3 ?_
  intro tid callers caller_fr nb ub caller_ret_ptr up fr_locals ret_ptr p1 p2 p3 id0 id1 id2 id3 v1 v2 v3 ty1 ty2 ty3
    fr hlive hprov0 hprov1 hprov2 hprov3 _ _ _ _ _ _ _ _ _ _ _ _
  iintro ⟨⟨#Hrt, ⟨⟨%harg_eq', %hmeta⟩, Hg_in, #Hg_inb⟩⟩, Htok0, Hun0, Htok1, Hp1, Htok2, Hp2, Htok3, Hp3, Hdst, Hcont⟩
  have harg_eq := harg_eq'
  injection harg_eq with hv1 hr1; injection hr1 with hv2 hr2; injection hr2 with hv3 _
  injection hv1 with hv1_eq hty1_eq; injection hv2 with hv2_eq hty2_eq; injection hv3 with hv3_eq hty3_eq
  subst hv1_eq; subst hty1_eq; subst hv2_eq; subst hty2_eq; subst hv3_eq; subst hty3_eq
  dsimp only [fr]; rw [hstart]; rw [hret] at hlive
  have hrl0 : func.locals.get func.ret = some stdResultSliceNonNullAllocErrorTy := by rw [hret]; exact hf0
  iapply (live_wp_validate_local_ref_sized hwide (p := { ptr := p_g, aligned := true }) (pointee := unitPointee) (pointee_ty := unitTy) (size := ⟨0⟩) (al := ⟨0⟩))
  { exact hbb0 }; { rfl }; { rfl }; { exact hf1 }; { exact hlive.get (by live_mem) }; { exact hwf1 }
  { rfl }; { simp [unitPointee, hmeta]; rfl }; { exact hlay_u }
  inext; isplitl [Hp1]; { iexact Hp1 }; isplitl [Hg_in]; { iexact Hg_in }; isplitl []; { iexact Hg_inb }
  iintro Hp1 Hg_in _
  std_val_hb hwide hlive hwf2 Hp2 stdLayoutTy_hasNoSafePtrs at hbb0, hf2
  std_val_hb hwide hlive hwf3 Hp3 hno3 at hbb0, hf3
  iapply (live_wp_storageLive_fresh (loc := t4))
  { exact hbb0 }; { rfl }; { rfl }; { exact hf4 }; { exact hlay4 }
  { exact hlive.get_none (by repeat first | exact std_hasLocal_nil _ | apply std_hasLocal_cons_ne (by assumption)) }
  { exact hsz_tup }
  inext; iintro %id4 %addr4 %⟨hpt4_pos, hpt4_al, hpt4_inb⟩ Htok_t4 Hun_t4
  let pt4 : ThinPointer (BasicProvenance Unit) := { addr := addr4, provenance := some (id4, ()) }
  have hprov4 : pt4.provenance = some (id4, ()) := rfl
  have hlive := (hlive.insert_fresh (loc := t4) pt4 (by assumption)
    (by repeat first | exact std_hasLocal_nil _ | apply std_hasLocal_cons_ne (by assumption))).2
  try dsimp only
  std_sl_hl hlive pt5 id5 hprov5 Htok_t5 Hun_t5 at t5 with hbb0, hf5, hsz_lay
  std_load_un_hb hwide hlive Hun_t5 Hp2 Hpt5 with hbb0, hf5, hf2, hwf2, stdLayoutTy_hasNoSafePtrs
  std_sl_hl hlive pt6 id6 hprov6 Htok_t6 Hun_t6 at t6 with hbb0, hf6, hsz_b
  std_load_un_hb hwide hlive Hun_t6 Hp3 Hpt6 with hbb0, hf6, hf3, hwf3, hno3
  iapply (std_live_wp_assign_tuple2_uninit hwide (v1 := stdLayoutVal sz.bytes d) (v2 := .Bool false))
  { exact hbb0 }; { rfl }; { rfl }; { exact hf4 }; { exact hlive.get (by live_mem) }
  { exact hf5 }; { exact hlive.get (by live_mem) }; { exact hf6 }; { exact hlive.get (by live_mem) }
  { exact hwf4 }; { exact hwf2 }; { exact hwf3 }; { exact stdLayoutTy_hasNoSafePtrs }; { exact hno3 }
  { iintro ⟨#Hv1, #Hv2⟩
    conv => rhs; rw [val_valid.eq_def]; dsimp only
    unfold tuple_fields_valid; unfold tuple_fields_valid; unfold tuple_fields_valid
    isplitr; { ipureintro; rfl }
    isplitr; { iexact Hv1 }; isplitr; { iexact Hv2 }; iempintro }
  inext; isplitl [Hun_t4]; { iexact Hun_t4 }; isplitl [Hpt5]; { iexact Hpt5 }; isplitl [Hpt6]; { iexact Hpt6 }
  iintro Hpt4 Hpt5 Hpt6
  std_sd_hb hlive Htok_t6 Hpt6 at t6 with hbb0, hf6
  std_sd_hb hlive Htok_t5 Hpt5 at t5 with hbb0, hf5
  have hpt4_pos' : 0 < addr4 := hpt4_pos
  have hpt4_inb' : SpecInt.inBounds (addr4 + tupHead.headSizeAndAlign.1.bytes) .Unsigned (Size.fromBytesConst 8) = true := by
    simpa [hptrSize] using hpt4_inb
  have hinb_addr0 : SpecInt.inBounds (pt4.addr + off0.bytes) .Unsigned (Target.ptrSize T) = true := by
    dsimp only [pt4]; rw [hptrSize]; exact std_inBounds_u64_of_le (addr4 + off0.bytes) (addr4 + tupHead.headSizeAndAlign.1.bytes)
      (by omega) (by omega) hpt4_inb'
  have hinb_addr1 : SpecInt.inBounds (pt4.addr + off1.bytes) .Unsigned (Target.ptrSize T) = true := by
    dsimp only [pt4]; rw [hptrSize]; exact std_inBounds_u64_of_le (addr4 + off1.bytes) (addr4 + tupHead.headSizeAndAlign.1.bytes)
      (by omega) (by omega) hpt4_inb'
  have haligned4 : ∀ f ∈ [(off0, stdLayoutTy), (off1, Ty.Bool)], ∀ fsz fal, f.2.layout? T = some (.Sized fsz fal) →
      fal.isAligned (pt4.addr + f.1.bytes) = true := by
    intro f hf fsz fal hlayf
    simp only [List.mem_cons, List.not_mem_nil, _root_.or_false] at hf
    rcases hf with rfl | rfl
    · rw [hlay2] at hlayf; cases hlayf
      exact std_align_isAligned_add tupHead.headSizeAndAlign.2 ⟨3⟩ pt4.addr off0.bytes hpt4_al hle_al0 hoff0_al
    · rw [hlay3] at hlayf; cases hlayf
      exact std_align_isAligned_add tupHead.headSizeAndAlign.2 ⟨0⟩ pt4.addr off1.bytes hpt4_al hle_al1 hoff1_al
  icases stackSlotTok_to_live_place_inbounds id4 .Stack pt4.addr tupHead.headSizeAndAlign.1 tupHead.headSizeAndAlign.2 $$ Htok_t4 with
    ⟨Htok_t4, #Hinb4_raw⟩
  have hpt4_eq : ({ addr := pt4.addr, provenance := some (id4, ()) } : ThinPointer (BasicProvenance Unit)) = pt4 := rfl
  have hinb4_cast :
      live_place_inbounds (GF := GF) T { ptr := ({ addr := pt4.addr, provenance := some (id4, ()) } : ThinPointer (BasicProvenance Unit)).widen none, aligned := true } tupHead.headSizeAndAlign.1 ⊢
      live_place_inbounds (GF := GF) T { ptr := pt4.widen none, aligned := true } tupHead.headSizeAndAlign.1 := by rw [← hpt4_eq]
  ihave #Hinb4 := hinb4_cast $$ Hinb4_raw
  iapply (std_live_wp_call_2_tupleFields hwide
    (Pre := fun args => iprop(⌜args = [(stdLayoutVal sz.bytes d, stdLayoutTy), (.Bool false, .Bool)]⌝))
    (Post := okPost))
  { exact hbb0 }; { rfl }; { rfl }; { exact hf4 }; { exact hlive.get (by live_mem) }
  { exact hwf4 }; { exact hwf2 }; { exact stdLayoutTy_hasNoSafePtrs }; { exact hwf3 }; { exact hno3 }
  { exact hlay2 }; { exact hlay3 }; { decide }; { exact hfit0 }; { exact hfit1 }
  { exact hinb_off0 }; { exact hinb_off1 }; { exact hinb_addr0 }; { exact hinb_addr1 }; { exact haligned4 }
  { exact hf0 }; { exact hlive.get (by live_mem) }; { exact hrt_ptr }; { exact hrt_from }; { exact hrt_wf }; { exact hrt_vsz }
  { exact hrt_conv }; { exact hrt_ret }; { exact std_abi_self_resultSliceNonNullAllocError }; { exact hrt_args }
  { exact hrt_a1 }; { exact std_abi_self_layout }; { exact hrt_a2 }; { exact std_abi_self_bool }
  inext; isplitl [Hun0]; { iexact Hun0 }; isplitl [Hpt4]; { iexact Hpt4 }
  isplitl []; { iexact Hinb4 }
  isplitr; { ipureintro; rfl }; isplitr; { iexact Hrt }
  iintro %rv0 Hpk #Hv0 Hp0 Hun_t4
  dsimp only [StackFrame.jumpToBlock]
  std_opt_val_goto hwide hlive hwf0 Hp0 hno0 at hbbw1, hf0, hw1
  std_sd_un_hb hlive Htok_t4 Hun_t4 at t4 with hbb1, hf4
  iapply (std_return_fn_3 hwide (callers := callers) (caller_fr := caller_fr)
    (bound := ln 4) (r := ln 0) (a1 := ln 1) (a2 := ln 2) (a3 := ln 3)
    (ret_ty := stdResultSliceNonNullAllocErrorTy) (ty1 := stdGlobalRefTy) (ty2 := stdLayoutTy) (ty3 := .Bool)
    (ret_val := rv0) (v1 := .Ptr p_g) (v2 := stdLayoutVal sz.bytes d) (v3 := .Bool false)
    (ret_id := id0) (id1 := id1) (id2 := id2) (id3 := id3)
    (ret_sz := ⟨16⟩) (sz1 := Target.ptrSize T) (sz2 := ⟨16⟩) (sz3 := ⟨1⟩)
    (ret_al := ⟨3⟩) (al1 := Target.ptrAlign T) (al2 := ⟨3⟩) (al3 := ⟨0⟩)
    (Post := fun rv => iprop(okPost rv ∗
      live_place_pts T env { ptr := p_g, aligned := true } dq_g (.Tuple []) unitTy ∗
      live_place_inbounds T { ptr := p_g, aligned := true } ⟨0⟩)))
  { rfl }; { exact hbb1 }; { rfl }; { rfl }; { exact hret }
  { decide }; { decide }; { decide }
  { exact hlive }; { exact hf0 }; { exact hf1 }; { exact hf2 }; { exact hf3 }
  { exact hprov0 }; { exact hprov1 }; { exact hprov2 }; { exact hprov3 }
  { exact hlay0 }; { exact hlay1 }; { exact hlay2 }; { exact hlay3 }; { exact hwf0 }; { exact hno0 }
  isplitl [Htok0]; { iexact Htok0 }; isplitl [Hp0]; { iexact Hp0 }
  isplitl [Htok1]; { iexact Htok1 }; isplitl [Hp1]; { iexact Hp1 }
  isplitl [Htok2]; { iexact Htok2 }; isplitl [Hp2]; { iexact Hp2 }
  isplitl [Htok3]; { iexact Htok3 }; isplitl [Hp3]; { iexact Hp3 }
  isplitl [Hdst]; { iexact Hdst }; isplitl [Hcont]; { iexact Hcont }
  iframe Hpk Hg_in Hg_inb

/-- `Global::allocate` reborrowing `&(*1)` (`&Global`) and calling `alloc_impl` with `zeroed = false`. -/
theorem std_live_fn_spec_globalAllocate {T : Type} [Target T] (hwide : Target.WidePtrWf T)
    {hlc : HasLC} {GF : BundledGFunctors} [InvGS_gen hlc GF] [BasicMemGS T GF] [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF]
    (env : GlobalEnv (BasicMem T)) (TermPost : TerminationInfo → IProp GF)
    (func implFn : Function) (implName : FnName) (implPtr : ThinPointer (BasicProvenance Unit))
    (t3 t4 : LocalName) (b0 w1 b1 : BbName) (w1_stmts : List Statement) (uw1 : Option BbName)
    (p_g : Pointer (BasicProvenance Unit)) (dq_g : DFrac)
    (elemTy : Ty) (sz : Size) (al : Align) (d : Int)
    (hwf_fn : Function.Wf T func env.prog) (hstart : func.start = b0) (hargs : func.args = [ln 1, ln 2]) (hret : func.ret = ln 0)
    (ht3_ge : compare (ln 3) t3 ≠ .gt) (ht4_ge : compare (ln 3) t4 ≠ .gt)
    (hne03 : ln 0 ≠ t3) (hne13 : ln 1 ≠ t3) (hne23 : ln 2 ≠ t3)
    (hne04 : ln 0 ≠ t4) (hne14 : ln 1 ≠ t4) (hne24 : ln 2 ≠ t4) (hne34 : t3 ≠ t4)
    (hf0 : func.locals.get (ln 0) = some stdResultSliceNonNullAllocErrorTy)
    (hf1 : func.locals.get (ln 1) = some stdGlobalRefTy) (hf2 : func.locals.get (ln 2) = some stdLayoutTy)
    (hf3 : func.locals.get t3 = some stdGlobalRefTy) (hf4 : func.locals.get t4 = some stdLayoutTy)
    (hbb0 : func.blocks.get b0 = some ⟨
      [.Validate (.Local (ln 1)) true, .Validate (.Local (ln 2)) true,
       .StorageLive t3, .Assign (.Local t3) (.AddrOf (.Deref (.Load (.Local (ln 1))) unitTy) (.Ref .Immutable unitPointee)),
       .StorageLive t4, .Assign (.Local t4) (.Load (.Local (ln 2)))],
      .Call (.Constant (.FnPointer implName) stdFnPtrTy) .Rust
        [.InPlace (.Local t3), .InPlace (.Local t4), .ByValue (.Constant (.Bool false) .Bool)]
        (.Local (ln 0)) (some w1) uw1, .Regular⟩)
    (hbbw1 : func.blocks.get w1 = some ⟨w1_stmts, .Goto b1, .Regular⟩)
    (hw1 : w1_stmts = [] ∨ w1_stmts = [.Validate (.Local (ln 0)) false])
    (hbb1 : func.blocks.get b1 = some ⟨[.StorageDead t4, .StorageDead t3], .Return, .Regular⟩)
    (himpl_ptr : env.fn_ptrs.get implName = some implPtr) (himpl_from : (env.fnFromPtr (.Ptr (implPtr.widen none))).run = .ret (.ok implFn))
    (himpl_wf : Function.Wf T implFn env.prog) (himpl_vsz : implFn.localsValidSize T = true) (himpl_conv : CallingConvention.Rust = implFn.calling_convention)
    (himpl_ret : implFn.locals.get implFn.ret = some stdResultSliceNonNullAllocErrorTy)
    (himpl_args : ∃ a1 a2 a3, implFn.args = [a1, a2, a3] ∧ implFn.locals.get a1 = some stdGlobalRefTy ∧
      implFn.locals.get a2 = some stdLayoutTy ∧ implFn.locals.get a3 = some .Bool) :
    let okPost : MrValue → IProp GF := fun rv => iprop(∃ (aid : AllocId) (ptr : ThinPointer (BasicProvenance Unit)),
      ⌜rv = .Variant 0 (.Tuple [.Ptr (ptr.widen (some (.ElementCount sz.bytes)))]) ∧
        ptr.addr > 0 ∧ al.isAligned ptr.addr = true ∧
        SpecInt.inBounds (ptr.addr + sz.bytes) .Unsigned (Target.ptrSize T) = true ∧
        SpecInt.inBounds ptr.addr .Unsigned (Target.ptrSize T) = true ∧
        ptr.provenance = some (aid, ())⌝ ∗
      stackSlotTok T aid .Heap ptr.addr sz al ∗
      live_place_pts_uninit T env { ptr := ptr.widen none, aligned := true } (.own 1) elemTy)
    live_fn_spec env TermPost implFn
      (fun args => iprop(⌜args = [(.Ptr p_g, stdGlobalRefTy), (stdLayoutVal sz.bytes d, stdLayoutTy), (.Bool false, .Bool)] ∧
          p_g.metadata = none⌝ ∗
        live_place_pts T env { ptr := p_g, aligned := true } dq_g (.Tuple []) unitTy ∗
        live_place_inbounds T { ptr := p_g, aligned := true } ⟨0⟩))
      (fun rv => iprop(okPost rv ∗
        live_place_pts T env { ptr := p_g, aligned := true } dq_g (.Tuple []) unitTy ∗
        live_place_inbounds T { ptr := p_g, aligned := true } ⟨0⟩)) ⊢
      live_fn_spec env TermPost func
        (fun args => iprop(⌜args = [(.Ptr p_g, stdGlobalRefTy), (stdLayoutVal sz.bytes d, stdLayoutTy)] ∧
            p_g.metadata = none⌝ ∗
          live_place_pts T env { ptr := p_g, aligned := true } dq_g (.Tuple []) unitTy ∗
          live_place_inbounds T { ptr := p_g, aligned := true } ⟨0⟩))
        (fun rv => iprop(okPost rv ∗
          live_place_pts T env { ptr := p_g, aligned := true } dq_g (.Tuple []) unitTy ∗
          live_place_inbounds T { ptr := p_g, aligned := true } ⟨0⟩)) := by
  intro okPost
  have hwf0 : stdResultSliceNonNullAllocErrorTy.Wf T env.prog := (Function.wf_locals_get hwf_fn hf0).1
  have hwf1 : stdGlobalRefTy.Wf T env.prog := (Function.wf_locals_get hwf_fn hf1).1
  have hwf2 : stdLayoutTy.Wf T env.prog := (Function.wf_locals_get hwf_fn hf2).1
  have hno0 := stdResultSliceNonNullAllocErrorTy_hasNoSafePtrs
  have hlay0 := stdResultSliceNonNullAllocErrorTy_layout? T
  have hlay1 : stdGlobalRefTy.layout? T = some (.Sized (Target.ptrSize T) (Target.ptrAlign T)) := rfl
  have hlay2 : stdLayoutTy.layout? T = some (.Sized ⟨16⟩ ⟨3⟩) := rfl
  have hlay_u : unitTy.layout? T = some (.Sized ⟨0⟩ ⟨0⟩) := rfl
  have hsz_g := ty_wf_layout_sized_validSize T env.prog stdGlobalRefTy (Target.ptrSize T) (Target.ptrAlign T) hwf1 hlay1
  have hsz_lay := ty_wf_layout_sized_validSize T env.prog stdLayoutTy ⟨16⟩ ⟨3⟩ hwf2 hlay2
  obtain ⟨sa1, sa2, sa3, himpl_args, himpl_a1, himpl_a2, himpl_a3⟩ := himpl_args
  have hwf_b : Ty.Bool.Wf T env.prog := (Function.wf_locals_get himpl_wf himpl_a3).1
  apply std_live_fn_spec_ctx_intro
  refine std_enter_fn_2 env TermPost func (ln 3) (ln 1) (ln 2) stdResultSliceNonNullAllocErrorTy stdGlobalRefTy stdLayoutTy _ _ _ _ _ _ _ _
    hargs (by rw [hret]; exact hf0) hf1 hf2 (by rw [hret]; decide) (by decide) (by decide)
    (by rw [hret]; decide) (by rw [hret]; decide) (by decide) hlay0 hlay1 hlay2 ?_
  intro tid callers caller_fr nb ub caller_ret_ptr up fr_locals ret_ptr p1 p2 id0 id1 id2 v1 v2 ty1 ty2
    fr hlive hprov0 hprov1 hprov2 _ _ _ _ _ _ _ _
  iintro ⟨⟨#Himpl, ⟨%hpre_eq, Hg_pts, #Hg_inb⟩⟩, Htok0, Hun0, Htok1, Hp1, Htok2, Hp2, Hdst, Hcont⟩
  rcases hpre_eq with ⟨harg_eq, hmeta⟩
  injection harg_eq with hv1 hrest; injection hrest with hv2 _
  injection hv1 with hv1_eq hty1_eq; injection hv2 with hv2_eq hty2_eq
  subst hv1_eq; subst hty1_eq; subst hv2_eq; subst hty2_eq
  dsimp only [fr]; rw [hstart]; rw [hret] at hlive
  have hrl0 : func.locals.get func.ret = some stdResultSliceNonNullAllocErrorTy := by rw [hret]; exact hf0
  iapply (live_wp_validate_local_ref_sized hwide (p := { ptr := p_g, aligned := true }) (pointee := unitPointee) (pointee_ty := unitTy) (size := ⟨0⟩) (al := ⟨0⟩))
  { exact hbb0 }; { rfl }; { rfl }; { exact hf1 }; { exact hlive.get (by live_mem) }; { exact hwf1 }
  { rfl }; { simp [unitPointee, hmeta]; rfl }; { exact hlay_u }
  inext; isplitl [Hp1]; { iexact Hp1 }; isplitl [Hg_pts]; { iexact Hg_pts }; isplitl []; { iexact Hg_inb }
  iintro Hp1 Hg_pts _
  std_val_hb hwide hlive hwf2 Hp2 stdLayoutTy_hasNoSafePtrs at hbb0, hf2
  std_sl_hl hlive pt3 id3 hprov3 Htok_t3 Hun_t3 at t3 with hbb0, hf3, hsz_g
  icases live_place_pts_extract_val_valid env { ptr := p1.widen none, aligned := true } (.own 1) (.Ptr p_g) stdGlobalRefTy $$ Hp1 with ⟨Hp1, #Hpv_g⟩
  have hpv_g_cast : val_valid (GF := GF) T env (.Ptr p_g) stdGlobalRefTy ⊢ ptr_valid T env p_g (.Ref .Immutable unitPointee) := by
    unfold val_valid; dsimp only; iintro H; iexact H
  ihave #Hpv_g' := hpv_g_cast $$ Hpv_g
  iapply (live_wp_assign_addrOf_deref_local_uninit hwide
    (in_ptr_ty := .Ref .Immutable unitPointee) (out_ptr_ty := .Ref .Immutable unitPointee)
    (in_pointee := unitPointee) (out_pointee := unitPointee) (pt_ty := unitTy) (sz := ⟨0⟩) (al := ⟨0⟩)
    (p_ptr := p_g) (dq_r := .own 1) (dq_p := dq_g) (v := .Tuple []))
  { exact hbb0 }; { rfl }; { rfl }; { exact hf3 }; { exact hlive.get (by live_mem) }; { exact hf1 }; { exact hlive.get (by live_mem) }
  { exact hwf1 }; { exact hwf1 }; { rfl }; { rfl }; { exact hmeta }
  { simp [unitPointee, hmeta]; rfl }; { simp [unitPointee, hmeta]; rfl }
  { simp [unitPointee, hmeta]; rfl }; { simp [unitPointee, hmeta]; rfl }; { exact hlay_u }
  inext; isplitl [Hun_t3]; { iexact Hun_t3 }; isplitl [Hp1]; { iexact Hp1 }; isplitl [Hg_pts]; { iexact Hg_pts }
  isplitl []; { iexact Hg_inb }; isplitl []; { iexact Hpv_g' }
  iintro Hpt3 Hp1 Hg_pts _
  std_sl_hl hlive pt4 id4 hprov4 Htok_t4 Hun_t4 at t4 with hbb0, hf4, hsz_lay
  std_load_un_hb hwide hlive Hun_t4 Hp2 Hpt4 with hbb0, hf4, hf2, hwf2, stdLayoutTy_hasNoSafePtrs
  let D_g : IProp GF := iprop(live_place_pts T env { ptr := p_g, aligned := true } dq_g (.Tuple []) unitTy ∗
    live_place_inbounds T { ptr := p_g, aligned := true } ⟨0⟩)
  iapply (std_live_wp_call_3_constBool_ptr1 hwide
    (arg1Val := .Ptr p_g) (arg2Val := stdLayoutVal sz.bytes d)
    (D1 := D_g) (P_pre := iprop(emp))
    (Pre := fun args => iprop(⌜args = [(.Ptr p_g, stdGlobalRefTy), (stdLayoutVal sz.bytes d, stdLayoutTy), (.Bool false, .Bool)] ∧
        p_g.metadata = none⌝ ∗
      live_place_pts T env { ptr := p_g, aligned := true } dq_g (.Tuple []) unitTy ∗
      live_place_inbounds T { ptr := p_g, aligned := true } ⟨0⟩))
    (Post := fun rv => iprop(okPost rv ∗
      live_place_pts T env { ptr := p_g, aligned := true } dq_g (.Tuple []) unitTy ∗
      live_place_inbounds T { ptr := p_g, aligned := true } ⟨0⟩)))
  { exact hbb0 }; { rfl }; { rfl }; { exact hf3 }; { exact hlive.get (by live_mem) }; { exact hwf1 }
  { iintro ⟨Hg_p, #Hg_i⟩
    ihave Hchk := live_checkValueDeref_ptr_sized (threadWP env TermPost) NoErrPost tid env
      { ptr := p_g, aligned := true } dq_g (.Tuple []) unitTy (.Ref .Immutable unitPointee) unitPointee ⟨0⟩ ⟨0⟩
      rfl (by simp [GlobalEnv.computeSize, unitPointee, hmeta]; rfl) rfl $$ [Hg_p Hg_i]
    · iframe Hg_p Hg_i
    iexact Hchk }
  { exact hf4 }; { exact hlive.get (by live_mem) }; { exact hwf2 }; { exact stdLayoutTy_hasNoSafePtrs }
  { exact hwf_b }; { exact hf0 }; { exact hlive.get (by live_mem) }; { exact himpl_ptr }; { exact himpl_from }
  { exact himpl_wf }; { exact himpl_vsz }; { exact himpl_conv }; { exact himpl_ret }
  { exact std_abi_self_resultSliceNonNullAllocError }; { exact himpl_args }
  { exact himpl_a1 }; { exact std_abi_self_ref_global }
  { exact himpl_a2 }; { exact std_abi_self_layout }
  { exact himpl_a3 }; { exact std_abi_self_bool }
  { iintro ⟨_, Hg_p, #Hg_i⟩; isplitr; { ipureintro; exact ⟨rfl, hmeta⟩ }; iframe Hg_p Hg_i }
  inext; isplitl [Hun0]; { iexact Hun0 }; isplitl [Hpt3]; { iexact Hpt3 }; isplitl [Hg_pts]; { dsimp only [D_g]; iframe Hg_pts Hg_inb }
  isplitl [Hpt4]; { iexact Hpt4 }; isplitr; { iempintro }; isplitr; { iexact Himpl }
  iintro %rv0 ⟨Hok0, Hg_pts, _⟩ #Hv0 Hp0 Hun_t3 Hun_t4
  dsimp only [StackFrame.jumpToBlock]
  std_opt_val_goto hwide hlive hwf0 Hp0 hno0 at hbbw1, hf0, hw1
  std_sd_un_hb hlive Htok_t4 Hun_t4 at t4 with hbb1, hf4
  std_sd_un_hb hlive Htok_t3 Hun_t3 at t3 with hbb1, hf3
  iapply (std_return_fn_2 hwide (callers := callers) (caller_fr := caller_fr)
    (bound := ln 3) (r := ln 0) (a1 := ln 1) (a2 := ln 2)
    (ret_ty := stdResultSliceNonNullAllocErrorTy) (ty1 := stdGlobalRefTy) (ty2 := stdLayoutTy)
    (ret_val := rv0) (v1 := .Ptr p_g) (v2 := stdLayoutVal sz.bytes d)
    (ret_id := id0) (id1 := id1) (id2 := id2)
    (ret_sz := ⟨16⟩) (sz1 := Target.ptrSize T) (sz2 := ⟨16⟩)
    (ret_al := ⟨3⟩) (al1 := Target.ptrAlign T) (al2 := ⟨3⟩)
    (Post := fun rv => iprop(okPost rv ∗
      live_place_pts T env { ptr := p_g, aligned := true } dq_g (.Tuple []) unitTy ∗
      live_place_inbounds T { ptr := p_g, aligned := true } ⟨0⟩)))
  { rfl }; { exact hbb1 }; { rfl }; { rfl }; { exact hret }
  { decide }; { decide }
  { exact hlive }; { exact hf0 }; { exact hf1 }; { exact hf2 }
  { exact hprov0 }; { exact hprov1 }; { exact hprov2 }
  { exact hlay0 }; { exact hlay1 }; { exact hlay2 }; { exact hwf0 }; { exact hno0 }
  isplitl [Htok0]; { iexact Htok0 }; isplitl [Hp0]; { iexact Hp0 }
  isplitl [Htok1]; { iexact Htok1 }; isplitl [Hp1]; { iexact Hp1 }
  isplitl [Htok2]; { iexact Htok2 }; isplitl [Hp2]; { iexact Hp2 }
  isplitl [Hdst]; { iexact Hdst }; isplitl [Hcont]; { iexact Hcont }
  iframe Hok0 Hg_pts Hg_inb

private theorem std_wpi_evalPlace_local_pure
    {T : Type} [Target T] {hlc : HasLC} {GF : BundledGFunctors} [InvGS_gen hlc GF]
    [BasicMemGS T GF] [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF]
    (env : GlobalEnv (BasicMem T)) (TermPost : TerminationInfo → IProp GF) (tid : ThreadId)
    (callers : SpecList (StackFrame (BasicMem T))) (fr : StackFrame (BasicMem T))
    (up : SpecList (ThinPointer (BasicProvenance Unit)))
    (loc : LocalName) (ty : Ty) (ptr : ThinPointer (BasicProvenance Unit))
    (hfty : fr.func.locals.get loc = some ty) (hloc : fr.locals.get loc = some ptr) :
    ⊢@{IProp GF} WPi embedLangStep tid (ExceptT.run
        (({ stack := callers ++ [fr], state := .Enabled, unwind_payloads := up } : Thread (BasicMem T)).evalPlaceLang env (.Local loc))) @>
      langH T (threadWP env TermPost) NoErrPost; ⊤{{ res,
        iprop(⌜res = (({ ptr := ptr.widen none, aligned := true }, ty),
          { stack := callers ++ [fr], state := .Enabled, unwind_payloads := up })⌝) }} :=
  iwp_evalPlace_local (threadWP env TermPost) NoErrPost tid (Ms := ⊤)
    { stack := callers ++ [fr], state := .Enabled, unwind_payloads := up } env loc fr ty ptr
    (Thread.curFrame_append_singleton callers fr .Enabled up) hfty hloc

private theorem std_live_wp_deallocate_rust
    {T : Type} [Target T] {hlc : HasLC} {GF : BundledGFunctors} [InvGS_gen hlc GF]
    [BasicMemGS T GF] [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF] (hwide : Target.WidePtrWf T)
    (env : GlobalEnv (BasicMem T)) (TermPost : TerminationInfo → IProp GF) (tid : ThreadId)
    (exits : BbName → Thread (BasicMem T) → IProp GF)
    (callers : SpecList (StackFrame (BasicMem T))) (fr : StackFrame (BasicMem T))
    (up : SpecList (ThinPointer (BasicProvenance Unit))) (blk : BasicBlock)
    (ptrExpr szExpr alExpr : ValueExpr) (retLoc : LocalName) (nb : BbName)
    (ret_ptr : ThinPointer (BasicProvenance Unit))
    (ptr : ThinPointer (BasicProvenance Unit)) (aid : AllocId) (elemTy : Ty) (sz : Size) (al : Align)
    (szTy alTy : Ty) (Pptr Qptr Psz Qsz Pal Qal : IProp GF)
    (hblk : fr.func.blocks.get fr.next_block = some blk)
    (heq : (fr.next_stmt == blk.statements.len) = true)
    (hterm : blk.terminator = .Intrinsic .Deallocate [ptrExpr, szExpr, alExpr] (.Local retLoc) (some nb))
    (hwf_unit : unitTy.Wf T env.prog)
    (hfloc : fr.func.locals.get retLoc = some unitTy)
    (hloc : fr.locals.get retLoc = some ret_ptr)
    (hsz_from : Size.fromBytes sz.bytes = some sz)
    (hal_from : Align.fromBytes al.bytes = some al)
    (hprov : ptr.provenance = some (aid, ()))
    (hlay : elemTy.layout? T = some (.Sized sz al))
    (hwp_ptr : Pptr ⊢ WPi embedLangStep tid (ExceptT.run
      (({ stack := callers ++ [fr], state := .Enabled, unwind_payloads := up } : Thread (BasicMem T)).evalValueLang env ptrExpr)) @>
        langH T (threadWP env TermPost) NoErrPost; ⊤{{ res, iprop(⌜res = ((.Ptr (ptr.widen none), stdThinRawTy),
          { stack := callers ++ [fr], state := .Enabled, unwind_payloads := up })⌝ ∗ Qptr) }})
    (hwp_sz : Psz ⊢ WPi embedLangStep tid (ExceptT.run
      (({ stack := callers ++ [fr], state := .Enabled, unwind_payloads := up } : Thread (BasicMem T)).evalValueLang env szExpr)) @>
        langH T (threadWP env TermPost) NoErrPost; ⊤{{ res, iprop(⌜res = ((.Int sz.bytes, szTy),
          { stack := callers ++ [fr], state := .Enabled, unwind_payloads := up })⌝ ∗ Qsz) }})
    (hwp_al : Pal ⊢ WPi embedLangStep tid (ExceptT.run
      (({ stack := callers ++ [fr], state := .Enabled, unwind_payloads := up } : Thread (BasicMem T)).evalValueLang env alExpr)) @>
        langH T (threadWP env TermPost) NoErrPost; ⊤{{ res, iprop(⌜res = ((.Int al.bytes, alTy),
          { stack := callers ++ [fr], state := .Enabled, unwind_payloads := up })⌝ ∗ Qal) }}) :
    ▷ (live_place_pts_uninit T env { ptr := ret_ptr.widen none, aligned := true } (.own 1) unitTy ∗
       stackSlotTok T aid .Heap ptr.addr sz al ∗
       live_place_pts_uninit T env { ptr := ptr.widen none, aligned := true } (.own 1) elemTy ∗
       Pptr ∗ Psz ∗ Pal ∗
       (live_place_pts T env { ptr := ret_ptr.widen none, aligned := true } (.own 1) unitValue unitTy -∗
        Qptr -∗ Qsz -∗ Qal -∗
        cfg_region_wp env TermPost tid exits
          { stack := callers ++ [fr.jumpToBlock nb], state := .Enabled, unwind_payloads := up })) ⊢
      cfg_region_wp env TermPost tid exits { stack := callers ++ [fr], state := .Enabled, unwind_payloads := up } := by
  let th4 : Thread (BasicMem T) := { stack := callers ++ [fr.jumpToBlock nb], state := .Enabled, unwind_payloads := up }
  let P : IProp GF := iprop(
    live_place_pts_uninit T env { ptr := ret_ptr.widen none, aligned := true } (.own 1) unitTy ∗
    stackSlotTok T aid .Heap ptr.addr sz al ∗
    live_place_pts_uninit T env { ptr := ptr.widen none, aligned := true } (.own 1) elemTy ∗
    Pptr ∗ Psz ∗ Pal ∗
    (live_place_pts T env { ptr := ret_ptr.widen none, aligned := true } (.own 1) unitValue unitTy -∗
     Qptr -∗ Qsz -∗ Qal -∗ cfg_region_wp env TermPost tid exits th4))
  refine cfg_region_wp_deallocate_live_place_uninit hwide env TermPost tid exits callers fr up blk
    [ptrExpr, szExpr, alExpr] (.Local retLoc) nb hwf_unit hblk heq hterm P ?_
  iintro ⟨Hun_ret, Htok, Hun_heap, HPptr, HPsz, HPal, Hk⟩
  ihave Hpl := std_wpi_evalPlace_local_pure env TermPost tid callers fr up retLoc unitTy ret_ptr hfloc hloc
  iapply IrisITree.wpi_wand $$ Hpl; iintro %res0 %hres0; subst hres0; dsimp only [SpecList.mapStateM]
  iapply (wpi_lang_noErr_bind (threadWP env TermPost) NoErrPost tid ⊤ ⊤ ⊤)
  ihave H1 := hwp_ptr $$ HPptr
  iapply IrisITree.wpi_wand $$ H1; iintro %r1 ⟨%hr1, HQptr⟩; subst hr1; dsimp only
  simp only [pure_bind]
  iapply (wpi_lang_noErr_bind (threadWP env TermPost) NoErrPost tid ⊤ ⊤ ⊤)
  iapply (wpi_lang_noErr_bind (threadWP env TermPost) NoErrPost tid ⊤ ⊤ ⊤)
  ihave H2 := hwp_sz $$ HPsz
  iapply IrisITree.wpi_wand $$ H2; iintro %r2 ⟨%hr2, HQsz⟩; subst hr2; dsimp only
  iapply (wpi_lang_noErr_bind (threadWP env TermPost) NoErrPost tid ⊤ ⊤ ⊤)
  iapply (wpi_lang_noErr_bind (threadWP env TermPost) NoErrPost tid ⊤ ⊤ ⊤)
  ihave H3 := hwp_al $$ HPal
  iapply IrisITree.wpi_wand $$ H3; iintro %r3 ⟨%hr3, HQal⟩; subst hr3; dsimp only
  rw [embedLangStep_pure]; iapply (wpi_pure (PROP := IProp GF))
  rw [embedLangStep_pure]; iapply (wpi_pure (PROP := IProp GF))
  rw [embedLangStep_pure]; iapply (wpi_pure (PROP := IProp GF))
  iexists ptr, sz.bytes, al.bytes, stdThinRawTy, szTy, alTy, sz, al, aid, elemTy, th4
  isplitr
  · ipureintro
    exact ⟨trivial, rfl, hsz_from, hal_from, hprov, hlay,
      Thread.jumpToBlock_append_singleton callers fr .Enabled up nb, rfl⟩
  isplitl [Htok]; { iexact Htok }
  isplitl [Hun_heap]; { iexact Hun_heap }
  isplitl [Hun_ret]; { iexact Hun_ret }
  iintro Hret_p
  iapply Hk $$ Hret_p HQptr HQsz HQal

/-- `alloc::alloc::__rust_dealloc` for non-zero valid size `sz` and valid power-of-two `Alignment` `d`. -/
theorem std_live_fn_spec_rustDealloc {T : Type} [Target T] (hwide : Target.WidePtrWf T)
    {hlc : HasLC} {GF : BundledGFunctors} [InvGS_gen hlc GF] [BasicMemGS T GF] [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF]
    (env : GlobalEnv (BasicMem T)) (TermPost : TerminationInfo → IProp GF)
    (func : Function) (unitLoc : LocalName) (b0 b1 b2 : BbName)
    (aid : AllocId) (ptr : ThinPointer (BasicProvenance Unit))
    (elemTy : Ty) (sz : Size) (al : Align) (d : Int)
    (hlay : elemTy.layout? T = some (.Sized sz al))
    (hsz_pos : 0 < sz.bytes) (hsz_from : Size.fromBytes sz.bytes = some sz)
    (hal_d : al.bytes = d) (hal_from : Align.fromBytes d = some al)
    (hd : IsValidStdAlign d) (hd_max : d ≤ stdIsizeMax) (hsz_max : sz.bytes ≤ stdIsizeMax - (d - 1))
    (hprov : ptr.provenance = some (aid, ()))
    (hwf_fn : func.Wf T env.prog) (hstart : func.start = b0) (hargs : func.args = [ln 1, ln 2, ln 3]) (hret : func.ret = ln 0)
    (hu_ge : compare (ln 4) unitLoc ≠ .gt) (hne0u : ln 0 ≠ unitLoc) (hne1u : ln 1 ≠ unitLoc) (hne2u : ln 2 ≠ unitLoc) (hne3u : ln 3 ≠ unitLoc)
    (hf0 : func.locals.get (ln 0) = some unitTy)
    (hf1 : func.locals.get (ln 1) = some stdNonNullThinTy)
    (hf2 : func.locals.get (ln 2) = some u64Ty)
    (hf3 : func.locals.get (ln 3) = some stdAlignTy)
    (hfu : func.locals.get unitLoc = some unitTy)
    (hbb0 : func.blocks.get b0 = some
      { statements := [.Validate (.Local (ln 1)) true, .Validate (.Local (ln 2)) true, .Validate (.Local (ln 3)) true, .StorageLive unitLoc],
        terminator := .Intrinsic .Assume [stdAllocAssumeExpr (ln 2) (ln 3)] (.Local unitLoc) (some b1), kind := .Regular })
    (hbb1 : func.blocks.get b1 = some
      { statements := [.StorageDead unitLoc],
        terminator := .Intrinsic .Deallocate
          [.UnOp (.Cast (.Transmute stdThinRawTy)) (.Load (.Local (ln 1))),
           .Load (.Local (ln 2)),
           .UnOp (.Cast (.Transmute u64Ty)) (.Load (.Local (ln 3)))]
          (.Local (ln 0)) (some b2), kind := .Regular })
    (hbb2 : func.blocks.get b2 = some { statements := [], terminator := .Return, kind := .Regular }) :
    ⊢@{IProp GF} live_fn_spec env TermPost func
      (fun args => iprop(⌜args = [(.Ptr (ptr.widen none), stdNonNullThinTy), (.Int sz.bytes, u64Ty), (stdAlignVal d, stdAlignTy)]⌝ ∗
        stackSlotTok T aid .Heap ptr.addr sz al ∗
        live_place_pts_uninit T env { ptr := ptr.widen none, aligned := true } (.own 1) elemTy))
      (fun rv => iprop(⌜rv = .Tuple []⌝)) := by
  have hwf0 : unitTy.Wf T env.prog := (Function.wf_locals_get hwf_fn hf0).1
  have hwf1 : stdNonNullThinTy.Wf T env.prog := (Function.wf_locals_get hwf_fn hf1).1
  have hwf2 : u64Ty.Wf T env.prog := (Function.wf_locals_get hwf_fn hf2).1
  have hwf3 : stdAlignTy.Wf T env.prog := (Function.wf_locals_get hwf_fn hf3).1
  have hwf_u : unitTy.Wf T env.prog := (Function.wf_locals_get hwf_fn hfu).1
  have hno0 : unitTy.hasNoSafePtrs = true := by simp [unitTy, Ty.hasNoSafePtrs, Ty.hasNoSafePtrsFields]
  have hno2 : u64Ty.hasNoSafePtrs = true := by simp [u64Ty, Ty.hasNoSafePtrs]
  have hlay0 : unitTy.layout? T = some (.Sized ⟨0⟩ ⟨0⟩) := rfl
  have hlay1 : stdNonNullThinTy.layout? T = some (.Sized (Target.ptrSize T) (Target.ptrAlign T)) := rfl
  have hlay2 : u64Ty.layout? T = some (.Sized ⟨8⟩ (min ⟨3⟩ (Target.intMaxAlign T))) := rfl
  have hlay3 : stdAlignTy.layout? T = some (.Sized ⟨8⟩ ⟨3⟩) := rfl
  have hsz_u : Target.validSize T ⟨0⟩ = true := ty_wf_layout_sized_validSize T env.prog unitTy ⟨0⟩ ⟨0⟩ hwf_u rfl
  refine std_enter_fn_3 env TermPost func (ln 4) (ln 1) (ln 2) (ln 3) unitTy stdNonNullThinTy u64Ty stdAlignTy
    _ _ _ _ _ _ _ _ _ _ hargs (by rw [hret]; exact hf0) hf1 hf2 hf3 (by rw [hret]; decide) (by decide) (by decide) (by decide)
    (by rw [hret]; decide) (by rw [hret]; decide) (by rw [hret]; decide) (by decide) (by decide) (by decide)
    hlay0 hlay1 hlay2 hlay3 ?_
  intro tid callers caller_fr nb ub caller_ret_ptr up fr_locals ret_ptr p1 p2 p3 id0 id1 id2 id3 v1 v2 v3 ty1 ty2 ty3
    fr hlive hprov0 hprov1 hprov2 hprov3 _ _ _ _ _ _ _ _ _ _ _ _
  iintro ⟨⟨%hargs_eq, Htok_heap, Hun_heap⟩, Htok0, Hun0, Htok1, Hp1, Htok2, Hp2, Htok3, Hp3, Hdst, Hcont⟩
  injection hargs_eq with hv1 hrest; injection hrest with hv2 hrest2; injection hrest2 with hv3 _
  injection hv1 with hv1_eq hty1_eq; injection hv2 with hv2_eq hty2_eq; injection hv3 with hv3_eq hty3_eq
  subst hv1_eq; subst hty1_eq; subst hv2_eq; subst hty2_eq; subst hv3_eq; subst hty3_eq
  dsimp only [fr]; rw [hstart]; rw [hret] at hlive
  have hrl0 : func.locals.get func.ret = some unitTy := by rw [hret]; exact hf0
  icases live_place_pts_extract_val_valid env { ptr := p1.widen none, aligned := true } (.own 1)
    (.Ptr (ptr.widen none)) stdNonNullThinTy $$ Hp1 with ⟨Hp1, #Hv1⟩
  have hcast_inb : val_valid (GF := GF) T env (.Ptr (ptr.widen none)) stdNonNullThinTy ⊢
      ⌜SpecInt.inBounds ptr.addr .Unsigned (Target.ptrSize T) = true⌝ := by
    unfold val_valid; unfold val_valid ptr_valid; dsimp only [ThinPointer.widen]; iintro ⟨⟨%h, _⟩, _⟩; ipureintro; exact h
  ihave %haddr_inb := hcast_inb $$ Hv1
  std_val_hb hwide hlive hwf1 Hp1 stdNonNullThinTy_hasNoSafePtrs at hbb0, hf1
  std_val_hb hwide hlive hwf2 Hp2 hno2 at hbb0, hf2
  std_val_hb hwide hlive hwf3 Hp3 stdAlignTy_hasNoSafePtrs at hbb0, hf3
  std_sl_hl hlive pu idu hprov_u Htok_u Hun_u at unitLoc with hbb0, hfu, hsz_u
  let PszPal : IProp GF := iprop(
    live_place_pts T env { ptr := p2.widen none, aligned := true } (.own 1) (.Int sz.bytes) u64Ty ∗
    live_place_pts T env { ptr := p3.widen none, aligned := true } (.own 1) (stdAlignVal d) stdAlignTy)
  iapply (std_cfg_region_wp_assume_bool hwide (cond := stdAllocAssumeExpr (ln 2) (ln 3)) (retLoc := unitLoc)
    (nb := b1) (ret_ptr := pu) (argTy := .Bool) (P := PszPal) (Q := PszPal))
  { exact hbb0 }; { rfl }; { rfl }; { exact hfu }; { exact hlive.get (by live_mem) }; { exact hwf_u }
  · exact std_iwp_evalValue_allocAssumeExpr env TermPost tid (callers ++ [caller_fr]) _ up (ln 2) (ln 3)
      p2 p3 (.own 1) (.own 1) sz.bytes d hf2 (hlive.get (by live_mem)) hf3 (hlive.get (by live_mem))
      hwf2 hwf3 hsz_pos hd hd_max hsz_max
  inext; isplitl [Hun_u]; { iexact Hun_u }
  isplitl [Hp2 Hp3]; { isplitl [Hp2]; { iexact Hp2 }; iexact Hp3 }
  iintro Hp_u ⟨Hp2, Hp3⟩
  dsimp only [StackFrame.jumpToBlock]
  std_sd_hb hlive Htok_u Hp_u at unitLoc with hbb1, hfu
  have hloc0_b1 := hlive.get (by live_mem : (ln 0, ret_ptr) ∈ [(ln 0, ret_ptr), (ln 1, p1), (ln 2, p2), (ln 3, p3)])
  have hloc1_b1 := hlive.get (by live_mem : (ln 1, p1) ∈ [(ln 0, ret_ptr), (ln 1, p1), (ln 2, p2), (ln 3, p3)])
  have hloc2_b1 := hlive.get (by live_mem : (ln 2, p2) ∈ [(ln 0, ret_ptr), (ln 1, p1), (ln 2, p2), (ln 3, p3)])
  have hloc3_b1 := hlive.get (by live_mem : (ln 3, p3) ∈ [(ln 0, ret_ptr), (ln 1, p1), (ln 2, p2), (ln 3, p3)])
  let Pptr : IProp GF := live_place_pts T env { ptr := p1.widen none, aligned := true } (.own 1) (.Ptr (ptr.widen none)) stdNonNullThinTy
  let Psz : IProp GF := live_place_pts T env { ptr := p2.widen none, aligned := true } (.own 1) (.Int sz.bytes) u64Ty
  let Pal : IProp GF := live_place_pts T env { ptr := p3.widen none, aligned := true } (.own 1) (stdAlignVal d) stdAlignTy
  iapply (std_live_wp_deallocate_rust hwide env TermPost tid _ (callers ++ [caller_fr]) _ up _
    (.UnOp (.Cast (.Transmute stdThinRawTy)) (.Load (.Local (ln 1))))
    (.Load (.Local (ln 2)))
    (.UnOp (.Cast (.Transmute u64Ty)) (.Load (.Local (ln 3))))
    (ln 0) b2 ret_ptr ptr aid elemTy sz al u64Ty u64Ty Pptr Pptr Psz Psz Pal Pal)
  { exact hbb1 }; { rfl }; { rfl }; { exact hwf0 }; { exact hf0 }; { exact hloc0_b1 }
  { exact hsz_from }; { rw [hal_d]; exact hal_from }; { exact hprov }; { exact hlay }
  · exact std_iwp_evalValue_transmute_nonNull_to_rawPtr env TermPost tid (callers ++ [caller_fr]) _ up (ln 1) p1 ptr (.own 1)
      hf1 hloc1_b1 hwf1 haddr_inb
  · exact iwp_evalValue_load_local_noSafePtrs_live (threadWP env TermPost) NoErrPost tid _ env _ (ln 2) u64Ty p2 (.own 1) (.Int sz.bytes)
      (Thread.curFrame_append_singleton (callers ++ [caller_fr]) _ .Enabled up) hf2 hloc2_b1 hwf2 hno2
  · rw [hal_d]
    exact std_iwp_evalValue_transmute_align_to_u64 env TermPost tid (callers ++ [caller_fr]) _ up (ln 3) p3 (.own 1) d hd hf3 hloc3_b1 hwf3
  inext
  isplitl [Hun0]; { iexact Hun0 }
  isplitl [Htok_heap]; { iexact Htok_heap }
  isplitl [Hun_heap]; { iexact Hun_heap }
  isplitl [Hp1]; { iexact Hp1 }
  isplitl [Hp2]; { iexact Hp2 }
  isplitl [Hp3]; { iexact Hp3 }
  iintro Hp0 Hp1 Hp2 Hp3
  dsimp only [StackFrame.jumpToBlock]
  iapply (std_return_fn_3 hwide (callers := callers) (caller_fr := caller_fr)
    (bound := ln 4) (r := ln 0) (a1 := ln 1) (a2 := ln 2) (a3 := ln 3)
    (ret_ty := unitTy) (ty1 := stdNonNullThinTy) (ty2 := u64Ty) (ty3 := stdAlignTy)
    (ret_val := unitValue) (v1 := .Ptr (ptr.widen none)) (v2 := .Int sz.bytes) (v3 := stdAlignVal d)
    (ret_id := id0) (id1 := id1) (id2 := id2) (id3 := id3)
    (ret_sz := ⟨0⟩) (sz1 := Target.ptrSize T) (sz2 := ⟨8⟩) (sz3 := ⟨8⟩)
    (ret_al := ⟨0⟩) (al1 := Target.ptrAlign T) (al2 := min ⟨3⟩ (Target.intMaxAlign T)) (al3 := ⟨3⟩)
    (Post := fun rv => iprop(⌜rv = .Tuple []⌝)))
  { rfl }; { exact hbb2 }; { rfl }; { rfl }; { exact hret }
  { decide }; { decide }; { decide }
  { exact hlive }; { exact hf0 }; { exact hf1 }; { exact hf2 }; { exact hf3 }
  { exact hprov0 }; { exact hprov1 }; { exact hprov2 }; { exact hprov3 }
  { exact hlay0 }; { exact hlay1 }; { exact hlay2 }; { exact hlay3 }; { exact hwf0 }; { exact hno0 }
  isplitl [Htok0]; { iexact Htok0 }; isplitl [Hp0]; { iexact Hp0 }
  isplitl [Htok1]; { iexact Htok1 }; isplitl [Hp1]; { iexact Hp1 }
  isplitl [Htok2]; { iexact Htok2 }; isplitl [Hp2]; { iexact Hp2 }
  isplitl [Htok3]; { iexact Htok3 }; isplitl [Hp3]; { iexact Hp3 }
  isplitl [Hdst]; { iexact Hdst }; isplitl [Hcont]; { iexact Hcont }
  ipureintro; rfl

/-- `alloc::alloc::dealloc_nonnull` querying `Layout::size`, `Layout::alignment`, and calling `__rust_dealloc`. -/
theorem std_live_fn_spec_deallocNonnull {T : Type} [Target T] (hwide : Target.WidePtrWf T)
    (hptrSize : Target.ptrSize T = Size.fromBytesConst 8)
    {hlc : HasLC} {GF : BundledGFunctors} [InvGS_gen hlc GF] [BasicMemGS T GF] [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF]
    (env : GlobalEnv (BasicMem T)) (TermPost : TerminationInfo → IProp GF)
    (func sizeFn alignFn rustDeallocFn : Function)
    (sizeName alignName rustDeallocName : FnName)
    (sizePtr alignPtr rustDeallocPtr : ThinPointer (BasicProvenance Unit))
    (t3 t4 t5 t6 t7 : LocalName) (b0 w1 b1 w2 b2 w3 b3 : BbName)
    (w1_stmts w2_stmts w3_stmts : List Statement) (uw1 uw2 uw3 : Option BbName)
    (val5 val7 : Bool)
    (aid : AllocId) (ptr : ThinPointer (BasicProvenance Unit))
    (elemTy : Ty) (sz : Size) (al : Align) (d : Int) (hd : IsValidStdAlign d)
    (hwf_fn : func.Wf T env.prog) (hstart : func.start = b0) (hargs : func.args = [ln 1, ln 2]) (hret : func.ret = ln 0)
    (ht_ge : ∀ t ∈ [t3, t4, t5, t6, t7], compare (ln 3) t ≠ .gt)
    (ht_nodup : [ln 0, ln 1, ln 2, t3, t4, t5, t6, t7].Nodup)
    (hf0 : func.locals.get (ln 0) = some unitTy)
    (hf1 : func.locals.get (ln 1) = some stdNonNullThinTy)
    (hf2 : func.locals.get (ln 2) = some stdLayoutTy)
    (hf3 : func.locals.get t3 = some stdNonNullThinTy)
    (hf4 : func.locals.get t4 = some u64Ty)
    (hf5 : func.locals.get t5 = some stdLayoutRefTy)
    (hf6 : func.locals.get t6 = some stdAlignTy)
    (hf7 : func.locals.get t7 = some stdLayoutRefTy)
    (hbb0 : func.blocks.get b0 = some
      { statements := [.Validate (.Local (ln 1)) true, .Validate (.Local (ln 2)) true,
          .StorageLive t3, .Assign (.Local t3) (.Load (.Local (ln 1))),
          .StorageLive t4, .StorageLive t5, .Assign (.Local t5) (.AddrOf (.Local (ln 2)) (.Ref .Immutable stdLayoutPointee))] ++
          (if val5 then [.Validate (.Local t5) false] else []),
        terminator := .Call (.Constant (.FnPointer sizeName) stdFnPtrTy) .Rust [.InPlace (.Local t5)] (.Local t4) (some w1) uw1, kind := .Regular })
    (hbbw1 : func.blocks.get w1 = some ⟨w1_stmts, .Goto b1, .Regular⟩)
    (hw1 : w1_stmts = [] ∨ w1_stmts = [.Validate (.Local t4) false])
    (hbb1 : func.blocks.get b1 = some
      { statements := [.StorageDead t5, .StorageLive t6, .StorageLive t7, .Assign (.Local t7) (.AddrOf (.Local (ln 2)) (.Ref .Immutable stdLayoutPointee))] ++
          (if val7 then [.Validate (.Local t7) false] else []),
        terminator := .Call (.Constant (.FnPointer alignName) stdFnPtrTy) .Rust [.InPlace (.Local t7)] (.Local t6) (some w2) uw2, kind := .Regular })
    (hbbw2 : func.blocks.get w2 = some ⟨w2_stmts, .Goto b2, .Regular⟩)
    (hw2 : w2_stmts = [] ∨ w2_stmts = [.Validate (.Local t6) false])
    (hbb2 : func.blocks.get b2 = some
      { statements := [.StorageDead t7],
        terminator := .Call (.Constant (.FnPointer rustDeallocName) stdFnPtrTy) .Rust
          [.InPlace (.Local t3), .InPlace (.Local t4), .InPlace (.Local t6)] (.Local (ln 0)) (some w3) uw3, kind := .Regular })
    (hbbw3 : func.blocks.get w3 = some ⟨w3_stmts, .Goto b3, .Regular⟩)
    (hw3 : w3_stmts = [] ∨ w3_stmts = [.Validate (.Local (ln 0)) false])
    (hbb3 : func.blocks.get b3 = some
      { statements := [.StorageDead t6, .StorageDead t4, .StorageDead t3], terminator := .Return, kind := .Regular })
    (hsz_ptr : env.fn_ptrs.get sizeName = some sizePtr) (hsz_from : (env.fnFromPtr (.Ptr (sizePtr.widen none))).run = .ret (.ok sizeFn))
    (hsz_wf : Function.Wf T sizeFn env.prog) (hsz_vsz : Function.localsValidSize T sizeFn = true)
    (hsz_conv : CallingConvention.Rust = sizeFn.calling_convention) (hsz_ret : sizeFn.locals.get sizeFn.ret = some u64Ty)
    (hsz_args : ∃ a1, sizeFn.args = [a1] ∧ sizeFn.locals.get a1 = some stdLayoutRefTy)
    (hal_ptr : env.fn_ptrs.get alignName = some alignPtr) (hal_from : (env.fnFromPtr (.Ptr (alignPtr.widen none))).run = .ret (.ok alignFn))
    (hal_wf : Function.Wf T alignFn env.prog) (hal_vsz : Function.localsValidSize T alignFn = true)
    (hal_conv : CallingConvention.Rust = alignFn.calling_convention) (hal_ret : alignFn.locals.get alignFn.ret = some stdAlignTy)
    (hal_args : ∃ a1, alignFn.args = [a1] ∧ alignFn.locals.get a1 = some stdLayoutRefTy)
    (hrd_ptr : env.fn_ptrs.get rustDeallocName = some rustDeallocPtr) (hrd_from : (env.fnFromPtr (.Ptr (rustDeallocPtr.widen none))).run = .ret (.ok rustDeallocFn))
    (hrd_wf : Function.Wf T rustDeallocFn env.prog) (hrd_vsz : Function.localsValidSize T rustDeallocFn = true)
    (hrd_conv : CallingConvention.Rust = rustDeallocFn.calling_convention) (hrd_ret : rustDeallocFn.locals.get rustDeallocFn.ret = some unitTy)
    (hrd_args : ∃ a1 a2 a3, rustDeallocFn.args = [a1, a2, a3] ∧ rustDeallocFn.locals.get a1 = some stdNonNullThinTy ∧
      rustDeallocFn.locals.get a2 = some u64Ty ∧ rustDeallocFn.locals.get a3 = some stdAlignTy) :
    let rdPre : SpecList (MrValue × Ty) → IProp GF := fun args => iprop(
      ⌜args = [(.Ptr (ptr.widen none), stdNonNullThinTy), (.Int sz.bytes, u64Ty), (stdAlignVal d, stdAlignTy)]⌝ ∗
      stackSlotTok T aid .Heap ptr.addr sz al ∗
      live_place_pts_uninit T env { ptr := ptr.widen none, aligned := true } (.own 1) elemTy)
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
    live_fn_spec env TermPost rustDeallocFn rdPre (fun rv => iprop(⌜rv = .Tuple []⌝)) ⊢
      live_fn_spec env TermPost func
        (fun args => iprop(⌜args = [(.Ptr (ptr.widen none), stdNonNullThinTy), (stdLayoutVal sz.bytes d, stdLayoutTy)]⌝ ∗
          stackSlotTok T aid .Heap ptr.addr sz al ∗
          live_place_pts_uninit T env { ptr := ptr.widen none, aligned := true } (.own 1) elemTy))
        (fun rv => iprop(⌜rv = .Tuple []⌝)) := by
  intro rdPre
  have ht3_ge := ht_ge t3 (by simp); have ht4_ge := ht_ge t4 (by simp); have ht5_ge := ht_ge t5 (by simp)
  have ht6_ge := ht_ge t6 (by simp); have ht7_ge := ht_ge t7 (by simp)
  have hne03 := std_nodup_get_ne ht_nodup 0 3; have hne13 := std_nodup_get_ne ht_nodup 1 3; have hne23 := std_nodup_get_ne ht_nodup 2 3
  have hne04 := std_nodup_get_ne ht_nodup 0 4; have hne14 := std_nodup_get_ne ht_nodup 1 4; have hne24 := std_nodup_get_ne ht_nodup 2 4; have hne34 := std_nodup_get_ne ht_nodup 3 4
  have hne05 := std_nodup_get_ne ht_nodup 0 5; have hne15 := std_nodup_get_ne ht_nodup 1 5; have hne25 := std_nodup_get_ne ht_nodup 2 5; have hne35 := std_nodup_get_ne ht_nodup 3 5; have hne45 := std_nodup_get_ne ht_nodup 4 5
  have hne06 := std_nodup_get_ne ht_nodup 0 6; have hne16 := std_nodup_get_ne ht_nodup 1 6; have hne26 := std_nodup_get_ne ht_nodup 2 6; have hne36 := std_nodup_get_ne ht_nodup 3 6; have hne46 := std_nodup_get_ne ht_nodup 4 6
  have hne07 := std_nodup_get_ne ht_nodup 0 7; have hne17 := std_nodup_get_ne ht_nodup 1 7; have hne27 := std_nodup_get_ne ht_nodup 2 7; have hne37 := std_nodup_get_ne ht_nodup 3 7; have hne47 := std_nodup_get_ne ht_nodup 4 7; have hne67 := std_nodup_get_ne ht_nodup 6 7
  have hwf0 : unitTy.Wf T env.prog := (Function.wf_locals_get hwf_fn hf0).1
  have hwf1 : stdNonNullThinTy.Wf T env.prog := (Function.wf_locals_get hwf_fn hf1).1
  have hwf2 : stdLayoutTy.Wf T env.prog := (Function.wf_locals_get hwf_fn hf2).1
  have hwf3 : stdNonNullThinTy.Wf T env.prog := (Function.wf_locals_get hwf_fn hf3).1
  have hwf4 : u64Ty.Wf T env.prog := (Function.wf_locals_get hwf_fn hf4).1
  have hwf5 : stdLayoutRefTy.Wf T env.prog := (Function.wf_locals_get hwf_fn hf5).1
  have hwf6 : stdAlignTy.Wf T env.prog := (Function.wf_locals_get hwf_fn hf6).1
  have hwf7 : stdLayoutRefTy.Wf T env.prog := (Function.wf_locals_get hwf_fn hf7).1
  have hno0 : unitTy.hasNoSafePtrs = true := by simp [unitTy, Ty.hasNoSafePtrs, Ty.hasNoSafePtrsFields.eq_def]
  have hno4 : u64Ty.hasNoSafePtrs = true := by simp [u64Ty, Ty.hasNoSafePtrs]
  have hlay0 : unitTy.layout? T = some (.Sized ⟨0⟩ ⟨0⟩) := rfl
  have hlay1 : stdNonNullThinTy.layout? T = some (.Sized (Target.ptrSize T) (Target.ptrAlign T)) := rfl
  have hlay2 : stdLayoutTy.layout? T = some (.Sized ⟨16⟩ ⟨3⟩) := rfl
  have hsz_nn := ty_wf_layout_sized_validSize T env.prog stdNonNullThinTy (Target.ptrSize T) (Target.ptrAlign T) hwf1 hlay1
  have hsz_8 := ty_wf_layout_sized_validSize T env.prog u64Ty ⟨8⟩ _ hwf4 rfl
  have hsz_ref := ty_wf_layout_sized_validSize T env.prog stdLayoutRefTy (Target.ptrSize T) (Target.ptrAlign T) hwf5 (by unfold stdLayoutRefTy shrRefTy Ty.layout?; rfl)
  have hsz_al := ty_wf_layout_sized_validSize T env.prog stdAlignTy ⟨8⟩ ⟨3⟩ hwf6 rfl
  rcases hsz_args with ⟨sa1, hsz_args, hsz_a1⟩
  rcases hal_args with ⟨aa1, hal_args, hal_a1⟩
  rcases hrd_args with ⟨ra1, ra2, ra3, hrd_args, hrd_a1, hrd_a2, hrd_a3⟩
  apply std_live_fn_spec_ctx_intro
  refine std_enter_fn_2 env TermPost func (ln 3) (ln 1) (ln 2) unitTy stdNonNullThinTy stdLayoutTy _ _ _ _ _ _ _ _
    hargs (by rw [hret]; exact hf0) hf1 hf2 (by rw [hret]; decide) (by decide) (by decide)
    (by rw [hret]; decide) (by rw [hret]; decide) (by decide) hlay0 hlay1 hlay2 ?_
  intro tid callers caller_fr nb ub caller_ret_ptr up fr_locals ret_ptr p1 p2 id0 id1 id2 v1 v2 ty1 ty2
    fr hlive hprov0 hprov1 hprov2 _ _ _ _ _ hp2_pos hp2_al hp2_inb
  iintro ⟨⟨⟨#Hsz_fn, #Hal_fn, #Hrd_fn⟩, ⟨%hpre, Htok_heap, Hun_heap⟩⟩, Htok0, Hun0, Htok1, Hp1, Htok2, Hp2, Hdst, Hcont⟩
  injection hpre with hv1 hrest; injection hrest with hv2 _
  injection hv1 with hv1_eq hty1_eq; injection hv2 with hv2_eq hty2_eq
  subst hv1_eq; subst hty1_eq; subst hv2_eq; subst hty2_eq
  dsimp only [fr]; rw [hstart]; rw [hret] at hlive
  have hrl0 : func.locals.get func.ret = some unitTy := by rw [hret]; exact hf0
  std_val_hb hwide hlive hwf1 Hp1 stdNonNullThinTy_hasNoSafePtrs at hbb0, hf1
  std_val_hb hwide hlive hwf2 Hp2 stdLayoutTy_hasNoSafePtrs at hbb0, hf2
  std_sl_hl hlive pt3 id3 hprov3 Htok_t3 Hun_t3 at t3 with hbb0, hf3, hsz_nn
  std_load_un_hb hwide hlive Hun_t3 Hp1 Hpt3 with hbb0, hf3, hf1, hwf1, stdNonNullThinTy_hasNoSafePtrs
  std_sl_hl hlive pt4 id4 hprov4 Htok_t4 Hun_t4 at t4 with hbb0, hf4, hsz_8
  std_sl_hl hlive pt5 id5 hprov5 Htok_t5 Hun_t5 at t5 with hbb0, hf5, hsz_ref
  have hpv2_ref := std_ptr_valid_layoutRef (GF := GF) hptrSize env p2 hp2_pos hp2_al hp2_inb
  have hp2_thin : ({ addr := p2.addr, provenance := some (id2, ()) } : ThinPointer (BasicProvenance Unit)) = p2 := by
    cases p2; simp at hprov2; subst hprov2; rfl
  icases stackSlotTok_to_live_place_inbounds id2 .Stack p2.addr ⟨16⟩ ⟨3⟩ $$ Htok2 with ⟨Htok2, #Hinb2_raw⟩
  have hinb2_cast :
      live_place_inbounds (GF := GF) T { ptr := ({ addr := p2.addr, provenance := some (id2, ()) } : ThinPointer (BasicProvenance Unit)).widen none, aligned := true } ⟨16⟩ ⊢
      live_place_inbounds (GF := GF) T { ptr := p2.widen none, aligned := true } ⟨16⟩ := by rw [hp2_thin]
  ihave #Hinb2 := hinb2_cast $$ Hinb2_raw
  iapply (live_wp_assign_addrOf_shr_local_uninit hwide (src_ty := stdLayoutTy) (pointee := stdLayoutPointee) (sz := ⟨16⟩) (al := ⟨3⟩))
  { exact hbb0 }; { rfl }; { rfl }; { exact hf5 }; { exact hlive.get (by live_mem) }; { exact hf2 }; { exact hlive.get (by live_mem) }
  { exact hwf5 }; { simp [stdLayoutPointee, ThinPointer.widen]; rfl }; { exact hlay2 }; { exact hpv2_ref }
  inext; isplitl [Hun_t5]; { iexact Hun_t5 }; isplitl [Hp2]; { iexact Hp2 }; isplitl []; { iexact Hinb2 }
  iintro Hpt5 Hp2a Hp2b _
  let p_place : MrPlace := { ptr := p2.widen none, aligned := true }
  have hp2_split := (std_live_place_pts_split_half (GF := GF) env p_place (stdLayoutVal sz.bytes d) stdLayoutTy).mpr
  have hp2_half_split := (std_live_place_pts_split_qhalf (GF := GF) env p_place (stdLayoutVal sz.bytes d) stdLayoutTy).mp
  have hp2_half_join := (std_live_place_pts_split_qhalf (GF := GF) env p_place (stdLayoutVal sz.bytes d) stdLayoutTy).mpr
  let D1 : IProp GF := iprop(live_place_pts T env p_place (.own (Qp.half (Qp.half 1))) (stdLayoutVal sz.bytes d) stdLayoutTy ∗ live_place_inbounds T p_place ⟨16⟩)
  let PreSz : SpecList (MrValue × Ty) → IProp GF := fun args => iprop(⌜args = [(Value.Ptr (p2.widen none), stdLayoutRefTy)] ∧
      0 < p2.addr ∧ (⟨3⟩ : Align).isAligned p2.addr = true ∧
      SpecInt.inBounds (p2.addr + 16) .Unsigned (Target.ptrSize T) = true ∧ IsValidStdAlign d⌝ ∗
    live_place_pts T env p_place (.own (Qp.half (Qp.half 1))) (stdLayoutVal sz.bytes d) stdLayoutTy ∗
    live_place_inbounds T p_place ⟨16⟩)
  let PostSz : MrValue → IProp GF := fun rv => iprop(⌜rv = .Int sz.bytes⌝ ∗
    live_place_pts T env p_place (.own (Qp.half (Qp.half 1))) (stdLayoutVal sz.bytes d) stdLayoutTy ∗
    live_place_inbounds T p_place ⟨16⟩)
  let szFnSpec : IProp GF := iprop(∀ (p : ThinPointer (BasicProvenance Unit)) (dq : DFrac),
    live_fn_spec env TermPost sizeFn
      (fun args => iprop(⌜args = [(.Ptr (p.widen none), stdLayoutRefTy)] ∧
          0 < p.addr ∧ (⟨3⟩ : Align).isAligned p.addr = true ∧
          SpecInt.inBounds (p.addr + 16) .Unsigned (Target.ptrSize T) = true ∧ IsValidStdAlign d⌝ ∗
        live_place_pts T env { ptr := p.widen none, aligned := true } dq (stdLayoutVal sz.bytes d) stdLayoutTy ∗
        live_place_inbounds T { ptr := p.widen none, aligned := true } ⟨16⟩))
      (fun rv => iprop(⌜rv = .Int sz.bytes⌝ ∗
        live_place_pts T env { ptr := p.widen none, aligned := true } dq (stdLayoutVal sz.bytes d) stdLayoutTy ∗
        live_place_inbounds T { ptr := p.widen none, aligned := true } ⟨16⟩)))
  let alFnSpec : IProp GF := iprop(∀ (p : ThinPointer (BasicProvenance Unit)) (dq : DFrac),
    live_fn_spec env TermPost alignFn
      (fun args => iprop(⌜args = [(.Ptr (p.widen none), stdLayoutRefTy)] ∧
          0 < p.addr ∧ (⟨3⟩ : Align).isAligned p.addr = true ∧
          SpecInt.inBounds (p.addr + 16) .Unsigned (Target.ptrSize T) = true ∧ IsValidStdAlign d⌝ ∗
        live_place_pts T env { ptr := p.widen none, aligned := true } dq (stdLayoutVal sz.bytes d) stdLayoutTy ∗
        live_place_inbounds T { ptr := p.widen none, aligned := true } ⟨16⟩))
      (fun rv => iprop(⌜rv = stdAlignVal d⌝ ∗
        live_place_pts T env { ptr := p.widen none, aligned := true } dq (stdLayoutVal sz.bytes d) stdLayoutTy ∗
        live_place_inbounds T { ptr := p.widen none, aligned := true } ⟨16⟩)))
  let rdFnSpec : IProp GF := live_fn_spec env TermPost rustDeallocFn rdPre (fun rv => iprop(⌜rv = .Tuple []⌝))
  iapply (std_step_opt_validate_ref_sized hwide
    (pref := [.Validate (.Local (ln 1)) true, .Validate (.Local (ln 2)) true,
      .StorageLive t3, .Assign (.Local t3) (.Load (.Local (ln 1))),
      .StorageLive t4, .StorageLive t5, .Assign (.Local t5) (.AddrOf (.Local (ln 2)) (.Ref .Immutable stdLayoutPointee))])
    (term := .Call (.Constant (.FnPointer sizeName) stdFnPtrTy) .Rust [.InPlace (.Local t5)] (.Local t4) (some w1) uw1)
    (kind := .Regular) (val := val5) (loc := t5)
    (ptr_ty := .Ref .Immutable stdLayoutPointee) (pointee := stdLayoutPointee) (pt_ty := stdLayoutTy)
    (sz := ⟨16⟩) (al := ⟨3⟩) (loc_ptr := pt5) (p := p_place) (dq := .own (Qp.half 1)) (v := stdLayoutVal sz.bytes d)
    (P := iprop(live_place_pts_uninit T env { ptr := ret_ptr.widen none, aligned := true } (.own 1) unitTy ∗
      stackSlotTok T id0 .Stack ret_ptr.addr ⟨0⟩ ⟨0⟩ ∗
      stackSlotTok T id1 .Stack p1.addr (Target.ptrSize T) (Target.ptrAlign T) ∗
      live_place_pts T env { ptr := p1.widen none, aligned := true } (.own 1) (.Ptr (ptr.widen none)) stdNonNullThinTy ∗
      stackSlotTok T id2 .Stack p2.addr ⟨16⟩ ⟨3⟩ ∗
      live_place_pts T env p_place (.own (Qp.half 1)) (stdLayoutVal sz.bytes d) stdLayoutTy ∗
      stackSlotTok T id3 .Stack pt3.addr (Target.ptrSize T) (Target.ptrAlign T) ∗
      live_place_pts T env { ptr := pt3.widen none, aligned := true } (.own 1) (.Ptr (ptr.widen none)) stdNonNullThinTy ∗
      stackSlotTok T id4 .Stack pt4.addr (Size.fromBytesConst 8) (min { log2 := (Size.fromBytesConst 8).bytes.toNat.log2 } (Target.intMaxAlign T)) ∗
      live_place_pts_uninit T env { ptr := pt4.widen none, aligned := true } (.own 1) u64Ty ∗
      stackSlotTok T id5 .Stack pt5.addr (Target.ptrSize T) (Target.ptrAlign T) ∗
      stackSlotTok T aid .Heap ptr.addr sz al ∗
      live_place_pts_uninit T env { ptr := ptr.widen none, aligned := true } (.own 1) elemTy ∗
      live_place_pts_uninit T env { ptr := caller_ret_ptr.widen none, aligned := true } (.own 1) unitTy ∗
      (∀ ret_val caller_th', ⌜({ stack := callers ++ [caller_fr], state := .Enabled, unwind_payloads := up } : Thread (BasicMem T)).jumpToBlock nb = .ret caller_th'⌝ -∗
        ⌜ret_val = .Tuple []⌝ -∗ live_place_pts T env { ptr := caller_ret_ptr.widen none, aligned := true } (.own 1) ret_val unitTy -∗ threadWP env TermPost tid caller_th') ∗
      szFnSpec ∗ alFnSpec ∗ rdFnSpec)))
  · exact hbb0
  · rfl
  · exact hf5
  · exact hlive.get (by live_mem)
  · exact hwf5
  · rfl
  · simp [stdLayoutPointee, p_place, ThinPointer.widen]; rfl
  · exact hlay2
  · intro fr1 blk1 hfr1_fn hfr1_loc hfr1_pop hfr1_nb hfr1_ex hbb1' hlen1' hterm1
    iintro ⟨Hpt5, Hp2a, #Hinb2_v, Hun0, Htok0, Htok1, Hp1, Htok2, Hp2b, Htok_t3, Hpt3, Htok_t4, Hun_t4, Htok_t5, Htok_heap, Hun_heap, Hdst, Hcont, #Hsz_fn, #Hal_fn, #Hrd_fn⟩
    icases hp2_half_split $$ Hp2a with ⟨Hp2a_d, Hp2a_p⟩
    iapply (std_live_wp_call_1_ptr hwide env TermPost tid (fun _ _ => iprop(False)) (callers ++ [caller_fr]) fr1 up blk1
      sizeName stdFnPtrTy .Rust t5 t4 w1 uw1 sizeFn sizePtr pt5 pt4 stdLayoutRefTy stdLayoutRefTy u64Ty sa1
      (.Ptr (p2.widen none)) D1 PreSz PostSz
      hbb1' hlen1' hterm1 (by rw [hfr1_fn]; exact hf5) (by rw [hfr1_loc]; exact hlive.get (by live_mem)) hwf5
      (by iintro ⟨Hd1, #Hinb_d⟩
          ihave Hchk := live_checkValueDeref_ptr_sized (threadWP env TermPost) NoErrPost tid env p_place (.own (Qp.half (Qp.half 1)))
            (stdLayoutVal sz.bytes d) stdLayoutTy (.Ref .Immutable stdLayoutPointee) stdLayoutPointee ⟨16⟩ ⟨3⟩
            rfl (by simp [GlobalEnv.computeSize, p_place, ThinPointer.widen]; rfl) rfl $$ [Hd1 Hinb_d]
          · iframe Hd1 Hinb_d
          iexact Hchk)
      (by rw [hfr1_fn]; exact hf4) (by rw [hfr1_loc]; exact hlive.get (by live_mem))
      hsz_ptr hsz_from hsz_wf hsz_vsz hsz_conv hsz_ret std_abi_self_u64 hsz_args hsz_a1 std_abi_self_ref_layout)
    inext; isplitl [Hun_t4]; { iexact Hun_t4 }; isplitl [Hpt5]; { iexact Hpt5 }
    isplitl [Hp2a_d]; { dsimp only [D1]; iframe Hp2a_d Hinb2_v }
    isplitl [Hp2a_p]; { dsimp only [PreSz]; isplitr; { ipureintro; exact ⟨rfl, hp2_pos, hp2_al, hp2_inb, hd⟩ }; iframe Hp2a_p Hinb2_v }
    isplitr; { iapply Hsz_fn }
    iintro %rv4 ⟨%hrv4, Hp2a_p, _⟩ _ Hp_t4 Hun_t5 ⟨Hp2a_d, _⟩
    subst hrv4; dsimp only [StackFrame.jumpToBlock]
    rw [hfr1_fn, hfr1_loc, hfr1_pop, hfr1_ex]
    std_opt_val_goto hwide hlive hwf4 Hp_t4 hno4 at hbbw1, hf4, hw1
    ihave Hp2a := hp2_half_join $$ [Hp2a_d Hp2a_p]; · iframe Hp2a_d Hp2a_p
    ihave Hp2 := hp2_split $$ [Hp2a Hp2b]; · iframe Hp2a Hp2b
    std_sd_un_hb hlive Htok_t5 Hun_t5 at t5 with hbb1, hf5
    std_sl_hl hlive pt6 id6 hprov6 Htok_t6 Hun_t6 at t6 with hbb1, hf6, hsz_al
    std_sl_hl hlive pt7 id7 hprov7 Htok_t7 Hun_t7 at t7 with hbb1, hf7, hsz_ref
    iapply (live_wp_assign_addrOf_shr_local_uninit hwide (src_ty := stdLayoutTy) (pointee := stdLayoutPointee) (sz := ⟨16⟩) (al := ⟨3⟩))
    { exact hbb1 }; { rfl }; { rfl }; { exact hf7 }; { exact hlive.get (by live_mem) }; { exact hf2 }; { exact hlive.get (by live_mem) }
    { exact hwf7 }; { simp [stdLayoutPointee, ThinPointer.widen]; rfl }; { exact hlay2 }; { exact hpv2_ref }
    inext; isplitl [Hun_t7]; { iexact Hun_t7 }; isplitl [Hp2]; { iexact Hp2 }; isplitl []; { iexact Hinb2_v }
    iintro Hpt7 Hp2a Hp2b #Hinb2'
    let layAl : TupleHeadLayout := { «end» := ⟨8⟩, align := ⟨3⟩, packed_align := none }
    let PostAl : MrValue → IProp GF := fun rv => iprop(⌜rv = stdAlignVal d⌝ ∗
      live_place_pts T env p_place (.own (Qp.half (Qp.half 1))) (stdLayoutVal sz.bytes d) stdLayoutTy ∗
      live_place_inbounds T p_place ⟨16⟩)
    iapply (std_step_opt_validate_ref_sized hwide
      (pref := [.StorageDead t5, .StorageLive t6, .StorageLive t7, .Assign (.Local t7) (.AddrOf (.Local (ln 2)) (.Ref .Immutable stdLayoutPointee))])
      (term := .Call (.Constant (.FnPointer alignName) stdFnPtrTy) .Rust [.InPlace (.Local t7)] (.Local t6) (some w2) uw2)
      (kind := .Regular) (val := val7) (loc := t7)
      (ptr_ty := .Ref .Immutable stdLayoutPointee) (pointee := stdLayoutPointee) (pt_ty := stdLayoutTy)
      (sz := ⟨16⟩) (al := ⟨3⟩) (loc_ptr := pt7) (p := p_place) (dq := .own (Qp.half 1)) (v := stdLayoutVal sz.bytes d)
      (P := iprop(live_place_pts_uninit T env { ptr := ret_ptr.widen none, aligned := true } (.own 1) unitTy ∗
        stackSlotTok T id0 .Stack ret_ptr.addr ⟨0⟩ ⟨0⟩ ∗
        stackSlotTok T id1 .Stack p1.addr (Target.ptrSize T) (Target.ptrAlign T) ∗
        live_place_pts T env { ptr := p1.widen none, aligned := true } (.own 1) (.Ptr (ptr.widen none)) stdNonNullThinTy ∗
        stackSlotTok T id2 .Stack p2.addr ⟨16⟩ ⟨3⟩ ∗
        live_place_pts T env p_place (.own (Qp.half 1)) (stdLayoutVal sz.bytes d) stdLayoutTy ∗
        stackSlotTok T id3 .Stack pt3.addr (Target.ptrSize T) (Target.ptrAlign T) ∗
        live_place_pts T env { ptr := pt3.widen none, aligned := true } (.own 1) (.Ptr (ptr.widen none)) stdNonNullThinTy ∗
        stackSlotTok T id4 .Stack pt4.addr (Size.fromBytesConst 8) (min { log2 := (Size.fromBytesConst 8).bytes.toNat.log2 } (Target.intMaxAlign T)) ∗
        live_place_pts T env { ptr := pt4.widen none, aligned := true } (.own 1) (.Int sz.bytes) u64Ty ∗
        stackSlotTok T id6 .Stack pt6.addr (layAl.end.alignTo layAl.align) layAl.align ∗
        live_place_pts_uninit T env { ptr := pt6.widen none, aligned := true } (.own 1) stdAlignTy ∗
        stackSlotTok T id7 .Stack pt7.addr (Target.ptrSize T) (Target.ptrAlign T) ∗
        stackSlotTok T aid .Heap ptr.addr sz al ∗
        live_place_pts_uninit T env { ptr := ptr.widen none, aligned := true } (.own 1) elemTy ∗
        live_place_pts_uninit T env { ptr := caller_ret_ptr.widen none, aligned := true } (.own 1) unitTy ∗
        (∀ ret_val caller_th', ⌜({ stack := callers ++ [caller_fr], state := .Enabled, unwind_payloads := up } : Thread (BasicMem T)).jumpToBlock nb = .ret caller_th'⌝ -∗
          ⌜ret_val = .Tuple []⌝ -∗ live_place_pts T env { ptr := caller_ret_ptr.widen none, aligned := true } (.own 1) ret_val unitTy -∗ threadWP env TermPost tid caller_th') ∗
        alFnSpec ∗ rdFnSpec)))
    · exact hbb1
    · rfl
    · exact hf7
    · exact hlive.get (by live_mem)
    · exact hwf7
    · rfl
    · simp [stdLayoutPointee, p_place, ThinPointer.widen]; rfl
    · exact hlay2
    · intro fr2 blk2 hfr2_fn hfr2_loc hfr2_pop hfr2_nb hfr2_ex hbb2' hlen2' hterm2
      iintro ⟨Hpt7, Hp2a, #Hinb2_v2, Hun0, Htok0, Htok1, Hp1, Htok2, Hp2b, Htok_t3, Hpt3, Htok_t4, Hp_t4, Htok_t6, Hun_t6, Htok_t7, Htok_heap, Hun_heap, Hdst, Hcont, #Hal_fn, #Hrd_fn⟩
      icases hp2_half_split $$ Hp2a with ⟨Hp2a_d, Hp2a_p⟩
      iapply (std_live_wp_call_1_ptr hwide env TermPost tid (fun _ _ => iprop(False)) (callers ++ [caller_fr]) fr2 up blk2
        alignName stdFnPtrTy .Rust t7 t6 w2 uw2 alignFn alignPtr pt7 pt6 stdLayoutRefTy stdLayoutRefTy stdAlignTy aa1
        (.Ptr (p2.widen none)) D1 PreSz PostAl
        hbb2' hlen2' hterm2 (by rw [hfr2_fn]; exact hf7) (by rw [hfr2_loc]; exact hlive.get (by live_mem)) hwf7
        (by iintro ⟨Hd1, #Hinb_d⟩
            ihave Hchk := live_checkValueDeref_ptr_sized (threadWP env TermPost) NoErrPost tid env p_place (.own (Qp.half (Qp.half 1)))
              (stdLayoutVal sz.bytes d) stdLayoutTy (.Ref .Immutable stdLayoutPointee) stdLayoutPointee ⟨16⟩ ⟨3⟩
              rfl (by simp [GlobalEnv.computeSize, p_place, ThinPointer.widen]; rfl) rfl $$ [Hd1 Hinb_d]
            · iframe Hd1 Hinb_d
            iexact Hchk)
        (by rw [hfr2_fn]; exact hf6) (by rw [hfr2_loc]; exact hlive.get (by live_mem))
        hal_ptr hal_from hal_wf hal_vsz hal_conv hal_ret std_abi_self_align hal_args hal_a1 std_abi_self_ref_layout)
      inext; isplitl [Hun_t6]; { iexact Hun_t6 }; isplitl [Hpt7]; { iexact Hpt7 }
      isplitl [Hp2a_d]; { dsimp only [D1]; iframe Hp2a_d Hinb2_v2 }
      isplitl [Hp2a_p]; { dsimp only [PreSz]; isplitr; { ipureintro; exact ⟨rfl, hp2_pos, hp2_al, hp2_inb, hd⟩ }; iframe Hp2a_p Hinb2_v2 }
      isplitr; { iapply Hal_fn }
      iintro %rv6 ⟨%hrv6, Hp2a_p, _⟩ _ Hp_t6 Hun_t7 ⟨Hp2a_d, _⟩
      subst hrv6; dsimp only [StackFrame.jumpToBlock]
      rw [hfr2_fn, hfr2_loc, hfr2_pop, hfr2_ex]
      std_opt_val_goto hwide hlive hwf6 Hp_t6 stdAlignTy_hasNoSafePtrs at hbbw2, hf6, hw2
      ihave Hp2a := hp2_half_join $$ [Hp2a_d Hp2a_p]; · iframe Hp2a_d Hp2a_p
      ihave Hp2 := hp2_split $$ [Hp2a Hp2b]; · iframe Hp2a Hp2b
      std_sd_un_hb hlive Htok_t7 Hun_t7 at t7 with hbb2, hf7
      iapply (std_live_wp_call_3 hwide (Pre := rdPre) (Post := fun rv => iprop(⌜rv = .Tuple []⌝)))
      { exact hbb2 }; { rfl }; { rfl }; { exact hf3 }; { exact hlive.get (by live_mem) }; { exact hwf3 }; { exact stdNonNullThinTy_hasNoSafePtrs }
      { exact hf4 }; { exact hlive.get (by live_mem) }; { exact hwf4 }; { exact hno4 }
      { exact hf6 }; { exact hlive.get (by live_mem) }; { exact hwf6 }; { exact stdAlignTy_hasNoSafePtrs }
      { exact hf0 }; { exact hlive.get (by live_mem) }; { exact hrd_ptr }; { exact hrd_from }; { exact hrd_wf }; { exact hrd_vsz }
      { exact hrd_conv }; { exact hrd_ret }; { exact std_abi_self_unit }; { exact hrd_args }
      { exact hrd_a1 }; { exact std_abi_self_nonNull .None (Or.inl rfl) }
      { exact hrd_a2 }; { exact std_abi_self_u64 }
      { exact hrd_a3 }; { exact std_abi_self_align }
      inext; isplitl [Hun0]; { iexact Hun0 }; isplitl [Hpt3]; { iexact Hpt3 }; isplitl [Hp_t4]; { iexact Hp_t4 }; isplitl [Hp_t6]; { iexact Hp_t6 }
      isplitl [Htok_heap Hun_heap]; { dsimp only [rdPre]; isplitr; { ipureintro; rfl }; iframe Htok_heap Hun_heap }
      isplitr; { iexact Hrd_fn }
      iintro %rv0 %hrv0 _ Hp0 Hun_t3 Hun_t4 Hun_t6; subst hrv0
      dsimp only [StackFrame.jumpToBlock]
      std_opt_val_goto hwide hlive hwf0 Hp0 hno0 at hbbw3, hf0, hw3
      std_sd_un_hb hlive Htok_t6 Hun_t6 at t6 with hbb3, hf6
      std_sd_un_hb hlive Htok_t4 Hun_t4 at t4 with hbb3, hf4
      std_sd_un_hb hlive Htok_t3 Hun_t3 at t3 with hbb3, hf3
      iapply (std_return_fn_2 hwide (callers := callers) (caller_fr := caller_fr)
        (bound := ln 3) (r := ln 0) (a1 := ln 1) (a2 := ln 2)
        (ret_ty := unitTy) (ty1 := stdNonNullThinTy) (ty2 := stdLayoutTy)
        (ret_val := .Tuple []) (v1 := .Ptr (ptr.widen none)) (v2 := stdLayoutVal sz.bytes d)
        (ret_id := id0) (id1 := id1) (id2 := id2)
        (ret_sz := ⟨0⟩) (sz1 := Target.ptrSize T) (sz2 := ⟨16⟩)
        (ret_al := ⟨0⟩) (al1 := Target.ptrAlign T) (al2 := ⟨3⟩) (Post := fun rv => iprop(⌜rv = .Tuple []⌝)))
      { rfl }; { exact hbb3 }; { rfl }; { rfl }; { exact hret }
      { decide }; { decide }
      { exact hlive }; { exact hf0 }; { exact hf1 }; { exact hf2 }
      { exact hprov0 }; { exact hprov1 }; { exact hprov2 }
      { exact hlay0 }; { exact hlay1 }; { exact hlay2 }; { exact hwf0 }; { exact hno0 }
      isplitl [Htok0]; { iexact Htok0 }; isplitl [Hp0]; { iexact Hp0 }
      isplitl [Htok1]; { iexact Htok1 }; isplitl [Hp1]; { iexact Hp1 }
      isplitl [Htok2]; { iexact Htok2 }; isplitl [Hp2]; { iexact Hp2 }
      isplitl [Hdst]; { iexact Hdst }; isplitl [Hcont]; { iexact Hcont }
      ipureintro; rfl
    · iframe Hpt7 Hp2a Hinb2_v Hun0 Htok0 Htok1 Hp1 Htok2 Hp2b Htok_t3 Hpt3 Htok_t4 Hp_t4 Htok_t6 Hun_t6 Htok_t7 Htok_heap Hun_heap Hdst Hcont Hal_fn Hrd_fn
  · iframe Hpt5 Hp2a Hinb2 Hun0 Htok0 Htok1 Hp1 Htok2 Hp2b Htok_t3 Hpt3 Htok_t4 Hun_t4 Htok_t5 Htok_heap Hun_heap Hdst Hcont Hsz_fn Hal_fn Hrd_fn

/-- `Global::deallocate::deallocate_impl_runtime` for non-ZST `0 < sz.bytes`. -/
theorem std_live_fn_spec_deallocateImplRuntime {T : Type} [Target T] (hwide : Target.WidePtrWf T)
    (hptrSize : Target.ptrSize T = Size.fromBytesConst 8)
    {hlc : HasLC} {GF : BundledGFunctors} [InvGS_gen hlc GF] [BasicMemGS T GF] [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF]
    (env : GlobalEnv (BasicMem T)) (TermPost : TerminationInfo → IProp GF)
    (func sizeFn dnFn : Function) (sizeName dnName : FnName) (sizePtr dnPtr : ThinPointer (BasicProvenance Unit))
    (t3 t4 t5 t6 t7 : LocalName)
    (b0 wSize bLoopEnter bLoopHead bNz bJoinSw wDealloc bAfterCall bAfterLoop : BbName)
    (wSize_stmts wDealloc_stmts bAfterLoop_stmts : List Statement) (uwSize uwDealloc : Option BbName)
    (swCases : SpecMap Int BbName) (swFallback : BbName) (val5 : Bool)
    (aid : AllocId) (ptr : ThinPointer (BasicProvenance Unit))
    (elemTy : Ty) (sz : Size) (al : Align) (d : Int) (hsz_pos : 0 < sz.bytes) (hd : IsValidStdAlign d)
    (hsw_tgt : (swCases.get 1).getD swFallback = bNz)
    (hwf_fn : func.Wf T env.prog) (hstart : func.start = b0) (hargs : func.args = [ln 1, ln 2]) (hret : func.ret = ln 0)
    (ht_ge : ∀ t ∈ [t3, t4, t5, t6, t7], compare (ln 3) t ≠ .gt)
    (ht_nodup : [ln 0, ln 1, ln 2, t3, t4, t5, t6, t7].Nodup)
    (hf0 : func.locals.get (ln 0) = some unitTy) (hf1 : func.locals.get (ln 1) = some stdNonNullThinTy)
    (hf2 : func.locals.get (ln 2) = some stdLayoutTy) (hf3 : func.locals.get t3 = some .Bool)
    (hf4 : func.locals.get t4 = some u64Ty) (hf5 : func.locals.get t5 = some stdLayoutRefTy)
    (hf6 : func.locals.get t6 = some stdNonNullThinTy) (hf7 : func.locals.get t7 = some stdLayoutTy)
    (hbb0 : func.blocks.get b0 = some
      { statements := [.Validate (.Local (ln 1)) true, .Validate (.Local (ln 2)) true,
          .StorageLive t3, .StorageLive t4, .StorageLive t5, .Assign (.Local t5) (.AddrOf (.Local (ln 2)) (.Ref .Immutable stdLayoutPointee))] ++
          (if val5 then [.Validate (.Local t5) false] else []),
        terminator := .Call (.Constant (.FnPointer sizeName) stdFnPtrTy) .Rust [.InPlace (.Local t5)] (.Local t4) (some wSize) uwSize, kind := .Regular })
    (hbbWSize : func.blocks.get wSize = some ⟨wSize_stmts, .Goto bLoopEnter, .Regular⟩)
    (hwSize : wSize_stmts = [] ∨ wSize_stmts = [.Validate (.Local t4) false])
    (hbbLoopEnter : func.blocks.get bLoopEnter = some ⟨[], .Goto bLoopHead, .Regular⟩)
    (hbbLoopHead : func.blocks.get bLoopHead = some
      { statements := [.StorageDead t5, .Assign (.Local t3) (.BinOp (.Rel .Ne) (.Load (.Local t4)) (.Constant (.Int 0) u64Ty))],
        terminator := .Switch (.UnOp (.Cast (.Transmute (.Int u8IntTy))) (.Load (.Local t3))) swCases swFallback, kind := .Regular })
    (hbbNz : func.blocks.get bNz = some ⟨[], .Goto bJoinSw, .Regular⟩)
    (hbbJoinSw : func.blocks.get bJoinSw = some
      { statements := [.StorageDead t4, .StorageLive t6, .Assign (.Local t6) (.Load (.Local (ln 1))),
          .StorageLive t7, .Assign (.Local t7) (.Load (.Local (ln 2)))],
        terminator := .Call (.Constant (.FnPointer dnName) stdFnPtrTy) .Rust [.InPlace (.Local t6), .InPlace (.Local t7)] (.Local (ln 0)) (some wDealloc) uwDealloc, kind := .Regular })
    (hbbWDealloc : func.blocks.get wDealloc = some ⟨wDealloc_stmts, .Goto bAfterCall, .Regular⟩)
    (hwDealloc : wDealloc_stmts = [] ∨ wDealloc_stmts = [.Validate (.Local (ln 0)) false])
    (hbbAfterCall : func.blocks.get bAfterCall = some ⟨[.StorageDead t7, .StorageDead t6], .Goto bAfterLoop, .Regular⟩)
    (hbbAfterLoop : func.blocks.get bAfterLoop = some ⟨bAfterLoop_stmts, .Return, .Regular⟩)
    (hbAfterLoop : bAfterLoop_stmts = [] ∨ bAfterLoop_stmts = [.StorageDead t3])
    (hsz_ptr : env.fn_ptrs.get sizeName = some sizePtr) (hsz_from : (env.fnFromPtr (.Ptr (sizePtr.widen none))).run = .ret (.ok sizeFn))
    (hsz_wf : Function.Wf T sizeFn env.prog) (hsz_vsz : Function.localsValidSize T sizeFn = true)
    (hsz_conv : CallingConvention.Rust = sizeFn.calling_convention) (hsz_ret : sizeFn.locals.get sizeFn.ret = some u64Ty)
    (hsz_args : ∃ a1, sizeFn.args = [a1] ∧ sizeFn.locals.get a1 = some stdLayoutRefTy)
    (hdn_ptr : env.fn_ptrs.get dnName = some dnPtr) (hdn_from : (env.fnFromPtr (.Ptr (dnPtr.widen none))).run = .ret (.ok dnFn))
    (hdn_wf : Function.Wf T dnFn env.prog) (hdn_vsz : Function.localsValidSize T dnFn = true)
    (hdn_conv : CallingConvention.Rust = dnFn.calling_convention) (hdn_ret : dnFn.locals.get dnFn.ret = some unitTy)
    (hdn_args : ∃ a1 a2, dnFn.args = [a1, a2] ∧ dnFn.locals.get a1 = some stdNonNullThinTy ∧ dnFn.locals.get a2 = some stdLayoutTy) :
    let dnPre : SpecList (MrValue × Ty) → IProp GF := fun args => iprop(
      ⌜args = [(.Ptr (ptr.widen none), stdNonNullThinTy), (stdLayoutVal sz.bytes d, stdLayoutTy)]⌝ ∗
      stackSlotTok T aid .Heap ptr.addr sz al ∗
      live_place_pts_uninit T env { ptr := ptr.widen none, aligned := true } (.own 1) elemTy)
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
    live_fn_spec env TermPost dnFn dnPre (fun rv => iprop(⌜rv = .Tuple []⌝)) ⊢
      live_fn_spec env TermPost func dnPre (fun rv => iprop(⌜rv = .Tuple []⌝)) := by
  intro dnPre
  have ht3_ge := ht_ge t3 (by simp); have ht4_ge := ht_ge t4 (by simp); have ht5_ge := ht_ge t5 (by simp)
  have ht6_ge := ht_ge t6 (by simp); have ht7_ge := ht_ge t7 (by simp)
  have hne03 := std_nodup_get_ne ht_nodup 0 3; have hne13 := std_nodup_get_ne ht_nodup 1 3; have hne23 := std_nodup_get_ne ht_nodup 2 3
  have hne04 := std_nodup_get_ne ht_nodup 0 4; have hne14 := std_nodup_get_ne ht_nodup 1 4; have hne24 := std_nodup_get_ne ht_nodup 2 4; have hne34 := std_nodup_get_ne ht_nodup 3 4
  have hne05 := std_nodup_get_ne ht_nodup 0 5; have hne15 := std_nodup_get_ne ht_nodup 1 5; have hne25 := std_nodup_get_ne ht_nodup 2 5; have hne35 := std_nodup_get_ne ht_nodup 3 5; have hne45 := std_nodup_get_ne ht_nodup 4 5
  have hne06 := std_nodup_get_ne ht_nodup 0 6; have hne16 := std_nodup_get_ne ht_nodup 1 6; have hne26 := std_nodup_get_ne ht_nodup 2 6; have hne36 := std_nodup_get_ne ht_nodup 3 6
  have hne07 := std_nodup_get_ne ht_nodup 0 7; have hne17 := std_nodup_get_ne ht_nodup 1 7; have hne27 := std_nodup_get_ne ht_nodup 2 7; have hne37 := std_nodup_get_ne ht_nodup 3 7; have hne67 := std_nodup_get_ne ht_nodup 6 7
  have hwf0 : unitTy.Wf T env.prog := (Function.wf_locals_get hwf_fn hf0).1
  have hwf1 : stdNonNullThinTy.Wf T env.prog := (Function.wf_locals_get hwf_fn hf1).1
  have hwf2 : stdLayoutTy.Wf T env.prog := (Function.wf_locals_get hwf_fn hf2).1
  have hwf3 : Ty.Bool.Wf T env.prog := (Function.wf_locals_get hwf_fn hf3).1
  have hwf4 : u64Ty.Wf T env.prog := (Function.wf_locals_get hwf_fn hf4).1
  have hwf5 : stdLayoutRefTy.Wf T env.prog := (Function.wf_locals_get hwf_fn hf5).1
  have hwf6 : stdNonNullThinTy.Wf T env.prog := (Function.wf_locals_get hwf_fn hf6).1
  have hwf7 : stdLayoutTy.Wf T env.prog := (Function.wf_locals_get hwf_fn hf7).1
  have hno0 : unitTy.hasNoSafePtrs = true := by simp [unitTy, Ty.hasNoSafePtrs, Ty.hasNoSafePtrsFields.eq_def]
  have hno4 : u64Ty.hasNoSafePtrs = true := by simp [u64Ty, Ty.hasNoSafePtrs]
  have hlay0 : unitTy.layout? T = some (.Sized ⟨0⟩ ⟨0⟩) := rfl
  have hlay1 : stdNonNullThinTy.layout? T = some (.Sized (Target.ptrSize T) (Target.ptrAlign T)) := rfl
  have hlay2 : stdLayoutTy.layout? T = some (.Sized ⟨16⟩ ⟨3⟩) := rfl
  have hsz_b := ty_wf_layout_sized_validSize T env.prog .Bool ⟨1⟩ ⟨0⟩ hwf3 rfl
  have hsz_8 := ty_wf_layout_sized_validSize T env.prog u64Ty ⟨8⟩ _ hwf4 rfl
  have hsz_ref := ty_wf_layout_sized_validSize T env.prog stdLayoutRefTy (Target.ptrSize T) (Target.ptrAlign T) hwf5 (by unfold stdLayoutRefTy shrRefTy Ty.layout?; rfl)
  have hsz_nn := ty_wf_layout_sized_validSize T env.prog stdNonNullThinTy (Target.ptrSize T) (Target.ptrAlign T) hwf6 hlay1
  have hsz_lay := ty_wf_layout_sized_validSize T env.prog stdLayoutTy ⟨16⟩ ⟨3⟩ hwf7 hlay2
  rcases hsz_args with ⟨sa1, hsz_args, hsz_a1⟩
  rcases hdn_args with ⟨da1, da2, hdn_args, hdn_a1, hdn_a2⟩
  apply std_live_fn_spec_ctx_intro
  refine std_enter_fn_2 env TermPost func (ln 3) (ln 1) (ln 2) unitTy stdNonNullThinTy stdLayoutTy _ _ _ _ _ _ _ _
    hargs (by rw [hret]; exact hf0) hf1 hf2 (by rw [hret]; decide) (by decide) (by decide)
    (by rw [hret]; decide) (by rw [hret]; decide) (by decide) hlay0 hlay1 hlay2 ?_
  intro tid callers caller_fr nb ub caller_ret_ptr up fr_locals ret_ptr p1 p2 id0 id1 id2 v1 v2 ty1 ty2
    fr hlive hprov0 hprov1 hprov2 _ _ _ _ _ hp2_pos hp2_al hp2_inb
  iintro ⟨⟨⟨#Hsz_fn, #Hdn_fn⟩, ⟨%hpre, Htok_heap, Hun_heap⟩⟩, Htok0, Hun0, Htok1, Hp1, Htok2, Hp2, Hdst, Hcont⟩
  injection hpre with hv1 hrest; injection hrest with hv2 _
  injection hv1 with hv1_eq hty1_eq; injection hv2 with hv2_eq hty2_eq
  subst hv1_eq; subst hty1_eq; subst hv2_eq; subst hty2_eq
  dsimp only [fr]; rw [hstart]; rw [hret] at hlive
  have hrl0 : func.locals.get func.ret = some unitTy := by rw [hret]; exact hf0
  std_val_hb hwide hlive hwf1 Hp1 stdNonNullThinTy_hasNoSafePtrs at hbb0, hf1
  std_val_hb hwide hlive hwf2 Hp2 stdLayoutTy_hasNoSafePtrs at hbb0, hf2
  std_sl_hl hlive pt3 id3 hprov3 Htok_t3 Hun_t3 at t3 with hbb0, hf3, hsz_b
  std_sl_hl hlive pt4 id4 hprov4 Htok_t4 Hun_t4 at t4 with hbb0, hf4, hsz_8
  std_sl_hl hlive pt5 id5 hprov5 Htok_t5 Hun_t5 at t5 with hbb0, hf5, hsz_ref
  have hpv2_ref := std_ptr_valid_layoutRef (GF := GF) hptrSize env p2 hp2_pos hp2_al hp2_inb
  have hp2_thin : ({ addr := p2.addr, provenance := some (id2, ()) } : ThinPointer (BasicProvenance Unit)) = p2 := by
    cases p2; simp at hprov2; subst hprov2; rfl
  icases stackSlotTok_to_live_place_inbounds id2 .Stack p2.addr ⟨16⟩ ⟨3⟩ $$ Htok2 with ⟨Htok2, #Hinb2_raw⟩
  have hinb2_cast :
      live_place_inbounds (GF := GF) T { ptr := ({ addr := p2.addr, provenance := some (id2, ()) } : ThinPointer (BasicProvenance Unit)).widen none, aligned := true } ⟨16⟩ ⊢
      live_place_inbounds (GF := GF) T { ptr := p2.widen none, aligned := true } ⟨16⟩ := by rw [hp2_thin]
  ihave #Hinb2 := hinb2_cast $$ Hinb2_raw
  iapply (live_wp_assign_addrOf_shr_local_uninit hwide (src_ty := stdLayoutTy) (pointee := stdLayoutPointee) (sz := ⟨16⟩) (al := ⟨3⟩))
  { exact hbb0 }; { rfl }; { rfl }; { exact hf5 }; { exact hlive.get (by live_mem) }; { exact hf2 }; { exact hlive.get (by live_mem) }
  { exact hwf5 }; { simp [stdLayoutPointee, ThinPointer.widen]; rfl }; { exact hlay2 }; { exact hpv2_ref }
  inext; isplitl [Hun_t5]; { iexact Hun_t5 }; isplitl [Hp2]; { iexact Hp2 }; isplitl []; { iexact Hinb2 }
  iintro Hpt5 Hp2a Hp2b _
  let p_place : MrPlace := { ptr := p2.widen none, aligned := true }
  have hp2_split := (std_live_place_pts_split_half (GF := GF) env p_place (stdLayoutVal sz.bytes d) stdLayoutTy).mpr
  have hp2_half_split := (std_live_place_pts_split_qhalf (GF := GF) env p_place (stdLayoutVal sz.bytes d) stdLayoutTy).mp
  have hp2_half_join := (std_live_place_pts_split_qhalf (GF := GF) env p_place (stdLayoutVal sz.bytes d) stdLayoutTy).mpr
  let D1 : IProp GF := iprop(live_place_pts T env p_place (.own (Qp.half (Qp.half 1))) (stdLayoutVal sz.bytes d) stdLayoutTy ∗ live_place_inbounds T p_place ⟨16⟩)
  let PreSz : SpecList (MrValue × Ty) → IProp GF := fun args => iprop(⌜args = [(Value.Ptr (p2.widen none), stdLayoutRefTy)] ∧
      0 < p2.addr ∧ (⟨3⟩ : Align).isAligned p2.addr = true ∧
      SpecInt.inBounds (p2.addr + 16) .Unsigned (Target.ptrSize T) = true ∧ IsValidStdAlign d⌝ ∗
    live_place_pts T env p_place (.own (Qp.half (Qp.half 1))) (stdLayoutVal sz.bytes d) stdLayoutTy ∗
    live_place_inbounds T p_place ⟨16⟩)
  let PostSz : MrValue → IProp GF := fun rv => iprop(⌜rv = .Int sz.bytes⌝ ∗
    live_place_pts T env p_place (.own (Qp.half (Qp.half 1))) (stdLayoutVal sz.bytes d) stdLayoutTy ∗
    live_place_inbounds T p_place ⟨16⟩)
  let szFnSpec : IProp GF := iprop(∀ (p : ThinPointer (BasicProvenance Unit)) (dq : DFrac),
    live_fn_spec env TermPost sizeFn
      (fun args => iprop(⌜args = [(.Ptr (p.widen none), stdLayoutRefTy)] ∧
          0 < p.addr ∧ (⟨3⟩ : Align).isAligned p.addr = true ∧
          SpecInt.inBounds (p.addr + 16) .Unsigned (Target.ptrSize T) = true ∧ IsValidStdAlign d⌝ ∗
        live_place_pts T env { ptr := p.widen none, aligned := true } dq (stdLayoutVal sz.bytes d) stdLayoutTy ∗
        live_place_inbounds T { ptr := p.widen none, aligned := true } ⟨16⟩))
      (fun rv => iprop(⌜rv = .Int sz.bytes⌝ ∗
        live_place_pts T env { ptr := p.widen none, aligned := true } dq (stdLayoutVal sz.bytes d) stdLayoutTy ∗
        live_place_inbounds T { ptr := p.widen none, aligned := true } ⟨16⟩)))
  let dnFnSpec : IProp GF := live_fn_spec env TermPost dnFn dnPre (fun rv => iprop(⌜rv = .Tuple []⌝))
  iapply (std_step_opt_validate_ref_sized hwide
    (pref := [.Validate (.Local (ln 1)) true, .Validate (.Local (ln 2)) true,
      .StorageLive t3, .StorageLive t4, .StorageLive t5, .Assign (.Local t5) (.AddrOf (.Local (ln 2)) (.Ref .Immutable stdLayoutPointee))])
    (term := .Call (.Constant (.FnPointer sizeName) stdFnPtrTy) .Rust [.InPlace (.Local t5)] (.Local t4) (some wSize) uwSize)
    (kind := .Regular) (val := val5) (loc := t5)
    (ptr_ty := .Ref .Immutable stdLayoutPointee) (pointee := stdLayoutPointee) (pt_ty := stdLayoutTy)
    (sz := ⟨16⟩) (al := ⟨3⟩) (loc_ptr := pt5) (p := p_place) (dq := .own (Qp.half 1)) (v := stdLayoutVal sz.bytes d)
    (P := iprop(live_place_pts_uninit T env { ptr := ret_ptr.widen none, aligned := true } (.own 1) unitTy ∗
      stackSlotTok T id0 .Stack ret_ptr.addr ⟨0⟩ ⟨0⟩ ∗
      stackSlotTok T id1 .Stack p1.addr (Target.ptrSize T) (Target.ptrAlign T) ∗
      live_place_pts T env { ptr := p1.widen none, aligned := true } (.own 1) (.Ptr (ptr.widen none)) stdNonNullThinTy ∗
      stackSlotTok T id2 .Stack p2.addr ⟨16⟩ ⟨3⟩ ∗
      live_place_pts T env p_place (.own (Qp.half 1)) (stdLayoutVal sz.bytes d) stdLayoutTy ∗
      stackSlotTok T id3 .Stack pt3.addr (Size.fromBytesConst 1) Align.ONE ∗
      live_place_pts_uninit T env { ptr := pt3.widen none, aligned := true } (.own 1) .Bool ∗
      stackSlotTok T id4 .Stack pt4.addr (Size.fromBytesConst 8) (min { log2 := (Size.fromBytesConst 8).bytes.toNat.log2 } (Target.intMaxAlign T)) ∗
      live_place_pts_uninit T env { ptr := pt4.widen none, aligned := true } (.own 1) u64Ty ∗
      stackSlotTok T id5 .Stack pt5.addr (Target.ptrSize T) (Target.ptrAlign T) ∗
      stackSlotTok T aid .Heap ptr.addr sz al ∗
      live_place_pts_uninit T env { ptr := ptr.widen none, aligned := true } (.own 1) elemTy ∗
      live_place_pts_uninit T env { ptr := caller_ret_ptr.widen none, aligned := true } (.own 1) unitTy ∗
      (∀ ret_val caller_th', ⌜({ stack := callers ++ [caller_fr], state := .Enabled, unwind_payloads := up } : Thread (BasicMem T)).jumpToBlock nb = .ret caller_th'⌝ -∗
        ⌜ret_val = .Tuple []⌝ -∗ live_place_pts T env { ptr := caller_ret_ptr.widen none, aligned := true } (.own 1) ret_val unitTy -∗ threadWP env TermPost tid caller_th') ∗
      szFnSpec ∗ dnFnSpec)))
  · exact hbb0
  · rfl
  · exact hf5
  · exact hlive.get (by live_mem)
  · exact hwf5
  · rfl
  · simp [stdLayoutPointee, p_place, ThinPointer.widen]; rfl
  · exact hlay2
  · intro fr1 blk1 hfr1_fn hfr1_loc hfr1_pop hfr1_nb hfr1_ex hbb1' hlen1' hterm1
    iintro ⟨Hpt5, Hp2a, #Hinb2_v, Hun0, Htok0, Htok1, Hp1, Htok2, Hp2b, Htok_t3, Hun_t3, Htok_t4, Hun_t4, Htok_t5, Htok_heap, Hun_heap, Hdst, Hcont, #Hsz_fn, #Hdn_fn⟩
    icases hp2_half_split $$ Hp2a with ⟨Hp2a_d, Hp2a_p⟩
    iapply (std_live_wp_call_1_ptr hwide env TermPost tid (fun _ _ => iprop(False)) (callers ++ [caller_fr]) fr1 up blk1
      sizeName stdFnPtrTy .Rust t5 t4 wSize uwSize sizeFn sizePtr pt5 pt4 stdLayoutRefTy stdLayoutRefTy u64Ty sa1
      (.Ptr (p2.widen none)) D1 PreSz PostSz
      hbb1' hlen1' hterm1 (by rw [hfr1_fn]; exact hf5) (by rw [hfr1_loc]; exact hlive.get (by live_mem)) hwf5
      (by iintro ⟨Hd1, #Hinb_d⟩
          ihave Hchk := live_checkValueDeref_ptr_sized (threadWP env TermPost) NoErrPost tid env p_place (.own (Qp.half (Qp.half 1)))
            (stdLayoutVal sz.bytes d) stdLayoutTy (.Ref .Immutable stdLayoutPointee) stdLayoutPointee ⟨16⟩ ⟨3⟩
            rfl (by simp [GlobalEnv.computeSize, p_place, ThinPointer.widen]; rfl) rfl $$ [Hd1 Hinb_d]
          · iframe Hd1 Hinb_d
          iexact Hchk)
      (by rw [hfr1_fn]; exact hf4) (by rw [hfr1_loc]; exact hlive.get (by live_mem))
      hsz_ptr hsz_from hsz_wf hsz_vsz hsz_conv hsz_ret std_abi_self_u64 hsz_args hsz_a1 std_abi_self_ref_layout)
    inext; isplitl [Hun_t4]; { iexact Hun_t4 }; isplitl [Hpt5]; { iexact Hpt5 }
    isplitl [Hp2a_d]; { dsimp only [D1]; iframe Hp2a_d Hinb2_v }
    isplitl [Hp2a_p]; { dsimp only [PreSz]; isplitr; { ipureintro; exact ⟨rfl, hp2_pos, hp2_al, hp2_inb, hd⟩ }; iframe Hp2a_p Hinb2_v }
    isplitr; { iapply Hsz_fn }
    iintro %rv4 ⟨%hrv4, Hp2a_p, _⟩ _ Hp_t4 Hun_t5 ⟨Hp2a_d, _⟩
    subst hrv4; dsimp only [StackFrame.jumpToBlock]
    rw [hfr1_fn, hfr1_loc, hfr1_pop, hfr1_ex]
    std_opt_val_goto hwide hlive hwf4 Hp_t4 hno4 at hbbWSize, hf4, hwSize
    ihave Hp2a := hp2_half_join $$ [Hp2a_d Hp2a_p]; · iframe Hp2a_d Hp2a_p
    ihave Hp2 := hp2_split $$ [Hp2a Hp2b]; · iframe Hp2a Hp2b
    std_goto_hb hbbLoopEnter
    std_sd_un_hb hlive Htok_t5 Hun_t5 at t5 with hbbLoopHead, hf5
    have hrel_ne : @GlobalEnv.evalRelOp (BasicProvenance Unit) .Ne (compare sz.bytes 0) = (.Bool true, .Bool) := by
      simp [GlobalEnv.evalRelOp, Int.compare_eq_gt.mpr hsz_pos]
    iapply (std_live_wp_assign_relop_int_zero_uninit hwide)
    { exact hbbLoopHead }; { rfl }; { rfl }; { exact hf3 }; { exact hlive.get (by live_mem) }
    { exact hf4 }; { exact hlive.get (by live_mem) }; { exact hwf3 }; { exact hwf4 }; { decide }; { exact hrel_ne }
    inext; isplitl [Hun_t3]; { iexact Hun_t3 }; isplitl [Hp_t4]; { iexact Hp_t4 }; iintro Hpt3 Hp_t4
    iapply (std_live_wp_switch_bool_transmute (R := iprop(emp)))
    { exact hbbLoopHead }; { rfl }; { rfl }; { exact hf3 }; { exact hlive.get (by live_mem) }; { exact hwf3 }
    inext; isplitl [Hpt3]; { iexact Hpt3 }; isplitl []; { iempintro }; iintro Hpt3 _
    dsimp only [StackFrame.jumpToBlock]
    rw [show (swCases.get (if true then 1 else 0)).getD swFallback = bNz from hsw_tgt]
    std_goto_hb hbbNz
    std_sd_hb hlive Htok_t4 Hp_t4 at t4 with hbbJoinSw, hf4
    std_sl_hl hlive pt6 id6 hprov6 Htok_t6 Hun_t6 at t6 with hbbJoinSw, hf6, hsz_nn
    std_load_un_hb hwide hlive Hun_t6 Hp1 Hpt6 with hbbJoinSw, hf6, hf1, hwf1, stdNonNullThinTy_hasNoSafePtrs
    std_sl_hl hlive pt7 id7 hprov7 Htok_t7 Hun_t7 at t7 with hbbJoinSw, hf7, hsz_lay
    std_load_un_hb hwide hlive Hun_t7 Hp2 Hpt7 with hbbJoinSw, hf7, hf2, hwf2, stdLayoutTy_hasNoSafePtrs
    iapply (std_live_wp_call_2 hwide (Pre := dnPre) (Post := fun rv => iprop(⌜rv = .Tuple []⌝)))
    { exact hbbJoinSw }; { rfl }; { rfl }; { exact hf6 }; { exact hlive.get (by live_mem) }; { exact hwf6 }; { exact stdNonNullThinTy_hasNoSafePtrs }
    { exact hf7 }; { exact hlive.get (by live_mem) }; { exact hwf7 }; { exact stdLayoutTy_hasNoSafePtrs }
    { exact hf0 }; { exact hlive.get (by live_mem) }; { exact hdn_ptr }; { exact hdn_from }; { exact hdn_wf }; { exact hdn_vsz }
    { exact hdn_conv }; { exact hdn_ret }; { exact std_abi_self_unit }; { exact hdn_args }
    { exact hdn_a1 }; { exact hdn_a2 }; { exact std_abi_self_nonNull .None (Or.inl rfl) }; { exact std_abi_self_layout }
    inext; isplitl [Hun0]; { iexact Hun0 }; isplitl [Hpt6]; { iexact Hpt6 }; isplitl [Hpt7]; { iexact Hpt7 }
    isplitl [Htok_heap Hun_heap]; { dsimp only [dnPre]; isplitr; { ipureintro; rfl }; iframe Htok_heap Hun_heap }
    isplitr; { iexact Hdn_fn }
    iintro %rv0 %hrv0 _ Hp0 Hun_t6 Hun_t7; subst hrv0
    dsimp only [StackFrame.jumpToBlock]
    std_opt_val_goto hwide hlive hwf0 Hp0 hno0 at hbbWDealloc, hf0, hwDealloc
    std_sd_un_hb hlive Htok_t7 Hun_t7 at t7 with hbbAfterCall, hf7
    std_sd_un_hb hlive Htok_t6 Hun_t6 at t6 with hbbAfterCall, hf6
    std_goto_hb hbbAfterCall
    rcases hbAfterLoop with rfl | rfl
    · iapply (std_return_fn_2_with1 hwide (callers := callers) (caller_fr := caller_fr)
        (bound := ln 3) (r := ln 0) (a1 := ln 1) (a2 := ln 2) (tex := t3)
        (ret_ty := unitTy) (ty1 := stdNonNullThinTy) (ty2 := stdLayoutTy) (tyex := .Bool)
        (ret_val := .Tuple []) (v1 := .Ptr (ptr.widen none)) (v2 := stdLayoutVal sz.bytes d) (vex := .Bool true)
        (ret_id := id0) (id1 := id1) (id2 := id2) (idex := id3)
        (ret_sz := ⟨0⟩) (sz1 := Target.ptrSize T) (sz2 := ⟨16⟩) (szex := ⟨1⟩)
        (ret_al := ⟨0⟩) (al1 := Target.ptrAlign T) (al2 := ⟨3⟩) (alex := ⟨0⟩) (Post := fun rv => iprop(⌜rv = .Tuple []⌝)))
      { rfl }; { exact hbbAfterLoop }; { rfl }; { rfl }; { exact hret }
      { decide }; { decide }; { exact hne03 }
      { exact hlive }; { exact hf0 }; { exact hf1 }; { exact hf2 }; { exact hf3 }
      { exact hprov0 }; { exact hprov1 }; { exact hprov2 }; { exact hprov3 }
      { exact hlay0 }; { exact hlay1 }; { exact hlay2 }; { rfl }; { exact hwf0 }; { exact hno0 }
      isplitl [Htok0]; { iexact Htok0 }; isplitl [Hp0]; { iexact Hp0 }
      isplitl [Htok1]; { iexact Htok1 }; isplitl [Hp1]; { iexact Hp1 }
      isplitl [Htok2]; { iexact Htok2 }; isplitl [Hp2]; { iexact Hp2 }
      isplitl [Htok_t3]; { dsimp only [Size.fromBytesConst, Align.ONE]; iexact Htok_t3 }; isplitl [Hpt3]; { iexact Hpt3 }
      isplitl [Hdst]; { iexact Hdst }; isplitl [Hcont]; { iexact Hcont }
      ipureintro; rfl
    · std_sd_hb hlive Htok_t3 Hpt3 at t3 with hbbAfterLoop, hf3
      iapply (std_return_fn_2 hwide (callers := callers) (caller_fr := caller_fr)
        (bound := ln 3) (r := ln 0) (a1 := ln 1) (a2 := ln 2)
        (ret_ty := unitTy) (ty1 := stdNonNullThinTy) (ty2 := stdLayoutTy)
        (ret_val := .Tuple []) (v1 := .Ptr (ptr.widen none)) (v2 := stdLayoutVal sz.bytes d)
        (ret_id := id0) (id1 := id1) (id2 := id2)
        (ret_sz := ⟨0⟩) (sz1 := Target.ptrSize T) (sz2 := ⟨16⟩)
        (ret_al := ⟨0⟩) (al1 := Target.ptrAlign T) (al2 := ⟨3⟩) (Post := fun rv => iprop(⌜rv = .Tuple []⌝)))
      { rfl }; { exact hbbAfterLoop }; { rfl }; { rfl }; { exact hret }
      { decide }; { decide }
      { exact hlive }; { exact hf0 }; { exact hf1 }; { exact hf2 }
      { exact hprov0 }; { exact hprov1 }; { exact hprov2 }
      { exact hlay0 }; { exact hlay1 }; { exact hlay2 }; { exact hwf0 }; { exact hno0 }
      isplitl [Htok0]; { iexact Htok0 }; isplitl [Hp0]; { iexact Hp0 }
      isplitl [Htok1]; { iexact Htok1 }; isplitl [Hp1]; { iexact Hp1 }
      isplitl [Htok2]; { iexact Htok2 }; isplitl [Hp2]; { iexact Hp2 }
      isplitl [Hdst]; { iexact Hdst }; isplitl [Hcont]; { iexact Hcont }
      ipureintro; rfl
  · iframe Hpt5 Hp2a Hinb2 Hun0 Htok0 Htok1 Hp1 Htok2 Hp2b Htok_t3 Hun_t3 Htok_t4 Hun_t4 Htok_t5 Htok_heap Hun_heap Hdst Hcont Hsz_fn Hdn_fn

private theorem std_live_wp_call_3_ptr1 {T : Type} [Target T] {hlc : HasLC} {GF : BundledGFunctors}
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
    (D1 P_pre : IProp GF) (Pre : SpecList (MrValue × Ty) → IProp GF) (Post : MrValue → IProp GF)
    (hbb : caller_fr.func.blocks.get caller_fr.next_block = some blk)
    (hlen : (caller_fr.next_stmt == blk.statements.len) = true)
    (hterm : blk.terminator = .Call (.Constant (.FnPointer fnName) fnPtrTy) conv
      [.InPlace (.Local arg1Loc), .InPlace (.Local arg2Loc), .InPlace (.Local arg3Loc)] (.Local retLoc) (some nb) ub)
    (hfty_1 : caller_fr.func.locals.get arg1Loc = some arg1_ty) (hget_1 : caller_fr.locals.get arg1Loc = some arg1Ptr)
    (hwf_1 : arg1_ty.Wf T env.prog)
    (hd1 : D1 ⊢ WPi embedLangStep tid (ExceptT.run (env.checkValueDerefLang arg1Val arg1_ty)) @>
      langH T (threadWP env TermPost) NoErrPost; ⊤{{ _u, D1 }})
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
    (hcal_3 : callee.locals.get arg3Cal = some cal_arg3_ty) (hcompat_3 : checkAbiCompatibility arg3_ty cal_arg3_ty = .ret true)
    (hpack : P_pre ∗ D1 ⊢ Pre [(arg1Val, arg1_ty), (arg2Val, arg2_ty), (arg3Val, arg3_ty)]) :
    ▷ (live_place_pts_uninit T env { ptr := retPtr.widen none, aligned := true } (.own 1) ret_ty ∗
        live_place_pts T env { ptr := arg1Ptr.widen none, aligned := true } (.own 1) arg1Val arg1_ty ∗ D1 ∗
        live_place_pts T env { ptr := arg2Ptr.widen none, aligned := true } (.own 1) arg2Val arg2_ty ∗
        live_place_pts T env { ptr := arg3Ptr.widen none, aligned := true } (.own 1) arg3Val arg3_ty ∗ P_pre ∗
        live_fn_spec env TermPost callee Pre Post ∗
        (∀ ret_val, Post ret_val -∗ val_valid T env ret_val ret_ty -∗
          live_place_pts T env { ptr := retPtr.widen none, aligned := true } (.own 1) ret_val ret_ty -∗
          live_place_pts_uninit T env { ptr := arg1Ptr.widen none, aligned := true } (.own 1) arg1_ty -∗
          live_place_pts_uninit T env { ptr := arg2Ptr.widen none, aligned := true } (.own 1) arg2_ty -∗
          live_place_pts_uninit T env { ptr := arg3Ptr.widen none, aligned := true } (.own 1) arg3_ty -∗
          cfg_region_wp env TermPost tid exits
            { stack := callers ++ [caller_fr.jumpToBlock nb], state := .Enabled, unwind_payloads := up })) ⊢
      cfg_region_wp env TermPost tid exits { stack := callers ++ [caller_fr], state := .Enabled, unwind_payloads := up } := by
  iintro ⟨Hret, Ha1, HD1, Ha2, Ha3, HP, Hfn, Hk⟩
  let Q : IProp GF :=
    iprop(live_place_pts_uninit T env { ptr := arg1Ptr.widen none, aligned := true } (.own 1) arg1_ty ∗
      live_place_pts_uninit T env { ptr := arg2Ptr.widen none, aligned := true } (.own 1) arg2_ty ∗
      live_place_pts_uninit T env { ptr := arg3Ptr.widen none, aligned := true } (.own 1) arg3_ty)
  iapply (live_wp_call_frame hwide env TermPost tid exits callers caller_fr up blk fnName fnPtrTy conv
    [.InPlace (.Local arg1Loc), .InPlace (.Local arg2Loc), .InPlace (.Local arg3Loc)]
    retLoc nb ub callee fnPtr retPtr ret_ty ret_ty Pre Post
    hbb hlen hterm hfty_ret hget_ret hfn_ptr hfn_from hwf_fn hvsz hconv hcal_ret rfl hret_compat
    iprop(live_place_pts T env { ptr := arg1Ptr.widen none, aligned := true } (.own 1) arg1Val arg1_ty ∗ D1 ∗
      live_place_pts T env { ptr := arg2Ptr.widen none, aligned := true } (.own 1) arg2Val arg2_ty ∗
      live_place_pts T env { ptr := arg3Ptr.widen none, aligned := true } (.own 1) arg3Val arg3_ty ∗ P_pre)
    Q [(arg1Val, arg1_ty), (arg2Val, arg2_ty), (arg3Val, arg3_ty)] ?_ (by rw [hargs]; rfl) ?_)
  · iintro ⟨Ha1, HD1, Ha2, Ha3, Hp⟩
    iapply (evalArgsWP_inPlace_local_ptr env TermPost tid arg1Loc
      [ArgumentExpr.InPlace (.Local arg2Loc), ArgumentExpr.InPlace (.Local arg3Loc)]
      callers caller_fr up arg1_ty arg1Ptr arg1Val D1 hfty_1 hget_1 hwf_1 hd1)
    isplitl [Ha1]; · iexact Ha1
    isplitl [HD1]; · iexact HD1
    iintro Hu1 #Hv1 HD1'
    iapply (evalArgsWP_inPlace_local_noSafePtrs env TermPost tid arg2Loc
      [ArgumentExpr.InPlace (.Local arg3Loc)] callers caller_fr up arg2_ty arg2Ptr arg2Val hfty_2 hget_2 hwf_2 hno_2)
    isplitl [Ha2]; · iexact Ha2
    iintro Hu2 #Hv2
    iapply (evalArgsWP_inPlace_local_noSafePtrs env TermPost tid arg3Loc []
      callers caller_fr up arg3_ty arg3Ptr arg3Val hfty_3 hget_3 hwf_3 hno_3)
    isplitl [Ha3]; · iexact Ha3
    iintro Hu3 #Hv3
    dsimp only [evalArgsWP, listSep]
    isplitr; · ipureintro; exact ⟨rfl, rfl⟩
    isplitr; · { isplitr; { iexact Hv1 }; isplitr; { iexact Hv2 }; isplitr; { iexact Hv3 }; iempintro }
    isplitl [Hp HD1']
    · iapply hpack; iframe Hp HD1'
    dsimp only [Q]; iframe Hu1 Hu2 Hu3
  · intro loc cval cty hc; rw [hargs] at hc; simp at hc; rcases hc with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
    · exact ⟨cal_arg1_ty, hcal_1, hcompat_1, hwf_1⟩
    · exact ⟨cal_arg2_ty, hcal_2, hcompat_2, hwf_2⟩
    · exact ⟨cal_arg3_ty, hcal_3, hcompat_3, hwf_3⟩
  · inext; isplitl [Hret]; · iexact Hret
    isplitl [Ha1 HD1 Ha2 Ha3 HP]; · iframe Ha1 HD1 Ha2 Ha3 HP
    isplitl [Hfn]; · iexact Hfn
    iintro %rv ⟨Hu1, Hu2, Hu3⟩ Hp Hr
    icases live_place_pts_extract_val_valid env _ _ rv ret_ty $$ Hr with ⟨Hr, #Hv⟩
    iapply Hk $$ Hp Hv Hr Hu1 Hu2 Hu3

/-- `Global::deallocate_impl` packing `(NonNull<u8>, Layout)` and forwarding to `deallocate_impl_runtime`. -/
theorem std_live_fn_spec_deallocateImpl {T : Type} [Target T] (hwide : Target.WidePtrWf T)
    (hptrSize : Target.ptrSize T = Size.fromBytesConst 8) (hptrAlign : Target.ptrAlign T = ⟨3⟩)
    {hlc : HasLC} {GF : BundledGFunctors} [InvGS_gen hlc GF] [BasicMemGS T GF] [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF]
    (env : GlobalEnv (BasicMem T)) (TermPost : TerminationInfo → IProp GF)
    (func rtFn : Function) (rtName : FnName) (rtPtr : ThinPointer (BasicProvenance Unit))
    (t4 t5 t6 : LocalName) (b0 w1 b1 : BbName) (w1_stmts : List Statement) (uw1 : Option BbName)
    (off0 off1 : Offset) (tupHead : TupleHeadLayout)
    (p_g : Pointer (BasicProvenance Unit)) (dq_g : DFrac)
    (aid : AllocId) (ptr : ThinPointer (BasicProvenance Unit))
    (elemTy : Ty) (sz : Size) (al : Align) (d : Int)
    (hfit0 : off0.raw ≤ tupHead.headSizeAndAlign.1.raw) (hfit1 : off1.raw ≤ tupHead.headSizeAndAlign.1.raw)
    (hsz_bound0 : off0.bytes + 8 ≤ tupHead.headSizeAndAlign.1.bytes) (hsz_bound1 : off1.bytes + 16 ≤ tupHead.headSizeAndAlign.1.bytes)
    (hoff0_nonneg : 0 ≤ off0.bytes) (hoff1_nonneg : 0 ≤ off1.bytes)
    (hinb_off0 : SpecInt.inBounds off0.bytes .Signed (Target.ptrSize T) = true)
    (hinb_off1 : SpecInt.inBounds off1.bytes .Signed (Target.ptrSize T) = true)
    (hoff0_al : (⟨3⟩ : Align).isAligned off0.bytes = true) (hoff1_al : (⟨3⟩ : Align).isAligned off1.bytes = true)
    (hle_al0 : (3 : Nat) ≤ tupHead.headSizeAndAlign.2.log2) (hle_al1 : (3 : Nat) ≤ tupHead.headSizeAndAlign.2.log2)
    (hwf_fn : Function.Wf T func env.prog) (hstart : func.start = b0) (hargs : func.args = [ln 1, ln 2, ln 3]) (hret : func.ret = ln 0)
    (ht_ge : ∀ t ∈ [t4, t5, t6], compare (ln 4) t ≠ .gt)
    (ht_nodup : [ln 0, ln 1, ln 2, ln 3, t4, t5, t6].Nodup)
    (hf0 : func.locals.get (ln 0) = some unitTy)
    (hf1 : func.locals.get (ln 1) = some stdGlobalRefTy) (hf2 : func.locals.get (ln 2) = some stdNonNullThinTy) (hf3 : func.locals.get (ln 3) = some stdLayoutTy)
    (hf4 : func.locals.get t4 = some (.Tuple [(off0, stdNonNullThinTy), (off1, stdLayoutTy)] tupHead none))
    (hf5 : func.locals.get t5 = some stdNonNullThinTy) (hf6 : func.locals.get t6 = some stdLayoutTy)
    (hbb0 : func.blocks.get b0 = some ⟨
      [.Validate (.Local (ln 1)) true, .Validate (.Local (ln 2)) true, .Validate (.Local (ln 3)) true,
       .StorageLive t4, .StorageLive t5, .Assign (.Local t5) (.Load (.Local (ln 2))),
       .StorageLive t6, .Assign (.Local t6) (.Load (.Local (ln 3))),
       .Assign (.Local t4) (.Tuple [.Load (.Local t5), .Load (.Local t6)] (.Tuple [(off0, stdNonNullThinTy), (off1, stdLayoutTy)] tupHead none)),
       .StorageDead t6, .StorageDead t5],
      .Call (.Constant (.FnPointer rtName) stdFnPtrTy) .Rust [.InPlace ((PlaceExpr.Local t4).Field 0), .InPlace ((PlaceExpr.Local t4).Field 1)]
        (.Local (ln 0)) (some w1) uw1, .Regular⟩)
    (hbbw1 : func.blocks.get w1 = some ⟨w1_stmts, .Goto b1, .Regular⟩)
    (hw1 : w1_stmts = [] ∨ w1_stmts = [.Validate (.Local (ln 0)) false])
    (hbb1 : func.blocks.get b1 = some ⟨[.StorageDead t4], .Return, .Regular⟩)
    (hrt_ptr : env.fn_ptrs.get rtName = some rtPtr) (hrt_from : (env.fnFromPtr (.Ptr (rtPtr.widen none))).run = .ret (.ok rtFn))
    (hrt_wf : Function.Wf T rtFn env.prog) (hrt_vsz : rtFn.localsValidSize T = true) (hrt_conv : CallingConvention.Rust = rtFn.calling_convention)
    (hrt_ret : rtFn.locals.get rtFn.ret = some unitTy)
    (hrt_args : ∃ a1 a2, rtFn.args = [a1, a2] ∧ rtFn.locals.get a1 = some stdNonNullThinTy ∧ rtFn.locals.get a2 = some stdLayoutTy) :
    let rtPre : SpecList (MrValue × Ty) → IProp GF := fun args => iprop(
      ⌜args = [(.Ptr (ptr.widen none), stdNonNullThinTy), (stdLayoutVal sz.bytes d, stdLayoutTy)]⌝ ∗
      stackSlotTok T aid .Heap ptr.addr sz al ∗
      live_place_pts_uninit T env { ptr := ptr.widen none, aligned := true } (.own 1) elemTy)
    live_fn_spec env TermPost rtFn rtPre (fun rv => iprop(⌜rv = .Tuple []⌝)) ⊢
      live_fn_spec env TermPost func
        (fun args => iprop(⌜args = [(.Ptr p_g, stdGlobalRefTy), (.Ptr (ptr.widen none), stdNonNullThinTy), (stdLayoutVal sz.bytes d, stdLayoutTy)] ∧
            p_g.metadata = none⌝ ∗
          live_place_pts T env { ptr := p_g, aligned := true } dq_g (.Tuple []) unitTy ∗
          live_place_inbounds T { ptr := p_g, aligned := true } ⟨0⟩ ∗
          stackSlotTok T aid .Heap ptr.addr sz al ∗
          live_place_pts_uninit T env { ptr := ptr.widen none, aligned := true } (.own 1) elemTy))
        (fun rv => iprop(⌜rv = .Tuple []⌝ ∗
          live_place_pts T env { ptr := p_g, aligned := true } dq_g (.Tuple []) unitTy ∗
          live_place_inbounds T { ptr := p_g, aligned := true } ⟨0⟩)) := by
  intro rtPre
  let tupTy : Ty := .Tuple [(off0, stdNonNullThinTy), (off1, stdLayoutTy)] tupHead none
  have ht4_ge := ht_ge t4 (by simp); have ht5_ge := ht_ge t5 (by simp); have ht6_ge := ht_ge t6 (by simp)
  have hne04 := std_nodup_get_ne ht_nodup 0 4; have hne14 := std_nodup_get_ne ht_nodup 1 4; have hne24 := std_nodup_get_ne ht_nodup 2 4; have hne34 := std_nodup_get_ne ht_nodup 3 4
  have hne05 := std_nodup_get_ne ht_nodup 0 5; have hne15 := std_nodup_get_ne ht_nodup 1 5; have hne25 := std_nodup_get_ne ht_nodup 2 5; have hne35 := std_nodup_get_ne ht_nodup 3 5; have hne45 := std_nodup_get_ne ht_nodup 4 5
  have hne06 := std_nodup_get_ne ht_nodup 0 6; have hne16 := std_nodup_get_ne ht_nodup 1 6; have hne26 := std_nodup_get_ne ht_nodup 2 6; have hne36 := std_nodup_get_ne ht_nodup 3 6; have hne46 := std_nodup_get_ne ht_nodup 4 6; have hne56 := std_nodup_get_ne ht_nodup 5 6
  have hwf0 : unitTy.Wf T env.prog := (Function.wf_locals_get hwf_fn hf0).1
  have hwf1 : stdGlobalRefTy.Wf T env.prog := (Function.wf_locals_get hwf_fn hf1).1
  have hwf2 : stdNonNullThinTy.Wf T env.prog := (Function.wf_locals_get hwf_fn hf2).1
  have hwf3 : stdLayoutTy.Wf T env.prog := (Function.wf_locals_get hwf_fn hf3).1
  have hwf4 : tupTy.Wf T env.prog := (Function.wf_locals_get hwf_fn hf4).1
  have hno0 : unitTy.hasNoSafePtrs = true := by simp [unitTy, Ty.hasNoSafePtrs, Ty.hasNoSafePtrsFields.eq_def]
  have hlay0 : unitTy.layout? T = some (.Sized ⟨0⟩ ⟨0⟩) := rfl
  have hlay1 : stdGlobalRefTy.layout? T = some (.Sized (Target.ptrSize T) (Target.ptrAlign T)) := rfl
  have hlay2 : stdNonNullThinTy.layout? T = some (.Sized (Target.ptrSize T) (Target.ptrAlign T)) := rfl
  have hlay3 : stdLayoutTy.layout? T = some (.Sized ⟨16⟩ ⟨3⟩) := rfl
  have hlay4 : tupTy.layout? T = some (.Sized tupHead.headSizeAndAlign.1 tupHead.headSizeAndAlign.2) := by
    dsimp only [tupTy]; rw [Ty.layout?]
  have hlay_u : unitTy.layout? T = some (.Sized ⟨0⟩ ⟨0⟩) := rfl
  have hsz_nn := ty_wf_layout_sized_validSize T env.prog stdNonNullThinTy (Target.ptrSize T) (Target.ptrAlign T) hwf2 hlay2
  have hsz_lay := ty_wf_layout_sized_validSize T env.prog stdLayoutTy ⟨16⟩ ⟨3⟩ hwf3 hlay3
  have hsz_tup := ty_wf_layout_sized_validSize T env.prog tupTy tupHead.headSizeAndAlign.1 tupHead.headSizeAndAlign.2 hwf4 hlay4
  obtain ⟨sa1, sa2, hrt_args, hrt_a1, hrt_a2⟩ := hrt_args
  apply std_live_fn_spec_ctx_intro
  refine std_enter_fn_3 env TermPost func (ln 4) (ln 1) (ln 2) (ln 3) unitTy stdGlobalRefTy stdNonNullThinTy stdLayoutTy
    _ _ _ _ _ _ _ _ _ _ hargs (by rw [hret]; exact hf0) hf1 hf2 hf3
    (by rw [hret]; decide) (by decide) (by decide) (by decide)
    (by rw [hret]; decide) (by rw [hret]; decide) (by rw [hret]; decide) (by decide) (by decide) (by decide)
    hlay0 hlay1 hlay2 hlay3 ?_
  intro tid callers caller_fr nb ub caller_ret_ptr up fr_locals ret_ptr p1 p2 p3 id0 id1 id2 id3 v1 v2 v3 ty1 ty2 ty3
    fr hlive hprov0 hprov1 hprov2 hprov3 _ _ _ _ _ _ _ _ _ _ _ _
  iintro ⟨⟨#Hrt, ⟨%hpre_eq, Hg_in, #Hg_inb, Htok_heap, Hun_heap⟩⟩, Htok0, Hun0, Htok1, Hp1, Htok2, Hp2, Htok3, Hp3, Hdst, Hcont⟩
  rcases hpre_eq with ⟨harg_eq, hmeta⟩
  injection harg_eq with hv1 hrest; injection hrest with hv2 hrest2; injection hrest2 with hv3 _
  injection hv1 with hv1_eq hty1_eq; injection hv2 with hv2_eq hty2_eq; injection hv3 with hv3_eq hty3_eq
  subst hv1_eq; subst hty1_eq; subst hv2_eq; subst hty2_eq; subst hv3_eq; subst hty3_eq
  dsimp only [fr]; rw [hstart]; rw [hret] at hlive
  have hrl0 : func.locals.get func.ret = some unitTy := by rw [hret]; exact hf0
  iapply (live_wp_validate_local_ref_sized hwide (p := { ptr := p_g, aligned := true }) (pointee := unitPointee) (pointee_ty := unitTy) (size := ⟨0⟩) (al := ⟨0⟩))
  { exact hbb0 }; { rfl }; { rfl }; { exact hf1 }; { exact hlive.get (by live_mem) }; { exact hwf1 }
  { rfl }; { simp [unitPointee, hmeta]; rfl }; { exact hlay_u }
  inext; isplitl [Hp1]; { iexact Hp1 }; isplitl [Hg_in]; { iexact Hg_in }; isplitl []; { iexact Hg_inb }
  iintro Hp1 Hg_in _
  std_val_hb hwide hlive hwf2 Hp2 stdNonNullThinTy_hasNoSafePtrs at hbb0, hf2
  std_val_hb hwide hlive hwf3 Hp3 stdLayoutTy_hasNoSafePtrs at hbb0, hf3
  iapply (live_wp_storageLive_fresh (loc := t4))
  { exact hbb0 }; { rfl }; { rfl }; { exact hf4 }; { exact hlay4 }
  { exact hlive.get_none (by repeat first | exact std_hasLocal_nil _ | apply std_hasLocal_cons_ne (by assumption)) }
  { exact hsz_tup }
  inext; iintro %id4 %addr4 %⟨hpt4_pos, hpt4_al, hpt4_inb⟩ Htok_t4 Hun_t4
  let pt4 : ThinPointer (BasicProvenance Unit) := { addr := addr4, provenance := some (id4, ()) }
  have hprov4 : pt4.provenance = some (id4, ()) := rfl
  have hlive := (hlive.insert_fresh (loc := t4) pt4 (by assumption)
    (by repeat first | exact std_hasLocal_nil _ | apply std_hasLocal_cons_ne (by assumption))).2
  try dsimp only
  std_sl_hl hlive pt5 id5 hprov5 Htok_t5 Hun_t5 at t5 with hbb0, hf5, hsz_nn
  std_load_un_hb hwide hlive Hun_t5 Hp2 Hpt5 with hbb0, hf5, hf2, hwf2, stdNonNullThinTy_hasNoSafePtrs
  std_sl_hl hlive pt6 id6 hprov6 Htok_t6 Hun_t6 at t6 with hbb0, hf6, hsz_lay
  std_load_un_hb hwide hlive Hun_t6 Hp3 Hpt6 with hbb0, hf6, hf3, hwf3, stdLayoutTy_hasNoSafePtrs
  iapply (std_live_wp_assign_tuple2_uninit hwide (v1 := .Ptr (ptr.widen none)) (v2 := stdLayoutVal sz.bytes d))
  { exact hbb0 }; { rfl }; { rfl }; { exact hf4 }; { exact hlive.get (by live_mem) }
  { exact hf5 }; { exact hlive.get (by live_mem) }; { exact hf6 }; { exact hlive.get (by live_mem) }
  { exact hwf4 }; { exact hwf2 }; { exact hwf3 }; { exact stdNonNullThinTy_hasNoSafePtrs }; { exact stdLayoutTy_hasNoSafePtrs }
  { iintro ⟨#Hv1, #Hv2⟩
    conv => rhs; rw [val_valid.eq_def]; dsimp only
    unfold tuple_fields_valid; unfold tuple_fields_valid; unfold tuple_fields_valid
    isplitr; { ipureintro; rfl }
    isplitr; { iexact Hv1 }; isplitr; { iexact Hv2 }; iempintro }
  inext; isplitl [Hun_t4]; { iexact Hun_t4 }; isplitl [Hpt5]; { iexact Hpt5 }; isplitl [Hpt6]; { iexact Hpt6 }
  iintro Hpt4 Hpt5 Hpt6
  std_sd_hb hlive Htok_t6 Hpt6 at t6 with hbb0, hf6
  std_sd_hb hlive Htok_t5 Hpt5 at t5 with hbb0, hf5
  have hpt4_inb' : SpecInt.inBounds (addr4 + tupHead.headSizeAndAlign.1.bytes) .Unsigned (Size.fromBytesConst 8) = true := by
    simpa [hptrSize] using hpt4_inb
  have hsz_bound0' : off0.bytes + (Target.ptrSize T).bytes ≤ tupHead.headSizeAndAlign.1.bytes := by
    rw [hptrSize]; simpa [Size.bytes, Size.fromBytesConst] using hsz_bound0
  have hinb_addr0 : SpecInt.inBounds (pt4.addr + off0.bytes) .Unsigned (Target.ptrSize T) = true := by
    dsimp only [pt4]; rw [hptrSize]; exact std_inBounds_u64_of_le (addr4 + off0.bytes) (addr4 + tupHead.headSizeAndAlign.1.bytes)
      (by omega) (by rw [hptrSize, Size.bytes, Size.fromBytesConst] at hsz_bound0'; omega) hpt4_inb'
  have hinb_addr1 : SpecInt.inBounds (pt4.addr + off1.bytes) .Unsigned (Target.ptrSize T) = true := by
    dsimp only [pt4]; rw [hptrSize]; exact std_inBounds_u64_of_le (addr4 + off1.bytes) (addr4 + tupHead.headSizeAndAlign.1.bytes)
      (by omega) (by omega) hpt4_inb'
  have haligned4 : ∀ f ∈ [(off0, stdNonNullThinTy), (off1, stdLayoutTy)], ∀ fsz fal, f.2.layout? T = some (.Sized fsz fal) →
      fal.isAligned (pt4.addr + f.1.bytes) = true := by
    intro f hf fsz fal hlayf
    simp only [List.mem_cons, List.not_mem_nil, _root_.or_false] at hf
    rcases hf with rfl | rfl
    · rw [hlay2] at hlayf; cases hlayf
      have hal_nn : Target.ptrAlign T = ⟨3⟩ := hptrAlign
      rw [hal_nn]; exact std_align_isAligned_add tupHead.headSizeAndAlign.2 ⟨3⟩ pt4.addr off0.bytes hpt4_al hle_al0 hoff0_al
    · rw [hlay3] at hlayf; cases hlayf
      exact std_align_isAligned_add tupHead.headSizeAndAlign.2 ⟨3⟩ pt4.addr off1.bytes hpt4_al hle_al1 hoff1_al
  icases stackSlotTok_to_live_place_inbounds id4 .Stack addr4 tupHead.headSizeAndAlign.1 tupHead.headSizeAndAlign.2 $$ Htok_t4 with ⟨Htok_t4, #Hinb4⟩
  iapply (std_live_wp_call_2_tupleFields hwide (Pre := rtPre) (Post := fun rv => iprop(⌜rv = .Tuple []⌝)))
  { exact hbb0 }; { rfl }; { rfl }; { exact hf4 }; { exact hlive.get (by live_mem) }; { exact hwf4 }
  { exact hwf2 }; { exact stdNonNullThinTy_hasNoSafePtrs }; { exact hwf3 }; { exact stdLayoutTy_hasNoSafePtrs }
  { exact hlay2 }; { exact hlay3 }; { decide }
  { exact hfit0 }; { exact hfit1 }; { exact hinb_off0 }; { exact hinb_off1 }
  { exact hinb_addr0 }; { exact hinb_addr1 }; { exact haligned4 }
  { exact hf0 }; { exact hlive.get (by live_mem) }; { exact hrt_ptr }; { exact hrt_from }; { exact hrt_wf }; { exact hrt_vsz }
  { exact hrt_conv }; { exact hrt_ret }; { exact std_abi_self_unit }; { exact hrt_args }
  { exact hrt_a1 }; { exact std_abi_self_nonNull .None (Or.inl rfl) }; { exact hrt_a2 }; { exact std_abi_self_layout }
  inext; isplitl [Hun0]; { iexact Hun0 }; isplitl [Hpt4]; { iexact Hpt4 }; isplitl []; { iexact Hinb4 }
  isplitl [Htok_heap Hun_heap]; { dsimp only [rtPre]; isplitr; { ipureintro; rfl }; iframe Htok_heap Hun_heap }
  isplitr; { iexact Hrt }
  iintro %rv0 %hrv0 _ Hp0 Hun_t4; subst hrv0
  dsimp only [StackFrame.jumpToBlock]
  std_opt_val_goto hwide hlive hwf0 Hp0 hno0 at hbbw1, hf0, hw1
  std_sd_un_hb hlive Htok_t4 Hun_t4 at t4 with hbb1, hf4
  iapply (std_return_fn_3 hwide (callers := callers) (caller_fr := caller_fr)
    (bound := ln 4) (r := ln 0) (a1 := ln 1) (a2 := ln 2) (a3 := ln 3)
    (ret_ty := unitTy) (ty1 := stdGlobalRefTy) (ty2 := stdNonNullThinTy) (ty3 := stdLayoutTy)
    (ret_val := .Tuple []) (v1 := .Ptr p_g) (v2 := .Ptr (ptr.widen none)) (v3 := stdLayoutVal sz.bytes d)
    (ret_id := id0) (id1 := id1) (id2 := id2) (id3 := id3)
    (ret_sz := ⟨0⟩) (sz1 := Target.ptrSize T) (sz2 := Target.ptrSize T) (sz3 := ⟨16⟩)
    (ret_al := ⟨0⟩) (al1 := Target.ptrAlign T) (al2 := Target.ptrAlign T) (al3 := ⟨3⟩)
    (Post := fun rv => iprop(⌜rv = .Tuple []⌝ ∗
      live_place_pts T env { ptr := p_g, aligned := true } dq_g (.Tuple []) unitTy ∗
      live_place_inbounds T { ptr := p_g, aligned := true } ⟨0⟩)))
  { rfl }; { exact hbb1 }; { rfl }; { rfl }; { exact hret }
  { decide }; { decide }; { decide }
  { exact hlive }; { exact hf0 }; { exact hf1 }; { exact hf2 }; { exact hf3 }
  { exact hprov0 }; { exact hprov1 }; { exact hprov2 }; { exact hprov3 }
  { exact hlay0 }; { exact hlay1 }; { exact hlay2 }; { exact hlay3 }; { exact hwf0 }; { exact hno0 }
  isplitl [Htok0]; { iexact Htok0 }; isplitl [Hp0]; { iexact Hp0 }
  isplitl [Htok1]; { iexact Htok1 }; isplitl [Hp1]; { iexact Hp1 }
  isplitl [Htok2]; { iexact Htok2 }; isplitl [Hp2]; { iexact Hp2 }
  isplitl [Htok3]; { iexact Htok3 }; isplitl [Hp3]; { iexact Hp3 }
  isplitl [Hdst]; { iexact Hdst }; isplitl [Hcont]; { iexact Hcont }
  isplitr; { ipureintro; rfl }; iframe Hg_in Hg_inb

/-- `Global::deallocate` reborrowing `&(*1)` (`&Global`) and calling `deallocate_impl`. -/
theorem std_live_fn_spec_globalDeallocate {T : Type} [Target T] (hwide : Target.WidePtrWf T)
    {hlc : HasLC} {GF : BundledGFunctors} [InvGS_gen hlc GF] [BasicMemGS T GF] [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF]
    (env : GlobalEnv (BasicMem T)) (TermPost : TerminationInfo → IProp GF)
    (func implFn : Function) (implName : FnName) (implPtr : ThinPointer (BasicProvenance Unit))
    (t4 t5 t6 : LocalName) (b0 w1 b1 : BbName) (w1_stmts : List Statement) (uw1 : Option BbName)
    (p_g : Pointer (BasicProvenance Unit)) (dq_g : DFrac)
    (aid : AllocId) (ptr : ThinPointer (BasicProvenance Unit))
    (elemTy : Ty) (sz : Size) (al : Align) (d : Int)
    (hwf_fn : Function.Wf T func env.prog) (hstart : func.start = b0) (hargs : func.args = [ln 1, ln 2, ln 3]) (hret : func.ret = ln 0)
    (ht_ge : ∀ t ∈ [t4, t5, t6], compare (ln 4) t ≠ .gt)
    (ht_nodup : [ln 0, ln 1, ln 2, ln 3, t4, t5, t6].Nodup)
    (hf0 : func.locals.get (ln 0) = some unitTy)
    (hf1 : func.locals.get (ln 1) = some stdGlobalRefTy) (hf2 : func.locals.get (ln 2) = some stdNonNullThinTy) (hf3 : func.locals.get (ln 3) = some stdLayoutTy)
    (hf4 : func.locals.get t4 = some stdGlobalRefTy) (hf5 : func.locals.get t5 = some stdNonNullThinTy) (hf6 : func.locals.get t6 = some stdLayoutTy)
    (hbb0 : func.blocks.get b0 = some ⟨
      [.Validate (.Local (ln 1)) true, .Validate (.Local (ln 2)) true, .Validate (.Local (ln 3)) true,
       .StorageLive t4, .Assign (.Local t4) (.AddrOf (.Deref (.Load (.Local (ln 1))) unitTy) (.Ref .Immutable unitPointee)),
       .StorageLive t5, .Assign (.Local t5) (.Load (.Local (ln 2))),
       .StorageLive t6, .Assign (.Local t6) (.Load (.Local (ln 3)))],
      .Call (.Constant (.FnPointer implName) stdFnPtrTy) .Rust [.InPlace (.Local t4), .InPlace (.Local t5), .InPlace (.Local t6)]
        (.Local (ln 0)) (some w1) uw1, .Regular⟩)
    (hbbw1 : func.blocks.get w1 = some ⟨w1_stmts, .Goto b1, .Regular⟩)
    (hw1 : w1_stmts = [] ∨ w1_stmts = [.Validate (.Local (ln 0)) false])
    (hbb1 : func.blocks.get b1 = some ⟨[.StorageDead t6, .StorageDead t5, .StorageDead t4], .Return, .Regular⟩)
    (himpl_ptr : env.fn_ptrs.get implName = some implPtr) (himpl_from : (env.fnFromPtr (.Ptr (implPtr.widen none))).run = .ret (.ok implFn))
    (himpl_wf : Function.Wf T implFn env.prog) (himpl_vsz : implFn.localsValidSize T = true) (himpl_conv : CallingConvention.Rust = implFn.calling_convention)
    (himpl_ret : implFn.locals.get implFn.ret = some unitTy)
    (himpl_args : ∃ a1 a2 a3, implFn.args = [a1, a2, a3] ∧ implFn.locals.get a1 = some stdGlobalRefTy ∧
      implFn.locals.get a2 = some stdNonNullThinTy ∧ implFn.locals.get a3 = some stdLayoutTy) :
    live_fn_spec env TermPost implFn
      (fun args => iprop(⌜args = [(.Ptr p_g, stdGlobalRefTy), (.Ptr (ptr.widen none), stdNonNullThinTy), (stdLayoutVal sz.bytes d, stdLayoutTy)] ∧
          p_g.metadata = none⌝ ∗
        live_place_pts T env { ptr := p_g, aligned := true } dq_g (.Tuple []) unitTy ∗
        live_place_inbounds T { ptr := p_g, aligned := true } ⟨0⟩ ∗
        stackSlotTok T aid .Heap ptr.addr sz al ∗
        live_place_pts_uninit T env { ptr := ptr.widen none, aligned := true } (.own 1) elemTy))
      (fun rv => iprop(⌜rv = .Tuple []⌝ ∗
        live_place_pts T env { ptr := p_g, aligned := true } dq_g (.Tuple []) unitTy ∗
        live_place_inbounds T { ptr := p_g, aligned := true } ⟨0⟩)) ⊢
      live_fn_spec env TermPost func
        (fun args => iprop(⌜args = [(.Ptr p_g, stdGlobalRefTy), (.Ptr (ptr.widen none), stdNonNullThinTy), (stdLayoutVal sz.bytes d, stdLayoutTy)] ∧
            p_g.metadata = none⌝ ∗
          live_place_pts T env { ptr := p_g, aligned := true } dq_g (.Tuple []) unitTy ∗
          live_place_inbounds T { ptr := p_g, aligned := true } ⟨0⟩ ∗
          stackSlotTok T aid .Heap ptr.addr sz al ∗
          live_place_pts_uninit T env { ptr := ptr.widen none, aligned := true } (.own 1) elemTy))
        (fun rv => iprop(⌜rv = .Tuple []⌝ ∗
          live_place_pts T env { ptr := p_g, aligned := true } dq_g (.Tuple []) unitTy ∗
          live_place_inbounds T { ptr := p_g, aligned := true } ⟨0⟩)) := by
  have ht4_ge := ht_ge t4 (by simp); have ht5_ge := ht_ge t5 (by simp); have ht6_ge := ht_ge t6 (by simp)
  have hne04 := std_nodup_get_ne ht_nodup 0 4; have hne14 := std_nodup_get_ne ht_nodup 1 4; have hne24 := std_nodup_get_ne ht_nodup 2 4; have hne34 := std_nodup_get_ne ht_nodup 3 4
  have hne05 := std_nodup_get_ne ht_nodup 0 5; have hne15 := std_nodup_get_ne ht_nodup 1 5; have hne25 := std_nodup_get_ne ht_nodup 2 5; have hne35 := std_nodup_get_ne ht_nodup 3 5; have hne45 := std_nodup_get_ne ht_nodup 4 5
  have hne06 := std_nodup_get_ne ht_nodup 0 6; have hne16 := std_nodup_get_ne ht_nodup 1 6; have hne26 := std_nodup_get_ne ht_nodup 2 6; have hne36 := std_nodup_get_ne ht_nodup 3 6; have hne46 := std_nodup_get_ne ht_nodup 4 6; have hne56 := std_nodup_get_ne ht_nodup 5 6
  have hwf0 : unitTy.Wf T env.prog := (Function.wf_locals_get hwf_fn hf0).1
  have hwf1 : stdGlobalRefTy.Wf T env.prog := (Function.wf_locals_get hwf_fn hf1).1
  have hwf2 : stdNonNullThinTy.Wf T env.prog := (Function.wf_locals_get hwf_fn hf2).1
  have hwf3 : stdLayoutTy.Wf T env.prog := (Function.wf_locals_get hwf_fn hf3).1
  have hno0 : unitTy.hasNoSafePtrs = true := by simp [unitTy, Ty.hasNoSafePtrs, Ty.hasNoSafePtrsFields.eq_def]
  have hlay0 : unitTy.layout? T = some (.Sized ⟨0⟩ ⟨0⟩) := rfl
  have hlay1 : stdGlobalRefTy.layout? T = some (.Sized (Target.ptrSize T) (Target.ptrAlign T)) := rfl
  have hlay2 : stdNonNullThinTy.layout? T = some (.Sized (Target.ptrSize T) (Target.ptrAlign T)) := rfl
  have hlay3 : stdLayoutTy.layout? T = some (.Sized ⟨16⟩ ⟨3⟩) := rfl
  have hlay_u : unitTy.layout? T = some (.Sized ⟨0⟩ ⟨0⟩) := rfl
  have hsz_g := ty_wf_layout_sized_validSize T env.prog stdGlobalRefTy (Target.ptrSize T) (Target.ptrAlign T) hwf1 hlay1
  have hsz_nn := ty_wf_layout_sized_validSize T env.prog stdNonNullThinTy (Target.ptrSize T) (Target.ptrAlign T) hwf2 hlay2
  have hsz_lay := ty_wf_layout_sized_validSize T env.prog stdLayoutTy ⟨16⟩ ⟨3⟩ hwf3 hlay3
  obtain ⟨sa1, sa2, sa3, himpl_args, himpl_a1, himpl_a2, himpl_a3⟩ := himpl_args
  apply std_live_fn_spec_ctx_intro
  refine std_enter_fn_3 env TermPost func (ln 4) (ln 1) (ln 2) (ln 3) unitTy stdGlobalRefTy stdNonNullThinTy stdLayoutTy
    _ _ _ _ _ _ _ _ _ _ hargs (by rw [hret]; exact hf0) hf1 hf2 hf3
    (by rw [hret]; decide) (by decide) (by decide) (by decide)
    (by rw [hret]; decide) (by rw [hret]; decide) (by rw [hret]; decide) (by decide) (by decide) (by decide)
    hlay0 hlay1 hlay2 hlay3 ?_
  intro tid callers caller_fr nb ub caller_ret_ptr up fr_locals ret_ptr p1 p2 p3 id0 id1 id2 id3 v1 v2 v3 ty1 ty2 ty3
    fr hlive hprov0 hprov1 hprov2 hprov3 _ _ _ _ _ _ _ _ _ _ _ _
  iintro ⟨⟨#Himpl, ⟨%hpre_eq, Hg_pts, #Hg_inb, Htok_heap, Hun_heap⟩⟩, Htok0, Hun0, Htok1, Hp1, Htok2, Hp2, Htok3, Hp3, Hdst, Hcont⟩
  rcases hpre_eq with ⟨harg_eq, hmeta⟩
  injection harg_eq with hv1 hrest; injection hrest with hv2 hrest2; injection hrest2 with hv3 _
  injection hv1 with hv1_eq hty1_eq; injection hv2 with hv2_eq hty2_eq; injection hv3 with hv3_eq hty3_eq
  subst hv1_eq; subst hty1_eq; subst hv2_eq; subst hty2_eq; subst hv3_eq; subst hty3_eq
  dsimp only [fr]; rw [hstart]; rw [hret] at hlive
  have hrl0 : func.locals.get func.ret = some unitTy := by rw [hret]; exact hf0
  iapply (live_wp_validate_local_ref_sized hwide (p := { ptr := p_g, aligned := true }) (pointee := unitPointee) (pointee_ty := unitTy) (size := ⟨0⟩) (al := ⟨0⟩))
  { exact hbb0 }; { rfl }; { rfl }; { exact hf1 }; { exact hlive.get (by live_mem) }; { exact hwf1 }
  { rfl }; { simp [unitPointee, hmeta]; rfl }; { exact hlay_u }
  inext; isplitl [Hp1]; { iexact Hp1 }; isplitl [Hg_pts]; { iexact Hg_pts }; isplitl []; { iexact Hg_inb }
  iintro Hp1 Hg_pts _
  std_val_hb hwide hlive hwf2 Hp2 stdNonNullThinTy_hasNoSafePtrs at hbb0, hf2
  std_val_hb hwide hlive hwf3 Hp3 stdLayoutTy_hasNoSafePtrs at hbb0, hf3
  std_sl_hl hlive pt4 id4 hprov4 Htok_t4 Hun_t4 at t4 with hbb0, hf4, hsz_g
  icases live_place_pts_extract_val_valid env { ptr := p1.widen none, aligned := true } (.own 1) (.Ptr p_g) stdGlobalRefTy $$ Hp1 with ⟨Hp1, #Hpv_g⟩
  have hpv_g_cast : val_valid (GF := GF) T env (.Ptr p_g) stdGlobalRefTy ⊢ ptr_valid T env p_g (.Ref .Immutable unitPointee) := by
    unfold val_valid; dsimp only; iintro H; iexact H
  ihave #Hpv_g' := hpv_g_cast $$ Hpv_g
  iapply (live_wp_assign_addrOf_deref_local_uninit hwide
    (in_ptr_ty := .Ref .Immutable unitPointee) (out_ptr_ty := .Ref .Immutable unitPointee)
    (in_pointee := unitPointee) (out_pointee := unitPointee) (pt_ty := unitTy) (sz := ⟨0⟩) (al := ⟨0⟩)
    (p_ptr := p_g) (dq_r := .own 1) (dq_p := dq_g) (v := .Tuple []))
  { exact hbb0 }; { rfl }; { rfl }; { exact hf4 }; { exact hlive.get (by live_mem) }; { exact hf1 }; { exact hlive.get (by live_mem) }
  { exact hwf1 }; { exact hwf1 }; { rfl }; { rfl }; { exact hmeta }
  { simp [unitPointee, hmeta]; rfl }; { simp [unitPointee, hmeta]; rfl }
  { simp [unitPointee, hmeta]; rfl }; { simp [unitPointee, hmeta]; rfl }; { exact hlay_u }
  inext; isplitl [Hun_t4]; { iexact Hun_t4 }; isplitl [Hp1]; { iexact Hp1 }; isplitl [Hg_pts]; { iexact Hg_pts }
  isplitl []; { iexact Hg_inb }; isplitl []; { iexact Hpv_g' }
  iintro Hpt4 Hp1 Hg_pts _
  std_sl_hl hlive pt5 id5 hprov5 Htok_t5 Hun_t5 at t5 with hbb0, hf5, hsz_nn
  std_load_un_hb hwide hlive Hun_t5 Hp2 Hpt5 with hbb0, hf5, hf2, hwf2, stdNonNullThinTy_hasNoSafePtrs
  std_sl_hl hlive pt6 id6 hprov6 Htok_t6 Hun_t6 at t6 with hbb0, hf6, hsz_lay
  std_load_un_hb hwide hlive Hun_t6 Hp3 Hpt6 with hbb0, hf6, hf3, hwf3, stdLayoutTy_hasNoSafePtrs
  let D_g : IProp GF := iprop(live_place_pts T env { ptr := p_g, aligned := true } dq_g (.Tuple []) unitTy ∗
    live_place_inbounds T { ptr := p_g, aligned := true } ⟨0⟩)
  let Pre_impl : SpecList (MrValue × Ty) → IProp GF := fun args => iprop(
    ⌜args = [(.Ptr p_g, stdGlobalRefTy), (.Ptr (ptr.widen none), stdNonNullThinTy), (stdLayoutVal sz.bytes d, stdLayoutTy)] ∧
      p_g.metadata = none⌝ ∗
    live_place_pts T env { ptr := p_g, aligned := true } dq_g (.Tuple []) unitTy ∗
    live_place_inbounds T { ptr := p_g, aligned := true } ⟨0⟩ ∗
    stackSlotTok T aid .Heap ptr.addr sz al ∗
    live_place_pts_uninit T env { ptr := ptr.widen none, aligned := true } (.own 1) elemTy)
  let Post_impl : MrValue → IProp GF := fun rv => iprop(⌜rv = .Tuple []⌝ ∗
    live_place_pts T env { ptr := p_g, aligned := true } dq_g (.Tuple []) unitTy ∗
    live_place_inbounds T { ptr := p_g, aligned := true } ⟨0⟩)
  iapply (std_live_wp_call_3_ptr1 hwide
    (arg1Val := .Ptr p_g) (arg2Val := .Ptr (ptr.widen none)) (arg3Val := stdLayoutVal sz.bytes d)
    (D1 := D_g) (P_pre := iprop(stackSlotTok T aid .Heap ptr.addr sz al ∗
      live_place_pts_uninit T env { ptr := ptr.widen none, aligned := true } (.own 1) elemTy))
    (Pre := Pre_impl) (Post := Post_impl))
  { exact hbb0 }; { rfl }; { rfl }; { exact hf4 }; { exact hlive.get (by live_mem) }; { exact hwf1 }
  { iintro ⟨Hg_p, #Hg_i⟩
    ihave Hchk := live_checkValueDeref_ptr_sized (threadWP env TermPost) NoErrPost tid env
      { ptr := p_g, aligned := true } dq_g (.Tuple []) unitTy (.Ref .Immutable unitPointee) unitPointee ⟨0⟩ ⟨0⟩
      rfl (by simp [GlobalEnv.computeSize, unitPointee, hmeta]; rfl) rfl $$ [Hg_p Hg_i]
    · iframe Hg_p Hg_i
    iexact Hchk }
  { exact hf5 }; { exact hlive.get (by live_mem) }; { exact hwf2 }; { exact stdNonNullThinTy_hasNoSafePtrs }
  { exact hf6 }; { exact hlive.get (by live_mem) }; { exact hwf3 }; { exact stdLayoutTy_hasNoSafePtrs }
  { exact hf0 }; { exact hlive.get (by live_mem) }; { exact himpl_ptr }; { exact himpl_from }
  { exact himpl_wf }; { exact himpl_vsz }; { exact himpl_conv }; { exact himpl_ret }
  { exact std_abi_self_unit }; { exact himpl_args }
  { exact himpl_a1 }; { exact std_abi_self_ref_global }
  { exact himpl_a2 }; { exact std_abi_self_nonNull .None (Or.inl rfl) }
  { exact himpl_a3 }; { exact std_abi_self_layout }
  { iintro ⟨⟨Htok_h, Hun_h⟩, Hg_p, #Hg_i⟩
    dsimp only [Pre_impl]; isplitr; { ipureintro; exact ⟨rfl, hmeta⟩ }
    iframe Hg_p Hg_i Htok_h Hun_h }
  inext; isplitl [Hun0]; { iexact Hun0 }; isplitl [Hpt4]; { iexact Hpt4 }
  isplitl [Hg_pts]; { dsimp only [D_g]; iframe Hg_pts Hg_inb }
  isplitl [Hpt5]; { iexact Hpt5 }; isplitl [Hpt6]; { iexact Hpt6 }
  isplitl [Htok_heap Hun_heap]; { iframe Htok_heap Hun_heap }
  isplitr; { iexact Himpl }
  iintro %rv0 ⟨%hrv0, Hg_pts, _⟩ _ Hp0 Hun_t4 Hun_t5 Hun_t6; subst hrv0
  dsimp only [StackFrame.jumpToBlock]
  std_opt_val_goto hwide hlive hwf0 Hp0 hno0 at hbbw1, hf0, hw1
  std_sd_un_hb hlive Htok_t6 Hun_t6 at t6 with hbb1, hf6
  std_sd_un_hb hlive Htok_t5 Hun_t5 at t5 with hbb1, hf5
  std_sd_un_hb hlive Htok_t4 Hun_t4 at t4 with hbb1, hf4
  iapply (std_return_fn_3 hwide (callers := callers) (caller_fr := caller_fr)
    (bound := ln 4) (r := ln 0) (a1 := ln 1) (a2 := ln 2) (a3 := ln 3)
    (ret_ty := unitTy) (ty1 := stdGlobalRefTy) (ty2 := stdNonNullThinTy) (ty3 := stdLayoutTy)
    (ret_val := .Tuple []) (v1 := .Ptr p_g) (v2 := .Ptr (ptr.widen none)) (v3 := stdLayoutVal sz.bytes d)
    (ret_id := id0) (id1 := id1) (id2 := id2) (id3 := id3)
    (ret_sz := ⟨0⟩) (sz1 := Target.ptrSize T) (sz2 := Target.ptrSize T) (sz3 := ⟨16⟩)
    (ret_al := ⟨0⟩) (al1 := Target.ptrAlign T) (al2 := Target.ptrAlign T) (al3 := ⟨3⟩)
    (Post := Post_impl))
  { rfl }; { exact hbb1 }; { rfl }; { rfl }; { exact hret }
  { decide }; { decide }; { decide }
  { exact hlive }; { exact hf0 }; { exact hf1 }; { exact hf2 }; { exact hf3 }
  { exact hprov0 }; { exact hprov1 }; { exact hprov2 }; { exact hprov3 }
  { exact hlay0 }; { exact hlay1 }; { exact hlay2 }; { exact hlay3 }; { exact hwf0 }; { exact hno0 }
  isplitl [Htok0]; { iexact Htok0 }; isplitl [Hp0]; { iexact Hp0 }
  isplitl [Htok1]; { iexact Htok1 }; isplitl [Hp1]; { iexact Hp1 }
  isplitl [Htok2]; { iexact Htok2 }; isplitl [Hp2]; { iexact Hp2 }
  isplitl [Htok3]; { iexact Htok3 }; isplitl [Hp3]; { iexact Hp3 }
  isplitl [Hdst]; { iexact Hdst }; isplitl [Hcont]; { iexact Hcont }
  isplitr; { ipureintro; rfl }; iframe Hg_pts Hg_inb

end StdAlloc

end LLBC.Showcases
