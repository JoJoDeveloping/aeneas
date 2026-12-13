/-
  Wave-4A Core Slice Stdlib Specs (`Aeneas.Stdlib.SliceOpsWPCore`, companion to `MemAndSliceOpsWPCore`):
  - Section 1: Element bounds accessors, pure extractors, deref checks, & `LCfgWP` combinators.
  - Section 2: `core::ptr::metadata`, `<[T]>::len` (`sliceLen_lfn_wp` & `sliceLen_direct_lfn_wp`).
  - Section 3: `<[T]>::index` (`sliceIndexShr_lfn_wp`) & `<[T]>::index_mut` (`sliceIndexMut_lfn_wp`).
  - Section 4: `core::slice::from_raw_parts{,_mut}` wrappers & silent kernel canaries.
-/
import Proofs.Aeneas.Stdlib.MemAndSliceOpsWPCore

set_option autoImplicit false
set_option relaxedAutoImplicit false

local stepindex Nat

namespace Aeneas.Stdlib

open _root_.Iris _root_.Iris.Std _root_.Iris.Algebra _root_.Iris.BI _root_.Iris.ProofMode
open _root_.IrisITree
open _root_.Specr _root_.MiniRust _root_.MiniRust.Poly _root_.MiniRust.Iris
open _root_.LLBC _root_.LLBC.IrisExt
open _root_.Aeneas.Std _root_.Aeneas.ITree _root_.Aeneas.HiRel _root_.Aeneas.IrisWP

/-! ## Section 1: Slice Element Bounds, Deref Checks, & `LCfgWP` Combinators -/

section SliceOpsHelpers

variable {T : Type} [Target T] {hlc : HasLC} {GF : BundledGFunctors}
  [InvGS_gen hlc GF] [BasicMemGS T GF] [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF]
  [LLBCBaseGS GF] {Eff : _root_.ITree.Effect.{0}} {pc : ProgCtx T}

private abbrev mrNoErr {GF : BundledGFunctors} : TerminationInfo → IProp GF :=
  MiniRust.Iris.NoErrPost

private theorem thread_jumpToBlock_append_singleton {M : Type} [Memory M]
    (callers : SpecList (StackFrame M)) (fr : StackFrame M)
    (st : ThreadState) (up : SpecList (ThinPointer (Memory.Provenance M)))
    (nb : BbName) :
    ({ stack := callers ++ [fr], state := st, unwind_payloads := up } :
      Thread M).jumpToBlock nb =
      .ret { stack := callers ++ [fr.jumpToBlock nb], state := st, unwind_payloads := up } := by
  unfold Thread.jumpToBlock Thread.mutateCurFrame
  have hne : ((callers ++ [fr]).isEmpty) = false := by cases callers <;> rfl
  have hge : decide ((callers ++ [fr]).len - 1 ≥ 0) = true := by
    apply decide_eq_true
    change ((callers ++ [fr]).length : Int) - 1 ≥ 0
    simp
  have htoNat : ((callers ++ [fr]).len - 1).toNat = callers.length := by
    change (((callers ++ [fr]).length : Int) - 1).toNat = callers.length
    simp
  have hget : (callers ++ [fr])[callers.length]? = some fr := by simp
  have hset : (callers ++ [fr]).set callers.length (fr.jumpToBlock nb) = callers ++ [fr.jumpToBlock nb] := by
    induction callers with
    | nil => rfl
    | cons _ _ _ => simp
  simp only [hne, Bool.false_eq_true, ↓reduceIte, SpecList.mutateAtM, SpecList.indexAtM,
    assertM, hge, htoNat, hget, Option.unwrapM, Bind.bind, Pure.pure,
    liftM, MonadLiftT.monadLift, Specr.ITree.bind, Specr.ITree.pure, hset]

private theorem usizeTy_layout?_ptrSize (hwf : (Ty.Int (IntType.usizeTy T)).Wf T pc.env.prog) :
    ∃ ual : Align, (Ty.Int (IntType.usizeTy T)).layout? T = some (.Sized (Target.ptrSize T) ual) := by
  have h1 : (Ty.Int (IntType.usizeTy T)).checkWf T pc.env.prog = .ok () := by
    rw [Ty.Wf] at hwf
    cases hx : (Ty.Int (IntType.usizeTy T)).checkWf T pc.env.prog with
    | ok u => cases u; rfl
    | error _ => simp [hx, Except.isOk, Except.toBool] at hwf
  have hpow : SpecInt.isPowerOfTwo (Target.ptrSize T).bytes = true := by
    cases hp : SpecInt.isPowerOfTwo (Target.ptrSize T).bytes with
    | true => rfl
    | false =>
      exfalso
      have hwf_i : (IntType.usizeTy T).checkWf = .error "IntType: size is not power of two" := by
        simp [IntType.checkWf, IntType.usizeTy, ensureWfPure, hp]
      rw [Ty.checkWf] at h1
      change ((IntType.usizeTy T).checkWf >>= _) = .ok () at h1
      rw [hwf_i] at h1
      cases h1
  refine ⟨min ⟨(Target.ptrSize T).bytes.toNat.log2⟩ (Target.intMaxAlign T), ?_⟩
  simp [Ty.layout?, IntType.align?, IntType.usizeTy, Align.fromBytes, hpow]

private theorem lfn_wp_of_pure_live_fn_spec (TermPost : TerminationInfo → IProp GF)
    (func : Function) (P : SpecList (MrValue × Ty) → Prop) (Q : MrValue → Prop)
    (R : LLBCThreadId → IProp GF) (spec : LFnSpec GF)
    (hpre : ∀ γt args, spec.Pre γt args ⊢@{IProp GF} |={⊤}=> ⌜P args⌝ ∗ R γt)
    (hpost : ∀ γt rv, ⌜Q rv⌝ ∗ R γt ⊢@{IProp GF} |={⊤}=> spec.Post γt rv) :
    live_fn_spec pc.env TermPost func (fun args => iprop(⌜P args⌝)) (fun rv => iprop(⌜Q rv⌝)) ⊢@{IProp GF}
      lfn_wp pc TermPost func spec := by
  unfold live_fn_spec lfn_wp live_fn_wp
  iintro #Hspec %γt %F %tid %callers %caller_fr %nb %ub %caller_ret_ptr %st %up
  iintro %callee_fr %ret_ptr %arg_ptrs %args %callee_ret_ty %hp ⟨Hpre, Hpool⟩ Hret Hargs Hdst Hcont
  iapply threadWP_fupd
  imod hpre γt args $$ Hpre with ⟨%hP, HR⟩
  imodintro
  iapply Hspec $$ %tid %callers %caller_fr %nb %ub %caller_ret_ptr %st %up
    %callee_fr %ret_ptr %arg_ptrs %args %callee_ret_ty [] [] Hret Hargs Hdst [HR Hpool Hcont]
  · ipureintro; exact hp
  · ipureintro; exact hP
  · iintro %rv %cth %hjmp %hQ Hpts
    iapply threadWP_fupd
    imod hpost γt rv $$ [HR] with Hpost'
    · isplitr; · ipureintro; exact hQ
      iexact HR
    imodintro
    iapply Hcont $$ %rv %cth [] [Hpost' Hpool] Hpts
    · ipureintro; exact hjmp
    · isplitl [Hpost']; · iexact Hpost'
      iexact Hpool

private theorem lfn_wp_with_pers (P : IProp GF) [Persistent P] (TermPost : TerminationInfo → IProp GF)
    (func : Function) (spec : LFnSpec GF)
    (h : ⊢@{IProp GF} lfn_wp pc TermPost func
      { Pre := fun γt args => iprop(P ∗ spec.Pre γt args), Post := spec.Post }) :
    P ⊢@{IProp GF} lfn_wp pc TermPost func spec := by
  unfold lfn_wp live_fn_wp
  iintro #HP %γt %F %tid %callers %caller_fr %nb %ub %caller_ret_ptr %st %up
  iintro %callee_fr %ret_ptr %arg_ptrs %args %callee_ret_ty %hp ⟨Hpre, Hpool⟩ Hret Hargs Hdst Hcont
  ihave Hw := h
  iunfold lfn_wp at Hw
  iunfold live_fn_wp at Hw
  iapply Hw $$ %γt %F %tid %callers %caller_fr %nb %ub %caller_ret_ptr %st %up
    %callee_fr %ret_ptr %arg_ptrs %args %callee_ret_ty [] [Hpre Hpool] Hret Hargs Hdst Hcont
  · ipureintro; exact hp
  · isplitl [Hpre]
    · isplitr; · iexact HP
      iexact Hpre
    · iexact Hpool

private theorem sliceElemPlace_eq_index (p_slice : MrPlace) (elemSz : Size) (i : Nat) :
    let ptr' : MrThinPtr :=
      { addr := p_slice.ptr.thin_pointer.addr + elemSz.bytes * Int.ofNat i
        provenance := p_slice.ptr.thin_pointer.provenance }
    ({ p_slice with ptr := ptr'.widen none } : MrPlace) = sliceElemPlace p_slice elemSz i := by
  simp only [sliceElemPlace, placeOffset, Size.bytes, Int.ofNat_eq_natCast,
    Int.natCast_mul, Int.mul_comm]

omit [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF] in
private theorem slice_shrHiPlace_pure (H_T : HiTyRel T GF Eff pc)
    (hsized : H_T.semInterp.resolvedTy.pointee.layout.isSized = true)
    (γt : LLBCThreadId) (q : Qp) (p_slice : MrPlace)
    (xs : List H_T.HiTy) (ws : List H_T.ShrWit) (us : List LLBCVal) :
    (sliceHiTyRel H_T hsized).shrHiPlace γt q p_slice xs ws (.slice us) ⊢@{IProp GF}
      ⌜ws.length = xs.length ∧ us.length = xs.length ∧
        SlicePlacePure T p_slice (sliceElemAl H_T hsized) xs.length⌝ ∗
      (sliceHiTyRel H_T hsized).shrHiPlace γt q p_slice xs ws (.slice us) := by
  let br := sliceDirectBridge H_T hsized
  unfold HiTyRel.shrHiPlace
  dsimp only [sliceHiTyRel, sliceHiTyRelWithSem, sliceShrRel]
  iintro ⟨⟨%hwlen, HshrRel⟩, Hspl⟩
  ihave %hzlen := BigSepL2.bigSepL2_length $$ HshrRel
  have hus_len : us.length = xs.length := by
    have hz : (xs.zip ws).length = min xs.length ws.length := List.length_zip
    omega
  icases (br.shrPlace_slice_iff γt q p_slice us).mp $$ Hspl with Hspl'
  iunfold sliceShrPlace at Hspl'
  icases Hspl' with ⟨%hp_pure, Helems⟩
  isplitr
  · ipureintro
    exact ⟨hwlen, hus_len, hus_len ▸ hp_pure⟩
  · isplitl [HshrRel]
    · isplitr; · ipureintro; exact hwlen
      iexact HshrRel
    · iapply (br.shrPlace_slice_iff γt q p_slice us).mpr
      dsimp only [sliceShrPlace]
      isplitr; · ipureintro; exact hp_pure
      iexact Helems

omit [InvGS_gen hlc GF] [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF] [LLBCBaseGS GF] in
/-- Reversible accessor narrowing a slice `ptr_inbounds_alive` over `len` elements down to
    element `i < len` at `(sliceElemPlace p_slice elemSz i).ptr.thin_pointer`. -/
private theorem ptr_inbounds_alive_slice_elem_acc
    (p_slice : MrPlace) (elemSz : Size) (len i : Nat) (dq_al : DFrac) (hi : i < len) :
    ptr_inbounds_alive T p_slice.ptr.thin_pointer (elemSz.bytes * Int.ofNat len) dq_al ⊢@{IProp GF}
      ptr_inbounds_alive T (sliceElemPlace p_slice elemSz i).ptr.thin_pointer elemSz.bytes dq_al ∗
      (ptr_inbounds_alive T (sliceElemPlace p_slice elemSz i).ptr.thin_pointer elemSz.bytes dq_al -∗
        ptr_inbounds_alive T p_slice.ptr.thin_pointer (elemSz.bytes * Int.ofNat len) dq_al) := by
  by_cases hz : elemSz.bytesNat = 0
  · have hsz0 : elemSz.bytes = 0 := by
      cases elemSz; simp [Size.bytes, Size.bytesNat] at hz ⊢; exact hz
    unfold ptr_inbounds_alive
    simp only [hsz0, Int.zero_mul, ↓reduceIte]
    iintro _; isplitr; · itrivial
    iintro _; itrivial
  · have hsz_pos : 0 < elemSz.bytesNat := Nat.pos_of_ne_zero hz
    have hlen_pos : 0 < len := Nat.zero_lt_of_lt hi
    have hsz_gt : 0 < elemSz.bytes := by
      change (0 : Int) < elemSz.raw; exact_mod_cast hsz_pos
    have hsz_ne : elemSz.bytes ≠ 0 := Int.ne_of_gt hsz_gt
    have htot_gt : 0 < elemSz.bytes * Int.ofNat len := by
      have h : (0 : Int) < (elemSz.raw : Int) * (len : Int) := by
        exact_mod_cast Nat.mul_pos hsz_pos hlen_pos
      simp only [Size.bytes, Int.ofNat_eq_natCast]; exact h
    have htot_ne : elemSz.bytes * Int.ofNat len ≠ 0 := Int.ne_of_gt htot_gt
    have hpi_sl : ∀ dq', (ptr_inbounds_alive (T := T) (GF := GF)
          p_slice.ptr.thin_pointer (elemSz.bytes * Int.ofNat len) dq' : IProp GF) =
        iprop(∃ id kind ba asz aal,
          ⌜p_slice.ptr.thin_pointer.provenance = some (id, ()) ∧
            0 ≤ p_slice.ptr.thin_pointer.addr - ba ∧
            (p_slice.ptr.thin_pointer.addr - ba) + ((elemSz.bytes * Int.ofNat len).natAbs : Int) ≤ asz.bytes⌝ ∗
          alloc_info (T := T) id kind ba asz aal ∗
          alloc_alive (T := T) id kind asz dq') := by
      intro dq'; unfold ptr_inbounds_alive; simp only [htot_ne, htot_gt, ↓reduceIte]
    have hpi_el : ∀ dq', (ptr_inbounds_alive (T := T) (GF := GF)
          (sliceElemPlace p_slice elemSz i).ptr.thin_pointer elemSz.bytes dq' : IProp GF) =
        iprop(∃ id kind ba asz aal,
          ⌜(sliceElemPlace p_slice elemSz i).ptr.thin_pointer.provenance = some (id, ()) ∧
            0 ≤ (sliceElemPlace p_slice elemSz i).ptr.thin_pointer.addr - ba ∧
            ((sliceElemPlace p_slice elemSz i).ptr.thin_pointer.addr - ba) + (elemSz.bytes.natAbs : Int) ≤ asz.bytes⌝ ∗
          alloc_info (T := T) id kind ba asz aal ∗
          alloc_alive (T := T) id kind asz dq') := by
      intro dq'; unfold ptr_inbounds_alive; simp only [hsz_ne, hsz_gt, ↓reduceIte]
    rw [hpi_sl dq_al, hpi_el dq_al]
    iintro ⟨%id, %kind, %ba, %asz, %aal, ⟨%hprov, %hge, %hle⟩, #Hinfo, Hal⟩
    have hprov_el : (sliceElemPlace p_slice elemSz i).ptr.thin_pointer.provenance = some (id, ()) := by
      simpa [sliceElemPlace_provenance] using hprov
    have haddr_el : (sliceElemPlace p_slice elemSz i).ptr.thin_pointer.addr - ba =
        (p_slice.ptr.thin_pointer.addr - ba) + elemSz.bytes * Int.ofNat i := by
      rw [sliceElemPlace_addr]
      change (p_slice.ptr.thin_pointer.addr + Int.ofNat (i * elemSz.raw)) - ba =
        (p_slice.ptr.thin_pointer.addr - ba) + Int.ofNat elemSz.raw * Int.ofNat i
      rw [Int.ofNat_eq_natCast, Int.natCast_mul, Int.ofNat_eq_natCast, Int.ofNat_eq_natCast,
        Int.mul_comm (i : Int) (elemSz.raw : Int), Int.sub_eq_add_neg, Int.sub_eq_add_neg,
        Int.add_right_comm]
    have hge_el : 0 ≤ (sliceElemPlace p_slice elemSz i).ptr.thin_pointer.addr - ba := by
      rw [haddr_el]
      exact Int.add_nonneg hge (Int.mul_nonneg (Int.le_of_lt hsz_gt) (Int.natCast_nonneg _))
    have hle_el : ((sliceElemPlace p_slice elemSz i).ptr.thin_pointer.addr - ba) + (elemSz.bytes.natAbs : Int) ≤ asz.bytes := by
      rw [haddr_el]
      have h1 : (elemSz.bytes.natAbs : Int) = elemSz.bytes := Int.natAbs_of_nonneg (Int.le_of_lt hsz_gt)
      have h2 : ((elemSz.bytes * Int.ofNat len).natAbs : Int) = elemSz.bytes * Int.ofNat len :=
        Int.natAbs_of_nonneg (Int.le_of_lt htot_gt)
      have h4 : elemSz.bytes * Int.ofNat i + elemSz.bytes ≤ elemSz.bytes * Int.ofNat len := by
        have hmul : elemSz.bytes * Int.ofNat (i + 1) ≤ elemSz.bytes * Int.ofNat len :=
          Int.mul_le_mul_of_nonneg_left (Int.ofNat_le.mpr hi) (Int.le_of_lt hsz_gt)
        have hstep : elemSz.bytes * Int.ofNat i + elemSz.bytes = elemSz.bytes * Int.ofNat (i + 1) := by
          simp only [Int.ofNat_eq_natCast, Int.natCast_add, Int.natCast_one, Int.mul_add, Int.mul_one]
        exact Int.le_trans (Int.le_of_eq hstep) hmul
      calc ((p_slice.ptr.thin_pointer.addr - ba) + elemSz.bytes * Int.ofNat i) + (elemSz.bytes.natAbs : Int)
          = (p_slice.ptr.thin_pointer.addr - ba) + (elemSz.bytes * Int.ofNat i + elemSz.bytes) := by
              rw [h1, Int.add_assoc]
        _ ≤ (p_slice.ptr.thin_pointer.addr - ba) + elemSz.bytes * Int.ofNat len :=
              Int.add_le_add_left h4 _
        _ ≤ asz.bytes := by rw [← h2]; exact hle
    isplitl [Hal]
    · iexists id, kind, ba, asz, aal
      isplitr; · ipureintro; exact ⟨hprov_el, hge_el, hle_el⟩
      iframe Hinfo Hal
    · iintro ⟨%id', %k', %ba', %asz', %aal', ⟨%hprov', _, _⟩, #Hi', Hal'⟩
      have hid' : id = id' := by rw [hprov_el] at hprov'; cases hprov'; rfl
      subst hid'
      ihave %heq := alloc_info_agree (T := T) id kind k' ba ba' asz asz' aal aal' $$ Hinfo Hi'
      obtain ⟨rfl, rfl, rfl, rfl⟩ := heq
      iexists id, kind, ba, asz, aal
      isplitr; · ipureintro; exact ⟨hprov, hge, hle⟩
      iframe Hinfo Hal'

omit [InvGS_gen hlc GF] [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF] [LLBCBaseGS GF] in
private theorem live_place_inbounds_slice_elem
    (p_slice : MrPlace) (elemSz : Size) (len i : Nat) (hi : i < len) :
    live_place_inbounds T p_slice ⟨len * elemSz.raw⟩ ⊢@{IProp GF}
      live_place_inbounds T (sliceElemPlace p_slice elemSz i) elemSz := by
  by_cases hz : elemSz.bytesNat = 0
  · unfold live_place_inbounds; simp only [hz, ↓reduceIte]; iintro _; itrivial
  · have hsz_pos : 0 < elemSz.bytesNat := Nat.pos_of_ne_zero hz
    have hlen_pos : 0 < len := Nat.zero_lt_of_lt hi
    have htot_pos : (⟨len * elemSz.raw⟩ : Size).bytesNat ≠ 0 := by
      change len * elemSz.bytesNat ≠ 0; exact Nat.mul_ne_zero (Nat.ne_of_gt hlen_pos) hz
    have hinb_sl : (live_place_inbounds (T := T) (GF := GF) p_slice ⟨len * elemSz.raw⟩ : IProp GF) =
        iprop(∃ id kind ba asz aal,
          ⌜p_slice.ptr.thin_pointer.provenance = some (id, ()) ∧
            0 ≤ p_slice.ptr.thin_pointer.addr - ba ∧
            (p_slice.ptr.thin_pointer.addr - ba) + (⟨len * elemSz.raw⟩ : Size).bytes ≤ asz.bytes⌝ ∗
          alloc_info (T := T) id kind ba asz aal) := by
      unfold live_place_inbounds; simp only [htot_pos, ↓reduceIte]
    have hinb_el : (live_place_inbounds (T := T) (GF := GF) (sliceElemPlace p_slice elemSz i) elemSz : IProp GF) =
        iprop(∃ id kind ba asz aal,
          ⌜(sliceElemPlace p_slice elemSz i).ptr.thin_pointer.provenance = some (id, ()) ∧
            0 ≤ (sliceElemPlace p_slice elemSz i).ptr.thin_pointer.addr - ba ∧
            ((sliceElemPlace p_slice elemSz i).ptr.thin_pointer.addr - ba) + elemSz.bytes ≤ asz.bytes⌝ ∗
          alloc_info (T := T) id kind ba asz aal) := by
      unfold live_place_inbounds; simp only [hz, ↓reduceIte]
    rw [hinb_sl, hinb_el]
    iintro ⟨%id, %kind, %ba, %asz, %aal, ⟨%hprov, %hge, %hle⟩, #Hinfo⟩
    have hprov_el : (sliceElemPlace p_slice elemSz i).ptr.thin_pointer.provenance = some (id, ()) := by
      simpa [sliceElemPlace_provenance] using hprov
    have haddr_el : (sliceElemPlace p_slice elemSz i).ptr.thin_pointer.addr - ba =
        (p_slice.ptr.thin_pointer.addr - ba) + elemSz.bytes * Int.ofNat i := by
      rw [sliceElemPlace_addr]
      change (p_slice.ptr.thin_pointer.addr + Int.ofNat (i * elemSz.raw)) - ba =
        (p_slice.ptr.thin_pointer.addr - ba) + Int.ofNat elemSz.raw * Int.ofNat i
      rw [Int.ofNat_eq_natCast, Int.natCast_mul, Int.ofNat_eq_natCast, Int.ofNat_eq_natCast,
        Int.mul_comm (i : Int) (elemSz.raw : Int), Int.sub_eq_add_neg, Int.sub_eq_add_neg,
        Int.add_right_comm]
    have hle_el : ((sliceElemPlace p_slice elemSz i).ptr.thin_pointer.addr - ba) + elemSz.bytes ≤ asz.bytes := by
      rw [haddr_el]
      have htot_eq : (⟨len * elemSz.raw⟩ : Size).bytes = elemSz.bytes * Int.ofNat len := by
        simp only [Size.bytes, Int.ofNat_eq_natCast, Int.natCast_mul, Int.mul_comm]
      have h4 : elemSz.bytes * Int.ofNat i + elemSz.bytes ≤ elemSz.bytes * Int.ofNat len := by
        have hmul : elemSz.bytes * Int.ofNat (i + 1) ≤ elemSz.bytes * Int.ofNat len :=
          Int.mul_le_mul_of_nonneg_left (Int.ofNat_le.mpr hi) (Int.natCast_nonneg _)
        have hstep : elemSz.bytes * Int.ofNat i + elemSz.bytes = elemSz.bytes * Int.ofNat (i + 1) := by
          simp only [Int.ofNat_eq_natCast, Int.natCast_add, Int.natCast_one, Int.mul_add, Int.mul_one]
        exact Int.le_trans (Int.le_of_eq hstep) hmul
      calc ((p_slice.ptr.thin_pointer.addr - ba) + elemSz.bytes * Int.ofNat i) + elemSz.bytes
          = (p_slice.ptr.thin_pointer.addr - ba) + (elemSz.bytes * Int.ofNat i + elemSz.bytes) :=
              Int.add_assoc _ _ _
        _ ≤ (p_slice.ptr.thin_pointer.addr - ba) + elemSz.bytes * Int.ofNat len :=
              Int.add_le_add_left h4 _
        _ ≤ asz.bytes := by rw [← htot_eq]; exact hle
    iexists id, kind, ba, asz, aal
    isplitr
    · ipureintro
      refine ⟨hprov_el, ?_, hle_el⟩
      rw [haddr_el]
      exact Int.add_nonneg hge (Int.mul_nonneg (Int.natCast_nonneg _) (Int.natCast_nonneg _))
    · iexact Hinfo

omit [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF] in
private theorem slice_computeSize_eq (H_T : HiTyRel T GF Eff pc)
    (hsized : H_T.semInterp.resolvedTy.pointee.layout.isSized = true)
    (p_slice : MrPlace) (len : Nat)
    (hmeta : p_slice.ptr.metadata = some (.ElementCount (Int.ofNat len))) :
    let elemSz := sliceElemSz H_T hsized
    let slPointee := (sliceHiTyRel H_T hsized).semInterp.resolvedTy.pointee
    pc.env.computeSize slPointee.layout p_slice.ptr.metadata = .ret ⟨len * elemSz.raw⟩ := by
  intro elemSz slPointee
  have hmul : elemSz.mulM (Int.ofNat len) = .ret ⟨len * elemSz.raw⟩ := by
    unfold Size.mulM Size.fromBytes
    have hnn : ¬ (elemSz.bytes * Int.ofNat len < 0) :=
      Int.not_lt.mpr (Int.mul_nonneg (Int.natCast_nonneg _) (Int.natCast_nonneg _))
    simp only [hnn, ↓reduceIte, Option.unwrapM, Pure.pure]
    change ITree.ret ({ raw := (elemSz.bytes * Int.ofNat len).toNat } : Size) = _
    congr 1; simp only [Size.bytes, Int.ofNat_eq_natCast]; rw [← Int.natCast_mul, Int.toNat_natCast, Nat.mul_comm]
  change pc.env.computeSize (.Slice elemSz (sliceElemAl H_T hsized)) p_slice.ptr.metadata = _
  unfold GlobalEnv.computeSize LayoutStrategy.computeSizeAndAlign
  rw [hmeta]; dsimp only; rw [hmul]; rfl

private theorem iwp_checkValueDerefLang_sliceShr
    (TermPost : TerminationInfo → IProp GF)
    (H_T : HiTyRel T GF Eff pc) (hsized : H_T.semInterp.resolvedTy.pointee.layout.isSized = true)
    (H_inbAcc : SliceShrInboundsAcc H_T hsized ⊤)
    (tid : ThreadId) (γt : LLBCThreadId) (q : Qp) (p_slice : MrPlace)
    (xs : List H_T.HiTy) (ws : List H_T.ShrWit) (us : List LLBCVal)
    (hmeta : p_slice.ptr.metadata = some (.ElementCount (Int.ofNat xs.length))) :
    let elemSz := sliceElemSz H_T hsized
    let refShrSliceTy := Ty.Ptr (.Ref .Immutable (sliceHiTyRel H_T hsized).semInterp.resolvedTy.pointee)
    iprop(live_place_inbounds T p_slice ⟨xs.length * elemSz.raw⟩ ∗
      (sliceHiTyRel H_T hsized).shrHiPlace γt q p_slice xs ws (.slice us)) ⊢
    WPi (embedLangStep tid (pc.env.checkValueDerefLang (.Ptr p_slice.ptr) refShrSliceTy).run) @>
      langH T (threadWP pc.env TermPost) mrNoErr; ⊤
      {{ fun () => iprop(live_place_inbounds T p_slice ⟨xs.length * elemSz.raw⟩ ∗
        (sliceHiTyRel H_T hsized).shrHiPlace γt q p_slice xs ws (.slice us)) }} := by
  intro elemSz refShrSliceTy
  let slPointee := (sliceHiTyRel H_T hsized).semInterp.resolvedTy.pointee
  have hsz_sl := slice_computeSize_eq H_T hsized p_slice xs.length hmeta
  iintro ⟨#Hinb, Hsl⟩
  iapply fupd_wpi
  imod H_inbAcc γt q p_slice xs ws us $$ [Hsl] with ⟨%dq_al, Hpi, Hclose⟩
  · iframe Hsl Hinb
  imodintro
  ihave Hwp := iwp_checkValueDerefLang_ptr (threadWP pc.env TermPost) mrNoErr tid (Ms := ⊤)
    pc.env p_slice.ptr (.Ref .Immutable slPointee)
    (ptr_inbounds_alive T p_slice.ptr.thin_pointer (elemSz.bytes * Int.ofNat xs.length) dq_al)
    (fun () => ptr_inbounds_alive T p_slice.ptr.thin_pointer (elemSz.bytes * Int.ofNat xs.length) dq_al)
    (by
      have htot_eq : (⟨xs.length * elemSz.raw⟩ : Size).bytes = elemSz.bytes * Int.ofNat xs.length := by
        simp only [Size.bytes, Int.ofNat_eq_natCast, Int.natCast_mul, Int.mul_comm]
      rw [← htot_eq]
      exact iwp_checkPtrDerefLang_inbounds_alive (threadWP pc.env TermPost) mrNoErr tid
        pc.env p_slice.ptr (.Ref .Immutable slPointee) slPointee ⟨xs.length * elemSz.raw⟩ dq_al rfl hsz_sl) $$
    Hpi
  iapply wpi_fupd
  iapply wpi_wand $$ Hwp
  iintro %u Hpi'; cases u
  imod Hclose $$ Hpi' with Hsl'
  imodintro
  iframe Hinb Hsl'

private theorem iwp_checkValueDerefLang_sliceOwn
    (TermPost : TerminationInfo → IProp GF)
    (H_T : HiTyRel T GF Eff pc) (hsized : H_T.semInterp.resolvedTy.pointee.layout.isSized = true)
    (tid : ThreadId) (γt : LLBCThreadId) (p_slice : MrPlace) (xs : List H_T.HiTy)
    (hmeta : p_slice.ptr.metadata = some (.ElementCount (Int.ofNat xs.length))) :
    let elemSz := sliceElemSz H_T hsized
    let refMutSliceTy := Ty.Ptr (.Ref .Mutable (sliceHiTyRel H_T hsized).semInterp.resolvedTy.pointee)
    iprop(live_place_inbounds T p_slice ⟨xs.length * elemSz.raw⟩ ∗
      (∃ vs_cur : List LLBCVal, (sliceHiTyRel H_T hsized).ownHiPlace γt p_slice xs (.slice vs_cur))) ⊢
    WPi (embedLangStep tid (pc.env.checkValueDerefLang (.Ptr p_slice.ptr) refMutSliceTy).run) @>
      langH T (threadWP pc.env TermPost) mrNoErr; ⊤
      {{ fun () => iprop(live_place_inbounds T p_slice ⟨xs.length * elemSz.raw⟩ ∗
        (∃ vs_cur : List LLBCVal, (sliceHiTyRel H_T hsized).ownHiPlace γt p_slice xs (.slice vs_cur))) }} := by
  intro elemSz refMutSliceTy
  let slPointee := (sliceHiTyRel H_T hsized).semInterp.resolvedTy.pointee
  have hsz_sl := slice_computeSize_eq H_T hsized p_slice xs.length hmeta
  iintro ⟨#Hinb, ⟨%vs_cur, Hsl⟩⟩
  icases sliceOwnHiPlace_ptr_inbounds_acc H_T hsized γt p_slice xs vs_cur $$ [Hsl] with
    ⟨%dq_al, Hpi, Hclose⟩
  · iframe Hsl Hinb
  ihave Hwp := iwp_checkValueDerefLang_ptr (threadWP pc.env TermPost) mrNoErr tid (Ms := ⊤)
    pc.env p_slice.ptr (.Ref .Mutable slPointee)
    (ptr_inbounds_alive T p_slice.ptr.thin_pointer (elemSz.bytes * Int.ofNat xs.length) dq_al)
    (fun () => ptr_inbounds_alive T p_slice.ptr.thin_pointer (elemSz.bytes * Int.ofNat xs.length) dq_al)
    (by
      have htot_eq : (⟨xs.length * elemSz.raw⟩ : Size).bytes = elemSz.bytes * Int.ofNat xs.length := by
        simp only [Size.bytes, Int.ofNat_eq_natCast, Int.natCast_mul, Int.mul_comm]
      rw [← htot_eq]
      exact iwp_checkPtrDerefLang_inbounds_alive (threadWP pc.env TermPost) mrNoErr tid
        pc.env p_slice.ptr (.Ref .Mutable slPointee) slPointee ⟨xs.length * elemSz.raw⟩ dq_al rfl hsz_sl) $$
    Hpi
  iapply wpi_fupd
  iapply wpi_wand $$ Hwp
  iintro %u Hpi'; cases u
  imod Hclose $$ Hpi' with ⟨%vs', _, Hsl'⟩
  imodintro
  isplitr; · iexact Hinb
  iexists vs'; iexact Hsl'

private theorem iwp_checkValueDerefLang_sliceElemShr
    (TermPost : TerminationInfo → IProp GF)
    (H_T : HiTyRel T GF Eff pc) (hsized : H_T.semInterp.resolvedTy.pointee.layout.isSized = true)
    (H_inbAcc : SliceShrInboundsAcc H_T hsized ⊤)
    (tid : ThreadId) (γt : LLBCThreadId) (q : Qp) (p_slice : MrPlace)
    (xs : List H_T.HiTy) (ws : List H_T.ShrWit) (us : List LLBCVal)
    (i : Nat) (hi : i < xs.length)
    (hpt_lay : H_T.semInterp.resolvedTy.pointee.layout = .Sized (sliceElemSz H_T hsized) (sliceElemAl H_T hsized)) :
    let elemSz := sliceElemSz H_T hsized
    let pointee := H_T.semInterp.resolvedTy.pointee
    let p_elem := sliceElemPlace p_slice elemSz i
    iprop(live_place_inbounds T p_slice ⟨xs.length * elemSz.raw⟩ ∗
      (sliceHiTyRel H_T hsized).shrHiPlace γt q p_slice xs ws (.slice us)) ⊢
    WPi (embedLangStep tid (pc.env.checkValueDerefLang (.Ptr p_elem.ptr) (.Ptr (.Ref .Immutable pointee))).run) @>
      langH T (threadWP pc.env TermPost) mrNoErr; ⊤
      {{ fun () => iprop(live_place_inbounds T p_slice ⟨xs.length * elemSz.raw⟩ ∗
        (sliceHiTyRel H_T hsized).shrHiPlace γt q p_slice xs ws (.slice us)) }} := by
  intro elemSz pointee p_elem
  have hsz_el : pc.env.computeSize pointee.layout p_elem.ptr.metadata = .ret elemSz := by
    unfold GlobalEnv.computeSize; rw [hpt_lay]; rfl
  iintro ⟨#Hinb, Hsl⟩
  iapply fupd_wpi
  imod H_inbAcc γt q p_slice xs ws us $$ [Hsl] with ⟨%dq_al, Hpi, Hclose⟩
  · iframe Hsl Hinb
  imodintro
  icases ptr_inbounds_alive_slice_elem_acc p_slice elemSz xs.length i dq_al hi $$ Hpi with ⟨Hpi_el, Hrestore_pi⟩
  ihave Hwp := iwp_checkValueDerefLang_ptr (threadWP pc.env TermPost) mrNoErr tid (Ms := ⊤)
    pc.env p_elem.ptr (.Ref .Immutable pointee)
    (ptr_inbounds_alive T p_elem.ptr.thin_pointer elemSz.bytes dq_al)
    (fun () => ptr_inbounds_alive T p_elem.ptr.thin_pointer elemSz.bytes dq_al)
    (iwp_checkPtrDerefLang_inbounds_alive (threadWP pc.env TermPost) mrNoErr tid
      pc.env p_elem.ptr (.Ref .Immutable pointee) pointee elemSz dq_al rfl hsz_el) $$ Hpi_el
  iapply wpi_fupd
  iapply wpi_wand $$ Hwp
  iintro %u Hpi_el'; cases u
  ihave Hpi' := Hrestore_pi $$ Hpi_el'
  imod Hclose $$ Hpi' with Hsl'
  imodintro
  iframe Hinb Hsl'

private theorem iwp_checkValueDerefLang_sliceElemOwn
    (TermPost : TerminationInfo → IProp GF)
    (H_T : HiTyRel T GF Eff pc) (hsized : H_T.semInterp.resolvedTy.pointee.layout.isSized = true)
    (tid : ThreadId) (γt : LLBCThreadId) (p_slice : MrPlace) (xs : List H_T.HiTy)
    (i : Nat) (hi : i < xs.length)
    (hpt_lay : H_T.semInterp.resolvedTy.pointee.layout = .Sized (sliceElemSz H_T hsized) (sliceElemAl H_T hsized)) :
    let elemSz := sliceElemSz H_T hsized
    let pointee := H_T.semInterp.resolvedTy.pointee
    let p_elem := sliceElemPlace p_slice elemSz i
    iprop(live_place_inbounds T p_slice ⟨xs.length * elemSz.raw⟩ ∗
      (∃ vs_cur : List LLBCVal, (sliceHiTyRel H_T hsized).ownHiPlace γt p_slice xs (.slice vs_cur))) ⊢
    WPi (embedLangStep tid (pc.env.checkValueDerefLang (.Ptr p_elem.ptr) (.Ptr (.Ref .Mutable pointee))).run) @>
      langH T (threadWP pc.env TermPost) mrNoErr; ⊤
      {{ fun () => iprop(live_place_inbounds T p_slice ⟨xs.length * elemSz.raw⟩ ∗
        (∃ vs_cur : List LLBCVal, (sliceHiTyRel H_T hsized).ownHiPlace γt p_slice xs (.slice vs_cur))) }} := by
  intro elemSz pointee p_elem
  have hsz_el : pc.env.computeSize pointee.layout p_elem.ptr.metadata = .ret elemSz := by
    unfold GlobalEnv.computeSize; rw [hpt_lay]; rfl
  iintro ⟨#Hinb, ⟨%vs_cur, Hsl⟩⟩
  icases sliceOwnHiPlace_ptr_inbounds_acc H_T hsized γt p_slice xs vs_cur $$ [Hsl] with
    ⟨%dq_al, Hpi, Hclose⟩
  · iframe Hsl Hinb
  icases ptr_inbounds_alive_slice_elem_acc p_slice elemSz xs.length i dq_al hi $$ Hpi with ⟨Hpi_el, Hrestore_pi⟩
  ihave Hwp := iwp_checkValueDerefLang_ptr (threadWP pc.env TermPost) mrNoErr tid (Ms := ⊤)
    pc.env p_elem.ptr (.Ref .Mutable pointee)
    (ptr_inbounds_alive T p_elem.ptr.thin_pointer elemSz.bytes dq_al)
    (fun () => ptr_inbounds_alive T p_elem.ptr.thin_pointer elemSz.bytes dq_al)
    (iwp_checkPtrDerefLang_inbounds_alive (threadWP pc.env TermPost) mrNoErr tid
      pc.env p_elem.ptr (.Ref .Mutable pointee) pointee elemSz dq_al rfl hsz_el) $$ Hpi_el
  iapply wpi_fupd
  iapply wpi_wand $$ Hwp
  iintro %u Hpi_el'; cases u
  ihave Hpi' := Hrestore_pi $$ Hpi_el'
  imod Hclose $$ Hpi' with ⟨%vs', _, Hsl'⟩
  imodintro
  isplitr; · iexact Hinb
  iexists vs'; iexact Hsl'

private theorem lstmt_validate_wp (γt : LLBCThreadId) (γf : GName)
    (SpawnOblig : ThreadId → Thread (BasicMem T) → IProp GF)
    (tid : ThreadId) {F₁ F₂ : CoPset}
    (self : Thread (BasicMem T)) (place : PlaceExpr) (fn_entry : Bool)
    (Φ : Thread (BasicMem T) → IProp GF) :
    LPlaceWP (emptyHiInstCtx (T := T) (GF := GF) (pc := pc)) γt γf SpawnOblig mrNoErr tid ⊤ F₁ F₂ self place
        (fun p ty =>
          iprop(∃ (v : MrValue) (D : IProp GF),
            ⌜ty.Wf T pc.env.prog ∧ Target.WidePtrWf T ∧
              (∃ init frame, self.stack = init ++ [frame]) ∧
              (D ⊢ WPi (embedLangStep tid (pc.env.checkValueDerefLang v ty).run) @>
                langH T SpawnOblig mrNoErr; ⊤ {{ fun () => D }})⌝ ∗
            live_place_pts T pc.env p (.own 1) v ty ∗ D ∗
            (live_place_pts T pc.env p (.own 1) v ty ∗ D -∗ Φ self))) ⊢@{IProp GF}
      LStmtWP (emptyHiInstCtx (T := T) (GF := GF) (pc := pc)) γt γf SpawnOblig mrNoErr tid ⊤ F₁ F₂ self
        (.Validate place fn_entry) Φ :=
  lstmt_validate_live emptyHiInstCtx γt γf SpawnOblig mrNoErr tid self place fn_entry Φ _ .rfl

private theorem lstmt_assign_uninit_wp (γt : LLBCThreadId) (γf : GName)
    (SpawnOblig : ThreadId → Thread (BasicMem T) → IProp GF)
    (tid : ThreadId) {F₁ F₂ F₃ : CoPset}
    (self : Thread (BasicMem T)) (dst : PlaceExpr) (src : ValueExpr)
    (Φ : Thread (BasicMem T) → IProp GF) :
    LPlaceWP (emptyHiInstCtx (T := T) (GF := GF) (pc := pc)) γt γf SpawnOblig mrNoErr tid ⊤ F₁ F₂ self dst
        (fun p ty_dst =>
          LValWP (emptyHiInstCtx (T := T) (GF := GF) (pc := pc)) γt γf SpawnOblig mrNoErr tid ⊤ F₂ F₃ self src
            (fun v ty_src =>
              iprop(⌜ty_dst = ty_src ∧ Target.WidePtrWf T ∧ ty_dst.Wf T pc.env.prog⌝ ∗
                live_place_pts_uninit T pc.env p (.own 1) ty_dst ∗
                val_valid T pc.env v ty_dst ∗
                (live_place_pts T pc.env p (.own 1) v ty_dst -∗ Φ self)))) ⊢@{IProp GF}
      LStmtWP (emptyHiInstCtx (T := T) (GF := GF) (pc := pc)) γt γf SpawnOblig mrNoErr tid ⊤ F₁ F₃ self
        (.Assign dst src) Φ :=
  lstmt_assign_uninit_live emptyHiInstCtx γt γf SpawnOblig mrNoErr tid self dst src Φ _ .rfl

private theorem lval_load_wp (γt : LLBCThreadId) (γf : GName)
    (SpawnOblig : ThreadId → Thread (BasicMem T) → IProp GF)
    (tid : ThreadId) {F₁ F₂ : CoPset}
    (self : Thread (BasicMem T)) (source : PlaceExpr)
    (Φ : MrValue → Ty → IProp GF) :
    LPlaceWP (emptyHiInstCtx (T := T) (GF := GF) (pc := pc)) γt γf SpawnOblig mrNoErr tid ⊤ F₁ F₂ self source
        (fun p ty => iprop(∃ dq v D,
          ⌜ty.Wf T pc.env.prog ∧
            (D ⊢ WPi (embedLangStep tid (pc.env.checkValueDerefLang v ty).run) @>
              langH T SpawnOblig mrNoErr; ⊤ {{ fun () => D }})⌝ ∗
          live_place_pts T pc.env p dq v ty ∗ D ∗
          (live_place_pts T pc.env p dq v ty ∗ D -∗ Φ v ty))) ⊢@{IProp GF}
      LValWP (emptyHiInstCtx (T := T) (GF := GF) (pc := pc)) γt γf SpawnOblig mrNoErr tid ⊤ F₁ F₂ self
        (.Load source) Φ :=
  lval_load_live emptyHiInstCtx γt γf SpawnOblig mrNoErr tid self source Φ _ .rfl

private theorem lplace_deref_safe_wp (γt : LLBCThreadId) (γf : GName)
    (SpawnOblig : ThreadId → Thread (BasicMem T) → IProp GF)
    (tid : ThreadId) {F₁ F₂ : CoPset}
    (self : Thread (BasicMem T)) (operand : ValueExpr) (ty : Ty)
    (Φ : MrPlace → Ty → IProp GF) :
    LValWP (emptyHiInstCtx (T := T) (GF := GF) (pc := pc)) γt γf SpawnOblig mrNoErr tid ⊤ F₁ F₂ self operand
        (fun val opTy => iprop(∃ ptr ptr_type pointee pAlign pSize tyLay tyAlign dq,
          ⌜val = .Ptr ptr ∧ opTy = .Ptr ptr_type ∧ ptr_type.safePointee = some pointee ∧
            pc.env.computeAlign pointee.layout ptr.metadata = .ret pAlign ∧
            pAlign.isAligned ptr.thin_pointer.addr = true ∧
            pc.env.computeSize pointee.layout ptr.metadata = .ret pSize ∧
            ty.layout T = .ret tyLay ∧ pc.env.computeAlign tyLay ptr.metadata = .ret tyAlign⌝ ∗
          ptr_inbounds_alive T ptr.thin_pointer pSize.bytes dq ∗
          (ptr_inbounds_alive T ptr.thin_pointer pSize.bytes dq -∗
            Φ { ptr := ptr, aligned := tyAlign.isAligned ptr.thin_pointer.addr } ty))) ⊢@{IProp GF}
      LPlaceWP (emptyHiInstCtx (T := T) (GF := GF) (pc := pc)) γt γf SpawnOblig mrNoErr tid ⊤ F₁ F₂ self
        (.Deref operand ty) Φ :=
  lplace_deref_safe emptyHiInstCtx γt γf SpawnOblig mrNoErr tid self operand ty Φ _ .rfl

private theorem lplace_index_slice_wp (γt : LLBCThreadId) (γf : GName)
    (SpawnOblig : ThreadId → Thread (BasicMem T) → IProp GF)
    (tid : ThreadId) {F₁ F₂ F₃ : CoPset}
    (self : Thread (BasicMem T)) (rootExpr : PlaceExpr) (indexExpr : ValueExpr)
    (Φ : MrPlace → Ty → IProp GF) :
    LPlaceWP (emptyHiInstCtx (T := T) (GF := GF) (pc := pc)) γt γf SpawnOblig mrNoErr tid ⊤ F₁ F₂ self rootExpr
        (fun root ty =>
          LValWP (emptyHiInstCtx (T := T) (GF := GF) (pc := pc)) γt γf SpawnOblig mrNoErr tid ⊤ F₂ F₃ self indexExpr
            (fun idxVal _ => iprop(∃ elem_ty count index elem_size elem_align dq,
              ⌜ty = .Slice elem_ty ∧
                root.ptr.metadata = some (.ElementCount count) ∧
                idxVal = .Int index ∧
                0 ≤ index ∧ index < count ∧
                elem_ty.layout T = .ret (.Sized elem_size elem_align) ∧
                SpecInt.inBounds (elem_size.bytes * index) .Signed (Target.ptrSize T) = true ∧
                SpecInt.inBounds (root.ptr.thin_pointer.addr + elem_size.bytes * index) .Unsigned
                  (Target.ptrSize T) = true⌝ ∗
              ptr_inbounds_alive T root.ptr.thin_pointer (elem_size.bytes * index) dq ∗
              (ptr_inbounds_alive T root.ptr.thin_pointer (elem_size.bytes * index) dq -∗
                let ptr' : MrThinPtr :=
                  { addr := root.ptr.thin_pointer.addr + elem_size.bytes * index,
                    provenance := root.ptr.thin_pointer.provenance }
                Φ { root with ptr := ptr'.widen none } elem_ty)))) ⊢@{IProp GF}
      LPlaceWP (emptyHiInstCtx (T := T) (GF := GF) (pc := pc)) γt γf SpawnOblig mrNoErr tid ⊤ F₁ F₃ self
        (.Index rootExpr indexExpr) Φ :=
  lplace_index_slice emptyHiInstCtx γt γf SpawnOblig mrNoErr tid self rootExpr indexExpr Φ _ .rfl

private theorem lplace_index_slice_elem_wp (γt : LLBCThreadId) (γf : GName)
    (SpawnOblig : ThreadId → Thread (BasicMem T) → IProp GF)
    (tid : ThreadId) {F₁ F₂ F₃ : CoPset}
    (self : Thread (BasicMem T)) (rootExpr : PlaceExpr) (indexExpr : ValueExpr)
    (Φ : MrPlace → Ty → IProp GF) :
    LPlaceWP (emptyHiInstCtx (T := T) (GF := GF) (pc := pc)) γt γf SpawnOblig mrNoErr tid ⊤ F₁ F₂ self rootExpr
        (fun root ty =>
          LValWP (emptyHiInstCtx (T := T) (GF := GF) (pc := pc)) γt γf SpawnOblig mrNoErr tid ⊤ F₂ F₃ self indexExpr
            (fun idxVal _ => iprop(∃ (elem_ty : Ty) (count : Int) (index : Nat) (elem_size : Size) (elem_align : Align) (dq : DFrac),
              ⌜ty = .Slice elem_ty ∧
                root.ptr.metadata = some (.ElementCount count) ∧
                idxVal = .Int (Int.ofNat index) ∧
                Int.ofNat index < count ∧
                elem_ty.layout T = .ret (.Sized elem_size elem_align) ∧
                SpecInt.inBounds (elem_size.bytes * Int.ofNat index) .Signed (Target.ptrSize T) = true ∧
                SpecInt.inBounds (root.ptr.thin_pointer.addr + elem_size.bytes * Int.ofNat index) .Unsigned
                  (Target.ptrSize T) = true⌝ ∗
              ptr_inbounds_alive T root.ptr.thin_pointer (elem_size.bytes * Int.ofNat index) dq ∗
              (ptr_inbounds_alive T root.ptr.thin_pointer (elem_size.bytes * Int.ofNat index) dq -∗
                Φ (sliceElemPlace root elem_size index) elem_ty)))) ⊢@{IProp GF}
      LPlaceWP (emptyHiInstCtx (T := T) (GF := GF) (pc := pc)) γt γf SpawnOblig mrNoErr tid ⊤ F₁ F₃ self
        (.Index rootExpr indexExpr) Φ := by
  iintro H
  iapply (lplace_index_slice_wp γt γf SpawnOblig tid self rootExpr indexExpr Φ)
  iapply (LPlaceWP_wand emptyHiInstCtx γt γf SpawnOblig mrNoErr tid) $$ [] H
  iintro %root %ty Hlv
  iapply (LValWP_wand emptyHiInstCtx γt γf SpawnOblig mrNoErr tid) $$ [] Hlv
  iintro %idxVal %_ ⟨%elem_ty, %count, %index, %elem_size, %elem_align, %dq,
    %⟨hty, hmeta, hidx, hlt, hel, hsb, hub⟩, Hpi, Hk⟩
  iexists elem_ty, count, (Int.ofNat index), elem_size, elem_align, dq
  isplitr; · ipureintro; exact ⟨hty, hmeta, hidx, Int.natCast_nonneg _, hlt, hel, hsb, hub⟩
  isplitl [Hpi]; · iexact Hpi
  iintro Hpi'
  dsimp only
  rw [sliceElemPlace_eq_index]
  iapply Hk $$ Hpi'

private theorem lval_addrOf_raw_wp (γt : LLBCThreadId) (γf : GName)
    (SpawnOblig : ThreadId → Thread (BasicMem T) → IProp GF)
    (tid : ThreadId) {F₁ F₂ : CoPset}
    (self : Thread (BasicMem T)) (target : PlaceExpr) (mk : PointerMetaKind)
    (Φ : MrValue → Ty → IProp GF) :
    LPlaceWP (emptyHiInstCtx (T := T) (GF := GF) (pc := pc)) γt γf SpawnOblig mrNoErr tid ⊤ F₁ F₂ self target
        (fun p _ => iprop(
          ⌜self.stack ≠ [] ∧
            SpecInt.inBounds p.ptr.thin_pointer.addr .Unsigned (Target.ptrSize T) = true ∧
            (match mk, p.ptr.metadata with
             | .None, none => True
             | .ElementCount, some (.ElementCount num) => (IntType.usizeTy T).canRepresent num = true
             | .VTablePointer trait_name, some (.VTablePointer vptr) =>
               SpecInt.inBounds vptr.addr .Unsigned (Target.ptrSize T) = true ∧
               ∃ vt, (pc.env.vtableFromPtr vptr).run = .ret (.ok vt) ∧ vt.trait_name = trait_name
             | _, _ => False)⌝ ∗
          Φ (.Ptr p.ptr) (.Ptr (.Raw mk)))) ⊢@{IProp GF}
      LValWP (emptyHiInstCtx (T := T) (GF := GF) (pc := pc)) γt γf SpawnOblig mrNoErr tid ⊤ F₁ F₂ self
        (.AddrOf target (.Raw mk)) Φ :=
  lval_addrOf_raw emptyHiInstCtx γt γf SpawnOblig mrNoErr tid self target mk Φ _ .rfl

private theorem lval_addrOf_safe_wp (γt : LLBCThreadId) (γf : GName)
    (SpawnOblig : ThreadId → Thread (BasicMem T) → IProp GF)
    (tid : ThreadId) {F₁ F₂ : CoPset}
    (self : Thread (BasicMem T)) (target : PlaceExpr) (pt : PtrType) (pointee : PointeeInfo)
    (hsafe : pt.safePointee = some pointee)
    (Φ : MrValue → Ty → IProp GF) :
    LPlaceWP (emptyHiInstCtx (T := T) (GF := GF) (pc := pc)) γt γf SpawnOblig mrNoErr tid ⊤ F₁ F₂ self target
        (fun p _ => iprop(∃ pSize pAlign dq,
          ⌜self.stack ≠ [] ∧
            SpecInt.inBounds p.ptr.thin_pointer.addr .Unsigned (Target.ptrSize T) = true ∧
            (match pt.metaKind, p.ptr.metadata with
             | .None, none => True
             | .ElementCount, some (.ElementCount num) => (IntType.usizeTy T).canRepresent num = true
             | .VTablePointer trait_name, some (.VTablePointer vptr) =>
               SpecInt.inBounds vptr.addr .Unsigned (Target.ptrSize T) = true ∧
               ∃ vt, (pc.env.vtableFromPtr vptr).run = .ret (.ok vt) ∧ vt.trait_name = trait_name
             | _, _ => False) ∧
            pc.env.computeSize pointee.layout p.ptr.metadata = .ret pSize ∧
            pc.env.computeAlign pointee.layout p.ptr.metadata = .ret pAlign ∧
            SpecInt.inBounds pSize.bytes .Signed (Target.ptrSize T) = true ∧
            p.ptr.thin_pointer.addr ≠ 0 ∧
            pAlign.isAligned p.ptr.thin_pointer.addr = true ∧
            pointee.inhabited = true⌝ ∗
          ptr_inbounds_alive T p.ptr.thin_pointer pSize.bytes dq ∗
          (ptr_inbounds_alive T p.ptr.thin_pointer pSize.bytes dq -∗ Φ (.Ptr p.ptr) (.Ptr pt)))) ⊢@{IProp GF}
      LValWP (emptyHiInstCtx (T := T) (GF := GF) (pc := pc)) γt γf SpawnOblig mrNoErr tid ⊤ F₁ F₂ self
        (.AddrOf target pt) Φ :=
  lval_addrOf_safe emptyHiInstCtx γt γf SpawnOblig mrNoErr tid self target pt pointee hsafe Φ _ .rfl

private theorem lval_getMetadata_wp (γt : LLBCThreadId) (γf : GName)
    (SpawnOblig : ThreadId → Thread (BasicMem T) → IProp GF)
    (tid : ThreadId) {F₁ F₂ : CoPset}
    (self : Thread (BasicMem T)) (operand : ValueExpr)
    (Φ : MrValue → Ty → IProp GF) :
    LValWP (emptyHiInstCtx (T := T) (GF := GF) (pc := pc)) γt γf SpawnOblig mrNoErr tid ⊤ F₁ F₂ self operand
        (fun v ty => iprop(∃ ptr ptr_ty count,
          ⌜v = .Ptr ptr ∧ ty = .Ptr ptr_ty ∧
            ptr_ty.metaKind = .ElementCount ∧
            ptr.metadata = some (.ElementCount count) ∧
            (IntType.usizeTy T).canRepresent count = true⌝ ∗
          Φ (.Int count) (.Int (IntType.usizeTy T)))) ⊢@{IProp GF}
      LValWP (emptyHiInstCtx (T := T) (GF := GF) (pc := pc)) γt γf SpawnOblig mrNoErr tid ⊤ F₁ F₂ self
        (.UnOp .GetMetadata operand) Φ :=
  lval_getMetadata emptyHiInstCtx γt γf SpawnOblig mrNoErr tid self operand Φ _ .rfl

private theorem lval_binOp_rel_int_wp (γt : LLBCThreadId) (γf : GName)
    (SpawnOblig : ThreadId → Thread (BasicMem T) → IProp GF)
    (tid : ThreadId) {F₁ F₂ F₃ : CoPset}
    (self : Thread (BasicMem T)) (rel_op : RelOp) (left right : ValueExpr)
    (Φ : MrValue → Ty → IProp GF) :
    LValWP (emptyHiInstCtx (T := T) (GF := GF) (pc := pc)) γt γf SpawnOblig mrNoErr tid ⊤ F₁ F₂ self left
        (fun lv lty =>
          LValWP (emptyHiInstCtx (T := T) (GF := GF) (pc := pc)) γt γf SpawnOblig mrNoErr tid ⊤ F₂ F₃ self right
            (fun rv _ => iprop(∃ int_ty l r,
              ⌜lty = .Int int_ty ∧ lv = .Int l ∧ rv = .Int r⌝ ∗
              Φ (@GlobalEnv.evalRelOp (BasicProvenance Unit) rel_op (compare l r)).1
                (@GlobalEnv.evalRelOp (BasicProvenance Unit) rel_op (compare l r)).2))) ⊢@{IProp GF}
      LValWP (emptyHiInstCtx (T := T) (GF := GF) (pc := pc)) γt γf SpawnOblig mrNoErr tid ⊤ F₁ F₃ self
        (.BinOp (.Rel rel_op) left right) Φ :=
  lval_binOp_rel_int emptyHiInstCtx γt γf SpawnOblig mrNoErr tid self rel_op left right Φ _ .rfl

private theorem lval_cast_transmute_bool_to_u8_wp (γt : LLBCThreadId) (γf : GName)
    (SpawnOblig : ThreadId → Thread (BasicMem T) → IProp GF)
    (tid : ThreadId) {F₁ F₂ : CoPset}
    (self : Thread (BasicMem T)) (operand : ValueExpr)
    (Φ : MrValue → Ty → IProp GF) :
    LValWP (emptyHiInstCtx (T := T) (GF := GF) (pc := pc)) γt γf SpawnOblig mrNoErr tid ⊤ F₁ F₂ self operand
        (fun v old_ty => iprop(∃ b,
          ⌜v = .Bool b ∧ old_ty = .Bool⌝ ∗
          Φ (.Int (if b then 1 else 0)) (.Int ⟨.Unsigned, Size.fromBytesConst 1⟩))) ⊢@{IProp GF}
      LValWP (emptyHiInstCtx (T := T) (GF := GF) (pc := pc)) γt γf SpawnOblig mrNoErr tid ⊤ F₁ F₂ self
        (.UnOp (.Cast (.Transmute (.Int ⟨.Unsigned, Size.fromBytesConst 1⟩))) operand) Φ :=
  lval_cast_transmute_bool_to_u8 emptyHiInstCtx γt γf SpawnOblig mrNoErr tid self operand Φ _ .rfl

omit [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF] [LLBCBaseGS GF] in
private theorem localPlace_of_perm {fr : StackFrame (BasicMem T)}
    {x : Nat} {id : AllocId} {ba : Address} {ty : Ty} {sz : Size} {al : Align}
    {px : ThinPointer (BasicProvenance Unit)}
    {entries : List (LocalName × ThinPointer (BasicProvenance Unit))}
    (hfty : fr.func.locals.get ⟨mkName x⟩ = some ty)
    (hsort : LLBC.IrisExt.specMapSorted fr.locals)
    (hperm : List.Perm fr.locals.entries entries)
    (hmem : (⟨mkName x⟩, px) ∈ entries)
    (hpx : px = { addr := ba, provenance := some (id, ()) }) :
    alloc_info (T := T) id .Stack ba sz al ⊢@{IProp GF} localPlace T fr x id ba ty sz al := by
  have hget : fr.locals.get ⟨mkName x⟩ = some { addr := ba, provenance := some (id, ()) } := by
    rw [← hpx]; exact LLBC.IrisExt.specMap_get_of_perm_sorted hsort hperm hmem
  unfold localPlace; iintro Hinfo; isplitr; · ipureintro; exact ⟨hfty, hget⟩
  iexact Hinfo

private theorem lcfg_mem_validate_local_ptr
    (hwide : Target.WidePtrWf T)
    (γt : LLBCThreadId) (γf : GName) (TermPost : TerminationInfo → IProp GF)
    (tid : ThreadId) {F : CoPset}
    (exits : BbName → Thread (BasicMem T) → IProp GF)
    (callers : SpecList (StackFrame (BasicMem T)))
    (fr : StackFrame (BasicMem T))
    (up : SpecList (ThinPointer (BasicProvenance Unit)))
    (blk : BasicBlock) (x : Nat) (fnEntry : Bool) (ty : Ty)
    (id : AllocId) (ba : Address) (sz : Size) (al : Align)
    (v : MrValue) (D : IProp GF)
    (hblk : fr.func.blocks.get fr.next_block = some blk)
    (hne : (fr.next_stmt == blk.statements.len) = false)
    (hstmt : blk.statements.indexAtM fr.next_stmt = .ret (.Validate (.Local ⟨mkName x⟩) fnEntry))
    (hcur : ({ stack := callers ++ [fr], state := .Enabled, unwind_payloads := up } :
      Thread (BasicMem T)).curFrame = .ret fr)
    (hwf : ty.Wf T pc.env.prog)
    (hd : D ⊢ WPi (embedLangStep tid (pc.env.checkValueDerefLang v ty).run) @>
      langH T (threadWP pc.env TermPost) mrNoErr; ⊤ {{ fun () => D }}) :
    ▷ (localPlace T fr x id ba ty sz al ∗
        live_place_pts T pc.env (stackPlace id ba) (.own 1) v ty ∗ D ∗
        (live_place_pts T pc.env (stackPlace id ba) (.own 1) v ty -∗ D -∗
          LCfgWP (emptyHiInstCtx (T := T) (GF := GF) (pc := pc)) γt γf TermPost tid F exits
            { stack := callers ++ [{ fr with next_stmt := fr.next_stmt + 1 }],
              state := .Enabled, unwind_payloads := up })) ⊢@{IProp GF}
      LCfgWP (emptyHiInstCtx (T := T) (GF := GF) (pc := pc)) γt γf TermPost tid F exits
        { stack := callers ++ [fr], state := .Enabled, unwind_payloads := up } := by
  iintro Hpre
  iapply (LCfgWP_stmt emptyHiInstCtx γt γf TermPost tid exits callers fr up blk
    (.Validate (.Local ⟨mkName x⟩) fnEntry) hblk hne hstmt)
  inext; icases Hpre with ⟨#Hlp, Hpts, HD, Hk⟩
  iapply (lstmt_validate_wp γt γf (threadWP pc.env TermPost) tid (F₁ := F) (F₂ := F)
    { stack := callers ++ [fr], state := .Enabled, unwind_payloads := up } (.Local ⟨mkName x⟩) fnEntry)
  ihave Hpl := lplace_local emptyHiInstCtx γt γf (threadWP pc.env TermPost) mrNoErr tid (E := ⊤) (F := F)
    { stack := callers ++ [fr], state := .Enabled, unwind_payloads := up } fr x id ba ty sz al hcur $$ Hlp
  iapply (LPlaceWP_wand emptyHiInstCtx γt γf (threadWP pc.env TermPost) mrNoErr tid) $$ [Hpts HD Hk] Hpl
  iintro %p %ty' ⟨%hp, %hty⟩; subst hp hty
  iexists v, D; isplitr; · ipureintro; exact ⟨hwf, hwide, ⟨callers, fr, rfl⟩, hd⟩
  isplitl [Hpts]; · iexact Hpts
  isplitl [HD]; · iexact HD
  iintro ⟨Hpts', HD'⟩; iexists callers, fr; isplitr; · ipureintro; exact ⟨rfl, rfl⟩
  iapply Hk $$ Hpts' HD'

private theorem lcfg_mem_opt_validate_local_noSafe
    (hwide : Target.WidePtrWf T)
    (γt : LLBCThreadId) (γf : GName) (TermPost : TerminationInfo → IProp GF)
    (tid : ThreadId) {F : CoPset}
    (exits : BbName → Thread (BasicMem T) → IProp GF)
    (callers : SpecList (StackFrame (BasicMem T)))
    (fr : StackFrame (BasicMem T))
    (up : SpecList (ThinPointer (BasicProvenance Unit)))
    (stmts : List Statement) (term : Terminator) (kind : BbKind)
    (x : Nat) (ty : Ty) (id : AllocId) (ba : Address) (sz : Size) (al : Align)
    (v : MrValue)
    (hblk : fr.func.blocks.get fr.next_block = some ⟨stmts, term, kind⟩)
    (hn0 : fr.next_stmt = 0)
    (hstmts : stmts = [] ∨ stmts = [.Validate (.Local ⟨mkName x⟩) false])
    (hcur : ({ stack := callers ++ [fr], state := .Enabled, unwind_payloads := up } :
      Thread (BasicMem T)).curFrame = .ret fr)
    (hwf : ty.Wf T pc.env.prog) (hno : ty.hasNoSafePtrs = true) :
    localPlace T fr x id ba ty sz al ∗
      live_place_pts T pc.env (stackPlace id ba) (.own 1) v ty ∗
      (live_place_pts T pc.env (stackPlace id ba) (.own 1) v ty -∗
        LCfgWP (emptyHiInstCtx (T := T) (GF := GF) (pc := pc)) γt γf TermPost tid F exits
          { stack := callers ++ [{ fr with next_stmt := Int.ofNat stmts.length }],
            state := .Enabled, unwind_payloads := up }) ⊢@{IProp GF}
      LCfgWP (emptyHiInstCtx (T := T) (GF := GF) (pc := pc)) γt γf TermPost tid F exits
        { stack := callers ++ [fr], state := .Enabled, unwind_payloads := up } := by
  rcases hstmts with rfl | rfl
  · iintro ⟨_, Hpts, Hk⟩
    have heq_fr : ({ fr with next_stmt := Int.ofNat ([] : List Statement).length } :
        StackFrame (BasicMem T)) = fr := by
      rcases fr with ⟨fn, locs, spa, nb, ns, ex⟩; dsimp only at hn0; simp [hn0]
    irevert Hk; rw [heq_fr]; iintro Hk; iapply Hk $$ Hpts
  · iintro ⟨#Hlp, Hpts, Hk⟩
    icases live_place_pts_extract_val_valid pc.env (stackPlace id ba) (.own 1) v ty $$ Hpts with ⟨Hpts, #Hv⟩
    have hd : val_valid T pc.env v ty ⊢ WPi (embedLangStep tid (pc.env.checkValueDerefLang v ty).run) @>
        langH T (threadWP pc.env TermPost) mrNoErr; ⊤ {{ fun () => val_valid T pc.env v ty }} := by
      iintro #Hv'
      ihave Hwp := iwp_checkValueDerefLang_of_noSafePtrs (threadWP pc.env TermPost) mrNoErr tid (Ms := ⊤)
        pc.env v ty hno $$ Hv'
      iapply wpi_wand $$ Hwp; iintro %u _; cases u; iexact Hv'
    have hne : (fr.next_stmt == SpecList.len [Statement.Validate (.Local ⟨mkName x⟩) false]) = false := by
      rw [hn0]; rfl
    have hstmt : SpecList.indexAtM [Statement.Validate (.Local ⟨mkName x⟩) false] fr.next_stmt =
        .ret (.Validate (.Local ⟨mkName x⟩) false) := by
      rw [hn0]; simp [SpecList.indexAtM, assertM, Option.unwrapM]; rfl
    iapply (lcfg_mem_validate_local_ptr hwide γt γf TermPost tid exits callers fr up _ x false ty
      id ba sz al v (val_valid T pc.env v ty) hblk hne hstmt hcur hwf hd)
    inext; iframe Hlp Hpts Hv
    iintro Hpts' _
    have hfr_eq : ({ fr with next_stmt := fr.next_stmt + 1 } : StackFrame (BasicMem T)) =
        { fr with next_stmt := Int.ofNat [Statement.Validate (.Local ⟨mkName x⟩) false].length } := by
      rcases fr with ⟨fn, locs, spa, nb, ns, ex⟩; dsimp only at hn0; simp [hn0]
    rw [hfr_eq]; iapply Hk $$ Hpts'

private theorem lcfg_mem_opt_validate_local_ptr
    (hwide : Target.WidePtrWf T)
    (γt : LLBCThreadId) (γf : GName) (TermPost : TerminationInfo → IProp GF)
    (tid : ThreadId) {F : CoPset}
    (exits : BbName → Thread (BasicMem T) → IProp GF)
    (callers : SpecList (StackFrame (BasicMem T)))
    (fr : StackFrame (BasicMem T))
    (up : SpecList (ThinPointer (BasicProvenance Unit)))
    (retag : Bool) (pre post : List Statement) (term : Terminator) (kind : BbKind)
    (x : Nat) (ty : Ty) (id : AllocId) (ba : Address) (sz : Size) (al : Align)
    (v : MrValue) (D : IProp GF)
    (hblk : fr.func.blocks.get fr.next_block =
      some ⟨pre ++ (if retag then [.Validate (.Local ⟨mkName x⟩) false] else []) ++ post, term, kind⟩)
    (hn : fr.next_stmt = Int.ofNat pre.length)
    (hcur : ({ stack := callers ++ [fr], state := .Enabled, unwind_payloads := up } :
      Thread (BasicMem T)).curFrame = .ret fr)
    (hwf : ty.Wf T pc.env.prog)
    (hd : D ⊢ WPi (embedLangStep tid (pc.env.checkValueDerefLang v ty).run) @>
      langH T (threadWP pc.env TermPost) mrNoErr; ⊤ {{ fun () => D }}) :
    localPlace T fr x id ba ty sz al ∗
      live_place_pts T pc.env (stackPlace id ba) (.own 1) v ty ∗ D ∗
      (live_place_pts T pc.env (stackPlace id ba) (.own 1) v ty -∗ D -∗
        LCfgWP (emptyHiInstCtx (T := T) (GF := GF) (pc := pc)) γt γf TermPost tid F exits
          { stack := callers ++ [{ fr with next_stmt := Int.ofNat pre.length + (if retag then 1 else 0) }],
            state := .Enabled, unwind_payloads := up }) ⊢@{IProp GF}
      LCfgWP (emptyHiInstCtx (T := T) (GF := GF) (pc := pc)) γt γf TermPost tid F exits
        { stack := callers ++ [fr], state := .Enabled, unwind_payloads := up } := by
  cases retag with
  | false =>
    iintro ⟨_, Hpts, HD, Hk⟩
    have heq_fr : ({ fr with next_stmt := Int.ofNat pre.length + (if false then 1 else 0) } :
        StackFrame (BasicMem T)) = fr := by
      rcases fr with ⟨fn, locs, spa, nb, ns, ex⟩; dsimp only at hn; simp [hn]
    irevert Hk; rw [heq_fr]; iintro Hk; iapply Hk $$ Hpts HD
  | true =>
    iintro ⟨#Hlp, Hpts, HD, Hk⟩
    simp only [ite_true] at hblk ⊢
    have hne : (fr.next_stmt == SpecList.len (pre ++ [.Validate (.Local ⟨mkName x⟩) false] ++ post)) = false := by
      rw [hn]; simp [SpecList.len]; omega
    have hstmt : SpecList.indexAtM (pre ++ [.Validate (.Local ⟨mkName x⟩) false] ++ post) fr.next_stmt =
        .ret (.Validate (.Local ⟨mkName x⟩) false) := by
      rw [hn, List.append_assoc]; simp [SpecList.indexAtM, assertM, Option.unwrapM]; rfl
    iapply (lcfg_mem_validate_local_ptr hwide γt γf TermPost tid exits callers fr up _ x false ty
      id ba sz al v D hblk hne hstmt hcur hwf hd)
    inext; iframe Hlp Hpts HD; iintro Hpts' HD'; rw [← hn]; iapply Hk $$ Hpts' HD'

private theorem lcfg_mem_storageLive_fresh
    (γt : LLBCThreadId) (γf : GName) (TermPost : TerminationInfo → IProp GF)
    (tid : ThreadId) {F : CoPset}
    (exits : BbName → Thread (BasicMem T) → IProp GF)
    (callers : SpecList (StackFrame (BasicMem T)))
    (fr : StackFrame (BasicMem T))
    (up : SpecList (ThinPointer (BasicProvenance Unit)))
    (blk : BasicBlock) (x : Nat) (ty : Ty) (sz : Size) (al : Align)
    (entries : List (LocalName × ThinPointer (BasicProvenance Unit)))
    (hblk : fr.func.blocks.get fr.next_block = some blk)
    (hne : (fr.next_stmt == blk.statements.len) = false)
    (hstmt : blk.statements.indexAtM fr.next_stmt = .ret (.StorageLive ⟨mkName x⟩))
    (hsorted : LLBC.IrisExt.specMapSorted fr.locals)
    (hperm : List.Perm fr.locals.entries entries)
    (hfresh : ∀ p, (⟨mkName x⟩, p) ∈ entries → False)
    (hfty : fr.func.locals.get ⟨mkName x⟩ = some ty)
    (hlay : ty.layout? T = some (.Sized sz al))
    (hwf : ty.Wf T pc.env.prog) :
    ▷ (∀ (id : AllocId) (ba : Address) (locs' : SpecMap LocalName (ThinPointer (BasicProvenance Unit))),
        ⌜LLBC.IrisExt.specMapSorted locs' ∧
          List.Perm locs'.entries ((⟨mkName x⟩, { addr := ba, provenance := some (id, ()) }) :: entries) ∧
          fr.locals.get ⟨mkName x⟩ = none ∧
          locs' = fr.locals.insertOnly ⟨mkName x⟩ { addr := ba, provenance := some (id, ()) }⌝ -∗
        let fr' : StackFrame (BasicMem T) := { fr with locals := locs', next_stmt := fr.next_stmt + 1 }
        iprop(stackSlotTok T id .Stack ba sz al -∗
          alloc_info (T := T) id .Stack ba sz al -∗
          localPlace T fr' x id ba ty sz al -∗
          live_place_pts_uninit T pc.env (stackPlace id ba) (.own 1) ty -∗
          LCfgWP (emptyHiInstCtx (T := T) (GF := GF) (pc := pc)) γt γf TermPost tid F exits
            { stack := callers ++ [fr'], state := .Enabled, unwind_payloads := up })) ⊢@{IProp GF}
      LCfgWP (emptyHiInstCtx (T := T) (GF := GF) (pc := pc)) γt γf TermPost tid F exits
        { stack := callers ++ [fr], state := .Enabled, unwind_payloads := up } := by
  have hnone : fr.locals.get ⟨mkName x⟩ = none :=
    LLBC.IrisExt.specMap_get_none_of_perm_not_mem hsorted hperm hfresh
  iintro Hk
  iapply (LCfgWP_stmt emptyHiInstCtx γt γf TermPost tid exits callers fr up blk
    (.StorageLive ⟨mkName x⟩) hblk hne hstmt)
  inext
  ihave Hsl := lstmt_storageLive_raw_fresh_sorted emptyHiInstCtx γt γf (threadWP pc.env TermPost) mrNoErr tid
    (E := ⊤) (F := F) { stack := callers ++ [fr], state := .Enabled, unwind_payloads := up }
    callers fr ⟨mkName x⟩ ty sz al rfl hsorted hfty hlay hwf hnone $$ []
  · itrivial
  iapply (LStmtWP_wand emptyHiInstCtx γt γf (threadWP pc.env TermPost) mrNoErr tid) $$ [Hk] Hsl
  iintro %th1 ⟨%id, %ba, %⟨_, _, _, hsorted', hget', _, hth1⟩, Htok, Hun⟩
  subst hth1
  let locs' := fr.locals.insertOnly ⟨mkName x⟩ { addr := ba, provenance := some (id, ()) }
  iexists callers, ({ fr with locals := locs' } : StackFrame (BasicMem T))
  isplitr; · ipureintro; exact ⟨rfl, rfl⟩
  dsimp only
  icases stackSlotTok_extract_info id .Stack ba sz al $$ Htok with ⟨Htok, #Hinfo⟩
  have hperm' : List.Perm locs'.entries
      ((⟨mkName x⟩, { addr := ba, provenance := some (id, ()) }) :: entries) :=
    (LLBC.IrisExt.specMap_perm_insertOnly_of_get_none fr.locals ⟨mkName x⟩ _ hnone).trans
      (List.Perm.cons _ hperm)
  let fr' : StackFrame (BasicMem T) := { fr with locals := locs', next_stmt := fr.next_stmt + 1 }
  have hlp : alloc_info (T := T) id .Stack ba sz al ⊢@{IProp GF} localPlace T fr' x id ba ty sz al := by
    unfold localPlace; iintro H; isplitr; · ipureintro; exact ⟨hfty, hget'⟩
    iexact H
  ihave #Hlp := hlp $$ Hinfo
  have hun_eq : ({ ptr := ThinPointer.widen { addr := ba, provenance := some (id, ()) } none, aligned := true } : MrPlace) =
      stackPlace id ba := rfl
  rw [hun_eq]
  iapply Hk $$ %id %ba %locs' %⟨hsorted', hperm', hnone, rfl⟩ Htok Hinfo Hlp Hun

private theorem lcfg_mem_storageDead_uninit
    (γt : LLBCThreadId) (γf : GName) (TermPost : TerminationInfo → IProp GF)
    (tid : ThreadId) {F : CoPset}
    (exits : BbName → Thread (BasicMem T) → IProp GF)
    (callers : SpecList (StackFrame (BasicMem T)))
    (fr : StackFrame (BasicMem T))
    (up : SpecList (ThinPointer (BasicProvenance Unit)))
    (blk : BasicBlock) (x : Nat) (ty : Ty) (id : AllocId) (ba : Address) (sz : Size) (al : Align)
    (rest : List (LocalName × ThinPointer (BasicProvenance Unit)))
    (hblk : fr.func.blocks.get fr.next_block = some blk)
    (hne : (fr.next_stmt == blk.statements.len) = false)
    (hstmt : blk.statements.indexAtM fr.next_stmt = .ret (.StorageDead ⟨mkName x⟩))
    (hsorted : LLBC.IrisExt.specMapSorted fr.locals)
    (hperm : List.Perm fr.locals.entries ((⟨mkName x⟩, { addr := ba, provenance := some (id, ()) }) :: rest))
    (hfty : fr.func.locals.get ⟨mkName x⟩ = some ty)
    (hlay : ty.layout? T = some (.Sized sz al)) :
    ▷ (stackSlotTok T id .Stack ba sz al ∗
        live_place_pts_uninit T pc.env (stackPlace id ba) (.own 1) ty ∗
        (∀ locs',
          ⌜LLBC.IrisExt.specMapSorted locs' ∧ List.Perm locs'.entries rest⌝ -∗
          LCfgWP (emptyHiInstCtx (T := T) (GF := GF) (pc := pc)) γt γf TermPost tid F exits
            { stack := callers ++ [{ fr with locals := locs', next_stmt := fr.next_stmt + 1 }],
              state := .Enabled, unwind_payloads := up })) ⊢@{IProp GF}
      LCfgWP (emptyHiInstCtx (T := T) (GF := GF) (pc := pc)) γt γf TermPost tid F exits
        { stack := callers ++ [fr], state := .Enabled, unwind_payloads := up } := by
  have hget : fr.locals.get ⟨mkName x⟩ = some { addr := ba, provenance := some (id, ()) } :=
    LLBC.IrisExt.specMap_get_of_perm_sorted hsorted hperm (by simp)
  iintro Hpre
  iapply (LCfgWP_stmt emptyHiInstCtx γt γf TermPost tid exits callers fr up blk
    (.StorageDead ⟨mkName x⟩) hblk hne hstmt)
  inext; icases Hpre with ⟨Htok, Hun, Hk⟩
  have hun_eq : ({ ptr := ThinPointer.widen { addr := ba, provenance := some (id, ()) } none, aligned := true } : MrPlace) =
      stackPlace id ba := rfl
  rw [← hun_eq]
  ihave Hsd := lstmt_storageDead_raw_uninit_sorted emptyHiInstCtx γt γf (threadWP pc.env TermPost) mrNoErr tid
    (E := ⊤) (F := F) { stack := callers ++ [fr], state := .Enabled, unwind_payloads := up }
    callers fr ⟨mkName x⟩ ty sz al { addr := ba, provenance := some (id, ()) } id rfl
    hsorted hfty hlay hget rfl $$ [Htok Hun]
  · iframe Htok Hun
  iapply (LStmtWP_wand emptyHiInstCtx γt γf (threadWP pc.env TermPost) mrNoErr tid) $$ [Hk] Hsd
  iintro %th1 ⟨%locs', %hrem, %hsorted', _, _, %hth1⟩
  subst hth1
  have hlocs'_eq : (fr.locals.remove ⟨mkName x⟩).2 = locs' := by rw [hrem]
  have hperm_rem := LLBC.IrisExt.specMap_perm_remove_of_sorted_get_some fr.locals ⟨mkName x⟩ _ hsorted hget
  rw [hlocs'_eq] at hperm_rem
  have hperm' : List.Perm locs'.entries rest := (hperm_rem.symm.trans hperm).cons_inv
  iexists callers, ({ fr with locals := locs' } : StackFrame (BasicMem T))
  isplitr; · ipureintro; exact ⟨rfl, rfl⟩
  iapply Hk $$ %locs' %⟨hsorted', hperm'⟩

private theorem lcfg_mem_storageDead_live
    (γt : LLBCThreadId) (γf : GName) (TermPost : TerminationInfo → IProp GF)
    (tid : ThreadId) {F : CoPset}
    (exits : BbName → Thread (BasicMem T) → IProp GF)
    (callers : SpecList (StackFrame (BasicMem T)))
    (fr : StackFrame (BasicMem T))
    (up : SpecList (ThinPointer (BasicProvenance Unit)))
    (blk : BasicBlock) (x : Nat) (ty : Ty) (v : MrValue)
    (id : AllocId) (ba : Address) (sz : Size) (al : Align)
    (rest : List (LocalName × ThinPointer (BasicProvenance Unit)))
    (hblk : fr.func.blocks.get fr.next_block = some blk)
    (hne : (fr.next_stmt == blk.statements.len) = false)
    (hstmt : blk.statements.indexAtM fr.next_stmt = .ret (.StorageDead ⟨mkName x⟩))
    (hsorted : LLBC.IrisExt.specMapSorted fr.locals)
    (hperm : List.Perm fr.locals.entries ((⟨mkName x⟩, { addr := ba, provenance := some (id, ()) }) :: rest))
    (hfty : fr.func.locals.get ⟨mkName x⟩ = some ty)
    (hlay : ty.layout? T = some (.Sized sz al)) :
    ▷ (stackSlotTok T id .Stack ba sz al ∗
        live_place_pts T pc.env (stackPlace id ba) (.own 1) v ty ∗
        (∀ locs',
          ⌜LLBC.IrisExt.specMapSorted locs' ∧ List.Perm locs'.entries rest⌝ -∗
          LCfgWP (emptyHiInstCtx (T := T) (GF := GF) (pc := pc)) γt γf TermPost tid F exits
            { stack := callers ++ [{ fr with locals := locs', next_stmt := fr.next_stmt + 1 }],
              state := .Enabled, unwind_payloads := up })) ⊢@{IProp GF}
      LCfgWP (emptyHiInstCtx (T := T) (GF := GF) (pc := pc)) γt γf TermPost tid F exits
        { stack := callers ++ [fr], state := .Enabled, unwind_payloads := up } := by
  iintro ⟨Htok, Hpts, Hk⟩
  iapply (lcfg_mem_storageDead_uninit γt γf TermPost tid exits callers fr up blk x ty id ba sz al rest
    hblk hne hstmt hsorted hperm hfty hlay)
  inext; iframe Htok Hk
  iapply (live_place_pts_to_uninit pc.env (stackPlace id ba) (.own 1) v ty) $$ Hpts

private theorem lcfg_mem_return_live_perm
    (hwide : Target.WidePtrWf T)
    (γt : LLBCThreadId) (γf : GName) (TermPost : TerminationInfo → IProp GF)
    (tid : ThreadId) {F : CoPset}
    (exits : BbName → Thread (BasicMem T) → IProp GF)
    (caller_fr fr : StackFrame (BasicMem T))
    (callers : SpecList (StackFrame (BasicMem T)))
    (up : SpecList (ThinPointer (BasicProvenance Unit)))
    (blk : BasicBlock) (nb : BbName) (ub : Option BbName)
    (caller_ret_ptr ret_local_ptr : ThinPointer (BasicProvenance Unit))
    (callee_ty : Ty) (ret_val : MrValue)
    (ret_id : AllocId) (ret_sz : Size) (ret_al : Align)
    (rest : List (LocalName × ThinPointer (BasicProvenance Unit))) (D : IProp GF)
    (hblk : fr.func.blocks.get fr.next_block = some blk)
    (heq : (fr.next_stmt == blk.statements.len) = true)
    (hterm : blk.terminator = .Return)
    (hpop : fr.stack_pop_action = .BackToCaller (some nb) ub caller_ret_ptr)
    (hret : fr.func.locals.get fr.func.ret = some callee_ty)
    (hsorted : LLBC.IrisExt.specMapSorted fr.locals)
    (hperm : List.Perm fr.locals.entries ((fr.func.ret, ret_local_ptr) :: rest))
    (hprov : ret_local_ptr.provenance = some (ret_id, ()))
    (hlay : callee_ty.layout? T = some (.Sized ret_sz ret_al))
    (hwf : callee_ty.Wf T pc.env.prog)
    (hd : D ⊢ WPi (embedLangStep tid (pc.env.checkValueDerefLang ret_val callee_ty).run) @>
      langH T (threadWP pc.env TermPost) mrNoErr; ⊤ {{ fun () => D }}) :
    D ∗
      stackSlotTok T ret_id .Stack ret_local_ptr.addr ret_sz ret_al ∗
      live_place_pts T pc.env { ptr := ret_local_ptr.widen none, aligned := true } (.own 1) ret_val callee_ty ∗
      listSep (live_local_slot_res T pc.env fr.func) rest ∗
      live_place_pts_uninit T pc.env { ptr := caller_ret_ptr.widen none, aligned := true } (.own 1) callee_ty ∗
      (D -∗ NaPool γt F -∗
        live_place_pts T pc.env { ptr := caller_ret_ptr.widen none, aligned := true } (.own 1) ret_val callee_ty -∗
        threadWP pc.env TermPost tid
          { stack := callers ++ [caller_fr.jumpToBlock nb], state := .Enabled, unwind_payloads := up }) ⊢@{IProp GF}
      LCfgWP (emptyHiInstCtx (T := T) (GF := GF) (pc := pc)) γt γf TermPost tid F exits
        { stack := callers ++ [caller_fr, fr], state := .Enabled, unwind_payloads := up } := by
  have hloc : fr.locals.get fr.func.ret = some ret_local_ptr :=
    LLBC.IrisExt.specMap_get_of_perm_sorted hsorted hperm (by simp)
  have hmem : (fr.func.ret, ret_local_ptr) ∈ fr.locals.entries :=
    hperm.mem_iff.mpr (List.mem_cons_self ..)
  obtain ⟨pref, suff, hentries⟩ := List.append_of_mem hmem
  have hperm_rest : List.Perm rest (pref ++ suff) := by
    have h1 : List.Perm ((fr.func.ret, ret_local_ptr) :: rest) (pref ++ (fr.func.ret, ret_local_ptr) :: suff) :=
      hperm.symm.trans (by rw [hentries])
    exact (h1.trans List.perm_middle).cons_inv
  iintro ⟨HD, Htok, Hpts, Hrest, Hdst, Hcont⟩
  iapply (lcfg_return_live hwide emptyHiInstCtx γt γf TermPost tid exits caller_fr fr callers up
    blk nb ub caller_ret_ptr ret_local_ptr callee_ty ret_val pref suff D
    hblk heq hterm hpop hret hloc hentries hwf hd)
  isplitl [HD]; · iexact HD
  isplitl [Htok]; · iexists ret_id, ret_sz, ret_al; isplitr; · { ipureintro; exact ⟨hprov, hlay⟩ }; iexact Htok
  isplitl [Hpts]; · iexact Hpts
  isplitl [Hrest]; · iapply (listSep_perm (live_local_slot_res T pc.env fr.func) hperm_rest).mp; iexact Hrest
  isplitl [Hdst]; · iexact Hdst
  iexact Hcont

end SliceOpsHelpers

/-! ## Section 2: `core::ptr::metadata` & `<[T]>::len` `lfn_wp` Proofs -/

section SliceLenWP

variable {T : Type} [Target T] {hlc : HasLC} {GF : BundledGFunctors}
  [InvGS_gen hlc GF] [BasicMemGS T GF] [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF]
  [LLBCBaseGS GF] {Eff : _root_.ITree.Effect.{0}} {pc : ProgCtx T}

/-- Persistent `LFnSpec` for `core::ptr::metadata(*const [T]) -> usize`. -/
def ptrMetadataLFnSpec (thin_ptr : MrThinPtr) (count : Int) (in_ptr_ty : PtrType) : LFnSpec GF where
  Pre _ args := iprop(
    ⌜args = [(.Ptr (thin_ptr.widen (some (.ElementCount count))), .Ptr in_ptr_ty)] ∧
      SpecInt.inBounds thin_ptr.addr .Unsigned (Target.ptrSize T) = true ∧
      (IntType.usizeTy T).canRepresent count = true⌝)
  Post _ rv := iprop(⌜rv = .Int count⌝)

/-- `lfn_wp` proof for `core::ptr::metadata` (`*const [T] -> usize`). -/
theorem ptrMetadata_lfn_wp
    (hwide : Target.WidePtrWf T)
    (TermPost : TerminationInfo → IProp GF)
    (func : Function) (ret a0 tmp : LocalName) (b0 : BbName)
    (xret xa0 xtmp : Nat) (retagRet : Bool)
    (in_ptr_ty : PtrType) (thin_ptr : MrThinPtr) (count : Int)
    (hret_nm : ret = ⟨mkName xret⟩) (ha0_nm : a0 = ⟨mkName xa0⟩) (htmp_nm : tmp = ⟨mkName xtmp⟩)
    (hdist : tmp ≠ ret ∧ tmp ≠ a0)
    (hwf : func.Wf T pc.env.prog)
    (hargs : func.args = [a0]) (hret : func.ret = ret) (hstart : func.start = b0)
    (hfret : func.locals.get ret = some (.Int (IntType.usizeTy T)))
    (hfa0 : func.locals.get a0 = some (.Ptr in_ptr_ty))
    (hftmp : func.locals.get tmp = some (.Ptr in_ptr_ty))
    (hmk : in_ptr_ty.metaKind = .ElementCount)
    (hsafe : in_ptr_ty.safePointee = none)
    (hbb0 : func.blocks.get b0 = some ⟨
      [.Validate (.Local a0) true,
       .StorageLive tmp,
       .Assign (.Local tmp) (.Load (.Local a0)),
       .Assign (.Local ret) (.UnOp .GetMetadata (.Load (.Local tmp)))] ++
      (if retagRet then [.Validate (.Local ret) false] else []) ++
      [.StorageDead tmp], .Return, .Regular⟩) :
    ⊢@{IProp GF}
      lfn_wp pc TermPost func (ptrMetadataLFnSpec (T := T) thin_ptr count in_ptr_ty) := by
  let ptrTy := Ty.Ptr in_ptr_ty
  let usizeTy := Ty.Int (IntType.usizeTy T)
  let ptrSz := (Target.ptrSize T).mulNat 2
  let ptrAl := Target.ptrAlign T
  let pVal : MrValue := .Ptr (thin_ptr.widen (some (.ElementCount count)))
  have hwf_p : ptrTy.Wf T pc.env.prog := (Function.wf_locals_get hwf hfa0).1
  have hwf_u : usizeTy.Wf T pc.env.prog := (Function.wf_locals_get hwf hfret).1
  have hno_p : ptrTy.hasNoSafePtrs = true := by simp [ptrTy, Ty.hasNoSafePtrs, hsafe]
  have hno_u : usizeTy.hasNoSafePtrs = true := by simp [usizeTy, Ty.hasNoSafePtrs]
  have hlay_p : ptrTy.layout? T = some (.Sized ptrSz ptrAl) := by
    change (Ty.Ptr in_ptr_ty).layout? T = _; unfold Ty.layout?; rw [hmk]; rfl
  obtain ⟨ual, hlay_u⟩ := usizeTy_layout?_ptrSize (T := T) (pc := pc) hwf_u
  iapply lfn_wp_of_LCfgWP emptyHiInstCtx TermPost func
  intro γt γf F tid callers caller_fr callee_fr nb ub caller_ret_ptr ret_ptr arg_ptrs args
    callee_ret_ty st up
  iintro %⟨hst, hret_ty, hfn, hpop, hnb, hns, hex, hperm, _, hlen1, hsorted⟩
    Hpre Hret_fr Hargs_fr HdstU Hcont
  subst hst; rw [hret, hfret] at hret_ty; cases hret_ty
  dsimp only [ptrMetadataLFnSpec]
  icases Hpre with %⟨hargs_eq, haddr, hcnt⟩; subst hargs_eq
  obtain ⟨p0, hp_eq⟩ : ∃ p0, arg_ptrs = [p0] := by
    rcases arg_ptrs with _ | ⟨p0, _ | ⟨p1, _⟩⟩ <;> simp at hlen1
    exact ⟨p0, rfl⟩
  subst hp_eq
  icases live_frame_ret_pts_unpack pc.env callee_fr ret_ptr usizeTy (Target.ptrSize T) ual hlay_u $$
      Hret_fr with ⟨%id_ret, %⟨_, hprov_ret, _, _⟩, Htok_ret, Hun_ret⟩
  icases live_frame_args_pts_cons pc.env callee_fr func.args a0 [] hargs p0 []
      (pVal, ptrTy) [] $$ Hargs_fr with ⟨Harg0, _⟩
  icases live_frame_arg_pts_unpack pc.env callee_fr a0 p0 pVal ptrTy ptrTy
      ptrSz ptrAl (by rw [hfn]; exact hfa0) hlay_p $$ Harg0 with
    ⟨%id0, %⟨_, _, hprov0, _, _, _⟩, Htok0, Hp0⟩
  have hperm0 : List.Perm callee_fr.locals.entries [(⟨mkName xret⟩, ret_ptr), (⟨mkName xa0⟩, p0)] := by
    simpa [hret, hargs, hret_nm, ha0_nm] using hperm
  have hnb' : callee_fr.next_block = b0 := hnb.trans hstart
  have hfr_eq : callee_fr = { callee_fr with next_block := b0, next_stmt := 0 } := by
    rcases callee_fr with ⟨f, l, s, nb0, ns0, ex⟩; dsimp only at hnb' hns; subst hnb' hns; rfl
  rw [hfr_eq]
  have hbb0_fn : callee_fr.func.blocks.get b0 = some ⟨
      [.Validate (.Local a0) true,
       .StorageLive tmp,
       .Assign (.Local tmp) (.Load (.Local a0)),
       .Assign (.Local ret) (.UnOp .GetMetadata (.Load (.Local tmp)))] ++
      (if retagRet then [.Validate (.Local ret) false] else []) ++
      [.StorageDead tmp], .Return, .Regular⟩ := by rw [hfn]; exact hbb0
  have hret_eq : ret_ptr = { addr := ret_ptr.addr, provenance := some (id_ret, ()) } := by
    cases ret_ptr; exact congrArg (ThinPointer.mk _) hprov_ret
  have hp0_eq : p0 = { addr := p0.addr, provenance := some (id0, ()) } := by
    cases p0; exact congrArg (ThinPointer.mk _) hprov0
  icases stackSlotTok_extract_info id_ret .Stack ret_ptr.addr (Target.ptrSize T) ual $$ Htok_ret with ⟨Htok_ret, #Hinfo_ret⟩
  icases stackSlotTok_extract_info id0 .Stack p0.addr ptrSz ptrAl $$ Htok0 with ⟨Htok0, #Hinfo0⟩
  let fr0 : StackFrame (BasicMem T) := { callee_fr with next_block := b0, next_stmt := 0 }
  let fr1 : StackFrame (BasicMem T) := { callee_fr with next_block := b0, next_stmt := 1 }
  ihave #Hlp0 := localPlace_of_perm (fr := fr0) (by rw [hfn, ← ha0_nm]; exact hfa0) hsorted hperm0 (by simp) hp0_eq $$ Hinfo0
  rw [show callers ++ [caller_fr, fr0] = (callers ++ [caller_fr]) ++ [fr0] by simp [List.append_assoc]]
  -- Step 1: Validate a0 true
  have hp0_eq_place : stackPlace id0 p0.addr = { ptr := p0.widen none, aligned := true } := by
    unfold stackPlace; rw [← hp0_eq]
  irevert Hp0; rw [← hp0_eq_place]; iintro Hp0
  icases live_place_pts_extract_val_valid pc.env (stackPlace id0 p0.addr) (.own 1) pVal ptrTy $$ Hp0 with ⟨Hp0, #Hvv_p⟩
  have hd_p : val_valid T pc.env pVal ptrTy ⊢ WPi (embedLangStep tid (pc.env.checkValueDerefLang pVal ptrTy).run) @>
      langH T (threadWP pc.env TermPost) mrNoErr; ⊤ {{ fun () => val_valid T pc.env pVal ptrTy }} := by
    iintro #Hv
    ihave Hwp := iwp_checkValueDerefLang_of_noSafePtrs (threadWP pc.env TermPost) mrNoErr tid (Ms := ⊤)
      pc.env pVal ptrTy hno_p $$ Hv
    iapply wpi_wand $$ Hwp; iintro %u _; cases u; iexact Hv
  iapply (lcfg_mem_validate_local_ptr hwide γt γf TermPost tid _ (callers ++ [caller_fr]) fr0 up _
    xa0 true ptrTy id0 p0.addr ptrSz ptrAl pVal (val_valid T pc.env pVal ptrTy)
    hbb0_fn rfl (by simp [ha0_nm, SpecList.indexAtM, assertM, Option.unwrapM]; rfl)
    (Thread.curFrame_append_singleton _ fr0 .Enabled up) hwf_p hd_p)
  inext; isplitr; · iexact Hlp0
  isplitl [Hp0]; · iexact Hp0
  isplitr; · iexact Hvv_p
  iintro Hp0 _
  -- Step 2: StorageLive tmp
  rw [show ({ fr0 with next_stmt := fr0.next_stmt + 1 } : StackFrame (BasicMem T)) = fr1 from rfl]
  iapply (lcfg_mem_storageLive_fresh γt γf TermPost tid _ (callers ++ [caller_fr]) fr1 up _ xtmp ptrTy ptrSz ptrAl
    [(⟨mkName xret⟩, ret_ptr), (⟨mkName xa0⟩, p0)]
    hbb0_fn rfl (by simp [htmp_nm, SpecList.indexAtM, assertM, Option.unwrapM]; rfl) hsorted hperm0
    (by intro p hm; rw [← htmp_nm, ← hret_nm, ← ha0_nm] at hm; simp [hdist.1, hdist.2] at hm)
    (by rw [hfn, ← htmp_nm]; exact hftmp) hlay_p hwf_p)
  inext; iintro %id_tmp %ba_tmp %locs1 %⟨hsort1, hperm1, _, _⟩ Htok_tmp #Hinfo_tmp #Hlp_tmp Hun_tmp
  -- Step 3: tmp := Load a0
  let fr2 : StackFrame (BasicMem T) := { callee_fr with locals := locs1, next_block := b0, next_stmt := 2 }
  let th2 : Thread (BasicMem T) := { stack := (callers ++ [caller_fr]) ++ [fr2], state := .Enabled, unwind_payloads := up }
  rw [show ({ fr1 with locals := locs1, next_stmt := fr1.next_stmt + 1 } : StackFrame (BasicMem T)) = fr2 from rfl]
  iapply (LCfgWP_stmt emptyHiInstCtx γt γf TermPost tid _ (callers ++ [caller_fr]) fr2 up _
    (.Assign (.Local tmp) (.Load (.Local a0))) hbb0_fn rfl
    (by simp [SpecList.indexAtM, assertM, Option.unwrapM]; rfl))
  inext
  iapply (lstmt_assign_uninit_wp γt γf (threadWP pc.env TermPost) tid (F₁ := F) (F₂ := F) (F₃ := F))
  rw [htmp_nm]
  ihave Hpl_tmp := lplace_local emptyHiInstCtx γt γf (threadWP pc.env TermPost) mrNoErr tid (E := ⊤) (F := F)
    th2 fr2 xtmp id_tmp ba_tmp ptrTy ptrSz ptrAl (Thread.curFrame_append_singleton _ fr2 .Enabled up) $$ Hlp_tmp
  iapply (LPlaceWP_wand emptyHiInstCtx γt γf (threadWP pc.env TermPost) mrNoErr tid) $$
    [Hun_tmp Hp0 Htok_ret Hun_ret Htok0 Htok_tmp HdstU Hcont] Hpl_tmp
  iintro %p_t %ty_t ⟨%hp_t, %hty_t⟩; subst p_t ty_t
  rw [ha0_nm]
  ihave #Hlp0_2 := localPlace_of_perm (fr := fr2) (by rw [hfn, ← ha0_nm]; exact hfa0) hsort1 hperm1 (by simp) hp0_eq $$ Hinfo0
  ihave Hlv0 := lval_load_local_noSafePtrs_live emptyHiInstCtx γt γf (threadWP pc.env TermPost) mrNoErr tid (F := F)
    th2 fr2 xa0 id0 p0.addr ptrTy ptrSz ptrAl (.own 1) pVal
    (Thread.curFrame_append_singleton _ fr2 .Enabled up) hwf_p hno_p $$ Hlp0_2 Hp0
  iapply (LValWP_wand emptyHiInstCtx γt γf (threadWP pc.env TermPost) mrNoErr tid) $$
    [Hun_tmp Htok_ret Hun_ret Htok0 Htok_tmp HdstU Hcont] Hlv0
  iintro %mv0 %ty0 ⟨⟨%hmv0, %hty0⟩, Hp0⟩; subst mv0 ty0
  isplitr; · ipureintro; exact ⟨rfl, hwide, hwf_p⟩
  isplitl [Hun_tmp]; · iexact Hun_tmp
  isplitr; · iexact Hvv_p
  iintro Hp_tmp
  iexists (callers ++ [caller_fr]), fr2; isplitr; · ipureintro; exact ⟨rfl, rfl⟩
  -- Step 4: ret := GetMetadata (Load tmp)
  let fr3 : StackFrame (BasicMem T) := { callee_fr with locals := locs1, next_block := b0, next_stmt := 3 }
  let th3 : Thread (BasicMem T) := { stack := (callers ++ [caller_fr]) ++ [fr3], state := .Enabled, unwind_payloads := up }
  rw [show ({ fr2 with next_stmt := fr2.next_stmt + 1 } : StackFrame (BasicMem T)) = fr3 from rfl]
  iapply (LCfgWP_stmt emptyHiInstCtx γt γf TermPost tid _ (callers ++ [caller_fr]) fr3 up _
    (.Assign (.Local ret) (.UnOp .GetMetadata (.Load (.Local tmp)))) hbb0_fn rfl
    (by simp [SpecList.indexAtM, assertM, Option.unwrapM]; rfl))
  inext
  iapply (lstmt_assign_uninit_wp γt γf (threadWP pc.env TermPost) tid (F₁ := F) (F₂ := F) (F₃ := F))
  rw [hret_nm, htmp_nm]
  ihave #Hlp_ret := localPlace_of_perm (fr := fr3) (by rw [hfn, ← hret_nm]; exact hfret) hsort1 hperm1 (by simp) hret_eq $$ Hinfo_ret
  ihave Hpl_ret := lplace_local emptyHiInstCtx γt γf (threadWP pc.env TermPost) mrNoErr tid (E := ⊤) (F := F)
    th3 fr3 xret id_ret ret_ptr.addr usizeTy (Target.ptrSize T) ual
    (Thread.curFrame_append_singleton _ fr3 .Enabled up) $$ Hlp_ret
  iapply (LPlaceWP_wand emptyHiInstCtx γt γf (threadWP pc.env TermPost) mrNoErr tid) $$
    [Hun_ret Hp_tmp Hp0 Htok_ret Htok0 Htok_tmp HdstU Hcont] Hpl_ret
  iintro %p_r %ty_r ⟨%hp_r, %hty_r⟩; subst p_r ty_r
  iapply (lval_getMetadata_wp γt γf (threadWP pc.env TermPost) tid (F₁ := F) (F₂ := F))
  ihave #Hlp_tmp3 := localPlace_of_perm (fr := fr3) (by rw [hfn, ← htmp_nm]; exact hftmp) hsort1 hperm1 (by simp) rfl $$ Hinfo_tmp
  ihave Hlv_tmp := lval_load_local_noSafePtrs_live emptyHiInstCtx γt γf (threadWP pc.env TermPost) mrNoErr tid (F := F)
    th3 fr3 xtmp id_tmp ba_tmp ptrTy ptrSz ptrAl (.own 1) pVal
    (Thread.curFrame_append_singleton _ fr3 .Enabled up) hwf_p hno_p $$ Hlp_tmp3 Hp_tmp
  iapply (LValWP_wand emptyHiInstCtx γt γf (threadWP pc.env TermPost) mrNoErr tid) $$
    [Hun_ret Hp0 Htok_ret Htok0 Htok_tmp HdstU Hcont] Hlv_tmp
  iintro %mv_t %ty_t ⟨⟨%hmv_t, %hty_t⟩, Hp_tmp⟩; subst mv_t ty_t
  iexists (thin_ptr.widen (some (.ElementCount count))), in_ptr_ty, count
  isplitr; · ipureintro; exact ⟨rfl, rfl, hmk, rfl, hcnt⟩
  isplitr; · ipureintro; exact ⟨rfl, hwide, hwf_u⟩
  have hvv_u : ⊢@{IProp GF} val_valid T pc.env (.Int count) usizeTy := by
    istart; unfold val_valid; ipureintro; exact hcnt
  isplitl [Hun_ret]; · unfold stackPlace; rw [← hret_eq]; iexact Hun_ret
  isplitr; · iapply hvv_u
  iintro Hpret
  iexists (callers ++ [caller_fr]), fr3; isplitr; · ipureintro; exact ⟨rfl, rfl⟩
  -- Step 5: optional Validate (.Local ret) false
  let fr4 : StackFrame (BasicMem T) := { callee_fr with locals := locs1, next_block := b0, next_stmt := 4 }
  rw [show ({ fr3 with next_stmt := fr3.next_stmt + 1 } : StackFrame (BasicMem T)) = fr4 from rfl]
  ihave #Hlp_ret4 := localPlace_of_perm (fr := fr4) (by rw [hfn, ← hret_nm]; exact hfret) hsort1 hperm1 (by simp) hret_eq $$ Hinfo_ret
  have hd_u : (emp : IProp GF) ⊢ WPi (embedLangStep tid (pc.env.checkValueDerefLang (.Int count) usizeTy).run) @>
      langH T (threadWP pc.env TermPost) mrNoErr; ⊤ {{ fun () => emp }} := by
    iintro _
    iapply (iwp_checkValueDerefLang_of_noSafePtrs (threadWP pc.env TermPost) mrNoErr tid (Ms := ⊤) pc.env (.Int count) usizeTy hno_u)
    unfold val_valid; ipureintro; exact hcnt
  let pre4 : List Statement :=
    [.Validate (.Local a0) true, .StorageLive tmp, .Assign (.Local tmp) (.Load (.Local a0)),
     .Assign (.Local ret) (.UnOp .GetMetadata (.Load (.Local tmp)))]
  iapply (lcfg_mem_opt_validate_local_ptr hwide γt γf TermPost tid _ (callers ++ [caller_fr]) fr4 up retagRet
    pre4 [.StorageDead tmp] .Return .Regular xret usizeTy id_ret ret_ptr.addr (Target.ptrSize T) ual (.Int count) emp
    (by simpa [pre4, List.append_assoc, hret_nm] using hbb0_fn) rfl
    (Thread.curFrame_append_singleton _ fr4 .Enabled up) hwf_u hd_u)
  isplitr; · iexact Hlp_ret4
  isplitl [Hpret]; · unfold stackPlace; rw [← hret_eq]; iexact Hpret
  isplitr; · itrivial
  iintro Hpret _
  -- Step 6: StorageDead tmp
  let fr5 : StackFrame (BasicMem T) := { callee_fr with locals := locs1, next_block := b0, next_stmt := 4 + (if retagRet then 1 else 0) }
  rw [show ({ fr4 with next_stmt := Int.ofNat pre4.length + (if retagRet then 1 else 0) } :
      StackFrame (BasicMem T)) = fr5 from by simp [fr4, fr5, pre4]]
  iapply (lcfg_mem_storageDead_live γt γf TermPost tid _ (callers ++ [caller_fr]) fr5 up _ xtmp ptrTy pVal
    id_tmp ba_tmp ptrSz ptrAl [(⟨mkName xret⟩, ret_ptr), (⟨mkName xa0⟩, p0)]
    hbb0_fn (by cases retagRet <;> rfl)
    (by cases retagRet <;> simp [fr5, htmp_nm, SpecList.indexAtM, assertM, Option.unwrapM] <;> rfl)
    hsort1 hperm1 (by rw [hfn, ← htmp_nm]; exact hftmp) hlay_p)
  inext; isplitl [Htok_tmp]; · iexact Htok_tmp
  isplitl [Hp_tmp]; · iexact Hp_tmp
  iintro %locs2 %⟨hsort2, hperm2⟩
  -- Step 7: Return
  let fr6 : StackFrame (BasicMem T) := { callee_fr with locals := locs2, next_block := b0, next_stmt := 4 + (if retagRet then 1 else 0) + 1 }
  rw [show (callers ++ [caller_fr]) ++ [{ fr5 with locals := locs2, next_stmt := fr5.next_stmt + 1 }] =
      callers ++ [caller_fr, fr6] by simp [fr5, fr6, List.append_assoc]]
  have hperm2' : List.Perm locs2.entries ((⟨mkName xret⟩, ret_ptr) :: [(⟨mkName xa0⟩, p0)]) := hperm2
  iapply (lcfg_mem_return_live_perm hwide γt γf TermPost tid _ caller_fr fr6 callers up _ nb ub
    caller_ret_ptr ret_ptr usizeTy (.Int count) id_ret (Target.ptrSize T) ual [(⟨mkName xa0⟩, p0)] emp
    hbb0_fn (by cases retagRet <;> rfl) rfl hpop (by rw [hfn, hret]; exact hfret) hsort2
    (by rw [hfn, hret, hret_nm]; exact hperm2') hprov_ret hlay_u hwf_u hd_u)
  isplitr; · itrivial
  isplitl [Htok_ret]; · iexact Htok_ret
  isplitl [Hpret]; · unfold stackPlace; rw [← hret_eq]; iexact Hpret
  isplitl [Htok0 Hp0]
  · simp only [listSep]; isplitl [Htok0 Hp0]
    · iapply (live_local_slot_res_of_pts pc.env _ ⟨mkName xa0⟩ p0 id0 ptrSz ptrAl pVal ptrTy
        (by rw [hfn, ← ha0_nm]; exact hfa0) hlay_p hprov0)
      iframe Htok0
      unfold stackPlace; rw [← hp0_eq]; iexact Hp0
    · itrivial
  isplitl [HdstU]; · iexact HdstU
  iintro _ HpoolF Hcaller_pts
  iapply Hcont $$ %(.Int count) %_ [] [] HpoolF Hcaller_pts
  · ipureintro; exact thread_jumpToBlock_append_singleton callers caller_fr .Enabled up nb
  · ipureintro; rfl

omit [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF] in
private theorem slice_computeAlign_eq (H_T : HiTyRel T GF Eff pc)
    (hsized : H_T.semInterp.resolvedTy.pointee.layout.isSized = true)
    (p_slice : MrPlace) (len : Nat)
    (hmeta : p_slice.ptr.metadata = some (.ElementCount (Int.ofNat len))) :
    let _elemSz := sliceElemSz H_T hsized
    let elemAl := sliceElemAl H_T hsized
    pc.env.computeAlign (sliceHiTyRel H_T hsized).semInterp.resolvedTy.pointee.layout p_slice.ptr.metadata = .ret elemAl := by
  intro elemSz elemAl
  have hmul : elemSz.mulM (Int.ofNat len) = .ret ⟨len * elemSz.raw⟩ := by
    unfold Size.mulM Size.fromBytes
    have hnn : ¬ (elemSz.bytes * Int.ofNat len < 0) :=
      Int.not_lt.mpr (Int.mul_nonneg (Int.natCast_nonneg _) (Int.natCast_nonneg _))
    simp only [hnn, ↓reduceIte, Option.unwrapM, Pure.pure]
    change ITree.ret ({ raw := (elemSz.bytes * Int.ofNat len).toNat } : Size) = _
    congr 1; simp only [Size.bytes, Int.ofNat_eq_natCast]; rw [← Int.natCast_mul, Int.toNat_natCast, Nat.mul_comm]
  change pc.env.computeAlign (.Slice elemSz elemAl) p_slice.ptr.metadata = .ret elemAl
  unfold GlobalEnv.computeAlign LayoutStrategy.computeSizeAndAlign
  rw [hmeta]; dsimp only; rw [hmul]; rfl

/-- Parametric `lfn_wp` specification proof for `<[T]>::len(&[T]) -> usize` (4-BB Charon lowering
    delegating to `core::ptr::metadata`) over arbitrary sized `H_T : HiTyRel` with
    `H_inbAcc : SliceShrInboundsAcc H_T hsized ⊤`, coupled to `slice_len_itree`. -/
theorem sliceLen_lfn_wp
    (hwide : Target.WidePtrWf T) (hptr8 : Target.ptrSize T = ⟨8⟩)
    (MSpecs : LLBCThreadId → MagicSpecs GF Eff)
    (TermPost : TerminationInfo → IProp GF)
    (H_T : HiTyRel T GF Eff pc) (hsized : H_T.semInterp.resolvedTy.pointee.layout.isSized = true)
    (H_inbAcc : SliceShrInboundsAcc H_T hsized ⊤)
    (func metaFn : Function) (metaName : FnName) (ret a0 tmp c0 : LocalName)
    (b0 b1 b3 : BbName) (bu : Option BbName) (b3_stmts : List Statement)
    (xret xa0 xtmp : Nat)
    (hret_nm : ret = ⟨mkName xret⟩) (ha0_nm : a0 = ⟨mkName xa0⟩) (htmp_nm : tmp = ⟨mkName xtmp⟩)
    (hdist : tmp ≠ ret ∧ tmp ≠ a0)
    (hwf : func.Wf T pc.env.prog) (hargs : func.args = [a0]) (hret : func.ret = ret) (hstart : func.start = b0)
    (hfret : func.locals.get ret = some (.Int (IntType.usizeTy T)))
    (hfa0 : func.locals.get a0 = some (.Ptr (.Ref .Immutable (sliceHiTyRel H_T hsized).semInterp.resolvedTy.pointee)))
    (hftmp : func.locals.get tmp = some (.Ptr (.Raw .ElementCount)))
    (hbb0 : func.blocks.get b0 = some ⟨
      [.Validate (.Local a0) true,
       .StorageLive tmp,
       .Assign (.Local tmp) (.AddrOf (.Deref (.Load (.Local a0)) (.Slice H_T.semInterp.resolvedTy.ty)) (.Raw .ElementCount))],
      .Call (.Constant (.FnPointer metaName) (.Ptr .FnPtr)) func.calling_convention [.InPlace (.Local tmp)] (.Local ret) (some b3) bu, .Regular⟩)
    (hbb3 : func.blocks.get b3 = some ⟨b3_stmts, .Goto b1, .Regular⟩)
    (hb3 : b3_stmts = [] ∨ b3_stmts = [.Validate (.Local ret) false])
    (hbb1 : func.blocks.get b1 = some ⟨[.StorageDead tmp], .Return, .Regular⟩)
    (metaPtr : ThinPointer (BasicProvenance Unit))
    (hMPtr : pc.env.fn_ptrs.get metaName = some metaPtr)
    (hMFrom : (pc.env.fnFromPtr (.Ptr (metaPtr.widen none))).run = .ret (.ok metaFn))
    (hMWf : Function.Wf T metaFn pc.env.prog) (hMLoc : metaFn.localsValidSize T = true)
    (hMConv : func.calling_convention = metaFn.calling_convention)
    (hMRet : metaFn.locals.get metaFn.ret = some (.Int (IntType.usizeTy T)))
    (hMArgs : metaFn.args = [c0]) (hMA0 : metaFn.locals.get c0 = some (.Ptr (.Raw .ElementCount)))
    (q : Qp) (p_slice : MrPlace) (xs : List H_T.HiTy) (ws : List H_T.ShrWit) (us : List LLBCVal)
    (Ψ : Usize64 → IProp GF) :
    lfn_spec pc TermPost metaFn (ptrMetadataLFnSpec (T := T) p_slice.ptr.thin_pointer (Int.ofNat xs.length) (.Raw .ElementCount))
      ⊢@{IProp GF}
      lfn_wp pc TermPost func (sliceLenLFnSpec MSpecs TermPost H_T hsized q p_slice xs ws us Ψ) := by
  let tTy := H_T.semInterp.resolvedTy.ty
  let slPointee := (sliceHiTyRel H_T hsized).semInterp.resolvedTy.pointee
  let refShrSliceTy := Ty.Ptr (.Ref .Immutable slPointee)
  let rawSliceTy := Ty.Ptr (.Raw .ElementCount)
  let usizeTy := Ty.Int (IntType.usizeTy T)
  let elemSz := sliceElemSz H_T hsized
  let elemAl := sliceElemAl H_T hsized
  let ptrSz := (Target.ptrSize T).mulNat 2
  let ptrAl := Target.ptrAlign T
  have helay : tTy.layout? T = some (.Sized elemSz elemAl) := sliceElem_layout H_T hsized
  have hslice_lay : (Ty.Slice tTy).layout T = .ret (.Slice elemSz elemAl) :=
    Ty.layout_eq_ret_of_layout? T (.Slice tTy) (.Slice elemSz elemAl)
      (sliceHiTyRel H_T hsized).semInterp.tyWf.layout_eq
  have hwf_a : refShrSliceTy.Wf T pc.env.prog := (Function.wf_locals_get hwf hfa0).1
  have hwf_u : usizeTy.Wf T pc.env.prog := (Function.wf_locals_get hwf hfret).1
  have hwf_raw : rawSliceTy.Wf T pc.env.prog := (Function.wf_locals_get hwf hftmp).1
  have hno_u : usizeTy.hasNoSafePtrs = true := by simp [usizeTy, Ty.hasNoSafePtrs]
  have hno_raw : rawSliceTy.hasNoSafePtrs = true := by simp [rawSliceTy, Ty.hasNoSafePtrs, PtrType.safePointee]
  have hmk_ref : (PtrType.Ref .Immutable slPointee).metaKind = .ElementCount := rfl
  have hlay_a : refShrSliceTy.layout? T = some (.Sized ptrSz ptrAl) := by
    change (Ty.Ptr (.Ref .Immutable slPointee)).layout? T = _; unfold Ty.layout?; rw [hmk_ref]; rfl
  have hlay_raw : rawSliceTy.layout? T = some (.Sized ptrSz ptrAl) := by
    change (Ty.Ptr (.Raw .ElementCount)).layout? T = _; unfold Ty.layout?; rfl
  obtain ⟨ual, hlay_u⟩ := usizeTy_layout?_ptrSize (T := T) (pc := pc) hwf_u
  iapply (lfn_wp_with_pers _ TermPost func _)
  iapply lfn_wp_of_LCfgWP emptyHiInstCtx TermPost func
  intro γt γf F tid callers caller_fr callee_fr nb ub caller_ret_ptr ret_ptr arg_ptrs args
    callee_ret_ty st up
  iintro %⟨hst, hret_ty, hfn, hpop, hnb, hns, hex, hperm, _, hlen1, hsorted⟩
    Hpre Hret_fr Hargs_fr HdstU Hcont
  subst hst; rw [hret, hfret] at hret_ty; cases hret_ty
  dsimp only [sliceLenLFnSpec]
  icases Hpre with ⟨#Hmeta_spec, ⟨%⟨hargs_eq, hmeta_sl, hal_sl⟩, Hpool_unsync, Hsl, #Hinb_sl, Hwp_it⟩⟩
  subst hargs_eq
  icases slice_shrHiPlace_pure H_T hsized γt q p_slice xs ws us $$ Hsl with
    ⟨%⟨_, _, hsp_pure⟩, Hsl⟩
  have husize_cnt : (IntType.usizeTy T).canRepresent (Int.ofNat xs.length) = true := hsp_pure.2.2.2.2
  have hlen_lt : xs.length < 2 ^ 64 := (usizeTy_canRepresent_iff_lt hptr8 xs.length).mp husize_cnt
  have hcomp_al := slice_computeAlign_eq H_T hsized p_slice xs.length hmeta_sl
  have hcomp_sz := slice_computeSize_eq H_T hsized p_slice xs.length hmeta_sl
  obtain ⟨p0, hp_eq⟩ : ∃ p0, arg_ptrs = [p0] := by
    rcases arg_ptrs with _ | ⟨p0, _ | ⟨p1, _⟩⟩ <;> simp at hlen1
    exact ⟨p0, rfl⟩
  subst hp_eq
  icases live_frame_ret_pts_unpack pc.env callee_fr ret_ptr usizeTy (Target.ptrSize T) ual hlay_u $$
      Hret_fr with ⟨%id_ret, %⟨_, hprov_ret, _, _⟩, Htok_ret, Hun_ret⟩
  icases live_frame_args_pts_cons pc.env callee_fr func.args a0 [] hargs p0 []
      (.Ptr p_slice.ptr, refShrSliceTy) [] $$ Hargs_fr with ⟨Harg0, _⟩
  icases live_frame_arg_pts_unpack pc.env callee_fr a0 p0 (.Ptr p_slice.ptr) refShrSliceTy refShrSliceTy
      ptrSz ptrAl (by rw [hfn]; exact hfa0) hlay_a $$ Harg0 with
    ⟨%id0, %⟨_, _, hprov0, _, _, _⟩, Htok0, Hp0⟩
  have hperm0 : List.Perm callee_fr.locals.entries [(⟨mkName xret⟩, ret_ptr), (⟨mkName xa0⟩, p0)] := by
    simpa [hret, hargs, hret_nm, ha0_nm] using hperm
  have hnb' : callee_fr.next_block = b0 := hnb.trans hstart
  have hfr_eq : callee_fr = { callee_fr with next_block := b0, next_stmt := 0 } := by
    rcases callee_fr with ⟨f, l, s, nb0, ns0, ex⟩; dsimp only at hnb' hns; subst hnb' hns; rfl
  rw [hfr_eq]
  have hbb0_fn : callee_fr.func.blocks.get b0 = some ⟨
      [.Validate (.Local a0) true,
       .StorageLive tmp,
       .Assign (.Local tmp) (.AddrOf (.Deref (.Load (.Local a0)) (.Slice tTy)) (.Raw .ElementCount))],
      .Call (.Constant (.FnPointer metaName) (.Ptr .FnPtr)) func.calling_convention [.InPlace (.Local tmp)] (.Local ret) (some b3) bu, .Regular⟩ := by
    rw [hfn]; exact hbb0
  have hret_eq : ret_ptr = { addr := ret_ptr.addr, provenance := some (id_ret, ()) } := by
    cases ret_ptr; exact congrArg (ThinPointer.mk _) hprov_ret
  have hp0_eq : p0 = { addr := p0.addr, provenance := some (id0, ()) } := by
    cases p0; exact congrArg (ThinPointer.mk _) hprov0
  icases stackSlotTok_extract_info id_ret .Stack ret_ptr.addr (Target.ptrSize T) ual $$ Htok_ret with ⟨Htok_ret, #Hinfo_ret⟩
  icases stackSlotTok_extract_info id0 .Stack p0.addr ptrSz ptrAl $$ Htok0 with ⟨Htok0, #Hinfo0⟩
  icases live_place_pts_extract_val_valid pc.env { ptr := p0.widen none, aligned := true } (.own 1)
      (.Ptr p_slice.ptr) refShrSliceTy $$ Hp0 with ⟨Hp0, #Hvv_a0⟩
  have hvv_unwrap : val_valid T pc.env (.Ptr p_slice.ptr) refShrSliceTy ⊢@{IProp GF}
      ⌜SpecInt.inBounds p_slice.ptr.thin_pointer.addr .Unsigned (Target.ptrSize T) = true⌝ := by
    unfold val_valid ptr_valid; iintro ⟨%h, _⟩; ipureintro; exact h
  ihave %haddr_slice := hvv_unwrap $$ Hvv_a0
  let fr0 : StackFrame (BasicMem T) := { callee_fr with next_block := b0, next_stmt := 0 }
  let fr1 : StackFrame (BasicMem T) := { callee_fr with next_block := b0, next_stmt := 1 }
  ihave #Hlp0 := localPlace_of_perm (fr := fr0) (by rw [hfn, ← ha0_nm]; exact hfa0) hsorted hperm0 (by simp) hp0_eq $$ Hinfo0
  rw [show callers ++ [caller_fr, fr0] = (callers ++ [caller_fr]) ++ [fr0] by simp [List.append_assoc]]
  -- Step 1: Validate a0 true
  iapply (lcfg_mem_validate_local_ptr hwide γt γf TermPost tid _ (callers ++ [caller_fr]) fr0 up _
    xa0 true refShrSliceTy id0 p0.addr ptrSz ptrAl (.Ptr p_slice.ptr)
    iprop(live_place_inbounds T p_slice ⟨xs.length * elemSz.raw⟩ ∗
      (sliceHiTyRel H_T hsized).shrHiPlace γt q p_slice xs ws (.slice us))
    hbb0_fn rfl (by simp [ha0_nm, SpecList.indexAtM, assertM, Option.unwrapM]; rfl)
    (Thread.curFrame_append_singleton _ fr0 .Enabled up) hwf_a
    (iwp_checkValueDerefLang_sliceShr TermPost H_T hsized H_inbAcc tid γt q p_slice xs ws us hmeta_sl))
  inext; isplitr; · iexact Hlp0
  isplitl [Hp0]; · unfold stackPlace; rw [← hp0_eq]; iexact Hp0
  isplitl [Hsl]
  · isplitr; · iexact Hinb_sl
    iexact Hsl
  iintro Hp0 ⟨_, Hsl⟩
  -- Step 2: StorageLive tmp
  rw [show ({ fr0 with next_stmt := fr0.next_stmt + 1 } : StackFrame (BasicMem T)) = fr1 from rfl]
  iapply (lcfg_mem_storageLive_fresh γt γf TermPost tid _ (callers ++ [caller_fr]) fr1 up _ xtmp rawSliceTy ptrSz ptrAl
    [(⟨mkName xret⟩, ret_ptr), (⟨mkName xa0⟩, p0)]
    hbb0_fn rfl (by simp [htmp_nm, SpecList.indexAtM, assertM, Option.unwrapM]; rfl) hsorted hperm0
    (by intro p hm; rw [← htmp_nm, ← hret_nm, ← ha0_nm] at hm; simp [hdist.1, hdist.2] at hm)
    (by rw [hfn, ← htmp_nm]; exact hftmp) hlay_raw hwf_raw)
  inext; iintro %id_tmp %ba_tmp %locs1 %⟨hsort1, hperm1, _, _⟩ Htok_tmp #Hinfo_tmp #Hlp_tmp Hun_tmp
  -- Step 3: tmp := AddrOf (.Deref (.Load (.Local a0)) (.Slice tTy)) (.Raw .ElementCount)
  let fr2' : StackFrame (BasicMem T) := { callee_fr with locals := locs1, next_block := b0, next_stmt := 2 }
  let th2 : Thread (BasicMem T) := { stack := (callers ++ [caller_fr]) ++ [fr2'], state := .Enabled, unwind_payloads := up }
  rw [show ({ fr1 with locals := locs1, next_stmt := fr1.next_stmt + 1 } : StackFrame (BasicMem T)) = fr2' from rfl]
  iapply (LCfgWP_stmt emptyHiInstCtx γt γf TermPost tid _ (callers ++ [caller_fr]) fr2' up _
    (.Assign (.Local tmp) (.AddrOf (.Deref (.Load (.Local a0)) (.Slice tTy)) (.Raw .ElementCount))) hbb0_fn rfl
    (by simp [SpecList.indexAtM, assertM, Option.unwrapM]; rfl))
  inext
  iapply (lstmt_assign_uninit_wp γt γf (threadWP pc.env TermPost) tid (F₁ := F) (F₂ := F) (F₃ := F))
  rw [htmp_nm]
  ihave Hpl_tmp := lplace_local emptyHiInstCtx γt γf (threadWP pc.env TermPost) mrNoErr tid (E := ⊤) (F := F)
    th2 fr2' xtmp id_tmp ba_tmp rawSliceTy ptrSz ptrAl (Thread.curFrame_append_singleton _ fr2' .Enabled up) $$ Hlp_tmp
  iapply (LPlaceWP_wand emptyHiInstCtx γt γf (threadWP pc.env TermPost) mrNoErr tid) $$
    [Hun_tmp Hp0 Hsl Hwp_it Htok_ret Hun_ret Htok0 Htok_tmp HdstU Hpool_unsync Hcont] Hpl_tmp
  iintro %p_t %ty_t ⟨%hp_t, %hty_t⟩; subst p_t ty_t
  iapply (LValWP_fupd_r emptyHiInstCtx γt γf (threadWP pc.env TermPost) mrNoErr tid)
  iapply (lval_addrOf_raw_wp γt γf (threadWP pc.env TermPost) tid (F₁ := F) (F₂ := F))
  iapply (lplace_deref_safe_wp γt γf (threadWP pc.env TermPost) tid (F₁ := F) (F₂ := F))
  iapply (LValWP_fupd_r emptyHiInstCtx γt γf (threadWP pc.env TermPost) mrNoErr tid)
  rw [ha0_nm]
  ihave #Hlp0_2 := localPlace_of_perm (fr := fr2') (by rw [hfn, ← ha0_nm]; exact hfa0) hsort1 hperm1 (by simp) hp0_eq $$ Hinfo0
  ihave Hlv0 := lval_load_local_live emptyHiInstCtx γt γf (threadWP pc.env TermPost) mrNoErr tid (F := F)
    th2 fr2' xa0 id0 p0.addr refShrSliceTy ptrSz ptrAl (.own 1) (.Ptr p_slice.ptr)
    iprop(live_place_inbounds T p_slice ⟨xs.length * elemSz.raw⟩ ∗
      (sliceHiTyRel H_T hsized).shrHiPlace γt q p_slice xs ws (.slice us))
    (Thread.curFrame_append_singleton _ fr2' .Enabled up) hwf_a
    (iwp_checkValueDerefLang_sliceShr TermPost H_T hsized H_inbAcc tid γt q p_slice xs ws us hmeta_sl) $$
    Hlp0_2 Hp0 [Hsl]
  · isplitr; · iexact Hinb_sl
    iexact Hsl
  iapply (LValWP_wand emptyHiInstCtx γt γf (threadWP pc.env TermPost) mrNoErr tid) $$
    [Hun_tmp Hwp_it Htok_ret Hun_ret Htok0 Htok_tmp HdstU Hpool_unsync Hcont] Hlv0
  iintro %mv0 %ty0 ⟨⟨%hmv0, %hty0⟩, Hp0, ⟨_, Hsl⟩⟩; subst mv0 ty0
  imod H_inbAcc γt q p_slice xs ws us $$ [Hsl] with ⟨%dq_al, Hpi, Hclose⟩
  · iframe Hsl Hinb_sl
  imodintro
  have htot_eq : (⟨xs.length * elemSz.raw⟩ : Size).bytes = elemSz.bytes * Int.ofNat xs.length := by
    simp only [Size.bytes, Int.ofNat_eq_natCast, Int.natCast_mul, Int.mul_comm]
  have hp_sl_eq : ({ ptr := p_slice.ptr, aligned := elemAl.isAligned p_slice.ptr.thin_pointer.addr } : MrPlace) = p_slice := by
    rcases p_slice with ⟨ptr_s, b_s⟩; dsimp only at hal_sl ⊢
    have hal_ok : elemAl.isAligned ptr_s.thin_pointer.addr = true := hsp_pure.2.2.1
    subst hal_sl; rw [hal_ok]
  iexists p_slice.ptr, (.Ref .Immutable slPointee), slPointee, elemAl, ⟨xs.length * elemSz.raw⟩,
    (.Slice elemSz elemAl), elemAl, dq_al
  isplitr
  · ipureintro; exact ⟨rfl, rfl, rfl, hcomp_al, hsp_pure.2.2.1, hcomp_sz, hslice_lay, hcomp_al⟩
  isplitl [Hpi]; · rw [htot_eq]; iexact Hpi
  iintro Hpi'
  rw [hp_sl_eq]
  isplitr
  · ipureintro
    refine ⟨by simp, haddr_slice, ?_⟩
    rw [hmeta_sl]; exact husize_cnt
  · irevert Hpi'; rw [htot_eq]; iintro Hpi'
    imod Hclose $$ Hpi' with Hsl'
    imodintro
    have hvv_raw : ⊢@{IProp GF} val_valid T pc.env (.Ptr p_slice.ptr) rawSliceTy := by
      istart; unfold val_valid ptr_valid
      isplitr; · ipureintro; exact haddr_slice
      isplitr; · ipureintro; rw [hmeta_sl]; exact husize_cnt
      · dsimp only [PtrType.safePointee]; itrivial
    isplitr; · ipureintro; exact ⟨rfl, hwide, hwf_raw⟩
    isplitl [Hun_tmp]; · iexact Hun_tmp
    isplitr; · iapply hvv_raw
    · iintro Hp_tmp
      iexists (callers ++ [caller_fr]), fr2'; isplitr; · ipureintro; exact ⟨rfl, rfl⟩
      -- Step 4: Call metaFn [tmp] ret -> b3 -> b1
      let fr3 : StackFrame (BasicMem T) := { callee_fr with locals := locs1, next_block := b0, next_stmt := 3 }
      rw [show ({ fr2' with next_stmt := fr2'.next_stmt + 1 } : StackFrame (BasicMem T)) = fr3 from rfl]
      let Hk_spec : IProp GF := iprop(∀ ret_val caller_th',
        ⌜({ stack := callers ++ [caller_fr], state := .Enabled, unwind_payloads := up } :
          Thread (BasicMem T)).jumpToBlock nb = .ret caller_th'⌝ -∗
        (sliceLenLFnSpec MSpecs TermPost H_T hsized q p_slice xs ws us Ψ).Post γt ret_val -∗
        NaPool γt F -∗
        live_place_pts T pc.env { ptr := caller_ret_ptr.widen none, aligned := true } (.own 1) ret_val usizeTy -∗
        threadWP pc.env TermPost tid caller_th')
      let P_call : IProp GF := iprop(
        live_place_pts_uninit T pc.env (stackPlace id_ret ret_ptr.addr) (.own 1) usizeTy ∗
        live_place_pts T pc.env (stackPlace id_tmp ba_tmp) (.own 1) (.Ptr p_slice.ptr) rawSliceTy ∗
        (sliceHiTyRel H_T hsized).shrHiPlace γt q p_slice xs ws (.slice us) ∗
        wpWith (MSpecs γt) ⊤ TermPost (slice_len_itree (rustLayoutOfHi H_T hsized) xs) Ψ ∗
        stackSlotTok T id_ret .Stack ret_ptr.addr (Target.ptrSize T) ual ∗
        alloc_info id_ret .Stack ret_ptr.addr (Target.ptrSize T) ual ∗
        stackSlotTok T id0 .Stack p0.addr ptrSz ptrAl ∗
        alloc_info id0 .Stack p0.addr ptrSz ptrAl ∗
        live_place_pts T pc.env (stackPlace id0 p0.addr) (.own 1) (.Ptr p_slice.ptr) refShrSliceTy ∗
        stackSlotTok T id_tmp .Stack ba_tmp ptrSz ptrAl ∗
        alloc_info id_tmp .Stack ba_tmp ptrSz ptrAl ∗
        live_place_pts_uninit T pc.env { ptr := caller_ret_ptr.widen none, aligned := true } (.own 1) usizeTy ∗
        live_place_inbounds T p_slice ⟨xs.length * elemSz.raw⟩ ∗
        lfn_spec pc TermPost metaFn (ptrMetadataLFnSpec (T := T) p_slice.ptr.thin_pointer (Int.ofNat xs.length) (.Raw .ElementCount)) ∗
        NaPool γt (↑unsyncN) ∗
        Hk_spec)
      iapply (lcfg_call_uninit hwide emptyHiInstCtx γt γf TermPost tid (fun _ _ => iprop(False))
        (callers ++ [caller_fr]) fr3 up _ (.Constant (.FnPointer metaName) (.Ptr .FnPtr))
        func.calling_convention [.InPlace (.Local tmp)] (.Local ret) b3 bu metaFn
        (ptrMetadataLFnSpec (T := T) p_slice.ptr.thin_pointer (Int.ofNat xs.length) (.Raw .ElementCount))
        P_call hbb0_fn rfl rfl ?_)
      · iintro ⟨Hun_ret, Hp_tmp, Hsl', Hwp_it, Htok_ret, #Hinfo_ret, Htok0, #Hinfo0, Hp0, Htok_tmp, #Hinfo_tmp, HdstU, #Hinb_sl, #Hmeta_spec, Hpool_unsync, Hcont⟩
        dsimp only
        let th3 : Thread (BasicMem T) := { stack := (callers ++ [caller_fr]) ++ [fr3], state := .Enabled, unwind_payloads := up }
        rw [hret_nm]
        ihave #Hlp_ret3 := localPlace_of_perm (fr := fr3) (by rw [hfn, ← hret_nm]; exact hfret) hsort1 hperm1 (by simp) hret_eq $$ Hinfo_ret
        ihave Hpl_ret := lplace_local emptyHiInstCtx γt γf (threadWP pc.env TermPost) mrNoErr tid (E := ⊤) (F := F)
          th3 fr3 xret id_ret ret_ptr.addr usizeTy (Target.ptrSize T) ual
          (Thread.curFrame_append_singleton _ fr3 .Enabled up) $$ Hlp_ret3
        iapply (LPlaceWP_wand emptyHiInstCtx γt γf (threadWP pc.env TermPost) mrNoErr tid) $$
          [Hun_ret Hp_tmp Hsl' Hwp_it Htok_ret Htok0 Hp0 Htok_tmp HdstU Hpool_unsync Hcont] Hpl_ret
        iintro %p_r %ty_r ⟨%hp_r, %hty_r⟩; subst p_r ty_r
        isplitr; · ipureintro; exact ⟨rfl, rfl⟩
        isplitl [Hun_ret]; · unfold stackPlace; rw [← hret_eq]; iexact Hun_ret
        ihave Hlv_fn := lval_const_fnPointer emptyHiInstCtx γt γf (threadWP pc.env TermPost) mrNoErr tid
          (E := ⊤) (F := F) th3 metaName (.Ptr .FnPtr) metaPtr hMPtr $$ []
        · itrivial
        iapply (LValWP_wand emptyHiInstCtx γt γf (threadWP pc.env TermPost) mrNoErr tid) $$
          [Hp_tmp Hsl' Hwp_it Htok_ret Htok0 Hp0 Htok_tmp HdstU Hpool_unsync Hcont] Hlv_fn
        iintro %mv_fn %ty_fn ⟨%hmv_fn, %hty_fn⟩; subst mv_fn ty_fn
        isplitr; · ipureintro; exact hMFrom
        let P_arg : IProp GF := iprop(
          live_place_pts T pc.env (stackPlace id_tmp ba_tmp) (.own 1) (.Ptr p_slice.ptr) rawSliceTy ∗
          (sliceHiTyRel H_T hsized).shrHiPlace γt q p_slice xs ws (.slice us) ∗
          wpWith (MSpecs γt) ⊤ TermPost (slice_len_itree (rustLayoutOfHi H_T hsized) xs) Ψ ∗
          stackSlotTok T id_ret .Stack ret_ptr.addr (Target.ptrSize T) ual ∗
          alloc_info id_ret .Stack ret_ptr.addr (Target.ptrSize T) ual ∗
          stackSlotTok T id0 .Stack p0.addr ptrSz ptrAl ∗
          alloc_info id0 .Stack p0.addr ptrSz ptrAl ∗
          live_place_pts T pc.env (stackPlace id0 p0.addr) (.own 1) (.Ptr p_slice.ptr) refShrSliceTy ∗
          stackSlotTok T id_tmp .Stack ba_tmp ptrSz ptrAl ∗
          alloc_info id_tmp .Stack ba_tmp ptrSz ptrAl ∗
          live_place_pts_uninit T pc.env { ptr := caller_ret_ptr.widen none, aligned := true } (.own 1) usizeTy ∗
          live_place_inbounds T p_slice ⟨xs.length * elemSz.raw⟩ ∗
          lfn_spec pc TermPost metaFn (ptrMetadataLFnSpec (T := T) p_slice.ptr.thin_pointer (Int.ofNat xs.length) (.Raw .ElementCount)) ∗
          NaPool γt (↑unsyncN) ∗
          Hk_spec)
        iapply (LArgListWP_cons emptyHiInstCtx γt γf (threadWP pc.env TermPost) tid (F₂ := F) (F₃ := F)
          th3 (.InPlace (.Local tmp)) [] _ P_arg ?_)
        · iapply (larg_inPlace_noSafePtrs_live emptyHiInstCtx γt γf (threadWP pc.env TermPost) mrNoErr tid (F₁ := F) (F₂ := F)
            th3 (.Local tmp) _ P_arg ?_)
          iintro ⟨Hp_tmp, Hsl', Hwp_it, Htok_ret, #Hinfo_ret, Htok0, #Hinfo0, Hp0, Htok_tmp, #Hinfo_tmp, HdstU, #Hinb_sl, #Hmeta_spec, Hpool_unsync, Hcont⟩
          rw [htmp_nm]
          ihave #Hlp_tmp3 := localPlace_of_perm (fr := fr3) (by rw [hfn, ← htmp_nm]; exact hftmp) hsort1 hperm1 (by simp) rfl $$ Hinfo_tmp
          ihave Hpl_tmp3 := lplace_local emptyHiInstCtx γt γf (threadWP pc.env TermPost) mrNoErr tid (E := ⊤) (F := F)
            th3 fr3 xtmp id_tmp ba_tmp rawSliceTy ptrSz ptrAl (Thread.curFrame_append_singleton _ fr3 .Enabled up) $$ Hlp_tmp3
          iapply (LPlaceWP_wand emptyHiInstCtx γt γf (threadWP pc.env TermPost) mrNoErr tid) $$
            [Hp_tmp Hsl' Hwp_it Htok_ret Htok0 Hp0 Htok_tmp HdstU Hpool_unsync Hcont] Hpl_tmp3
          iintro %p_t3 %ty_t3 ⟨%hp_t3, %hty_t3⟩; subst p_t3 ty_t3
          iexists (.Ptr p_slice.ptr)
          isplitr; · ipureintro; exact ⟨hwf_raw, hno_raw⟩
          isplitl [Hp_tmp]; · iexact Hp_tmp
          iintro ⟨Huntmp', #Hvv_tmp⟩
          ihave Hnil := LArgListWP_nil emptyHiInstCtx γt γf (threadWP pc.env TermPost) tid (F := F) th3 $$ []
          · itrivial
          iapply (LArgListWP_wand emptyHiInstCtx γt γf (threadWP pc.env TermPost) tid) $$
            [Huntmp' Hvv_tmp Hsl' Hwp_it Htok_ret Htok0 Hp0 Htok_tmp HdstU Hpool_unsync Hcont] Hnil
          iintro %rest_args %hrest; subst hrest
          iexists usizeTy
          have hcompat_r : checkAbiCompatibility usizeTy usizeTy = .ret true := by
            rw [checkAbiCompatibility.eq_def]; simp [usizeTy]; rfl
          have hcompat_a : checkAbiCompatibility rawSliceTy (.Ptr (.Raw .ElementCount)) = .ret true := by
            rw [checkAbiCompatibility.eq_def]; simp [rawSliceTy, PtrType.metaKind]; rfl
          isplitr
          · ipureintro
            refine ⟨hMWf, hMLoc, hMConv, hMRet, hcompat_r, by simp [hMArgs], ?_⟩
            intro loc cval cty hm
            simp only [hMArgs, List.zip_cons_cons, List.zip_nil_left, List.mem_cons, List.not_mem_nil, _root_.or_false] at hm
            rcases hm with ⟨rfl, rfl, rfl⟩
            exact ⟨.Ptr (.Raw .ElementCount), hMA0, hcompat_a, hwf_raw⟩
          isplitr
          · simp only [listSep]; isplitr; · iexact Hvv_tmp
            itrivial
          isplitr; · iexact Hmeta_spec
          isplitr
          · dsimp only [ptrMetadataLFnSpec]
            ipureintro
            have hw_eq : p_slice.ptr.thin_pointer.widen (some (.ElementCount (Int.ofNat xs.length))) = p_slice.ptr := by
              rcases p_slice with ⟨⟨tp, md⟩, al_s⟩; dsimp only at hmeta_sl; subst hmeta_sl; rfl
            rw [hw_eq]
            exact ⟨rfl, haddr_slice, husize_cnt⟩
          · dsimp only [ptrMetadataLFnSpec]
            iintro %ret_val %caller_th' %hjmp %hret_post Hret_pts
            subst hret_post
            let fr_b3 : StackFrame (BasicMem T) := { callee_fr with locals := locs1, next_block := b3, next_stmt := 0 }
            have hth_eq : caller_th' = { stack := (callers ++ [caller_fr]) ++ [fr_b3], state := .Enabled, unwind_payloads := up } := by
              have h := thread_jumpToBlock_append_singleton (callers ++ [caller_fr]) fr3 .Enabled up b3
              rw [h] at hjmp; injection hjmp with h'; exact h'.symm
            rw [hth_eq]
            -- Step 5: b3 optional Validate ret false + Goto b1
            have hbb3_fn : fr_b3.func.blocks.get fr_b3.next_block = some ⟨b3_stmts, .Goto b1, .Regular⟩ := by
              rw [hfn]; exact hbb3
            ihave #Hlp_ret_b3 := localPlace_of_perm (fr := fr_b3) (by rw [hfn, ← hret_nm]; exact hfret) hsort1 hperm1 (by simp) hret_eq $$ Hinfo_ret
            iapply (lcfg_mem_opt_validate_local_noSafe hwide γt γf TermPost tid _ (callers ++ [caller_fr]) fr_b3 up
              b3_stmts (.Goto b1) .Regular xret usizeTy id_ret ret_ptr.addr (Target.ptrSize T) ual (.Int (Int.ofNat xs.length))
              hbb3_fn rfl (by rw [← hret_nm]; exact hb3) (Thread.curFrame_append_singleton _ fr_b3 .Enabled up) hwf_u hno_u)
            isplitr; · iexact Hlp_ret_b3
            isplitl [Hret_pts]; · unfold stackPlace; rw [← hret_eq]; iexact Hret_pts
            iintro Hret_pts
            let fr_b3' : StackFrame (BasicMem T) := { fr_b3 with next_stmt := Int.ofNat b3_stmts.length }
            iapply (lcfg_goto emptyHiInstCtx γt γf TermPost tid _ (callers ++ [caller_fr]) fr_b3' up _ b1
              (by rw [hfn]; exact hbb3) (by simp [fr_b3', SpecList.len]) rfl)
            inext
            let fr_b1 : StackFrame (BasicMem T) := { callee_fr with locals := locs1, next_block := b1, next_stmt := 0 }
            conv => rhs; rw [show fr_b3'.jumpToBlock b1 = fr_b1 from rfl]
            -- Step 6: b1 StorageDead tmp
            have hbb1_fn : fr_b1.func.blocks.get fr_b1.next_block = some ⟨[.StorageDead tmp], .Return, .Regular⟩ := by
              rw [hfn]; exact hbb1
            iapply (lcfg_mem_storageDead_uninit γt γf TermPost tid _ (callers ++ [caller_fr]) fr_b1 up _ xtmp rawSliceTy
              id_tmp ba_tmp ptrSz ptrAl [(⟨mkName xret⟩, ret_ptr), (⟨mkName xa0⟩, p0)]
              hbb1_fn rfl (by simp [fr_b1, htmp_nm, SpecList.indexAtM, assertM, Option.unwrapM]; rfl)
              hsort1 hperm1 (by rw [hfn, ← htmp_nm]; exact hftmp) hlay_raw)
            inext; isplitl [Htok_tmp]; · iexact Htok_tmp
            isplitl [Huntmp']; · iexact Huntmp'
            iintro %locs2 %⟨hsort2, hperm2⟩
            -- Step 7: slice_len_itree + Return
            obtain ⟨n, hn_toNat, hn_val, hn_it⟩ :=
              slice_len_itree_eq_pure (Eff := Eff) (rustLayoutOfHi H_T hsized) xs hlen_lt
            iapply LCfgWP_fupd
            irevert Hwp_it; rw [hn_it, wpWith_pure]; iintro Hwp_it
            imod Hwp_it with HΨ
            imodintro
            have hd_u : (emp : IProp GF) ⊢ WPi (embedLangStep tid (pc.env.checkValueDerefLang (.Int (Int.ofNat xs.length)) usizeTy).run) @>
                langH T (threadWP pc.env TermPost) mrNoErr; ⊤ {{ fun () => emp }} := by
              iintro _
              iapply (iwp_checkValueDerefLang_of_noSafePtrs (threadWP pc.env TermPost) mrNoErr tid (Ms := ⊤)
                pc.env (.Int (Int.ofNat xs.length)) usizeTy hno_u)
              unfold val_valid; dsimp only; ipureintro; exact husize_cnt
            let fr_ret : StackFrame (BasicMem T) := { callee_fr with locals := locs2, next_block := b1, next_stmt := 1 }
            rw [show (callers ++ [caller_fr]) ++ [{ fr_b1 with locals := locs2, next_stmt := fr_b1.next_stmt + 1 }] =
                callers ++ [caller_fr, fr_ret] by simp [fr_b1, fr_ret, List.append_assoc]]
            have hperm2' : List.Perm locs2.entries ((⟨mkName xret⟩, ret_ptr) :: [(⟨mkName xa0⟩, p0)]) := hperm2
            iapply (lcfg_mem_return_live_perm hwide γt γf TermPost tid _ caller_fr fr_ret callers up _ nb ub
              caller_ret_ptr ret_ptr usizeTy (.Int (Int.ofNat xs.length)) id_ret (Target.ptrSize T) ual
              [(⟨mkName xa0⟩, p0)] emp hbb1_fn rfl rfl hpop (by rw [hfn, hret]; exact hfret) hsort2
              (by rw [hfn, hret, hret_nm]; exact hperm2') hprov_ret hlay_u hwf_u hd_u)
            isplitr; · itrivial
            isplitl [Htok_ret]; · iexact Htok_ret
            isplitl [Hret_pts]; · unfold stackPlace; rw [← hret_eq]; iexact Hret_pts
            isplitl [Htok0 Hp0]
            · simp only [listSep]; isplitl [Htok0 Hp0]
              · iapply (live_local_slot_res_of_pts pc.env _ ⟨mkName xa0⟩ p0 id0 ptrSz ptrAl
                  (.Ptr p_slice.ptr) refShrSliceTy (by rw [hfn, ← ha0_nm]; exact hfa0) hlay_a hprov0)
                iframe Htok0; unfold stackPlace; rw [← hp0_eq]; iexact Hp0
              · itrivial
            isplitl [HdstU]; · iexact HdstU
            iintro _ HpoolF Hcaller_pts
            iapply Hcont $$ %(.Int (Int.ofNat xs.length)) %_ [] [Hpool_unsync Hsl' HΨ] HpoolF Hcaller_pts
            · ipureintro; exact thread_jumpToBlock_append_singleton callers caller_fr .Enabled up nb
            · dsimp only [sliceLenLFnSpec]
              iexists n
              isplitr; · ipureintro; exact ⟨rfl, hn_toNat, hn_val⟩
              iframe Hpool_unsync Hsl' Hinb_sl HΨ
        · dsimp only [P_arg, Hk_spec, sliceLenLFnSpec, usizeTy]
          iframe Hp_tmp Hsl' Hwp_it Htok_ret Hinfo_ret Htok0 Hinfo0 Hp0 Htok_tmp Hinfo_tmp HdstU Hinb_sl Hmeta_spec Hpool_unsync
          iexact Hcont
      · inext; dsimp only [P_call, Hk_spec, sliceLenLFnSpec, usizeTy]
        isplitl [Hun_ret]; · unfold stackPlace; rw [← hret_eq]; iexact Hun_ret
        iframe Hp_tmp Hsl' Hwp_it Htok_ret Hinfo_ret Htok0 Hinfo0 Hp0 Htok_tmp Hinfo_tmp HdstU Hinb_sl Hmeta_spec Hpool_unsync
        iexact Hcont

/-- Parametric `lfn_wp` specification proof for direct 1-BB `.GetMetadata` lowering of
    `<[T]>::len(&[T]) -> usize` (matching `Rvalue.Len` lowering), coupled to `slice_len_itree`. -/
theorem sliceLen_direct_lfn_wp
    (hwide : Target.WidePtrWf T) (hptr8 : Target.ptrSize T = ⟨8⟩)
    (MSpecs : LLBCThreadId → MagicSpecs GF Eff)
    (TermPost : TerminationInfo → IProp GF)
    (H_T : HiTyRel T GF Eff pc) (hsized : H_T.semInterp.resolvedTy.pointee.layout.isSized = true)
    (H_inbAcc : SliceShrInboundsAcc H_T hsized ⊤)
    (func : Function) (ret a0 : LocalName) (b0 : BbName)
    (xret xa0 : Nat) (retagRet : Bool)
    (hret_nm : ret = ⟨mkName xret⟩) (ha0_nm : a0 = ⟨mkName xa0⟩)
    (hwf : func.Wf T pc.env.prog) (hargs : func.args = [a0]) (hret : func.ret = ret) (hstart : func.start = b0)
    (hfret : func.locals.get ret = some (.Int (IntType.usizeTy T)))
    (hfa0 : func.locals.get a0 = some (.Ptr (.Ref .Immutable (sliceHiTyRel H_T hsized).semInterp.resolvedTy.pointee)))
    (hbb0 : func.blocks.get b0 = some ⟨
      [.Validate (.Local a0) true,
       .Assign (.Local ret) (.UnOp .GetMetadata (.AddrOf (.Deref (.Load (.Local a0)) (.Slice H_T.semInterp.resolvedTy.ty)) (.Raw .ElementCount)))] ++
      (if retagRet then [.Validate (.Local ret) false] else []), .Return, .Regular⟩)
    (q : Qp) (p_slice : MrPlace) (xs : List H_T.HiTy) (ws : List H_T.ShrWit) (us : List LLBCVal)
    (Ψ : Usize64 → IProp GF) :
    ⊢@{IProp GF}
      lfn_wp pc TermPost func (sliceLenLFnSpec MSpecs TermPost H_T hsized q p_slice xs ws us Ψ) := by
  let tTy := H_T.semInterp.resolvedTy.ty
  let slPointee := (sliceHiTyRel H_T hsized).semInterp.resolvedTy.pointee
  let refShrSliceTy := Ty.Ptr (.Ref .Immutable slPointee)
  let usizeTy := Ty.Int (IntType.usizeTy T)
  let elemSz := sliceElemSz H_T hsized
  let elemAl := sliceElemAl H_T hsized
  let ptrSz := (Target.ptrSize T).mulNat 2
  let ptrAl := Target.ptrAlign T
  have hslice_lay : (Ty.Slice tTy).layout T = .ret (.Slice elemSz elemAl) :=
    Ty.layout_eq_ret_of_layout? T (.Slice tTy) (.Slice elemSz elemAl)
      (sliceHiTyRel H_T hsized).semInterp.tyWf.layout_eq
  have hwf_a : refShrSliceTy.Wf T pc.env.prog := (Function.wf_locals_get hwf hfa0).1
  have hwf_u : usizeTy.Wf T pc.env.prog := (Function.wf_locals_get hwf hfret).1
  have hno_u : usizeTy.hasNoSafePtrs = true := by simp [usizeTy, Ty.hasNoSafePtrs]
  have hmk_ref : (PtrType.Ref .Immutable slPointee).metaKind = .ElementCount := rfl
  have hlay_a : refShrSliceTy.layout? T = some (.Sized ptrSz ptrAl) := by
    change (Ty.Ptr (.Ref .Immutable slPointee)).layout? T = _; unfold Ty.layout?; rw [hmk_ref]; rfl
  obtain ⟨ual, hlay_u⟩ := usizeTy_layout?_ptrSize (T := T) (pc := pc) hwf_u
  iapply lfn_wp_of_LCfgWP emptyHiInstCtx TermPost func
  intro γt γf F tid callers caller_fr callee_fr nb ub caller_ret_ptr ret_ptr arg_ptrs args
    callee_ret_ty st up
  iintro %⟨hst, hret_ty, hfn, hpop, hnb, hns, hex, hperm, _, hlen1, hsorted⟩
    Hpre Hret_fr Hargs_fr HdstU Hcont
  subst hst; rw [hret, hfret] at hret_ty; cases hret_ty
  dsimp only [sliceLenLFnSpec]
  icases Hpre with ⟨%⟨hargs_eq, hmeta_sl, hal_sl⟩, Hpool_unsync, Hsl, #Hinb_sl, Hwp_it⟩
  subst hargs_eq
  icases slice_shrHiPlace_pure H_T hsized γt q p_slice xs ws us $$ Hsl with
    ⟨%⟨_, _, hsp_pure⟩, Hsl⟩
  have husize_cnt : (IntType.usizeTy T).canRepresent (Int.ofNat xs.length) = true := hsp_pure.2.2.2.2
  have hlen_lt : xs.length < 2 ^ 64 := (usizeTy_canRepresent_iff_lt hptr8 xs.length).mp husize_cnt
  have hcomp_al := slice_computeAlign_eq H_T hsized p_slice xs.length hmeta_sl
  have hcomp_sz := slice_computeSize_eq H_T hsized p_slice xs.length hmeta_sl
  obtain ⟨p0, hp_eq⟩ : ∃ p0, arg_ptrs = [p0] := by
    rcases arg_ptrs with _ | ⟨p0, _ | ⟨p1, _⟩⟩ <;> simp at hlen1
    exact ⟨p0, rfl⟩
  subst hp_eq
  icases live_frame_ret_pts_unpack pc.env callee_fr ret_ptr usizeTy (Target.ptrSize T) ual hlay_u $$
      Hret_fr with ⟨%id_ret, %⟨_, hprov_ret, _, _⟩, Htok_ret, Hun_ret⟩
  icases live_frame_args_pts_cons pc.env callee_fr func.args a0 [] hargs p0 []
      (.Ptr p_slice.ptr, refShrSliceTy) [] $$ Hargs_fr with ⟨Harg0, _⟩
  icases live_frame_arg_pts_unpack pc.env callee_fr a0 p0 (.Ptr p_slice.ptr) refShrSliceTy refShrSliceTy
      ptrSz ptrAl (by rw [hfn]; exact hfa0) hlay_a $$ Harg0 with
    ⟨%id0, %⟨_, _, hprov0, _, _, _⟩, Htok0, Hp0⟩
  have hperm0 : List.Perm callee_fr.locals.entries [(⟨mkName xret⟩, ret_ptr), (⟨mkName xa0⟩, p0)] := by
    simpa [hret, hargs, hret_nm, ha0_nm] using hperm
  have hnb' : callee_fr.next_block = b0 := hnb.trans hstart
  have hfr_eq : callee_fr = { callee_fr with next_block := b0, next_stmt := 0 } := by
    rcases callee_fr with ⟨f, l, s, nb0, ns0, ex⟩; dsimp only at hnb' hns; subst hnb' hns; rfl
  rw [hfr_eq]
  have hbb0_fn : callee_fr.func.blocks.get b0 = some ⟨
      [.Validate (.Local a0) true,
       .Assign (.Local ret) (.UnOp .GetMetadata (.AddrOf (.Deref (.Load (.Local a0)) (.Slice tTy)) (.Raw .ElementCount)))] ++
      (if retagRet then [.Validate (.Local ret) false] else []), .Return, .Regular⟩ := by
    rw [hfn]; exact hbb0
  have hret_eq : ret_ptr = { addr := ret_ptr.addr, provenance := some (id_ret, ()) } := by
    cases ret_ptr; exact congrArg (ThinPointer.mk _) hprov_ret
  have hp0_eq : p0 = { addr := p0.addr, provenance := some (id0, ()) } := by
    cases p0; exact congrArg (ThinPointer.mk _) hprov0
  icases live_place_pts_extract_val_valid pc.env { ptr := p0.widen none, aligned := true } (.own 1)
      (.Ptr p_slice.ptr) refShrSliceTy $$ Hp0 with ⟨Hp0, #Hvv_a0⟩
  have hvv_unwrap : val_valid T pc.env (.Ptr p_slice.ptr) refShrSliceTy ⊢@{IProp GF}
      ⌜SpecInt.inBounds p_slice.ptr.thin_pointer.addr .Unsigned (Target.ptrSize T) = true⌝ := by
    unfold val_valid ptr_valid; iintro ⟨%h, _⟩; ipureintro; exact h
  ihave %haddr_slice := hvv_unwrap $$ Hvv_a0
  let fr0 : StackFrame (BasicMem T) := { callee_fr with next_block := b0, next_stmt := 0 }
  let fr1 : StackFrame (BasicMem T) := { callee_fr with next_block := b0, next_stmt := 1 }
  icases stackSlotTok_extract_info id_ret .Stack ret_ptr.addr (Target.ptrSize T) ual $$ Htok_ret with ⟨Htok_ret, #Hinfo_ret⟩
  icases stackSlotTok_extract_info id0 .Stack p0.addr ptrSz ptrAl $$ Htok0 with ⟨Htok0, #Hinfo0⟩
  ihave #Hlp0 := localPlace_of_perm (fr := fr0) (by rw [hfn, ← ha0_nm]; exact hfa0) hsorted hperm0 (by simp) hp0_eq $$ Hinfo0
  rw [show callers ++ [caller_fr, fr0] = (callers ++ [caller_fr]) ++ [fr0] by simp [List.append_assoc]]
  -- Step 1: Validate a0 true
  iapply (lcfg_mem_validate_local_ptr hwide γt γf TermPost tid _ (callers ++ [caller_fr]) fr0 up _
    xa0 true refShrSliceTy id0 p0.addr ptrSz ptrAl (.Ptr p_slice.ptr)
    iprop(live_place_inbounds T p_slice ⟨xs.length * elemSz.raw⟩ ∗
      (sliceHiTyRel H_T hsized).shrHiPlace γt q p_slice xs ws (.slice us))
    hbb0_fn rfl (by simp [ha0_nm, SpecList.indexAtM, assertM, Option.unwrapM]; rfl)
    (Thread.curFrame_append_singleton _ fr0 .Enabled up) hwf_a
    (iwp_checkValueDerefLang_sliceShr TermPost H_T hsized H_inbAcc tid γt q p_slice xs ws us hmeta_sl))
  inext; isplitr; · iexact Hlp0
  isplitl [Hp0]; · unfold stackPlace; rw [← hp0_eq]; iexact Hp0
  isplitl [Hsl]
  · isplitr; · iexact Hinb_sl
    iexact Hsl
  iintro Hp0 ⟨_, Hsl⟩
  -- Step 2: ret := GetMetadata (AddrOf (Deref (Load a0)))
  rw [show ({ fr0 with next_stmt := fr0.next_stmt + 1 } : StackFrame (BasicMem T)) = fr1 from rfl]
  let th1 : Thread (BasicMem T) := { stack := (callers ++ [caller_fr]) ++ [fr1], state := .Enabled, unwind_payloads := up }
  iapply (LCfgWP_stmt emptyHiInstCtx γt γf TermPost tid _ (callers ++ [caller_fr]) fr1 up _
    (.Assign (.Local ret) (.UnOp .GetMetadata (.AddrOf (.Deref (.Load (.Local a0)) (.Slice tTy)) (.Raw .ElementCount))))
    hbb0_fn rfl (by simp [SpecList.indexAtM, assertM, Option.unwrapM]; rfl))
  inext
  iapply (lstmt_assign_uninit_wp γt γf (threadWP pc.env TermPost) tid (F₁ := F) (F₂ := F) (F₃ := F))
  rw [hret_nm]
  ihave #Hlp_ret1 := localPlace_of_perm (fr := fr1) (by rw [hfn, ← hret_nm]; exact hfret) hsorted hperm0 (by simp) hret_eq $$ Hinfo_ret
  ihave Hpl_ret := lplace_local emptyHiInstCtx γt γf (threadWP pc.env TermPost) mrNoErr tid (E := ⊤) (F := F)
    th1 fr1 xret id_ret ret_ptr.addr usizeTy (Target.ptrSize T) ual
    (Thread.curFrame_append_singleton _ fr1 .Enabled up) $$ Hlp_ret1
  iapply (LPlaceWP_wand emptyHiInstCtx γt γf (threadWP pc.env TermPost) mrNoErr tid) $$
    [Hun_ret Hp0 Hsl Hwp_it Htok_ret Htok0 HdstU Hpool_unsync Hcont] Hpl_ret
  iintro %p_r %ty_r ⟨%hp_r, %hty_r⟩; subst p_r ty_r
  iapply (lval_getMetadata_wp γt γf (threadWP pc.env TermPost) tid (F₁ := F) (F₂ := F))
  iapply (lval_addrOf_raw_wp γt γf (threadWP pc.env TermPost) tid (F₁ := F) (F₂ := F))
  iapply (lplace_deref_safe_wp γt γf (threadWP pc.env TermPost) tid (F₁ := F) (F₂ := F))
  iapply (LValWP_fupd_r emptyHiInstCtx γt γf (threadWP pc.env TermPost) mrNoErr tid)
  rw [ha0_nm]
  ihave #Hlp0_1 := localPlace_of_perm (fr := fr1) (by rw [hfn, ← ha0_nm]; exact hfa0) hsorted hperm0 (by simp) hp0_eq $$ Hinfo0
  ihave Hlv0 := lval_load_local_live emptyHiInstCtx γt γf (threadWP pc.env TermPost) mrNoErr tid (F := F)
    th1 fr1 xa0 id0 p0.addr refShrSliceTy ptrSz ptrAl (.own 1) (.Ptr p_slice.ptr)
    iprop(live_place_inbounds T p_slice ⟨xs.length * elemSz.raw⟩ ∗
      (sliceHiTyRel H_T hsized).shrHiPlace γt q p_slice xs ws (.slice us))
    (Thread.curFrame_append_singleton _ fr1 .Enabled up) hwf_a
    (iwp_checkValueDerefLang_sliceShr TermPost H_T hsized H_inbAcc tid γt q p_slice xs ws us hmeta_sl) $$
    Hlp0_1 Hp0 [Hsl]
  · isplitr; · iexact Hinb_sl
    iexact Hsl
  iapply (LValWP_wand emptyHiInstCtx γt γf (threadWP pc.env TermPost) mrNoErr tid) $$
    [Hun_ret Hwp_it Htok_ret Htok0 HdstU Hpool_unsync Hcont] Hlv0
  iintro %mv0 %ty0 ⟨⟨%hmv0, %hty0⟩, Hp0, ⟨_, Hsl⟩⟩; subst mv0 ty0
  imod H_inbAcc γt q p_slice xs ws us $$ [Hsl] with ⟨%dq_al, Hpi, Hclose⟩
  · iframe Hsl Hinb_sl
  imodintro
  have htot_eq : (⟨xs.length * elemSz.raw⟩ : Size).bytes = elemSz.bytes * Int.ofNat xs.length := by
    simp only [Size.bytes, Int.ofNat_eq_natCast, Int.natCast_mul, Int.mul_comm]
  have hp_sl_eq : ({ ptr := p_slice.ptr, aligned := elemAl.isAligned p_slice.ptr.thin_pointer.addr } : MrPlace) = p_slice := by
    rcases p_slice with ⟨ptr_s, b_s⟩; dsimp only at hal_sl ⊢
    have hal_ok : elemAl.isAligned ptr_s.thin_pointer.addr = true := hsp_pure.2.2.1
    subst hal_sl; rw [hal_ok]
  iexists p_slice.ptr, (.Ref .Immutable slPointee), slPointee, elemAl, ⟨xs.length * elemSz.raw⟩,
    (.Slice elemSz elemAl), elemAl, dq_al
  isplitr
  · ipureintro; exact ⟨rfl, rfl, rfl, hcomp_al, hsp_pure.2.2.1, hcomp_sz, hslice_lay, hcomp_al⟩
  isplitl [Hpi]; · rw [htot_eq]; iexact Hpi
  iintro Hpi'
  rw [hp_sl_eq]
  isplitr
  · ipureintro
    refine ⟨by simp, haddr_slice, ?_⟩
    rw [hmeta_sl]; exact husize_cnt
  · iexists p_slice.ptr, (.Raw .ElementCount), (Int.ofNat xs.length)
    isplitr; · ipureintro; exact ⟨rfl, rfl, rfl, hmeta_sl, husize_cnt⟩
    isplitr; · ipureintro; exact ⟨rfl, hwide, hwf_u⟩
    have hvv_u : ⊢@{IProp GF} val_valid T pc.env (.Int (Int.ofNat xs.length)) usizeTy := by
      istart; unfold val_valid; ipureintro; exact husize_cnt
    isplitl [Hun_ret]; · unfold stackPlace; rw [← hret_eq]; iexact Hun_ret
    isplitr; · iapply hvv_u
    · iintro Hpret
      iexists (callers ++ [caller_fr]), fr1; isplitr; · ipureintro; exact ⟨rfl, rfl⟩
      iapply LCfgWP_fupd
      irevert Hpi'; rw [htot_eq]; iintro Hpi'
      imod Hclose $$ Hpi' with Hsl'
      imodintro
      -- Step 3: optional Validate ret false
      let fr2 : StackFrame (BasicMem T) := { callee_fr with next_block := b0, next_stmt := 2 }
      rw [show ({ fr1 with next_stmt := fr1.next_stmt + 1 } : StackFrame (BasicMem T)) = fr2 from rfl]
      ihave #Hlp_ret2 := localPlace_of_perm (fr := fr2) (by rw [hfn, ← hret_nm]; exact hfret) hsorted hperm0 (by simp) hret_eq $$ Hinfo_ret
      have hd_u : (emp : IProp GF) ⊢ WPi (embedLangStep tid (pc.env.checkValueDerefLang (.Int (Int.ofNat xs.length)) usizeTy).run) @>
          langH T (threadWP pc.env TermPost) mrNoErr; ⊤ {{ fun () => emp }} := by
        iintro _
        iapply (iwp_checkValueDerefLang_of_noSafePtrs (threadWP pc.env TermPost) mrNoErr tid (Ms := ⊤)
          pc.env (.Int (Int.ofNat xs.length)) usizeTy hno_u)
        unfold val_valid; ipureintro; exact husize_cnt
      let pre2 : List Statement :=
        [.Validate (.Local a0) true,
         .Assign (.Local ret) (.UnOp .GetMetadata (.AddrOf (.Deref (.Load (.Local a0)) (.Slice tTy)) (.Raw .ElementCount)))]
      iapply (lcfg_mem_opt_validate_local_ptr hwide γt γf TermPost tid _ (callers ++ [caller_fr]) fr2 up retagRet
        pre2 [] .Return .Regular xret usizeTy id_ret ret_ptr.addr (Target.ptrSize T) ual (.Int (Int.ofNat xs.length)) emp
        (by simpa [pre2, List.append_assoc, hret_nm] using hbb0_fn) rfl
        (Thread.curFrame_append_singleton _ fr2 .Enabled up) hwf_u hd_u)
      isplitr; · iexact Hlp_ret2
      isplitl [Hpret]; · unfold stackPlace; rw [← hret_eq]; iexact Hpret
      isplitr; · itrivial
      iintro Hpret _
      -- Step 4: slice_len_itree + Return
      obtain ⟨n, hn_toNat, hn_val, hn_it⟩ :=
        slice_len_itree_eq_pure (Eff := Eff) (rustLayoutOfHi H_T hsized) xs hlen_lt
      iapply LCfgWP_fupd
      irevert Hwp_it; rw [hn_it, wpWith_pure]; iintro Hwp_it
      imod Hwp_it with HΨ
      imodintro
      let fr3 : StackFrame (BasicMem T) := { callee_fr with next_block := b0, next_stmt := Int.ofNat 2 + (if retagRet then 1 else 0) }
      rw [show (callers ++ [caller_fr]) ++ [{ fr2 with next_stmt := Int.ofNat pre2.length + (if retagRet then 1 else 0) }] =
          callers ++ [caller_fr, fr3] by simp [fr2, fr3, pre2, List.append_assoc]]
      have hperm0' : List.Perm callee_fr.locals.entries ((⟨mkName xret⟩, ret_ptr) :: [(⟨mkName xa0⟩, p0)]) := hperm0
      iapply (lcfg_mem_return_live_perm hwide γt γf TermPost tid _ caller_fr fr3 callers up _ nb ub
        caller_ret_ptr ret_ptr usizeTy (.Int (Int.ofNat xs.length)) id_ret (Target.ptrSize T) ual
        [(⟨mkName xa0⟩, p0)] emp hbb0_fn (by cases retagRet <;> rfl) rfl hpop (by rw [hfn, hret]; exact hfret)
        hsorted (by rw [hfn, hret, hret_nm]; exact hperm0') hprov_ret hlay_u hwf_u hd_u)
      isplitr; · itrivial
      isplitl [Htok_ret]; · iexact Htok_ret
      isplitl [Hpret]; · unfold stackPlace; rw [← hret_eq]; iexact Hpret
      isplitl [Htok0 Hp0]
      · simp only [listSep]; isplitl [Htok0 Hp0]
        · iapply (live_local_slot_res_of_pts pc.env _ ⟨mkName xa0⟩ p0 id0 ptrSz ptrAl
            (.Ptr p_slice.ptr) refShrSliceTy (by rw [hfn, ← ha0_nm]; exact hfa0) hlay_a hprov0)
          iframe Htok0; unfold stackPlace; rw [← hp0_eq]; iexact Hp0
        · itrivial
      isplitl [HdstU]; · iexact HdstU
      iintro _ HpoolF Hcaller_pts
      iapply Hcont $$ %(.Int (Int.ofNat xs.length)) %_ [] [Hpool_unsync Hsl' HΨ] HpoolF Hcaller_pts
      · ipureintro; exact thread_jumpToBlock_append_singleton callers caller_fr .Enabled up nb
      · iexists n
        isplitr; · ipureintro; exact ⟨rfl, hn_toNat, hn_val⟩
        iframe Hpool_unsync Hsl' Hinb_sl HΨ

/-- `IsShrCopyInterp` corollary of `sliceLen_lfn_wp` discharging `SliceShrInboundsAcc` automatically. -/
theorem sliceLen_shrCopy_lfn_wp
    (hwide : Target.WidePtrWf T) (hptr8 : Target.ptrSize T = ⟨8⟩)
    (MSpecs : LLBCThreadId → MagicSpecs GF Eff)
    (TermPost : TerminationInfo → IProp GF)
    (H_T : HiTyRel T GF Eff pc) (hsized : H_T.semInterp.resolvedTy.pointee.layout.isSized = true)
    (hShrCopy : ∀ (γt : LLBCThreadId) (q : Qp) (p : MrPlace) (u : LLBCVal),
      H_T.semInterp.shrPlace γt q p u ⊢@{IProp GF}
        ∃ mv : MrValue,
          live_place_pts T pc.env p (.own q) mv H_T.semInterp.resolvedTy.ty ∗
          (live_place_pts T pc.env p (.own q) mv H_T.semInterp.resolvedTy.ty -∗
            H_T.semInterp.shrPlace γt q p u))
    (func metaFn : Function) (metaName : FnName) (ret a0 tmp c0 : LocalName)
    (b0 b1 b3 : BbName) (bu : Option BbName) (b3_stmts : List Statement)
    (xret xa0 xtmp : Nat)
    (hret_nm : ret = ⟨mkName xret⟩) (ha0_nm : a0 = ⟨mkName xa0⟩) (htmp_nm : tmp = ⟨mkName xtmp⟩)
    (hdist : tmp ≠ ret ∧ tmp ≠ a0)
    (hwf : func.Wf T pc.env.prog) (hargs : func.args = [a0]) (hret : func.ret = ret) (hstart : func.start = b0)
    (hfret : func.locals.get ret = some (.Int (IntType.usizeTy T)))
    (hfa0 : func.locals.get a0 = some (.Ptr (.Ref .Immutable (sliceHiTyRel H_T hsized).semInterp.resolvedTy.pointee)))
    (hftmp : func.locals.get tmp = some (.Ptr (.Raw .ElementCount)))
    (hbb0 : func.blocks.get b0 = some ⟨
      [.Validate (.Local a0) true,
       .StorageLive tmp,
       .Assign (.Local tmp) (.AddrOf (.Deref (.Load (.Local a0)) (.Slice H_T.semInterp.resolvedTy.ty)) (.Raw .ElementCount))],
      .Call (.Constant (.FnPointer metaName) (.Ptr .FnPtr)) func.calling_convention [.InPlace (.Local tmp)] (.Local ret) (some b3) bu, .Regular⟩)
    (hbb3 : func.blocks.get b3 = some ⟨b3_stmts, .Goto b1, .Regular⟩)
    (hb3 : b3_stmts = [] ∨ b3_stmts = [.Validate (.Local ret) false])
    (hbb1 : func.blocks.get b1 = some ⟨[.StorageDead tmp], .Return, .Regular⟩)
    (metaPtr : ThinPointer (BasicProvenance Unit))
    (hMPtr : pc.env.fn_ptrs.get metaName = some metaPtr)
    (hMFrom : (pc.env.fnFromPtr (.Ptr (metaPtr.widen none))).run = .ret (.ok metaFn))
    (hMWf : Function.Wf T metaFn pc.env.prog) (hMLoc : metaFn.localsValidSize T = true)
    (hMConv : func.calling_convention = metaFn.calling_convention)
    (hMRet : metaFn.locals.get metaFn.ret = some (.Int (IntType.usizeTy T)))
    (hMArgs : metaFn.args = [c0]) (hMA0 : metaFn.locals.get c0 = some (.Ptr (.Raw .ElementCount)))
    (q : Qp) (p_slice : MrPlace) (xs : List H_T.HiTy) (ws : List H_T.ShrWit) (us : List LLBCVal)
    (Ψ : Usize64 → IProp GF) :
    lfn_spec pc TermPost metaFn (ptrMetadataLFnSpec (T := T) p_slice.ptr.thin_pointer (Int.ofNat xs.length) (.Raw .ElementCount))
      ⊢@{IProp GF}
      lfn_wp pc TermPost func (sliceLenLFnSpec MSpecs TermPost H_T hsized q p_slice xs ws us Ψ) :=
  sliceLen_lfn_wp hwide hptr8 MSpecs TermPost H_T hsized (sliceShrInboundsAcc_of_shrCopy H_T hsized hShrCopy)
    func metaFn metaName ret a0 tmp c0 b0 b1 b3 bu b3_stmts xret xa0 xtmp hret_nm ha0_nm htmp_nm
    hdist hwf hargs hret hstart hfret hfa0 hftmp hbb0 hbb3 hb3 hbb1 metaPtr hMPtr hMFrom hMWf hMLoc
    hMConv hMRet hMArgs hMA0 q p_slice xs ws us Ψ

/-- `IsShrCopyInterp` corollary of `sliceLen_direct_lfn_wp`. -/
theorem sliceLen_direct_shrCopy_lfn_wp
    (hwide : Target.WidePtrWf T) (hptr8 : Target.ptrSize T = ⟨8⟩)
    (MSpecs : LLBCThreadId → MagicSpecs GF Eff)
    (TermPost : TerminationInfo → IProp GF)
    (H_T : HiTyRel T GF Eff pc) (hsized : H_T.semInterp.resolvedTy.pointee.layout.isSized = true)
    (hShrCopy : ∀ (γt : LLBCThreadId) (q : Qp) (p : MrPlace) (u : LLBCVal),
      H_T.semInterp.shrPlace γt q p u ⊢@{IProp GF}
        ∃ mv : MrValue,
          live_place_pts T pc.env p (.own q) mv H_T.semInterp.resolvedTy.ty ∗
          (live_place_pts T pc.env p (.own q) mv H_T.semInterp.resolvedTy.ty -∗
            H_T.semInterp.shrPlace γt q p u))
    (func : Function) (ret a0 : LocalName) (b0 : BbName)
    (xret xa0 : Nat) (retagRet : Bool)
    (hret_nm : ret = ⟨mkName xret⟩) (ha0_nm : a0 = ⟨mkName xa0⟩)
    (hwf : func.Wf T pc.env.prog) (hargs : func.args = [a0]) (hret : func.ret = ret) (hstart : func.start = b0)
    (hfret : func.locals.get ret = some (.Int (IntType.usizeTy T)))
    (hfa0 : func.locals.get a0 = some (.Ptr (.Ref .Immutable (sliceHiTyRel H_T hsized).semInterp.resolvedTy.pointee)))
    (hbb0 : func.blocks.get b0 = some ⟨
      [.Validate (.Local a0) true,
       .Assign (.Local ret) (.UnOp .GetMetadata (.AddrOf (.Deref (.Load (.Local a0)) (.Slice H_T.semInterp.resolvedTy.ty)) (.Raw .ElementCount)))] ++
      (if retagRet then [.Validate (.Local ret) false] else []), .Return, .Regular⟩)
    (q : Qp) (p_slice : MrPlace) (xs : List H_T.HiTy) (ws : List H_T.ShrWit) (us : List LLBCVal)
    (Ψ : Usize64 → IProp GF) :
    ⊢@{IProp GF}
      lfn_wp pc TermPost func (sliceLenLFnSpec MSpecs TermPost H_T hsized q p_slice xs ws us Ψ) :=
  sliceLen_direct_lfn_wp hwide hptr8 MSpecs TermPost H_T hsized (sliceShrInboundsAcc_of_shrCopy H_T hsized hShrCopy)
    func ret a0 b0 xret xa0 retagRet hret_nm ha0_nm hwf hargs hret hstart hfret hfa0 hbb0 q p_slice xs ws us Ψ

end SliceLenWP

/-! ## Section 3: `<[T]>::index` & `<[T]>::index_mut` `lfn_wp` Proofs -/

section SliceIndexWP

variable {T : Type} [Target T] {hlc : HasLC} {GF : BundledGFunctors}
  [InvGS_gen hlc GF] [BasicMemGS T GF] [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF]
  [LLBCBaseGS GF] {Eff : _root_.ITree.Effect.{0}} {pc : ProgCtx T}

private theorem slice_index_cond_lval
    (TermPost : TerminationInfo → IProp GF)
    (γt : LLBCThreadId) (γf : GName) (F : CoPset) (tid : ThreadId)
    (th : Thread (BasicMem T)) (fr : StackFrame (BasicMem T))
    (xa0 xa1 : Nat) (id0 id1 : AllocId) (ba0 ba1 : Address)
    (slPointee : PointeeInfo) (mutbl : Mutability) (ual : Align)
    (p_slice : MrPlace) (len : Nat) (idx : Usize64) (D : IProp GF)
    (hcur : th.curFrame = .ret fr)
    (hwf_a0 : (Ty.Ptr (.Ref mutbl slPointee)).Wf T pc.env.prog)
    (hwf_u : (Ty.Int (IntType.usizeTy T)).Wf T pc.env.prog)
    (hno_u : (Ty.Int (IntType.usizeTy T)).hasNoSafePtrs = true)
    (hmk : (PtrType.Ref mutbl slPointee).metaKind = .ElementCount)
    (hmeta : p_slice.ptr.metadata = some (.ElementCount (Int.ofNat len)))
    (husize : (IntType.usizeTy T).canRepresent (Int.ofNat len) = true)
    (hd : D ⊢ WPi (embedLangStep tid (pc.env.checkValueDerefLang (.Ptr p_slice.ptr)
        (.Ptr (.Ref mutbl slPointee))).run) @> langH T (threadWP pc.env TermPost) mrNoErr; ⊤ {{ fun () => D }}) :
    let refSliceTy := Ty.Ptr (.Ref mutbl slPointee)
    let usizeTy := Ty.Int (IntType.usizeTy T)
    localPlace T fr xa0 id0 ba0 refSliceTy ((Target.ptrSize T).mulNat 2) (Target.ptrAlign T) -∗
    localPlace T fr xa1 id1 ba1 usizeTy (Target.ptrSize T) ual -∗
    live_place_pts T pc.env (stackPlace id0 ba0) (.own 1) (.Ptr p_slice.ptr) refSliceTy -∗
    live_place_pts T pc.env (stackPlace id1 ba1) (.own 1) (.Int idx.val) usizeTy -∗
    D -∗
    LValWP (emptyHiInstCtx (T := T) (GF := GF) (pc := pc)) γt γf
      (threadWP pc.env TermPost) mrNoErr tid ⊤ F F th
      (.UnOp (.Cast (.Transmute (.Int ⟨.Unsigned, Size.fromBytesConst 1⟩)))
        (.BinOp (.Rel .Lt) (.Load (.Local ⟨mkName xa1⟩))
          (.UnOp .GetMetadata (.Load (.Local ⟨mkName xa0⟩)))))
      (fun val _ =>
        iprop(⌜val = .Int (if decide (idx.toNat < len) then 1 else 0)⌝ ∗
          live_place_pts T pc.env (stackPlace id0 ba0) (.own 1) (.Ptr p_slice.ptr) refSliceTy ∗
          live_place_pts T pc.env (stackPlace id1 ba1) (.own 1) (.Int idx.val) usizeTy ∗ D)) := by
  intro refSliceTy usizeTy
  iintro #Hlp0 #Hlp1 Hp0 Hp1 HD
  iapply (lval_cast_transmute_bool_to_u8_wp γt γf (threadWP pc.env TermPost) tid (F₁ := F) (F₂ := F))
  iapply (lval_binOp_rel_int_wp γt γf (threadWP pc.env TermPost) tid (F₁ := F) (F₂ := F) (F₃ := F))
  ihave Hld1 := lval_load_local_noSafePtrs_live emptyHiInstCtx γt γf (threadWP pc.env TermPost) mrNoErr tid (F := F)
    th fr xa1 id1 ba1 usizeTy (Target.ptrSize T) ual (.own 1) (.Int idx.val) hcur hwf_u hno_u $$ Hlp1 Hp1
  iapply (LValWP_wand emptyHiInstCtx γt γf (threadWP pc.env TermPost) mrNoErr tid) $$ [Hp0 HD] Hld1
  iintro %v1 %ty1 ⟨⟨%hv1, %hty1⟩, Hp1⟩; subst v1 ty1
  iapply (lval_getMetadata_wp γt γf (threadWP pc.env TermPost) tid (F₁ := F) (F₂ := F))
  ihave Hld0 := lval_load_local_live emptyHiInstCtx γt γf (threadWP pc.env TermPost) mrNoErr tid (F := F)
    th fr xa0 id0 ba0 refSliceTy ((Target.ptrSize T).mulNat 2) (Target.ptrAlign T) (.own 1)
    (.Ptr p_slice.ptr) D hcur hwf_a0 hd $$ Hlp0 Hp0 HD
  iapply (LValWP_wand emptyHiInstCtx γt γf (threadWP pc.env TermPost) mrNoErr tid) $$ [Hp1] Hld0
  iintro %v0 %ty0 ⟨⟨%hv0, %hty0⟩, Hp0, HD⟩; subst v0 ty0
  iexists p_slice.ptr, (.Ref mutbl slPointee), (Int.ofNat len)
  isplitr; · ipureintro; exact ⟨rfl, rfl, hmk, hmeta, husize⟩
  iexists (IntType.usizeTy T), idx.val, (Int.ofNat len)
  isplitr; · ipureintro; exact ⟨rfl, rfl, rfl⟩
  have heval : ∀ b : Bool, (if decide (idx.toNat < len) then (1 : Int) else 0) =
      (if decide (idx.toNat < len) then 1 else 0) := fun _ => rfl
  by_cases hlt : idx.toNat < len
  · have hcmp : compare idx.val (Int.ofNat len) = .lt := by
      rw [usize64_val_eq_toNat]; exact Int.compare_eq_lt.mpr (Int.ofNat_lt.mpr hlt)
    rw [hcmp]
    iexists true; isplitr; · ipureintro; exact ⟨rfl, rfl⟩
    simp only [hlt, _root_.decide_true, ↓reduceIte]; iframe Hp0 Hp1 HD
  · have hcmp_ne : compare idx.val (Int.ofNat len) ≠ .lt := by
      rw [usize64_val_eq_toNat]; intro h
      have h' := Int.compare_eq_lt.mp h; simp only [Int.ofNat_eq_natCast] at h'; omega
    cases hco : compare idx.val (Int.ofNat len) with
    | lt => exact absurd hco hcmp_ne
    | eq =>
      iexists false; isplitr; · ipureintro; exact ⟨rfl, rfl⟩
      simp only [hlt, _root_.decide_false]; iframe Hp0 Hp1 HD
    | gt =>
      iexists false; isplitr; · ipureintro; exact ⟨rfl, rfl⟩
      simp only [hlt, _root_.decide_false]; iframe Hp0 Hp1 HD

private theorem slice_oob_abort_lcfg
    (TermPost : TerminationInfo → IProp GF)
    (γt : LLBCThreadId) (γf : GName) (F : CoPset) (tid : ThreadId)
    (callers : SpecList (StackFrame (BasicMem T)))
    (fr : StackFrame (BasicMem T))
    (up : SpecList (ThinPointer (BasicProvenance Unit)))
    (xret : Nat) (id_ret : AllocId) (ret_ptr : ThinPointer (BasicProvenance Unit))
    (retTy : Ty) (retSz : Size) (retAl : Align) (blk : BasicBlock)
    (hcur : ({ stack := callers ++ [fr], state := .Enabled, unwind_payloads := up } :
      Thread (BasicMem T)).curFrame = .ret fr)
    (hbb : fr.func.blocks.get fr.next_block = some blk)
    (heq : (fr.next_stmt == blk.statements.len) = true)
    (hterm : blk.terminator = .Intrinsic .Abort [] (.Local ⟨mkName xret⟩) none) :
    localPlace T fr xret id_ret ret_ptr.addr retTy retSz retAl -∗
    TermPost .Abort -∗
    LCfgWP (emptyHiInstCtx (T := T) (GF := GF) (pc := pc)) γt γf TermPost tid F (fun _ _ => iprop(False))
      { stack := callers ++ [fr], state := .Enabled, unwind_payloads := up } := by
  iintro #Hlp Habort
  iapply (LCfgWP_abort emptyHiInstCtx γt γf TermPost tid _ callers fr up blk [] (.Local ⟨mkName xret⟩) none hbb heq hterm)
  inext
  ihave Hpl := lplace_local emptyHiInstCtx γt γf (threadWP pc.env TermPost) mrNoErr tid (E := ⊤) (F := F)
    { stack := callers ++ [fr], state := .Enabled, unwind_payloads := up } fr xret id_ret ret_ptr.addr retTy retSz retAl hcur $$ Hlp
  iapply (LPlaceWP_wand emptyHiInstCtx γt γf (threadWP pc.env TermPost) mrNoErr tid) $$ [Habort] Hpl
  iintro %_ %_ _
  iapply (LValTypedListWP_nil_post emptyHiInstCtx γt γf (threadWP pc.env TermPost) mrNoErr tid)
  iexact Habort

private theorem sliceIndexShr_ok_lcfg
    (hwide : Target.WidePtrWf T)
    (MSpecs : LLBCThreadId → MagicSpecs GF Eff)
    (TermPost : TerminationInfo → IProp GF)
    (H_T : HiTyRel T GF Eff pc) (hsized : H_T.semInterp.resolvedTy.pointee.layout.isSized = true)
    (H_inbAcc : SliceShrInboundsAcc H_T hsized ⊤)
    (hinh : H_T.semInterp.resolvedTy.pointee.inhabited = true)
    (γt : LLBCThreadId) (γf : GName) (F : CoPset) (tid : ThreadId)
    (callers : SpecList (StackFrame (BasicMem T)))
    (caller_fr callee_fr : StackFrame (BasicMem T))
    (nb : BbName) (ub : Option BbName)
    (caller_ret_ptr ret_ptr p0 p1 : ThinPointer (BasicProvenance Unit))
    (up : SpecList (ThinPointer (BasicProvenance Unit)))
    (func : Function) (ret a0 a1 : LocalName) (b_ok : BbName)
    (xret xa0 xa1 : Nat) (retagRet : Bool)
    (id_ret id0 id1 : AllocId) (ual : Align)
    (q : Qp) (p_slice : MrPlace)
    (xs : List H_T.HiTy) (ws : List H_T.ShrWit) (us : List LLBCVal)
    (idx : Usize64) (Ψ : H_T.HiTy → IProp GF) (hlt : idx.toNat < xs.length)
    (hret_nm : ret = ⟨mkName xret⟩) (ha0_nm : a0 = ⟨mkName xa0⟩) (ha1_nm : a1 = ⟨mkName xa1⟩)
    (hret : func.ret = ret)
    (hfret : func.locals.get ret = some (.Ptr (.Ref .Immutable H_T.semInterp.resolvedTy.pointee)))
    (hfa0 : func.locals.get a0 = some (.Ptr (.Ref .Immutable (sliceHiTyRel H_T hsized).semInterp.resolvedTy.pointee)))
    (hfa1 : func.locals.get a1 = some (.Int (IntType.usizeTy T)))
    (hfn : callee_fr.func = func)
    (hpop : callee_fr.stack_pop_action = .BackToCaller (some nb) ub caller_ret_ptr)
    (hbb_ok : func.blocks.get b_ok = some ⟨
      [.Assign (.Local ret) (.AddrOf (.Index (.Deref (.Load (.Local a0)) (.Slice H_T.semInterp.resolvedTy.ty)) (.Load (.Local a1))) (.Ref .Immutable H_T.semInterp.resolvedTy.pointee))] ++
      (if retagRet then [.Validate (.Local ret) false] else []), .Return, .Regular⟩)
    (hmeta_sl : p_slice.ptr.metadata = some (.ElementCount (Int.ofNat xs.length)))
    (hal_sl : p_slice.aligned = true)
    (hb_sl : SliceAddrBounds T p_slice (sliceElemSz H_T hsized) xs.length)
    (hsp_pure : SlicePlacePure T p_slice (sliceElemAl H_T hsized) xs.length)
    (hret_eq : ret_ptr = { addr := ret_ptr.addr, provenance := some (id_ret, ()) })
    (hp0_eq : p0 = { addr := p0.addr, provenance := some (id0, ()) })
    (hp1_eq : p1 = { addr := p1.addr, provenance := some (id1, ()) })
    (hprov_ret : ret_ptr.provenance = some (id_ret, ()))
    (hprov0 : p0.provenance = some (id0, ()))
    (hprov1 : p1.provenance = some (id1, ()))
    (hsorted : LLBC.IrisExt.specMapSorted callee_fr.locals)
    (hperm0 : List.Perm callee_fr.locals.entries [(⟨mkName xret⟩, ret_ptr), (⟨mkName xa0⟩, p0), (⟨mkName xa1⟩, p1)])
    (hlay_u : (Ty.Int (IntType.usizeTy T)).layout? T = some (.Sized (Target.ptrSize T) ual))
    (hwf : func.Wf T pc.env.prog) :
    let pointee := H_T.semInterp.resolvedTy.pointee
    let slPointee := (sliceHiTyRel H_T hsized).semInterp.resolvedTy.pointee
    let refElTy := Ty.Ptr (.Ref .Immutable pointee)
    let refSlTy := Ty.Ptr (.Ref .Immutable slPointee)
    let usizeTy := Ty.Int (IntType.usizeTy T)
    let elemSz := sliceElemSz H_T hsized
    let fr_ok : StackFrame (BasicMem T) := { callee_fr with next_block := b_ok, next_stmt := 0 }
    stackSlotTok T id_ret .Stack ret_ptr.addr (Target.ptrSize T) (Target.ptrAlign T) -∗
    live_place_pts_uninit T pc.env (stackPlace id_ret ret_ptr.addr) (.own 1) refElTy -∗
    stackSlotTok T id0 .Stack p0.addr ((Target.ptrSize T).mulNat 2) (Target.ptrAlign T) -∗
    live_place_pts T pc.env (stackPlace id0 p0.addr) (.own 1) (.Ptr p_slice.ptr) refSlTy -∗
    stackSlotTok T id1 .Stack p1.addr (Target.ptrSize T) ual -∗
    live_place_pts T pc.env (stackPlace id1 p1.addr) (.own 1) (.Int idx.val) usizeTy -∗
    (sliceHiTyRel H_T hsized).shrHiPlace γt q p_slice xs ws (.slice us) -∗
    live_place_inbounds T p_slice ⟨xs.length * elemSz.raw⟩ -∗
    wpWith (MSpecs γt) ⊤ TermPost (slice_index_shr_itree xs idx) Ψ -∗
    live_place_pts_uninit T pc.env { ptr := caller_ret_ptr.widen none, aligned := true } (.own 1) refElTy -∗
    NaPool γt (↑unsyncN) -∗
    (∀ ret_val caller_th',
      ⌜({ stack := callers ++ [caller_fr], state := .Enabled, unwind_payloads := up } :
        Thread (BasicMem T)).jumpToBlock nb = .ret caller_th'⌝ -∗
      (sliceIndexShrLFnSpec MSpecs TermPost H_T hsized q p_slice xs ws us idx Ψ).Post γt ret_val -∗
      NaPool γt F -∗
      live_place_pts T pc.env { ptr := caller_ret_ptr.widen none, aligned := true } (.own 1) ret_val refElTy -∗
      threadWP pc.env TermPost tid caller_th') -∗
    LCfgWP (emptyHiInstCtx (T := T) (GF := GF) (pc := pc)) γt γf TermPost tid F (fun _ _ => iprop(False))
      { stack := (callers ++ [caller_fr]) ++ [fr_ok], state := .Enabled, unwind_payloads := up } := by
  intro pointee slPointee refElTy refSlTy usizeTy elemSz fr_ok
  let tTy := H_T.semInterp.resolvedTy.ty
  let elemAl := sliceElemAl H_T hsized
  let ptrSz := (Target.ptrSize T).mulNat 2
  let ptrAl := Target.ptrAlign T
  let p_elem := sliceElemPlace p_slice elemSz idx.toNat
  have helay : tTy.layout? T = some (.Sized elemSz elemAl) := sliceElem_layout H_T hsized
  have hpt_lay : pointee.layout = .Sized elemSz elemAl := by
    have heq := H_T.semInterp.tyWf.layout_eq; change tTy.layout? T = some pointee.layout at heq
    rw [helay] at heq; injection heq with h; exact h.symm
  have hslice_lay : (Ty.Slice tTy).layout T = .ret (.Slice elemSz elemAl) :=
    Ty.layout_eq_ret_of_layout? T (.Slice tTy) (.Slice elemSz elemAl)
      (sliceHiTyRel H_T hsized).semInterp.tyWf.layout_eq
  have hel_lay_ret : tTy.layout T = .ret (.Sized elemSz elemAl) := Ty.layout_eq_ret_of_layout? T tTy _ helay
  have hwf_ret : refElTy.Wf T pc.env.prog := (Function.wf_locals_get hwf hfret).1
  have hwf_a0 : refSlTy.Wf T pc.env.prog := (Function.wf_locals_get hwf hfa0).1
  have hlay_ret : refElTy.layout? T = some (.Sized (Target.ptrSize T) (Target.ptrAlign T)) := by
    change (Ty.Ptr (.Ref .Immutable pointee)).layout? T = _
    simp only [Ty.layout?, PtrType.metaKind, hpt_lay, LayoutStrategy.metaKind]; rfl
  have hcomp_al := slice_computeAlign_eq H_T hsized p_slice xs.length hmeta_sl
  have hcomp_sz := slice_computeSize_eq H_T hsized p_slice xs.length hmeta_sl
  have hwf_u : usizeTy.Wf T pc.env.prog := (Function.wf_locals_get hwf hfa1).1
  have hno_u : usizeTy.hasNoSafePtrs = true := by simp [usizeTy, Ty.hasNoSafePtrs]
  have hdvd : elemSz.bytes % elemAl.bytes = 0 :=
    Ty.wf_layout_sized_aligned T pc.env.prog tTy elemSz elemAl H_T.semInterp.tyWf.ty_wf helay
  have hel_at := hb_sl.elem_at hlt
  have hal_el : elemAl.isAligned p_elem.ptr.thin_pointer.addr = true := by
    simpa [p_elem, sliceElemPlace_addr, Size.bytes, Int.ofNat_eq_natCast] using
      array_elem_aligned_step hsp_pure.2.2.1 hdvd idx.toNat
  iintro Htok_ret Hun_ret Htok0 Hp0 Htok1 Hp1 Hsl #Hinb_sl Hwp_it HdstU Hpool_unsync Hcont
  icases slice_shrHiPlace_pure H_T hsized γt q p_slice xs ws us $$ Hsl with ⟨%⟨_, _, _⟩, Hsl⟩
  icases stackSlotTok_extract_info id_ret .Stack ret_ptr.addr (Target.ptrSize T) (Target.ptrAlign T) $$ Htok_ret with ⟨Htok_ret, #Hinfo_ret⟩
  icases stackSlotTok_extract_info id0 .Stack p0.addr ptrSz ptrAl $$ Htok0 with ⟨Htok0, #Hinfo0⟩
  icases stackSlotTok_extract_info id1 .Stack p1.addr (Target.ptrSize T) ual $$ Htok1 with ⟨Htok1, #Hinfo1⟩
  have hbb_ok_fn : fr_ok.func.blocks.get fr_ok.next_block = some ⟨
      [.Assign (.Local ret) (.AddrOf (.Index (.Deref (.Load (.Local a0)) (.Slice tTy)) (.Load (.Local a1))) (.Ref .Immutable pointee))] ++
      (if retagRet then [.Validate (.Local ret) false] else []), .Return, .Regular⟩ := by
    rw [hfn]; exact hbb_ok
  -- Step 1: ret := &(*a0)[a1]
  let th_ok : Thread (BasicMem T) := { stack := (callers ++ [caller_fr]) ++ [fr_ok], state := .Enabled, unwind_payloads := up }
  iapply (LCfgWP_stmt emptyHiInstCtx γt γf TermPost tid _ (callers ++ [caller_fr]) fr_ok up _
    (.Assign (.Local ret) (.AddrOf (.Index (.Deref (.Load (.Local a0)) (.Slice tTy)) (.Load (.Local a1))) (.Ref .Immutable pointee)))
    hbb_ok_fn rfl (by simp [SpecList.indexAtM, assertM, Option.unwrapM]; rfl))
  inext
  iapply (lstmt_assign_uninit_wp γt γf (threadWP pc.env TermPost) tid (F₁ := F) (F₂ := F) (F₃ := F))
  rw [hret_nm]
  ihave #Hlp_ret := localPlace_of_perm (fr := fr_ok) (by rw [hfn, ← hret_nm]; exact hfret) hsorted hperm0 (by simp) hret_eq $$ Hinfo_ret
  ihave Hpl_ret := lplace_local emptyHiInstCtx γt γf (threadWP pc.env TermPost) mrNoErr tid (E := ⊤) (F := F)
    th_ok fr_ok xret id_ret ret_ptr.addr refElTy (Target.ptrSize T) (Target.ptrAlign T)
    (Thread.curFrame_append_singleton _ fr_ok .Enabled up) $$ Hlp_ret
  iapply (LPlaceWP_wand emptyHiInstCtx γt γf (threadWP pc.env TermPost) mrNoErr tid) $$
    [Hun_ret Hp0 Hp1 Hsl Hwp_it Htok_ret Htok0 Htok1 HdstU Hpool_unsync Hcont] Hpl_ret
  iintro %p_r %ty_r ⟨%hp_r, %hty_r⟩; subst p_r ty_r
  iapply (LValWP_fupd_r emptyHiInstCtx γt γf (threadWP pc.env TermPost) mrNoErr tid)
  iapply (lval_addrOf_safe_wp γt γf (threadWP pc.env TermPost) tid (F₁ := F) (F₂ := F) (pointee := pointee) (hsafe := rfl))
  iapply (LPlaceWP_fupd_l emptyHiInstCtx γt γf (threadWP pc.env TermPost) mrNoErr tid)
  imod H_inbAcc γt q p_slice xs ws us $$ [Hsl] with ⟨%dq_al, Hpi, Hclose⟩
  · iframe Hsl Hinb_sl
  imodintro
  have htot_eq : (⟨xs.length * elemSz.raw⟩ : Size).bytes = elemSz.bytes * Int.ofNat xs.length := by
    simp only [Size.bytes, Int.ofNat_eq_natCast, Int.natCast_mul, Int.mul_comm]
  have hd_pi : ptr_inbounds_alive T p_slice.ptr.thin_pointer (elemSz.bytes * Int.ofNat xs.length) dq_al ⊢
      WPi (embedLangStep tid (pc.env.checkValueDerefLang (.Ptr p_slice.ptr) refSlTy).run) @>
        langH T (threadWP pc.env TermPost) mrNoErr; ⊤
        {{ fun () => ptr_inbounds_alive T p_slice.ptr.thin_pointer (elemSz.bytes * Int.ofNat xs.length) dq_al }} := by
    rw [← htot_eq]
    exact iwp_checkValueDerefLang_ptr (threadWP pc.env TermPost) mrNoErr tid (Ms := ⊤)
      pc.env p_slice.ptr (.Ref .Immutable slPointee)
      (ptr_inbounds_alive T p_slice.ptr.thin_pointer (Size.mk (xs.length * elemSz.raw)).bytes dq_al)
      (fun () => ptr_inbounds_alive T p_slice.ptr.thin_pointer (Size.mk (xs.length * elemSz.raw)).bytes dq_al)
      (iwp_checkPtrDerefLang_inbounds_alive (threadWP pc.env TermPost) mrNoErr tid
        pc.env p_slice.ptr (.Ref .Immutable slPointee) slPointee ⟨xs.length * elemSz.raw⟩ dq_al rfl hcomp_sz)
  have hp_sl_eq : ({ ptr := p_slice.ptr, aligned := elemAl.isAligned p_slice.ptr.thin_pointer.addr } : MrPlace) = p_slice := by
    rcases p_slice with ⟨ptr_s, b_s⟩; dsimp only at hal_sl ⊢
    have hal_ok : elemAl.isAligned ptr_s.thin_pointer.addr = true := hsp_pure.2.2.1
    subst hal_sl; rw [hal_ok]
  iapply (lplace_index_slice_elem_wp γt γf (threadWP pc.env TermPost) tid (F₁ := F) (F₂ := F) (F₃ := F))
  iapply (lplace_deref_safe_wp γt γf (threadWP pc.env TermPost) tid (F₁ := F) (F₂ := F))
  rw [ha0_nm, ha1_nm]
  ihave #Hlp0 := localPlace_of_perm (fr := fr_ok) (by rw [hfn, ← ha0_nm]; exact hfa0) hsorted hperm0 (by simp) hp0_eq $$ Hinfo0
  ihave Hlv0 := lval_load_local_live emptyHiInstCtx γt γf (threadWP pc.env TermPost) mrNoErr tid (F := F)
    th_ok fr_ok xa0 id0 p0.addr refSlTy ptrSz ptrAl (.own 1) (.Ptr p_slice.ptr)
    (ptr_inbounds_alive T p_slice.ptr.thin_pointer (elemSz.bytes * Int.ofNat xs.length) dq_al)
    (Thread.curFrame_append_singleton _ fr_ok .Enabled up) hwf_a0 hd_pi $$ Hlp0 Hp0 Hpi
  iapply (LValWP_wand emptyHiInstCtx γt γf (threadWP pc.env TermPost) mrNoErr tid) $$
    [Hun_ret Hp1 Hclose Hwp_it Htok_ret Htok0 Htok1 HdstU Hpool_unsync Hcont] Hlv0
  iintro %mv0 %ty0 ⟨⟨%hmv0, %hty0⟩, Hp0, Hpi⟩; subst mv0 ty0
  iexists p_slice.ptr, (.Ref .Immutable slPointee), slPointee, elemAl, ⟨xs.length * elemSz.raw⟩,
    (.Slice elemSz elemAl), elemAl, dq_al
  isplitr; · ipureintro; exact ⟨rfl, rfl, rfl, hcomp_al, hsp_pure.2.2.1, hcomp_sz, hslice_lay, hcomp_al⟩
  isplitl [Hpi]; · rw [htot_eq]; iexact Hpi
  iintro Hpi'; rw [hp_sl_eq]
  ihave #Hlp1 := localPlace_of_perm (fr := fr_ok) (by rw [hfn, ← ha1_nm]; exact hfa1) hsorted hperm0 (by simp) hp1_eq $$ Hinfo1
  ihave Hlv1 := lval_load_local_noSafePtrs_live emptyHiInstCtx γt γf (threadWP pc.env TermPost) mrNoErr tid (F := F)
    th_ok fr_ok xa1 id1 p1.addr usizeTy (Target.ptrSize T) ual (.own 1) (.Int idx.val)
    (Thread.curFrame_append_singleton _ fr_ok .Enabled up) hwf_u hno_u $$ Hlp1 Hp1
  iapply (LValWP_wand emptyHiInstCtx γt γf (threadWP pc.env TermPost) mrNoErr tid) $$
    [Hun_ret Hp0 Hpi' Hclose Hwp_it Htok_ret Htok0 Htok1 HdstU Hpool_unsync Hcont] Hlv1
  iintro %mv1 %ty1 ⟨⟨%hmv1, %hty1⟩, Hp1⟩; subst mv1 ty1
  have hm_nn : 0 ≤ elemSz.bytes * Int.ofNat idx.toNat :=
    Int.mul_nonneg (Int.natCast_nonneg _) (Int.natCast_nonneg _)
  have hm_le : elemSz.bytes * Int.ofNat idx.toNat ≤ elemSz.bytes * Int.ofNat xs.length :=
    Int.mul_le_mul_of_nonneg_left (Int.ofNat_le.mpr (Nat.le_of_lt hlt)) (Int.natCast_nonneg _)
  irevert Hpi'; rw [htot_eq]; iintro Hpi'
  icases (ptr_inbounds_alive_shrink p_slice.ptr.thin_pointer (elemSz.bytes * Int.ofNat idx.toNat)
      (elemSz.bytes * Int.ofNat xs.length) dq_al hm_nn hm_le) $$ Hpi' with
    ⟨Hpi_sub, Hrestore_sub⟩
  iexists tTy, (Int.ofNat xs.length), idx.toNat, elemSz, elemAl, dq_al
  isplitr
  · ipureintro
    exact ⟨rfl, hmeta_sl, congrArg Value.Int (usize64_val_eq_toNat idx),
      Int.ofNat_lt.mpr hlt, hel_lay_ret, hel_at.2.1, hel_at.2.2.2⟩
  isplitl [Hpi_sub]; · iexact Hpi_sub
  iintro Hpi_sub'
  ihave Hpi'' := Hrestore_sub $$ Hpi_sub'
  -- Now at `lval_addrOf_safe_wp`
  icases ptr_inbounds_alive_slice_elem_acc p_slice elemSz xs.length idx.toNat dq_al hlt $$ Hpi'' with
    ⟨Hpi_el, Hrestore_el⟩
  iexists elemSz, elemAl, dq_al
  isplitr
  · ipureintro
    have hcomp_el_sz : pc.env.computeSize pointee.layout p_elem.ptr.metadata = .ret elemSz := by
      unfold GlobalEnv.computeSize; rw [hpt_lay]; rfl
    have hcomp_el_al : pc.env.computeAlign pointee.layout p_elem.ptr.metadata = .ret elemAl := by
      unfold GlobalEnv.computeAlign; rw [hpt_lay]; rfl
    have hinb_el : SpecInt.inBounds p_elem.ptr.thin_pointer.addr .Unsigned (Target.ptrSize T) = true := by
      simpa [p_elem, sliceElemPlace_addr, Size.bytes, Int.ofNat_eq_natCast, Int.natCast_mul, Int.mul_comm] using hel_at.2.2.2
    have hmk_el : (PtrType.Ref .Immutable pointee).metaKind = .None := by
      simp only [PtrType.metaKind, hpt_lay, LayoutStrategy.metaKind]
    have hmeta_el : p_elem.ptr.metadata = none := rfl
    have hne_el : p_elem.ptr.thin_pointer.addr ≠ 0 := by
      exact Int.ne_of_gt (by simpa [p_elem, sliceElemPlace_addr, Size.bytes, Int.ofNat_eq_natCast, Int.natCast_mul, Int.mul_comm] using hel_at.1)
    exact ⟨by simp, hinb_el, (by rw [hmk_el, hmeta_el]; trivial), hcomp_el_sz, hcomp_el_al, hel_at.2.2.1, hne_el, hal_el, hinh⟩
  isplitl [Hpi_el]; · iexact Hpi_el
  iintro Hpi_el'
  ihave Hpi''' := Hrestore_el $$ Hpi_el'
  imod Hclose $$ Hpi''' with Hsl'
  imodintro
  isplitr; · ipureintro; exact ⟨rfl, hwide, hwf_ret⟩
  isplitl [Hun_ret]; · unfold stackPlace; rw [← hret_eq]; iexact Hun_ret
  isplitr
  · unfold val_valid ptr_valid
    have hinb_el : SpecInt.inBounds p_elem.ptr.thin_pointer.addr .Unsigned (Target.ptrSize T) = true := by
      simpa [p_elem, sliceElemPlace_addr, Size.bytes, Int.ofNat_eq_natCast, Int.natCast_mul, Int.mul_comm] using hel_at.2.2.2
    have hmk_el : (PtrType.Ref .Immutable pointee).metaKind = .None := by
      simp only [PtrType.metaKind, hpt_lay, LayoutStrategy.metaKind]
    have hmeta_el : p_elem.ptr.metadata = none := rfl
    have hne_el : p_elem.ptr.thin_pointer.addr ≠ 0 :=
      Int.ne_of_gt (by simpa [p_elem, sliceElemPlace_addr, Size.bytes, Int.ofNat_eq_natCast, Int.natCast_mul, Int.mul_comm] using hel_at.1)
    isplitr; · ipureintro; exact hinb_el
    isplitr; · ipureintro; rw [hmk_el, hmeta_el]; trivial
    rw [show (PtrType.Ref .Immutable pointee).safePointee = some pointee from rfl]
    iexists elemSz, elemAl; ipureintro
    refine ⟨by unfold GlobalEnv.computeSize; rw [hpt_lay]; rfl,
            by unfold GlobalEnv.computeAlign; rw [hpt_lay]; rfl,
            hel_at.2.2.1, hne_el, hal_el, hinh⟩
  iintro Hpret
  iexists (callers ++ [caller_fr]), fr_ok; isplitr; · ipureintro; exact ⟨rfl, rfl⟩
  -- Step 2: optional Validate ret false
  let fr1 : StackFrame (BasicMem T) := { callee_fr with next_block := b_ok, next_stmt := 1 }
  rw [show ({ fr_ok with next_stmt := fr_ok.next_stmt + 1 } : StackFrame (BasicMem T)) = fr1 from rfl]
  ihave #Hlp_ret1 := localPlace_of_perm (fr := fr1) (by rw [hfn, ← hret_nm]; exact hfret) hsorted hperm0 (by simp) hret_eq $$ Hinfo_ret
  let pre1 : List Statement :=
    [.Assign (.Local ret) (.AddrOf (.Index (.Deref (.Load (.Local a0)) (.Slice tTy)) (.Load (.Local a1))) (.Ref .Immutable pointee))]
  iapply (lcfg_mem_opt_validate_local_ptr hwide γt γf TermPost tid _ (callers ++ [caller_fr]) fr1 up retagRet
    pre1 [] .Return .Regular xret refElTy id_ret ret_ptr.addr (Target.ptrSize T) (Target.ptrAlign T)
    (.Ptr p_elem.ptr)
    iprop(live_place_inbounds T p_slice ⟨xs.length * elemSz.raw⟩ ∗
      (sliceHiTyRel H_T hsized).shrHiPlace γt q p_slice xs ws (.slice us))
    (by simpa [pre1, List.append_assoc, hret_nm] using hbb_ok_fn) rfl
    (Thread.curFrame_append_singleton _ fr1 .Enabled up) hwf_ret
    (iwp_checkValueDerefLang_sliceElemShr TermPost H_T hsized H_inbAcc tid γt q p_slice xs ws us idx.toNat hlt hpt_lay))
  isplitr; · iexact Hlp_ret1
  isplitl [Hpret]; · unfold stackPlace; rw [← hret_eq]; iexact Hpret
  isplitl [Hsl']
  · isplitr; · iexact Hinb_sl
    iexact Hsl'
  iintro Hpret ⟨_, Hsl'⟩
  -- Step 3: slice_index_shr_itree + Return + split element focus
  iapply LCfgWP_fupd
  irevert Hwp_it; rw [slice_index_shr_itree_eq_pure xs idx hlt, wpWith_pure]; iintro Hwp_it
  imod Hwp_it with HΨ
  imodintro
  let fr2 : StackFrame (BasicMem T) := { callee_fr with next_block := b_ok, next_stmt := Int.ofNat 1 + (if retagRet then 1 else 0) }
  rw [show (callers ++ [caller_fr]) ++ [{ fr1 with next_stmt := Int.ofNat pre1.length + (if retagRet then 1 else 0) }] =
      callers ++ [caller_fr, fr2] by simp [fr1, fr2, pre1, List.append_assoc]]
  iapply (lcfg_mem_return_live_perm hwide γt γf TermPost tid _ caller_fr fr2 callers up _ nb ub
    caller_ret_ptr ret_ptr refElTy (.Ptr p_elem.ptr) id_ret (Target.ptrSize T) (Target.ptrAlign T)
    [(⟨mkName xa0⟩, p0), (⟨mkName xa1⟩, p1)]
    iprop(live_place_inbounds T p_slice ⟨xs.length * elemSz.raw⟩ ∗
      (sliceHiTyRel H_T hsized).shrHiPlace γt q p_slice xs ws (.slice us))
    hbb_ok_fn (by cases retagRet <;> rfl) rfl hpop (by rw [hfn, hret]; exact hfret)
    hsorted (by rw [hfn, hret, hret_nm]; exact hperm0) hprov_ret hlay_ret hwf_ret
    (iwp_checkValueDerefLang_sliceElemShr TermPost H_T hsized H_inbAcc tid γt q p_slice xs ws us idx.toNat hlt hpt_lay))
  isplitl [Hsl']
  · isplitr; · iexact Hinb_sl
    iexact Hsl'
  isplitl [Htok_ret]; · iexact Htok_ret
  isplitl [Hpret]; · unfold stackPlace; rw [← hret_eq]; iexact Hpret
  isplitl [Htok0 Hp0 Htok1 Hp1]
  · simp only [listSep]
    isplitl [Htok0 Hp0]
    · iapply (live_local_slot_res_of_pts pc.env _ ⟨mkName xa0⟩ p0 id0 ptrSz ptrAl
        (.Ptr p_slice.ptr) refSlTy (by rw [hfn, ← ha0_nm]; exact hfa0)
        (by change (Ty.Ptr (.Ref .Immutable slPointee)).layout? T = _; unfold Ty.layout?; rfl) hprov0)
      iframe Htok0; unfold stackPlace; rw [← hp0_eq]; iexact Hp0
    isplitl [Htok1 Hp1]
    · iapply (live_local_slot_res_of_pts pc.env _ ⟨mkName xa1⟩ p1 id1 (Target.ptrSize T) ual
        (.Int idx.val) usizeTy (by rw [hfn, ← ha1_nm]; exact hfa1) hlay_u hprov1)
      iframe Htok1; unfold stackPlace; rw [← hp1_eq]; iexact Hp1
    itrivial
  isplitl [HdstU]; · iexact HdstU
  iintro ⟨_, Hsl''⟩ HpoolF Hcaller_pts
  icases slice_shrHiPlace_pure H_T hsized γt q p_slice xs ws us $$ Hsl'' with ⟨⟨_, %hus_len, _⟩, Hsl''⟩
  have hiu : idx.toNat < us.length := hus_len ▸ hlt
  irevert Hsl''; dsimp only [sliceHiTyRel]; iintro Hsl''
  icases (slice_shrHiPlace_index_withSem H_T _ (sliceDirectBridge H_T hsized) γt q p_slice xs ws us hiu) $$ Hsl'' with
    ⟨%hix, %hiw, Hel_shr, Hrestore_sl⟩
  ihave #Hinb_el := (live_place_inbounds_slice_elem p_slice elemSz xs.length idx.toNat hlt) $$ Hinb_sl
  iapply Hcont $$ %(.Ptr p_elem.ptr) %_ [] [Hpool_unsync Hel_shr Hrestore_sl HΨ] HpoolF Hcaller_pts
  · ipureintro; exact thread_jumpToBlock_append_singleton callers caller_fr .Enabled up nb
  · dsimp only [sliceIndexShrLFnSpec, sliceHiTyRel]
    iexists hix, hiw, hiu
    isplitr; · ipureintro; rfl
    isplitl [Hpool_unsync]; · iexact Hpool_unsync
    isplitl [Hel_shr]; · iexact Hel_shr
    isplitr; · iexact Hinb_el
    isplitl [Hrestore_sl]; · iexact Hrestore_sl
    iexact HΨ

/-- Parametric `lfn_wp` specification proof for `<[T]>::index(&[T], usize) -> &T` over any
    sized `H_T : HiTyRel` with `H_inbAcc : SliceShrInboundsAcc H_T hsized ⊤`, covering both
    in-bounds element focus (with fractional `q` slice restoration wand) and out-of-bounds panic
    (`TermE.term .Abort` → `TermPost .Abort`). -/
theorem sliceIndexShr_lfn_wp
    (hwide : Target.WidePtrWf T) (hptr8 : Target.ptrSize T = ⟨8⟩)
    (MSpecs : LLBCThreadId → MagicSpecs GF Eff)
    (TermPost : TerminationInfo → IProp GF)
    (H_T : HiTyRel T GF Eff pc) (hsized : H_T.semInterp.resolvedTy.pointee.layout.isSized = true)
    (H_inbAcc : SliceShrInboundsAcc H_T hsized ⊤)
    (hinh : H_T.semInterp.resolvedTy.pointee.inhabited = true)
    (func : Function) (ret a0 a1 : LocalName) (b0 b_ok b_abort : BbName)
    (cases : SpecMap Int BbName) (fallback : BbName)
    (hsw1 : (cases.get 1).getD fallback = b_ok) (hsw0 : (cases.get 0).getD fallback = b_abort)
    (xret xa0 xa1 : Nat) (retagRet : Bool)
    (hret_nm : ret = ⟨mkName xret⟩) (ha0_nm : a0 = ⟨mkName xa0⟩) (ha1_nm : a1 = ⟨mkName xa1⟩)
    (hwf : func.Wf T pc.env.prog) (hargs : func.args = [a0, a1]) (hret : func.ret = ret) (hstart : func.start = b0)
    (hfret : func.locals.get ret = some (.Ptr (.Ref .Immutable H_T.semInterp.resolvedTy.pointee)))
    (hfa0 : func.locals.get a0 = some (.Ptr (.Ref .Immutable (sliceHiTyRel H_T hsized).semInterp.resolvedTy.pointee)))
    (hfa1 : func.locals.get a1 = some (.Int (IntType.usizeTy T)))
    (hbb0 : func.blocks.get b0 = some ⟨[.Validate (.Local a0) true, .Validate (.Local a1) true],
      .Switch (.UnOp (.Cast (.Transmute (.Int ⟨.Unsigned, Size.fromBytesConst 1⟩)))
        (.BinOp (.Rel .Lt) (.Load (.Local a1)) (.UnOp .GetMetadata (.Load (.Local a0)))))
      cases fallback, .Regular⟩)
    (hbb_ok : func.blocks.get b_ok = some ⟨
      [.Assign (.Local ret) (.AddrOf (.Index (.Deref (.Load (.Local a0)) (.Slice H_T.semInterp.resolvedTy.ty)) (.Load (.Local a1))) (.Ref .Immutable H_T.semInterp.resolvedTy.pointee))] ++
      (if retagRet then [.Validate (.Local ret) false] else []), .Return, .Regular⟩)
    (hbb_abort : func.blocks.get b_abort = some ⟨[], .Intrinsic .Abort [] (.Local ret) none, .Regular⟩)
    (q : Qp) (p_slice : MrPlace) (xs : List H_T.HiTy) (ws : List H_T.ShrWit) (us : List LLBCVal)
    (idx : Usize64) (Ψ : H_T.HiTy → IProp GF) :
    ⊢@{IProp GF}
      lfn_wp pc TermPost func (sliceIndexShrLFnSpec MSpecs TermPost H_T hsized q p_slice xs ws us idx Ψ) := by
  let _ := hptr8
  let pointee := H_T.semInterp.resolvedTy.pointee
  let slPointee := (sliceHiTyRel H_T hsized).semInterp.resolvedTy.pointee
  let refElTy := Ty.Ptr (.Ref .Immutable pointee)
  let refSlTy := Ty.Ptr (.Ref .Immutable slPointee)
  let usizeTy := Ty.Int (IntType.usizeTy T)
  let elemSz := sliceElemSz H_T hsized
  let elemAl := sliceElemAl H_T hsized
  let ptrSz := (Target.ptrSize T).mulNat 2
  let ptrAl := Target.ptrAlign T
  have helay : H_T.semInterp.resolvedTy.ty.layout? T = some (.Sized elemSz elemAl) := sliceElem_layout H_T hsized
  have hpt_lay : pointee.layout = .Sized elemSz elemAl := by
    have heq := H_T.semInterp.tyWf.layout_eq; change H_T.semInterp.resolvedTy.ty.layout? T = some pointee.layout at heq
    rw [helay] at heq; injection heq with h; exact h.symm
  have hwf_ret : refElTy.Wf T pc.env.prog := (Function.wf_locals_get hwf hfret).1
  have hwf_a0 : refSlTy.Wf T pc.env.prog := (Function.wf_locals_get hwf hfa0).1
  have hwf_u : usizeTy.Wf T pc.env.prog := (Function.wf_locals_get hwf hfa1).1
  have hno_u : usizeTy.hasNoSafePtrs = true := by simp [usizeTy, Ty.hasNoSafePtrs]
  have hlay_ret : refElTy.layout? T = some (.Sized (Target.ptrSize T) (Target.ptrAlign T)) := by
    change (Ty.Ptr (.Ref .Immutable pointee)).layout? T = _
    simp only [Ty.layout?, PtrType.metaKind, hpt_lay, LayoutStrategy.metaKind]; rfl
  have hlay_a0 : refSlTy.layout? T = some (.Sized ptrSz ptrAl) := by
    change (Ty.Ptr (.Ref .Immutable slPointee)).layout? T = _; unfold Ty.layout?; rfl
  obtain ⟨ual, hlay_u⟩ := usizeTy_layout?_ptrSize (T := T) (pc := pc) hwf_u
  iapply lfn_wp_of_LCfgWP emptyHiInstCtx TermPost func
  intro γt γf F tid callers caller_fr callee_fr nb ub caller_ret_ptr ret_ptr arg_ptrs args
    callee_ret_ty st up
  iintro %⟨hst, hret_ty, hfn, hpop, hnb, hns, hex, hperm, _, hlen2, hsorted⟩
    Hpre Hret_fr Hargs_fr HdstU Hcont
  subst hst; rw [hret, hfret] at hret_ty; cases hret_ty
  dsimp only [sliceIndexShrLFnSpec]
  icases Hpre with ⟨%⟨hargs_eq, hb_sl, hmeta_sl, hal_sl⟩, Hpool_unsync, Hsl, #Hinb_sl, Hwp_it⟩
  subst hargs_eq
  icases slice_shrHiPlace_pure H_T hsized γt q p_slice xs ws us $$ Hsl with ⟨%⟨_, _, hsp_pure⟩, Hsl⟩
  have husize_cnt : (IntType.usizeTy T).canRepresent (Int.ofNat xs.length) = true := hsp_pure.2.2.2.2
  obtain ⟨p0, p1, hp_eq⟩ : ∃ p0 p1, arg_ptrs = [p0, p1] := by
    rcases arg_ptrs with _ | ⟨p0, _ | ⟨p1, _ | ⟨p2, _⟩⟩⟩ <;> simp at hlen2
    exact ⟨p0, p1, rfl⟩
  subst hp_eq
  icases live_frame_ret_pts_unpack pc.env callee_fr ret_ptr refElTy (Target.ptrSize T) (Target.ptrAlign T) hlay_ret $$
      Hret_fr with ⟨%id_ret, %⟨_, hprov_ret, _, _⟩, Htok_ret, Hun_ret⟩
  icases live_frame_args_pts_cons pc.env callee_fr func.args a0 [a1] hargs p0 [p1]
      (.Ptr p_slice.ptr, refSlTy) [(.Int idx.val, usizeTy)] $$ Hargs_fr with ⟨Harg0, Hrest_args⟩
  icases live_frame_args_pts_cons pc.env callee_fr [a1] a1 [] rfl p1 []
      (.Int idx.val, usizeTy) [] $$ Hrest_args with ⟨Harg1, _⟩
  icases live_frame_arg_pts_unpack pc.env callee_fr a0 p0 (.Ptr p_slice.ptr) refSlTy refSlTy
      ptrSz ptrAl (by rw [hfn]; exact hfa0) hlay_a0 $$ Harg0 with
    ⟨%id0, %⟨_, _, hprov0, _, _, _⟩, Htok0, Hp0⟩
  icases live_frame_arg_pts_unpack pc.env callee_fr a1 p1 (.Int idx.val) usizeTy usizeTy
      (Target.ptrSize T) ual (by rw [hfn]; exact hfa1) hlay_u $$ Harg1 with
    ⟨%id1, %⟨_, _, hprov1, _, _, _⟩, Htok1, Hp1⟩
  have hperm0 : List.Perm callee_fr.locals.entries [(⟨mkName xret⟩, ret_ptr), (⟨mkName xa0⟩, p0), (⟨mkName xa1⟩, p1)] := by
    simpa [hret, hargs, hret_nm, ha0_nm, ha1_nm] using hperm
  have hnb' : callee_fr.next_block = b0 := hnb.trans hstart
  have hfr_eq : callee_fr = { callee_fr with next_block := b0, next_stmt := 0 } := by
    rcases callee_fr with ⟨f, l, s, nb0, ns0, ex⟩; dsimp only at hnb' hns; subst hnb' hns; rfl
  rw [hfr_eq]
  have hbb0_fn : callee_fr.func.blocks.get b0 = some ⟨[.Validate (.Local a0) true, .Validate (.Local a1) true],
      .Switch (.UnOp (.Cast (.Transmute (.Int ⟨.Unsigned, Size.fromBytesConst 1⟩)))
        (.BinOp (.Rel .Lt) (.Load (.Local a1)) (.UnOp .GetMetadata (.Load (.Local a0)))))
      cases fallback, .Regular⟩ := by rw [hfn]; exact hbb0
  have hret_eq : ret_ptr = { addr := ret_ptr.addr, provenance := some (id_ret, ()) } := by
    cases ret_ptr; exact congrArg (ThinPointer.mk _) hprov_ret
  have hp0_eq : p0 = { addr := p0.addr, provenance := some (id0, ()) } := by
    cases p0; exact congrArg (ThinPointer.mk _) hprov0
  have hp1_eq : p1 = { addr := p1.addr, provenance := some (id1, ()) } := by
    cases p1; exact congrArg (ThinPointer.mk _) hprov1
  icases stackSlotTok_extract_info id_ret .Stack ret_ptr.addr (Target.ptrSize T) (Target.ptrAlign T) $$ Htok_ret with ⟨Htok_ret, #Hinfo_ret⟩
  icases stackSlotTok_extract_info id0 .Stack p0.addr ptrSz ptrAl $$ Htok0 with ⟨Htok0, #Hinfo0⟩
  icases stackSlotTok_extract_info id1 .Stack p1.addr (Target.ptrSize T) ual $$ Htok1 with ⟨Htok1, #Hinfo1⟩
  let fr0 : StackFrame (BasicMem T) := { callee_fr with next_block := b0, next_stmt := 0 }
  let fr1 : StackFrame (BasicMem T) := { callee_fr with next_block := b0, next_stmt := 1 }
  let fr2 : StackFrame (BasicMem T) := { callee_fr with next_block := b0, next_stmt := 2 }
  ihave #Hlp0 := localPlace_of_perm (fr := fr0) (by rw [hfn, ← ha0_nm]; exact hfa0) hsorted hperm0 (by simp) hp0_eq $$ Hinfo0
  ihave #Hlp1 := localPlace_of_perm (fr := fr1) (by rw [hfn, ← ha1_nm]; exact hfa1) hsorted hperm0 (by simp) hp1_eq $$ Hinfo1
  rw [show callers ++ [caller_fr, fr0] = (callers ++ [caller_fr]) ++ [fr0] by simp [List.append_assoc]]
  -- Step 1: Validate a0 true
  iapply (lcfg_mem_validate_local_ptr hwide γt γf TermPost tid _ (callers ++ [caller_fr]) fr0 up _
    xa0 true refSlTy id0 p0.addr ptrSz ptrAl (.Ptr p_slice.ptr)
    iprop(live_place_inbounds T p_slice ⟨xs.length * elemSz.raw⟩ ∗
      (sliceHiTyRel H_T hsized).shrHiPlace γt q p_slice xs ws (.slice us))
    hbb0_fn rfl (by simp [ha0_nm, SpecList.indexAtM, assertM, Option.unwrapM]; rfl)
    (Thread.curFrame_append_singleton _ fr0 .Enabled up) hwf_a0
    (iwp_checkValueDerefLang_sliceShr TermPost H_T hsized H_inbAcc tid γt q p_slice xs ws us hmeta_sl))
  inext; isplitr; · iexact Hlp0
  isplitl [Hp0]; · unfold stackPlace; rw [← hp0_eq]; iexact Hp0
  isplitl [Hsl]
  · isplitr; · iexact Hinb_sl
    iexact Hsl
  iintro Hp0 ⟨_, Hsl⟩
  -- Step 2: Validate a1 true
  rw [show ({ fr0 with next_stmt := fr0.next_stmt + 1 } : StackFrame (BasicMem T)) = fr1 from rfl]
  have hp1_eq_place : stackPlace id1 p1.addr = { ptr := p1.widen none, aligned := true } := by
    unfold stackPlace; rw [← hp1_eq]
  irevert Hp1; rw [← hp1_eq_place]; iintro Hp1
  icases live_place_pts_extract_val_valid pc.env (stackPlace id1 p1.addr) (.own 1) (.Int idx.val) usizeTy $$ Hp1 with
    ⟨Hp1, #Hvv_u⟩
  have hd_u : val_valid T pc.env (.Int idx.val) usizeTy ⊢
      WPi (embedLangStep tid (pc.env.checkValueDerefLang (.Int idx.val) usizeTy).run) @>
        langH T (threadWP pc.env TermPost) mrNoErr; ⊤ {{ fun () => val_valid T pc.env (.Int idx.val) usizeTy }} := by
    iintro #Hv
    ihave Hwp := iwp_checkValueDerefLang_of_noSafePtrs (threadWP pc.env TermPost) mrNoErr tid (Ms := ⊤)
      pc.env (.Int idx.val) usizeTy hno_u $$ Hv
    iapply wpi_wand $$ Hwp; iintro %u _; cases u; iexact Hv
  iapply (lcfg_mem_validate_local_ptr hwide γt γf TermPost tid _ (callers ++ [caller_fr]) fr1 up _
    xa1 true usizeTy id1 p1.addr (Target.ptrSize T) ual (.Int idx.val) (val_valid T pc.env (.Int idx.val) usizeTy)
    hbb0_fn rfl (by simp [ha1_nm, SpecList.indexAtM, assertM, Option.unwrapM]; rfl)
    (Thread.curFrame_append_singleton _ fr1 .Enabled up) hwf_u hd_u)
  inext; isplitr; · iexact Hlp1
  isplitl [Hp1]; · iexact Hp1
  isplitr; · iexact Hvv_u
  iintro Hp1 _
  -- Step 3: Switch on idx < xs.length
  rw [show ({ fr1 with next_stmt := fr1.next_stmt + 1 } : StackFrame (BasicMem T)) = fr2 from rfl]
  let th2 : Thread (BasicMem T) := { stack := (callers ++ [caller_fr]) ++ [fr2], state := .Enabled, unwind_payloads := up }
  ihave #Hlp0_2 := localPlace_of_perm (fr := fr2) (by rw [hfn, ← ha0_nm]; exact hfa0) hsorted hperm0 (by simp) hp0_eq $$ Hinfo0
  ihave #Hlp1_2 := localPlace_of_perm (fr := fr2) (by rw [hfn, ← ha1_nm]; exact hfa1) hsorted hperm0 (by simp) hp1_eq $$ Hinfo1
  let fr_ab : StackFrame (BasicMem T) := { callee_fr with next_block := b_abort, next_stmt := 0 }
  ihave #Hlp_ab := localPlace_of_perm (fr := fr_ab) (by rw [hfn, ← hret_nm]; exact hfret) hsorted hperm0 (by simp) hret_eq $$ Hinfo_ret
  let D_sl : IProp GF := iprop(live_place_inbounds T p_slice ⟨xs.length * elemSz.raw⟩ ∗
    (sliceHiTyRel H_T hsized).shrHiPlace γt q p_slice xs ws (.slice us))
  let scrut_sw : ValueExpr := .UnOp (.Cast (.Transmute (.Int ⟨.Unsigned, Size.fromBytesConst 1⟩)))
    (.BinOp (.Rel .Lt) (.Load (.Local ⟨mkName xa1⟩)) (.UnOp .GetMetadata (.Load (.Local ⟨mkName xa0⟩))))
  let Hk_spec : IProp GF := iprop(∀ ret_val caller_th',
    ⌜({ stack := callers ++ [caller_fr], state := .Enabled, unwind_payloads := up } :
      Thread (BasicMem T)).jumpToBlock nb = .ret caller_th'⌝ -∗
    (sliceIndexShrLFnSpec MSpecs TermPost H_T hsized q p_slice xs ws us idx Ψ).Post γt ret_val -∗
    NaPool γt F -∗
    live_place_pts T pc.env { ptr := caller_ret_ptr.widen none, aligned := true } (.own 1) ret_val refElTy -∗
    threadWP pc.env TermPost tid caller_th')
  let P_sw : IProp GF := iprop(
    localPlace T fr2 xa0 id0 p0.addr refSlTy ptrSz ptrAl ∗
    localPlace T fr2 xa1 id1 p1.addr usizeTy (Target.ptrSize T) ual ∗
    localPlace T fr_ab xret id_ret ret_ptr.addr refElTy (Target.ptrSize T) (Target.ptrAlign T) ∗
    live_place_pts T pc.env (stackPlace id0 p0.addr) (.own 1) (.Ptr p_slice.ptr) refSlTy ∗
    live_place_pts T pc.env (stackPlace id1 p1.addr) (.own 1) (.Int idx.val) usizeTy ∗
    D_sl ∗
    stackSlotTok T id_ret .Stack ret_ptr.addr (Target.ptrSize T) (Target.ptrAlign T) ∗
    live_place_pts_uninit T pc.env { ptr := ret_ptr.widen none, aligned := true } (.own 1) refElTy ∗
    stackSlotTok T id0 .Stack p0.addr ptrSz ptrAl ∗
    stackSlotTok T id1 .Stack p1.addr (Target.ptrSize T) ual ∗
    wpWith (MSpecs γt) ⊤ TermPost (slice_index_shr_itree xs idx) Ψ ∗
    live_place_pts_uninit T pc.env { ptr := caller_ret_ptr.widen none, aligned := true } (.own 1) refElTy ∗
    NaPool γt (↑unsyncN) ∗
    Hk_spec)
  iapply (lcfg_switch_val emptyHiInstCtx γt γf TermPost tid (fun _ _ => iprop(False))
    (callers ++ [caller_fr]) fr2 up _ scrut_sw cases fallback
    hbb0_fn rfl (by simp [scrut_sw, ha0_nm, ha1_nm]) P_sw ?_)
  · iintro ⟨#Hlp0_2, #Hlp1_2, #Hlp_ab, Hp0, Hp1, HD_sl, Htok_ret, Hun_ret, Htok0, Htok1, Hwp_it, HdstU, Hpool_unsync, Hcont⟩
    ihave Hcond := slice_index_cond_lval TermPost γt γf F tid th2 fr2 xa0 xa1 id0 id1 p0.addr p1.addr
        slPointee .Immutable ual p_slice xs.length idx D_sl
        (Thread.curFrame_append_singleton _ fr2 .Enabled up) hwf_a0 hwf_u hno_u rfl hmeta_sl husize_cnt
        (iwp_checkValueDerefLang_sliceShr TermPost H_T hsized H_inbAcc tid γt q p_slice xs ws us hmeta_sl) $$
        Hlp0_2 Hlp1_2 [Hp0] Hp1 HD_sl
    · unfold stackPlace; rw [← hp0_eq]; iexact Hp0
    iapply (LValWP_wand emptyHiInstCtx γt γf (threadWP pc.env TermPost) mrNoErr tid) $$
      [Htok_ret Hun_ret Htok0 Htok1 Hwp_it HdstU Hpool_unsync Hcont] Hcond
    iintro %val %_ ⟨%hval, Hp0, Hp1, ⟨#Hinb_sl', Hsl⟩⟩
    by_cases hlt : idx.toNat < xs.length
    · simp only [hlt, _root_.decide_true, ↓reduceIte] at hval
      have hjmp : th2.jumpToBlock ((cases.get 1).getD fallback) =
          .ret { stack := (callers ++ [caller_fr]) ++ [{ callee_fr with next_block := b_ok, next_stmt := 0 }],
                 state := .Enabled, unwind_payloads := up } := by
        rw [hsw1]; exact thread_jumpToBlock_append_singleton (callers ++ [caller_fr]) fr2 .Enabled up b_ok
      iexists 1, { stack := (callers ++ [caller_fr]) ++ [{ callee_fr with next_block := b_ok, next_stmt := 0 }],
                   state := .Enabled, unwind_payloads := up }
      isplitr; · ipureintro; exact ⟨hval, hjmp, rfl⟩
      iapply (sliceIndexShr_ok_lcfg hwide MSpecs TermPost H_T hsized H_inbAcc hinh γt γf F tid callers caller_fr callee_fr
        nb ub caller_ret_ptr ret_ptr p0 p1 up func ret a0 a1 b_ok xret xa0 xa1 retagRet id_ret id0 id1 ual
        q p_slice xs ws us idx Ψ hlt hret_nm ha0_nm ha1_nm hret hfret hfa0 hfa1 hfn hpop hbb_ok
        hmeta_sl hal_sl hb_sl hsp_pure hret_eq hp0_eq hp1_eq hprov_ret hprov0 hprov1 hsorted hperm0 hlay_u hwf) $$
        Htok_ret [Hun_ret] Htok0 Hp0 Htok1 Hp1 Hsl Hinb_sl' Hwp_it HdstU Hpool_unsync [Hcont]
      · unfold stackPlace; rw [← hret_eq]; iexact Hun_ret
      · iexact Hcont
    · have hoob : xs.length ≤ idx.toNat := Nat.le_of_not_lt hlt
      simp only [hlt, _root_.decide_false] at hval
      have hjmp : th2.jumpToBlock ((cases.get 0).getD fallback) =
          .ret { stack := (callers ++ [caller_fr]) ++ [fr_ab], state := .Enabled, unwind_payloads := up } := by
        rw [hsw0]; exact thread_jumpToBlock_append_singleton (callers ++ [caller_fr]) fr2 .Enabled up b_abort
      iexists 0, { stack := (callers ++ [caller_fr]) ++ [fr_ab], state := .Enabled, unwind_payloads := up }
      isplitr; · ipureintro; exact ⟨hval, hjmp, rfl⟩
      iapply LCfgWP_fupd
      irevert Hwp_it; rw [slice_index_shr_itree_eq_abort xs idx hoob, wpWith_term_eq]; iintro Hterm
      imod Hterm with Hterm
      imodintro
      iapply (slice_oob_abort_lcfg TermPost γt γf F tid (callers ++ [caller_fr]) fr_ab up
        xret id_ret ret_ptr refElTy (Target.ptrSize T) (Target.ptrAlign T)
        ⟨[], .Intrinsic .Abort [] (.Local ret) none, .Regular⟩
        (Thread.curFrame_append_singleton _ fr_ab .Enabled up) (by rw [hfn]; exact hbb_abort) rfl (by rw [hret_nm])) $$
        Hlp_ab Hterm
  · inext; dsimp only [P_sw, Hk_spec, D_sl, sliceIndexShrLFnSpec, refElTy, slPointee, pointee]
    isplitr; · iexact Hlp0_2
    isplitr; · iexact Hlp1_2
    isplitr; · iexact Hlp_ab
    isplitl [Hp0]; · unfold stackPlace; rw [← hp0_eq]; iexact Hp0
    isplitl [Hp1]; · iexact Hp1
    isplitl [Hsl]
    · isplitr; · iexact Hinb_sl
      iexact Hsl
    iframe Htok_ret Hun_ret Htok0 Htok1 Hwp_it HdstU Hpool_unsync
    iexact Hcont

/-- `IsShrCopyInterp` corollary of `sliceIndexShr_lfn_wp`. -/
theorem sliceIndexShr_shrCopy_lfn_wp
    (hwide : Target.WidePtrWf T) (hptr8 : Target.ptrSize T = ⟨8⟩)
    (MSpecs : LLBCThreadId → MagicSpecs GF Eff) (TermPost : TerminationInfo → IProp GF)
    (H_T : HiTyRel T GF Eff pc) (hsized : H_T.semInterp.resolvedTy.pointee.layout.isSized = true)
    (hShrCopy : ∀ (γt : LLBCThreadId) (q : Qp) (p : MrPlace) (u : LLBCVal),
      H_T.semInterp.shrPlace γt q p u ⊢@{IProp GF}
        ∃ mv : MrValue, live_place_pts T pc.env p (.own q) mv H_T.semInterp.resolvedTy.ty ∗
          (live_place_pts T pc.env p (.own q) mv H_T.semInterp.resolvedTy.ty -∗ H_T.semInterp.shrPlace γt q p u))
    (hinh : H_T.semInterp.resolvedTy.pointee.inhabited = true)
    (func : Function) (ret a0 a1 : LocalName) (b0 b_ok b_abort : BbName)
    (cases : SpecMap Int BbName) (fallback : BbName)
    (hsw1 : (cases.get 1).getD fallback = b_ok) (hsw0 : (cases.get 0).getD fallback = b_abort)
    (xret xa0 xa1 : Nat) (retagRet : Bool)
    (hret_nm : ret = ⟨mkName xret⟩) (ha0_nm : a0 = ⟨mkName xa0⟩) (ha1_nm : a1 = ⟨mkName xa1⟩)
    (hwf : func.Wf T pc.env.prog) (hargs : func.args = [a0, a1]) (hret : func.ret = ret) (hstart : func.start = b0)
    (hfret : func.locals.get ret = some (.Ptr (.Ref .Immutable H_T.semInterp.resolvedTy.pointee)))
    (hfa0 : func.locals.get a0 = some (.Ptr (.Ref .Immutable (sliceHiTyRel H_T hsized).semInterp.resolvedTy.pointee)))
    (hfa1 : func.locals.get a1 = some (.Int (IntType.usizeTy T)))
    (hbb0 : func.blocks.get b0 = some ⟨[.Validate (.Local a0) true, .Validate (.Local a1) true],
      .Switch (.UnOp (.Cast (.Transmute (.Int ⟨.Unsigned, Size.fromBytesConst 1⟩)))
        (.BinOp (.Rel .Lt) (.Load (.Local a1)) (.UnOp .GetMetadata (.Load (.Local a0)))))
      cases fallback, .Regular⟩)
    (hbb_ok : func.blocks.get b_ok = some ⟨
      [.Assign (.Local ret) (.AddrOf (.Index (.Deref (.Load (.Local a0)) (.Slice H_T.semInterp.resolvedTy.ty)) (.Load (.Local a1))) (.Ref .Immutable H_T.semInterp.resolvedTy.pointee))] ++
      (if retagRet then [.Validate (.Local ret) false] else []), .Return, .Regular⟩)
    (hbb_abort : func.blocks.get b_abort = some ⟨[], .Intrinsic .Abort [] (.Local ret) none, .Regular⟩)
    (q : Qp) (p_slice : MrPlace) (xs : List H_T.HiTy) (ws : List H_T.ShrWit) (us : List LLBCVal)
    (idx : Usize64) (Ψ : H_T.HiTy → IProp GF) :
    ⊢@{IProp GF}
      lfn_wp pc TermPost func (sliceIndexShrLFnSpec MSpecs TermPost H_T hsized q p_slice xs ws us idx Ψ) :=
  sliceIndexShr_lfn_wp hwide hptr8 MSpecs TermPost H_T hsized (sliceShrInboundsAcc_of_shrCopy H_T hsized hShrCopy)
    hinh func ret a0 a1 b0 b_ok b_abort cases fallback hsw1 hsw0 xret xa0 xa1 retagRet
    hret_nm ha0_nm ha1_nm hwf hargs hret hstart hfret hfa0 hfa1 hbb0 hbb_ok hbb_abort q p_slice xs ws us idx Ψ

private theorem sliceIndexMut_ok_lcfg
    (hwide : Target.WidePtrWf T)
    (MSpecs : LLBCThreadId → MagicSpecs GF Eff)
    (TermPost : TerminationInfo → IProp GF)
    (H_T : HiTyRel T GF Eff pc) (hsized : H_T.semInterp.resolvedTy.pointee.layout.isSized = true)
    (hinh : H_T.semInterp.resolvedTy.pointee.inhabited = true)
    (γt : LLBCThreadId) (γf : GName) (F : CoPset) (tid : ThreadId)
    (callers : SpecList (StackFrame (BasicMem T)))
    (caller_fr callee_fr : StackFrame (BasicMem T))
    (nb : BbName) (ub : Option BbName)
    (caller_ret_ptr ret_ptr p0 p1 : ThinPointer (BasicProvenance Unit))
    (up : SpecList (ThinPointer (BasicProvenance Unit)))
    (func : Function) (ret a0 a1 : LocalName) (b_ok : BbName)
    (xret xa0 xa1 : Nat) (retagRet : Bool)
    (id_ret id0 id1 : AllocId) (ual : Align)
    (p_slice : MrPlace) (xs : List H_T.HiTy)
    (idx : Usize64)
    (Ψ : (H_T.HiTy × (H_T.HiTy → _root_.ITree.ITree (termE ⊕ₑ Eff) (List H_T.HiTy))) → IProp GF)
    (hlt : idx.toNat < xs.length)
    (hret_nm : ret = ⟨mkName xret⟩) (ha0_nm : a0 = ⟨mkName xa0⟩) (ha1_nm : a1 = ⟨mkName xa1⟩)
    (hret : func.ret = ret)
    (hfret : func.locals.get ret = some (.Ptr (.Ref .Mutable H_T.semInterp.resolvedTy.pointee)))
    (hfa0 : func.locals.get a0 = some (.Ptr (.Ref .Mutable (sliceHiTyRel H_T hsized).semInterp.resolvedTy.pointee)))
    (hfa1 : func.locals.get a1 = some (.Int (IntType.usizeTy T)))
    (hfn : callee_fr.func = func)
    (hpop : callee_fr.stack_pop_action = .BackToCaller (some nb) ub caller_ret_ptr)
    (hbb_ok : func.blocks.get b_ok = some ⟨
      [.Assign (.Local ret) (.AddrOf (.Index (.Deref (.Load (.Local a0)) (.Slice H_T.semInterp.resolvedTy.ty)) (.Load (.Local a1))) (.Ref .Mutable H_T.semInterp.resolvedTy.pointee))] ++
      (if retagRet then [.Validate (.Local ret) false] else []), .Return, .Regular⟩)
    (hmeta_sl : p_slice.ptr.metadata = some (.ElementCount (Int.ofNat xs.length)))
    (hal_sl : p_slice.aligned = true)
    (hb_sl : SliceAddrBounds T p_slice (sliceElemSz H_T hsized) xs.length)
    (hsp_pure : SlicePlacePure T p_slice (sliceElemAl H_T hsized) xs.length)
    (hret_eq : ret_ptr = { addr := ret_ptr.addr, provenance := some (id_ret, ()) })
    (hp0_eq : p0 = { addr := p0.addr, provenance := some (id0, ()) })
    (hp1_eq : p1 = { addr := p1.addr, provenance := some (id1, ()) })
    (hprov_ret : ret_ptr.provenance = some (id_ret, ()))
    (hprov0 : p0.provenance = some (id0, ()))
    (hprov1 : p1.provenance = some (id1, ()))
    (hsorted : LLBC.IrisExt.specMapSorted callee_fr.locals)
    (hperm0 : List.Perm callee_fr.locals.entries [(⟨mkName xret⟩, ret_ptr), (⟨mkName xa0⟩, p0), (⟨mkName xa1⟩, p1)])
    (hlay_u : (Ty.Int (IntType.usizeTy T)).layout? T = some (.Sized (Target.ptrSize T) ual))
    (hwf : func.Wf T pc.env.prog) :
    let pointee := H_T.semInterp.resolvedTy.pointee
    let slPointee := (sliceHiTyRel H_T hsized).semInterp.resolvedTy.pointee
    let refElTy := Ty.Ptr (.Ref .Mutable pointee)
    let refSlTy := Ty.Ptr (.Ref .Mutable slPointee)
    let usizeTy := Ty.Int (IntType.usizeTy T)
    let elemSz := sliceElemSz H_T hsized
    let fr_ok : StackFrame (BasicMem T) := { callee_fr with next_block := b_ok, next_stmt := 0 }
    stackSlotTok T id_ret .Stack ret_ptr.addr (Target.ptrSize T) (Target.ptrAlign T) -∗
    live_place_pts_uninit T pc.env (stackPlace id_ret ret_ptr.addr) (.own 1) refElTy -∗
    stackSlotTok T id0 .Stack p0.addr ((Target.ptrSize T).mulNat 2) (Target.ptrAlign T) -∗
    live_place_pts T pc.env (stackPlace id0 p0.addr) (.own 1) (.Ptr p_slice.ptr) refSlTy -∗
    stackSlotTok T id1 .Stack p1.addr (Target.ptrSize T) ual -∗
    live_place_pts T pc.env (stackPlace id1 p1.addr) (.own 1) (.Int idx.val) usizeTy -∗
    (∃ vs_cur : List LLBCVal, (sliceHiTyRel H_T hsized).ownHiPlace γt p_slice xs (.slice vs_cur)) -∗
    live_place_inbounds T p_slice ⟨xs.length * elemSz.raw⟩ -∗
    wpWith (MSpecs γt) ⊤ TermPost (slice_index_mut_itree xs idx) Ψ -∗
    live_place_pts_uninit T pc.env { ptr := caller_ret_ptr.widen none, aligned := true } (.own 1) refElTy -∗
    NaPool γt (↑unsyncN) -∗
    (∀ ret_val caller_th',
      ⌜({ stack := callers ++ [caller_fr], state := .Enabled, unwind_payloads := up } :
        Thread (BasicMem T)).jumpToBlock nb = .ret caller_th'⌝ -∗
      (∃ (hix : idx.toNat < xs.length) (v_i : LLBCVal),
        ⌜ret_val = .Ptr (sliceElemPlace p_slice elemSz idx.toNat).ptr⌝ ∗
        NaPool γt (↑unsyncN) ∗
        H_T.ownHiPlace γt (sliceElemPlace p_slice elemSz idx.toNat) (xs[idx.toNat]'hix) v_i ∗
        live_place_inbounds T (sliceElemPlace p_slice elemSz idx.toNat) elemSz ∗
        (∀ (a' : H_T.HiTy) (v' : LLBCVal),
          H_T.ownHiPlace γt (sliceElemPlace p_slice elemSz idx.toNat) a' v' -∗
          ∃ vs' : List LLBCVal,
            (sliceHiTyRel H_T hsized).ownHiPlace γt p_slice (xs.set idx.toNat a') (.slice vs')) ∗
        Ψ (xs[idx.toNat]'hix, fun a' => pure (xs.set idx.toNat a'))) -∗
      NaPool γt F -∗
      live_place_pts T pc.env { ptr := caller_ret_ptr.widen none, aligned := true } (.own 1) ret_val refElTy -∗
      threadWP pc.env TermPost tid caller_th') -∗
    LCfgWP (emptyHiInstCtx (T := T) (GF := GF) (pc := pc)) γt γf TermPost tid F (fun _ _ => iprop(False))
      { stack := (callers ++ [caller_fr]) ++ [fr_ok], state := .Enabled, unwind_payloads := up } := by
  intro pointee slPointee refElTy refSlTy usizeTy elemSz fr_ok
  let tTy := H_T.semInterp.resolvedTy.ty
  let elemAl := sliceElemAl H_T hsized
  let ptrSz := (Target.ptrSize T).mulNat 2
  let ptrAl := Target.ptrAlign T
  let p_elem := sliceElemPlace p_slice elemSz idx.toNat
  have helay : tTy.layout? T = some (.Sized elemSz elemAl) := sliceElem_layout H_T hsized
  have hpt_lay : pointee.layout = .Sized elemSz elemAl := by
    have heq := H_T.semInterp.tyWf.layout_eq; change tTy.layout? T = some pointee.layout at heq
    rw [helay] at heq; injection heq with h; exact h.symm
  have hslice_lay : (Ty.Slice tTy).layout T = .ret (.Slice elemSz elemAl) :=
    Ty.layout_eq_ret_of_layout? T (.Slice tTy) (.Slice elemSz elemAl)
      (sliceHiTyRel H_T hsized).semInterp.tyWf.layout_eq
  have hel_lay_ret : tTy.layout T = .ret (.Sized elemSz elemAl) := Ty.layout_eq_ret_of_layout? T tTy _ helay
  have hwf_ret : refElTy.Wf T pc.env.prog := (Function.wf_locals_get hwf hfret).1
  have hwf_a0 : refSlTy.Wf T pc.env.prog := (Function.wf_locals_get hwf hfa0).1
  have hlay_ret : refElTy.layout? T = some (.Sized (Target.ptrSize T) (Target.ptrAlign T)) := by
    change (Ty.Ptr (.Ref .Mutable pointee)).layout? T = _
    simp only [Ty.layout?, PtrType.metaKind, hpt_lay, LayoutStrategy.metaKind]; rfl
  have hcomp_al := slice_computeAlign_eq H_T hsized p_slice xs.length hmeta_sl
  have hcomp_sz := slice_computeSize_eq H_T hsized p_slice xs.length hmeta_sl
  have hwf_u : usizeTy.Wf T pc.env.prog := (Function.wf_locals_get hwf hfa1).1
  have hno_u : usizeTy.hasNoSafePtrs = true := by simp [usizeTy, Ty.hasNoSafePtrs]
  have hdvd : elemSz.bytes % elemAl.bytes = 0 :=
    Ty.wf_layout_sized_aligned T pc.env.prog tTy elemSz elemAl H_T.semInterp.tyWf.ty_wf helay
  have hel_at := hb_sl.elem_at hlt
  have hal_el : elemAl.isAligned p_elem.ptr.thin_pointer.addr = true := by
    simpa [p_elem, sliceElemPlace_addr, Size.bytes, Int.ofNat_eq_natCast] using
      array_elem_aligned_step hsp_pure.2.2.1 hdvd idx.toNat
  iintro Htok_ret Hun_ret Htok0 Hp0 Htok1 Hp1 ⟨%vs_cur, Hsl⟩ #Hinb_sl Hwp_it HdstU Hpool_unsync Hcont
  icases stackSlotTok_extract_info id_ret .Stack ret_ptr.addr (Target.ptrSize T) (Target.ptrAlign T) $$ Htok_ret with ⟨Htok_ret, #Hinfo_ret⟩
  icases stackSlotTok_extract_info id0 .Stack p0.addr ptrSz ptrAl $$ Htok0 with ⟨Htok0, #Hinfo0⟩
  icases stackSlotTok_extract_info id1 .Stack p1.addr (Target.ptrSize T) ual $$ Htok1 with ⟨Htok1, #Hinfo1⟩
  have hbb_ok_fn : fr_ok.func.blocks.get fr_ok.next_block = some ⟨
      [.Assign (.Local ret) (.AddrOf (.Index (.Deref (.Load (.Local a0)) (.Slice tTy)) (.Load (.Local a1))) (.Ref .Mutable pointee))] ++
      (if retagRet then [.Validate (.Local ret) false] else []), .Return, .Regular⟩ := by
    rw [hfn]; exact hbb_ok
  -- Step 1: ret := &mut (*a0)[a1]
  let th_ok : Thread (BasicMem T) := { stack := (callers ++ [caller_fr]) ++ [fr_ok], state := .Enabled, unwind_payloads := up }
  iapply (LCfgWP_stmt emptyHiInstCtx γt γf TermPost tid _ (callers ++ [caller_fr]) fr_ok up _
    (.Assign (.Local ret) (.AddrOf (.Index (.Deref (.Load (.Local a0)) (.Slice tTy)) (.Load (.Local a1))) (.Ref .Mutable pointee)))
    hbb_ok_fn rfl (by simp [SpecList.indexAtM, assertM, Option.unwrapM]; rfl))
  inext
  iapply (lstmt_assign_uninit_wp γt γf (threadWP pc.env TermPost) tid (F₁ := F) (F₂ := F) (F₃ := F))
  rw [hret_nm]
  ihave #Hlp_ret := localPlace_of_perm (fr := fr_ok) (by rw [hfn, ← hret_nm]; exact hfret) hsorted hperm0 (by simp) hret_eq $$ Hinfo_ret
  ihave Hpl_ret := lplace_local emptyHiInstCtx γt γf (threadWP pc.env TermPost) mrNoErr tid (E := ⊤) (F := F)
    th_ok fr_ok xret id_ret ret_ptr.addr refElTy (Target.ptrSize T) (Target.ptrAlign T)
    (Thread.curFrame_append_singleton _ fr_ok .Enabled up) $$ Hlp_ret
  iapply (LPlaceWP_wand emptyHiInstCtx γt γf (threadWP pc.env TermPost) mrNoErr tid) $$
    [Hun_ret Hp0 Hp1 Hsl Hwp_it Htok_ret Htok0 Htok1 HdstU Hpool_unsync Hcont] Hpl_ret
  iintro %p_r %ty_r ⟨%hp_r, %hty_r⟩; subst p_r ty_r
  iapply (LValWP_fupd_r emptyHiInstCtx γt γf (threadWP pc.env TermPost) mrNoErr tid)
  iapply (lval_addrOf_safe_wp γt γf (threadWP pc.env TermPost) tid (F₁ := F) (F₂ := F) (pointee := pointee) (hsafe := rfl))
  icases sliceOwnHiPlace_ptr_inbounds_acc H_T hsized γt p_slice xs vs_cur $$ [Hsl] with
    ⟨%dq_al, Hpi, Hclose⟩
  · iframe Hsl Hinb_sl
  have htot_eq : (⟨xs.length * elemSz.raw⟩ : Size).bytes = elemSz.bytes * Int.ofNat xs.length := by
    simp only [Size.bytes, Int.ofNat_eq_natCast, Int.natCast_mul, Int.mul_comm]
  have hd_pi : ptr_inbounds_alive T p_slice.ptr.thin_pointer (elemSz.bytes * Int.ofNat xs.length) dq_al ⊢
      WPi (embedLangStep tid (pc.env.checkValueDerefLang (.Ptr p_slice.ptr) refSlTy).run) @>
        langH T (threadWP pc.env TermPost) mrNoErr; ⊤
        {{ fun () => ptr_inbounds_alive T p_slice.ptr.thin_pointer (elemSz.bytes * Int.ofNat xs.length) dq_al }} := by
    rw [← htot_eq]
    exact iwp_checkValueDerefLang_ptr (threadWP pc.env TermPost) mrNoErr tid (Ms := ⊤)
      pc.env p_slice.ptr (.Ref .Mutable slPointee)
      (ptr_inbounds_alive T p_slice.ptr.thin_pointer (Size.mk (xs.length * elemSz.raw)).bytes dq_al)
      (fun () => ptr_inbounds_alive T p_slice.ptr.thin_pointer (Size.mk (xs.length * elemSz.raw)).bytes dq_al)
      (iwp_checkPtrDerefLang_inbounds_alive (threadWP pc.env TermPost) mrNoErr tid
        pc.env p_slice.ptr (.Ref .Mutable slPointee) slPointee ⟨xs.length * elemSz.raw⟩ dq_al rfl hcomp_sz)
  have hp_sl_eq : ({ ptr := p_slice.ptr, aligned := elemAl.isAligned p_slice.ptr.thin_pointer.addr } : MrPlace) = p_slice := by
    rcases p_slice with ⟨ptr_s, b_s⟩; dsimp only at hal_sl ⊢
    have hal_ok : elemAl.isAligned ptr_s.thin_pointer.addr = true := hsp_pure.2.2.1
    subst hal_sl; rw [hal_ok]
  iapply (lplace_index_slice_elem_wp γt γf (threadWP pc.env TermPost) tid (F₁ := F) (F₂ := F) (F₃ := F))
  iapply (lplace_deref_safe_wp γt γf (threadWP pc.env TermPost) tid (F₁ := F) (F₂ := F))
  rw [ha0_nm, ha1_nm]
  ihave #Hlp0 := localPlace_of_perm (fr := fr_ok) (by rw [hfn, ← ha0_nm]; exact hfa0) hsorted hperm0 (by simp) hp0_eq $$ Hinfo0
  ihave Hlv0 := lval_load_local_live emptyHiInstCtx γt γf (threadWP pc.env TermPost) mrNoErr tid (F := F)
    th_ok fr_ok xa0 id0 p0.addr refSlTy ptrSz ptrAl (.own 1) (.Ptr p_slice.ptr)
    (ptr_inbounds_alive T p_slice.ptr.thin_pointer (elemSz.bytes * Int.ofNat xs.length) dq_al)
    (Thread.curFrame_append_singleton _ fr_ok .Enabled up) hwf_a0 hd_pi $$ Hlp0 Hp0 Hpi
  iapply (LValWP_wand emptyHiInstCtx γt γf (threadWP pc.env TermPost) mrNoErr tid) $$
    [Hun_ret Hp1 Hclose Hwp_it Htok_ret Htok0 Htok1 HdstU Hpool_unsync Hcont] Hlv0
  iintro %mv0 %ty0 ⟨⟨%hmv0, %hty0⟩, Hp0, Hpi⟩; subst mv0 ty0
  iexists p_slice.ptr, (.Ref .Mutable slPointee), slPointee, elemAl, ⟨xs.length * elemSz.raw⟩,
    (.Slice elemSz elemAl), elemAl, dq_al
  isplitr; · ipureintro; exact ⟨rfl, rfl, rfl, hcomp_al, hsp_pure.2.2.1, hcomp_sz, hslice_lay, hcomp_al⟩
  isplitl [Hpi]; · rw [htot_eq]; iexact Hpi
  iintro Hpi'; rw [hp_sl_eq]
  ihave #Hlp1 := localPlace_of_perm (fr := fr_ok) (by rw [hfn, ← ha1_nm]; exact hfa1) hsorted hperm0 (by simp) hp1_eq $$ Hinfo1
  ihave Hlv1 := lval_load_local_noSafePtrs_live emptyHiInstCtx γt γf (threadWP pc.env TermPost) mrNoErr tid (F := F)
    th_ok fr_ok xa1 id1 p1.addr usizeTy (Target.ptrSize T) ual (.own 1) (.Int idx.val)
    (Thread.curFrame_append_singleton _ fr_ok .Enabled up) hwf_u hno_u $$ Hlp1 Hp1
  iapply (LValWP_wand emptyHiInstCtx γt γf (threadWP pc.env TermPost) mrNoErr tid) $$
    [Hun_ret Hp0 Hpi' Hclose Hwp_it Htok_ret Htok0 Htok1 HdstU Hpool_unsync Hcont] Hlv1
  iintro %mv1 %ty1 ⟨⟨%hmv1, %hty1⟩, Hp1⟩; subst mv1 ty1
  have hm_nn : 0 ≤ elemSz.bytes * Int.ofNat idx.toNat :=
    Int.mul_nonneg (Int.natCast_nonneg _) (Int.natCast_nonneg _)
  have hm_le : elemSz.bytes * Int.ofNat idx.toNat ≤ elemSz.bytes * Int.ofNat xs.length :=
    Int.mul_le_mul_of_nonneg_left (Int.ofNat_le.mpr (Nat.le_of_lt hlt)) (Int.natCast_nonneg _)
  irevert Hpi'; rw [htot_eq]; iintro Hpi'
  icases (ptr_inbounds_alive_shrink p_slice.ptr.thin_pointer (elemSz.bytes * Int.ofNat idx.toNat)
      (elemSz.bytes * Int.ofNat xs.length) dq_al hm_nn hm_le) $$ Hpi' with
    ⟨Hpi_sub, Hrestore_sub⟩
  iexists tTy, (Int.ofNat xs.length), idx.toNat, elemSz, elemAl, dq_al
  isplitr
  · ipureintro
    exact ⟨rfl, hmeta_sl, congrArg Value.Int (usize64_val_eq_toNat idx),
      Int.ofNat_lt.mpr hlt, hel_lay_ret, hel_at.2.1, hel_at.2.2.2⟩
  isplitl [Hpi_sub]; · iexact Hpi_sub
  iintro Hpi_sub'
  ihave Hpi'' := Hrestore_sub $$ Hpi_sub'
  icases ptr_inbounds_alive_slice_elem_acc p_slice elemSz xs.length idx.toNat dq_al hlt $$ Hpi'' with
    ⟨Hpi_el, Hrestore_el⟩
  iexists elemSz, elemAl, dq_al
  isplitr
  · ipureintro
    have hcomp_el_sz : pc.env.computeSize pointee.layout p_elem.ptr.metadata = .ret elemSz := by
      unfold GlobalEnv.computeSize; rw [hpt_lay]; rfl
    have hcomp_el_al : pc.env.computeAlign pointee.layout p_elem.ptr.metadata = .ret elemAl := by
      unfold GlobalEnv.computeAlign; rw [hpt_lay]; rfl
    have hinb_el : SpecInt.inBounds p_elem.ptr.thin_pointer.addr .Unsigned (Target.ptrSize T) = true := by
      simpa [p_elem, sliceElemPlace_addr, Size.bytes, Int.ofNat_eq_natCast, Int.natCast_mul, Int.mul_comm] using hel_at.2.2.2
    have hmk_el : (PtrType.Ref .Mutable pointee).metaKind = .None := by
      simp only [PtrType.metaKind, hpt_lay, LayoutStrategy.metaKind]
    have hmeta_el : p_elem.ptr.metadata = none := rfl
    have hne_el : p_elem.ptr.thin_pointer.addr ≠ 0 := by
      exact Int.ne_of_gt (by simpa [p_elem, sliceElemPlace_addr, Size.bytes, Int.ofNat_eq_natCast, Int.natCast_mul, Int.mul_comm] using hel_at.1)
    exact ⟨by simp, hinb_el, (by rw [hmk_el, hmeta_el]; trivial), hcomp_el_sz, hcomp_el_al, hel_at.2.2.1, hne_el, hal_el, hinh⟩
  isplitl [Hpi_el]; · iexact Hpi_el
  iintro Hpi_el'
  ihave Hpi''' := Hrestore_el $$ Hpi_el'
  imod Hclose $$ Hpi''' with ⟨%vs_next, _, Hsl'⟩
  imodintro
  isplitr; · ipureintro; exact ⟨rfl, hwide, hwf_ret⟩
  isplitl [Hun_ret]; · unfold stackPlace; rw [← hret_eq]; iexact Hun_ret
  isplitr
  · unfold val_valid ptr_valid
    have hinb_el : SpecInt.inBounds p_elem.ptr.thin_pointer.addr .Unsigned (Target.ptrSize T) = true := by
      simpa [p_elem, sliceElemPlace_addr, Size.bytes, Int.ofNat_eq_natCast, Int.natCast_mul, Int.mul_comm] using hel_at.2.2.2
    have hmk_el : (PtrType.Ref .Mutable pointee).metaKind = .None := by
      simp only [PtrType.metaKind, hpt_lay, LayoutStrategy.metaKind]
    have hmeta_el : p_elem.ptr.metadata = none := rfl
    have hne_el : p_elem.ptr.thin_pointer.addr ≠ 0 :=
      Int.ne_of_gt (by simpa [p_elem, sliceElemPlace_addr, Size.bytes, Int.ofNat_eq_natCast, Int.natCast_mul, Int.mul_comm] using hel_at.1)
    isplitr; · ipureintro; exact hinb_el
    isplitr; · ipureintro; rw [hmk_el, hmeta_el]; trivial
    rw [show (PtrType.Ref .Mutable pointee).safePointee = some pointee from rfl]
    iexists elemSz, elemAl; ipureintro
    refine ⟨by unfold GlobalEnv.computeSize; rw [hpt_lay]; rfl,
            by unfold GlobalEnv.computeAlign; rw [hpt_lay]; rfl,
            hel_at.2.2.1, hne_el, hal_el, hinh⟩
  iintro Hpret
  iexists (callers ++ [caller_fr]), fr_ok; isplitr; · ipureintro; exact ⟨rfl, rfl⟩
  -- Step 2: optional Validate ret false
  let fr1 : StackFrame (BasicMem T) := { callee_fr with next_block := b_ok, next_stmt := 1 }
  rw [show ({ fr_ok with next_stmt := fr_ok.next_stmt + 1 } : StackFrame (BasicMem T)) = fr1 from rfl]
  ihave #Hlp_ret1 := localPlace_of_perm (fr := fr1) (by rw [hfn, ← hret_nm]; exact hfret) hsorted hperm0 (by simp) hret_eq $$ Hinfo_ret
  let pre1 : List Statement :=
    [.Assign (.Local ret) (.AddrOf (.Index (.Deref (.Load (.Local a0)) (.Slice tTy)) (.Load (.Local a1))) (.Ref .Mutable pointee))]
  iapply (lcfg_mem_opt_validate_local_ptr hwide γt γf TermPost tid _ (callers ++ [caller_fr]) fr1 up retagRet
    pre1 [] .Return .Regular xret refElTy id_ret ret_ptr.addr (Target.ptrSize T) (Target.ptrAlign T)
    (.Ptr p_elem.ptr)
    iprop(live_place_inbounds T p_slice ⟨xs.length * elemSz.raw⟩ ∗
      (∃ vs_c : List LLBCVal, (sliceHiTyRel H_T hsized).ownHiPlace γt p_slice xs (.slice vs_c)))
    (by simpa [pre1, List.append_assoc, hret_nm] using hbb_ok_fn) rfl
    (Thread.curFrame_append_singleton _ fr1 .Enabled up) hwf_ret
    (iwp_checkValueDerefLang_sliceElemOwn TermPost H_T hsized tid γt p_slice xs idx.toNat hlt hpt_lay))
  isplitr; · iexact Hlp_ret1
  isplitl [Hpret]; · unfold stackPlace; rw [← hret_eq]; iexact Hpret
  isplitl [Hsl']
  · isplitr; · iexact Hinb_sl
    iexists vs_next; iexact Hsl'
  iintro Hpret ⟨_, Hsl_ex⟩
  -- Step 3: slice_index_mut_itree + Return + split element focus + restoration wand
  iapply LCfgWP_fupd
  irevert Hwp_it; rw [slice_index_mut_itree_eq_pure xs idx hlt, wpWith_pure]; iintro Hwp_it
  imod Hwp_it with HΨ
  imodintro
  let fr2 : StackFrame (BasicMem T) := { callee_fr with next_block := b_ok, next_stmt := Int.ofNat 1 + (if retagRet then 1 else 0) }
  rw [show (callers ++ [caller_fr]) ++ [{ fr1 with next_stmt := Int.ofNat pre1.length + (if retagRet then 1 else 0) }] =
      callers ++ [caller_fr, fr2] by simp [fr1, fr2, pre1, List.append_assoc]]
  iapply (lcfg_mem_return_live_perm hwide γt γf TermPost tid _ caller_fr fr2 callers up _ nb ub
    caller_ret_ptr ret_ptr refElTy (.Ptr p_elem.ptr) id_ret (Target.ptrSize T) (Target.ptrAlign T)
    [(⟨mkName xa0⟩, p0), (⟨mkName xa1⟩, p1)]
    iprop(live_place_inbounds T p_slice ⟨xs.length * elemSz.raw⟩ ∗
      (∃ vs_c : List LLBCVal, (sliceHiTyRel H_T hsized).ownHiPlace γt p_slice xs (.slice vs_c)))
    hbb_ok_fn (by cases retagRet <;> rfl) rfl hpop (by rw [hfn, hret]; exact hfret)
    hsorted (by rw [hfn, hret, hret_nm]; exact hperm0) hprov_ret hlay_ret hwf_ret
    (iwp_checkValueDerefLang_sliceElemOwn TermPost H_T hsized tid γt p_slice xs idx.toNat hlt hpt_lay))
  isplitl [Hsl_ex]
  · isplitr; · iexact Hinb_sl
    iexact Hsl_ex
  isplitl [Htok_ret]; · iexact Htok_ret
  isplitl [Hpret]; · unfold stackPlace; rw [← hret_eq]; iexact Hpret
  isplitl [Htok0 Hp0 Htok1 Hp1]
  · simp only [listSep]
    isplitl [Htok0 Hp0]
    · iapply (live_local_slot_res_of_pts pc.env _ ⟨mkName xa0⟩ p0 id0 ptrSz ptrAl
        (.Ptr p_slice.ptr) refSlTy (by rw [hfn, ← ha0_nm]; exact hfa0)
        (by change (Ty.Ptr (.Ref .Mutable slPointee)).layout? T = _; unfold Ty.layout?; rfl) hprov0)
      iframe Htok0; unfold stackPlace; rw [← hp0_eq]; iexact Hp0
    isplitl [Htok1 Hp1]
    · iapply (live_local_slot_res_of_pts pc.env _ ⟨mkName xa1⟩ p1 id1 (Target.ptrSize T) ual
        (.Int idx.val) usizeTy (by rw [hfn, ← ha1_nm]; exact hfa1) hlay_u hprov1)
      iframe Htok1; unfold stackPlace; rw [← hp1_eq]; iexact Hp1
    itrivial
  isplitl [HdstU]; · iexact HdstU
  iintro ⟨_, %vs_ret, Hsl''⟩ HpoolF Hcaller_pts
  irevert Hsl''; dsimp only [sliceHiTyRel]; iintro Hsl''
  icases slice_ownHiPlace_meta_withSem H_T _ (sliceDirectBridge H_T hsized) γt p_slice xs vs_ret $$ Hsl'' with
    ⟨⟨%hvs_len, _⟩, Hsl''⟩
  have hiv : idx.toNat < vs_ret.length := hvs_len ▸ hlt
  icases (slice_ownHiPlace_index_acc_withSem H_T _ (sliceDirectBridge H_T hsized) γt p_slice xs vs_ret hiv) $$ Hsl'' with
    ⟨%hix, Hel_own, Hrestore_sl⟩
  ihave #Hinb_el := (live_place_inbounds_slice_elem p_slice elemSz xs.length idx.toNat hlt) $$ Hinb_sl
  iapply Hcont $$ %(.Ptr p_elem.ptr) %_ [] [Hpool_unsync Hel_own Hrestore_sl HΨ] HpoolF Hcaller_pts
  · ipureintro; exact thread_jumpToBlock_append_singleton callers caller_fr .Enabled up nb
  · iexists hix, (vs_ret[idx.toNat]'hiv)
    isplitr; · ipureintro; rfl
    iframe Hpool_unsync Hel_own Hinb_el HΨ
    iintro %a' %v' Hel'
    iexists (vs_ret.set idx.toNat v')
    iapply Hrestore_sl $$ %a' %v' Hel'

/-- Parametric `lfn_wp` specification proof for `<[T]>::index_mut(&mut [T], usize) -> &mut T` over any
    sized `H_T : HiTyRel` (including interior-mutable `Cell` / `SpinMutex`), covering both in-bounds
    element focus (`H_T.ownHiPlace` + `xs.set` restoration wand) and out-of-bounds panic
    (`TermE.term .Abort` → `TermPost .Abort`). -/
theorem sliceIndexMut_lfn_wp
    (hwide : Target.WidePtrWf T) (hptr8 : Target.ptrSize T = ⟨8⟩)
    (MSpecs : LLBCThreadId → MagicSpecs GF Eff)
    (TermPost : TerminationInfo → IProp GF)
    (H_T : HiTyRel T GF Eff pc) (hsized : H_T.semInterp.resolvedTy.pointee.layout.isSized = true)
    (hinh : H_T.semInterp.resolvedTy.pointee.inhabited = true)
    (func : Function) (ret a0 a1 : LocalName) (b0 b_ok b_abort : BbName)
    (cases : SpecMap Int BbName) (fallback : BbName)
    (hsw1 : (cases.get 1).getD fallback = b_ok) (hsw0 : (cases.get 0).getD fallback = b_abort)
    (xret xa0 xa1 : Nat) (retagRet : Bool)
    (hret_nm : ret = ⟨mkName xret⟩) (ha0_nm : a0 = ⟨mkName xa0⟩) (ha1_nm : a1 = ⟨mkName xa1⟩)
    (hwf : func.Wf T pc.env.prog) (hargs : func.args = [a0, a1]) (hret : func.ret = ret) (hstart : func.start = b0)
    (hfret : func.locals.get ret = some (.Ptr (.Ref .Mutable H_T.semInterp.resolvedTy.pointee)))
    (hfa0 : func.locals.get a0 = some (.Ptr (.Ref .Mutable (sliceHiTyRel H_T hsized).semInterp.resolvedTy.pointee)))
    (hfa1 : func.locals.get a1 = some (.Int (IntType.usizeTy T)))
    (hbb0 : func.blocks.get b0 = some ⟨[.Validate (.Local a0) true, .Validate (.Local a1) true],
      .Switch (.UnOp (.Cast (.Transmute (.Int ⟨.Unsigned, Size.fromBytesConst 1⟩)))
        (.BinOp (.Rel .Lt) (.Load (.Local a1)) (.UnOp .GetMetadata (.Load (.Local a0)))))
      cases fallback, .Regular⟩)
    (hbb_ok : func.blocks.get b_ok = some ⟨
      [.Assign (.Local ret) (.AddrOf (.Index (.Deref (.Load (.Local a0)) (.Slice H_T.semInterp.resolvedTy.ty)) (.Load (.Local a1))) (.Ref .Mutable H_T.semInterp.resolvedTy.pointee))] ++
      (if retagRet then [.Validate (.Local ret) false] else []), .Return, .Regular⟩)
    (hbb_abort : func.blocks.get b_abort = some ⟨[], .Intrinsic .Abort [] (.Local ret) none, .Regular⟩)
    (p_slice : MrPlace) (xs : List H_T.HiTy) (vs : List LLBCVal) (idx : Usize64)
    (Ψ : (H_T.HiTy × (H_T.HiTy → _root_.ITree.ITree (termE ⊕ₑ Eff) (List H_T.HiTy))) → IProp GF) :
    ⊢@{IProp GF}
      lfn_wp pc TermPost func (sliceIndexMutLFnSpec MSpecs TermPost H_T hsized p_slice xs vs idx Ψ) := by
  let _ := hptr8
  let pointee := H_T.semInterp.resolvedTy.pointee
  let slPointee := (sliceHiTyRel H_T hsized).semInterp.resolvedTy.pointee
  let refElTy := Ty.Ptr (.Ref .Mutable pointee)
  let refSlTy := Ty.Ptr (.Ref .Mutable slPointee)
  let usizeTy := Ty.Int (IntType.usizeTy T)
  let elemSz := sliceElemSz H_T hsized
  let elemAl := sliceElemAl H_T hsized
  let ptrSz := (Target.ptrSize T).mulNat 2
  let ptrAl := Target.ptrAlign T
  have helay : H_T.semInterp.resolvedTy.ty.layout? T = some (.Sized elemSz elemAl) := sliceElem_layout H_T hsized
  have hpt_lay : pointee.layout = .Sized elemSz elemAl := by
    have heq := H_T.semInterp.tyWf.layout_eq; change H_T.semInterp.resolvedTy.ty.layout? T = some pointee.layout at heq
    rw [helay] at heq; injection heq with h; exact h.symm
  have hwf_ret : refElTy.Wf T pc.env.prog := (Function.wf_locals_get hwf hfret).1
  have hwf_a0 : refSlTy.Wf T pc.env.prog := (Function.wf_locals_get hwf hfa0).1
  have hwf_u : usizeTy.Wf T pc.env.prog := (Function.wf_locals_get hwf hfa1).1
  have hno_u : usizeTy.hasNoSafePtrs = true := by simp [usizeTy, Ty.hasNoSafePtrs]
  have hlay_ret : refElTy.layout? T = some (.Sized (Target.ptrSize T) (Target.ptrAlign T)) := by
    change (Ty.Ptr (.Ref .Mutable pointee)).layout? T = _
    simp only [Ty.layout?, PtrType.metaKind, hpt_lay, LayoutStrategy.metaKind]; rfl
  have hlay_a0 : refSlTy.layout? T = some (.Sized ptrSz ptrAl) := by
    change (Ty.Ptr (.Ref .Mutable slPointee)).layout? T = _; unfold Ty.layout?; rfl
  obtain ⟨ual, hlay_u⟩ := usizeTy_layout?_ptrSize (T := T) (pc := pc) hwf_u
  iapply lfn_wp_of_LCfgWP emptyHiInstCtx TermPost func
  intro γt γf F tid callers caller_fr callee_fr nb ub caller_ret_ptr ret_ptr arg_ptrs args
    callee_ret_ty st up
  iintro %⟨hst, hret_ty, hfn, hpop, hnb, hns, hex, hperm, _, hlen2, hsorted⟩
    Hpre Hret_fr Hargs_fr HdstU Hcont
  subst hst; rw [hret, hfret] at hret_ty; cases hret_ty
  dsimp only [sliceIndexMutLFnSpec]
  icases Hpre with ⟨%⟨hargs_eq, hb_sl, hmeta_sl, hal_sl⟩, Hpool_unsync, Hsl, #Hinb_sl, Hwp_it⟩
  change args = [(.Ptr p_slice.ptr, refSlTy), (.Int idx.val, usizeTy)] at hargs_eq
  subst hargs_eq
  irevert Hsl; dsimp only [sliceHiTyRel]; iintro Hsl
  icases slice_ownHiPlace_meta_withSem H_T _ (sliceDirectBridge H_T hsized) γt p_slice xs vs $$ Hsl with
    ⟨⟨%hvs_len, %hsp_pure⟩, Hsl⟩
  have hsp_pure_xs : SlicePlacePure T p_slice (sliceElemAl H_T hsized) xs.length :=
    hvs_len ▸ hsp_pure
  have husize_cnt : (IntType.usizeTy T).canRepresent (Int.ofNat xs.length) = true := by
    simpa [SlicePlacePure] using hsp_pure_xs.2.2.2.2
  obtain ⟨p0, p1, hp_eq⟩ : ∃ p0 p1, arg_ptrs = [p0, p1] := by
    rcases arg_ptrs with _ | ⟨p0, _ | ⟨p1, _ | ⟨p2, _⟩⟩⟩ <;> simp at hlen2
    exact ⟨p0, p1, rfl⟩
  subst hp_eq
  icases live_frame_ret_pts_unpack pc.env callee_fr ret_ptr refElTy (Target.ptrSize T) (Target.ptrAlign T) hlay_ret $$
      Hret_fr with ⟨%id_ret, %⟨_, hprov_ret, _, _⟩, Htok_ret, Hun_ret⟩
  icases live_frame_args_pts_cons pc.env callee_fr func.args a0 [a1] hargs p0 [p1]
      (.Ptr p_slice.ptr, refSlTy) [(.Int idx.val, usizeTy)] $$ Hargs_fr with ⟨Harg0, Hrest_args⟩
  icases live_frame_args_pts_cons pc.env callee_fr [a1] a1 [] rfl p1 []
      (.Int idx.val, usizeTy) [] $$ Hrest_args with ⟨Harg1, _⟩
  icases live_frame_arg_pts_unpack pc.env callee_fr a0 p0 (.Ptr p_slice.ptr) refSlTy refSlTy
      ptrSz ptrAl (by rw [hfn]; exact hfa0) hlay_a0 $$ Harg0 with
    ⟨%id0, %⟨_, _, hprov0, _, _, _⟩, Htok0, Hp0⟩
  icases live_frame_arg_pts_unpack pc.env callee_fr a1 p1 (.Int idx.val) usizeTy usizeTy
      (Target.ptrSize T) ual (by rw [hfn]; exact hfa1) hlay_u $$ Harg1 with
    ⟨%id1, %⟨_, _, hprov1, _, _, _⟩, Htok1, Hp1⟩
  have hperm0 : List.Perm callee_fr.locals.entries [(⟨mkName xret⟩, ret_ptr), (⟨mkName xa0⟩, p0), (⟨mkName xa1⟩, p1)] := by
    simpa [hret, hargs, hret_nm, ha0_nm, ha1_nm] using hperm
  have hnb' : callee_fr.next_block = b0 := hnb.trans hstart
  have hfr_eq : callee_fr = { callee_fr with next_block := b0, next_stmt := 0 } := by
    rcases callee_fr with ⟨f, l, s, nb0, ns0, ex⟩; dsimp only at hnb' hns; subst hnb' hns; rfl
  rw [hfr_eq]
  have hbb0_fn : callee_fr.func.blocks.get b0 = some ⟨[.Validate (.Local a0) true, .Validate (.Local a1) true],
      .Switch (.UnOp (.Cast (.Transmute (.Int ⟨.Unsigned, Size.fromBytesConst 1⟩)))
        (.BinOp (.Rel .Lt) (.Load (.Local a1)) (.UnOp .GetMetadata (.Load (.Local a0)))))
      cases fallback, .Regular⟩ := by rw [hfn]; exact hbb0
  have hret_eq : ret_ptr = { addr := ret_ptr.addr, provenance := some (id_ret, ()) } := by
    cases ret_ptr; exact congrArg (ThinPointer.mk _) hprov_ret
  have hp0_eq : p0 = { addr := p0.addr, provenance := some (id0, ()) } := by
    cases p0; exact congrArg (ThinPointer.mk _) hprov0
  have hp1_eq : p1 = { addr := p1.addr, provenance := some (id1, ()) } := by
    cases p1; exact congrArg (ThinPointer.mk _) hprov1
  icases stackSlotTok_extract_info id_ret .Stack ret_ptr.addr (Target.ptrSize T) (Target.ptrAlign T) $$ Htok_ret with ⟨Htok_ret, #Hinfo_ret⟩
  icases stackSlotTok_extract_info id0 .Stack p0.addr ptrSz ptrAl $$ Htok0 with ⟨Htok0, #Hinfo0⟩
  icases stackSlotTok_extract_info id1 .Stack p1.addr (Target.ptrSize T) ual $$ Htok1 with ⟨Htok1, #Hinfo1⟩
  let fr0 : StackFrame (BasicMem T) := { callee_fr with next_block := b0, next_stmt := 0 }
  let fr1 : StackFrame (BasicMem T) := { callee_fr with next_block := b0, next_stmt := 1 }
  let fr2 : StackFrame (BasicMem T) := { callee_fr with next_block := b0, next_stmt := 2 }
  ihave #Hlp0 := localPlace_of_perm (fr := fr0) (by rw [hfn, ← ha0_nm]; exact hfa0) hsorted hperm0 (by simp) hp0_eq $$ Hinfo0
  ihave #Hlp1 := localPlace_of_perm (fr := fr1) (by rw [hfn, ← ha1_nm]; exact hfa1) hsorted hperm0 (by simp) hp1_eq $$ Hinfo1
  rw [show callers ++ [caller_fr, fr0] = (callers ++ [caller_fr]) ++ [fr0] by simp [List.append_assoc]]
  -- Step 1: Validate a0 true
  iapply (lcfg_mem_validate_local_ptr hwide γt γf TermPost tid _ (callers ++ [caller_fr]) fr0 up _
    xa0 true refSlTy id0 p0.addr ptrSz ptrAl (.Ptr p_slice.ptr)
    iprop(live_place_inbounds T p_slice ⟨xs.length * elemSz.raw⟩ ∗
      (∃ vs_c : List LLBCVal, (sliceHiTyRel H_T hsized).ownHiPlace γt p_slice xs (.slice vs_c)))
    hbb0_fn rfl (by simp [ha0_nm, SpecList.indexAtM, assertM, Option.unwrapM]; rfl)
    (Thread.curFrame_append_singleton _ fr0 .Enabled up) hwf_a0
    (iwp_checkValueDerefLang_sliceOwn TermPost H_T hsized tid γt p_slice xs hmeta_sl))
  inext; isplitr; · iexact Hlp0
  isplitl [Hp0]; · unfold stackPlace; rw [← hp0_eq]; iexact Hp0
  isplitl [Hsl]
  · isplitr; · iexact Hinb_sl
    iexists vs; dsimp only [sliceHiTyRel]; iexact Hsl
  iintro Hp0 ⟨_, Hsl_ex⟩
  -- Step 2: Validate a1 true
  rw [show ({ fr0 with next_stmt := fr0.next_stmt + 1 } : StackFrame (BasicMem T)) = fr1 from rfl]
  have hp1_eq_place : stackPlace id1 p1.addr = { ptr := p1.widen none, aligned := true } := by
    unfold stackPlace; rw [← hp1_eq]
  irevert Hp1; rw [← hp1_eq_place]; iintro Hp1
  icases live_place_pts_extract_val_valid pc.env (stackPlace id1 p1.addr) (.own 1) (.Int idx.val) usizeTy $$ Hp1 with
    ⟨Hp1, #Hvv_u⟩
  have hd_u : val_valid T pc.env (.Int idx.val) usizeTy ⊢
      WPi (embedLangStep tid (pc.env.checkValueDerefLang (.Int idx.val) usizeTy).run) @>
        langH T (threadWP pc.env TermPost) mrNoErr; ⊤ {{ fun () => val_valid T pc.env (.Int idx.val) usizeTy }} := by
    iintro #Hv
    ihave Hwp := iwp_checkValueDerefLang_of_noSafePtrs (threadWP pc.env TermPost) mrNoErr tid (Ms := ⊤)
      pc.env (.Int idx.val) usizeTy hno_u $$ Hv
    iapply wpi_wand $$ Hwp; iintro %u _; cases u; iexact Hv
  iapply (lcfg_mem_validate_local_ptr hwide γt γf TermPost tid _ (callers ++ [caller_fr]) fr1 up _
    xa1 true usizeTy id1 p1.addr (Target.ptrSize T) ual (.Int idx.val) (val_valid T pc.env (.Int idx.val) usizeTy)
    hbb0_fn rfl (by simp [ha1_nm, SpecList.indexAtM, assertM, Option.unwrapM]; rfl)
    (Thread.curFrame_append_singleton _ fr1 .Enabled up) hwf_u hd_u)
  inext; isplitr; · iexact Hlp1
  isplitl [Hp1]; · iexact Hp1
  isplitr; · iexact Hvv_u
  iintro Hp1 _
  -- Step 3: Switch on idx < xs.length
  rw [show ({ fr1 with next_stmt := fr1.next_stmt + 1 } : StackFrame (BasicMem T)) = fr2 from rfl]
  let th2 : Thread (BasicMem T) := { stack := (callers ++ [caller_fr]) ++ [fr2], state := .Enabled, unwind_payloads := up }
  ihave #Hlp0_2 := localPlace_of_perm (fr := fr2) (by rw [hfn, ← ha0_nm]; exact hfa0) hsorted hperm0 (by simp) hp0_eq $$ Hinfo0
  ihave #Hlp1_2 := localPlace_of_perm (fr := fr2) (by rw [hfn, ← ha1_nm]; exact hfa1) hsorted hperm0 (by simp) hp1_eq $$ Hinfo1
  let fr_ab : StackFrame (BasicMem T) := { callee_fr with next_block := b_abort, next_stmt := 0 }
  ihave #Hlp_ab := localPlace_of_perm (fr := fr_ab) (by rw [hfn, ← hret_nm]; exact hfret) hsorted hperm0 (by simp) hret_eq $$ Hinfo_ret
  let D_sl : IProp GF := iprop(live_place_inbounds T p_slice ⟨xs.length * elemSz.raw⟩ ∗
    (∃ vs_c : List LLBCVal, (sliceHiTyRel H_T hsized).ownHiPlace γt p_slice xs (.slice vs_c)))
  let scrut_sw : ValueExpr := .UnOp (.Cast (.Transmute (.Int ⟨.Unsigned, Size.fromBytesConst 1⟩)))
    (.BinOp (.Rel .Lt) (.Load (.Local ⟨mkName xa1⟩)) (.UnOp .GetMetadata (.Load (.Local ⟨mkName xa0⟩))))
  let Hk_spec : IProp GF := iprop(∀ ret_val caller_th',
    ⌜({ stack := callers ++ [caller_fr], state := .Enabled, unwind_payloads := up } :
      Thread (BasicMem T)).jumpToBlock nb = .ret caller_th'⌝ -∗
    (sliceIndexMutLFnSpec MSpecs TermPost H_T hsized p_slice xs vs idx Ψ).Post γt ret_val -∗
    NaPool γt F -∗
    live_place_pts T pc.env { ptr := caller_ret_ptr.widen none, aligned := true } (.own 1) ret_val refElTy -∗
    threadWP pc.env TermPost tid caller_th')
  let P_sw : IProp GF := iprop(
    localPlace T fr2 xa0 id0 p0.addr refSlTy ptrSz ptrAl ∗
    localPlace T fr2 xa1 id1 p1.addr usizeTy (Target.ptrSize T) ual ∗
    localPlace T fr_ab xret id_ret ret_ptr.addr refElTy (Target.ptrSize T) (Target.ptrAlign T) ∗
    live_place_pts T pc.env (stackPlace id0 p0.addr) (.own 1) (.Ptr p_slice.ptr) refSlTy ∗
    live_place_pts T pc.env (stackPlace id1 p1.addr) (.own 1) (.Int idx.val) usizeTy ∗
    D_sl ∗
    stackSlotTok T id_ret .Stack ret_ptr.addr (Target.ptrSize T) (Target.ptrAlign T) ∗
    live_place_pts_uninit T pc.env { ptr := ret_ptr.widen none, aligned := true } (.own 1) refElTy ∗
    stackSlotTok T id0 .Stack p0.addr ptrSz ptrAl ∗
    stackSlotTok T id1 .Stack p1.addr (Target.ptrSize T) ual ∗
    wpWith (MSpecs γt) ⊤ TermPost (slice_index_mut_itree xs idx) Ψ ∗
    live_place_pts_uninit T pc.env { ptr := caller_ret_ptr.widen none, aligned := true } (.own 1) refElTy ∗
    NaPool γt (↑unsyncN) ∗
    Hk_spec)
  iapply (lcfg_switch_val emptyHiInstCtx γt γf TermPost tid (fun _ _ => iprop(False))
    (callers ++ [caller_fr]) fr2 up _ scrut_sw cases fallback
    hbb0_fn rfl (by simp [scrut_sw, ha0_nm, ha1_nm]) P_sw ?_)
  · iintro ⟨#Hlp0_2, #Hlp1_2, #Hlp_ab, Hp0, Hp1, HD_sl, Htok_ret, Hun_ret, Htok0, Htok1, Hwp_it, HdstU, Hpool_unsync, Hcont⟩
    ihave Hcond := slice_index_cond_lval TermPost γt γf F tid th2 fr2 xa0 xa1 id0 id1 p0.addr p1.addr
        slPointee .Mutable ual p_slice xs.length idx D_sl
        (Thread.curFrame_append_singleton _ fr2 .Enabled up) hwf_a0 hwf_u hno_u rfl hmeta_sl husize_cnt
        (iwp_checkValueDerefLang_sliceOwn TermPost H_T hsized tid γt p_slice xs hmeta_sl) $$
        Hlp0_2 Hlp1_2 [Hp0] Hp1 HD_sl
    · unfold stackPlace; rw [← hp0_eq]; iexact Hp0
    iapply (LValWP_wand emptyHiInstCtx γt γf (threadWP pc.env TermPost) mrNoErr tid) $$
      [Htok_ret Hun_ret Htok0 Htok1 Hwp_it HdstU Hpool_unsync Hcont] Hcond
    iintro %val %_ ⟨%hval, Hp0, Hp1, ⟨#Hinb_sl', Hsl_ex⟩⟩
    by_cases hlt : idx.toNat < xs.length
    · simp only [hlt, _root_.decide_true, ↓reduceIte] at hval
      have hjmp : th2.jumpToBlock ((cases.get 1).getD fallback) =
          .ret { stack := (callers ++ [caller_fr]) ++ [{ callee_fr with next_block := b_ok, next_stmt := 0 }],
                 state := .Enabled, unwind_payloads := up } := by
        rw [hsw1]; exact thread_jumpToBlock_append_singleton (callers ++ [caller_fr]) fr2 .Enabled up b_ok
      iexists 1, { stack := (callers ++ [caller_fr]) ++ [{ callee_fr with next_block := b_ok, next_stmt := 0 }],
                   state := .Enabled, unwind_payloads := up }
      isplitr; · ipureintro; exact ⟨hval, hjmp, rfl⟩
      iapply (sliceIndexMut_ok_lcfg hwide MSpecs TermPost H_T hsized hinh γt γf F tid callers caller_fr callee_fr
        nb ub caller_ret_ptr ret_ptr p0 p1 up func ret a0 a1 b_ok xret xa0 xa1 retagRet id_ret id0 id1 ual
        p_slice xs idx Ψ hlt hret_nm ha0_nm ha1_nm hret hfret hfa0 hfa1 hfn hpop hbb_ok
        hmeta_sl hal_sl hb_sl hsp_pure_xs hret_eq hp0_eq hp1_eq hprov_ret hprov0 hprov1 hsorted hperm0 hlay_u hwf) $$
        Htok_ret [Hun_ret] Htok0 Hp0 Htok1 Hp1 Hsl_ex Hinb_sl' Hwp_it HdstU Hpool_unsync [Hcont]
      · unfold stackPlace; rw [← hret_eq]; iexact Hun_ret
      · irevert Hcont; dsimp only [Hk_spec, sliceIndexMutLFnSpec, sliceHiTyRel]; iintro Hcont; iexact Hcont
    · have hoob : xs.length ≤ idx.toNat := Nat.le_of_not_lt hlt
      simp only [hlt, _root_.decide_false] at hval
      have hjmp : th2.jumpToBlock ((cases.get 0).getD fallback) =
          .ret { stack := (callers ++ [caller_fr]) ++ [fr_ab], state := .Enabled, unwind_payloads := up } := by
        rw [hsw0]; exact thread_jumpToBlock_append_singleton (callers ++ [caller_fr]) fr2 .Enabled up b_abort
      iexists 0, { stack := (callers ++ [caller_fr]) ++ [fr_ab], state := .Enabled, unwind_payloads := up }
      isplitr; · ipureintro; exact ⟨hval, hjmp, rfl⟩
      iapply LCfgWP_fupd
      irevert Hwp_it; rw [slice_index_mut_itree_eq_abort xs idx hoob, wpWith_term_eq]; iintro Hterm
      imod Hterm with Hterm
      imodintro
      iapply (slice_oob_abort_lcfg TermPost γt γf F tid (callers ++ [caller_fr]) fr_ab up
        xret id_ret ret_ptr refElTy (Target.ptrSize T) (Target.ptrAlign T)
        ⟨[], .Intrinsic .Abort [] (.Local ret) none, .Regular⟩
        (Thread.curFrame_append_singleton _ fr_ab .Enabled up) (by rw [hfn]; exact hbb_abort) rfl (by rw [hret_nm])) $$
        Hlp_ab Hterm
  · inext; dsimp only [P_sw, Hk_spec, D_sl]
    isplitr; · iexact Hlp0_2
    isplitr; · iexact Hlp1_2
    isplitr; · iexact Hlp_ab
    isplitl [Hp0]; · unfold stackPlace; rw [← hp0_eq]; iexact Hp0
    isplitl [Hp1]; · iexact Hp1
    isplitl [Hsl_ex]
    · isplitr; · iexact Hinb_sl
      iexact Hsl_ex
    iframe Htok_ret Hun_ret Htok0 Htok1 Hwp_it HdstU Hpool_unsync
    dsimp only [Hk_spec, sliceIndexMutLFnSpec, sliceHiTyRel, refElTy, slPointee, pointee]
    iexact Hcont

end SliceIndexWP

/-! ## Section 4: `core::slice::from_raw_parts` & `from_raw_parts_mut` `lfn_wp` Wrappers + Canaries -/

section SliceFromRawPartsWP

variable {T : Type} [Target T] {hlc : HasLC} {GF : BundledGFunctors}
  [InvGS_gen hlc GF] [BasicMemGS T GF] [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF]
  [LLBCBaseGS GF] {Eff : _root_.ITree.Effect.{0}} {pc : ProgCtx T}

/-- Lift `StdCoreShimsWP.live_fn_spec_from_raw_parts_mut` (`core::ptr::from_raw_parts{,_mut}`)
    to `sliceFromRawPartsLFnSpec` over arbitrary sized `H_T : HiTyRel`. -/
theorem ptrSliceFromRawParts_lfn_wp
    (hwide : Target.WidePtrWf T) (TermPost : TerminationInfo → IProp GF)
    (MSpecs : LLBCThreadId → MagicSpecs GF Eff)
    (H_T : HiTyRel T GF Eff pc) (hsized : H_T.semInterp.resolvedTy.pointee.layout.isSized = true)
    (func : Function) (ret a0 a1 t3 t4 : LocalName) (b0 : BbName) (in_ptr_ty : PtrType)
    (q : Qp) (ptr : MrPtr) (xs : List H_T.HiTy) (ws : List (LLBCVal × H_T.ShrWit))
    (len : Usize64) (Ψ : List H_T.HiTy → IProp GF)
    (hin_mk : in_ptr_ty.metaKind = .None) (hin_safe : in_ptr_ty.safePointee = none)
    (hwf : func.Wf T pc.env.prog) (hargs : func.args = [a0, a1]) (hret : func.ret = ret) (hstart : func.start = b0)
    (hdist_3r : t3 ≠ ret) (hdist_3a0 : t3 ≠ a0) (hdist_3a1 : t3 ≠ a1)
    (hdist_4r : t4 ≠ ret) (hdist_4a0 : t4 ≠ a0) (hdist_4a1 : t4 ≠ a1) (hdist_43 : t4 ≠ t3)
    (hfret : func.locals.get ret = some (.Ptr (.Raw .ElementCount)))
    (hfa0 : func.locals.get a0 = some (.Ptr in_ptr_ty))
    (hfa1 : func.locals.get a1 = some (.Int (IntType.usizeTy T)))
    (hft3 : func.locals.get t3 = some (.Ptr in_ptr_ty))
    (hft4 : func.locals.get t4 = some (.Int (IntType.usizeTy T)))
    (hbb0 : func.blocks.get b0 = some ⟨[.Validate (.Local a0) true, .Validate (.Local a1) true,
       .StorageLive t3, .Assign (.Local t3) (.Load (.Local a0)), .StorageLive t4, .Assign (.Local t4) (.Load (.Local a1)),
       .Assign (.Local ret) (.BinOp (.ConstructWidePointer (.Raw .ElementCount)) (.Load (.Local t3)) (.Load (.Local t4))),
       .StorageDead t4, .StorageDead t3], .Return, .Regular⟩) :
    ⊢@{IProp GF}
      lfn_wp pc TermPost func (sliceFromRawPartsLFnSpec MSpecs TermPost H_T hsized in_ptr_ty q ptr xs ws len Ψ) := by
  let elemSz := sliceElemSz H_T hsized
  let p_slice : MrPlace := { ptr := ptr.thin_pointer.widen (some (.ElementCount (Int.ofNat xs.length))), aligned := true }
  iapply (lfn_wp_of_pure_live_fn_spec TermPost func
    (fun args => args = [(.Ptr (ptr.thin_pointer.widen none), .Ptr in_ptr_ty), (.Int (Int.ofNat xs.length), .Int (IntType.usizeTy T))] ∧
      SpecInt.inBounds ptr.thin_pointer.addr .Unsigned (Target.ptrSize T) = true ∧
      (IntType.usizeTy T).canRepresent (Int.ofNat xs.length) = true)
    (fun rv => rv = .Ptr p_slice.ptr)
    (fun γt => iprop(NaPool γt (↑unsyncN) ∗
      (sliceHiTyRel H_T hsized).shrHiPlace γt q p_slice xs (ws.map Prod.snd) (.slice (ws.map Prod.fst)) ∗
      live_place_inbounds T p_slice ⟨xs.length * elemSz.raw⟩ ∗
      ((sliceHiTyRel H_T hsized).shrHiPlace γt q p_slice xs (ws.map Prod.snd) (.slice (ws.map Prod.fst)) -∗
        ([∗list] i ↦ pair ∈ xs.zip ws,
          H_T.shrHiPlace γt q (sliceRawElemPlace ptr elemSz i) pair.1 pair.2.2 pair.2.1)) ∗
      Ψ xs)))
  · intro γt args; dsimp only [sliceFromRawPartsLFnSpec]
    iintro ⟨%⟨hargs_eq, hlen, hwlen, hhdr, hb⟩, Hpool, Helems, #Hinb, Hwp_it⟩
    have hval_eq : len.val = Int.ofNat xs.length := by rw [usize64_val_eq_toNat, hlen]
    icases (sliceRawArrayShr_to_sliceShrHiPlace H_T hsized γt q ptr xs ws hwlen hhdr) $$ Helems with ⟨Hsl, Hback⟩
    irevert Hwp_it; rw [slice_from_raw_parts_itree_eq_pure xs len (by omega), hlen, List.take_length, wpWith_pure]; iintro Hwp_it
    imod Hwp_it with HΨ; imodintro
    isplitr; · ipureintro; exact ⟨by rw [← hval_eq]; exact hargs_eq, hb.2.1, hhdr.2.2⟩
    iframe Hpool Hsl Hinb Hback HΨ
  · intro γt rv; dsimp only [sliceFromRawPartsLFnSpec]
    iintro ⟨%hrv, Hpool, Hsl, #Hinb, Hback, HΨ⟩; imodintro
    isplitr; · ipureintro; exact hrv
    iframe Hpool Hsl Hinb Hback HΨ
  · exact LLBC.Showcases.live_fn_spec_from_raw_parts_mut hwide pc.env TermPost func ret a0 a1 t3 t4 b0
      in_ptr_ty ptr.thin_pointer (Int.ofNat xs.length) hin_mk hin_safe hwf hargs hret hstart
      hdist_3r hdist_3a0 hdist_3a1 hdist_4r hdist_4a0 hdist_4a1 hdist_43 hfret hfa0 hfa1 hft3 hft4 hbb0

/-- Lift `StdCoreShimsWP.live_fn_spec_from_raw_parts_mut` (`core::ptr::from_raw_parts_mut`)
    to `sliceFromRawPartsMutLFnSpec` over arbitrary sized `H_T : HiTyRel`. -/
theorem ptrSliceFromRawPartsMut_lfn_wp
    (hwide : Target.WidePtrWf T) (TermPost : TerminationInfo → IProp GF)
    (MSpecs : LLBCThreadId → MagicSpecs GF Eff)
    (H_T : HiTyRel T GF Eff pc) (hsized : H_T.semInterp.resolvedTy.pointee.layout.isSized = true)
    (func : Function) (ret a0 a1 t3 t4 : LocalName) (b0 : BbName) (in_ptr_ty : PtrType)
    (ptr : MrPtr) (xs : List H_T.HiTy) (len : Usize64) (Ψ : List H_T.HiTy → IProp GF)
    (hin_mk : in_ptr_ty.metaKind = .None) (hin_safe : in_ptr_ty.safePointee = none)
    (hwf : func.Wf T pc.env.prog) (hargs : func.args = [a0, a1]) (hret : func.ret = ret) (hstart : func.start = b0)
    (hdist_3r : t3 ≠ ret) (hdist_3a0 : t3 ≠ a0) (hdist_3a1 : t3 ≠ a1)
    (hdist_4r : t4 ≠ ret) (hdist_4a0 : t4 ≠ a0) (hdist_4a1 : t4 ≠ a1) (hdist_43 : t4 ≠ t3)
    (hfret : func.locals.get ret = some (.Ptr (.Raw .ElementCount)))
    (hfa0 : func.locals.get a0 = some (.Ptr in_ptr_ty))
    (hfa1 : func.locals.get a1 = some (.Int (IntType.usizeTy T)))
    (hft3 : func.locals.get t3 = some (.Ptr in_ptr_ty))
    (hft4 : func.locals.get t4 = some (.Int (IntType.usizeTy T)))
    (hbb0 : func.blocks.get b0 = some ⟨[.Validate (.Local a0) true, .Validate (.Local a1) true,
       .StorageLive t3, .Assign (.Local t3) (.Load (.Local a0)), .StorageLive t4, .Assign (.Local t4) (.Load (.Local a1)),
       .Assign (.Local ret) (.BinOp (.ConstructWidePointer (.Raw .ElementCount)) (.Load (.Local t3)) (.Load (.Local t4))),
       .StorageDead t4, .StorageDead t3], .Return, .Regular⟩) :
    ⊢@{IProp GF}
      lfn_wp pc TermPost func (sliceFromRawPartsMutLFnSpec MSpecs TermPost H_T hsized in_ptr_ty ptr xs len Ψ) := by
  let elemSz := sliceElemSz H_T hsized
  let p_slice : MrPlace := { ptr := ptr.thin_pointer.widen (some (.ElementCount (Int.ofNat xs.length))), aligned := true }
  iapply (lfn_wp_of_pure_live_fn_spec TermPost func
    (fun args => args = [(.Ptr (ptr.thin_pointer.widen none), .Ptr in_ptr_ty), (.Int (Int.ofNat xs.length), .Int (IntType.usizeTy T))] ∧
      SpecInt.inBounds ptr.thin_pointer.addr .Unsigned (Target.ptrSize T) = true ∧
      (IntType.usizeTy T).canRepresent (Int.ofNat xs.length) = true)
    (fun rv => rv = .Ptr p_slice.ptr)
    (fun γt => iprop(NaPool γt (↑unsyncN) ∗ (∃ vs : List LLBCVal, ⌜vs.length = xs.length⌝ ∗
      (sliceHiTyRel H_T hsized).ownHiPlace γt p_slice xs (.slice vs) ∗
      (∀ (xs' : List H_T.HiTy) (vs' : List LLBCVal), (sliceHiTyRel H_T hsized).ownHiPlace γt p_slice xs' (.slice vs') -∗
        ⌜xs'.length = xs.length⌝ ∗ ([∗list] i ↦ x_i ∈ xs', iprop(∃ v_i : LLBCVal, H_T.ownHiPlace γt (sliceRawElemPlace ptr elemSz i) x_i v_i)))) ∗
      live_place_inbounds T p_slice ⟨xs.length * elemSz.raw⟩ ∗ Ψ xs)))
  · intro γt args; dsimp only [sliceFromRawPartsMutLFnSpec]
    iintro ⟨%⟨hargs_eq, hlen, hhdr, hb⟩, Hpool, Helems, #Hinb, Hwp_it⟩
    have hval_eq : len.val = Int.ofNat xs.length := by rw [usize64_val_eq_toNat, hlen]
    icases (sliceRawArrayOwn_to_sliceOwnHiPlace H_T hsized γt ptr xs hhdr) $$ Helems with ⟨%vs, %hvlen, Hsl, Hback⟩
    irevert Hwp_it; rw [slice_from_raw_parts_itree_eq_pure xs len (by omega), hlen, List.take_length, wpWith_pure]; iintro Hwp_it
    imod Hwp_it with HΨ; imodintro
    isplitr; · ipureintro; exact ⟨by rw [← hval_eq]; exact hargs_eq, hb.2.1, hhdr.2.2⟩
    iframe Hpool Hinb HΨ; iexists vs; isplitr; · ipureintro; exact hvlen
    iframe Hsl Hback
  · intro γt rv; dsimp only [sliceFromRawPartsMutLFnSpec]
    iintro ⟨%hrv, Hpool, ⟨%vs, %hvlen, Hsl, Hback⟩, #Hinb, HΨ⟩; imodintro
    iexists vs; isplitr; · ipureintro; exact ⟨hrv, hvlen⟩
    iframe Hpool Hsl Hinb Hback HΨ
  · exact LLBC.Showcases.live_fn_spec_from_raw_parts_mut hwide pc.env TermPost func ret a0 a1 t3 t4 b0
      in_ptr_ty ptr.thin_pointer (Int.ofNat xs.length) hin_mk hin_safe hwf hargs hret hstart
      hdist_3r hdist_3a0 hdist_3a1 hdist_4r hdist_4a0 hdist_4a1 hdist_43 hfret hfa0 hfa1 hft3 hft4 hbb0

/-- Lift `StdCoreShimsWP.live_fn_spec_slice_from_raw_parts_mut` (4-BB `core::ptr::slice_from_raw_parts{,_mut}`)
    to `sliceFromRawPartsMutLFnSpec` (and `sliceFromRawPartsLFnSpec` via the shared shim). -/
theorem sliceFromRawPartsMut_shim_lfn_wp
    (hwide : Target.WidePtrWf T) (TermPost : TerminationInfo → IProp GF)
    (MSpecs : LLBCThreadId → MagicSpecs GF Eff)
    (H_T : HiTyRel T GF Eff pc) (hsized : H_T.semInterp.resolvedTy.pointee.layout.isSized = true)
    (func calleeFn : Function) (calleeName : FnName) (ret a0 a1 t3 t4 c0 c1 : LocalName)
    (b0 b1 b2 b3 : BbName) (in_ptr_ty : PtrType) (b3_stmts : List Statement)
    (ptr : MrPtr) (xs : List H_T.HiTy) (len : Usize64) (Ψ : List H_T.HiTy → IProp GF)
    (hin_mk : in_ptr_ty.metaKind = .None) (hin_safe : in_ptr_ty.safePointee = none)
    (hwf : func.Wf T pc.env.prog) (hargs : func.args = [a0, a1]) (hret : func.ret = ret) (hstart : func.start = b0)
    (hdist_3r : t3 ≠ ret) (hdist_3a0 : t3 ≠ a0) (hdist_3a1 : t3 ≠ a1)
    (hdist_4r : t4 ≠ ret) (hdist_4a0 : t4 ≠ a0) (hdist_4a1 : t4 ≠ a1) (hdist_43 : t4 ≠ t3)
    (hfret : func.locals.get ret = some (.Ptr (.Raw .ElementCount)))
    (hfa0 : func.locals.get a0 = some (.Ptr in_ptr_ty))
    (hfa1 : func.locals.get a1 = some (.Int (IntType.usizeTy T)))
    (hft3 : func.locals.get t3 = some (.Ptr in_ptr_ty))
    (hft4 : func.locals.get t4 = some (.Int (IntType.usizeTy T)))
    (hbb0 : func.blocks.get b0 = some ⟨[.Validate (.Local a0) true, .Validate (.Local a1) true,
       .StorageLive t3, .Assign (.Local t3) (.Load (.Local a0)), .StorageLive t4, .Assign (.Local t4) (.Load (.Local a1))],
      .Call (.Constant (.FnPointer calleeName) (.Ptr .FnPtr)) func.calling_convention [.InPlace (.Local t3), .InPlace (.Local t4)] (.Local ret) (some b3) (some b2), .Regular⟩)
    (hbb3 : func.blocks.get b3 = some ⟨b3_stmts, .Goto b1, .Regular⟩)
    (hb3 : b3_stmts = [] ∨ b3_stmts = [.Validate (.Local ret) false])
    (hbb1 : func.blocks.get b1 = some ⟨[.StorageDead t4, .StorageDead t3], .Return, .Regular⟩)
    (calleePtr : ThinPointer (BasicProvenance Unit))
    (hPtr : pc.env.fn_ptrs.get calleeName = some calleePtr)
    (hFrom : (pc.env.fnFromPtr (.Ptr (calleePtr.widen none))).run = .ret (.ok calleeFn))
    (hWf : Function.Wf T calleeFn pc.env.prog) (hLoc : calleeFn.localsValidSize T = true)
    (hConv : func.calling_convention = calleeFn.calling_convention)
    (hCRet : calleeFn.locals.get calleeFn.ret = some (.Ptr (.Raw .ElementCount)))
    (hCArgs : calleeFn.args = [c0, c1])
    (hCA0 : calleeFn.locals.get c0 = some (.Ptr in_ptr_ty))
    (hCA1 : calleeFn.locals.get c1 = some (.Int (IntType.usizeTy T))) :
    live_fn_spec pc.env TermPost calleeFn
        (fun args => iprop(⌜args = [(.Ptr (ptr.thin_pointer.widen none), .Ptr in_ptr_ty), (.Int (Int.ofNat xs.length), .Int (IntType.usizeTy T))] ∧
          SpecInt.inBounds ptr.thin_pointer.addr .Unsigned (Target.ptrSize T) = true ∧
          (IntType.usizeTy T).canRepresent (Int.ofNat xs.length) = true⌝))
        (fun rv => iprop(⌜rv = .Ptr (ptr.thin_pointer.widen (some (.ElementCount (Int.ofNat xs.length))))⌝))
      ⊢@{IProp GF}
      lfn_wp pc TermPost func (sliceFromRawPartsMutLFnSpec MSpecs TermPost H_T hsized in_ptr_ty ptr xs len Ψ) := by
  let elemSz := sliceElemSz H_T hsized
  let p_slice : MrPlace := { ptr := ptr.thin_pointer.widen (some (.ElementCount (Int.ofNat xs.length))), aligned := true }
  iintro #Hcal
  iapply (lfn_wp_of_pure_live_fn_spec TermPost func
    (fun args => args = [(.Ptr (ptr.thin_pointer.widen none), .Ptr in_ptr_ty), (.Int (Int.ofNat xs.length), .Int (IntType.usizeTy T))] ∧
      SpecInt.inBounds ptr.thin_pointer.addr .Unsigned (Target.ptrSize T) = true ∧
      (IntType.usizeTy T).canRepresent (Int.ofNat xs.length) = true)
    (fun rv => rv = .Ptr p_slice.ptr)
    (fun γt => iprop(NaPool γt (↑unsyncN) ∗ (∃ vs : List LLBCVal, ⌜vs.length = xs.length⌝ ∗
      (sliceHiTyRel H_T hsized).ownHiPlace γt p_slice xs (.slice vs) ∗
      (∀ (xs' : List H_T.HiTy) (vs' : List LLBCVal), (sliceHiTyRel H_T hsized).ownHiPlace γt p_slice xs' (.slice vs') -∗
        ⌜xs'.length = xs.length⌝ ∗ ([∗list] i ↦ x_i ∈ xs', iprop(∃ v_i : LLBCVal, H_T.ownHiPlace γt (sliceRawElemPlace ptr elemSz i) x_i v_i)))) ∗
      live_place_inbounds T p_slice ⟨xs.length * elemSz.raw⟩ ∗ Ψ xs)))
  · intro γt args; dsimp only [sliceFromRawPartsMutLFnSpec]
    iintro ⟨%⟨hargs_eq, hlen, hhdr, hb⟩, Hpool, Helems, #Hinb, Hwp_it⟩
    have hval_eq : len.val = Int.ofNat xs.length := by rw [usize64_val_eq_toNat, hlen]
    icases (sliceRawArrayOwn_to_sliceOwnHiPlace H_T hsized γt ptr xs hhdr) $$ Helems with ⟨%vs, %hvlen, Hsl, Hback⟩
    irevert Hwp_it; rw [slice_from_raw_parts_itree_eq_pure xs len (by omega), hlen, List.take_length, wpWith_pure]; iintro Hwp_it
    imod Hwp_it with HΨ; imodintro
    isplitr; · ipureintro; exact ⟨by rw [← hval_eq]; exact hargs_eq, hb.2.1, hhdr.2.2⟩
    iframe Hpool Hinb HΨ; iexists vs; isplitr; · ipureintro; exact hvlen
    iframe Hsl Hback
  · intro γt rv; dsimp only [sliceFromRawPartsMutLFnSpec]
    iintro ⟨%hrv, Hpool, ⟨%vs, %hvlen, Hsl, Hback⟩, #Hinb, HΨ⟩; imodintro
    iexists vs; isplitr; · ipureintro; exact ⟨hrv, hvlen⟩
    iframe Hpool Hsl Hinb Hback HΨ
  · iapply LLBC.Showcases.live_fn_spec_slice_from_raw_parts_mut hwide pc.env TermPost func calleeFn calleeName
      ret a0 a1 t3 t4 c0 c1 b0 b1 b2 b3 in_ptr_ty ptr.thin_pointer (Int.ofNat xs.length) b3_stmts
      hin_mk hin_safe hwf hargs hret hstart hdist_3r hdist_3a0 hdist_3a1 hdist_4r hdist_4a0 hdist_4a1 hdist_43
      hfret hfa0 hfa1 hft3 hft4 hbb0 hbb3 hb3 hbb1 calleePtr hPtr hFrom hWf hLoc hConv hCRet hCArgs hCA0 hCA1
    iexact Hcal

end SliceFromRawPartsWP

/-! ## Section 5: Silent Kernel Sanity Canaries (`0` Banned Tokens) -/

section SliceOpsCanaries

private theorem canary_slice_len_itree_nat {Eff : _root_.ITree.Effect.{0}}
    (lay : RustLayout) (xs : List Nat) (hn : xs.length < 2 ^ 64) :
    ∃ n : Usize64, n.toNat = xs.length ∧ (slice_len_itree lay xs : _root_.ITree.ITree (termE ⊕ₑ Eff) Usize64) = pure n :=
  let ⟨n, h1, _, h3⟩ := slice_len_itree_eq_pure (Eff := Eff) lay xs hn; ⟨n, h1, h3⟩

private theorem canary_slice_index_mut_itree_inBounds {Eff : _root_.ITree.Effect.{0}}
    (xs : List Nat) (idx : Usize64) (h : idx.toNat < xs.length) :
    (slice_index_mut_itree xs idx : _root_.ITree.ITree (termE ⊕ₑ Eff) (Nat × (Nat → _root_.ITree.ITree (termE ⊕ₑ Eff) (List Nat)))) =
      pure (xs[idx.toNat]'h, fun v' => pure (xs.set idx.toNat v')) :=
  slice_index_mut_itree_eq_pure xs idx h

private theorem canary_slice_index_mut_itree_oob {Eff : _root_.ITree.Effect.{0}}
    (xs : List Nat) (idx : Usize64) (h : xs.length ≤ idx.toNat) :
    (slice_index_mut_itree xs idx : _root_.ITree.ITree (termE ⊕ₑ Eff) (Nat × (Nat → _root_.ITree.ITree (termE ⊕ₑ Eff) (List Nat)))) =
      TermE.term .Abort :=
  slice_index_mut_itree_eq_abort xs idx h

end SliceOpsCanaries

end Aeneas.Stdlib

