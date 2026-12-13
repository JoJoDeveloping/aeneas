/-
  Core Layer-1 `ITree` Models, Byte-Relocation Engine, `RawVecInner::grow_amortized`,
  and Three-Path `Vec::push` `LFnSpec` / `lfn_spec` (`Aeneas.Stdlib.VecGrowAndPushWPCore`).

  Wave-4A module (`M70a`) matching `AENEAS_LLBC_PORT_PLAN.md` §3.4 (`L308-425`), §5.1 (`L598-608`),
  and §9 (`D3`, `P0-G`, `P0-4`), strictly isolated from `OwnVal*`, `OwnState*`, and `VecCoreWPCore`:
  - **Section 1**: Layer-1 `RawVec::grow_amortized` Bound (`minNonZeroCap`, `vecPushSafeBound`,
      `growAmortizedCap`), usize/isize arithmetic bounds, and `vec_push_itree` `wpWith` / `wp` rules.
  - **Section 2**: `NaPool γt (↑unsyncN)`-absorbing lifting combinators, `liveSlicePtsUninit`
      allocation/element-slot conversions, and `rawByteTy` byte-pts <-> `live_place_pts` bridges.
  - **Section 3**: Layer-2 Raw-Byte Element Relocation Engine (`SemCtx.empty`) over
      `SemInterpRawOk` (`VecElemRawResidue`, `vecNonZstElems_to_liveSlicePts`,
      `vecNonZstElems_of_liveSlicePts`, `vecNonZstElems_relocate_memcpy`, and
      `vecOwnRel_relocate_buffer`).
-/
import Proofs.Aeneas.Stdlib.VecHiRel
import Proofs.Aeneas.Stdlib.PromotedCache4
import Proofs.Aeneas.IrisWP.StaticGlobals
import Proofs.Aeneas.HiRel.ValSubstByVal
import Proofs.Aeneas.HiRel.DeinitRaw
import Proofs.Aeneas.Std.ScalarOps
import Proofs.Aeneas.ITree.WeakestPreLaws
import Proofs.Aeneas.ITree.Tactics
import Proofs.LLBC.CallCoreWP
import Proofs.LLBC.Showcases.StdAllocLayoutWP
import Proofs.LLBC.Showcases.StdAllocPtrWP
import Proofs.LLBC.Showcases.StdBoxAllocWP
import Proofs.LLBC.Showcases.GenericsAndContainersBoxShims

set_option autoImplicit false
set_option relaxedAutoImplicit false

local stepindex Nat

namespace Aeneas.Stdlib

open _root_.Iris _root_.Iris.Std _root_.Iris.Algebra _root_.Iris.BI _root_.Iris.ProofMode
open _root_.IrisITree
open _root_.Specr _root_.MiniRust _root_.MiniRust.Poly _root_.MiniRust.Iris
open _root_.LLBC _root_.LLBC.Poly _root_.LLBC.IrisExt _root_.LLBC.Showcases
open _root_.Aeneas.HiRel _root_.Aeneas.IrisWP
open _root_.Aeneas.ITree

local notation "ByteVal" => _root_.LLBC.ByteVal

/-! ## Section 1: Layer-1 `RawVec::grow_amortized` Bound & `vec_push_itree` (`P0-G`, `D3`) -/

section VecPushBoundAndITree

/-- Canonical `RawVecInner::grow_amortized` capacity target `max(min_non_zero_cap(elemSz), 2 * cap)`. -/
@[reducible] def growAmortizedCap (elemSz cap : Nat) : Nat :=
  Nat.max (minNonZeroCap elemSz) (2 * cap)

/-- Extract sized `RustLayout` from a `Size` and `Align`. -/
@[reducible] def vecRustLayout (sz : Size) (al : Align) : RustLayout :=
  { size := sz.bytesNat, align := al.bytesNat }

theorem growAmortizedCap_pos (elemSz cap : Nat) : 0 < growAmortizedCap elemSz cap :=
  Nat.lt_of_lt_of_le (minNonZeroCap_pos elemSz) (Nat.le_max_left _ _)

theorem growAmortizedCap_zero (elemSz : Nat) :
    growAmortizedCap elemSz 0 = minNonZeroCap elemSz := by
  unfold growAmortizedCap
  have hle : 2 * 0 ≤ minNonZeroCap elemSz := Nat.zero_le _
  exact Nat.max_eq_left hle

theorem curLen_succ_le_growAmortizedCap (elemSz curLen : Nat) :
    curLen + 1 ≤ growAmortizedCap elemSz curLen :=
  curLen_succ_le_growCap elemSz curLen

theorem cap_le_growAmortizedCap (elemSz cap : Nat) :
    cap ≤ growAmortizedCap elemSz cap :=
  Nat.le_trans (by omega) (Nat.le_max_right (minNonZeroCap elemSz) (2 * cap))

theorem vecPushSafeBound_growCap_mul_le {lay : RustLayout} {curLen : Nat}
    (hnz : lay.size ≠ 0) (hsafe : vecPushSafeBound lay curLen = true) :
    growAmortizedCap lay.size curLen * lay.size ≤ vecIsizeMax.toNat - (lay.align - 1) := by
  rw [vecPushSafeBound_nonZst hnz, decide_eq_true_eq] at hsafe
  exact hsafe

theorem vecPushSafeBound_growCap_bytes_le {sz : Size} {al : Align} {curLen : Nat}
    (hnz : sz.bytesNat ≠ 0) (hsafe : vecPushSafeBound (vecRustLayout sz al) curLen = true) :
    Int.ofNat (growAmortizedCap sz.bytesNat curLen * sz.bytesNat) ≤ vecIsizeMax - (al.bytes - 1) := by
  have hmul := vecPushSafeBound_growCap_mul_le hnz hsafe
  have hpos_cap : 1 ≤ growAmortizedCap sz.bytesNat curLen := growAmortizedCap_pos _ _
  have hpos_sz : 1 ≤ sz.bytesNat := Nat.pos_of_ne_zero hnz
  have hpos_mul : 1 ≤ growAmortizedCap sz.bytesNat curLen * sz.bytesNat := Nat.mul_pos hpos_cap hpos_sz
  have hal_pos : 1 ≤ al.bytesNat := by
    change 1 ≤ 2 ^ al.log2
    exact Nat.one_le_pow _ 2 (by decide)
  have hisize : vecIsizeMax.toNat = 2 ^ 63 - 1 := by decide
  have hal_nat : (vecRustLayout sz al).align = al.bytesNat := rfl
  have hsz_nat : (vecRustLayout sz al).size = sz.bytesNat := rfl
  rw [hal_nat, hsz_nat] at hmul
  have hbound : growAmortizedCap sz.bytesNat curLen * sz.bytesNat + (al.bytesNat - 1) ≤ 2 ^ 63 - 1 := by
    omega
  have hal_eq : al.bytes = (al.bytesNat : Int) := rfl
  have hvis : vecIsizeMax = ((2 ^ 63 - 1 : Nat) : Int) := rfl
  have h1 : ((growAmortizedCap sz.bytesNat curLen * sz.bytesNat : Nat) : Int) +
      (((al.bytesNat - 1 : Nat) : Int)) ≤ ((2 ^ 63 - 1 : Nat) : Int) := by
    exact_mod_cast hbound
  have h2 : (((al.bytesNat - 1 : Nat) : Int)) = (al.bytesNat : Int) - 1 := by omega
  rw [hal_eq, hvis]
  simp only [Int.ofNat_eq_natCast] at *
  omega

theorem vecPushSafeBound_growCap_canRep_usize {T : Type} [Target T]
    (hptrSize : Target.ptrSize T = Size.fromBytesConst 8)
    {lay : RustLayout} {curLen : Nat}
    (hnz : lay.size ≠ 0) (hsafe : vecPushSafeBound lay curLen = true) :
    (IntType.usizeTy T).canRepresent (Int.ofNat (growAmortizedCap lay.size curLen)) = true := by
  have hmul := vecPushSafeBound_growCap_mul_le hnz hsafe
  have hpos : 1 ≤ lay.size := Nat.pos_of_ne_zero hnz
  have hle_mul : growAmortizedCap lay.size curLen ≤ growAmortizedCap lay.size curLen * lay.size :=
    Nat.le_mul_of_pos_right _ hpos
  have hisize : vecIsizeMax.toNat = 2 ^ 63 - 1 := by decide
  have hlt_nat : growAmortizedCap lay.size curLen < 2 ^ 64 := by omega
  have hlt : Int.ofNat (growAmortizedCap lay.size curLen) < (2 : Int) ^ 64 := by
    rw [← _root_.Aeneas.Std.int_ofNat_two_pow 64]
    exact Int.ofNat_lt.mpr hlt_nat
  have hus : IntType.usizeTy T = u64IntTy := by simp [IntType.usizeTy, u64IntTy, hptrSize]
  rw [hus]
  exact (u64_canRepresent_iff _).mpr ⟨Int.natCast_nonneg _, hlt⟩

theorem vecPushSafeBound_nextLen_canRep_usize {T : Type} [Target T]
    (hptrSize : Target.ptrSize T = Size.fromBytesConst 8)
    {lay : RustLayout} {curLen : Nat}
    (hsafe : vecPushSafeBound lay curLen = true) :
    (IntType.usizeTy T).canRepresent (Int.ofNat (curLen + 1)) = true := by
  have hus : IntType.usizeTy T = u64IntTy := by simp [IntType.usizeTy, u64IntTy, hptrSize]
  rw [hus]
  apply (u64_canRepresent_iff _).mpr
  refine ⟨Int.natCast_nonneg _, ?_⟩
  rw [← _root_.Aeneas.Std.int_ofNat_two_pow 64]
  apply Int.ofNat_lt.mpr
  by_cases hz : lay.size = 0
  · rw [vecPushSafeBound_zst hz, decide_eq_true_eq] at hsafe; omega
  · have hlt := vecPushSafeBound_nextLen_lt_isize hz hsafe; omega

theorem vecPushSafeBound_zst_iff_nextLen_lt {lay : RustLayout} {curLen : Nat}
    (hz : lay.size = 0) :
    vecPushSafeBound lay curLen = true ↔ curLen + 1 < 2 ^ 64 := by
  rw [vecPushSafeBound_zst hz, decide_eq_true_eq]
  omega

theorem vecPushSafeBound_nonZst_iff {lay : RustLayout} {curLen : Nat}
    (hnz : lay.size ≠ 0) :
    vecPushSafeBound lay curLen = true ↔
      growAmortizedCap lay.size curLen * lay.size ≤ (2 ^ 63 - 1) - (lay.align - 1) := by
  rw [vecPushSafeBound_nonZst hnz, decide_eq_true_eq]

theorem vecPushSafeBound_mono_len {lay : RustLayout} {n m : Nat} (hle : n ≤ m)
    (hsafe : vecPushSafeBound lay m = true) :
    vecPushSafeBound lay n = true := by
  by_cases hz : lay.size = 0
  · rw [vecPushSafeBound_zst hz, decide_eq_true_eq] at hsafe ⊢; omega
  · rw [vecPushSafeBound_nonZst hz, decide_eq_true_eq] at hsafe ⊢
    have hmax : Nat.max (minNonZeroCap lay.size) (2 * n) ≤ Nat.max (minNonZeroCap lay.size) (2 * m) :=
      Nat.max_le.mpr ⟨Nat.le_max_left _ _, Nat.le_trans (by omega) (Nat.le_max_right _ _)⟩
    exact Nat.le_trans (Nat.mul_le_mul_right lay.size hmax) hsafe

section VecPushWpExtras

variable {GF : BundledGFunctors} {hlc : HasLC} [InvGS_gen hlc GF]
  {Eff : _root_.ITree.Effect.{0}} {MSpecs : MagicSpecs GF Eff} {M : CoPset}
  {TermPost : TerminationInfo → IProp GF}

theorem wpWith_vec_push_itree_safe_bind {α β : Type}
    {lay_T : RustLayout} {xs : List α} {x : α}
    (hsafe : vecPushSafeBound lay_T xs.length = true)
    (k : Unit × List α → _root_.ITree.ITree (termE ⊕ₑ Eff) β) (Φ : β → IProp GF) :
    wpWith MSpecs M TermPost (k ((), xs ++ [x])) Φ ⊢@{IProp GF}
      wpWith MSpecs M TermPost (vec_push_itree (E := termE ⊕ₑ Eff) lay_T xs x >>= k) Φ := by
  rw [vec_push_itree_safe hsafe, LawfulMonad.pure_bind]

theorem wpWith_vec_push_itree_unsafe_bind {α β : Type}
    {lay_T : RustLayout} {xs : List α} {x : α}
    (hunsafe : vecPushSafeBound lay_T xs.length = false)
    (k : Unit × List α → _root_.ITree.ITree (termE ⊕ₑ Eff) β) (Φ : β → IProp GF) :
    TermPost .Abort ⊢@{IProp GF}
      wpWith MSpecs M TermPost (vec_push_itree (E := termE ⊕ₑ Eff) lay_T xs x >>= k) Φ := by
  rw [vec_push_itree_unsafe hunsafe, panic_bind, wpWith_panic]
  exact fupd_intro

theorem wpWith_vec_push_itree_branch_fupd {α : Type}
    (lay_T : RustLayout) (xs : List α) (x : α) (Φ : Unit × List α → IProp GF) :
    iprop((⌜vecPushSafeBound lay_T xs.length = true⌝ -∗ |={M}=> Φ ((), xs ++ [x])) ∧
      |={M}=> TermPost .Abort) ⊢@{IProp GF}
      wpWith MSpecs M TermPost (vec_push_itree (E := termE ⊕ₑ Eff) lay_T xs x) Φ := by
  cases h : vecPushSafeBound lay_T xs.length
  · rw [wpWith_vec_push_itree_unsafe_eq h]
    exact and_elim_r
  · rw [wpWith_vec_push_itree_safe_eq h]
    refine and_elim_l.trans ?_
    iintro H; iapply H; ipureintro; rfl

end VecPushWpExtras

end VecPushBoundAndITree

/-! ## Section 2: `NaPool` Lifting, Buffer/Element Slice Algebra, & `rawByteTy` Bridges -/

section VecLfnAndSliceAlgebra

variable {T : Type} [Target T] {GF : BundledGFunctors} {hlc : HasLC}
  [InvGS_gen hlc GF] [BasicMemGS T GF]

section LfnLifting

variable [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF] [LLBCBaseGS GF]

/-- Lift `live_fn_spec` (with no `NaPool`) into `lfn_spec` with `NaPool γt (↑unsyncN)` and
    fancy-update entry/exit transformations framing an arbitrary linear residue `R`. -/
theorem vecCore_lfn_spec_of_live_fn_spec_fupd
    (pc : ProgCtx T) (TermPost : TerminationInfo → IProp GF) (func : Function)
    (spec : LFnSpec GF)
    (P : SpecList (MrValue × Ty) → IProp GF) (Q : MrValue → IProp GF)
    (hstep : ∀ (γt : LLBCThreadId) (args : SpecList (MrValue × Ty)),
      spec.Pre γt args ⊢@{IProp GF}
        |={⊤}=> ∃ R : IProp GF, P args ∗ R ∗ (∀ rv, Q rv ∗ R ={⊤}=∗ spec.Post γt rv)) :
    live_fn_spec pc.env TermPost func P Q ⊢@{IProp GF} lfn_spec pc TermPost func spec := by
  unfold live_fn_spec lfn_spec lfn_wp live_fn_wp
  iintro #Hspec
  imodintro
  iintro %γt %F %tid %callers %caller_fr %nb %ub %caller_ret_ptr %st %up
  iintro %callee_fr %ret_ptr %arg_ptrs %args %callee_ret_ty %hp ⟨Hpre, Hpool⟩ Hret Hargs Hdst Hcont
  iapply threadWP_fupd
  imod (hstep γt args) $$ Hpre with ⟨%R, HP, HR, Hback⟩
  imodintro
  iapply Hspec $$ %tid %callers %caller_fr %nb %ub %caller_ret_ptr %st %up
    %callee_fr %ret_ptr %arg_ptrs %args %callee_ret_ty [] HP Hret Hargs Hdst [HR Hback Hpool Hcont]
  · ipureintro; exact hp
  · iintro %rv %cth %hjmp HQ Hpts
    iapply threadWP_fupd
    ihave Hupd := Hback $$ [HQ HR]
    · iframe HQ HR
    imod Hupd with Hpost
    imodintro
    iapply Hcont $$ %rv %cth [] [Hpost Hpool] Hpts
    · ipureintro; exact hjmp
    · isplitl [Hpost]
      · iexact Hpost
      · iexact Hpool

/-- Convert `lfn_spec` whose `Pre`/`Post` are `γt`-independent (consuming no `NaPool`)
    into `live_fn_spec` using `NaPool_empty ⟨0⟩`. -/
theorem vecLive_fn_spec_of_lfn_spec_noPool
    (pc : ProgCtx T) (TermPost : TerminationInfo → IProp GF) (func : Function)
    (P : SpecList (MrValue × Ty) → IProp GF) (Q : MrValue → IProp GF) :
    lfn_spec pc TermPost func { Pre := fun _ => P, Post := fun _ => Q } ⊢@{IProp GF}
      live_fn_spec pc.env TermPost func P Q := by
  unfold lfn_spec lfn_wp live_fn_spec live_fn_wp
  iintro #Hspec
  imodintro
  iintro %tid %callers %caller_fr %nb %ub %caller_ret_ptr %st %up
  iintro %callee_fr %ret_ptr %arg_ptrs %args %callee_ret_ty %hp HP Hret Hargs Hdst Hcont
  iapply threadWP_fupd
  imod (NaPool_empty ⟨0⟩) with Hpool
  imodintro
  iapply Hspec $$ %⟨0⟩ %∅ %tid %callers %caller_fr %nb %ub %caller_ret_ptr %st %up
    %callee_fr %ret_ptr %arg_ptrs %args %callee_ret_ty [] [HP Hpool] Hret Hargs Hdst [Hcont]
  · ipureintro; exact hp
  · dsimp only; iframe HP Hpool
  · iintro %rv %cth %hjmp ⟨HQ, _⟩ Hpts
    iapply Hcont $$ %rv %cth [] HQ Hpts
    ipureintro; exact hjmp

end LfnLifting

/-- Pure alignment preservation along element/byte offsets whenever `sz.bytes % al.bytes = 0`. -/
theorem align_isAligned_add_mul (al : Align) (addr : Address) (sz : Size) (k : Nat)
    (hal : al.isAligned addr = true) (hdvd : sz.bytes % al.bytes = 0) :
    al.isAligned (addr + Int.ofNat k * sz.bytes) = true := by
  dsimp only [Align.isAligned] at hal ⊢
  simp only [beq_iff_eq] at hal hdvd ⊢
  change (addr + Int.ofNat k * sz.bytes) % al.bytes = 0
  have hal' : addr % al.bytes = 0 := hal
  rw [Int.add_emod, Int.mul_emod, hdvd, Int.mul_zero, Int.zero_emod, Int.add_zero, Int.emod_emod, hal']

theorem layout_sized_dvd_align {envProg : Program} {ty : Ty} {sz : Size} {al : Align}
    (hwf : ty.Wf T envProg) (hlay : ty.layout? T = some (.Sized sz al)) :
    sz.bytes % al.bytes = 0 :=
  Ty.wf_layout_sized_aligned T envProg ty sz al hwf hlay

/-- Unpack/pack `alloc_info ∗ liveSlicePtsUninit id 0 (.own 1) allocSz.bytesNat`
    into `stackSlotTok id .Heap ptr.addr allocSz elemAl ∗ live_place_pts_uninit` for any `bufTy`
    whose layout is `.Sized allocSz elemAl` (`allocSz.bytesNat > 0`). -/
theorem stackSlotTok_liveSlicePtsUninit_iff (env : GlobalEnv (BasicMem T))
    (id : AllocId) (ptr : ThinPointer (BasicProvenance Unit))
    (allocSz : Size) (elemAl : Align) (bufTy : Ty)
    (hprov : ptr.provenance = some (id, ()))
    (hal : elemAl.isAligned ptr.addr = true)
    (hpos : 0 < allocSz.bytesNat)
    (hlay : bufTy.layout? T = some (.Sized allocSz elemAl)) :
    alloc_info (T := T) id .Heap ptr.addr allocSz elemAl ∗
      liveSlicePtsUninit T id Size.ZERO (.own 1) allocSz.bytesNat ⊣⊢@{IProp GF}
      stackSlotTok T id .Heap ptr.addr allocSz elemAl ∗
      live_place_pts_uninit T env { ptr := ptr.widen none, aligned := true } (.own 1) bufTy := by
  have hlay_ret : bufTy.layout T = .ret (.Sized allocSz elemAl) :=
    Ty.layout_eq_ret_of_layout? T bufTy (.Sized allocSz elemAl) hlay
  have hne : allocSz.bytesNat ≠ 0 := Nat.ne_of_gt hpos
  have htok_eq : stackSlotTok (GF := GF) T id .Heap ptr.addr allocSz elemAl =
      iprop(alloc_info (T := T) id .Heap ptr.addr allocSz elemAl ∗ emp) := by
    unfold stackSlotTok; simp [hne]
  isplit
  · unfold liveSlicePtsUninit
    iintro ⟨#Hi, %bs, %hlen, Hsl⟩
    isplitl []
    · rw [htok_eq]
      isplitr; · iexact Hi
      itrivial
    · unfold live_place_pts_uninit live_place_pts_raw
      iexists bs, id, .Heap, ptr.addr, allocSz, elemAl, Size.ZERO, allocSz, elemAl
      isplitr
      · ipureintro
        exact ⟨rfl, by simp [ThinPointer.widen, hprov], by simp [Size.ZERO, Size.bytes, ThinPointer.widen],
          hlay, hlay_ret, by simpa [ThinPointer.widen] using hal, hlen⟩
      iframe Hi Hsl
  · unfold live_place_pts_uninit
    rw [htok_eq]
    iintro ⟨⟨#Hi, _⟩, %bs, Hraw⟩
    iunfold live_place_pts_raw at Hraw
    icases Hraw with ⟨%id', %kind', %ba', %asz', %aal', %off', %sz', %al', %hp, #Hi', Hsl⟩
    have hid : id = id' := by
      have hp1 := hp.2.1; simp only [ThinPointer.widen, hprov] at hp1; cases hp1; rfl
    subst hid
    ihave %heq := alloc_info_agree (T := T) id .Heap kind' ptr.addr ba' allocSz asz' elemAl aal' $$ Hi Hi'
    obtain ⟨rfl, rfl, rfl, rfl⟩ := heq
    have hsz : sz' = allocSz := by have h := hp.2.2.2.1; rw [hlay] at h; cases h; rfl
    subst hsz
    have hoff : off' = Size.ZERO := by
      have h := hp.2.2.1
      cases off' with | mk r =>
      have : Int.ofNat r = 0 := by simpa [ThinPointer.widen, Size.bytes] using h
      cases this; rfl
    subst hoff
    isplitr; · iexact Hi
    unfold liveSlicePtsUninit
    iexists bs
    isplitr; · ipureintro; exact hp.2.2.2.2.2.2
    iexact Hsl

/-- Convert a sized element slice `liveSlicePtsUninit T id ⟨offBytes⟩ (.own 1) elemSz.bytesNat`
    together with `#Hi : alloc_info` into `live_place_pts_uninit T env place (.own 1) elemTy`. -/
theorem liveSlicePtsUninit_to_place_pts_uninit (env : GlobalEnv (BasicMem T))
    (id : AllocId) (ptr : MrPtr) (allocSz : Size) (elemAl : Align)
    (offBytes : Nat) (elemTy : Ty) (elemSz : Size)
    (hprov : ptr.thin_pointer.provenance = some (id, ()))
    (hlay : elemTy.layout? T = some (.Sized elemSz elemAl))
    (hal_p : elemAl.isAligned (ptr.thin_pointer.addr + Int.ofNat offBytes) = true) :
    let place : MrPlace :=
      { ptr := ({ addr := ptr.thin_pointer.addr + Int.ofNat offBytes,
                  provenance := ptr.thin_pointer.provenance } : MrThinPtr).widen none
        aligned := true }
    alloc_info (T := T) id .Heap ptr.thin_pointer.addr allocSz elemAl ∗
      liveSlicePtsUninit T id ⟨offBytes⟩ (.own 1) elemSz.bytesNat ⊢@{IProp GF}
      live_place_pts_uninit T env place (.own 1) elemTy := by
  have hlay_ret := Ty.layout_eq_ret_of_layout? T elemTy (.Sized elemSz elemAl) hlay
  unfold liveSlicePtsUninit
  iintro ⟨#Hi, %bs, %hlen, Hsl⟩
  unfold live_place_pts_uninit live_place_pts_raw
  iexists bs, id, .Heap, ptr.thin_pointer.addr, allocSz, elemAl, ⟨offBytes⟩, elemSz, elemAl
  have hoff_id : (⟨offBytes⟩ : Offset).bytes =
      ptr.thin_pointer.addr + Int.ofNat offBytes - ptr.thin_pointer.addr := by
    dsimp only [Size.bytes]; simp only [Int.ofNat_eq_natCast]; omega
  isplitr
  · ipureintro
    refine ⟨rfl, by simpa [ThinPointer.widen] using hprov, ?_, hlay, hlay_ret, ?_, hlen⟩
    · simpa [ThinPointer.widen] using hoff_id
    · simpa [ThinPointer.widen] using hal_p
  iframe Hi Hsl

/-- Convert `live_place_pts_uninit T env (elemPlace ptr elemSz i) (.own 1) elemTy` back into
    `liveSlicePtsUninit T id ⟨i * elemSz.bytesNat⟩ (.own 1) elemSz.bytesNat`. -/
theorem elemPlace_uninit_to_liveSlicePtsUninit (env : GlobalEnv (BasicMem T))
    (id : AllocId) (ptr : MrPtr) (allocSz : Size) (elemAl : Align)
    (elemTy : Ty) (elemSz : Size) (i : Nat)
    (hprov : ptr.thin_pointer.provenance = some (id, ()))
    (hlay : elemTy.layout? T = some (.Sized elemSz elemAl)) :
    alloc_info (T := T) id .Heap ptr.thin_pointer.addr allocSz elemAl ∗
      live_place_pts_uninit T env (elemPlace ptr elemSz i) (.own 1) elemTy ⊢@{IProp GF}
      liveSlicePtsUninit T id ⟨i * elemSz.bytesNat⟩ (.own 1) elemSz.bytesNat := by
  unfold live_place_pts_uninit
  iintro ⟨#Hi, %bs, Hraw⟩
  iunfold live_place_pts_raw at Hraw
  icases Hraw with ⟨%id', %k', %ba', %asz', %aal', %off', %sz', %al', %hp, #Hi', Hsl⟩
  have hid : id = id' := by
    have h1 := hp.2.1; simp only [elemPlace_provenance, hprov] at h1; cases h1; rfl
  subst hid
  ihave %heq := alloc_info_agree (T := T) id .Heap k' ptr.thin_pointer.addr ba' allocSz asz' elemAl aal' $$ Hi Hi'
  obtain ⟨rfl, rfl, rfl, rfl⟩ := heq
  have hsz : sz' = elemSz := by have h := hp.2.2.2.1; rw [hlay] at h; cases h; rfl
  cases hsz
  have hoff : off' = ⟨i * elemSz.bytesNat⟩ := by
    have h := hp.2.2.1
    rw [elemPlace_addr] at h
    cases off' with | mk r =>
    have h2 : Int.ofNat r = Int.ofNat (i * elemSz.bytesNat) := by
      dsimp only [Size.bytes, Size.bytesNat] at h ⊢
      rw [h]; simp only [Int.ofNat_eq_natCast, Int.natCast_mul]; omega
    cases Int.ofNat.inj h2; rfl
  subst hoff
  unfold liveSlicePtsUninit
  iexists bs
  isplitr; · ipureintro; exact hp.2.2.2.2.2.2
  iexact Hsl

/-- Canonical MiniRust `Ty` matching `PolyMiniRust.Monomorphize.rawByteTy` (`size = 1`, `align = 1`). -/
@[reducible] def vecRawByteTy : Ty :=
  .Union [] [(Size.ZERO, Size.fromBytesConst 1)] (Size.fromBytesConst 1) Align.ONE

theorem vecRawByteTy_layout? (T : Type) [Target T] :
    vecRawByteTy.layout? T = some (.Sized (Size.fromBytesConst 1) Align.ONE) := rfl

theorem vecRawByteTy_hasNoSafePtrs : vecRawByteTy.hasNoSafePtrs = true := by
  unfold vecRawByteTy Ty.hasNoSafePtrs; rfl

theorem vecRawByteTy_wf_x86_64 (prog : Program) :
    vecRawByteTy.Wf X86_64 prog := by
  unfold vecRawByteTy Ty.Wf Ty.checkWf; rfl

theorem vecRawByteTy_decode (b : ByteVal) :
    OptionT.run (vecRawByteTy.decode T [b]) = ITree.ret (some (.Union [[b]])) := by
  unfold vecRawByteTy Ty.decode
  rfl

theorem vecRawByteTy_val_valid (env : GlobalEnv (BasicMem T)) (b : ByteVal) :
    ⊢@{IProp GF} val_valid T env (.Union [[b]]) vecRawByteTy := by
  unfold vecRawByteTy val_valid
  ipureintro
  refine ⟨rfl, fun p hp => ?_⟩
  simp at hp; subst hp; rfl

/-- Exact 1-byte equivalence between `live_byte_pts id ⟨off⟩ (.own 1) b` (backed by `alloc_info`)
    and `live_place_pts T env ... (.own 1) (.Union [[b]]) vecRawByteTy`. -/
theorem live_byte_pts_iff_rawByte_place (env : GlobalEnv (BasicMem T))
    (id : AllocId) (baseAddr : Address) (allocSz : Size) (allocAl : Align)
    (off : Nat) (b : ByteVal) :
    let p : MrPlace :=
      { ptr := ({ addr := baseAddr + Int.ofNat off, provenance := some (id, ()) } : MrThinPtr).widen none
        aligned := true }
    alloc_info (T := T) id .Heap baseAddr allocSz allocAl ∗
      live_byte_pts (T := T) id ⟨off⟩ (.own 1) b ⊣⊢@{IProp GF}
      alloc_info (T := T) id .Heap baseAddr allocSz allocAl ∗
      live_place_pts T env p (.own 1) (.Union [[b]]) vecRawByteTy := by
  intro p
  have hlay : vecRawByteTy.layout? T = some (.Sized (Size.fromBytesConst 1) Align.ONE) := vecRawByteTy_layout? T
  have hlay_ret := Ty.layout_eq_ret_of_layout? T vecRawByteTy _ hlay
  have hal1 : Align.ONE.isAligned p.ptr.thin_pointer.addr = true := by
    change (p.ptr.thin_pointer.addr % 1 == 0) = true
    rw [Int.emod_one]; rfl
  have hsub_id : (⟨off⟩ : Offset).bytes = p.ptr.thin_pointer.addr - baseAddr := by
    dsimp only [p, ThinPointer.widen, Size.bytes]; simp only [Int.ofNat_eq_natCast]; omega
  isplit
  · iintro ⟨#Hi, Hb⟩
    isplitr; · iexact Hi
    ihave #Hv := vecRawByteTy_val_valid env b
    iapply (live_place_pts_of_decode env p (.own 1) (.Union [[b]]) [b] vecRawByteTy (vecRawByteTy_decode b)) $$ [Hb] [Hv]
    · unfold live_place_pts_raw
      iexists id, .Heap, baseAddr, allocSz, allocAl, ⟨off⟩, Size.fromBytesConst 1, Align.ONE
      isplitr
      · ipureintro
        exact ⟨rfl, rfl, hsub_id, hlay, hlay_ret, hal1, rfl⟩
      isplitr; · iexact Hi
      iapply (live_slice_pts_cons id ⟨off⟩ (.own 1) b []).mpr
      isplitl [Hb]; · iexact Hb
      iapply (live_slice_pts_nil id ⟨({ raw := off } : Offset).bytesNat + 1⟩ (.own 1)).mpr; itrivial
    · iexact Hv
  · iintro ⟨#Hi, Hpts⟩
    icases live_place_pts_decode env p (.own 1) (.Union [[b]]) vecRawByteTy $$ Hpts with
      ⟨%bs, %hdec, Hraw, _⟩
    iunfold live_place_pts_raw at Hraw
    icases Hraw with ⟨%id', %k', %ba', %asz', %aal', %off', %sz', %al', %hp, #Hi', Hsl⟩
    have hid : id = id' := by have h1 := hp.2.1; simp [p, ThinPointer.widen] at h1; cases h1; rfl
    subst hid
    ihave %heq := alloc_info_agree (T := T) id .Heap k' baseAddr ba' allocSz asz' allocAl aal' $$ Hi Hi'
    obtain ⟨rfl, rfl, rfl, rfl⟩ := heq
    have hsz : sz' = Size.fromBytesConst 1 := by have h1 := hp.2.2.2.1; rw [hlay] at h1; cases h1; rfl
    cases hsz
    have hoff : off' = ⟨off⟩ := by
      have h1 := hp.2.2.1
      cases off' with | mk r =>
      have h2 : Int.ofNat r = Int.ofNat off := by
        dsimp only [Size.bytes, Size.bytesNat] at h1
        rw [h1, ← hsub_id]; rfl
      cases Int.ofNat.inj h2; rfl
    subst hoff
    have hbs_len : bs.length = 1 := hp.2.2.2.2.2.2
    rcases bs with _ | ⟨b', _ | _⟩ <;> simp at hbs_len
    have hbeq : b' = b := by
      have hd := vecRawByteTy_decode (T := T) b'
      rw [hd] at hdec
      cases hdec; rfl
    subst hbeq
    icases (live_slice_pts_cons id ⟨off⟩ (.own 1) b' []).mp $$ Hsl with ⟨Hb', _⟩
    isplitr; · iexact Hi
    iexact Hb'

end VecLfnAndSliceAlgebra

/-! ## Section 3: Layer-2 Raw-Byte Relocation Engine (`SemCtx.empty`, `SemInterpRawOk`) -/

section VecRawRelocationEngine

variable {T : Type} [Target T] {GF : BundledGFunctors} {hlc : HasLC}
  [InvGS_gen hlc GF] [BasicMemGS T GF] [LLBCBaseGS GF]
  {Eff : _root_.ITree.Effect.{0}} {pc : ProgCtx T}

/-- Construct `SemInterpRawOk I` directly from `BaseLeafRawCompat` (covers all primitive
    `mkPrimSemTyInterp` scalar, bool, char, unit, rawPtr, and freeze leaf types). -/
noncomputable def semInterpRawOk_of_baseLeafCompat (I : SemTyInterp T GF pc)
    (hcompat : ∀ v, v.hasOuterLoan = false → BaseLeafRawCompat I v) :
    SemInterpRawOk I where
  rawBytes := defaultBaseRaw I
  ownPlace_raw_iff γt p v hno := defaultBaseRaw_iff_ownPlace I γt p v hno (hcompat v hno)

/-- Construct `SemInterpRawOk` for any `mkPrimSemTyInterp` primitive `SemTyInterp`
    (covering `bool`, `u8..u128`, `usize`, `i8..i128`, `isize`, `char`, `()`, `FnDef`, `*const/*mut`). -/
noncomputable def semInterpRawOk_of_prim (rty : ResolvedTy)
    (hwf : LLBC.Poly.ResolvedTyWf T pc.env.prog rty) (hns : rty.isCycleStub = false)
    (P : LLBCVal → MrValue → Prop)
    (hValid : ∀ {v mv}, P v mv → ⊢@{IProp GF} val_valid T pc.env mv rty.ty)
    (hShare : ∀ {v mv}, P v mv → ShareRel v v)
    (hsized : rty.pointee.layout.isSized = true) :
    SemInterpRawOk (mkPrimSemTyInterp (GF := GF) pc rty hwf hns P hValid hShare) where
  rawBytes _ v bs :=
    match v with
    | .bot => iprop(emp)
    | _ => iprop(∃ mv, ⌜P v mv ∧ OptionT.run (rty.ty.decode T bs) = ITree.ret (some mv)⌝ ∗
        val_valid T pc.env mv rty.ty ∗ ⌜∃ mv', P v mv'⌝)
  ownPlace_raw_iff γt p v hno := by
    have hbot_eq : (mkPrimSemTyInterp (GF := GF) pc rty hwf hns P hValid hShare).ownPlace γt p .bot ⊣⊢@{IProp GF}
        live_place_pts_uninit T pc.env p (.own 1) rty.ty :=
      (mkPrimSemTyInterp (GF := GF) pc rty hwf hns P hValid hShare).ownPlace_bot γt p hsized
    cases v with
    | bot =>
      dsimp only
      refine hbot_eq.trans ?_
      unfold live_place_pts_uninit
      rw [mkPrimSemTyInterp_resolvedTy]
      isplit
      · iintro ⟨%bs, Hraw⟩; iexists bs
        isplitl [Hraw]; · iexact Hraw
        itrivial
      · iintro ⟨%bs, Hraw, _⟩; iexists bs; iexact Hraw
    | loanMut _ => simp at hno
    | loanShr _ _ => simp at hno
    | _ =>
      all_goals
        have hno' : _ := hno
        dsimp only [mkPrimSemTyInterp, mkPrimSemTyInterp_resolvedTy]
        simp only [hno', Bool.false_eq_true, ↓reduceIte]
        isplit
        · iintro ⟨%mv, Hpts, %hp, %hex⟩
          iunfold live_place_pts at Hpts
          icases Hpts with ⟨%bs, %hdec, Hraw, #Hval⟩
          iexists bs; isplitl [Hraw]; · iexact Hraw
          iexists mv; isplitr; · ipureintro; exact ⟨hp, hdec⟩
          isplitr; · iexact Hval
          ipureintro; exact hex
        · iintro ⟨%bs, Hraw, %mv, ⟨%hp, %hdec⟩, #Hval, %hex⟩
          iexists mv
          isplitl [Hraw]
          · unfold live_place_pts; iexists bs; isplitr; · ipureintro; exact hdec
            isplitl [Hraw]; · iexact Hraw
            iexact Hval
          · isplitr <;> ipureintro <;> assumption

private theorem subsliceBytes_zero_append (b0 bs' : List ByteVal) :
    subsliceBytes (b0 ++ bs') 0 b0.length = b0 := by
  unfold subsliceBytes
  simp [List.drop_zero]

private theorem subsliceBytes_add_append (b0 bs' : List ByteVal) (off n : Nat) :
    subsliceBytes (b0 ++ bs') (b0.length + off) n = subsliceBytes bs' off n := by
  unfold subsliceBytes
  rw [← List.drop_drop, List.drop_append_of_le_length (Nat.le_refl _)]
  simp [List.drop_length]

/-- Place-independent raw-byte residue for a list of elements `xs : List H_T.HiTy`. -/
def VecElemRawResidue (H_T : HiTyRel T GF Eff pc) (hRaw : SemInterpRawOk H_T.semInterp)
    (elemSz : Size) (γt : LLBCThreadId) (xs : List H_T.HiTy) (bs : List ByteVal) : IProp GF :=
  iprop(⌜bs.length = xs.length * elemSz.bytesNat⌝ ∗
    [∗list] i ↦ x_i ∈ xs, iprop(∃ v_i : LLBCVal,
      H_T.ownRel γt x_i v_i ∗
      hRaw.rawBytes γt v_i (subsliceBytes bs (i * elemSz.bytesNat) elemSz.bytesNat)))

private theorem elemSliceRaw_of_ownHiPlace
    (H_T : HiTyRel T GF Eff pc) (hRaw : SemInterpRawOk H_T.semInterp)
    (elemSz : Size) (elemAl : Align)
    (hlay : H_T.semInterp.resolvedTy.ty.layout? T = some (.Sized elemSz elemAl))
    (id : AllocId) (ptr : MrPtr) (allocSz : Size)
    (hprov : ptr.thin_pointer.provenance = some (id, ()))
    (γt : LLBCThreadId) (k : Nat) (x : H_T.HiTy) (v : LLBCVal) :
    alloc_info (T := T) id .Heap ptr.thin_pointer.addr allocSz elemAl ∗
      H_T.ownHiPlace γt (elemPlace ptr elemSz k) x v ⊢@{IProp GF}
      ∃ bs : List ByteVal,
        ⌜bs.length = elemSz.bytesNat⌝ ∗
        live_slice_pts (T := T) id ⟨k * elemSz.bytesNat⟩ (.own 1) bs ∗
        H_T.ownRel γt x v ∗
        hRaw.rawBytes γt v bs := by
  iintro ⟨#Hi, Hhi⟩
  icases ownHiPlace_hasOuterLoan_false H_T γt (elemPlace ptr elemSz k) x v $$ Hhi with %hno
  unfold HiTyRel.ownHiPlace
  icases Hhi with ⟨Hown, Hpl⟩
  icases (hRaw.ownPlace_raw_iff γt (elemPlace ptr elemSz k) v hno).mp $$ Hpl with ⟨%bs, Hraw, Hrb⟩
  icases (live_place_pts_raw_iff_slice pc.env (elemPlace ptr elemSz k) (.own 1) bs
      H_T.semInterp.resolvedTy.ty elemSz elemAl hlay).mp $$ Hraw with ⟨%id', %off', Hmeta, %hlen, Hsl⟩
  iunfold place_meta at Hmeta
  icases Hmeta with ⟨%k', %ba', %asz', %aal', %sz', %al', %hp, #Hi'⟩
  have hid : id = id' := by
    have h1 := hp.2.1; simp only [elemPlace_provenance, hprov] at h1; cases h1; rfl
  subst hid
  ihave %heq := alloc_info_agree (T := T) id .Heap k' ptr.thin_pointer.addr ba' allocSz asz' elemAl aal' $$ Hi Hi'
  obtain ⟨rfl, rfl, rfl, rfl⟩ := heq
  have hoff : off' = ⟨k * elemSz.bytesNat⟩ := by
    have h1 := hp.2.2.1
    cases off' with | mk r =>
    have h2 : Int.ofNat r = Int.ofNat (k * elemSz.bytesNat) := by
      dsimp only [Size.bytes, Size.bytesNat] at h1 ⊢
      rw [h1, elemPlace_addr]; simp only [Size.bytes, Int.ofNat_eq_natCast, Int.natCast_mul]; omega
    cases Int.ofNat.inj h2; rfl
  subst hoff
  iexists bs
  isplitr; · ipureintro; exact hlen
  iframe Hsl Hown Hrb

private theorem elemSliceRaw_to_ownHiPlace
    (H_T : HiTyRel T GF Eff pc) (hRaw : SemInterpRawOk H_T.semInterp)
    (elemSz : Size) (elemAl : Align)
    (hlay : H_T.semInterp.resolvedTy.ty.layout? T = some (.Sized elemSz elemAl))
    (hdvd : elemSz.bytes % elemAl.bytes = 0)
    (id : AllocId) (ptr : MrPtr) (allocSz : Size)
    (hprov : ptr.thin_pointer.provenance = some (id, ()))
    (hmeta_ptr : ptr.metadata = none)
    (hal_ptr : elemAl.isAligned ptr.thin_pointer.addr = true)
    (γt : LLBCThreadId) (k : Nat) (x : H_T.HiTy) (v : LLBCVal) (bs : List ByteVal)
    (hlen : bs.length = elemSz.bytesNat) :
    alloc_info (T := T) id .Heap ptr.thin_pointer.addr allocSz elemAl ∗
      live_slice_pts (T := T) id ⟨k * elemSz.bytesNat⟩ (.own 1) bs ∗
      H_T.ownRel γt x v ∗
      hRaw.rawBytes γt v bs ⊢@{IProp GF}
      H_T.ownHiPlace γt (elemPlace ptr elemSz k) x v := by
  have _ := hmeta_ptr
  have hlay_ret := Ty.layout_eq_ret_of_layout? T H_T.semInterp.resolvedTy.ty (.Sized elemSz elemAl) hlay
  have hal_k : elemAl.isAligned (elemPlace ptr elemSz k).ptr.thin_pointer.addr = true := by
    rw [elemPlace_addr]
    exact align_isAligned_add_mul elemAl ptr.thin_pointer.addr elemSz k hal_ptr hdvd
  iintro ⟨#Hi, Hsl, Hown, Hrb⟩
  icases H_T.ownRel_hasOuterLoan_false γt x v $$ Hown with %hno
  unfold HiTyRel.ownHiPlace
  isplitl [Hown]; · iexact Hown
  iapply (hRaw.ownPlace_raw_iff γt (elemPlace ptr elemSz k) v hno).mpr
  iexists bs
  have hoff_id : (⟨k * elemSz.bytesNat⟩ : Offset).bytes =
      (elemPlace ptr elemSz k).ptr.thin_pointer.addr - ptr.thin_pointer.addr := by
    rw [elemPlace_addr]; dsimp only [Size.bytes, Size.bytesNat]
    simp only [Int.ofNat_eq_natCast, Int.natCast_mul]; omega
  isplitl [Hsl]
  · unfold live_place_pts_raw
    iexists id, .Heap, ptr.thin_pointer.addr, allocSz, elemAl, ⟨k * elemSz.bytesNat⟩, elemSz, elemAl
    isplitr
    · ipureintro
      exact ⟨rfl, by simp [elemPlace_provenance, hprov], hoff_id, hlay, hlay_ret, hal_k, hlen⟩
    isplitr; · iexact Hi
    iexact Hsl
  · iexact Hrb

private theorem vecNonZstElems_to_liveSlicePts_aux
    (H_T : HiTyRel T GF Eff pc) (hRaw : SemInterpRawOk H_T.semInterp)
    (elemSz : Size) (elemAl : Align)
    (hlay : H_T.semInterp.resolvedTy.ty.layout? T = some (.Sized elemSz elemAl))
    (id : AllocId) (ptr : MrPtr) (allocSz : Size)
    (hprov : ptr.thin_pointer.provenance = some (id, ()))
    (γt : LLBCThreadId) :
    ∀ (k : Nat) (xs : List H_T.HiTy),
      alloc_info (T := T) id .Heap ptr.thin_pointer.addr allocSz elemAl ∗
        ([∗list] i ↦ x_i ∈ xs, iprop(∃ v_i : LLBCVal,
          H_T.ownHiPlace γt (elemPlace ptr elemSz (k + i)) x_i v_i)) ⊢@{IProp GF}
      ∃ bs : List ByteVal,
        ⌜bs.length = xs.length * elemSz.bytesNat⌝ ∗
        live_slice_pts (T := T) id ⟨k * elemSz.bytesNat⟩ (.own 1) bs ∗
        ([∗list] i ↦ x_i ∈ xs, iprop(∃ v_i : LLBCVal,
          H_T.ownRel γt x_i v_i ∗
          hRaw.rawBytes γt v_i (subsliceBytes bs (i * elemSz.bytesNat) elemSz.bytesNat)))
  | k, [] => by
    rw [BigSepL.bigSepL_nil.to_eq]
    iintro _
    iexists []
    isplitr; · ipureintro; simp
    isplitr
    · iapply (live_slice_pts_nil id ⟨k * elemSz.bytesNat⟩ (.own 1)).mpr; itrivial
    · rw [BigSepL.bigSepL_nil.to_eq]; itrivial
  | k, x :: xs => by
    rw [BigSepL.bigSepL_cons.to_eq]
    have hshift : ([∗list] i ↦ x_i ∈ xs, iprop(∃ v_i : LLBCVal,
          H_T.ownHiPlace γt (elemPlace ptr elemSz (k + (i + 1))) x_i v_i) : IProp GF) =
        ([∗list] i ↦ x_i ∈ xs, iprop(∃ v_i : LLBCVal,
          H_T.ownHiPlace γt (elemPlace ptr elemSz ((k + 1) + i)) x_i v_i)) := by
      apply BigSepL.bigSepL_eq; intro i _ _; rw [show k + (i + 1) = k + 1 + i by omega]
    rw [hshift, show k + 0 = k by omega]
    iintro ⟨#Hi, ⟨%v0, H0⟩, Hrest⟩
    icases elemSliceRaw_of_ownHiPlace H_T hRaw elemSz elemAl hlay id ptr allocSz hprov γt k x v0 $$
      [Hi H0] with ⟨%b0, %hb0, Hsl0, Hown0, Hrb0⟩
    · iframe Hi H0
    icases vecNonZstElems_to_liveSlicePts_aux H_T hRaw elemSz elemAl hlay id ptr allocSz hprov γt
        (k + 1) xs $$ [Hi Hrest] with ⟨%bs', %hbs', Hsl', Hres'⟩
    · iframe Hi Hrest
    iexists (b0 ++ bs')
    isplitr
    · ipureintro; simp [hb0, hbs', Nat.succ_mul]; omega
    isplitl [Hsl0 Hsl']
    · iapply (live_slice_pts_append id ⟨k * elemSz.bytesNat⟩ (.own 1) b0 bs').mpr
      isplitl [Hsl0]; · iexact Hsl0
      have hoff_eq : (⟨({ raw := k * elemSz.bytesNat } : Offset).bytesNat + b0.length⟩ : Offset) =
          ⟨(k + 1) * elemSz.bytesNat⟩ := by
        dsimp only [Size.bytesNat]; rw [hb0]; dsimp only [Size.bytesNat]; rw [Nat.succ_mul]
      rw [hoff_eq]; iexact Hsl'
    · rw [BigSepL.bigSepL_cons.to_eq]
      isplitl [Hown0 Hrb0]
      · iexists v0
        have hsub0 : subsliceBytes (b0 ++ bs') (0 * elemSz.bytesNat) elemSz.bytesNat = b0 := by
          rw [Nat.zero_mul, ← hb0]; exact subsliceBytes_zero_append b0 bs'
        rw [hsub0]
        iframe Hown0 Hrb0
      · have heq_res : ([∗list] i ↦ x_i ∈ xs, iprop(∃ v_i : LLBCVal, H_T.ownRel γt x_i v_i ∗
              hRaw.rawBytes γt v_i (subsliceBytes (b0 ++ bs') ((i + 1) * elemSz.bytesNat) elemSz.bytesNat)) : IProp GF) =
            ([∗list] i ↦ x_i ∈ xs, iprop(∃ v_i : LLBCVal, H_T.ownRel γt x_i v_i ∗
              hRaw.rawBytes γt v_i (subsliceBytes bs' (i * elemSz.bytesNat) elemSz.bytesNat))) := by
          apply BigSepL.bigSepL_eq; intro i x_i _
          have hsub_i : subsliceBytes (b0 ++ bs') ((i + 1) * elemSz.bytesNat) elemSz.bytesNat =
              subsliceBytes bs' (i * elemSz.bytesNat) elemSz.bytesNat := by
            rw [show (i + 1) * elemSz.bytesNat = b0.length + i * elemSz.bytesNat by
              rw [hb0, Nat.succ_mul, Nat.add_comm]]
            exact subsliceBytes_add_append b0 bs' (i * elemSz.bytesNat) elemSz.bytesNat
          rw [hsub_i]
        rw [heq_res]; iexact Hres'

/-- Factor all non-ZST element `H_T.ownHiPlace`s into one contiguous `live_slice_pts` byte slice
    plus place-independent `VecElemRawResidue`. -/
theorem vecNonZstElems_to_liveSlicePts
    (H_T : HiTyRel T GF Eff pc) (hRaw : SemInterpRawOk H_T.semInterp)
    (elemSz : Size) (elemAl : Align)
    (hlay : H_T.semInterp.resolvedTy.ty.layout? T = some (.Sized elemSz elemAl))
    (id : AllocId) (ptr : MrPtr) (allocSz : Size)
    (hprov : ptr.thin_pointer.provenance = some (id, ()))
    (γt : LLBCThreadId) (xs : List H_T.HiTy) :
    alloc_info (T := T) id .Heap ptr.thin_pointer.addr allocSz elemAl ∗
      ([∗list] i ↦ x_i ∈ xs, iprop(∃ v_i : LLBCVal,
        H_T.ownHiPlace γt (elemPlace ptr elemSz i) x_i v_i)) ⊢@{IProp GF}
      ∃ bs : List ByteVal,
        live_slice_pts (T := T) id Size.ZERO (.own 1) bs ∗
        VecElemRawResidue H_T hRaw elemSz γt xs bs := by
  have heq0 : ([∗list] i ↦ x_i ∈ xs, iprop(∃ v_i : LLBCVal,
        H_T.ownHiPlace γt (elemPlace ptr elemSz i) x_i v_i) : IProp GF) =
      ([∗list] i ↦ x_i ∈ xs, iprop(∃ v_i : LLBCVal,
        H_T.ownHiPlace γt (elemPlace ptr elemSz (0 + i)) x_i v_i)) := by
    apply BigSepL.bigSepL_eq; intro i _ _; simp
  rw [heq0]
  iintro ⟨#Hi, Helems⟩
  icases vecNonZstElems_to_liveSlicePts_aux H_T hRaw elemSz elemAl hlay id ptr allocSz hprov γt
      0 xs $$ [Hi Helems] with ⟨%bs, %hlen, Hsl, Hres⟩
  · iframe Hi Helems
  have hz_off : (⟨0 * elemSz.bytesNat⟩ : Offset) = Size.ZERO := by
    simp [Size.ZERO]
  iexists bs
  isplitl [Hsl]
  · iapply (by rw [hz_off] : live_slice_pts T id ⟨0 * elemSz.bytesNat⟩ (.own 1) bs ⊢@{IProp GF}
      live_slice_pts T id Size.ZERO (.own 1) bs)
    iexact Hsl
  unfold VecElemRawResidue
  isplitr; · ipureintro; exact hlen
  iexact Hres

private theorem vecNonZstElems_of_liveSlicePts_aux
    (H_T : HiTyRel T GF Eff pc) (hRaw : SemInterpRawOk H_T.semInterp)
    (elemSz : Size) (elemAl : Align)
    (hlay : H_T.semInterp.resolvedTy.ty.layout? T = some (.Sized elemSz elemAl))
    (hdvd : elemSz.bytes % elemAl.bytes = 0)
    (id : AllocId) (ptr : MrPtr) (allocSz : Size)
    (hprov : ptr.thin_pointer.provenance = some (id, ()))
    (hmeta_ptr : ptr.metadata = none)
    (hal_ptr : elemAl.isAligned ptr.thin_pointer.addr = true)
    (γt : LLBCThreadId) :
    ∀ (k : Nat) (xs : List H_T.HiTy) (bs : List ByteVal),
      bs.length = xs.length * elemSz.bytesNat →
      alloc_info (T := T) id .Heap ptr.thin_pointer.addr allocSz elemAl ∗
        live_slice_pts (T := T) id ⟨k * elemSz.bytesNat⟩ (.own 1) bs ∗
        ([∗list] i ↦ x_i ∈ xs, iprop(∃ v_i : LLBCVal,
          H_T.ownRel γt x_i v_i ∗
          hRaw.rawBytes γt v_i (subsliceBytes bs (i * elemSz.bytesNat) elemSz.bytesNat))) ⊢@{IProp GF}
      ([∗list] i ↦ x_i ∈ xs, iprop(∃ v_i : LLBCVal,
        H_T.ownHiPlace γt (elemPlace ptr elemSz (k + i)) x_i v_i))
  | _, [], _, _ => by
    rw [BigSepL.bigSepL_nil.to_eq, BigSepL.bigSepL_nil.to_eq]; iintro ⟨_, _, _⟩; itrivial
  | k, x :: xs, bs, hlen => by
    simp only [List.length_cons, Nat.succ_mul] at hlen
    have hsplit : bs = bs.take elemSz.bytesNat ++ bs.drop elemSz.bytesNat :=
      (List.take_append_drop elemSz.bytesNat bs).symm
    have hlen0 : (bs.take elemSz.bytesNat).length = elemSz.bytesNat :=
      List.length_take_of_le (by omega)
    have hlen' : (bs.drop elemSz.bytesNat).length = xs.length * elemSz.bytesNat := by
      simp [List.length_drop, hlen]
    rw [BigSepL.bigSepL_cons.to_eq, BigSepL.bigSepL_cons.to_eq]
    have hshift : ([∗list] i ↦ x_i ∈ xs, iprop(∃ v_i : LLBCVal,
          H_T.ownHiPlace γt (elemPlace ptr elemSz (k + (i + 1))) x_i v_i) : IProp GF) =
        ([∗list] i ↦ x_i ∈ xs, iprop(∃ v_i : LLBCVal,
          H_T.ownHiPlace γt (elemPlace ptr elemSz ((k + 1) + i)) x_i v_i)) := by
      apply BigSepL.bigSepL_eq; intro i _ _; rw [show k + (i + 1) = k + 1 + i by omega]
    rw [hshift, show k + 0 = k by omega]
    have hsub0 : subsliceBytes bs (0 * elemSz.bytesNat) elemSz.bytesNat = bs.take elemSz.bytesNat := by
      simp [subsliceBytes]
    iintro ⟨#Hi, Hsl, ⟨%v0, Hown0, Hrb0⟩, Hres_rest⟩
    have Hsl_rw : live_slice_pts (T := T) id ⟨k * elemSz.bytesNat⟩ (.own 1) bs ⊢@{IProp GF}
        live_slice_pts (T := T) id ⟨k * elemSz.bytesNat⟩ (.own 1) (bs.take elemSz.bytesNat ++ bs.drop elemSz.bytesNat) := by
      conv => lhs; rw [hsplit]
    ihave Hsl_tmp := Hsl_rw $$ Hsl
    icases (live_slice_pts_append id ⟨k * elemSz.bytesNat⟩ (.own 1)
        (bs.take elemSz.bytesNat) (bs.drop elemSz.bytesNat)).mp $$ Hsl_tmp with ⟨Hsl0, Hsl'⟩
    isplitl [Hsl0 Hown0 Hrb0]
    · iexists v0
      iapply (elemSliceRaw_to_ownHiPlace H_T hRaw elemSz elemAl hlay hdvd id ptr allocSz hprov
        hmeta_ptr hal_ptr γt k x v0 (bs.take elemSz.bytesNat) hlen0)
      isplitr; · iexact Hi
      isplitl [Hsl0]; · iexact Hsl0
      isplitl [Hown0]; · iexact Hown0
      rw [← hsub0]; iexact Hrb0
    · iapply (vecNonZstElems_of_liveSlicePts_aux H_T hRaw elemSz elemAl hlay hdvd id ptr allocSz
        hprov hmeta_ptr hal_ptr γt (k + 1) xs (bs.drop elemSz.bytesNat) hlen')
      isplitr; · iexact Hi
      isplitl [Hsl']
      · have hoff_eq : (⟨({ raw := k * elemSz.bytesNat } : Offset).bytesNat +
            (bs.take elemSz.bytesNat).length⟩ : Offset) = ⟨(k + 1) * elemSz.bytesNat⟩ := by
          dsimp only [Size.bytesNat] at hlen0 ⊢
          rw [hlen0, Nat.succ_mul]
        rw [hoff_eq]; iexact Hsl'
      · have heq_res : ([∗list] i ↦ x_i ∈ xs, iprop(∃ v_i : LLBCVal, H_T.ownRel γt x_i v_i ∗
              hRaw.rawBytes γt v_i (subsliceBytes bs ((i + 1) * elemSz.bytesNat) elemSz.bytesNat)) : IProp GF) =
            ([∗list] i ↦ x_i ∈ xs, iprop(∃ v_i : LLBCVal, H_T.ownRel γt x_i v_i ∗
              hRaw.rawBytes γt v_i (subsliceBytes (bs.drop elemSz.bytesNat) (i * elemSz.bytesNat) elemSz.bytesNat))) := by
          apply BigSepL.bigSepL_eq; intro i _ _
          have hsub_i : subsliceBytes bs ((i + 1) * elemSz.bytesNat) elemSz.bytesNat =
              subsliceBytes (bs.drop elemSz.bytesNat) (i * elemSz.bytesNat) elemSz.bytesNat := by
            conv => lhs; rw [hsplit]
            rw [show (i + 1) * elemSz.bytesNat = (bs.take elemSz.bytesNat).length + i * elemSz.bytesNat by
              rw [hlen0, Nat.succ_mul, Nat.add_comm]]
            exact subsliceBytes_add_append (bs.take elemSz.bytesNat) (bs.drop elemSz.bytesNat)
              (i * elemSz.bytesNat) elemSz.bytesNat
          rw [hsub_i]
        rw [← heq_res]; iexact Hres_rest

/-- Reconstruct `[∗list] i ↦ x_i ∈ xs, ∃ v_i, H_T.ownHiPlace γt (elemPlace ptr_new elemSz i) x_i v_i`
    at destination allocation `(id_new, ptr_new, allocSz_new)` from copied `live_slice_pts` and
    `VecElemRawResidue`. -/
theorem vecNonZstElems_of_liveSlicePts
    (H_T : HiTyRel T GF Eff pc) (hRaw : SemInterpRawOk H_T.semInterp)
    (elemSz : Size) (elemAl : Align)
    (hlay : H_T.semInterp.resolvedTy.ty.layout? T = some (.Sized elemSz elemAl))
    (hdvd : elemSz.bytes % elemAl.bytes = 0)
    (id_new : AllocId) (ptr_new : MrPtr) (allocSz_new : Size)
    (hprov : ptr_new.thin_pointer.provenance = some (id_new, ()))
    (hmeta_ptr : ptr_new.metadata = none)
    (hal_ptr : elemAl.isAligned ptr_new.thin_pointer.addr = true)
    (γt : LLBCThreadId) (xs : List H_T.HiTy) (bs : List ByteVal) :
    alloc_info (T := T) id_new .Heap ptr_new.thin_pointer.addr allocSz_new elemAl ∗
      live_slice_pts (T := T) id_new Size.ZERO (.own 1) bs ∗
      VecElemRawResidue H_T hRaw elemSz γt xs bs ⊢@{IProp GF}
      ([∗list] i ↦ x_i ∈ xs, iprop(∃ v_i : LLBCVal,
        H_T.ownHiPlace γt (elemPlace ptr_new elemSz i) x_i v_i)) := by
  have heq0 : ([∗list] i ↦ x_i ∈ xs, iprop(∃ v_i : LLBCVal,
        H_T.ownHiPlace γt (elemPlace ptr_new elemSz i) x_i v_i) : IProp GF) =
      ([∗list] i ↦ x_i ∈ xs, iprop(∃ v_i : LLBCVal,
        H_T.ownHiPlace γt (elemPlace ptr_new elemSz (0 + i)) x_i v_i)) := by
    apply BigSepL.bigSepL_eq; intro i _ _; simp
  rw [heq0]
  unfold VecElemRawResidue
  iintro ⟨#Hi, Hsl, %hlen, Hres⟩
  have hz_off : (⟨0 * elemSz.bytesNat⟩ : Offset) = Size.ZERO := by
    simp [Size.ZERO]
  iapply vecNonZstElems_of_liveSlicePts_aux H_T hRaw elemSz elemAl hlay hdvd id_new ptr_new allocSz_new
    hprov hmeta_ptr hal_ptr γt 0 xs bs hlen
  isplitr; · iexact Hi
  isplitl [Hsl]
  · rw [hz_off]; iexact Hsl
  iexact Hres

/-- **Layer-2 Element Buffer Relocation Across Byte-Level `copy_nonoverlapping` (`memcpy`)**:
    relocates all `xs.length` elements `H_T.ownHiPlace γt (elemPlace ptr_old elemSz i) x_i v_i`
    across any byte-preserving transfer from `(id_old, 0)` into `(id_new, 0)`, leaving
    `[∗list] i ↦ x_i ∈ xs, ∃ v_i, H_T.ownHiPlace γt (elemPlace ptr_new elemSz i) x_i v_i`
    plus full deallocatable `liveSlicePtsUninit T id_old Size.ZERO (.own 1) (cap_old * elemSz.bytesNat)`. -/
theorem vecNonZstElems_relocate_memcpy
    (H_T : HiTyRel T GF Eff pc) (hRaw : SemInterpRawOk H_T.semInterp)
    (elemSz : Size) (elemAl : Align)
    (hlay : H_T.semInterp.resolvedTy.ty.layout? T = some (.Sized elemSz elemAl))
    (hdvd : elemSz.bytes % elemAl.bytes = 0)
    (id_old id_new : AllocId) (ptr_old ptr_new : MrPtr) (allocSz_old allocSz_new : Size)
    (hprov_old : ptr_old.thin_pointer.provenance = some (id_old, ()))
    (hprov_new : ptr_new.thin_pointer.provenance = some (id_new, ()))
    (hmeta_new : ptr_new.metadata = none)
    (hal_new : elemAl.isAligned ptr_new.thin_pointer.addr = true)
    (γt : LLBCThreadId) (xs : List H_T.HiTy) (cap_old : Nat) (hle : xs.length ≤ cap_old)
    {E : CoPset} {Q : IProp GF} :
    alloc_info (T := T) id_old .Heap ptr_old.thin_pointer.addr allocSz_old elemAl ∗
      alloc_info (T := T) id_new .Heap ptr_new.thin_pointer.addr allocSz_new elemAl ∗
      ([∗list] i ↦ x_i ∈ xs, iprop(∃ v_i : LLBCVal,
        H_T.ownHiPlace γt (elemPlace ptr_old elemSz i) x_i v_i)) ∗
      liveSlicePtsUninit T id_old ⟨xs.length * elemSz.bytesNat⟩ (.own 1)
        ((cap_old - xs.length) * elemSz.bytesNat) ∗
      (∀ bs : List ByteVal,
        ⌜bs.length = xs.length * elemSz.bytesNat⌝ -∗
        live_slice_pts (T := T) id_old Size.ZERO (.own 1) bs -∗
        |={E}=>
          live_slice_pts (T := T) id_new Size.ZERO (.own 1) bs ∗
          liveSlicePtsUninit T id_old Size.ZERO (.own 1) (xs.length * elemSz.bytesNat) ∗ Q) ⊢@{IProp GF}
      |={E}=>
        ([∗list] i ↦ x_i ∈ xs, iprop(∃ v_i : LLBCVal,
          H_T.ownHiPlace γt (elemPlace ptr_new elemSz i) x_i v_i)) ∗
        liveSlicePtsUninit T id_old Size.ZERO (.own 1) (cap_old * elemSz.bytesNat) ∗ Q := by
  iintro ⟨#Hi_old, #Hi_new, Helems, Hun_tail, Hcopy⟩
  icases vecNonZstElems_to_liveSlicePts H_T hRaw elemSz elemAl hlay id_old ptr_old allocSz_old
      hprov_old γt xs $$ [Hi_old Helems] with ⟨%bs, Hsl_old, Hres⟩
  · iframe Hi_old Helems
  iunfold VecElemRawResidue at Hres
  icases Hres with ⟨%hlen, Hres_list⟩
  ihave Hupd := Hcopy $$ %bs [] Hsl_old
  · ipureintro; exact hlen
  imod Hupd with ⟨Hsl_new, Hun_head, HQ⟩
  imodintro
  isplitl [Hsl_new Hres_list]
  · iapply vecNonZstElems_of_liveSlicePts H_T hRaw elemSz elemAl hlay hdvd id_new ptr_new allocSz_new
      hprov_new hmeta_new hal_new γt xs bs
    isplitr; · iexact Hi_new
    isplitl [Hsl_new]; · iexact Hsl_new
    unfold VecElemRawResidue; isplitr; · { ipureintro; exact hlen }
    iexact Hres_list
  isplitl [Hun_head Hun_tail]
  · have hmul_sum : xs.length * elemSz.bytesNat + (cap_old - xs.length) * elemSz.bytesNat =
        cap_old * elemSz.bytesNat := by
      rw [← Nat.add_mul, Nat.add_sub_of_le hle]
    rw [← hmul_sum]
    iapply (liveSlicePtsUninit_split_at id_old Size.ZERO (.own 1)
      (xs.length * elemSz.bytesNat) ((cap_old - xs.length) * elemSz.bytesNat)).mpr
    isplitl [Hun_head]; · iexact Hun_head
    simp only [Size.ZERO, Size.bytesNat, Nat.zero_add]; iexact Hun_tail
  · iexact HQ

/-- **Buffer Relocation Theorem for `vecOwnRel`**:
    relocates a non-ZST `vecOwnRel H_T elemSz elemAl γt xs v_old` (`cap_old > 0`) into
    `vecOwnRel H_T elemSz elemAl γt xs v_new` at a new buffer `(ptr_new, cap_new)`
    (consuming the new uninitialized buffer `liveSlicePtsUninit T id_new Size.ZERO (.own 1) ...`
    via a byte-copy update and returning the old buffer's `stackSlotTok ∗ liveSlicePtsUninit`
    for `__rust_dealloc`). -/
theorem vecOwnRel_relocate_buffer
    (H_T : HiTyRel T GF Eff pc) (hRaw : SemInterpRawOk H_T.semInterp)
    (elemSz : Size) (elemAl : Align)
    (hlay : H_T.semInterp.resolvedTy.ty.layout? T = some (.Sized elemSz elemAl))
    (hdvd : elemSz.bytes % elemAl.bytes = 0)
    (hnz : elemSz.bytesNat ≠ 0)
    (γt : LLBCThreadId) (xs : List H_T.HiTy) (v_old v_new : LLBCVal)
    (ptr_old ptr_new : MrPtr) (cap_old cap_new len : Int)
    (id_new : AllocId) (allocSz_new : Size)
    (hex_old : extractVecFields? v_old = some (ptr_old, cap_old, len))
    (hcap_old_pos : cap_old ≠ 0)
    (hex_new : extractVecFields? v_new = some (ptr_new, cap_new, len))
    (hcap_new_le : len ≤ cap_new)
    (hcap_new_pos : cap_new ≠ 0)
    (hcap_new_rep : (IntType.usizeTy T).canRepresent cap_new = true)
    (hptr_new_pos : 0 < ptr_new.thin_pointer.addr)
    (hmeta_new : ptr_new.metadata = none)
    (hal_new : elemAl.isAligned ptr_new.thin_pointer.addr = true)
    (halloc_new : VecAllocPure T elemSz elemAl ptr_new cap_new id_new allocSz_new)
    {E : CoPset} {Q : IProp GF} :
    vecOwnRel H_T elemSz elemAl γt xs v_old ∗
      alloc_info (T := T) id_new .Heap ptr_new.thin_pointer.addr allocSz_new elemAl ∗
      liveSlicePtsUninit T id_new ⟨xs.length * elemSz.bytesNat⟩ (.own 1)
        ((cap_new.toNat - xs.length) * elemSz.bytesNat) ∗
      (∀ (id_old : AllocId) (allocSz_old : Size) (bs : List ByteVal),
        ⌜ptr_old.thin_pointer.provenance = some (id_old, ()) ∧
          allocSz_old.bytesNat = cap_old.toNat * elemSz.bytesNat ∧
          bs.length = xs.length * elemSz.bytesNat⌝ -∗
        alloc_info (T := T) id_old .Heap ptr_old.thin_pointer.addr allocSz_old elemAl -∗
        live_slice_pts (T := T) id_old Size.ZERO (.own 1) bs -∗
        |={E}=>
          live_slice_pts (T := T) id_new Size.ZERO (.own 1) bs ∗
          liveSlicePtsUninit T id_old Size.ZERO (.own 1) (xs.length * elemSz.bytesNat) ∗ Q) ⊢@{IProp GF}
      |={E}=>
        vecOwnRel H_T elemSz elemAl γt xs v_new ∗
        (∃ (id_old : AllocId) (allocSz_old : Size),
          ⌜ptr_old.thin_pointer.provenance = some (id_old, ()) ∧
            allocSz_old.bytesNat = cap_old.toNat * elemSz.bytesNat ∧
            0 < ptr_old.thin_pointer.addr ∧ ptr_old.metadata = none ∧
            elemAl.isAligned ptr_old.thin_pointer.addr = true ∧
            0 < allocSz_old.bytesNat ∧
            allocSz_old.bytes ≤ vecIsizeMax - (elemAl.bytes - 1) ∧
            SpecInt.inBounds (ptr_old.thin_pointer.addr + allocSz_old.bytes) .Unsigned (Target.ptrSize T) = true⌝ ∗
          alloc_info (T := T) id_old .Heap ptr_old.thin_pointer.addr allocSz_old elemAl ∗
          liveSlicePtsUninit T id_old Size.ZERO (.own 1) allocSz_old.bytesNat) ∗
        Q := by
  have hz_b : (elemSz.bytesNat == 0) = false := beq_false_of_ne hnz
  have hcap_old_b : (cap_old == 0) = false := beq_false_of_ne hcap_old_pos
  have hcap_new_b : (cap_new == 0) = false := beq_false_of_ne hcap_new_pos
  have hold_eq : vecOwnRel H_T elemSz elemAl γt xs v_old =
      iprop(⌜VecHeaderPure T elemAl ptr_old cap_old len xs.length⌝ ∗
        ⌜len ≤ cap_old⌝ ∗
        ∃ (id : AllocId) (allocSz : Size),
          ⌜VecAllocPure T elemSz elemAl ptr_old cap_old id allocSz⌝ ∗
          alloc_info (T := T) id .Heap ptr_old.thin_pointer.addr allocSz elemAl ∗
          liveSlicePtsUninit (T := T) id ⟨xs.length * elemSz.bytesNat⟩ (.own 1)
            ((cap_old.toNat - xs.length) * elemSz.bytesNat) ∗
          [∗list] i ↦ x_i ∈ xs, iprop(∃ v_i : LLBCVal,
            H_T.ownHiPlace γt (elemPlace ptr_old elemSz i) x_i v_i)) := by
    unfold vecOwnRel; rw [hex_old]; dsimp only
    simp only [hz_b, hcap_old_b, Bool.false_eq_true, ↓reduceIte]
  rw [hold_eq]
  iintro ⟨⟨%hp_old, %hle_old, %id_old, %allocSz_old, %hal_old, #Hi_old, Hun_old_tail, Helems⟩,
    #Hi_new, Hun_new_tail, Hcopy⟩
  have hlen_eq : len = (xs.length : Int) := by simpa [Int.ofNat_eq_natCast] using hp_old.1
  have hle_nat : xs.length ≤ cap_old.toNat := by
    have hc0 : 0 ≤ cap_old := hp_old.2.1
    have htoNat : (cap_old.toNat : Int) = cap_old := Int.toNat_of_nonneg hc0
    have h1 : (xs.length : Int) ≤ (cap_old.toNat : Int) := by
      rw [htoNat, ← hlen_eq]; exact hle_old
    exact Int.ofNat_le.mp h1
  have hcap_new_nonneg : 0 ≤ cap_new := by
    rw [hlen_eq] at hcap_new_le; omega
  have hasz_old_pos : 0 < allocSz_old.bytesNat := by
    have h1 := hal_old.2.1
    have hpos_sz : 0 < elemSz.bytesNat := Nat.pos_of_ne_zero hnz
    have hpos_cap : 0 < cap_old.toNat := by
      have hc0 : 0 ≤ cap_old := hp_old.2.1
      have : (xs.length : Int) ≤ cap_old := hlen_eq ▸ hle_old
      omega
    rw [h1]; exact Nat.mul_pos hpos_cap hpos_sz
  ihave Hupd := vecNonZstElems_relocate_memcpy H_T hRaw elemSz elemAl hlay hdvd id_old id_new ptr_old ptr_new
      allocSz_old allocSz_new hal_old.1 halloc_new.1 hmeta_new hal_new γt xs cap_old.toNat hle_nat
      (E := E) (Q := Q) $$
      [Helems Hun_old_tail Hcopy]
  · isplitr; · iexact Hi_old
    isplitr; · iexact Hi_new
    isplitl [Helems]; · iexact Helems
    isplitl [Hun_old_tail]; · iexact Hun_old_tail
    iintro %bs %hbs_len Hsl_old
    iapply Hcopy $$ %id_old %allocSz_old %bs [] Hi_old Hsl_old
    ipureintro; exact ⟨hal_old.1, hal_old.2.1, hbs_len⟩
  imod Hupd with ⟨Helems_new, Hun_old_all, HQ⟩
  imodintro
  unfold vecOwnRel
  rw [hex_new]; dsimp only
  simp only [hz_b, hcap_new_b, Bool.false_eq_true, ↓reduceIte]
  have hp_new : VecHeaderPure T elemAl ptr_new cap_new len xs.length :=
    ⟨hp_old.1, hcap_new_nonneg, hp_old.2.2.1, hcap_new_rep, hptr_new_pos, hmeta_new, hp_old.2.2.2.2.2.2.1, hal_new⟩
  isplitl [Hun_new_tail Helems_new]
  · isplitr; · ipureintro; exact hp_new
    isplitr; · ipureintro; exact hcap_new_le
    iexists id_new, allocSz_new
    isplitr; · ipureintro; exact halloc_new
    isplitr; · iexact Hi_new
    iframe Hun_new_tail Helems_new
  isplitl [Hun_old_all]
  · iexists id_old, allocSz_old
    isplitr
    · ipureintro
      exact ⟨hal_old.1, hal_old.2.1, hp_old.2.2.2.2.1, hp_old.2.2.2.2.2.1, hp_old.2.2.2.2.2.2.2,
        hasz_old_pos, hal_old.2.2.1, hal_old.2.2.2⟩
    isplitr; · iexact Hi_old
    rw [hal_old.2.1]; iexact Hun_old_all
  · iexact HQ

end VecRawRelocationEngine

/-! ## Section 4: `copy_nonoverlapping`, `__rust_realloc`, & `RawVecInner::grow_amortized` -/

section RawByteCopySection

variable {T : Type} {GF : BundledGFunctors} {hlc : HasLC} [InvGS_gen hlc GF] [BasicMemGS T GF]

/-- Structural byte-by-byte induction splitting `live_slice_pts` + `liveSlicePtsUninit` across `n`
    sequential 1-byte steps (supporting both `copy_nonoverlapping` and `__rust_realloc`). -/
theorem rawByte_slice_copy_induction
    (P_step : Nat → Nat → ByteVal → IProp GF)
    (id_src id_dst : AllocId) (srcOff dstOff : Nat)
    (hStep : ∀ (k : Nat) (b_k : ByteVal),
      P_step k 1 b_k ∗
      live_byte_pts (T := T) id_src ⟨srcOff + k⟩ (.own 1) b_k ∗
      liveSlicePtsUninit T id_dst ⟨dstOff + k⟩ (.own 1) 1 ⊢@{IProp GF}
        |={⊤}=>
          live_byte_pts (T := T) id_src ⟨srcOff + k⟩ (.own 1) b_k ∗
          live_byte_pts (T := T) id_dst ⟨dstOff + k⟩ (.own 1) b_k) :
    ∀ (k : Nat) (bs : List ByteVal),
      ([∗list] j ↦ b_j ∈ bs, P_step (k + j) 1 b_j) ∗
      live_slice_pts (T := T) id_src ⟨srcOff + k⟩ (.own 1) bs ∗
      liveSlicePtsUninit T id_dst ⟨dstOff + k⟩ (.own 1) bs.length ⊢@{IProp GF}
        |={⊤}=>
          live_slice_pts (T := T) id_src ⟨srcOff + k⟩ (.own 1) bs ∗
          live_slice_pts (T := T) id_dst ⟨dstOff + k⟩ (.own 1) bs
  | k, [] => by
    rw [BigSepL.bigSepL_nil.to_eq]
    iintro ⟨_, _, _⟩
    imodintro
    isplitr <;> (iapply (live_slice_pts_nil _ _ (.own 1)).mpr; itrivial)
  | k, b0 :: bs => by
    rw [BigSepL.bigSepL_cons.to_eq]
    have hshift : ([∗list] j ↦ b_j ∈ bs, P_step (k + (j + 1)) 1 b_j : IProp GF) =
        ([∗list] j ↦ b_j ∈ bs, P_step ((k + 1) + j) 1 b_j) := by
      apply BigSepL.bigSepL_eq; intro j _ _; rw [show k + (j + 1) = k + 1 + j by omega]
    rw [hshift, show k + 0 = k by omega]
    simp only [List.length_cons, Nat.add_comm bs.length 1]
    iintro ⟨⟨Hp0, Hp_rest⟩, Hsrc, Hdst⟩
    icases (live_slice_pts_cons id_src ⟨srcOff + k⟩ (.own 1) b0 bs).mp $$ Hsrc with ⟨Hb_src, Hsl_src⟩
    icases (liveSlicePtsUninit_split_at id_dst ⟨dstOff + k⟩ (.own 1) 1 bs.length).mp $$ Hdst with
      ⟨Hu0, Hu_rest⟩
    ihave Hupd0 := hStep k b0 $$ [Hp0 Hb_src Hu0]
    · iframe Hp0 Hb_src Hu0
    imod Hupd0 with ⟨Hb_src', Hb_dst0⟩
    ihave Hupd_rest := rawByte_slice_copy_induction P_step id_src id_dst srcOff dstOff hStep
        (k + 1) bs $$ [Hp_rest Hsl_src Hu_rest]
    · isplitl [Hp_rest]; · iexact Hp_rest
      isplitl [Hsl_src]
      · have h1 : (⟨({ raw := srcOff + k } : Offset).bytesNat + 1⟩ : Offset) = ⟨srcOff + (k + 1)⟩ := by
          dsimp only [Size.bytesNat]; rw [Nat.add_assoc]
        rw [h1]; iexact Hsl_src
      · have h2 : (⟨({ raw := dstOff + k } : Offset).bytesNat + 1⟩ : Offset) = ⟨dstOff + (k + 1)⟩ := by
          dsimp only [Size.bytesNat]; rw [Nat.add_assoc]
        rw [h2]; iexact Hu_rest
    imod Hupd_rest with ⟨Hsl_src', Hsl_dst'⟩
    imodintro
    isplitl [Hb_src' Hsl_src']
    · iapply (live_slice_pts_cons id_src ⟨srcOff + k⟩ (.own 1) b0 bs).mpr
      isplitl [Hb_src']; · iexact Hb_src'
      have h1 : (⟨({ raw := srcOff + k } : Offset).bytesNat + 1⟩ : Offset) = ⟨srcOff + (k + 1)⟩ := by
        dsimp only [Size.bytesNat]; rw [Nat.add_assoc]
      rw [h1]; iexact Hsl_src'
    · iapply (live_slice_pts_cons id_dst ⟨dstOff + k⟩ (.own 1) b0 bs).mpr
      isplitl [Hb_dst0]; · iexact Hb_dst0
      have h2 : (⟨({ raw := dstOff + k } : Offset).bytesNat + 1⟩ : Offset) = ⟨dstOff + (k + 1)⟩ := by
        dsimp only [Size.bytesNat]; rw [Nat.add_assoc]
      rw [h2]; iexact Hsl_dst'

end RawByteCopySection

section RawVecGrowAmortized

variable {T : Type} [Target T] {GF : BundledGFunctors} {hlc : HasLC}
  [InvGS_gen hlc GF] [BasicMemGS T GF] [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF] [LLBCBaseGS GF]
  {Eff : _root_.ITree.Effect.{0}} {pc : ProgCtx T}

/-- Reusable byte-preserving `live_fn_spec` contract for `core::intrinsics::copy_nonoverlapping`
    (covering both ZST `count * elemSz = 0` no-op and non-ZST `bs.length = count * elemSz`
    contiguous `live_slice_pts` relocation). -/
def copyNonoverlappingLiveSpec (_env : GlobalEnv (BasicMem T))
    (srcPtr dstPtr : ThinPointer (BasicProvenance Unit))
    (id_src id_dst : AllocId) (srcOff dstOff count elemBytes : Nat)
    (bs : List ByteVal)
    (srcTy dstTy : Ty) :
    (SpecList (MrValue × Ty) → IProp GF) × (MrValue → IProp GF) :=
  ( fun args => iprop(
      ⌜args = [(.Ptr (srcPtr.widen none), srcTy), (.Ptr (dstPtr.widen none), dstTy),
          (.Int (Int.ofNat count), u64Ty)] ∧
        bs.length = count * elemBytes⌝ ∗
      live_slice_pts (T := T) id_src ⟨srcOff⟩ (.own 1) bs ∗
      liveSlicePtsUninit T id_dst ⟨dstOff⟩ (.own 1) bs.length),
    fun rv => iprop(
      ⌜rv = unitValue⌝ ∗
      live_slice_pts (T := T) id_src ⟨srcOff⟩ (.own 1) bs ∗
      live_slice_pts (T := T) id_dst ⟨dstOff⟩ (.own 1) bs) )

/-- Reusable `live_fn_spec` contract for `alloc::alloc::__rust_realloc` (matching
    `Lower.lean:2536–2600`): takes the full owned old block (`stackSlotTok id_old ... oldSz al`,
    initialized prefix `live_slice_pts id_old 0 bs`, and trailing uninit bytes), and returns a fresh
    `id_new, ptr_new` allocation of size `newSz` containing `bs` at offset `0` and trailing
    `liveSlicePtsUninit` of length `newSz - bs.length` (while freeing `id_old`)! -/
def rustReallocLiveSpec
    (oldPtr : ThinPointer (BasicProvenance Unit)) (id_old : AllocId)
    (oldSz newSz : Size) (al : Align) (d : Int) (bs : List ByteVal) :
    (SpecList (MrValue × Ty) → IProp GF) × (MrValue → IProp GF) :=
  ( fun args => iprop(
      ⌜args = [(.Ptr (oldPtr.widen none), stdThinRawTy),
          (.Int oldSz.bytes, u64Ty), (.Int d, u64Ty), (.Int newSz.bytes, u64Ty)] ∧
        oldPtr.provenance = some (id_old, ()) ∧
        al.bytes = d ∧ IsValidStdAlign d ∧
        0 < oldSz.bytes ∧ 0 < newSz.bytes ∧
        bs.length ≤ oldSz.bytesNat ∧ bs.length ≤ newSz.bytesNat⌝ ∗
      stackSlotTok T id_old .Heap oldPtr.addr oldSz al ∗
      live_slice_pts (T := T) id_old Size.ZERO (.own 1) bs ∗
      liveSlicePtsUninit T id_old ⟨bs.length⟩ (.own 1) (oldSz.bytesNat - bs.length)),
    fun rv => iprop(
      ∃ (id_new : AllocId) (ptr_new : ThinPointer (BasicProvenance Unit)),
        ⌜rv = .Ptr (ptr_new.widen none) ∧
          ptr_new.provenance = some (id_new, ()) ∧
          0 < ptr_new.addr ∧ al.isAligned ptr_new.addr = true ∧
          SpecInt.inBounds (ptr_new.addr + newSz.bytes) .Unsigned (Target.ptrSize T) = true ∧
          SpecInt.inBounds ptr_new.addr .Unsigned (Target.ptrSize T) = true⌝ ∗
        stackSlotTok T id_new .Heap ptr_new.addr newSz al ∗
        live_slice_pts (T := T) id_new Size.ZERO (.own 1) bs ∗
        liveSlicePtsUninit T id_new ⟨bs.length⟩ (.own 1) (newSz.bytesNat - bs.length)) )

/-- High-level `NaPool γt (↑unsyncN)`-absorbing `LFnSpec` for `RawVecInner::grow_amortized(&mut self, len, additional)`
    (for `additional = 1`, covering both `cap == 0` initial allocation at `minNonZeroCap`,
    `cap > 0` amortized doubling to `growAmortizedCap`, and `capacity_overflow` / OOM `TermPost .Abort`). -/
noncomputable def rawVecGrowAmortizedCoreSpec
    (H_T : HiTyRel T GF Eff pc) (elemSz : Size) (elemAl : Align)
    (vecSem : SemTyInterp T GF pc) (br : VecSemBridge pc vecSem)
    (hZst : elemSz.bytesNat = 0 → VecZstShareSpec H_T)
    (callerPtrTy : PtrType)
    (MSpecs : LLBCThreadId → MagicSpecs GF Eff) (TermPost : TerminationInfo → IProp GF)
    (p_v : MrPlace) (xs : List H_T.HiTy) (x : H_T.HiTy)
    (Ψ : Unit × List H_T.HiTy → IProp GF) : LFnSpec GF where
  Pre γt args := iprop(∃ (v_vec : LLBCVal),
    ⌜args = [(.Ptr p_v.ptr, .Ptr callerPtrTy),
        (.Int (Int.ofNat xs.length), .Int (IntType.usizeTy T)),
        (.Int 1, .Int (IntType.usizeTy T))] ∧
      p_v.ptr.metadata = none ∧ p_v.aligned = true ∧
      p_v.ptr.thin_pointer.addr ≠ 0 ∧
      elemSz.bytesNat ≠ 0⌝ ∗
    (vecHiTyRelWithSem H_T elemSz elemAl vecSem br hZst).ownHiPlace γt p_v xs v_vec ∗
    live_place_inbounds T p_v ((Target.ptrSize T).mulNat 3) ∗
    NaPool γt (↑unsyncN) ∗
    wpWith (MSpecs γt) ⊤ TermPost (vec_push_itree (vecRustLayout elemSz elemAl) xs x) Ψ)
  Post γt rv := iprop(∃ (v_vec' : LLBCVal) (ptr' : MrPtr) (cap' : Int),
    ⌜rv = .Tuple [] ∧
      extractVecFields? v_vec' = some (ptr', cap', Int.ofNat xs.length) ∧
      Int.ofNat xs.length < cap' ∧
      cap'.toNat = growAmortizedCap elemSz.bytesNat xs.length ∧
      vecPushSafeBound (vecRustLayout elemSz elemAl) xs.length = true⌝ ∗
    (vecHiTyRelWithSem H_T elemSz elemAl vecSem br hZst).ownHiPlace γt p_v xs v_vec' ∗
    live_place_inbounds T p_v ((Target.ptrSize T).mulNat 3) ∗
    NaPool γt (↑unsyncN) ∗
    Ψ ((), xs ++ [x]))

theorem rawVecGrowAmortizedCoreSpec_mono
    (H_T : HiTyRel T GF Eff pc) (elemSz : Size) (elemAl : Align)
    (vecSem : SemTyInterp T GF pc) (br : VecSemBridge pc vecSem)
    (hZst : elemSz.bytesNat = 0 → VecZstShareSpec H_T)
    (callerPtrTy : PtrType)
    (MSpecs : LLBCThreadId → MagicSpecs GF Eff) (TermPost : TerminationInfo → IProp GF)
    (func : Function) (p_v : MrPlace) (xs : List H_T.HiTy) (x : H_T.HiTy)
    (Ψ₁ Ψ₂ : Unit × List H_T.HiTy → IProp GF)
    (hback : Ψ₂ ((), xs ++ [x]) ⊢@{IProp GF} Ψ₁ ((), xs ++ [x]))
    (hfwd : Ψ₁ ((), xs ++ [x]) ⊢@{IProp GF} Ψ₂ ((), xs ++ [x])) :
    lfn_spec pc TermPost func
        (rawVecGrowAmortizedCoreSpec H_T elemSz elemAl vecSem br hZst callerPtrTy MSpecs TermPost p_v xs x Ψ₁) ⊢@{IProp GF}
      lfn_spec pc TermPost func
        (rawVecGrowAmortizedCoreSpec H_T elemSz elemAl vecSem br hZst callerPtrTy MSpecs TermPost p_v xs x Ψ₂) := by
  refine lfn_spec_mono pc TermPost func _ _ ?_ ?_
  · intro γt args
    iunfold rawVecGrowAmortizedCoreSpec
    iintro ⟨%v_vec, %ha, Hhi, #Hinb, Hpool, Hwp⟩
    iexists v_vec
    isplitr; · ipureintro; exact ha
    isplitl [Hhi]; · iexact Hhi
    isplitr; · iexact Hinb
    isplitl [Hpool]; · iexact Hpool
    cases h : vecPushSafeBound (vecRustLayout elemSz elemAl) xs.length
    · rw [wpWith_vec_push_itree_unsafe_eq h, wpWith_vec_push_itree_unsafe_eq h]; iexact Hwp
    · rw [wpWith_vec_push_itree_safe_eq h, wpWith_vec_push_itree_safe_eq h]
      imod Hwp with Hψ; imodintro; iapply hback; iexact Hψ
  · intro γt rv
    iunfold rawVecGrowAmortizedCoreSpec
    iintro ⟨%v_vec', %ptr', %cap', %hp, Hhi, #Hinb, Hpool, Hψ⟩
    iexists v_vec', ptr', cap'
    isplitr; · ipureintro; exact hp
    isplitl [Hhi]; · iexact Hhi
    isplitr; · iexact Hinb
    isplitl [Hpool]; · iexact Hpool
    iapply hfwd; iexact Hψ

omit [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF] in
/-- Compositional `RawVecInner::grow_amortized` separation-logic buffer transition theorem
    connecting `vecHiTyRelWithSem`'s `ownHiPlace` (over `cap == 0` initial `__rust_alloc` OR
    `cap > 0` `__rust_realloc` / `copy_nonoverlapping` + `__rust_dealloc`) cleanly to
    `vecOwnRel ... xs v_vec'` with `cap'.toNat = growAmortizedCap elemSz.bytesNat xs.length`
    whenever `vecPushSafeBound (vecRustLayout elemSz elemAl) xs.length = true`. -/
theorem vecOwnRel_growAmortized_step
    (hwide : Target.WidePtrWf T) (hptrSize : Target.ptrSize T = Size.fromBytesConst 8)
    (H_T : HiTyRel T GF Eff pc) (hRaw : SemInterpRawOk H_T.semInterp)
    (elemSz : Size) (elemAl : Align)
    (hlay : H_T.semInterp.resolvedTy.ty.layout? T = some (.Sized elemSz elemAl))
    (hdvd : elemSz.bytes % elemAl.bytes = 0)
    (hnz : elemSz.bytesNat ≠ 0)
    (γt : LLBCThreadId) (xs : List H_T.HiTy)
    (hsafe : vecPushSafeBound (vecRustLayout elemSz elemAl) xs.length = true)
    (v_old v_new : LLBCVal)
    (ptr_old ptr_new : MrPtr) (cap_old cap_new len : Int)
    (id_new : AllocId) (allocSz_new : Size)
    (hex_old : extractVecFields? v_old = some (ptr_old, cap_old, len))
    (hex_new : extractVecFields? v_new = some (ptr_new, cap_new, len))
    (hcap_new_eq : cap_new.toNat = growAmortizedCap elemSz.bytesNat xs.length)
    (hcap_new_nonneg : 0 ≤ cap_new)
    (hptr_new_pos : 0 < ptr_new.thin_pointer.addr)
    (hmeta_new : ptr_new.metadata = none)
    (hal_new : elemAl.isAligned ptr_new.thin_pointer.addr = true)
    (hprov_new : ptr_new.thin_pointer.provenance = some (id_new, ()))
    (hasz_new_eq : allocSz_new.bytesNat = cap_new.toNat * elemSz.bytesNat)
    (hinb_new : SpecInt.inBounds (ptr_new.thin_pointer.addr + allocSz_new.bytes) .Unsigned (Target.ptrSize T) = true)
    {E : CoPset} {Q : IProp GF} :
    let _ := hwide
    vecOwnRel H_T elemSz elemAl γt xs v_old ∗
      alloc_info (T := T) id_new .Heap ptr_new.thin_pointer.addr allocSz_new elemAl ∗
      liveSlicePtsUninit T id_new ⟨xs.length * elemSz.bytesNat⟩ (.own 1)
        ((cap_new.toNat - xs.length) * elemSz.bytesNat) ∗
      (if cap_old == 0 then |={E}=> Q
       else
        ∀ (id_old : AllocId) (allocSz_old : Size) (bs : List ByteVal),
          ⌜ptr_old.thin_pointer.provenance = some (id_old, ()) ∧
            allocSz_old.bytesNat = cap_old.toNat * elemSz.bytesNat ∧
            bs.length = xs.length * elemSz.bytesNat⌝ -∗
          alloc_info (T := T) id_old .Heap ptr_old.thin_pointer.addr allocSz_old elemAl -∗
          live_slice_pts (T := T) id_old Size.ZERO (.own 1) bs -∗
          |={E}=>
            live_slice_pts (T := T) id_new Size.ZERO (.own 1) bs ∗
            liveSlicePtsUninit T id_old Size.ZERO (.own 1) (xs.length * elemSz.bytesNat) ∗
            (alloc_info (T := T) id_old .Heap ptr_old.thin_pointer.addr allocSz_old elemAl ∗
              liveSlicePtsUninit T id_old Size.ZERO (.own 1) allocSz_old.bytesNat -∗ |={E}=> Q)) ⊢@{IProp GF}
      |={E}=> vecOwnRel H_T elemSz elemAl γt xs v_new ∗ Q := by
  have hz_b : (elemSz.bytesNat == 0) = false := beq_false_of_ne hnz
  have hcap_new_pos : cap_new ≠ 0 := by
    have hpos := growAmortizedCap_pos elemSz.bytesNat xs.length
    omega
  have hcap_new_b : (cap_new == 0) = false := beq_false_of_ne hcap_new_pos
  have hcap_new_rep : (IntType.usizeTy T).canRepresent cap_new = true := by
    have hr := vecPushSafeBound_growCap_canRep_usize hptrSize hnz hsafe
    have hcn : cap_new = Int.ofNat (growAmortizedCap elemSz.bytesNat xs.length) := by
      rw [← hcap_new_eq]; exact (Int.toNat_of_nonneg hcap_new_nonneg).symm
    rw [hcn]; exact hr
  have hasz_new_le : allocSz_new.bytes ≤ vecIsizeMax - (elemAl.bytes - 1) := by
    have hb := vecPushSafeBound_growCap_bytes_le hnz hsafe
    have h1 : allocSz_new.bytes = Int.ofNat (growAmortizedCap elemSz.bytesNat xs.length * elemSz.bytesNat) := by
      dsimp only [Size.bytes, Size.bytesNat] at hasz_new_eq hcap_new_eq ⊢
      rw [← hcap_new_eq, ← hasz_new_eq]
    rw [h1]; exact hb
  have halloc_new : VecAllocPure T elemSz elemAl ptr_new cap_new id_new allocSz_new :=
    ⟨hprov_new, hasz_new_eq, hasz_new_le, hinb_new⟩
  by_cases hcap0 : cap_old == 0
  · simp only [hcap0, ↓reduceIte]
    have hsucc : xs.length + 1 ≤ cap_new.toNat := by
      rw [hcap_new_eq]; exact curLen_succ_le_growAmortizedCap _ _
    have hle_new : Int.ofNat xs.length ≤ cap_new := by
      have : (xs.length : Int) ≤ (cap_new.toNat : Int) := Int.ofNat_le.mpr (by omega)
      rw [Int.toNat_of_nonneg hcap_new_nonneg] at this; exact this
    have hold_eq : vecOwnRel H_T elemSz elemAl γt xs v_old =
        iprop(⌜VecHeaderPure T elemAl ptr_old cap_old len xs.length⌝ ∗ ⌜len ≤ cap_old⌝ ∗ ⌜xs = []⌝) := by
      unfold vecOwnRel; rw [hex_old]; dsimp only
      simp only [hz_b, hcap0, Bool.false_eq_true, ↓reduceIte]
    rw [hold_eq]
    iintro ⟨⟨%hp_old, _, %hxs⟩, #Hi_new, Hun_new, HQ⟩
    subst hxs
    have hlen0 : len = Int.ofNat ([] : List H_T.HiTy).length := hp_old.1
    have hle_new' : len ≤ cap_new := hlen0 ▸ hle_new
    imod HQ with HQ'
    imodintro
    isplitr [HQ']
    · unfold vecOwnRel; rw [hex_new]; dsimp only
      simp only [hz_b, hcap_new_b, Bool.false_eq_true, ↓reduceIte]
      isplitr
      · ipureintro
        exact ⟨hlen0, hcap_new_nonneg, hp_old.2.2.1, hcap_new_rep, hptr_new_pos, hmeta_new,
          hp_old.2.2.2.2.2.2.1, hal_new⟩
      isplitr; · ipureintro; exact hle_new'
      iexists id_new, allocSz_new
      isplitr; · ipureintro; exact halloc_new
      isplitr; · iexact Hi_new
      isplitl [Hun_new]; · iexact Hun_new
      rw [BigSepL.bigSepL_nil.to_eq]; itrivial
    · iexact HQ'
  · have hcap_ne : cap_old ≠ 0 := by simpa [beq_iff_eq] using hcap0
    simp only [hcap0, Bool.false_eq_true, ↓reduceIte]
    have hsucc : xs.length + 1 ≤ cap_new.toNat := by
      rw [hcap_new_eq]; exact curLen_succ_le_growAmortizedCap _ _
    iintro ⟨Hold, #Hi_new, Hun_new, Hcopy⟩
    have hold_eq : vecOwnRel H_T elemSz elemAl γt xs v_old =
        iprop(⌜VecHeaderPure T elemAl ptr_old cap_old len xs.length⌝ ∗
          ⌜len ≤ cap_old⌝ ∗
          ∃ (id : AllocId) (allocSz : Size),
            ⌜VecAllocPure T elemSz elemAl ptr_old cap_old id allocSz⌝ ∗
            alloc_info (T := T) id .Heap ptr_old.thin_pointer.addr allocSz elemAl ∗
            liveSlicePtsUninit T id ⟨xs.length * elemSz.bytesNat⟩ (.own 1)
              ((cap_old.toNat - xs.length) * elemSz.bytesNat) ∗
            [∗list] i ↦ x_i ∈ xs, iprop(∃ v_i : LLBCVal,
              H_T.ownHiPlace γt (elemPlace ptr_old elemSz i) x_i v_i)) := by
      unfold vecOwnRel; rw [hex_old]; dsimp only
      simp only [hz_b, hcap0, Bool.false_eq_true, ↓reduceIte]
    icases (by rw [hold_eq] :
      vecOwnRel H_T elemSz elemAl γt xs v_old ⊢@{IProp GF}
        ⌜VecHeaderPure T elemAl ptr_old cap_old len xs.length⌝ ∗
        ⌜len ≤ cap_old⌝ ∗
        ∃ (id : AllocId) (allocSz : Size),
          ⌜VecAllocPure T elemSz elemAl ptr_old cap_old id allocSz⌝ ∗
          alloc_info (T := T) id .Heap ptr_old.thin_pointer.addr allocSz elemAl ∗
          liveSlicePtsUninit T id ⟨xs.length * elemSz.bytesNat⟩ (.own 1)
            ((cap_old.toNat - xs.length) * elemSz.bytesNat) ∗
          [∗list] i ↦ x_i ∈ xs, iprop(∃ v_i : LLBCVal,
            H_T.ownHiPlace γt (elemPlace ptr_old elemSz i) x_i v_i)) $$ Hold with
      ⟨%hp_old, %hle_old, %id_old, %allocSz_old, %hal_old, #Hi_old, Hun_old_tail, Helems⟩
    have hlen_eq : len = Int.ofNat xs.length := hp_old.1
    have hle_new' : len ≤ cap_new := by
      rw [hlen_eq]
      have : (xs.length : Int) ≤ (cap_new.toNat : Int) := Int.ofNat_le.mpr (by omega)
      rw [Int.toNat_of_nonneg hcap_new_nonneg] at this; exact this
    have hcap_old_nonneg : 0 ≤ cap_old := hp_old.2.1
    have hle_nat : xs.length ≤ cap_old.toNat := by
      simp only [Int.ofNat_eq_natCast] at hlen_eq
      omega
    ihave Hupd := vecNonZstElems_relocate_memcpy H_T hRaw elemSz elemAl hlay hdvd id_old id_new ptr_old ptr_new
        allocSz_old allocSz_new hal_old.1 hprov_new hmeta_new hal_new γt xs cap_old.toNat hle_nat
        (E := E) (Q := iprop(alloc_info (T := T) id_old .Heap ptr_old.thin_pointer.addr allocSz_old elemAl ∗
          liveSlicePtsUninit T id_old Size.ZERO (.own 1) allocSz_old.bytesNat -∗ |={E}=> Q)) $$
        [Helems Hun_old_tail Hcopy]
    · isplitr; · iexact Hi_old
      isplitr; · iexact Hi_new
      isplitl [Helems]; · iexact Helems
      isplitl [Hun_old_tail]; · iexact Hun_old_tail
      iintro %bs %hbs_len Hsl_old
      iapply Hcopy $$ %id_old %allocSz_old %bs [] Hi_old Hsl_old
      ipureintro; exact ⟨hal_old.1, hal_old.2.1, hbs_len⟩
    imod Hupd with ⟨Helems_new, Hun_old_all, Hdealloc⟩
    ihave HQupd := Hdealloc $$ [Hun_old_all]
    · isplitr; · iexact Hi_old
      rw [← hal_old.2.1]; iexact Hun_old_all
    imod HQupd with HQ'
    imodintro
    isplitr [HQ']
    · unfold vecOwnRel; rw [hex_new]; dsimp only
      simp only [hz_b, hcap_new_b, Bool.false_eq_true, ↓reduceIte]
      isplitr
      · ipureintro
        exact ⟨hlen_eq, hcap_new_nonneg, hp_old.2.2.1, hcap_new_rep, hptr_new_pos, hmeta_new,
          hp_old.2.2.2.2.2.2.1, hal_new⟩
      isplitr; · ipureintro; exact hle_new'
      iexists id_new, allocSz_new
      isplitr; · ipureintro; exact halloc_new
      isplitr; · iexact Hi_new
      iframe Hun_new Helems_new
    · iexact HQ'

omit [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF] in
/-- `wpWith`-coupled 0-step entry adapter for `rawVecGrowAmortizedCoreSpec`:
    branches on `vecPushSafeBound (vecRustLayout elemSz elemAl) xs.length`,
    either discharging immediately against `TermPost .Abort` (`= false`) or extracting
    `Ψ ((), xs ++ [x])` together with linear frame residue (`= true`). -/
theorem rawVecGrowAmortizedCore_step_of_inner
    (H_T : HiTyRel T GF Eff pc) (elemSz : Size) (elemAl : Align)
    (vecSem : SemTyInterp T GF pc) (br : VecSemBridge pc vecSem)
    (hZst : elemSz.bytesNat = 0 → VecZstShareSpec H_T)
    (callerPtrTy : PtrType)
    (MSpecs : LLBCThreadId → MagicSpecs GF Eff) (TermPost : TerminationInfo → IProp GF)
    (p_v : MrPlace) (xs : List H_T.HiTy) (x : H_T.HiTy) (Ψ : Unit × List H_T.HiTy → IProp GF)
    (hsafe : vecPushSafeBound (vecRustLayout elemSz elemAl) xs.length = true)
    (γt : LLBCThreadId) (args : SpecList (MrValue × Ty)) :
    (rawVecGrowAmortizedCoreSpec H_T elemSz elemAl vecSem br hZst callerPtrTy MSpecs TermPost p_v xs x Ψ).Pre γt args ⊢@{IProp GF}
      |={⊤}=> ∃ (v_vec : LLBCVal) (R : IProp GF),
        ⌜args = [(.Ptr p_v.ptr, .Ptr callerPtrTy),
            (.Int (Int.ofNat xs.length), .Int (IntType.usizeTy T)),
            (.Int 1, .Int (IntType.usizeTy T))] ∧
          p_v.ptr.metadata = none ∧ p_v.aligned = true ∧
          p_v.ptr.thin_pointer.addr ≠ 0 ∧ elemSz.bytesNat ≠ 0⌝ ∗
        (vecHiTyRelWithSem H_T elemSz elemAl vecSem br hZst).ownHiPlace γt p_v xs v_vec ∗
        live_place_inbounds T p_v ((Target.ptrSize T).mulNat 3) ∗
        R ∗
        (∀ (v_vec' : LLBCVal) (ptr' : MrPtr) (cap' : Int),
          ⌜extractVecFields? v_vec' = some (ptr', cap', Int.ofNat xs.length) ∧
            Int.ofNat xs.length < cap' ∧ cap'.toNat = growAmortizedCap elemSz.bytesNat xs.length⌝ -∗
          (vecHiTyRelWithSem H_T elemSz elemAl vecSem br hZst).ownHiPlace γt p_v xs v_vec' -∗
          live_place_inbounds T p_v ((Target.ptrSize T).mulNat 3) -∗
          R ={⊤}=∗
          (rawVecGrowAmortizedCoreSpec H_T elemSz elemAl vecSem br hZst callerPtrTy MSpecs TermPost p_v xs x Ψ).Post
            γt (.Tuple [])) := by
  iunfold rawVecGrowAmortizedCoreSpec
  iintro ⟨%v_vec, %hp, Hhi, #Hinb, Hpool, Hwp⟩
  rw [wpWith_vec_push_itree_safe_eq hsafe]
  imod Hwp with Hψ
  imodintro
  iexists v_vec, iprop(NaPool γt (↑unsyncN) ∗ Ψ ((), xs ++ [x]))
  isplitr; · ipureintro; exact hp
  isplitl [Hhi]; · iexact Hhi
  isplitr; · iexact Hinb
  isplitl [Hpool Hψ]; · iframe Hpool Hψ
  iintro %v_vec' %ptr' %cap' %hpost Hhi' #Hinb' ⟨Hpool', Hψ'⟩
  imodintro
  iexists v_vec', ptr', cap'
  isplitr; · ipureintro; exact ⟨rfl, hpost.1, hpost.2.1, hpost.2.2, hsafe⟩
  iframe Hhi' Hinb' Hpool' Hψ'

/-- **Overflow Abort Lemma for `RawVecInner::grow_amortized` (`vecPushSafeBound = false`)**:
    when `vecPushSafeBound (vecRustLayout elemSz elemAl) xs.length = false`, any diverging
    `capacity_overflow` / `handle_alloc_error` CFG abort discharges `rawVecGrowAmortizedCoreSpec`
    cleanly against `TermPost .Abort` (`P0-G`, `D6`). -/
theorem rawVecGrowAmortized_abort_lfn_spec
    (H_T : HiTyRel T GF Eff pc) (elemSz : Size) (elemAl : Align)
    (vecSem : SemTyInterp T GF pc) (br : VecSemBridge pc vecSem)
    (hZst : elemSz.bytesNat = 0 → VecZstShareSpec H_T)
    (callerPtrTy : PtrType)
    (MSpecs : LLBCThreadId → MagicSpecs GF Eff) (TermPost : TerminationInfo → IProp GF)
    (func : Function) (p_v : MrPlace) (xs : List H_T.HiTy) (x : H_T.HiTy)
    (Ψ : Unit × List H_T.HiTy → IProp GF)
    (hunsafe : vecPushSafeBound (vecRustLayout elemSz elemAl) xs.length = false) :
    ldiverging_fn_spec pc TermPost func (fun _ _ => iprop(TermPost .Abort)) ⊢@{IProp GF}
      lfn_spec pc TermPost func
        (rawVecGrowAmortizedCoreSpec H_T elemSz elemAl vecSem br hZst callerPtrTy MSpecs TermPost p_v xs x Ψ) := by
  unfold ldiverging_fn_spec ldiverging_fn_wp live_diverging_fn_wp lfn_spec lfn_wp live_fn_wp
  iintro #Hdiv
  imodintro
  iintro %γt %F %tid %callers %caller_fr %nb %ub %caller_ret_ptr %st %up
  iintro %callee_fr %ret_ptr %arg_ptrs %args %callee_ret_ty %hp ⟨Hpre, Hpool⟩ Hret Hargs Hdst _
  iunfold rawVecGrowAmortizedCoreSpec at Hpre
  icases Hpre with ⟨%v_vec, _, _, _, _, Hwp⟩
  ihave Hwp' := (by rw [wpWith_vec_push_itree_unsafe_eq hunsafe] :
    wpWith (MSpecs γt) ⊤ TermPost (vec_push_itree (vecRustLayout elemSz elemAl) xs x) Ψ ⊢@{IProp GF}
      |={⊤}=> TermPost .Abort) $$ Hwp
  iapply threadWP_fupd
  imod Hwp' with Habort
  imodintro
  iapply Hdiv $$ %γt %F %tid %callers %caller_fr %(some nb) %ub %caller_ret_ptr %st %up
    %callee_fr %ret_ptr %arg_ptrs %args %callee_ret_ty [] [Habort Hpool] Hret Hargs
  · ipureintro; exact hp
  · isplitl [Habort]; · iexact Habort
    iexact Hpool

theorem rawVecGrowAmortized_lfn_spec
    (H_T : HiTyRel T GF Eff pc) (elemSz : Size) (elemAl : Align)
    (vecSem : SemTyInterp T GF pc) (br : VecSemBridge pc vecSem)
    (hZst : elemSz.bytesNat = 0 → VecZstShareSpec H_T)
    (callerPtrTy : PtrType)
    (MSpecs : LLBCThreadId → MagicSpecs GF Eff) (TermPost : TerminationInfo → IProp GF)
    (func : Function) (p_v : MrPlace) (xs : List H_T.HiTy) (x : H_T.HiTy)
    (Ψ : Unit × List H_T.HiTy → IProp GF) :
    (if vecPushSafeBound (vecRustLayout elemSz elemAl) xs.length then
      ∀ γt : LLBCThreadId,
        live_fn_spec pc.env TermPost func
          (fun args => iprop(∃ (v_vec : LLBCVal),
            ⌜args = [(.Ptr p_v.ptr, .Ptr callerPtrTy),
                (.Int (Int.ofNat xs.length), .Int (IntType.usizeTy T)),
                (.Int 1, .Int (IntType.usizeTy T))] ∧
              p_v.ptr.metadata = none ∧ p_v.aligned = true ∧
              p_v.ptr.thin_pointer.addr ≠ 0 ∧ elemSz.bytesNat ≠ 0⌝ ∗
            (vecHiTyRelWithSem H_T elemSz elemAl vecSem br hZst).ownHiPlace γt p_v xs v_vec ∗
            live_place_inbounds T p_v ((Target.ptrSize T).mulNat 3)))
          (fun rv => iprop(∃ (v_vec' : LLBCVal) (ptr' : MrPtr) (cap' : Int),
            ⌜rv = .Tuple [] ∧
              extractVecFields? v_vec' = some (ptr', cap', Int.ofNat xs.length) ∧
              Int.ofNat xs.length < cap' ∧
              cap'.toNat = growAmortizedCap elemSz.bytesNat xs.length⌝ ∗
            (vecHiTyRelWithSem H_T elemSz elemAl vecSem br hZst).ownHiPlace γt p_v xs v_vec' ∗
            live_place_inbounds T p_v ((Target.ptrSize T).mulNat 3)))
    else
      ldiverging_fn_spec pc TermPost func (fun _ _ => iprop(TermPost .Abort))) ⊢@{IProp GF}
      lfn_spec pc TermPost func
        (rawVecGrowAmortizedCoreSpec H_T elemSz elemAl vecSem br hZst callerPtrTy MSpecs TermPost p_v xs x Ψ) := by
  cases hsafe : vecPushSafeBound (vecRustLayout elemSz elemAl) xs.length
  · simp only [Bool.false_eq_true, ↓reduceIte]
    exact rawVecGrowAmortized_abort_lfn_spec H_T elemSz elemAl vecSem br hZst callerPtrTy MSpecs
      TermPost func p_v xs x Ψ hsafe
  · simp only [↓reduceIte]
    unfold lfn_spec lfn_wp live_fn_spec live_fn_wp
    iintro #Hall
    imodintro
    iintro %γt %F %tid %callers %caller_fr %nb %ub %caller_ret_ptr %st %up
    iintro %callee_fr %ret_ptr %arg_ptrs %args %callee_ret_ty %hp ⟨Hpre, Hpool⟩ Hret Hargs Hdst Hcont
    ihave #Hlive := Hall $$ %γt
    iapply threadWP_fupd
    imod (rawVecGrowAmortizedCore_step_of_inner H_T elemSz elemAl vecSem br hZst callerPtrTy MSpecs
        TermPost p_v xs x Ψ hsafe γt args) $$ Hpre with ⟨%v_vec, %R, %hp_arg, Hhi, #Hinb, HR, Hback⟩
    imodintro
    iapply Hlive $$ %tid %callers %caller_fr %nb %ub %caller_ret_ptr %st %up
      %callee_fr %ret_ptr %arg_ptrs %args %callee_ret_ty [] [Hhi] Hret Hargs Hdst [HR Hback Hpool Hcont]
    · ipureintro; exact hp
    · iexists v_vec
      isplitr; · ipureintro; exact hp_arg
      iframe Hhi Hinb
    · iintro %rv %cth %hjmp ⟨%v_vec', %ptr', %cap', %⟨hrv, hex', hlt', hcap'⟩, Hhi', #Hinb'⟩ Hpts
      subst hrv
      iapply threadWP_fupd
      ihave Hupd := Hback $$ %v_vec' %ptr' %cap' [] Hhi' Hinb' HR
      · ipureintro; exact ⟨hex', hlt', hcap'⟩
      imod Hupd with Hpost
      imodintro
      iapply Hcont $$ %(.Tuple []) %cth [] [Hpost Hpool] Hpts
      · ipureintro; exact hjmp
      · isplitl [Hpost]; · iexact Hpost
        iexact Hpool

end RawVecGrowAmortized

/-! ## Section 5: Three-Path `Vec::push(&mut self, value)` Engine & `LFnSpec` -/

section VecPushSection

variable {T : Type} [Target T] {GF : BundledGFunctors} {hlc : HasLC}
  [InvGS_gen hlc GF] [BasicMemGS T GF] [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF] [LLBCBaseGS GF]
  {Eff : _root_.ITree.Effect.{0}} {pc : ProgCtx T}

/-- ZST element injection (`elemSz.bytesNat = 0`) turning `H_T.hiOwnVal γt x val_mv`
    into `(concretizes ∗ ownNoAddr ∗ H_T.ownRel)` needed by `vecOwnRel`'s ZST branch.
    Holds immediately for `unitHiTyRel`, `fnDefHiTyRel`, and any ZST `HiTyRel` via
    `H_T.hi_store_val`. -/
structure VecZstElemPushSpec (H_T : HiTyRel T GF Eff pc) : Prop where
  zst_to_noAddr : ∀ (γt : LLBCThreadId) (x : H_T.HiTy) (val_mv : MrValue),
    H_T.hiOwnVal γt x val_mv ∗ val_valid T pc.env val_mv H_T.semInterp.resolvedTy.ty ⊢@{IProp GF}
      |={⊤}=> ∃ (v_x : LLBCVal) (mv_x : MrValue),
        H_T.semInterp.concretizes v_x mv_x ∗
        H_T.semInterp.ownNoAddr γt v_x ∗
        H_T.ownRel γt x v_x

omit [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF] in
theorem unitHiTyRel_vecZstElemPushSpec (pc : ProgCtx T) :
    VecZstElemPushSpec (unitHiTyRel (GF := GF) (Eff := Eff) pc) where
  zst_to_noAddr γt x val_mv := by
    cases x
    iintro ⟨Hmv, _⟩
    icases (unitHiTyRel_hiOwnVal_iff (GF := GF) (Eff := Eff) pc γt () val_mv).mp $$ Hmv with %hmv
    subst hmv
    imodintro; iexists .unit, (.Tuple [])
    dsimp only [unitHiTyRel, mkPrimHiTyRelOfSpec, mkPureLeafHiTyRel, mkNoSafePtrHiTyRel, mkPrimSemTyInterp]
    isplitr; · ipureintro; exact ⟨rfl, rfl⟩
    isplitr; · ipureintro; exact ⟨.Tuple [], rfl, rfl⟩
    ipureintro; rfl

omit [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF] in
theorem fnDefHiTyRel_vecZstElemPushSpec (pc : ProgCtx T) :
    VecZstElemPushSpec (fnDefHiTyRel (GF := GF) (Eff := Eff) pc) where
  zst_to_noAddr γt x val_mv := by
    cases x
    iintro ⟨Hmv, _⟩
    icases (fnDefHiTyRel_hiOwnVal_iff (GF := GF) (Eff := Eff) pc γt () val_mv).mp $$ Hmv with %hmv
    subst hmv
    imodintro; iexists .fnDef, (.Tuple [])
    dsimp only [fnDefHiTyRel, mkPrimHiTyRelOfSpec, mkPureLeafHiTyRel, mkNoSafePtrHiTyRel, mkPrimSemTyInterp]
    isplitr; · ipureintro; exact ⟨rfl, rfl⟩
    isplitr; · ipureintro; exact ⟨.Tuple [], rfl, rfl⟩
    ipureintro; rfl

omit [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF] in
/-- **Path 1 (ZST `elemSz.bytesNat = 0`, e.g. `Vec<()>`) Step**:
    `cap` remains `0`, `len` increments `xs.length → xs.length + 1`, and
    `vecOwnRel ... xs v_old` updates to `vecOwnRel ... (xs ++ [x]) v_new`. -/
theorem vecOwnRel_push_zst_step
    (hptrSize : Target.ptrSize T = Size.fromBytesConst 8)
    (H_T : HiTyRel T GF Eff pc) (elemSz : Size) (elemAl : Align)
    (hz : elemSz.bytesNat = 0)
    (hzPush : VecZstElemPushSpec H_T)
    (γt : LLBCThreadId) (xs : List H_T.HiTy) (x : H_T.HiTy) (val_mv : MrValue)
    (hsafe : vecPushSafeBound (vecRustLayout elemSz elemAl) xs.length = true)
    (v_old v_new : LLBCVal) (ptr : MrPtr) (cap len : Int)
    (hex_old : extractVecFields? v_old = some (ptr, cap, len))
    (hex_new : extractVecFields? v_new = some (ptr, 0, Int.ofNat (xs.length + 1))) :
    vecOwnRel H_T elemSz elemAl γt xs v_old ∗
      H_T.hiOwnVal γt x val_mv ∗
      val_valid T pc.env val_mv H_T.semInterp.resolvedTy.ty ⊢@{IProp GF}
      |={⊤}=> vecOwnRel H_T elemSz elemAl γt (xs ++ [x]) v_new := by
  have hz_b : (elemSz.bytesNat == 0) = true := beq_iff_eq.mpr hz
  have hrep_next : (IntType.usizeTy T).canRepresent (Int.ofNat (xs.length + 1)) = true :=
    vecPushSafeBound_nextLen_canRep_usize hptrSize hsafe
  have hold_eq : vecOwnRel H_T elemSz elemAl γt xs v_old =
      iprop(⌜VecHeaderPure T elemAl ptr cap len xs.length⌝ ∗ ⌜cap = 0⌝ ∗
        [∗list] x_i ∈ xs, iprop(∃ v_i mv_i,
          H_T.semInterp.concretizes v_i mv_i ∗ H_T.semInterp.ownNoAddr γt v_i ∗ H_T.ownRel γt x_i v_i)) := by
    unfold vecOwnRel; rw [hex_old]; dsimp only
    simp only [hz_b, ↓reduceIte]
  rw [hold_eq]
  iintro ⟨⟨%hp_old, %hcap0, Helems⟩, Hmv, Hval⟩
  ihave Hupd := hzPush.zst_to_noAddr γt x val_mv $$ [Hmv Hval]
  · iframe Hmv Hval
  imod Hupd with ⟨%v_x, %mv_x, Hcx, Hnax, Hownx⟩
  imodintro
  unfold vecOwnRel; rw [hex_new]; dsimp only
  simp only [hz_b, ↓reduceIte, List.length_append, List.length_cons, List.length_nil]
  have hp_new : VecHeaderPure T elemAl ptr 0 (Int.ofNat (xs.length + 1)) (xs.length + 1) :=
    ⟨rfl, by omega, hrep_next, hcap0 ▸ hp_old.2.2.2.1, hp_old.2.2.2.2.1, hp_old.2.2.2.2.2.1,
      hp_old.2.2.2.2.2.2.1, hp_old.2.2.2.2.2.2.2⟩
  isplitr; · ipureintro; exact hp_new
  isplitr; · ipureintro; trivial
  rw [BigSepL.bigSepL_append.to_eq, BigSepL.bigSepL_cons.to_eq, BigSepL.bigSepL_nil.to_eq]
  isplitl [Helems]; · iexact Helems
  isplitl [Hcx Hnax Hownx]
  · iexists v_x, mv_x; iframe Hcx Hnax Hownx
  · itrivial

omit [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF] in
/-- **Universal Path-1 (ZST `elemSz.bytesNat = 0`) Step via Allocated Argument Slot**:
    works for **every** sized `H_T : HiTyRel` (whose `ownRel` produces `hasNoOuterUnsafeCell = true`)
    without needing `VecZstElemPushSpec H_T`, consuming `live_place_pts T pc.env p_arg1 (.own 1) val_mv ...`
    via `H_T.hi_store_val` + `H_T.semInterp.ownPlace_to_ownVal` and returning `live_place_pts_uninit`
    on `p_arg1` alongside `vecOwnRel H_T elemSz elemAl γt (xs ++ [x]) v_new`. -/
theorem vecOwnRel_push_zst_step_via_slot
    (hptrSize : Target.ptrSize T = Size.fromBytesConst 8)
    (H_T : HiTyRel T GF Eff pc) (elemSz : Size) (elemAl : Align)
    (hz : elemSz.bytesNat = 0)
    (hsized : H_T.semInterp.resolvedTy.pointee.layout.isSized = true)
    (huc : ∀ γt a v, H_T.ownRel γt a v ⊢@{IProp GF} ⌜v.hasNoOuterUnsafeCell = true⌝)
    (p_arg1 : MrPlace) (γt : LLBCThreadId) (xs : List H_T.HiTy) (x : H_T.HiTy) (val_mv : MrValue)
    (hsafe : vecPushSafeBound (vecRustLayout elemSz elemAl) xs.length = true)
    (v_old v_new : LLBCVal) (ptr : MrPtr) (cap len : Int)
    (hex_old : extractVecFields? v_old = some (ptr, cap, len))
    (hex_new : extractVecFields? v_new = some (ptr, 0, Int.ofNat (xs.length + 1))) :
    vecOwnRel H_T elemSz elemAl γt xs v_old ∗
      live_place_pts T pc.env p_arg1 (.own 1) val_mv H_T.semInterp.resolvedTy.ty ∗
      H_T.hiOwnVal γt x val_mv ⊢@{IProp GF}
      |={⊤}=> vecOwnRel H_T elemSz elemAl γt (xs ++ [x]) v_new ∗
        live_place_pts_uninit T pc.env p_arg1 (.own 1) H_T.semInterp.resolvedTy.ty := by
  have hz_b : (elemSz.bytesNat == 0) = true := beq_iff_eq.mpr hz
  have hrep_next : (IntType.usizeTy T).canRepresent (Int.ofNat (xs.length + 1)) = true :=
    vecPushSafeBound_nextLen_canRep_usize hptrSize hsafe
  have hold_eq : vecOwnRel H_T elemSz elemAl γt xs v_old =
      iprop(⌜VecHeaderPure T elemAl ptr cap len xs.length⌝ ∗ ⌜cap = 0⌝ ∗
        [∗list] x_i ∈ xs, iprop(∃ v_i mv_i,
          H_T.semInterp.concretizes v_i mv_i ∗ H_T.semInterp.ownNoAddr γt v_i ∗ H_T.ownRel γt x_i v_i)) := by
    unfold vecOwnRel; rw [hex_old]; dsimp only; simp only [hz_b, ↓reduceIte]
  rw [hold_eq]
  iintro ⟨⟨%hp_old, %hcap0, Helems⟩, Hpts, Hmv⟩
  imod (H_T.hi_store_val γt p_arg1 x val_mv ⊤ hsized CoPset.subseteq_top) $$ [Hpts Hmv] with ⟨%v_x, Hownx, Hplx⟩
  · iframe Hpts Hmv
  icases H_T.ownRel_hasOuterLoan_false γt x v_x $$ Hownx with %hno
  icases H_T.ownRel_hasNoBot γt x v_x $$ Hownx with %hbot
  icases H_T.ownRel_hasNoOuterAdt γt x v_x $$ Hownx with %hadt
  icases huc γt x v_x $$ Hownx with %huc_x
  icases (H_T.semInterp.ownPlace_to_ownVal γt p_arg1 v_x hsized hno hbot huc_x (.inr hadt)) $$ Hplx with
    ⟨%mv_x, Hpts', #Hcx, Hnax⟩
  imodintro
  isplitl [Helems Hcx Hnax Hownx]
  · unfold vecOwnRel; rw [hex_new]; dsimp only
    simp only [hz_b, ↓reduceIte, List.length_append, List.length_cons, List.length_nil]
    have hp_new : VecHeaderPure T elemAl ptr 0 (Int.ofNat (xs.length + 1)) (xs.length + 1) :=
      ⟨rfl, by omega, hrep_next, hcap0 ▸ hp_old.2.2.2.1, hp_old.2.2.2.2.1, hp_old.2.2.2.2.2.1,
        hp_old.2.2.2.2.2.2.1, hp_old.2.2.2.2.2.2.2⟩
    isplitr; · ipureintro; exact hp_new
    isplitr; · ipureintro; trivial
    rw [BigSepL.bigSepL_append.to_eq, BigSepL.bigSepL_cons.to_eq, BigSepL.bigSepL_nil.to_eq]
    isplitl [Helems]; · iexact Helems
    isplitl [Hcx Hnax Hownx]
    · iexists v_x, mv_x; iframe Hcx Hnax Hownx
    · itrivial
  · iapply live_place_pts_to_uninit pc.env p_arg1 (.own 1) mv_x H_T.semInterp.resolvedTy.ty $$ Hpts'

omit [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF] in
/-- **Path 2a (Non-ZST Fast Slot Split)**:
    splits the element write target `live_place_pts_uninit T pc.env (elemPlace ptr elemSz xs.length) (.own 1) elemTy`
    out of non-ZST `vecOwnRel` when `xs.length < cap.toNat`, leaving the remaining trailing
    uninitialized tail `(cap.toNat - (xs.length + 1)) * elemSz.bytesNat` and prior elements intact. -/
theorem vecOwnRel_split_push_slot
    (H_T : HiTyRel T GF Eff pc) (elemSz : Size) (elemAl : Align)
    (hlay : H_T.semInterp.resolvedTy.ty.layout? T = some (.Sized elemSz elemAl))
    (hdvd : elemSz.bytes % elemAl.bytes = 0)
    (hnz : elemSz.bytesNat ≠ 0)
    (γt : LLBCThreadId) (xs : List H_T.HiTy) (v_vec : LLBCVal)
    (ptr : MrPtr) (cap len : Int)
    (hex : extractVecFields? v_vec = some (ptr, cap, len))
    (hlt : xs.length < cap.toNat) :
    vecOwnRel H_T elemSz elemAl γt xs v_vec ⊢@{IProp GF}
      ∃ (id : AllocId) (allocSz : Size),
        ⌜VecHeaderPure T elemAl ptr cap len xs.length ∧
          VecAllocPure T elemSz elemAl ptr cap id allocSz ∧
          len ≤ cap ∧ cap ≠ 0⌝ ∗
        alloc_info (T := T) id .Heap ptr.thin_pointer.addr allocSz elemAl ∗
        live_place_pts_uninit T pc.env (elemPlace ptr elemSz xs.length) (.own 1) H_T.semInterp.resolvedTy.ty ∗
        liveSlicePtsUninit T id ⟨(xs.length + 1) * elemSz.bytesNat⟩ (.own 1)
          ((cap.toNat - (xs.length + 1)) * elemSz.bytesNat) ∗
        ([∗list] i ↦ x_i ∈ xs, iprop(∃ v_i : LLBCVal,
          H_T.ownHiPlace γt (elemPlace ptr elemSz i) x_i v_i)) := by
  have hz_b : (elemSz.bytesNat == 0) = false := beq_false_of_ne hnz
  have hcap_pos : cap ≠ 0 := by intro h; subst h; simp at hlt
  have hcap_b : (cap == 0) = false := beq_false_of_ne hcap_pos
  have hold_eq : vecOwnRel H_T elemSz elemAl γt xs v_vec =
      iprop(⌜VecHeaderPure T elemAl ptr cap len xs.length⌝ ∗ ⌜len ≤ cap⌝ ∗
        ∃ (id : AllocId) (allocSz : Size),
          ⌜VecAllocPure T elemSz elemAl ptr cap id allocSz⌝ ∗
          alloc_info (T := T) id .Heap ptr.thin_pointer.addr allocSz elemAl ∗
          liveSlicePtsUninit T id ⟨xs.length * elemSz.bytesNat⟩ (.own 1)
            ((cap.toNat - xs.length) * elemSz.bytesNat) ∗
          [∗list] i ↦ x_i ∈ xs, iprop(∃ v_i : LLBCVal,
            H_T.ownHiPlace γt (elemPlace ptr elemSz i) x_i v_i)) := by
    unfold vecOwnRel; rw [hex]; dsimp only
    simp only [hz_b, hcap_b, Bool.false_eq_true, ↓reduceIte]
  rw [hold_eq]
  iintro ⟨%hp, %hle, %id, %allocSz, %hal, #Hi, Hun_tail, Helems⟩
  have hsub_split : (cap.toNat - xs.length) * elemSz.bytesNat =
      elemSz.bytesNat + (cap.toNat - (xs.length + 1)) * elemSz.bytesNat := by
    have : cap.toNat - xs.length = 1 + (cap.toNat - (xs.length + 1)) := by omega
    rw [this, Nat.add_mul, Nat.one_mul]
  have hun_ent : liveSlicePtsUninit (T := T) id ⟨xs.length * elemSz.bytesNat⟩ (.own 1)
      ((cap.toNat - xs.length) * elemSz.bytesNat) ⊢@{IProp GF}
      liveSlicePtsUninit (T := T) id ⟨xs.length * elemSz.bytesNat⟩ (.own 1)
        (elemSz.bytesNat + (cap.toNat - (xs.length + 1)) * elemSz.bytesNat) := by
    rw [hsub_split]
  ihave Hun_rw := hun_ent $$ Hun_tail
  icases (liveSlicePtsUninit_split_at id ⟨xs.length * elemSz.bytesNat⟩ (.own 1)
      elemSz.bytesNat ((cap.toNat - (xs.length + 1)) * elemSz.bytesNat)).mp $$ Hun_rw with
    ⟨Hun_slot, Hun_tail'⟩
  have hal_elem : elemAl.isAligned (ptr.thin_pointer.addr + Int.ofNat (xs.length * elemSz.bytesNat)) = true := by
    have h1 := align_isAligned_add_mul elemAl ptr.thin_pointer.addr elemSz xs.length hp.2.2.2.2.2.2.2 hdvd
    simpa [Size.bytes, Size.bytesNat, Int.ofNat_eq_natCast, Int.natCast_mul] using h1
  have hplace_eq :
      ({ ptr := ({ addr := ptr.thin_pointer.addr + Int.ofNat (xs.length * elemSz.bytesNat),
                   provenance := ptr.thin_pointer.provenance } : MrThinPtr).widen none,
         aligned := true } : MrPlace) =
      elemPlace ptr elemSz xs.length := by
    unfold elemPlace
    simp [Size.bytes, Size.bytesNat, Int.ofNat_eq_natCast, Int.natCast_mul]
  have hslot_conv := liveSlicePtsUninit_to_place_pts_uninit (GF := GF) pc.env id ptr allocSz elemAl
      (xs.length * elemSz.bytesNat) H_T.semInterp.resolvedTy.ty elemSz hal.1 hlay hal_elem
  dsimp only at hslot_conv
  rw [hplace_eq] at hslot_conv
  ihave Hun_place := hslot_conv $$ [Hun_slot]
  · isplitr; · iexact Hi
    iexact Hun_slot
  iexists id, allocSz
  isplitr; · ipureintro; exact ⟨hp, hal, hle, hcap_pos⟩
  isplitr; · iexact Hi
  isplitl [Hun_place]; · iexact Hun_place
  isplitl [Hun_tail']
  · have hoff_eq : (⟨({ raw := xs.length * elemSz.bytesNat } : Offset).bytesNat + elemSz.bytesNat⟩ : Offset) =
        ⟨(xs.length + 1) * elemSz.bytesNat⟩ := by
      dsimp only [Size.bytesNat]; rw [Nat.succ_mul]
    rw [hoff_eq]; iexact Hun_tail'
  · iexact Helems

omit [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF] in
/-- **Path 2b (Non-ZST Post-Write Slot Seal)**:
    consumes `live_place_pts` written at `elemPlace ptr elemSz xs.length` + `H_T.hiOwnVal γt x val_mv`
    via `H_T.hi_store_val_hiPlace` and seals `vecOwnRel H_T elemSz elemAl γt (xs ++ [x]) v_new`. -/
theorem vecOwnRel_finish_push_slot
    (hptrSize : Target.ptrSize T = Size.fromBytesConst 8)
    (H_T : HiTyRel T GF Eff pc) (elemSz : Size) (elemAl : Align)
    (hsized : H_T.semInterp.resolvedTy.pointee.layout.isSized = true)
    (hnz : elemSz.bytesNat ≠ 0)
    (γt : LLBCThreadId) (xs : List H_T.HiTy) (x : H_T.HiTy) (val_mv : MrValue)
    (hsafe : vecPushSafeBound (vecRustLayout elemSz elemAl) xs.length = true)
    (v_new : LLBCVal) (ptr : MrPtr) (cap len : Int) (id : AllocId) (allocSz : Size)
    (hp : VecHeaderPure T elemAl ptr cap len xs.length)
    (hal : VecAllocPure T elemSz elemAl ptr cap id allocSz)
    (hlt : xs.length < cap.toNat)
    (hex_new : extractVecFields? v_new = some (ptr, cap, Int.ofNat (xs.length + 1))) :
    alloc_info (T := T) id .Heap ptr.thin_pointer.addr allocSz elemAl ∗
      live_place_pts T pc.env (elemPlace ptr elemSz xs.length) (.own 1) val_mv H_T.semInterp.resolvedTy.ty ∗
      H_T.hiOwnVal γt x val_mv ∗
      liveSlicePtsUninit T id ⟨(xs.length + 1) * elemSz.bytesNat⟩ (.own 1)
        ((cap.toNat - (xs.length + 1)) * elemSz.bytesNat) ∗
      ([∗list] i ↦ x_i ∈ xs, iprop(∃ v_i : LLBCVal,
        H_T.ownHiPlace γt (elemPlace ptr elemSz i) x_i v_i)) ⊢@{IProp GF}
      |={⊤}=> vecOwnRel H_T elemSz elemAl γt (xs ++ [x]) v_new := by
  have hz_b : (elemSz.bytesNat == 0) = false := beq_false_of_ne hnz
  have hcap_pos : cap ≠ 0 := by intro h; subst h; simp at hlt
  have hcap_b : (cap == 0) = false := beq_false_of_ne hcap_pos
  have hrep_next : (IntType.usizeTy T).canRepresent (Int.ofNat (xs.length + 1)) = true :=
    vecPushSafeBound_nextLen_canRep_usize hptrSize hsafe
  have hle_next : Int.ofNat (xs.length + 1) ≤ cap := by
    have : ((xs.length + 1 : Nat) : Int) ≤ (cap.toNat : Int) := Int.ofNat_le.mpr hlt
    rw [Int.toNat_of_nonneg hp.2.1] at this; exact this
  iintro ⟨#Hi, Hpts_slot, Hmv, Hun_tail', Helems⟩
  imod (H_T.hi_store_val_hiPlace γt (elemPlace ptr elemSz xs.length) x val_mv ⊤ hsized CoPset.subseteq_top) $$
      [Hpts_slot Hmv] with ⟨%v_x, Hhi_x⟩
  · iframe Hpts_slot Hmv
  imodintro
  unfold vecOwnRel; rw [hex_new]; dsimp only
  simp only [hz_b, hcap_b, Bool.false_eq_true, ↓reduceIte, List.length_append, List.length_cons, List.length_nil]
  have hp_new : VecHeaderPure T elemAl ptr cap (Int.ofNat (xs.length + 1)) (xs.length + 1) :=
    ⟨rfl, hp.2.1, hrep_next, hp.2.2.2.1, hp.2.2.2.2.1, hp.2.2.2.2.2.1, hp.2.2.2.2.2.2.1, hp.2.2.2.2.2.2.2⟩
  isplitr; · ipureintro; exact hp_new
  isplitr; · ipureintro; exact hle_next
  iexists id, allocSz
  isplitr; · ipureintro; exact hal
  isplitr; · iexact Hi
  isplitl [Hun_tail']; · iexact Hun_tail'
  rw [BigSepL.bigSepL_append.to_eq, BigSepL.bigSepL_cons.to_eq, BigSepL.bigSepL_nil.to_eq]
  isplitl [Helems]; · iexact Helems
  isplitl [Hhi_x]
  · simp only [Nat.zero_add]; iexists v_x; iexact Hhi_x
  · itrivial

omit [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF] in
/-- **Path 3 (Non-ZST Grow + Push Composition)**:
    composes `vecOwnRel_growAmortized_step` (`cap == 0` initial alloc OR `cap > 0`
    `__rust_realloc` / `copy_nonoverlapping` + `__rust_dealloc` doubling to `growAmortizedCap`)
    with `vecOwnRel_split_push_slot` + `vecOwnRel_finish_push_slot` to relocate existing
    elements to `ptr_new`, write `x` at `elemPlace ptr_new elemSz xs.length`, and seal
    `vecOwnRel H_T elemSz elemAl γt (xs ++ [x]) v_final`. -/
theorem vecOwnRel_push_grow_step
    (hwide : Target.WidePtrWf T) (hptrSize : Target.ptrSize T = Size.fromBytesConst 8)
    (H_T : HiTyRel T GF Eff pc) (hRaw : SemInterpRawOk H_T.semInterp)
    (elemSz : Size) (elemAl : Align)
    (hlay : H_T.semInterp.resolvedTy.ty.layout? T = some (.Sized elemSz elemAl))
    (hsized : H_T.semInterp.resolvedTy.pointee.layout.isSized = true)
    (hdvd : elemSz.bytes % elemAl.bytes = 0)
    (hnz : elemSz.bytesNat ≠ 0)
    (γt : LLBCThreadId) (xs : List H_T.HiTy) (x : H_T.HiTy) (val_mv : MrValue)
    (hsafe : vecPushSafeBound (vecRustLayout elemSz elemAl) xs.length = true)
    (v_old v_grown v_final : LLBCVal)
    (ptr_old ptr_new : MrPtr) (cap_old cap_new len : Int)
    (id_new : AllocId) (allocSz_new : Size)
    (hex_old : extractVecFields? v_old = some (ptr_old, cap_old, len))
    (hex_grown : extractVecFields? v_grown = some (ptr_new, cap_new, len))
    (hex_final : extractVecFields? v_final = some (ptr_new, cap_new, Int.ofNat (xs.length + 1)))
    (hcap_new_eq : cap_new.toNat = growAmortizedCap elemSz.bytesNat xs.length)
    (hcap_new_nonneg : 0 ≤ cap_new)
    (hptr_new_pos : 0 < ptr_new.thin_pointer.addr)
    (hmeta_new : ptr_new.metadata = none)
    (hal_new : elemAl.isAligned ptr_new.thin_pointer.addr = true)
    (hprov_new : ptr_new.thin_pointer.provenance = some (id_new, ()))
    (hasz_new_eq : allocSz_new.bytesNat = cap_new.toNat * elemSz.bytesNat)
    (hinb_new : SpecInt.inBounds (ptr_new.thin_pointer.addr + allocSz_new.bytes) .Unsigned (Target.ptrSize T) = true) :
    vecOwnRel H_T elemSz elemAl γt xs v_old ∗
      alloc_info (T := T) id_new .Heap ptr_new.thin_pointer.addr allocSz_new elemAl ∗
      liveSlicePtsUninit T id_new ⟨xs.length * elemSz.bytesNat⟩ (.own 1)
        ((cap_new.toNat - xs.length) * elemSz.bytesNat) ∗
      (if cap_old == 0 then emp
       else
        ∀ (id_old : AllocId) (allocSz_old : Size) (bs : List ByteVal),
          ⌜ptr_old.thin_pointer.provenance = some (id_old, ()) ∧
            allocSz_old.bytesNat = cap_old.toNat * elemSz.bytesNat ∧
            bs.length = xs.length * elemSz.bytesNat⌝ -∗
          alloc_info (T := T) id_old .Heap ptr_old.thin_pointer.addr allocSz_old elemAl -∗
          live_slice_pts (T := T) id_old Size.ZERO (.own 1) bs -∗
          |={⊤}=>
            live_slice_pts (T := T) id_new Size.ZERO (.own 1) bs ∗
            liveSlicePtsUninit T id_old Size.ZERO (.own 1) (xs.length * elemSz.bytesNat) ∗
            (alloc_info (T := T) id_old .Heap ptr_old.thin_pointer.addr allocSz_old elemAl ∗
              liveSlicePtsUninit T id_old Size.ZERO (.own 1) allocSz_old.bytesNat -∗ |={⊤}=> emp)) ∗
      H_T.hiOwnVal γt x val_mv ∗
      (live_place_pts_uninit T pc.env (elemPlace ptr_new elemSz xs.length) (.own 1) H_T.semInterp.resolvedTy.ty -∗
        |={⊤}=> live_place_pts T pc.env (elemPlace ptr_new elemSz xs.length) (.own 1) val_mv H_T.semInterp.resolvedTy.ty) ⊢@{IProp GF}
      |={⊤}=> vecOwnRel H_T elemSz elemAl γt (xs ++ [x]) v_final := by
  have hlt_new : xs.length < cap_new.toNat := by
    rw [hcap_new_eq]; exact curLen_succ_le_growAmortizedCap _ _
  by_cases hcap0 : cap_old == 0
  · simp only [hcap0, ↓reduceIte]
    iintro ⟨Hold, #Hi_new, Hun_new, _, Hmv, Hwrite⟩
    ihave Hupd_grow := vecOwnRel_growAmortized_step hwide hptrSize H_T hRaw elemSz elemAl hlay hdvd hnz
        γt xs hsafe v_old v_grown ptr_old ptr_new cap_old cap_new len id_new allocSz_new hex_old
        hex_grown hcap_new_eq hcap_new_nonneg hptr_new_pos hmeta_new hal_new hprov_new hasz_new_eq
        hinb_new (E := ⊤) (Q := iprop(emp)) $$ [Hold Hun_new]
    · isplitl [Hold]; · iexact Hold
      isplitr; · iexact Hi_new
      isplitl [Hun_new]; · iexact Hun_new
      simp only [hcap0, ↓reduceIte]; imodintro; itrivial
    imod Hupd_grow with ⟨Hgrown, _⟩
    icases vecOwnRel_split_push_slot H_T elemSz elemAl hlay hdvd hnz γt xs v_grown ptr_new cap_new len
        hex_grown hlt_new $$ Hgrown with ⟨%id_g, %asz_g, %⟨hp_g, hal_g, _, _⟩, #Hi_g, Hun_slot, Hun_tail', Helems⟩
    ihave Hw_upd := Hwrite $$ Hun_slot
    imod Hw_upd with Hpts_slot
    iapply vecOwnRel_finish_push_slot hptrSize H_T elemSz elemAl hsized hnz γt xs x val_mv hsafe v_final
      ptr_new cap_new len id_g asz_g hp_g hal_g hlt_new hex_final
    iframe Hi_g Hpts_slot Hmv Hun_tail' Helems
  · simp only [hcap0, Bool.false_eq_true, ↓reduceIte]
    iintro ⟨Hold, #Hi_new, Hun_new, Hreloc, Hmv, Hwrite⟩
    ihave Hupd_grow := vecOwnRel_growAmortized_step hwide hptrSize H_T hRaw elemSz elemAl hlay hdvd hnz
        γt xs hsafe v_old v_grown ptr_old ptr_new cap_old cap_new len id_new allocSz_new hex_old
        hex_grown hcap_new_eq hcap_new_nonneg hptr_new_pos hmeta_new hal_new hprov_new hasz_new_eq
        hinb_new (E := ⊤) (Q := iprop(emp)) $$ [Hold Hun_new Hreloc]
    · isplitl [Hold]; · iexact Hold
      isplitr; · iexact Hi_new
      isplitl [Hun_new]; · iexact Hun_new
      simp only [hcap0, Bool.false_eq_true, ↓reduceIte]; iexact Hreloc
    imod Hupd_grow with ⟨Hgrown, _⟩
    icases vecOwnRel_split_push_slot H_T elemSz elemAl hlay hdvd hnz γt xs v_grown ptr_new cap_new len
        hex_grown hlt_new $$ Hgrown with ⟨%id_g, %asz_g, %⟨hp_g, hal_g, _, _⟩, #Hi_g, Hun_slot, Hun_tail', Helems⟩
    ihave Hw_upd := Hwrite $$ Hun_slot
    imod Hw_upd with Hpts_slot
    iapply vecOwnRel_finish_push_slot hptrSize H_T elemSz elemAl hsized hnz γt xs x val_mv hsafe v_final
      ptr_new cap_new len id_g asz_g hp_g hal_g hlt_new hex_final
    iframe Hi_g Hpts_slot Hmv Hun_tail' Helems

/-- High-level `NaPool γt (↑unsyncN)`-absorbing `LFnSpec` for `Vec<T, Global>::push(&mut self, value)`
    over `H_vec := vecHiTyRelWithSem H_T elemSz elemAl vecSem br hZst`, coupled directly to
    `wpWith (MSpecs γt) ⊤ TermPost (vec_push_itree (vecRustLayout elemSz elemAl) xs x) Ψ` (`P0-G`, `D3`). -/
noncomputable def vecPushCoreSpec
    (H_T : HiTyRel T GF Eff pc) (elemSz : Size) (elemAl : Align)
    (vecSem : SemTyInterp T GF pc) (br : VecSemBridge pc vecSem)
    (hZst : elemSz.bytesNat = 0 → VecZstShareSpec H_T)
    (callerPtrTy : PtrType)
    (MSpecs : LLBCThreadId → MagicSpecs GF Eff) (TermPost : TerminationInfo → IProp GF)
    (p_v : MrPlace) (xs : List H_T.HiTy) (x : H_T.HiTy)
    (Ψ : Unit × List H_T.HiTy → IProp GF) : LFnSpec GF where
  Pre γt args := iprop(∃ (v_vec : LLBCVal) (val_mv : MrValue),
    ⌜args = [(.Ptr p_v.ptr, .Ptr callerPtrTy), (val_mv, H_T.semInterp.resolvedTy.ty)] ∧
      p_v.ptr.metadata = none ∧ p_v.aligned = true ∧
      p_v.ptr.thin_pointer.addr ≠ 0⌝ ∗
    (vecHiTyRelWithSem H_T elemSz elemAl vecSem br hZst).ownHiPlace γt p_v xs v_vec ∗
    live_place_inbounds T p_v ((Target.ptrSize T).mulNat 3) ∗
    H_T.hiOwnVal γt x val_mv ∗
    val_valid T pc.env val_mv H_T.semInterp.resolvedTy.ty ∗
    NaPool γt (↑unsyncN) ∗
    wpWith (MSpecs γt) ⊤ TermPost (vec_push_itree (vecRustLayout elemSz elemAl) xs x) Ψ)
  Post γt rv := iprop(∃ (v_vec' : LLBCVal),
    ⌜rv = .Tuple []⌝ ∗
    (vecHiTyRelWithSem H_T elemSz elemAl vecSem br hZst).ownHiPlace γt p_v (xs ++ [x]) v_vec' ∗
    live_place_inbounds T p_v ((Target.ptrSize T).mulNat 3) ∗
    NaPool γt (↑unsyncN) ∗
    Ψ ((), xs ++ [x]))

/-- Specialization of `vecPushCoreSpec` directly to `vecHiTyRel H_T elemSz elemAl hZst`. -/
noncomputable abbrev vecPushVecHiTyRelSpec
    {GF : BundledGFunctors} {hlc : HasLC} [InvGS_gen hlc GF]
    [BasicMemGS X86_64 GF] [LLBCBaseGS GF]
    {Eff : _root_.ITree.Effect.{0}} {pc : ProgCtx X86_64}
    (H_T : HiTyRel X86_64 GF Eff pc) (elemSz : Size) (elemAl : Align)
    (hZst : elemSz.bytesNat = 0 → VecZstShareSpec H_T)
    (callerPtrTy : PtrType)
    (MSpecs : LLBCThreadId → MagicSpecs GF Eff) (TermPost : TerminationInfo → IProp GF)
    (p_v : MrPlace) (xs : List H_T.HiTy) (x : H_T.HiTy)
    (Ψ : Unit × List H_T.HiTy → IProp GF) : LFnSpec GF :=
  vecPushCoreSpec H_T elemSz elemAl (vecSemTyInterp_x86_64 pc) (vecSemBridge_x86_64 pc) hZst
    callerPtrTy MSpecs TermPost p_v xs x Ψ

theorem vecPushCoreSpec_mono
    (H_T : HiTyRel T GF Eff pc) (elemSz : Size) (elemAl : Align)
    (vecSem : SemTyInterp T GF pc) (br : VecSemBridge pc vecSem)
    (hZst : elemSz.bytesNat = 0 → VecZstShareSpec H_T)
    (callerPtrTy : PtrType)
    (MSpecs : LLBCThreadId → MagicSpecs GF Eff) (TermPost : TerminationInfo → IProp GF)
    (func : Function) (p_v : MrPlace) (xs : List H_T.HiTy) (x : H_T.HiTy)
    (Ψ₁ Ψ₂ : Unit × List H_T.HiTy → IProp GF)
    (hback : Ψ₂ ((), xs ++ [x]) ⊢@{IProp GF} Ψ₁ ((), xs ++ [x]))
    (hfwd : Ψ₁ ((), xs ++ [x]) ⊢@{IProp GF} Ψ₂ ((), xs ++ [x])) :
    lfn_spec pc TermPost func
        (vecPushCoreSpec H_T elemSz elemAl vecSem br hZst callerPtrTy MSpecs TermPost p_v xs x Ψ₁) ⊢@{IProp GF}
      lfn_spec pc TermPost func
        (vecPushCoreSpec H_T elemSz elemAl vecSem br hZst callerPtrTy MSpecs TermPost p_v xs x Ψ₂) := by
  refine lfn_spec_mono pc TermPost func _ _ ?_ ?_
  · intro γt args
    iunfold vecPushCoreSpec
    iintro ⟨%v_vec, %val_mv, %ha, Hhi, #Hinb, Hmv, #Hval, Hpool, Hwp⟩
    iexists v_vec, val_mv
    isplitr; · ipureintro; exact ha
    isplitl [Hhi]; · iexact Hhi
    isplitr; · iexact Hinb
    isplitl [Hmv]; · iexact Hmv
    isplitr; · iexact Hval
    isplitl [Hpool]; · iexact Hpool
    cases h : vecPushSafeBound (vecRustLayout elemSz elemAl) xs.length
    · rw [wpWith_vec_push_itree_unsafe_eq h, wpWith_vec_push_itree_unsafe_eq h]; iexact Hwp
    · rw [wpWith_vec_push_itree_safe_eq h, wpWith_vec_push_itree_safe_eq h]
      imod Hwp with Hψ; imodintro; iapply hback; iexact Hψ
  · intro γt rv
    iunfold vecPushCoreSpec
    iintro ⟨%v_vec', %hrv, Hhi, #Hinb, Hpool, Hψ⟩
    iexists v_vec'
    isplitr; · ipureintro; exact hrv
    isplitl [Hhi]; · iexact Hhi
    isplitr; · iexact Hinb
    isplitl [Hpool]; · iexact Hpool
    iapply hfwd; iexact Hψ

/-- **Unified Three-Path `Vec::push(&mut self, value)` `lfn_spec` Theorem (`P0-G`, `P0-4`, `D3`)**:
    uniformly verifies `vecPushCoreSpec` over `vecHiTyRelWithSem` across ALL THREE paths
    given the corresponding per-path `live_fn_spec` / `ldiverging_fn_spec` obligations:
    1. **ZST (`elemSz.bytesNat = 0`)**: `cap` stays `0`, `len` increments `xs.length → xs.length + 1`
       (or emits `TermPost .Abort` when `vecPushSafeBound = false`).
    2. **Non-ZST Fast Path (`xs.length < cap.toNat`)**: writes `value` at `elemPlace ptr elemSz xs.length`,
       increments `len`, seals `vecOwnRel ... (xs ++ [x])`.
    3. **Non-ZST Grow Path (`xs.length = cap.toNat`)**: invokes `grow_amortized`, writes `value` at
       `elemPlace ptr_new elemSz xs.length`, increments `len`, seals `vecOwnRel ... (xs ++ [x])`
       (or emits `TermPost .Abort` when `vecPushSafeBound = false`). -/
theorem vecPushCore_threePath_lfn_spec
    (H_T : HiTyRel T GF Eff pc) (elemSz : Size) (elemAl : Align)
    (vecSem : SemTyInterp T GF pc) (br : VecSemBridge pc vecSem)
    (hZst : elemSz.bytesNat = 0 → VecZstShareSpec H_T)
    (callerPtrTy : PtrType)
    (MSpecs : LLBCThreadId → MagicSpecs GF Eff) (TermPost : TerminationInfo → IProp GF)
    (func : Function) (p_v : MrPlace) (xs : List H_T.HiTy) (x : H_T.HiTy)
    (Ψ : Unit × List H_T.HiTy → IProp GF) :
    (if vecPushSafeBound (vecRustLayout elemSz elemAl) xs.length then
      ∀ γt : LLBCThreadId,
        live_fn_spec pc.env TermPost func
          (fun args => iprop(∃ (v_vec : LLBCVal) (val_mv : MrValue),
            ⌜args = [(.Ptr p_v.ptr, .Ptr callerPtrTy), (val_mv, H_T.semInterp.resolvedTy.ty)] ∧
              p_v.ptr.metadata = none ∧ p_v.aligned = true ∧ p_v.ptr.thin_pointer.addr ≠ 0⌝ ∗
            (vecHiTyRelWithSem H_T elemSz elemAl vecSem br hZst).ownHiPlace γt p_v xs v_vec ∗
            live_place_inbounds T p_v ((Target.ptrSize T).mulNat 3) ∗
            H_T.hiOwnVal γt x val_mv ∗
            val_valid T pc.env val_mv H_T.semInterp.resolvedTy.ty))
          (fun rv => iprop(∃ (v_vec' : LLBCVal),
            ⌜rv = .Tuple []⌝ ∗
            (vecHiTyRelWithSem H_T elemSz elemAl vecSem br hZst).ownHiPlace γt p_v (xs ++ [x]) v_vec' ∗
            live_place_inbounds T p_v ((Target.ptrSize T).mulNat 3)))
    else
      ldiverging_fn_spec pc TermPost func (fun _ _ => iprop(TermPost .Abort))) ⊢@{IProp GF}
      lfn_spec pc TermPost func
        (vecPushCoreSpec H_T elemSz elemAl vecSem br hZst callerPtrTy MSpecs TermPost p_v xs x Ψ) := by
  cases hsafe : vecPushSafeBound (vecRustLayout elemSz elemAl) xs.length
  · simp only [Bool.false_eq_true, ↓reduceIte]
    unfold ldiverging_fn_spec ldiverging_fn_wp live_diverging_fn_wp lfn_spec lfn_wp live_fn_wp
    iintro #Hdiv
    imodintro
    iintro %γt %F %tid %callers %caller_fr %nb %ub %caller_ret_ptr %st %up
    iintro %callee_fr %ret_ptr %arg_ptrs %args %callee_ret_ty %hp ⟨Hpre, Hpool⟩ Hret Hargs Hdst _
    iunfold vecPushCoreSpec at Hpre
    icases Hpre with ⟨%v_vec, %val_mv, _, _, _, _, _, _, Hwp⟩
    ihave Hwp' := (by rw [wpWith_vec_push_itree_unsafe_eq hsafe] :
      wpWith (MSpecs γt) ⊤ TermPost (vec_push_itree (vecRustLayout elemSz elemAl) xs x) Ψ ⊢@{IProp GF}
        |={⊤}=> TermPost .Abort) $$ Hwp
    iapply threadWP_fupd
    imod Hwp' with Habort
    imodintro
    iapply Hdiv $$ %γt %F %tid %callers %caller_fr %(some nb) %ub %caller_ret_ptr %st %up
      %callee_fr %ret_ptr %arg_ptrs %args %callee_ret_ty [] [Habort Hpool] Hret Hargs
    · ipureintro; exact hp
    · isplitl [Habort]; · iexact Habort
      iexact Hpool
  · simp only [↓reduceIte]
    unfold lfn_spec lfn_wp live_fn_spec live_fn_wp
    iintro #Hall
    imodintro
    iintro %γt %F %tid %callers %caller_fr %nb %ub %caller_ret_ptr %st %up
    iintro %callee_fr %ret_ptr %arg_ptrs %args %callee_ret_ty %hp ⟨Hpre, Hpool⟩ Hret Hargs Hdst Hcont
    ihave #Hlive := Hall $$ %γt
    iunfold vecPushCoreSpec at Hpre
    icases Hpre with ⟨%v_vec, %val_mv, %harg, Hhi, #Hinb, Hmv, #Hval, Hpool_unsync, Hwp⟩
    ihave Hwp' := (by rw [wpWith_vec_push_itree_safe_eq hsafe] :
      wpWith (MSpecs γt) ⊤ TermPost (vec_push_itree (vecRustLayout elemSz elemAl) xs x) Ψ ⊢@{IProp GF}
        |={⊤}=> Ψ ((), xs ++ [x])) $$ Hwp
    iapply threadWP_fupd
    imod Hwp' with Hψ
    imodintro
    iapply Hlive $$ %tid %callers %caller_fr %nb %ub %caller_ret_ptr %st %up
      %callee_fr %ret_ptr %arg_ptrs %args %callee_ret_ty [] [Hhi Hmv] Hret Hargs Hdst
      [Hpool_unsync Hψ Hpool Hcont]
    · ipureintro; exact hp
    · iexists v_vec, val_mv
      isplitr; · ipureintro; exact harg
      iframe Hhi Hinb Hmv Hval
    · iintro %rv %cth %hjmp ⟨%v_vec', %hrv, Hhi', #Hinb'⟩ Hpts
      iapply Hcont $$ %rv %cth [] [Hhi' Hpool_unsync Hψ Hpool] Hpts
      · ipureintro; exact hjmp
      · isplitl [Hhi' Hpool_unsync Hψ]
        · iunfold vecPushCoreSpec
          iexists v_vec'
          isplitr; · ipureintro; exact hrv
          iframe Hhi' Hinb' Hpool_unsync Hψ
        · iexact Hpool

omit [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF] in
/-- Unpack/pack `(vecHiTyRelWithSem ...).ownHiPlace` directly into
    `vecOwnRel ... ∗ vecSem.ownPlace`. -/
theorem vecHiTyRelWithSem_ownHiPlace_iff
    (H_T : HiTyRel T GF Eff pc) (elemSz : Size) (elemAl : Align)
    (vecSem : SemTyInterp T GF pc) (br : VecSemBridge pc vecSem)
    (hZst : elemSz.bytesNat = 0 → VecZstShareSpec H_T)
    (γt : LLBCThreadId) (p_v : MrPlace) (xs : List H_T.HiTy) (v_vec : LLBCVal) :
    (vecHiTyRelWithSem H_T elemSz elemAl vecSem br hZst).ownHiPlace γt p_v xs v_vec ⊣⊢@{IProp GF}
      vecOwnRel H_T elemSz elemAl γt xs v_vec ∗ vecSem.ownPlace γt p_v v_vec := by
  unfold HiTyRel.ownHiPlace vecHiTyRelWithSem mkNoSafePtrHiTyRel
  exact .rfl

omit [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF] in
/-- Direct `vecHiTyRelWithSem`-level Path-1 (ZST) `push` update theorem. -/
theorem vecHiTyRelWithSem_push_zst_step
    (hptrSize : Target.ptrSize T = Size.fromBytesConst 8)
    (H_T : HiTyRel T GF Eff pc) (elemSz : Size) (elemAl : Align)
    (vecSem : SemTyInterp T GF pc) (br : VecSemBridge pc vecSem)
    (hZst : elemSz.bytesNat = 0 → VecZstShareSpec H_T)
    (hz : elemSz.bytesNat = 0)
    (hzPush : VecZstElemPushSpec H_T)
    (γt : LLBCThreadId) (p_v : MrPlace) (xs : List H_T.HiTy) (x : H_T.HiTy) (val_mv : MrValue)
    (hsafe : vecPushSafeBound (vecRustLayout elemSz elemAl) xs.length = true)
    (v_old v_new : LLBCVal) (ptr : MrPtr) (cap len : Int)
    (hex_old : extractVecFields? v_old = some (ptr, cap, len))
    (hex_new : extractVecFields? v_new = some (ptr, 0, Int.ofNat (xs.length + 1))) :
    (vecHiTyRelWithSem H_T elemSz elemAl vecSem br hZst).ownHiPlace γt p_v xs v_old ∗
      (vecSem.ownPlace γt p_v v_old -∗ |={⊤}=> vecSem.ownPlace γt p_v v_new) ∗
      H_T.hiOwnVal γt x val_mv ∗
      val_valid T pc.env val_mv H_T.semInterp.resolvedTy.ty ⊢@{IProp GF}
      |={⊤}=> (vecHiTyRelWithSem H_T elemSz elemAl vecSem br hZst).ownHiPlace γt p_v (xs ++ [x]) v_new := by
  iintro ⟨Hhi, Hhdr, Hmv, #Hval⟩
  icases (vecHiTyRelWithSem_ownHiPlace_iff H_T elemSz elemAl vecSem br hZst γt p_v xs v_old).mp $$ Hhi with
    ⟨Hown, Hpl⟩
  imod (vecOwnRel_push_zst_step hptrSize H_T elemSz elemAl hz hzPush γt xs x val_mv hsafe
      v_old v_new ptr cap len hex_old hex_new) $$ [Hown Hmv] with Hown'
  · iframe Hown Hmv Hval
  ihave Hhdr_upd := Hhdr $$ Hpl
  imod Hhdr_upd with Hpl'
  imodintro
  iapply (vecHiTyRelWithSem_ownHiPlace_iff H_T elemSz elemAl vecSem br hZst γt p_v (xs ++ [x]) v_new).mpr
  iframe Hown' Hpl'

omit [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF] in
/-- Direct `vecHiTyRelWithSem`-level Path-3 (non-ZST Grow + Push) update theorem. -/
theorem vecHiTyRelWithSem_push_grow_step
    (hwide : Target.WidePtrWf T) (hptrSize : Target.ptrSize T = Size.fromBytesConst 8)
    (H_T : HiTyRel T GF Eff pc) (hRaw : SemInterpRawOk H_T.semInterp)
    (elemSz : Size) (elemAl : Align)
    (vecSem : SemTyInterp T GF pc) (br : VecSemBridge pc vecSem)
    (hZst : elemSz.bytesNat = 0 → VecZstShareSpec H_T)
    (hlay : H_T.semInterp.resolvedTy.ty.layout? T = some (.Sized elemSz elemAl))
    (hsized : H_T.semInterp.resolvedTy.pointee.layout.isSized = true)
    (hdvd : elemSz.bytes % elemAl.bytes = 0)
    (hnz : elemSz.bytesNat ≠ 0)
    (γt : LLBCThreadId) (p_v : MrPlace) (xs : List H_T.HiTy) (x : H_T.HiTy) (val_mv : MrValue)
    (hsafe : vecPushSafeBound (vecRustLayout elemSz elemAl) xs.length = true)
    (v_old v_grown v_final : LLBCVal)
    (ptr_old ptr_new : MrPtr) (cap_old cap_new len : Int)
    (id_new : AllocId) (allocSz_new : Size)
    (hex_old : extractVecFields? v_old = some (ptr_old, cap_old, len))
    (hex_grown : extractVecFields? v_grown = some (ptr_new, cap_new, len))
    (hex_final : extractVecFields? v_final = some (ptr_new, cap_new, Int.ofNat (xs.length + 1)))
    (hcap_new_eq : cap_new.toNat = growAmortizedCap elemSz.bytesNat xs.length)
    (hcap_new_nonneg : 0 ≤ cap_new)
    (hptr_new_pos : 0 < ptr_new.thin_pointer.addr)
    (hmeta_new : ptr_new.metadata = none)
    (hal_new : elemAl.isAligned ptr_new.thin_pointer.addr = true)
    (hprov_new : ptr_new.thin_pointer.provenance = some (id_new, ()))
    (hasz_new_eq : allocSz_new.bytesNat = cap_new.toNat * elemSz.bytesNat)
    (hinb_new : SpecInt.inBounds (ptr_new.thin_pointer.addr + allocSz_new.bytes) .Unsigned (Target.ptrSize T) = true) :
    (vecHiTyRelWithSem H_T elemSz elemAl vecSem br hZst).ownHiPlace γt p_v xs v_old ∗
      (vecSem.ownPlace γt p_v v_old -∗ |={⊤}=> vecSem.ownPlace γt p_v v_final) ∗
      alloc_info (T := T) id_new .Heap ptr_new.thin_pointer.addr allocSz_new elemAl ∗
      liveSlicePtsUninit T id_new ⟨xs.length * elemSz.bytesNat⟩ (.own 1)
        ((cap_new.toNat - xs.length) * elemSz.bytesNat) ∗
      (if cap_old == 0 then emp
       else
        ∀ (id_old : AllocId) (allocSz_old : Size) (bs : List ByteVal),
          ⌜ptr_old.thin_pointer.provenance = some (id_old, ()) ∧
            allocSz_old.bytesNat = cap_old.toNat * elemSz.bytesNat ∧
            bs.length = xs.length * elemSz.bytesNat⌝ -∗
          alloc_info (T := T) id_old .Heap ptr_old.thin_pointer.addr allocSz_old elemAl -∗
          live_slice_pts (T := T) id_old Size.ZERO (.own 1) bs -∗
          |={⊤}=>
            live_slice_pts (T := T) id_new Size.ZERO (.own 1) bs ∗
            liveSlicePtsUninit T id_old Size.ZERO (.own 1) (xs.length * elemSz.bytesNat) ∗
            (alloc_info (T := T) id_old .Heap ptr_old.thin_pointer.addr allocSz_old elemAl ∗
              liveSlicePtsUninit T id_old Size.ZERO (.own 1) allocSz_old.bytesNat -∗ |={⊤}=> emp)) ∗
      H_T.hiOwnVal γt x val_mv ∗
      (live_place_pts_uninit T pc.env (elemPlace ptr_new elemSz xs.length) (.own 1) H_T.semInterp.resolvedTy.ty -∗
        |={⊤}=> live_place_pts T pc.env (elemPlace ptr_new elemSz xs.length) (.own 1) val_mv H_T.semInterp.resolvedTy.ty) ⊢@{IProp GF}
      |={⊤}=> (vecHiTyRelWithSem H_T elemSz elemAl vecSem br hZst).ownHiPlace γt p_v (xs ++ [x]) v_final := by
  iintro ⟨Hhi, Hhdr, #Hi_new, Hun_new, Hreloc, Hmv, Hwrite⟩
  icases (vecHiTyRelWithSem_ownHiPlace_iff H_T elemSz elemAl vecSem br hZst γt p_v xs v_old).mp $$ Hhi with
    ⟨Hown, Hpl⟩
  imod (vecOwnRel_push_grow_step hwide hptrSize H_T hRaw elemSz elemAl hlay hsized hdvd hnz
      γt xs x val_mv hsafe v_old v_grown v_final ptr_old ptr_new cap_old cap_new len
      id_new allocSz_new hex_old hex_grown hex_final hcap_new_eq hcap_new_nonneg
      hptr_new_pos hmeta_new hal_new hprov_new hasz_new_eq hinb_new) $$
      [Hown Hun_new Hreloc Hmv Hwrite] with Hown'
  · iframe Hown Hi_new Hun_new Hreloc Hmv Hwrite
  ihave Hhdr_upd := Hhdr $$ Hpl
  imod Hhdr_upd with Hpl'
  imodintro
  iapply (vecHiTyRelWithSem_ownHiPlace_iff H_T elemSz elemAl vecSem br hZst γt p_v (xs ++ [x]) v_final).mpr
  iframe Hown' Hpl'

end VecPushSection

/-! ## Section 6: Silent Kernel Sanity Canaries (`0` Banned Tokens) -/

section VecSanityCanaries

private example : minNonZeroCap 1 = 8 := rfl
private example : minNonZeroCap 8 = 4 := rfl
private example : minNonZeroCap 2048 = 1 := rfl
private example : vecPushSafeBound { size := 8, align := 8 } 0 = true := by decide
private example : vecPushSafeBound { size := 0, align := 1 } 0 = true := by decide
private example : vecPushSafeBound { size := 0, align := 1 } (2 ^ 64 - 1) = false := by decide

private example {GF : BundledGFunctors} {hlc : HasLC} [InvGS_gen hlc GF]
    {Eff : _root_.ITree.Effect.{0}} {MSpecs : MagicSpecs GF Eff}
    {TermPost : TerminationInfo → IProp GF} (xs : List Nat) (x : Nat)
    (Φ : Unit × List Nat → IProp GF) (hpanic : ⊢@{IProp GF} TermPost .Abort) :
    Φ ((), xs ++ [x]) ⊢@{IProp GF}
      wpWith MSpecs ⊤ TermPost
        (vec_push_itree (E := termE ⊕ₑ Eff) { size := 8, align := 8 } xs x) Φ :=
  wpWith_vec_push_itree_panic { size := 8, align := 8 } xs x Φ hpanic

private example {GF : BundledGFunctors} {hlc : HasLC} [InvGS_gen hlc GF]
    [BasicMemGS X86_64 GF] [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF] [LLBCBaseGS GF]
    {Eff : _root_.ITree.Effect.{0}} {pc : ProgCtx X86_64}
    (H_T : HiTyRel X86_64 GF Eff pc) (elemSz : Size) (elemAl : Align)
    (hZst : elemSz.bytesNat = 0 → VecZstShareSpec H_T)
    (callerPtrTy : PtrType)
    (MSpecs : LLBCThreadId → MagicSpecs GF Eff) (TermPost : TerminationInfo → IProp GF)
    (func : Function) (p_v : MrPlace) (xs : List H_T.HiTy) (x : H_T.HiTy)
    (Ψ₁ Ψ₂ : Unit × List H_T.HiTy → IProp GF)
    (hback : Ψ₂ ((), xs ++ [x]) ⊢@{IProp GF} Ψ₁ ((), xs ++ [x]))
    (hfwd : Ψ₁ ((), xs ++ [x]) ⊢@{IProp GF} Ψ₂ ((), xs ++ [x])) :
    lfn_spec pc TermPost func
        (vecPushVecHiTyRelSpec H_T elemSz elemAl hZst callerPtrTy MSpecs TermPost p_v xs x Ψ₁) ⊢@{IProp GF}
      lfn_spec pc TermPost func
        (vecPushVecHiTyRelSpec H_T elemSz elemAl hZst callerPtrTy MSpecs TermPost p_v xs x Ψ₂) :=
  vecPushCoreSpec_mono H_T elemSz elemAl _ _ hZst callerPtrTy MSpecs TermPost func p_v xs x Ψ₁ Ψ₂
    hback hfwd

end VecSanityCanaries

end Aeneas.Stdlib

