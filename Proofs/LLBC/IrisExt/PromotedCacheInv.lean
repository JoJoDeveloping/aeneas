import Proofs.LLBC.IrisExt.AtomicExtWP
import Proofs.LLBC.IrisExt.StorageLiveReuse
import Proofs.MiniRust.Iris.AtomicWP
import Proofs.MiniRust.Iris.CallWP
import Proofs.MiniRust.Iris.CfgWP
import Proofs.MiniRust.Iris.MachineInit

/-!
# Multi-Cache Concurrent Once-Init Iris Invariant (`LLBC.IrisExt.PromotedCacheInv`)

Reusable MiniRust Iris invariant and atomic lock-protocol transitions for the singleton
`STATIC_INIT_LOCK` protecting an arbitrary bundle of `ConstOrPromoted` constant caches and lazy
`static` initializers under full SC-DRF concurrency.

## Structure
1. **Section 1 — Basic Cache Types & Low-Level Helpers:**
   `cacheU8IntTy`, `cacheRawPtrTy`, `cachePlace`, layout/representation facts for `u8`,
   fractional `place_pts` split/combine/conflict helpers, and `↑N ⊆ ⊤`.
2. **Section 2 — Multi-Cache Concurrent Once-Init Invariant (`staticInitLockInv`):**
   - `PromotedCacheEntry GF`: pure descriptor `(flagName, retBufName, retTy, InitRes, P, hP_pers)`
     supporting arbitrary exclusive one-time initialization resources (`InitRes`, e.g. uninitialized
     promoted-local buffers for `&42`, `&[1, 2, 3]`) and persistent postconditions (`P v`).
   - `staticInitLockInv T N env lockName caches`: persistent Iris invariant protecting
     `lockName` and the bundle `caches : List (PromotedCacheEntry GF)`, supporting:
     - Unlocked (`lock = 0`): each `e ∈ caches` is either uninitialized (`flag = 0`, uninit
       `retBuf`, `e.InitRes`) or initialized (`flag ∈ {1, 2}`, frozen `global_ro_pts`,
       `val_valid`, `e.P v`).
     - Locked (`lock = 1` with `1/2`): invariant retains `1/2` of `lock` and `1/2` of each
       `flag_e` (`f ∈ {0, 1, 2}` plus persistent witness when `f = 2`), while handing out
       `staticInitLockTok` and
       `[∗list] e ∈ caches, ∃ f, ⌜f = 0 ∨ f = 1 ∨ f = 2⌝ ∗ cacheEntryLockTok T env e f`
       to the lock holder. State `f = 1` models locally initialized entries under the lock before
       global publication (`f := 2`), supporting intra-init re-entrancy.
3. **Section 3 — Invariant Allocation (`staticInitLockInv_alloc`, `staticInitLockInv_alloc_unpacked`):**
   Allocates `staticInitLockInv` from `global_init_res` while preserving linked `ptr`, `AllocId`,
   `ptr.provenance = some (id, ())`, `0 < ptr.addr`, `alloc_info`, `inBounds`, and `alloc_alive`,
   and also exposes `global_init_res_uninit_place_pts` + `staticInitLockInv_alloc_unpacked` for
   lazy-static initializers needing `alloc_alive` inside `e.InitRes`.
4. **Section 4 — Multi-Cache Atomic Transition WP Rules:**
   `staticInitLock_atomicLoad_flag_unlocked`, `staticInitLock_tryAcquire`,
   `staticInitLock_atomicLoad_flag_locked`, `staticInitLock_store_flag_1`,
   `staticInitLock_store_flag_2`, `staticInitLock_publish_flag_2`, `staticInitLock_release`.
5. **Section 5 — Single-Cache Convenience Wrappers (`promotedCacheInv`, `promotedCache_*`):**
   Specializes the multi-cache protocol to `caches := [entry]` for ergonomic single-cache proofs.
-/

namespace LLBC.IrisExt

open _root_.Iris _root_.Iris.BI _root_.Iris.OFE _root_.Iris.Std _root_.Iris.ProofMode
open _root_.IrisITree
open Specr MiniRust MiniRust.Iris

local stepindex Nat

/-! ## Section 1: Basic Cache Types & Low-Level Helpers -/

section CacheInvHelpers

/-- Unsigned 8-bit integer type used for cache `flag` and `STATIC_INIT_LOCK`. -/
abbrev cacheU8IntTy : IntType :=
  { signed := .Unsigned, size := Size.fromBytesConst 1 }

/-- Raw thin-pointer type `.Ptr (.Raw .None)`. -/
abbrev cacheRawPtrTy : Ty :=
  .Ptr (.Raw .None)

/-- Canonical aligned place for a global thin pointer. -/
abbrev cachePlace (ptr : ThinPointer (BasicProvenance Unit)) : Place (BasicProvenance Unit) :=
  { ptr := ptr.widen none, aligned := true }

private theorem align_one_min_ci (a : Align) : min Align.ONE a = Align.ONE := by
  have hle : Align.ONE ≤ a := Nat.zero_le a.log2
  change (if Align.ONE ≤ a then Align.ONE else a) = Align.ONE
  simp [hle]

private theorem align_one_isAligned_ci (addr : Int) : Align.ONE.isAligned addr = true := by
  simp only [Align.isAligned, Align.ONE, Align.bytes, Align.bytesNat, beq_iff_eq]
  exact Int.emod_one _

private theorem align_fromBytes_one_ci :
    Align.fromBytes (Size.fromBytesConst 1).bytes = some Align.ONE := by
  decide

private theorem u8_layout_ci (T : Type) [Target T] :
    (Ty.Int cacheU8IntTy).layout T = .ret (.Sized (Size.fromBytesConst 1) Align.ONE) := by
  rw [Ty.layout_eq_ret_iff_layout?]
  unfold Ty.layout? IntType.align? cacheU8IntTy
  simp [align_fromBytes_one_ci, align_one_min_ci]

private theorem u8_layout?_ci (T : Type) [Target T] :
    (Ty.Int cacheU8IntTy).layout? T = some (.Sized (Size.fromBytesConst 1) Align.ONE) := by
  unfold Ty.layout? IntType.align? cacheU8IntTy
  simp [align_fromBytes_one_ci, align_one_min_ci]

private theorem u8_canRepresent_0_ci : cacheU8IntTy.canRepresent 0 = true := by decide
private theorem u8_canRepresent_1_ci : cacheU8IntTy.canRepresent 1 = true := by decide
private theorem u8_canRepresent_2_ci : cacheU8IntTy.canRepresent 2 = true := by decide

private theorem u8_canRepresent_of_cases_ci {f : Int} (hf : f = 0 ∨ f = 1 ∨ f = 2) :
    cacheU8IntTy.canRepresent f = true := by
  rcases hf with rfl | rfl | rfl <;> decide

private theorem decode_u8_zero_ci (T : Type) [Target T] :
    OptionT.run (@Ty.decode T _ (BasicProvenance Unit) _ (.Int cacheU8IntTy) [.Init 0 none]) =
      .ret (some (.Int 0)) := by
  unfold Ty.decode decodeIntBytes cacheU8IntTy
  simp only [SpecList.len, List.length_singleton, Size.fromBytesConst, Size.bytes,
    bne_self_eq_false, Bool.false_eq_true, ↓reduceIte]
  have hmap : ([.Init (0 : UInt8) none] : List (AbstractByte (BasicProvenance Unit))).mapM
      AbstractByte.data = some [0] := rfl
  change ITree.bind (OptionT.run ((OptionT.lift (Pure.pure
    (([.Init (0 : UInt8) none] : List (AbstractByte (BasicProvenance Unit))).mapM
      AbstractByte.data)) >>= fun _ => _))) _ = _
  cases h : Target.endianness T <;>
  · unfold Endianness.decode; simp [hmap]; rfl

private theorem inv_coPset_sub_top_ci (N : Namespace) : ↑N ⊆ (⊤ : CoPset) := by
  intro _ _; exact CoPset.mem_full

private theorem specInt_inBounds_pos_raw_ci {x : Int} {signed : Signedness} {sz : Size}
    (h : SpecInt.inBounds x signed sz = true) : 0 < sz.raw := by
  unfold SpecInt.inBounds at h
  simp only [Bool.and_eq_true, Bool.not_eq_true', Size.isZero, beq_eq_false_iff_ne, ne_eq] at h
  exact Nat.pos_of_ne_zero h.1

private theorem specInt_inBounds_unsigned_iff_ci {x : Int} {sz : Size} (hpos : 0 < sz.raw) :
    SpecInt.inBounds x .Unsigned sz = true ↔
      0 ≤ x ∧ x < Int.ofNat (2 ^ (sz.raw * 8)) := by
  have hnz : sz.isZero = false := by
    simp only [Size.isZero, beq_eq_false_iff_ne, ne_eq]
    omega
  have hmpos : (0 : Int) < Int.ofNat (2 ^ (sz.raw * 8)) :=
    Int.natCast_pos.mpr (Nat.two_pow_pos _)
  unfold SpecInt.inBounds SpecInt.bringInBounds
  simp only [hnz, Bool.not_false, Bool.false_eq_true, ↓reduceIte, Bool.true_and, beq_iff_eq]
  constructor
  · intro h
    rw [h]
    exact ⟨Int.emod_nonneg x (by omega), Int.emod_lt_of_pos x hmpos⟩
  · intro ⟨hge, hlt⟩
    exact (Int.emod_eq_of_lt hge hlt).symm

private theorem specInt_inBounds_unsigned_le_ci {x y : Int} {sz : Size}
    (h0 : 0 ≤ x) (hle : x ≤ y) (hy : SpecInt.inBounds y .Unsigned sz = true) :
    SpecInt.inBounds x .Unsigned sz = true := by
  have hpos : 0 < sz.raw := specInt_inBounds_pos_raw_ci hy
  obtain ⟨_, hlt⟩ := (specInt_inBounds_unsigned_iff_ci hpos).mp hy
  exact (specInt_inBounds_unsigned_iff_ci hpos).mpr ⟨h0, by omega⟩

private theorem place_pts_val_valid_ci (T : Type) [Target T] {GF : BundledGFunctors} [BasicMemGS T GF]
    (env : GlobalEnv (BasicMem T)) (p : Place (BasicProvenance Unit))
    (dq : DFrac) (v : Value (BasicProvenance Unit)) (ty : Ty) :
    place_pts T env p dq v ty ⊢@{IProp GF}
      place_pts T env p dq v ty ∗ val_valid T env v ty := by
  iintro Hp
  icases place_pts_decode T env p dq v ty $$ Hp with ⟨%bs, %hdec, Hraw, #Hv⟩
  isplitl [Hraw]
  · iapply (place_pts_of_decode T env p dq v bs ty hdec) $$ Hraw Hv
  · iexact Hv

private theorem place_pts_split_half_ci (T : Type) [Target T] {GF : BundledGFunctors} [BasicMemGS T GF]
    (env : GlobalEnv (BasicMem T)) (p : Place (BasicProvenance Unit))
    (v : Value (BasicProvenance Unit)) (ty : Ty) :
    place_pts T env p (.own 1) v ty ⊢@{IProp GF}
      place_pts T env p (.own (Qp.half 1)) v ty ∗
      place_pts T env p (.own (Qp.half 1)) v ty := by
  have h : (1 : Qp) = Qp.half 1 + Qp.half 1 := (Qp.half_add_half 1).symm
  conv => lhs; rw [h]
  iintro H
  iapply (place_pts_split (GF := GF) T env p (Qp.half 1) (Qp.half 1) v ty) $$ H

private theorem place_pts_combine_half_ci (T : Type) [Target T] {GF : BundledGFunctors} [BasicMemGS T GF]
    (env : GlobalEnv (BasicMem T)) (p : Place (BasicProvenance Unit))
    (v1 v2 : Value (BasicProvenance Unit)) (ty : Ty) :
    ⊢@{IProp GF} place_pts T env p (.own (Qp.half 1)) v1 ty -∗
      place_pts T env p (.own (Qp.half 1)) v2 ty -∗
      place_pts T env p (.own 1) v1 ty ∗ ⌜v1 = v2⌝ := by
  iintro Hp1 Hp2
  icases place_pts_decode (GF := GF) T env p (.own (Qp.half 1)) v1 ty $$ Hp1 with ⟨%bs1, %hdec1, Hraw1, #Hv1⟩
  icases place_pts_decode (GF := GF) T env p (.own (Qp.half 1)) v2 ty $$ Hp2 with ⟨%bs2, %hdec2, Hraw2, _⟩
  ihave %hbs := place_pts_raw_agree (GF := GF) T env p (.own (Qp.half 1)) (.own (Qp.half 1)) bs1 bs2 ty $$ Hraw1 Hraw2
  subst hbs
  have hv_eq : v1 = v2 := by
    rw [hdec1] at hdec2; exact Option.some.inj (ITree.ret.inj hdec2)
  have h1 : (1 : Qp) = Qp.half 1 + Qp.half 1 := (Qp.half_add_half 1).symm
  have hsp : place_pts_raw (GF := GF) T env p (.own (Qp.half 1)) bs1 ty ∗
      place_pts_raw (GF := GF) T env p (.own (Qp.half 1)) bs1 ty ⊢
      place_pts_raw (GF := GF) T env p (.own 1) bs1 ty := by
    conv => rhs; rw [h1]
    exact (place_pts_raw_split (GF := GF) T env p (Qp.half 1) (Qp.half 1) bs1 ty).mpr
  ihave Hraw := hsp $$ [Hraw1 Hraw2]
  · isplitl [Hraw1]; · iexact Hraw1
    iexact Hraw2
  isplitl [Hraw]
  · iapply (place_pts_of_decode (GF := GF) T env p (.own 1) v1 bs1 ty hdec1) $$ Hraw Hv1
  · ipureintro; exact hv_eq

private theorem not_valid_own_one_op_ci {dq : DFrac} (hv : ✓ (DFrac.own 1 • dq)) : False := by
  have hlt : (1 : Qp).val < 1 := DFrac.valid_own_op hv
  exact (by decide : ¬ ((1 : Rat) < 1)) hlt

private theorem alloc_slice_pts_own_one_conflict_ci {T : Type} {GF : BundledGFunctors} [BasicMemGS T GF]
    (id : AllocId) (off : Offset) (dq2 : DFrac) (bs1 bs2 : List ByteVal)
    (hne : bs1 ≠ []) (hlen : bs1.length = bs2.length) :
    alloc_slice_pts (T := T) id off (.own 1) bs1 ∗
      alloc_slice_pts (T := T) id off dq2 bs2 ⊢@{IProp GF} False := by
  cases bs1 with
  | nil => exact False.elim (hne rfl)
  | cons b1 tl1 =>
    cases bs2 with
    | nil => simp at hlen
    | cons b2 tl2 =>
      unfold alloc_slice_pts
      iintro ⟨⟨Hb1, _⟩, ⟨Hb2, _⟩⟩
      icombine Hb1 Hb2 gives ⟨%hv, _⟩
      exact False.elim (not_valid_own_one_op_ci hv)

private theorem place_pts_u8_own_one_conflict_ci (T : Type) [Target T] {GF : BundledGFunctors} [BasicMemGS T GF]
    (env : GlobalEnv (BasicMem T)) (p : Place (BasicProvenance Unit))
    (dq2 : DFrac) (v1 v2 : Value (BasicProvenance Unit)) :
    place_pts T env p (.own 1) v1 (.Int cacheU8IntTy) ∗
      place_pts T env p dq2 v2 (.Int cacheU8IntTy) ⊢@{IProp GF} False := by
  iintro ⟨Hp1, Hp2⟩
  icases place_pts_decode T env p (.own 1) v1 (.Int cacheU8IntTy) $$ Hp1 with ⟨%bs1, _, Hraw1, _⟩
  icases place_pts_decode T env p dq2 v2 (.Int cacheU8IntTy) $$ Hp2 with ⟨%bs2, _, Hraw2, _⟩
  unfold place_pts_raw
  icases Hraw1 with ⟨%id1, %k1, %ba1, %asz1, %aal1, %off1, %sz1, %al1, %hp1, #Hi1, Hs1⟩
  icases Hraw2 with ⟨%id2, %k2, %ba2, %asz2, %aal2, %off2, %sz2, %al2, %hp2, #Hi2, Hs2⟩
  have hid : id1 = id2 := by
    have h1 := hp1.2.1; have h2 := hp2.2.1; rw [h1] at h2; cases h2; rfl
  subst hid
  ihave %hieq := alloc_info_agree (T := T) id1 k1 k2 ba1 ba2 asz1 asz2 aal1 aal2 $$ Hi1 Hi2
  obtain ⟨_, hba, _, _⟩ := hieq
  subst hba
  have hoff : off1 = off2 := by
    have h1 : off1.bytes = p.ptr.thin_pointer.addr - ba1 := hp1.2.2.1
    have h2 : off2.bytes = p.ptr.thin_pointer.addr - ba1 := hp2.2.2.1
    cases off1 with | mk r1 => cases off2 with | mk r2 =>
    change (r1 : Int) = p.ptr.thin_pointer.addr - ba1 at h1
    change (r2 : Int) = p.ptr.thin_pointer.addr - ba1 at h2
    congr; omega
  subst hoff
  have hsz1 : sz1 = Size.fromBytesConst 1 := by
    have := hp1.2.2.2.1; rw [u8_layout?_ci] at this; cases this; rfl
  have hsz2 : sz2 = Size.fromBytesConst 1 := by
    have := hp2.2.2.2.1; rw [u8_layout?_ci] at this; cases this; rfl
  have hb1 : bs1.length = 1 := hp1.2.2.2.2.2.2.trans (by rw [hsz1]; rfl)
  have hb2 : bs2.length = 1 := hp2.2.2.2.2.2.2.trans (by rw [hsz2]; rfl)
  have hne : bs1 ≠ [] := by intro h; rw [h] at hb1; cases hb1
  iapply alloc_slice_pts_own_one_conflict_ci id1 off1 dq2 bs1 bs2 hne (hb1.trans hb2.symm)
  isplitl [Hs1]; · iexact Hs1
  iexact Hs2

end CacheInvHelpers

/-! ## Section 2: Multi-Cache Concurrent Once-Init Invariant (`staticInitLockInv`) -/

section StaticInitLockInvariant

/-- Pure descriptor for one concurrent once-initialized cache entry (`ConstOrPromoted` constant
or lazy `static`) protected by the singleton `STATIC_INIT_LOCK`. -/
structure PromotedCacheEntry (GF : BundledGFunctors) where
  /-- Global `u8` status flag (`0 = uninit`, `1 = locally initialized under lock`, `2 = published`). -/
  flagName : GlobalName
  /-- Global return/value buffer storing the initialized value of type `retTy`. -/
  retBufName : GlobalName
  /-- Type of the value stored in `retBufName`. -/
  retTy : Ty
  /-- Exclusive one-time initialization resource held while `flag = 0` and checked out to the
  initializer on acquisition (e.g., uninitialized promoted-local buffers for `&42`, `&[1, 2, 3]`). -/
  InitRes : IProp GF
  /-- Persistent postcondition satisfied by the published value `v`. -/
  P : Value (BasicProvenance Unit) → IProp GF
  /-- Persistence witness for `P v`. -/
  hP_pers : ∀ v, Persistent (P v)

instance instPersistentPromotedCacheEntryP {GF : BundledGFunctors}
    (e : PromotedCacheEntry GF) (v : Value (BasicProvenance Unit)) :
    Persistent (PROP := IProp GF) (e.P v) :=
  e.hP_pers v

/-- Unlocked uninitialized state (`flag = 0`) for cache entry `e`: owns full `flag`,
full uninitialized `retBuf`, and the exclusive one-time resource `e.InitRes`. -/
def cacheEntryUninit (T : Type) [Target T] {GF : BundledGFunctors} [BasicMemGS T GF]
    (env : GlobalEnv (BasicMem T)) (e : PromotedCacheEntry GF) : IProp GF :=
  iprop(∃ (flagPtr retBufPtr : ThinPointer (BasicProvenance Unit)),
    ⌜env.global_ptrs.get e.flagName = some flagPtr ∧
      SpecInt.inBounds flagPtr.addr .Unsigned (Target.ptrSize T) = true ∧
      env.global_ptrs.get e.retBufName = some retBufPtr ∧
      SpecInt.inBounds retBufPtr.addr .Unsigned (Target.ptrSize T) = true⌝ ∗
    place_pts T env (cachePlace flagPtr) (.own 1) (.Int 0) (.Int cacheU8IntTy) ∗
    place_pts_uninit T env (cachePlace retBufPtr) (.own 1) e.retTy ∗
    e.InitRes)

/-- Unlocked initialized state (`f ∈ {1, 2}`) for cache entry `e`: owns full `flag` (`f`),
persistent `global_ro_pts` on `retBuf`, `val_valid`, and `e.P v`. -/
def cacheEntryPublished (T : Type) [Target T] {GF : BundledGFunctors} [BasicMemGS T GF]
    (env : GlobalEnv (BasicMem T)) (e : PromotedCacheEntry GF) : IProp GF :=
  iprop(∃ (f : Int) (flagPtr retBufPtr : ThinPointer (BasicProvenance Unit)),
    ⌜(f = 1 ∨ f = 2) ∧
      env.global_ptrs.get e.flagName = some flagPtr ∧
      SpecInt.inBounds flagPtr.addr .Unsigned (Target.ptrSize T) = true ∧
      env.global_ptrs.get e.retBufName = some retBufPtr ∧
      SpecInt.inBounds retBufPtr.addr .Unsigned (Target.ptrSize T) = true⌝ ∗
    place_pts T env (cachePlace flagPtr) (.own 1) (.Int f) (.Int cacheU8IntTy) ∗
    (∃ v, global_ro_pts T env e.retBufName (cachePlace retBufPtr) v e.retTy ∗
      val_valid T env v e.retTy ∗ e.P v))

/-- Per-entry invariant state when `STATIC_INIT_LOCK` is unlocked (`lock = 0`):
either uninitialized (`flag = 0`) or initialized (`flag = 1 ∨ flag = 2`, carrying frozen
`global_ro_pts`, `val_valid`, and `e.P v`). -/
def cacheEntryUnlocked (T : Type) [Target T] {GF : BundledGFunctors} [BasicMemGS T GF]
    (env : GlobalEnv (BasicMem T)) (e : PromotedCacheEntry GF) : IProp GF :=
  iprop(cacheEntryUninit T env e ∨ cacheEntryPublished T env e)

/-- Per-entry invariant state retained inside `staticInitLockInv` while `STATIC_INIT_LOCK` is
held (`lock = 1`): holds `1/2` of `flag_e` (`f ∈ {0, 1, 2}`), and when `f = 2` holds the
persistent `global_ro_pts`, `val_valid`, and `e.P v` witness for lock-free fast-path readers. -/
def cacheEntryInvLocked (T : Type) [Target T] {GF : BundledGFunctors} [BasicMemGS T GF]
    (env : GlobalEnv (BasicMem T)) (e : PromotedCacheEntry GF) : IProp GF :=
  iprop(∃ (f : Int) (flagPtr retBufPtr : ThinPointer (BasicProvenance Unit)),
    ⌜(f = 0 ∨ f = 1 ∨ f = 2) ∧
      env.global_ptrs.get e.flagName = some flagPtr ∧
      SpecInt.inBounds flagPtr.addr .Unsigned (Target.ptrSize T) = true ∧
      env.global_ptrs.get e.retBufName = some retBufPtr ∧
      SpecInt.inBounds retBufPtr.addr .Unsigned (Target.ptrSize T) = true⌝ ∗
    place_pts T env (cachePlace flagPtr) (.own (Qp.half 1)) (.Int f) (.Int cacheU8IntTy) ∗
    (⌜f = 2⌝ -∗
      ∃ v, global_ro_pts T env e.retBufName (cachePlace retBufPtr) v e.retTy ∗
        val_valid T env v e.retTy ∗ e.P v))

/-- Exclusive half-ownership token of `STATIC_INIT_LOCK` (`lock = 1`) held by the current
lock-holding thread. -/
def staticInitLockTok (T : Type) [Target T] {GF : BundledGFunctors} [BasicMemGS T GF]
    (env : GlobalEnv (BasicMem T)) (lockName : GlobalName) : IProp GF :=
  iprop(∃ (lockPtr : ThinPointer (BasicProvenance Unit)),
    ⌜env.global_ptrs.get lockName = some lockPtr ∧
      SpecInt.inBounds lockPtr.addr .Unsigned (Target.ptrSize T) = true⌝ ∗
    place_pts T env (cachePlace lockPtr) (.own (Qp.half 1)) (.Int 1) (.Int cacheU8IntTy))

/-- Half-ownership token of `e.flagName` (`f ∈ {0, 1, 2}`), obtained when `retBuf_e` and
`e.InitRes` are temporarily checked out from `cacheEntryLockTok T env e 0` during
initialization. -/
def cacheEntryFlagHalfTok (T : Type) [Target T] {GF : BundledGFunctors} [BasicMemGS T GF]
    (env : GlobalEnv (BasicMem T)) (e : PromotedCacheEntry GF) (f : Int) : IProp GF :=
  iprop(∃ (flagPtr retBufPtr : ThinPointer (BasicProvenance Unit)),
    ⌜(f = 0 ∨ f = 1 ∨ f = 2) ∧
      env.global_ptrs.get e.flagName = some flagPtr ∧
      SpecInt.inBounds flagPtr.addr .Unsigned (Target.ptrSize T) = true ∧
      env.global_ptrs.get e.retBufName = some retBufPtr ∧
      SpecInt.inBounds retBufPtr.addr .Unsigned (Target.ptrSize T) = true⌝ ∗
    place_pts T env (cachePlace flagPtr) (.own (Qp.half 1)) (.Int f) (.Int cacheU8IntTy))

/-- Per-entry lock token held by the `STATIC_INIT_LOCK` owner for `e` at flag state `f ∈ {0, 1, 2}`:
- `f = 0`: `flag_e ↦_{1/2} 0 ∗ retBuf_e ↦_uninit_{1} e.retTy ∗ e.InitRes`
- `f = 1`: `flag_e ↦_{1/2} 1 ∗ ∃ v, global_ro_pts retBuf_e v ∗ val_valid v ∗ e.P v`
  (locally published under lock for intra-init re-entry, not yet `2`)
- `f = 2`: `flag_e ↦_{1/2} 2 ∗ ∃ v, global_ro_pts retBuf_e v ∗ val_valid v ∗ e.P v`
  (globally published). -/
def cacheEntryLockTok (T : Type) [Target T] {GF : BundledGFunctors} [BasicMemGS T GF]
    (env : GlobalEnv (BasicMem T)) (e : PromotedCacheEntry GF) (f : Int) : IProp GF :=
  iprop(∃ (flagPtr retBufPtr : ThinPointer (BasicProvenance Unit)),
    ⌜(f = 0 ∨ f = 1 ∨ f = 2) ∧
      env.global_ptrs.get e.flagName = some flagPtr ∧
      SpecInt.inBounds flagPtr.addr .Unsigned (Target.ptrSize T) = true ∧
      env.global_ptrs.get e.retBufName = some retBufPtr ∧
      SpecInt.inBounds retBufPtr.addr .Unsigned (Target.ptrSize T) = true⌝ ∗
    place_pts T env (cachePlace flagPtr) (.own (Qp.half 1)) (.Int f) (.Int cacheU8IntTy) ∗
    ( (⌜f = 0⌝ ∗ place_pts_uninit T env (cachePlace retBufPtr) (.own 1) e.retTy ∗ e.InitRes) ∨
      (⌜f = 1 ∨ f = 2⌝ ∗
        ∃ v, global_ro_pts T env e.retBufName (cachePlace retBufPtr) v e.retTy ∗
          val_valid T env v e.retTy ∗ e.P v) ))

/-- Linked global allocation witness (`ptr`, `AllocId`, `ptr.provenance = some (id, ())`,
positivity, alignment, bounds, `alloc_info`, and `alloc_alive`) for a global variable. -/
def cacheGlobalAllocRes (T : Type) [Target T] {GF : BundledGFunctors} [BasicMemGS T GF]
    (env : GlobalEnv (BasicMem T)) (gname : GlobalName) (sz : Size) (al : Align) : IProp GF :=
  iprop(∃ (ptr : ThinPointer (BasicProvenance Unit)) (id : AllocId),
    ⌜env.global_ptrs.get gname = some ptr ∧
      ptr.provenance = some (id, ()) ∧
      0 < ptr.addr ∧
      al.isAligned ptr.addr = true ∧
      SpecInt.inBounds (ptr.addr + sz.bytes) .Unsigned (Target.ptrSize T) = true ∧
      SpecInt.inBounds ptr.addr .Unsigned (Target.ptrSize T) = true⌝ ∗
    alloc_info (T := T) id .Global ptr.addr sz al ∗
    alloc_alive (T := T) id .Global sz (.own 1))

/-- Initial `global_init_res` bundle plus `e.InitRes` required to allocate entry `e` into
`staticInitLockInv`. -/
def cacheEntryInitBundle (T : Type) [Target T] {GF : BundledGFunctors} [BasicMemGS T GF]
    (env : GlobalEnv (BasicMem T)) (e : PromotedCacheEntry GF) : IProp GF :=
  iprop(∃ (sz : Size) (al : Align),
    ⌜e.retTy.layout? T = some (.Sized sz al)⌝ ∗
    global_init_res T env (e.flagName, { bytes := [some 0], relocations := [], align := Align.ONE }) ∗
    global_init_res T env
      (e.retBufName, { bytes := List.replicate sz.bytes.toNat none, relocations := [], align := al }) ∗
    e.InitRes)

/-- Unpacked initial bundle for entry `e` when the caller already unpacked
`global_init_res` for `e.retBufName` (for example via `global_init_res_uninit_place_pts`)
and retained `alloc_alive` of `e.retBufName` inside `e.InitRes`. -/
def cacheEntryUnpackedInitBundle (T : Type) [Target T] {GF : BundledGFunctors} [BasicMemGS T GF]
    (env : GlobalEnv (BasicMem T)) (e : PromotedCacheEntry GF) : IProp GF :=
  iprop(global_init_res T env (e.flagName, { bytes := [some 0], relocations := [], align := Align.ONE }) ∗
    (∃ (retBufPtr : ThinPointer (BasicProvenance Unit)),
      ⌜env.global_ptrs.get e.retBufName = some retBufPtr ∧
        SpecInt.inBounds retBufPtr.addr .Unsigned (Target.ptrSize T) = true⌝ ∗
      place_pts_uninit T env (cachePlace retBufPtr) (.own 1) e.retTy) ∗
    e.InitRes)

/-- Linked global allocation witnesses for `e.flagName` and `e.retBufName` returned by
`staticInitLockInv_alloc`. -/
def cacheEntryAllocRes (T : Type) [Target T] {GF : BundledGFunctors} [BasicMemGS T GF]
    (env : GlobalEnv (BasicMem T)) (e : PromotedCacheEntry GF) : IProp GF :=
  iprop(∃ (sz : Size) (al : Align),
    ⌜e.retTy.layout? T = some (.Sized sz al)⌝ ∗
    cacheGlobalAllocRes T env e.flagName ⟨1⟩ Align.ONE ∗
    cacheGlobalAllocRes T env e.retBufName sz al)

/-- Internal 2-mode body of `staticInitLockInv`:
1. Unlocked (`lock = 0` with `own 1`): holds `[∗list] e ∈ caches, cacheEntryUnlocked T env e`.
2. Locked (`lock = 1` with `1/2`): holds `[∗list] e ∈ caches, cacheEntryInvLocked T env e`. -/
def staticInitLockInvBody (T : Type) [Target T] {GF : BundledGFunctors} [BasicMemGS T GF]
    (env : GlobalEnv (BasicMem T)) (lockPtr : ThinPointer (BasicProvenance Unit))
    (caches : List (PromotedCacheEntry GF)) : IProp GF :=
  iprop(
    ( place_pts T env (cachePlace lockPtr) (.own 1) (.Int 0) (.Int cacheU8IntTy) ∗
      ([∗list] e ∈ caches, cacheEntryUnlocked T env e) ) ∨
    ( place_pts T env (cachePlace lockPtr) (.own (Qp.half 1)) (.Int 1) (.Int cacheU8IntTy) ∗
      ([∗list] e ∈ caches, cacheEntryInvLocked T env e) )
  )

/-- Persistent concurrent once-init invariant for the singleton `STATIC_INIT_LOCK` (`lockName`)
protecting all cache entries in `caches : List (PromotedCacheEntry GF)`. -/
def staticInitLockInv (T : Type) [Target T] {hlc : HasLC} {GF : BundledGFunctors}
    [BasicMemGS T GF] [InvGS_gen hlc GF]
    (N : Namespace) (env : GlobalEnv (BasicMem T))
    (lockName : GlobalName) (caches : List (PromotedCacheEntry GF)) : IProp GF :=
  iprop(∃ (lockPtr : ThinPointer (BasicProvenance Unit)),
    ⌜env.global_ptrs.get lockName = some lockPtr ∧
      SpecInt.inBounds lockPtr.addr .Unsigned (Target.ptrSize T) = true ∧
      ∀ e ∈ caches,
        (∃ flagPtr, env.global_ptrs.get e.flagName = some flagPtr ∧
          SpecInt.inBounds flagPtr.addr .Unsigned (Target.ptrSize T) = true) ∧
        (∃ retBufPtr, env.global_ptrs.get e.retBufName = some retBufPtr ∧
          SpecInt.inBounds retBufPtr.addr .Unsigned (Target.ptrSize T) = true)⌝ ∗
    inv N (staticInitLockInvBody T env lockPtr caches))

instance staticInitLockInv_persistent (T : Type) [Target T] {hlc : HasLC} {GF : BundledGFunctors}
    [BasicMemGS T GF] [InvGS_gen hlc GF] (N : Namespace) (env : GlobalEnv (BasicMem T))
    (lockName : GlobalName) (caches : List (PromotedCacheEntry GF)) :
    Persistent (PROP := IProp GF) (staticInitLockInv T N env lockName caches) := by
  unfold staticInitLockInv; infer_instance

section TokenAndBundleLemmas

/-- Extract the pure invariant `f = 0 ∨ f = 1 ∨ f = 2` from `cacheEntryLockTok T env e f`. -/
theorem cacheEntryLockTok_flag_cases {T : Type} [Target T] {GF : BundledGFunctors} [BasicMemGS T GF]
    (env : GlobalEnv (BasicMem T)) (e : PromotedCacheEntry GF) (f : Int) :
    cacheEntryLockTok T env e f ⊢@{IProp GF}
      ⌜f = 0 ∨ f = 1 ∨ f = 2⌝ ∗ cacheEntryLockTok T env e f := by
  unfold cacheEntryLockTok
  iintro ⟨%flagPtr, %retBufPtr, %hp, HF, Htail⟩
  isplitr; · ipureintro; exact hp.1
  iexists flagPtr, retBufPtr
  isplitr; · ipureintro; exact hp
  isplitl [HF]; · iexact HF
  iexact Htail

/-- Check out `retBuf_e ↦_uninit_{1} e.retTy ∗ e.InitRes` from `cacheEntryLockTok T env e 0`,
retaining `cacheEntryFlagHalfTok T env e 0` for the subsequent flag update. -/
theorem cacheEntryLockTok_0_checkout {T : Type} [Target T] {GF : BundledGFunctors} [BasicMemGS T GF]
    (env : GlobalEnv (BasicMem T)) (e : PromotedCacheEntry GF) :
    cacheEntryLockTok T env e 0 ⊢@{IProp GF}
      cacheEntryFlagHalfTok T env e 0 ∗
      (∃ retBufPtr,
        ⌜env.global_ptrs.get e.retBufName = some retBufPtr ∧
          SpecInt.inBounds retBufPtr.addr .Unsigned (Target.ptrSize T) = true⌝ ∗
        place_pts_uninit T env (cachePlace retBufPtr) (.own 1) e.retTy ∗
        e.InitRes) := by
  unfold cacheEntryLockTok cacheEntryFlagHalfTok
  iintro ⟨%flagPtr, %retBufPtr, %hp, HF, Htail⟩
  icases Htail with (⟨_, Hbuf, Hinit⟩ | ⟨%hbad, _⟩)
  · isplitl [HF]
    · iexists flagPtr, retBufPtr
      isplitr; · ipureintro; exact hp
      iexact HF
    · iexists retBufPtr
      isplitr; · ipureintro; exact ⟨hp.2.2.2.1, hp.2.2.2.2⟩
      isplitl [Hbuf]; · iexact Hbuf
      iexact Hinit
  · exfalso; omega

/-- Reassemble `cacheEntryLockTok T env e 0` from `cacheEntryFlagHalfTok T env e 0` and
uninitialized `retBuf_e` + `e.InitRes` (e.g., if an initializer path didn't consume it yet). -/
theorem cacheEntryLockTok_0_checkin {T : Type} [Target T] {GF : BundledGFunctors} [BasicMemGS T GF]
    (env : GlobalEnv (BasicMem T)) (e : PromotedCacheEntry GF) :
    cacheEntryFlagHalfTok T env e 0 ∗
      (∃ retBufPtr,
        ⌜env.global_ptrs.get e.retBufName = some retBufPtr ∧
          SpecInt.inBounds retBufPtr.addr .Unsigned (Target.ptrSize T) = true⌝ ∗
        place_pts_uninit T env (cachePlace retBufPtr) (.own 1) e.retTy ∗
        e.InitRes) ⊢@{IProp GF}
      cacheEntryLockTok T env e 0 := by
  unfold cacheEntryFlagHalfTok cacheEntryLockTok
  iintro ⟨⟨%flagPtr, %retBufPtr1, %hp, HF⟩, ⟨%retBufPtr2, %⟨hgetB2, _⟩, Hbuf, Hinit⟩⟩
  have hbp : retBufPtr2 = retBufPtr1 := Option.some.inj (hgetB2.symm.trans hp.2.2.2.1)
  subst retBufPtr2
  iexists flagPtr, retBufPtr1
  isplitr; · ipureintro; exact hp
  isplitl [HF]; · iexact HF
  ileft
  isplitr; · ipureintro; rfl
  isplitl [Hbuf]; · iexact Hbuf
  iexact Hinit

/-- Non-destructively extract the persistent witness (`global_ro_pts`, `val_valid`, `e.P v`) from
`cacheEntryLockTok T env e f` when `f = 1 ∨ f = 2`. -/
theorem cacheEntryLockTok_published_witness {T : Type} [Target T] {GF : BundledGFunctors} [BasicMemGS T GF]
    (env : GlobalEnv (BasicMem T)) (e : PromotedCacheEntry GF) (f : Int) (hf : f = 1 ∨ f = 2) :
    cacheEntryLockTok T env e f ⊢@{IProp GF}
      cacheEntryLockTok T env e f ∗
      (∃ retBufPtr v,
        ⌜env.global_ptrs.get e.retBufName = some retBufPtr ∧
          SpecInt.inBounds retBufPtr.addr .Unsigned (Target.ptrSize T) = true⌝ ∗
        global_ro_pts T env e.retBufName (cachePlace retBufPtr) v e.retTy ∗
        val_valid T env v e.retTy ∗
        e.P v) := by
  unfold cacheEntryLockTok
  iintro ⟨%flagPtr, %retBufPtr, %hp, HF, Htail⟩
  icases Htail with (⟨%hbad, _⟩ | ⟨_, %v, #Hro, #Hv, #HP⟩)
  · exfalso; omega
  · isplitl [HF]
    · iexists flagPtr, retBufPtr
      isplitr; · ipureintro; exact hp
      isplitl [HF]; · iexact HF
      iright; isplitr; · ipureintro; exact hf
      iexists v
      isplitr; · iexact Hro
      isplitr; · iexact Hv
      iexact HP
    · iexists retBufPtr, v
      isplitr; · ipureintro; exact ⟨hp.2.2.2.1, hp.2.2.2.2⟩
      isplitr; · iexact Hro
      isplitr; · iexact Hv
      iexact HP

/-- Reorder a bundle of per-entry lock resources across a `List.Perm`. -/
theorem cacheBundle_perm {GF : BundledGFunctors}
    (Φ : PromotedCacheEntry GF → IProp GF) {xs ys : List (PromotedCacheEntry GF)}
    (hperm : xs.Perm ys) :
    ([∗list] e ∈ xs, Φ e) ⊣⊢ ([∗list] e ∈ ys, Φ e) :=
  BigSepL.bigSepL_perm hperm

/-- Split or recombine a bundle of per-entry lock resources across `++`. -/
theorem cacheBundle_append_iff {GF : BundledGFunctors}
    (Φ : PromotedCacheEntry GF → IProp GF) (xs ys : List (PromotedCacheEntry GF)) :
    ([∗list] e ∈ xs ++ ys, Φ e) ⊣⊢ ([∗list] e ∈ xs, Φ e) ∗ ([∗list] e ∈ ys, Φ e) :=
  BigSepL.bigSepL_append

/-- Extract a single entry `e ∈ caches` from a bundle `[∗list] x ∈ caches, Φ x`, retaining
a wand to put an updated `Φ e` back. -/
theorem cacheBundle_extract_mem {GF : BundledGFunctors}
    (Φ : PromotedCacheEntry GF → IProp GF) {caches : List (PromotedCacheEntry GF)}
    {e : PromotedCacheEntry GF} (hmem : e ∈ caches) :
    ([∗list] x ∈ caches, Φ x) ⊢ Φ e ∗ (Φ e -∗ [∗list] x ∈ caches, Φ x) :=
  BigSepL.bigSepL_mem_acc hmem

end TokenAndBundleLemmas

section PrivateLaterAndModeHelpers

private theorem later_cacheEntryUninit {T : Type} [Target T] {GF : BundledGFunctors} [BasicMemGS T GF]
    (env : GlobalEnv (BasicMem T)) (e : PromotedCacheEntry GF) :
    ▷ cacheEntryUninit T env e ⊢@{IProp GF}
      ∃ (flagPtr retBufPtr : ThinPointer (BasicProvenance Unit)),
        ▷ ⌜env.global_ptrs.get e.flagName = some flagPtr ∧
          SpecInt.inBounds flagPtr.addr .Unsigned (Target.ptrSize T) = true ∧
          env.global_ptrs.get e.retBufName = some retBufPtr ∧
          SpecInt.inBounds retBufPtr.addr .Unsigned (Target.ptrSize T) = true⌝ ∗
        ▷ place_pts T env (cachePlace flagPtr) (.own 1) (.Int 0) (.Int cacheU8IntTy) ∗
        ▷ place_pts_uninit T env (cachePlace retBufPtr) (.own 1) e.retTy ∗
        ▷ e.InitRes := by
  letI : Inhabited (ThinPointer (BasicProvenance Unit)) := ⟨{ addr := 0, provenance := none }⟩
  unfold cacheEntryUninit
  iintro H
  icases later_exists.mpr $$ H with ⟨%flagPtr, H1⟩
  icases later_exists.mpr $$ H1 with ⟨%retBufPtr, H2⟩
  icases later_sep.mp $$ H2 with ⟨Hp, H3⟩
  icases later_sep.mp $$ H3 with ⟨HF, H4⟩
  icases later_sep.mp $$ H4 with ⟨HB, HI⟩
  iexists flagPtr, retBufPtr
  isplitl [Hp]; · iexact Hp
  isplitl [HF]; · iexact HF
  isplitl [HB]; · iexact HB
  iexact HI

private theorem later_cacheEntryPublished {T : Type} [Target T] {GF : BundledGFunctors} [BasicMemGS T GF]
    (env : GlobalEnv (BasicMem T)) (e : PromotedCacheEntry GF) :
    ▷ cacheEntryPublished T env e ⊢@{IProp GF}
      ∃ (f : Int) (flagPtr retBufPtr : ThinPointer (BasicProvenance Unit)),
        ▷ ⌜(f = 1 ∨ f = 2) ∧
          env.global_ptrs.get e.flagName = some flagPtr ∧
          SpecInt.inBounds flagPtr.addr .Unsigned (Target.ptrSize T) = true ∧
          env.global_ptrs.get e.retBufName = some retBufPtr ∧
          SpecInt.inBounds retBufPtr.addr .Unsigned (Target.ptrSize T) = true⌝ ∗
        ▷ place_pts T env (cachePlace flagPtr) (.own 1) (.Int f) (.Int cacheU8IntTy) ∗
        (∃ v, ▷ global_ro_pts T env e.retBufName (cachePlace retBufPtr) v e.retTy ∗
          ▷ val_valid T env v e.retTy ∗ ▷ e.P v) := by
  letI : Inhabited (ThinPointer (BasicProvenance Unit)) := ⟨{ addr := 0, provenance := none }⟩
  letI : Inhabited (Value (BasicProvenance Unit)) := ⟨unitValue⟩
  unfold cacheEntryPublished
  iintro H
  icases later_exists.mpr $$ H with ⟨%f, H0⟩
  icases later_exists.mpr $$ H0 with ⟨%flagPtr, H1⟩
  icases later_exists.mpr $$ H1 with ⟨%retBufPtr, H2⟩
  icases later_sep.mp $$ H2 with ⟨Hp, H3⟩
  icases later_sep.mp $$ H3 with ⟨HF, H4⟩
  icases later_exists.mpr $$ H4 with ⟨%v, H5⟩
  icases later_sep.mp $$ H5 with ⟨Hro, H6⟩
  icases later_sep.mp $$ H6 with ⟨Hv, HP⟩
  iexists f, flagPtr, retBufPtr
  isplitl [Hp]; · iexact Hp
  isplitl [HF]; · iexact HF
  iexists v
  isplitl [Hro]; · iexact Hro
  isplitl [Hv]; · iexact Hv
  iexact HP

private theorem later_cacheEntryInvLocked {T : Type} [Target T] {GF : BundledGFunctors} [BasicMemGS T GF]
    (env : GlobalEnv (BasicMem T)) (e : PromotedCacheEntry GF) :
    ▷ cacheEntryInvLocked T env e ⊢@{IProp GF}
      ∃ (f : Int) (flagPtr retBufPtr : ThinPointer (BasicProvenance Unit)),
        ▷ ⌜(f = 0 ∨ f = 1 ∨ f = 2) ∧
          env.global_ptrs.get e.flagName = some flagPtr ∧
          SpecInt.inBounds flagPtr.addr .Unsigned (Target.ptrSize T) = true ∧
          env.global_ptrs.get e.retBufName = some retBufPtr ∧
          SpecInt.inBounds retBufPtr.addr .Unsigned (Target.ptrSize T) = true⌝ ∗
        ▷ place_pts T env (cachePlace flagPtr) (.own (Qp.half 1)) (.Int f) (.Int cacheU8IntTy) ∗
        ▷ (⌜f = 2⌝ -∗
          ∃ v, global_ro_pts T env e.retBufName (cachePlace retBufPtr) v e.retTy ∗
            val_valid T env v e.retTy ∗ e.P v) := by
  letI : Inhabited (ThinPointer (BasicProvenance Unit)) := ⟨{ addr := 0, provenance := none }⟩
  unfold cacheEntryInvLocked
  iintro H
  icases later_exists.mpr $$ H with ⟨%f, H1⟩
  icases later_exists.mpr $$ H1 with ⟨%flagPtr, H2⟩
  icases later_exists.mpr $$ H2 with ⟨%retBufPtr, H3⟩
  icases later_sep.mp $$ H3 with ⟨Hp, H4⟩
  icases later_sep.mp $$ H4 with ⟨HF, Hw⟩
  iexists f, flagPtr, retBufPtr
  isplitl [Hp]; · iexact Hp
  isplitl [HF]; · iexact HF
  iexact Hw

private theorem later_cacheEntryInvLocked_pub_extract {T : Type} [Target T] {GF : BundledGFunctors}
    [BasicMemGS T GF] (env : GlobalEnv (BasicMem T)) (e : PromotedCacheEntry GF)
    (retBufPtr : ThinPointer (BasicProvenance Unit)) :
    ▷ (∃ v, global_ro_pts T env e.retBufName (cachePlace retBufPtr) v e.retTy ∗
        val_valid T env v e.retTy ∗ e.P v) ⊢@{IProp GF}
      ∃ v, ▷ global_ro_pts T env e.retBufName (cachePlace retBufPtr) v e.retTy ∗
        ▷ val_valid T env v e.retTy ∗ ▷ e.P v := by
  letI : Inhabited (Value (BasicProvenance Unit)) := ⟨unitValue⟩
  iintro H
  icases later_exists.mpr $$ H with ⟨%v, H1⟩
  icases later_sep.mp $$ H1 with ⟨Hro, H2⟩
  icases later_sep.mp $$ H2 with ⟨Hv, HP⟩
  iexists v
  isplitl [Hro]; · iexact Hro
  isplitl [Hv]; · iexact Hv
  iexact HP

private theorem later_staticInitLockInvBody {T : Type} [Target T] {GF : BundledGFunctors} [BasicMemGS T GF]
    (env : GlobalEnv (BasicMem T)) (lockPtr : ThinPointer (BasicProvenance Unit))
    (caches : List (PromotedCacheEntry GF)) :
    ▷ staticInitLockInvBody T env lockPtr caches ⊢@{IProp GF}
      ( ▷ place_pts T env (cachePlace lockPtr) (.own 1) (.Int 0) (.Int cacheU8IntTy) ∗
        ▷ ([∗list] e ∈ caches, cacheEntryUnlocked T env e) ) ∨
      ( ▷ place_pts T env (cachePlace lockPtr) (.own (Qp.half 1)) (.Int 1) (.Int cacheU8IntTy) ∗
        ▷ ([∗list] e ∈ caches, cacheEntryInvLocked T env e) ) := by
  unfold staticInitLockInvBody
  iintro H
  icases later_or.mp $$ H with (H0 | H1)
  · ileft
    icases later_sep.mp $$ H0 with ⟨HL, HC⟩
    isplitl [HL]; · iexact HL
    iexact HC
  · iright
    icases later_sep.mp $$ H1 with ⟨HL, HC⟩
    isplitl [HL]; · iexact HL
    iexact HC

private theorem close_cacheEntryInvLocked_2 {T : Type} [Target T] {GF : BundledGFunctors} [BasicMemGS T GF]
    (env : GlobalEnv (BasicMem T)) (e : PromotedCacheEntry GF)
    (flagPtr retBufPtr : ThinPointer (BasicProvenance Unit))
    (hgetF : env.global_ptrs.get e.flagName = some flagPtr)
    (hinbF : SpecInt.inBounds flagPtr.addr .Unsigned (Target.ptrSize T) = true)
    (hgetB : env.global_ptrs.get e.retBufName = some retBufPtr)
    (hinbB : SpecInt.inBounds retBufPtr.addr .Unsigned (Target.ptrSize T) = true)
    (v : Value (BasicProvenance Unit)) :
    place_pts T env (cachePlace flagPtr) (.own (Qp.half 1)) (.Int 2) (.Int cacheU8IntTy) ∗
      global_ro_pts T env e.retBufName (cachePlace retBufPtr) v e.retTy ∗
      val_valid T env v e.retTy ∗
      ▷ e.P v ⊢@{IProp GF}
      ▷ cacheEntryInvLocked T env e := by
  iintro ⟨HF, #Hro, #Hv, HP⟩
  have hw :
      e.P v ∗
      place_pts T env (cachePlace flagPtr) (.own (Qp.half 1)) (.Int 2) (.Int cacheU8IntTy) ∗
      global_ro_pts T env e.retBufName (cachePlace retBufPtr) v e.retTy ∗
      val_valid T env v e.retTy ⊢@{IProp GF}
      cacheEntryInvLocked T env e := by
    iintro ⟨#HP', HF', #Hro', #Hv'⟩
    unfold cacheEntryInvLocked
    iexists 2, flagPtr, retBufPtr
    isplitr; · ipureintro; exact ⟨Or.inr (Or.inr rfl), hgetF, hinbF, hgetB, hinbB⟩
    isplitl [HF']; · iexact HF'
    iintro _
    iexists v
    isplitr; · iexact Hro'
    isplitr; · iexact Hv'
    iexact HP'
  iapply (later_sep.2.trans (later_mono hw))
  isplitl [HP]; · iexact HP
  imodintro
  isplitl [HF]; · iexact HF
  isplitr; · iexact Hro
  iexact Hv

private theorem cacheEntryUnlocked_split_locked (T : Type) [Target T] {GF : BundledGFunctors}
    [BasicMemGS T GF] (env : GlobalEnv (BasicMem T)) (e : PromotedCacheEntry GF) :
    cacheEntryUnlocked T env e ⊢@{IProp GF}
      cacheEntryInvLocked T env e ∗
      (∃ f : Int, ⌜f = 0 ∨ f = 1 ∨ f = 2⌝ ∗ cacheEntryLockTok T env e f) := by
  unfold cacheEntryUnlocked
  iintro (H0 | Hpub)
  · unfold cacheEntryUninit
    icases H0 with ⟨%flagPtr, %retBufPtr, %⟨hgetF, hinbF, hgetB, hinbB⟩, HF, Hbuf, Hinit⟩
    icases place_pts_split_half_ci T env (cachePlace flagPtr) (.Int 0) (.Int cacheU8IntTy) $$ HF with ⟨HF_inv, HF_tok⟩
    isplitl [HF_inv]
    · unfold cacheEntryInvLocked
      iexists 0, flagPtr, retBufPtr
      isplitr; · ipureintro; exact ⟨Or.inl rfl, hgetF, hinbF, hgetB, hinbB⟩
      isplitl [HF_inv]; · iexact HF_inv
      iintro %hbad; cases hbad
    · iexists 0
      isplitr; · ipureintro; exact Or.inl rfl
      unfold cacheEntryLockTok
      iexists flagPtr, retBufPtr
      isplitr; · ipureintro; exact ⟨Or.inl rfl, hgetF, hinbF, hgetB, hinbB⟩
      isplitl [HF_tok]; · iexact HF_tok
      ileft
      isplitr; · ipureintro; rfl
      isplitl [Hbuf]; · iexact Hbuf
      iexact Hinit
  · unfold cacheEntryPublished
    icases Hpub with ⟨%f, %flagPtr, %retBufPtr, %⟨hf12, hgetF, hinbF, hgetB, hinbB⟩, HF, %v, #Hro, #Hv, #HP⟩
    icases place_pts_split_half_ci T env (cachePlace flagPtr) (.Int f) (.Int cacheU8IntTy) $$ HF with ⟨HF_inv, HF_tok⟩
    isplitl [HF_inv]
    · unfold cacheEntryInvLocked
      iexists f, flagPtr, retBufPtr
      isplitr; · ipureintro; exact ⟨Or.inr hf12, hgetF, hinbF, hgetB, hinbB⟩
      isplitl [HF_inv]; · iexact HF_inv
      iintro _
      iexists v
      isplitr; · iexact Hro
      isplitr; · iexact Hv
      iexact HP
    · iexists f
      isplitr; · ipureintro; exact Or.inr hf12
      unfold cacheEntryLockTok
      iexists flagPtr, retBufPtr
      isplitr; · ipureintro; exact ⟨Or.inr hf12, hgetF, hinbF, hgetB, hinbB⟩
      isplitl [HF_tok]; · iexact HF_tok
      iright
      isplitr; · ipureintro; exact hf12
      iexists v
      isplitr; · iexact Hro
      isplitr; · iexact Hv
      iexact HP

private theorem cacheEntryInvLocked_combine_unlocked (T : Type) [Target T] {GF : BundledGFunctors}
    [BasicMemGS T GF] (env : GlobalEnv (BasicMem T)) (e : PromotedCacheEntry GF) :
    cacheEntryInvLocked T env e ∗
      (∃ f : Int, ⌜f = 0 ∨ f = 1 ∨ f = 2⌝ ∗ cacheEntryLockTok T env e f) ⊢@{IProp GF}
      cacheEntryUnlocked T env e := by
  unfold cacheEntryInvLocked cacheEntryLockTok cacheEntryUnlocked
  iintro ⟨⟨%f1, %flagPtr1, %retBufPtr1, %⟨_, hgetF1, hinbF1, hgetB1, hinbB1⟩, HF1, _⟩,
    ⟨%f2, %hf2, %flagPtr2, %retBufPtr2, %⟨_, hgetF2, _, hgetB2, _⟩, HF2, Htail⟩⟩
  have hfp : flagPtr2 = flagPtr1 := Option.some.inj (hgetF2.symm.trans hgetF1)
  have hbp : retBufPtr2 = retBufPtr1 := Option.some.inj (hgetB2.symm.trans hgetB1)
  subst flagPtr2; subst retBufPtr2
  ihave ⟨HF_all, %hfeq⟩ := place_pts_combine_half_ci T env (cachePlace flagPtr1) (.Int f1) (.Int f2) (.Int cacheU8IntTy) $$ HF1 HF2
  have hfeq' : f1 = f2 := Value.Int.inj hfeq
  subst f1
  rcases hf2 with rfl | hf12
  · icases Htail with (⟨_, Hbuf, Hinit⟩ | ⟨%hbad, _⟩)
    · ileft
      unfold cacheEntryUninit
      iexists flagPtr1, retBufPtr1
      isplitr; · ipureintro; exact ⟨hgetF1, hinbF1, hgetB1, hinbB1⟩
      isplitl [HF_all]; · iexact HF_all
      isplitl [Hbuf]; · iexact Hbuf
      iexact Hinit
    · exfalso; omega
  · icases Htail with (⟨%hbad, _⟩ | ⟨_, %v, #Hro, #Hv, #HP⟩)
    · exfalso; omega
    · iright
      unfold cacheEntryPublished
      iexists f2, flagPtr1, retBufPtr1
      isplitr; · ipureintro; exact ⟨hf12, hgetF1, hinbF1, hgetB1, hinbB1⟩
      isplitl [HF_all]; · iexact HF_all
      iexists v
      isplitr; · iexact Hro
      isplitr; · iexact Hv
      iexact HP

private theorem later_bigSepL_extract {GF : BundledGFunctors}
    (Φ : PromotedCacheEntry GF → IProp GF) {caches : List (PromotedCacheEntry GF)}
    {e : PromotedCacheEntry GF} (hmem : e ∈ caches) :
    ▷ ([∗list] x ∈ caches, Φ x) ⊢@{IProp GF}
      ▷ Φ e ∗ (▷ Φ e -∗ ▷ ([∗list] x ∈ caches, Φ x)) := by
  refine BigSepL.bigSepL_later.1.trans <| (BigSepL.bigSepL_mem_acc hmem).trans ?_
  exact sep_mono_right (wand_mono .rfl BigSepL.bigSepL_later.2)

private theorem cacheEntryUnlocked_halfFlag_conflict {T : Type} [Target T]
    {hlc : HasLC} {GF : BundledGFunctors} [InvGS_gen hlc GF]
    [BasicMemGS T GF] (env : GlobalEnv (BasicMem T)) (e : PromotedCacheEntry GF)
    (flagPtr : ThinPointer (BasicProvenance Unit)) (f : Int)
    (hgetF : env.global_ptrs.get e.flagName = some flagPtr) (E : CoPset) :
    ▷ cacheEntryUnlocked T env e ∗
      place_pts T env (cachePlace flagPtr) (.own (Qp.half 1)) (.Int f) (.Int cacheU8IntTy) ⊢@{IProp GF}
      |={E}=> False := by
  iintro ⟨He0, HF_tok⟩
  ieval (unfold cacheEntryUnlocked) at He0
  icases later_or.mp $$ He0 with (He_uninit | He_pub)
  · icases later_cacheEntryUninit env e $$ He_uninit with ⟨%flagPtr', %retBufPtr', >%⟨hgetF', _⟩, >HF0, _⟩
    have hfp' : flagPtr' = flagPtr := Option.some.inj (hgetF'.symm.trans hgetF)
    subst flagPtr'
    ihave %habs := place_pts_u8_own_one_conflict_ci T env (cachePlace flagPtr) (.own (Qp.half 1))
      (.Int 0) (.Int f) $$ [HF0 HF_tok]
    · isplitl [HF0]; · iexact HF0
      iexact HF_tok
    cases habs
  · icases later_cacheEntryPublished env e $$ He_pub with ⟨%f', %flagPtr', %retBufPtr', >%⟨_, hgetF', _⟩, >HF_f, _⟩
    have hfp' : flagPtr' = flagPtr := Option.some.inj (hgetF'.symm.trans hgetF)
    subst flagPtr'
    ihave %habs := place_pts_u8_own_one_conflict_ci T env (cachePlace flagPtr) (.own (Qp.half 1))
      (.Int f') (.Int f) $$ [HF_f HF_tok]
    · isplitl [HF_f]; · iexact HF_f
      iexact HF_tok
    cases habs

end PrivateLaterAndModeHelpers

end StaticInitLockInvariant

/-! ## Section 3: Invariant Allocation (`staticInitLockInv_alloc`) -/

section StaticInitLockAlloc

private theorem global_init_res_zero_u8_place_pts_ci (T : Type) [Target T] {GF : BundledGFunctors}
    [BasicMemGS T GF] (env : GlobalEnv (BasicMem T)) (gname : GlobalName) :
    global_init_res T env (gname, { bytes := [some 0], relocations := [], align := Align.ONE }) ⊢@{IProp GF}
      ∃ (ptr : ThinPointer (BasicProvenance Unit)) (id : AllocId),
        ⌜env.global_ptrs.get gname = some ptr ∧
          ptr.provenance = some (id, ()) ∧
          0 < ptr.addr ∧
          Align.ONE.isAligned ptr.addr = true ∧
          SpecInt.inBounds (ptr.addr + (1 : Int)) .Unsigned (Target.ptrSize T) = true ∧
          SpecInt.inBounds ptr.addr .Unsigned (Target.ptrSize T) = true⌝ ∗
        alloc_info (T := T) id .Global ptr.addr ⟨1⟩ Align.ONE ∗
        alloc_alive (T := T) id .Global ⟨1⟩ (.own 1) ∗
        place_pts T env (cachePlace ptr) (.own 1) (.Int 0) (.Int cacheU8IntTy) := by
  unfold global_init_res
  iintro ⟨%ptr, %id, %bs, ⟨%hget, %hprov, %hpos, %hal, %hinb, %hinit⟩, #Hinfo, Halive, Hsl⟩
  have hinb' : SpecInt.inBounds (ptr.addr + (1 : Int)) .Unsigned (Target.ptrSize T) = true := hinb
  have hinb0 : SpecInt.inBounds ptr.addr .Unsigned (Target.ptrSize T) = true :=
    specInt_inBounds_unsigned_le_ci (Int.le_of_lt hpos) (by omega) hinb'
  have hbs : bs = [.Init 0 none] := by
    unfold initGlobalBytes at hinit
    change (forIn (m := PanicM) [] ([AbstractByte.Init 0 none] : List (AbstractByte (BasicProvenance Unit))) _ >>= _) = .ret bs at hinit
    cases hinit; rfl
  subst hbs
  iexists ptr, id
  isplitr; · ipureintro; exact ⟨hget, hprov, hpos, hal, hinb', hinb0⟩
  isplitr; · iexact Hinfo
  isplitl [Halive]; · iexact Halive
  unfold place_pts place_pts_raw val_valid
  iexists [.Init 0 none]
  isplitr; · ipureintro; exact decode_u8_zero_ci T
  isplitl [Hsl]
  · iexists id, .Global, ptr.addr, ⟨1⟩, Align.ONE, ⟨0⟩, Size.fromBytesConst 1, Align.ONE
    isplitr
    · ipureintro
      refine ⟨rfl, ?_, ?_, u8_layout?_ci T, u8_layout_ci T, align_one_isAligned_ci _, rfl⟩
      · simpa [ThinPointer.widen] using hprov
      · simp [ThinPointer.widen, Size.bytes]
    isplitr; · iexact Hinfo
    · iexact Hsl
  · ipureintro; exact u8_canRepresent_0_ci

/-- Unpack a `global_init_res` of an uninitialized global buffer (`List.replicate sz.bytes.toNat none`)
into its linked pointer, `AllocId`, `alloc_info`, `alloc_alive`, and `place_pts_uninit`.
Useful for lazy-static `live_fn_spec` callers that need exclusive `alloc_alive` of `e.retBufName`
inside `e.InitRes` before calling `staticInitLockInv_alloc_unpacked`. -/
theorem global_init_res_uninit_place_pts (T : Type) [Target T] {GF : BundledGFunctors}
    [BasicMemGS T GF] (env : GlobalEnv (BasicMem T)) (gname : GlobalName)
    (retTy : Ty) (sz : Size) (al : Align)
    (hlay : retTy.layout? T = some (.Sized sz al)) :
    global_init_res T env (gname, { bytes := List.replicate sz.bytes.toNat none, relocations := [], align := al }) ⊢@{IProp GF}
      ∃ (ptr : ThinPointer (BasicProvenance Unit)) (id : AllocId),
        ⌜env.global_ptrs.get gname = some ptr ∧
          ptr.provenance = some (id, ()) ∧
          0 < ptr.addr ∧
          al.isAligned ptr.addr = true ∧
          SpecInt.inBounds (ptr.addr + sz.bytes) .Unsigned (Target.ptrSize T) = true ∧
          SpecInt.inBounds ptr.addr .Unsigned (Target.ptrSize T) = true⌝ ∗
        alloc_info (T := T) id .Global ptr.addr sz al ∗
        alloc_alive (T := T) id .Global sz (.own 1) ∗
        place_pts_uninit T env (cachePlace ptr) (.own 1) retTy := by
  unfold global_init_res
  iintro ⟨%ptr, %id, %bs, ⟨%hget, %hprov, %hpos, %hal, %hinb, %hinit⟩, #Hinfo, Halive, Hsl⟩
  have hsz_g : (⟨(List.replicate sz.bytes.toNat (none : Option UInt8)).length⟩ : Size) = sz := by
    cases sz with | mk r => simp [Size.bytes]
  have hlen_sz : (↑(List.replicate sz.bytes.toNat (none : Option UInt8)).length : Int) = sz.bytes := by
    cases sz with | mk r => simp [Size.bytes]
  have hinb_raw : SpecInt.inBounds (ptr.addr + ↑(List.replicate sz.bytes.toNat (none : Option UInt8)).length)
      .Unsigned (Target.ptrSize T) = true := hinb
  have hinb' : SpecInt.inBounds (ptr.addr + sz.bytes) .Unsigned (Target.ptrSize T) = true := by
    rw [hlen_sz] at hinb_raw; exact hinb_raw
  have hinb0 : SpecInt.inBounds ptr.addr .Unsigned (Target.ptrSize T) = true :=
    specInt_inBounds_unsigned_le_ci (Int.le_of_lt hpos) (by omega) hinb'
  have hbs : bs = List.replicate sz.bytes.toNat .Uninit := by
    unfold initGlobalBytes at hinit
    change (forIn (m := PanicM) [] ((List.replicate sz.bytes.toNat (none : Option UInt8)).map _) _ >>= _) = .ret bs at hinit
    cases hinit; simp [List.map_replicate]
  have hbs_len : bs.length = sz.bytesNat := by rw [hbs]; simp [Size.bytesNat, Size.bytes]
  have hlay_ret := Ty.layout_eq_ret_of_layout? T retTy (.Sized sz al) hlay
  iexists ptr, id
  isplitr; · ipureintro; exact ⟨hget, hprov, hpos, hal, hinb', hinb0⟩
  isplitr; · rw [hsz_g]; iexact Hinfo
  isplitl [Halive]; · rw [hsz_g]; iexact Halive
  unfold place_pts_uninit place_pts_raw
  iexists bs
  iexists id, .Global, ptr.addr, sz, al, ⟨0⟩, sz, al
  isplitr
  · ipureintro
    refine ⟨rfl, ?_, ?_, hlay, hlay_ret, hal, hbs_len⟩
    · simpa [ThinPointer.widen] using hprov
    · simp [ThinPointer.widen, Size.bytes]
  isplitr; · rw [hsz_g]; iexact Hinfo
  · iexact Hsl

private theorem cacheEntryUnpackedInitBundle_unpack {T : Type} [Target T] {GF : BundledGFunctors}
    [BasicMemGS T GF] (env : GlobalEnv (BasicMem T)) (e : PromotedCacheEntry GF) :
    cacheEntryUnpackedInitBundle T env e ⊢@{IProp GF}
      ⌜(∃ flagPtr, env.global_ptrs.get e.flagName = some flagPtr ∧
          SpecInt.inBounds flagPtr.addr .Unsigned (Target.ptrSize T) = true) ∧
        (∃ retBufPtr, env.global_ptrs.get e.retBufName = some retBufPtr ∧
          SpecInt.inBounds retBufPtr.addr .Unsigned (Target.ptrSize T) = true)⌝ ∗
      cacheEntryUnlocked T env e ∗
      cacheGlobalAllocRes T env e.flagName ⟨1⟩ Align.ONE := by
  unfold cacheEntryUnpackedInitBundle
  iintro ⟨Hflag, ⟨%retBufPtr, %⟨hgetB, hinbB0⟩, HptsB⟩, Hinit⟩
  icases global_init_res_zero_u8_place_pts_ci T env e.flagName $$ Hflag with
    ⟨%flagPtr, %flagId, %⟨hgetF, hprovF, hposF, halF, hinbF1, hinbF0⟩, #HinfoF, HaliveF, HptsF⟩
  isplitr
  · ipureintro; exact ⟨⟨flagPtr, hgetF, hinbF0⟩, ⟨retBufPtr, hgetB, hinbB0⟩⟩
  isplitl [HptsF HptsB Hinit]
  · unfold cacheEntryUnlocked cacheEntryUninit
    ileft
    iexists flagPtr, retBufPtr
    isplitr; · ipureintro; exact ⟨hgetF, hinbF0, hgetB, hinbB0⟩
    isplitl [HptsF]; · iexact HptsF
    isplitl [HptsB]; · iexact HptsB
    iexact Hinit
  · unfold cacheGlobalAllocRes
    iexists flagPtr, flagId
    isplitr; · ipureintro; exact ⟨hgetF, hprovF, hposF, halF, hinbF1, hinbF0⟩
    isplitr; · iexact HinfoF
    iexact HaliveF

/-- Unpack `e.retBufName`'s `global_init_res` out of `cacheEntryInitBundle`, yielding
`cacheEntryUnpackedInitBundle` plus the `retBuf` `cacheGlobalAllocRes` witness. -/
theorem cacheEntryInitBundle_to_unpacked {T : Type} [Target T] {GF : BundledGFunctors}
    [BasicMemGS T GF] (env : GlobalEnv (BasicMem T)) (e : PromotedCacheEntry GF) :
    cacheEntryInitBundle T env e ⊢@{IProp GF}
      cacheEntryUnpackedInitBundle T env e ∗
      (∃ (sz : Size) (al : Align),
        ⌜e.retTy.layout? T = some (.Sized sz al)⌝ ∗
        cacheGlobalAllocRes T env e.retBufName sz al) := by
  unfold cacheEntryInitBundle
  iintro ⟨%sz, %al, %hlay, Hflag, Hbuf, Hinit⟩
  icases global_init_res_uninit_place_pts T env e.retBufName e.retTy sz al hlay $$ Hbuf with
    ⟨%retBufPtr, %retBufId, %⟨hgetB, hprovB, hposB, halB, hinbB1, hinbB0⟩, #HinfoB, HaliveB, HptsB⟩
  isplitl [Hflag HptsB Hinit]
  · unfold cacheEntryUnpackedInitBundle
    isplitl [Hflag]; · iexact Hflag
    isplitl [HptsB]
    · iexists retBufPtr
      isplitr; · ipureintro; exact ⟨hgetB, hinbB0⟩
      iexact HptsB
    · iexact Hinit
  · iexists sz, al
    isplitr; · ipureintro; exact hlay
    unfold cacheGlobalAllocRes
    iexists retBufPtr, retBufId
    isplitr; · ipureintro; exact ⟨hgetB, hprovB, hposB, halB, hinbB1, hinbB0⟩
    isplitr; · iexact HinfoB
    iexact HaliveB

/-- Allocate `staticInitLockInv T N env lockName caches` at mask `E` when `retBuf`
`global_init_res`s have already been unpacked (e.g., via `global_init_res_uninit_place_pts` so
lazy-static `e.InitRes` can retain `alloc_alive` of `e.retBufName`). -/
theorem staticInitLockInv_alloc_unpacked {T : Type} [Target T] {hlc : HasLC} {GF : BundledGFunctors}
    [InvGS_gen hlc GF] [BasicMemGS T GF]
    (N : Namespace) (E : CoPset) (env : GlobalEnv (BasicMem T))
    (lockName : GlobalName) (caches : List (PromotedCacheEntry GF)) :
    global_init_res T env (lockName, { bytes := [some 0], relocations := [], align := Align.ONE }) ∗
      ([∗list] e ∈ caches, cacheEntryUnpackedInitBundle T env e)
      ⊢ |={E}=>
        staticInitLockInv T N env lockName caches ∗
        cacheGlobalAllocRes T env lockName ⟨1⟩ Align.ONE ∗
        ([∗list] e ∈ caches, cacheGlobalAllocRes T env e.flagName ⟨1⟩ Align.ONE) := by
  iintro ⟨Hlock, Hbundles⟩
  icases global_init_res_zero_u8_place_pts_ci T env lockName $$ Hlock with
    ⟨%lockPtr, %lockId, %⟨hgetL, hprovL, hposL, halL, hinbL1, hinbL0⟩, #HinfoL, HaliveL, HptsL⟩
  have hsplit :
      ([∗list] e ∈ caches, cacheEntryUnpackedInitBundle T env e) ⊢@{IProp GF}
        ⌜∀ e ∈ caches,
          (∃ flagPtr, env.global_ptrs.get e.flagName = some flagPtr ∧
            SpecInt.inBounds flagPtr.addr .Unsigned (Target.ptrSize T) = true) ∧
          (∃ retBufPtr, env.global_ptrs.get e.retBufName = some retBufPtr ∧
            SpecInt.inBounds retBufPtr.addr .Unsigned (Target.ptrSize T) = true)⌝ ∗
        ([∗list] e ∈ caches, cacheEntryUnlocked T env e) ∗
        ([∗list] e ∈ caches, cacheGlobalAllocRes T env e.flagName ⟨1⟩ Align.ONE) := by
    refine (BigSepL.bigSepL_mono (fun _ => cacheEntryUnpackedInitBundle_unpack env _)).trans ?_
    refine BigSepL.bigSepL_sep_eqv.1.trans ?_
    refine sep_mono BigSepL.bigSepL_pure_intro BigSepL.bigSepL_sep_eqv.1 |>.trans ?_
    refine sep_mono_left (pure_mono fun h e he => ?_)
    obtain ⟨k, hk, hgetk⟩ := List.mem_iff_getElem.mp he
    exact h k e (List.getElem?_eq_some_iff.mpr ⟨hk, hgetk⟩)
  icases hsplit $$ Hbundles with ⟨%hentriesPtr, Hunlocked, HallocF⟩
  imod (inv_alloc N E (staticInitLockInvBody T env lockPtr caches))
    $$ [HptsL Hunlocked] with #Hinv
  · imodintro
    unfold staticInitLockInvBody
    ileft
    isplitl [HptsL]; · iexact HptsL
    iexact Hunlocked
  imodintro
  isplitr [HaliveL HallocF]
  · unfold staticInitLockInv
    iexists lockPtr
    isplitr; · ipureintro; exact ⟨hgetL, hinbL0, hentriesPtr⟩
    iexact Hinv
  isplitl [HaliveL]
  · unfold cacheGlobalAllocRes
    iexists lockPtr, lockId
    isplitr; · ipureintro; exact ⟨hgetL, hprovL, hposL, halL, hinbL1, hinbL0⟩
    isplitr; · iexact HinfoL
    iexact HaliveL
  · iexact HallocF

/-- Allocate `staticInitLockInv T N env lockName caches` at mask `E` from the initial
`global_init_res` of `lockName` (`[some 0]`) and `[∗list] e ∈ caches, cacheEntryInitBundle T env e`,
returning linked `cacheGlobalAllocRes` witnesses (`ptr`, `AllocId`, `ptr.provenance`, `alloc_info`,
`alloc_alive`, and bounds) for `lockName` and every entry `e ∈ caches`. -/
theorem staticInitLockInv_alloc {T : Type} [Target T] {hlc : HasLC} {GF : BundledGFunctors}
    [InvGS_gen hlc GF] [BasicMemGS T GF]
    (N : Namespace) (E : CoPset) (env : GlobalEnv (BasicMem T))
    (lockName : GlobalName) (caches : List (PromotedCacheEntry GF)) :
    global_init_res T env (lockName, { bytes := [some 0], relocations := [], align := Align.ONE }) ∗
      ([∗list] e ∈ caches, cacheEntryInitBundle T env e)
      ⊢ |={E}=>
        staticInitLockInv T N env lockName caches ∗
        cacheGlobalAllocRes T env lockName ⟨1⟩ Align.ONE ∗
        ([∗list] e ∈ caches, cacheEntryAllocRes T env e) := by
  iintro ⟨Hlock, Hbundles⟩
  have hsplit :
      ([∗list] e ∈ caches, cacheEntryInitBundle T env e) ⊢@{IProp GF}
        ([∗list] e ∈ caches, cacheEntryUnpackedInitBundle T env e) ∗
        ([∗list] e ∈ caches,
          ∃ (sz : Size) (al : Align),
            ⌜e.retTy.layout? T = some (.Sized sz al)⌝ ∗
            cacheGlobalAllocRes T env e.retBufName sz al) :=
    (BigSepL.bigSepL_mono (fun _ => cacheEntryInitBundle_to_unpacked env _)).trans
      BigSepL.bigSepL_sep_eqv.1
  icases hsplit $$ Hbundles with ⟨Hunpacked, HallocB⟩
  imod staticInitLockInv_alloc_unpacked N E env lockName caches $$ [Hlock Hunpacked]
    with ⟨#Hinv, HalL, HallocF⟩
  · isplitl [Hlock]; · iexact Hlock
    iexact Hunpacked
  imodintro
  isplitr; · iexact Hinv
  isplitl [HalL]; · iexact HalL
  have hcomb :
      ([∗list] e ∈ caches, cacheGlobalAllocRes T env e.flagName ⟨1⟩ Align.ONE) ∗
        ([∗list] e ∈ caches,
          ∃ (sz : Size) (al : Align),
            ⌜e.retTy.layout? T = some (.Sized sz al)⌝ ∗
            cacheGlobalAllocRes T env e.retBufName sz al) ⊢@{IProp GF}
        ([∗list] e ∈ caches, cacheEntryAllocRes T env e) := by
    refine BigSepL.bigSepL_sep_eqv.2.trans (BigSepL.bigSepL_mono fun _ => ?_)
    iintro ⟨HalF, %sz, %al, %hlay, HalB⟩
    unfold cacheEntryAllocRes
    iexists sz, al
    isplitr; · ipureintro; exact hlay
    isplitl [HalF]; · iexact HalF
    iexact HalB
  iapply hcomb
  isplitl [HallocF]; · iexact HallocF
  iexact HallocB

end StaticInitLockAlloc

/-! ## Section 4: Multi-Cache Atomic Transition WP Rules -/

section StaticInitLockAtomicWP

/-- Lock-free fast-path `AtomicLoad` on `e.flagName` for any `e ∈ caches`.
Returns `f ∈ {0, 1, 2}`, and if `f = 2` yields persistent `global_ro_pts` + `val_valid` + `▷ e.P v`. -/
theorem staticInitLock_atomicLoad_flag_unlocked {T : Type} [Target T]
    {hlc : HasLC} {GF : BundledGFunctors}
    [InvGS_gen hlc GF] [BasicMemGS T GF] [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF]
    (SpawnOblig : ThreadId → Thread (BasicMem T) → IProp GF)
    (TermPost : TerminationInfo → IProp GF) (tid : ThreadId)
    (self : Thread (BasicMem T)) (env : GlobalEnv (BasicMem T))
    (N : Namespace) (lockName : GlobalName) (caches : List (PromotedCacheEntry GF))
    (e : PromotedCacheEntry GF) (flagPtr : ThinPointer (BasicProvenance Unit))
    (hmem : e ∈ caches)
    (hmax1 : ¬ (Size.fromBytesConst 1 > Target.maxAtomicSize T))
    (hgetF : env.global_ptrs.get e.flagName = some flagPtr) :
    staticInitLockInv T N env lockName caches ⊢
      WPi (embedLangStep tid
        (self.evalIntrinsicLang env .AtomicLoad
          [(.Ptr (flagPtr.widen none), cacheRawPtrTy)] (.Int cacheU8IntTy)).run) @>
        langH T SpawnOblig TermPost; ⊤
        {{ res, ∃ f : Int,
          ⌜res = (.Int f, self) ∧ (f = 0 ∨ f = 1 ∨ f = 2)⌝ ∗
          (⌜f = 2⌝ -∗
            ∃ retBufPtr v,
              ⌜env.global_ptrs.get e.retBufName = some retBufPtr ∧
                SpecInt.inBounds retBufPtr.addr .Unsigned (Target.ptrSize T) = true⌝ ∗
              global_ro_pts T env e.retBufName (cachePlace retBufPtr) v e.retTy ∗
              val_valid T env v e.retTy ∗
              ▷ e.P v) }} := by
  unfold staticInitLockInv
  iintro ⟨%lockPtr, %⟨_, _, _⟩, #Hinv⟩
  iapply (iwp_evalIntrinsic_atomicLoad_place SpawnOblig TermPost tid self env
    flagPtr cacheRawPtrTy cacheU8IntTy (Size.fromBytesConst 1) Align.ONE Align.ONE
    (u8_layout_ci T) align_fromBytes_one_ci hmax1 (align_one_isAligned_ci _))
  iexists (⊤ \ ↑N)
  imod (inv_acc (E := ⊤) (N := N) (inv_coPset_sub_top_ci N)) $$ Hinv with ⟨Hbody_later, Hclose⟩
  ihave Hbody := later_staticInitLockInvBody env lockPtr caches $$ Hbody_later
  icases Hbody with (⟨HL0, Hlist0⟩ | ⟨HL1, Hlist1⟩)
  · icases later_bigSepL_extract (cacheEntryUnlocked T env) hmem $$ Hlist0 with ⟨He0, Hrest0⟩
    ieval (unfold cacheEntryUnlocked) at He0
    icases later_or.mp $$ He0 with (He_uninit | He_pub)
    · icases later_cacheEntryUninit env e $$ He_uninit with
        ⟨%flagPtr', %retBufPtr, >%⟨hgetF', hinbF', hgetB', hinbB'⟩, >HF0, HB0, HI0⟩
      have hfp : flagPtr' = flagPtr := Option.some.inj (hgetF'.symm.trans hgetF)
      subst flagPtr'
      imodintro
      iexists (.own 1), 0
      isplitl [HF0]; · iexact HF0
      iintro HF0'
      imod Hclose $$ [HL0 HF0' HB0 HI0 Hrest0]
      · unfold staticInitLockInvBody
        iapply later_or.mpr; ileft
        iapply later_sep.mpr
        isplitl [HL0]; · iexact HL0
        iapply Hrest0
        imodintro
        unfold cacheEntryUnlocked cacheEntryUninit
        ileft
        iexists flagPtr, retBufPtr
        isplitr; · ipureintro; exact ⟨hgetF', hinbF', hgetB', hinbB'⟩
        isplitl [HF0']; · iexact HF0'
        isplitl [HB0]; · iexact HB0
        iexact HI0
      imodintro
      iexists 0
      isplitr; · ipureintro; exact ⟨rfl, Or.inl rfl⟩
      iintro %hbad; cases hbad
    · icases later_cacheEntryPublished env e $$ He_pub with
        ⟨%f, %flagPtr', %retBufPtr, >%⟨hf12, hgetF', hinbF', hgetB', hinbB'⟩, >HF_f, %v, >#Hro, >#Hv, #HP⟩
      have hfp : flagPtr' = flagPtr := Option.some.inj (hgetF'.symm.trans hgetF)
      subst flagPtr'
      imodintro
      iexists (.own 1), f
      isplitl [HF_f]; · iexact HF_f
      iintro HF_f'
      imod Hclose $$ [HL0 HF_f' Hrest0]
      · unfold staticInitLockInvBody
        iapply later_or.mpr; ileft
        iapply later_sep.mpr
        isplitl [HL0]; · iexact HL0
        iapply Hrest0
        imodintro
        unfold cacheEntryUnlocked cacheEntryPublished
        iright
        iexists f, flagPtr, retBufPtr
        isplitr; · ipureintro; exact ⟨hf12, hgetF', hinbF', hgetB', hinbB'⟩
        isplitl [HF_f']; · iexact HF_f'
        iexists v
        isplitr; · iexact Hro
        isplitr; · iexact Hv
        iexact HP
      imodintro
      iexists f
      isplitr; · ipureintro; exact ⟨rfl, Or.inr hf12⟩
      iintro _
      iexists retBufPtr, v
      isplitr; · ipureintro; exact ⟨hgetB', hinbB'⟩
      isplitr; · iexact Hro
      isplitr; · iexact Hv
      iexact HP
  · icases later_bigSepL_extract (cacheEntryInvLocked T env) hmem $$ Hlist1 with ⟨He1, Hrest1⟩
    icases later_cacheEntryInvLocked env e $$ He1 with
      ⟨%f, %flagPtr', %retBufPtr, >%⟨hf_cases, hgetF', hinbF', hgetB', hinbB'⟩, >HF1, Hw⟩
    have hfp : flagPtr' = flagPtr := Option.some.inj (hgetF'.symm.trans hgetF)
    subst flagPtr'
    by_cases hf2 : f = 2
    · subst hf2
      have hw_spec : ▷ (⌜(2 : Int) = 2⌝ -∗
          ∃ v, global_ro_pts T env e.retBufName (cachePlace retBufPtr) v e.retTy ∗
            val_valid T env v e.retTy ∗ e.P v) ⊢@{IProp GF}
          ▷ (∃ v, global_ro_pts T env e.retBufName (cachePlace retBufPtr) v e.retTy ∗
            val_valid T env v e.retTy ∗ e.P v) := by
        iintro Hw'
        iapply later_wand $$ Hw'
        imodintro; ipureintro; rfl
      icases (hw_spec.trans (later_cacheEntryInvLocked_pub_extract env e retBufPtr)) $$ Hw with
        ⟨%v, >#Hro, >#Hv, #HP⟩
      imodintro
      iexists (.own (Qp.half 1)), 2
      isplitl [HF1]; · iexact HF1
      iintro HF1'
      imod Hclose $$ [HL1 HF1' Hrest1]
      · unfold staticInitLockInvBody
        iapply later_or.mpr; iright
        iapply later_sep.mpr
        isplitl [HL1]; · iexact HL1
        iapply Hrest1
        iapply close_cacheEntryInvLocked_2 env e flagPtr retBufPtr hgetF' hinbF' hgetB' hinbB' v
        isplitl [HF1']; · iexact HF1'
        isplitr; · iexact Hro
        isplitr; · iexact Hv
        iexact HP
      imodintro
      iexists 2
      isplitr; · ipureintro; exact ⟨rfl, Or.inr (Or.inr rfl)⟩
      iintro _
      iexists retBufPtr, v
      isplitr; · ipureintro; exact ⟨hgetB', hinbB'⟩
      isplitr; · iexact Hro
      isplitr; · iexact Hv
      iexact HP
    · imodintro
      iexists (.own (Qp.half 1)), f
      isplitl [HF1]; · iexact HF1
      iintro HF1'
      imod Hclose $$ [HL1 HF1' Hw Hrest1]
      · unfold staticInitLockInvBody
        iapply later_or.mpr; iright
        iapply later_sep.mpr
        isplitl [HL1]; · iexact HL1
        iapply Hrest1
        imodintro
        unfold cacheEntryInvLocked
        iexists f, flagPtr, retBufPtr
        isplitr; · ipureintro; exact ⟨hf_cases, hgetF', hinbF', hgetB', hinbB'⟩
        isplitl [HF1']; · iexact HF1'
        iexact Hw
      imodintro
      iexists f
      isplitr; · ipureintro; exact ⟨rfl, hf_cases⟩
      iintro %hbad; exact False.elim (hf2 hbad)

/-- Attempt to acquire the singleton `STATIC_INIT_LOCK` via `AtomicCompareExchange` (`0 → 1`).
On success (`oldVal = 0`), returns `staticInitLockTok T env lockName` and the bundle of per-entry
lock tokens `▷ ([∗list] e ∈ caches, ∃ f, ⌜f = 0 ∨ f = 1 ∨ f = 2⌝ ∗ cacheEntryLockTok T env e f)`. -/
theorem staticInitLock_tryAcquire {T : Type} [Target T]
    {hlc : HasLC} {GF : BundledGFunctors}
    [InvGS_gen hlc GF] [BasicMemGS T GF] [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF]
    (SpawnOblig : ThreadId → Thread (BasicMem T) → IProp GF)
    (TermPost : TerminationInfo → IProp GF) (tid : ThreadId)
    (self : Thread (BasicMem T)) (env : GlobalEnv (BasicMem T))
    (N : Namespace) (lockName : GlobalName) (caches : List (PromotedCacheEntry GF))
    (lockPtr : ThinPointer (BasicProvenance Unit))
    (hmax1 : ¬ (Size.fromBytesConst 1 > Target.maxAtomicSize T))
    (hgetL : env.global_ptrs.get lockName = some lockPtr) :
    staticInitLockInv T N env lockName caches ⊢
      WPi (embedLangStep tid
        (self.evalIntrinsicLang env .AtomicCompareExchange
          [(.Ptr (lockPtr.widen none), cacheRawPtrTy),
           (.Int 0, .Int cacheU8IntTy),
           (.Int 1, .Int cacheU8IntTy)] (.Int cacheU8IntTy)).run) @>
        langH T SpawnOblig TermPost; ⊤
        {{ res, ∃ oldVal : Int,
          ⌜res = (.Int oldVal, self) ∧ (oldVal = 0 ∨ oldVal = 1)⌝ ∗
          (⌜oldVal = 0⌝ -∗
            staticInitLockTok T env lockName ∗
            ▷ ([∗list] e ∈ caches, ∃ f : Int, ⌜f = 0 ∨ f = 1 ∨ f = 2⌝ ∗ cacheEntryLockTok T env e f)) }} := by
  unfold staticInitLockInv
  iintro ⟨%lockPtr', %⟨hgetL', hinbL', _⟩, #Hinv⟩
  have hlp : lockPtr' = lockPtr := Option.some.inj (hgetL'.symm.trans hgetL)
  subst lockPtr'
  iapply (iwp_evalIntrinsic_atomicCompareExchange_place SpawnOblig TermPost tid self env
    lockPtr cacheRawPtrTy cacheU8IntTy 0 1 (Size.fromBytesConst 1) Align.ONE Align.ONE
    (u8_layout_ci T) align_fromBytes_one_ci hmax1 (align_one_isAligned_ci _) u8_canRepresent_1_ci)
  iexists (⊤ \ ↑N)
  imod (inv_acc (E := ⊤) (N := N) (inv_coPset_sub_top_ci N)) $$ Hinv with ⟨Hbody_later, Hclose⟩
  ihave Hbody := later_staticInitLockInvBody env lockPtr caches $$ Hbody_later
  icases Hbody with (⟨>HL0, Hlist0⟩ | ⟨>HL1, Hlist1⟩)
  · imodintro
    iexists (.own 1), 0
    isplitr; · ipureintro; intro _; rfl
    isplitl [HL0]; · iexact HL0
    iintro HL0'
    icases (show place_pts T env (cachePlace lockPtr) (.own 1)
          (.Int (if (0 : Int) = 0 then 1 else 0)) (.Int cacheU8IntTy) ⊢@{IProp GF}
        place_pts T env (cachePlace lockPtr) (.own 1) (.Int 1) (.Int cacheU8IntTy) from by
        simp only [↓reduceIte]; exact .rfl) $$ HL0' with HL0'
    icases place_pts_split_half_ci T env (cachePlace lockPtr) (.Int 1) (.Int cacheU8IntTy) $$ HL0' with
      ⟨HL_inv, HL_tok⟩
    have hsplit_later :
        ▷ ([∗list] e ∈ caches, cacheEntryUnlocked T env e) ⊢@{IProp GF}
          ▷ ([∗list] e ∈ caches, cacheEntryInvLocked T env e) ∗
          ▷ ([∗list] e ∈ caches, ∃ f : Int, ⌜f = 0 ∨ f = 1 ∨ f = 2⌝ ∗ cacheEntryLockTok T env e f) := by
      refine (later_mono ((BigSepL.bigSepL_mono (fun _ => cacheEntryUnlocked_split_locked T env _)).trans
        BigSepL.bigSepL_sep_eqv.1)).trans later_sep.1
    icases hsplit_later $$ Hlist0 with ⟨Hlist_inv, Hlist_tok⟩
    imod Hclose $$ [HL_inv Hlist_inv]
    · imodintro
      unfold staticInitLockInvBody
      iright
      isplitl [HL_inv]; · iexact HL_inv
      iexact Hlist_inv
    imodintro
    iexists 0
    isplitr; · ipureintro; exact ⟨rfl, Or.inl rfl⟩
    iintro _
    isplitl [HL_tok]
    · unfold staticInitLockTok
      iexists lockPtr
      isplitr; · ipureintro; exact ⟨hgetL', hinbL'⟩
      iexact HL_tok
    · iexact Hlist_tok
  · imodintro
    iexists (.own (Qp.half 1)), 1
    isplitr; · ipureintro; intro h; cases h
    isplitl [HL1]; · iexact HL1
    iintro HL1'
    icases (show place_pts T env (cachePlace lockPtr) (.own (Qp.half 1))
          (.Int (if (0 : Int) = 1 then 1 else 1)) (.Int cacheU8IntTy) ⊢@{IProp GF}
        place_pts T env (cachePlace lockPtr) (.own (Qp.half 1)) (.Int 1) (.Int cacheU8IntTy) from by
        simp only [ite_self]; exact .rfl) $$ HL1' with HL1'
    imod Hclose $$ [HL1' Hlist1]
    · imodintro
      unfold staticInitLockInvBody
      iright
      isplitl [HL1']; · iexact HL1'
      iexact Hlist1
    imodintro
    iexists 1
    isplitr; · ipureintro; exact ⟨rfl, Or.inr rfl⟩
    iintro %h; cases h

/-- Locked `AtomicLoad` on `e.flagName` given `cacheEntryLockTok T env e f` for `f ∈ {0, 1, 2}`
(including `f = 1` for intra-init re-entrancy!). Returns exact `f`. -/
theorem staticInitLock_atomicLoad_flag_locked {T : Type} [Target T]
    {hlc : HasLC} {GF : BundledGFunctors}
    [InvGS_gen hlc GF] [BasicMemGS T GF] [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF]
    (SpawnOblig : ThreadId → Thread (BasicMem T) → IProp GF)
    (TermPost : TerminationInfo → IProp GF) (tid : ThreadId)
    (self : Thread (BasicMem T)) (env : GlobalEnv (BasicMem T))
    (N : Namespace) (lockName : GlobalName) (caches : List (PromotedCacheEntry GF))
    (e : PromotedCacheEntry GF) (flagPtr : ThinPointer (BasicProvenance Unit)) (f : Int)
    (hmem : e ∈ caches)
    (hmax1 : ¬ (Size.fromBytesConst 1 > Target.maxAtomicSize T))
    (hgetF : env.global_ptrs.get e.flagName = some flagPtr) :
    staticInitLockInv T N env lockName caches ∗
      cacheEntryLockTok T env e f ⊢
      WPi (embedLangStep tid
        (self.evalIntrinsicLang env .AtomicLoad
          [(.Ptr (flagPtr.widen none), cacheRawPtrTy)] (.Int cacheU8IntTy)).run) @>
        langH T SpawnOblig TermPost; ⊤
        {{ res, ⌜res = (.Int f, self)⌝ ∗ cacheEntryLockTok T env e f }} := by
  unfold staticInitLockInv cacheEntryLockTok
  iintro ⟨⟨%lockPtr, %⟨_, _, _⟩, #Hinv⟩,
    ⟨%flagPtrT, %retBufPtrT, %⟨hf_cases, hgetFT, hinbFT, hgetBT, hinbBT⟩, HF_tok, Htail⟩⟩
  have hfp : flagPtrT = flagPtr := Option.some.inj (hgetFT.symm.trans hgetF)
  subst flagPtrT
  iapply (iwp_evalIntrinsic_atomicLoad_place SpawnOblig TermPost tid self env
    flagPtr cacheRawPtrTy cacheU8IntTy (Size.fromBytesConst 1) Align.ONE Align.ONE
    (u8_layout_ci T) align_fromBytes_one_ci hmax1 (align_one_isAligned_ci _))
  iexists (⊤ \ ↑N)
  imod (inv_acc (E := ⊤) (N := N) (inv_coPset_sub_top_ci N)) $$ Hinv with ⟨Hbody_later, Hclose⟩
  ihave Hbody := later_staticInitLockInvBody env lockPtr caches $$ Hbody_later
  icases Hbody with (⟨_, Hlist0⟩ | ⟨HL1, Hlist1⟩)
  · icases later_bigSepL_extract (cacheEntryUnlocked T env) hmem $$ Hlist0 with ⟨He0, _⟩
    imod (cacheEntryUnlocked_halfFlag_conflict env e flagPtr f hgetF (⊤ \ ↑N)) $$ [He0 HF_tok] with %habs
    · isplitl [He0]; · iexact He0
      iexact HF_tok
    cases habs
  · icases later_bigSepL_extract (cacheEntryInvLocked T env) hmem $$ Hlist1 with ⟨He1, Hrest1⟩
    icases later_cacheEntryInvLocked env e $$ He1 with
      ⟨%f', %flagPtr', %retBufPtr', >%⟨hf'_cases, hgetF', hinbF', hgetB', hinbB'⟩, >HF_inv, Hw⟩
    have hfp' : flagPtr' = flagPtr := Option.some.inj (hgetF'.symm.trans hgetF)
    subst flagPtr'
    imodintro
    iexists (.own (Qp.half 1)), f'
    isplitl [HF_inv]; · iexact HF_inv
    iintro HF_inv'
    ihave %heq := place_pts_agree T env (cachePlace flagPtr) (.own (Qp.half 1)) (.own (Qp.half 1))
      (.Int f') (.Int f) (.Int cacheU8IntTy) $$ HF_inv' HF_tok
    have hfeq : f = f' := by injection heq with h; exact h.symm
    imod Hclose $$ [HL1 HF_inv' Hw Hrest1]
    · unfold staticInitLockInvBody
      iapply later_or.mpr; iright
      iapply later_sep.mpr
      isplitl [HL1]; · iexact HL1
      iapply Hrest1
      imodintro
      unfold cacheEntryInvLocked
      iexists f', flagPtr, retBufPtr'
      isplitr; · ipureintro; exact ⟨hf'_cases, hgetF', hinbF', hgetB', hinbB'⟩
      isplitl [HF_inv']; · iexact HF_inv'
      iexact Hw
    imodintro
    subst hfeq
    isplitr; · ipureintro; rfl
    iexists flagPtr, retBufPtrT
    isplitr; · ipureintro; exact ⟨hf_cases, hgetFT, hinbFT, hgetBT, hinbBT⟩
    isplitl [HF_tok]; · iexact HF_tok
    iexact Htail

private theorem staticInitLock_store_flag_12_ro {T : Type} [Target T]
    {hlc : HasLC} {GF : BundledGFunctors}
    [InvGS_gen hlc GF] [BasicMemGS T GF] [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF]
    (SpawnOblig : ThreadId → Thread (BasicMem T) → IProp GF)
    (TermPost : TerminationInfo → IProp GF) (tid : ThreadId)
    (self : Thread (BasicMem T)) (env : GlobalEnv (BasicMem T))
    (N : Namespace) (lockName : GlobalName) (caches : List (PromotedCacheEntry GF))
    (e : PromotedCacheEntry GF) (flagPtr retBufPtr : ThinPointer (BasicProvenance Unit))
    (oldF nextF : Int) (v : Value (BasicProvenance Unit))
    (hmem : e ∈ caches)
    (hmax1 : ¬ (Size.fromBytesConst 1 > Target.maxAtomicSize T))
    (hgetF : env.global_ptrs.get e.flagName = some flagPtr)
    (hgetB : env.global_ptrs.get e.retBufName = some retBufPtr)
    (hnextF : nextF = 1 ∨ nextF = 2) :
    staticInitLockInv T N env lockName caches ∗
      cacheEntryFlagHalfTok T env e oldF ∗
      global_ro_pts T env e.retBufName (cachePlace retBufPtr) v e.retTy ∗
      val_valid T env v e.retTy ∗
      e.P v ⊢
      WPi (embedLangStep tid
        (self.evalIntrinsicLang env .AtomicStore
          [(.Ptr (flagPtr.widen none), cacheRawPtrTy), (.Int nextF, .Int cacheU8IntTy)] unitTy).run) @>
        langH T SpawnOblig TermPost; ⊤
        {{ res, ⌜res = (unitValue, self)⌝ ∗ cacheEntryLockTok T env e nextF }} := by
  unfold staticInitLockInv cacheEntryFlagHalfTok
  iintro ⟨⟨%lockPtr, %⟨_, _, _⟩, #Hinv⟩,
    ⟨%flagPtrT, %retBufPtrT, %⟨_, hgetFT, hinbFT, hgetBT, hinbBT⟩, HF_tok⟩, #Hro, #Hv, #HP⟩
  have hfp : flagPtrT = flagPtr := Option.some.inj (hgetFT.symm.trans hgetF)
  have hbp : retBufPtrT = retBufPtr := Option.some.inj (hgetBT.symm.trans hgetB)
  subst flagPtrT; subst retBufPtrT
  have hnext_rep : cacheU8IntTy.canRepresent nextF = true :=
    u8_canRepresent_of_cases_ci (Or.inr hnextF)
  iapply (iwp_evalIntrinsic_atomicStore_int_place SpawnOblig TermPost tid self env
    flagPtr cacheRawPtrTy nextF cacheU8IntTy (Size.fromBytesConst 1) Align.ONE Align.ONE
    (u8_layout_ci T) align_fromBytes_one_ci hmax1 (align_one_isAligned_ci _) hnext_rep)
  iexists (⊤ \ ↑N)
  imod (inv_acc (E := ⊤) (N := N) (inv_coPset_sub_top_ci N)) $$ Hinv with ⟨Hbody_later, Hclose⟩
  ihave Hbody := later_staticInitLockInvBody env lockPtr caches $$ Hbody_later
  icases Hbody with (⟨_, Hlist0⟩ | ⟨HL1, Hlist1⟩)
  · icases later_bigSepL_extract (cacheEntryUnlocked T env) hmem $$ Hlist0 with ⟨He0, _⟩
    imod (cacheEntryUnlocked_halfFlag_conflict env e flagPtr oldF hgetF (⊤ \ ↑N)) $$ [He0 HF_tok] with %habs
    · isplitl [He0]; · iexact He0
      iexact HF_tok
    cases habs
  · icases later_bigSepL_extract (cacheEntryInvLocked T env) hmem $$ Hlist1 with ⟨He1, Hrest1⟩
    icases later_cacheEntryInvLocked env e $$ He1 with
      ⟨%f', %flagPtr', %retBufPtr', >%⟨_, hgetF', hinbF', hgetB', hinbB'⟩, >HF_inv, _⟩
    have hfp' : flagPtr' = flagPtr := Option.some.inj (hgetF'.symm.trans hgetF)
    have hbp' : retBufPtr' = retBufPtr := Option.some.inj (hgetB'.symm.trans hgetB)
    subst flagPtr'; subst retBufPtr'
    imodintro
    ihave ⟨HF_all, _⟩ := place_pts_combine_half_ci T env (cachePlace flagPtr) (.Int f') (.Int oldF) (.Int cacheU8IntTy) $$ HF_inv HF_tok
    iexists (.Int f')
    isplitl [HF_all]; · iexact HF_all
    iintro HF_new
    icases place_pts_split_half_ci T env (cachePlace flagPtr) (.Int nextF) (.Int cacheU8IntTy) $$ HF_new with
      ⟨HF_inv', HF_tok'⟩
    imod Hclose $$ [HL1 HF_inv' Hrest1]
    · unfold staticInitLockInvBody
      iapply later_or.mpr; iright
      iapply later_sep.mpr
      isplitl [HL1]; · iexact HL1
      iapply Hrest1
      imodintro
      unfold cacheEntryInvLocked
      iexists nextF, flagPtr, retBufPtr
      isplitr; · ipureintro; exact ⟨Or.inr hnextF, hgetF', hinbF', hgetB', hinbB'⟩
      isplitl [HF_inv']; · iexact HF_inv'
      iintro _
      iexists v
      isplitr; · iexact Hro
      isplitr; · iexact Hv
      iexact HP
    imodintro
    isplitr; · ipureintro; rfl
    unfold cacheEntryLockTok
    iexists flagPtr, retBufPtr
    isplitr; · ipureintro; exact ⟨Or.inr hnextF, hgetFT, hinbFT, hgetBT, hinbBT⟩
    isplitl [HF_tok']; · iexact HF_tok'
    iright
    isplitr; · ipureintro; exact hnextF
    iexists v
    isplitr; · iexact Hro
    isplitr; · iexact Hv
    iexact HP

private theorem staticInitLock_store_flag_12 {T : Type} [Target T]
    {hlc : HasLC} {GF : BundledGFunctors}
    [InvGS_gen hlc GF] [BasicMemGS T GF] [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF]
    (SpawnOblig : ThreadId → Thread (BasicMem T) → IProp GF)
    (TermPost : TerminationInfo → IProp GF) (tid : ThreadId)
    (self : Thread (BasicMem T)) (env : GlobalEnv (BasicMem T))
    (N : Namespace) (lockName : GlobalName) (caches : List (PromotedCacheEntry GF))
    (e : PromotedCacheEntry GF) (flagPtr retBufPtr : ThinPointer (BasicProvenance Unit))
    (oldF nextF : Int) (v : Value (BasicProvenance Unit))
    (hmem : e ∈ caches)
    (hmax1 : ¬ (Size.fromBytesConst 1 > Target.maxAtomicSize T))
    (hgetF : env.global_ptrs.get e.flagName = some flagPtr)
    (hgetB : env.global_ptrs.get e.retBufName = some retBufPtr)
    (hnextF : nextF = 1 ∨ nextF = 2) :
    staticInitLockInv T N env lockName caches ∗
      cacheEntryFlagHalfTok T env e oldF ∗
      place_pts T env (cachePlace retBufPtr) (.own 1) v e.retTy ∗
      e.P v ⊢
      WPi (embedLangStep tid
        (self.evalIntrinsicLang env .AtomicStore
          [(.Ptr (flagPtr.widen none), cacheRawPtrTy), (.Int nextF, .Int cacheU8IntTy)] unitTy).run) @>
        langH T SpawnOblig TermPost; ⊤
        {{ res, ⌜res = (unitValue, self)⌝ ∗ cacheEntryLockTok T env e nextF }} := by
  iintro ⟨#Hinv, HF_tok, Hbuf, #HP⟩
  ihave ⟨Hbuf', #Hv⟩ := place_pts_val_valid_ci T env (cachePlace retBufPtr) (.own 1) v e.retTy $$ Hbuf
  iapply fupd_wpi
  imod (global_ro_pts_persist T env e.retBufName (cachePlace retBufPtr) (.own 1) v e.retTy hgetB rfl) $$ Hbuf' with #Hro
  imodintro
  iapply (staticInitLock_store_flag_12_ro SpawnOblig TermPost tid self env N lockName caches e flagPtr retBufPtr
    oldF nextF v hmem hmax1 hgetF hgetB hnextF)
  isplitr; · iexact Hinv
  isplitl [HF_tok]; · iexact HF_tok
  isplitr; · iexact Hro
  isplitr; · iexact Hv
  iexact HP

/-- Read-only variant of `staticInitLock_store_flag_1` accepting already-frozen
`global_ro_pts`, `val_valid`, and `e.P v` directly. -/
theorem staticInitLock_store_flag_1_ro {T : Type} [Target T]
    {hlc : HasLC} {GF : BundledGFunctors}
    [InvGS_gen hlc GF] [BasicMemGS T GF] [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF]
    (SpawnOblig : ThreadId → Thread (BasicMem T) → IProp GF)
    (TermPost : TerminationInfo → IProp GF) (tid : ThreadId)
    (self : Thread (BasicMem T)) (env : GlobalEnv (BasicMem T))
    (N : Namespace) (lockName : GlobalName) (caches : List (PromotedCacheEntry GF))
    (e : PromotedCacheEntry GF) (flagPtr retBufPtr : ThinPointer (BasicProvenance Unit))
    (v : Value (BasicProvenance Unit))
    (hmem : e ∈ caches)
    (hmax1 : ¬ (Size.fromBytesConst 1 > Target.maxAtomicSize T))
    (hgetF : env.global_ptrs.get e.flagName = some flagPtr)
    (hgetB : env.global_ptrs.get e.retBufName = some retBufPtr) :
    staticInitLockInv T N env lockName caches ∗
      cacheEntryFlagHalfTok T env e 0 ∗
      global_ro_pts T env e.retBufName (cachePlace retBufPtr) v e.retTy ∗
      val_valid T env v e.retTy ∗
      e.P v ⊢
      WPi (embedLangStep tid
        (self.evalIntrinsicLang env .AtomicStore
          [(.Ptr (flagPtr.widen none), cacheRawPtrTy), (.Int 1, .Int cacheU8IntTy)] unitTy).run) @>
        langH T SpawnOblig TermPost; ⊤
        {{ res, ⌜res = (unitValue, self)⌝ ∗ cacheEntryLockTok T env e 1 }} :=
  staticInitLock_store_flag_12_ro SpawnOblig TermPost tid self env N lockName caches e flagPtr retBufPtr
    0 1 v hmem hmax1 hgetF hgetB (Or.inl rfl)

/-- Read-only variant of `staticInitLock_store_flag_2` accepting already-frozen
`global_ro_pts`, `val_valid`, and `e.P v` directly. -/
theorem staticInitLock_store_flag_2_ro {T : Type} [Target T]
    {hlc : HasLC} {GF : BundledGFunctors}
    [InvGS_gen hlc GF] [BasicMemGS T GF] [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF]
    (SpawnOblig : ThreadId → Thread (BasicMem T) → IProp GF)
    (TermPost : TerminationInfo → IProp GF) (tid : ThreadId)
    (self : Thread (BasicMem T)) (env : GlobalEnv (BasicMem T))
    (N : Namespace) (lockName : GlobalName) (caches : List (PromotedCacheEntry GF))
    (e : PromotedCacheEntry GF) (flagPtr retBufPtr : ThinPointer (BasicProvenance Unit))
    (v : Value (BasicProvenance Unit))
    (hmem : e ∈ caches)
    (hmax1 : ¬ (Size.fromBytesConst 1 > Target.maxAtomicSize T))
    (hgetF : env.global_ptrs.get e.flagName = some flagPtr)
    (hgetB : env.global_ptrs.get e.retBufName = some retBufPtr) :
    staticInitLockInv T N env lockName caches ∗
      cacheEntryFlagHalfTok T env e 0 ∗
      global_ro_pts T env e.retBufName (cachePlace retBufPtr) v e.retTy ∗
      val_valid T env v e.retTy ∗
      e.P v ⊢
      WPi (embedLangStep tid
        (self.evalIntrinsicLang env .AtomicStore
          [(.Ptr (flagPtr.widen none), cacheRawPtrTy), (.Int 2, .Int cacheU8IntTy)] unitTy).run) @>
        langH T SpawnOblig TermPost; ⊤
        {{ res, ⌜res = (unitValue, self)⌝ ∗ cacheEntryLockTok T env e 2 }} :=
  staticInitLock_store_flag_12_ro SpawnOblig TermPost tid self env N lockName caches e flagPtr retBufPtr
    0 2 v hmem hmax1 hgetF hgetB (Or.inr rfl)

/-- Transition an entry `e ∈ caches` from `flag = 0` (`cacheEntryFlagHalfTok T env e 0`) to
`flag = 1` (`cacheEntryLockTok T env e 1`) once `retBuf_e` has been initialized with `v`
satisfying `e.P v`, freezing `retBuf_e` into persistent `global_ro_pts`. -/
theorem staticInitLock_store_flag_1 {T : Type} [Target T]
    {hlc : HasLC} {GF : BundledGFunctors}
    [InvGS_gen hlc GF] [BasicMemGS T GF] [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF]
    (SpawnOblig : ThreadId → Thread (BasicMem T) → IProp GF)
    (TermPost : TerminationInfo → IProp GF) (tid : ThreadId)
    (self : Thread (BasicMem T)) (env : GlobalEnv (BasicMem T))
    (N : Namespace) (lockName : GlobalName) (caches : List (PromotedCacheEntry GF))
    (e : PromotedCacheEntry GF) (flagPtr retBufPtr : ThinPointer (BasicProvenance Unit))
    (v : Value (BasicProvenance Unit))
    (hmem : e ∈ caches)
    (hmax1 : ¬ (Size.fromBytesConst 1 > Target.maxAtomicSize T))
    (hgetF : env.global_ptrs.get e.flagName = some flagPtr)
    (hgetB : env.global_ptrs.get e.retBufName = some retBufPtr) :
    staticInitLockInv T N env lockName caches ∗
      cacheEntryFlagHalfTok T env e 0 ∗
      place_pts T env (cachePlace retBufPtr) (.own 1) v e.retTy ∗
      e.P v ⊢
      WPi (embedLangStep tid
        (self.evalIntrinsicLang env .AtomicStore
          [(.Ptr (flagPtr.widen none), cacheRawPtrTy), (.Int 1, .Int cacheU8IntTy)] unitTy).run) @>
        langH T SpawnOblig TermPost; ⊤
        {{ res, ⌜res = (unitValue, self)⌝ ∗ cacheEntryLockTok T env e 1 }} :=
  staticInitLock_store_flag_12 SpawnOblig TermPost tid self env N lockName caches e flagPtr retBufPtr
    0 1 v hmem hmax1 hgetF hgetB (Or.inl rfl)

/-- Direct `0 → 2` transition for lazy `static` initializers that initialize `retBuf_e` and
immediately publish `flag_e := 2` without an intermediate `flag_e := 1` store. -/
theorem staticInitLock_store_flag_2 {T : Type} [Target T]
    {hlc : HasLC} {GF : BundledGFunctors}
    [InvGS_gen hlc GF] [BasicMemGS T GF] [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF]
    (SpawnOblig : ThreadId → Thread (BasicMem T) → IProp GF)
    (TermPost : TerminationInfo → IProp GF) (tid : ThreadId)
    (self : Thread (BasicMem T)) (env : GlobalEnv (BasicMem T))
    (N : Namespace) (lockName : GlobalName) (caches : List (PromotedCacheEntry GF))
    (e : PromotedCacheEntry GF) (flagPtr retBufPtr : ThinPointer (BasicProvenance Unit))
    (v : Value (BasicProvenance Unit))
    (hmem : e ∈ caches)
    (hmax1 : ¬ (Size.fromBytesConst 1 > Target.maxAtomicSize T))
    (hgetF : env.global_ptrs.get e.flagName = some flagPtr)
    (hgetB : env.global_ptrs.get e.retBufName = some retBufPtr) :
    staticInitLockInv T N env lockName caches ∗
      cacheEntryFlagHalfTok T env e 0 ∗
      place_pts T env (cachePlace retBufPtr) (.own 1) v e.retTy ∗
      e.P v ⊢
      WPi (embedLangStep tid
        (self.evalIntrinsicLang env .AtomicStore
          [(.Ptr (flagPtr.widen none), cacheRawPtrTy), (.Int 2, .Int cacheU8IntTy)] unitTy).run) @>
        langH T SpawnOblig TermPost; ⊤
        {{ res, ⌜res = (unitValue, self)⌝ ∗ cacheEntryLockTok T env e 2 }} :=
  staticInitLock_store_flag_12 SpawnOblig TermPost tid self env N lockName caches e flagPtr retBufPtr
    0 2 v hmem hmax1 hgetF hgetB (Or.inr rfl)

/-- Globally publish an already locally-initialized entry `e ∈ caches` (`f = 1 ∨ f = 2`) by
storing `flag_e := 2`, updating both `cacheEntryLockTok` and the invariant's `cacheEntryInvLocked`
witness to `f = 2`. -/
theorem staticInitLock_publish_flag_2 {T : Type} [Target T]
    {hlc : HasLC} {GF : BundledGFunctors}
    [InvGS_gen hlc GF] [BasicMemGS T GF] [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF]
    (SpawnOblig : ThreadId → Thread (BasicMem T) → IProp GF)
    (TermPost : TerminationInfo → IProp GF) (tid : ThreadId)
    (self : Thread (BasicMem T)) (env : GlobalEnv (BasicMem T))
    (N : Namespace) (lockName : GlobalName) (caches : List (PromotedCacheEntry GF))
    (e : PromotedCacheEntry GF) (flagPtr : ThinPointer (BasicProvenance Unit)) (f : Int)
    (hmem : e ∈ caches) (hf : f = 1 ∨ f = 2)
    (hmax1 : ¬ (Size.fromBytesConst 1 > Target.maxAtomicSize T))
    (hgetF : env.global_ptrs.get e.flagName = some flagPtr) :
    staticInitLockInv T N env lockName caches ∗
      cacheEntryLockTok T env e f ⊢
      WPi (embedLangStep tid
        (self.evalIntrinsicLang env .AtomicStore
          [(.Ptr (flagPtr.widen none), cacheRawPtrTy), (.Int 2, .Int cacheU8IntTy)] unitTy).run) @>
        langH T SpawnOblig TermPost; ⊤
        {{ res, ⌜res = (unitValue, self)⌝ ∗ cacheEntryLockTok T env e 2 }} := by
  unfold staticInitLockInv cacheEntryLockTok
  iintro ⟨⟨%lockPtr, %⟨_, _, _⟩, #Hinv⟩,
    ⟨%flagPtrT, %retBufPtrT, %⟨_, hgetFT, hinbFT, hgetBT, hinbBT⟩, HF_tok, Htail⟩⟩
  have hfp : flagPtrT = flagPtr := Option.some.inj (hgetFT.symm.trans hgetF)
  subst flagPtrT
  icases Htail with (⟨%hbad, _⟩ | ⟨_, %v, #Hro, #Hv, #HP⟩)
  · exfalso; omega
  iapply (iwp_evalIntrinsic_atomicStore_int_place SpawnOblig TermPost tid self env
    flagPtr cacheRawPtrTy 2 cacheU8IntTy (Size.fromBytesConst 1) Align.ONE Align.ONE
    (u8_layout_ci T) align_fromBytes_one_ci hmax1 (align_one_isAligned_ci _) u8_canRepresent_2_ci)
  iexists (⊤ \ ↑N)
  imod (inv_acc (E := ⊤) (N := N) (inv_coPset_sub_top_ci N)) $$ Hinv with ⟨Hbody_later, Hclose⟩
  ihave Hbody := later_staticInitLockInvBody env lockPtr caches $$ Hbody_later
  icases Hbody with (⟨_, Hlist0⟩ | ⟨HL1, Hlist1⟩)
  · icases later_bigSepL_extract (cacheEntryUnlocked T env) hmem $$ Hlist0 with ⟨He0, _⟩
    imod (cacheEntryUnlocked_halfFlag_conflict env e flagPtr f hgetF (⊤ \ ↑N)) $$ [He0 HF_tok] with %habs
    · isplitl [He0]; · iexact He0
      iexact HF_tok
    cases habs
  · icases later_bigSepL_extract (cacheEntryInvLocked T env) hmem $$ Hlist1 with ⟨He1, Hrest1⟩
    icases later_cacheEntryInvLocked env e $$ He1 with
      ⟨%f', %flagPtr', %retBufPtr', >%⟨_, hgetF', hinbF', hgetB', hinbB'⟩, >HF_inv, _⟩
    have hfp' : flagPtr' = flagPtr := Option.some.inj (hgetF'.symm.trans hgetF)
    have hbp' : retBufPtr' = retBufPtrT := Option.some.inj (hgetB'.symm.trans hgetBT)
    subst flagPtr'; subst retBufPtr'
    imodintro
    ihave ⟨HF_all, _⟩ := place_pts_combine_half_ci T env (cachePlace flagPtr) (.Int f') (.Int f) (.Int cacheU8IntTy) $$ HF_inv HF_tok
    iexists (.Int f')
    isplitl [HF_all]; · iexact HF_all
    iintro HF_new
    icases place_pts_split_half_ci T env (cachePlace flagPtr) (.Int 2) (.Int cacheU8IntTy) $$ HF_new with
      ⟨HF_inv', HF_tok'⟩
    imod Hclose $$ [HL1 HF_inv' Hrest1]
    · unfold staticInitLockInvBody
      iapply later_or.mpr; iright
      iapply later_sep.mpr
      isplitl [HL1]; · iexact HL1
      iapply Hrest1
      iapply close_cacheEntryInvLocked_2 env e flagPtr retBufPtrT hgetF' hinbF' hgetB' hinbB' v
      isplitl [HF_inv']; · iexact HF_inv'
      isplitr; · iexact Hro
      isplitr; · iexact Hv
      imodintro; iexact HP
    imodintro
    isplitr; · ipureintro; rfl
    iexists flagPtr, retBufPtrT
    isplitr; · ipureintro; exact ⟨Or.inr (Or.inr rfl), hgetFT, hinbFT, hgetBT, hinbBT⟩
    isplitl [HF_tok']; · iexact HF_tok'
    iright
    isplitr; · ipureintro; exact Or.inr rfl
    iexists v
    isplitr; · iexact Hro
    isplitr; · iexact Hv
    iexact HP

/-- Release `STATIC_INIT_LOCK` (`AtomicStore [lockName, 0]`), consuming `staticInitLockTok` and
the full bundle of per-entry lock tokens `[∗list] e ∈ caches, ∃ f, ⌜f = 0 ∨ f = 1 ∨ f = 2⌝ ∗ cacheEntryLockTok T env e f`. -/
theorem staticInitLock_release {T : Type} [Target T]
    {hlc : HasLC} {GF : BundledGFunctors}
    [InvGS_gen hlc GF] [BasicMemGS T GF] [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF]
    (SpawnOblig : ThreadId → Thread (BasicMem T) → IProp GF)
    (TermPost : TerminationInfo → IProp GF) (tid : ThreadId)
    (self : Thread (BasicMem T)) (env : GlobalEnv (BasicMem T))
    (N : Namespace) (lockName : GlobalName) (caches : List (PromotedCacheEntry GF))
    (lockPtr : ThinPointer (BasicProvenance Unit))
    (hmax1 : ¬ (Size.fromBytesConst 1 > Target.maxAtomicSize T))
    (hgetL : env.global_ptrs.get lockName = some lockPtr) :
    staticInitLockInv T N env lockName caches ∗
      staticInitLockTok T env lockName ∗
      ([∗list] e ∈ caches, ∃ f : Int, ⌜f = 0 ∨ f = 1 ∨ f = 2⌝ ∗ cacheEntryLockTok T env e f) ⊢
      WPi (embedLangStep tid
        (self.evalIntrinsicLang env .AtomicStore
          [(.Ptr (lockPtr.widen none), cacheRawPtrTy), (.Int 0, .Int cacheU8IntTy)] unitTy).run) @>
        langH T SpawnOblig TermPost; ⊤
        {{ res, ⌜res = (unitValue, self)⌝ }} := by
  unfold staticInitLockInv staticInitLockTok
  iintro ⟨⟨%lockPtr', %⟨hgetL', _⟩, #Hinv⟩, ⟨%lockPtrT, %⟨hgetLT, _⟩, HL_tok⟩, Htoks⟩
  have hlp' : lockPtr' = lockPtr := Option.some.inj (hgetL'.symm.trans hgetL)
  have hlpT : lockPtrT = lockPtr := Option.some.inj (hgetLT.symm.trans hgetL)
  subst lockPtr'; subst lockPtrT
  iapply (iwp_evalIntrinsic_atomicStore_int_place SpawnOblig TermPost tid self env
    lockPtr cacheRawPtrTy 0 cacheU8IntTy (Size.fromBytesConst 1) Align.ONE Align.ONE
    (u8_layout_ci T) align_fromBytes_one_ci hmax1 (align_one_isAligned_ci _) u8_canRepresent_0_ci)
  iexists (⊤ \ ↑N)
  imod (inv_acc (E := ⊤) (N := N) (inv_coPset_sub_top_ci N)) $$ Hinv with ⟨Hbody_later, Hclose⟩
  ihave Hbody := later_staticInitLockInvBody env lockPtr caches $$ Hbody_later
  icases Hbody with (⟨>HL0, _⟩ | ⟨>HL1, Hlist1⟩)
  · ihave %habs := place_pts_u8_own_one_conflict_ci T env (cachePlace lockPtr) (.own (Qp.half 1))
      (.Int 0) (.Int 1) $$ [HL0 HL_tok]
    · isplitl [HL0]; · iexact HL0
      iexact HL_tok
    cases habs
  · imodintro
    ihave ⟨HL_all, _⟩ := place_pts_combine_half_ci T env (cachePlace lockPtr)
      (.Int 1) (.Int 1) (.Int cacheU8IntTy) $$ HL1 HL_tok
    iexists (.Int 1)
    isplitl [HL_all]; · iexact HL_all
    iintro HL_new
    have hcomb_later :
        ▷ ([∗list] e ∈ caches, cacheEntryInvLocked T env e) ∗
          ([∗list] e ∈ caches, ∃ f : Int, ⌜f = 0 ∨ f = 1 ∨ f = 2⌝ ∗ cacheEntryLockTok T env e f) ⊢@{IProp GF}
          ▷ ([∗list] e ∈ caches, cacheEntryUnlocked T env e) := by
      refine (sep_mono_right later_intro).trans <| later_sep.2.trans <| later_mono ?_
      exact BigSepL.bigSepL_sep_eqv.2.trans (BigSepL.bigSepL_mono fun _ => cacheEntryInvLocked_combine_unlocked T env _)
    ihave Hunlocked := hcomb_later $$ [Hlist1 Htoks]
    · isplitl [Hlist1]; · iexact Hlist1
      iexact Htoks
    imod Hclose $$ [HL_new Hunlocked]
    · imodintro
      unfold staticInitLockInvBody
      ileft
      isplitl [HL_new]; · iexact HL_new
      iexact Hunlocked
    imodintro
    ipureintro; rfl

end StaticInitLockAtomicWP

/-! ## Section 5: Single-Cache Convenience Layer (`promotedCacheInv`, `promotedCache_*`) -/

section SingleCacheWrappers

/-- Single-cache specialization of `staticInitLockInv` (`caches := [entry]`). -/
def promotedCacheInv (T : Type) [Target T] {hlc : HasLC} {GF : BundledGFunctors}
    [BasicMemGS T GF] [InvGS_gen hlc GF]
    (N : Namespace) (env : GlobalEnv (BasicMem T))
    (lockName : GlobalName) (entry : PromotedCacheEntry GF) : IProp GF :=
  staticInitLockInv T N env lockName [entry]

instance promotedCacheInv_persistent (T : Type) [Target T] {hlc : HasLC} {GF : BundledGFunctors}
    [BasicMemGS T GF] [InvGS_gen hlc GF] (N : Namespace) (env : GlobalEnv (BasicMem T))
    (lockName : GlobalName) (entry : PromotedCacheEntry GF) :
    Persistent (PROP := IProp GF) (promotedCacheInv T N env lockName entry) := by
  unfold promotedCacheInv; infer_instance

/-- Single-cache lock-holder token bundling `staticInitLockTok` and `cacheEntryLockTok`. -/
def promotedCacheLockToken (T : Type) [Target T] {GF : BundledGFunctors} [BasicMemGS T GF]
    (env : GlobalEnv (BasicMem T)) (lockName : GlobalName)
    (entry : PromotedCacheEntry GF) (f : Int) : IProp GF :=
  iprop(staticInitLockTok T env lockName ∗ cacheEntryLockTok T env entry f)

/-- Single-cache allocation lemma delegating to `staticInitLockInv_alloc`, preserving linked
`AllocId`s, `ptr.provenance`, `alloc_info`, `inBounds`, and `alloc_alive`. -/
theorem promotedCacheInv_alloc {T : Type} [Target T] {hlc : HasLC} {GF : BundledGFunctors}
    [InvGS_gen hlc GF] [BasicMemGS T GF]
    (N : Namespace) (E : CoPset) (env : GlobalEnv (BasicMem T))
    (lockName : GlobalName) (entry : PromotedCacheEntry GF) (sz : Size) (al : Align)
    (hlay : entry.retTy.layout? T = some (.Sized sz al)) :
    global_init_res T env (lockName, { bytes := [some 0], relocations := [], align := Align.ONE }) ∗
      global_init_res T env (entry.flagName, { bytes := [some 0], relocations := [], align := Align.ONE }) ∗
      global_init_res T env
        (entry.retBufName, { bytes := List.replicate sz.bytes.toNat none, relocations := [], align := al }) ∗
      entry.InitRes
      ⊢ |={E}=>
        promotedCacheInv T N env lockName entry ∗
        cacheGlobalAllocRes T env lockName ⟨1⟩ Align.ONE ∗
        cacheGlobalAllocRes T env entry.flagName ⟨1⟩ Align.ONE ∗
        cacheGlobalAllocRes T env entry.retBufName sz al := by
  iintro ⟨Hlock, Hflag, Hbuf, Hinit⟩
  have hbun :
      global_init_res T env (entry.flagName, { bytes := [some 0], relocations := [], align := Align.ONE }) ∗
        global_init_res T env
          (entry.retBufName, { bytes := List.replicate sz.bytes.toNat none, relocations := [], align := al }) ∗
        entry.InitRes ⊢@{IProp GF}
        ([∗list] e ∈ [entry], cacheEntryInitBundle T env e) := by
    iintro ⟨Hf, Hb, Hi⟩
    iapply (BigSepL.bigSepL_singleton (Φ := fun _ e => cacheEntryInitBundle T env e)).2
    unfold cacheEntryInitBundle
    iexists sz, al
    isplitr; · ipureintro; exact hlay
    isplitl [Hf]; · iexact Hf
    isplitl [Hb]; · iexact Hb
    iexact Hi
  ihave Halloc := staticInitLockInv_alloc N E env lockName [entry] $$ [Hlock Hflag Hbuf Hinit]
  · isplitl [Hlock]; · iexact Hlock
    iapply hbun
    isplitl [Hflag]; · iexact Hflag
    isplitl [Hbuf]; · iexact Hbuf
    iexact Hinit
  imod Halloc with ⟨#Hinv, HalL, Hallocs⟩
  imodintro
  isplitr; · unfold promotedCacheInv; iexact Hinv
  isplitl [HalL]; · iexact HalL
  have halloc_sing :
      ([∗list] e ∈ [entry], cacheEntryAllocRes T env e) ⊢@{IProp GF}
        ∃ (sz : Size) (al : Align),
          ⌜entry.retTy.layout? T = some (.Sized sz al)⌝ ∗
          cacheGlobalAllocRes T env entry.flagName ⟨1⟩ Align.ONE ∗
          cacheGlobalAllocRes T env entry.retBufName sz al :=
    (BigSepL.bigSepL_singleton (Φ := fun _ e => cacheEntryAllocRes T env e)).1
  icases halloc_sing $$ Hallocs with ⟨%sz', %al', %hlay', HalF, HalB⟩
  have hsz_eq : sz' = sz := by
    have h := hlay'.symm.trans hlay
    exact (LayoutStrategy.Sized.inj (Option.some.inj h)).1
  have hal_eq : al' = al := by
    have h := hlay'.symm.trans hlay
    exact (LayoutStrategy.Sized.inj (Option.some.inj h)).2
  subst hsz_eq; subst hal_eq
  isplitl [HalF]; · iexact HalF
  iexact HalB

/-- Single-cache wrapper for `staticInitLock_atomicLoad_flag_unlocked`. -/
theorem promotedCache_atomicLoad_flag_unlocked {T : Type} [Target T]
    {hlc : HasLC} {GF : BundledGFunctors}
    [InvGS_gen hlc GF] [BasicMemGS T GF] [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF]
    (SpawnOblig : ThreadId → Thread (BasicMem T) → IProp GF)
    (TermPost : TerminationInfo → IProp GF) (tid : ThreadId)
    (self : Thread (BasicMem T)) (env : GlobalEnv (BasicMem T))
    (N : Namespace) (lockName : GlobalName) (entry : PromotedCacheEntry GF)
    (flagPtr : ThinPointer (BasicProvenance Unit))
    (hmax1 : ¬ (Size.fromBytesConst 1 > Target.maxAtomicSize T))
    (hgetF : env.global_ptrs.get entry.flagName = some flagPtr) :
    promotedCacheInv T N env lockName entry ⊢
      WPi (embedLangStep tid
        (self.evalIntrinsicLang env .AtomicLoad
          [(.Ptr (flagPtr.widen none), cacheRawPtrTy)] (.Int cacheU8IntTy)).run) @>
        langH T SpawnOblig TermPost; ⊤
        {{ res, ∃ f : Int,
          ⌜res = (.Int f, self) ∧ (f = 0 ∨ f = 1 ∨ f = 2)⌝ ∗
          (⌜f = 2⌝ -∗
            ∃ retBufPtr v,
              ⌜env.global_ptrs.get entry.retBufName = some retBufPtr ∧
                SpecInt.inBounds retBufPtr.addr .Unsigned (Target.ptrSize T) = true⌝ ∗
              global_ro_pts T env entry.retBufName (cachePlace retBufPtr) v entry.retTy ∗
              val_valid T env v entry.retTy ∗
              ▷ entry.P v) }} :=
  staticInitLock_atomicLoad_flag_unlocked SpawnOblig TermPost tid self env N lockName [entry] entry
    flagPtr (List.mem_singleton.mpr rfl) hmax1 hgetF

/-- Single-cache wrapper for `staticInitLock_tryAcquire`. -/
theorem promotedCache_tryAcquire {T : Type} [Target T]
    {hlc : HasLC} {GF : BundledGFunctors}
    [InvGS_gen hlc GF] [BasicMemGS T GF] [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF]
    (SpawnOblig : ThreadId → Thread (BasicMem T) → IProp GF)
    (TermPost : TerminationInfo → IProp GF) (tid : ThreadId)
    (self : Thread (BasicMem T)) (env : GlobalEnv (BasicMem T))
    (N : Namespace) (lockName : GlobalName) (entry : PromotedCacheEntry GF)
    (lockPtr : ThinPointer (BasicProvenance Unit))
    (hmax1 : ¬ (Size.fromBytesConst 1 > Target.maxAtomicSize T))
    (hgetL : env.global_ptrs.get lockName = some lockPtr) :
    promotedCacheInv T N env lockName entry ⊢
      WPi (embedLangStep tid
        (self.evalIntrinsicLang env .AtomicCompareExchange
          [(.Ptr (lockPtr.widen none), cacheRawPtrTy),
           (.Int 0, .Int cacheU8IntTy),
           (.Int 1, .Int cacheU8IntTy)] (.Int cacheU8IntTy)).run) @>
        langH T SpawnOblig TermPost; ⊤
        {{ res, ∃ oldVal : Int,
          ⌜res = (.Int oldVal, self) ∧ (oldVal = 0 ∨ oldVal = 1)⌝ ∗
          (⌜oldVal = 0⌝ -∗
            ▷ (∃ fInit : Int, ⌜fInit = 0 ∨ fInit = 1 ∨ fInit = 2⌝ ∗
              promotedCacheLockToken T env lockName entry fInit)) }} := by
  unfold promotedCacheInv
  iintro #Hinv
  ihave Hwp := staticInitLock_tryAcquire SpawnOblig TermPost tid self env N lockName [entry] lockPtr hmax1 hgetL $$ Hinv
  iapply wpi_wand $$ Hwp
  iintro %res ⟨%oldVal, %hres, Hacq⟩
  iexists oldVal
  isplitr; · ipureintro; exact hres
  iintro %hold0
  icases Hacq $$ [] with ⟨HL_tok, Hbundle⟩
  · ipureintro; exact hold0
  have hsing :
      staticInitLockTok T env lockName ∗
        ▷ ([∗list] e ∈ [entry], ∃ f : Int, ⌜f = 0 ∨ f = 1 ∨ f = 2⌝ ∗ cacheEntryLockTok T env e f) ⊢@{IProp GF}
        ▷ (∃ fInit : Int, ⌜fInit = 0 ∨ fInit = 1 ∨ fInit = 2⌝ ∗ promotedCacheLockToken T env lockName entry fInit) := by
    refine (sep_mono_left later_intro).trans <| later_sep.2.trans <| later_mono ?_
    refine (sep_mono_right BigSepL.bigSepL_singleton.1).trans ?_
    iintro ⟨HL, %fInit, %hfInit, Htok⟩
    iexists fInit
    isplitr; · ipureintro; exact hfInit
    unfold promotedCacheLockToken
    isplitl [HL]; · iexact HL
    iexact Htok
  iapply hsing
  isplitl [HL_tok]; · iexact HL_tok
  iexact Hbundle

/-- Single-cache wrapper for `staticInitLock_atomicLoad_flag_locked`. -/
theorem promotedCache_atomicLoad_flag_locked {T : Type} [Target T]
    {hlc : HasLC} {GF : BundledGFunctors}
    [InvGS_gen hlc GF] [BasicMemGS T GF] [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF]
    (SpawnOblig : ThreadId → Thread (BasicMem T) → IProp GF)
    (TermPost : TerminationInfo → IProp GF) (tid : ThreadId)
    (self : Thread (BasicMem T)) (env : GlobalEnv (BasicMem T))
    (N : Namespace) (lockName : GlobalName) (entry : PromotedCacheEntry GF)
    (flagPtr : ThinPointer (BasicProvenance Unit)) (f : Int)
    (hmax1 : ¬ (Size.fromBytesConst 1 > Target.maxAtomicSize T))
    (hgetF : env.global_ptrs.get entry.flagName = some flagPtr) :
    promotedCacheInv T N env lockName entry ∗
      promotedCacheLockToken T env lockName entry f ⊢
      WPi (embedLangStep tid
        (self.evalIntrinsicLang env .AtomicLoad
          [(.Ptr (flagPtr.widen none), cacheRawPtrTy)] (.Int cacheU8IntTy)).run) @>
        langH T SpawnOblig TermPost; ⊤
        {{ res, ⌜res = (.Int f, self)⌝ ∗ promotedCacheLockToken T env lockName entry f }} := by
  unfold promotedCacheInv promotedCacheLockToken
  iintro ⟨#Hinv, HL_tok, HC_tok⟩
  ihave Hwp := staticInitLock_atomicLoad_flag_locked SpawnOblig TermPost tid self env N lockName
    [entry] entry flagPtr f (List.mem_singleton.mpr rfl) hmax1 hgetF $$ [Hinv HC_tok]
  · isplitr; · iexact Hinv
    iexact HC_tok
  iapply wpi_wand $$ Hwp
  iintro %res ⟨%hres, HC_tok'⟩
  isplitr; · ipureintro; exact hres
  isplitl [HL_tok]; · iexact HL_tok
  iexact HC_tok'

private theorem promotedCache_store_flag_12_ro {T : Type} [Target T]
    {hlc : HasLC} {GF : BundledGFunctors}
    [InvGS_gen hlc GF] [BasicMemGS T GF] [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF]
    (SpawnOblig : ThreadId → Thread (BasicMem T) → IProp GF)
    (TermPost : TerminationInfo → IProp GF) (tid : ThreadId)
    (self : Thread (BasicMem T)) (env : GlobalEnv (BasicMem T))
    (N : Namespace) (lockName : GlobalName) (entry : PromotedCacheEntry GF)
    (flagPtr retBufPtr : ThinPointer (BasicProvenance Unit))
    (nextF : Int) (v : Value (BasicProvenance Unit))
    (hmax1 : ¬ (Size.fromBytesConst 1 > Target.maxAtomicSize T))
    (hgetF : env.global_ptrs.get entry.flagName = some flagPtr)
    (hgetB : env.global_ptrs.get entry.retBufName = some retBufPtr)
    (hnextF : nextF = 1 ∨ nextF = 2) :
    promotedCacheInv T N env lockName entry ∗
      staticInitLockTok T env lockName ∗
      cacheEntryFlagHalfTok T env entry 0 ∗
      global_ro_pts T env entry.retBufName (cachePlace retBufPtr) v entry.retTy ∗
      val_valid T env v entry.retTy ∗
      entry.P v ⊢
      WPi (embedLangStep tid
        (self.evalIntrinsicLang env .AtomicStore
          [(.Ptr (flagPtr.widen none), cacheRawPtrTy), (.Int nextF, .Int cacheU8IntTy)] unitTy).run) @>
        langH T SpawnOblig TermPost; ⊤
        {{ res, ⌜res = (unitValue, self)⌝ ∗ promotedCacheLockToken T env lockName entry nextF }} := by
  unfold promotedCacheInv promotedCacheLockToken
  iintro ⟨#Hinv, HL_tok, HF_tok, #Hro, #Hv, #HP⟩
  ihave Hwp := staticInitLock_store_flag_12_ro SpawnOblig TermPost tid self env N lockName
    [entry] entry flagPtr retBufPtr 0 nextF v (List.mem_singleton.mpr rfl) hmax1 hgetF hgetB hnextF $$
    [Hinv HF_tok Hro Hv HP]
  · isplitr; · iexact Hinv
    isplitl [HF_tok]; · iexact HF_tok
    isplitr; · iexact Hro
    isplitr; · iexact Hv
    iexact HP
  iapply wpi_wand $$ Hwp
  iintro %res ⟨%hres, HC_tok'⟩
  isplitr; · ipureintro; exact hres
  isplitl [HL_tok]; · iexact HL_tok
  iexact HC_tok'

private theorem promotedCache_store_flag_12 {T : Type} [Target T]
    {hlc : HasLC} {GF : BundledGFunctors}
    [InvGS_gen hlc GF] [BasicMemGS T GF] [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF]
    (SpawnOblig : ThreadId → Thread (BasicMem T) → IProp GF)
    (TermPost : TerminationInfo → IProp GF) (tid : ThreadId)
    (self : Thread (BasicMem T)) (env : GlobalEnv (BasicMem T))
    (N : Namespace) (lockName : GlobalName) (entry : PromotedCacheEntry GF)
    (flagPtr retBufPtr : ThinPointer (BasicProvenance Unit))
    (nextF : Int) (v : Value (BasicProvenance Unit))
    (hmax1 : ¬ (Size.fromBytesConst 1 > Target.maxAtomicSize T))
    (hgetF : env.global_ptrs.get entry.flagName = some flagPtr)
    (hgetB : env.global_ptrs.get entry.retBufName = some retBufPtr)
    (hnextF : nextF = 1 ∨ nextF = 2) :
    promotedCacheInv T N env lockName entry ∗
      staticInitLockTok T env lockName ∗
      cacheEntryFlagHalfTok T env entry 0 ∗
      place_pts T env (cachePlace retBufPtr) (.own 1) v entry.retTy ∗
      entry.P v ⊢
      WPi (embedLangStep tid
        (self.evalIntrinsicLang env .AtomicStore
          [(.Ptr (flagPtr.widen none), cacheRawPtrTy), (.Int nextF, .Int cacheU8IntTy)] unitTy).run) @>
        langH T SpawnOblig TermPost; ⊤
        {{ res, ⌜res = (unitValue, self)⌝ ∗ promotedCacheLockToken T env lockName entry nextF }} := by
  iintro ⟨#Hinv, HL_tok, HF_tok, Hbuf, #HP⟩
  ihave ⟨Hbuf', #Hv⟩ := place_pts_val_valid_ci T env (cachePlace retBufPtr) (.own 1) v entry.retTy $$ Hbuf
  iapply fupd_wpi
  imod (global_ro_pts_persist T env entry.retBufName (cachePlace retBufPtr) (.own 1) v entry.retTy hgetB rfl) $$ Hbuf' with #Hro
  imodintro
  iapply (promotedCache_store_flag_12_ro SpawnOblig TermPost tid self env N lockName entry flagPtr retBufPtr
    nextF v hmax1 hgetF hgetB hnextF)
  isplitr; · iexact Hinv
  isplitl [HL_tok]; · iexact HL_tok
  isplitl [HF_tok]; · iexact HF_tok
  isplitr; · iexact Hro
  isplitr; · iexact Hv
  iexact HP

/-- Single-cache wrapper for `staticInitLock_store_flag_1_ro`. -/
theorem promotedCache_store_flag_1_ro {T : Type} [Target T]
    {hlc : HasLC} {GF : BundledGFunctors}
    [InvGS_gen hlc GF] [BasicMemGS T GF] [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF]
    (SpawnOblig : ThreadId → Thread (BasicMem T) → IProp GF)
    (TermPost : TerminationInfo → IProp GF) (tid : ThreadId)
    (self : Thread (BasicMem T)) (env : GlobalEnv (BasicMem T))
    (N : Namespace) (lockName : GlobalName) (entry : PromotedCacheEntry GF)
    (flagPtr retBufPtr : ThinPointer (BasicProvenance Unit)) (v : Value (BasicProvenance Unit))
    (hmax1 : ¬ (Size.fromBytesConst 1 > Target.maxAtomicSize T))
    (hgetF : env.global_ptrs.get entry.flagName = some flagPtr)
    (hgetB : env.global_ptrs.get entry.retBufName = some retBufPtr) :
    promotedCacheInv T N env lockName entry ∗
      staticInitLockTok T env lockName ∗
      cacheEntryFlagHalfTok T env entry 0 ∗
      global_ro_pts T env entry.retBufName (cachePlace retBufPtr) v entry.retTy ∗
      val_valid T env v entry.retTy ∗
      entry.P v ⊢
      WPi (embedLangStep tid
        (self.evalIntrinsicLang env .AtomicStore
          [(.Ptr (flagPtr.widen none), cacheRawPtrTy), (.Int 1, .Int cacheU8IntTy)] unitTy).run) @>
        langH T SpawnOblig TermPost; ⊤
        {{ res, ⌜res = (unitValue, self)⌝ ∗ promotedCacheLockToken T env lockName entry 1 }} :=
  promotedCache_store_flag_12_ro SpawnOblig TermPost tid self env N lockName entry flagPtr retBufPtr
    1 v hmax1 hgetF hgetB (Or.inl rfl)

/-- Single-cache wrapper for `staticInitLock_store_flag_2_ro`. -/
theorem promotedCache_store_flag_2_ro {T : Type} [Target T]
    {hlc : HasLC} {GF : BundledGFunctors}
    [InvGS_gen hlc GF] [BasicMemGS T GF] [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF]
    (SpawnOblig : ThreadId → Thread (BasicMem T) → IProp GF)
    (TermPost : TerminationInfo → IProp GF) (tid : ThreadId)
    (self : Thread (BasicMem T)) (env : GlobalEnv (BasicMem T))
    (N : Namespace) (lockName : GlobalName) (entry : PromotedCacheEntry GF)
    (flagPtr retBufPtr : ThinPointer (BasicProvenance Unit)) (v : Value (BasicProvenance Unit))
    (hmax1 : ¬ (Size.fromBytesConst 1 > Target.maxAtomicSize T))
    (hgetF : env.global_ptrs.get entry.flagName = some flagPtr)
    (hgetB : env.global_ptrs.get entry.retBufName = some retBufPtr) :
    promotedCacheInv T N env lockName entry ∗
      staticInitLockTok T env lockName ∗
      cacheEntryFlagHalfTok T env entry 0 ∗
      global_ro_pts T env entry.retBufName (cachePlace retBufPtr) v entry.retTy ∗
      val_valid T env v entry.retTy ∗
      entry.P v ⊢
      WPi (embedLangStep tid
        (self.evalIntrinsicLang env .AtomicStore
          [(.Ptr (flagPtr.widen none), cacheRawPtrTy), (.Int 2, .Int cacheU8IntTy)] unitTy).run) @>
        langH T SpawnOblig TermPost; ⊤
        {{ res, ⌜res = (unitValue, self)⌝ ∗ promotedCacheLockToken T env lockName entry 2 }} :=
  promotedCache_store_flag_12_ro SpawnOblig TermPost tid self env N lockName entry flagPtr retBufPtr
    2 v hmax1 hgetF hgetB (Or.inr rfl)

/-- Single-cache wrapper for `staticInitLock_store_flag_1`. -/
theorem promotedCache_store_flag_1 {T : Type} [Target T]
    {hlc : HasLC} {GF : BundledGFunctors}
    [InvGS_gen hlc GF] [BasicMemGS T GF] [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF]
    (SpawnOblig : ThreadId → Thread (BasicMem T) → IProp GF)
    (TermPost : TerminationInfo → IProp GF) (tid : ThreadId)
    (self : Thread (BasicMem T)) (env : GlobalEnv (BasicMem T))
    (N : Namespace) (lockName : GlobalName) (entry : PromotedCacheEntry GF)
    (flagPtr retBufPtr : ThinPointer (BasicProvenance Unit)) (v : Value (BasicProvenance Unit))
    (hmax1 : ¬ (Size.fromBytesConst 1 > Target.maxAtomicSize T))
    (hgetF : env.global_ptrs.get entry.flagName = some flagPtr)
    (hgetB : env.global_ptrs.get entry.retBufName = some retBufPtr) :
    promotedCacheInv T N env lockName entry ∗
      staticInitLockTok T env lockName ∗
      cacheEntryFlagHalfTok T env entry 0 ∗
      place_pts T env (cachePlace retBufPtr) (.own 1) v entry.retTy ∗
      entry.P v ⊢
      WPi (embedLangStep tid
        (self.evalIntrinsicLang env .AtomicStore
          [(.Ptr (flagPtr.widen none), cacheRawPtrTy), (.Int 1, .Int cacheU8IntTy)] unitTy).run) @>
        langH T SpawnOblig TermPost; ⊤
        {{ res, ⌜res = (unitValue, self)⌝ ∗ promotedCacheLockToken T env lockName entry 1 }} :=
  promotedCache_store_flag_12 SpawnOblig TermPost tid self env N lockName entry flagPtr retBufPtr
    1 v hmax1 hgetF hgetB (Or.inl rfl)

/-- Single-cache wrapper for `staticInitLock_store_flag_2`. -/
theorem promotedCache_store_flag_2 {T : Type} [Target T]
    {hlc : HasLC} {GF : BundledGFunctors}
    [InvGS_gen hlc GF] [BasicMemGS T GF] [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF]
    (SpawnOblig : ThreadId → Thread (BasicMem T) → IProp GF)
    (TermPost : TerminationInfo → IProp GF) (tid : ThreadId)
    (self : Thread (BasicMem T)) (env : GlobalEnv (BasicMem T))
    (N : Namespace) (lockName : GlobalName) (entry : PromotedCacheEntry GF)
    (flagPtr retBufPtr : ThinPointer (BasicProvenance Unit)) (v : Value (BasicProvenance Unit))
    (hmax1 : ¬ (Size.fromBytesConst 1 > Target.maxAtomicSize T))
    (hgetF : env.global_ptrs.get entry.flagName = some flagPtr)
    (hgetB : env.global_ptrs.get entry.retBufName = some retBufPtr) :
    promotedCacheInv T N env lockName entry ∗
      staticInitLockTok T env lockName ∗
      cacheEntryFlagHalfTok T env entry 0 ∗
      place_pts T env (cachePlace retBufPtr) (.own 1) v entry.retTy ∗
      entry.P v ⊢
      WPi (embedLangStep tid
        (self.evalIntrinsicLang env .AtomicStore
          [(.Ptr (flagPtr.widen none), cacheRawPtrTy), (.Int 2, .Int cacheU8IntTy)] unitTy).run) @>
        langH T SpawnOblig TermPost; ⊤
        {{ res, ⌜res = (unitValue, self)⌝ ∗ promotedCacheLockToken T env lockName entry 2 }} :=
  promotedCache_store_flag_12 SpawnOblig TermPost tid self env N lockName entry flagPtr retBufPtr
    2 v hmax1 hgetF hgetB (Or.inr rfl)

/-- Single-cache wrapper for `staticInitLock_publish_flag_2`. -/
theorem promotedCache_publish_flag_2 {T : Type} [Target T]
    {hlc : HasLC} {GF : BundledGFunctors}
    [InvGS_gen hlc GF] [BasicMemGS T GF] [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF]
    (SpawnOblig : ThreadId → Thread (BasicMem T) → IProp GF)
    (TermPost : TerminationInfo → IProp GF) (tid : ThreadId)
    (self : Thread (BasicMem T)) (env : GlobalEnv (BasicMem T))
    (N : Namespace) (lockName : GlobalName) (entry : PromotedCacheEntry GF)
    (flagPtr : ThinPointer (BasicProvenance Unit)) (f : Int)
    (hf : f = 1 ∨ f = 2)
    (hmax1 : ¬ (Size.fromBytesConst 1 > Target.maxAtomicSize T))
    (hgetF : env.global_ptrs.get entry.flagName = some flagPtr) :
    promotedCacheInv T N env lockName entry ∗
      promotedCacheLockToken T env lockName entry f ⊢
      WPi (embedLangStep tid
        (self.evalIntrinsicLang env .AtomicStore
          [(.Ptr (flagPtr.widen none), cacheRawPtrTy), (.Int 2, .Int cacheU8IntTy)] unitTy).run) @>
        langH T SpawnOblig TermPost; ⊤
        {{ res, ⌜res = (unitValue, self)⌝ ∗ promotedCacheLockToken T env lockName entry 2 }} := by
  unfold promotedCacheInv promotedCacheLockToken
  iintro ⟨#Hinv, HL_tok, HC_tok⟩
  ihave Hwp := staticInitLock_publish_flag_2 SpawnOblig TermPost tid self env N lockName
    [entry] entry flagPtr f (List.mem_singleton.mpr rfl) hf hmax1 hgetF $$ [Hinv HC_tok]
  · isplitr; · iexact Hinv
    iexact HC_tok
  iapply wpi_wand $$ Hwp
  iintro %res ⟨%hres, HC_tok'⟩
  isplitr; · ipureintro; exact hres
  isplitl [HL_tok]; · iexact HL_tok
  iexact HC_tok'

/-- Single-cache wrapper for `staticInitLock_release` (for `f = 0 ∨ f = 1 ∨ f = 2`). -/
theorem promotedCache_release {T : Type} [Target T]
    {hlc : HasLC} {GF : BundledGFunctors}
    [InvGS_gen hlc GF] [BasicMemGS T GF] [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF]
    (SpawnOblig : ThreadId → Thread (BasicMem T) → IProp GF)
    (TermPost : TerminationInfo → IProp GF) (tid : ThreadId)
    (self : Thread (BasicMem T)) (env : GlobalEnv (BasicMem T))
    (N : Namespace) (lockName : GlobalName) (entry : PromotedCacheEntry GF)
    (lockPtr : ThinPointer (BasicProvenance Unit)) (f : Int)
    (hf : f = 0 ∨ f = 1 ∨ f = 2)
    (hmax1 : ¬ (Size.fromBytesConst 1 > Target.maxAtomicSize T))
    (hgetL : env.global_ptrs.get lockName = some lockPtr) :
    promotedCacheInv T N env lockName entry ∗
      promotedCacheLockToken T env lockName entry f ⊢
      WPi (embedLangStep tid
        (self.evalIntrinsicLang env .AtomicStore
          [(.Ptr (lockPtr.widen none), cacheRawPtrTy), (.Int 0, .Int cacheU8IntTy)] unitTy).run) @>
        langH T SpawnOblig TermPost; ⊤
        {{ res, ⌜res = (unitValue, self)⌝ }} := by
  unfold promotedCacheInv promotedCacheLockToken
  iintro ⟨#Hinv, HL_tok, HC_tok⟩
  iapply (staticInitLock_release SpawnOblig TermPost tid self env N lockName [entry] lockPtr hmax1 hgetL)
  isplitr; · iexact Hinv
  isplitl [HL_tok]; · iexact HL_tok
  iapply (BigSepL.bigSepL_singleton (Φ := fun _ e =>
    iprop(∃ f : Int, ⌜f = 0 ∨ f = 1 ∨ f = 2⌝ ∗ cacheEntryLockTok T env e f))).2
  iexists f
  isplitr; · ipureintro; exact hf
  iexact HC_tok

end SingleCacheWrappers

end LLBC.IrisExt
