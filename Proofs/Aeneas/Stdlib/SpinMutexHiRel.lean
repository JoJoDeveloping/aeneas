/-
  Layer-2 `HiTyRel` for `#![no_std]` `SpinMutex<T>` (`Aeneas.Stdlib.SpinMutexHiRel`).

  Wave-2D module (`M43`) over untouched Layer-3 `SemCtx.empty` (`§3.2` item 3, `P0-3`, `P0-5`,
  `R3-P1-1`, `R4-P1-1`):
  - **Non-Cancelling `CancelableInvariant` (`spinMutexN a.cid_lk ⊆ ↑libSyncN`)**:
    Allocated once at `SpinMutex::new`, so `hi_share` and `hi_unshare` transfer
    `CancelableInvariant.own a.γ_mtx 1` without cancelling `γ_mtx` or stripping `▷` from
    arbitrary non-`Timeless` `H_T : HiTyRel` (`[HiSend H_T]`).
  - **Outer `Timeless` `hiDerefTok` Architecture (`R3-P1-1`)**:
    `spinMutexOwnRel` and `spinMutexHiOwnVal` hold `Timeless` `H_T.hiDerefTok` + `pcellFrag`s
    for by-value `Move` (`hi_load_val`, `hi_check_deref`, `hi_store_val` updating `pcellAuth`/`Frag`
    on re-encoding), while `H_T.hiDerefTok inner_mv -∗ H_T.hiOwnVal ...` stays inside `γ_mtx`
    (including in the `LeakedLocked` guard-forget state).
  - **Sections**:
    1. `SpinMutexId`, `SpinMutexLayoutCfg`, transparent `UnsafeCell` wrapper algebra, and
       standard `AtomicU32` / `AtomicBool` / `UnsafeCell` layout builders.
    2. Layer-3 `spinMutexSemTyInterp` and generic `SpinMutexSemBridge`.
    3. Non-cancelling `spinMutexInv`, `spinMutexOwnRel`, `spinMutexHiOwnVal`, `spinMutexShrRel`,
       0-step `hi_share` / `hi_unshare`, and `spinMutexHiTyRel`.
    4. `[HiSend]`, `[HiSync]`, `[HiPureDrop]` instances, plus `SpinMutexGuard` active-lock
       tokens (`spinMutexGuardTok`, `spinMutexCheckedOutTok`) and atomic/checkout helpers for Wave 4 (`M73`).
-/
import Proofs.Aeneas.HiRel.HiTyRelLaws
import Proofs.Aeneas.ITree.WeakestPreLaws
import Proofs.LLBC.Lib.CellAndArc

set_option autoImplicit false
set_option relaxedAutoImplicit false

local stepindex Nat

namespace Aeneas.Stdlib

open _root_.Iris _root_.Iris.Std _root_.Iris.BI _root_.Iris.ProofMode
open _root_.IrisITree
open _root_.Specr _root_.MiniRust _root_.MiniRust.Poly _root_.MiniRust.Iris
open _root_.LLBC _root_.LLBC.Poly _root_.LLBC.Lib
open _root_.Aeneas.HiRel _root_.Aeneas.ITree

local notation "CellId" => _root_.LLBC.CellId
local notation "ByteVal" => _root_.LLBC.ByteVal
local notation "NoErrPost" => _root_.MiniRust.Iris.NoErrPost

/-! ## Section 1: `SpinMutexId`, Transparent `UnsafeCell` Helpers, & `SpinMutexLayoutCfg` -/

section SpinMutexMetaAndLayout

/-- Ghost metadata & logical `MutexId` carried by Layer-1 `SpinMutex<T>` values (`HiTy`).
    All fields are discrete (`DecidableEq`, `Inhabited`); `γ_mtx` is allocated once at
    `SpinMutex::new` and never cancelled during `hi_share`/`hi_unshare`. -/
structure SpinMutexId where
  mutexId : MutexId
  γ_mtx   : GName
  cid_lk  : CellId
  cid_dt  : CellId
  γ_tok   : CellId
  γ_mv    : CellId
  deriving DecidableEq, Repr, Inhabited

/-- Synchronization namespace for a `SpinMutex` invariant (`libSyncN .@ cid_lk ⊆ ↑syncN`). -/
def spinMutexN (cid_lk : CellId) : Namespace := libSyncN .@ cid_lk

theorem spinMutexN_sub_libSyncN (cid_lk : CellId) : (↑(spinMutexN cid_lk) : CoPset) ⊆ ↑libSyncN :=
  nclose_subseteq libSyncN cid_lk

theorem spinMutexN_sub_syncN (cid_lk : CellId) : (↑(spinMutexN cid_lk) : CoPset) ⊆ ↑syncN :=
  CoPset.subseteq_trans (spinMutexN_sub_libSyncN cid_lk) libSyncN_sub_syncN

theorem spinMutexN_disj_pcellN (cid_lk cid : CellId) :
    (↑(spinMutexN cid_lk) : CoPset) ## (↑(pcellN .@ cid) : CoPset) := fun x ⟨hx1, hx2⟩ =>
  libSyncN_disj_pcellN x ⟨spinMutexN_sub_libSyncN cid_lk x hx1, pcellN_cid_sub_pcellN cid x hx2⟩

/-- Extract `(cid, bs)` from an owned `UnsafeCell` field (`wrapped = false` direct, `true` 1-field tuple). -/
def unwrapUcOwn? (wrapped : Bool) : LLBCVal → Option (CellId × List ByteVal)
  | .unsafeCell cid bs => if wrapped then none else some (cid, bs)
  | .tuple [.unsafeCell cid bs] => if wrapped then some (cid, bs) else none
  | _ => none

/-- Construct an owned `UnsafeCell` field matching `wrapped : Bool`. -/
def wrapUcOwn (wrapped : Bool) (cid : CellId) (bs : List ByteVal) : LLBCVal :=
  if wrapped then .tuple [.unsafeCell cid bs] else .unsafeCell cid bs

/-- Extract `(cid, γ_sh)` from a shared `UnsafeCell` field matching `wrapped : Bool`. -/
def unwrapUcShr? (wrapped : Bool) : LLBCVal → Option (CellId × GName)
  | .unsafeCellShr cid γ_sh => if wrapped then none else some (cid, γ_sh)
  | .tuple [.unsafeCellShr cid γ_sh] => if wrapped then some (cid, γ_sh) else none
  | _ => none

/-- Construct a shared `UnsafeCell` field matching `wrapped : Bool`. -/
def wrapUcShr (wrapped : Bool) (cid : CellId) (γ_sh : GName) : LLBCVal :=
  if wrapped then .tuple [.unsafeCellShr cid γ_sh] else .unsafeCellShr cid γ_sh

/-- Extract `(cid_lk, bs_lk, cid_dt, bs_dt)` from an owned `SpinMutex<T>` `LLBCVal`. -/
def extractSpinMutexOwn? (lkWrapped dtWrapped : Bool) :
    LLBCVal → Option (CellId × List ByteVal × CellId × List ByteVal)
  | .tuple [v_lk, v_dt] => do
    let (cid_lk, bs_lk) ← unwrapUcOwn? lkWrapped v_lk
    let (cid_dt, bs_dt) ← unwrapUcOwn? dtWrapped v_dt
    some (cid_lk, bs_lk, cid_dt, bs_dt)
  | _ => none

/-- Construct an owned `SpinMutex<T>` `LLBCVal` matching `(lkWrapped, dtWrapped)`. -/
def mkSpinMutexOwn (lkWrapped dtWrapped : Bool)
    (cid_lk : CellId) (bs_lk : List ByteVal) (cid_dt : CellId) (bs_dt : List ByteVal) : LLBCVal :=
  .tuple [wrapUcOwn lkWrapped cid_lk bs_lk, wrapUcOwn dtWrapped cid_dt bs_dt]

/-- Extract `(cid_lk, γ_sh_lk, cid_dt, γ_sh_dt)` from a shared `SpinMutex<T>` `LLBCVal`. -/
def extractSpinMutexShr? (lkWrapped dtWrapped : Bool) :
    LLBCVal → Option (CellId × GName × CellId × GName)
  | .tuple [u_lk, u_dt] => do
    let (cid_lk, γ_sh_lk) ← unwrapUcShr? lkWrapped u_lk
    let (cid_dt, γ_sh_dt) ← unwrapUcShr? dtWrapped u_dt
    some (cid_lk, γ_sh_lk, cid_dt, γ_sh_dt)
  | _ => none

/-- Construct a shared `SpinMutex<T>` `LLBCVal` matching `(lkWrapped, dtWrapped)`. -/
def mkSpinMutexShr (lkWrapped dtWrapped : Bool)
    (cid_lk : CellId) (γ_sh_lk : GName) (cid_dt : CellId) (γ_sh_dt : GName) : LLBCVal :=
  .tuple [wrapUcShr lkWrapped cid_lk γ_sh_lk, wrapUcShr dtWrapped cid_dt γ_sh_dt]

@[simp] theorem unwrapUcOwn?_wrapUcOwn (w : Bool) (cid : CellId) (bs : List ByteVal) :
    unwrapUcOwn? w (wrapUcOwn w cid bs) = some (cid, bs) := by cases w <;> rfl

@[simp] theorem unwrapUcShr?_wrapUcShr (w : Bool) (cid : CellId) (γ_sh : GName) :
    unwrapUcShr? w (wrapUcShr w cid γ_sh) = some (cid, γ_sh) := by cases w <;> rfl

theorem eq_wrapUcOwn_of_unwrapUcOwn? {w : Bool} {v : LLBCVal} {cid : CellId} {bs : List ByteVal}
    (h : unwrapUcOwn? w v = some (cid, bs)) : v = wrapUcOwn w cid bs := by
  cases w <;> cases v with
  | unsafeCell c b =>
    simp [unwrapUcOwn?] at h; try (rcases h with ⟨rfl, rfl⟩; rfl)
  | tuple fs =>
    rcases fs with _ | ⟨f, _ | _⟩ <;> try (simp [unwrapUcOwn?] at h; done)
    cases f <;> simp [unwrapUcOwn?] at h <;> try (rcases h with ⟨rfl, rfl⟩; rfl)
  | _ => simp [unwrapUcOwn?] at h

theorem eq_wrapUcShr_of_unwrapUcShr? {w : Bool} {u : LLBCVal} {cid : CellId} {γ_sh : GName}
    (h : unwrapUcShr? w u = some (cid, γ_sh)) : u = wrapUcShr w cid γ_sh := by
  cases w <;> cases u with
  | unsafeCellShr c g =>
    simp [unwrapUcShr?] at h; try (rcases h with ⟨rfl, rfl⟩; rfl)
  | tuple fs =>
    rcases fs with _ | ⟨f, _ | _⟩ <;> try (simp [unwrapUcShr?] at h; done)
    cases f <;> simp [unwrapUcShr?] at h <;> try (rcases h with ⟨rfl, rfl⟩; rfl)
  | _ => simp [unwrapUcShr?] at h

theorem unwrapUcOwn?_wf {w : Bool} {v : LLBCVal} {cid : CellId} {bs : List ByteVal}
    (h : unwrapUcOwn? w v = some (cid, bs)) :
    v.isUnshared = true ∧ v.hasNoLoans = true ∧ v.hasNoBot = true ∧
      v.hasNoOuterAdt = true ∧ v.hasOuterLoan = false ∧ v.hasNoOuterUnsafeCell = false := by
  obtain rfl := eq_wrapUcOwn_of_unwrapUcOwn? h
  cases w <;> simp [wrapUcOwn, LLBCVal.hasNoOuterAdt, LLBCVal.hasNoOuterUnsafeCell]

theorem unwrapUcShr?_wf {w : Bool} {u : LLBCVal} {cid : CellId} {γ_sh : GName}
    (h : unwrapUcShr? w u = some (cid, γ_sh)) :
    u.hasNoLoans = true ∧ u.hasNoBot = true ∧ u.hasNoOuterAdt = true ∧ u.hasOuterLoan = false := by
  obtain rfl := eq_wrapUcShr_of_unwrapUcShr? h
  cases w <;> simp [wrapUcShr, LLBCVal.hasNoOuterAdt]

theorem shareRel_wrapUc_left {w : Bool} {cid : CellId} {bs : List ByteVal} {u : LLBCVal}
    (h : ShareRel (wrapUcOwn w cid bs) u) : ∃ γ_sh, u = wrapUcShr w cid γ_sh := by
  cases w
  · cases h with | unsafeCell _ _ γ_sh => exact ⟨γ_sh, rfl⟩
  · cases h with | tuple hfa =>
    rcases hfa with _ | ⟨h1, htl⟩; cases htl; cases h1 with | unsafeCell _ _ γ_sh => exact ⟨γ_sh, rfl⟩

theorem shareRel_wrapUc_right {w : Bool} {v : LLBCVal} {cid : CellId} {γ_sh : GName}
    (h : ShareRel v (wrapUcShr w cid γ_sh)) : ∃ bs, v = wrapUcOwn w cid bs := by
  cases w
  · cases h with | unsafeCell _ bs _ => exact ⟨bs, rfl⟩
  · cases h with | tuple hfa =>
    rcases hfa with _ | ⟨h1, htl⟩; cases htl; cases h1 with | unsafeCell _ bs _ => exact ⟨bs, rfl⟩

@[simp] theorem extractSpinMutexOwn?_mk (lw dw : Bool) (cid_lk : CellId) (bs_lk : List ByteVal)
    (cid_dt : CellId) (bs_dt : List ByteVal) :
    extractSpinMutexOwn? lw dw (mkSpinMutexOwn lw dw cid_lk bs_lk cid_dt bs_dt) =
      some (cid_lk, bs_lk, cid_dt, bs_dt) := by
  simp [mkSpinMutexOwn, extractSpinMutexOwn?]

@[simp] theorem extractSpinMutexShr?_mk (lw dw : Bool) (cid_lk : CellId) (γ_sh_lk : GName)
    (cid_dt : CellId) (γ_sh_dt : GName) :
    extractSpinMutexShr? lw dw (mkSpinMutexShr lw dw cid_lk γ_sh_lk cid_dt γ_sh_dt) =
      some (cid_lk, γ_sh_lk, cid_dt, γ_sh_dt) := by
  simp [mkSpinMutexShr, extractSpinMutexShr?]

theorem eq_mkSpinMutexOwn_of_extract {lw dw : Bool} {v : LLBCVal}
    {cid_lk cid_dt : CellId} {bs_lk bs_dt : List ByteVal}
    (h : extractSpinMutexOwn? lw dw v = some (cid_lk, bs_lk, cid_dt, bs_dt)) :
    v = mkSpinMutexOwn lw dw cid_lk bs_lk cid_dt bs_dt := by
  cases v with
  | tuple fs =>
    rcases fs with _ | ⟨f0, _ | ⟨f1, _ | _⟩⟩ <;> try cases h
    dsimp only [extractSpinMutexOwn?] at h
    cases h0 : unwrapUcOwn? lw f0 <;> cases h1 : unwrapUcOwn? dw f1 <;> rw [h0, h1] at h <;> try cases h
    rw [eq_wrapUcOwn_of_unwrapUcOwn? h0, eq_wrapUcOwn_of_unwrapUcOwn? h1]; rfl
  | _ => cases h

theorem eq_mkSpinMutexShr_of_extract {lw dw : Bool} {u : LLBCVal}
    {cid_lk cid_dt : CellId} {γ_sh_lk γ_sh_dt : GName}
    (h : extractSpinMutexShr? lw dw u = some (cid_lk, γ_sh_lk, cid_dt, γ_sh_dt)) :
    u = mkSpinMutexShr lw dw cid_lk γ_sh_lk cid_dt γ_sh_dt := by
  cases u with
  | tuple fs =>
    rcases fs with _ | ⟨f0, _ | ⟨f1, _ | _⟩⟩ <;> try cases h
    dsimp only [extractSpinMutexShr?] at h
    cases h0 : unwrapUcShr? lw f0 <;> cases h1 : unwrapUcShr? dw f1 <;> rw [h0, h1] at h <;> try cases h
    rw [eq_wrapUcShr_of_unwrapUcShr? h0, eq_wrapUcShr_of_unwrapUcShr? h1]; rfl
  | _ => cases h

theorem extractSpinMutexOwn?_wf {lw dw : Bool} {v : LLBCVal}
    {cid_lk cid_dt : CellId} {bs_lk bs_dt : List ByteVal}
    (h : extractSpinMutexOwn? lw dw v = some (cid_lk, bs_lk, cid_dt, bs_dt)) :
    v.isUnshared = true ∧ v.hasNoLoans = true ∧ v.hasNoBot = true ∧
      v.hasNoOuterAdt = true ∧ v.hasOuterLoan = false ∧ v.hasNoOuterUnsafeCell = false := by
  obtain rfl := eq_mkSpinMutexOwn_of_extract h
  have hwf1 := unwrapUcOwn?_wf (unwrapUcOwn?_wrapUcOwn lw cid_lk bs_lk)
  have hwf2 := unwrapUcOwn?_wf (unwrapUcOwn?_wrapUcOwn dw cid_dt bs_dt)
  rcases hwf1 with ⟨hu1, hl1, hb1, ha1, ho1, hc1⟩
  rcases hwf2 with ⟨hu2, hl2, hb2, ha2, ho2, hc2⟩
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    simp [mkSpinMutexOwn, LLBCVal.isUnshared_tuple, LLBCVal.hasNoLoans_tuple,
      LLBCVal.hasNoBot_tuple, LLBCVal.hasOuterLoan_tuple, LLBCVal.hasNoOuterAdt,
      LLBCVal.hasNoOuterUnsafeCell, hu1, hu2, hl1, hl2, hb1, hb2, ha1, ha2, ho1, ho2, hc1]

theorem extractSpinMutexShr?_wf {lw dw : Bool} {u : LLBCVal}
    {cid_lk cid_dt : CellId} {γ_sh_lk γ_sh_dt : GName}
    (h : extractSpinMutexShr? lw dw u = some (cid_lk, γ_sh_lk, cid_dt, γ_sh_dt)) :
    u.hasNoLoans = true ∧ u.hasNoBot = true ∧ u.hasNoOuterAdt = true ∧ u.hasOuterLoan = false := by
  obtain rfl := eq_mkSpinMutexShr_of_extract h
  have h1 := unwrapUcShr?_wf (unwrapUcShr?_wrapUcShr lw cid_lk γ_sh_lk)
  have h2 := unwrapUcShr?_wf (unwrapUcShr?_wrapUcShr dw cid_dt γ_sh_dt)
  have hadt : (mkSpinMutexShr lw dw cid_lk γ_sh_lk cid_dt γ_sh_dt).hasNoOuterAdt = true := by
    simp [mkSpinMutexShr, LLBCVal.hasNoOuterAdt, h1.2.2.1, h2.2.2.1]
  refine ⟨?_, ?_, hadt, ?_⟩ <;>
    simp [mkSpinMutexShr, h1.1, h2.1, h1.2.1, h2.2.1, h1.2.2.2, h2.2.2.2]

/-! ### Transparent 1-Field `UnsafeCell` Wrapper Lemmas -/

section TransparentUcHelpers

variable {T : Type} [Target T] {GF : BundledGFunctors} {hlc : HasLC}
  [InvGS_gen hlc GF] [BasicMemGS T GF] [LLBCBaseGS GF]

/-- Canonical `#[repr(transparent)]` 1-field tuple `Ty` representing `UnsafeCell<innerTy>`
    of size `sz` and align `al`. -/
def ucTupleTy (innerTy : Ty) (sz : Size) (al : Align) : Ty :=
  .Tuple [(Size.ZERO, innerTy)] { «end» := sz, align := al, packed_align := none } none

theorem ucTupleTy_layout? (innerTy : Ty) (sz : Size) (al : Align)
    (hmod : sz.bytes % al.bytes = 0) :
    (ucTupleTy innerTy sz al).layout? T = some (.Sized sz al) := by
  unfold ucTupleTy Ty.layout? TupleHeadLayout.headSizeAndAlign Size.alignTo
  have hal_pos : 0 < al.bytesNat := by
    change 0 < 2 ^ al.log2; exact Nat.pow_pos (by decide)
  have hdvd : al.bytesNat ∣ sz.raw := Int.ofNat_dvd.mp (Int.dvd_of_emod_eq_zero hmod)
  have hzero_mod : sz.raw % al.bytesNat = 0 := Nat.mod_eq_zero_of_dvd hdvd
  have hceil : ((sz.raw + al.bytesNat - 1) / al.bytesNat) * al.bytesNat = sz.raw := by
    rcases hdvd with ⟨k, hk⟩
    rw [hk]
    have h1 : al.bytesNat * k + al.bytesNat - 1 = al.bytesNat * k + (al.bytesNat - 1) := by omega
    rw [h1, Nat.mul_add_div hal_pos, Nat.div_eq_of_lt (by omega), Nat.add_zero, Nat.mul_comm]
  simp [hceil]

private theorem checkTyLayoutWf_sized_validSize (prog : Program)
    (ty : Ty) (sz : Size) (al : Align) (hl : ty.layout? T = some (.Sized sz al))
    (h : (do
      let some layout := ty.layout? T | throwWf "Type: invalid layout"
      layout.checkWf T prog
      layout.checkAligned
      ensureWfPure (layout.metaKind == ty.metaKind)
        "Type::meta_kind() must match the Type::layout()'s kind") = Except.ok ()) :
    Target.validSize T sz = true := by
  rw [hl] at h
  dsimp only at h
  obtain ⟨_, hcw, _⟩ := wf_bind_ok _ _ _ h
  unfold LayoutStrategy.checkWf at hcw
  exact ensureWfPure_ok (Target.validSize T sz) "LayoutStrategy: size not valid" hcw

theorem ucTupleTy_wf {prog : Program} (innerTy : Ty) (sz : Size) (al : Align)
    (hwf : innerTy.Wf T prog) (hlay : innerTy.layout? T = some (.Sized sz al)) :
    (ucTupleTy innerTy sz al).Wf T prog := by
  have hmod := Ty.wf_layout_sized_aligned T prog innerTy sz al hwf hlay
  have huc_lay := ucTupleTy_layout? (T := T) innerTy sz al hmod
  have h_in_wf : innerTy.checkWf T prog = .ok () := by
    rw [Ty.Wf] at hwf
    cases hc : innerTy.checkWf T prog with
    | ok u => cases u; rfl
    | error _ => rw [hc] at hwf; cases hwf
  have hvsz : Target.validSize T sz = true := by
    have h := h_in_wf; unfold Ty.checkWf at h
    cases innerTy with
    | Int _ | Ptr _ =>
      obtain ⟨_, _, h⟩ := wf_bind_ok _ _ _ h
      exact checkTyLayoutWf_sized_validSize prog _ sz al hlay h
    | Bool => exact checkTyLayoutWf_sized_validSize prog _ sz al hlay h
    | PatternedPrim _ _ =>
      obtain ⟨_, _, h⟩ := wf_bind_ok _ _ _ h; dsimp only at h
      split at h
      · obtain ⟨_, _, h⟩ := wf_bind_ok _ _ _ h; exact checkTyLayoutWf_sized_validSize prog _ sz al hlay h
      · exact checkTyLayoutWf_sized_validSize prog _ sz al hlay h
      · cases h
    | Tuple _ _ _ =>
      iterate 4 (obtain ⟨_, _, h⟩ := wf_bind_ok _ _ _ h)
      dsimp only at h
      split at h
      · obtain ⟨_, _, h⟩ := wf_bind_ok _ _ _ h; exact checkTyLayoutWf_sized_validSize prog _ sz al hlay h
      · exact checkTyLayoutWf_sized_validSize prog _ sz al hlay h
    | Array elem _ =>
      iterate 2 (obtain ⟨_, _, h⟩ := wf_bind_ok _ _ _ h)
      dsimp only at h
      cases h_el : elem.layout? T <;> rw [h_el] at h
      · cases h
      · rename_i l; cases l with
        | Sized _ _ =>
          obtain ⟨_, _, h⟩ := wf_bind_ok _ _ _ h; exact checkTyLayoutWf_sized_validSize prog _ sz al hlay h
        | _ => cases h
    | Slice elem =>
      unfold Ty.layout? at hlay
      cases h_el : elem.layout? T <;> rw [h_el] at hlay
      · cases hlay
      · rename_i l; cases l <;> cases hlay
    | Union _ _ _ _ =>
      iterate 3 (obtain ⟨_, _, h⟩ := wf_bind_ok _ _ _ h)
      exact checkTyLayoutWf_sized_validSize prog _ sz al hlay h
    | Enum _ _ _ _ _ =>
      iterate 5 (obtain ⟨_, _, h⟩ := wf_bind_ok _ _ _ h)
      exact checkTyLayoutWf_sized_validSize prog _ sz al hlay h
    | TraitObject _ => unfold Ty.layout? at hlay; cases hlay
  have hchk : (ucTupleTy innerTy sz al).checkWf T prog = .ok () := by
    let thl : TupleHeadLayout := { «end» := sz, align := al, packed_align := none }
    have hfields : Ty.attachTupleFieldsWf T prog [(Size.ZERO, innerTy)] =
        [(Size.ZERO, innerTy, Ty.checkWf T prog innerTy)] := rfl
    have hsort : ∀ (f : Offset × Ty × WfM Unit → Offset × Size),
        SpecList.sortByKey [(Size.ZERO, innerTy, (Except.ok () : WfM Unit))] f =
        [(Size.ZERO, innerTy, Except.ok ())] := fun _ => rfl
    let step : (x : Offset × Ty × WfM Unit) →
        x ∈ [(Size.ZERO, innerTy, (Except.ok () : WfM Unit))] → Size → WfM (ForInStep Size) :=
      fun (offset, ty, wfAction) _ last_end => do
        wfAction
        ensureWfPure (offset ≥ last_end) "Type::Tuple: overlapping fields"
        let some lay := ty.layout? T | throwWf "Type::Tuple: invalid field layout"
        let .Sized fsz _ := lay | throwWf "Type::Tuple: unsized field type in head"
        Pure.pure (ForInStep.yield (offset + fsz))
    have hloop : List.forIn'.loop (m := WfM) [(Size.ZERO, innerTy, (Except.ok () : WfM Unit))]
        step [(Size.ZERO, innerTy, (Except.ok () : WfM Unit))] Size.ZERO ⟨[], rfl⟩ = .ok sz := by
      unfold List.forIn'.loop
      have hadd0 : Size.ZERO + sz = sz := by cases sz; exact congrArg Size.mk (Nat.zero_add _)
      have hdec0 : (!decide (Size.ZERO ≥ Size.ZERO)) = false := by simp [Size.ZERO]; exact Nat.le_refl 0
      simp only [step, Bind.bind, Except.bind, Pure.pure, Except.pure, ensureWfPure, hdec0,
        Bool.false_eq_true, ↓reduceIte, hlay, hadd0]; rfl
    unfold ucTupleTy Ty.checkWf
    rw [hfields, h_in_wf]; dsimp only; rw [hsort]
    change (do
      let last_end ← List.forIn'.loop (m := WfM) [(Size.ZERO, innerTy, (Except.ok () : WfM Unit))]
        step [(Size.ZERO, innerTy, (Except.ok () : WfM Unit))] Size.ZERO ⟨[], rfl⟩
      Ty.checkUnsizedFieldWf T prog none
      TupleHeadLayout.checkWf T thl
      ensureWfPure (decide (thl.«end» ≥ last_end))
        "Type::Tuple: size of fields is bigger than the end of the sized head"
      if thl.packed_align.isSome = true then
        ensureWfPure (none : Option Ty).isSome "Type::Tuple: meaningless packed align for sized tuple"
      (do
        let some layout := (Ty.Tuple [(Size.ZERO, innerTy)] thl none).layout? T | throwWf "Type: invalid layout"
        layout.checkWf T prog
        layout.checkAligned
        ensureWfPure (layout.metaKind == (Ty.Tuple [(Size.ZERO, innerTy)] thl none).metaKind)
          "Type::meta_kind() must match the Type::layout()'s kind")) = .ok ()
    rw [hloop]; dsimp only
    have huc_lay' : (Ty.Tuple [(Size.ZERO, innerTy)] thl none).layout? T = some (.Sized sz al) := huc_lay
    have hge_end : decide (thl.«end» ≥ sz) = true := by
      rw [decide_eq_true_iff]; change sz.raw ≤ sz.raw; exact Nat.le_refl _
    simp only [thl, Ty.checkUnsizedFieldWf, TupleHeadLayout.checkWf, ensureWfPure, hvsz,
      hge_end, Option.isSome_none, Bool.not_true, Bool.false_eq_true, ↓reduceIte,
      Bind.bind, Except.bind, Pure.pure, Except.pure, huc_lay', LayoutStrategy.checkWf,
      LayoutStrategy.checkAligned, LayoutStrategy.metaKind, Ty.metaKind,
      beq_iff_eq.mpr hmod, beq_self_eq_true]
  rw [Ty.Wf, hchk]; rfl

theorem ucTupleTy_hasNoSafePtrs (innerTy : Ty) (sz : Size) (al : Align) :
    (ucTupleTy innerTy sz al).hasNoSafePtrs = innerTy.hasNoSafePtrs := by
  simp [ucTupleTy, Ty.hasNoSafePtrs, Ty.hasNoSafePtrsFields]

omit [InvGS_gen hlc GF] [LLBCBaseGS GF] in
private theorem live_place_pts_raw_cast_layout_mp (env : GlobalEnv (BasicMem T)) (p : MrPlace) (dq : DFrac)
    (bs : SpecList ByteVal) (ty₁ ty₂ : Ty) (sz : Size) (al : Align)
    (h1 : ty₁.layout? T = some (.Sized sz al)) (h2 : ty₂.layout? T = some (.Sized sz al)) :
    live_place_pts_raw T env p dq bs ty₁ ⊢@{IProp GF} live_place_pts_raw T env p dq bs ty₂ := by
  have hl2 : ty₂.layout T = .ret (.Sized sz al) := Ty.layout_eq_ret_of_layout? T ty₂ (.Sized sz al) h2
  unfold live_place_pts_raw
  iintro ⟨%id, %kind, %ba, %asz, %aal, %off, %sz', %al', %hp, #Hi, Hsl⟩
  have h : sz' = sz ∧ al' = al := by have h' := hp.2.2.2.1; rw [h1] at h'; cases h'; exact ⟨rfl, rfl⟩
  obtain ⟨rfl, rfl⟩ := h
  iexists id, kind, ba, asz, aal, off, sz', al'
  isplitr; · ipureintro; exact ⟨hp.1, hp.2.1, hp.2.2.1, h2, hl2, hp.2.2.2.2.2⟩
  iframe Hi Hsl

omit [InvGS_gen hlc GF] [LLBCBaseGS GF] in
theorem live_place_pts_raw_cast_layout (env : GlobalEnv (BasicMem T)) (p : MrPlace) (dq : DFrac)
    (bs : SpecList ByteVal) (ty₁ ty₂ : Ty) (sz : Size) (al : Align)
    (h1 : ty₁.layout? T = some (.Sized sz al)) (h2 : ty₂.layout? T = some (.Sized sz al)) :
    live_place_pts_raw T env p dq bs ty₁ ⊣⊢@{IProp GF} live_place_pts_raw T env p dq bs ty₂ :=
  ⟨live_place_pts_raw_cast_layout_mp env p dq bs ty₁ ty₂ sz al h1 h2,
   live_place_pts_raw_cast_layout_mp env p dq bs ty₂ ty₁ sz al h2 h1⟩

omit [InvGS_gen hlc GF] [LLBCBaseGS GF] in
private theorem place_meta_cast_layout_mp (p : MrPlace) (ty₁ ty₂ : Ty) (id : AllocId) (off : Offset)
    (sz : Size) (al : Align)
    (h1 : ty₁.layout? T = some (.Sized sz al)) (h2 : ty₂.layout? T = some (.Sized sz al)) :
    place_meta T p ty₁ id off ⊢@{IProp GF} place_meta T p ty₂ id off := by
  have hl2 : ty₂.layout T = .ret (.Sized sz al) := Ty.layout_eq_ret_of_layout? T ty₂ (.Sized sz al) h2
  unfold place_meta
  iintro ⟨%kind, %ba, %asz, %aal, %sz', %al', %hp, #Hi⟩
  have h : sz' = sz ∧ al' = al := by have h' := hp.2.2.2.1; rw [h1] at h'; cases h'; exact ⟨rfl, rfl⟩
  obtain ⟨rfl, rfl⟩ := h
  iexists kind, ba, asz, aal, sz', al'
  isplitr; · ipureintro; exact ⟨hp.1, hp.2.1, hp.2.2.1, h2, hl2, hp.2.2.2.2.2⟩
  iexact Hi

omit [InvGS_gen hlc GF] [LLBCBaseGS GF] in
theorem place_meta_cast_layout (p : MrPlace) (ty₁ ty₂ : Ty) (id : AllocId) (off : Offset)
    (sz : Size) (al : Align)
    (h1 : ty₁.layout? T = some (.Sized sz al)) (h2 : ty₂.layout? T = some (.Sized sz al)) :
    place_meta T p ty₁ id off ⊣⊢@{IProp GF} place_meta T p ty₂ id off :=
  ⟨place_meta_cast_layout_mp p ty₁ ty₂ id off sz al h1 h2,
   place_meta_cast_layout_mp p ty₂ ty₁ id off sz al h2 h1⟩

omit [InvGS_gen hlc GF] [LLBCBaseGS GF] in
theorem live_place_pts_raw_placeOffset_zero (env : GlobalEnv (BasicMem T)) (p : MrPlace) (dq : DFrac)
    (bs : SpecList ByteVal) (ty : Ty) :
    live_place_pts_raw T env (placeOffset p Size.ZERO) dq bs ty ⊣⊢@{IProp GF}
      live_place_pts_raw T env p dq bs ty := by
  unfold live_place_pts_raw
  simp only [placeOffset_aligned, placeOffset_provenance, placeOffset_addr, Size.ZERO, Size.bytes]
  have hzero : p.ptr.thin_pointer.addr + Int.ofNat 0 = p.ptr.thin_pointer.addr := Int.add_zero _
  rw [hzero]
  exact .rfl

omit [InvGS_gen hlc GF] [LLBCBaseGS GF] in
theorem place_meta_placeOffset_zero (p : MrPlace) (ty : Ty) (id : AllocId) (off : Offset) :
    place_meta T (placeOffset p Size.ZERO) ty id off ⊣⊢@{IProp GF} place_meta T p ty id off := by
  unfold place_meta
  simp only [placeOffset_aligned, placeOffset_provenance, placeOffset_addr, Size.ZERO, Size.bytes]
  rw [show p.ptr.thin_pointer.addr + Int.ofNat 0 = p.ptr.thin_pointer.addr from Int.add_zero _]
  exact .rfl

omit [InvGS_gen hlc GF] [LLBCBaseGS GF] in
theorem live_place_pts_raw_iff_slice_local (env : GlobalEnv (BasicMem T)) (p : MrPlace) (dq : DFrac)
    (bs : SpecList ByteVal) (ty : Ty) (sz : Size) (al : Align)
    (hlay : ty.layout? T = some (.Sized sz al)) :
    live_place_pts_raw T env p dq bs ty ⊣⊢@{IProp GF}
      iprop(∃ id off, place_meta T p ty id off ∗ ⌜bs.length = sz.bytesNat⌝ ∗
        live_slice_pts (T := T) id off dq bs) := by
  unfold live_place_pts_raw place_meta; rw [hlay]
  isplit
  · iintro ⟨%id, %kind, %ba, %asz, %aal, %off, %sz', %al', %hp, #Hi, Hsl⟩
    have h : sz' = sz ∧ al' = al := by have h' := hp.2.2.2.1; cases h'; exact ⟨rfl, rfl⟩
    obtain ⟨rfl, rfl⟩ := h
    iexists id, off
    isplitr
    · iexists kind, ba, asz, aal, sz', al'
      isplitr
      · ipureintro; exact ⟨hp.1, hp.2.1, hp.2.2.1, rfl, hp.2.2.2.2.1, hp.2.2.2.2.2.1⟩
      · iexact Hi
    isplitr
    · ipureintro; exact hp.2.2.2.2.2.2
    · iexact Hsl
  · iintro ⟨%id, %off, ⟨%kind, %ba, %asz, %aal, %sz', %al', %hp, #Hi⟩, %hlen, Hsl⟩
    have h : sz' = sz ∧ al' = al := by have h' := hp.2.2.2.1; cases h'; exact ⟨rfl, rfl⟩
    obtain ⟨rfl, rfl⟩ := h
    iexists id, kind, ba, asz, aal, off, sz', al'
    isplitr; · ipureintro; exact ⟨hp.1, hp.2.1, hp.2.2.1, rfl, hp.2.2.2.2.1, hp.2.2.2.2.2, hlen⟩
    iframe Hi Hsl

omit [InvGS_gen hlc GF] [LLBCBaseGS GF] in
theorem live_place_pts_placeOffset_zero (env : GlobalEnv (BasicMem T)) (p : MrPlace) (dq : DFrac)
    (mv : MrValue) (ty : Ty) :
    live_place_pts T env (placeOffset p Size.ZERO) dq mv ty ⊣⊢@{IProp GF}
      live_place_pts T env p dq mv ty := by
  unfold live_place_pts
  isplit <;> iintro ⟨%bs, %hdec, Hraw, Hv⟩ <;> iexists bs <;> (isplitr; · ipureintro; exact hdec) <;>
    isplitl [Hraw]
  · iapply (live_place_pts_raw_placeOffset_zero env p dq bs ty).mp; iexact Hraw
  · iexact Hv
  · iapply (live_place_pts_raw_placeOffset_zero env p dq bs ty).mpr; iexact Hraw
  · iexact Hv

omit [InvGS_gen hlc GF] [LLBCBaseGS GF] in
theorem ucTupleTy_val_valid_iff (env : GlobalEnv (BasicMem T)) (mv : MrValue)
    (innerTy : Ty) (sz : Size) (al : Align) :
    val_valid T env (.Tuple [mv]) (ucTupleTy innerTy sz al) ⊣⊢@{IProp GF}
      val_valid T env mv innerTy := by
  simp only [ucTupleTy, val_valid, tuple_fields_valid, SpecList.len]
  isplit
  · iintro ⟨_, Hv, _⟩; iexact Hv
  · iintro Hv; isplitr; · ipureintro; rfl
    isplitl [Hv]; · iexact Hv
    · itrivial

omit [LLBCBaseGS GF] in
theorem ucTupleTy_checkValueDerefLang [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF]
    (SpawnOblig : ThreadId → Thread (BasicMem T) → IProp GF)
    (TermPost : TerminationInfo → IProp GF) (Ms : CoPset) (tid : ThreadId)
    (env : GlobalEnv (BasicMem T)) (mv : MrValue) (innerTy : Ty) (sz : Size) (al : Align)
    (D : IProp GF) (Φ : Unit → IProp GF)
    (h : D ⊢@{IProp GF} WPi (embedLangStep tid (env.checkValueDerefLang mv innerTy).run) @>
      langH T SpawnOblig NoErrPost; Ms {{ Φ }}) :
    D ⊢@{IProp GF} WPi (embedLangStep tid
      (env.checkValueDerefLang (.Tuple [mv]) (ucTupleTy innerTy sz al)).run) @>
      langH T SpawnOblig TermPost; Ms {{ Φ }} := by
  unfold ucTupleTy
  iapply (iwp_checkValueDerefLang_tuple SpawnOblig TermPost tid env [mv] [(Size.ZERO, innerTy)]
    { «end» := sz, align := al, packed_align := none })
  iapply (iwp_checkTupleFieldsDerefLang_cons SpawnOblig TermPost tid env mv [] Size.ZERO innerTy []
    D (Φ ()) (Φ ()) h)
  iintro HΦ
  iapply (iwp_checkTupleFieldsDerefLang_nil SpawnOblig TermPost tid env (Φ ()))
  iexact HΦ

private theorem ucTupleTy_gaps_zero (innerTy : Ty) (sz : Size) (al : Align)
    (hlay : innerTy.layout? T = some (.Sized sz al))
    (hmod : sz.bytes % al.bytes = 0) :
    ∀ g ∈ tuplePaddingGaps T { «end» := sz, align := al, packed_align := none } [(Size.ZERO, innerTy)],
      g.2.bytesNat = 0 := by
  have hl : ({ «end» := sz, align := al, packed_align := none } : TupleHeadLayout).headSizeAndAlign.1 = sz := by
    have h := ucTupleTy_layout? (T := T) innerTy sz al hmod
    unfold ucTupleTy Ty.layout? at h
    exact congrArg (fun x => match x with | some (.Sized s _) => s | _ => Size.ZERO) h
  intro g hg
  unfold tuplePaddingGaps tupleFieldIntervals at hg
  rw [hl] at hg
  simp only [List.map_cons, List.map_nil, hlay] at hg
  have hmem := complementGaps_mem_bounded sz [(Size.ZERO, sz)]
    (fun iv hiv => by simp at hiv; subst hiv; simp [Size.ZERO])
    (List.pairwise_singleton _ _) g hg
  rcases hmem with ⟨hle, hdisj⟩
  have h1 := hdisj (Size.ZERO, sz) (by simp)
  change g.1.raw + g.2.raw ≤ 0 ∨ 0 + sz.raw ≤ g.1.raw at h1
  change g.1.raw + g.2.raw ≤ sz.raw at hle
  change g.2.raw = 0
  omega

omit [Target T] [InvGS_gen hlc GF] [LLBCBaseGS GF] in
private theorem gaps_zero_emp (id : AllocId) (off : Offset) (dq : DFrac) :
    ∀ gs : List (Offset × Size), (∀ g ∈ gs, g.2.bytesNat = 0) →
      ([∗list] g ∈ gs,
        ∃ pad_bs : List ByteVal, ⌜pad_bs.length = g.2.bytesNat⌝ ∗
          live_slice_pts (T := T) id ⟨off.bytesNat + g.1.bytesNat⟩ dq pad_bs) ⊣⊢@{IProp GF} emp
  | [], _ => BigSepL.bigSepL_nil (PROP := IProp GF)
  | g :: gs, hzero => by
    have hg0 : g.2.bytesNat = 0 := hzero g (by simp)
    have ih := gaps_zero_emp id off dq gs (fun g' hg' => hzero g' (by simp [hg']))
    rw [BigSepL.bigSepL_cons.to_eq]
    isplit
    · iintro _; itrivial
    · iintro _
      isplitr
      · iexists []; isplitr; · ipureintro; exact hg0.symm
        iapply (live_slice_pts_nil id ⟨off.bytesNat + g.1.bytesNat⟩ dq).mpr; itrivial
      · iapply ih.mpr; itrivial

omit [InvGS_gen hlc GF] [LLBCBaseGS GF] in
theorem ucTupleTy_live_place_pts_iff (env : GlobalEnv (BasicMem T)) (p : MrPlace) (dq : DFrac)
    (mv : MrValue) (innerTy : Ty) (sz : Size) (al : Align)
    (hwf : innerTy.Wf T env.prog) (hlay : innerTy.layout? T = some (.Sized sz al)) :
    live_place_pts T env p dq (.Tuple [mv]) (ucTupleTy innerTy sz al) ⊣⊢@{IProp GF}
      live_place_pts T env p dq mv innerTy := by
  have hmod := Ty.wf_layout_sized_aligned T env.prog innerTy sz al hwf hlay
  have huc_wf := ucTupleTy_wf (T := T) innerTy sz al hwf hlay
  have huc_lay := ucTupleTy_layout? (T := T) innerTy sz al hmod
  have hgaps_zero := ucTupleTy_gaps_zero (T := T) innerTy sz al hlay hmod
  have haligned : al.isAligned p.ptr.thin_pointer.addr = true →
      ∀ f ∈ [(Size.ZERO, innerTy)], ∀ fsz fal, f.2.layout? T = some (.Sized fsz fal) →
      fal.isAligned (p.ptr.thin_pointer.addr + f.1.bytes) = true := by
    intro hal f hf fsz fal hfl
    simp only [List.mem_singleton] at hf; subst hf; rw [hlay] at hfl; cases hfl
    simpa [Size.ZERO, Size.bytes] using hal
  have huc_def : ucTupleTy innerTy sz al =
      Ty.Tuple [(Size.ZERO, innerTy)] { «end» := sz, align := al, packed_align := none } none := rfl
  unfold ucTupleTy
  isplit
  · iintro Hpts
    icases live_place_pts_extract_layout env p dq (.Tuple [mv])
        (Ty.Tuple [(Size.ZERO, innerTy)] { «end» := sz, align := al, packed_align := none } none) $$ Hpts with
      ⟨%sz', %al', ⟨%hlay', _, %hal, _⟩, Hpts⟩
    change (ucTupleTy innerTy sz al).layout? T = _ at hlay'
    rw [huc_lay] at hlay'; cases hlay'
    icases (live_place_pts_tuple_split env p dq [mv] [(Size.ZERO, innerTy)]
        { «end» := sz, align := al, packed_align := none } huc_wf (haligned hal)).mp $$ Hpts with
      ⟨%id, %off, _, _, Hfields, _⟩
    icases (BigSepL2.bigSepL2_cons (PROP := IProp GF)).mp $$ Hfields with ⟨Hf0, _⟩
    iapply (live_place_pts_placeOffset_zero env p dq mv innerTy).mp; iexact Hf0
  · iintro Hpts
    icases live_place_pts_extract_layout env p dq mv innerTy $$ Hpts with
      ⟨%sz', %al', ⟨%hlay', _, %hal, _⟩, Hpts⟩
    rw [hlay] at hlay'; cases hlay'
    icases live_place_pts_decode env p dq mv innerTy $$ Hpts with ⟨%bs, %hdec, Hraw, Hv⟩
    icases (live_place_pts_raw_iff_slice_local env p dq bs innerTy sz al hlay).mp $$ Hraw with
      ⟨%id, %off, #Hm_in, %hlen, Hsl⟩
    ihave #Hm_uc := (place_meta_cast_layout p innerTy (ucTupleTy innerTy sz al) id off sz al hlay huc_lay).mp $$ Hm_in
    irevert Hm_uc; rw [huc_def]; iintro #Hm_uc
    iapply (live_place_pts_tuple_split env p dq [mv] [(Size.ZERO, innerTy)]
      { «end» := sz, align := al, packed_align := none } huc_wf (haligned hal)).mpr
    iexists id, off; isplitr; · iexact Hm_uc
    isplitr
    · ipureintro; rfl
    isplitl [Hsl Hv]
    · rw [BigSepL2.bigSepL2_cons.to_eq, BigSepL2.bigSepL2_nil.to_eq]
      isplitl [Hsl Hv]
      · iapply (live_place_pts_placeOffset_zero env p dq mv innerTy).mpr
        unfold live_place_pts; iexists bs
        isplitr
        · ipureintro; exact hdec
        isplitl [Hsl]
        · iapply (live_place_pts_raw_iff_slice_local env p dq bs innerTy sz al hlay).mpr
          iexists id, off; isplitr; · iexact Hm_in
          isplitr; · ipureintro; exact hlen
          iexact Hsl
        · iexact Hv
      · itrivial
    · iapply (gaps_zero_emp id off dq _ hgaps_zero).mpr; itrivial

end TransparentUcHelpers

/-- Layout configuration for `#![no_std]` `SpinMutex<T>` over Layer-3 `SemCtx.empty`.
    Supports both direct `UnsafeCell` fields and 1-field `#[repr(transparent)]` wrappers
    (`AtomicU32` / `AtomicBool` lock word, optional `UnsafeCell` wrapper on `data`). -/
structure SpinMutexLayoutCfg (T : Type) [Target T] {GF : BundledGFunctors} {hlc : HasLC}
    [InvGS_gen hlc GF] [BasicMemGS T GF] [LLBCBaseGS GF]
    {Eff : _root_.ITree.Effect.{0}} (pc : ProgCtx T) (H_T : HiTyRel T GF Eff pc) where
  lkTy          : Ty
  lkInnerTy     : Ty
  lkSz          : Size
  lkAl          : Align
  lkWrapped     : Bool
  hlk_wf        : lkTy.Wf T pc.env.prog
  hlk_lay       : lkTy.layout? T = some (.Sized lkSz lkAl)
  hlk_inner_lay : lkInnerTy.layout? T = some (.Sized lkSz lkAl)
  hlk_noSafe    : lkTy.hasNoSafePtrs = true
  lkValOfBool   : Bool → MrValue
  hlk_val_valid : ∀ b, ⊢@{IProp GF} val_valid T pc.env (lkValOfBool b) lkTy
  hlk_val_inj   : ∀ {b₁ b₂}, lkValOfBool b₁ = lkValOfBool b₂ → b₁ = b₂
  dtTy          : Ty
  dtInnerTy     : Ty
  dtSz          : Size
  dtAl          : Align
  dtWrapped     : Bool
  hdt_wf        : dtTy.Wf T pc.env.prog
  hdt_lay       : dtTy.layout? T = some (.Sized dtSz dtAl)
  hdt_inner_lay : dtInnerTy.layout? T = some (.Sized dtSz dtAl)
  hT_lay        : H_T.semInterp.resolvedTy.ty.layout? T = some (.Sized dtSz dtAl)
  dtWrapMv      : MrValue → MrValue
  dtUnwrapMv?   : MrValue → Option MrValue
  hdt_wrap_unwrap : ∀ inner, dtUnwrapMv? (dtWrapMv inner) = some inner
  hdt_unwrap_wrap : ∀ mv inner, dtUnwrapMv? mv = some inner → mv = dtWrapMv inner
  hdt_wrap_inj  : ∀ {inner₁ inner₂}, dtWrapMv inner₁ = dtWrapMv inner₂ → inner₁ = inner₂
  hdt_live_pts_iff : ∀ p dq inner,
    live_place_pts T pc.env p dq (dtWrapMv inner) dtTy ⊣⊢@{IProp GF}
      live_place_pts T pc.env p dq inner H_T.semInterp.resolvedTy.ty
  hdt_val_valid_iff : ∀ inner,
    val_valid T pc.env (dtWrapMv inner) dtTy ⊣⊢@{IProp GF}
      val_valid T pc.env inner H_T.semInterp.resolvedTy.ty
  hdt_check_deref : ∀ [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF]
    (SpawnOblig : ThreadId → Thread (BasicMem T) → IProp GF)
    (Ms : CoPset) (tid : ThreadId)
    (inner : MrValue) (D : IProp GF) (Φ : Unit → IProp GF),
    (D ⊢@{IProp GF} WPi (embedLangStep tid (pc.env.checkValueDerefLang inner H_T.semInterp.resolvedTy.ty).run) @>
      langH T SpawnOblig NoErrPost; Ms {{ Φ }}) →
    D ⊢@{IProp GF} WPi (embedLangStep tid (pc.env.checkValueDerefLang (dtWrapMv inner) dtTy).run) @>
      langH T SpawnOblig NoErrPost; Ms {{ Φ }}
  off_lk        : Offset
  off_dt        : Offset
  head          : TupleHeadLayout
  rty           : ResolvedTy
  hrty_ty       : rty.ty = .Tuple [(off_lk, lkTy), (off_dt, dtTy)] head none
  hrty_wf       : LLBC.Poly.ResolvedTyWf T pc.env.prog rty
  hrty_ns       : rty.isCycleStub = false
  hrty_sized    : rty.pointee.layout.isSized = true
  hrty_freeze   : rty.pointee.freeze = false
  hfield_align  : lkAl ≤ head.align ∧ lkAl.isAligned off_lk.bytes = true ∧
                  dtAl ≤ head.align ∧ dtAl.isAligned off_dt.bytes = true

namespace SpinMutexLayoutCfg

variable {T : Type} [Target T] {GF : BundledGFunctors} {hlc : HasLC}
  [InvGS_gen hlc GF] [BasicMemGS T GF] [LLBCBaseGS GF]
  {Eff : _root_.ITree.Effect.{0}} {pc : ProgCtx T} {H_T : HiTyRel T GF Eff pc}

/-- Decodable lock-word predicate matching `bs_lk` against `b : Bool`. -/
def lkDecodesBool (cfg : SpinMutexLayoutCfg T pc H_T) (bs : List ByteVal) (b : Bool) : Prop :=
  bs.length = cfg.lkSz.bytesNat ∧
  OptionT.run (cfg.lkTy.decode T bs) = ITree.ret (some (cfg.lkValOfBool b))

/-- Decodable data-field predicate matching `bs_dt` against `(mv_dt, inner_mv)`. -/
def ucDecodes (cfg : SpinMutexLayoutCfg T pc H_T) (bs : List ByteVal)
    (mv_dt inner_mv : MrValue) : Prop :=
  bs.length = cfg.dtSz.bytesNat ∧
  OptionT.run (cfg.dtTy.decode T bs) = ITree.ret (some mv_dt) ∧
  cfg.dtUnwrapMv? mv_dt = some inner_mv

theorem lkDecodesBool_inj (cfg : SpinMutexLayoutCfg T pc H_T) {bs : List ByteVal} {b₁ b₂ : Bool}
    (h1 : cfg.lkDecodesBool bs b₁) (h2 : cfg.lkDecodesBool bs b₂) : b₁ = b₂ := by
  have heq : OptionT.run (cfg.lkTy.decode T bs) = ITree.ret (some (cfg.lkValOfBool b₁)) := h1.2
  rw [h2.2] at heq
  exact cfg.hlk_val_inj (Option.some.inj (ITree.ret.inj heq)).symm

theorem ucDecodes_inj (cfg : SpinMutexLayoutCfg T pc H_T) {bs : List ByteVal}
    {mv₁ mv₂ inner₁ inner₂ : MrValue}
    (h1 : cfg.ucDecodes bs mv₁ inner₁) (h2 : cfg.ucDecodes bs mv₂ inner₂) :
    mv₁ = mv₂ ∧ inner₁ = inner₂ := by
  have heq : OptionT.run (cfg.dtTy.decode T bs) = ITree.ret (some mv₁) := h1.2.1
  rw [h2.2.1] at heq
  have hmv : mv₁ = mv₂ := (Option.some.inj (ITree.ret.inj heq)).symm
  subst hmv
  have h3 := h1.2.2
  rw [h2.2.2] at h3
  exact ⟨rfl, (Option.some.inj h3).symm⟩

theorem ucDecodes_of_wrap (cfg : SpinMutexLayoutCfg T pc H_T) {bs : List ByteVal} {inner : MrValue}
    (hlen : bs.length = cfg.dtSz.bytesNat)
    (hdec : OptionT.run (cfg.dtTy.decode T bs) = ITree.ret (some (cfg.dtWrapMv inner))) :
    cfg.ucDecodes bs (cfg.dtWrapMv inner) inner :=
  ⟨hlen, hdec, cfg.hdt_wrap_unwrap inner⟩

theorem ucDecodes_eq_wrap (cfg : SpinMutexLayoutCfg T pc H_T) {bs : List ByteVal}
    {mv inner : MrValue} (h : cfg.ucDecodes bs mv inner)
    (hdec : OptionT.run (cfg.dtTy.decode T bs) = ITree.ret (some (cfg.dtWrapMv inner))) :
    mv = cfg.dtWrapMv inner := by
  have heq := h.2.1
  rw [hdec] at heq
  exact (Option.some.inj (ITree.ret.inj heq)).symm

theorem sizedFields_aligned (cfg : SpinMutexLayoutCfg T pc H_T) (p : MrPlace)
    (hal : cfg.head.align.isAligned p.ptr.thin_pointer.addr = true) :
    ∀ f ∈ [(cfg.off_lk, cfg.lkTy), (cfg.off_dt, cfg.dtTy)], ∀ fsz fal,
      f.2.layout? T = some (.Sized fsz fal) →
      fal.isAligned (p.ptr.thin_pointer.addr + f.1.bytes) = true := by
  intro f hf fsz fal hfl
  simp only [List.mem_cons, List.mem_nil_iff, _root_.or_false] at hf
  rcases hf with rfl | rfl
  · rw [cfg.hlk_lay] at hfl; cases hfl
    have hdvd : cfg.lkAl.bytes ∣ cfg.off_lk.bytes := by
      have h1 := cfg.hfield_align.2.1
      simp only [Align.isAligned, beq_iff_eq] at h1
      exact Int.dvd_of_emod_eq_zero h1
    exact Align.isAligned_add_of_le_of_dvd cfg.hfield_align.1 hal hdvd
  · rw [cfg.hdt_lay] at hfl; cases hfl
    have hdvd : cfg.dtAl.bytes ∣ cfg.off_dt.bytes := by
      have h1 := cfg.hfield_align.2.2.2
      simp only [Align.isAligned, beq_iff_eq] at h1
      exact Int.dvd_of_emod_eq_zero h1
    exact Align.isAligned_add_of_le_of_dvd cfg.hfield_align.2.2.1 hal hdvd

theorem tuple_wf (cfg : SpinMutexLayoutCfg T pc H_T) :
    (Ty.Tuple [(cfg.off_lk, cfg.lkTy), (cfg.off_dt, cfg.dtTy)] cfg.head none).Wf T pc.env.prog := by
  rw [← cfg.hrty_ty]; exact cfg.hrty_wf.ty_wf

theorem tuple_layout? (cfg : SpinMutexLayoutCfg T pc H_T) :
    cfg.rty.ty.layout? T = some (.Sized cfg.head.headSizeAndAlign.1 cfg.head.align) := by
  rw [cfg.hrty_ty]; rfl

theorem lk_live_pts_val_valid (cfg : SpinMutexLayoutCfg T pc H_T) (b : Bool) :
    ⊢@{IProp GF} val_valid T pc.env (cfg.lkValOfBool b) cfg.lkTy := cfg.hlk_val_valid b

end SpinMutexLayoutCfg

end SpinMutexMetaAndLayout

/-! ## Section 2: Layer-3 `spinMutexSemTyInterp` & Generic `SpinMutexSemBridge` -/

section SpinMutexLayer3

variable {T : Type} [Target T] {GF : BundledGFunctors} {hlc : HasLC}
  [InvGS_gen hlc GF] [BasicMemGS T GF] [LLBCBaseGS GF]
  {Eff : _root_.ITree.Effect.{0}} {pc : ProgCtx T} {H_T : HiTyRel T GF Eff pc}

private theorem copset_union_sub_left {A B C : CoPset} (h : A ∪ B ⊆ C) : A ⊆ C :=
  fun x hx => h x ((LawfulSet.mem_union).mpr (Or.inl hx))

private theorem copset_union_sub_right {A B C : CoPset} (h : A ∪ B ⊆ C) : B ⊆ C :=
  fun x hx => h x ((LawfulSet.mem_union).mpr (Or.inr hx))

private theorem copset_subset_union {A B C : CoPset} (hA : A ⊆ C) (hB : B ⊆ C) : A ∪ B ⊆ C :=
  fun x hx => ((LawfulSet.mem_union).mp hx).elim (hA x) (hB x)

omit [InvGS_gen hlc GF] [LLBCBaseGS GF] in
private theorem false_entails_sm {P : IProp GF} : iprop(⌜False⌝) ⊢@{IProp GF} P := by iintro %hf; cases hf

omit [InvGS_gen hlc GF] [LLBCBaseGS GF] in
private theorem fractional_false_sm : Fractional (PROP := IProp GF) (fun _ => iprop(⌜False⌝)) := by
  constructor; intro _ _; isplit
  · iintro %hf; cases hf
  · iintro ⟨%hf, _⟩; ipureintro; exact hf

omit [InvGS_gen hlc GF] [LLBCBaseGS GF] in
private theorem split_timeless_false_sm (P : LLBCThreadId → Qp → IProp GF)
    (hP : ∀ γt q, P γt q ⊢@{IProp GF} ⌜False⌝) :
    ∃ (Spine : IProp GF) (Core : Qp → IProp GF),
      Persistent (PROP := IProp GF) Spine ∧ Fractional (PROP := IProp GF) Core ∧
      (∀ q, Timeless (PROP := IProp GF) (Core q)) ∧
      (∀ γt q, P γt q ⊣⊢@{IProp GF} Spine ∗ Core q) := by
  refine ⟨iprop(⌜False⌝), fun _ => iprop(emp), inferInstance, inferInstance, fun _ => inferInstance, fun γt q => ?_⟩
  isplit
  · iintro H
    isplitl [H]
    · iapply (hP γt q); iexact H
    · itrivial
  · iintro ⟨%hf, _⟩; cases hf

/-- Layer-3 `ownPlace` for an `UnsafeCell` field (direct or 1-field wrapped). -/
def ucFieldOwnPlace (wrapped : Bool) (pc : ProgCtx T) (wrapTy innerTy : Ty) (sz : Size)
    (p : MrPlace) (v : LLBCVal) : IProp GF :=
  match v with
  | .bot => live_place_pts_uninit T pc.env p (.own 1) wrapTy
  | .loanMut ℓ | .loanShr ℓ _ => iprop(ℓ ↦addr p)
  | _ =>
    match unwrapUcOwn? wrapped v with
    | some (cid, bs) =>
      let body := iprop(⌜bs.length = sz.bytesNat⌝ ∗
        live_place_pts_raw T pc.env (if wrapped then placeOffset p Size.ZERO else p) (.own 1) bs innerTy ∗
        pcellAuth cid (some bs) ∗ (∃ q_idle, pcellPark cid 1 q_idle))
      if wrapped then iprop(∃ id off, place_meta T p wrapTy id off ∗ body) else body
    | none => iprop(⌜False⌝)

/-- Layer-3 `shrPlace` for an `UnsafeCell` field (direct or 1-field wrapped). -/
def ucFieldShrPlace (wrapped : Bool) (_pc : ProgCtx T) (wrapTy innerTy : Ty) (sz : Size)
    (q : Qp) (p : MrPlace) (u : LLBCVal) : IProp GF :=
  match unwrapUcShr? wrapped u with
  | some (cid, γ_sh) =>
    let core : IProp GF :=
      iprop(∃ id off kind ba asz aal,
        ⌜sz.bytesNat > 0 → asz.bytesNat > 0⌝ ∗
        place_meta T (if wrapped then placeOffset p Size.ZERO else p) innerTy id off ∗
        alloc_info (T := T) id kind ba asz aal ∗
        (if h : asz.bytesNat > 0 then
          alloc_alive_nat T id kind asz (.own q) (qp_nat_inv asz.bytesNat h) sz.bytesNat else emp) ∗
        pcellInv (hlc := hlc) T id off sz.bytesNat cid γ_sh ∗ CancelableInvariant.own γ_sh q)
    if wrapped then iprop(∃ id₀ off₀, place_meta T p wrapTy id₀ off₀ ∗ core) else core
  | none => iprop(⌜False⌝)

/-- Unshare mask for an `UnsafeCell` field (`↑(pcellN .@ cid)`). -/
def ucFieldUnshareMask (wrapped : Bool) (u : LLBCVal) : CoPset :=
  match unwrapUcShr? wrapped u with | some (cid, _) => ↑(pcellN .@ cid) | none => ∅

theorem ucFieldUnshareMask_sub (wrapped : Bool) (u : LLBCVal) :
    ucFieldUnshareMask wrapped u ⊆ ↑syncN := by
  unfold ucFieldUnshareMask
  cases unwrapUcShr? wrapped u with | none => exact LawfulSet.empty_subset | some p => exact pcellN_cid_sub_syncN p.1

theorem ucFieldOwnPlace_iff_raw (wrapped : Bool) (pc : ProgCtx T) (wrapTy innerTy : Ty)
    (sz : Size) (al : Align)
    (hw1 : wrapTy.layout? T = some (.Sized sz al)) (hw2 : innerTy.layout? T = some (.Sized sz al))
    (p : MrPlace) (cid : CellId) (bs : List ByteVal) :
    ucFieldOwnPlace wrapped pc wrapTy innerTy sz p (wrapUcOwn wrapped cid bs) ⊣⊢@{IProp GF}
      iprop(⌜bs.length = sz.bytesNat⌝ ∗ live_place_pts_raw T pc.env p (.own 1) bs wrapTy ∗
        pcellAuth cid (some bs) ∗ (∃ q_idle, pcellPark cid 1 q_idle)) := by
  have hcast : ∀ p', live_place_pts_raw (GF := GF) T pc.env p' (.own 1) bs innerTy ⊣⊢
      live_place_pts_raw T pc.env p' (.own 1) bs wrapTy :=
    fun p' => live_place_pts_raw_cast_layout pc.env p' (.own 1) bs innerTy wrapTy sz al hw2 hw1
  cases wrapped
  · dsimp only [ucFieldOwnPlace, wrapUcOwn, unwrapUcOwn?]; simp only [Bool.false_eq_true, ↓reduceIte]
    isplit <;> iintro ⟨%hlen, Hraw, Hauth, Hpark⟩ <;> (isplitr; · ipureintro; exact hlen)
    · isplitr [Hauth Hpark]
      · iapply (hcast p).mp; iexact Hraw
      · iframe Hauth Hpark
    · isplitr [Hauth Hpark]
      · iapply (hcast p).mpr; iexact Hraw
      · iframe Hauth Hpark
  · dsimp only [ucFieldOwnPlace, wrapUcOwn, unwrapUcOwn?]; simp only [↓reduceIte]
    isplit
    · iintro ⟨%id, %off, _, %hlen, Hraw, Hauth, Hpark⟩
      isplitr; · ipureintro; exact hlen
      isplitr [Hauth Hpark]
      · iapply (hcast p).mp; iapply (live_place_pts_raw_placeOffset_zero pc.env p (.own 1) bs innerTy).mp; iexact Hraw
      · iframe Hauth Hpark
    · iintro ⟨%hlen, Hraw, Hauth, Hpark⟩
      icases (live_place_pts_raw_iff_slice_local pc.env p (.own 1) bs wrapTy sz al hw1).mp $$ Hraw with
        ⟨%id, %off, #Hm, _, Hsl⟩
      iexists id, off; isplitr; · iexact Hm
      isplitr; · ipureintro; exact hlen
      isplitr [Hauth Hpark]
      · iapply (live_place_pts_raw_placeOffset_zero pc.env p (.own 1) bs innerTy).mpr
        iapply (hcast p).mpr; iapply (live_place_pts_raw_iff_slice_local pc.env p (.own 1) bs wrapTy sz al hw1).mpr
        iexists id, off; isplitr; · iexact Hm
        isplitr; · ipureintro; exact hlen
        iexact Hsl
      · iframe Hauth Hpark

omit [Target T] [InvGS_gen hlc GF] [BasicMemGS T GF] [LLBCBaseGS GF] in
private theorem fractional_of_split_timeless (P : Qp → IProp GF)
    (Spine : IProp GF) (Core : Qp → IProp GF)
    (_ : Persistent (PROP := IProp GF) Spine) (hF : Fractional (PROP := IProp GF) Core)
    (hEq : ∀ q, P q ⊣⊢@{IProp GF} Spine ∗ Core q) :
    Fractional (PROP := IProp GF) P := by
  constructor; intro q₁ q₂; isplit
  · iintro H
    icases (hEq (q₁ + q₂)).mp $$ H with ⟨#HS, HC⟩
    icases (hF.fractional q₁ q₂).mp $$ HC with ⟨HC1, HC2⟩
    isplitl [HC1]
    · iapply (hEq q₁).mpr; iframe HS HC1
    · iapply (hEq q₂).mpr; iframe HS HC2
  · iintro ⟨H1, H2⟩
    icases (hEq q₁).mp $$ H1 with ⟨#HS, HC1⟩
    icases (hEq q₂).mp $$ H2 with ⟨_, HC2⟩
    iapply (hEq (q₁ + q₂)).mpr
    isplitr; · iexact HS
    iapply (hF.fractional q₁ q₂).mpr; iframe HC1 HC2

omit [InvGS_gen hlc GF] [LLBCBaseGS GF] in
private theorem alloc_alive_nat_dite_iff (id : AllocId) (kind : AllocationKind) (asz : Size)
    (q : Qp) (sz : Size) (hpos : sz.bytesNat > 0 → asz.bytesNat > 0) :
    (if h : asz.bytesNat > 0 then
      alloc_alive_nat T id kind asz (.own q) (qp_nat_inv asz.bytesNat h) sz.bytesNat else emp) ⊣⊢@{IProp GF}
      alloc_alive_nat T id kind asz (.own q) (qp_nat_inv_default asz.bytesNat) sz.bytesNat := by
  by_cases hasz : asz.bytesNat > 0
  · rw [dite_eq_left_of_eq_true (eq_true hasz), qp_nat_inv_default_pos asz.bytesNat hasz]; exact .rfl
  · have hsz0 : sz.bytesNat = 0 := by have h := mt hpos hasz; omega
    rw [dite_eq_right_iff.mpr fun h => absurd h hasz, hsz0]
    exact (alloc_alive_nat_zero id kind asz (.own q) _).symm

private theorem ucField_core_split_timeless (_pc : ProgCtx T) (innerTy : Ty) (sz : Size)
    (p : MrPlace) (cid : CellId) (γ_sh : GName) :
    ∃ (Spine : IProp GF) (Core : Qp → IProp GF),
      Persistent (PROP := IProp GF) Spine ∧ Fractional (PROP := IProp GF) Core ∧
      (∀ q, Timeless (PROP := IProp GF) (Core q)) ∧
      (∀ q,
        iprop(∃ id off kind ba asz aal,
          ⌜sz.bytesNat > 0 → asz.bytesNat > 0⌝ ∗ place_meta T p innerTy id off ∗
          alloc_info (T := T) id kind ba asz aal ∗
          (if h : asz.bytesNat > 0 then
            alloc_alive_nat T id kind asz (.own q) (qp_nat_inv asz.bytesNat h) sz.bytesNat else emp) ∗
          pcellInv (hlc := hlc) T id off sz.bytesNat cid γ_sh ∗
          CancelableInvariant.own γ_sh q) ⊣⊢@{IProp GF} Spine ∗ Core q) := by
  let Spine : IProp GF := iprop(∃ id off kind ba asz aal,
    ⌜sz.bytesNat > 0 → asz.bytesNat > 0⌝ ∗ place_meta T p innerTy id off ∗
    alloc_info (T := T) id kind ba asz aal ∗ pcellInv (hlc := hlc) T id off sz.bytesNat cid γ_sh)
  let Core : Qp → IProp GF := fun q => iprop(∃ id off kind ba asz aal,
    ⌜sz.bytesNat > 0 → asz.bytesNat > 0⌝ ∗ place_meta T p innerTy id off ∗
    alloc_info (T := T) id kind ba asz aal ∗
    alloc_alive_nat T id kind asz (.own q) (qp_nat_inv_default asz.bytesNat) sz.bytesNat ∗
    CancelableInvariant.own γ_sh q)
  have hF : Fractional (PROP := IProp GF) Core := by
    constructor; intro q₁ q₂; isplit
    · iintro ⟨%id, %off, %kind, %ba, %asz, %aal, %hpos, #Hm, #Hi, Hal, Ho⟩
      icases (CancelableInvariant.instFractionalOwn γ_sh).fractional q₁ q₂ |>.mp $$ Ho with ⟨Ho1, Ho2⟩
      have hal_sp : alloc_alive_nat T id kind asz (.own (q₁ + q₂)) (qp_nat_inv_default asz.bytesNat) sz.bytesNat ⊢@{IProp GF}
          alloc_alive_nat T id kind asz (.own q₁) (qp_nat_inv_default asz.bytesNat) sz.bytesNat ∗
          alloc_alive_nat T id kind asz (.own q₂) (qp_nat_inv_default asz.bytesNat) sz.bytesNat := by
        by_cases hsz : sz.bytesNat > 0
        · simp only [(alloc_alive_nat_pos id kind asz _ _ sz.bytesNat hsz).to_eq, scaleDFrac_own_add]
          exact (alloc_alive_op_iff id kind asz _ _).mp
        · have hsz0 : sz.bytesNat = 0 := by omega
          simp only [hsz0, (alloc_alive_nat_zero id kind asz _ _).to_eq]; iintro _; isplitl [] <;> itrivial
      ihave ⟨Ha1, Ha2⟩ := hal_sp $$ Hal
      isplitl [Ha1 Ho1] <;> (iexists id, off, kind, ba, asz, aal; isplitr; · { ipureintro; exact hpos })
      · iframe Hm Hi Ha1 Ho1
      · iframe Hm Hi Ha2 Ho2
    · iintro ⟨⟨%id₁, %off₁, %k₁, %ba₁, %asz₁, %aal₁, %hpos, #Hm1, #Hi1, Ha1, Ho1⟩,
              ⟨%id₂, %off₂, %k₂, %ba₂, %asz₂, %aal₂, _, #Hm2, #Hi2, Ha2, Ho2⟩⟩
      ihave %hmEq := place_meta_agree T p innerTy id₁ id₂ off₁ off₂ $$ Hm1 Hm2; obtain ⟨rfl, rfl⟩ := hmEq
      ihave %hiEq := alloc_info_agree (T := T) id₁ k₁ k₂ ba₁ ba₂ asz₁ asz₂ aal₁ aal₂ $$ Hi1 Hi2
      obtain ⟨rfl, rfl, rfl, rfl⟩ := hiEq
      iexists id₁, off₁, k₁, ba₁, asz₁, aal₁
      isplitr; · ipureintro; exact hpos
      isplitr; · iexact Hm1
      isplitr; · iexact Hi1
      isplitl [Ha1 Ha2]
      · by_cases hsz : sz.bytesNat > 0
        · simp only [(alloc_alive_nat_pos id₁ k₁ asz₁ _ _ sz.bytesNat hsz).to_eq, scaleDFrac_own_add]
          iapply (alloc_alive_op_iff id₁ k₁ asz₁ _ _).mpr; iframe Ha1 Ha2
        · have hsz0 : sz.bytesNat = 0 := by omega
          simp only [hsz0, (alloc_alive_nat_zero id₁ k₁ asz₁ _ _).to_eq]; itrivial
      iapply (CancelableInvariant.instFractionalOwn γ_sh).fractional q₁ q₂ |>.mpr; iframe Ho1 Ho2
  have hT : ∀ q, Timeless (PROP := IProp GF) (Core q) := fun q => by
    dsimp only [Core]
    haveI : ∀ id kind (asz : Size), Timeless (PROP := IProp GF)
        (alloc_alive_nat T id kind asz (.own q) (qp_nat_inv_default asz.bytesNat) sz.bytesNat) := fun id k a => by
      unfold alloc_alive_nat; split <;> infer_instance
    infer_instance
  refine ⟨Spine, Core, inferInstance, hF, hT, fun q => ?_⟩
  isplit
  · iintro ⟨%id, %off, %kind, %ba, %asz, %aal, %hpos, #Hm, #Hi, Hal, #Hinv, Ho⟩
    isplitr [Hal Ho]
    · iexists id, off, kind, ba, asz, aal; isplitr; · { ipureintro; exact hpos }; iframe Hm Hi Hinv
    · iexists id, off, kind, ba, asz, aal
      isplitr; · ipureintro; exact hpos
      isplitr; · iexact Hm
      isplitr; · iexact Hi
      isplitl [Hal]; · (iapply (alloc_alive_nat_dite_iff (T := T) (GF := GF) id kind asz q sz hpos).mp; iexact Hal)
      · iexact Ho
  · iintro ⟨⟨%id₁, %off₁, %k₁, %ba₁, %asz₁, %aal₁, %hpos, #Hm1, #Hi1, #Hinv⟩,
            ⟨%id₂, %off₂, %k₂, %ba₂, %asz₂, %aal₂, _, #Hm2, #Hi2, Hal, Ho⟩⟩
    ihave %hmEq := place_meta_agree T p innerTy id₁ id₂ off₁ off₂ $$ Hm1 Hm2; obtain ⟨rfl, rfl⟩ := hmEq
    ihave %hiEq := alloc_info_agree (T := T) id₁ k₁ k₂ ba₁ ba₂ asz₁ asz₂ aal₁ aal₂ $$ Hi1 Hi2
    obtain ⟨rfl, rfl, rfl, rfl⟩ := hiEq
    iexists id₁, off₁, k₁, ba₁, asz₁, aal₁
    isplitr; · ipureintro; exact hpos
    isplitr; · iexact Hm1
    isplitr; · iexact Hi1
    isplitl [Hal]; · (iapply (alloc_alive_nat_dite_iff (T := T) (GF := GF) id₁ k₁ asz₁ q sz hpos).mpr; iexact Hal)
    · iframe Hinv Ho

theorem ucFieldShrPlace_split_timeless (wrapped : Bool) (pc : ProgCtx T) (wrapTy innerTy : Ty)
    (sz : Size) (p : MrPlace) (u : LLBCVal) :
    ∃ (Spine : IProp GF) (Core : Qp → IProp GF),
      Persistent (PROP := IProp GF) Spine ∧ Fractional (PROP := IProp GF) Core ∧
      (∀ q, Timeless (PROP := IProp GF) (Core q)) ∧
      (∀ q, ucFieldShrPlace wrapped pc wrapTy innerTy sz q p u ⊣⊢@{IProp GF} Spine ∗ Core q) := by
  unfold ucFieldShrPlace
  cases unwrapUcShr? wrapped u with
  | none =>
    refine ⟨iprop(⌜False⌝), fun _ => iprop(emp), inferInstance, inferInstance,
      fun _ => inferInstance, fun _ => ?_⟩
    exact BI.sep_emp.symm
  | some p' =>
    rcases p' with ⟨cid, γ_sh⟩
    obtain ⟨S, C, hP, hF, hT, hEq⟩ :=
      ucField_core_split_timeless (T := T) (GF := GF) pc innerTy sz
        (if wrapped then placeOffset p Size.ZERO else p) cid γ_sh
    cases wrapped
    · simp only [Bool.false_eq_true, ↓reduceIte] at hEq ⊢; exact ⟨S, C, hP, hF, hT, hEq⟩
    · simp only [↓reduceIte] at hEq ⊢
      refine ⟨iprop((∃ id₀ off₀, place_meta T p wrapTy id₀ off₀) ∗ S), C, inferInstance, hF, hT, fun q => ?_⟩
      isplit
      · iintro ⟨%id₀, %off₀, #Hm₀, Hc⟩
        icases (hEq q).mp $$ Hc with ⟨#HS, HC⟩
        isplitr [HC]
        · isplitr
          · iexists id₀, off₀; iexact Hm₀
          · iexact HS
        · iexact HC
      · iintro ⟨⟨⟨%id₀, %off₀, #Hm₀⟩, #HS⟩, HC⟩
        iexists id₀, off₀; isplitr; · iexact Hm₀
        iapply (hEq q).mpr; iframe HS HC

theorem ucFieldShrPlace_fractional (wrapped : Bool) (pc : ProgCtx T) (wrapTy innerTy : Ty)
    (sz : Size) (p : MrPlace) (u : LLBCVal) :
    Fractional (PROP := IProp GF) (fun q => ucFieldShrPlace wrapped pc wrapTy innerTy sz q p u) := by
  obtain ⟨S, C, _, hF, _, hEq⟩ := ucFieldShrPlace_split_timeless (GF := GF) wrapped pc wrapTy innerTy sz p u
  exact fractional_of_split_timeless _ S C inferInstance hF hEq

private theorem ucField_share_mk (wrapped : Bool) (pc : ProgCtx T) (wrapTy innerTy : Ty)
    (sz : Size) (p : MrPlace) (cid : CellId) (g : GName)
    (id : AllocId) (off : Offset) (kind : AllocationKind) (ba : Address) (asz : Size) (aal : Align)
    (hpos_imp : sz.bytesNat > 0 → asz.bytesNat > 0) :
    place_meta T p wrapTy id off -∗
      place_meta T (if wrapped then placeOffset p Size.ZERO else p) innerTy id off -∗
      alloc_info (T := T) id kind ba asz aal -∗
      (if h : asz.bytesNat > 0 then
        alloc_alive_nat T id kind asz (.own 1) (qp_nat_inv asz.bytesNat h) sz.bytesNat else emp) -∗
      pcellInv (hlc := hlc) T id off sz.bytesNat cid g -∗
      CancelableInvariant.own (GF := GF) g 1 -∗
      ucFieldShrPlace wrapped pc wrapTy innerTy sz 1 p (wrapUcShr wrapped cid g) := by
  iintro #Hm_wrap #Hm_in #Hi Hal #Hinv Hown
  unfold ucFieldShrPlace; rw [unwrapUcShr?_wrapUcShr]
  cases wrapped
  · simp only [Bool.false_eq_true, ↓reduceIte]
    iexists id, off, kind, ba, asz, aal; isplitr; · ipureintro; exact hpos_imp
    iframe Hm_in Hi Hal Hinv Hown
  · simp only [↓reduceIte]
    iexists id, off; isplitr; · iexact Hm_wrap
    iexists id, off, kind, ba, asz, aal; isplitr; · ipureintro; exact hpos_imp
    iframe Hm_in Hi Hal Hinv Hown

theorem ucField_share (wrapped : Bool) (pc : ProgCtx T) (wrapTy innerTy : Ty)
    (sz : Size) (al : Align)
    (hw1 : wrapTy.layout? T = some (.Sized sz al))
    (hw2 : innerTy.layout? T = some (.Sized sz al))
    (p : MrPlace) (cid : CellId) (bs : List ByteVal) (E : CoPset) :
    ucFieldOwnPlace wrapped pc wrapTy innerTy sz p (wrapUcOwn wrapped cid bs) ⊢@{IProp GF}
      |={E}=> ∃ γ_sh : GName,
        ucFieldShrPlace wrapped pc wrapTy innerTy sz 1 p (wrapUcShr wrapped cid γ_sh) := by
  iintro Hown
  icases (ucFieldOwnPlace_iff_raw wrapped pc wrapTy innerTy sz al hw1 hw2 p cid bs).mp $$ Hown with
    ⟨%hlen, Hraw, Hauth, Hpark⟩
  icases (live_place_pts_raw_iff_slice_local pc.env p (.own 1) bs wrapTy sz al hw1).mp $$ Hraw with
    ⟨%id, %off, #hm_wrap, _, Hlive⟩
  have hm_in_pf : place_meta T p wrapTy id off ⊢@{IProp GF}
      place_meta T (if wrapped then placeOffset p Size.ZERO else p) innerTy id off := by
    iintro #Hm
    cases wrapped
    · simp only [Bool.false_eq_true, ↓reduceIte]
      iapply (place_meta_cast_layout p wrapTy innerTy id off sz al hw1 hw2).mp; iexact Hm
    · simp only [↓reduceIte]
      iapply (place_meta_placeOffset_zero p innerTy id off).mpr
      iapply (place_meta_cast_layout p wrapTy innerTy id off sz al hw1 hw2).mp; iexact Hm
  ihave #hm_in := hm_in_pf $$ hm_wrap
  ihave #hm_copy := hm_wrap
  iunfold place_meta at hm_copy
  icases hm_copy with ⟨%kind, %ba, %asz, %aal, %_, %_, _, #Hi⟩
  by_cases hpos : sz.bytesNat > 0
  · have hbs_pos : bs.length > 0 := hlen ▸ hpos
    icases (live_slice_pts_to_raw_and_alive id off (.own 1) bs hbs_pos).mp $$ Hlive with
      ⟨%k', %ba', %asz', %aal', %hasz, #Hi', Hslice, Hal⟩
    ihave %heq := alloc_info_agree (T := T) id kind k' ba ba' asz asz' aal aal' $$ Hi Hi'
    obtain ⟨rfl, rfl, rfl, rfl⟩ := heq
    have hq : qpMulNat bs.length hbs_pos (qp_nat_inv_default asz.bytesNat) =
        qpMulNat sz.bytesNat hpos (qp_nat_inv asz.bytesNat hasz) := by
      rw [qp_nat_inv_default_pos asz.bytesNat hasz]; ext; simp [qpMulNat_val, hlen]
    irevert Hal; rw [hq]; iintro Hal
    have hlen_pf : ⊢@{IProp GF} ⌜bs.length = sz.bytesNat⌝ := BI.pure_intro hlen
    ihave Hlen := hlen_pf
    imod (pcell_share (T := T) (GF := GF) (hlc := hlc) (E := E) (id := id) (off := off)
        (len := sz.bytesNat) (cid := cid) (bs := bs)) $$ Hslice Hlen Hauth Hpark with ⟨%γ_sh, #Hinv, Hcinv_own⟩
    imodintro; iexists γ_sh
    iapply ucField_share_mk wrapped pc wrapTy innerTy sz p cid γ_sh id off kind ba asz aal (fun _ => hasz)
      $$ hm_wrap hm_in Hi [Hal] Hinv Hcinv_own
    rw [dite_eq_left_of_eq_true (eq_true hasz),
      (alloc_alive_nat_pos id kind asz (.own 1) (qp_nat_inv asz.bytesNat hasz) sz.bytesNat hpos).to_eq]
    iexact Hal
  · have hz : sz.bytesNat = 0 := by omega
    have hbs0 : bs = [] := List.length_eq_zero_iff.mp (hlen.trans hz)
    subst hbs0
    have hslice_pf : ⊢@{IProp GF} alloc_slice_pts (T := T) id off (.own 1) [] := by unfold alloc_slice_pts; itrivial
    have hlen_pf : ⊢@{IProp GF} ⌜([] : List ByteVal).length = sz.bytesNat⌝ := BI.pure_intro hlen
    ihave Hslice := hslice_pf; ihave Hlen := hlen_pf
    imod (pcell_share (T := T) (GF := GF) (hlc := hlc) (E := E) (id := id) (off := off)
        (len := sz.bytesNat) (cid := cid) (bs := [])) $$ Hslice Hlen Hauth Hpark with ⟨%γ_sh, #Hinv, Hcinv_own⟩
    imodintro; iexists γ_sh
    iapply ucField_share_mk wrapped pc wrapTy innerTy sz p cid γ_sh id off kind ba asz aal (fun hb => absurd hb hpos)
      $$ hm_wrap hm_in Hi [] Hinv Hcinv_own
    iapply (alloc_alive_nat_dite_iff id kind asz 1 sz (fun hb => absurd hb hpos)).mpr
    rw [hz]; iapply (alloc_alive_nat_zero id kind asz (.own 1) _).mpr; itrivial

theorem ucField_unshare (wrapped : Bool) (pc : ProgCtx T) (wrapTy innerTy : Ty)
    (sz : Size) (al : Align)
    (hw1 : wrapTy.layout? T = some (.Sized sz al))
    (hw2 : innerTy.layout? T = some (.Sized sz al))
    (p : MrPlace) (cid : CellId) (γ_sh : GName) (E : CoPset)
    (hsub : ↑(pcellN .@ cid) ⊆ E) :
    ucFieldShrPlace wrapped pc wrapTy innerTy sz 1 p (wrapUcShr wrapped cid γ_sh) ⊢@{IProp GF}
      |={E}=> ∃ bs : List ByteVal,
        ucFieldOwnPlace wrapped pc wrapTy innerTy sz p (wrapUcOwn wrapped cid bs) := by
  iintro Hshr
  have hcore : ucFieldShrPlace wrapped pc wrapTy innerTy sz 1 p (wrapUcShr wrapped cid γ_sh) ⊢@{IProp GF}
      ∃ id off kind ba asz aal,
        ⌜sz.bytesNat > 0 → asz.bytesNat > 0⌝ ∗
        place_meta T (if wrapped then placeOffset p Size.ZERO else p) innerTy id off ∗
        alloc_info (T := T) id kind ba asz aal ∗
        (if h : asz.bytesNat > 0 then
          alloc_alive_nat T id kind asz (.own 1) (qp_nat_inv asz.bytesNat h) sz.bytesNat else emp) ∗
        pcellInv (hlc := hlc) T id off sz.bytesNat cid γ_sh ∗ CancelableInvariant.own γ_sh 1 := by
    unfold ucFieldShrPlace; rw [unwrapUcShr?_wrapUcShr]
    cases wrapped
    · simp only [Bool.false_eq_true, ↓reduceIte]; exact .rfl
    · simp only [↓reduceIte]; iintro ⟨%id₀, %off₀, _, Hc⟩; iexact Hc
  icases hcore $$ Hshr with ⟨%id, %off, %kind, %ba, %asz, %aal, %hpos_imp, #Hm, #Hi, Hal, #Hinv, Hown⟩
  imod (pcell_unshare_at (T := T) (GF := GF) (hlc := hlc) (E := E) (id := id) (off := off)
      (len := Size.bytesNat sz) (cid := cid) (γ_sh := γ_sh) hsub) $$ Hinv Hown with ⟨%bs, %hlen, Hslice, Hauth, Hpark⟩
  imodintro; iexists bs
  iapply (ucFieldOwnPlace_iff_raw wrapped pc wrapTy innerTy sz al hw1 hw2 p cid bs).mpr
  isplitr; · ipureintro; exact hlen
  isplitr [Hauth Hpark]
  · have hm_wrap_pf : place_meta T (if wrapped then placeOffset p Size.ZERO else p) innerTy id off ⊢@{IProp GF}
        place_meta T p wrapTy id off := by
      iintro #Hm
      iapply (place_meta_cast_layout p innerTy wrapTy id off sz al hw2 hw1).mp
      cases wrapped
      · simp only [Bool.false_eq_true, ↓reduceIte] at *; iexact Hm
      · simp only [↓reduceIte] at *; iapply (place_meta_placeOffset_zero p innerTy id off).mp; iexact Hm
    ihave #hm_wrap := hm_wrap_pf $$ Hm
    iapply (live_place_pts_raw_iff_slice_local pc.env p (.own 1) bs wrapTy sz al hw1).mpr
    iexists id, off; isplitr; · iexact hm_wrap
    isplitr; · ipureintro; exact hlen
    by_cases hpos : sz.bytesNat > 0
    · have hasz : asz.bytesNat > 0 := hpos_imp hpos
      have hbs_pos : bs.length > 0 := by omega
      irevert Hal
      rw [dite_eq_left_of_eq_true (eq_true hasz),
        (alloc_alive_nat_pos id kind asz (.own 1) (qp_nat_inv asz.bytesNat hasz) sz.bytesNat hpos).to_eq]
      iintro Hal
      have hq : qpMulNat sz.bytesNat hpos (qp_nat_inv asz.bytesNat hasz) =
          qpMulNat bs.length hbs_pos (qp_nat_inv_default asz.bytesNat) := by
        rw [qp_nat_inv_default_pos asz.bytesNat hasz]; ext; simp [qpMulNat_val, hlen]
      iapply (live_slice_pts_to_raw_and_alive id off (.own 1) bs hbs_pos).mpr
      iexists kind, ba, asz, aal; isplitr; · ipureintro; exact hasz
      isplitr; · iexact Hi
      isplitl [Hslice]; · iexact Hslice
      rw [← hq]; iexact Hal
    · have hz : sz.bytesNat = 0 := by omega
      have hbs0 : bs = [] := List.length_eq_zero_iff.mp (hlen.trans hz)
      subst hbs0; iapply (live_slice_pts_nil id off (.own 1)).mpr; itrivial
  · iframe Hauth Hpark

theorem ucFieldOwnPlace_pcellAuth_agree (wrapped : Bool) (pc : ProgCtx T) (wrapTy innerTy : Ty)
    (sz : Size) (al : Align)
    (hw1 : wrapTy.layout? T = some (.Sized sz al))
    (hw2 : innerTy.layout? T = some (.Sized sz al))
    (p : MrPlace) (cid : CellId) (bs bs' : List ByteVal) :
    ucFieldOwnPlace (GF := GF) wrapped pc wrapTy innerTy sz p (wrapUcOwn wrapped cid bs) -∗
      pcellFrag cid (some bs') -∗
      ⌜bs = bs'⌝ ∗
        ucFieldOwnPlace (GF := GF) wrapped pc wrapTy innerTy sz p (wrapUcOwn wrapped cid bs) ∗
        pcellFrag cid (some bs') := by
  iintro Hown Hfrag
  icases (ucFieldOwnPlace_iff_raw wrapped pc wrapTy innerTy sz al hw1 hw2 p cid bs).mp $$ Hown with
    ⟨%hlen, Hraw, Hauth, Hpark⟩
  icases pcellAuth_frag_agree $$ Hauth Hfrag with %heq
  injection heq with hbs
  isplitr; · ipureintro; exact hbs
  isplitr [Hfrag]
  · iapply (ucFieldOwnPlace_iff_raw wrapped pc wrapTy innerTy sz al hw1 hw2 p cid bs).mpr
    isplitr; · ipureintro; exact hlen
    iframe Hraw Hauth Hpark
  · iexact Hfrag

/-- 2-state physical swap invariant for a non-atomic data `&UnsafeCell<T>` on `(id, off, len)`:
    stores full `live_slice_pts id off (.own 1) bs` (both `alloc_slice_pts` and `alloc_alive`)
    in the idle branch so checkout at any fraction `q : Qp` yields full `live_place_pts (.own 1)`. -/
def P_pcellLive (T : Type) [Target T] {GF : BundledGFunctors} [BasicMemGS T GF] [LLBCBaseGS GF]
    (id : AllocId) (off : Offset) (len : Nat) (cid : CellId) (γ_sh : GName) : IProp GF :=
  iprop(
    (∃ bs : List ByteVal, ⌜bs.length = len⌝ ∗
      live_slice_pts (T := T) id off (.own 1) bs ∗
      pcellAuth cid (some bs) ∗
      (∃ q_idle, pcellPark cid 1 q_idle)) ∨
    (∃ q_p : Qp,
      pcellAuth cid none ∗
      pcellFrag cid none ∗
      CancelableInvariant.own γ_sh q_p ∗
      pcellPark cid (1 : Qp).half q_p)
  )

/-- Cancelable invariant wrapping `P_pcellLive` at namespace `pcellN .@ cid`. -/
def pcellLiveInv (T : Type) [Target T] {GF : BundledGFunctors}
    [InvGS_gen hlc GF] [BasicMemGS T GF] [LLBCBaseGS GF]
    (id : AllocId) (off : Offset) (len : Nat) (cid : CellId) (γ_sh : GName) : IProp GF :=
  CancelableInvariant.cinv (pcellN .@ cid) γ_sh (P_pcellLive T id off len cid γ_sh)

omit [InvGS_gen hlc GF] in
instance instTimelessP_pcellLive (id : AllocId) (off : Offset) (len : Nat) (cid : CellId) (γ_sh : GName) :
    Timeless (PROP := IProp GF) (P_pcellLive T id off len cid γ_sh) := by
  unfold P_pcellLive; infer_instance

instance instPersistentPcellLiveInv (id : AllocId) (off : Offset) (len : Nat) (cid : CellId) (γ_sh : GName) :
    Persistent (PROP := IProp GF) (pcellLiveInv (hlc := hlc) T id off len cid γ_sh) := by
  unfold pcellLiveInv; infer_instance

/-- Share an owned `live_slice_pts` into `pcellLiveInv T id off len cid γ_sh` at any mask `E`. -/
theorem pcellLive_share {E : CoPset} {id : AllocId} {off : Offset} {len : Nat} {cid : CellId}
    {bs : List ByteVal} :
    ⊢@{IProp GF} live_slice_pts (T := T) id off (.own 1) bs -∗
      ⌜bs.length = len⌝ -∗
      pcellAuth cid (some bs) -∗
      (∃ q_idle, pcellPark cid 1 q_idle) ={E}=∗
      ∃ γ_sh, pcellLiveInv (hlc := hlc) T id off len cid γ_sh ∗ CancelableInvariant.own γ_sh 1 := by
  iintro Hsl %hlen Hauth ⟨%q_idle, Hpark⟩
  imod CancelableInvariant.alloc_strong (fun _ => True) PredInfinite.true E (pcellN .@ cid)
    with ⟨%γ_sh, _, Hown, Halloc⟩
  imod Halloc $$ %(P_pcellLive T id off len cid γ_sh) [Hsl Hauth Hpark] with Hcinv
  · inext; unfold P_pcellLive; ileft; iexists bs; iframe Hsl Hauth
    isplitr; · ipureintro; exact hlen
    iexists q_idle; iexact Hpark
  imodintro; iexists γ_sh; unfold pcellLiveInv; iframe Hcinv Hown

/-- Unshare `pcellLiveInv` in 0 steps at `↑(pcellN .@ cid) ⊆ E` using `CancelableInvariant.own γ_sh 1`. -/
theorem pcellLive_unshare_at {E : CoPset} {id : AllocId} {off : Offset} {len : Nat}
    {cid : CellId} {γ_sh : GName} (hsub : ↑(pcellN .@ cid) ⊆ E) :
    ⊢@{IProp GF} pcellLiveInv (hlc := hlc) T id off len cid γ_sh -∗
      CancelableInvariant.own γ_sh 1 ={E}=∗
      ∃ bs : List ByteVal, ⌜bs.length = len⌝ ∗
        live_slice_pts (T := T) id off (.own 1) bs ∗
        pcellAuth cid (some bs) ∗
        (∃ q_idle, pcellPark cid 1 q_idle) := by
  unfold pcellLiveInv
  iintro #Hcinv Hown1
  imod CancelableInvariant.acc_strong E (pcellN .@ cid) γ_sh 1 (P_pcellLive T id off len cid γ_sh) hsub
    $$ Hcinv Hown1 with ⟨HP, Hown1, Hclose⟩
  iunfold P_pcellLive at HP
  icases HP with (>⟨%bs, %hlen, Hsl, Hauth, ⟨%q_idle, Hpark⟩⟩ | >⟨%q_p, -, -, Hown_p, -⟩)
  · imod Hclose $$ %(E \ ↑(pcellN .@ cid)) [Hown1] with -
    · iright; iexact Hown1
    rw [LawfulSet.subset_union_diff hsub]
    imodintro; iexists bs; iframe Hsl Hauth
    isplitr; · ipureintro; exact hlen
    iexists q_idle; iexact Hpark
  · iexfalso; iapply CancelableInvariant.own_one_l $$ Hown1 Hown_p

/-- 0-step physical checkout from `pcellLiveInv` at any fraction `q : Qp`, handing out
    `live_slice_pts id off (.own 1) bs ∗ pcellCheckedOut cid γ_sh q`. -/
theorem pcellLive_checkout {E : CoPset} {id : AllocId} {off : Offset} {len : Nat}
    {cid : CellId} {γ_sh : GName} {q : Qp} {bs : List ByteVal}
    (hsub : ↑(pcellN .@ cid) ⊆ E) :
    ⊢@{IProp GF} pcellLiveInv (hlc := hlc) T id off len cid γ_sh -∗
      CancelableInvariant.own γ_sh q -∗
      pcellFrag cid (some bs) ={E}=∗
      ⌜bs.length = len⌝ ∗
        live_slice_pts (T := T) id off (.own 1) bs ∗
        pcellCheckedOut cid γ_sh q := by
  unfold pcellLiveInv
  iintro #Hcinv Hown Hfrag
  icases (CancelableInvariant.instFractionalOwn (GF := GF) γ_sh).fractional q.half q.half |>.mp
    $$ [Hown] with ⟨Hown_inv, Hown_keep⟩
  · rw [Qp.half_add_half]; iexact Hown
  imod CancelableInvariant.acc hsub $$ Hcinv Hown_inv with ⟨HP, Hown_inv, Hclose⟩
  iunfold P_pcellLive at HP
  icases HP with (>⟨%bs₀, %hlen, Hsl, Hauth, ⟨%q_idle, Hpark⟩⟩ | >⟨%q_p, Hauth_none, -, -, -⟩)
  · icases pcellAuth_frag_agree $$ Hauth Hfrag with %heq
    injection heq with heq_bs; subst heq_bs
    imod pcellAuth_frag_update none $$ Hauth Hfrag with ⟨Hauth', Hfrag'⟩
    imod pcellPark_update (q_new := q.half) $$ Hpark with ⟨Hpark_inv, Hpark_keep⟩
    imod Hclose $$ [Hauth' Hfrag' Hown_inv Hpark_inv] with -
    · inext; unfold P_pcellLive; iright; iexists q.half
      iframe Hauth' Hfrag' Hown_inv Hpark_inv
    imodintro
    isplitr; · ipureintro; exact hlen
    isplitl [Hsl]; · iexact Hsl
    unfold pcellCheckedOut; iframe Hpark_keep Hown_keep
  · iexfalso; icases pcellAuth_frag_agree $$ Hauth_none Hfrag with %hbad; cases hbad

/-- 0-step physical checkin back into `pcellLiveInv` at any fraction `q : Qp`. -/
theorem pcellLive_checkin {E : CoPset} {id : AllocId} {off : Offset} {len : Nat}
    {cid : CellId} {γ_sh : GName} {q : Qp} {bs' : List ByteVal}
    (hsub : ↑(pcellN .@ cid) ⊆ E) :
    ⊢@{IProp GF} pcellLiveInv (hlc := hlc) T id off len cid γ_sh -∗
      ⌜bs'.length = len⌝ -∗
      live_slice_pts (T := T) id off (.own 1) bs' -∗
      pcellCheckedOut cid γ_sh q ={E}=∗
      pcellFrag cid (some bs') ∗ CancelableInvariant.own γ_sh q := by
  unfold pcellLiveInv pcellCheckedOut
  iintro #Hcinv %hlen Hsl ⟨Hpark_keep, Hown_keep⟩
  imod CancelableInvariant.acc hsub $$ Hcinv Hown_keep with ⟨HP, Hown_keep, Hclose⟩
  iunfold P_pcellLive at HP
  icases HP with (>⟨%bs₀, -, -, -, ⟨%q_idle, Hpark_bad⟩⟩ | >⟨%q_p, Hauth_none, Hfrag_none, Hown_inv, Hpark_inv⟩)
  · iexfalso; iapply pcellPark_one_l $$ Hpark_bad Hpark_keep
  · icases pcellPark_agree $$ Hpark_inv Hpark_keep with %hq_eq; subst hq_eq
    ihave Hpark_full : pcellPark (GF := GF) cid 1 q.half $$ [Hpark_inv Hpark_keep]
    · have hcomb := pcellPark_combine (GF := GF) (cid := cid)
        (q_f1 := (1 : Qp).half) (q_f2 := (1 : Qp).half) (q_p := q.half)
      rw [Qp.half_add_half] at hcomb; iapply hcomb; iframe
    imod pcellAuth_frag_update (some bs') $$ Hauth_none Hfrag_none with ⟨Hauth', Hfrag'⟩
    imod Hclose $$ [Hsl Hauth' Hpark_full] with -
    · inext; unfold P_pcellLive; ileft; iexists bs'; iframe Hsl Hauth'
      isplitr; · ipureintro; exact hlen
      iexists q.half; iexact Hpark_full
    imodintro; iframe Hfrag'
    have hcombine := (CancelableInvariant.instFractionalOwn (GF := GF) γ_sh).fractional q.half q.half |>.mpr
    rw [Qp.half_add_half] at hcombine
    iapply hcombine; iframe Hown_inv Hown_keep

/-- Layer-3 `shrPlace` for a non-atomic data `UnsafeCell` field (direct or 1-field wrapped),
    wrapping full `live_slice_pts (.own 1)` inside `pcellLiveInv`. -/
def ucLiveFieldShrPlace (wrapped : Bool) (_pc : ProgCtx T) (wrapTy innerTy : Ty) (sz : Size)
    (q : Qp) (p : MrPlace) (u : LLBCVal) : IProp GF :=
  match unwrapUcShr? wrapped u with
  | some (cid, γ_sh) =>
    let core : IProp GF :=
      iprop(∃ id off,
        place_meta T (if wrapped then placeOffset p Size.ZERO else p) innerTy id off ∗
        pcellLiveInv (hlc := hlc) T id off sz.bytesNat cid γ_sh ∗
        CancelableInvariant.own γ_sh q)
    if wrapped then iprop(∃ id₀ off₀, place_meta T p wrapTy id₀ off₀ ∗ core) else core
  | none => iprop(⌜False⌝)

private theorem ucLiveField_core_split_timeless (_pc : ProgCtx T) (innerTy : Ty) (sz : Size)
    (p : MrPlace) (cid : CellId) (γ_sh : GName) :
    ∃ (Spine : IProp GF) (Core : Qp → IProp GF),
      Persistent (PROP := IProp GF) Spine ∧ Fractional (PROP := IProp GF) Core ∧
      (∀ q, Timeless (PROP := IProp GF) (Core q)) ∧
      (∀ q,
        iprop(∃ id off,
          place_meta T p innerTy id off ∗
          pcellLiveInv (hlc := hlc) T id off sz.bytesNat cid γ_sh ∗
          CancelableInvariant.own γ_sh q) ⊣⊢@{IProp GF} Spine ∗ Core q) := by
  let Spine : IProp GF := iprop(∃ id off,
    place_meta T p innerTy id off ∗ pcellLiveInv (hlc := hlc) T id off sz.bytesNat cid γ_sh)
  let Core : Qp → IProp GF := fun q => CancelableInvariant.own γ_sh q
  refine ⟨Spine, Core, inferInstance, CancelableInvariant.instFractionalOwn γ_sh,
    fun _ => inferInstance, fun q => ?_⟩
  isplit
  · iintro ⟨%id, %off, #Hm, #Hinv, Ho⟩
    isplitr [Ho]
    · iexists id, off; iframe Hm Hinv
    · iexact Ho
  · iintro ⟨⟨%id, %off, #Hm, #Hinv⟩, Ho⟩
    iexists id, off; iframe Hm Hinv Ho

theorem ucLiveFieldShrPlace_split_timeless (wrapped : Bool) (pc : ProgCtx T) (wrapTy innerTy : Ty)
    (sz : Size) (p : MrPlace) (u : LLBCVal) :
    ∃ (Spine : IProp GF) (Core : Qp → IProp GF),
      Persistent (PROP := IProp GF) Spine ∧ Fractional (PROP := IProp GF) Core ∧
      (∀ q, Timeless (PROP := IProp GF) (Core q)) ∧
      (∀ q, ucLiveFieldShrPlace wrapped pc wrapTy innerTy sz q p u ⊣⊢@{IProp GF} Spine ∗ Core q) := by
  unfold ucLiveFieldShrPlace
  cases unwrapUcShr? wrapped u with
  | none =>
    refine ⟨iprop(⌜False⌝), fun _ => iprop(emp), inferInstance, inferInstance,
      fun _ => inferInstance, fun _ => BI.sep_emp.symm⟩
  | some p' =>
    rcases p' with ⟨cid, γ_sh⟩
    obtain ⟨S, C, hP, hF, hT, hEq⟩ :=
      ucLiveField_core_split_timeless (T := T) (GF := GF) pc innerTy sz
        (if wrapped then placeOffset p Size.ZERO else p) cid γ_sh
    cases wrapped
    · simp only [Bool.false_eq_true, ↓reduceIte] at hEq ⊢; exact ⟨S, C, hP, hF, hT, hEq⟩
    · simp only [↓reduceIte] at hEq ⊢
      refine ⟨iprop((∃ id₀ off₀, place_meta T p wrapTy id₀ off₀) ∗ S), C, inferInstance, hF, hT, fun q => ?_⟩
      isplit
      · iintro ⟨%id₀, %off₀, #Hm₀, Hc⟩
        icases (hEq q).mp $$ Hc with ⟨#HS, HC⟩
        isplitr [HC]
        · isplitr; · { iexists id₀, off₀; iexact Hm₀ }; iexact HS
        · iexact HC
      · iintro ⟨⟨⟨%id₀, %off₀, #Hm₀⟩, #HS⟩, HC⟩
        iexists id₀, off₀; isplitr; · iexact Hm₀
        iapply (hEq q).mpr; iframe HS HC

theorem ucLiveFieldShrPlace_fractional (wrapped : Bool) (pc : ProgCtx T) (wrapTy innerTy : Ty)
    (sz : Size) (p : MrPlace) (u : LLBCVal) :
    Fractional (PROP := IProp GF) (fun q => ucLiveFieldShrPlace wrapped pc wrapTy innerTy sz q p u) := by
  obtain ⟨S, C, _, hF, _, hEq⟩ := ucLiveFieldShrPlace_split_timeless (GF := GF) wrapped pc wrapTy innerTy sz p u
  exact fractional_of_split_timeless _ S C inferInstance hF hEq

theorem ucLiveField_share (wrapped : Bool) (pc : ProgCtx T) (wrapTy innerTy : Ty)
    (sz : Size) (al : Align)
    (hw1 : wrapTy.layout? T = some (.Sized sz al))
    (hw2 : innerTy.layout? T = some (.Sized sz al))
    (p : MrPlace) (cid : CellId) (bs : List ByteVal) (E : CoPset) :
    ucFieldOwnPlace wrapped pc wrapTy innerTy sz p (wrapUcOwn wrapped cid bs) ⊢@{IProp GF}
      |={E}=> ∃ γ_sh : GName,
        ucLiveFieldShrPlace wrapped pc wrapTy innerTy sz 1 p (wrapUcShr wrapped cid γ_sh) := by
  iintro Hown
  icases (ucFieldOwnPlace_iff_raw wrapped pc wrapTy innerTy sz al hw1 hw2 p cid bs).mp $$ Hown with
    ⟨%hlen, Hraw, Hauth, Hpark⟩
  icases (live_place_pts_raw_iff_slice_local pc.env p (.own 1) bs wrapTy sz al hw1).mp $$ Hraw with
    ⟨%id, %off, #hm_wrap, _, Hlive⟩
  have hm_in_pf : place_meta T p wrapTy id off ⊢@{IProp GF}
      place_meta T (if wrapped then placeOffset p Size.ZERO else p) innerTy id off := by
    iintro #Hm
    cases wrapped
    · simp only [Bool.false_eq_true, ↓reduceIte]
      iapply (place_meta_cast_layout p wrapTy innerTy id off sz al hw1 hw2).mp; iexact Hm
    · simp only [↓reduceIte]
      iapply (place_meta_placeOffset_zero p innerTy id off).mpr
      iapply (place_meta_cast_layout p wrapTy innerTy id off sz al hw1 hw2).mp; iexact Hm
  ihave #hm_in := hm_in_pf $$ hm_wrap
  have hlen_pf : ⊢@{IProp GF} ⌜bs.length = sz.bytesNat⌝ := BI.pure_intro hlen
  ihave Hlen := hlen_pf
  imod (pcellLive_share (T := T) (GF := GF) (hlc := hlc) (E := E) (id := id) (off := off)
      (len := sz.bytesNat) (cid := cid) (bs := bs)) $$ Hlive Hlen Hauth Hpark with ⟨%γ_sh, #Hinv, Hcinv_own⟩
  imodintro; iexists γ_sh
  unfold ucLiveFieldShrPlace; rw [unwrapUcShr?_wrapUcShr]
  cases wrapped
  · simp only [Bool.false_eq_true, ↓reduceIte]; iexists id, off; iframe hm_in Hinv Hcinv_own
  · simp only [↓reduceIte]; iexists id, off; isplitr; · iexact hm_wrap
    iexists id, off; iframe hm_in Hinv Hcinv_own

theorem ucLiveField_unshare (wrapped : Bool) (pc : ProgCtx T) (wrapTy innerTy : Ty)
    (sz : Size) (al : Align)
    (hw1 : wrapTy.layout? T = some (.Sized sz al))
    (hw2 : innerTy.layout? T = some (.Sized sz al))
    (p : MrPlace) (cid : CellId) (γ_sh : GName) (E : CoPset)
    (hsub : ↑(pcellN .@ cid) ⊆ E) :
    ucLiveFieldShrPlace wrapped pc wrapTy innerTy sz 1 p (wrapUcShr wrapped cid γ_sh) ⊢@{IProp GF}
      |={E}=> ∃ bs : List ByteVal,
        ucFieldOwnPlace wrapped pc wrapTy innerTy sz p (wrapUcOwn wrapped cid bs) := by
  iintro Hshr
  have hcore : ucLiveFieldShrPlace wrapped pc wrapTy innerTy sz 1 p (wrapUcShr wrapped cid γ_sh) ⊢@{IProp GF}
      ∃ id off,
        place_meta T (if wrapped then placeOffset p Size.ZERO else p) innerTy id off ∗
        pcellLiveInv (hlc := hlc) T id off sz.bytesNat cid γ_sh ∗ CancelableInvariant.own γ_sh 1 := by
    unfold ucLiveFieldShrPlace; rw [unwrapUcShr?_wrapUcShr]
    cases wrapped
    · simp only [Bool.false_eq_true, ↓reduceIte]; exact .rfl
    · simp only [↓reduceIte]; iintro ⟨%id₀, %off₀, _, Hc⟩; iexact Hc
  icases hcore $$ Hshr with ⟨%id, %off, #Hm, #Hinv, Hown⟩
  imod (pcellLive_unshare_at (T := T) (GF := GF) (hlc := hlc) (E := E) (id := id) (off := off)
      (len := Size.bytesNat sz) (cid := cid) (γ_sh := γ_sh) hsub) $$ Hinv Hown with ⟨%bs, %hlen, Hlive, Hauth, Hpark⟩
  imodintro; iexists bs
  iapply (ucFieldOwnPlace_iff_raw wrapped pc wrapTy innerTy sz al hw1 hw2 p cid bs).mpr
  isplitr; · ipureintro; exact hlen
  isplitr [Hauth Hpark]
  · have hm_wrap_pf : place_meta T (if wrapped then placeOffset p Size.ZERO else p) innerTy id off ⊢@{IProp GF}
        place_meta T p wrapTy id off := by
      iintro #Hm
      iapply (place_meta_cast_layout p innerTy wrapTy id off sz al hw2 hw1).mp
      cases wrapped
      · simp only [Bool.false_eq_true, ↓reduceIte] at *; iexact Hm
      · simp only [↓reduceIte] at *; iapply (place_meta_placeOffset_zero p innerTy id off).mp; iexact Hm
    ihave #hm_wrap := hm_wrap_pf $$ Hm
    iapply (live_place_pts_raw_iff_slice_local pc.env p (.own 1) bs wrapTy sz al hw1).mpr
    iexists id, off; isplitr; · iexact hm_wrap
    isplitr; · ipureintro; exact hlen
    iexact Hlive
  · iframe Hauth Hpark

/-- Shared padding-gap slices predicate: `Fractional` in `q` and `Timeless`. -/
def gapListShrPts (id : AllocId) (off : Offset) (dq : DFrac) (gs : List (Offset × Size)) : IProp GF :=
  iprop([∗list] g ∈ gs,
    ∃ pad_bs : List ByteVal, ⌜pad_bs.length = g.2.bytesNat⌝ ∗
      live_slice_pts (T := T) id ⟨off.bytesNat + g.1.bytesNat⟩ dq pad_bs)

omit [InvGS_gen hlc GF] [LLBCBaseGS GF] in
instance instTimelessGapListShrPts (id : AllocId) (off : Offset) (dq : DFrac) (gs : List (Offset × Size)) :
    Timeless (PROP := IProp GF) (gapListShrPts (T := T) id off dq gs) := by
  unfold gapListShrPts; infer_instance

omit [Target T] [InvGS_gen hlc GF] [LLBCBaseGS GF] in
theorem gapListShrPts_fractional (id : AllocId) (off : Offset) (gs : List (Offset × Size)) :
    Fractional (PROP := IProp GF) (fun q => gapListShrPts (T := T) id off (.own q) gs) := by
  constructor; intro q₁ q₂
  induction gs with
  | nil =>
    unfold gapListShrPts; rw [(BigSepL.bigSepL_nil (PROP := IProp GF)).to_eq]; exact BI.sep_emp.symm
  | cons g gs ih =>
    unfold gapListShrPts at ih ⊢
    simp only [BigSepL.bigSepL_cons.to_eq]
    isplit
    · iintro ⟨⟨%bs, %hlen, Hg⟩, Hrest⟩
      icases (live_slice_pts_split id ⟨off.bytesNat + g.1.bytesNat⟩ q₁ q₂ bs).mp $$ Hg with ⟨Hg1, Hg2⟩
      icases ih.mp $$ Hrest with ⟨Hr1, Hr2⟩
      isplitl [Hg1 Hr1]
      · isplitl [Hg1]
        · iexists bs; isplitr; · ipureintro; exact hlen
          iexact Hg1
        · iexact Hr1
      · isplitl [Hg2]
        · iexists bs; isplitr; · ipureintro; exact hlen
          iexact Hg2
        · iexact Hr2
    · iintro ⟨⟨⟨%bs₁, %hlen₁, Hg1⟩, Hr1⟩, ⟨⟨%bs₂, %hlen₂, Hg2⟩, Hr2⟩⟩
      icases live_slice_pts_combine id ⟨off.bytesNat + g.1.bytesNat⟩ (.own q₁) (.own q₂) bs₁ bs₂
          (hlen₁.trans hlen₂.symm) $$ Hg1 Hg2 with ⟨Hg, _⟩
      isplitl [Hg]
      · iexists bs₁; isplitr; · ipureintro; exact hlen₁
        have hadd : DFrac.own q₁ • DFrac.own q₂ = DFrac.own (q₁ + q₂) := rfl
        irevert Hg; rw [hadd]; iintro Hg; iexact Hg
      · iapply ih.mpr; iframe Hr1 Hr2

/-- Layer-3 `ownPlace` for `SpinMutex<T>` over `SemCtx.empty` (2-field tuple of `UnsafeCell`s). -/
def spinMutexSemOwnPlace (cfg : SpinMutexLayoutCfg T pc H_T) (_γt : LLBCThreadId)
    (p : MrPlace) (v : LLBCVal) : IProp GF :=
  match v with
  | .bot => live_place_pts_uninit T pc.env p (.own 1) cfg.rty.ty
  | .loanMut ℓ | .loanShr ℓ _ => iprop(ℓ ↦addr p)
  | _ =>
    match extractSpinMutexOwn? cfg.lkWrapped cfg.dtWrapped v with
    | some (cid_lk, bs_lk, cid_dt, bs_dt) =>
      iprop(∃ id off, place_meta T p cfg.rty.ty id off ∗
        ucFieldOwnPlace cfg.lkWrapped pc cfg.lkTy cfg.lkInnerTy cfg.lkSz
          (placeOffset p cfg.off_lk) (wrapUcOwn cfg.lkWrapped cid_lk bs_lk) ∗
        ucFieldOwnPlace cfg.dtWrapped pc cfg.dtTy cfg.dtInnerTy cfg.dtSz
          (placeOffset p cfg.off_dt) (wrapUcOwn cfg.dtWrapped cid_dt bs_dt) ∗
        gapListShrPts (T := T) id off (.own 1)
          (tuplePaddingGaps T cfg.head [(cfg.off_lk, cfg.lkTy), (cfg.off_dt, cfg.dtTy)]))
    | none => iprop(⌜False⌝)

/-- Layer-3 `shrPlace` for `SpinMutex<T>` over `SemCtx.empty`. -/
def spinMutexSemShrPlace (cfg : SpinMutexLayoutCfg T pc H_T) (_γt : LLBCThreadId)
    (q : Qp) (p : MrPlace) (u : LLBCVal) : IProp GF :=
  match extractSpinMutexShr? cfg.lkWrapped cfg.dtWrapped u with
  | some (cid_lk, γ_sh_lk, cid_dt, γ_sh_dt) =>
    iprop(∃ id off, place_meta T p cfg.rty.ty id off ∗
      ucFieldShrPlace cfg.lkWrapped pc cfg.lkTy cfg.lkInnerTy cfg.lkSz q
        (placeOffset p cfg.off_lk) (wrapUcShr cfg.lkWrapped cid_lk γ_sh_lk) ∗
      ucLiveFieldShrPlace cfg.dtWrapped pc cfg.dtTy cfg.dtInnerTy cfg.dtSz q
        (placeOffset p cfg.off_dt) (wrapUcShr cfg.dtWrapped cid_dt γ_sh_dt) ∗
      gapListShrPts (T := T) id off (.own q)
        (tuplePaddingGaps T cfg.head [(cfg.off_lk, cfg.lkTy), (cfg.off_dt, cfg.dtTy)]))
  | none => iprop(⌜False⌝)

/-- Layer-3 unshare mask for `SpinMutex<T>` (`↑(pcellN .@ cid_lk) ∪ ↑(pcellN .@ cid_dt) ⊆ ↑syncN`). -/
def spinMutexSemUnshareMask (cfg : SpinMutexLayoutCfg T pc H_T) (u : LLBCVal) : CoPset :=
  match extractSpinMutexShr? cfg.lkWrapped cfg.dtWrapped u with
  | some (cid_lk, _, cid_dt, _) => ↑(pcellN .@ cid_lk) ∪ ↑(pcellN .@ cid_dt)
  | none => ∅

theorem spinMutexSemUnshareMask_sub (cfg : SpinMutexLayoutCfg T pc H_T) (u : LLBCVal) :
    spinMutexSemUnshareMask cfg u ⊆ ↑syncN := by
  unfold spinMutexSemUnshareMask
  cases extractSpinMutexShr? cfg.lkWrapped cfg.dtWrapped u with
  | none => exact LawfulSet.empty_subset
  | some p =>
    exact copset_subset_union (pcellN_cid_sub_syncN p.1) (pcellN_cid_sub_syncN p.2.2.1)

theorem spinMutexSemShrPlace_split_timeless (cfg : SpinMutexLayoutCfg T pc H_T)
    (p : MrPlace) (u : LLBCVal) :
    ∃ (Spine : IProp GF) (Core : Qp → IProp GF),
      Persistent (PROP := IProp GF) Spine ∧ Fractional (PROP := IProp GF) Core ∧
      (∀ q, Timeless (PROP := IProp GF) (Core q)) ∧
      (∀ γt q, spinMutexSemShrPlace cfg γt q p u ⊣⊢@{IProp GF} Spine ∗ Core q) := by
  unfold spinMutexSemShrPlace
  cases extractSpinMutexShr? cfg.lkWrapped cfg.dtWrapped u with
  | none => exact split_timeless_false_sm _ fun _ _ => .rfl
  | some r =>
    rcases r with ⟨cid_lk, γ_sh_lk, cid_dt, γ_sh_dt⟩
    obtain ⟨Slk, Clk, hPlk, hFlk, hTlk, hEqlk⟩ := ucFieldShrPlace_split_timeless (T := T) (GF := GF)
      cfg.lkWrapped pc cfg.lkTy cfg.lkInnerTy cfg.lkSz (placeOffset p cfg.off_lk)
      (wrapUcShr cfg.lkWrapped cid_lk γ_sh_lk)
    obtain ⟨Sdt, Cdt, hPdt, hFdt, hTdt, hEqdt⟩ := ucLiveFieldShrPlace_split_timeless (T := T) (GF := GF)
      cfg.dtWrapped pc cfg.dtTy cfg.dtInnerTy cfg.dtSz (placeOffset p cfg.off_dt)
      (wrapUcShr cfg.dtWrapped cid_dt γ_sh_dt)
    let gaps := tuplePaddingGaps T cfg.head [(cfg.off_lk, cfg.lkTy), (cfg.off_dt, cfg.dtTy)]
    let Spine : IProp GF := iprop((∃ id off, place_meta T p cfg.rty.ty id off) ∗ Slk ∗ Sdt)
    let Core : Qp → IProp GF := fun q => iprop(∃ id off, place_meta T p cfg.rty.ty id off ∗
      Clk q ∗ Cdt q ∗ gapListShrPts (T := T) id off (.own q) gaps)
    have hF : Fractional (PROP := IProp GF) Core := by
      constructor; intro q₁ q₂; isplit
      · iintro ⟨%id, %off, #Hm, Hlk, Hdt, Hg⟩
        icases (hFlk.fractional q₁ q₂).mp $$ Hlk with ⟨Hlk1, Hlk2⟩
        icases (hFdt.fractional q₁ q₂).mp $$ Hdt with ⟨Hdt1, Hdt2⟩
        icases (gapListShrPts_fractional (T := T) id off gaps).fractional q₁ q₂ |>.mp $$ Hg with ⟨Hg1, Hg2⟩
        isplitl [Hlk1 Hdt1 Hg1] <;> (iexists id, off; isplitr; · iexact Hm)
        · iframe Hlk1 Hdt1 Hg1
        · iframe Hlk2 Hdt2 Hg2
      · iintro ⟨⟨%id₁, %off₁, #Hm1, Hlk1, Hdt1, Hg1⟩, ⟨%id₂, %off₂, #Hm2, Hlk2, Hdt2, Hg2⟩⟩
        ihave %heq := place_meta_agree T p cfg.rty.ty id₁ id₂ off₁ off₂ $$ Hm1 Hm2
        obtain ⟨rfl, rfl⟩ := heq
        iexists id₁, off₁; isplitr; · iexact Hm1
        isplitl [Hlk1 Hlk2]; · (iapply (hFlk.fractional q₁ q₂).mpr; iframe Hlk1 Hlk2)
        isplitl [Hdt1 Hdt2]; · (iapply (hFdt.fractional q₁ q₂).mpr; iframe Hdt1 Hdt2)
        · iapply (gapListShrPts_fractional (T := T) id₁ off₁ gaps).fractional q₁ q₂ |>.mpr; iframe Hg1 Hg2
    have hT : ∀ q, Timeless (PROP := IProp GF) (Core q) := fun q => by
      haveI := hTlk q; haveI := hTdt q; dsimp only [Core]; infer_instance
    refine ⟨Spine, Core, inferInstance, hF, hT, fun _ q => ?_⟩
    isplit
    · iintro ⟨%id, %off, #Hm, Hlk, Hdt, Hg⟩
      icases (hEqlk q).mp $$ Hlk with ⟨#HSlk, HClk⟩
      icases (hEqdt q).mp $$ Hdt with ⟨#HSdt, HCdt⟩
      isplitr [HClk HCdt Hg]
      · isplitr
        · iexists id, off; iexact Hm
        · iframe HSlk HSdt
      · iexists id, off; isplitr; · iexact Hm
        iframe HClk HCdt Hg
    · iintro ⟨⟨⟨%id₁, %off₁, #Hm1⟩, #HSlk, #HSdt⟩, ⟨%id₂, %off₂, #Hm2, HClk, HCdt, Hg⟩⟩
      ihave %heq := place_meta_agree T p cfg.rty.ty id₁ id₂ off₁ off₂ $$ Hm1 Hm2
      obtain ⟨rfl, rfl⟩ := heq
      iexists id₁, off₁; isplitr; · iexact Hm1
      isplitl [HClk]; · (iapply (hEqlk q).mpr; iframe HSlk HClk)
      isplitl [HCdt]; · (iapply (hEqdt q).mpr; iframe HSdt HCdt)
      · iexact Hg

theorem spinMutexSemShrPlace_fractional (cfg : SpinMutexLayoutCfg T pc H_T)
    (γt : LLBCThreadId) (p : MrPlace) (u : LLBCVal) :
    Fractional (PROP := IProp GF) (fun q => spinMutexSemShrPlace cfg γt q p u) := by
  obtain ⟨S, C, _, hF, _, hEq⟩ := spinMutexSemShrPlace_split_timeless cfg p u
  exact fractional_of_split_timeless _ S C inferInstance hF (hEq γt)

theorem spinMutexSemOwnPlace_mk (cfg : SpinMutexLayoutCfg T pc H_T) (γt : LLBCThreadId) (p : MrPlace)
    (cid_lk : CellId) (bs_lk : List ByteVal) (cid_dt : CellId) (bs_dt : List ByteVal) :
    spinMutexSemOwnPlace (GF := GF) cfg γt p
        (mkSpinMutexOwn cfg.lkWrapped cfg.dtWrapped cid_lk bs_lk cid_dt bs_dt) =
      iprop(∃ id off, place_meta T p cfg.rty.ty id off ∗
        ucFieldOwnPlace cfg.lkWrapped pc cfg.lkTy cfg.lkInnerTy cfg.lkSz
          (placeOffset p cfg.off_lk) (wrapUcOwn cfg.lkWrapped cid_lk bs_lk) ∗
        ucFieldOwnPlace cfg.dtWrapped pc cfg.dtTy cfg.dtInnerTy cfg.dtSz
          (placeOffset p cfg.off_dt) (wrapUcOwn cfg.dtWrapped cid_dt bs_dt) ∗
        gapListShrPts (T := T) id off (.own 1)
          (tuplePaddingGaps T cfg.head [(cfg.off_lk, cfg.lkTy), (cfg.off_dt, cfg.dtTy)])) := by
  unfold spinMutexSemOwnPlace mkSpinMutexOwn
  simp [extractSpinMutexOwn?]

theorem spinMutexSemShrPlace_mk (cfg : SpinMutexLayoutCfg T pc H_T) (γt : LLBCThreadId) (q : Qp)
    (p : MrPlace) (cid_lk : CellId) (γ_sh_lk : GName) (cid_dt : CellId) (γ_sh_dt : GName) :
    spinMutexSemShrPlace (GF := GF) cfg γt q p
        (mkSpinMutexShr cfg.lkWrapped cfg.dtWrapped cid_lk γ_sh_lk cid_dt γ_sh_dt) =
      iprop(∃ id off, place_meta T p cfg.rty.ty id off ∗
        ucFieldShrPlace cfg.lkWrapped pc cfg.lkTy cfg.lkInnerTy cfg.lkSz q
          (placeOffset p cfg.off_lk) (wrapUcShr cfg.lkWrapped cid_lk γ_sh_lk) ∗
        ucLiveFieldShrPlace cfg.dtWrapped pc cfg.dtTy cfg.dtInnerTy cfg.dtSz q
          (placeOffset p cfg.off_dt) (wrapUcShr cfg.dtWrapped cid_dt γ_sh_dt) ∗
        gapListShrPts (T := T) id off (.own q)
          (tuplePaddingGaps T cfg.head [(cfg.off_lk, cfg.lkTy), (cfg.off_dt, cfg.dtTy)])) := by
  unfold spinMutexSemShrPlace mkSpinMutexShr
  simp [extractSpinMutexShr?]

private theorem shareRel_mkSpinMutex {lw dw : Bool} (cid_lk : CellId) (bs_lk : List ByteVal)
    (γ_sh_lk : GName) (cid_dt : CellId) (bs_dt : List ByteVal) (γ_sh_dt : GName) :
    ShareRel (mkSpinMutexOwn lw dw cid_lk bs_lk cid_dt bs_dt)
      (mkSpinMutexShr lw dw cid_lk γ_sh_lk cid_dt γ_sh_dt) := by
  have h1 : ShareRel (wrapUcOwn lw cid_lk bs_lk) (wrapUcShr lw cid_lk γ_sh_lk) := by
    cases lw
    · exact ShareRel.unsafeCell cid_lk bs_lk γ_sh_lk
    · exact ShareRel.tuple (List.Forall₂.cons (ShareRel.unsafeCell cid_lk bs_lk γ_sh_lk) List.Forall₂.nil)
  have h2 : ShareRel (wrapUcOwn dw cid_dt bs_dt) (wrapUcShr dw cid_dt γ_sh_dt) := by
    cases dw
    · exact ShareRel.unsafeCell cid_dt bs_dt γ_sh_dt
    · exact ShareRel.tuple (List.Forall₂.cons (ShareRel.unsafeCell cid_dt bs_dt γ_sh_dt) List.Forall₂.nil)
  exact ShareRel.tuple (List.Forall₂.cons h1 (List.Forall₂.cons h2 List.Forall₂.nil))

private theorem shareRel_mkSpinMutex_left {lw dw : Bool} {cid_lk cid_dt : CellId}
    {bs_lk bs_dt : List ByteVal} {u : LLBCVal}
    (h : ShareRel (mkSpinMutexOwn lw dw cid_lk bs_lk cid_dt bs_dt) u) :
    ∃ γ_sh_lk γ_sh_dt, u = mkSpinMutexShr lw dw cid_lk γ_sh_lk cid_dt γ_sh_dt := by
  cases h with | tuple hfa =>
  rcases hfa with _ | ⟨h1, _ | ⟨h2, hnil⟩⟩; cases hnil
  obtain ⟨g1, rfl⟩ := shareRel_wrapUc_left h1; obtain ⟨g2, rfl⟩ := shareRel_wrapUc_left h2
  exact ⟨g1, g2, rfl⟩

private theorem shareRel_mkSpinMutex_right {lw dw : Bool} {v : LLBCVal}
    {cid_lk cid_dt : CellId} {γ_sh_lk γ_sh_dt : GName}
    (h : ShareRel v (mkSpinMutexShr lw dw cid_lk γ_sh_lk cid_dt γ_sh_dt)) :
    ∃ bs_lk bs_dt, v = mkSpinMutexOwn lw dw cid_lk bs_lk cid_dt bs_dt := by
  cases h with | tuple hfa =>
  rcases hfa with _ | ⟨h1, _ | ⟨h2, hnil⟩⟩; cases hnil
  obtain ⟨b1, rfl⟩ := shareRel_wrapUc_right h1; obtain ⟨b2, rfl⟩ := shareRel_wrapUc_right h2
  exact ⟨b1, b2, rfl⟩

theorem spinMutexSem_share (cfg : SpinMutexLayoutCfg T pc H_T) (γt : LLBCThreadId) (p : MrPlace)
    (v : LLBCVal) (E F : CoPset) (hno : v.hasNoLoans = true) (hbot : v.hasNoBot = true) :
    spinMutexSemOwnPlace cfg γt p v ∗ NaPool γt F ⊢@{IProp GF}
      |={E}=> ∃ v_sh, ⌜ShareRel v v_sh⌝ ∗ spinMutexSemShrPlace cfg γt 1 p v_sh ∗ NaPool γt F := by
  cases hex : extractSpinMutexOwn? cfg.lkWrapped cfg.dtWrapped v with
  | some r =>
    rcases r with ⟨cid_lk, bs_lk, cid_dt, bs_dt⟩
    obtain rfl := eq_mkSpinMutexOwn_of_extract hex
    rw [spinMutexSemOwnPlace_mk]
    iintro ⟨⟨%id, %off, #Hm, Hlk, Hdt, Hgaps⟩, Hpool⟩
    imod ucField_share cfg.lkWrapped pc cfg.lkTy cfg.lkInnerTy cfg.lkSz cfg.lkAl
        cfg.hlk_lay cfg.hlk_inner_lay (placeOffset p cfg.off_lk) cid_lk bs_lk E $$ Hlk with
      ⟨%γ_sh_lk, Hlk_sh⟩
    imod ucLiveField_share cfg.dtWrapped pc cfg.dtTy cfg.dtInnerTy cfg.dtSz cfg.dtAl
        cfg.hdt_lay cfg.hdt_inner_lay (placeOffset p cfg.off_dt) cid_dt bs_dt E $$ Hdt with
      ⟨%γ_sh_dt, Hdt_sh⟩
    imodintro
    iexists (mkSpinMutexShr cfg.lkWrapped cfg.dtWrapped cid_lk γ_sh_lk cid_dt γ_sh_dt)
    isplitr
    · ipureintro; exact shareRel_mkSpinMutex cid_lk bs_lk γ_sh_lk cid_dt bs_dt γ_sh_dt
    isplitr [Hpool]
    · unfold spinMutexSemShrPlace; rw [extractSpinMutexShr?_mk]
      iexists id, off; isplitr; · iexact Hm
      iframe Hlk_sh Hdt_sh Hgaps
    · iexact Hpool
  | none =>
    cases v with
    | bot => simp at hbot
    | loanMut _ | loanShr _ _ => simp at hno
    | _ =>
      dsimp only [spinMutexSemOwnPlace]
      rw [hex]
      iintro ⟨%hf, _⟩; cases hf

theorem spinMutexSem_unshare (cfg : SpinMutexLayoutCfg T pc H_T) (γt : LLBCThreadId) (p : MrPlace)
    (u : LLBCVal) (E F : CoPset) (hsub : spinMutexSemUnshareMask cfg u ⊆ E) :
    spinMutexSemShrPlace cfg γt 1 p u ∗ NaPool γt F ⊢@{IProp GF}
      |={E}=> ∃ v, ⌜ShareRel v u⌝ ∗ spinMutexSemOwnPlace cfg γt p v ∗ NaPool γt F := by
  unfold spinMutexSemShrPlace spinMutexSemUnshareMask at *
  cases hex : extractSpinMutexShr? cfg.lkWrapped cfg.dtWrapped u with
  | none => iintro ⟨%hf, _⟩; cases hf
  | some r =>
    rcases r with ⟨cid_lk, γ_sh_lk, cid_dt, γ_sh_dt⟩
    obtain rfl := eq_mkSpinMutexShr_of_extract hex
    rw [hex] at hsub
    have hsub1 : ↑(pcellN .@ cid_lk) ⊆ E := copset_union_sub_left hsub
    have hsub2 : ↑(pcellN .@ cid_dt) ⊆ E := copset_union_sub_right hsub
    iintro ⟨⟨%id, %off, #Hm, Hlk_sh, Hdt_sh, Hgaps⟩, Hpool⟩
    imod ucField_unshare cfg.lkWrapped pc cfg.lkTy cfg.lkInnerTy cfg.lkSz cfg.lkAl
        cfg.hlk_lay cfg.hlk_inner_lay (placeOffset p cfg.off_lk) cid_lk γ_sh_lk E hsub1 $$ Hlk_sh with
      ⟨%bs_lk, Hlk⟩
    imod ucLiveField_unshare cfg.dtWrapped pc cfg.dtTy cfg.dtInnerTy cfg.dtSz cfg.dtAl
        cfg.hdt_lay cfg.hdt_inner_lay (placeOffset p cfg.off_dt) cid_dt γ_sh_dt E hsub2 $$ Hdt_sh with
      ⟨%bs_dt, Hdt⟩
    imodintro
    iexists (mkSpinMutexOwn cfg.lkWrapped cfg.dtWrapped cid_lk bs_lk cid_dt bs_dt)
    isplitr
    · ipureintro; exact shareRel_mkSpinMutex cid_lk bs_lk γ_sh_lk cid_dt bs_dt γ_sh_dt
    isplitr [Hpool]
    · rw [spinMutexSemOwnPlace_mk]
      iexists id, off; isplitr; · iexact Hm
      iframe Hlk Hdt Hgaps
    · iexact Hpool

/-- Canonical Layer-3 `SemTyInterp` for `SpinMutex<T>` over `SemCtx.empty`. -/
def spinMutexSemTyInterp (cfg : SpinMutexLayoutCfg T pc H_T) : SemTyInterp T GF pc where
  resolvedTy := cfg.rty
  tyWf := cfg.hrty_wf
  isCycleStub_false := cfg.hrty_ns
  concretizes _ _ := iprop(⌜False⌝)
  ownNoAddr _ _ := iprop(⌜False⌝)
  ownPlace := spinMutexSemOwnPlace cfg
  shrPlace := spinMutexSemShrPlace cfg
  unshareMask := spinMutexSemUnshareMask cfg
  unshareMask_sub := spinMutexSemUnshareMask_sub cfg
  shareSteps _ := 0
  unshareSteps _ := 0
  concretizes_persistent _ _ := inferInstance
  concretizes_valid _ _ := false_entails_sm
  ownPlace_bot _ _ _ := .rfl
  ownPlace_loanMut _ _ _ := .rfl
  ownPlace_loanShr _ _ _ _ := .rfl
  ownPlace_iff_ownVal γt p v _ houter hbot huc _ := by
    cases v with
    | bot => simp at hbot
    | loanMut _ | loanShr _ _ => simp at houter
    | _ =>
      dsimp only [spinMutexSemOwnPlace]
      cases hex : extractSpinMutexOwn? cfg.lkWrapped cfg.dtWrapped _ with
      | none =>
        isplit
        · iintro %hf; cases hf
        · iintro ⟨%mv, _, %hf, _⟩; cases hf
      | some r =>
        rcases r with ⟨cid_lk, bs_lk, cid_dt, bs_dt⟩
        have hwf := extractSpinMutexOwn?_wf hex
        rw [hwf.2.2.2.2.2] at huc; cases huc
  shrPlace_fractional := spinMutexSemShrPlace_fractional cfg
  share_keyed := spinMutexSem_share cfg
  unshare_keyed := spinMutexSem_unshare cfg

theorem spinMutexSemTyInterp_send (cfg : SpinMutexLayoutCfg T pc H_T) :
    IsSemSend (spinMutexSemTyInterp (GF := GF) cfg) := by
  constructor
  · intro _ _ p v
    cases v <;> exact .rfl
  · intro _ _ _; exact .rfl

theorem spinMutexSemTyInterp_sync (cfg : SpinMutexLayoutCfg T pc H_T) :
    IsSemSync (spinMutexSemTyInterp (GF := GF) cfg) := by
  intro _ _ q p u; exact .rfl

/-- Bridge packaging any Layer-3 `mtxSem : SemTyInterp T GF pc` (e.g. from `SemCtx.empty`
    via `ValOwn`) as structurally matching `spinMutexSemOwnPlace` / `spinMutexSemShrPlace`. -/
structure SpinMutexSemBridge (cfg : SpinMutexLayoutCfg T pc H_T)
    (mtxSem : SemTyInterp T GF pc) : Prop where
  resolvedTy_eq   : mtxSem.resolvedTy = cfg.rty
  zeroShareSteps  : ∀ v, mtxSem.shareSteps v = 0 ∧ mtxSem.unshareSteps v = 0
  ownPlace_iff    : ∀ γt p v,
    mtxSem.ownPlace γt p v ⊣⊢@{IProp GF} spinMutexSemOwnPlace cfg γt p v
  shrPlace_iff    : ∀ γt q p u,
    mtxSem.shrPlace γt q p u ⊣⊢@{IProp GF} spinMutexSemShrPlace cfg γt q p u
  unshareMask_sub : ∀ cid_lk γ_sh_lk cid_dt γ_sh_dt,
    mtxSem.unshareMask (mkSpinMutexShr cfg.lkWrapped cfg.dtWrapped cid_lk γ_sh_lk cid_dt γ_sh_dt) ⊆
      ↑(pcellN .@ cid_lk) ∪ ↑(pcellN .@ cid_dt)
  is_send         : IsSemSend mtxSem
  is_sync         : IsSemSync mtxSem

theorem spinMutexSemBridge_direct (cfg : SpinMutexLayoutCfg T pc H_T) :
    SpinMutexSemBridge cfg (spinMutexSemTyInterp cfg) where
  resolvedTy_eq := rfl
  zeroShareSteps _ := ⟨rfl, rfl⟩
  ownPlace_iff _ _ _ := .rfl
  shrPlace_iff _ _ _ _ := .rfl
  unshareMask_sub cid_lk γ_sh_lk cid_dt γ_sh_dt := by
    change spinMutexSemUnshareMask cfg (mkSpinMutexShr cfg.lkWrapped cfg.dtWrapped cid_lk γ_sh_lk cid_dt γ_sh_dt) ⊆ _
    unfold spinMutexSemUnshareMask
    rw [extractSpinMutexShr?_mk]
  is_send := spinMutexSemTyInterp_send cfg
  is_sync := spinMutexSemTyInterp_sync cfg

end SpinMutexLayer3

/-! ## Section 3: Non-Cancelling `spinMutexInv` & Layer-2 `spinMutexHiTyRel` -/

section SpinMutexLayer2

local instance : Inhabited MrValue := ⟨.Bool false⟩
local instance : Inhabited Qp := ⟨1⟩

variable {T : Type} [Target T] {GF : BundledGFunctors} {hlc : HasLC}
  [InvGS_gen hlc GF] [BasicMemGS T GF] [LLBCBaseGS GF]
  {Eff : _root_.ITree.Effect.{0}} {pc : ProgCtx T} {H_T : HiTyRel T GF Eff pc}

private theorem cinv_own_combine_half {GF : BundledGFunctors} {hlc : HasLC} [InvGS_gen hlc GF]
    [CInvG GF] (γ : GName) :
    CancelableInvariant.own (GF := GF) γ (1 : Qp).half -∗
      CancelableInvariant.own (GF := GF) γ (1 : Qp).half -∗
      CancelableInvariant.own (GF := GF) γ 1 := by
  iintro H1 H2
  have hcomb := (CancelableInvariant.instFractionalOwn (GF := GF) γ).fractional (1 : Qp).half (1 : Qp).half |>.mpr
  rw [Qp.half_add_half] at hcomb
  iapply hcomb; iframe H1 H2

private theorem cinv_own_split_half {GF : BundledGFunctors} {hlc : HasLC} [InvGS_gen hlc GF]
    [CInvG GF] (γ : GName) :
    ⊢@{IProp GF} CancelableInvariant.own (GF := GF) γ 1 -∗
      CancelableInvariant.own (GF := GF) γ (1 : Qp).half ∗
      CancelableInvariant.own (GF := GF) γ (1 : Qp).half := by
  have hsp := (CancelableInvariant.instFractionalOwn (GF := GF) γ).fractional (1 : Qp).half (1 : Qp).half |>.mp
  rw [Qp.half_add_half] at hsp
  iintro H; iapply hsp; iexact H

private theorem mkSpinMutexShr_inj {lw dw : Bool} {c1 c1' c2 c2' : CellId} {g1 g1' g2 g2' : GName}
    (h : mkSpinMutexShr lw dw c1 g1 c2 g2 = mkSpinMutexShr lw dw c1' g1' c2' g2') :
    c1 = c1' ∧ g1 = g1' ∧ c2 = c2' ∧ g2 = g2' := by
  have h1 : extractSpinMutexShr? lw dw (mkSpinMutexShr lw dw c1 g1 c2 g2) =
      extractSpinMutexShr? lw dw (mkSpinMutexShr lw dw c1' g1' c2' g2') := congrArg _ h
  simp only [extractSpinMutexShr?_mk, Option.some.injEq, Prod.mk.injEq] at h1
  exact h1

/-- Non-cancelling 4-state lock invariant inside `CancelableInvariant` at `spinMutexN a.cid_lk`.
    `γ_mv` stores `some ((if locked then .Init 1 none else .Uninit) :: bs_dt)` so `locked` and
    `bs_dt` agree atomically across `Owned` / `Shared*` without opening non-`Timeless` `H_T`. -/
def spinMutexInv (cfg : SpinMutexLayoutCfg T pc H_T) (Inv : H_T.HiTy → IProp GF)
    (γt_canon : LLBCThreadId) (a : SpinMutexId) : IProp GF :=
  iprop(
    (∃ (locked : Bool) (bs_dt : List ByteVal) (mv_dt inner_mv : MrValue) (x : H_T.HiTy),
      ⌜cfg.ucDecodes bs_dt mv_dt inner_mv⌝ ∗
      pcellAuth a.γ_tok (some [if locked then .Init 1 none else .Uninit]) ∗
      (if locked then emp else pcellFrag a.γ_tok (some [.Uninit])) ∗
      pcellPark a.γ_tok 1 1 ∗
      pcellAuth a.γ_mv (some ((if locked then .Init 1 none else .Uninit) :: bs_dt)) ∗
      val_valid T pc.env inner_mv H_T.semInterp.resolvedTy.ty ∗
      (H_T.hiDerefTok inner_mv -∗ H_T.hiOwnVal γt_canon x inner_mv) ∗ Inv x) ∨
    (∃ (bs_lk bs_dt : List ByteVal) (mv_dt inner_mv : MrValue) (x : H_T.HiTy),
      ⌜cfg.lkDecodesBool bs_lk false ∧ cfg.ucDecodes bs_dt mv_dt inner_mv⌝ ∗
      pcellAuth a.γ_tok (some [.Uninit]) ∗
      pcellFrag a.γ_tok (some [.Uninit]) ∗
      pcellAuth a.γ_mv (some (.Uninit :: bs_dt)) ∗
      pcellFrag a.γ_mv (some (.Uninit :: bs_dt)) ∗
      pcellFrag a.cid_lk (some bs_lk) ∗
      pcellFrag a.cid_dt (some bs_dt) ∗
      H_T.hiDerefTok inner_mv ∗
      val_valid T pc.env inner_mv H_T.semInterp.resolvedTy.ty ∗
      (H_T.hiDerefTok inner_mv -∗ H_T.hiOwnVal γt_canon x inner_mv) ∗ Inv x) ∨
    (∃ (bs_lk bs_dt : List ByteVal) (mv_dt inner_mv : MrValue) (x : H_T.HiTy),
      ⌜cfg.lkDecodesBool bs_lk true ∧ cfg.ucDecodes bs_dt mv_dt inner_mv⌝ ∗
      pcellAuth a.γ_tok (some [.Init 1 none]) ∗
      pcellAuth a.γ_mv (some ((.Init 1 none) :: bs_dt)) ∗
      pcellFrag a.γ_mv (some ((.Init 1 none) :: bs_dt)) ∗
      pcellFrag a.cid_lk (some bs_lk) ∗
      pcellFrag a.cid_dt (some bs_dt) ∗
      H_T.hiDerefTok inner_mv ∗
      val_valid T pc.env inner_mv H_T.semInterp.resolvedTy.ty ∗
      (H_T.hiDerefTok inner_mv -∗ H_T.hiOwnVal γt_canon x inner_mv) ∗ Inv x) ∨
    (∃ (bs_lk bs_dt : List ByteVal) (γ_co : CellId) (q_co : Qp),
      ⌜cfg.lkDecodesBool bs_lk true⌝ ∗
      pcellAuth a.γ_tok (some (.Init 2 none :: List.replicate γ_co .Uninit)) ∗
      pcellPark a.γ_tok q_co 1 ∗
      pcellPark γ_co (1 : Qp).half q_co ∗
      pcellAuth a.γ_mv (some ((.Init 1 none) :: bs_dt)) ∗
      pcellFrag a.cid_lk (some bs_lk)) ∨
    (∃ (bs_lk : List ByteVal),
      pcellPark a.γ_tok 1 1 ∗
      pcellFrag a.cid_lk (some bs_lk))
  )

/-- Linear Layer-2 `ownRel` for `SpinMutex<T>`. Keeps `CancelableInvariant.own a.γ_mtx 1`
    and `Timeless` `H_T.hiDerefTok inner_mv` outside `γ_mtx`. -/
def spinMutexOwnRel (cfg : SpinMutexLayoutCfg T pc H_T) (Inv : H_T.HiTy → IProp GF)
    (γt_canon _γt : LLBCThreadId) (a : SpinMutexId) (v : LLBCVal) : IProp GF :=
  iprop(∃ (b : Bool) (bs_lk bs_dt : List ByteVal) (mv_dt inner_mv : MrValue),
    ⌜v = mkSpinMutexOwn cfg.lkWrapped cfg.dtWrapped a.cid_lk bs_lk a.cid_dt bs_dt ∧
      cfg.lkDecodesBool bs_lk b ∧ cfg.ucDecodes bs_dt mv_dt inner_mv⌝ ∗
    CancelableInvariant.cinv (spinMutexN a.cid_lk) a.γ_mtx (spinMutexInv cfg Inv γt_canon a) ∗
    CancelableInvariant.own a.γ_mtx 1 ∗
    pcellFrag a.cid_lk (some bs_lk) ∗
    pcellFrag a.cid_dt (some bs_dt) ∗
    pcellFrag a.γ_mv (some ((if b then .Init 1 none else .Uninit) :: bs_dt)) ∗
    H_T.hiDerefTok inner_mv ∗
    val_valid T pc.env inner_mv H_T.semInterp.resolvedTy.ty)

/-- Linear Layer-2 `hiOwnVal` for by-value `Move` / `Return` / `Call`. -/
def spinMutexHiOwnVal (cfg : SpinMutexLayoutCfg T pc H_T) (Inv : H_T.HiTy → IProp GF)
    (γt_canon _γt : LLBCThreadId) (a : SpinMutexId) (mv : MrValue) : IProp GF :=
  iprop(∃ (b : Bool) (bs_lk bs_dt : List ByteVal) (mv_dt inner_mv : MrValue),
    ⌜mv = .Tuple [cfg.lkValOfBool b, mv_dt] ∧
      cfg.lkDecodesBool bs_lk b ∧ cfg.ucDecodes bs_dt mv_dt inner_mv⌝ ∗
    CancelableInvariant.cinv (spinMutexN a.cid_lk) a.γ_mtx (spinMutexInv cfg Inv γt_canon a) ∗
    CancelableInvariant.own a.γ_mtx 1 ∗
    pcellAuth a.cid_lk (some bs_lk) ∗ pcellFrag a.cid_lk (some bs_lk) ∗
    (∃ q_lk, pcellPark a.cid_lk 1 q_lk) ∗
    pcellAuth a.cid_dt (some bs_dt) ∗ pcellFrag a.cid_dt (some bs_dt) ∗
    (∃ q_dt, pcellPark a.cid_dt 1 q_dt) ∗
    pcellFrag a.γ_mv (some ((if b then .Init 1 none else .Uninit) :: bs_dt)) ∗
    H_T.hiDerefTok inner_mv)

/-- Fractional Layer-2 `shrRel` (`Fractional` in `q` with `ShrWit := Unit`). -/
def spinMutexShrRel (cfg : SpinMutexLayoutCfg T pc H_T) (Inv : H_T.HiTy → IProp GF)
    (γt_canon _γt : LLBCThreadId) (q : Qp) (a : SpinMutexId) (_w : Unit) (u : LLBCVal) : IProp GF :=
  iprop(∃ (γ_sh_lk γ_sh_dt : GName),
    ⌜u = mkSpinMutexShr cfg.lkWrapped cfg.dtWrapped a.cid_lk γ_sh_lk a.cid_dt γ_sh_dt⌝ ∗
    CancelableInvariant.cinv (spinMutexN a.cid_lk) a.γ_mtx (spinMutexInv cfg Inv γt_canon a) ∗
    CancelableInvariant.own a.γ_mtx q ∗
    pcellPark a.γ_tok q 1)

/-- `Timeless` outer `hiDerefTok` for `SpinMutex<T>`. -/
def spinMutexHiDerefTok (cfg : SpinMutexLayoutCfg T pc H_T) (mv : MrValue) : IProp GF :=
  match mv with
  | .Tuple [mv_lk, mv_dt] =>
    match cfg.dtUnwrapMv? mv_dt with
    | some inner_mv => iprop(⌜∃ b, mv_lk = cfg.lkValOfBool b⌝ ∗ H_T.hiDerefTok inner_mv)
    | none => iprop(⌜False⌝)
  | _ => iprop(⌜False⌝)

omit [InvGS_gen hlc GF] [BasicMemGS T GF] [LLBCBaseGS GF] in
instance instTimelessSpinMutexHiDerefTok (cfg : SpinMutexLayoutCfg T pc H_T) (mv : MrValue) :
    Timeless (PROP := IProp GF) (spinMutexHiDerefTok cfg mv) := by
  unfold spinMutexHiDerefTok
  cases mv <;> first | infer_instance | (rename_i fs; rcases fs with _ | ⟨a, _ | ⟨b, _ | _⟩⟩ <;> try infer_instance)
  dsimp only
  cases cfg.dtUnwrapMv? b <;> infer_instance

theorem spinMutexShrRel_fractional (cfg : SpinMutexLayoutCfg T pc H_T) (Inv : H_T.HiTy → IProp GF)
    (γt_canon γt : LLBCThreadId) (a : SpinMutexId) (w : Unit) (u : LLBCVal) :
    Fractional (PROP := IProp GF) (fun q => spinMutexShrRel cfg Inv γt_canon γt q a w u) := by
  constructor; intro q₁ q₂; unfold spinMutexShrRel; isplit
  · iintro ⟨%g1, %g2, %hu, #Hinv, Ho, Hp⟩
    icases (CancelableInvariant.instFractionalOwn a.γ_mtx).fractional q₁ q₂ |>.mp $$ Ho with ⟨Ho1, Ho2⟩
    icases (instFractionalPCellPark a.γ_tok 1).fractional q₁ q₂ |>.mp $$ Hp with ⟨Hp1, Hp2⟩
    isplitl [Ho1 Hp1]
    · iexists g1, g2; isplitr; · { ipureintro; exact hu }; iframe Hinv Ho1 Hp1
    · iexists g1, g2; isplitr; · { ipureintro; exact hu }; iframe Hinv Ho2 Hp2
  · iintro ⟨⟨%g1, %g2, %hu1, #Hinv1, Ho1, Hp1⟩, ⟨%g1', %g2', %hu2, _, Ho2, Hp2⟩⟩
    obtain ⟨_, rfl, _, rfl⟩ := mkSpinMutexShr_inj (hu1.symm.trans hu2)
    iexists g1, g2; isplitr; · { ipureintro; exact hu1 }; isplitr; · iexact Hinv1
    isplitl [Ho1 Ho2]
    · iapply (CancelableInvariant.instFractionalOwn a.γ_mtx).fractional q₁ q₂ |>.mpr; iframe Ho1 Ho2
    · iapply (instFractionalPCellPark a.γ_tok 1).fractional q₁ q₂ |>.mpr; iframe Hp1 Hp2

theorem spinMutexHiOwnVal_acc_deref (cfg : SpinMutexLayoutCfg T pc H_T) (Inv : H_T.HiTy → IProp GF)
    (γt_canon γt : LLBCThreadId) (a : SpinMutexId) (mv : MrValue) :
    spinMutexHiOwnVal cfg Inv γt_canon γt a mv ⊢@{IProp GF}
      spinMutexHiDerefTok cfg mv ∗ (spinMutexHiDerefTok cfg mv -∗ spinMutexHiOwnVal cfg Inv γt_canon γt a mv) := by
  unfold spinMutexHiOwnVal
  iintro ⟨%b, %bs_lk, %bs_dt, %mv_dt, %inner_mv, ⟨%hmv, %hlk, %huc⟩,
    #Hinv, Ho, Hla, Hlf, Hlp, Hda, Hdf, Hdp, Hmvf, Htok⟩
  have hdt_eq : spinMutexHiDerefTok cfg mv =
      iprop(⌜∃ b', cfg.lkValOfBool b = cfg.lkValOfBool b'⌝ ∗ H_T.hiDerefTok inner_mv) := by
    rw [hmv]; dsimp only [spinMutexHiDerefTok]; rw [huc.2.2]
  isplitl [Htok]
  · rw [hdt_eq]; isplitr; · { ipureintro; exact ⟨b, rfl⟩ }; iexact Htok
  · rw [hdt_eq]; iintro ⟨_, Htok'⟩
    iexists b, bs_lk, bs_dt, mv_dt, inner_mv
    isplitr; · ipureintro; exact ⟨hmv, hlk, huc⟩
    iframe Hinv Ho Hla Hlf Hlp Hda Hdf Hdp Hmvf Htok'

theorem spinMutex_hi_check_deref (cfg : SpinMutexLayoutCfg T pc H_T)
    [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF]
    (SpawnOblig : ThreadId → Thread (BasicMem T) → IProp GF)
    (Ms : CoPset) (tid : ThreadId) (mv : MrValue) :
    spinMutexHiDerefTok cfg mv ⊢@{IProp GF}
      WPi (embedLangStep tid (pc.env.checkValueDerefLang mv cfg.rty.ty).run) @>
        langH T SpawnOblig NoErrPost; Ms {{ fun () => spinMutexHiDerefTok cfg mv }} := by
  cases mv with
  | Tuple fs =>
    rcases fs with _ | ⟨mv_lk, _ | ⟨mv_dt, _ | _⟩⟩ <;>
      try (dsimp only [spinMutexHiDerefTok]; iintro %hf; cases hf)
    dsimp only [spinMutexHiDerefTok]
    cases h_unw : cfg.dtUnwrapMv? mv_dt with
    | none => iintro %hf; cases hf
    | some inner_mv =>
      iintro ⟨%hb, Htok⟩
      rcases hb with ⟨b, rfl⟩
      have hmw : mv_dt = cfg.dtWrapMv inner_mv := cfg.hdt_unwrap_wrap mv_dt inner_mv h_unw
      subst hmw; rw [cfg.hrty_ty]
      iapply (iwp_checkValueDerefLang_tuple SpawnOblig NoErrPost tid pc.env
        [cfg.lkValOfBool b, cfg.dtWrapMv inner_mv] [(cfg.off_lk, cfg.lkTy), (cfg.off_dt, cfg.dtTy)] cfg.head
        (H_T.hiDerefTok inner_mv) (fun () => iprop(⌜∃ b', cfg.lkValOfBool b = cfg.lkValOfBool b'⌝ ∗ H_T.hiDerefTok inner_mv)))
      iapply (iwp_checkTupleFieldsDerefLang_cons SpawnOblig NoErrPost tid pc.env
        (cfg.lkValOfBool b) [cfg.dtWrapMv inner_mv] cfg.off_lk cfg.lkTy [(cfg.off_dt, cfg.dtTy)]
        (H_T.hiDerefTok inner_mv) (H_T.hiDerefTok inner_mv) _)
      · have hv0 : ⊢@{IProp GF} val_valid T pc.env (cfg.lkValOfBool b) cfg.lkTy := cfg.lk_live_pts_val_valid b
        iintro Htok0; ihave Hv0 := hv0
        ihave Hw0 := iwp_checkValueDerefLang_of_noSafePtrs SpawnOblig NoErrPost tid pc.env
          (cfg.lkValOfBool b) cfg.lkTy cfg.hlk_noSafe $$ Hv0
        iapply (wpi_wand (PROP := IProp GF) (Φ := fun () => iprop(emp))) $$ Hw0
        iintro %u _; cases u; iexact Htok0
      · iapply (iwp_checkTupleFieldsDerefLang_cons SpawnOblig NoErrPost tid pc.env
          (cfg.dtWrapMv inner_mv) [] cfg.off_dt cfg.dtTy []
          (H_T.hiDerefTok inner_mv) (H_T.hiDerefTok inner_mv) _)
        · exact cfg.hdt_check_deref SpawnOblig Ms tid inner_mv _ _ (H_T.hi_check_deref SpawnOblig Ms tid inner_mv)
        · iintro Htok1
          iapply (iwp_checkTupleFieldsDerefLang_nil SpawnOblig NoErrPost tid pc.env _)
          isplitr; · ipureintro; exact ⟨b, rfl⟩
          iexact Htok1
      · iexact Htok
  | _ => dsimp only [spinMutexHiDerefTok]; iintro %hf; cases hf

theorem spinMutex_hi_load_val (cfg : SpinMutexLayoutCfg T pc H_T) (Inv : H_T.HiTy → IProp GF)
    (γt_canon : LLBCThreadId) (mtxSem : SemTyInterp T GF pc) (br : SpinMutexSemBridge cfg mtxSem)
    (γt : LLBCThreadId) (p : MrPlace) (a : SpinMutexId) (v : LLBCVal) :
    spinMutexOwnRel cfg Inv γt_canon γt a v ∗ mtxSem.ownPlace γt p v ⊢@{IProp GF}
      ∃ mv, live_place_pts T pc.env p (.own 1) mv cfg.rty.ty ∗
        val_valid T pc.env mv cfg.rty.ty ∗
        spinMutexHiOwnVal cfg Inv γt_canon γt a mv := by
  unfold spinMutexOwnRel
  iintro ⟨⟨%b, %bs_lk, %bs_dt, %mv_dt, %inner_mv, ⟨%hv, %hlk, %huc⟩,
      #Hinv, Ho, Hflk, Hfdt, Hfmv, Htok, #Hv_in⟩, Hpl⟩
  subst hv
  ihave Hsem := (br.ownPlace_iff γt p _).mp $$ Hpl
  irevert Hsem; rw [spinMutexSemOwnPlace_mk]; iintro ⟨%id, %off, #Hm, Hlk_own, Hdt_own, Hgaps⟩
  icases (ucFieldOwnPlace_iff_raw cfg.lkWrapped pc cfg.lkTy cfg.lkInnerTy cfg.lkSz cfg.lkAl
      cfg.hlk_lay cfg.hlk_inner_lay (placeOffset p cfg.off_lk) a.cid_lk bs_lk).mp $$ Hlk_own with ⟨_, Hraw_lk, Hla, Hlp⟩
  icases (ucFieldOwnPlace_iff_raw cfg.dtWrapped pc cfg.dtTy cfg.dtInnerTy cfg.dtSz cfg.dtAl
      cfg.hdt_lay cfg.hdt_inner_lay (placeOffset p cfg.off_dt) a.cid_dt bs_dt).mp $$ Hdt_own with ⟨_, Hraw_dt, Hda, Hdp⟩
  have hmw : mv_dt = cfg.dtWrapMv inner_mv := cfg.hdt_unwrap_wrap mv_dt inner_mv huc.2.2
  have hv_lk_pf : ⊢@{IProp GF} val_valid T pc.env (cfg.lkValOfBool b) cfg.lkTy := cfg.lk_live_pts_val_valid b
  ihave #Hv_lk := hv_lk_pf
  have hv_dt_pf : val_valid T pc.env inner_mv H_T.semInterp.resolvedTy.ty ⊢@{IProp GF}
      val_valid T pc.env mv_dt cfg.dtTy := by
    rw [hmw]; exact (cfg.hdt_val_valid_iff inner_mv).mpr
  ihave #Hv_dt := hv_dt_pf $$ Hv_in
  iexists (.Tuple [cfg.lkValOfBool b, mv_dt])
  ihave #Hm_copy := Hm; iunfold place_meta at Hm_copy
  icases Hm_copy with ⟨%_, %_, %_, %_, %_, %_, %hp, _⟩
  have hal : cfg.head.align.isAligned p.ptr.thin_pointer.addr = true := by
    have h1 := hp.2.2.2.1; rw [cfg.tuple_layout?] at h1; cases h1; exact hp.2.2.2.2.2
  rw [cfg.hrty_ty]
  isplitl [Hraw_lk Hraw_dt Hgaps]
  · iapply (live_place_pts_tuple_split pc.env p (.own 1) [cfg.lkValOfBool b, mv_dt]
      [(cfg.off_lk, cfg.lkTy), (cfg.off_dt, cfg.dtTy)] cfg.head cfg.tuple_wf (cfg.sizedFields_aligned p hal)).mpr
    iexists id, off
    isplitr; · (rw [← cfg.hrty_ty]; iexact Hm)
    isplitr; · ipureintro; rfl
    isplitl [Hraw_lk Hraw_dt]
    · rw [BigSepL2.bigSepL2_cons.to_eq, BigSepL2.bigSepL2_cons.to_eq, BigSepL2.bigSepL2_nil.to_eq]
      isplitl [Hraw_lk]
      · unfold live_place_pts; iexists bs_lk
        isplitr; · ipureintro; exact hlk.2
        iframe Hraw_lk Hv_lk
      isplitl [Hraw_dt]
      · unfold live_place_pts; iexists bs_dt
        isplitr; · ipureintro; exact huc.2.1
        iframe Hraw_dt Hv_dt
      · itrivial
    · unfold gapListShrPts; iexact Hgaps
  isplitr
  · conv => rhs; unfold val_valid tuple_fields_valid SpecList.len
    isplitr; · ipureintro; rfl
    isplitr; · iexact Hv_lk
    conv => rhs; unfold tuple_fields_valid
    isplitr; · iexact Hv_dt
    conv => rhs; unfold tuple_fields_valid
    itrivial
  · unfold spinMutexHiOwnVal; iexists b, bs_lk, bs_dt, mv_dt, inner_mv
    isplitr; · ipureintro; exact ⟨rfl, hlk, huc⟩
    iframe Hinv Ho Hla Hflk Hlp Hda Hfdt Hdp Hfmv Htok

private theorem spinMutexInv_owned_of_frags (cfg : SpinMutexLayoutCfg T pc H_T)
    (Inv : H_T.HiTy → IProp GF) (γt_canon : LLBCThreadId) (a : SpinMutexId)
    (b : Bool) (bs_lk bs_dt : List ByteVal) (mv_dt inner_mv : MrValue)
    (huc : cfg.ucDecodes bs_dt mv_dt inner_mv) (E' : CoPset) :
    ▷ spinMutexInv cfg Inv γt_canon a -∗
      pcellFrag a.cid_lk (some bs_lk) -∗
      pcellFrag a.γ_mv (some ((if b then .Init 1 none else .Uninit) :: bs_dt)) -∗
      |={E'}=> ((▷ ∃ x : H_T.HiTy, (H_T.hiDerefTok inner_mv -∗ H_T.hiOwnVal γt_canon x inner_mv) ∗ Inv x) ∗
        pcellAuth a.γ_tok (some [if b then .Init 1 none else .Uninit]) ∗
        (if b then emp else pcellFrag a.γ_tok (some [.Uninit])) ∗
        pcellPark a.γ_tok 1 1 ∗
        pcellAuth a.γ_mv (some ((if b then .Init 1 none else .Uninit) :: bs_dt)) ∗
        pcellFrag a.cid_lk (some bs_lk) ∗
        pcellFrag a.γ_mv (some ((if b then .Init 1 none else .Uninit) :: bs_dt))) := by
  iintro HP Hflk Hfmv
  iunfold spinMutexInv at HP
  icases HP with (HP_own | HP_su | HP_sl | HP_sco | HP_oco)
  · icases HP_own with ⟨%locked, %bs_dt0, %mv_dt0, %inner_mv0, %x, >%huc0,
      >Hauth_tok, Hfrag_tok, >Hpark_tok, >Hauth_mv, >_, Hrest⟩
    icases pcellAuth_frag_agree $$ Hauth_mv Hfmv with %hmveq
    injection hmveq with hcons; injection hcons with hhd _
    have hbeq : locked = b := by cases locked <;> cases b <;> simp at hhd <;> rfl
    subst hbeq; subst bs_dt0
    obtain ⟨hmv0, hin0⟩ := cfg.ucDecodes_inj huc0 huc
    subst mv_dt0; subst inner_mv0
    cases locked
    · irevert Hfrag_tok; simp only [Bool.false_eq_true, ↓reduceIte]; iintro >Hfrag_tok; imodintro
      isplitl [Hrest]; · (inext; iexists x; iexact Hrest)
      isplitl [Hauth_tok]; · iexact Hauth_tok
      isplitl [Hfrag_tok]; · iexact Hfrag_tok
      iframe Hpark_tok Hauth_mv Hflk Hfmv
    · imodintro
      isplitl [Hrest]; · (inext; iexists x; iexact Hrest)
      isplitl [Hauth_tok]; · iexact Hauth_tok
      isplitr; · (simp only [↓reduceIte]; itrivial)
      iframe Hpark_tok Hauth_mv Hflk Hfmv
  · icases HP_su with ⟨%_, %_, %_, %_, %_, -, -, -, -, -, >Hflk_bad, -⟩; iexfalso; iapply pcellFrag_excl $$ Hflk Hflk_bad
  · icases HP_sl with ⟨%_, %_, %_, %_, %_, -, -, -, -, >Hflk_bad, -⟩; iexfalso; iapply pcellFrag_excl $$ Hflk Hflk_bad
  · icases HP_sco with ⟨%_, %_, %_, %_, -, -, -, -, -, >Hflk_bad⟩; iexfalso; iapply pcellFrag_excl $$ Hflk Hflk_bad
  · icases HP_oco with ⟨%_, -, >Hflk_bad⟩; iexfalso; iapply pcellFrag_excl $$ Hflk Hflk_bad

theorem spinMutex_hi_store_val (cfg : SpinMutexLayoutCfg T pc H_T) (Inv : H_T.HiTy → IProp GF)
    (γt_canon : LLBCThreadId) (mtxSem : SemTyInterp T GF pc) (br : SpinMutexSemBridge cfg mtxSem)
    (γt : LLBCThreadId) (p' : MrPlace) (a : SpinMutexId) (mv : MrValue) (E : CoPset)
    (hsub : ↑syncN ⊆ E) :
    live_place_pts T pc.env p' (.own 1) mv cfg.rty.ty ∗
      spinMutexHiOwnVal cfg Inv γt_canon γt a mv ⊢@{IProp GF}
      |={E}=> ∃ v', spinMutexOwnRel cfg Inv γt_canon γt a v' ∗ mtxSem.ownPlace γt p' v' := by
  unfold spinMutexHiOwnVal
  iintro ⟨Hpts, ⟨%b, %bs_lk, %bs_dt, %mv_dt, %inner_mv, ⟨%hmv, _, %huc⟩,
    #Hinv, Ho, Hla, Hlf, ⟨%q_lk, Hlp⟩, Hda, Hdf, ⟨%q_dt, Hdp⟩, Hmvf, Htok⟩⟩
  subst hmv
  have hmw : mv_dt = cfg.dtWrapMv inner_mv := cfg.hdt_unwrap_wrap mv_dt inner_mv huc.2.2
  irevert Hpts; rw [cfg.hrty_ty]; iintro Hpts
  icases live_place_pts_extract_layout pc.env p' (.own 1) (.Tuple [cfg.lkValOfBool b, mv_dt])
      (Ty.Tuple [(cfg.off_lk, cfg.lkTy), (cfg.off_dt, cfg.dtTy)] cfg.head none) $$ Hpts with
    ⟨%sz', %al', ⟨%hlay', _, %hal', _⟩, Hpts⟩
  have hal_eq : al' = cfg.head.align := by
    have h1 := cfg.tuple_layout?; rw [cfg.hrty_ty] at h1; rw [h1] at hlay'; cases hlay'; rfl
  subst al'
  icases (live_place_pts_tuple_split pc.env p' (.own 1) [cfg.lkValOfBool b, mv_dt]
      [(cfg.off_lk, cfg.lkTy), (cfg.off_dt, cfg.dtTy)] cfg.head cfg.tuple_wf (cfg.sizedFields_aligned p' hal')).mp $$ Hpts with
    ⟨%id, %off, #Hm_tup, _, Hfields, Hgaps⟩
  icases (BigSepL2.bigSepL2_cons (PROP := IProp GF)).mp $$ Hfields with ⟨Hpts_lk, Hfields2⟩
  icases (BigSepL2.bigSepL2_cons (PROP := IProp GF)).mp $$ Hfields2 with ⟨Hpts_dt, _⟩
  icases live_place_pts_decode pc.env (placeOffset p' cfg.off_lk) (.own 1) (cfg.lkValOfBool b) cfg.lkTy $$ Hpts_lk with
    ⟨%bs_lk', %hdec_lk', Hraw_lk', _⟩
  icases live_place_pts_raw_extract_layout pc.env (placeOffset p' cfg.off_lk) (.own 1) bs_lk' cfg.lkTy $$ Hraw_lk' with
    ⟨%slk, %_, ⟨%hslk, _, _, _, %hlen_lk'⟩, Hraw_lk'⟩
  rw [cfg.hlk_lay] at hslk; cases hslk
  icases live_place_pts_decode pc.env (placeOffset p' cfg.off_dt) (.own 1) mv_dt cfg.dtTy $$ Hpts_dt with
    ⟨%bs_dt', %hdec_dt', Hraw_dt', #Hv_dt⟩
  icases live_place_pts_raw_extract_layout pc.env (placeOffset p' cfg.off_dt) (.own 1) bs_dt' cfg.dtTy $$ Hraw_dt' with
    ⟨%sdt, %_, ⟨%hsdt, _, _, _, %hlen_dt'⟩, Hraw_dt'⟩
  rw [cfg.hdt_lay] at hsdt; cases hsdt
  have hlk' : cfg.lkDecodesBool bs_lk' b := ⟨hlen_lk', hdec_lk'⟩
  have huc' : cfg.ucDecodes bs_dt' mv_dt inner_mv := ⟨hlen_dt', hdec_dt', huc.2.2⟩
  have hv_in_pf : val_valid T pc.env mv_dt cfg.dtTy ⊢@{IProp GF}
      val_valid T pc.env inner_mv H_T.semInterp.resolvedTy.ty := by
    rw [hmw]; exact (cfg.hdt_val_valid_iff inner_mv).mp
  ihave #Hv_in := hv_in_pf $$ Hv_dt
  imod pcellAuth_frag_update (some bs_lk') $$ Hla Hlf with ⟨Hla', Hlf'⟩
  imod pcellAuth_frag_update (some bs_dt') $$ Hda Hdf with ⟨Hda', Hdf'⟩
  icases cinv_own_split_half a.γ_mtx $$ Ho with ⟨Ho1, Ho2⟩
  have hsub_mtx : ↑(spinMutexN a.cid_lk) ⊆ E := CoPset.subseteq_trans (spinMutexN_sub_syncN a.cid_lk) hsub
  imod CancelableInvariant.acc hsub_mtx $$ Hinv Ho1 with ⟨HP, Ho1, Hclose⟩
  imod spinMutexInv_owned_of_frags cfg Inv γt_canon a b bs_lk' bs_dt mv_dt inner_mv huc
      (E \ ↑(spinMutexN a.cid_lk)) $$ HP Hlf' Hmvf with
    ⟨Hrest, Hauth_tok, Hfrag_tok, Hpark_tok, Hauth_mv, Hlf', Hmvf⟩
  imod pcellAuth_frag_update (some ((if b then .Init 1 none else .Uninit) :: bs_dt'))
    $$ Hauth_mv Hmvf with ⟨Hauth_mv', Hmvf'⟩
  imod Hclose $$ [Hauth_tok Hfrag_tok Hpark_tok Hauth_mv' Hrest] with -
  · inext; icases Hrest with ⟨%x, Hwand, HInv⟩
    unfold spinMutexInv; ileft
    iexists b, bs_dt', mv_dt, inner_mv, x
    isplitr; · ipureintro; exact huc'
    isplitl [Hauth_tok]; · iexact Hauth_tok
    isplitl [Hfrag_tok]; · iexact Hfrag_tok
    iframe Hpark_tok Hauth_mv' Hv_in Hwand HInv
  imodintro
  ihave Ho' := cinv_own_combine_half a.γ_mtx $$ Ho1 Ho2
  iexists (mkSpinMutexOwn cfg.lkWrapped cfg.dtWrapped a.cid_lk bs_lk' a.cid_dt bs_dt')
  isplitl [Ho' Hlf' Hdf' Hmvf' Htok]
  · unfold spinMutexOwnRel; iexists b, bs_lk', bs_dt', mv_dt, inner_mv
    isplitr; · ipureintro; exact ⟨rfl, hlk', huc'⟩
    iframe Hinv Ho' Hlf' Hdf' Hmvf' Htok Hv_in
  · iapply (br.ownPlace_iff γt p' _).mpr; rw [spinMutexSemOwnPlace_mk]
    iexists id, off; isplitr; · (rw [cfg.hrty_ty]; iexact Hm_tup)
    isplitl [Hraw_lk' Hla' Hlp]
    · iapply (ucFieldOwnPlace_iff_raw cfg.lkWrapped pc cfg.lkTy cfg.lkInnerTy cfg.lkSz cfg.lkAl
        cfg.hlk_lay cfg.hlk_inner_lay (placeOffset p' cfg.off_lk) a.cid_lk bs_lk').mpr
      isplitr; · ipureintro; exact hlen_lk'
      isplitl [Hraw_lk']; · iexact Hraw_lk'
      isplitl [Hla']; · iexact Hla'
      iexists q_lk; iexact Hlp
    isplitl [Hraw_dt' Hda' Hdp]
    · iapply (ucFieldOwnPlace_iff_raw cfg.dtWrapped pc cfg.dtTy cfg.dtInnerTy cfg.dtSz cfg.dtAl
        cfg.hdt_lay cfg.hdt_inner_lay (placeOffset p' cfg.off_dt) a.cid_dt bs_dt').mpr
      isplitr; · ipureintro; exact hlen_dt'
      isplitl [Hraw_dt']; · iexact Hraw_dt'
      isplitl [Hda']; · iexact Hda'
      iexists q_dt; iexact Hdp
    · unfold gapListShrPts; iexact Hgaps

theorem spinMutex_hi_share (cfg : SpinMutexLayoutCfg T pc H_T) (Inv : H_T.HiTy → IProp GF)
    (γt_canon : LLBCThreadId) (mtxSem : SemTyInterp T GF pc) (br : SpinMutexSemBridge cfg mtxSem)
    (γt : LLBCThreadId) (p : MrPlace) (a : SpinMutexId) (v : LLBCVal) (E F : CoPset)
    (hsub : ↑syncN ⊆ E) :
    spinMutexOwnRel cfg Inv γt_canon γt a v ∗ mtxSem.ownPlace γt p v ∗ NaPool γt F ⊢@{IProp GF}
      |={E}=> ∃ (w : Unit) (u : LLBCVal), ⌜ShareRel v u⌝ ∗
        spinMutexShrRel cfg Inv γt_canon γt 1 a w u ∗ mtxSem.shrPlace γt 1 p u ∗ NaPool γt F := by
  unfold spinMutexOwnRel
  iintro ⟨⟨%b, %bs_lk, %bs_dt, %mv_dt, %inner_mv, ⟨%hv, %hlk, %huc⟩,
      #Hinv, Ho, Hflk, Hfdt, Hfmv, Htok, #Hv_in⟩, Hpl, Hpool⟩
  subst hv
  icases cinv_own_split_half a.γ_mtx $$ Ho with ⟨Ho1, Ho2⟩
  have hsub_mtx : ↑(spinMutexN a.cid_lk) ⊆ E := CoPset.subseteq_trans (spinMutexN_sub_syncN a.cid_lk) hsub
  imod CancelableInvariant.acc hsub_mtx $$ Hinv Ho1 with ⟨HP, Ho1, Hclose⟩
  imod spinMutexInv_owned_of_frags cfg Inv γt_canon a b bs_lk bs_dt mv_dt inner_mv huc
      (E \ ↑(spinMutexN a.cid_lk)) $$ HP Hflk Hfmv with
    ⟨Hrest, Hauth_tok, Hfrag_tok, Hpark_tok, Hauth_mv, Hflk, Hfmv⟩
  imod Hclose $$ [Hauth_tok Hfrag_tok Hauth_mv Hfmv Hflk Hfdt Htok Hrest] with -
  · inext
    icases Hrest with ⟨%x, Hwand, HInv⟩
    unfold spinMutexInv
    irevert Hauth_tok Hfrag_tok Hauth_mv Hfmv
    cases b
    · simp only [Bool.false_eq_true, ↓reduceIte]
      iintro Hauth_tok Hfrag_tok Hauth_mv Hfmv
      iright; ileft
      iexists bs_lk, bs_dt, mv_dt, inner_mv, x
      isplitr; · ipureintro; exact ⟨hlk, huc⟩
      iframe Hauth_tok Hfrag_tok Hauth_mv Hfmv Hflk Hfdt Htok Hv_in Hwand HInv
    · simp only [↓reduceIte]
      iintro Hauth_tok _ Hauth_mv Hfmv
      iright; iright; ileft
      iexists bs_lk, bs_dt, mv_dt, inner_mv, x
      isplitr; · ipureintro; exact ⟨hlk, huc⟩
      iframe Hauth_tok Hauth_mv Hfmv Hflk Hfdt Htok Hv_in Hwand HInv
  have hwf := extractSpinMutexOwn?_wf (extractSpinMutexOwn?_mk cfg.lkWrapped cfg.dtWrapped a.cid_lk bs_lk a.cid_dt bs_dt)
  ihave Hsem_own := (br.ownPlace_iff γt p _).mp $$ Hpl
  imod spinMutexSem_share cfg γt p _ E F hwf.2.1 hwf.2.2.1 $$ [Hsem_own Hpool] with
    ⟨%u, %hsh, Hsem_shr, Hpool'⟩
  · iframe Hsem_own Hpool
  imodintro
  ihave Ho' := cinv_own_combine_half a.γ_mtx $$ Ho1 Ho2
  obtain ⟨γ_sh_lk, γ_sh_dt, rfl⟩ := shareRel_mkSpinMutex_left hsh
  iexists (), (mkSpinMutexShr cfg.lkWrapped cfg.dtWrapped a.cid_lk γ_sh_lk a.cid_dt γ_sh_dt)
  isplitr; · ipureintro; exact hsh
  isplitl [Ho' Hpark_tok]
  · unfold spinMutexShrRel
    iexists γ_sh_lk, γ_sh_dt; isplitr; · ipureintro; rfl
    iframe Hinv Ho' Hpark_tok
  isplitl [Hsem_shr]
  · iapply (br.shrPlace_iff γt 1 p _).mpr; iexact Hsem_shr
  · iexact Hpool'

theorem spinMutex_hi_unshare (cfg : SpinMutexLayoutCfg T pc H_T) (Inv : H_T.HiTy → IProp GF)
    (γt_canon : LLBCThreadId) (mtxSem : SemTyInterp T GF pc) (br : SpinMutexSemBridge cfg mtxSem)
    (γt : LLBCThreadId) (p : MrPlace) (a : SpinMutexId) (w : Unit) (u : LLBCVal) (E F : CoPset)
    (hsub : ↑(spinMutexN a.cid_lk) ∪ spinMutexSemUnshareMask cfg u ⊆ E) :
    spinMutexShrRel cfg Inv γt_canon γt 1 a w u ∗ mtxSem.shrPlace γt 1 p u ∗ NaPool γt F ⊢@{IProp GF}
      |={E}=> ∃ v', ⌜ShareRel v' u⌝ ∗
        spinMutexOwnRel cfg Inv γt_canon γt a v' ∗ mtxSem.ownPlace γt p v' ∗ NaPool γt F := by
  unfold spinMutexShrRel
  iintro ⟨⟨%γ_sh_lk, %γ_sh_dt, %hu, #Hinv, Ho, Hpark⟩, Hpl, Hpool⟩
  subst hu
  have hsub_mtx : ↑(spinMutexN a.cid_lk) ⊆ E := copset_union_sub_left hsub
  have hsub_sem : spinMutexSemUnshareMask cfg (mkSpinMutexShr cfg.lkWrapped cfg.dtWrapped a.cid_lk γ_sh_lk a.cid_dt γ_sh_dt) ⊆ E :=
    copset_union_sub_right hsub
  ihave Hsem_shr := (br.shrPlace_iff γt 1 p _).mp $$ Hpl
  imod spinMutexSem_unshare cfg γt p _ E F hsub_sem $$ [Hsem_shr Hpool] with
    ⟨%v', %hsh, Hsem_own, Hpool'⟩
  · iframe Hsem_shr Hpool
  obtain ⟨bs_lk', bs_dt', rfl⟩ := shareRel_mkSpinMutex_right hsh
  irevert Hsem_own; rw [spinMutexSemOwnPlace_mk]; iintro Hsem_own
  icases Hsem_own with ⟨%id, %off, #Hm, Hlk_own, Hdt_own, Hgaps⟩
  icases cinv_own_split_half a.γ_mtx $$ Ho with ⟨Ho1, Ho2⟩
  imod CancelableInvariant.acc hsub_mtx $$ Hinv Ho1 with ⟨HP, Ho1, Hclose⟩
  have hshared_extract :
      ▷ spinMutexInv cfg Inv γt_canon a -∗
      pcellPark a.γ_tok 1 1 -∗
      |={E \ ↑(spinMutexN a.cid_lk)}=> (∃ (locked : Bool) (bs_lk bs_dt : List ByteVal) (mv_dt inner_mv : MrValue),
        ⌜cfg.lkDecodesBool bs_lk locked ∧ cfg.ucDecodes bs_dt mv_dt inner_mv⌝ ∗
        (▷ ∃ x : H_T.HiTy, (H_T.hiDerefTok inner_mv -∗ H_T.hiOwnVal γt_canon x inner_mv) ∗ Inv x) ∗
        pcellAuth a.γ_tok (some [if locked then .Init 1 none else .Uninit]) ∗
        (if locked then emp else pcellFrag a.γ_tok (some [.Uninit])) ∗
        pcellAuth a.γ_mv (some ((if locked then .Init 1 none else .Uninit) :: bs_dt)) ∗
        pcellFrag a.γ_mv (some ((if locked then .Init 1 none else .Uninit) :: bs_dt)) ∗
        pcellFrag a.cid_lk (some bs_lk) ∗
        pcellFrag a.cid_dt (some bs_dt) ∗
        H_T.hiDerefTok inner_mv ∗
        val_valid T pc.env inner_mv H_T.semInterp.resolvedTy.ty ∗
        pcellPark a.γ_tok 1 1) := by
    iintro HP Hpark; iunfold spinMutexInv at HP
    icases HP with (HP_own | HP_su | HP_sl | HP_sco | HP_oco)
    · icases HP_own with ⟨%_, %_, %_, %_, %_, -, -, -, >Hpark_bad, -⟩; iexfalso; iapply pcellPark_one_l $$ Hpark Hpark_bad
    · icases HP_su with ⟨%bs_lk, %bs_dt, %mv_dt, %inner_mv, %x, >⟨%hlk, %huc⟩,
        >Hauth_tok, >Hfrag_tok, >Hauth_mv, >Hfmv, >Hflk, >Hfdt, >Htok, >#Hv_in, Hrest⟩
      imodintro; iexists false, bs_lk, bs_dt, mv_dt, inner_mv
      isplitr; · ipureintro; exact ⟨hlk, huc⟩
      simp only [Bool.false_eq_true, ↓reduceIte]
      isplitl [Hrest]; · (inext; iexists x; iexact Hrest)
      isplitl [Hauth_tok]; · iexact Hauth_tok
      isplitl [Hfrag_tok]; · iexact Hfrag_tok
      iframe Hauth_mv Hfmv Hflk Hfdt Htok Hv_in Hpark
    · icases HP_sl with ⟨%bs_lk, %bs_dt, %mv_dt, %inner_mv, %x, >⟨%hlk, %huc⟩,
        >Hauth_tok, >Hauth_mv, >Hfmv, >Hflk, >Hfdt, >Htok, >#Hv_in, Hrest⟩
      imodintro; iexists true, bs_lk, bs_dt, mv_dt, inner_mv
      isplitr; · ipureintro; exact ⟨hlk, huc⟩
      simp only [↓reduceIte]
      isplitl [Hrest]; · (inext; iexists x; iexact Hrest)
      isplitl [Hauth_tok]; · iexact Hauth_tok
      isplitr; · itrivial
      iframe Hauth_mv Hfmv Hflk Hfdt Htok Hv_in Hpark
    · icases HP_sco with ⟨%_, %_, %_, %q_co, -, -, >Hpark_bad, -, -, -⟩; iexfalso; iapply pcellPark_one_l $$ Hpark Hpark_bad
    · icases HP_oco with ⟨%_, >Hpark_bad, -⟩; iexfalso; iapply pcellPark_one_l $$ Hpark_bad Hpark
  imod hshared_extract $$ HP Hpark with ⟨%locked, %bs_lk, %bs_dt, %mv_dt, %inner_mv, ⟨%hlk, %huc⟩,
    Hrest, Hauth_tok, Hfrag_tok, Hauth_mv, Hfmv, Hflk, Hfdt, Htok, #Hv_in, Hpark⟩
  icases ucFieldOwnPlace_pcellAuth_agree cfg.lkWrapped pc cfg.lkTy cfg.lkInnerTy cfg.lkSz cfg.lkAl
      cfg.hlk_lay cfg.hlk_inner_lay (placeOffset p cfg.off_lk) a.cid_lk bs_lk' bs_lk $$ Hlk_own Hflk with
    ⟨%hlkeq, Hlk_own, Hflk⟩
  icases ucFieldOwnPlace_pcellAuth_agree cfg.dtWrapped pc cfg.dtTy cfg.dtInnerTy cfg.dtSz cfg.dtAl
      cfg.hdt_lay cfg.hdt_inner_lay (placeOffset p cfg.off_dt) a.cid_dt bs_dt' bs_dt $$ Hdt_own Hfdt with
    ⟨%hdteq, Hdt_own, Hfdt⟩
  subst bs_lk; subst bs_dt
  imod Hclose $$ [Hauth_tok Hfrag_tok Hpark Hauth_mv Hrest] with -
  · inext
    icases Hrest with ⟨%x, Hwand, HInv⟩
    unfold spinMutexInv; ileft
    iexists locked, bs_dt', mv_dt, inner_mv, x
    isplitr; · ipureintro; exact huc
    isplitl [Hauth_tok]; · iexact Hauth_tok
    isplitl [Hfrag_tok]; · iexact Hfrag_tok
    iframe Hpark Hauth_mv Hv_in Hwand HInv
  imodintro
  ihave Ho' := cinv_own_combine_half a.γ_mtx $$ Ho1 Ho2
  iexists (mkSpinMutexOwn cfg.lkWrapped cfg.dtWrapped a.cid_lk bs_lk' a.cid_dt bs_dt')
  isplitr; · ipureintro; exact hsh
  isplitl [Ho' Hflk Hfdt Hfmv Htok]
  · unfold spinMutexOwnRel
    iexists locked, bs_lk', bs_dt', mv_dt, inner_mv
    isplitr; · ipureintro; exact ⟨rfl, hlk, huc⟩
    iframe Hinv Ho' Hflk Hfdt Hfmv Htok Hv_in
  isplitl [Hlk_own Hdt_own Hgaps]
  · iapply (br.ownPlace_iff γt p _).mpr
    rw [spinMutexSemOwnPlace_mk]
    iexists id, off; isplitr; · iexact Hm
    iframe Hlk_own Hdt_own Hgaps
  · iexact Hpool'

/-- Generic `HiTyRel` for `SpinMutex<T>` over any bridged Layer-3 `mtxSem` (`SpinMutexSemBridge`). -/
def spinMutexHiTyRelWithSem (cfg : SpinMutexLayoutCfg T pc H_T) (Inv : H_T.HiTy → IProp GF)
    (γt_canon : LLBCThreadId) (mtxSem : SemTyInterp T GF pc)
    (br : SpinMutexSemBridge cfg mtxSem) : HiTyRel T GF Eff pc where
  HiTy := SpinMutexId
  ShrWit := Unit
  inh := ⟨default⟩
  semInterp := mtxSem
  zeroShareSteps := br.zeroShareSteps
  ownRel := spinMutexOwnRel cfg Inv γt_canon
  hiOwnVal := spinMutexHiOwnVal cfg Inv γt_canon
  shrRel := spinMutexShrRel cfg Inv γt_canon
  ownRel_wf _ a v := by
    unfold spinMutexOwnRel
    iintro ⟨%b, %bs_lk, %bs_dt, %mv_dt, %inner_mv, ⟨%hv, _, _⟩, -⟩
    subst hv
    have hwf := extractSpinMutexOwn?_wf (extractSpinMutexOwn?_mk cfg.lkWrapped cfg.dtWrapped a.cid_lk bs_lk a.cid_dt bs_dt)
    ipureintro; exact ⟨hwf.1, hwf.2.1, hwf.2.2.1, hwf.2.2.2.1⟩
  shrRel_wf _ _ a _ u := by
    unfold spinMutexShrRel
    iintro ⟨%g1, %g2, %hu, -⟩
    subst hu
    have hwf := extractSpinMutexShr?_wf (extractSpinMutexShr?_mk cfg.lkWrapped cfg.dtWrapped a.cid_lk g1 a.cid_dt g2)
    ipureintro; exact ⟨hwf.1, hwf.2.1, hwf.2.2.1⟩
  shrRel_fractional := spinMutexShrRel_fractional cfg Inv γt_canon
  hiUnshareMask a _ u := ↑(spinMutexN a.cid_lk) ∪ spinMutexSemUnshareMask cfg u
  hiUnshareMask_sub a _ u := copset_subset_union (spinMutexN_sub_syncN a.cid_lk) (spinMutexSemUnshareMask_sub cfg u)
  hi_share γt p a v E F hsub := spinMutex_hi_share cfg Inv γt_canon mtxSem br γt p a v E F hsub
  hi_unshare γt p a w u E F hsub := spinMutex_hi_unshare cfg Inv γt_canon mtxSem br γt p a w u E F hsub
  hi_load_val γt p a v _ := by
    rw [br.resolvedTy_eq]
    exact spinMutex_hi_load_val cfg Inv γt_canon mtxSem br γt p a v
  hiDerefTok := spinMutexHiDerefTok cfg
  hiDerefTok_timeless := instTimelessSpinMutexHiDerefTok cfg
  hiOwnVal_acc_deref := spinMutexHiOwnVal_acc_deref cfg Inv γt_canon
  hi_check_deref SpawnOblig Ms tid mv := by
    rw [br.resolvedTy_eq]
    exact spinMutex_hi_check_deref cfg SpawnOblig Ms tid mv
  hi_store_val γt p' a mv E _ hsub := by
    rw [br.resolvedTy_eq]
    exact spinMutex_hi_store_val cfg Inv γt_canon mtxSem br γt p' a mv E hsub

/-- Direct `HiTyRel` for `SpinMutex<T>` over canonical `spinMutexSemTyInterp cfg`. -/
def spinMutexHiTyRel (cfg : SpinMutexLayoutCfg T pc H_T) (Inv : H_T.HiTy → IProp GF)
    (γt_canon : LLBCThreadId) : HiTyRel T GF Eff pc :=
  spinMutexHiTyRelWithSem cfg Inv γt_canon (spinMutexSemTyInterp cfg) (spinMutexSemBridge_direct cfg)

end SpinMutexLayer2

/-! ## Section 4: `HiSend` / `HiSync` / `HiPureDrop`, Guard/Lock Helpers, & Standard Layout Builder -/

section SpinMutexSyncAndOps

local instance : Inhabited MrValue := ⟨.Bool false⟩
local instance : Inhabited Qp := ⟨1⟩

variable {T : Type} [Target T] {GF : BundledGFunctors} {hlc : HasLC}
  [InvGS_gen hlc GF] [BasicMemGS T GF] [LLBCBaseGS GF]
  {Eff : _root_.ITree.Effect.{0}} {pc : ProgCtx T} {H_T : HiTyRel T GF Eff pc}

instance instHiPureDropSpinMutexHiTyRelWithSem (cfg : SpinMutexLayoutCfg T pc H_T)
    (Inv : H_T.HiTy → IProp GF) (γt_canon : LLBCThreadId)
    (mtxSem : SemTyInterp T GF pc) (br : SpinMutexSemBridge cfg mtxSem) :
    HiPureDrop (spinMutexHiTyRelWithSem (Eff := Eff) cfg Inv γt_canon mtxSem br) where
  dropItree_eq _ := rfl

instance instHiPureDropSpinMutexHiTyRel (cfg : SpinMutexLayoutCfg T pc H_T)
    (Inv : H_T.HiTy → IProp GF) (γt_canon : LLBCThreadId) :
    HiPureDrop (spinMutexHiTyRel (Eff := Eff) cfg Inv γt_canon) :=
  instHiPureDropSpinMutexHiTyRelWithSem cfg Inv γt_canon (spinMutexSemTyInterp cfg) (spinMutexSemBridge_direct cfg)

instance instHiSendSpinMutexHiTyRelWithSem [HiSend H_T] (cfg : SpinMutexLayoutCfg T pc H_T)
    (Inv : H_T.HiTy → IProp GF) (γt_canon : LLBCThreadId)
    (mtxSem : SemTyInterp T GF pc) (br : SpinMutexSemBridge cfg mtxSem) :
    HiSend (spinMutexHiTyRelWithSem (Eff := Eff) cfg Inv γt_canon mtxSem br) where
  sem_send := br.is_send
  ownRel_send _ _ _ _ := .rfl
  hiOwnVal_send _ _ _ _ := .rfl

instance instHiSendSpinMutexHiTyRel [HiSend H_T] (cfg : SpinMutexLayoutCfg T pc H_T)
    (Inv : H_T.HiTy → IProp GF) (γt_canon : LLBCThreadId) :
    HiSend (spinMutexHiTyRel (Eff := Eff) cfg Inv γt_canon) :=
  instHiSendSpinMutexHiTyRelWithSem cfg Inv γt_canon (spinMutexSemTyInterp cfg) (spinMutexSemBridge_direct cfg)

instance instHiSyncSpinMutexHiTyRelWithSem [HiSend H_T] (cfg : SpinMutexLayoutCfg T pc H_T)
    (Inv : H_T.HiTy → IProp GF) (γt_canon : LLBCThreadId)
    (mtxSem : SemTyInterp T GF pc) (br : SpinMutexSemBridge cfg mtxSem) :
    HiSync (spinMutexHiTyRelWithSem (Eff := Eff) cfg Inv γt_canon mtxSem br) where
  sem_sync := br.is_sync
  shrRel_sync _ _ _ _ _ _ := .rfl
  shrRel_split_timeless a w u := by
    let Spine : IProp GF := iprop(∃ γ_sh_lk γ_sh_dt,
      ⌜u = mkSpinMutexShr cfg.lkWrapped cfg.dtWrapped a.cid_lk γ_sh_lk a.cid_dt γ_sh_dt⌝ ∗
      CancelableInvariant.cinv (spinMutexN a.cid_lk) a.γ_mtx (spinMutexInv cfg Inv γt_canon a))
    let Core : Qp → IProp GF := fun q => iprop(CancelableInvariant.own a.γ_mtx q ∗ pcellPark a.γ_tok q 1)
    have hF : Fractional (PROP := IProp GF) Core := by
      haveI := CancelableInvariant.instFractionalOwn (GF := GF) a.γ_mtx
      haveI := instFractionalPCellPark (GF := GF) a.γ_tok 1
      infer_instance
    refine ⟨Spine, Core, inferInstance, hF, fun _ => inferInstance, fun γt q => ?_⟩
    change spinMutexShrRel cfg Inv γt_canon γt q a w u ⊣⊢@{IProp GF} Spine ∗ Core q
    unfold spinMutexShrRel
    isplit
    · iintro ⟨%g1, %g2, %hu, #Hinv, Ho, Hp⟩
      isplitr [Ho Hp]
      · iexists g1, g2; isplitr; · ipureintro; exact hu
        iexact Hinv
      · dsimp only [Core]; iframe Ho Hp
    · iintro ⟨⟨%g1, %g2, %hu, #Hinv⟩, Ho, Hp⟩
      iexists g1, g2; isplitr; · ipureintro; exact hu
      iframe Hinv Ho Hp
  shrPlace_split_timeless p u := by
    obtain ⟨S, C, hP, hF, hT, hEq⟩ := spinMutexSemShrPlace_split_timeless cfg p u
    exact ⟨S, C, hP, hF, hT, fun γt q => (br.shrPlace_iff γt q p u).trans (hEq γt q)⟩

instance instHiSyncSpinMutexHiTyRel [HiSend H_T] (cfg : SpinMutexLayoutCfg T pc H_T)
    (Inv : H_T.HiTy → IProp GF) (γt_canon : LLBCThreadId) :
    HiSync (spinMutexHiTyRel (Eff := Eff) cfg Inv γt_canon) :=
  instHiSyncSpinMutexHiTyRelWithSem cfg Inv γt_canon (spinMutexSemTyInterp cfg) (spinMutexSemBridge_direct cfg)

/-- Exclusive active-lock token held by `SpinMutexGuard<'a, T>`. -/
def spinMutexGuardTok (a : SpinMutexId) : IProp GF :=
  pcellFrag a.γ_tok (some [.Init 1 none])

omit [Target T] [InvGS_gen hlc GF] [BasicMemGS T GF] in
instance instTimelessSpinMutexGuardTok (a : SpinMutexId) :
    Timeless (PROP := IProp GF) (spinMutexGuardTok (GF := GF) a) := by
  unfold spinMutexGuardTok; infer_instance

omit [Target T] [InvGS_gen hlc GF] [BasicMemGS T GF] in
theorem spinMutexGuardTok_excl (a : SpinMutexId) :
    spinMutexGuardTok (GF := GF) a -∗ spinMutexGuardTok a -∗ False :=
  pcellFrag_excl

/-- Active `DerefMut` borrow witness held while `&'g mut T` is checked out from `SpinMutexGuard`. -/
def spinMutexCheckedOutTok (a : SpinMutexId) (γ_co : CellId) (q : Qp) (bs_dt : List ByteVal) : IProp GF :=
  iprop(pcellFrag a.γ_tok (some (.Init 2 none :: List.replicate γ_co .Uninit)) ∗
    pcellPark a.γ_tok q.half 1 ∗
    pcellPark γ_co (1 : Qp).half q.half ∗
    CancelableInvariant.own a.γ_mtx q ∗
    pcellFrag a.γ_mv (some ((.Init 1 none) :: bs_dt)))

/-- Allocate a fresh unlocked `SpinMutex<T>` identity + ghost invariant from an owned `H_T.hiOwnVal`. -/
theorem spinMutex_new_alloc (cfg : SpinMutexLayoutCfg T pc H_T) (Inv : H_T.HiTy → IProp GF)
    (γt_canon γt : LLBCThreadId) (mutexId : MutexId)
    (bs_lk bs_dt : List ByteVal) (mv_dt inner_mv : MrValue) (x : H_T.HiTy) (E : CoPset)
    (hlk : cfg.lkDecodesBool bs_lk false) (huc : cfg.ucDecodes bs_dt mv_dt inner_mv) :
    val_valid T pc.env inner_mv H_T.semInterp.resolvedTy.ty -∗
      H_T.hiOwnVal γt_canon x inner_mv -∗
      Inv x ={E}=∗
      ∃ a : SpinMutexId, ⌜a.mutexId = mutexId⌝ ∗
        spinMutexOwnRel cfg Inv γt_canon γt a
          (mkSpinMutexOwn cfg.lkWrapped cfg.dtWrapped a.cid_lk bs_lk a.cid_dt bs_dt) ∗
        pcellAuth a.cid_lk (some bs_lk) ∗ (∃ q_lk, pcellPark a.cid_lk 1 q_lk) ∗
        pcellAuth a.cid_dt (some bs_dt) ∗ (∃ q_dt, pcellPark a.cid_dt 1 q_dt) := by
  iintro #Hv_in Hx HInv
  icases H_T.hiOwnVal_acc_deref γt_canon x inner_mv $$ Hx with ⟨Htok, Hwand⟩
  imod pcell_alloc (GF := GF) bs_lk with ⟨%cid_lk, Hla, Hlf, Hlp⟩
  imod pcell_alloc (GF := GF) bs_dt with ⟨%cid_dt, Hda, Hdf, Hdp⟩
  imod pcell_alloc (GF := GF) [.Uninit] with ⟨%γ_tok, Hta, Htf, Htp⟩
  imod pcell_alloc (GF := GF) (.Uninit :: bs_dt) with ⟨%γ_mv, Hma, Hmf, _⟩
  imod CancelableInvariant.alloc_strong (fun _ => True) PredInfinite.true E (spinMutexN cid_lk)
    with ⟨%γ_mtx, _, Ho, Halloc⟩
  let a : SpinMutexId := ⟨mutexId, γ_mtx, cid_lk, cid_dt, γ_tok, γ_mv⟩
  imod Halloc $$ %(spinMutexInv cfg Inv γt_canon a) [Hta Htf Htp Hma Hwand HInv] with #Hcinv
  · inext; unfold spinMutexInv; ileft
    iexists false, bs_dt, mv_dt, inner_mv, x
    simp only [Bool.false_eq_true, ↓reduceIte]
    isplitr; · ipureintro; exact huc
    isplitl [Hta]; · iexact Hta
    isplitl [Htf]; · iexact Htf
    iframe Htp Hma Hv_in Hwand HInv
  imodintro
  iexists a; isplitr; · ipureintro; rfl
  isplitl [Ho Hlf Hdf Hmf Htok]
  · unfold spinMutexOwnRel
    iexists false, bs_lk, bs_dt, mv_dt, inner_mv
    simp only [Bool.false_eq_true, ↓reduceIte]
    isplitr; · ipureintro; exact ⟨trivial, hlk, huc⟩
    iframe Hcinv Ho Hlf Hdf Hmf Htok Hv_in
  isplitl [Hla]; · iexact Hla
  isplitl [Hlp]; · iexists 1; iexact Hlp
  isplitl [Hda]; · iexact Hda
  · iexists 1; iexact Hdp

private theorem spinMutexShrRel_of_halves (cfg : SpinMutexLayoutCfg T pc H_T)
    (Inv : H_T.HiTy → IProp GF) (γt_canon γt : LLBCThreadId) (q : Qp) (a : SpinMutexId)
    {u : LLBCVal} {g1 g2 : GName}
    (hu : u = mkSpinMutexShr cfg.lkWrapped cfg.dtWrapped a.cid_lk g1 a.cid_dt g2) :
    CancelableInvariant.cinv (spinMutexN a.cid_lk) a.γ_mtx (spinMutexInv cfg Inv γt_canon a) -∗
      CancelableInvariant.own a.γ_mtx q.half -∗
      CancelableInvariant.own a.γ_mtx q.half -∗
      pcellPark a.γ_tok q 1 -∗
      spinMutexShrRel cfg Inv γt_canon γt q a () u := by
  iintro #Hinv Ho1 Ho2 Hpark
  unfold spinMutexShrRel; iexists g1, g2; isplitr; · ipureintro; exact hu
  isplitr; · iexact Hinv
  isplitl [Ho1 Ho2]
  · have hcomb := (CancelableInvariant.instFractionalOwn (GF := GF) a.γ_mtx).fractional q.half q.half |>.mpr
    rw [Qp.half_add_half] at hcomb; iapply hcomb; iframe Ho1 Ho2
  · iexact Hpark

private theorem spinMutexInv_sl_of_park_gtok (cfg : SpinMutexLayoutCfg T pc H_T)
    (Inv : H_T.HiTy → IProp GF) (γt_canon : LLBCThreadId) (a : SpinMutexId) (q : Qp) (E' : CoPset) :
    ▷ spinMutexInv cfg Inv γt_canon a -∗
      pcellPark a.γ_tok q 1 -∗
      spinMutexGuardTok a -∗
      |={E'}=> (∃ (bs_lk bs_dt : List ByteVal) (mv_dt inner_mv : MrValue),
        ⌜cfg.lkDecodesBool bs_lk true ∧ cfg.ucDecodes bs_dt mv_dt inner_mv⌝ ∗
        (▷ ∃ x : H_T.HiTy, (H_T.hiDerefTok inner_mv -∗ H_T.hiOwnVal γt_canon x inner_mv) ∗ Inv x) ∗
        pcellAuth a.γ_tok (some [.Init 1 none]) ∗
        pcellAuth a.γ_mv (some ((.Init 1 none) :: bs_dt)) ∗
        pcellFrag a.γ_mv (some ((.Init 1 none) :: bs_dt)) ∗
        pcellFrag a.cid_lk (some bs_lk) ∗
        pcellFrag a.cid_dt (some bs_dt) ∗
        H_T.hiDerefTok inner_mv ∗
        val_valid T pc.env inner_mv H_T.semInterp.resolvedTy.ty ∗
        pcellPark a.γ_tok q 1 ∗
        pcellFrag a.γ_tok (some [.Init 1 none])) := by
  iintro HP Hpark Hgtok
  iunfold spinMutexGuardTok at Hgtok
  iunfold spinMutexInv at HP
  icases HP with (HP_own | HP_su | HP_sl | HP_sco | HP_oco)
  · icases HP_own with ⟨%_, %_, %_, %_, %_, -, -, -, >Hpark_bad, -⟩; iexfalso; iapply pcellPark_one_l $$ Hpark_bad Hpark
  · icases HP_su with ⟨%_, %_, %_, %_, %_, -, >Hauth_bad, -⟩
    iexfalso; icases pcellAuth_frag_agree $$ Hauth_bad Hgtok with %hbad; cases hbad
  · icases HP_sl with ⟨%bs_lk, %bs_dt, %mv_dt, %inner_mv, %x, >⟨%hlk, %huc⟩,
      >Hauth_tok, >Hauth_mv, >Hfmv, >Hflk, >Hfdt, >Htok, >#Hv_in, Hrest⟩
    imodintro; iexists bs_lk, bs_dt, mv_dt, inner_mv
    isplitr; · ipureintro; exact ⟨hlk, huc⟩
    isplitl [Hrest]; · (inext; iexists x; iexact Hrest)
    iframe Hauth_tok Hauth_mv Hfmv Hflk Hfdt Htok Hv_in Hpark Hgtok
  · icases HP_sco with ⟨%_, %_, %_, %_, -, >Hauth_bad, -⟩
    iexfalso; icases pcellAuth_frag_agree $$ Hauth_bad Hgtok with %hbad; cases hbad
  · icases HP_oco with ⟨%_, >Hpark_bad, -⟩; iexfalso; iapply pcellPark_one_l $$ Hpark_bad Hpark

/-- 0-step uniform atomic CAS accessor over `spinMutexN a.cid_lk` (disjoint from `pcellN .@ cid_lk`).
    Used by `SpinMutex::try_lock` / `SpinMutex::lock` spin loops (`M73`). -/
theorem spinMutex_try_acquire_acc (cfg : SpinMutexLayoutCfg T pc H_T) (Inv : H_T.HiTy → IProp GF)
    (γt_canon γt : LLBCThreadId) (q : Qp) (a : SpinMutexId) (w : Unit) (u : LLBCVal) (E : CoPset)
    (hsub : ↑(spinMutexN a.cid_lk) ⊆ E) :
    spinMutexShrRel cfg Inv γt_canon γt q a w u ⊢@{IProp GF}
      |={E, E \ ↑(spinMutexN a.cid_lk)}=> ∃ (bs_lk : List ByteVal) (locked_now : Bool),
        ⌜cfg.lkDecodesBool bs_lk locked_now⌝ ∗
        pcellFrag a.cid_lk (some bs_lk) ∗
        (∀ (bs_lk' : List ByteVal) (locked_next : Bool),
          ⌜(locked_now = true → locked_next = true) ∧ cfg.lkDecodesBool bs_lk' locked_next⌝ -∗
          pcellFrag a.cid_lk (some bs_lk') ={E \ ↑(spinMutexN a.cid_lk), E}=∗
          spinMutexShrRel cfg Inv γt_canon γt q a w u ∗
          (if !locked_now && locked_next then spinMutexGuardTok a else emp)) := by
  iintro Hshr; iunfold spinMutexShrRel at Hshr
  icases Hshr with ⟨%g1, %g2, %hu, #Hinv, Ho, Hpark⟩
  icases (CancelableInvariant.instFractionalOwn a.γ_mtx).fractional q.half q.half |>.mp $$ [Ho] with ⟨Ho1, Ho2⟩
  · rw [Qp.half_add_half]; iexact Ho
  imod CancelableInvariant.acc hsub $$ Hinv Ho1 with ⟨HP, Ho1, Hclose⟩
  iunfold spinMutexInv at HP
  icases HP with (HP_own | HP_su | HP_sl | HP_sco | HP_oco)
  · icases HP_own with ⟨%_, %_, %_, %_, %_, -, -, -, >Hpark_bad, -⟩
    iexfalso; iapply pcellPark_one_l $$ Hpark_bad Hpark
  · icases HP_su with ⟨%bs_lk, %bs_dt, %mv_dt, %inner_mv, %x, >⟨%hlk, %huc⟩,
      >Hauth_tok, >Hfrag_tok, >Hauth_mv, >Hfmv, >Hflk, >Hfdt, >Htok, >#Hv_in, Hrest⟩
    imodintro; iexists bs_lk, false; isplitr; · ipureintro; exact hlk
    isplitl [Hflk]; · iexact Hflk
    iintro %bs_lk' %locked_next ⟨_, %hlk'⟩ Hflk'
    cases locked_next
    · imod Hclose $$ [Hauth_tok Hfrag_tok Hauth_mv Hfmv Hflk' Hfdt Htok Hrest] with -
      · inext; unfold spinMutexInv; iright; ileft
        iexists bs_lk', bs_dt, mv_dt, inner_mv, x; isplitr; · ipureintro; exact ⟨hlk', huc⟩
        iframe Hauth_tok Hfrag_tok Hauth_mv Hfmv Hflk' Hfdt Htok Hv_in Hrest
      imodintro
      isplitl [Ho1 Ho2 Hpark]; · iapply spinMutexShrRel_of_halves cfg Inv γt_canon γt q a hu $$ Hinv Ho1 Ho2 Hpark
      · simp; itrivial
    · imod pcellAuth_frag_update (some [.Init 1 none]) $$ Hauth_tok Hfrag_tok with ⟨Hauth_tok', Hfrag_tok'⟩
      imod pcellAuth_frag_update (some ((.Init 1 none) :: bs_dt)) $$ Hauth_mv Hfmv with ⟨Hauth_mv', Hfmv'⟩
      imod Hclose $$ [Hauth_tok' Hauth_mv' Hfmv' Hflk' Hfdt Htok Hrest] with -
      · inext; unfold spinMutexInv; iright; iright; ileft
        iexists bs_lk', bs_dt, mv_dt, inner_mv, x; isplitr; · ipureintro; exact ⟨hlk', huc⟩
        iframe Hauth_tok' Hauth_mv' Hfmv' Hflk' Hfdt Htok Hv_in Hrest
      imodintro
      isplitl [Ho1 Ho2 Hpark]; · iapply spinMutexShrRel_of_halves cfg Inv γt_canon γt q a hu $$ Hinv Ho1 Ho2 Hpark
      · simp; unfold spinMutexGuardTok; iexact Hfrag_tok'
  · icases HP_sl with ⟨%bs_lk, %bs_dt, %mv_dt, %inner_mv, %x, >⟨%hlk, %huc⟩,
      >Hauth_tok, >Hauth_mv, >Hfmv, >Hflk, >Hfdt, >Htok, >#Hv_in, Hrest⟩
    imodintro; iexists bs_lk, true; isplitr; · ipureintro; exact hlk
    isplitl [Hflk]; · iexact Hflk
    iintro %bs_lk' %locked_next ⟨%himp, %hlk'⟩ Hflk'
    have hln : locked_next = true := himp rfl; subst hln
    imod Hclose $$ [Hauth_tok Hauth_mv Hfmv Hflk' Hfdt Htok Hrest] with -
    · inext; unfold spinMutexInv; iright; iright; ileft
      iexists bs_lk', bs_dt, mv_dt, inner_mv, x; isplitr; · ipureintro; exact ⟨hlk', huc⟩
      iframe Hauth_tok Hauth_mv Hfmv Hflk' Hfdt Htok Hv_in Hrest
    imodintro
    isplitl [Ho1 Ho2 Hpark]; · iapply spinMutexShrRel_of_halves cfg Inv γt_canon γt q a hu $$ Hinv Ho1 Ho2 Hpark
    · simp; itrivial
  · icases HP_sco with ⟨%bs_lk, %bs_dt, %γ_co, %q_co, >%hlk, >Hauth_tok, >Hpark_co, >Hco_p, >Hauth_mv, >Hflk⟩
    imodintro; iexists bs_lk, true; isplitr; · ipureintro; exact hlk
    isplitl [Hflk]; · iexact Hflk
    iintro %bs_lk' %locked_next ⟨%himp, %hlk'⟩ Hflk'
    have hln : locked_next = true := himp rfl; subst hln
    imod Hclose $$ [Hauth_tok Hpark_co Hco_p Hauth_mv Hflk'] with -
    · inext; unfold spinMutexInv; iright; iright; iright; ileft
      iexists bs_lk', bs_dt, γ_co, q_co; isplitr; · ipureintro; exact hlk'
      iframe Hauth_tok Hpark_co Hco_p Hauth_mv Hflk'
    imodintro
    isplitl [Ho1 Ho2 Hpark]; · iapply spinMutexShrRel_of_halves cfg Inv γt_canon γt q a hu $$ Hinv Ho1 Ho2 Hpark
    · simp; itrivial
  · icases HP_oco with ⟨%_, >Hpark_bad, -⟩
    iexfalso; iapply pcellPark_one_l $$ Hpark_bad Hpark

/-- 0-step release accessor for `Drop for SpinMutexGuard` (`SharedLocked → SharedUnlocked`). -/
theorem spinMutex_release_acc (cfg : SpinMutexLayoutCfg T pc H_T) (Inv : H_T.HiTy → IProp GF)
    (γt_canon γt : LLBCThreadId) (q : Qp) (a : SpinMutexId) (w : Unit) (u : LLBCVal) (E : CoPset)
    (hsub : ↑(spinMutexN a.cid_lk) ⊆ E) :
    spinMutexShrRel cfg Inv γt_canon γt q a w u ∗ spinMutexGuardTok a ⊢@{IProp GF}
      |={E, E \ ↑(spinMutexN a.cid_lk)}=> ∃ bs_lk : List ByteVal,
        ⌜cfg.lkDecodesBool bs_lk true⌝ ∗
        pcellFrag a.cid_lk (some bs_lk) ∗
        (∀ bs_lk' : List ByteVal,
          ⌜cfg.lkDecodesBool bs_lk' false⌝ -∗
          pcellFrag a.cid_lk (some bs_lk') ={E \ ↑(spinMutexN a.cid_lk), E}=∗
          spinMutexShrRel cfg Inv γt_canon γt q a w u) := by
  iintro ⟨Hshr, Hgtok⟩; iunfold spinMutexShrRel at Hshr
  icases Hshr with ⟨%g1, %g2, %hu, #Hinv, Ho, Hpark⟩
  icases (CancelableInvariant.instFractionalOwn a.γ_mtx).fractional q.half q.half |>.mp $$ [Ho] with ⟨Ho1, Ho2⟩
  · rw [Qp.half_add_half]; iexact Ho
  imod CancelableInvariant.acc hsub $$ Hinv Ho1 with ⟨HP, Ho1, Hclose⟩
  imod spinMutexInv_sl_of_park_gtok cfg Inv γt_canon a q (E \ ↑(spinMutexN a.cid_lk)) $$ HP Hpark Hgtok with
    ⟨%bs_lk, %bs_dt, %mv_dt, %inner_mv, ⟨%hlk, %huc⟩,
      Hrest, Hauth_tok, Hauth_mv, Hfmv, Hflk, Hfdt, Htok, #Hv_in, Hpark, Hgtok⟩
  imodintro; iexists bs_lk; isplitr; · ipureintro; exact hlk
  isplitl [Hflk]; · iexact Hflk
  iintro %bs_lk' %hlk' Hflk'
  imod pcellAuth_frag_update (some [.Uninit]) $$ Hauth_tok Hgtok with ⟨Hauth_tok', Hfrag_tok'⟩
  imod pcellAuth_frag_update (some (.Uninit :: bs_dt)) $$ Hauth_mv Hfmv with ⟨Hauth_mv', Hfmv'⟩
  imod Hclose $$ [Hauth_tok' Hfrag_tok' Hauth_mv' Hfmv' Hflk' Hfdt Htok Hrest] with -
  · inext; icases Hrest with ⟨%x, Hwand, HInv⟩
    unfold spinMutexInv; iright; ileft
    iexists bs_lk', bs_dt, mv_dt, inner_mv, x; isplitr; · ipureintro; exact ⟨hlk', huc⟩
    iframe Hauth_tok' Hfrag_tok' Hauth_mv' Hfmv' Hflk' Hfdt Htok Hv_in Hwand HInv
  imodintro
  iapply spinMutexShrRel_of_halves cfg Inv γt_canon γt q a hu $$ Hinv Ho1 Ho2 Hpark

/-- `SpinMutexGuard::deref_mut` checkout (`SharedLocked → SharedCheckedOut`): yields `pcellFrag a.cid_dt`
    for `pcell_checkout` plus `▷ (∃ x, H_T.hiOwnVal γt_canon x inner_mv ∗ Inv x)` in `|={E}=>`. -/
theorem spinMutexGuard_checkout (cfg : SpinMutexLayoutCfg T pc H_T) (Inv : H_T.HiTy → IProp GF)
    (γt_canon γt : LLBCThreadId) (q : Qp) (a : SpinMutexId) (w : Unit) (u : LLBCVal) (E : CoPset)
    (hsub : ↑(spinMutexN a.cid_lk) ⊆ E) :
    spinMutexShrRel cfg Inv γt_canon γt q a w u ∗ spinMutexGuardTok a ⊢@{IProp GF}
      |={E}=> ∃ (γ_co : CellId) (bs_dt : List ByteVal) (mv_dt inner_mv : MrValue),
        ⌜cfg.ucDecodes bs_dt mv_dt inner_mv⌝ ∗
        CancelableInvariant.cinv (spinMutexN a.cid_lk) a.γ_mtx (spinMutexInv cfg Inv γt_canon a) ∗
        pcellFrag a.cid_dt (some bs_dt) ∗
        val_valid T pc.env inner_mv H_T.semInterp.resolvedTy.ty ∗
        (▷ ∃ x : H_T.HiTy, H_T.hiOwnVal γt_canon x inner_mv ∗ Inv x) ∗
        spinMutexCheckedOutTok a γ_co q bs_dt := by
  iintro ⟨Hshr, Hgtok⟩; iunfold spinMutexShrRel at Hshr
  icases Hshr with ⟨%_, %_, %_, #Hinv, Ho, Hpark⟩
  icases (CancelableInvariant.instFractionalOwn a.γ_mtx).fractional q.half q.half |>.mp $$ [Ho] with ⟨Ho1, Ho2⟩
  · rw [Qp.half_add_half]; iexact Ho
  icases (instFractionalPCellPark (GF := GF) a.γ_tok 1).fractional q.half q.half |>.mp $$ [Hpark] with ⟨Hp1, Hp2⟩
  · rw [Qp.half_add_half]; iexact Hpark
  imod CancelableInvariant.acc hsub $$ Hinv Ho1 with ⟨HP, Ho1, Hclose⟩
  imod spinMutexInv_sl_of_park_gtok cfg Inv γt_canon a q.half (E \ ↑(spinMutexN a.cid_lk)) $$ HP Hp1 Hgtok with
    ⟨%bs_lk, %bs_dt, %mv_dt, %inner_mv, ⟨%hlk, %huc⟩,
      Hrest, Hauth_tok, Hauth_mv, Hfmv, Hflk, Hfdt, Htok, #Hv_in, Hp1, Hgtok⟩
  imod pcell_alloc (GF := GF) [] with ⟨%γ_co, _, _, Hco_park⟩
  imod pcellPark_update (q_new := q.half) $$ Hco_park with ⟨Hco1, Hco2⟩
  imod pcellAuth_frag_update (some (.Init 2 none :: List.replicate γ_co .Uninit))
    $$ Hauth_tok Hgtok with ⟨Hauth_tok', Hfrag_tok'⟩
  imod Hclose $$ [Hauth_tok' Hp1 Hco1 Hauth_mv Hflk] with -
  · inext; unfold spinMutexInv; iright; iright; iright; ileft
    iexists bs_lk, bs_dt, γ_co, q.half; isplitr; · ipureintro; exact hlk
    iframe Hauth_tok' Hp1 Hco1 Hauth_mv Hflk
  imodintro
  iexists γ_co, bs_dt, mv_dt, inner_mv
  isplitr; · ipureintro; exact huc
  isplitr; · iexact Hinv
  isplitl [Hfdt]; · iexact Hfdt
  isplitr; · iexact Hv_in
  isplitl [Htok Hrest]
  · inext; icases Hrest with ⟨%x, Hwand, HInv⟩
    iexists x; isplitl [Htok Hwand]
    · iapply Hwand $$ Htok
    · iexact HInv
  · ihave Ho' : CancelableInvariant.own (GF := GF) a.γ_mtx q $$ [Ho1 Ho2]
    · have hcomb := (CancelableInvariant.instFractionalOwn (GF := GF) a.γ_mtx).fractional q.half q.half |>.mpr
      rw [Qp.half_add_half] at hcomb; iapply hcomb; iframe Ho1 Ho2
    unfold spinMutexCheckedOutTok; iframe Hfrag_tok' Hp2 Hco2 Ho' Hfmv

/-- 0-step `SpinMutexGuard::deref_mut` borrow expiration (`SharedCheckedOut → SharedLocked`). -/
theorem spinMutexGuard_checkin (cfg : SpinMutexLayoutCfg T pc H_T) (Inv : H_T.HiTy → IProp GF)
    (γt_canon γt : LLBCThreadId) (q : Qp) (a : SpinMutexId) (w : Unit) (u : LLBCVal) (E : CoPset)
    (γ_sh_lk γ_sh_dt : GName) (hu : u = mkSpinMutexShr cfg.lkWrapped cfg.dtWrapped a.cid_lk γ_sh_lk a.cid_dt γ_sh_dt)
    (hsub : ↑(spinMutexN a.cid_lk) ⊆ E)
    (γ_co : CellId) (bs_dt bs_dt' : List ByteVal) (mv_dt' inner_mv' : MrValue) (x' : H_T.HiTy)
    (huc' : cfg.ucDecodes bs_dt' mv_dt' inner_mv') :
    CancelableInvariant.cinv (spinMutexN a.cid_lk) a.γ_mtx (spinMutexInv cfg Inv γt_canon a) -∗
      spinMutexCheckedOutTok a γ_co q bs_dt -∗
      pcellFrag a.cid_dt (some bs_dt') -∗
      val_valid T pc.env inner_mv' H_T.semInterp.resolvedTy.ty -∗
      H_T.hiOwnVal γt_canon x' inner_mv' -∗
      Inv x' ={E}=∗
      spinMutexShrRel cfg Inv γt_canon γt q a w u ∗ spinMutexGuardTok a := by
  unfold spinMutexCheckedOutTok
  iintro #Hinv ⟨Hftok, Hp2, Hco2, Ho, Hfmv⟩ Hfdt' #Hv_in' Hx' HInv'
  icases H_T.hiOwnVal_acc_deref γt_canon x' inner_mv' $$ Hx' with ⟨Htok', Hwand'⟩
  imod CancelableInvariant.acc hsub $$ Hinv Ho with ⟨HP, Ho, Hclose⟩
  iunfold spinMutexInv at HP
  icases HP with (HP_own | HP_su | HP_sl | HP_sco | HP_oco)
  · icases HP_own with ⟨%_, %_, %_, %_, %_, -, -, -, >Hpark_bad, -⟩
    iexfalso; iapply pcellPark_one_l $$ Hpark_bad Hp2
  · icases HP_su with ⟨%_, %_, %_, %_, %_, -, >Hauth_bad, -⟩
    iexfalso; icases pcellAuth_frag_agree $$ Hauth_bad Hftok with %hbad; cases hbad
  · icases HP_sl with ⟨%_, %_, %_, %_, %_, -, >Hauth_bad, -⟩
    iexfalso; icases pcellAuth_frag_agree $$ Hauth_bad Hftok with %hbad; cases hbad
  · icases HP_sco with ⟨%bs_lk, %bs_dt0, %γ_co', %q_co, >%hlk, >Hauth_tok, >Hp1, >Hco1, >Hauth_mv, >Hflk⟩
    icases pcellAuth_frag_agree $$ Hauth_tok Hftok with %hco_eq
    have hcid_eq : γ_co' = γ_co := by
      injection hco_eq with h1; injection h1 with _ hrep
      exact (List.length_replicate (n := γ_co') (a := (AbstractByte.Uninit : ByteVal))).symm.trans
        ((congrArg List.length hrep).trans List.length_replicate)
    subst γ_co'
    icases pcellPark_agree $$ Hco1 Hco2 with %hqeq; subst q_co
    have hpark_comb : pcellPark (GF := GF) a.γ_tok q.half 1 ∗ pcellPark a.γ_tok q.half 1 ⊢
        pcellPark a.γ_tok q 1 := by
      have hc := (instFractionalPCellPark (GF := GF) a.γ_tok 1).fractional q.half q.half |>.mpr
      rw [Qp.half_add_half] at hc; exact hc
    ihave Hpark := hpark_comb $$ [Hp1 Hp2]; · iframe Hp1 Hp2
    imod pcellAuth_frag_update (some [.Init 1 none]) $$ Hauth_tok Hftok with ⟨Hauth_tok', Hftok'⟩
    imod pcellAuth_frag_update (some ((.Init 1 none) :: bs_dt')) $$ Hauth_mv Hfmv with ⟨Hauth_mv', Hfmv'⟩
    imod Hclose $$ [Hauth_tok' Hauth_mv' Hfmv' Hflk Hfdt' Htok' Hwand' HInv'] with -
    · inext; unfold spinMutexInv; iright; iright; ileft
      iexists bs_lk, bs_dt', mv_dt', inner_mv', x'; isplitr; · ipureintro; exact ⟨hlk, huc'⟩
      iframe Hauth_tok' Hauth_mv' Hfmv' Hflk Hfdt' Htok' Hv_in' Hwand' HInv'
    imodintro
    isplitr [Hftok']
    · unfold spinMutexShrRel; iexists γ_sh_lk, γ_sh_dt; isplitr; · ipureintro; exact hu
      iframe Hinv Ho Hpark
    · unfold spinMutexGuardTok; iexact Hftok'
  · icases HP_oco with ⟨%_, >Hpark_bad, -⟩
    iexfalso; iapply pcellPark_one_l $$ Hpark_bad Hp2

/-- Cancelling `into_inner` elimination from `spinMutexHiOwnVal`: cancels `a.γ_mtx` in `|={E}=>`
    to extract `▷ (∃ x, H_T.hiOwnVal γt_canon x inner_mv ∗ Inv x)` together with raw data tokens. -/
theorem spinMutex_into_inner_elim (cfg : SpinMutexLayoutCfg T pc H_T) (Inv : H_T.HiTy → IProp GF)
    (γt_canon γt : LLBCThreadId) (a : SpinMutexId) (mv : MrValue) (E : CoPset)
    (hsub : ↑(spinMutexN a.cid_lk) ⊆ E) :
    spinMutexHiOwnVal cfg Inv γt_canon γt a mv ⊢@{IProp GF}
      |={E}=> ∃ (bs_dt : List ByteVal) (mv_dt inner_mv : MrValue),
        ⌜cfg.ucDecodes bs_dt mv_dt inner_mv⌝ ∗
        (▷ ∃ x : H_T.HiTy, H_T.hiOwnVal γt_canon x inner_mv ∗ Inv x) ∗
        pcellAuth a.cid_dt (some bs_dt) ∗ (∃ q_dt, pcellPark a.cid_dt 1 q_dt) := by
  unfold spinMutexHiOwnVal
  iintro ⟨%b, %bs_lk, %bs_dt, %mv_dt, %inner_mv, ⟨%_, %hlk, %huc⟩,
    #Hinv, Ho, _, Hlf, _, Hda, _, Hdp, Hmvf, Htok⟩
  imod CancelableInvariant.acc_strong E (spinMutexN a.cid_lk) a.γ_mtx 1 (spinMutexInv cfg Inv γt_canon a) hsub
    $$ Hinv Ho with ⟨HP, Ho, Hclose⟩
  imod spinMutexInv_owned_of_frags cfg Inv γt_canon a b bs_lk bs_dt mv_dt inner_mv huc
      (E \ ↑(spinMutexN a.cid_lk)) $$ HP Hlf Hmvf with ⟨Hrest, _, _, _, _, _, _⟩
  imod Hclose $$ %(E \ ↑(spinMutexN a.cid_lk)) [Ho] with -
  · iright; iexact Ho
  rw [LawfulSet.subset_union_diff hsub]
  imodintro
  iexists bs_dt, mv_dt, inner_mv; isplitr; · ipureintro; exact huc
  isplitl [Htok Hrest]
  · inext; icases Hrest with ⟨%x, Hwand, HInv⟩
    iexists x; isplitl [Htok Hwand]
    · iapply Hwand $$ Htok
    · iexact HInv
  iframe Hda Hdp

private theorem spinMutexInv_oco_of_auth_tok (cfg : SpinMutexLayoutCfg T pc H_T)
    (Inv : H_T.HiTy → IProp GF) (γt_canon : LLBCThreadId) (a : SpinMutexId)
    (b : Bool) (E' : CoPset) :
    ▷ spinMutexInv cfg Inv γt_canon a -∗
      pcellAuth a.γ_tok (some [if b then .Init 1 none else .Uninit]) -∗
      |={E'}=> (∃ bs_lk0 : List ByteVal, pcellPark a.γ_tok 1 1 ∗ pcellFrag a.cid_lk (some bs_lk0)) ∗
        pcellAuth a.γ_tok (some [if b then .Init 1 none else .Uninit]) := by
  iintro HP Hauth_tok
  iunfold spinMutexInv at HP
  icases HP with (HP1 | HP2 | HP3 | HP4 | HP5)
  · icases HP1 with ⟨%_, %_, %_, %_, %_, -, >Hauth_bad, -⟩; iexfalso; iapply pcellAuth_excl $$ Hauth_tok Hauth_bad
  · icases HP2 with ⟨%_, %_, %_, %_, %_, -, >Hauth_bad, -⟩; iexfalso; iapply pcellAuth_excl $$ Hauth_tok Hauth_bad
  · icases HP3 with ⟨%_, %_, %_, %_, %_, -, >Hauth_bad, -⟩; iexfalso; iapply pcellAuth_excl $$ Hauth_tok Hauth_bad
  · icases HP4 with ⟨%_, %_, %_, %_, -, >Hauth_bad, -⟩; iexfalso; iapply pcellAuth_excl $$ Hauth_tok Hauth_bad
  · icases HP5 with ⟨%bs_lk0, >Hpark', >Hflk'⟩
    imodintro
    isplitl [Hpark' Hflk']
    · iexists bs_lk0; iframe Hpark' Hflk'
    · iexact Hauth_tok

/-- 0-step `SpinMutex::get_mut(&mut self) -> &mut T` checkout/checkin via `Owned ↔ OwnedCheckedOut`.
    Handles both unlocked (`locked = false`) and guard-forgotten (`locked = true`) states;
    upon expiration, checks `pcellAuth a.cid_lk (some bs_lk)` to restore `spinMutexOwnRel`. -/
theorem spinMutex_get_mut_acc (cfg : SpinMutexLayoutCfg T pc H_T) (Inv : H_T.HiTy → IProp GF)
    (γt_canon γt : LLBCThreadId) (a : SpinMutexId) (v : LLBCVal) (E : CoPset)
    (hsub : ↑(spinMutexN a.cid_lk) ⊆ E) :
    spinMutexOwnRel cfg Inv γt_canon γt a v ⊢@{IProp GF}
      |={E}=> ∃ (b : Bool) (bs_lk bs_dt : List ByteVal) (mv_dt inner_mv : MrValue),
        ⌜v = mkSpinMutexOwn cfg.lkWrapped cfg.dtWrapped a.cid_lk bs_lk a.cid_dt bs_dt ∧
          cfg.lkDecodesBool bs_lk b ∧ cfg.ucDecodes bs_dt mv_dt inner_mv⌝ ∗
        pcellFrag a.cid_dt (some bs_dt) ∗
        (▷ ∃ x : H_T.HiTy, H_T.hiOwnVal γt_canon x inner_mv ∗ Inv x) ∗
        (∀ (bs_dt' : List ByteVal) (mv_dt' inner_mv' : MrValue) (x' : H_T.HiTy),
          ⌜cfg.ucDecodes bs_dt' mv_dt' inner_mv'⌝ -∗
          pcellAuth a.cid_lk (some bs_lk) -∗
          pcellFrag a.cid_dt (some bs_dt') -∗
          val_valid T pc.env inner_mv' H_T.semInterp.resolvedTy.ty -∗
          H_T.hiOwnVal γt_canon x' inner_mv' -∗
          Inv x' ={E}=∗
          pcellAuth a.cid_lk (some bs_lk) ∗
          spinMutexOwnRel cfg Inv γt_canon γt a
            (mkSpinMutexOwn cfg.lkWrapped cfg.dtWrapped a.cid_lk bs_lk a.cid_dt bs_dt')) := by
  unfold spinMutexOwnRel
  iintro ⟨%b, %bs_lk, %bs_dt, %mv_dt, %inner_mv, ⟨%hv, %hlk, %huc⟩,
    #Hinv, Ho, Hflk, Hfdt, Hfmv, Htok, #Hv_in⟩
  icases cinv_own_split_half a.γ_mtx $$ Ho with ⟨Ho1, Ho2⟩
  imod CancelableInvariant.acc hsub $$ Hinv Ho1 with ⟨HP, Ho1, Hclose⟩
  imod spinMutexInv_owned_of_frags cfg Inv γt_canon a b bs_lk bs_dt mv_dt inner_mv huc
      (E \ ↑(spinMutexN a.cid_lk)) $$ HP Hflk Hfmv with
    ⟨Hrest, Hauth_tok, Hfrag_tok, Hpark_tok, Hauth_mv, Hflk, Hfmv⟩
  imod Hclose $$ [Hpark_tok Hflk] with -
  · inext; unfold spinMutexInv; iright; iright; iright; iright; iexists bs_lk; iframe Hpark_tok Hflk
  imodintro
  iexists b, bs_lk, bs_dt, mv_dt, inner_mv
  isplitr; · ipureintro; exact ⟨hv, hlk, huc⟩
  isplitl [Hfdt]; · iexact Hfdt
  isplitl [Htok Hrest]
  · inext; icases Hrest with ⟨%x, Hwand, HInv⟩
    iexists x; isplitl [Htok Hwand]
    · iapply Hwand $$ Htok
    · iexact HInv
  iintro %bs_dt' %mv_dt' %inner_mv' %x' %huc' Hla Hfdt' #Hv_in' Hx' HInv'
  icases H_T.hiOwnVal_acc_deref γt_canon x' inner_mv' $$ Hx' with ⟨Htok', Hwand'⟩
  imod pcellAuth_frag_update (some ((if b then .Init 1 none else .Uninit) :: bs_dt'))
    $$ Hauth_mv Hfmv with ⟨Hauth_mv', Hfmv'⟩
  imod CancelableInvariant.acc hsub $$ Hinv Ho2 with ⟨HP', Ho2, Hclose'⟩
  imod spinMutexInv_oco_of_auth_tok cfg Inv γt_canon a b (E \ ↑(spinMutexN a.cid_lk)) $$ HP' Hauth_tok with
    ⟨⟨%bs_lk0, Hpark', Hflk'⟩, Hauth_tok⟩
  icases pcellAuth_frag_agree $$ Hla Hflk' with %hlkeq
  injection hlkeq with hlk_bs; subst bs_lk0
  imod Hclose' $$ [Hauth_tok Hfrag_tok Hpark' Hauth_mv' Hwand' HInv'] with -
  · inext; unfold spinMutexInv; ileft
    iexists b, bs_dt', mv_dt', inner_mv', x'; isplitr; · ipureintro; exact huc'
    isplitl [Hauth_tok]; · iexact Hauth_tok
    isplitl [Hfrag_tok]; · iexact Hfrag_tok
    iframe Hpark' Hauth_mv' Hv_in' Hwand' HInv'
  imodintro
  ihave Ho' := cinv_own_combine_half a.γ_mtx $$ Ho1 Ho2
  isplitl [Hla]; · iexact Hla
  · iexists b, bs_lk, bs_dt', mv_dt', inner_mv'; isplitr; · ipureintro; exact ⟨rfl, hlk, huc'⟩
    iframe Hinv Ho' Hflk' Hfdt' Hfmv' Htok' Hv_in'

/-- Ergonomic `SpinMutexLayoutCfg` constructor for standard 2-field structs
    `(lkInnerTy or ucTupleTy lkInnerTy, H_T.ty or ucTupleTy H_T.ty)`. -/
def SpinMutexLayoutCfg.mkStd
    (lkInnerTy : Ty) (lkSz : Size) (lkAl : Align) (lkWrapped : Bool)
    (hlk_in_wf : lkInnerTy.Wf T pc.env.prog)
    (hlk_in_lay : lkInnerTy.layout? T = some (.Sized lkSz lkAl))
    (hlk_in_noSafe : lkInnerTy.hasNoSafePtrs = true)
    (lkInValOfBool : Bool → MrValue)
    (hlk_in_val_valid : ∀ b, ⊢@{IProp GF} val_valid T pc.env (lkInValOfBool b) lkInnerTy)
    (hlk_val_inj : ∀ {b₁ b₂}, lkInValOfBool b₁ = lkInValOfBool b₂ → b₁ = b₂)
    (dtWrapped : Bool) (dtSz : Size) (dtAl : Align)
    (hT_lay : H_T.semInterp.resolvedTy.ty.layout? T = some (.Sized dtSz dtAl))
    (off_lk off_dt : Offset) (head : TupleHeadLayout) (rty : ResolvedTy)
    (hrty_ty : rty.ty = .Tuple
      [(off_lk, if lkWrapped then ucTupleTy lkInnerTy lkSz lkAl else lkInnerTy),
       (off_dt, if dtWrapped then ucTupleTy H_T.semInterp.resolvedTy.ty dtSz dtAl
                else H_T.semInterp.resolvedTy.ty)] head none)
    (hrty_wf : LLBC.Poly.ResolvedTyWf T pc.env.prog rty)
    (hrty_ns : rty.isCycleStub = false) (hrty_sized : rty.pointee.layout.isSized = true)
    (hrty_freeze : rty.pointee.freeze = false)
    (hfield_align : lkAl ≤ head.align ∧ lkAl.isAligned off_lk.bytes = true ∧
                    dtAl ≤ head.align ∧ dtAl.isAligned off_dt.bytes = true) :
    SpinMutexLayoutCfg T pc H_T :=
  have hmod_lk := Ty.wf_layout_sized_aligned T pc.env.prog lkInnerTy lkSz lkAl hlk_in_wf hlk_in_lay
  have hT_wf := H_T.semInterp.tyWf.ty_wf
  have hmod_dt := Ty.wf_layout_sized_aligned T pc.env.prog H_T.semInterp.resolvedTy.ty dtSz dtAl hT_wf hT_lay
  { lkTy := if lkWrapped then ucTupleTy lkInnerTy lkSz lkAl else lkInnerTy
    lkInnerTy, lkSz, lkAl, lkWrapped
    hlk_wf := by cases lkWrapped <;> simp [ucTupleTy_wf, hlk_in_wf, hlk_in_lay]
    hlk_lay := by cases lkWrapped <;> simp [ucTupleTy_layout?, hmod_lk, hlk_in_lay]
    hlk_inner_lay := hlk_in_lay
    hlk_noSafe := by cases lkWrapped <;> simp [ucTupleTy_hasNoSafePtrs, hlk_in_noSafe]
    lkValOfBool := if lkWrapped then fun b => .Tuple [lkInValOfBool b] else lkInValOfBool
    hlk_val_valid b := by
      cases lkWrapped
      · exact hlk_in_val_valid b
      · exact (hlk_in_val_valid b).trans (ucTupleTy_val_valid_iff pc.env (lkInValOfBool b) lkInnerTy lkSz lkAl).mpr
    hlk_val_inj {b₁ b₂} h := by
      cases lkWrapped
      · exact hlk_val_inj h
      · simp only [↓reduceIte] at h; injection h with h1; injection h1 with h2; exact hlk_val_inj h2
    dtTy := if dtWrapped then ucTupleTy H_T.semInterp.resolvedTy.ty dtSz dtAl else H_T.semInterp.resolvedTy.ty
    dtInnerTy := H_T.semInterp.resolvedTy.ty
    dtSz, dtAl, dtWrapped
    hdt_wf := by cases dtWrapped <;> simp [ucTupleTy_wf, hT_wf, hT_lay]
    hdt_lay := by cases dtWrapped <;> simp [ucTupleTy_layout?, hmod_dt, hT_lay]
    hdt_inner_lay := hT_lay, hT_lay
    dtWrapMv := if dtWrapped then fun mv => .Tuple [mv] else id
    dtUnwrapMv? := if dtWrapped then (fun | .Tuple [mv] => some mv | _ => none) else some
    hdt_wrap_unwrap inner := by cases dtWrapped <;> rfl
    hdt_unwrap_wrap mv inner h := by
      cases dtWrapped
      · cases h; rfl
      · cases mv with | Tuple fs => rcases fs with _ | ⟨x, _ | _⟩ <;> simp at h; subst h; rfl | _ => simp at h
    hdt_wrap_inj h := by
      cases dtWrapped
      · exact h
      · simp only [↓reduceIte] at h; injection h with h1; injection h1
    hdt_live_pts_iff p dq inner := by
      cases dtWrapped
      · exact .rfl
      · exact ucTupleTy_live_place_pts_iff pc.env p dq inner _ dtSz dtAl hT_wf hT_lay
    hdt_val_valid_iff inner := by
      cases dtWrapped
      · exact .rfl
      · exact ucTupleTy_val_valid_iff pc.env inner _ dtSz dtAl
    hdt_check_deref SpawnOblig Ms tid inner D Φ h := by
      cases dtWrapped
      · exact h
      · exact ucTupleTy_checkValueDerefLang SpawnOblig NoErrPost Ms tid pc.env inner _ dtSz dtAl D Φ h
    off_lk, off_dt, head, rty, hrty_ty, hrty_wf, hrty_ns, hrty_sized, hrty_freeze, hfield_align }

end SpinMutexSyncAndOps

end Aeneas.Stdlib

