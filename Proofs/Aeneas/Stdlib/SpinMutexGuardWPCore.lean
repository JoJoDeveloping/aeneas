/-
  Wave-4A Part 2: `SpinMutexGuard` & `SpinMutex` Destruction/Exclusive Access (`Aeneas.Stdlib.SpinMutexGuardWPCore`, `M73a2`).

  Layered directly on frozen `SpinMutexOpsWPCore` (zero `OwnVal*`/`OwnState*` imports so it
  compiles independently of `B3a`):
  - **Section 5.1**: Layer-1 backward-closure `ITree`s (`spin_mutex_guard_deref_mut_back_itree`,
    `spin_mutex_get_mut_back_closure_itree`) and `wpWith` coupling laws.
  - **Section 5.2**: 0-step `HiTyRel` (`ownHiPlace` / `shrHiPlace`) bridges from `spinMutexGuardRel`
    and `H_mtx.ownHiPlace`, guard deref/tuple-field helpers, and `spinMutexReleaseSpec` (`AtomicStore false`).
  - **Section 5.3**: `<SpinMutexGuard<'a, T> as Deref>::deref` & `DerefMut::deref_mut`
    (general `Auth`/`BackWp` specs for all `q : Qp`, plus `ownHiPlace`/`shrHiPlace` `Hi` specs at `q = 1 ∨ ZST`).
  - **Section 5.4**: `<SpinMutexGuard<'a, T> as Drop>::drop` & `SpinMutexGuard` `drop_glue`.
  - **Section 5.5**: `SpinMutex::get_mut(&mut self) -> &mut T` (backward-closure `HiBackWpSpec`) &
    `SpinMutex::into_inner(self) -> T`.
  - **Section 6**: Silent kernel sanity canaries (`0` banned tokens).
-/
import Proofs.Aeneas.Stdlib.SpinMutexOpsWPCore

set_option autoImplicit false
set_option relaxedAutoImplicit false

local stepindex Nat

namespace Aeneas.Stdlib

open _root_.Iris _root_.Iris.Std _root_.Iris.Algebra _root_.Iris.BI _root_.Iris.ProofMode
open _root_.IrisITree
open _root_.Specr _root_.MiniRust _root_.MiniRust.Poly _root_.MiniRust.Iris
open _root_.LLBC _root_.LLBC.Poly _root_.LLBC.Lib _root_.LLBC.IrisExt _root_.LLBC.Showcases
open _root_.Aeneas.HiRel _root_.Aeneas.ITree _root_.Aeneas.IrisWP

local notation "CellId" => _root_.LLBC.CellId
local notation "ByteVal" => _root_.LLBC.ByteVal
local notation "NoErrPost" => _root_.MiniRust.Iris.NoErrPost

/-! ## Section 5.1: Layer-1 Backward-Closure `ITree`s & `wpWith` Laws -/

section Layer1BackClosures

variable {Eff : _root_.ITree.Effect.{0}} {α : Type}

/-- Backward-closure Layer-1 `ITree` for `<SpinMutexGuard<'a, T> as DerefMut>::deref_mut`:
    returns `(x_old, fun x_new => pure (g.setVal x_new))` so the borrow-end continuation updates `SpinMutexGuardVal`. -/
def spin_mutex_guard_deref_mut_back_itree (g : SpinMutexGuardVal α) :
    _root_.ITree.ITree (termE ⊕ₑ Eff) (α × (α → _root_.ITree.ITree (termE ⊕ₑ Eff) (SpinMutexGuardVal α))) :=
  pure (g.val, fun x_new => pure (g.setVal x_new))

/-- Backward-closure Layer-1 `ITree` for `SpinMutex::get_mut(&mut self)`:
    acquires `x_old` immediately and defers `SpinMutexE.release mid x_new` into the region-end continuation. -/
def spin_mutex_get_mut_back_closure_itree [SpinMutexE α -< Eff] (mid : MutexId) :
    _root_.ITree.ITree (termE ⊕ₑ Eff) (α × (α → _root_.ITree.ITree (termE ⊕ₑ Eff) Unit)) := do
  let x_old ← SpinMutexE.acquire mid
  pure (x_old, fun x_new => SpinMutexE.release mid x_new)

section Couplings

variable {GF : BundledGFunctors} {hlc : HasLC} [InvGS_gen hlc GF] {M : CoPset} {TermPost : TerminationInfo → IProp GF}

theorem wpWith_spin_mutex_guard_deref_mut_back_coupled (MSpecs : MagicSpecs GF Eff)
    (g : SpinMutexGuardVal α) (Φ : α × (α → _root_.ITree.ITree (termE ⊕ₑ Eff) (SpinMutexGuardVal α)) → IProp GF) :
    Φ (g.val, fun x_new => pure (g.setVal x_new)) ⊢@{IProp GF}
      wpWith MSpecs M TermPost (spin_mutex_guard_deref_mut_back_itree (Eff := Eff) g) Φ := by
  unfold spin_mutex_guard_deref_mut_back_itree; rw [wpWith_pure]; exact fupd_intro

theorem wpWith_spin_mutex_get_mut_back_closure_consume [sub : SpinMutexE α -< Eff] {MSpecs : MagicSpecs GF Eff}
    (ms : SpinMutexMagicSub GF Eff α MSpecs) (mid : MutexId) (x_old : α)
    (Φ : α × (α → _root_.ITree.ITree (termE ⊕ₑ Eff) Unit) → IProp GF) :
    wpWith MSpecs M TermPost (spin_mutex_get_mut_back_closure_itree (Eff := Eff) mid) Φ ⊢@{IProp GF}
      |={M}=> Φ (x_old, fun x_new => spin_mutex_get_mut_back_itree (Eff := Eff) mid x_new) := by
  unfold spin_mutex_get_mut_back_closure_itree spin_mutex_get_mut_back_itree SpinMutexE.acquire SpinMutexE.release
  rw [wpWith_bind_eq]; iintro H
  imod (wpWith_spin_mutex_acquire_consume ms mid x_old _) $$ H with Hw
  have hpure := wpWith_pure (GF := GF) (MSpecs := MSpecs) (M := M) (TermPost := TermPost)
    (x_old, fun x_new : α => _root_.ITree.Effect.trigger (E₁ := SpinMutexE α) (E₂ := termE ⊕ₑ Eff) (.release mid x_new)) Φ
  irevert Hw; rw [hpure]; iintro Hw; iexact Hw

end Couplings

end Layer1BackClosures

/-! ## Section 5.2: 0-Step `HiTyRel` Resource Bridges, Guard Helpers, & `spinMutexReleaseSpec` -/

section SpinMutexGuardBridges

variable {T : Type} [Target T] {GF : BundledGFunctors} {hlc : HasLC} [InvGS_gen hlc GF] [BasicMemGS T GF]
  [LLBCBaseGS GF] {Eff₀ : _root_.ITree.Effect.{0}} {pc : ProgCtx T} {H_T : HiTyRel T GF Eff₀ pc}

omit [InvGS_gen hlc GF] [LLBCBaseGS GF] in
private theorem sm_live_place_pts_of_place_pts_zst (env : GlobalEnv (BasicMem T)) (p : MrPlace) (dq : DFrac)
    (mv : MrValue) (ty : Ty) (sz : Size) (al : Align) (hlay : ty.layout? T = some (.Sized sz al)) (hz : sz.bytesNat = 0) :
    place_pts T env p dq mv ty ⊢@{IProp GF} live_place_pts T env p dq mv ty := by
  iintro Hpts
  icases place_pts_decode T env p dq mv ty $$ Hpts with ⟨%bs, %hdec, Hraw, #Hv⟩
  unfold live_place_pts; iexists bs; isplitr; { ipureintro; exact hdec }
  isplitl [Hraw]
  · iunfold place_pts_raw at Hraw; unfold live_place_pts_raw
    icases Hraw with ⟨%id, %kind, %ba, %asz, %aal, %off, %sz', %al', %hp, #Hi, Hsl⟩
    have hsz' : sz = sz' := by have h := hp.2.2.2.1; rw [hlay] at h; cases h; rfl
    have hlen0 : bs.length = 0 := hp.2.2.2.2.2.2.trans (hsz' ▸ hz)
    have hbs : bs = [] := List.length_eq_zero_iff.mp hlen0
    subst hbs
    iexists id, kind, ba, asz, aal, off, sz', al'; isplitr; { ipureintro; exact hp }
    isplitr; { iexact Hi }; iapply (live_slice_pts_nil id off dq).mpr; itrivial
  · iexact Hv

omit [InvGS_gen hlc GF] [LLBCBaseGS GF] in
private theorem sm_place_pts_of_live_place_pts (env : GlobalEnv (BasicMem T)) (p : MrPlace) (dq : DFrac)
    (mv : MrValue) (ty : Ty) :
    live_place_pts T env p dq mv ty ⊢@{IProp GF} place_pts T env p dq mv ty := by
  iintro Hpts
  icases live_place_pts_decode env p dq mv ty $$ Hpts with ⟨%bs, %hdec, Hraw, #Hv⟩
  unfold place_pts; iexists bs; isplitr; { ipureintro; exact hdec }
  isplitl [Hraw]; { iapply live_place_pts_raw_to_place_pts_raw; iexact Hraw }; iexact Hv

/-- Open `spinMutexGuardRel` into `H_T.ownHiPlace γt (placeOffset p_mtx cfg.off_dt) x v_dt` whenever `q = 1 ∨ cfg.dtSz.bytesNat = 0`,
    returning a 0-step restoring wand accepting updated `(x', v_dt')` and `Inv x'`. -/
theorem spinMutexGuardRel_acc_hiOwnPlace (cfg : SpinMutexLayoutCfg T pc H_T) (dtBr : SpinMutexDtPlaceBridge cfg)
    (Inv : H_T.HiTy → IProp GF) (γt_canon γt : LLBCThreadId) (q : Qp) (a : SpinMutexId) (u : LLBCVal) (p_mtx : MrPlace)
    (x : H_T.HiTy) (mv_g : MrValue) (hfit_dt : cfg.off_dt.raw + cfg.dtSz.raw ≤ cfg.head.headSizeAndAlign.1.raw)
    (hq_or_zst : q = 1 ∨ cfg.dtSz.bytesNat = 0) :
    spinMutexGuardRel cfg Inv γt_canon γt q a u p_mtx x mv_g ⊢@{IProp GF}
      |={⊤}=> ∃ (v_dt : LLBCVal),
        ⌜mv_g = .Tuple [.Ptr p_mtx.ptr] ∧ p_mtx.aligned = true ∧ p_mtx.ptr.metadata = none⌝ ∗
        H_T.ownHiPlace γt (placeOffset p_mtx cfg.off_dt) x v_dt ∗
        live_place_inbounds T (placeOffset p_mtx cfg.off_dt) cfg.dtSz ∗ Inv x ∗
        (∀ (x' : H_T.HiTy) (v_dt' : LLBCVal),
          H_T.ownHiPlace γt (placeOffset p_mtx cfg.off_dt) x' v_dt' -∗ Inv x' ={⊤}=∗
          spinMutexGuardRel cfg Inv γt_canon γt q a u p_mtx x' mv_g) := by
  let p_dt := placeOffset p_mtx cfg.off_dt
  have hsized : H_T.semInterp.resolvedTy.pointee.layout.isSized = true := by
    have hl := H_T.semInterp.tyWf.layout_eq; rw [cfg.hT_lay] at hl; have h2 := Option.some.inj hl; rw [← h2]; rfl
  unfold spinMutexGuardRel
  iintro ⟨%γ_sh_lk, %γ_sh_dt, %γ_co, %bs_dt_orig, %inner_mv, %id_m, %off_m, %id_dt, %off_dt, %kind_dt, %ba_dt, %asz_dt, %aal_dt,
    %hpure, #Hinb, #Hm_m, Hlk_sh, Hgaps, Hdt_wrap_m, #Hm_dt, #Hi_dt, Hal_dt, #Hinv_dt, Hco_dt, Hpts_dt, Hx, HInv, #Hinv, Hco_tok⟩
  ihave #Hinb_dt := (live_place_inbounds_offset p_mtx cfg.head.headSizeAndAlign.1 cfg.off_dt cfg.dtSz hfit_dt) $$ Hinb
  ihave Hpts_in := (dtBr.dt_place_pts_iff p_dt (.own 1) inner_mv).mp $$ Hpts_dt
  by_cases hz : cfg.dtSz.bytesNat = 0
  · ihave Hlive := sm_live_place_pts_of_place_pts_zst pc.env p_dt (.own 1) inner_mv H_T.semInterp.resolvedTy.ty cfg.dtSz cfg.dtAl cfg.hT_lay hz $$ Hpts_in
    imod (H_T.hi_store_val_hiPlace γt p_dt x inner_mv ⊤ hsized CoPset.subseteq_top) $$ [Hlive Hx] with ⟨%v_dt, Hhi⟩; · iframe Hlive Hx
    imodintro; iexists v_dt; isplitr; { ipureintro; exact ⟨hpure.1, hpure.2.2.1, hpure.2.2.2.1⟩ }
    isplitl [Hhi]; { iexact Hhi }; isplitr; { iexact Hinb_dt }; isplitl [HInv]; { iexact HInv }
    iintro %x' %v_dt' Hhi' HInv'
    icases H_T.hi_load_val_hiPlace γt p_dt x' v_dt' hsized $$ Hhi' with ⟨%inner_mv', Hlive', _, Hx'⟩
    ihave Hpts_in' := sm_place_pts_of_live_place_pts pc.env p_dt (.own 1) inner_mv' H_T.semInterp.resolvedTy.ty $$ Hlive'
    ihave Hpts_wrap' := (dtBr.dt_place_pts_iff p_dt (.own 1) inner_mv').mpr $$ Hpts_in'
    imodintro; iexists γ_sh_lk, γ_sh_dt, γ_co, bs_dt_orig, inner_mv', id_m, off_m, id_dt, off_dt, kind_dt, ba_dt, asz_dt, aal_dt
    isplitr; { ipureintro; exact hpure }; iframe Hinb Hm_m Hlk_sh Hgaps Hdt_wrap_m Hm_dt Hi_dt Hal_dt Hinv_dt Hco_dt Hpts_wrap' Hx' HInv' Hinv Hco_tok
  · have hq1 : q = 1 := by rcases hq_or_zst with rfl | hz'; rfl; exact absurd hz' hz
    subst hq1
    have hpos_dt : cfg.dtSz.bytesNat > 0 := Nat.pos_of_ne_zero hz
    have hasz_dt : asz_dt.bytesNat > 0 := hpure.2.2.2.2.2 hpos_dt
    irevert Hal_dt; rw [dite_eq_left_of_eq_true (eq_true hasz_dt)]; iintro Hal_dt
    have hlive_mk : place_pts T pc.env p_dt (.own 1) inner_mv H_T.semInterp.resolvedTy.ty ∗
        alloc_info (T := T) id_dt kind_dt ba_dt asz_dt aal_dt ∗
        alloc_alive_nat T id_dt kind_dt asz_dt (.own 1) (qp_nat_inv asz_dt.bytesNat hasz_dt) cfg.dtSz.bytesNat ⊢@{IProp GF}
        live_place_pts T pc.env p_dt (.own 1) inner_mv H_T.semInterp.resolvedTy.ty := by
      iintro ⟨Hp_p, #Hi_in, Hal_p⟩
      icases place_pts_decode T pc.env p_dt (.own 1) inner_mv H_T.semInterp.resolvedTy.ty $$ Hp_p with ⟨%bs, %hdec, Hraw, #Hv⟩
      irevert Hal_p
      rw [(alloc_alive_nat_pos id_dt kind_dt asz_dt (.own 1) (qp_nat_inv asz_dt.bytesNat hasz_dt) cfg.dtSz.bytesNat hpos_dt).to_eq]
      rw [← qp_nat_inv_default_pos asz_dt.bytesNat hasz_dt]
      iintro Hal_p
      unfold live_place_pts; iexists bs; isplitr; { ipureintro; exact hdec }; isplitl [Hi_in Hraw Hal_p]; {
        iapply (live_place_pts_raw_to_raw_and_alive pc.env p_dt (.own 1) bs H_T.semInterp.resolvedTy.ty cfg.dtSz cfg.dtAl cfg.hT_lay hpos_dt).mpr
        iexists id_dt, kind_dt, ba_dt, asz_dt, aal_dt; isplitr; { ipureintro; exact ⟨hpure.2.2.2.2.1, hasz_dt⟩ }; isplitr; { iexact Hi_in }; isplitl [Hraw]; { iexact Hraw }; iexact Hal_p
      }; iexact Hv
    ihave Hlive := hlive_mk $$ [Hpts_in Hal_dt]; · isplitl [Hpts_in]; { iexact Hpts_in }; isplitr; { iexact Hi_dt }; iexact Hal_dt
    imod (H_T.hi_store_val_hiPlace γt p_dt x inner_mv ⊤ hsized CoPset.subseteq_top) $$ [Hlive Hx] with ⟨%v_dt, Hhi⟩; · iframe Hlive Hx
    imodintro; iexists v_dt; isplitr; { ipureintro; exact ⟨hpure.1, hpure.2.2.1, hpure.2.2.2.1⟩ }
    isplitl [Hhi]; { iexact Hhi }; isplitr; { iexact Hinb_dt }; isplitl [HInv]; { iexact HInv }
    iintro %x' %v_dt' Hhi' HInv'
    icases H_T.hi_load_val_hiPlace γt p_dt x' v_dt' hsized $$ Hhi' with ⟨%inner_mv', Hlive', #Hv', Hx'⟩
    icases live_place_pts_decode pc.env p_dt (.own 1) inner_mv' H_T.semInterp.resolvedTy.ty $$ Hlive' with ⟨%bs', %hdec', Hraw_live', _⟩
    icases (live_place_pts_raw_to_raw_and_alive pc.env p_dt (.own 1) bs' H_T.semInterp.resolvedTy.ty cfg.dtSz cfg.dtAl cfg.hT_lay hpos_dt).mp $$ Hraw_live' with
      ⟨%id2, %k2, %ba2, %asz2, %aal2, %hpa2, #Hi2, Hraw', Hal'⟩
    have hid2 : id_dt = id2 := by have h := hpure.2.2.2.2.1; rw [hpa2.1] at h; cases h; rfl
    subst hid2; ihave %heq := alloc_info_agree (T := T) id_dt kind_dt k2 ba_dt ba2 asz_dt asz2 aal_dt aal2 $$ Hi_dt Hi2
    obtain ⟨rfl, rfl, rfl, rfl⟩ := heq
    irevert Hal'
    rw [qp_nat_inv_default_pos asz_dt.bytesNat hasz_dt, ← (alloc_alive_nat_pos id_dt kind_dt asz_dt (.own 1) (qp_nat_inv asz_dt.bytesNat hasz_dt) cfg.dtSz.bytesNat hpos_dt).to_eq]
    iintro Hal'
    ihave Hpts_in' : place_pts T pc.env p_dt (.own 1) inner_mv' H_T.semInterp.resolvedTy.ty $$ [Hraw']
    · unfold place_pts; iexists bs'; isplitr; { ipureintro; exact hdec' }; isplitl [Hraw']; { iexact Hraw' }; iexact Hv'
    ihave Hpts_wrap' := (dtBr.dt_place_pts_iff p_dt (.own 1) inner_mv').mpr $$ Hpts_in'
    imodintro; iexists γ_sh_lk, γ_sh_dt, γ_co, bs_dt_orig, inner_mv', id_m, off_m, id_dt, off_dt, kind_dt, ba_dt, asz_dt, aal_dt
    isplitr; { ipureintro; exact hpure }; isplitr; { iexact Hinb }; isplitr; { iexact Hm_m }; isplitl [Hlk_sh]; { iexact Hlk_sh }
    isplitl [Hgaps]; { iexact Hgaps }; isplitl [Hdt_wrap_m]; { iexact Hdt_wrap_m }; isplitr; { iexact Hm_dt }; isplitr; { iexact Hi_dt }
    isplitl [Hal']; { rw [dite_eq_left_of_eq_true (eq_true hasz_dt)]; iexact Hal' }; iframe Hinv_dt Hco_dt Hpts_wrap' Hx' HInv' Hinv Hco_tok

/-- Open `spinMutexGuardRel` into `H_T.shrHiPlace γt 1 (placeOffset p_mtx cfg.off_dt) x w_dt u_dt` whenever
    `q = 1 ∨ cfg.dtSz.bytesNat = 0`, with a `NaPool`-threading restore wand back into `spinMutexGuardRel ... x`. -/
theorem spinMutexGuardRel_acc_hiShrPlace (cfg : SpinMutexLayoutCfg T pc H_T) (dtBr : SpinMutexDtPlaceBridge cfg)
    (Inv : H_T.HiTy → IProp GF) (γt_canon γt : LLBCThreadId) (q : Qp) (a : SpinMutexId) (u : LLBCVal) (p_mtx : MrPlace)
    (x : H_T.HiTy) (mv_g : MrValue) {F : CoPset}
    (hfit_dt : cfg.off_dt.raw + cfg.dtSz.raw ≤ cfg.head.headSizeAndAlign.1.raw) (hq_or_zst : q = 1 ∨ cfg.dtSz.bytesNat = 0) :
    spinMutexGuardRel cfg Inv γt_canon γt q a u p_mtx x mv_g ∗ NaPool γt F ⊢@{IProp GF}
      |={⊤}=> ∃ (w_dt : H_T.ShrWit) (u_dt : LLBCVal),
        ⌜mv_g = .Tuple [.Ptr p_mtx.ptr] ∧ p_mtx.aligned = true ∧ p_mtx.ptr.metadata = none⌝ ∗
        H_T.shrHiPlace γt 1 (placeOffset p_mtx cfg.off_dt) x w_dt u_dt ∗
        live_place_inbounds T (placeOffset p_mtx cfg.off_dt) cfg.dtSz ∗ NaPool γt F ∗
        (∀ F_end : CoPset,
          H_T.shrHiPlace γt 1 (placeOffset p_mtx cfg.off_dt) x w_dt u_dt -∗ NaPool γt F_end ={⊤}=∗
          spinMutexGuardRel cfg Inv γt_canon γt q a u p_mtx x mv_g ∗ NaPool γt F_end) := by
  iintro ⟨Hgd, Hpool⟩
  imod (spinMutexGuardRel_acc_hiOwnPlace cfg dtBr Inv γt_canon γt q a u p_mtx x mv_g hfit_dt hq_or_zst) $$ Hgd with ⟨%v_dt, %hpure, Hown, #Hinb_dt, HInv, Hclose⟩
  imod (H_T.hi_share_hiPlace γt (placeOffset p_mtx cfg.off_dt) x v_dt ⊤ F CoPset.subseteq_top) $$ [Hown Hpool] with ⟨%w_dt, %u_dt, _, Hshr, Hpool'⟩; · iframe Hown Hpool
  imodintro; iexists w_dt, u_dt; isplitr; { ipureintro; exact hpure }; isplitl [Hshr]; { iexact Hshr }; isplitr; { iexact Hinb_dt }; isplitl [Hpool']; { iexact Hpool' }
  iintro %F_end Hshr' Hpool_e
  imod (H_T.hi_unshare_hiPlace γt (placeOffset p_mtx cfg.off_dt) x w_dt u_dt ⊤ F_end (CoPset.subseteq_trans (H_T.hiUnshareMask_sub x w_dt u_dt) CoPset.subseteq_top)) $$ [Hshr' Hpool_e] with ⟨%v_dt', _, Hown', Hpool_e'⟩
  · iframe Hshr' Hpool_e
  imod Hclose $$ %x %v_dt' Hown' HInv with Hgd'; imodintro; iframe Hgd' Hpool_e'

/-- Convert `live_place_pts T pc.env p_dt (.own 1) inner_mv ... ∗ H_T.hiOwnVal γt x inner_mv`
    into `H_T.ownHiPlace γt p_dt x v_dt` at `⊤` (`0` steps, no `▷`). -/
theorem spinMutex_ownHiPlace_of_pts (cfg : SpinMutexLayoutCfg T pc H_T)
    (γt : LLBCThreadId) (p_dt : MrPlace) (x : H_T.HiTy) (inner_mv : MrValue) :
    live_place_pts T pc.env p_dt (.own 1) inner_mv H_T.semInterp.resolvedTy.ty ∗ H_T.hiOwnVal γt x inner_mv ⊢@{IProp GF}
      |={⊤}=> ∃ v_dt : LLBCVal, H_T.ownHiPlace γt p_dt x v_dt := by
  have hsized : H_T.semInterp.resolvedTy.pointee.layout.isSized = true := by
    have hl := H_T.semInterp.tyWf.layout_eq; rw [cfg.hT_lay] at hl; have h2 := Option.some.inj hl; rw [← h2]; rfl
  exact H_T.hi_store_val_hiPlace γt p_dt x inner_mv ⊤ hsized CoPset.subseteq_top

/-- Unpack `H_T.ownHiPlace γt p_dt x' v_dt'` back to `live_place_pts ∗ val_valid ∗ H_T.hiOwnVal` (`0` steps). -/
theorem spinMutex_pts_of_ownHiPlace (cfg : SpinMutexLayoutCfg T pc H_T)
    (γt : LLBCThreadId) (p_dt : MrPlace) (x' : H_T.HiTy) (v_dt' : LLBCVal) :
    H_T.ownHiPlace γt p_dt x' v_dt' ⊢@{IProp GF}
      ∃ inner_mv' : MrValue,
        live_place_pts T pc.env p_dt (.own 1) inner_mv' H_T.semInterp.resolvedTy.ty ∗
        val_valid T pc.env inner_mv' H_T.semInterp.resolvedTy.ty ∗
        H_T.hiOwnVal γt x' inner_mv' := by
  have hsized : H_T.semInterp.resolvedTy.pointee.layout.isSized = true := by
    have hl := H_T.semInterp.tyWf.layout_eq; rw [cfg.hT_lay] at hl; have h2 := Option.some.inj hl; rw [← h2]; rfl
  exact H_T.hi_load_val_hiPlace γt p_dt x' v_dt' hsized

/-- Extract `ptr_inbounds_alive` for `p_gd` from `live_place_pts ... gcfg.guardTy ∗ live_place_inbounds ... (Target.ptrSize T)`. -/
theorem sm_guard_ptr_inbounds_vs (cfg : SpinMutexLayoutCfg T pc H_T) (gcfg : SpinMutexGuardLayoutCfg T cfg)
    (p_gd p_mtx : MrPlace) :
    iprop(live_place_pts T pc.env p_gd (.own 1) (.Tuple [.Ptr p_mtx.ptr]) gcfg.guardTy ∗
      live_place_inbounds T p_gd (Target.ptrSize T)) ⊢@{IProp GF}
      ∃ dq : DFrac, ptr_inbounds_alive T p_gd.ptr.thin_pointer (Target.ptrSize T).bytes dq ∗
        (ptr_inbounds_alive T p_gd.ptr.thin_pointer (Target.ptrSize T).bytes dq -∗
          live_place_pts T pc.env p_gd (.own 1) (.Tuple [.Ptr p_mtx.ptr]) gcfg.guardTy ∗
          live_place_inbounds T p_gd (Target.ptrSize T)) := by
  iintro ⟨Hpts, #Hinb⟩
  ihave Hacc := live_place_pts_to_ptr_inbounds_acc pc.env p_gd (.own 1) (.Tuple [.Ptr p_mtx.ptr]) gcfg.guardTy
      (Target.ptrSize T) (Target.ptrAlign T) gcfg.hguard_lay $$ [Hpts]
  · isplitl [Hpts]; { iexact Hpts }; iexact Hinb
  icases Hacc with ⟨%dq, Hraw, Hpi, Hback⟩
  iexists dq; isplitl [Hpi]; { iexact Hpi }; iintro Hpi'; isplitl [Hback Hraw Hpi']; { iapply Hback $$ Hraw Hpi' }; iexact Hinb

end SpinMutexGuardBridges

section SpinMutexGuardCfgHelpers

variable {T : Type} [Target T] {GF : BundledGFunctors} {hlc : HasLC} [InvGS_gen hlc GF] [BasicMemGS T GF]
  [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF] [LLBCBaseGS GF]
  {Eff₀ : _root_.ITree.Effect.{0}} {pc : ProgCtx T} {H_T : HiTyRel T GF Eff₀ pc}

/-- 1-arg function entry helper preserving stack-slot bounds (`0 < p0.addr`, alignment, and `inBounds`)
    for by-value arguments passed on the stack (e.g., `SpinMutex::into_inner(self)`). -/
theorem sm_enter_1arg_inbounds (TermPost : TerminationInfo → IProp GF) (func : Function) (ret a0 : LocalName) (b0 : BbName)
    (a0Ty retTy : Ty) (asz rsz : Size) (aal ral : Align)
    (inVal : MrValue) (spec : LFnSpec GF) (Extra : LLBCThreadId → IProp GF)
    (hargs : func.args = [a0]) (hret : func.ret = ret) (hstart : func.start = b0)
    (hfret : func.locals.get ret = some retTy) (hfa0 : func.locals.get a0 = some a0Ty)
    (hlay_a : a0Ty.layout? T = some (.Sized asz aal)) (hlay_r : retTy.layout? T = some (.Sized rsz ral))
    (Hpre_link : ∀ γt args, spec.Pre γt args ⊢ ⌜args = [(inVal, a0Ty)]⌝ ∗ Extra γt)
    (Henter : ∀ (γt : LLBCThreadId) (γf : GName) (F : CoPset) (tid : ThreadId)
      (callers : SpecList (StackFrame (BasicMem T))) (caller_fr : StackFrame (BasicMem T))
      (nb : BbName) (ub : Option BbName) (caller_ret_ptr : ThinPointer (BasicProvenance Unit))
      (up : SpecList (ThinPointer (BasicProvenance Unit)))
      (fr_locals : SpecMap LocalName (ThinPointer (BasicProvenance Unit)))
      (ret_ptr p0 : ThinPointer (BasicProvenance Unit)) (id_ret id0 : AllocId),
      ret_ptr.provenance = some (id_ret, ()) → p0.provenance = some (id0, ()) →
      (0 < p0.addr ∧ aal.isAligned p0.addr = true ∧ SpecInt.inBounds (p0.addr + asz.bytes) .Unsigned (Target.ptrSize T) = true) →
      specMapSorted fr_locals → List.Perm fr_locals.entries [(ret, ret_ptr), (a0, p0)] →
      let callee_fr : StackFrame (BasicMem T) := ⟨func, fr_locals, .BackToCaller (some nb) ub caller_ret_ptr, b0, 0, ()⟩
      (Extra γt ∗ stackSlotTok T id_ret .Stack ret_ptr.addr rsz ral ∗
        live_place_pts_uninit T pc.env { ptr := ret_ptr.widen none, aligned := true } (.own 1) retTy ∗
        stackSlotTok T id0 .Stack p0.addr asz aal ∗
        live_place_pts T pc.env { ptr := p0.widen none, aligned := true } (.own 1) inVal a0Ty ∗
        live_place_pts_uninit T pc.env { ptr := caller_ret_ptr.widen none, aligned := true } (.own 1) retTy ∗
        (∀ ret_val caller_th', ⌜({ stack := callers ++ [caller_fr], state := .Enabled, unwind_payloads := up } : Thread (BasicMem T)).jumpToBlock nb = .ret caller_th'⌝ -∗
          spec.Post γt ret_val -∗ NaPool γt F -∗
          live_place_pts T pc.env { ptr := caller_ret_ptr.widen none, aligned := true } (.own 1) ret_val retTy -∗
          threadWP pc.env TermPost tid caller_th')) ⊢@{IProp GF}
        LCfgWP (InstCtx.empty (T := T) (GF := GF) (pc := pc) (sem := SemCtx.empty)) γt γf TermPost tid F (fun _ _ => iprop(False))
          { stack := (callers ++ [caller_fr]) ++ [callee_fr], state := .Enabled, unwind_payloads := up }) :
    ⊢@{IProp GF} lfn_wp pc TermPost func spec := by
  refine lfn_wp_of_LCfgWP (InstCtx.empty (T := T) (GF := GF) (pc := pc) (sem := SemCtx.empty)) TermPost func spec ?_
  intro γt γf F tid callers caller_fr callee_fr nb ub caller_ret_ptr ret_ptr arg_ptrs args callee_ret_ty st up
  iintro ⟨%hst, %hret_ty, %hfn, %hspa, %hnb, %hns, %hex, %hperm, %_, %hlen2, %hsorted⟩ Hpre Hret_fr Hargs_fr HdstU Hcont
  subst st hfn; rw [hret, hfret] at hret_ty; cases hret_ty
  icases (Hpre_link γt args) $$ Hpre with ⟨%ha_eq, Hext⟩; subst ha_eq
  rcases arg_ptrs with _ | ⟨p0, _ | _⟩
  · cases hlen2
  · icases live_frame_ret_pts_unpack pc.env callee_fr ret_ptr retTy rsz ral hlay_r $$ Hret_fr with ⟨%id_ret, %⟨_, hprov_ret, _, _, _⟩, Htok_ret, Hun_ret⟩
    icases live_frame_args_pts_cons pc.env callee_fr callee_fr.func.args a0 [] hargs p0 [] (inVal, a0Ty) [] $$ Hargs_fr with ⟨Harg0, _⟩
    icases live_frame_arg_pts_unpack pc.env callee_fr a0 p0 inVal a0Ty a0Ty asz aal hfa0 hlay_a $$ Harg0 with ⟨%id0, %⟨_, _, hprov0, hpos0, hal0, hinb0⟩, Htok0, Hp0⟩
    have hfr_eq : callee_fr = ⟨callee_fr.func, callee_fr.locals, .BackToCaller (some nb) ub caller_ret_ptr, b0, 0, ()⟩ := by
      cases callee_fr; dsimp only at hspa hnb hns hex ⊢; rw [hspa, hnb, hstart, hns, hex]
    rw [show callers ++ [caller_fr, callee_fr] = (callers ++ [caller_fr]) ++ [callee_fr] by simp [List.append_assoc], hfr_eq]
    iapply (Henter γt γf F tid callers caller_fr nb ub caller_ret_ptr up callee_fr.locals ret_ptr p0 id_ret id0 hprov_ret hprov0 ⟨hpos0, hal0, hinb0⟩ hsorted (by simpa [hret, hargs] using hperm))
    iframe Hext Htok_ret Hun_ret Htok0 Hp0 HdstU Hcont
  · simp at hlen2

/-- `evalPlaceLang (.Deref (.Load (.Local src)) gcfg.guardTy)` discharger for `&Guard` / `&mut Guard`. -/
theorem sm_guard_evalPlace_deref (cfg : SpinMutexLayoutCfg T pc H_T) (gcfg : SpinMutexGuardLayoutCfg T cfg)
    (TermPost : TerminationInfo → IProp GF) (tid : ThreadId)
    (callers : SpecList (StackFrame (BasicMem T))) (fr : StackFrame (BasicMem T)) (up : SpecList (ThinPointer (BasicProvenance Unit)))
    (src : LocalName) (inMut : Mutability) (gdPt : PointeeInfo) (src_ptr : ThinPointer (BasicProvenance Unit))
    (p_gd p_mtx : MrPlace) (D : IProp GF)
    (hfsrc : fr.func.locals.get src = some (.Ptr (.Ref inMut gdPt))) (hsrc : fr.locals.get src = some src_ptr)
    (hwf_src : (Ty.Ptr (.Ref inMut gdPt)).Wf T pc.env.prog)
    (hgd_lay : gdPt.layout = .Sized (Target.ptrSize T) (Target.ptrAlign T))
    (hgd_meta : p_gd.ptr.metadata = none) (_hgd_al : p_gd.aligned = true) :
    iprop(live_place_pts T pc.env { ptr := src_ptr.widen none, aligned := true } (.own 1) (.Ptr p_gd.ptr) (.Ptr (.Ref inMut gdPt)) ∗
      live_place_pts T pc.env p_gd (.own 1) (.Tuple [.Ptr p_mtx.ptr]) gcfg.guardTy ∗
      live_place_inbounds T p_gd (Target.ptrSize T) ∗ D) ⊢@{IProp GF}
      WPi (embedLangStep tid (({ stack := callers ++ [fr], state := .Enabled, unwind_payloads := up } : Thread (BasicMem T)).evalPlaceLang pc.env (.Deref (.Load (.Local src)) gcfg.guardTy)).run) @>
        langH T (threadWP pc.env TermPost) NoErrPost; ⊤
        {{ fun ((pt, ty), th1) => iprop(⌜pt = p_gd ∧ ty = gcfg.guardTy ∧ th1 = { stack := callers ++ [fr], state := .Enabled, unwind_payloads := up }⌝ ∗
          live_place_pts T pc.env { ptr := src_ptr.widen none, aligned := true } (.own 1) (.Ptr p_gd.ptr) (.Ptr (.Ref inMut gdPt)) ∗
          live_place_pts T pc.env p_gd (.own 1) (.Tuple [.Ptr p_mtx.ptr]) gcfg.guardTy ∗
          live_place_inbounds T p_gd (Target.ptrSize T) ∗ D) }} := by
  let self : Thread (BasicMem T) := { stack := callers ++ [fr], state := .Enabled, unwind_payloads := up }
  have hlay_ret_g := Ty.layout_eq_ret_of_layout? T gcfg.guardTy _ gcfg.hguard_lay
  have hsz_gd : pc.env.computeSize gdPt.layout p_gd.ptr.metadata = .ret (Target.ptrSize T) := by rw [hgd_lay, hgd_meta]; rfl
  have hal_gd : pc.env.computeAlign gdPt.layout p_gd.ptr.metadata = .ret (Target.ptrAlign T) := by rw [hgd_lay, hgd_meta]; rfl
  have hca_gd : pc.env.computeAlign (.Sized (Target.ptrSize T) (Target.ptrAlign T)) p_gd.ptr.metadata = .ret (Target.ptrAlign T) := by rw [hgd_meta]; rfl
  let D_gd : IProp GF := iprop(live_place_pts T pc.env p_gd (.own 1) (.Tuple [.Ptr p_mtx.ptr]) gcfg.guardTy ∗ live_place_inbounds T p_gd (Target.ptrSize T) ∗ D)
  have hd_gd : D_gd ⊢ WPi (embedLangStep tid (pc.env.checkValueDerefLang (.Ptr p_gd.ptr) (.Ptr (.Ref inMut gdPt))).run) @> langH T (threadWP pc.env TermPost) NoErrPost; ⊤ {{ fun () => D_gd }} := by
    refine iwp_checkValueDerefLang_ptr_inbounds_vs (threadWP pc.env TermPost) NoErrPost tid (Ms := ⊤) (E := ⊤) pc.env p_gd.ptr (.Ref inMut gdPt) gdPt (Target.ptrSize T) _ _ rfl hsz_gd ?_
    iintro ⟨Hgd0, #Hinb_gd0, HD0⟩
    icases sm_guard_ptr_inbounds_vs cfg gcfg p_gd p_mtx $$ [Hgd0] with ⟨%dq, Hpi, Hbk⟩
    · isplitl [Hgd0]; { iexact Hgd0 }; iexact Hinb_gd0
    imodintro; iexists dq; isplitl [Hpi]; { iexact Hpi }; iintro Hpi'
    icases Hbk $$ Hpi' with ⟨Hgd1, _⟩; imodintro; dsimp only [D_gd]; iframe Hgd1 Hinb_gd0 HD0
  iintro ⟨Hsrc, Hgd, #Hinb_gd, HD⟩
  icases live_place_pts_extract_layout pc.env p_gd (.own 1) (.Tuple [.Ptr p_mtx.ptr]) gcfg.guardTy $$ Hgd with
    ⟨%szg, %alg, %⟨hlg, _, hal_g, _⟩, Hgd⟩
  rw [gcfg.hguard_lay] at hlg; cases hlg
  have hp_alg_eq : ({ ptr := p_gd.ptr, aligned := (Target.ptrAlign T).isAligned p_gd.ptr.thin_pointer.addr } : MrPlace) = p_gd := by
    rcases p_gd with ⟨tp, alb⟩; dsimp only at _hgd_al hal_g ⊢; subst _hgd_al; simp [hal_g]
  iapply (iwp_evalPlace_deref_safe_inbounds_vs (threadWP pc.env TermPost) NoErrPost tid self pc.env (.Load (.Local src)) gcfg.guardTy _
    iprop(D_gd ∗ live_place_pts T pc.env { ptr := src_ptr.widen none, aligned := true } (.own 1) (.Ptr p_gd.ptr) (.Ptr (.Ref inMut gdPt))))
  · iintro ⟨⟨Hgd0, #Hinb_gd0, HD0⟩, Hsrc0⟩
    ihave Hld := iwp_evalValue_load_local_live (threadWP pc.env TermPost) NoErrPost tid self pc.env fr src (.Ptr (.Ref inMut gdPt)) src_ptr (.own 1) (.Ptr p_gd.ptr) D_gd
      (Thread.curFrame_append_singleton ..) hfsrc hsrc hwf_src hd_gd $$ [Hsrc0 Hgd0 HD0]
    · isplitl [Hsrc0]; { iexact Hsrc0 }; dsimp only [D_gd]; iframe Hgd0 Hinb_gd0 HD0
    iapply wpi_wand $$ Hld; iintro %r ⟨%hr, Hsrc', HD'⟩; subst hr; dsimp only
    iexists p_gd.ptr, (.Ref inMut gdPt), gdPt, (Target.ptrAlign T), (Target.ptrSize T), (.Sized (Target.ptrSize T) (Target.ptrAlign T)), (Target.ptrAlign T), ⊤,
      iprop(D_gd ∗ live_place_pts T pc.env { ptr := src_ptr.widen none, aligned := true } (.own 1) (.Ptr p_gd.ptr) (.Ptr (.Ref inMut gdPt)))
    isplitr
    · ipureintro; refine ⟨rfl, rfl, rfl, hal_gd, hal_g, hsz_gd, hlay_ret_g, hca_gd, ?_⟩
      iintro ⟨⟨Hgd1, #Hinb_gd1, HD1⟩, Hsrc1⟩
      icases sm_guard_ptr_inbounds_vs cfg gcfg p_gd p_mtx $$ [Hgd1] with ⟨%dq, Hpi, Hbk⟩
      · isplitl [Hgd1]; { iexact Hgd1 }; iexact Hinb_gd1
      imodintro; iexists dq; isplitl [Hpi]; { iexact Hpi }; iintro Hpi'
      icases Hbk $$ Hpi' with ⟨Hgd2, _⟩; imodintro; rw [hp_alg_eq]
      isplitr; { ipureintro; exact ⟨rfl, rfl, rfl⟩ }; iframe Hsrc1 Hgd2 Hinb_gd1 HD1
    · isplitl [HD']; { iexact HD' }; iexact Hsrc'
  · dsimp only [D_gd]; iframe Hgd Hinb_gd HD Hsrc

/-- Step `.Assign (.Local dst) (.Load (.Field (.Local src) 1))` on `src : SpinMutex<T>`, moving out `cfg.dtTy` into `dst`
    and leaving `src : cfg.rty.ty` cleanly deinitialized (`live_place_pts_uninit`) for stack cleanup. -/
theorem sm_lcfg_assign_load_spinMutex_data_uninit (hwide : Target.WidePtrWf T) {sem : SemCtx T GF pc} (κ : InstCtx T GF pc sem)
    (γt : LLBCThreadId) (γf : GName) (TermPost : TerminationInfo → IProp GF) (tid : ThreadId) {F : CoPset}
    (exits : BbName → Thread (BasicMem T) → IProp GF) (callers : SpecList (StackFrame (BasicMem T)))
    (fr : StackFrame (BasicMem T)) (up : SpecList (ThinPointer (BasicProvenance Unit))) (blk : BasicBlock)
    (cfg : SpinMutexLayoutCfg T pc H_T) (dst src : LocalName) (dst_ptr src_ptr : ThinPointer (BasicProvenance Unit))
    (id_src : AllocId) (b : Bool) (inner_mv : MrValue) (D : IProp GF)
    (hblk : fr.func.blocks.get fr.next_block = some blk) (hne : (fr.next_stmt == blk.statements.len) = false)
    (hstmt : blk.statements.indexAtM fr.next_stmt = .ret (.Assign (.Local dst) (.Load (.Field (.Local src) 1))))
    (hfdst : fr.func.locals.get dst = some cfg.dtTy) (hdst : fr.locals.get dst = some dst_ptr)
    (hfsrc : fr.func.locals.get src = some cfg.rty.ty) (hsrc : fr.locals.get src = some src_ptr)
    (hprov_src : src_ptr.provenance = some (id_src, ()))
    (hpos_src : 0 < src_ptr.addr) (hal_src : cfg.head.align.isAligned src_ptr.addr = true)
    (hinb_src : SpecInt.inBounds (src_ptr.addr + cfg.head.headSizeAndAlign.1.bytes) .Unsigned (Target.ptrSize T) = true)
    (hfit_dt : cfg.off_dt.raw + cfg.dtSz.raw ≤ cfg.head.headSizeAndAlign.1.raw)
    (hinb_off_dt : SpecInt.inBounds cfg.off_dt.bytes .Signed (Target.ptrSize T) = true)
    (hd_dt : D ⊢ WPi (embedLangStep tid (pc.env.checkValueDerefLang (cfg.dtWrapMv inner_mv) cfg.dtTy).run) @> langH T (threadWP pc.env TermPost) NoErrPost; ⊤ {{ fun () => D }}) :
    let p_src : MrPlace := { ptr := src_ptr.widen none, aligned := true }
    ▷ (live_place_pts_uninit T pc.env { ptr := dst_ptr.widen none, aligned := true } (.own 1) cfg.dtTy ∗
      stackSlotTok T id_src .Stack src_ptr.addr cfg.head.headSizeAndAlign.1 cfg.head.align ∗
      live_place_pts T pc.env p_src (.own 1) (.Tuple [cfg.lkValOfBool b, cfg.dtWrapMv inner_mv]) cfg.rty.ty ∗ D ∗
      (live_place_pts T pc.env { ptr := dst_ptr.widen none, aligned := true } (.own 1) (cfg.dtWrapMv inner_mv) cfg.dtTy -∗
        stackSlotTok T id_src .Stack src_ptr.addr cfg.head.headSizeAndAlign.1 cfg.head.align -∗
        live_place_pts_uninit T pc.env p_src (.own 1) cfg.rty.ty -∗ D -∗
        LCfgWP κ γt γf TermPost tid F exits { stack := callers ++ [{ fr with next_stmt := fr.next_stmt + 1 }], state := .Enabled, unwind_payloads := up })) ⊢@{IProp GF}
      LCfgWP κ γt γf TermPost tid F exits { stack := callers ++ [fr], state := .Enabled, unwind_payloads := up } := by
  intro p_src
  have hwf_src : cfg.rty.ty.Wf T pc.env.prog := cfg.hrty_wf.ty_wf
  have hlay_tup := Ty.layout_eq_ret_of_layout? T cfg.rty.ty _ cfg.tuple_layout?
  have hlay_dt_ret := Ty.layout_eq_ret_of_layout? T cfg.dtTy _ cfg.hdt_lay
  have hle_tot : cfg.off_dt ≤ cfg.head.headSizeAndAlign.1 := Nat.le_trans (Nat.le_add_right _ _) hfit_dt
  have hf_dt_inb : SpecInt.inBounds (p_src.ptr.thin_pointer.addr + cfg.off_dt.bytes) .Unsigned (Target.ptrSize T) = true := by
    have hnn0 : 0 ≤ p_src.ptr.thin_pointer.addr := by simpa [p_src, ThinPointer.widen] using Int.le_of_lt hpos_src
    have hnn1 : 0 ≤ p_src.ptr.thin_pointer.addr + cfg.off_dt.bytes := Int.add_nonneg hnn0 (Int.natCast_nonneg _)
    have hle1 : p_src.ptr.thin_pointer.addr + cfg.off_dt.bytes ≤ src_ptr.addr + cfg.head.headSizeAndAlign.1.bytes := by
      have h1 : cfg.off_dt.bytes ≤ cfg.head.headSizeAndAlign.1.bytes := Int.ofNat_le.mpr hle_tot
      simpa [p_src, ThinPointer.widen] using Int.add_le_add_left h1 src_ptr.addr
    exact specInt_inBounds_unsigned_le hnn1 hle1 hinb_src
  have hp_src_eq : p_src = { ptr := ({ addr := src_ptr.addr, provenance := some (id_src, ()) } : ThinPointer (BasicProvenance Unit)).widen none, aligned := true } := by
    rcases src_ptr with ⟨ad, pr⟩; dsimp only at hprov_src; cases hprov_src; rfl
  have hp_f_eq : ({ p_src with ptr := ThinPointer.widen (ThinPointer.mk (p_src.ptr.thin_pointer.addr + cfg.off_dt.bytes) p_src.ptr.thin_pointer.provenance) none } : MrPlace) = placeOffset p_src cfg.off_dt := by
    rfl
  let p_f := placeOffset p_src cfg.off_dt
  have hal_p_src : cfg.head.align.isAligned p_src.ptr.thin_pointer.addr = true := by simpa [p_src, ThinPointer.widen] using hal_src
  have hfit_off : Size.ZERO.raw + cfg.off_dt.raw ≤ cfg.head.headSizeAndAlign.1.raw := by
    change 0 + cfg.off_dt.raw ≤ cfg.head.headSizeAndAlign.1.raw; rw [Nat.zero_add]; exact hle_tot
  have hp_off0 : (placeOffset p_src Size.ZERO).ptr.thin_pointer = p_src.ptr.thin_pointer := by
    simp [placeOffset, Size.ZERO, Size.bytes, ThinPointer.widen]
  let R_m := iprop(live_place_pts_uninit T pc.env { ptr := dst_ptr.widen none, aligned := true } (.own 1) cfg.dtTy ∗
    (live_place_pts T pc.env { ptr := dst_ptr.widen none, aligned := true } (.own 1) (cfg.dtWrapMv inner_mv) cfg.dtTy -∗
      stackSlotTok T id_src .Stack src_ptr.addr cfg.head.headSizeAndAlign.1 cfg.head.align -∗
      live_place_pts_uninit T pc.env p_src (.own 1) cfg.rty.ty -∗ D -∗
      LCfgWP κ γt γf TermPost tid F exits { stack := callers ++ [{ fr with next_stmt := fr.next_stmt + 1 }], state := .Enabled, unwind_payloads := up }) ∗
    LLBCFrame κ γt γf ∗ NaPool γt F)
  let Q_m := iprop(stackSlotTok T id_src .Stack src_ptr.addr cfg.head.headSizeAndAlign.1 cfg.head.align ∗
    live_place_pts T pc.env p_src (.own 1) (.Tuple [cfg.lkValOfBool b, cfg.dtWrapMv inner_mv]) cfg.rty.ty ∗ D ∗ R_m)
  iintro ⟨Hdst, Htok, Hsrc, HD, Hk⟩; (conv => rhs; unfold LCfgWP); iintro Hfr Hpo
  iapply (live_wp_assign_place_uninit pc.env TermPost tid _ callers fr up blk (.Local dst) (.Load (.Field (.Local src) 1)) Q_m hblk hne hstmt ?_)
  · iintro ⟨Htok, Hsrc, HD, HRm⟩
    ihave Hpl := iwp_evalPlace_local (threadWP pc.env TermPost) NoErrPost tid (Ms := ⊤) { stack := callers ++ [fr], state := .Enabled, unwind_payloads := up } pc.env dst fr cfg.dtTy dst_ptr (Thread.curFrame_append_singleton ..) hfdst hdst $$ []; · itrivial
    iapply wpi_wand $$ Hpl; iintro %res %hres; subst hres; dsimp only
    iapply (iwp_evalValue_load (threadWP pc.env TermPost) NoErrPost tid { stack := callers ++ [fr], state := .Enabled, unwind_payloads := up } pc.env (.Field (.Local src) 1) _ Q_m)
    · iapply (iwp_evalPlace_field (threadWP pc.env TermPost) NoErrPost tid (Ms := ⊤) { stack := callers ++ [fr], state := .Enabled, unwind_payloads := up } pc.env (.Local src) 1 _ Q_m)
      · iintro ⟨Htok, Hsrc, HD, HRm⟩
        ihave Hpl_s := iwp_evalPlace_local (threadWP pc.env TermPost) NoErrPost tid (Ms := ⊤) { stack := callers ++ [fr], state := .Enabled, unwind_payloads := up } pc.env src fr cfg.rty.ty src_ptr (Thread.curFrame_append_singleton ..) hfsrc hsrc $$ []; · itrivial
        iapply wpi_wand $$ Hpl_s; iintro %rs %hrs; subst hrs; dsimp only
        icases stackSlotTok_to_live_place_inbounds id_src .Stack src_ptr.addr cfg.head.headSizeAndAlign.1 cfg.head.align $$ Htok with ⟨Htok, #Hinb_raw⟩
        irevert Hinb_raw; rw [← hp_src_eq]; iintro #Hinb_src
        ihave Hacc := live_place_pts_to_ptr_inbounds_offset_acc pc.env p_src (.own 1) (.Tuple [cfg.lkValOfBool b, cfg.dtWrapMv inner_mv]) cfg.rty.ty cfg.head.headSizeAndAlign.1 cfg.head.align Size.ZERO cfg.off_dt cfg.tuple_layout? hfit_off $$ [Hsrc]
        · isplitl [Hsrc]; { iexact Hsrc }; iexact Hinb_src
        icases Hacc with ⟨%dq_al, Hraw_src, Hpi, Hback_pi⟩
        iexists [(cfg.off_lk, cfg.lkTy), (cfg.off_dt, cfg.dtTy)], cfg.head, none, cfg.off_dt, cfg.dtTy,
          (.Sized cfg.head.headSizeAndAlign.1 cfg.head.align), cfg.head.headSizeAndAlign.1, (.Sized cfg.dtSz cfg.dtAl), dq_al
        isplitr
        · ipureintro; refine ⟨cfg.hrty_ty, by decide, by simp [SpecList.len], rfl, hlay_tup, rfl, hle_tot, hlay_dt_ret, hinb_off_dt, hf_dt_inb⟩
        isplitl [Hpi]; { rw [hp_off0]; iexact Hpi }
        iintro Hpi'; simp only [LayoutStrategy.isSized, Bool.not_true, Bool.false_eq_true, ↓reduceIte, hp_off0]
        rw [hp_f_eq]; ihave Hsrc' := Hback_pi $$ Hraw_src [Hpi']; · rw [← hp_off0]; iexact Hpi'
        irevert Hsrc'; rw [cfg.hrty_ty]; iintro Hsrc'
        icases (live_place_pts_tuple_split pc.env p_src (.own 1) [cfg.lkValOfBool b, cfg.dtWrapMv inner_mv] [(cfg.off_lk, cfg.lkTy), (cfg.off_dt, cfg.dtTy)] cfg.head cfg.tuple_wf (cfg.sizedFields_aligned p_src hal_p_src)).mp $$ Hsrc' with
          ⟨%id_m, %off_m, #Hm_m, _, Hfields, Hgaps⟩
        icases (BigSepL2.bigSepL2_cons (PROP := IProp GF)).mp $$ Hfields with ⟨Hf_lk, Hfields2⟩
        icases (BigSepL2.bigSepL2_cons (PROP := IProp GF)).mp $$ Hfields2 with ⟨Hf_dt, _⟩
        icases live_place_pts_extract_val_valid pc.env p_f (.own 1) (cfg.dtWrapMv inner_mv) cfg.dtTy $$ Hf_dt with ⟨Hf_dt, #Hv_dt⟩
        icases live_place_pts_acc_read pc.env p_f (.own 1) (cfg.dtWrapMv inner_mv) cfg.dtTy $$ Hf_dt with ⟨Hf_dt_pl, Hf_dt_bk⟩
        iexists (.own 1), (cfg.dtWrapMv inner_mv),
          iprop(D ∗ R_m ∗ stackSlotTok T id_src .Stack src_ptr.addr cfg.head.headSizeAndAlign.1 cfg.head.align ∗
            live_place_pts T pc.env (placeOffset p_src cfg.off_lk) (.own 1) (cfg.lkValOfBool b) cfg.lkTy ∗
            (place_pts T pc.env p_f (.own 1) (cfg.dtWrapMv inner_mv) cfg.dtTy -∗ live_place_pts T pc.env p_f (.own 1) (cfg.dtWrapMv inner_mv) cfg.dtTy) ∗
            ([∗list] g ∈ tuplePaddingGaps T cfg.head [(cfg.off_lk, cfg.lkTy), (cfg.off_dt, cfg.dtTy)],
              ∃ pad_bs : List ByteVal, ⌜pad_bs.length = g.2.bytesNat⌝ ∗ live_slice_pts (T := T) id_m ⟨off_m.bytesNat + g.1.bytesNat⟩ (.own 1) pad_bs))
        isplitr; { ipureintro; refine ⟨cfg.hdt_wf, ?_⟩; iintro ⟨HD2, Hrest⟩; ihave Hw := hd_dt $$ HD2; iapply wpi_wand $$ Hw; iintro %_ HD3; iframe HD3 Hrest }
        isplitl [Hf_dt_pl]; { iexact Hf_dt_pl }; isplitl [HD HRm Htok Hf_lk Hf_dt_bk Hgaps]; { iframe HD HRm Htok Hf_lk Hf_dt_bk Hgaps }
        iintro ⟨Hf_dt_pl', HD2, HRm2, Htok2, Hf_lk2, Hf_dt_bk2, Hgaps2⟩
        ihave Hf_dt2 := Hf_dt_bk2 $$ Hf_dt_pl'
        ihave Hun_lk := live_place_pts_to_uninit pc.env (placeOffset p_src cfg.off_lk) (.own 1) (cfg.lkValOfBool b) cfg.lkTy $$ Hf_lk2
        ihave Hun_dt := live_place_pts_to_uninit pc.env p_f (.own 1) (cfg.dtWrapMv inner_mv) cfg.dtTy $$ Hf_dt2
        ihave Hun_src : live_place_pts_uninit T pc.env p_src (.own 1) cfg.rty.ty $$ [Hun_lk Hun_dt Hgaps2]
        · rw [cfg.hrty_ty]; iapply (live_place_pts_uninit_tuple_split (GF := GF) pc.env p_src (.own 1) [(cfg.off_lk, cfg.lkTy), (cfg.off_dt, cfg.dtTy)] cfg.head cfg.tuple_wf (cfg.sizedFields_aligned p_src hal_p_src)).mpr
          iexists id_m, off_m; isplitr; { rw [← cfg.hrty_ty]; iexact Hm_m }
          isplitl [Hun_lk Hun_dt]; { rw [BigSepL.bigSepL_cons.to_eq, BigSepL.bigSepL_cons.to_eq, BigSepL.bigSepL_nil.to_eq]; isplitl [Hun_lk]; { iexact Hun_lk }; isplitl [Hun_dt]; { iexact Hun_dt }; itrivial }
          iexact Hgaps2
        icases HRm2 with ⟨Hdst, Hk, Hfr, Hpo⟩
        isplitr; { ipureintro; exact ⟨trivial, hwide, cfg.hdt_wf⟩ }; isplitl [Hdst]; { iexact Hdst }; isplitr; { iexact Hv_dt }
        iintro Hdst'; iexists callers, fr; isplitr; { ipureintro; exact ⟨rfl, trivial⟩ }
        ihave Hk' := Hk $$ Hdst' Htok2 Hun_src HD2; irevert Hk'; unfold LCfgWP; iintro Hk'; iapply Hk' $$ Hfr Hpo
    · dsimp only [Q_m]; iframe Htok Hsrc HD HRm
  · inext; dsimp only [Q_m, R_m]; iframe Htok Hsrc HD Hdst Hk Hfr Hpo

/-- Release-store helper spec (`store(false, Release)`) over `sm_store_false_step`. -/
noncomputable def spinMutexReleaseSpec (cfg : SpinMutexLayoutCfg T pc H_T) (_mode : SpinMutexAtomicMode T)
    (Inv : H_T.HiTy → IProp GF) (γt_canon : LLBCThreadId) (mtxSem : SemTyInterp T GF pc) (br : SpinMutexSemBridge cfg mtxSem)
    (lkPt : PointeeInfo) (q : Qp) (p_mtx : MrPlace) (a : SpinMutexId) (u : LLBCVal) : LFnSpec GF :=
  spinMutexUnsyncSpec
    (fun γt args => iprop(⌜args = [(.Ptr (placeOffset p_mtx cfg.off_lk).ptr, .Ptr (.Ref .Immutable lkPt))]⌝ ∗
      (spinMutexHiTyRelWithSem cfg Inv γt_canon mtxSem br).shrHiPlace γt q p_mtx a () u ∗
      live_place_inbounds T p_mtx cfg.head.headSizeAndAlign.1 ∗
      spinMutexGuardTok a))
    (fun γt rv => iprop(⌜rv = unitValue⌝ ∗
      (spinMutexHiTyRelWithSem cfg Inv γt_canon mtxSem br).shrHiPlace γt q p_mtx a () u))

theorem spinMutexRelease_lfn_wp (hwide : Target.WidePtrWf T)
    (cfg : SpinMutexLayoutCfg T pc H_T) (mode : SpinMutexAtomicMode T) (hm : mode.MatchesCfg cfg) (hle_atom : mode.atomicAl ≤ mode.al)
    (Inv : H_T.HiTy → IProp GF) (γt_canon : LLBCThreadId) (mtxSem : SemTyInterp T GF pc) (br : SpinMutexSemBridge cfg mtxSem)
    (TermPost : TerminationInfo → IProp GF) (func : Function) (lkPt : PointeeInfo)
    (ret a0 t_val : LocalName) (b0 b1 : BbName) (q : Qp) (p_mtx : MrPlace) (a : SpinMutexId) (u : LLBCVal)
    (hlk_pt_lay : lkPt.layout = .Sized cfg.lkSz cfg.lkAl)
    (hlk_pos : cfg.lkSz.bytesNat > 0) (hal_m : p_mtx.aligned = true) (hmeta_m : p_mtx.ptr.metadata = none)
    (hfit_lk : cfg.off_lk.raw + cfg.lkSz.raw ≤ cfg.head.headSizeAndAlign.1.raw)
    (hwf : func.Wf T pc.env.prog) (hargs : func.args = [a0]) (hret : func.ret = ret) (hstart : func.start = b0)
    (hdist : t_val ≠ ret ∧ t_val ≠ a0)
    (hfret : func.locals.get ret = some MiniRust.unitTy) (hfa0 : func.locals.get a0 = some (.Ptr (.Ref .Immutable lkPt)))
    (hftv : func.locals.get t_val = some mode.innerTy)
    (hbb0 : func.blocks.get b0 = some ⟨[.Validate (.Local a0) true, .StorageLive t_val,
        .Assign (.Local t_val) (.Constant mode.lkConst mode.innerTy)],
      .Intrinsic .AtomicStore [.Load (.Local a0), .Load (.Local t_val)] (.Local ret) (some b1), .Regular⟩)
    (hbb1 : func.blocks.get b1 = some ⟨[.StorageDead t_val], .Return, .Regular⟩) :
    ⊢@{IProp GF} lfn_wp pc TermPost func (spinMutexReleaseSpec cfg mode Inv γt_canon mtxSem br lkPt q p_mtx a u) := by
  have hwf_ret := (Function.wf_locals_get hwf hfret).1; have hwf_a0 := (Function.wf_locals_get hwf hfa0).1
  have hwf_tv := (Function.wf_locals_get hwf hftv).1
  have hlay_tv := mode.hlay_opt (T := T); have hlay_u : MiniRust.unitTy.layout? T = some (.Sized Size.ZERO Align.ONE) := rfl
  have hsz_tv := ty_wf_layout_sized_validSize T pc.env.prog mode.innerTy mode.sz mode.al hwf_tv hlay_tv
  have hno_tv : mode.innerTy.hasNoSafePtrs = true := by cases mode <;> simp [SpinMutexAtomicMode.innerTy, Ty.hasNoSafePtrs]
  have hno_u : MiniRust.unitTy.hasNoSafePtrs = true := by simp [MiniRust.unitTy, Ty.hasNoSafePtrs, Ty.hasNoSafePtrsFields]
  have hmk_lk : (PtrType.Ref .Immutable lkPt).metaKind = .None := by simp [PtrType.metaKind, LayoutStrategy.metaKind, hlk_pt_lay]
  have hlay_a0 : (Ty.Ptr (.Ref .Immutable lkPt)).layout? T = some (.Sized (Target.ptrSize T) (Target.ptrAlign T)) := by unfold Ty.layout?; simp [hmk_lk]
  let p_lk := placeOffset p_mtx cfg.off_lk
  refine sm_enter_1arg TermPost func ret a0 b0 (.Ptr (.Ref .Immutable lkPt)) MiniRust.unitTy (Target.ptrSize T) Size.ZERO (Target.ptrAlign T) Align.ONE
    (.Ptr p_lk.ptr) (spinMutexReleaseSpec cfg mode Inv γt_canon mtxSem br lkPt q p_mtx a u)
    (fun γt => iprop((spinMutexHiTyRelWithSem cfg Inv γt_canon mtxSem br).shrHiPlace γt q p_mtx a () u ∗ live_place_inbounds T p_mtx cfg.head.headSizeAndAlign.1 ∗ spinMutexGuardTok a ∗ NaPool γt (↑unsyncN)))
    hargs hret hstart hfret hfa0 hlay_a0 hlay_u (fun γt args => by
      dsimp only [spinMutexReleaseSpec, spinMutexUnsyncSpec]; iintro ⟨⟨%ha, Hs, #Hi, Hgt⟩, Hp⟩; isplitr; { ipureintro; exact ha }; iframe Hs Hi Hgt Hp) ?_
  intro γt γf F tid callers caller_fr nb ub caller_ret_ptr up fr_locals ret_ptr p0 id_ret id0 hprov_ret hprov0 hsorted hperm0
  iintro ⟨⟨Hshr, #Hinb_m, Hgtok, Hpu⟩, Htok_ret, Hun_ret, Htok0, Hp0, HdstU, Hcont⟩
  let κ := InstCtx.empty (T := T) (GF := GF) (pc := pc) (sem := SemCtx.empty)
  let fr0 : StackFrame (BasicMem T) := ⟨func, fr_locals, .BackToCaller (some nb) ub caller_ret_ptr, b0, 0, ()⟩
  have hconst_ev : ∀ th : Thread (BasicMem T), ⊢@{IProp GF} WPi (embedLangStep tid (th.evalValueLang pc.env (.Constant mode.lkConst mode.innerTy)).run) @>
      langH T (threadWP pc.env TermPost) NoErrPost; ⊤ {{ res, ⌜res = ((mode.valOfBool false, mode.innerTy), th)⌝ }} := fun th => by
    cases mode with
    | bool _ => dsimp only [SpinMutexAtomicMode.lkConst, SpinMutexAtomicMode.valOfBool, SpinMutexAtomicMode.innerTy]; rw [evalValueLang_constant_bool, embedLangStep_pure]; iapply wpi_pure; ipureintro; rfl
    | int _ _ _ _ _ _ _ _ _ => dsimp only [SpinMutexAtomicMode.lkConst, SpinMutexAtomicMode.valOfBool, SpinMutexAtomicMode.innerTy]; rw [evalValueLang_constant_int, embedLangStep_pure]; iapply wpi_pure; ipureintro; rfl
  let D_lk := iprop(live_place_inbounds T p_mtx cfg.head.headSizeAndAlign.1 ∗ (spinMutexHiTyRelWithSem cfg Inv γt_canon mtxSem br).shrHiPlace γt q p_mtx a () u)
  let hd_lk := sm_hd_lk cfg Inv γt_canon mtxSem br TermPost tid γt q p_mtx a u lkPt hlk_pt_lay hlk_pos hfit_lk
  iapply (sm_lcfg_validate hwide κ γt γf TermPost tid _ (callers ++ [caller_fr]) fr0 up _ a0 true (.Ptr (.Ref .Immutable lkPt)) p0 (.Ptr p_lk.ptr) D_lk
    hbb0 rfl rfl hfa0 (specMap_get_of_perm_sorted hsorted hperm0 (by simp)) hwf_a0 hd_lk)
  inext; isplitl [Hp0]; { iexact Hp0 }; isplitl [Hshr]; { dsimp only [D_lk]; isplitr; { iexact Hinb_m }; iexact Hshr }
  iintro Hp0 ⟨_, Hshr⟩; rw [show fr0.next_stmt + 1 = 1 from rfl]
  have hnone_v : fr0.locals.get t_val = none := specMap_get_none_of_perm_not_mem hsorted hperm0 (fun _ hm => by simp [hdist.1, hdist.2] at hm)
  iapply (sm_lcfg_storageLive κ γt γf TermPost tid _ (callers ++ [caller_fr]) { fr0 with next_stmt := 1 } up _ t_val mode.innerTy mode.sz mode.al hbb0 rfl rfl hftv hlay_tv hnone_v hsz_tv hsorted)
  inext; iintro %id_v %addr_v %⟨_, _, _, hsorted1, hperm1⟩ Htok_v Hun_v; rw [show ({ fr0 with next_stmt := 1 } : StackFrame (BasicMem T)).next_stmt + 1 = 2 from rfl]
  let p_v : ThinPointer (BasicProvenance Unit) := { addr := addr_v, provenance := some (id_v, ()) }
  let locs1 := fr0.locals.insertOnly t_val p_v
  have hperm1' : locs1.entries.Perm [(t_val, p_v), (ret, ret_ptr), (a0, p0)] := hperm1.trans (List.Perm.cons _ hperm0)
  iapply (sm_lcfg_assign_const_uninit hwide κ γt γf TermPost tid _ (callers ++ [caller_fr]) { fr0 with locals := locs1, next_stmt := 2 } up _ t_val mode.lkConst mode.innerTy (mode.valOfBool false) p_v hbb0 rfl rfl hftv (specMap_get_of_perm_sorted hsorted1 hperm1' (by simp)) hwf_tv (mode.hval_valid pc.env false) hconst_ev)
  inext; isplitl [Hun_v]; { iexact Hun_v }; iintro Hpt_v; rw [show ({ fr0 with locals := locs1, next_stmt := 2 } : StackFrame (BasicMem T)).next_stmt + 1 = 3 from rfl]
  let frSt : StackFrame (BasicMem T) := { fr0 with locals := locs1, next_stmt := 3 }
  have hp_lk_thin : (placeOffset p_mtx cfg.off_lk).ptr.thin_pointer.widen none = (placeOffset p_mtx cfg.off_lk).ptr := by
    cases p_mtx with | mk pr ab => cases pr with | mk tp md => dsimp only at hmeta_m; subst hmeta_m; simp [placeOffset, ThinPointer.widen]
  let P_st : IProp GF := iprop(live_place_pts_uninit T pc.env { ptr := ret_ptr.widen none, aligned := true } (.own 1) MiniRust.unitTy ∗
    live_place_pts T pc.env { ptr := p0.widen none, aligned := true } (.own 1) (.Ptr p_lk.ptr) (.Ptr (.Ref .Immutable lkPt)) ∗
    live_place_pts T pc.env { ptr := p_v.widen none, aligned := true } (.own 1) (mode.valOfBool false) mode.innerTy ∗
    (spinMutexHiTyRelWithSem cfg Inv γt_canon mtxSem br).shrHiPlace γt q p_mtx a () u ∗
    live_place_inbounds T p_mtx cfg.head.headSizeAndAlign.1 ∗
    spinMutexGuardTok a ∗
    live_place_pts_uninit T pc.env { ptr := caller_ret_ptr.widen none, aligned := true } (.own 1) MiniRust.unitTy ∗
    stackSlotTok T id_ret .Stack ret_ptr.addr Size.ZERO Align.ONE ∗ stackSlotTok T id0 .Stack p0.addr (Target.ptrSize T) (Target.ptrAlign T) ∗
    stackSlotTok T id_v .Stack p_v.addr mode.sz mode.al ∗ NaPool γt (↑unsyncN) ∗
    (∀ ret_val caller_th', ⌜({ stack := callers ++ [caller_fr], state := .Enabled, unwind_payloads := up } : Thread (BasicMem T)).jumpToBlock nb = .ret caller_th'⌝ -∗
      (spinMutexReleaseSpec cfg mode Inv γt_canon mtxSem br lkPt q p_mtx a u).Post γt ret_val -∗ NaPool γt F -∗
      live_place_pts T pc.env { ptr := caller_ret_ptr.widen none, aligned := true } (.own 1) ret_val MiniRust.unitTy -∗ threadWP pc.env TermPost tid caller_th'))
  iapply (sm_store_false_step hwide κ γt γf TermPost tid _ (callers ++ [caller_fr]) frSt up _
    [.Load (.Local a0), .Load (.Local t_val)] (.Local ret) b1 cfg mode hm hle_atom Inv γt_canon mtxSem br q p_mtx a u (.Ptr (.Ref .Immutable lkPt)) hal_m hmeta_m hwf_ret hbb0 rfl rfl P_st ?_)
  · dsimp only [P_st]; iintro ⟨Hun_ret, Hp0, Hpt_v, Hshr, #Hinb_p, Hgtok, HdstU, Htok_ret, Htok0, Htok_v, Hpu, Hcont⟩
    ihave Hpl_ret := sm_lplace_local κ γt γf TermPost tid F (callers ++ [caller_fr]) frSt up ret MiniRust.unitTy ret_ptr hfret (specMap_get_of_perm_sorted hsorted1 hperm1' (by simp))
    iapply (LPlaceWP_wand κ γt γf (threadWP pc.env TermPost) NoErrPost tid) $$ [Hun_ret Hp0 Hpt_v Hshr Hgtok HdstU Htok_ret Htok0 Htok_v Hpu Hcont] Hpl_ret
    iintro %rp %rty ⟨%hrp, %hrty⟩; subst hrp hrty; isplitr; { ipureintro; rfl }; isplitl [Hun_ret]; { iexact Hun_ret }
    let rest_args := iprop(live_place_inbounds T p_mtx cfg.head.headSizeAndAlign.1 ∗
      live_place_pts_uninit T pc.env { ptr := caller_ret_ptr.widen none, aligned := true } (.own 1) MiniRust.unitTy ∗
      stackSlotTok T id_ret .Stack ret_ptr.addr Size.ZERO Align.ONE ∗ stackSlotTok T id0 .Stack p0.addr (Target.ptrSize T) (Target.ptrAlign T) ∗
      stackSlotTok T id_v .Stack p_v.addr mode.sz mode.al ∗ NaPool γt (↑unsyncN) ∗
      (∀ ret_val caller_th', ⌜({ stack := callers ++ [caller_fr], state := .Enabled, unwind_payloads := up } : Thread (BasicMem T)).jumpToBlock nb = .ret caller_th'⌝ -∗
        (spinMutexReleaseSpec cfg mode Inv γt_canon mtxSem br lkPt q p_mtx a u).Post γt ret_val -∗ NaPool γt F -∗
        live_place_pts T pc.env { ptr := caller_ret_ptr.widen none, aligned := true } (.own 1) ret_val MiniRust.unitTy -∗ threadWP pc.env TermPost tid caller_th'))
    iapply (LValTypedListWP_cons κ γt γf (threadWP pc.env TermPost) NoErrPost tid (F₁ := F) (F₂ := F) (F₃ := F) _ (.Load (.Local a0)) [.Load (.Local t_val)] _
      iprop(live_place_pts T pc.env { ptr := p0.widen none, aligned := true } (.own 1) (.Ptr p_lk.ptr) (.Ptr (.Ref .Immutable lkPt)) ∗ D_lk ∗
        live_place_pts T pc.env { ptr := p_v.widen none, aligned := true } (.own 1) (mode.valOfBool false) mode.innerTy ∗ spinMutexGuardTok a ∗ rest_args) ?_)
    · iintro ⟨Hp0, ⟨#Hinb_p, Hshr⟩, Hpt_v, Hgtok, Hrest⟩; unfold LValWP; iintro Hf Hpo
      ihave Hld0 := iwp_evalValue_load_local_live (threadWP pc.env TermPost) NoErrPost tid { stack := (callers ++ [caller_fr]) ++ [frSt], state := .Enabled, unwind_payloads := up }
        pc.env frSt a0 (.Ptr (.Ref .Immutable lkPt)) p0 (.own 1) (.Ptr p_lk.ptr) D_lk (Thread.curFrame_append_singleton ..) hfa0 (specMap_get_of_perm_sorted hsorted1 hperm1' (by simp)) hwf_a0 hd_lk $$ [Hp0 Hshr]
      · iframe Hp0; dsimp only [D_lk]; isplitr; { iexact Hinb_p }; iexact Hshr
      iapply wpi_wand $$ Hld0; iintro %r0 ⟨%hr0, Hp0', ⟨_, Hshr'⟩⟩; subst hr0; isplitr; { ipureintro; rfl }; iframe Hf Hpo
      iapply (LValTypedListWP_cons κ γt γf (threadWP pc.env TermPost) NoErrPost tid (F₁ := F) (F₂ := F) (F₃ := F) _ (.Load (.Local t_val)) [] _
        iprop(live_place_pts T pc.env { ptr := p_v.widen none, aligned := true } (.own 1) (mode.valOfBool false) mode.innerTy ∗
          live_place_pts T pc.env { ptr := p0.widen none, aligned := true } (.own 1) (.Ptr p_lk.ptr) (.Ptr (.Ref .Immutable lkPt)) ∗
          (spinMutexHiTyRelWithSem cfg Inv γt_canon mtxSem br).shrHiPlace γt q p_mtx a () u ∗ spinMutexGuardTok a ∗ rest_args) ?_)
      · iintro ⟨Hpt_v, Hp0', Hshr', Hgtok, Hrest⟩; unfold LValWP; iintro Hf Hpo
        ihave Hld1 := iwp_evalValue_load_local_noSafePtrs_live (threadWP pc.env TermPost) NoErrPost tid { stack := (callers ++ [caller_fr]) ++ [frSt], state := .Enabled, unwind_payloads := up }
          pc.env frSt t_val mode.innerTy p_v (.own 1) (mode.valOfBool false) (Thread.curFrame_append_singleton ..) hftv (specMap_get_of_perm_sorted hsorted1 hperm1' (by simp)) hwf_tv hno_tv $$ Hpt_v
        iapply wpi_wand $$ Hld1; iintro %r1 ⟨%hr1, Hpt_v'⟩; subst hr1; isplitr; { ipureintro; rfl }; iframe Hf Hpo
        iapply LValTypedListWP_nil_post; rw [hp_lk_thin]; isplitr; { ipureintro; rfl }; isplitl [Hshr']; { iexact Hshr' }; isplitl [Hgtok]; { iexact Hgtok }
        iintro Hshr'' Hret_pts; dsimp only [rest_args]; icases Hrest with ⟨_, HdstU, Htok_ret, Htok0, Htok_v, Hpu, Hcont⟩
        let frB1 := frSt.jumpToBlock b1
        iapply (sm_lcfg_storageDead κ γt γf TermPost tid _ (callers ++ [caller_fr]) frB1 up _ t_val mode.innerTy mode.sz mode.al p_v id_v (mode.valOfBool false) hbb1 rfl rfl hftv hlay_tv hsorted1 (specMap_get_of_perm_sorted hsorted1 hperm1' (by simp)) rfl)
        inext; isplitl [Htok_v]; { iexact Htok_v }; isplitl [Hpt_v']; { iexact Hpt_v' }; iintro %locs2 %⟨hsorted2, hperm2_raw⟩; rw [show frB1.next_stmt + 1 = 1 from rfl]
        have hperm2 : locs2.entries.Perm [(ret, ret_ptr), (a0, p0)] := (hperm2_raw.symm.trans hperm1').cons_inv
        let frEnd : StackFrame (BasicMem T) := { frB1 with locals := locs2, next_stmt := 1 }
        have hfn_end : frEnd.func = func := rfl
        have hperm_end : List.Perm frEnd.locals.entries ((frEnd.func.ret, ret_ptr) :: [(a0, p0)]) := by rw [hfn_end, hret]; exact hperm2
        have hd_ret_u : (iprop(emp) : IProp GF) ⊢ WPi (embedLangStep tid (pc.env.checkValueDerefLang unitValue MiniRust.unitTy).run) @> langH T (threadWP pc.env TermPost) NoErrPost; ⊤ {{ fun () => emp }} := by
          iintro _; iapply (iwp_checkValueDerefLang_of_noSafePtrs (threadWP pc.env TermPost) NoErrPost tid (Ms := ⊤) pc.env unitValue MiniRust.unitTy hno_u)
          unfold unitValue MiniRust.unitTy val_valid tuple_fields_valid; isplitr; { ipureintro; rfl }; itrivial
        iapply (sm_return_live hwide κ γt γf TermPost tid _ caller_fr frEnd callers up _ nb ub caller_ret_ptr ret_ptr MiniRust.unitTy unitValue id_ret Size.ZERO Align.ONE [(a0, p0)] emp hbb1 rfl rfl rfl
          (by rw [hfn_end, hret]; exact hfret) hsorted2 hperm_end hprov_ret hlay_u hwf_ret hd_ret_u)
        isplitr; { itrivial }; isplitl [Htok_ret]; { iexact Htok_ret }; isplitl [Hret_pts]; { iexact Hret_pts }
        isplitl [Htok0 Hp0']; { dsimp only [listSep]; isplitl [Htok0 Hp0']; { rw [hfn_end]; iapply (live_local_slot_res_of_pts pc.env func a0 p0 id0 (Target.ptrSize T) (Target.ptrAlign T) (.Ptr p_lk.ptr) (.Ptr (.Ref .Immutable lkPt)) hfa0 hlay_a0 hprov0); iframe Htok0 Hp0' }; itrivial }
        isplitl [HdstU]; { iexact HdstU }; iintro _ Hpo_f Hc_pts
        iapply Hcont $$ [] [Hshr'' Hpu] Hpo_f Hc_pts; { ipureintro; exact Thread.jumpToBlock_append_singleton callers caller_fr .Enabled up nb }
        dsimp only [spinMutexReleaseSpec, spinMutexUnsyncSpec]; isplitr [Hpu]; { isplitr; { ipureintro; rfl }; iexact Hshr'' }; iexact Hpu
      · dsimp only [rest_args]; iframe Hpt_v Hp0' Hshr' Hgtok Hrest
    · dsimp only [rest_args, D_lk]; isplitl [Hp0]; { iexact Hp0 }; isplitl [Hshr]; { isplitr; { iexact Hinb_p }; iexact Hshr }; iframe Hpt_v Hgtok HdstU Htok_ret Htok0 Htok_v Hpu Hcont; iexact Hinb_p
  · inext; dsimp only [P_st]; iframe Hun_ret Hp0 Hpt_v Hshr Hinb_m Hgtok HdstU Htok_ret Htok0 Htok_v Hpu Hcont

end SpinMutexGuardCfgHelpers

/-! ### `Guard` Data & Mutex `live_place_inbounds` Helpers -/

section SpinMutexGuardInboundsHelpers

theorem spinMutexGuardRel_dt_inbounds {T : Type} [Target T] {GF : BundledGFunctors} {hlc : HasLC}
    [InvGS_gen hlc GF] [BasicMemGS T GF] [LLBCBaseGS GF]
    {Eff₀ : _root_.ITree.Effect.{0}} {pc : ProgCtx T} {H_T : HiTyRel T GF Eff₀ pc}
    (cfg : SpinMutexLayoutCfg T pc H_T) (Inv : H_T.HiTy → IProp GF) (γt_canon γt : LLBCThreadId)
    (q : Qp) (a : SpinMutexId) (u : LLBCVal) (p_mtx : MrPlace) (x : H_T.HiTy) (mv_g : MrValue)
    (hfit_dt : cfg.off_dt.raw + cfg.dtSz.raw ≤ cfg.head.headSizeAndAlign.1.raw) :
    spinMutexGuardRel cfg Inv γt_canon γt q a u p_mtx x mv_g ⊢@{IProp GF}
      live_place_inbounds T (placeOffset p_mtx cfg.off_dt) cfg.dtSz ∗
      spinMutexGuardRel cfg Inv γt_canon γt q a u p_mtx x mv_g := by
  unfold spinMutexGuardRel
  iintro ⟨%g1, %g2, %gc, %bs, %imv, %im, %om, %id, %od, %kd, %bd, %ad, %ald, %hp, #Hinb, Hrest⟩
  ihave #Hinb_dt := (live_place_inbounds_offset p_mtx cfg.head.headSizeAndAlign.1 cfg.off_dt cfg.dtSz hfit_dt) $$ Hinb
  isplitr; { iexact Hinb_dt }
  iexists g1, g2, gc, bs, imv, im, om, id, od, kd, bd, ad, ald
  isplitr; { ipureintro; exact hp }; isplitr; { iexact Hinb }; iexact Hrest

theorem spinMutexGuardRel_mtx_inbounds {T : Type} [Target T] {GF : BundledGFunctors} {hlc : HasLC}
    [InvGS_gen hlc GF] [BasicMemGS T GF] [LLBCBaseGS GF]
    {Eff₀ : _root_.ITree.Effect.{0}} {pc : ProgCtx T} {H_T : HiTyRel T GF Eff₀ pc}
    (cfg : SpinMutexLayoutCfg T pc H_T) (Inv : H_T.HiTy → IProp GF) (γt_canon γt : LLBCThreadId)
    (q : Qp) (a : SpinMutexId) (u : LLBCVal) (p_mtx : MrPlace) (x : H_T.HiTy) (mv_g : MrValue) :
    spinMutexGuardRel cfg Inv γt_canon γt q a u p_mtx x mv_g ⊢@{IProp GF}
      live_place_inbounds T p_mtx cfg.head.headSizeAndAlign.1 ∗
      spinMutexGuardRel cfg Inv γt_canon γt q a u p_mtx x mv_g := by
  unfold spinMutexGuardRel
  iintro ⟨%g1, %g2, %gc, %bs, %imv, %im, %om, %id, %od, %kd, %bd, %ad, %ald, %hp, #Hinb, Hrest⟩
  isplitr; { iexact Hinb }
  iexists g1, g2, gc, bs, imv, im, om, id, od, kd, bd, ad, ald
  isplitr; { ipureintro; exact hp }; isplitr; { iexact Hinb }; iexact Hrest

end SpinMutexGuardInboundsHelpers

/-! ## Section 5.3: `SpinMutexGuard::{deref, deref_mut}` (`LFnSpec`s, Backward-Closure Specs, & `lfn_wp` Proofs) -/

section SpinMutexGuardDerefOps

variable {T : Type} [Target T] {GF : BundledGFunctors} {hlc : HasLC} [InvGS_gen hlc GF] [BasicMemGS T GF]
  [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF] [LLBCBaseGS GF]
  {Eff₀ : _root_.ITree.Effect.{0}} {pc : ProgCtx T} {H_T : HiTyRel T GF Eff₀ pc}

/-- Parametric `Auth` `LFnSpec` for `<SpinMutexGuard<'a, T> as Deref>::deref` / `DerefMut::deref_mut`
    over arbitrary `q : Qp`, parameterized explicitly by `(p_gd p_mtx : MrPlace)`. -/
noncomputable def spinMutexGuardDerefGenAuthSpec (cfg : SpinMutexLayoutCfg T pc H_T) (gcfg : SpinMutexGuardLayoutCfg T cfg)
    (Inv : H_T.HiTy → IProp GF) (γt_canon : LLBCThreadId) (mtxSem : SemTyInterp T GF pc) (_br : SpinMutexSemBridge cfg mtxSem)
    (gdPt : PointeeInfo) (inMut : Mutability) (q : Qp) (p_gd p_mtx : MrPlace) (a : SpinMutexId) (u : LLBCVal) (x : H_T.HiTy) : LFnSpec GF :=
  spinMutexUnsyncSpec
    (fun γt args => iprop(⌜args = [(.Ptr p_gd.ptr, .Ptr (.Ref inMut gdPt))]⌝ ∗
      live_place_pts T pc.env p_gd (.own 1) (.Tuple [.Ptr p_mtx.ptr]) gcfg.guardTy ∗
      live_place_inbounds T p_gd (Target.ptrSize T) ∗
      spinMutexGuardRel cfg Inv γt_canon γt q a u p_mtx x (.Tuple [.Ptr p_mtx.ptr])))
    (fun γt rv => iprop(∃ (inner_mv : MrValue) (dq_dt : DFrac),
      ⌜rv = .Ptr (placeOffset p_mtx cfg.off_dt).ptr⌝ ∗
      place_pts T pc.env (placeOffset p_mtx cfg.off_dt) (.own 1) inner_mv H_T.semInterp.resolvedTy.ty ∗
      ptr_inbounds_alive T (placeOffset p_mtx cfg.off_dt).ptr.thin_pointer cfg.dtSz.bytes dq_dt ∗
      H_T.hiOwnVal γt x inner_mv ∗ Inv x ∗
      live_place_inbounds T (placeOffset p_mtx cfg.off_dt) cfg.dtSz ∗
      (∀ (x' : H_T.HiTy) (inner_mv' : MrValue),
        place_pts T pc.env (placeOffset p_mtx cfg.off_dt) (.own 1) inner_mv' H_T.semInterp.resolvedTy.ty -∗
        ptr_inbounds_alive T (placeOffset p_mtx cfg.off_dt).ptr.thin_pointer cfg.dtSz.bytes dq_dt -∗
        H_T.hiOwnVal γt x' inner_mv' -∗ Inv x' -∗
        live_place_pts T pc.env p_gd (.own 1) (.Tuple [.Ptr p_mtx.ptr]) gcfg.guardTy ∗
        spinMutexGuardRel cfg Inv γt_canon γt q a u p_mtx x' (.Tuple [.Ptr p_mtx.ptr]))))

/-- General `Auth` `LFnSpec` for `<SpinMutexGuard<'a, T> as Deref>::deref(&'g self) -> &'g T`. -/
noncomputable abbrev spinMutexGuardDerefAuthSpec (cfg : SpinMutexLayoutCfg T pc H_T) (gcfg : SpinMutexGuardLayoutCfg T cfg)
    (Inv : H_T.HiTy → IProp GF) (γt_canon : LLBCThreadId) (mtxSem : SemTyInterp T GF pc) (br : SpinMutexSemBridge cfg mtxSem)
    (gdPt : PointeeInfo) (q : Qp) (p_gd p_mtx : MrPlace) (a : SpinMutexId) (u : LLBCVal) (x : H_T.HiTy) : LFnSpec GF :=
  spinMutexGuardDerefGenAuthSpec cfg gcfg Inv γt_canon mtxSem br gdPt .Immutable q p_gd p_mtx a u x

/-- General `Auth` `LFnSpec` for `<SpinMutexGuard<'a, T> as DerefMut>::deref_mut(&'g mut self) -> &'g mut T`. -/
noncomputable abbrev spinMutexGuardDerefMutAuthSpec (cfg : SpinMutexLayoutCfg T pc H_T) (gcfg : SpinMutexGuardLayoutCfg T cfg)
    (Inv : H_T.HiTy → IProp GF) (γt_canon : LLBCThreadId) (mtxSem : SemTyInterp T GF pc) (br : SpinMutexSemBridge cfg mtxSem)
    (gdPt : PointeeInfo) (q : Qp) (p_gd p_mtx : MrPlace) (a : SpinMutexId) (u : LLBCVal) (x : H_T.HiTy) : LFnSpec GF :=
  spinMutexGuardDerefGenAuthSpec cfg gcfg Inv γt_canon mtxSem br gdPt .Mutable q p_gd p_mtx a u x

/-- Consuming-polarity `wpWith`-coupled general `LFnSpec` for `SpinMutexGuard::deref` (arbitrary `q : Qp`). -/
noncomputable def spinMutexGuardDerefWpSpec (cfg : SpinMutexLayoutCfg T pc H_T) (gcfg : SpinMutexGuardLayoutCfg T cfg)
    (Inv : H_T.HiTy → IProp GF) (γt_canon : LLBCThreadId) (mtxSem : SemTyInterp T GF pc) (_br : SpinMutexSemBridge cfg mtxSem)
    (gdPt : PointeeInfo) {Eff : _root_.ITree.Effect.{0}} [SpinMutexE H_T.HiTy -< Eff]
    (MSpecs : MagicSpecs GF Eff) (TermPost : TerminationInfo → IProp GF) (Φ : H_T.HiTy → IProp GF)
    (q : Qp) (p_gd p_mtx : MrPlace) (a : SpinMutexId) (u : LLBCVal) (x : H_T.HiTy) : LFnSpec GF :=
  spinMutexUnsyncSpec
    (fun γt args => iprop(⌜args = [(.Ptr p_gd.ptr, .Ptr (.Ref .Immutable gdPt))]⌝ ∗
      live_place_pts T pc.env p_gd (.own 1) (.Tuple [.Ptr p_mtx.ptr]) gcfg.guardTy ∗
      live_place_inbounds T p_gd (Target.ptrSize T) ∗
      spinMutexGuardRel cfg Inv γt_canon γt q a u p_mtx x (.Tuple [.Ptr p_mtx.ptr]) ∗
      wpWith MSpecs ⊤ TermPost (spin_mutex_guard_deref_itree (Eff := Eff) ⟨a.mutexId, x⟩) Φ))
    (fun γt rv => iprop(∃ (inner_mv : MrValue) (dq_dt : DFrac),
      ⌜rv = .Ptr (placeOffset p_mtx cfg.off_dt).ptr⌝ ∗
      place_pts T pc.env (placeOffset p_mtx cfg.off_dt) (.own 1) inner_mv H_T.semInterp.resolvedTy.ty ∗
      ptr_inbounds_alive T (placeOffset p_mtx cfg.off_dt).ptr.thin_pointer cfg.dtSz.bytes dq_dt ∗
      H_T.hiOwnVal γt x inner_mv ∗ Inv x ∗
      live_place_inbounds T (placeOffset p_mtx cfg.off_dt) cfg.dtSz ∗
      Φ x ∗
      (place_pts T pc.env (placeOffset p_mtx cfg.off_dt) (.own 1) inner_mv H_T.semInterp.resolvedTy.ty -∗
        ptr_inbounds_alive T (placeOffset p_mtx cfg.off_dt).ptr.thin_pointer cfg.dtSz.bytes dq_dt -∗
        H_T.hiOwnVal γt x inner_mv -∗ Inv x -∗
        live_place_pts T pc.env p_gd (.own 1) (.Tuple [.Ptr p_mtx.ptr]) gcfg.guardTy ∗
        spinMutexGuardRel cfg Inv γt_canon γt q a u p_mtx x (.Tuple [.Ptr p_mtx.ptr]))))

/-- Consuming-polarity `H_T.shrHiPlace`-exposing `wpWith`-coupled `LFnSpec` for `SpinMutexGuard::deref` (`q = 1 ∨ cfg.dtSz.bytesNat = 0`). -/
noncomputable def spinMutexGuardDerefHiWpSpec (cfg : SpinMutexLayoutCfg T pc H_T) (gcfg : SpinMutexGuardLayoutCfg T cfg)
    (Inv : H_T.HiTy → IProp GF) (γt_canon : LLBCThreadId) (mtxSem : SemTyInterp T GF pc) (_br : SpinMutexSemBridge cfg mtxSem)
    (gdPt : PointeeInfo) {Eff : _root_.ITree.Effect.{0}} [SpinMutexE H_T.HiTy -< Eff]
    (MSpecs : MagicSpecs GF Eff) (TermPost : TerminationInfo → IProp GF) (Φ : H_T.HiTy → IProp GF)
    (q : Qp) (p_gd p_mtx : MrPlace) (a : SpinMutexId) (u : LLBCVal) (x : H_T.HiTy) : LFnSpec GF :=
  spinMutexUnsyncSpec
    (fun γt args => iprop(⌜args = [(.Ptr p_gd.ptr, .Ptr (.Ref .Immutable gdPt))]⌝ ∗
      live_place_pts T pc.env p_gd (.own 1) (.Tuple [.Ptr p_mtx.ptr]) gcfg.guardTy ∗
      live_place_inbounds T p_gd (Target.ptrSize T) ∗
      spinMutexGuardRel cfg Inv γt_canon γt q a u p_mtx x (.Tuple [.Ptr p_mtx.ptr]) ∗
      wpWith MSpecs ⊤ TermPost (spin_mutex_guard_deref_itree (Eff := Eff) ⟨a.mutexId, x⟩) Φ))
    (fun γt rv => iprop(∃ (w_dt : H_T.ShrWit) (u_dt : LLBCVal),
      ⌜rv = .Ptr (placeOffset p_mtx cfg.off_dt).ptr⌝ ∗
      H_T.shrHiPlace γt 1 (placeOffset p_mtx cfg.off_dt) x w_dt u_dt ∗
      live_place_inbounds T (placeOffset p_mtx cfg.off_dt) cfg.dtSz ∗
      Φ x ∗
      (∀ F_end : CoPset,
        H_T.shrHiPlace γt 1 (placeOffset p_mtx cfg.off_dt) x w_dt u_dt -∗
        NaPool γt F_end ={⊤}=∗
        live_place_pts T pc.env p_gd (.own 1) (.Tuple [.Ptr p_mtx.ptr]) gcfg.guardTy ∗
        spinMutexGuardRel cfg Inv γt_canon γt q a u p_mtx x (.Tuple [.Ptr p_mtx.ptr]) ∗
        NaPool γt F_end)))

/-- General backward-closure-ready `wpWith` `LFnSpec` for `SpinMutexGuard::deref_mut` (arbitrary `q : Qp`),
    with consuming-polarity `wpWith` in the region-ending continuation wand. -/
noncomputable def spinMutexGuardDerefMutBackWpSpec (cfg : SpinMutexLayoutCfg T pc H_T) (gcfg : SpinMutexGuardLayoutCfg T cfg)
    (Inv : H_T.HiTy → IProp GF) (γt_canon : LLBCThreadId) (mtxSem : SemTyInterp T GF pc) (_br : SpinMutexSemBridge cfg mtxSem)
    (gdPt : PointeeInfo) {Eff : _root_.ITree.Effect.{0}}
    (MSpecs : MagicSpecs GF Eff) (TermPost : TerminationInfo → IProp GF)
    (Φ : (H_T.HiTy × (H_T.HiTy → _root_.ITree.ITree (termE ⊕ₑ Eff) (SpinMutexGuardVal H_T.HiTy))) → IProp GF)
    (q : Qp) (p_gd p_mtx : MrPlace) (a : SpinMutexId) (u : LLBCVal) (x : H_T.HiTy) : LFnSpec GF :=
  spinMutexUnsyncSpec
    (fun γt args => iprop(⌜args = [(.Ptr p_gd.ptr, .Ptr (.Ref .Mutable gdPt))]⌝ ∗
      live_place_pts T pc.env p_gd (.own 1) (.Tuple [.Ptr p_mtx.ptr]) gcfg.guardTy ∗
      live_place_inbounds T p_gd (Target.ptrSize T) ∗
      spinMutexGuardRel cfg Inv γt_canon γt q a u p_mtx x (.Tuple [.Ptr p_mtx.ptr]) ∗
      wpWith MSpecs ⊤ TermPost (spin_mutex_guard_deref_mut_back_itree (Eff := Eff) ⟨a.mutexId, x⟩) Φ))
    (fun γt rv => iprop(∃ (inner_mv : MrValue) (dq_dt : DFrac),
      ⌜rv = .Ptr (placeOffset p_mtx cfg.off_dt).ptr⌝ ∗
      Φ (x, fun x_new => pure (SpinMutexGuardVal.setVal ⟨a.mutexId, x⟩ x_new)) ∗
      place_pts T pc.env (placeOffset p_mtx cfg.off_dt) (.own 1) inner_mv H_T.semInterp.resolvedTy.ty ∗
      ptr_inbounds_alive T (placeOffset p_mtx cfg.off_dt).ptr.thin_pointer cfg.dtSz.bytes dq_dt ∗
      H_T.hiOwnVal γt x inner_mv ∗ Inv x ∗
      live_place_inbounds T (placeOffset p_mtx cfg.off_dt) cfg.dtSz ∗
      (∀ (x_new : H_T.HiTy) (inner_mv_new : MrValue) (Ψ_back : SpinMutexGuardVal H_T.HiTy → IProp GF),
        place_pts T pc.env (placeOffset p_mtx cfg.off_dt) (.own 1) inner_mv_new H_T.semInterp.resolvedTy.ty -∗
        ptr_inbounds_alive T (placeOffset p_mtx cfg.off_dt).ptr.thin_pointer cfg.dtSz.bytes dq_dt -∗
        H_T.hiOwnVal γt x_new inner_mv_new -∗ Inv x_new -∗
        wpWith MSpecs ⊤ TermPost (_root_.ITree.ITree.ret (E := termE ⊕ₑ Eff) (SpinMutexGuardVal.setVal ⟨a.mutexId, x⟩ x_new)) Ψ_back ={⊤}=∗
        live_place_pts T pc.env p_gd (.own 1) (.Tuple [.Ptr p_mtx.ptr]) gcfg.guardTy ∗
        spinMutexGuardRel cfg Inv γt_canon γt q a u p_mtx x_new (.Tuple [.Ptr p_mtx.ptr]) ∗
        Ψ_back (SpinMutexGuardVal.setVal ⟨a.mutexId, x⟩ x_new))))

/-- `H_T.ownHiPlace`-exposing backward-closure `LFnSpec` for `SpinMutexGuard::deref_mut` (`q = 1 ∨ cfg.dtSz.bytesNat = 0`),
    handing out `H_T.ownHiPlace γt p_dt x v_dt` at call return and restoring `spinMutexGuardRel ... x_new` + `Ψ_back` at region end. -/
noncomputable def spinMutexGuardDerefMutHiBackWpSpec (cfg : SpinMutexLayoutCfg T pc H_T) (gcfg : SpinMutexGuardLayoutCfg T cfg)
    (Inv : H_T.HiTy → IProp GF) (γt_canon : LLBCThreadId) (mtxSem : SemTyInterp T GF pc) (_br : SpinMutexSemBridge cfg mtxSem)
    (gdPt : PointeeInfo) {Eff : _root_.ITree.Effect.{0}}
    (MSpecs : MagicSpecs GF Eff) (TermPost : TerminationInfo → IProp GF)
    (Φ : (H_T.HiTy × (H_T.HiTy → _root_.ITree.ITree (termE ⊕ₑ Eff) (SpinMutexGuardVal H_T.HiTy))) → IProp GF)
    (q : Qp) (p_gd p_mtx : MrPlace) (a : SpinMutexId) (u : LLBCVal) (x : H_T.HiTy) : LFnSpec GF :=
  spinMutexUnsyncSpec
    (fun γt args => iprop(⌜args = [(.Ptr p_gd.ptr, .Ptr (.Ref .Mutable gdPt))]⌝ ∗
      live_place_pts T pc.env p_gd (.own 1) (.Tuple [.Ptr p_mtx.ptr]) gcfg.guardTy ∗
      live_place_inbounds T p_gd (Target.ptrSize T) ∗
      spinMutexGuardRel cfg Inv γt_canon γt q a u p_mtx x (.Tuple [.Ptr p_mtx.ptr]) ∗
      wpWith MSpecs ⊤ TermPost (spin_mutex_guard_deref_mut_back_itree (Eff := Eff) ⟨a.mutexId, x⟩) Φ))
    (fun γt rv => iprop(∃ (v_dt : LLBCVal),
      ⌜rv = .Ptr (placeOffset p_mtx cfg.off_dt).ptr⌝ ∗
      Φ (x, fun x_new => pure (SpinMutexGuardVal.setVal ⟨a.mutexId, x⟩ x_new)) ∗
      H_T.ownHiPlace γt (placeOffset p_mtx cfg.off_dt) x v_dt ∗ Inv x ∗
      live_place_inbounds T (placeOffset p_mtx cfg.off_dt) cfg.dtSz ∗
      (∀ (x_new : H_T.HiTy) (v_dt_new : LLBCVal) (Ψ_back : SpinMutexGuardVal H_T.HiTy → IProp GF),
        H_T.ownHiPlace γt (placeOffset p_mtx cfg.off_dt) x_new v_dt_new -∗ Inv x_new -∗
        wpWith MSpecs ⊤ TermPost (_root_.ITree.ITree.ret (E := termE ⊕ₑ Eff) (SpinMutexGuardVal.setVal ⟨a.mutexId, x⟩ x_new)) Ψ_back ={⊤}=∗
        live_place_pts T pc.env p_gd (.own 1) (.Tuple [.Ptr p_mtx.ptr]) gcfg.guardTy ∗
        spinMutexGuardRel cfg Inv γt_canon γt q a u p_mtx x_new (.Tuple [.Ptr p_mtx.ptr]) ∗
        Ψ_back (SpinMutexGuardVal.setVal ⟨a.mutexId, x⟩ x_new))))

theorem spinMutexGuardDeref_wp_lfn_wp_of_auth (cfg : SpinMutexLayoutCfg T pc H_T) (gcfg : SpinMutexGuardLayoutCfg T cfg)
    (Inv : H_T.HiTy → IProp GF) (γt_canon : LLBCThreadId) (mtxSem : SemTyInterp T GF pc) (br : SpinMutexSemBridge cfg mtxSem)
    (gdPt : PointeeInfo) {Eff : _root_.ITree.Effect.{0}} [SpinMutexE H_T.HiTy -< Eff]
    (MSpecs : MagicSpecs GF Eff) (TermPost : TerminationInfo → IProp GF) (func : Function) (Φ : H_T.HiTy → IProp GF)
    (q : Qp) (p_gd p_mtx : MrPlace) (a : SpinMutexId) (u : LLBCVal) (x : H_T.HiTy) :
    lfn_wp pc TermPost func (spinMutexGuardDerefAuthSpec cfg gcfg Inv γt_canon mtxSem br gdPt q p_gd p_mtx a u x) ⊢@{IProp GF}
      lfn_wp pc TermPost func (spinMutexGuardDerefWpSpec cfg gcfg Inv γt_canon mtxSem br gdPt MSpecs TermPost Φ q p_gd p_mtx a u x) := by
  refine lfn_wp_spinMutex_frame_fupd pc TermPost func _ _ (fun _ => Φ x) ?_ ?_
  · intro γt args; dsimp only [spinMutexGuardDerefWpSpec, spinMutexGuardDerefAuthSpec, spinMutexGuardDerefGenAuthSpec, spinMutexUnsyncSpec]
    iintro ⟨⟨%ha, Hpts, #Hinb, Hgd, Hwp⟩, Hpu⟩
    imod (wpWith_spin_mutex_guard_deref_consume MSpecs ⟨a.mutexId, x⟩ Φ) $$ Hwp with HΦ
    imodintro; isplitr [HΦ]
    · isplitl [Hpts Hgd]; { isplitr; { ipureintro; exact ha }; isplitl [Hpts]; { iexact Hpts }; isplitr; { iexact Hinb }; iexact Hgd }; iexact Hpu
    · iexact HΦ
  · intro γt rv; dsimp only [spinMutexGuardDerefWpSpec, spinMutexGuardDerefAuthSpec, spinMutexGuardDerefGenAuthSpec, spinMutexUnsyncSpec]
    iintro ⟨⟨⟨%inner_mv, %dq_dt, %hrv, Hpts_dt, Hpi_dt, Hx, HInv, #Hinb_dt, Hback⟩, Hpu⟩, HΦ⟩
    imodintro; isplitr [Hpu]
    · iexists inner_mv, dq_dt; isplitr; { ipureintro; exact hrv }
      isplitl [Hpts_dt]; { iexact Hpts_dt }; isplitl [Hpi_dt]; { iexact Hpi_dt }; isplitl [Hx]; { iexact Hx }
      isplitl [HInv]; { iexact HInv }; isplitr; { iexact Hinb_dt }; isplitl [HΦ]; { iexact HΦ }
      iintro Hpts' Hpi' Hx' HInv'; iapply Hback $$ %x %inner_mv Hpts' Hpi' Hx' HInv'
    · iexact Hpu

theorem spinMutexGuardDeref_hi_wp_lfn_wp_of_auth (cfg : SpinMutexLayoutCfg T pc H_T) (gcfg : SpinMutexGuardLayoutCfg T cfg)
    (dtBr : SpinMutexDtPlaceBridge cfg) (Inv : H_T.HiTy → IProp GF) (γt_canon : LLBCThreadId)
    (mtxSem : SemTyInterp T GF pc) (br : SpinMutexSemBridge cfg mtxSem) (gdPt : PointeeInfo)
    {Eff : _root_.ITree.Effect.{0}} [SpinMutexE H_T.HiTy -< Eff] (MSpecs : MagicSpecs GF Eff)
    (TermPost : TerminationInfo → IProp GF) (func : Function) (Φ : H_T.HiTy → IProp GF)
    (q : Qp) (p_gd p_mtx : MrPlace) (a : SpinMutexId) (u : LLBCVal) (x : H_T.HiTy)
    (hfit_dt : cfg.off_dt.raw + cfg.dtSz.raw ≤ cfg.head.headSizeAndAlign.1.raw) (hq_or_zst : q = 1 ∨ cfg.dtSz.bytesNat = 0) :
    lfn_wp pc TermPost func (spinMutexGuardDerefAuthSpec cfg gcfg Inv γt_canon mtxSem br gdPt q p_gd p_mtx a u x) ⊢@{IProp GF}
      lfn_wp pc TermPost func (spinMutexGuardDerefHiWpSpec cfg gcfg Inv γt_canon mtxSem br gdPt MSpecs TermPost Φ q p_gd p_mtx a u x) := by
  refine lfn_wp_spinMutex_frame_fupd pc TermPost func _ _ (fun _ => Φ x) ?_ ?_
  · intro γt args; dsimp only [spinMutexGuardDerefHiWpSpec, spinMutexGuardDerefAuthSpec, spinMutexGuardDerefGenAuthSpec, spinMutexUnsyncSpec]
    iintro ⟨⟨%ha, Hpts, #Hinb, Hgd, Hwp⟩, Hpu⟩
    imod (wpWith_spin_mutex_guard_deref_consume MSpecs ⟨a.mutexId, x⟩ Φ) $$ Hwp with HΦ
    imodintro; isplitr [HΦ]
    · isplitl [Hpts Hgd]; { isplitr; { ipureintro; exact ha }; isplitl [Hpts]; { iexact Hpts }; isplitr; { iexact Hinb }; iexact Hgd }; iexact Hpu
    · iexact HΦ
  · intro γt rv; dsimp only [spinMutexGuardDerefHiWpSpec, spinMutexGuardDerefAuthSpec, spinMutexGuardDerefGenAuthSpec, spinMutexUnsyncSpec]
    iintro ⟨⟨⟨%inner_mv, %dq_dt, %hrv, Hpts_dt, Hpi_dt, Hx, HInv, #Hinb_dt, Hback⟩, Hpu⟩, HΦ⟩
    ihave ⟨Hgd_pts, Hgd_rel⟩ := Hback $$ %x %inner_mv Hpts_dt Hpi_dt Hx HInv
    imod (spinMutexGuardRel_acc_hiShrPlace cfg dtBr Inv γt_canon γt q a u p_mtx x (.Tuple [.Ptr p_mtx.ptr]) hfit_dt hq_or_zst) $$ [Hgd_rel Hpu] with
      ⟨%w_dt, %u_dt, _, Hshr_dt, #Hinb_dt', Hpu', Hclose⟩; · iframe Hgd_rel Hpu
    imodintro; isplitr [Hpu']
    · iexists w_dt, u_dt; isplitr; { ipureintro; exact hrv }
      isplitl [Hshr_dt]; { iexact Hshr_dt }; isplitr; { iexact Hinb_dt' }; isplitl [HΦ]; { iexact HΦ }
      iintro %F_end Hshr' Hpool_e
      imod Hclose $$ %F_end Hshr' Hpool_e with ⟨Hgd_rel', Hpool_e'⟩
      imodintro; iframe Hgd_pts Hgd_rel' Hpool_e'
    · iexact Hpu'

theorem spinMutexGuardDerefMut_back_wp_lfn_wp_of_auth (cfg : SpinMutexLayoutCfg T pc H_T) (gcfg : SpinMutexGuardLayoutCfg T cfg)
    (Inv : H_T.HiTy → IProp GF) (γt_canon : LLBCThreadId) (mtxSem : SemTyInterp T GF pc) (br : SpinMutexSemBridge cfg mtxSem)
    (gdPt : PointeeInfo) {Eff : _root_.ITree.Effect.{0}} (MSpecs : MagicSpecs GF Eff) (TermPost : TerminationInfo → IProp GF)
    (func : Function) (Φ : (H_T.HiTy × (H_T.HiTy → _root_.ITree.ITree (termE ⊕ₑ Eff) (SpinMutexGuardVal H_T.HiTy))) → IProp GF)
    (q : Qp) (p_gd p_mtx : MrPlace) (a : SpinMutexId) (u : LLBCVal) (x : H_T.HiTy) :
    lfn_wp pc TermPost func (spinMutexGuardDerefMutAuthSpec cfg gcfg Inv γt_canon mtxSem br gdPt q p_gd p_mtx a u x) ⊢@{IProp GF}
      lfn_wp pc TermPost func (spinMutexGuardDerefMutBackWpSpec cfg gcfg Inv γt_canon mtxSem br gdPt MSpecs TermPost Φ q p_gd p_mtx a u x) := by
  refine lfn_wp_spinMutex_frame_fupd pc TermPost func _ _
      (fun _ => iprop(Φ (x, fun x_new => pure (SpinMutexGuardVal.setVal ⟨a.mutexId, x⟩ x_new)))) ?_ ?_
  · intro γt args; dsimp only [spinMutexGuardDerefMutBackWpSpec, spinMutexGuardDerefMutAuthSpec, spinMutexGuardDerefGenAuthSpec, spinMutexUnsyncSpec]
    iintro ⟨⟨%ha, Hpts, #Hinb, Hgd, Hwp⟩, Hpu⟩
    irevert Hwp; unfold spin_mutex_guard_deref_mut_back_itree; rw [wpWith_pure]; iintro Hwp; imod Hwp with HΦ; imodintro
    isplitr [HΦ]; { isplitl [Hpts Hgd]; { isplitr; { ipureintro; exact ha }; isplitl [Hpts]; { iexact Hpts }; isplitr; { iexact Hinb }; iexact Hgd }; iexact Hpu }; iexact HΦ
  · intro γt rv; dsimp only [spinMutexGuardDerefMutBackWpSpec, spinMutexGuardDerefMutAuthSpec, spinMutexGuardDerefGenAuthSpec, spinMutexUnsyncSpec]
    iintro ⟨⟨⟨%inner_mv, %dq_dt, %hrv, Hpts_dt, Hpi_dt, Hx, HInv, #Hinb_dt, Hback⟩, Hpu⟩, HΦ⟩
    imodintro; isplitr [Hpu]
    · iexists inner_mv, dq_dt; isplitr; { ipureintro; exact hrv }; isplitl [HΦ]; { iexact HΦ }
      isplitl [Hpts_dt]; { iexact Hpts_dt }; isplitl [Hpi_dt]; { iexact Hpi_dt }; isplitl [Hx]; { iexact Hx }; isplitl [HInv]; { iexact HInv }; isplitr; { iexact Hinb_dt }
      iintro %x_new %inner_mv_new %Ψ_back Hpts' Hpi' Hx' HInv' Hwp_b
      irevert Hwp_b; rw [wpWith_ret]; iintro Hwp_b; imod Hwp_b with HΨ
      ihave ⟨Hgd_pts, Hgd_rel⟩ := Hback $$ %x_new %inner_mv_new Hpts' Hpi' Hx' HInv'
      imodintro; iframe Hgd_pts Hgd_rel HΨ
    · iexact Hpu

theorem spinMutexGuardDerefMut_hi_back_wp_lfn_wp_of_auth (cfg : SpinMutexLayoutCfg T pc H_T) (gcfg : SpinMutexGuardLayoutCfg T cfg)
    (dtBr : SpinMutexDtPlaceBridge cfg) (Inv : H_T.HiTy → IProp GF) (γt_canon : LLBCThreadId)
    (mtxSem : SemTyInterp T GF pc) (br : SpinMutexSemBridge cfg mtxSem) (gdPt : PointeeInfo)
    {Eff : _root_.ITree.Effect.{0}} (MSpecs : MagicSpecs GF Eff) (TermPost : TerminationInfo → IProp GF)
    (func : Function) (Φ : (H_T.HiTy × (H_T.HiTy → _root_.ITree.ITree (termE ⊕ₑ Eff) (SpinMutexGuardVal H_T.HiTy))) → IProp GF)
    (q : Qp) (p_gd p_mtx : MrPlace) (a : SpinMutexId) (u : LLBCVal) (x : H_T.HiTy)
    (hfit_dt : cfg.off_dt.raw + cfg.dtSz.raw ≤ cfg.head.headSizeAndAlign.1.raw) (hq_or_zst : q = 1 ∨ cfg.dtSz.bytesNat = 0) :
    lfn_wp pc TermPost func (spinMutexGuardDerefMutAuthSpec cfg gcfg Inv γt_canon mtxSem br gdPt q p_gd p_mtx a u x) ⊢@{IProp GF}
      lfn_wp pc TermPost func (spinMutexGuardDerefMutHiBackWpSpec cfg gcfg Inv γt_canon mtxSem br gdPt MSpecs TermPost Φ q p_gd p_mtx a u x) := by
  refine lfn_wp_spinMutex_frame_fupd pc TermPost func _ _
      (fun _ => iprop(Φ (x, fun x_new => pure (SpinMutexGuardVal.setVal ⟨a.mutexId, x⟩ x_new)))) ?_ ?_
  · intro γt args; dsimp only [spinMutexGuardDerefMutHiBackWpSpec, spinMutexGuardDerefMutAuthSpec, spinMutexGuardDerefGenAuthSpec, spinMutexUnsyncSpec]
    iintro ⟨⟨%ha, Hpts, #Hinb, Hgd, Hwp⟩, Hpu⟩
    irevert Hwp; unfold spin_mutex_guard_deref_mut_back_itree; rw [wpWith_pure]; iintro Hwp; imod Hwp with HΦ; imodintro
    isplitr [HΦ]; { isplitl [Hpts Hgd]; { isplitr; { ipureintro; exact ha }; isplitl [Hpts]; { iexact Hpts }; isplitr; { iexact Hinb }; iexact Hgd }; iexact Hpu }; iexact HΦ
  · intro γt rv; dsimp only [spinMutexGuardDerefMutHiBackWpSpec, spinMutexGuardDerefMutAuthSpec, spinMutexGuardDerefGenAuthSpec, spinMutexUnsyncSpec]
    iintro ⟨⟨⟨%inner_mv, %dq_dt, %hrv, Hpts_dt, Hpi_dt, Hx, HInv, _, Hback⟩, Hpu⟩, HΦ⟩
    ihave ⟨Hgd_pts, Hgd_rel⟩ := Hback $$ %x %inner_mv Hpts_dt Hpi_dt Hx HInv
    imod (spinMutexGuardRel_acc_hiOwnPlace cfg dtBr Inv γt_canon γt q a u p_mtx x (.Tuple [.Ptr p_mtx.ptr]) hfit_dt hq_or_zst) $$ Hgd_rel with
      ⟨%v_dt, _, Hown_dt, #Hinb_dt, HInv', Hclose⟩
    imodintro; isplitr [Hpu]
    · iexists v_dt; isplitr; { ipureintro; exact hrv }; isplitl [HΦ]; { iexact HΦ }
      isplitl [Hown_dt]; { iexact Hown_dt }; isplitl [HInv']; { iexact HInv' }; isplitr; { iexact Hinb_dt }
      iintro %x_new %v_dt_new %Ψ_back Hown' HInv' Hwp_b
      irevert Hwp_b; rw [wpWith_ret]; iintro Hwp_b; imod Hwp_b with HΨ
      imod Hclose $$ %x_new %v_dt_new Hown' HInv' with Hgd_rel'
      imodintro; iframe Hgd_pts Hgd_rel' HΨ
    · iexact Hpu

/-- Unified `lfn_wp` verification of `SpinMutexGuard::{deref, deref_mut}` parameterized over `(inMut outMut : Mutability)`. -/
theorem spinMutexGuard_deref_gen_lfn_wp (hwide : Target.WidePtrWf T) (cfg : SpinMutexLayoutCfg T pc H_T) (gcfg : SpinMutexGuardLayoutCfg T cfg)
    (dtBr : SpinMutexDtPlaceBridge cfg) (Inv : H_T.HiTy → IProp GF) (γt_canon : LLBCThreadId) (mtxSem : SemTyInterp T GF pc) (br : SpinMutexSemBridge cfg mtxSem)
    (TermPost : TerminationInfo → IProp GF) (func dtGetFn : Function) (dtGetName : FnName) (gdPt dtPt outPt : PointeeInfo)
    (inMut outMut : Mutability) (ret a0 t_mtx_ref t_dt_ref t_dt_ptr uc0 : LocalName) (b0 b1 : BbName) (u1 : Option BbName)
    (b1_stmts : List Statement) (retagRet : Bool) (q : Qp) (p_gd p_mtx : MrPlace) (a : SpinMutexId) (u : LLBCVal) (x : H_T.HiTy)
    (hgd_pt_lay : gdPt.layout = .Sized (Target.ptrSize T) (Target.ptrAlign T)) (_hgd_pt_inh : gdPt.inhabited = true)
    (hdt_pt_lay : dtPt.layout = .Sized cfg.dtSz cfg.dtAl) (hdt_pt_inh : dtPt.inhabited = true)
    (hout_pt_lay : outPt.layout = .Sized cfg.dtSz cfg.dtAl) (hout_pt_inh : outPt.inhabited = true)
    (hlk_pos : cfg.lkSz.bytesNat > 0) (hgd_al : p_gd.aligned = true) (hgd_meta : p_gd.ptr.metadata = none)
    (hal_m : p_mtx.aligned = true) (hmeta_m : p_mtx.ptr.metadata = none) (hpos_m : 0 < p_mtx.ptr.thin_pointer.addr)
    (hal_addr_m : cfg.head.align.isAligned p_mtx.ptr.thin_pointer.addr = true) (hinb_m : SpecInt.inBounds p_mtx.ptr.thin_pointer.addr .Unsigned (Target.ptrSize T) = true)
    (hfit_dt : cfg.off_dt.raw + cfg.dtSz.raw ≤ cfg.head.headSizeAndAlign.1.raw)
    (hinb_off_dt : SpecInt.inBounds cfg.off_dt.bytes .Signed (Target.ptrSize T) = true)
    (hf_dt_inb : SpecInt.inBounds (p_mtx.ptr.thin_pointer.addr + cfg.off_dt.bytes) .Unsigned (Target.ptrSize T) = true)
    (hdt_al_addr : cfg.dtAl.isAligned (p_mtx.ptr.thin_pointer.addr + cfg.off_dt.bytes) = true)
    (hsz_inb_m : SpecInt.inBounds cfg.head.headSizeAndAlign.1.bytes .Signed (Target.ptrSize T) = true)
    (hsz_inb_dt : SpecInt.inBounds cfg.dtSz.bytes .Signed (Target.ptrSize T) = true)
    (hinb_z : SpecInt.inBounds Size.ZERO.bytes .Signed (Target.ptrSize T) = true)
    (hwf : func.Wf T pc.env.prog) (hargs : func.args = [a0]) (hret : func.ret = ret) (hstart : func.start = b0)
    (hdist : t_mtx_ref ≠ ret ∧ t_mtx_ref ≠ a0 ∧ t_dt_ref ≠ ret ∧ t_dt_ref ≠ a0 ∧ t_dt_ref ≠ t_mtx_ref ∧ t_dt_ptr ≠ ret ∧ t_dt_ptr ≠ a0 ∧ t_dt_ptr ≠ t_mtx_ref ∧ t_dt_ptr ≠ t_dt_ref)
    (hfret : func.locals.get ret = some (.Ptr (.Ref outMut outPt))) (hfa0 : func.locals.get a0 = some (.Ptr (.Ref inMut gdPt)))
    (hfmtx : func.locals.get t_mtx_ref = some (.Ptr (.Ref .Immutable gcfg.mtxPointee)))
    (hfdt : func.locals.get t_dt_ref = some (.Ptr (.Ref .Immutable dtPt))) (hfptr : func.locals.get t_dt_ptr = some (.Ptr (.Raw .None)))
    (hcompat_dt : checkAbiCompatibility (.Ptr (.Ref .Immutable dtPt)) (.Ptr (.Ref .Immutable dtPt)) = .ret true)
    (hcompat_raw : checkAbiCompatibility (.Ptr (.Raw .None)) (.Ptr (.Raw .None)) = .ret true)
    (hbb0 : func.blocks.get b0 = some ⟨[.Validate (.Local a0) true, .StorageLive t_mtx_ref, .StorageLive t_dt_ref, .StorageLive t_dt_ptr,
        .Assign (.Local t_mtx_ref) (.Load (.Field (.Deref (.Load (.Local a0)) gcfg.guardTy) 0)),
        .Assign (.Local t_dt_ref) (.AddrOf (.Field (.Deref (.Load (.Local t_mtx_ref)) cfg.rty.ty) 1) (.Ref .Immutable dtPt))],
      .Call (.Constant (.FnPointer dtGetName) (.Ptr .FnPtr)) func.calling_convention [.InPlace (.Local t_dt_ref)] (.Local t_dt_ptr) (some b1) u1, .Regular⟩)
    (hbb1 : func.blocks.get b1 = some ⟨b1_stmts ++
        [.Assign (.Local ret) (.AddrOf (.Deref (.Load (.Local t_dt_ptr)) H_T.semInterp.resolvedTy.ty) (.Ref outMut outPt))] ++
        (if retagRet then [.Validate (.Local ret) false] else []) ++
        [.StorageDead t_dt_ptr, .StorageDead t_dt_ref, .StorageDead t_mtx_ref], .Return, .Regular⟩)
    (hb1 : b1_stmts = [] ∨ b1_stmts = [.Validate (.Local t_dt_ptr) false])
    (dtGetPtr : ThinPointer (BasicProvenance Unit))
    (hDtPtr : pc.env.fn_ptrs.get dtGetName = some dtGetPtr) (hDtFrom : (pc.env.fnFromPtr (.Ptr (dtGetPtr.widen none))).run = .ret (.ok dtGetFn))
    (hDtWf : Function.Wf T dtGetFn pc.env.prog) (hDtLoc : dtGetFn.localsValidSize T = true) (hDtConv : func.calling_convention = dtGetFn.calling_convention)
    (hDtRet : dtGetFn.locals.get dtGetFn.ret = some (.Ptr (.Raw .None))) (hDtArgs : dtGetFn.args = [uc0]) (hDtA0 : dtGetFn.locals.get uc0 = some (.Ptr (.Ref .Immutable dtPt)))
    (hDtSpec : ⊢@{IProp GF} ∀ dq_dt : DFrac, lfn_spec pc TermPost dtGetFn
      (spinMutexUnsyncSpec
        (fun _ args => iprop(⌜args = [(.Ptr (placeOffset p_mtx cfg.off_dt).ptr, .Ptr (.Ref .Immutable dtPt))]⌝ ∗
          ptr_inbounds_alive T (placeOffset p_mtx cfg.off_dt).ptr.thin_pointer cfg.dtSz.bytes dq_dt))
        (fun _ rv => iprop(⌜rv = .Ptr (placeOffset p_mtx cfg.off_dt).ptr⌝ ∗
          ptr_inbounds_alive T (placeOffset p_mtx cfg.off_dt).ptr.thin_pointer cfg.dtSz.bytes dq_dt)))) :
    ⊢@{IProp GF} lfn_wp pc TermPost func (spinMutexGuardDerefGenAuthSpec cfg gcfg Inv γt_canon mtxSem br gdPt inMut q p_gd p_mtx a u x) := by
  have hwf_ret := (Function.wf_locals_get hwf hfret).1; have hwf_a0 := (Function.wf_locals_get hwf hfa0).1
  have hwf_mtx := (Function.wf_locals_get hwf hfmtx).1; have hwf_dt := (Function.wf_locals_get hwf hfdt).1; have hwf_ptr := (Function.wf_locals_get hwf hfptr).1
  have hmk_gd : (PtrType.Ref inMut gdPt).metaKind = .None := by simp [PtrType.metaKind, LayoutStrategy.metaKind, hgd_pt_lay]
  have hlay_a0 : (Ty.Ptr (.Ref inMut gdPt)).layout? T = some (.Sized (Target.ptrSize T) (Target.ptrAlign T)) := by unfold Ty.layout?; simp [hmk_gd]
  have hmk_m : (PtrType.Ref .Immutable gcfg.mtxPointee).metaKind = .None := by simp [PtrType.metaKind, LayoutStrategy.metaKind, gcfg.hmtx_pt_lay]
  have hlay_mtx : (Ty.Ptr (.Ref .Immutable gcfg.mtxPointee)).layout? T = some (.Sized (Target.ptrSize T) (Target.ptrAlign T)) := by unfold Ty.layout?; simp [hmk_m]
  have hmk_dt : (PtrType.Ref .Immutable dtPt).metaKind = .None := by simp [PtrType.metaKind, LayoutStrategy.metaKind, hdt_pt_lay]
  have hlay_dt : (Ty.Ptr (.Ref .Immutable dtPt)).layout? T = some (.Sized (Target.ptrSize T) (Target.ptrAlign T)) := by unfold Ty.layout?; simp [hmk_dt]
  have hmk_out : (PtrType.Ref outMut outPt).metaKind = .None := by simp [PtrType.metaKind, LayoutStrategy.metaKind, hout_pt_lay]
  have hlay_ret : (Ty.Ptr (.Ref outMut outPt)).layout? T = some (.Sized (Target.ptrSize T) (Target.ptrAlign T)) := by unfold Ty.layout?; simp [hmk_out]
  have hlay_raw : (Ty.Ptr (.Raw .None)).layout? T = some (.Sized (Target.ptrSize T) (Target.ptrAlign T)) := rfl
  have hsz_ptr : Target.validSize T (Target.ptrSize T) = true := ty_wf_layout_sized_validSize T pc.env.prog (.Ptr (.Raw .None)) _ _ hwf_ptr hlay_raw
  have hno_raw : (Ty.Ptr (.Raw .None)).hasNoSafePtrs = true := by simp [Ty.hasNoSafePtrs, PtrType.safePointee]
  let p_dt := placeOffset p_mtx cfg.off_dt
  have hpos_dt : 0 < p_dt.ptr.thin_pointer.addr := by
    simp only [p_dt, placeOffset_addr]; exact Int.lt_of_lt_of_le hpos_m (Int.le_add_of_nonneg_right (Int.natCast_nonneg _))
  have hal_dt : p_dt.aligned = true := hal_m
  have hmeta_dt : p_dt.ptr.metadata = none := rfl
  have hsz_dt_c : pc.env.computeSize dtPt.layout p_dt.ptr.metadata = .ret cfg.dtSz := by rw [hdt_pt_lay, hmeta_dt]; rfl
  have hsz_out_c : pc.env.computeSize outPt.layout p_dt.ptr.metadata = .ret cfg.dtSz := by rw [hout_pt_lay, hmeta_dt]; rfl
  refine sm_enter_1arg TermPost func ret a0 b0 (.Ptr (.Ref inMut gdPt)) (.Ptr (.Ref outMut outPt))
    (Target.ptrSize T) (Target.ptrSize T) (Target.ptrAlign T) (Target.ptrAlign T)
    (.Ptr p_gd.ptr) (spinMutexGuardDerefGenAuthSpec cfg gcfg Inv γt_canon mtxSem br gdPt inMut q p_gd p_mtx a u x)
    (fun γt => iprop(live_place_pts T pc.env p_gd (.own 1) (.Tuple [.Ptr p_mtx.ptr]) gcfg.guardTy ∗
      live_place_inbounds T p_gd (Target.ptrSize T) ∗
      spinMutexGuardRel cfg Inv γt_canon γt q a u p_mtx x (.Tuple [.Ptr p_mtx.ptr]) ∗ NaPool γt (↑unsyncN)))
    hargs hret hstart hfret hfa0 hlay_a0 hlay_ret (fun γt args => by
      dsimp only [spinMutexGuardDerefGenAuthSpec, spinMutexUnsyncSpec]
      iintro ⟨⟨%ha, Hp, #Hi, Hg⟩, Hpu⟩; isplitr; { ipureintro; exact ha }; iframe Hp Hi Hg Hpu) ?_
  intro γt γf F tid callers caller_fr nb ub caller_ret_ptr up fr_locals ret_ptr p0 id_ret id0 hprov_ret hprov0 hsorted hperm0
  iintro ⟨⟨Hgd_pts, #Hinb_gd, Hgd, Hpu⟩, Htok_ret, Hun_ret, Htok0, Hp0, HdstU, Hcont⟩
  icases live_place_pts_extract_val_valid pc.env { ptr := p0.widen none, aligned := true } (.own 1) (.Ptr p_gd.ptr) (.Ptr (.Ref inMut gdPt)) $$ Hp0 with ⟨Hp0, #Hv_gd⟩
  have h_gd_inb : val_valid T pc.env (.Ptr p_gd.ptr) (.Ptr (.Ref inMut gdPt)) ⊢@{IProp GF}
      ⌜SpecInt.inBounds (p_gd.ptr.thin_pointer.addr + Size.ZERO.bytes) .Unsigned (Target.ptrSize T) = true⌝ := by
    unfold val_valid ptr_valid; iintro ⟨%hi, _⟩; ipureintro; simpa [Size.ZERO, Size.bytes] using hi
  icases h_gd_inb $$ Hv_gd with %hg_inb
  let κ := InstCtx.empty (T := T) (GF := GF) (pc := pc) (sem := SemCtx.empty)
  let fr0 : StackFrame (BasicMem T) := ⟨func, fr_locals, .BackToCaller (some nb) ub caller_ret_ptr, b0, 0, ()⟩
  let D_gd : IProp GF := iprop(live_place_pts T pc.env p_gd (.own 1) (.Tuple [.Ptr p_mtx.ptr]) gcfg.guardTy ∗ live_place_inbounds T p_gd (Target.ptrSize T))
  have hd_gd : D_gd ⊢ WPi (embedLangStep tid (pc.env.checkValueDerefLang (.Ptr p_gd.ptr) (.Ptr (.Ref inMut gdPt))).run) @>
      langH T (threadWP pc.env TermPost) NoErrPost; ⊤ {{ fun () => D_gd }} := by
    refine iwp_checkValueDerefLang_ptr_inbounds_vs (threadWP pc.env TermPost) NoErrPost tid (Ms := ⊤) (E := ⊤) pc.env p_gd.ptr (.Ref inMut gdPt) gdPt (Target.ptrSize T) _ _ rfl (by rw [hgd_pt_lay, hgd_meta]; rfl) ?_
    iintro HD; icases sm_guard_ptr_inbounds_vs cfg gcfg p_gd p_mtx $$ HD with ⟨%dq, Hpi, Hbk⟩
    imodintro; iexists dq; isplitl [Hpi]; { iexact Hpi }; iintro Hpi'; imodintro; iapply Hbk $$ Hpi'
  -- 1. Validate a0, StorageLive t_mtx_ref, t_dt_ref, t_dt_ptr
  iapply (sm_lcfg_validate hwide κ γt γf TermPost tid _ (callers ++ [caller_fr]) fr0 up _ a0 true (.Ptr (.Ref inMut gdPt)) p0 (.Ptr p_gd.ptr) D_gd
    hbb0 rfl rfl hfa0 (specMap_get_of_perm_sorted hsorted hperm0 (by simp)) hwf_a0 hd_gd)
  inext; isplitl [Hp0]; { iexact Hp0 }; isplitl [Hgd_pts]; { dsimp only [D_gd]; isplitl [Hgd_pts]; { iexact Hgd_pts }; iexact Hinb_gd }
  iintro Hp0 ⟨Hgd_pts, _⟩; rw [show fr0.next_stmt + 1 = 1 from rfl]
  have hnone1 : fr0.locals.get t_mtx_ref = none := specMap_get_none_of_perm_not_mem hsorted hperm0 (fun _ hm => by simp [hdist.1, hdist.2.1] at hm)
  iapply (sm_lcfg_storageLive κ γt γf TermPost tid _ (callers ++ [caller_fr]) { fr0 with next_stmt := 1 } up _ t_mtx_ref (.Ptr (.Ref .Immutable gcfg.mtxPointee)) (Target.ptrSize T) (Target.ptrAlign T) hbb0 rfl rfl hfmtx hlay_mtx hnone1 hsz_ptr hsorted)
  inext; iintro %id_mr %addr_mr %⟨_, _, _, hsorted1, hperm1⟩ Htok_mr Hun_mr; rw [show ({ fr0 with next_stmt := 1 } : StackFrame (BasicMem T)).next_stmt + 1 = 2 from rfl]
  let p_mr : ThinPointer (BasicProvenance Unit) := { addr := addr_mr, provenance := some (id_mr, ()) }
  have hpr_mr : p_mr.provenance = some (id_mr, ()) := rfl
  have hperm1' : (fr0.locals.insertOnly t_mtx_ref p_mr).entries.Perm [(t_mtx_ref, p_mr), (ret, ret_ptr), (a0, p0)] := hperm1.trans (List.Perm.cons _ hperm0)
  have hnone2 : (fr0.locals.insertOnly t_mtx_ref p_mr).get t_dt_ref = none := specMap_get_none_of_perm_not_mem hsorted1 hperm1' (fun _ hm => by simp [hdist.2.2.1, hdist.2.2.2.1, hdist.2.2.2.2.1] at hm)
  iapply (sm_lcfg_storageLive κ γt γf TermPost tid _ (callers ++ [caller_fr]) { fr0 with locals := fr0.locals.insertOnly t_mtx_ref p_mr, next_stmt := 2 } up _ t_dt_ref (.Ptr (.Ref .Immutable dtPt)) (Target.ptrSize T) (Target.ptrAlign T) hbb0 rfl rfl hfdt hlay_dt hnone2 hsz_ptr hsorted1)
  inext; iintro %id_dtr %addr_dtr %⟨_, _, _, hsorted2, hperm2⟩ Htok_dtr Hun_dtr; rw [show ({ fr0 with locals := fr0.locals.insertOnly t_mtx_ref p_mr, next_stmt := 2 } : StackFrame (BasicMem T)).next_stmt + 1 = 3 from rfl]
  let p_dtr : ThinPointer (BasicProvenance Unit) := { addr := addr_dtr, provenance := some (id_dtr, ()) }
  have hpr_dtr : p_dtr.provenance = some (id_dtr, ()) := rfl
  have hperm2' : ((fr0.locals.insertOnly t_mtx_ref p_mr).insertOnly t_dt_ref p_dtr).entries.Perm [(t_dt_ref, p_dtr), (t_mtx_ref, p_mr), (ret, ret_ptr), (a0, p0)] := hperm2.trans (List.Perm.cons _ hperm1')
  have hnone3 : ((fr0.locals.insertOnly t_mtx_ref p_mr).insertOnly t_dt_ref p_dtr).get t_dt_ptr = none := specMap_get_none_of_perm_not_mem hsorted2 hperm2' (fun _ hm => by simp [hdist.2.2.2.2.2.1, hdist.2.2.2.2.2.2.1, hdist.2.2.2.2.2.2.2.1, hdist.2.2.2.2.2.2.2.2] at hm)
  iapply (sm_lcfg_storageLive κ γt γf TermPost tid _ (callers ++ [caller_fr]) { fr0 with locals := (fr0.locals.insertOnly t_mtx_ref p_mr).insertOnly t_dt_ref p_dtr, next_stmt := 3 } up _ t_dt_ptr (.Ptr (.Raw .None)) (Target.ptrSize T) (Target.ptrAlign T) hbb0 rfl rfl hfptr hlay_raw hnone3 hsz_ptr hsorted2)
  inext; iintro %id_dtp %addr_dtp %⟨_, _, _, hsorted3, hperm3⟩ Htok_dtp Hun_dtp; rw [show ({ fr0 with locals := (fr0.locals.insertOnly t_mtx_ref p_mr).insertOnly t_dt_ref p_dtr, next_stmt := 3 } : StackFrame (BasicMem T)).next_stmt + 1 = 4 from rfl]
  let p_dtp : ThinPointer (BasicProvenance Unit) := { addr := addr_dtp, provenance := some (id_dtp, ()) }
  have hpr_dtp : p_dtp.provenance = some (id_dtp, ()) := rfl
  let locs3 := ((fr0.locals.insertOnly t_mtx_ref p_mr).insertOnly t_dt_ref p_dtr).insertOnly t_dt_ptr p_dtp
  have hperm3' : locs3.entries.Perm [(t_dt_ptr, p_dtp), (t_dt_ref, p_dtr), (t_mtx_ref, p_mr), (ret, ret_ptr), (a0, p0)] := hperm3.trans (List.Perm.cons _ hperm2')
  -- 2. t_mtx_ref := (*a0).lock
  let fr4 : StackFrame (BasicMem T) := { fr0 with locals := locs3, next_stmt := 4 }
  let D_lock : IProp GF := iprop(live_place_inbounds T p_gd (Target.ptrSize T) ∗ spinMutexGuardRel cfg Inv γt_canon γt q a u p_mtx x (.Tuple [.Ptr p_mtx.ptr]))
  have hd_mtx_rel : D_lock ⊢@{IProp GF}
      WPi (embedLangStep tid (pc.env.checkValueDerefLang (.Ptr p_mtx.ptr) (.Ptr (.Ref .Immutable gcfg.mtxPointee))).run) @> langH T (threadWP pc.env TermPost) NoErrPost; ⊤ {{ fun () => D_lock }} := by
    iintro ⟨#Hinb_g, Hgd'⟩; ihave Hw := sm_hd_guard_rel_mtx cfg gcfg Inv γt_canon γt q a u p_mtx x hlk_pos hmeta_m TermPost tid $$ Hgd'
    iapply wpi_wand $$ Hw; iintro %_ Hgd''; dsimp only [D_lock]; isplitr; { iexact Hinb_g }; iexact Hgd''
  have hd_der : iprop(live_place_pts T pc.env { ptr := p0.widen none, aligned := true } (.own 1) (.Ptr p_gd.ptr) (.Ptr (.Ref inMut gdPt)) ∗
      live_place_pts T pc.env p_gd (.own 1) (.Tuple [.Ptr p_mtx.ptr]) gcfg.guardTy ∗ D_lock) ⊢@{IProp GF}
      WPi (embedLangStep tid (({ stack := (callers ++ [caller_fr]) ++ [fr4], state := .Enabled, unwind_payloads := up } : Thread (BasicMem T)).evalPlaceLang pc.env (.Deref (.Load (.Local a0)) gcfg.guardTy)).run) @>
        langH T (threadWP pc.env TermPost) NoErrPost; ⊤
        {{ fun ((pt, ty), th1) => iprop(⌜pt = p_gd ∧ ty = gcfg.guardTy ∧ th1 = { stack := (callers ++ [caller_fr]) ++ [fr4], state := .Enabled, unwind_payloads := up }⌝ ∗
          live_place_pts T pc.env { ptr := p0.widen none, aligned := true } (.own 1) (.Ptr p_gd.ptr) (.Ptr (.Ref inMut gdPt)) ∗
          live_place_pts T pc.env p_gd (.own 1) (.Tuple [.Ptr p_mtx.ptr]) gcfg.guardTy ∗ D_lock) }} := by
    iintro ⟨Hp0', Hgd_pts', ⟨#Hinb_g, Hgd'⟩⟩
    ihave Hw := sm_guard_evalPlace_deref cfg gcfg TermPost tid (callers ++ [caller_fr]) fr4 up a0 inMut gdPt p0 p_gd p_mtx
      (spinMutexGuardRel cfg Inv γt_canon γt q a u p_mtx x (.Tuple [.Ptr p_mtx.ptr])) hfa0 (specMap_get_of_perm_sorted hsorted3 hperm3' (by simp)) hwf_a0 hgd_pt_lay hgd_meta hgd_al $$ [Hp0' Hgd_pts' Hgd']
    · isplitl [Hp0']; { iexact Hp0' }; isplitl [Hgd_pts']; { iexact Hgd_pts' }; isplitr; { iexact Hinb_g }; iexact Hgd'
    iapply wpi_wand $$ Hw; iintro %r ⟨%hr, Hp0'', Hgd_pts'', #Hinb_g', Hgd''⟩; isplitr; { ipureintro; exact hr }; iframe Hp0'' Hgd_pts''; dsimp only [D_lock]; isplitr; { iexact Hinb_g' }; iexact Hgd''
  iapply (sm_lcfg_assign_load_guard_lock_uninit hwide κ γt γf TermPost tid _ (callers ++ [caller_fr]) fr4 up _ cfg gcfg t_mtx_ref a0 (.Ref inMut gdPt) p_mr p0 p_gd p_mtx D_lock
    hbb0 rfl rfl hfmtx (specMap_get_of_perm_sorted hsorted3 hperm3' (by simp)) hfa0 (specMap_get_of_perm_sorted hsorted3 hperm3' (by simp))
    hwf_mtx hwf_a0 hgd_meta hgd_al hmeta_m hinb_z hg_inb hd_mtx_rel hd_der)
  inext; isplitl [Hun_mr]; { iexact Hun_mr }; isplitl [Hp0]; { iexact Hp0 }; isplitl [Hgd_pts]; { iexact Hgd_pts }
  isplitl [Hgd]; { dsimp only [D_lock]; isplitr; { iexact Hinb_gd }; iexact Hgd }
  iintro Hpt_mr Hp0 Hgd_pts ⟨_, Hgd⟩; rw [show fr4.next_stmt + 1 = 5 from rfl]
  -- 3. t_dt_ref := &(*t_mtx_ref).data
  iapply (sm_lcfg_assign_addrOf_field_deref_ref_local_uninit hwide κ γt γf TermPost tid _ (callers ++ [caller_fr]) { fr4 with next_stmt := 5 } up _ t_dt_ref t_mtx_ref .Immutable gcfg.mtxPointee cfg.rty.ty
    [(cfg.off_lk, cfg.lkTy), (cfg.off_dt, cfg.dtTy)] cfg.head 1 cfg.off_dt cfg.dtTy (.Ref .Immutable dtPt) cfg.head.headSizeAndAlign.1 cfg.dtSz cfg.head.align cfg.dtAl p_dtr p_mr p_mtx
    (spinMutexGuardRel cfg Inv γt_canon γt q a u p_mtx x (.Tuple [.Ptr p_mtx.ptr]))
    hbb0 rfl rfl hfdt (specMap_get_of_perm_sorted hsorted3 hperm3' (by simp)) hfmtx (specMap_get_of_perm_sorted hsorted3 hperm3' (by simp)) hwf_dt hwf_mtx
    cfg.hrty_ty cfg.tuple_layout? gcfg.hmtx_pt_lay gcfg.hmtx_pt_inh (by omega) (by simp [SpecList.len]) rfl cfg.hdt_lay hfit_dt hinb_off_dt
    hal_m hmeta_m hpos_m hal_addr_m hinb_m hf_dt_inb hsz_inb_m (spinMutexGuardRel_ptr_inbounds_vs cfg Inv γt_canon γt q a u p_mtx x (.Tuple [.Ptr p_mtx.ptr]) hlk_pos)
    (Or.inr ⟨.Immutable, dtPt, rfl, hdt_pt_lay, hdt_pt_inh, hdt_al_addr, hsz_inb_dt⟩))
  inext; isplitl [Hun_dtr]; { iexact Hun_dtr }; isplitl [Hpt_mr]; { iexact Hpt_mr }; isplitl [Hgd]; { iexact Hgd }
  iintro Hpt_dtr Hpt_mr Hgd; rw [show ({ fr4 with next_stmt := 5 } : StackFrame (BasicMem T)).next_stmt + 1 = 6 from rfl]
  -- 4. Open `spinMutexGuardRel` into `place_pts p_dt ∗ ptr_inbounds_alive p_dt ∗ hiOwnVal ∗ Inv ∗ Hback`
  icases spinMutexGuardRel_dt_inbounds cfg Inv γt_canon γt q a u p_mtx x (.Tuple [.Ptr p_mtx.ptr]) hfit_dt $$ Hgd with ⟨#Hinb_dt, Hgd⟩
  icases spinMutexGuardRel_acc_data cfg dtBr Inv γt_canon γt q a u p_mtx x (.Tuple [.Ptr p_mtx.ptr]) hfit_dt $$ Hgd with
    ⟨%inner_mv, %dq_dt, _, Hpts_dt, Hpi_dt, Hx, HInv, Hgd_back⟩
  -- 5. Call dtGetFn [t_dt_ref] -> t_dt_ptr (framing only `Hpi_dt` through `Call`)
  let D_pi : IProp GF := ptr_inbounds_alive T p_dt.ptr.thin_pointer cfg.dtSz.bytes dq_dt
  have hd_dt : D_pi ⊢ WPi (embedLangStep tid (pc.env.checkValueDerefLang (.Ptr p_dt.ptr) (.Ptr (.Ref .Immutable dtPt))).run) @> langH T (threadWP pc.env TermPost) NoErrPost; ⊤ {{ fun () => D_pi }} := by
    refine iwp_checkValueDerefLang_ptr_inbounds_vs (threadWP pc.env TermPost) NoErrPost tid (Ms := ⊤) (E := ⊤) pc.env p_dt.ptr (.Ref .Immutable dtPt) dtPt cfg.dtSz _ _ rfl hsz_dt_c ?_
    iintro Hpi; imodintro; iexists dq_dt; isplitl [Hpi]; { iexact Hpi }; iintro Hpi'; imodintro; iexact Hpi'
  have hd_out : D_pi ⊢ WPi (embedLangStep tid (pc.env.checkValueDerefLang (.Ptr p_dt.ptr) (.Ptr (.Ref outMut outPt))).run) @> langH T (threadWP pc.env TermPost) NoErrPost; ⊤ {{ fun () => D_pi }} := by
    refine iwp_checkValueDerefLang_ptr_inbounds_vs (threadWP pc.env TermPost) NoErrPost tid (Ms := ⊤) (E := ⊤) pc.env p_dt.ptr (.Ref outMut outPt) outPt cfg.dtSz _ _ rfl hsz_out_c ?_
    iintro Hpi; imodintro; iexists dq_dt; isplitl [Hpi]; { iexact Hpi }; iintro Hpi'; imodintro; iexact Hpi'
  iapply (sm_lcfg_call_1arg_live hwide κ γt γf TermPost tid _ (callers ++ [caller_fr]) { fr4 with next_stmt := 6 } up _ dtGetName dtGetFn dtGetPtr t_dt_ref t_dt_ptr uc0
    (.Ptr (.Ref .Immutable dtPt)) (.Ptr (.Ref .Immutable dtPt)) (.Ptr (.Raw .None)) (.Ptr (.Raw .None)) p_dtr p_dtp (.Ptr p_dt.ptr) b1 u1
    (spinMutexUnsyncSpec
      (fun _ args => iprop(⌜args = [(.Ptr p_dt.ptr, .Ptr (.Ref .Immutable dtPt))]⌝ ∗ D_pi))
      (fun _ rv => iprop(⌜rv = .Ptr p_dt.ptr⌝ ∗ D_pi)))
    D_pi (NaPool γt (↑unsyncN)) iprop(emp)
    hbb0 rfl rfl hfdt (specMap_get_of_perm_sorted hsorted3 hperm3' (by simp)) hwf_dt hfptr (specMap_get_of_perm_sorted hsorted3 hperm3' (by simp))
    hDtPtr hDtFrom hDtWf hDtLoc hDtConv hDtRet hcompat_raw hDtArgs hDtA0 hcompat_dt hd_dt
    (by iintro ⟨Hpi, Hp⟩; dsimp only [spinMutexUnsyncSpec]; isplitl [Hpi Hp]; { isplitl [Hpi]; { isplitr; { ipureintro; rfl }; iexact Hpi }; iexact Hp }; itrivial))
  inext; isplitl [Hun_dtp]; { iexact Hun_dtp }; isplitl [Hpt_dtr]; { iexact Hpt_dtr }; isplitl [Hpi_dt]; { iexact Hpi_dt }
  isplitr; { iapply hDtSpec $$ %dq_dt }; isplitl [Hpu]; { iexact Hpu }
  iintro %rv_dtp Hpost_dtp Hun_dtr _ Hpt_dtp; irevert Hpost_dtp; dsimp only [spinMutexUnsyncSpec]; iintro ⟨⟨%hrv_dtp, Hpi_dt⟩, Hpu⟩; subst rv_dtp
  -- 6. b1: opt validate t_dt_ptr, ret := &*(t_dt_ptr), opt validate ret, StorageDead*, Return
  let frB1 := ({ fr4 with next_stmt := 6 } : StackFrame (BasicMem T)).jumpToBlock b1
  have hb1_eq : b1_stmts = if (b1_stmts != []) then [.Validate (.Local t_dt_ptr) false] else [] := by rcases hb1 with rfl | rfl <;> rfl
  have hd_raw : (iprop(emp) : IProp GF) ⊢ WPi (embedLangStep tid (pc.env.checkValueDerefLang (.Ptr p_dt.ptr) (.Ptr (.Raw .None))).run) @> langH T (threadWP pc.env TermPost) NoErrPost; ⊤ {{ fun () => emp }} := by
    iintro _; iapply (iwp_checkValueDerefLang_of_noSafePtrs (threadWP pc.env TermPost) NoErrPost tid (Ms := ⊤) pc.env (.Ptr p_dt.ptr) (.Ptr (.Raw .None)) hno_raw)
    unfold val_valid ptr_valid PtrType.safePointee; isplitr; { ipureintro; simpa [p_dt, placeOffset, ThinPointer.widen] using hf_dt_inb }
    isplitr; { ipureintro; simp [PtrType.metaKind, p_dt, placeOffset, ThinPointer.widen] }; itrivial
  iapply (sm_lcfg_opt_validate hwide κ γt γf TermPost tid _ (callers ++ [caller_fr]) frB1 up (b1_stmts != []) []
      ([.Assign (.Local ret) (.AddrOf (.Deref (.Load (.Local t_dt_ptr)) H_T.semInterp.resolvedTy.ty) (.Ref outMut outPt))] ++ (if retagRet then [.Validate (.Local ret) false] else []) ++ [.StorageDead t_dt_ptr, .StorageDead t_dt_ref, .StorageDead t_mtx_ref])
      .Return .Regular t_dt_ptr (.Ptr (.Raw .None)) p_dtp (.Ptr p_dt.ptr) iprop(emp)
      (by have h := hbb1; rw [hb1_eq] at h; simpa [frB1, StackFrame.jumpToBlock, List.append_assoc] using h) rfl hfptr (specMap_get_of_perm_sorted hsorted3 hperm3' (by simp)) hwf_ptr hd_raw)
  isplitl [Hpt_dtp]; { iexact Hpt_dtp }; isplitr; { itrivial }; iintro Hpt_dtp _
  let frAss : StackFrame (BasicMem T) := { frB1 with next_stmt := ([] : List Statement).length + if (b1_stmts != []) then 1 else 0 }
  iapply (sm_lcfg_assign_addrOf_deref_raw_to_ref_local_uninit hwide κ γt γf TermPost tid _ (callers ++ [caller_fr]) frAss up _ ret t_dt_ptr H_T.semInterp.resolvedTy.ty outMut outPt
    cfg.dtSz cfg.dtAl ret_ptr p_dtp p_dt D_pi
    hbb1 (by cases retagRet <;> rcases hb1 with rfl | rfl <;> rfl) (by rcases hb1 with rfl | rfl <;> rfl)
    hfret (specMap_get_of_perm_sorted hsorted3 hperm3' (by simp)) hfptr (specMap_get_of_perm_sorted hsorted3 hperm3' (by simp)) hwf_ret hwf_ptr
    cfg.hT_lay hout_pt_lay hout_pt_inh hsz_inb_dt hmeta_dt hal_dt hpos_dt hdt_al_addr hf_dt_inb
    (by iintro Hpi; iexists dq_dt; isplitl [Hpi]; { iexact Hpi }; iintro Hpi'; iexact Hpi'))
  inext; isplitl [Hun_ret]; { iexact Hun_ret }; isplitl [Hpt_dtp]; { iexact Hpt_dtp }; isplitl [Hpi_dt]; { iexact Hpi_dt }
  iintro Hpret Hpt_dtp Hpi_dt
  let preRet : SpecList Statement := b1_stmts ++ [.Assign (.Local ret) (.AddrOf (.Deref (.Load (.Local t_dt_ptr)) H_T.semInterp.resolvedTy.ty) (.Ref outMut outPt))]
  rw [show frAss.next_stmt + 1 = preRet.length from by rcases hb1 with rfl | rfl <;> rfl]
  iapply (sm_lcfg_opt_validate hwide κ γt γf TermPost tid _ (callers ++ [caller_fr]) { frAss with next_stmt := preRet.length } up retagRet preRet [.StorageDead t_dt_ptr, .StorageDead t_dt_ref, .StorageDead t_mtx_ref] .Return .Regular
    ret (.Ptr (.Ref outMut outPt)) ret_ptr (.Ptr p_dt.ptr) D_pi
    (by rcases hb1 with rfl | rfl <;> simpa [frAss, frB1, StackFrame.jumpToBlock, preRet, List.append_assoc] using hbb1) rfl hfret (specMap_get_of_perm_sorted hsorted3 hperm3' (by simp)) hwf_ret hd_out)
  isplitl [Hpret]; { iexact Hpret }; isplitl [Hpi_dt]; { iexact Hpi_dt }; iintro Hpret Hpi_dt
  let frD1 : StackFrame (BasicMem T) := { frAss with next_stmt := preRet.length + if retagRet then 1 else 0 }
  iapply (sm_lcfg_storageDead κ γt γf TermPost tid _ (callers ++ [caller_fr]) frD1 up _ t_dt_ptr (.Ptr (.Raw .None)) (Target.ptrSize T) (Target.ptrAlign T) p_dtp id_dtp (.Ptr p_dt.ptr)
    hbb1 (by rcases hb1 with rfl | rfl <;> cases retagRet <;> simp [frD1, preRet, SpecList.len]) (by rcases hb1 with rfl | rfl <;> cases retagRet <;> rfl) hfptr hlay_raw hsorted3 (specMap_get_of_perm_sorted hsorted3 hperm3' (by simp)) hpr_dtp)
  inext; isplitl [Htok_dtp]; { iexact Htok_dtp }; isplitl [Hpt_dtp]; { iexact Hpt_dtp }; iintro %locs4 %⟨hsorted4, hperm4_raw⟩
  have hperm4 : locs4.entries.Perm [(t_dt_ref, p_dtr), (t_mtx_ref, p_mr), (ret, ret_ptr), (a0, p0)] := (hperm4_raw.symm.trans hperm3').cons_inv
  let frD2 : StackFrame (BasicMem T) := { frD1 with locals := locs4, next_stmt := frD1.next_stmt + 1 }
  iapply (sm_lcfg_storageDead_uninit κ γt γf TermPost tid _ (callers ++ [caller_fr]) frD2 up _ t_dt_ref (.Ptr (.Ref .Immutable dtPt)) (Target.ptrSize T) (Target.ptrAlign T) p_dtr id_dtr
    hbb1 (by rcases hb1 with rfl | rfl <;> cases retagRet <;> simp [frD2, frD1, preRet, SpecList.len]) (by rcases hb1 with rfl | rfl <;> cases retagRet <;> rfl) hfdt hlay_dt hsorted4 (specMap_get_of_perm_sorted hsorted4 hperm4 (by simp)) hpr_dtr)
  inext; isplitl [Htok_dtr]; { iexact Htok_dtr }; isplitl [Hun_dtr]; { iexact Hun_dtr }; iintro %locs5 %⟨hsorted5, hperm5_raw⟩
  have hperm5 : locs5.entries.Perm [(t_mtx_ref, p_mr), (ret, ret_ptr), (a0, p0)] := (hperm5_raw.symm.trans hperm4).cons_inv
  let frD3 : StackFrame (BasicMem T) := { frD2 with locals := locs5, next_stmt := frD2.next_stmt + 1 }
  iapply (sm_lcfg_storageDead κ γt γf TermPost tid _ (callers ++ [caller_fr]) frD3 up _ t_mtx_ref (.Ptr (.Ref .Immutable gcfg.mtxPointee)) (Target.ptrSize T) (Target.ptrAlign T) p_mr id_mr (.Ptr p_mtx.ptr)
    hbb1 (by rcases hb1 with rfl | rfl <;> cases retagRet <;> simp [frD3, frD2, frD1, preRet, SpecList.len]) (by rcases hb1 with rfl | rfl <;> cases retagRet <;> rfl) hfmtx hlay_mtx hsorted5 (specMap_get_of_perm_sorted hsorted5 hperm5 (by simp)) hpr_mr)
  inext; isplitl [Htok_mr]; { iexact Htok_mr }; isplitl [Hpt_mr]; { iexact Hpt_mr }; iintro %locs6 %⟨hsorted6, hperm6_raw⟩
  have hperm6 : locs6.entries.Perm [(ret, ret_ptr), (a0, p0)] := (hperm6_raw.symm.trans hperm5).cons_inv
  let frEnd : StackFrame (BasicMem T) := { frD3 with locals := locs6, next_stmt := frD3.next_stmt + 1 }
  have hfn_end : frEnd.func = func := rfl
  have hperm_end : List.Perm frEnd.locals.entries ((frEnd.func.ret, ret_ptr) :: [(a0, p0)]) := by rw [hfn_end, hret]; exact hperm6
  let D_ret : IProp GF := iprop(D_pi ∗ place_pts T pc.env p_dt (.own 1) inner_mv H_T.semInterp.resolvedTy.ty ∗ H_T.hiOwnVal γt x inner_mv ∗ Inv x ∗
    live_place_pts T pc.env p_gd (.own 1) (.Tuple [.Ptr p_mtx.ptr]) gcfg.guardTy ∗
    (∀ x' inner_mv', place_pts T pc.env p_dt (.own 1) inner_mv' H_T.semInterp.resolvedTy.ty -∗ ptr_inbounds_alive T p_dt.ptr.thin_pointer cfg.dtSz.bytes dq_dt -∗
      H_T.hiOwnVal γt x' inner_mv' -∗ Inv x' -∗ spinMutexGuardRel cfg Inv γt_canon γt q a u p_mtx x' (.Tuple [.Ptr p_mtx.ptr])))
  have hd_ret : D_ret ⊢ WPi (embedLangStep tid (pc.env.checkValueDerefLang (.Ptr p_dt.ptr) (.Ptr (.Ref outMut outPt))).run) @> langH T (threadWP pc.env TermPost) NoErrPost; ⊤ {{ fun () => D_ret }} := by
    iintro ⟨Hpi, Hrest⟩; ihave Hw := hd_out $$ Hpi; iapply wpi_wand $$ Hw; iintro %_ Hpi'; dsimp only [D_ret]; iframe Hpi' Hrest
  iapply (sm_return_live hwide κ γt γf TermPost tid _ caller_fr frEnd callers up _ nb ub caller_ret_ptr ret_ptr (.Ptr (.Ref outMut outPt)) (.Ptr p_dt.ptr)
    id_ret (Target.ptrSize T) (Target.ptrAlign T) [(a0, p0)] D_ret hbb1
    (by rcases hb1 with rfl | rfl <;> cases retagRet <;> simp [frEnd, frD3, frD2, frD1, preRet, SpecList.len]) rfl rfl (by rw [hfn_end, hret]; exact hfret) hsorted6 hperm_end hprov_ret hlay_ret hwf_ret hd_ret)
  isplitl [Hpi_dt Hpts_dt Hx HInv Hgd_pts Hgd_back]; { dsimp only [D_ret]; iframe Hpi_dt Hpts_dt Hx HInv Hgd_pts Hgd_back }
  isplitl [Htok_ret]; { iexact Htok_ret }; isplitl [Hpret]; { iexact Hpret }
  isplitl [Htok0 Hp0]; { dsimp only [listSep]; isplitl [Htok0 Hp0]; { rw [hfn_end]; iapply (live_local_slot_res_of_pts pc.env func a0 p0 id0 (Target.ptrSize T) (Target.ptrAlign T) (.Ptr p_gd.ptr) (.Ptr (.Ref inMut gdPt)) hfa0 hlay_a0 hprov0); iframe Htok0 Hp0 }; itrivial }
  isplitl [HdstU]; { iexact HdstU }; iintro ⟨Hpi_dt, Hpts_dt, Hx, HInv, Hgd_pts, Hgd_back⟩ Hpo_f Hc_pts
  iapply Hcont $$ [] [Hpi_dt Hpts_dt Hx HInv Hgd_pts Hgd_back Hpu] Hpo_f Hc_pts
  · ipureintro; exact Thread.jumpToBlock_append_singleton callers caller_fr .Enabled up nb
  · dsimp only [spinMutexGuardDerefGenAuthSpec, spinMutexUnsyncSpec]; isplitr [Hpu]
    · iexists inner_mv, dq_dt; isplitr; { ipureintro; rfl }
      isplitl [Hpts_dt]; { iexact Hpts_dt }; isplitl [Hpi_dt]; { iexact Hpi_dt }; isplitl [Hx]; { iexact Hx }
      isplitl [HInv]; { iexact HInv }; isplitr; { iexact Hinb_dt }
      iintro %x' %inner_mv' Hpts' Hpi' Hx' HInv'; ihave Hgd' := Hgd_back $$ %x' %inner_mv' Hpts' Hpi' Hx' HInv'; iframe Hgd_pts Hgd'
    · iexact Hpu

theorem spinMutexGuardDeref_auth_lfn_wp (hwide : Target.WidePtrWf T) (cfg : SpinMutexLayoutCfg T pc H_T) (gcfg : SpinMutexGuardLayoutCfg T cfg)
    (dtBr : SpinMutexDtPlaceBridge cfg) (Inv : H_T.HiTy → IProp GF) (γt_canon : LLBCThreadId) (mtxSem : SemTyInterp T GF pc) (br : SpinMutexSemBridge cfg mtxSem)
    (TermPost : TerminationInfo → IProp GF) (func dtGetFn : Function) (dtGetName : FnName) (gdPt dtPt outPt : PointeeInfo)
    (ret a0 t_mtx_ref t_dt_ref t_dt_ptr uc0 : LocalName) (b0 b1 : BbName) (u1 : Option BbName)
    (b1_stmts : List Statement) (retagRet : Bool) (q : Qp) (p_gd p_mtx : MrPlace) (a : SpinMutexId) (u : LLBCVal) (x : H_T.HiTy)
    (hgd_pt_lay : gdPt.layout = .Sized (Target.ptrSize T) (Target.ptrAlign T)) (hgd_pt_inh : gdPt.inhabited = true)
    (hdt_pt_lay : dtPt.layout = .Sized cfg.dtSz cfg.dtAl) (hdt_pt_inh : dtPt.inhabited = true)
    (hout_pt_lay : outPt.layout = .Sized cfg.dtSz cfg.dtAl) (hout_pt_inh : outPt.inhabited = true)
    (hlk_pos : cfg.lkSz.bytesNat > 0) (hgd_al : p_gd.aligned = true) (hgd_meta : p_gd.ptr.metadata = none)
    (hal_m : p_mtx.aligned = true) (hmeta_m : p_mtx.ptr.metadata = none) (hpos_m : 0 < p_mtx.ptr.thin_pointer.addr)
    (hal_addr_m : cfg.head.align.isAligned p_mtx.ptr.thin_pointer.addr = true) (hinb_m : SpecInt.inBounds p_mtx.ptr.thin_pointer.addr .Unsigned (Target.ptrSize T) = true)
    (hfit_dt : cfg.off_dt.raw + cfg.dtSz.raw ≤ cfg.head.headSizeAndAlign.1.raw)
    (hinb_off_dt : SpecInt.inBounds cfg.off_dt.bytes .Signed (Target.ptrSize T) = true)
    (hf_dt_inb : SpecInt.inBounds (p_mtx.ptr.thin_pointer.addr + cfg.off_dt.bytes) .Unsigned (Target.ptrSize T) = true)
    (hdt_al_addr : cfg.dtAl.isAligned (p_mtx.ptr.thin_pointer.addr + cfg.off_dt.bytes) = true)
    (hsz_inb_m : SpecInt.inBounds cfg.head.headSizeAndAlign.1.bytes .Signed (Target.ptrSize T) = true)
    (hsz_inb_dt : SpecInt.inBounds cfg.dtSz.bytes .Signed (Target.ptrSize T) = true)
    (hinb_z : SpecInt.inBounds Size.ZERO.bytes .Signed (Target.ptrSize T) = true)
    (hwf : func.Wf T pc.env.prog) (hargs : func.args = [a0]) (hret : func.ret = ret) (hstart : func.start = b0)
    (hdist : t_mtx_ref ≠ ret ∧ t_mtx_ref ≠ a0 ∧ t_dt_ref ≠ ret ∧ t_dt_ref ≠ a0 ∧ t_dt_ref ≠ t_mtx_ref ∧ t_dt_ptr ≠ ret ∧ t_dt_ptr ≠ a0 ∧ t_dt_ptr ≠ t_mtx_ref ∧ t_dt_ptr ≠ t_dt_ref)
    (hfret : func.locals.get ret = some (.Ptr (.Ref .Immutable outPt))) (hfa0 : func.locals.get a0 = some (.Ptr (.Ref .Immutable gdPt)))
    (hfmtx : func.locals.get t_mtx_ref = some (.Ptr (.Ref .Immutable gcfg.mtxPointee)))
    (hfdt : func.locals.get t_dt_ref = some (.Ptr (.Ref .Immutable dtPt))) (hfptr : func.locals.get t_dt_ptr = some (.Ptr (.Raw .None)))
    (hcompat_dt : checkAbiCompatibility (.Ptr (.Ref .Immutable dtPt)) (.Ptr (.Ref .Immutable dtPt)) = .ret true)
    (hcompat_raw : checkAbiCompatibility (.Ptr (.Raw .None)) (.Ptr (.Raw .None)) = .ret true)
    (hbb0 : func.blocks.get b0 = some ⟨[.Validate (.Local a0) true, .StorageLive t_mtx_ref, .StorageLive t_dt_ref, .StorageLive t_dt_ptr,
        .Assign (.Local t_mtx_ref) (.Load (.Field (.Deref (.Load (.Local a0)) gcfg.guardTy) 0)),
        .Assign (.Local t_dt_ref) (.AddrOf (.Field (.Deref (.Load (.Local t_mtx_ref)) cfg.rty.ty) 1) (.Ref .Immutable dtPt))],
      .Call (.Constant (.FnPointer dtGetName) (.Ptr .FnPtr)) func.calling_convention [.InPlace (.Local t_dt_ref)] (.Local t_dt_ptr) (some b1) u1, .Regular⟩)
    (hbb1 : func.blocks.get b1 = some ⟨b1_stmts ++
        [.Assign (.Local ret) (.AddrOf (.Deref (.Load (.Local t_dt_ptr)) H_T.semInterp.resolvedTy.ty) (.Ref .Immutable outPt))] ++
        (if retagRet then [.Validate (.Local ret) false] else []) ++
        [.StorageDead t_dt_ptr, .StorageDead t_dt_ref, .StorageDead t_mtx_ref], .Return, .Regular⟩)
    (hb1 : b1_stmts = [] ∨ b1_stmts = [.Validate (.Local t_dt_ptr) false])
    (dtGetPtr : ThinPointer (BasicProvenance Unit))
    (hDtPtr : pc.env.fn_ptrs.get dtGetName = some dtGetPtr) (hDtFrom : (pc.env.fnFromPtr (.Ptr (dtGetPtr.widen none))).run = .ret (.ok dtGetFn))
    (hDtWf : Function.Wf T dtGetFn pc.env.prog) (hDtLoc : dtGetFn.localsValidSize T = true) (hDtConv : func.calling_convention = dtGetFn.calling_convention)
    (hDtRet : dtGetFn.locals.get dtGetFn.ret = some (.Ptr (.Raw .None))) (hDtArgs : dtGetFn.args = [uc0]) (hDtA0 : dtGetFn.locals.get uc0 = some (.Ptr (.Ref .Immutable dtPt)))
    (hDtSpec : ⊢@{IProp GF} ∀ dq_dt : DFrac, lfn_spec pc TermPost dtGetFn
      (spinMutexUnsyncSpec
        (fun _ args => iprop(⌜args = [(.Ptr (placeOffset p_mtx cfg.off_dt).ptr, .Ptr (.Ref .Immutable dtPt))]⌝ ∗
          ptr_inbounds_alive T (placeOffset p_mtx cfg.off_dt).ptr.thin_pointer cfg.dtSz.bytes dq_dt))
        (fun _ rv => iprop(⌜rv = .Ptr (placeOffset p_mtx cfg.off_dt).ptr⌝ ∗
          ptr_inbounds_alive T (placeOffset p_mtx cfg.off_dt).ptr.thin_pointer cfg.dtSz.bytes dq_dt)))) :
    ⊢@{IProp GF} lfn_wp pc TermPost func (spinMutexGuardDerefAuthSpec cfg gcfg Inv γt_canon mtxSem br gdPt q p_gd p_mtx a u x) :=
  spinMutexGuard_deref_gen_lfn_wp hwide cfg gcfg dtBr Inv γt_canon mtxSem br TermPost func dtGetFn dtGetName gdPt dtPt outPt .Immutable .Immutable
    ret a0 t_mtx_ref t_dt_ref t_dt_ptr uc0 b0 b1 u1 b1_stmts retagRet q p_gd p_mtx a u x
    hgd_pt_lay hgd_pt_inh hdt_pt_lay hdt_pt_inh hout_pt_lay hout_pt_inh hlk_pos hgd_al hgd_meta
    hal_m hmeta_m hpos_m hal_addr_m hinb_m hfit_dt hinb_off_dt hf_dt_inb hdt_al_addr hsz_inb_m hsz_inb_dt hinb_z
    hwf hargs hret hstart hdist hfret hfa0 hfmtx hfdt hfptr hcompat_dt hcompat_raw hbb0 hbb1 hb1 dtGetPtr hDtPtr hDtFrom hDtWf hDtLoc hDtConv hDtRet hDtArgs hDtA0 hDtSpec

theorem spinMutexGuardDeref_wp_lfn_wp (hwide : Target.WidePtrWf T) (cfg : SpinMutexLayoutCfg T pc H_T) (gcfg : SpinMutexGuardLayoutCfg T cfg)
    (dtBr : SpinMutexDtPlaceBridge cfg) (Inv : H_T.HiTy → IProp GF) (γt_canon : LLBCThreadId) (mtxSem : SemTyInterp T GF pc) (br : SpinMutexSemBridge cfg mtxSem)
    {Eff : _root_.ITree.Effect.{0}} [SpinMutexE H_T.HiTy -< Eff] (MSpecs : MagicSpecs GF Eff)
    (TermPost : TerminationInfo → IProp GF) (func dtGetFn : Function) (dtGetName : FnName) (gdPt dtPt outPt : PointeeInfo)
    (ret a0 t_mtx_ref t_dt_ref t_dt_ptr uc0 : LocalName) (b0 b1 : BbName) (u1 : Option BbName)
    (b1_stmts : List Statement) (retagRet : Bool) (Φ : H_T.HiTy → IProp GF) (q : Qp) (p_gd p_mtx : MrPlace) (a : SpinMutexId) (u : LLBCVal) (x : H_T.HiTy)
    (hgd_pt_lay : gdPt.layout = .Sized (Target.ptrSize T) (Target.ptrAlign T)) (hgd_pt_inh : gdPt.inhabited = true)
    (hdt_pt_lay : dtPt.layout = .Sized cfg.dtSz cfg.dtAl) (hdt_pt_inh : dtPt.inhabited = true)
    (hout_pt_lay : outPt.layout = .Sized cfg.dtSz cfg.dtAl) (hout_pt_inh : outPt.inhabited = true)
    (hlk_pos : cfg.lkSz.bytesNat > 0) (hgd_al : p_gd.aligned = true) (hgd_meta : p_gd.ptr.metadata = none)
    (hal_m : p_mtx.aligned = true) (hmeta_m : p_mtx.ptr.metadata = none) (hpos_m : 0 < p_mtx.ptr.thin_pointer.addr)
    (hal_addr_m : cfg.head.align.isAligned p_mtx.ptr.thin_pointer.addr = true) (hinb_m : SpecInt.inBounds p_mtx.ptr.thin_pointer.addr .Unsigned (Target.ptrSize T) = true)
    (hfit_dt : cfg.off_dt.raw + cfg.dtSz.raw ≤ cfg.head.headSizeAndAlign.1.raw)
    (hinb_off_dt : SpecInt.inBounds cfg.off_dt.bytes .Signed (Target.ptrSize T) = true)
    (hf_dt_inb : SpecInt.inBounds (p_mtx.ptr.thin_pointer.addr + cfg.off_dt.bytes) .Unsigned (Target.ptrSize T) = true)
    (hdt_al_addr : cfg.dtAl.isAligned (p_mtx.ptr.thin_pointer.addr + cfg.off_dt.bytes) = true)
    (hsz_inb_m : SpecInt.inBounds cfg.head.headSizeAndAlign.1.bytes .Signed (Target.ptrSize T) = true)
    (hsz_inb_dt : SpecInt.inBounds cfg.dtSz.bytes .Signed (Target.ptrSize T) = true)
    (hinb_z : SpecInt.inBounds Size.ZERO.bytes .Signed (Target.ptrSize T) = true)
    (hwf : func.Wf T pc.env.prog) (hargs : func.args = [a0]) (hret : func.ret = ret) (hstart : func.start = b0)
    (hdist : t_mtx_ref ≠ ret ∧ t_mtx_ref ≠ a0 ∧ t_dt_ref ≠ ret ∧ t_dt_ref ≠ a0 ∧ t_dt_ref ≠ t_mtx_ref ∧ t_dt_ptr ≠ ret ∧ t_dt_ptr ≠ a0 ∧ t_dt_ptr ≠ t_mtx_ref ∧ t_dt_ptr ≠ t_dt_ref)
    (hfret : func.locals.get ret = some (.Ptr (.Ref .Immutable outPt))) (hfa0 : func.locals.get a0 = some (.Ptr (.Ref .Immutable gdPt)))
    (hfmtx : func.locals.get t_mtx_ref = some (.Ptr (.Ref .Immutable gcfg.mtxPointee)))
    (hfdt : func.locals.get t_dt_ref = some (.Ptr (.Ref .Immutable dtPt))) (hfptr : func.locals.get t_dt_ptr = some (.Ptr (.Raw .None)))
    (hcompat_dt : checkAbiCompatibility (.Ptr (.Ref .Immutable dtPt)) (.Ptr (.Ref .Immutable dtPt)) = .ret true)
    (hcompat_raw : checkAbiCompatibility (.Ptr (.Raw .None)) (.Ptr (.Raw .None)) = .ret true)
    (hbb0 : func.blocks.get b0 = some ⟨[.Validate (.Local a0) true, .StorageLive t_mtx_ref, .StorageLive t_dt_ref, .StorageLive t_dt_ptr,
        .Assign (.Local t_mtx_ref) (.Load (.Field (.Deref (.Load (.Local a0)) gcfg.guardTy) 0)),
        .Assign (.Local t_dt_ref) (.AddrOf (.Field (.Deref (.Load (.Local t_mtx_ref)) cfg.rty.ty) 1) (.Ref .Immutable dtPt))],
      .Call (.Constant (.FnPointer dtGetName) (.Ptr .FnPtr)) func.calling_convention [.InPlace (.Local t_dt_ref)] (.Local t_dt_ptr) (some b1) u1, .Regular⟩)
    (hbb1 : func.blocks.get b1 = some ⟨b1_stmts ++
        [.Assign (.Local ret) (.AddrOf (.Deref (.Load (.Local t_dt_ptr)) H_T.semInterp.resolvedTy.ty) (.Ref .Immutable outPt))] ++
        (if retagRet then [.Validate (.Local ret) false] else []) ++
        [.StorageDead t_dt_ptr, .StorageDead t_dt_ref, .StorageDead t_mtx_ref], .Return, .Regular⟩)
    (hb1 : b1_stmts = [] ∨ b1_stmts = [.Validate (.Local t_dt_ptr) false])
    (dtGetPtr : ThinPointer (BasicProvenance Unit))
    (hDtPtr : pc.env.fn_ptrs.get dtGetName = some dtGetPtr) (hDtFrom : (pc.env.fnFromPtr (.Ptr (dtGetPtr.widen none))).run = .ret (.ok dtGetFn))
    (hDtWf : Function.Wf T dtGetFn pc.env.prog) (hDtLoc : dtGetFn.localsValidSize T = true) (hDtConv : func.calling_convention = dtGetFn.calling_convention)
    (hDtRet : dtGetFn.locals.get dtGetFn.ret = some (.Ptr (.Raw .None))) (hDtArgs : dtGetFn.args = [uc0]) (hDtA0 : dtGetFn.locals.get uc0 = some (.Ptr (.Ref .Immutable dtPt)))
    (hDtSpec : ⊢@{IProp GF} ∀ dq_dt : DFrac, lfn_spec pc TermPost dtGetFn
      (spinMutexUnsyncSpec
        (fun _ args => iprop(⌜args = [(.Ptr (placeOffset p_mtx cfg.off_dt).ptr, .Ptr (.Ref .Immutable dtPt))]⌝ ∗
          ptr_inbounds_alive T (placeOffset p_mtx cfg.off_dt).ptr.thin_pointer cfg.dtSz.bytes dq_dt))
        (fun _ rv => iprop(⌜rv = .Ptr (placeOffset p_mtx cfg.off_dt).ptr⌝ ∗
          ptr_inbounds_alive T (placeOffset p_mtx cfg.off_dt).ptr.thin_pointer cfg.dtSz.bytes dq_dt)))) :
    ⊢@{IProp GF} lfn_wp pc TermPost func (spinMutexGuardDerefWpSpec cfg gcfg Inv γt_canon mtxSem br gdPt MSpecs TermPost Φ q p_gd p_mtx a u x) := by
  iapply (spinMutexGuardDeref_wp_lfn_wp_of_auth cfg gcfg Inv γt_canon mtxSem br gdPt MSpecs TermPost func Φ q p_gd p_mtx a u x)
  exact spinMutexGuardDeref_auth_lfn_wp hwide cfg gcfg dtBr Inv γt_canon mtxSem br TermPost func dtGetFn dtGetName gdPt dtPt outPt
    ret a0 t_mtx_ref t_dt_ref t_dt_ptr uc0 b0 b1 u1 b1_stmts retagRet q p_gd p_mtx a u x
    hgd_pt_lay hgd_pt_inh hdt_pt_lay hdt_pt_inh hout_pt_lay hout_pt_inh hlk_pos hgd_al hgd_meta
    hal_m hmeta_m hpos_m hal_addr_m hinb_m hfit_dt hinb_off_dt hf_dt_inb hdt_al_addr hsz_inb_m hsz_inb_dt hinb_z
    hwf hargs hret hstart hdist hfret hfa0 hfmtx hfdt hfptr hcompat_dt hcompat_raw hbb0 hbb1 hb1 dtGetPtr hDtPtr hDtFrom hDtWf hDtLoc hDtConv hDtRet hDtArgs hDtA0 hDtSpec

theorem spinMutexGuardDeref_hi_wp_lfn_wp (hwide : Target.WidePtrWf T) (cfg : SpinMutexLayoutCfg T pc H_T) (gcfg : SpinMutexGuardLayoutCfg T cfg)
    (dtBr : SpinMutexDtPlaceBridge cfg) (Inv : H_T.HiTy → IProp GF) (γt_canon : LLBCThreadId) (mtxSem : SemTyInterp T GF pc) (br : SpinMutexSemBridge cfg mtxSem)
    {Eff : _root_.ITree.Effect.{0}} [SpinMutexE H_T.HiTy -< Eff] (MSpecs : MagicSpecs GF Eff)
    (TermPost : TerminationInfo → IProp GF) (func dtGetFn : Function) (dtGetName : FnName) (gdPt dtPt outPt : PointeeInfo)
    (ret a0 t_mtx_ref t_dt_ref t_dt_ptr uc0 : LocalName) (b0 b1 : BbName) (u1 : Option BbName)
    (b1_stmts : List Statement) (retagRet : Bool) (Φ : H_T.HiTy → IProp GF) (q : Qp) (p_gd p_mtx : MrPlace) (a : SpinMutexId) (u : LLBCVal) (x : H_T.HiTy)
    (hq_or_zst : q = 1 ∨ cfg.dtSz.bytesNat = 0)
    (hgd_pt_lay : gdPt.layout = .Sized (Target.ptrSize T) (Target.ptrAlign T)) (hgd_pt_inh : gdPt.inhabited = true)
    (hdt_pt_lay : dtPt.layout = .Sized cfg.dtSz cfg.dtAl) (hdt_pt_inh : dtPt.inhabited = true)
    (hout_pt_lay : outPt.layout = .Sized cfg.dtSz cfg.dtAl) (hout_pt_inh : outPt.inhabited = true)
    (hlk_pos : cfg.lkSz.bytesNat > 0) (hgd_al : p_gd.aligned = true) (hgd_meta : p_gd.ptr.metadata = none)
    (hal_m : p_mtx.aligned = true) (hmeta_m : p_mtx.ptr.metadata = none) (hpos_m : 0 < p_mtx.ptr.thin_pointer.addr)
    (hal_addr_m : cfg.head.align.isAligned p_mtx.ptr.thin_pointer.addr = true) (hinb_m : SpecInt.inBounds p_mtx.ptr.thin_pointer.addr .Unsigned (Target.ptrSize T) = true)
    (hfit_dt : cfg.off_dt.raw + cfg.dtSz.raw ≤ cfg.head.headSizeAndAlign.1.raw)
    (hinb_off_dt : SpecInt.inBounds cfg.off_dt.bytes .Signed (Target.ptrSize T) = true)
    (hf_dt_inb : SpecInt.inBounds (p_mtx.ptr.thin_pointer.addr + cfg.off_dt.bytes) .Unsigned (Target.ptrSize T) = true)
    (hdt_al_addr : cfg.dtAl.isAligned (p_mtx.ptr.thin_pointer.addr + cfg.off_dt.bytes) = true)
    (hsz_inb_m : SpecInt.inBounds cfg.head.headSizeAndAlign.1.bytes .Signed (Target.ptrSize T) = true)
    (hsz_inb_dt : SpecInt.inBounds cfg.dtSz.bytes .Signed (Target.ptrSize T) = true)
    (hinb_z : SpecInt.inBounds Size.ZERO.bytes .Signed (Target.ptrSize T) = true)
    (hwf : func.Wf T pc.env.prog) (hargs : func.args = [a0]) (hret : func.ret = ret) (hstart : func.start = b0)
    (hdist : t_mtx_ref ≠ ret ∧ t_mtx_ref ≠ a0 ∧ t_dt_ref ≠ ret ∧ t_dt_ref ≠ a0 ∧ t_dt_ref ≠ t_mtx_ref ∧ t_dt_ptr ≠ ret ∧ t_dt_ptr ≠ a0 ∧ t_dt_ptr ≠ t_mtx_ref ∧ t_dt_ptr ≠ t_dt_ref)
    (hfret : func.locals.get ret = some (.Ptr (.Ref .Immutable outPt))) (hfa0 : func.locals.get a0 = some (.Ptr (.Ref .Immutable gdPt)))
    (hfmtx : func.locals.get t_mtx_ref = some (.Ptr (.Ref .Immutable gcfg.mtxPointee)))
    (hfdt : func.locals.get t_dt_ref = some (.Ptr (.Ref .Immutable dtPt))) (hfptr : func.locals.get t_dt_ptr = some (.Ptr (.Raw .None)))
    (hcompat_dt : checkAbiCompatibility (.Ptr (.Ref .Immutable dtPt)) (.Ptr (.Ref .Immutable dtPt)) = .ret true)
    (hcompat_raw : checkAbiCompatibility (.Ptr (.Raw .None)) (.Ptr (.Raw .None)) = .ret true)
    (hbb0 : func.blocks.get b0 = some ⟨[.Validate (.Local a0) true, .StorageLive t_mtx_ref, .StorageLive t_dt_ref, .StorageLive t_dt_ptr,
        .Assign (.Local t_mtx_ref) (.Load (.Field (.Deref (.Load (.Local a0)) gcfg.guardTy) 0)),
        .Assign (.Local t_dt_ref) (.AddrOf (.Field (.Deref (.Load (.Local t_mtx_ref)) cfg.rty.ty) 1) (.Ref .Immutable dtPt))],
      .Call (.Constant (.FnPointer dtGetName) (.Ptr .FnPtr)) func.calling_convention [.InPlace (.Local t_dt_ref)] (.Local t_dt_ptr) (some b1) u1, .Regular⟩)
    (hbb1 : func.blocks.get b1 = some ⟨b1_stmts ++
        [.Assign (.Local ret) (.AddrOf (.Deref (.Load (.Local t_dt_ptr)) H_T.semInterp.resolvedTy.ty) (.Ref .Immutable outPt))] ++
        (if retagRet then [.Validate (.Local ret) false] else []) ++
        [.StorageDead t_dt_ptr, .StorageDead t_dt_ref, .StorageDead t_mtx_ref], .Return, .Regular⟩)
    (hb1 : b1_stmts = [] ∨ b1_stmts = [.Validate (.Local t_dt_ptr) false])
    (dtGetPtr : ThinPointer (BasicProvenance Unit))
    (hDtPtr : pc.env.fn_ptrs.get dtGetName = some dtGetPtr) (hDtFrom : (pc.env.fnFromPtr (.Ptr (dtGetPtr.widen none))).run = .ret (.ok dtGetFn))
    (hDtWf : Function.Wf T dtGetFn pc.env.prog) (hDtLoc : dtGetFn.localsValidSize T = true) (hDtConv : func.calling_convention = dtGetFn.calling_convention)
    (hDtRet : dtGetFn.locals.get dtGetFn.ret = some (.Ptr (.Raw .None))) (hDtArgs : dtGetFn.args = [uc0]) (hDtA0 : dtGetFn.locals.get uc0 = some (.Ptr (.Ref .Immutable dtPt)))
    (hDtSpec : ⊢@{IProp GF} ∀ dq_dt : DFrac, lfn_spec pc TermPost dtGetFn
      (spinMutexUnsyncSpec
        (fun _ args => iprop(⌜args = [(.Ptr (placeOffset p_mtx cfg.off_dt).ptr, .Ptr (.Ref .Immutable dtPt))]⌝ ∗
          ptr_inbounds_alive T (placeOffset p_mtx cfg.off_dt).ptr.thin_pointer cfg.dtSz.bytes dq_dt))
        (fun _ rv => iprop(⌜rv = .Ptr (placeOffset p_mtx cfg.off_dt).ptr⌝ ∗
          ptr_inbounds_alive T (placeOffset p_mtx cfg.off_dt).ptr.thin_pointer cfg.dtSz.bytes dq_dt)))) :
    ⊢@{IProp GF} lfn_wp pc TermPost func (spinMutexGuardDerefHiWpSpec cfg gcfg Inv γt_canon mtxSem br gdPt MSpecs TermPost Φ q p_gd p_mtx a u x) := by
  iapply (spinMutexGuardDeref_hi_wp_lfn_wp_of_auth cfg gcfg dtBr Inv γt_canon mtxSem br gdPt MSpecs TermPost func Φ q p_gd p_mtx a u x hfit_dt hq_or_zst)
  exact spinMutexGuardDeref_auth_lfn_wp hwide cfg gcfg dtBr Inv γt_canon mtxSem br TermPost func dtGetFn dtGetName gdPt dtPt outPt
    ret a0 t_mtx_ref t_dt_ref t_dt_ptr uc0 b0 b1 u1 b1_stmts retagRet q p_gd p_mtx a u x
    hgd_pt_lay hgd_pt_inh hdt_pt_lay hdt_pt_inh hout_pt_lay hout_pt_inh hlk_pos hgd_al hgd_meta
    hal_m hmeta_m hpos_m hal_addr_m hinb_m hfit_dt hinb_off_dt hf_dt_inb hdt_al_addr hsz_inb_m hsz_inb_dt hinb_z
    hwf hargs hret hstart hdist hfret hfa0 hfmtx hfdt hfptr hcompat_dt hcompat_raw hbb0 hbb1 hb1 dtGetPtr hDtPtr hDtFrom hDtWf hDtLoc hDtConv hDtRet hDtArgs hDtA0 hDtSpec

theorem spinMutexGuardDerefMut_auth_lfn_wp (hwide : Target.WidePtrWf T) (cfg : SpinMutexLayoutCfg T pc H_T) (gcfg : SpinMutexGuardLayoutCfg T cfg)
    (dtBr : SpinMutexDtPlaceBridge cfg) (Inv : H_T.HiTy → IProp GF) (γt_canon : LLBCThreadId) (mtxSem : SemTyInterp T GF pc) (br : SpinMutexSemBridge cfg mtxSem)
    (TermPost : TerminationInfo → IProp GF) (func dtGetFn : Function) (dtGetName : FnName) (gdPt dtPt outPt : PointeeInfo)
    (ret a0 t_mtx_ref t_dt_ref t_dt_ptr uc0 : LocalName) (b0 b1 : BbName) (u1 : Option BbName)
    (b1_stmts : List Statement) (retagRet : Bool) (q : Qp) (p_gd p_mtx : MrPlace) (a : SpinMutexId) (u : LLBCVal) (x : H_T.HiTy)
    (hgd_pt_lay : gdPt.layout = .Sized (Target.ptrSize T) (Target.ptrAlign T)) (hgd_pt_inh : gdPt.inhabited = true)
    (hdt_pt_lay : dtPt.layout = .Sized cfg.dtSz cfg.dtAl) (hdt_pt_inh : dtPt.inhabited = true)
    (hout_pt_lay : outPt.layout = .Sized cfg.dtSz cfg.dtAl) (hout_pt_inh : outPt.inhabited = true)
    (hlk_pos : cfg.lkSz.bytesNat > 0) (hgd_al : p_gd.aligned = true) (hgd_meta : p_gd.ptr.metadata = none)
    (hal_m : p_mtx.aligned = true) (hmeta_m : p_mtx.ptr.metadata = none) (hpos_m : 0 < p_mtx.ptr.thin_pointer.addr)
    (hal_addr_m : cfg.head.align.isAligned p_mtx.ptr.thin_pointer.addr = true) (hinb_m : SpecInt.inBounds p_mtx.ptr.thin_pointer.addr .Unsigned (Target.ptrSize T) = true)
    (hfit_dt : cfg.off_dt.raw + cfg.dtSz.raw ≤ cfg.head.headSizeAndAlign.1.raw)
    (hinb_off_dt : SpecInt.inBounds cfg.off_dt.bytes .Signed (Target.ptrSize T) = true)
    (hf_dt_inb : SpecInt.inBounds (p_mtx.ptr.thin_pointer.addr + cfg.off_dt.bytes) .Unsigned (Target.ptrSize T) = true)
    (hdt_al_addr : cfg.dtAl.isAligned (p_mtx.ptr.thin_pointer.addr + cfg.off_dt.bytes) = true)
    (hsz_inb_m : SpecInt.inBounds cfg.head.headSizeAndAlign.1.bytes .Signed (Target.ptrSize T) = true)
    (hsz_inb_dt : SpecInt.inBounds cfg.dtSz.bytes .Signed (Target.ptrSize T) = true)
    (hinb_z : SpecInt.inBounds Size.ZERO.bytes .Signed (Target.ptrSize T) = true)
    (hwf : func.Wf T pc.env.prog) (hargs : func.args = [a0]) (hret : func.ret = ret) (hstart : func.start = b0)
    (hdist : t_mtx_ref ≠ ret ∧ t_mtx_ref ≠ a0 ∧ t_dt_ref ≠ ret ∧ t_dt_ref ≠ a0 ∧ t_dt_ref ≠ t_mtx_ref ∧ t_dt_ptr ≠ ret ∧ t_dt_ptr ≠ a0 ∧ t_dt_ptr ≠ t_mtx_ref ∧ t_dt_ptr ≠ t_dt_ref)
    (hfret : func.locals.get ret = some (.Ptr (.Ref .Mutable outPt))) (hfa0 : func.locals.get a0 = some (.Ptr (.Ref .Mutable gdPt)))
    (hfmtx : func.locals.get t_mtx_ref = some (.Ptr (.Ref .Immutable gcfg.mtxPointee)))
    (hfdt : func.locals.get t_dt_ref = some (.Ptr (.Ref .Immutable dtPt))) (hfptr : func.locals.get t_dt_ptr = some (.Ptr (.Raw .None)))
    (hcompat_dt : checkAbiCompatibility (.Ptr (.Ref .Immutable dtPt)) (.Ptr (.Ref .Immutable dtPt)) = .ret true)
    (hcompat_raw : checkAbiCompatibility (.Ptr (.Raw .None)) (.Ptr (.Raw .None)) = .ret true)
    (hbb0 : func.blocks.get b0 = some ⟨[.Validate (.Local a0) true, .StorageLive t_mtx_ref, .StorageLive t_dt_ref, .StorageLive t_dt_ptr,
        .Assign (.Local t_mtx_ref) (.Load (.Field (.Deref (.Load (.Local a0)) gcfg.guardTy) 0)),
        .Assign (.Local t_dt_ref) (.AddrOf (.Field (.Deref (.Load (.Local t_mtx_ref)) cfg.rty.ty) 1) (.Ref .Immutable dtPt))],
      .Call (.Constant (.FnPointer dtGetName) (.Ptr .FnPtr)) func.calling_convention [.InPlace (.Local t_dt_ref)] (.Local t_dt_ptr) (some b1) u1, .Regular⟩)
    (hbb1 : func.blocks.get b1 = some ⟨b1_stmts ++
        [.Assign (.Local ret) (.AddrOf (.Deref (.Load (.Local t_dt_ptr)) H_T.semInterp.resolvedTy.ty) (.Ref .Mutable outPt))] ++
        (if retagRet then [.Validate (.Local ret) false] else []) ++
        [.StorageDead t_dt_ptr, .StorageDead t_dt_ref, .StorageDead t_mtx_ref], .Return, .Regular⟩)
    (hb1 : b1_stmts = [] ∨ b1_stmts = [.Validate (.Local t_dt_ptr) false])
    (dtGetPtr : ThinPointer (BasicProvenance Unit))
    (hDtPtr : pc.env.fn_ptrs.get dtGetName = some dtGetPtr) (hDtFrom : (pc.env.fnFromPtr (.Ptr (dtGetPtr.widen none))).run = .ret (.ok dtGetFn))
    (hDtWf : Function.Wf T dtGetFn pc.env.prog) (hDtLoc : dtGetFn.localsValidSize T = true) (hDtConv : func.calling_convention = dtGetFn.calling_convention)
    (hDtRet : dtGetFn.locals.get dtGetFn.ret = some (.Ptr (.Raw .None))) (hDtArgs : dtGetFn.args = [uc0]) (hDtA0 : dtGetFn.locals.get uc0 = some (.Ptr (.Ref .Immutable dtPt)))
    (hDtSpec : ⊢@{IProp GF} ∀ dq_dt : DFrac, lfn_spec pc TermPost dtGetFn
      (spinMutexUnsyncSpec
        (fun _ args => iprop(⌜args = [(.Ptr (placeOffset p_mtx cfg.off_dt).ptr, .Ptr (.Ref .Immutable dtPt))]⌝ ∗
          ptr_inbounds_alive T (placeOffset p_mtx cfg.off_dt).ptr.thin_pointer cfg.dtSz.bytes dq_dt))
        (fun _ rv => iprop(⌜rv = .Ptr (placeOffset p_mtx cfg.off_dt).ptr⌝ ∗
          ptr_inbounds_alive T (placeOffset p_mtx cfg.off_dt).ptr.thin_pointer cfg.dtSz.bytes dq_dt)))) :
    ⊢@{IProp GF} lfn_wp pc TermPost func (spinMutexGuardDerefMutAuthSpec cfg gcfg Inv γt_canon mtxSem br gdPt q p_gd p_mtx a u x) :=
  spinMutexGuard_deref_gen_lfn_wp hwide cfg gcfg dtBr Inv γt_canon mtxSem br TermPost func dtGetFn dtGetName gdPt dtPt outPt .Mutable .Mutable
    ret a0 t_mtx_ref t_dt_ref t_dt_ptr uc0 b0 b1 u1 b1_stmts retagRet q p_gd p_mtx a u x
    hgd_pt_lay hgd_pt_inh hdt_pt_lay hdt_pt_inh hout_pt_lay hout_pt_inh hlk_pos hgd_al hgd_meta
    hal_m hmeta_m hpos_m hal_addr_m hinb_m hfit_dt hinb_off_dt hf_dt_inb hdt_al_addr hsz_inb_m hsz_inb_dt hinb_z
    hwf hargs hret hstart hdist hfret hfa0 hfmtx hfdt hfptr hcompat_dt hcompat_raw hbb0 hbb1 hb1 dtGetPtr hDtPtr hDtFrom hDtWf hDtLoc hDtConv hDtRet hDtArgs hDtA0 hDtSpec

theorem spinMutexGuardDerefMut_back_wp_lfn_wp (hwide : Target.WidePtrWf T) (cfg : SpinMutexLayoutCfg T pc H_T) (gcfg : SpinMutexGuardLayoutCfg T cfg)
    (dtBr : SpinMutexDtPlaceBridge cfg) (Inv : H_T.HiTy → IProp GF) (γt_canon : LLBCThreadId) (mtxSem : SemTyInterp T GF pc) (br : SpinMutexSemBridge cfg mtxSem)
    {Eff : _root_.ITree.Effect.{0}} (MSpecs : MagicSpecs GF Eff)
    (TermPost : TerminationInfo → IProp GF) (func dtGetFn : Function) (dtGetName : FnName) (gdPt dtPt outPt : PointeeInfo)
    (ret a0 t_mtx_ref t_dt_ref t_dt_ptr uc0 : LocalName) (b0 b1 : BbName) (u1 : Option BbName)
    (b1_stmts : List Statement) (retagRet : Bool) (Φ : (H_T.HiTy × (H_T.HiTy → _root_.ITree.ITree (termE ⊕ₑ Eff) (SpinMutexGuardVal H_T.HiTy))) → IProp GF)
    (q : Qp) (p_gd p_mtx : MrPlace) (a : SpinMutexId) (u : LLBCVal) (x : H_T.HiTy)
    (hgd_pt_lay : gdPt.layout = .Sized (Target.ptrSize T) (Target.ptrAlign T)) (hgd_pt_inh : gdPt.inhabited = true)
    (hdt_pt_lay : dtPt.layout = .Sized cfg.dtSz cfg.dtAl) (hdt_pt_inh : dtPt.inhabited = true)
    (hout_pt_lay : outPt.layout = .Sized cfg.dtSz cfg.dtAl) (hout_pt_inh : outPt.inhabited = true)
    (hlk_pos : cfg.lkSz.bytesNat > 0) (hgd_al : p_gd.aligned = true) (hgd_meta : p_gd.ptr.metadata = none)
    (hal_m : p_mtx.aligned = true) (hmeta_m : p_mtx.ptr.metadata = none) (hpos_m : 0 < p_mtx.ptr.thin_pointer.addr)
    (hal_addr_m : cfg.head.align.isAligned p_mtx.ptr.thin_pointer.addr = true) (hinb_m : SpecInt.inBounds p_mtx.ptr.thin_pointer.addr .Unsigned (Target.ptrSize T) = true)
    (hfit_dt : cfg.off_dt.raw + cfg.dtSz.raw ≤ cfg.head.headSizeAndAlign.1.raw)
    (hinb_off_dt : SpecInt.inBounds cfg.off_dt.bytes .Signed (Target.ptrSize T) = true)
    (hf_dt_inb : SpecInt.inBounds (p_mtx.ptr.thin_pointer.addr + cfg.off_dt.bytes) .Unsigned (Target.ptrSize T) = true)
    (hdt_al_addr : cfg.dtAl.isAligned (p_mtx.ptr.thin_pointer.addr + cfg.off_dt.bytes) = true)
    (hsz_inb_m : SpecInt.inBounds cfg.head.headSizeAndAlign.1.bytes .Signed (Target.ptrSize T) = true)
    (hsz_inb_dt : SpecInt.inBounds cfg.dtSz.bytes .Signed (Target.ptrSize T) = true)
    (hinb_z : SpecInt.inBounds Size.ZERO.bytes .Signed (Target.ptrSize T) = true)
    (hwf : func.Wf T pc.env.prog) (hargs : func.args = [a0]) (hret : func.ret = ret) (hstart : func.start = b0)
    (hdist : t_mtx_ref ≠ ret ∧ t_mtx_ref ≠ a0 ∧ t_dt_ref ≠ ret ∧ t_dt_ref ≠ a0 ∧ t_dt_ref ≠ t_mtx_ref ∧ t_dt_ptr ≠ ret ∧ t_dt_ptr ≠ a0 ∧ t_dt_ptr ≠ t_mtx_ref ∧ t_dt_ptr ≠ t_dt_ref)
    (hfret : func.locals.get ret = some (.Ptr (.Ref .Mutable outPt))) (hfa0 : func.locals.get a0 = some (.Ptr (.Ref .Mutable gdPt)))
    (hfmtx : func.locals.get t_mtx_ref = some (.Ptr (.Ref .Immutable gcfg.mtxPointee)))
    (hfdt : func.locals.get t_dt_ref = some (.Ptr (.Ref .Immutable dtPt))) (hfptr : func.locals.get t_dt_ptr = some (.Ptr (.Raw .None)))
    (hcompat_dt : checkAbiCompatibility (.Ptr (.Ref .Immutable dtPt)) (.Ptr (.Ref .Immutable dtPt)) = .ret true)
    (hcompat_raw : checkAbiCompatibility (.Ptr (.Raw .None)) (.Ptr (.Raw .None)) = .ret true)
    (hbb0 : func.blocks.get b0 = some ⟨[.Validate (.Local a0) true, .StorageLive t_mtx_ref, .StorageLive t_dt_ref, .StorageLive t_dt_ptr,
        .Assign (.Local t_mtx_ref) (.Load (.Field (.Deref (.Load (.Local a0)) gcfg.guardTy) 0)),
        .Assign (.Local t_dt_ref) (.AddrOf (.Field (.Deref (.Load (.Local t_mtx_ref)) cfg.rty.ty) 1) (.Ref .Immutable dtPt))],
      .Call (.Constant (.FnPointer dtGetName) (.Ptr .FnPtr)) func.calling_convention [.InPlace (.Local t_dt_ref)] (.Local t_dt_ptr) (some b1) u1, .Regular⟩)
    (hbb1 : func.blocks.get b1 = some ⟨b1_stmts ++
        [.Assign (.Local ret) (.AddrOf (.Deref (.Load (.Local t_dt_ptr)) H_T.semInterp.resolvedTy.ty) (.Ref .Mutable outPt))] ++
        (if retagRet then [.Validate (.Local ret) false] else []) ++
        [.StorageDead t_dt_ptr, .StorageDead t_dt_ref, .StorageDead t_mtx_ref], .Return, .Regular⟩)
    (hb1 : b1_stmts = [] ∨ b1_stmts = [.Validate (.Local t_dt_ptr) false])
    (dtGetPtr : ThinPointer (BasicProvenance Unit))
    (hDtPtr : pc.env.fn_ptrs.get dtGetName = some dtGetPtr) (hDtFrom : (pc.env.fnFromPtr (.Ptr (dtGetPtr.widen none))).run = .ret (.ok dtGetFn))
    (hDtWf : Function.Wf T dtGetFn pc.env.prog) (hDtLoc : dtGetFn.localsValidSize T = true) (hDtConv : func.calling_convention = dtGetFn.calling_convention)
    (hDtRet : dtGetFn.locals.get dtGetFn.ret = some (.Ptr (.Raw .None))) (hDtArgs : dtGetFn.args = [uc0]) (hDtA0 : dtGetFn.locals.get uc0 = some (.Ptr (.Ref .Immutable dtPt)))
    (hDtSpec : ⊢@{IProp GF} ∀ dq_dt : DFrac, lfn_spec pc TermPost dtGetFn
      (spinMutexUnsyncSpec
        (fun _ args => iprop(⌜args = [(.Ptr (placeOffset p_mtx cfg.off_dt).ptr, .Ptr (.Ref .Immutable dtPt))]⌝ ∗
          ptr_inbounds_alive T (placeOffset p_mtx cfg.off_dt).ptr.thin_pointer cfg.dtSz.bytes dq_dt))
        (fun _ rv => iprop(⌜rv = .Ptr (placeOffset p_mtx cfg.off_dt).ptr⌝ ∗
          ptr_inbounds_alive T (placeOffset p_mtx cfg.off_dt).ptr.thin_pointer cfg.dtSz.bytes dq_dt)))) :
    ⊢@{IProp GF} lfn_wp pc TermPost func (spinMutexGuardDerefMutBackWpSpec cfg gcfg Inv γt_canon mtxSem br gdPt MSpecs TermPost Φ q p_gd p_mtx a u x) := by
  iapply (spinMutexGuardDerefMut_back_wp_lfn_wp_of_auth cfg gcfg Inv γt_canon mtxSem br gdPt MSpecs TermPost func Φ q p_gd p_mtx a u x)
  exact spinMutexGuardDerefMut_auth_lfn_wp hwide cfg gcfg dtBr Inv γt_canon mtxSem br TermPost func dtGetFn dtGetName gdPt dtPt outPt
    ret a0 t_mtx_ref t_dt_ref t_dt_ptr uc0 b0 b1 u1 b1_stmts retagRet q p_gd p_mtx a u x
    hgd_pt_lay hgd_pt_inh hdt_pt_lay hdt_pt_inh hout_pt_lay hout_pt_inh hlk_pos hgd_al hgd_meta
    hal_m hmeta_m hpos_m hal_addr_m hinb_m hfit_dt hinb_off_dt hf_dt_inb hdt_al_addr hsz_inb_m hsz_inb_dt hinb_z
    hwf hargs hret hstart hdist hfret hfa0 hfmtx hfdt hfptr hcompat_dt hcompat_raw hbb0 hbb1 hb1 dtGetPtr hDtPtr hDtFrom hDtWf hDtLoc hDtConv hDtRet hDtArgs hDtA0 hDtSpec

theorem spinMutexGuardDerefMut_hi_back_wp_lfn_wp (hwide : Target.WidePtrWf T) (cfg : SpinMutexLayoutCfg T pc H_T) (gcfg : SpinMutexGuardLayoutCfg T cfg)
    (dtBr : SpinMutexDtPlaceBridge cfg) (Inv : H_T.HiTy → IProp GF) (γt_canon : LLBCThreadId) (mtxSem : SemTyInterp T GF pc) (br : SpinMutexSemBridge cfg mtxSem)
    {Eff : _root_.ITree.Effect.{0}} (MSpecs : MagicSpecs GF Eff)
    (TermPost : TerminationInfo → IProp GF) (func dtGetFn : Function) (dtGetName : FnName) (gdPt dtPt outPt : PointeeInfo)
    (ret a0 t_mtx_ref t_dt_ref t_dt_ptr uc0 : LocalName) (b0 b1 : BbName) (u1 : Option BbName)
    (b1_stmts : List Statement) (retagRet : Bool) (Φ : (H_T.HiTy × (H_T.HiTy → _root_.ITree.ITree (termE ⊕ₑ Eff) (SpinMutexGuardVal H_T.HiTy))) → IProp GF)
    (q : Qp) (p_gd p_mtx : MrPlace) (a : SpinMutexId) (u : LLBCVal) (x : H_T.HiTy)
    (hq_or_zst : q = 1 ∨ cfg.dtSz.bytesNat = 0)
    (hgd_pt_lay : gdPt.layout = .Sized (Target.ptrSize T) (Target.ptrAlign T)) (hgd_pt_inh : gdPt.inhabited = true)
    (hdt_pt_lay : dtPt.layout = .Sized cfg.dtSz cfg.dtAl) (hdt_pt_inh : dtPt.inhabited = true)
    (hout_pt_lay : outPt.layout = .Sized cfg.dtSz cfg.dtAl) (hout_pt_inh : outPt.inhabited = true)
    (hlk_pos : cfg.lkSz.bytesNat > 0) (hgd_al : p_gd.aligned = true) (hgd_meta : p_gd.ptr.metadata = none)
    (hal_m : p_mtx.aligned = true) (hmeta_m : p_mtx.ptr.metadata = none) (hpos_m : 0 < p_mtx.ptr.thin_pointer.addr)
    (hal_addr_m : cfg.head.align.isAligned p_mtx.ptr.thin_pointer.addr = true) (hinb_m : SpecInt.inBounds p_mtx.ptr.thin_pointer.addr .Unsigned (Target.ptrSize T) = true)
    (hfit_dt : cfg.off_dt.raw + cfg.dtSz.raw ≤ cfg.head.headSizeAndAlign.1.raw)
    (hinb_off_dt : SpecInt.inBounds cfg.off_dt.bytes .Signed (Target.ptrSize T) = true)
    (hf_dt_inb : SpecInt.inBounds (p_mtx.ptr.thin_pointer.addr + cfg.off_dt.bytes) .Unsigned (Target.ptrSize T) = true)
    (hdt_al_addr : cfg.dtAl.isAligned (p_mtx.ptr.thin_pointer.addr + cfg.off_dt.bytes) = true)
    (hsz_inb_m : SpecInt.inBounds cfg.head.headSizeAndAlign.1.bytes .Signed (Target.ptrSize T) = true)
    (hsz_inb_dt : SpecInt.inBounds cfg.dtSz.bytes .Signed (Target.ptrSize T) = true)
    (hinb_z : SpecInt.inBounds Size.ZERO.bytes .Signed (Target.ptrSize T) = true)
    (hwf : func.Wf T pc.env.prog) (hargs : func.args = [a0]) (hret : func.ret = ret) (hstart : func.start = b0)
    (hdist : t_mtx_ref ≠ ret ∧ t_mtx_ref ≠ a0 ∧ t_dt_ref ≠ ret ∧ t_dt_ref ≠ a0 ∧ t_dt_ref ≠ t_mtx_ref ∧ t_dt_ptr ≠ ret ∧ t_dt_ptr ≠ a0 ∧ t_dt_ptr ≠ t_mtx_ref ∧ t_dt_ptr ≠ t_dt_ref)
    (hfret : func.locals.get ret = some (.Ptr (.Ref .Mutable outPt))) (hfa0 : func.locals.get a0 = some (.Ptr (.Ref .Mutable gdPt)))
    (hfmtx : func.locals.get t_mtx_ref = some (.Ptr (.Ref .Immutable gcfg.mtxPointee)))
    (hfdt : func.locals.get t_dt_ref = some (.Ptr (.Ref .Immutable dtPt))) (hfptr : func.locals.get t_dt_ptr = some (.Ptr (.Raw .None)))
    (hcompat_dt : checkAbiCompatibility (.Ptr (.Ref .Immutable dtPt)) (.Ptr (.Ref .Immutable dtPt)) = .ret true)
    (hcompat_raw : checkAbiCompatibility (.Ptr (.Raw .None)) (.Ptr (.Raw .None)) = .ret true)
    (hbb0 : func.blocks.get b0 = some ⟨[.Validate (.Local a0) true, .StorageLive t_mtx_ref, .StorageLive t_dt_ref, .StorageLive t_dt_ptr,
        .Assign (.Local t_mtx_ref) (.Load (.Field (.Deref (.Load (.Local a0)) gcfg.guardTy) 0)),
        .Assign (.Local t_dt_ref) (.AddrOf (.Field (.Deref (.Load (.Local t_mtx_ref)) cfg.rty.ty) 1) (.Ref .Immutable dtPt))],
      .Call (.Constant (.FnPointer dtGetName) (.Ptr .FnPtr)) func.calling_convention [.InPlace (.Local t_dt_ref)] (.Local t_dt_ptr) (some b1) u1, .Regular⟩)
    (hbb1 : func.blocks.get b1 = some ⟨b1_stmts ++
        [.Assign (.Local ret) (.AddrOf (.Deref (.Load (.Local t_dt_ptr)) H_T.semInterp.resolvedTy.ty) (.Ref .Mutable outPt))] ++
        (if retagRet then [.Validate (.Local ret) false] else []) ++
        [.StorageDead t_dt_ptr, .StorageDead t_dt_ref, .StorageDead t_mtx_ref], .Return, .Regular⟩)
    (hb1 : b1_stmts = [] ∨ b1_stmts = [.Validate (.Local t_dt_ptr) false])
    (dtGetPtr : ThinPointer (BasicProvenance Unit))
    (hDtPtr : pc.env.fn_ptrs.get dtGetName = some dtGetPtr) (hDtFrom : (pc.env.fnFromPtr (.Ptr (dtGetPtr.widen none))).run = .ret (.ok dtGetFn))
    (hDtWf : Function.Wf T dtGetFn pc.env.prog) (hDtLoc : dtGetFn.localsValidSize T = true) (hDtConv : func.calling_convention = dtGetFn.calling_convention)
    (hDtRet : dtGetFn.locals.get dtGetFn.ret = some (.Ptr (.Raw .None))) (hDtArgs : dtGetFn.args = [uc0]) (hDtA0 : dtGetFn.locals.get uc0 = some (.Ptr (.Ref .Immutable dtPt)))
    (hDtSpec : ⊢@{IProp GF} ∀ dq_dt : DFrac, lfn_spec pc TermPost dtGetFn
      (spinMutexUnsyncSpec
        (fun _ args => iprop(⌜args = [(.Ptr (placeOffset p_mtx cfg.off_dt).ptr, .Ptr (.Ref .Immutable dtPt))]⌝ ∗
          ptr_inbounds_alive T (placeOffset p_mtx cfg.off_dt).ptr.thin_pointer cfg.dtSz.bytes dq_dt))
        (fun _ rv => iprop(⌜rv = .Ptr (placeOffset p_mtx cfg.off_dt).ptr⌝ ∗
          ptr_inbounds_alive T (placeOffset p_mtx cfg.off_dt).ptr.thin_pointer cfg.dtSz.bytes dq_dt)))) :
    ⊢@{IProp GF} lfn_wp pc TermPost func (spinMutexGuardDerefMutHiBackWpSpec cfg gcfg Inv γt_canon mtxSem br gdPt MSpecs TermPost Φ q p_gd p_mtx a u x) := by
  iapply (spinMutexGuardDerefMut_hi_back_wp_lfn_wp_of_auth cfg gcfg dtBr Inv γt_canon mtxSem br gdPt MSpecs TermPost func Φ q p_gd p_mtx a u x hfit_dt hq_or_zst)
  exact spinMutexGuardDerefMut_auth_lfn_wp hwide cfg gcfg dtBr Inv γt_canon mtxSem br TermPost func dtGetFn dtGetName gdPt dtPt outPt
    ret a0 t_mtx_ref t_dt_ref t_dt_ptr uc0 b0 b1 u1 b1_stmts retagRet q p_gd p_mtx a u x
    hgd_pt_lay hgd_pt_inh hdt_pt_lay hdt_pt_inh hout_pt_lay hout_pt_inh hlk_pos hgd_al hgd_meta
    hal_m hmeta_m hpos_m hal_addr_m hinb_m hfit_dt hinb_off_dt hf_dt_inb hdt_al_addr hsz_inb_m hsz_inb_dt hinb_z
    hwf hargs hret hstart hdist hfret hfa0 hfmtx hfdt hfptr hcompat_dt hcompat_raw hbb0 hbb1 hb1 dtGetPtr hDtPtr hDtFrom hDtWf hDtLoc hDtConv hDtRet hDtArgs hDtA0 hDtSpec

end SpinMutexGuardDerefOps

/-! ## Section 5.4: `SpinMutexGuard::drop` & `SpinMutexGuard` `drop_glue` -/

section SpinMutexGuardDropOps

variable {T : Type} [Target T] {GF : BundledGFunctors} {hlc : HasLC} [InvGS_gen hlc GF] [BasicMemGS T GF]
  [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF] [LLBCBaseGS GF]
  {Eff₀ : _root_.ITree.Effect.{0}} {pc : ProgCtx T} {H_T : HiTyRel T GF Eff₀ pc}

private theorem sm_lcfg_assign_unit_uninit (hwide : Target.WidePtrWf T) {sem : SemCtx T GF pc} (κ : InstCtx T GF pc sem)
    (γt : LLBCThreadId) (γf : GName) (TermPost : TerminationInfo → IProp GF) (tid : ThreadId) {F : CoPset}
    (exits : BbName → Thread (BasicMem T) → IProp GF) (callers : SpecList (StackFrame (BasicMem T)))
    (fr : StackFrame (BasicMem T)) (up : SpecList (ThinPointer (BasicProvenance Unit))) (blk : BasicBlock)
    (dst : LocalName) (dst_ptr : ThinPointer (BasicProvenance Unit))
    (hblk : fr.func.blocks.get fr.next_block = some blk) (hne : (fr.next_stmt == blk.statements.len) = false)
    (hstmt : blk.statements.indexAtM fr.next_stmt = .ret (.Assign (.Local dst) (.Tuple [] MiniRust.unitTy)))
    (hfdst : fr.func.locals.get dst = some MiniRust.unitTy) (hdst : fr.locals.get dst = some dst_ptr)
    (hwf_dst : MiniRust.unitTy.Wf T pc.env.prog) :
    ▷ (live_place_pts_uninit T pc.env { ptr := dst_ptr.widen none, aligned := true } (.own 1) MiniRust.unitTy ∗
      (live_place_pts T pc.env { ptr := dst_ptr.widen none, aligned := true } (.own 1) unitValue MiniRust.unitTy -∗
        LCfgWP κ γt γf TermPost tid F exits { stack := callers ++ [{ fr with next_stmt := fr.next_stmt + 1 }], state := .Enabled, unwind_payloads := up })) ⊢@{IProp GF}
      LCfgWP κ γt γf TermPost tid F exits { stack := callers ++ [fr], state := .Enabled, unwind_payloads := up } := by
  let P_ass : IProp GF := iprop(live_place_pts_uninit T pc.env { ptr := dst_ptr.widen none, aligned := true } (.own 1) MiniRust.unitTy ∗
    (live_place_pts T pc.env { ptr := dst_ptr.widen none, aligned := true } (.own 1) unitValue MiniRust.unitTy -∗
      LCfgWP κ γt γf TermPost tid F exits { stack := callers ++ [{ fr with next_stmt := fr.next_stmt + 1 }], state := .Enabled, unwind_payloads := up }) ∗
    LLBCFrame κ γt γf ∗ NaPool γt F)
  iintro ⟨Hdst, Hk⟩; (conv => rhs; unfold LCfgWP); iintro Hfr Hpo
  iapply (live_wp_assign_place_uninit pc.env TermPost tid _ callers fr up blk (.Local dst) (.Tuple [] MiniRust.unitTy) P_ass hblk hne hstmt ?_)
  · iintro ⟨Hdst, Hk, Hfr, Hpo⟩
    ihave Hpl := iwp_evalPlace_local (threadWP pc.env TermPost) NoErrPost tid (Ms := ⊤) { stack := callers ++ [fr], state := .Enabled, unwind_payloads := up } pc.env dst fr MiniRust.unitTy dst_ptr (Thread.curFrame_append_singleton ..) hfdst hdst $$ []; · itrivial
    iapply wpi_wand $$ Hpl; iintro %res %hres; subst hres; dsimp only
    iapply (iwp_evalValue_tuple (threadWP pc.env TermPost) NoErrPost tid (Ms := ⊤) { stack := callers ++ [fr], state := .Enabled, unwind_payloads := up } pc.env [] MiniRust.unitTy _ P_ass)
    · iintro ⟨Hdst, Hk, Hfr, Hpo⟩
      ihave Hnil := iwp_evalValueList_nil (threadWP pc.env TermPost) NoErrPost tid (Ms := ⊤) { stack := callers ++ [fr], state := .Enabled, unwind_payloads := up } pc.env $$ []; · itrivial
      iapply wpi_wand $$ Hnil; iintro %r0 %hr0; subst hr0; dsimp only
      isplitr; { ipureintro; exact ⟨rfl, hwide, hwf_dst⟩ }; isplitl [Hdst]; { iexact Hdst }
      isplitr; { unfold MiniRust.unitTy val_valid tuple_fields_valid; isplitr; { ipureintro; rfl }; itrivial }
      iintro Hdst'; iexists callers, fr; isplitr; { ipureintro; exact ⟨rfl, rfl⟩ }
      irevert Hk; unfold unitValue; iintro Hk
      ihave Hk' := Hk $$ [Hdst']; · iexact Hdst'
      irevert Hk'; unfold LCfgWP; iintro Hk'; iapply Hk' $$ Hfr Hpo
    · dsimp only [P_ass]; iframe Hdst Hk Hfr Hpo
  · inext; dsimp only [P_ass]; iframe Hdst Hk Hfr Hpo

/-- `NaPool`-absorbing `Auth` `LFnSpec` for `<SpinMutexGuard<'a, T> as Drop>::drop(&mut self)`. -/
noncomputable def spinMutexGuardDropAuthSpec (cfg : SpinMutexLayoutCfg T pc H_T) (gcfg : SpinMutexGuardLayoutCfg T cfg)
    (Inv : H_T.HiTy → IProp GF) (γt_canon : LLBCThreadId) (mtxSem : SemTyInterp T GF pc) (_br : SpinMutexSemBridge cfg mtxSem)
    (gdPt : PointeeInfo) (q : Qp) (p_gd p_mtx : MrPlace) (a : SpinMutexId) (u : LLBCVal) (x : H_T.HiTy) : LFnSpec GF :=
  spinMutexUnsyncSpec
    (fun γt args => iprop(⌜args = [(.Ptr p_gd.ptr, .Ptr (.Ref .Mutable gdPt))]⌝ ∗
      live_place_pts T pc.env p_gd (.own 1) (.Tuple [.Ptr p_mtx.ptr]) gcfg.guardTy ∗
      live_place_inbounds T p_gd (Target.ptrSize T) ∗
      spinMutexGuardRel cfg Inv γt_canon γt q a u p_mtx x (.Tuple [.Ptr p_mtx.ptr])))
    (fun γt rv => iprop(⌜rv = unitValue⌝ ∗
      live_place_pts T pc.env p_gd (.own 1) (.Tuple [.Ptr p_mtx.ptr]) gcfg.guardTy ∗
      (spinMutexHiTyRelWithSem cfg Inv γt_canon mtxSem _br).shrHiPlace γt q p_mtx a () u))

/-- Consuming-polarity `wpWith`-coupled `LFnSpec` for `SpinMutexGuard::drop` (`SpinMutexMagicSub` / `aeneasPolyFnSpec`). -/
noncomputable def spinMutexGuardDropWpSpec (cfg : SpinMutexLayoutCfg T pc H_T) (gcfg : SpinMutexGuardLayoutCfg T cfg)
    (Inv : H_T.HiTy → IProp GF) (γt_canon : LLBCThreadId) (mtxSem : SemTyInterp T GF pc) (br : SpinMutexSemBridge cfg mtxSem)
    (gdPt : PointeeInfo) {Eff : _root_.ITree.Effect.{0}} [SpinMutexE H_T.HiTy -< Eff]
    (MSpecs : MagicSpecs GF Eff) (TermPost : TerminationInfo → IProp GF) (Φ : Unit → IProp GF)
    (q : Qp) (p_gd p_mtx : MrPlace) (a : SpinMutexId) (u : LLBCVal) (x : H_T.HiTy) : LFnSpec GF :=
  spinMutexUnsyncSpec
    (fun γt args => iprop(⌜args = [(.Ptr p_gd.ptr, .Ptr (.Ref .Mutable gdPt))]⌝ ∗
      live_place_pts T pc.env p_gd (.own 1) (.Tuple [.Ptr p_mtx.ptr]) gcfg.guardTy ∗
      live_place_inbounds T p_gd (Target.ptrSize T) ∗
      spinMutexGuardRel cfg Inv γt_canon γt q a u p_mtx x (.Tuple [.Ptr p_mtx.ptr]) ∗
      wpWith MSpecs ⊤ TermPost (spin_mutex_guard_drop_itree (Eff := Eff) ⟨a.mutexId, x⟩) Φ))
    (fun γt rv => iprop(⌜rv = unitValue⌝ ∗
      live_place_pts T pc.env p_gd (.own 1) (.Tuple [.Ptr p_mtx.ptr]) gcfg.guardTy ∗
      (spinMutexHiTyRelWithSem cfg Inv γt_canon mtxSem br).shrHiPlace γt q p_mtx a () u ∗ Φ ()))

theorem spinMutexGuardDrop_wp_lfn_wp_of_auth (cfg : SpinMutexLayoutCfg T pc H_T) (gcfg : SpinMutexGuardLayoutCfg T cfg)
    (Inv : H_T.HiTy → IProp GF) (γt_canon : LLBCThreadId) (mtxSem : SemTyInterp T GF pc) (br : SpinMutexSemBridge cfg mtxSem)
    (gdPt : PointeeInfo) {Eff : _root_.ITree.Effect.{0}} [SpinMutexE H_T.HiTy -< Eff]
    (MSpecs : MagicSpecs GF Eff) (ms : SpinMutexMagicSub GF Eff H_T.HiTy MSpecs) (TermPost : TerminationInfo → IProp GF)
    (func : Function) (Φ : Unit → IProp GF) (q : Qp) (p_gd p_mtx : MrPlace) (a : SpinMutexId) (u : LLBCVal) (x : H_T.HiTy) :
    lfn_wp pc TermPost func (spinMutexGuardDropAuthSpec cfg gcfg Inv γt_canon mtxSem br gdPt q p_gd p_mtx a u x) ⊢@{IProp GF}
      lfn_wp pc TermPost func (spinMutexGuardDropWpSpec cfg gcfg Inv γt_canon mtxSem br gdPt MSpecs TermPost Φ q p_gd p_mtx a u x) := by
  refine lfn_wp_spinMutex_frame_fupd pc TermPost func _ _ (fun _ => Φ ()) ?_ ?_
  · intro γt args; dsimp only [spinMutexGuardDropWpSpec, spinMutexGuardDropAuthSpec, spinMutexUnsyncSpec]
    iintro ⟨⟨%ha, Hpts, #Hinb, Hgd, Hwp⟩, Hpu⟩
    imod (wpWith_spin_mutex_guard_drop_consume ms ⟨a.mutexId, x⟩ Φ) $$ Hwp with HΦ; imodintro; isplitr [HΦ]
    · isplitl [Hpts Hgd]; { isplitr; { ipureintro; exact ha }; isplitl [Hpts]; { iexact Hpts }; isplitr; { iexact Hinb }; iexact Hgd }; iexact Hpu
    · iexact HΦ
  · intro γt rv; dsimp only [spinMutexGuardDropWpSpec, spinMutexGuardDropAuthSpec, spinMutexUnsyncSpec]
    iintro ⟨⟨⟨%hrv, Hpts, Hshr⟩, Hpu⟩, HΦ⟩; imodintro; isplitr [Hpu]
    · isplitr; { ipureintro; exact hrv }; iframe Hpts Hshr HΦ
    · iexact Hpu

/-- `lfn_wp` verification of `<SpinMutexGuard<'a, T> as Drop>::drop(&mut self)`. -/
theorem spinMutexGuardDrop_auth_lfn_wp (hwide : Target.WidePtrWf T) [hs_T : HiSend H_T]
    (cfg : SpinMutexLayoutCfg T pc H_T) (gcfg : SpinMutexGuardLayoutCfg T cfg) (mode : SpinMutexAtomicMode T)
    (Inv : H_T.HiTy → IProp GF) (γt_canon : LLBCThreadId) (mtxSem : SemTyInterp T GF pc) (br : SpinMutexSemBridge cfg mtxSem)
    (TermPost : TerminationInfo → IProp GF) (func relFn : Function) (relName : FnName) (gdPt lkPt : PointeeInfo)
    (ret a0 t_mtx_ref t_lk_ref t_rel r0 : LocalName) (b0 b1 : BbName) (u1 : Option BbName) (b1_stmts : List Statement)
    (q : Qp) (p_gd p_mtx : MrPlace) (a : SpinMutexId) (u : LLBCVal) (x : H_T.HiTy)
    (hgd_pt_lay : gdPt.layout = .Sized (Target.ptrSize T) (Target.ptrAlign T)) (_hgd_pt_inh : gdPt.inhabited = true)
    (hlk_pt_lay : lkPt.layout = .Sized cfg.lkSz cfg.lkAl) (hlk_pt_inh : lkPt.inhabited = true) (hlk_pos : cfg.lkSz.bytesNat > 0)
    (hgd_al : p_gd.aligned = true) (hgd_meta : p_gd.ptr.metadata = none)
    (hal_m : p_mtx.aligned = true) (hmeta_m : p_mtx.ptr.metadata = none) (hpos_m : 0 < p_mtx.ptr.thin_pointer.addr)
    (hal_addr_m : cfg.head.align.isAligned p_mtx.ptr.thin_pointer.addr = true) (hinb_m : SpecInt.inBounds p_mtx.ptr.thin_pointer.addr .Unsigned (Target.ptrSize T) = true)
    (hfit_lk : cfg.off_lk.raw + cfg.lkSz.raw ≤ cfg.head.headSizeAndAlign.1.raw)
    (hinb_off_lk : SpecInt.inBounds cfg.off_lk.bytes .Signed (Target.ptrSize T) = true)
    (hf_lk_inb : SpecInt.inBounds (p_mtx.ptr.thin_pointer.addr + cfg.off_lk.bytes) .Unsigned (Target.ptrSize T) = true)
    (hlk_al_addr : cfg.lkAl.isAligned (p_mtx.ptr.thin_pointer.addr + cfg.off_lk.bytes) = true)
    (hsz_inb_m : SpecInt.inBounds cfg.head.headSizeAndAlign.1.bytes .Signed (Target.ptrSize T) = true)
    (hsz_inb_lk : SpecInt.inBounds cfg.lkSz.bytes .Signed (Target.ptrSize T) = true)
    (hinb_z : SpecInt.inBounds Size.ZERO.bytes .Signed (Target.ptrSize T) = true)
    (hwf : func.Wf T pc.env.prog) (hargs : func.args = [a0]) (hret : func.ret = ret) (hstart : func.start = b0)
    (hdist : t_mtx_ref ≠ ret ∧ t_mtx_ref ≠ a0 ∧ t_lk_ref ≠ ret ∧ t_lk_ref ≠ a0 ∧ t_lk_ref ≠ t_mtx_ref ∧ t_rel ≠ ret ∧ t_rel ≠ a0 ∧ t_rel ≠ t_mtx_ref ∧ t_rel ≠ t_lk_ref)
    (hfret : func.locals.get ret = some MiniRust.unitTy) (hfa0 : func.locals.get a0 = some (.Ptr (.Ref .Mutable gdPt)))
    (hfmtx : func.locals.get t_mtx_ref = some (.Ptr (.Ref .Immutable gcfg.mtxPointee)))
    (hflk : func.locals.get t_lk_ref = some (.Ptr (.Ref .Immutable lkPt))) (hfrel : func.locals.get t_rel = some MiniRust.unitTy)
    (hcompat_lk : checkAbiCompatibility (.Ptr (.Ref .Immutable lkPt)) (.Ptr (.Ref .Immutable lkPt)) = .ret true)
    (hcompat_u : checkAbiCompatibility MiniRust.unitTy MiniRust.unitTy = .ret true)
    (hbb0 : func.blocks.get b0 = some ⟨[.Validate (.Local a0) true, .StorageLive t_mtx_ref, .StorageLive t_lk_ref, .StorageLive t_rel,
        .Assign (.Local t_mtx_ref) (.Load (.Field (.Deref (.Load (.Local a0)) gcfg.guardTy) 0)),
        .Assign (.Local t_lk_ref) (.AddrOf (.Field (.Deref (.Load (.Local t_mtx_ref)) cfg.rty.ty) 0) (.Ref .Immutable lkPt))],
      .Call (.Constant (.FnPointer relName) (.Ptr .FnPtr)) func.calling_convention [.InPlace (.Local t_lk_ref)] (.Local t_rel) (some b1) u1, .Regular⟩)
    (hbb1 : func.blocks.get b1 = some ⟨b1_stmts ++
        [.StorageDead t_rel, .StorageDead t_lk_ref, .StorageDead t_mtx_ref, .Assign (.Local ret) (.Tuple [] MiniRust.unitTy)], .Return, .Regular⟩)
    (hb1 : b1_stmts = [] ∨ b1_stmts = [.Validate (.Local t_rel) false])
    (relPtr : ThinPointer (BasicProvenance Unit))
    (hRelPtr : pc.env.fn_ptrs.get relName = some relPtr) (hRelFrom : (pc.env.fnFromPtr (.Ptr (relPtr.widen none))).run = .ret (.ok relFn))
    (hRelWf : Function.Wf T relFn pc.env.prog) (hRelLoc : relFn.localsValidSize T = true) (hRelConv : func.calling_convention = relFn.calling_convention)
    (hRelRet : relFn.locals.get relFn.ret = some MiniRust.unitTy) (hRelArgs : relFn.args = [r0]) (hRelA0 : relFn.locals.get r0 = some (.Ptr (.Ref .Immutable lkPt)))
    (hRelSpec : ⊢@{IProp GF} lfn_spec pc TermPost relFn (spinMutexReleaseSpec cfg mode Inv γt_canon mtxSem br lkPt q p_mtx a u)) :
    ⊢@{IProp GF} lfn_wp pc TermPost func (spinMutexGuardDropAuthSpec cfg gcfg Inv γt_canon mtxSem br gdPt q p_gd p_mtx a u x) := by
  have hwf_ret := (Function.wf_locals_get hwf hfret).1; have hwf_a0 := (Function.wf_locals_get hwf hfa0).1
  have hwf_mtx := (Function.wf_locals_get hwf hfmtx).1; have hwf_lk := (Function.wf_locals_get hwf hflk).1; have hwf_rel := (Function.wf_locals_get hwf hfrel).1
  have hmk_gd : (PtrType.Ref .Mutable gdPt).metaKind = .None := by simp [PtrType.metaKind, LayoutStrategy.metaKind, hgd_pt_lay]
  have hlay_a0 : (Ty.Ptr (.Ref .Mutable gdPt)).layout? T = some (.Sized (Target.ptrSize T) (Target.ptrAlign T)) := by unfold Ty.layout?; simp [hmk_gd]
  have hmk_m : (PtrType.Ref .Immutable gcfg.mtxPointee).metaKind = .None := by simp [PtrType.metaKind, LayoutStrategy.metaKind, gcfg.hmtx_pt_lay]
  have hlay_mtx : (Ty.Ptr (.Ref .Immutable gcfg.mtxPointee)).layout? T = some (.Sized (Target.ptrSize T) (Target.ptrAlign T)) := by unfold Ty.layout?; simp [hmk_m]
  have hmk_lk : (PtrType.Ref .Immutable lkPt).metaKind = .None := by simp [PtrType.metaKind, LayoutStrategy.metaKind, hlk_pt_lay]
  have hlay_lk : (Ty.Ptr (.Ref .Immutable lkPt)).layout? T = some (.Sized (Target.ptrSize T) (Target.ptrAlign T)) := by unfold Ty.layout?; simp [hmk_lk]
  have hlay_u : MiniRust.unitTy.layout? T = some (.Sized Size.ZERO Align.ONE) := rfl
  have hsz_ptr : Target.validSize T (Target.ptrSize T) = true := ty_wf_layout_sized_validSize T pc.env.prog (.Ptr (.Ref .Immutable lkPt)) _ _ hwf_lk hlay_lk
  have hsz_u : Target.validSize T Size.ZERO = true := ty_wf_layout_sized_validSize T pc.env.prog MiniRust.unitTy _ _ hwf_ret hlay_u
  have hno_u : MiniRust.unitTy.hasNoSafePtrs = true := by simp [MiniRust.unitTy, Ty.hasNoSafePtrs, Ty.hasNoSafePtrsFields]
  let p_lk := placeOffset p_mtx cfg.off_lk
  refine sm_enter_1arg TermPost func ret a0 b0 (.Ptr (.Ref .Mutable gdPt)) MiniRust.unitTy (Target.ptrSize T) Size.ZERO (Target.ptrAlign T) Align.ONE
    (.Ptr p_gd.ptr) (spinMutexGuardDropAuthSpec cfg gcfg Inv γt_canon mtxSem br gdPt q p_gd p_mtx a u x)
    (fun γt => iprop(live_place_pts T pc.env p_gd (.own 1) (.Tuple [.Ptr p_mtx.ptr]) gcfg.guardTy ∗
      live_place_inbounds T p_gd (Target.ptrSize T) ∗
      spinMutexGuardRel cfg Inv γt_canon γt q a u p_mtx x (.Tuple [.Ptr p_mtx.ptr]) ∗ NaPool γt (↑unsyncN)))
    hargs hret hstart hfret hfa0 hlay_a0 hlay_u (fun γt args => by
      dsimp only [spinMutexGuardDropAuthSpec, spinMutexUnsyncSpec]
      iintro ⟨⟨%ha, Hp, #Hi, Hg⟩, Hpu⟩; isplitr; { ipureintro; exact ha }; iframe Hp Hi Hg Hpu) ?_
  intro γt γf F tid callers caller_fr nb ub caller_ret_ptr up fr_locals ret_ptr p0 id_ret id0 hprov_ret hprov0 hsorted hperm0
  iintro ⟨⟨Hgd_pts, #Hinb_gd, Hgd, Hpu⟩, Htok_ret, Hun_ret, Htok0, Hp0, HdstU, Hcont⟩
  icases live_place_pts_extract_val_valid pc.env { ptr := p0.widen none, aligned := true } (.own 1) (.Ptr p_gd.ptr) (.Ptr (.Ref .Mutable gdPt)) $$ Hp0 with ⟨Hp0, #Hv_gd⟩
  have h_gd_inb : val_valid T pc.env (.Ptr p_gd.ptr) (.Ptr (.Ref .Mutable gdPt)) ⊢@{IProp GF}
      ⌜SpecInt.inBounds (p_gd.ptr.thin_pointer.addr + Size.ZERO.bytes) .Unsigned (Target.ptrSize T) = true⌝ := by
    unfold val_valid ptr_valid; iintro ⟨%hi, _⟩; ipureintro; simpa [Size.ZERO, Size.bytes] using hi
  icases h_gd_inb $$ Hv_gd with %hg_inb
  let κ := InstCtx.empty (T := T) (GF := GF) (pc := pc) (sem := SemCtx.empty)
  let fr0 : StackFrame (BasicMem T) := ⟨func, fr_locals, .BackToCaller (some nb) ub caller_ret_ptr, b0, 0, ()⟩
  let D_gd : IProp GF := iprop(live_place_pts T pc.env p_gd (.own 1) (.Tuple [.Ptr p_mtx.ptr]) gcfg.guardTy ∗ live_place_inbounds T p_gd (Target.ptrSize T))
  have hd_gd : D_gd ⊢ WPi (embedLangStep tid (pc.env.checkValueDerefLang (.Ptr p_gd.ptr) (.Ptr (.Ref .Mutable gdPt))).run) @>
      langH T (threadWP pc.env TermPost) NoErrPost; ⊤ {{ fun () => D_gd }} := by
    refine iwp_checkValueDerefLang_ptr_inbounds_vs (threadWP pc.env TermPost) NoErrPost tid (Ms := ⊤) (E := ⊤) pc.env p_gd.ptr (.Ref .Mutable gdPt) gdPt (Target.ptrSize T) _ _ rfl (by rw [hgd_pt_lay, hgd_meta]; rfl) ?_
    iintro HD; icases sm_guard_ptr_inbounds_vs cfg gcfg p_gd p_mtx $$ HD with ⟨%dq, Hpi, Hbk⟩
    imodintro; iexists dq; isplitl [Hpi]; { iexact Hpi }; iintro Hpi'; imodintro; iapply Hbk $$ Hpi'
  -- 1. Validate a0, StorageLive t_mtx_ref, t_lk_ref, t_rel
  iapply (sm_lcfg_validate hwide κ γt γf TermPost tid _ (callers ++ [caller_fr]) fr0 up _ a0 true (.Ptr (.Ref .Mutable gdPt)) p0 (.Ptr p_gd.ptr) D_gd
    hbb0 rfl rfl hfa0 (specMap_get_of_perm_sorted hsorted hperm0 (by simp)) hwf_a0 hd_gd)
  inext; isplitl [Hp0]; { iexact Hp0 }; isplitl [Hgd_pts]; { dsimp only [D_gd]; isplitl [Hgd_pts]; { iexact Hgd_pts }; iexact Hinb_gd }
  iintro Hp0 ⟨Hgd_pts, _⟩; rw [show fr0.next_stmt + 1 = 1 from rfl]
  have hnone1 : fr0.locals.get t_mtx_ref = none := specMap_get_none_of_perm_not_mem hsorted hperm0 (fun _ hm => by simp [hdist.1, hdist.2.1] at hm)
  iapply (sm_lcfg_storageLive κ γt γf TermPost tid _ (callers ++ [caller_fr]) { fr0 with next_stmt := 1 } up _ t_mtx_ref (.Ptr (.Ref .Immutable gcfg.mtxPointee)) (Target.ptrSize T) (Target.ptrAlign T) hbb0 rfl rfl hfmtx hlay_mtx hnone1 hsz_ptr hsorted)
  inext; iintro %id_mr %addr_mr %⟨_, _, _, hsorted1, hperm1⟩ Htok_mr Hun_mr; rw [show ({ fr0 with next_stmt := 1 } : StackFrame (BasicMem T)).next_stmt + 1 = 2 from rfl]
  let p_mr : ThinPointer (BasicProvenance Unit) := { addr := addr_mr, provenance := some (id_mr, ()) }
  have hpr_mr : p_mr.provenance = some (id_mr, ()) := rfl
  have hperm1' : (fr0.locals.insertOnly t_mtx_ref p_mr).entries.Perm [(t_mtx_ref, p_mr), (ret, ret_ptr), (a0, p0)] := hperm1.trans (List.Perm.cons _ hperm0)
  have hnone2 : (fr0.locals.insertOnly t_mtx_ref p_mr).get t_lk_ref = none := specMap_get_none_of_perm_not_mem hsorted1 hperm1' (fun _ hm => by simp [hdist.2.2.1, hdist.2.2.2.1, hdist.2.2.2.2.1] at hm)
  iapply (sm_lcfg_storageLive κ γt γf TermPost tid _ (callers ++ [caller_fr]) { fr0 with locals := fr0.locals.insertOnly t_mtx_ref p_mr, next_stmt := 2 } up _ t_lk_ref (.Ptr (.Ref .Immutable lkPt)) (Target.ptrSize T) (Target.ptrAlign T) hbb0 rfl rfl hflk hlay_lk hnone2 hsz_ptr hsorted1)
  inext; iintro %id_lkr %addr_lkr %⟨_, _, _, hsorted2, hperm2⟩ Htok_lkr Hun_lkr; rw [show ({ fr0 with locals := fr0.locals.insertOnly t_mtx_ref p_mr, next_stmt := 2 } : StackFrame (BasicMem T)).next_stmt + 1 = 3 from rfl]
  let p_lkr : ThinPointer (BasicProvenance Unit) := { addr := addr_lkr, provenance := some (id_lkr, ()) }
  have hpr_lkr : p_lkr.provenance = some (id_lkr, ()) := rfl
  have hperm2' : ((fr0.locals.insertOnly t_mtx_ref p_mr).insertOnly t_lk_ref p_lkr).entries.Perm [(t_lk_ref, p_lkr), (t_mtx_ref, p_mr), (ret, ret_ptr), (a0, p0)] := hperm2.trans (List.Perm.cons _ hperm1')
  have hnone3 : ((fr0.locals.insertOnly t_mtx_ref p_mr).insertOnly t_lk_ref p_lkr).get t_rel = none := specMap_get_none_of_perm_not_mem hsorted2 hperm2' (fun _ hm => by simp [hdist.2.2.2.2.2.1, hdist.2.2.2.2.2.2.1, hdist.2.2.2.2.2.2.2.1, hdist.2.2.2.2.2.2.2.2] at hm)
  iapply (sm_lcfg_storageLive κ γt γf TermPost tid _ (callers ++ [caller_fr]) { fr0 with locals := (fr0.locals.insertOnly t_mtx_ref p_mr).insertOnly t_lk_ref p_lkr, next_stmt := 3 } up _ t_rel MiniRust.unitTy Size.ZERO Align.ONE hbb0 rfl rfl hfrel hlay_u hnone3 hsz_u hsorted2)
  inext; iintro %id_rl %addr_rl %⟨_, _, _, hsorted3, hperm3⟩ Htok_rl Hun_rl; rw [show ({ fr0 with locals := (fr0.locals.insertOnly t_mtx_ref p_mr).insertOnly t_lk_ref p_lkr, next_stmt := 3 } : StackFrame (BasicMem T)).next_stmt + 1 = 4 from rfl]
  let p_rl : ThinPointer (BasicProvenance Unit) := { addr := addr_rl, provenance := some (id_rl, ()) }
  let locs3 := ((fr0.locals.insertOnly t_mtx_ref p_mr).insertOnly t_lk_ref p_lkr).insertOnly t_rel p_rl
  have hperm3' : locs3.entries.Perm [(t_rel, p_rl), (t_lk_ref, p_lkr), (t_mtx_ref, p_mr), (ret, ret_ptr), (a0, p0)] := hperm3.trans (List.Perm.cons _ hperm2')
  -- 2. t_mtx_ref := (*a0).lock
  let fr4 : StackFrame (BasicMem T) := { fr0 with locals := locs3, next_stmt := 4 }
  let D_lock : IProp GF := iprop(live_place_inbounds T p_gd (Target.ptrSize T) ∗ spinMutexGuardRel cfg Inv γt_canon γt q a u p_mtx x (.Tuple [.Ptr p_mtx.ptr]))
  have hd_mtx_rel : D_lock ⊢@{IProp GF}
      WPi (embedLangStep tid (pc.env.checkValueDerefLang (.Ptr p_mtx.ptr) (.Ptr (.Ref .Immutable gcfg.mtxPointee))).run) @> langH T (threadWP pc.env TermPost) NoErrPost; ⊤ {{ fun () => D_lock }} := by
    iintro ⟨#Hinb_g, Hgd'⟩; ihave Hw := sm_hd_guard_rel_mtx cfg gcfg Inv γt_canon γt q a u p_mtx x hlk_pos hmeta_m TermPost tid $$ Hgd'
    iapply wpi_wand $$ Hw; iintro %_ Hgd''; dsimp only [D_lock]; isplitr; { iexact Hinb_g }; iexact Hgd''
  have hd_der : iprop(live_place_pts T pc.env { ptr := p0.widen none, aligned := true } (.own 1) (.Ptr p_gd.ptr) (.Ptr (.Ref .Mutable gdPt)) ∗
      live_place_pts T pc.env p_gd (.own 1) (.Tuple [.Ptr p_mtx.ptr]) gcfg.guardTy ∗ D_lock) ⊢@{IProp GF}
      WPi (embedLangStep tid (({ stack := (callers ++ [caller_fr]) ++ [fr4], state := .Enabled, unwind_payloads := up } : Thread (BasicMem T)).evalPlaceLang pc.env (.Deref (.Load (.Local a0)) gcfg.guardTy)).run) @>
        langH T (threadWP pc.env TermPost) NoErrPost; ⊤
        {{ fun ((pt, ty), th1) => iprop(⌜pt = p_gd ∧ ty = gcfg.guardTy ∧ th1 = { stack := (callers ++ [caller_fr]) ++ [fr4], state := .Enabled, unwind_payloads := up }⌝ ∗
          live_place_pts T pc.env { ptr := p0.widen none, aligned := true } (.own 1) (.Ptr p_gd.ptr) (.Ptr (.Ref .Mutable gdPt)) ∗
          live_place_pts T pc.env p_gd (.own 1) (.Tuple [.Ptr p_mtx.ptr]) gcfg.guardTy ∗ D_lock) }} := by
    iintro ⟨Hp0', Hgd_pts', ⟨#Hinb_g, Hgd'⟩⟩
    ihave Hw := sm_guard_evalPlace_deref cfg gcfg TermPost tid (callers ++ [caller_fr]) fr4 up a0 .Mutable gdPt p0 p_gd p_mtx
      (spinMutexGuardRel cfg Inv γt_canon γt q a u p_mtx x (.Tuple [.Ptr p_mtx.ptr])) hfa0 (specMap_get_of_perm_sorted hsorted3 hperm3' (by simp)) hwf_a0 hgd_pt_lay hgd_meta hgd_al $$ [Hp0' Hgd_pts' Hgd']
    · isplitl [Hp0']; { iexact Hp0' }; isplitl [Hgd_pts']; { iexact Hgd_pts' }; isplitr; { iexact Hinb_g }; iexact Hgd'
    iapply wpi_wand $$ Hw; iintro %r ⟨%hr, Hp0'', Hgd_pts'', #Hinb_g', Hgd''⟩; isplitr; { ipureintro; exact hr }; iframe Hp0'' Hgd_pts''; dsimp only [D_lock]; isplitr; { iexact Hinb_g' }; iexact Hgd''
  iapply (sm_lcfg_assign_load_guard_lock_uninit hwide κ γt γf TermPost tid _ (callers ++ [caller_fr]) fr4 up _ cfg gcfg t_mtx_ref a0 (.Ref .Mutable gdPt) p_mr p0 p_gd p_mtx D_lock
    hbb0 rfl rfl hfmtx (specMap_get_of_perm_sorted hsorted3 hperm3' (by simp)) hfa0 (specMap_get_of_perm_sorted hsorted3 hperm3' (by simp))
    hwf_mtx hwf_a0 hgd_meta hgd_al hmeta_m hinb_z hg_inb hd_mtx_rel hd_der)
  inext; isplitl [Hun_mr]; { iexact Hun_mr }; isplitl [Hp0]; { iexact Hp0 }; isplitl [Hgd_pts]; { iexact Hgd_pts }
  isplitl [Hgd]; { dsimp only [D_lock]; isplitr; { iexact Hinb_gd }; iexact Hgd }
  iintro Hpt_mr Hp0 Hgd_pts ⟨_, Hgd⟩; rw [show fr4.next_stmt + 1 = 5 from rfl]
  -- 3. t_lk_ref := &(*t_mtx_ref).locked
  iapply (sm_lcfg_assign_addrOf_field_deref_ref_local_uninit hwide κ γt γf TermPost tid _ (callers ++ [caller_fr]) { fr4 with next_stmt := 5 } up _ t_lk_ref t_mtx_ref .Immutable gcfg.mtxPointee cfg.rty.ty
    [(cfg.off_lk, cfg.lkTy), (cfg.off_dt, cfg.dtTy)] cfg.head 0 cfg.off_lk cfg.lkTy (.Ref .Immutable lkPt) cfg.head.headSizeAndAlign.1 cfg.lkSz cfg.head.align cfg.lkAl p_lkr p_mr p_mtx
    (spinMutexGuardRel cfg Inv γt_canon γt q a u p_mtx x (.Tuple [.Ptr p_mtx.ptr]))
    hbb0 rfl rfl hflk (specMap_get_of_perm_sorted hsorted3 hperm3' (by simp)) hfmtx (specMap_get_of_perm_sorted hsorted3 hperm3' (by simp)) hwf_lk hwf_mtx
    cfg.hrty_ty cfg.tuple_layout? gcfg.hmtx_pt_lay gcfg.hmtx_pt_inh (Int.le_refl 0) (by simp [SpecList.len]) rfl cfg.hlk_lay hfit_lk hinb_off_lk
    hal_m hmeta_m hpos_m hal_addr_m hinb_m hf_lk_inb hsz_inb_m (spinMutexGuardRel_ptr_inbounds_vs cfg Inv γt_canon γt q a u p_mtx x (.Tuple [.Ptr p_mtx.ptr]) hlk_pos)
    (Or.inr ⟨.Immutable, lkPt, rfl, hlk_pt_lay, hlk_pt_inh, hlk_al_addr, hsz_inb_lk⟩))
  inext; isplitl [Hun_lkr]; { iexact Hun_lkr }; isplitl [Hpt_mr]; { iexact Hpt_mr }; isplitl [Hgd]; { iexact Hgd }
  iintro Hpt_lkr Hpt_mr Hgd; rw [show ({ fr4 with next_stmt := 5 } : StackFrame (BasicMem T)).next_stmt + 1 = 6 from rfl]
  -- 4. Checkin `spinMutexGuardRel` -> `shrHiPlace ∗ spinMutexGuardTok a`, then Call relFn
  iapply LCfgWP_fupd
  icases spinMutexGuardRel_mtx_inbounds cfg Inv γt_canon γt q a u p_mtx x (.Tuple [.Ptr p_mtx.ptr]) $$ Hgd with ⟨#Hinb_m, Hgd⟩
  imod (spinMutexGuard_checkin_rel cfg Inv γt_canon mtxSem br γt q p_mtx a u x ⊤ CoPset.subseteq_top) $$ Hgd with ⟨Hshr, Hgtok⟩
  imodintro
  let D_lk := iprop(live_place_inbounds T p_mtx cfg.head.headSizeAndAlign.1 ∗ (spinMutexHiTyRelWithSem cfg Inv γt_canon mtxSem br).shrHiPlace γt q p_mtx a () u)
  let hd_lk := sm_hd_lk cfg Inv γt_canon mtxSem br TermPost tid γt q p_mtx a u lkPt hlk_pt_lay hlk_pos hfit_lk
  iapply (sm_lcfg_call_1arg_live hwide κ γt γf TermPost tid _ (callers ++ [caller_fr]) { fr4 with next_stmt := 6 } up _ relName relFn relPtr t_lk_ref t_rel r0
    (.Ptr (.Ref .Immutable lkPt)) (.Ptr (.Ref .Immutable lkPt)) MiniRust.unitTy MiniRust.unitTy p_lkr p_rl (.Ptr p_lk.ptr) b1 u1
    (spinMutexReleaseSpec cfg mode Inv γt_canon mtxSem br lkPt q p_mtx a u)
    D_lk (iprop(spinMutexGuardTok a ∗ NaPool γt (↑unsyncN))) iprop(emp)
    hbb0 rfl rfl hflk (specMap_get_of_perm_sorted hsorted3 hperm3' (by simp)) hwf_lk hfrel (specMap_get_of_perm_sorted hsorted3 hperm3' (by simp))
    hRelPtr hRelFrom hRelWf hRelLoc hRelConv hRelRet hcompat_u hRelArgs hRelA0 hcompat_lk hd_lk
    (by iintro ⟨⟨#Hinb_l, Hs⟩, Hgt, Hp⟩; dsimp only [spinMutexReleaseSpec, spinMutexUnsyncSpec]
        isplitl [Hs Hgt Hp]; { isplitl [Hs Hgt]; { isplitr; { ipureintro; rfl }; isplitl [Hs]; { iexact Hs }; isplitr; { iexact Hinb_l }; iexact Hgt }; iexact Hp }; itrivial))
  inext; isplitl [Hun_rl]; { iexact Hun_rl }; isplitl [Hpt_lkr]; { iexact Hpt_lkr }
  isplitl [Hshr]; { dsimp only [D_lk]; isplitr; { iexact Hinb_m }; iexact Hshr }
  isplitr; { iapply hRelSpec }; isplitl [Hgtok Hpu]; { iframe Hgtok Hpu }
  iintro %rv_rl Hpost_rl Hun_lkr _ Hpt_rl; irevert Hpost_rl; dsimp only [spinMutexReleaseSpec, spinMutexUnsyncSpec]; iintro ⟨⟨%hrv_rl, Hshr⟩, Hpu⟩; subst rv_rl
  -- 5. b1: opt validate t_rel, StorageDead*, Assign ret := (), Return
  let frB1 := ({ fr4 with next_stmt := 6 } : StackFrame (BasicMem T)).jumpToBlock b1
  have hb1_eq : b1_stmts = if (b1_stmts != []) then [.Validate (.Local t_rel) false] else [] := by rcases hb1 with rfl | rfl <;> rfl
  have hd_u : (iprop(emp) : IProp GF) ⊢ WPi (embedLangStep tid (pc.env.checkValueDerefLang unitValue MiniRust.unitTy).run) @> langH T (threadWP pc.env TermPost) NoErrPost; ⊤ {{ fun () => emp }} := by
    iintro _; iapply (iwp_checkValueDerefLang_of_noSafePtrs (threadWP pc.env TermPost) NoErrPost tid (Ms := ⊤) pc.env unitValue MiniRust.unitTy hno_u)
    unfold unitValue MiniRust.unitTy val_valid tuple_fields_valid; isplitr; { ipureintro; rfl }; itrivial
  iapply (sm_lcfg_opt_validate hwide κ γt γf TermPost tid _ (callers ++ [caller_fr]) frB1 up (b1_stmts != []) []
      [.StorageDead t_rel, .StorageDead t_lk_ref, .StorageDead t_mtx_ref, .Assign (.Local ret) (.Tuple [] MiniRust.unitTy)]
      .Return .Regular t_rel MiniRust.unitTy p_rl unitValue iprop(emp)
      (by have h := hbb1; rw [hb1_eq] at h; simpa [frB1, StackFrame.jumpToBlock, List.append_assoc] using h) rfl hfrel (specMap_get_of_perm_sorted hsorted3 hperm3' (by simp)) hwf_rel hd_u)
  isplitl [Hpt_rl]; { iexact Hpt_rl }; isplitr; { itrivial }; iintro Hpt_rl _
  let frD1 : StackFrame (BasicMem T) := { frB1 with next_stmt := ([] : List Statement).length + if (b1_stmts != []) then 1 else 0 }
  iapply (sm_lcfg_storageDead κ γt γf TermPost tid _ (callers ++ [caller_fr]) frD1 up _ t_rel MiniRust.unitTy Size.ZERO Align.ONE p_rl id_rl unitValue
    hbb1 (by rcases hb1 with rfl | rfl <;> rfl) (by rcases hb1 with rfl | rfl <;> rfl) hfrel hlay_u hsorted3 (specMap_get_of_perm_sorted hsorted3 hperm3' (by simp)) rfl)
  inext; isplitl [Htok_rl]; { iexact Htok_rl }; isplitl [Hpt_rl]; { iexact Hpt_rl }; iintro %locs4 %⟨hsorted4, hperm4_raw⟩
  have hperm4 : locs4.entries.Perm [(t_lk_ref, p_lkr), (t_mtx_ref, p_mr), (ret, ret_ptr), (a0, p0)] := (hperm4_raw.symm.trans hperm3').cons_inv
  let frD2 : StackFrame (BasicMem T) := { frD1 with locals := locs4, next_stmt := frD1.next_stmt + 1 }
  iapply (sm_lcfg_storageDead_uninit κ γt γf TermPost tid _ (callers ++ [caller_fr]) frD2 up _ t_lk_ref (.Ptr (.Ref .Immutable lkPt)) (Target.ptrSize T) (Target.ptrAlign T) p_lkr id_lkr
    hbb1 (by rcases hb1 with rfl | rfl <;> rfl) (by rcases hb1 with rfl | rfl <;> rfl) hflk hlay_lk hsorted4 (specMap_get_of_perm_sorted hsorted4 hperm4 (by simp)) hpr_lkr)
  inext; isplitl [Htok_lkr]; { iexact Htok_lkr }; isplitl [Hun_lkr]; { iexact Hun_lkr }; iintro %locs5 %⟨hsorted5, hperm5_raw⟩
  have hperm5 : locs5.entries.Perm [(t_mtx_ref, p_mr), (ret, ret_ptr), (a0, p0)] := (hperm5_raw.symm.trans hperm4).cons_inv
  let frD3 : StackFrame (BasicMem T) := { frD2 with locals := locs5, next_stmt := frD2.next_stmt + 1 }
  iapply (sm_lcfg_storageDead κ γt γf TermPost tid _ (callers ++ [caller_fr]) frD3 up _ t_mtx_ref (.Ptr (.Ref .Immutable gcfg.mtxPointee)) (Target.ptrSize T) (Target.ptrAlign T) p_mr id_mr (.Ptr p_mtx.ptr)
    hbb1 (by rcases hb1 with rfl | rfl <;> rfl) (by rcases hb1 with rfl | rfl <;> rfl) hfmtx hlay_mtx hsorted5 (specMap_get_of_perm_sorted hsorted5 hperm5 (by simp)) hpr_mr)
  inext; isplitl [Htok_mr]; { iexact Htok_mr }; isplitl [Hpt_mr]; { iexact Hpt_mr }; iintro %locs6 %⟨hsorted6, hperm6_raw⟩
  have hperm6 : locs6.entries.Perm [(ret, ret_ptr), (a0, p0)] := (hperm6_raw.symm.trans hperm5).cons_inv
  let frAss : StackFrame (BasicMem T) := { frD3 with locals := locs6, next_stmt := frD3.next_stmt + 1 }
  iapply (sm_lcfg_assign_unit_uninit hwide κ γt γf TermPost tid _ (callers ++ [caller_fr]) frAss up _ ret ret_ptr
    hbb1 (by rcases hb1 with rfl | rfl <;> rfl) (by rcases hb1 with rfl | rfl <;> rfl) hfret (specMap_get_of_perm_sorted hsorted6 hperm6 (by simp)) hwf_ret)
  inext; isplitl [Hun_ret]; { iexact Hun_ret }; iintro Hpret
  let frEnd : StackFrame (BasicMem T) := { frAss with next_stmt := frAss.next_stmt + 1 }
  have hfn_end : frEnd.func = func := rfl
  have hperm_end : List.Perm frEnd.locals.entries ((frEnd.func.ret, ret_ptr) :: [(a0, p0)]) := by rw [hfn_end, hret]; exact hperm6
  iapply (sm_return_live hwide κ γt γf TermPost tid _ caller_fr frEnd callers up _ nb ub caller_ret_ptr ret_ptr MiniRust.unitTy unitValue
    id_ret Size.ZERO Align.ONE [(a0, p0)] emp hbb1 (by rcases hb1 with rfl | rfl <;> rfl) rfl rfl (by rw [hfn_end, hret]; exact hfret) hsorted6 hperm_end hprov_ret hlay_u hwf_ret hd_u)
  isplitr; { itrivial }; isplitl [Htok_ret]; { iexact Htok_ret }; isplitl [Hpret]; { iexact Hpret }
  isplitl [Htok0 Hp0]; { dsimp only [listSep]; isplitl [Htok0 Hp0]; { rw [hfn_end]; iapply (live_local_slot_res_of_pts pc.env func a0 p0 id0 (Target.ptrSize T) (Target.ptrAlign T) (.Ptr p_gd.ptr) (.Ptr (.Ref .Mutable gdPt)) hfa0 hlay_a0 hprov0); iframe Htok0 Hp0 }; itrivial }
  isplitl [HdstU]; { iexact HdstU }; iintro _ Hpo_f Hc_pts
  iapply Hcont $$ [] [Hgd_pts Hshr Hpu] Hpo_f Hc_pts
  · ipureintro; exact Thread.jumpToBlock_append_singleton callers caller_fr .Enabled up nb
  · dsimp only [spinMutexGuardDropAuthSpec, spinMutexUnsyncSpec]; isplitr [Hpu]
    · isplitr; { ipureintro; rfl }; iframe Hgd_pts Hshr
    · iexact Hpu

theorem spinMutexGuardDrop_wp_lfn_wp (hwide : Target.WidePtrWf T) [hs_T : HiSend H_T]
    (cfg : SpinMutexLayoutCfg T pc H_T) (gcfg : SpinMutexGuardLayoutCfg T cfg) (mode : SpinMutexAtomicMode T)
    (Inv : H_T.HiTy → IProp GF) (γt_canon : LLBCThreadId) (mtxSem : SemTyInterp T GF pc) (br : SpinMutexSemBridge cfg mtxSem)
    {Eff : _root_.ITree.Effect.{0}} [SpinMutexE H_T.HiTy -< Eff] (MSpecs : MagicSpecs GF Eff) (ms : SpinMutexMagicSub GF Eff H_T.HiTy MSpecs)
    (TermPost : TerminationInfo → IProp GF) (func relFn : Function) (relName : FnName) (gdPt lkPt : PointeeInfo)
    (ret a0 t_mtx_ref t_lk_ref t_rel r0 : LocalName) (b0 b1 : BbName) (u1 : Option BbName) (b1_stmts : List Statement)
    (Φ : Unit → IProp GF) (q : Qp) (p_gd p_mtx : MrPlace) (a : SpinMutexId) (u : LLBCVal) (x : H_T.HiTy)
    (hgd_pt_lay : gdPt.layout = .Sized (Target.ptrSize T) (Target.ptrAlign T)) (hgd_pt_inh : gdPt.inhabited = true)
    (hlk_pt_lay : lkPt.layout = .Sized cfg.lkSz cfg.lkAl) (hlk_pt_inh : lkPt.inhabited = true) (hlk_pos : cfg.lkSz.bytesNat > 0)
    (hgd_al : p_gd.aligned = true) (hgd_meta : p_gd.ptr.metadata = none)
    (hal_m : p_mtx.aligned = true) (hmeta_m : p_mtx.ptr.metadata = none) (hpos_m : 0 < p_mtx.ptr.thin_pointer.addr)
    (hal_addr_m : cfg.head.align.isAligned p_mtx.ptr.thin_pointer.addr = true) (hinb_m : SpecInt.inBounds p_mtx.ptr.thin_pointer.addr .Unsigned (Target.ptrSize T) = true)
    (hfit_lk : cfg.off_lk.raw + cfg.lkSz.raw ≤ cfg.head.headSizeAndAlign.1.raw)
    (hinb_off_lk : SpecInt.inBounds cfg.off_lk.bytes .Signed (Target.ptrSize T) = true)
    (hf_lk_inb : SpecInt.inBounds (p_mtx.ptr.thin_pointer.addr + cfg.off_lk.bytes) .Unsigned (Target.ptrSize T) = true)
    (hlk_al_addr : cfg.lkAl.isAligned (p_mtx.ptr.thin_pointer.addr + cfg.off_lk.bytes) = true)
    (hsz_inb_m : SpecInt.inBounds cfg.head.headSizeAndAlign.1.bytes .Signed (Target.ptrSize T) = true)
    (hsz_inb_lk : SpecInt.inBounds cfg.lkSz.bytes .Signed (Target.ptrSize T) = true)
    (hinb_z : SpecInt.inBounds Size.ZERO.bytes .Signed (Target.ptrSize T) = true)
    (hwf : func.Wf T pc.env.prog) (hargs : func.args = [a0]) (hret : func.ret = ret) (hstart : func.start = b0)
    (hdist : t_mtx_ref ≠ ret ∧ t_mtx_ref ≠ a0 ∧ t_lk_ref ≠ ret ∧ t_lk_ref ≠ a0 ∧ t_lk_ref ≠ t_mtx_ref ∧ t_rel ≠ ret ∧ t_rel ≠ a0 ∧ t_rel ≠ t_mtx_ref ∧ t_rel ≠ t_lk_ref)
    (hfret : func.locals.get ret = some MiniRust.unitTy) (hfa0 : func.locals.get a0 = some (.Ptr (.Ref .Mutable gdPt)))
    (hfmtx : func.locals.get t_mtx_ref = some (.Ptr (.Ref .Immutable gcfg.mtxPointee)))
    (hflk : func.locals.get t_lk_ref = some (.Ptr (.Ref .Immutable lkPt))) (hfrel : func.locals.get t_rel = some MiniRust.unitTy)
    (hcompat_lk : checkAbiCompatibility (.Ptr (.Ref .Immutable lkPt)) (.Ptr (.Ref .Immutable lkPt)) = .ret true)
    (hcompat_u : checkAbiCompatibility MiniRust.unitTy MiniRust.unitTy = .ret true)
    (hbb0 : func.blocks.get b0 = some ⟨[.Validate (.Local a0) true, .StorageLive t_mtx_ref, .StorageLive t_lk_ref, .StorageLive t_rel,
        .Assign (.Local t_mtx_ref) (.Load (.Field (.Deref (.Load (.Local a0)) gcfg.guardTy) 0)),
        .Assign (.Local t_lk_ref) (.AddrOf (.Field (.Deref (.Load (.Local t_mtx_ref)) cfg.rty.ty) 0) (.Ref .Immutable lkPt))],
      .Call (.Constant (.FnPointer relName) (.Ptr .FnPtr)) func.calling_convention [.InPlace (.Local t_lk_ref)] (.Local t_rel) (some b1) u1, .Regular⟩)
    (hbb1 : func.blocks.get b1 = some ⟨b1_stmts ++
        [.StorageDead t_rel, .StorageDead t_lk_ref, .StorageDead t_mtx_ref, .Assign (.Local ret) (.Tuple [] MiniRust.unitTy)], .Return, .Regular⟩)
    (hb1 : b1_stmts = [] ∨ b1_stmts = [.Validate (.Local t_rel) false])
    (relPtr : ThinPointer (BasicProvenance Unit))
    (hRelPtr : pc.env.fn_ptrs.get relName = some relPtr) (hRelFrom : (pc.env.fnFromPtr (.Ptr (relPtr.widen none))).run = .ret (.ok relFn))
    (hRelWf : Function.Wf T relFn pc.env.prog) (hRelLoc : relFn.localsValidSize T = true) (hRelConv : func.calling_convention = relFn.calling_convention)
    (hRelRet : relFn.locals.get relFn.ret = some MiniRust.unitTy) (hRelArgs : relFn.args = [r0]) (hRelA0 : relFn.locals.get r0 = some (.Ptr (.Ref .Immutable lkPt)))
    (hRelSpec : ⊢@{IProp GF} lfn_spec pc TermPost relFn (spinMutexReleaseSpec cfg mode Inv γt_canon mtxSem br lkPt q p_mtx a u)) :
    ⊢@{IProp GF} lfn_wp pc TermPost func (spinMutexGuardDropWpSpec cfg gcfg Inv γt_canon mtxSem br gdPt MSpecs TermPost Φ q p_gd p_mtx a u x) := by
  iapply (spinMutexGuardDrop_wp_lfn_wp_of_auth cfg gcfg Inv γt_canon mtxSem br gdPt MSpecs ms TermPost func Φ q p_gd p_mtx a u x)
  exact spinMutexGuardDrop_auth_lfn_wp hwide cfg gcfg mode Inv γt_canon mtxSem br TermPost func relFn relName gdPt lkPt
    ret a0 t_mtx_ref t_lk_ref t_rel r0 b0 b1 u1 b1_stmts q p_gd p_mtx a u x
    hgd_pt_lay hgd_pt_inh hlk_pt_lay hlk_pt_inh hlk_pos hgd_al hgd_meta
    hal_m hmeta_m hpos_m hal_addr_m hinb_m hfit_lk hinb_off_lk hf_lk_inb hlk_al_addr hsz_inb_m hsz_inb_lk hinb_z
    hwf hargs hret hstart hdist hfret hfa0 hfmtx hflk hfrel hcompat_lk hcompat_u hbb0 hbb1 hb1
    relPtr hRelPtr hRelFrom hRelWf hRelLoc hRelConv hRelRet hRelArgs hRelA0 hRelSpec

/-- `NaPool`-absorbing `Auth` `LFnSpec` for `SpinMutexGuard<'a, T>` `drop_glue(*mut self)`
    (deinitializing `p_gd` to `live_place_pts_uninit T pc.env p_gd (.own 1) gcfg.guardTy`). -/
noncomputable def spinMutexGuardDropGlueAuthSpec (cfg : SpinMutexLayoutCfg T pc H_T) (gcfg : SpinMutexGuardLayoutCfg T cfg)
    (Inv : H_T.HiTy → IProp GF) (γt_canon : LLBCThreadId) (mtxSem : SemTyInterp T GF pc) (br : SpinMutexSemBridge cfg mtxSem)
    (q : Qp) (p_gd p_mtx : MrPlace) (a : SpinMutexId) (u : LLBCVal) (x : H_T.HiTy) : LFnSpec GF :=
  spinMutexUnsyncSpec
    (fun γt args => iprop(⌜args = [(.Ptr p_gd.ptr, .Ptr (.Raw .None))]⌝ ∗
      live_place_pts T pc.env p_gd (.own 1) (.Tuple [.Ptr p_mtx.ptr]) gcfg.guardTy ∗
      live_place_inbounds T p_gd (Target.ptrSize T) ∗
      spinMutexGuardRel cfg Inv γt_canon γt q a u p_mtx x (.Tuple [.Ptr p_mtx.ptr])))
    (fun γt rv => iprop(⌜rv = unitValue⌝ ∗
      live_place_pts_uninit T pc.env p_gd (.own 1) gcfg.guardTy ∗
      (spinMutexHiTyRelWithSem cfg Inv γt_canon mtxSem br).shrHiPlace γt q p_mtx a () u))

/-- Consuming-polarity `wpWith` `LFnSpec` for `SpinMutexGuard` `drop_glue` (`SpinMutexMagicSub` / `dropGlueFnSpec`). -/
noncomputable def spinMutexGuardDropGlueWpSpec (cfg : SpinMutexLayoutCfg T pc H_T) (gcfg : SpinMutexGuardLayoutCfg T cfg)
    (Inv : H_T.HiTy → IProp GF) (γt_canon : LLBCThreadId) (mtxSem : SemTyInterp T GF pc) (br : SpinMutexSemBridge cfg mtxSem)
    {Eff : _root_.ITree.Effect.{0}} [SpinMutexE H_T.HiTy -< Eff] (MSpecs : MagicSpecs GF Eff) (TermPost : TerminationInfo → IProp GF)
    (Φ : Unit → IProp GF) (q : Qp) (p_gd p_mtx : MrPlace) (a : SpinMutexId) (u : LLBCVal) (x : H_T.HiTy) : LFnSpec GF :=
  spinMutexUnsyncSpec
    (fun γt args => iprop(⌜args = [(.Ptr p_gd.ptr, .Ptr (.Raw .None))]⌝ ∗
      live_place_pts T pc.env p_gd (.own 1) (.Tuple [.Ptr p_mtx.ptr]) gcfg.guardTy ∗
      live_place_inbounds T p_gd (Target.ptrSize T) ∗
      spinMutexGuardRel cfg Inv γt_canon γt q a u p_mtx x (.Tuple [.Ptr p_mtx.ptr]) ∗
      wpWith MSpecs ⊤ TermPost (spin_mutex_guard_drop_itree (Eff := Eff) ⟨a.mutexId, x⟩) Φ))
    (fun γt rv => iprop(⌜rv = unitValue⌝ ∗
      live_place_pts_uninit T pc.env p_gd (.own 1) gcfg.guardTy ∗
      (spinMutexHiTyRelWithSem cfg Inv γt_canon mtxSem br).shrHiPlace γt q p_mtx a () u ∗ Φ ()))

theorem spinMutexGuardDropGlue_wp_lfn_wp_of_auth (cfg : SpinMutexLayoutCfg T pc H_T) (gcfg : SpinMutexGuardLayoutCfg T cfg)
    (Inv : H_T.HiTy → IProp GF) (γt_canon : LLBCThreadId) (mtxSem : SemTyInterp T GF pc) (br : SpinMutexSemBridge cfg mtxSem)
    {Eff : _root_.ITree.Effect.{0}} [SpinMutexE H_T.HiTy -< Eff] (MSpecs : MagicSpecs GF Eff) (ms : SpinMutexMagicSub GF Eff H_T.HiTy MSpecs)
    (TermPost : TerminationInfo → IProp GF) (func : Function) (Φ : Unit → IProp GF)
    (q : Qp) (p_gd p_mtx : MrPlace) (a : SpinMutexId) (u : LLBCVal) (x : H_T.HiTy) :
    lfn_wp pc TermPost func (spinMutexGuardDropGlueAuthSpec cfg gcfg Inv γt_canon mtxSem br q p_gd p_mtx a u x) ⊢@{IProp GF}
      lfn_wp pc TermPost func (spinMutexGuardDropGlueWpSpec cfg gcfg Inv γt_canon mtxSem br MSpecs TermPost Φ q p_gd p_mtx a u x) := by
  refine lfn_wp_spinMutex_frame_fupd pc TermPost func _ _ (fun _ => Φ ()) ?_ ?_
  · intro γt args; dsimp only [spinMutexGuardDropGlueWpSpec, spinMutexGuardDropGlueAuthSpec, spinMutexUnsyncSpec]
    iintro ⟨⟨%ha, Hpts, #Hinb, Hgd, Hwp⟩, Hpu⟩
    imod (wpWith_spin_mutex_guard_drop_consume ms ⟨a.mutexId, x⟩ Φ) $$ Hwp with HΦ; imodintro; isplitr [HΦ]
    · isplitl [Hpts Hgd]; { isplitr; { ipureintro; exact ha }; isplitl [Hpts]; { iexact Hpts }; isplitr; { iexact Hinb }; iexact Hgd }; iexact Hpu
    · iexact HΦ
  · intro γt rv; dsimp only [spinMutexGuardDropGlueWpSpec, spinMutexGuardDropGlueAuthSpec, spinMutexUnsyncSpec]
    iintro ⟨⟨⟨%hrv, Hun, Hshr⟩, Hpu⟩, HΦ⟩; imodintro; isplitr [Hpu]
    · isplitr; { ipureintro; exact hrv }; iframe Hun Hshr HΦ
    · iexact Hpu

/-- `lfn_wp` verification of `SpinMutexGuard<'a, T>` `drop_glue(*mut self)` delegating to `Drop::drop(&mut *self)`
    and deinitializing `p_gd` to `live_place_pts_uninit`. -/
theorem spinMutexGuardDropGlue_auth_lfn_wp (hwide : Target.WidePtrWf T)
    (cfg : SpinMutexLayoutCfg T pc H_T) (gcfg : SpinMutexGuardLayoutCfg T cfg)
    (Inv : H_T.HiTy → IProp GF) (γt_canon : LLBCThreadId) (mtxSem : SemTyInterp T GF pc) (br : SpinMutexSemBridge cfg mtxSem)
    (TermPost : TerminationInfo → IProp GF) (func dropFn : Function) (dropName : FnName) (gdPt : PointeeInfo)
    (ret a0 t_ref t_u d0 : LocalName) (b0 b1 : BbName) (u1 : Option BbName) (b1_stmts : List Statement)
    (q : Qp) (p_gd p_mtx : MrPlace) (a : SpinMutexId) (u : LLBCVal) (x : H_T.HiTy)
    (hgd_pt_lay : gdPt.layout = .Sized (Target.ptrSize T) (Target.ptrAlign T)) (hgd_pt_inh : gdPt.inhabited = true)
    (hgd_al : p_gd.aligned = true) (hgd_meta : p_gd.ptr.metadata = none) (hgd_nz : p_gd.ptr.thin_pointer.addr ≠ 0)
    (hsz_inb_ptr : SpecInt.inBounds (Target.ptrSize T).bytes .Signed (Target.ptrSize T) = true)
    (hwf : func.Wf T pc.env.prog) (hargs : func.args = [a0]) (hret : func.ret = ret) (hstart : func.start = b0)
    (hdist : t_ref ≠ ret ∧ t_ref ≠ a0 ∧ t_u ≠ ret ∧ t_u ≠ a0 ∧ t_u ≠ t_ref)
    (hfret : func.locals.get ret = some MiniRust.unitTy) (hfa0 : func.locals.get a0 = some (.Ptr (.Raw .None)))
    (hfref : func.locals.get t_ref = some (.Ptr (.Ref .Mutable gdPt))) (hfu : func.locals.get t_u = some MiniRust.unitTy)
    (hcompat_ref : checkAbiCompatibility (.Ptr (.Ref .Mutable gdPt)) (.Ptr (.Ref .Mutable gdPt)) = .ret true)
    (hcompat_u : checkAbiCompatibility MiniRust.unitTy MiniRust.unitTy = .ret true)
    (hbb0 : func.blocks.get b0 = some ⟨[.Validate (.Local a0) true, .StorageLive t_ref, .StorageLive t_u,
        .Assign (.Local t_ref) (.AddrOf (.Deref (.Load (.Local a0)) gcfg.guardTy) (.Ref .Mutable gdPt))],
      .Call (.Constant (.FnPointer dropName) (.Ptr .FnPtr)) func.calling_convention [.InPlace (.Local t_ref)] (.Local t_u) (some b1) u1, .Regular⟩)
    (hbb1 : func.blocks.get b1 = some ⟨b1_stmts ++ [.StorageDead t_u, .StorageDead t_ref, .Assign (.Local ret) (.Tuple [] MiniRust.unitTy)], .Return, .Regular⟩)
    (hb1 : b1_stmts = [] ∨ b1_stmts = [.Validate (.Local t_u) false])
    (dropPtr : ThinPointer (BasicProvenance Unit))
    (hDropPtr : pc.env.fn_ptrs.get dropName = some dropPtr) (hDropFrom : (pc.env.fnFromPtr (.Ptr (dropPtr.widen none))).run = .ret (.ok dropFn))
    (hDropWf : Function.Wf T dropFn pc.env.prog) (hDropLoc : dropFn.localsValidSize T = true) (hDropConv : func.calling_convention = dropFn.calling_convention)
    (hDropRet : dropFn.locals.get dropFn.ret = some MiniRust.unitTy) (hDropArgs : dropFn.args = [d0]) (hDropA0 : dropFn.locals.get d0 = some (.Ptr (.Ref .Mutable gdPt)))
    (hDropSpec : ⊢@{IProp GF} lfn_spec pc TermPost dropFn (spinMutexGuardDropAuthSpec cfg gcfg Inv γt_canon mtxSem br gdPt q p_gd p_mtx a u x)) :
    ⊢@{IProp GF} lfn_wp pc TermPost func (spinMutexGuardDropGlueAuthSpec cfg gcfg Inv γt_canon mtxSem br q p_gd p_mtx a u x) := by
  have hwf_ret := (Function.wf_locals_get hwf hfret).1; have hwf_a0 := (Function.wf_locals_get hwf hfa0).1
  have hwf_ref := (Function.wf_locals_get hwf hfref).1; have hwf_u := (Function.wf_locals_get hwf hfu).1
  have hlay_raw : (Ty.Ptr (.Raw .None)).layout? T = some (.Sized (Target.ptrSize T) (Target.ptrAlign T)) := rfl
  have hmk_gd : (PtrType.Ref .Mutable gdPt).metaKind = .None := by simp [PtrType.metaKind, LayoutStrategy.metaKind, hgd_pt_lay]
  have hlay_ref : (Ty.Ptr (.Ref .Mutable gdPt)).layout? T = some (.Sized (Target.ptrSize T) (Target.ptrAlign T)) := by unfold Ty.layout?; simp [hmk_gd]
  have hlay_u : MiniRust.unitTy.layout? T = some (.Sized Size.ZERO Align.ONE) := rfl
  have hsz_ptr := ty_wf_layout_sized_validSize T pc.env.prog (.Ptr (.Raw .None)) _ _ hwf_a0 hlay_raw
  have hsz_u := ty_wf_layout_sized_validSize T pc.env.prog MiniRust.unitTy _ _ hwf_ret hlay_u
  have hno_raw : (Ty.Ptr (.Raw .None)).hasNoSafePtrs = true := by simp [Ty.hasNoSafePtrs, PtrType.safePointee]
  have hno_u : MiniRust.unitTy.hasNoSafePtrs = true := by simp [MiniRust.unitTy, Ty.hasNoSafePtrs, Ty.hasNoSafePtrsFields]
  refine sm_enter_1arg TermPost func ret a0 b0 (.Ptr (.Raw .None)) MiniRust.unitTy (Target.ptrSize T) Size.ZERO (Target.ptrAlign T) Align.ONE
    (.Ptr p_gd.ptr) (spinMutexGuardDropGlueAuthSpec cfg gcfg Inv γt_canon mtxSem br q p_gd p_mtx a u x)
    (fun γt => iprop(live_place_pts T pc.env p_gd (.own 1) (.Tuple [.Ptr p_mtx.ptr]) gcfg.guardTy ∗
      live_place_inbounds T p_gd (Target.ptrSize T) ∗
      spinMutexGuardRel cfg Inv γt_canon γt q a u p_mtx x (.Tuple [.Ptr p_mtx.ptr]) ∗ NaPool γt (↑unsyncN)))
    hargs hret hstart hfret hfa0 hlay_raw hlay_u (fun γt args => by
      dsimp only [spinMutexGuardDropGlueAuthSpec, spinMutexUnsyncSpec]
      iintro ⟨⟨%ha, Hp, #Hi, Hg⟩, Hpu⟩; isplitr; { ipureintro; exact ha }; iframe Hp Hi Hg Hpu) ?_
  intro γt γf F tid callers caller_fr nb ub caller_ret_ptr up fr_locals ret_ptr p0 id_ret id0 hprov_ret hprov0 hsorted hperm0
  iintro ⟨⟨Hgd_pts, #Hinb_gd, Hgd, Hpu⟩, Htok_ret, Hun_ret, Htok0, Hp0, HdstU, Hcont⟩
  icases live_place_pts_extract_val_valid pc.env { ptr := p0.widen none, aligned := true } (.own 1) (.Ptr p_gd.ptr) (.Ptr (.Raw .None)) $$ Hp0 with ⟨Hp0, #Hv_raw⟩
  icases (show val_valid T pc.env (.Ptr p_gd.ptr) (.Ptr (.Raw .None)) ⊢@{IProp GF}
      ⌜SpecInt.inBounds p_gd.ptr.thin_pointer.addr .Unsigned (Target.ptrSize T) = true⌝ from by
    unfold val_valid ptr_valid; iintro ⟨%hi, _⟩; ipureintro; exact hi) $$ Hv_raw with %hg_inb
  have hgd_pos : 0 < p_gd.ptr.thin_pointer.addr := by
    have hpos_sz : 0 < (Target.ptrSize T).raw := specInt_inBounds_pos_raw hsz_inb_ptr
    have hle := ((specInt_inBounds_unsigned_iff hpos_sz).mp hg_inb).1
    exact ((Int.le_iff_lt_or_eq).mp hle).resolve_right hgd_nz.symm
  icases live_place_pts_extract_layout pc.env p_gd (.own 1) (.Tuple [.Ptr p_mtx.ptr]) gcfg.guardTy $$ Hgd_pts with
    ⟨%szg, %alg, %⟨hlg, _, hgd_al_raw, _⟩, Hgd_pts⟩
  have hgd_al_addr : (Target.ptrAlign T).isAligned p_gd.ptr.thin_pointer.addr = true := by
    rw [gcfg.hguard_lay] at hlg; cases hlg; exact hgd_al_raw
  let κ := InstCtx.empty (T := T) (GF := GF) (pc := pc) (sem := SemCtx.empty)
  let fr0 : StackFrame (BasicMem T) := ⟨func, fr_locals, .BackToCaller (some nb) ub caller_ret_ptr, b0, 0, ()⟩
  have hd_raw : (iprop(emp) : IProp GF) ⊢ WPi (embedLangStep tid (pc.env.checkValueDerefLang (.Ptr p_gd.ptr) (.Ptr (.Raw .None))).run) @>
      langH T (threadWP pc.env TermPost) NoErrPost; ⊤ {{ fun () => emp }} := by
    iintro _; iapply (iwp_checkValueDerefLang_of_noSafePtrs (threadWP pc.env TermPost) NoErrPost tid (Ms := ⊤) pc.env (.Ptr p_gd.ptr) (.Ptr (.Raw .None)) hno_raw)
    unfold val_valid ptr_valid PtrType.safePointee; isplitr; { ipureintro; exact hg_inb }; isplitr; { ipureintro; simp [PtrType.metaKind, hgd_meta] }; itrivial
  have hd_u : (iprop(emp) : IProp GF) ⊢ WPi (embedLangStep tid (pc.env.checkValueDerefLang unitValue MiniRust.unitTy).run) @>
      langH T (threadWP pc.env TermPost) NoErrPost; ⊤ {{ fun () => emp }} := by
    iintro _; iapply (iwp_checkValueDerefLang_of_noSafePtrs (threadWP pc.env TermPost) NoErrPost tid (Ms := ⊤) pc.env unitValue MiniRust.unitTy hno_u)
    unfold unitValue MiniRust.unitTy val_valid tuple_fields_valid; isplitr; { ipureintro; rfl }; itrivial
  -- 1. Validate a0, StorageLive t_ref, t_u
  iapply (sm_lcfg_validate hwide κ γt γf TermPost tid _ (callers ++ [caller_fr]) fr0 up _ a0 true (.Ptr (.Raw .None)) p0 (.Ptr p_gd.ptr) iprop(emp)
    hbb0 rfl rfl hfa0 (specMap_get_of_perm_sorted hsorted hperm0 (by simp)) hwf_a0 hd_raw)
  inext; isplitl [Hp0]; { iexact Hp0 }; isplitr; { itrivial }; iintro Hp0 _; rw [show fr0.next_stmt + 1 = 1 from rfl]
  have hnone1 : fr0.locals.get t_ref = none := specMap_get_none_of_perm_not_mem hsorted hperm0 (fun _ hm => by simp [hdist.1, hdist.2.1] at hm)
  iapply (sm_lcfg_storageLive κ γt γf TermPost tid _ (callers ++ [caller_fr]) { fr0 with next_stmt := 1 } up _ t_ref (.Ptr (.Ref .Mutable gdPt)) (Target.ptrSize T) (Target.ptrAlign T) hbb0 rfl rfl hfref hlay_ref hnone1 hsz_ptr hsorted)
  inext; iintro %id_rf %addr_rf %⟨_, _, _, hsorted1, hperm1⟩ Htok_rf Hun_rf; rw [show ({ fr0 with next_stmt := 1 } : StackFrame (BasicMem T)).next_stmt + 1 = 2 from rfl]
  let p_rf : ThinPointer (BasicProvenance Unit) := { addr := addr_rf, provenance := some (id_rf, ()) }
  have hpr_rf : p_rf.provenance = some (id_rf, ()) := rfl
  have hperm1' : (fr0.locals.insertOnly t_ref p_rf).entries.Perm [(t_ref, p_rf), (ret, ret_ptr), (a0, p0)] := hperm1.trans (List.Perm.cons _ hperm0)
  have hnone2 : (fr0.locals.insertOnly t_ref p_rf).get t_u = none := specMap_get_none_of_perm_not_mem hsorted1 hperm1' (fun _ hm => by simp [hdist.2.2.1, hdist.2.2.2.1, hdist.2.2.2.2] at hm)
  iapply (sm_lcfg_storageLive κ γt γf TermPost tid _ (callers ++ [caller_fr]) { fr0 with locals := fr0.locals.insertOnly t_ref p_rf, next_stmt := 2 } up _ t_u MiniRust.unitTy Size.ZERO Align.ONE hbb0 rfl rfl hfu hlay_u hnone2 hsz_u hsorted1)
  inext; iintro %id_u %addr_u %⟨_, _, _, hsorted2, hperm2⟩ Htok_u Hun_u; rw [show ({ fr0 with locals := fr0.locals.insertOnly t_ref p_rf, next_stmt := 2 } : StackFrame (BasicMem T)).next_stmt + 1 = 3 from rfl]
  let p_u : ThinPointer (BasicProvenance Unit) := { addr := addr_u, provenance := some (id_u, ()) }
  let locs2 := (fr0.locals.insertOnly t_ref p_rf).insertOnly t_u p_u
  have hperm2' : locs2.entries.Perm [(t_u, p_u), (t_ref, p_rf), (ret, ret_ptr), (a0, p0)] := hperm2.trans (List.Perm.cons _ hperm1')
  -- 2. t_ref := &mut (*a0 : Guard)
  let D_gd : IProp GF := iprop(live_place_pts T pc.env p_gd (.own 1) (.Tuple [.Ptr p_mtx.ptr]) gcfg.guardTy ∗ live_place_inbounds T p_gd (Target.ptrSize T))
  iapply (sm_lcfg_assign_addrOf_deref_raw_to_ref_local_uninit hwide κ γt γf TermPost tid _ (callers ++ [caller_fr]) { fr0 with locals := locs2, next_stmt := 3 } up _ t_ref a0 gcfg.guardTy .Mutable gdPt
    (Target.ptrSize T) (Target.ptrAlign T) p_rf p0 p_gd D_gd
    hbb0 rfl rfl hfref (specMap_get_of_perm_sorted hsorted2 hperm2' (by simp)) hfa0 (specMap_get_of_perm_sorted hsorted2 hperm2' (by simp)) hwf_ref hwf_a0
    gcfg.hguard_lay hgd_pt_lay hgd_pt_inh hsz_inb_ptr hgd_meta hgd_al hgd_pos hgd_al_addr hg_inb
    (sm_guard_ptr_inbounds_vs cfg gcfg p_gd p_mtx))
  inext; isplitl [Hun_rf]; { iexact Hun_rf }; isplitl [Hp0]; { iexact Hp0 }; isplitl [Hgd_pts]; { dsimp only [D_gd]; isplitl [Hgd_pts]; { iexact Hgd_pts }; iexact Hinb_gd }
  iintro Hpt_rf Hp0 ⟨Hgd_pts, _⟩; rw [show ({ fr0 with locals := locs2, next_stmt := 3 } : StackFrame (BasicMem T)).next_stmt + 1 = 4 from rfl]
  -- 3. Call dropFn [t_ref] -> t_u
  have hd_ref : D_gd ⊢ WPi (embedLangStep tid (pc.env.checkValueDerefLang (.Ptr p_gd.ptr) (.Ptr (.Ref .Mutable gdPt))).run) @>
      langH T (threadWP pc.env TermPost) NoErrPost; ⊤ {{ fun () => D_gd }} := by
    refine iwp_checkValueDerefLang_ptr_inbounds_vs (threadWP pc.env TermPost) NoErrPost tid (Ms := ⊤) (E := ⊤) pc.env p_gd.ptr (.Ref .Mutable gdPt) gdPt (Target.ptrSize T) _ _ rfl (by rw [hgd_pt_lay, hgd_meta]; rfl) ?_
    iintro HD; icases sm_guard_ptr_inbounds_vs cfg gcfg p_gd p_mtx $$ HD with ⟨%dq, Hpi, Hbk⟩
    imodintro; iexists dq; isplitl [Hpi]; { iexact Hpi }; iintro Hpi'; imodintro; iapply Hbk $$ Hpi'
  iapply (sm_lcfg_call_1arg_live hwide κ γt γf TermPost tid _ (callers ++ [caller_fr]) { fr0 with locals := locs2, next_stmt := 4 } up _ dropName dropFn dropPtr t_ref t_u d0
    (.Ptr (.Ref .Mutable gdPt)) (.Ptr (.Ref .Mutable gdPt)) MiniRust.unitTy MiniRust.unitTy p_rf p_u (.Ptr p_gd.ptr) b1 u1
    (spinMutexGuardDropAuthSpec cfg gcfg Inv γt_canon mtxSem br gdPt q p_gd p_mtx a u x)
    D_gd (iprop(spinMutexGuardRel cfg Inv γt_canon γt q a u p_mtx x (.Tuple [.Ptr p_mtx.ptr]) ∗ NaPool γt (↑unsyncN))) iprop(emp)
    hbb0 rfl rfl hfref (specMap_get_of_perm_sorted hsorted2 hperm2' (by simp)) hwf_ref hfu (specMap_get_of_perm_sorted hsorted2 hperm2' (by simp))
    hDropPtr hDropFrom hDropWf hDropLoc hDropConv hDropRet hcompat_u hDropArgs hDropA0 hcompat_ref hd_ref
    (by iintro ⟨⟨Hpts, #Hinb⟩, Hg, Hp⟩; dsimp only [spinMutexGuardDropAuthSpec, spinMutexUnsyncSpec]
        isplitl [Hpts Hg Hp]; { isplitl [Hpts Hg]; { isplitr; { ipureintro; rfl }; isplitl [Hpts]; { iexact Hpts }; isplitr; { iexact Hinb }; iexact Hg }; iexact Hp }; itrivial))
  inext; isplitl [Hun_u]; { iexact Hun_u }; isplitl [Hpt_rf]; { iexact Hpt_rf }
  isplitl [Hgd_pts]; { dsimp only [D_gd]; isplitl [Hgd_pts]; { iexact Hgd_pts }; iexact Hinb_gd }
  isplitr; { iapply hDropSpec }; isplitl [Hgd Hpu]; { iframe Hgd Hpu }
  iintro %rv_d Hpost_d Hun_rf _ Hpt_u; irevert Hpost_d; dsimp only [spinMutexGuardDropAuthSpec, spinMutexUnsyncSpec]; iintro ⟨⟨%hrv_d, Hgd_pts, Hshr⟩, Hpu⟩; subst rv_d
  -- 4. b1: opt validate t_u, StorageDead*, Assign ret := (), deinit p_gd, Return
  let frB1 := ({ fr0 with locals := locs2, next_stmt := 4 } : StackFrame (BasicMem T)).jumpToBlock b1
  have hb1_eq : b1_stmts = if (b1_stmts != []) then [.Validate (.Local t_u) false] else [] := by rcases hb1 with rfl | rfl <;> rfl
  iapply (sm_lcfg_opt_validate hwide κ γt γf TermPost tid _ (callers ++ [caller_fr]) frB1 up (b1_stmts != []) []
      [.StorageDead t_u, .StorageDead t_ref, .Assign (.Local ret) (.Tuple [] MiniRust.unitTy)]
      .Return .Regular t_u MiniRust.unitTy p_u unitValue iprop(emp)
      (by have h := hbb1; rw [hb1_eq] at h; simpa [frB1, StackFrame.jumpToBlock, List.append_assoc] using h) rfl hfu (specMap_get_of_perm_sorted hsorted2 hperm2' (by simp)) hwf_u hd_u)
  isplitl [Hpt_u]; { iexact Hpt_u }; isplitr; { itrivial }; iintro Hpt_u _
  let frD1 : StackFrame (BasicMem T) := { frB1 with next_stmt := ([] : List Statement).length + if (b1_stmts != []) then 1 else 0 }
  iapply (sm_lcfg_storageDead κ γt γf TermPost tid _ (callers ++ [caller_fr]) frD1 up _ t_u MiniRust.unitTy Size.ZERO Align.ONE p_u id_u unitValue
    hbb1 (by rcases hb1 with rfl | rfl <;> rfl) (by rcases hb1 with rfl | rfl <;> rfl) hfu hlay_u hsorted2 (specMap_get_of_perm_sorted hsorted2 hperm2' (by simp)) rfl)
  inext; isplitl [Htok_u]; { iexact Htok_u }; isplitl [Hpt_u]; { iexact Hpt_u }; iintro %locs3 %⟨hsorted3, hperm3_raw⟩
  have hperm3 : locs3.entries.Perm [(t_ref, p_rf), (ret, ret_ptr), (a0, p0)] := (hperm3_raw.symm.trans hperm2').cons_inv
  let frD2 : StackFrame (BasicMem T) := { frD1 with locals := locs3, next_stmt := frD1.next_stmt + 1 }
  iapply (sm_lcfg_storageDead_uninit κ γt γf TermPost tid _ (callers ++ [caller_fr]) frD2 up _ t_ref (.Ptr (.Ref .Mutable gdPt)) (Target.ptrSize T) (Target.ptrAlign T) p_rf id_rf
    hbb1 (by rcases hb1 with rfl | rfl <;> rfl) (by rcases hb1 with rfl | rfl <;> rfl) hfref hlay_ref hsorted3 (specMap_get_of_perm_sorted hsorted3 hperm3 (by simp)) hpr_rf)
  inext; isplitl [Htok_rf]; { iexact Htok_rf }; isplitl [Hun_rf]; { iexact Hun_rf }; iintro %locs4 %⟨hsorted4, hperm4_raw⟩
  have hperm4 : locs4.entries.Perm [(ret, ret_ptr), (a0, p0)] := (hperm4_raw.symm.trans hperm3).cons_inv
  let frAss : StackFrame (BasicMem T) := { frD2 with locals := locs4, next_stmt := frD2.next_stmt + 1 }
  iapply (sm_lcfg_assign_unit_uninit hwide κ γt γf TermPost tid _ (callers ++ [caller_fr]) frAss up _ ret ret_ptr
    hbb1 (by rcases hb1 with rfl | rfl <;> rfl) (by rcases hb1 with rfl | rfl <;> rfl) hfret (specMap_get_of_perm_sorted hsorted4 hperm4 (by simp)) hwf_ret)
  inext; isplitl [Hun_ret]; { iexact Hun_ret }; iintro Hpret
  let frEnd : StackFrame (BasicMem T) := { frAss with next_stmt := frAss.next_stmt + 1 }
  have hfn_end : frEnd.func = func := rfl
  have hperm_end : List.Perm frEnd.locals.entries ((frEnd.func.ret, ret_ptr) :: [(a0, p0)]) := by rw [hfn_end, hret]; exact hperm4
  ihave Hun_gd := live_place_pts_to_uninit pc.env p_gd (.own 1) (.Tuple [.Ptr p_mtx.ptr]) gcfg.guardTy $$ Hgd_pts
  iapply (sm_return_live hwide κ γt γf TermPost tid _ caller_fr frEnd callers up _ nb ub caller_ret_ptr ret_ptr MiniRust.unitTy unitValue
    id_ret Size.ZERO Align.ONE [(a0, p0)] emp hbb1 (by rcases hb1 with rfl | rfl <;> rfl) rfl rfl (by rw [hfn_end, hret]; exact hfret) hsorted4 hperm_end hprov_ret hlay_u hwf_ret hd_u)
  isplitr; { itrivial }; isplitl [Htok_ret]; { iexact Htok_ret }; isplitl [Hpret]; { iexact Hpret }
  isplitl [Htok0 Hp0]; { dsimp only [listSep]; isplitl [Htok0 Hp0]; { rw [hfn_end]; iapply (live_local_slot_res_of_pts pc.env func a0 p0 id0 (Target.ptrSize T) (Target.ptrAlign T) (.Ptr p_gd.ptr) (.Ptr (.Raw .None)) hfa0 hlay_raw hprov0); iframe Htok0 Hp0 }; itrivial }
  isplitl [HdstU]; { iexact HdstU }; iintro _ Hpo_f Hc_pts
  iapply Hcont $$ [] [Hun_gd Hshr Hpu] Hpo_f Hc_pts
  · ipureintro; exact Thread.jumpToBlock_append_singleton callers caller_fr .Enabled up nb
  · dsimp only [spinMutexGuardDropGlueAuthSpec, spinMutexUnsyncSpec]; isplitr [Hpu]
    · isplitr; { ipureintro; rfl }; iframe Hun_gd Hshr
    · iexact Hpu

theorem spinMutexGuardDropGlue_wp_lfn_wp (hwide : Target.WidePtrWf T)
    (cfg : SpinMutexLayoutCfg T pc H_T) (gcfg : SpinMutexGuardLayoutCfg T cfg)
    (Inv : H_T.HiTy → IProp GF) (γt_canon : LLBCThreadId) (mtxSem : SemTyInterp T GF pc) (br : SpinMutexSemBridge cfg mtxSem)
    {Eff : _root_.ITree.Effect.{0}} [SpinMutexE H_T.HiTy -< Eff] (MSpecs : MagicSpecs GF Eff) (ms : SpinMutexMagicSub GF Eff H_T.HiTy MSpecs)
    (TermPost : TerminationInfo → IProp GF) (func dropFn : Function) (dropName : FnName) (gdPt : PointeeInfo)
    (ret a0 t_ref t_u d0 : LocalName) (b0 b1 : BbName) (u1 : Option BbName) (b1_stmts : List Statement)
    (Φ : Unit → IProp GF) (q : Qp) (p_gd p_mtx : MrPlace) (a : SpinMutexId) (u : LLBCVal) (x : H_T.HiTy)
    (hgd_pt_lay : gdPt.layout = .Sized (Target.ptrSize T) (Target.ptrAlign T)) (hgd_pt_inh : gdPt.inhabited = true)
    (hgd_al : p_gd.aligned = true) (hgd_meta : p_gd.ptr.metadata = none) (hgd_nz : p_gd.ptr.thin_pointer.addr ≠ 0)
    (hsz_inb_ptr : SpecInt.inBounds (Target.ptrSize T).bytes .Signed (Target.ptrSize T) = true)
    (hwf : func.Wf T pc.env.prog) (hargs : func.args = [a0]) (hret : func.ret = ret) (hstart : func.start = b0)
    (hdist : t_ref ≠ ret ∧ t_ref ≠ a0 ∧ t_u ≠ ret ∧ t_u ≠ a0 ∧ t_u ≠ t_ref)
    (hfret : func.locals.get ret = some MiniRust.unitTy) (hfa0 : func.locals.get a0 = some (.Ptr (.Raw .None)))
    (hfref : func.locals.get t_ref = some (.Ptr (.Ref .Mutable gdPt))) (hfu : func.locals.get t_u = some MiniRust.unitTy)
    (hcompat_ref : checkAbiCompatibility (.Ptr (.Ref .Mutable gdPt)) (.Ptr (.Ref .Mutable gdPt)) = .ret true)
    (hcompat_u : checkAbiCompatibility MiniRust.unitTy MiniRust.unitTy = .ret true)
    (hbb0 : func.blocks.get b0 = some ⟨[.Validate (.Local a0) true, .StorageLive t_ref, .StorageLive t_u,
        .Assign (.Local t_ref) (.AddrOf (.Deref (.Load (.Local a0)) gcfg.guardTy) (.Ref .Mutable gdPt))],
      .Call (.Constant (.FnPointer dropName) (.Ptr .FnPtr)) func.calling_convention [.InPlace (.Local t_ref)] (.Local t_u) (some b1) u1, .Regular⟩)
    (hbb1 : func.blocks.get b1 = some ⟨b1_stmts ++ [.StorageDead t_u, .StorageDead t_ref, .Assign (.Local ret) (.Tuple [] MiniRust.unitTy)], .Return, .Regular⟩)
    (hb1 : b1_stmts = [] ∨ b1_stmts = [.Validate (.Local t_u) false])
    (dropPtr : ThinPointer (BasicProvenance Unit))
    (hDropPtr : pc.env.fn_ptrs.get dropName = some dropPtr) (hDropFrom : (pc.env.fnFromPtr (.Ptr (dropPtr.widen none))).run = .ret (.ok dropFn))
    (hDropWf : Function.Wf T dropFn pc.env.prog) (hDropLoc : dropFn.localsValidSize T = true) (hDropConv : func.calling_convention = dropFn.calling_convention)
    (hDropRet : dropFn.locals.get dropFn.ret = some MiniRust.unitTy) (hDropArgs : dropFn.args = [d0]) (hDropA0 : dropFn.locals.get d0 = some (.Ptr (.Ref .Mutable gdPt)))
    (hDropSpec : ⊢@{IProp GF} lfn_spec pc TermPost dropFn (spinMutexGuardDropAuthSpec cfg gcfg Inv γt_canon mtxSem br gdPt q p_gd p_mtx a u x)) :
    ⊢@{IProp GF} lfn_wp pc TermPost func (spinMutexGuardDropGlueWpSpec cfg gcfg Inv γt_canon mtxSem br MSpecs TermPost Φ q p_gd p_mtx a u x) := by
  iapply (spinMutexGuardDropGlue_wp_lfn_wp_of_auth cfg gcfg Inv γt_canon mtxSem br MSpecs ms TermPost func Φ q p_gd p_mtx a u x)
  exact spinMutexGuardDropGlue_auth_lfn_wp hwide cfg gcfg Inv γt_canon mtxSem br TermPost func dropFn dropName gdPt
    ret a0 t_ref t_u d0 b0 b1 u1 b1_stmts q p_gd p_mtx a u x
    hgd_pt_lay hgd_pt_inh hgd_al hgd_meta hgd_nz hsz_inb_ptr hwf hargs hret hstart hdist hfret hfa0 hfref hfu hcompat_ref hcompat_u hbb0 hbb1 hb1
    dropPtr hDropPtr hDropFrom hDropWf hDropLoc hDropConv hDropRet hDropArgs hDropA0 hDropSpec

end SpinMutexGuardDropOps

/-! ## Section 5.5: `SpinMutex::get_mut(&mut self)` & `SpinMutex::into_inner(self)` -/

section SpinMutexExclusiveOps

variable {T : Type} [Target T] {GF : BundledGFunctors} {hlc : HasLC} [InvGS_gen hlc GF] [BasicMemGS T GF]
  [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF] [LLBCBaseGS GF]
  {Eff₀ : _root_.ITree.Effect.{0}} {pc : ProgCtx T} {H_T : HiTyRel T GF Eff₀ pc}

omit [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF] in
/-- 0-step `ptr_inbounds_alive` view-shift for `&mut SpinMutex<T>` (`p_mtx`) from `H_mtx.ownHiPlace`. -/
theorem spinMutex_ownHiPlace_ptr_inbounds_vs (cfg : SpinMutexLayoutCfg T pc H_T)
    (Inv : H_T.HiTy → IProp GF) (γt_canon : LLBCThreadId) (mtxSem : SemTyInterp T GF pc) (br : SpinMutexSemBridge cfg mtxSem)
    (γt : LLBCThreadId) (p_mtx : MrPlace) (a : SpinMutexId) (v_mtx : LLBCVal) (hlk_pos : cfg.lkSz.bytesNat > 0) :
    live_place_inbounds T p_mtx cfg.head.headSizeAndAlign.1 -∗
      (spinMutexHiTyRelWithSem cfg Inv γt_canon mtxSem br).ownHiPlace γt p_mtx a v_mtx -∗
      ∃ dq_al : DFrac, ptr_inbounds_alive T p_mtx.ptr.thin_pointer cfg.head.headSizeAndAlign.1.bytes dq_al ∗
        (ptr_inbounds_alive T p_mtx.ptr.thin_pointer cfg.head.headSizeAndAlign.1.bytes dq_al -∗
          (spinMutexHiTyRelWithSem cfg Inv γt_canon mtxSem br).ownHiPlace γt p_mtx a v_mtx) := by
  unfold HiTyRel.ownHiPlace; dsimp only [spinMutexHiTyRelWithSem]
  iintro #Hinb ⟨Hown, Hpl⟩
  icases (show spinMutexOwnRel cfg Inv γt_canon γt a v_mtx ⊢@{IProp GF} ∃ bs_lk bs_dt,
      ⌜v_mtx = mkSpinMutexOwn cfg.lkWrapped cfg.dtWrapped a.cid_lk bs_lk a.cid_dt bs_dt⌝ ∗
      spinMutexOwnRel cfg Inv γt_canon γt a v_mtx from by
    unfold spinMutexOwnRel; iintro ⟨%b0, %bs_lk, %bs_dt, %mv_dt, %inner_mv, %⟨hv, hlk, huc⟩, #Hinv0, Hrest⟩
    iexists bs_lk, bs_dt; isplitr; { ipureintro; exact hv }
    iexists b0, bs_lk, bs_dt, mv_dt, inner_mv; isplitr; { ipureintro; exact ⟨hv, hlk, huc⟩ }; iframe Hinv0 Hrest) $$ Hown with ⟨%bs_lk, %bs_dt, %hv, Hown⟩
  subst hv
  ihave Hsem := (br.ownPlace_iff γt p_mtx (mkSpinMutexOwn cfg.lkWrapped cfg.dtWrapped a.cid_lk bs_lk a.cid_dt bs_dt)).mp $$ Hpl
  irevert Hsem; rw [spinMutexSemOwnPlace_mk]; iintro ⟨%id_m, %off_m, #Hm_m, Hlk_own, Hdt_own, Hgaps⟩
  icases (ucFieldOwnPlace_iff_raw cfg.lkWrapped pc cfg.lkTy cfg.lkInnerTy cfg.lkSz cfg.lkAl cfg.hlk_lay cfg.hlk_inner_lay (placeOffset p_mtx cfg.off_lk) a.cid_lk bs_lk).mp $$ Hlk_own with
    ⟨%hlen_lk, Hraw_lk, Hla, Hlp⟩
  icases (live_place_pts_raw_to_raw_and_alive pc.env (placeOffset p_mtx cfg.off_lk) (.own 1) bs_lk cfg.lkTy cfg.lkSz cfg.lkAl cfg.hlk_lay hlk_pos).mp $$ Hraw_lk with
    ⟨%id_l, %k_l, %ba_l, %asz_l, %aal_l, %⟨hprov_l, hasz_l⟩, #Hi_l, Hraw_lk_p, Hal_l⟩
  have hprov_m : p_mtx.ptr.thin_pointer.provenance = some (id_l, ()) := by simpa [placeOffset_provenance] using hprov_l
  have hal_fwd : alloc_alive (T := T) id_l k_l asz_l (scaleDFrac (.own 1) (qpMulNat cfg.lkSz.bytesNat hlk_pos (qp_nat_inv_default asz_l.bytesNat))) ⊢@{IProp GF}
      alloc_alive_nat (GF := GF) T id_l k_l asz_l (.own 1) (qp_nat_inv asz_l.bytesNat hasz_l) cfg.lkSz.bytesNat := by
    rw [(alloc_alive_nat_pos id_l k_l asz_l (.own 1) (qp_nat_inv asz_l.bytesNat hasz_l) cfg.lkSz.bytesNat hlk_pos).to_eq, qp_nat_inv_default_pos asz_l.bytesNat hasz_l]
  ihave Hal_nat := hal_fwd $$ Hal_l
  icases ptr_inbounds_alive_of_inbounds_and_alloc_alive_nat p_mtx cfg.head.headSizeAndAlign.1 cfg.lkSz id_l k_l ba_l asz_l aal_l (.own 1) hprov_m hlk_pos hasz_l $$ Hinb Hi_l Hal_nat with
    ⟨%dq_al, Hpi, Hpi_back⟩
  iexists dq_al; isplitl [Hpi]; { iexact Hpi }; iintro Hpi'
  ihave Hal_nat' := Hpi_back $$ Hpi'
  have hal_bwd : alloc_alive_nat (GF := GF) T id_l k_l asz_l (.own 1) (qp_nat_inv asz_l.bytesNat hasz_l) cfg.lkSz.bytesNat ⊢@{IProp GF}
      alloc_alive (T := T) id_l k_l asz_l (scaleDFrac (.own 1) (qpMulNat cfg.lkSz.bytesNat hlk_pos (qp_nat_inv_default asz_l.bytesNat))) := by
    rw [(alloc_alive_nat_pos id_l k_l asz_l (.own 1) (qp_nat_inv asz_l.bytesNat hasz_l) cfg.lkSz.bytesNat hlk_pos).to_eq, qp_nat_inv_default_pos asz_l.bytesNat hasz_l]
  ihave Hal_l' := hal_bwd $$ Hal_nat'
  ihave Hraw_lk' : live_place_pts_raw T pc.env (placeOffset p_mtx cfg.off_lk) (.own 1) bs_lk cfg.lkTy $$ [Hraw_lk_p Hal_l']
  · iapply (live_place_pts_raw_to_raw_and_alive pc.env (placeOffset p_mtx cfg.off_lk) (.own 1) bs_lk cfg.lkTy cfg.lkSz cfg.lkAl cfg.hlk_lay hlk_pos).mpr
    iexists id_l, k_l, ba_l, asz_l, aal_l; isplitr; { ipureintro; exact ⟨hprov_l, hasz_l⟩ }; iframe Hi_l Hraw_lk_p Hal_l'
  ihave Hlk_own' : ucFieldOwnPlace cfg.lkWrapped pc cfg.lkTy cfg.lkInnerTy cfg.lkSz (placeOffset p_mtx cfg.off_lk) (wrapUcOwn cfg.lkWrapped a.cid_lk bs_lk) $$ [Hraw_lk' Hla Hlp]
  · iapply (ucFieldOwnPlace_iff_raw cfg.lkWrapped pc cfg.lkTy cfg.lkInnerTy cfg.lkSz cfg.lkAl cfg.hlk_lay cfg.hlk_inner_lay (placeOffset p_mtx cfg.off_lk) a.cid_lk bs_lk).mpr
    isplitr; { ipureintro; exact hlen_lk }; iframe Hraw_lk' Hla Hlp
  isplitl [Hown]; { iexact Hown }
  iapply (br.ownPlace_iff γt p_mtx _).mpr; rw [spinMutexSemOwnPlace_mk]; iexists id_m, off_m; isplitr; { iexact Hm_m }; iframe Hlk_own' Hdt_own Hgaps

/-- `NaPool`-absorbing `Auth` `LFnSpec` for `SpinMutex::get_mut(&'a mut self) -> &'a mut T`. -/
noncomputable def spinMutexGetMutAuthSpec (cfg : SpinMutexLayoutCfg T pc H_T) (gcfg : SpinMutexGuardLayoutCfg T cfg)
    (Inv : H_T.HiTy → IProp GF) (γt_canon : LLBCThreadId) (mtxSem : SemTyInterp T GF pc) (br : SpinMutexSemBridge cfg mtxSem)
    (p_mtx : MrPlace) (a : SpinMutexId) (v_mtx : LLBCVal) : LFnSpec GF :=
  spinMutexUnsyncSpec
    (fun γt args => iprop(⌜args = [(.Ptr p_mtx.ptr, .Ptr (.Ref .Mutable gcfg.mtxPointee))]⌝ ∗
      (spinMutexHiTyRelWithSem cfg Inv γt_canon mtxSem br).ownHiPlace γt p_mtx a v_mtx ∗
      live_place_inbounds T p_mtx cfg.head.headSizeAndAlign.1))
    (fun γt rv => iprop(∃ (x : H_T.HiTy) (v_dt : LLBCVal),
      ⌜rv = .Ptr (placeOffset p_mtx cfg.off_dt).ptr⌝ ∗
      H_T.ownHiPlace γt (placeOffset p_mtx cfg.off_dt) x v_dt ∗
      live_place_inbounds T (placeOffset p_mtx cfg.off_dt) cfg.dtSz ∗ Inv x ∗
      (∀ (x_new : H_T.HiTy) (v_dt_new : LLBCVal),
        H_T.ownHiPlace γt (placeOffset p_mtx cfg.off_dt) x_new v_dt_new -∗ Inv x_new ={⊤}=∗
        ∃ v_mtx_new, (spinMutexHiTyRelWithSem cfg Inv γt_canon mtxSem br).ownHiPlace γt p_mtx a v_mtx_new)))

/-- Consuming-polarity backward-closure-ready `wpWith` `LFnSpec` for `SpinMutex::get_mut(&'a mut self) -> &'a mut T`,
    with consuming-polarity `wpWith` both at entry and in the region-ending continuation wand (`SpinMutexE.release`). -/
noncomputable def spinMutexGetMutHiBackWpSpec (cfg : SpinMutexLayoutCfg T pc H_T) (gcfg : SpinMutexGuardLayoutCfg T cfg)
    (Inv : H_T.HiTy → IProp GF) (γt_canon : LLBCThreadId) (mtxSem : SemTyInterp T GF pc) (br : SpinMutexSemBridge cfg mtxSem)
    {Eff : _root_.ITree.Effect.{0}} [SpinMutexE H_T.HiTy -< Eff] (MSpecs : MagicSpecs GF Eff) (TermPost : TerminationInfo → IProp GF)
    (Φ : (H_T.HiTy × (H_T.HiTy → _root_.ITree.ITree (termE ⊕ₑ Eff) Unit)) → IProp GF)
    (p_mtx : MrPlace) (a : SpinMutexId) (v_mtx : LLBCVal) : LFnSpec GF :=
  spinMutexUnsyncSpec
    (fun γt args => iprop(⌜args = [(.Ptr p_mtx.ptr, .Ptr (.Ref .Mutable gcfg.mtxPointee))]⌝ ∗
      (spinMutexHiTyRelWithSem cfg Inv γt_canon mtxSem br).ownHiPlace γt p_mtx a v_mtx ∗
      live_place_inbounds T p_mtx cfg.head.headSizeAndAlign.1 ∗
      wpWith MSpecs ⊤ TermPost (spin_mutex_get_mut_back_closure_itree (Eff := Eff) a.mutexId) Φ))
    (fun γt rv => iprop(∃ (x : H_T.HiTy) (v_dt : LLBCVal),
      ⌜rv = .Ptr (placeOffset p_mtx cfg.off_dt).ptr⌝ ∗
      H_T.ownHiPlace γt (placeOffset p_mtx cfg.off_dt) x v_dt ∗
      live_place_inbounds T (placeOffset p_mtx cfg.off_dt) cfg.dtSz ∗ Inv x ∗
      Φ (x, fun x_new => spin_mutex_get_mut_back_itree (Eff := Eff) a.mutexId x_new) ∗
      (∀ (x_new : H_T.HiTy) (v_dt_new : LLBCVal) (Ψ_back : Unit → IProp GF),
        H_T.ownHiPlace γt (placeOffset p_mtx cfg.off_dt) x_new v_dt_new -∗ Inv x_new -∗
        wpWith MSpecs ⊤ TermPost (SpinMutexE.release (Eff := termE ⊕ₑ Eff) a.mutexId x_new) Ψ_back ={⊤}=∗
        (∃ v_mtx_new, (spinMutexHiTyRelWithSem cfg Inv γt_canon mtxSem br).ownHiPlace γt p_mtx a v_mtx_new) ∗ Ψ_back ())))

theorem spinMutexGetMut_hi_back_wp_lfn_wp_of_auth (cfg : SpinMutexLayoutCfg T pc H_T) (gcfg : SpinMutexGuardLayoutCfg T cfg)
    (Inv : H_T.HiTy → IProp GF) (γt_canon : LLBCThreadId) (mtxSem : SemTyInterp T GF pc) (br : SpinMutexSemBridge cfg mtxSem)
    {Eff : _root_.ITree.Effect.{0}} [SpinMutexE H_T.HiTy -< Eff] (MSpecs : MagicSpecs GF Eff)
    (ms : SpinMutexMagicSub GF Eff H_T.HiTy MSpecs) (TermPost : TerminationInfo → IProp GF) (func : Function)
    (Φ : (H_T.HiTy × (H_T.HiTy → _root_.ITree.ITree (termE ⊕ₑ Eff) Unit)) → IProp GF)
    (p_mtx : MrPlace) (a : SpinMutexId) (v_mtx : LLBCVal) :
    lfn_wp pc TermPost func (spinMutexGetMutAuthSpec cfg gcfg Inv γt_canon mtxSem br p_mtx a v_mtx) ⊢@{IProp GF}
      lfn_wp pc TermPost func (spinMutexGetMutHiBackWpSpec cfg gcfg Inv γt_canon mtxSem br MSpecs TermPost Φ p_mtx a v_mtx) := by
  refine lfn_wp_spinMutex_frame_fupd pc TermPost func _ _
      (fun _ => iprop(wpWith MSpecs ⊤ TermPost (spin_mutex_get_mut_back_closure_itree (Eff := Eff) a.mutexId) Φ)) ?_ ?_
  · intro γt args; dsimp only [spinMutexGetMutHiBackWpSpec, spinMutexGetMutAuthSpec, spinMutexUnsyncSpec]
    iintro ⟨⟨%ha, Ho, #Hi, Hwp⟩, Hpu⟩; imodintro; isplitr [Hwp]
    · isplitl [Ho]; { isplitr; { ipureintro; exact ha }; isplitl [Ho]; { iexact Ho }; iexact Hi }; iexact Hpu
    · iexact Hwp
  · intro γt rv; dsimp only [spinMutexGetMutHiBackWpSpec, spinMutexGetMutAuthSpec, spinMutexUnsyncSpec]
    iintro ⟨⟨⟨%x, %v_dt, %hrv, Hown_dt, #Hinb_dt, HInv, Hclose⟩, Hpu⟩, Hwp⟩
    imod (wpWith_spin_mutex_get_mut_back_closure_consume ms a.mutexId x Φ) $$ Hwp with HΦ
    imodintro; isplitr [Hpu]
    · iexists x, v_dt; isplitr; { ipureintro; exact hrv }; isplitl [Hown_dt]; { iexact Hown_dt }; isplitr; { iexact Hinb_dt }; isplitl [HInv]; { iexact HInv }
      isplitl [HΦ]; { iexact HΦ }
      iintro %x_new %v_dt_new %Ψ_back Hown' HInv' Hwp_rel
      imod (wpWith_spin_mutex_release_consume ms a.mutexId x_new Ψ_back) $$ Hwp_rel with HΨ
      imod Hclose $$ %x_new %v_dt_new Hown' HInv' with Hown_m
      imodintro; iframe Hown_m HΨ
    · iexact Hpu

/-- `lfn_wp` verification of `SpinMutex::get_mut(&'a mut self) -> &'a mut T` (bypassing atomic locking). -/
theorem spinMutexGetMut_auth_lfn_wp (hwide : Target.WidePtrWf T) [hs_T : HiSend H_T]
    (cfg : SpinMutexLayoutCfg T pc H_T) (gcfg : SpinMutexGuardLayoutCfg T cfg)
    (Inv : H_T.HiTy → IProp GF) (γt_canon : LLBCThreadId) (mtxSem : SemTyInterp T GF pc) (br : SpinMutexSemBridge cfg mtxSem)
    (TermPost : TerminationInfo → IProp GF) (func dtGetMutFn : Function) (dtGetMutName : FnName) (dtPt outPt : PointeeInfo)
    (ret a0 t_dt_ref uc0 : LocalName) (b0 b1 : BbName) (u1 : Option BbName) (b1_stmts : List Statement)
    (p_mtx : MrPlace) (a : SpinMutexId) (v_mtx : LLBCVal)
    (hdt_pt_lay : dtPt.layout = .Sized cfg.dtSz cfg.dtAl) (hdt_pt_inh : dtPt.inhabited = true)
    (hout_pt_lay : outPt.layout = .Sized cfg.dtSz cfg.dtAl) (_hout_pt_inh : outPt.inhabited = true)
    (hlk_pos : cfg.lkSz.bytesNat > 0)
    (hal_m : p_mtx.aligned = true) (hmeta_m : p_mtx.ptr.metadata = none) (hpos_m : 0 < p_mtx.ptr.thin_pointer.addr)
    (hal_addr_m : cfg.head.align.isAligned p_mtx.ptr.thin_pointer.addr = true) (hinb_m : SpecInt.inBounds p_mtx.ptr.thin_pointer.addr .Unsigned (Target.ptrSize T) = true)
    (hfit_dt : cfg.off_dt.raw + cfg.dtSz.raw ≤ cfg.head.headSizeAndAlign.1.raw)
    (hinb_off_dt : SpecInt.inBounds cfg.off_dt.bytes .Signed (Target.ptrSize T) = true)
    (hf_dt_inb : SpecInt.inBounds (p_mtx.ptr.thin_pointer.addr + cfg.off_dt.bytes) .Unsigned (Target.ptrSize T) = true)
    (hdt_al_addr : cfg.dtAl.isAligned (p_mtx.ptr.thin_pointer.addr + cfg.off_dt.bytes) = true)
    (hsz_inb_m : SpecInt.inBounds cfg.head.headSizeAndAlign.1.bytes .Signed (Target.ptrSize T) = true)
    (hsz_inb_dt : SpecInt.inBounds cfg.dtSz.bytes .Signed (Target.ptrSize T) = true)
    (hwf : func.Wf T pc.env.prog) (hargs : func.args = [a0]) (hret : func.ret = ret) (hstart : func.start = b0)
    (hdist : t_dt_ref ≠ ret ∧ t_dt_ref ≠ a0)
    (hfret : func.locals.get ret = some (.Ptr (.Ref .Mutable outPt))) (hfa0 : func.locals.get a0 = some (.Ptr (.Ref .Mutable gcfg.mtxPointee)))
    (hfdt : func.locals.get t_dt_ref = some (.Ptr (.Ref .Mutable dtPt)))
    (hcompat_dt : checkAbiCompatibility (.Ptr (.Ref .Mutable dtPt)) (.Ptr (.Ref .Mutable dtPt)) = .ret true)
    (hcompat_out : checkAbiCompatibility (.Ptr (.Ref .Mutable outPt)) (.Ptr (.Ref .Mutable outPt)) = .ret true)
    (hbb0 : func.blocks.get b0 = some ⟨[.Validate (.Local a0) true, .StorageLive t_dt_ref,
        .Assign (.Local t_dt_ref) (.AddrOf (.Field (.Deref (.Load (.Local a0)) cfg.rty.ty) 1) (.Ref .Mutable dtPt))],
      .Call (.Constant (.FnPointer dtGetMutName) (.Ptr .FnPtr)) func.calling_convention [.InPlace (.Local t_dt_ref)] (.Local ret) (some b1) u1, .Regular⟩)
    (hbb1 : func.blocks.get b1 = some ⟨b1_stmts ++ [.StorageDead t_dt_ref], .Return, .Regular⟩)
    (hb1 : b1_stmts = [] ∨ b1_stmts = [.Validate (.Local ret) false])
    (dtGetMutPtr : ThinPointer (BasicProvenance Unit))
    (hDtPtr : pc.env.fn_ptrs.get dtGetMutName = some dtGetMutPtr) (hDtFrom : (pc.env.fnFromPtr (.Ptr (dtGetMutPtr.widen none))).run = .ret (.ok dtGetMutFn))
    (hDtWf : Function.Wf T dtGetMutFn pc.env.prog) (hDtLoc : dtGetMutFn.localsValidSize T = true) (hDtConv : func.calling_convention = dtGetMutFn.calling_convention)
    (hDtRet : dtGetMutFn.locals.get dtGetMutFn.ret = some (.Ptr (.Ref .Mutable outPt))) (hDtArgs : dtGetMutFn.args = [uc0]) (hDtA0 : dtGetMutFn.locals.get uc0 = some (.Ptr (.Ref .Mutable dtPt)))
    (hDtSpec : ⊢@{IProp GF} ∀ dq_dt : DFrac, lfn_spec pc TermPost dtGetMutFn
      (spinMutexUnsyncSpec
        (fun _ args => iprop(⌜args = [(.Ptr (placeOffset p_mtx cfg.off_dt).ptr, .Ptr (.Ref .Mutable dtPt))]⌝ ∗
          ptr_inbounds_alive T (placeOffset p_mtx cfg.off_dt).ptr.thin_pointer cfg.dtSz.bytes dq_dt))
        (fun _ rv => iprop(⌜rv = .Ptr (placeOffset p_mtx cfg.off_dt).ptr⌝ ∗
          ptr_inbounds_alive T (placeOffset p_mtx cfg.off_dt).ptr.thin_pointer cfg.dtSz.bytes dq_dt)))) :
    ⊢@{IProp GF} lfn_wp pc TermPost func (spinMutexGetMutAuthSpec cfg gcfg Inv γt_canon mtxSem br p_mtx a v_mtx) := by
  have hwf_ret := (Function.wf_locals_get hwf hfret).1; have hwf_a0 := (Function.wf_locals_get hwf hfa0).1
  have hwf_dt := (Function.wf_locals_get hwf hfdt).1
  have hmk_m : (PtrType.Ref .Mutable gcfg.mtxPointee).metaKind = .None := by simp [PtrType.metaKind, LayoutStrategy.metaKind, gcfg.hmtx_pt_lay]
  have hlay_a0 : (Ty.Ptr (.Ref .Mutable gcfg.mtxPointee)).layout? T = some (.Sized (Target.ptrSize T) (Target.ptrAlign T)) := by unfold Ty.layout?; simp [hmk_m]
  have hmk_dt : (PtrType.Ref .Mutable dtPt).metaKind = .None := by simp [PtrType.metaKind, LayoutStrategy.metaKind, hdt_pt_lay]
  have hlay_dt : (Ty.Ptr (.Ref .Mutable dtPt)).layout? T = some (.Sized (Target.ptrSize T) (Target.ptrAlign T)) := by unfold Ty.layout?; simp [hmk_dt]
  have hmk_out : (PtrType.Ref .Mutable outPt).metaKind = .None := by simp [PtrType.metaKind, LayoutStrategy.metaKind, hout_pt_lay]
  have hlay_ret : (Ty.Ptr (.Ref .Mutable outPt)).layout? T = some (.Sized (Target.ptrSize T) (Target.ptrAlign T)) := by unfold Ty.layout?; simp [hmk_out]
  have hsz_ptr : Target.validSize T (Target.ptrSize T) = true := ty_wf_layout_sized_validSize T pc.env.prog (.Ptr (.Ref .Mutable dtPt)) _ _ hwf_dt hlay_dt
  let p_dt := placeOffset p_mtx cfg.off_dt
  have hmeta_dt : p_dt.ptr.metadata = none := rfl
  have hsz_dt_c : pc.env.computeSize dtPt.layout p_dt.ptr.metadata = .ret cfg.dtSz := by rw [hdt_pt_lay, hmeta_dt]; rfl
  have hsz_out_c : pc.env.computeSize outPt.layout p_dt.ptr.metadata = .ret cfg.dtSz := by rw [hout_pt_lay, hmeta_dt]; rfl
  refine sm_enter_1arg TermPost func ret a0 b0 (.Ptr (.Ref .Mutable gcfg.mtxPointee)) (.Ptr (.Ref .Mutable outPt))
    (Target.ptrSize T) (Target.ptrSize T) (Target.ptrAlign T) (Target.ptrAlign T)
    (.Ptr p_mtx.ptr) (spinMutexGetMutAuthSpec cfg gcfg Inv γt_canon mtxSem br p_mtx a v_mtx)
    (fun γt => iprop((spinMutexHiTyRelWithSem cfg Inv γt_canon mtxSem br).ownHiPlace γt p_mtx a v_mtx ∗
      live_place_inbounds T p_mtx cfg.head.headSizeAndAlign.1 ∗ NaPool γt (↑unsyncN)))
    hargs hret hstart hfret hfa0 hlay_a0 hlay_ret (fun γt args => by
      dsimp only [spinMutexGetMutAuthSpec, spinMutexUnsyncSpec]
      iintro ⟨⟨%ha, Ho, #Hi⟩, Hpu⟩; isplitr; { ipureintro; exact ha }; iframe Ho Hi Hpu) ?_
  intro γt γf F tid callers caller_fr nb ub caller_ret_ptr up fr_locals ret_ptr p0 id_ret id0 hprov_ret hprov0 hsorted hperm0
  iintro ⟨⟨Hown_mtx, #Hinb_m, Hpu⟩, Htok_ret, Hun_ret, Htok0, Hp0, HdstU, Hcont⟩
  ihave #Hinb_dt := (live_place_inbounds_offset p_mtx cfg.head.headSizeAndAlign.1 cfg.off_dt cfg.dtSz hfit_dt) $$ Hinb_m
  let κ := InstCtx.empty (T := T) (GF := GF) (pc := pc) (sem := SemCtx.empty)
  let fr0 : StackFrame (BasicMem T) := ⟨func, fr_locals, .BackToCaller (some nb) ub caller_ret_ptr, b0, 0, ()⟩
  let D_own : IProp GF := iprop(live_place_inbounds T p_mtx cfg.head.headSizeAndAlign.1 ∗ (spinMutexHiTyRelWithSem cfg Inv γt_canon mtxSem br).ownHiPlace γt p_mtx a v_mtx)
  have hvs_own : D_own ⊢@{IProp GF} ∃ dq : DFrac, ptr_inbounds_alive T p_mtx.ptr.thin_pointer cfg.head.headSizeAndAlign.1.bytes dq ∗
      (ptr_inbounds_alive T p_mtx.ptr.thin_pointer cfg.head.headSizeAndAlign.1.bytes dq -∗ D_own) := by
    iintro ⟨#Hinb_l, Ho⟩; icases spinMutex_ownHiPlace_ptr_inbounds_vs cfg Inv γt_canon mtxSem br γt p_mtx a v_mtx hlk_pos $$ Hinb_l Ho with ⟨%dq, Hpi, Hbk⟩
    iexists dq; isplitl [Hpi]; { iexact Hpi }; iintro Hpi'; dsimp only [D_own]; isplitr; { iexact Hinb_l }; iapply Hbk $$ Hpi'
  have hd_own : D_own ⊢ WPi (embedLangStep tid (pc.env.checkValueDerefLang (.Ptr p_mtx.ptr) (.Ptr (.Ref .Mutable gcfg.mtxPointee))).run) @>
      langH T (threadWP pc.env TermPost) NoErrPost; ⊤ {{ fun () => D_own }} := by
    refine iwp_checkValueDerefLang_ptr_inbounds_vs (threadWP pc.env TermPost) NoErrPost tid (Ms := ⊤) (E := ⊤) pc.env p_mtx.ptr (.Ref .Mutable gcfg.mtxPointee) gcfg.mtxPointee cfg.head.headSizeAndAlign.1 _ _ rfl (by rw [gcfg.hmtx_pt_lay, hmeta_m]; rfl) ?_
    iintro HD; icases hvs_own $$ HD with ⟨%dq, Hpi, Hbk⟩; imodintro; iexists dq; isplitl [Hpi]; { iexact Hpi }; iintro Hpi'; imodintro; iapply Hbk $$ Hpi'
  -- 1. Validate a0, StorageLive t_dt_ref, t_dt_ref := &mut (*a0).data (while `H_mtx.ownHiPlace` is intact)
  iapply (sm_lcfg_validate hwide κ γt γf TermPost tid _ (callers ++ [caller_fr]) fr0 up _ a0 true (.Ptr (.Ref .Mutable gcfg.mtxPointee)) p0 (.Ptr p_mtx.ptr) D_own
    hbb0 rfl rfl hfa0 (specMap_get_of_perm_sorted hsorted hperm0 (by simp)) hwf_a0 hd_own)
  inext; isplitl [Hp0]; { iexact Hp0 }; isplitl [Hown_mtx]; { dsimp only [D_own]; isplitr; { iexact Hinb_m }; iexact Hown_mtx }
  iintro Hp0 ⟨_, Hown_mtx⟩; rw [show fr0.next_stmt + 1 = 1 from rfl]
  have hnone1 : fr0.locals.get t_dt_ref = none := specMap_get_none_of_perm_not_mem hsorted hperm0 (fun _ hm => by simp [hdist.1, hdist.2] at hm)
  iapply (sm_lcfg_storageLive κ γt γf TermPost tid _ (callers ++ [caller_fr]) { fr0 with next_stmt := 1 } up _ t_dt_ref (.Ptr (.Ref .Mutable dtPt)) (Target.ptrSize T) (Target.ptrAlign T) hbb0 rfl rfl hfdt hlay_dt hnone1 hsz_ptr hsorted)
  inext; iintro %id_dtr %addr_dtr %⟨_, _, _, hsorted1, hperm1⟩ Htok_dtr Hun_dtr; rw [show ({ fr0 with next_stmt := 1 } : StackFrame (BasicMem T)).next_stmt + 1 = 2 from rfl]
  let p_dtr : ThinPointer (BasicProvenance Unit) := { addr := addr_dtr, provenance := some (id_dtr, ()) }
  have hpr_dtr : p_dtr.provenance = some (id_dtr, ()) := rfl
  let locs1 := fr0.locals.insertOnly t_dt_ref p_dtr
  have hperm1' : locs1.entries.Perm [(t_dt_ref, p_dtr), (ret, ret_ptr), (a0, p0)] := hperm1.trans (List.Perm.cons _ hperm0)
  iapply (sm_lcfg_assign_addrOf_field_deref_ref_local_uninit hwide κ γt γf TermPost tid _ (callers ++ [caller_fr]) { fr0 with locals := locs1, next_stmt := 2 } up _ t_dt_ref a0 .Mutable gcfg.mtxPointee cfg.rty.ty
    [(cfg.off_lk, cfg.lkTy), (cfg.off_dt, cfg.dtTy)] cfg.head 1 cfg.off_dt cfg.dtTy (.Ref .Mutable dtPt) cfg.head.headSizeAndAlign.1 cfg.dtSz cfg.head.align cfg.dtAl p_dtr p0 p_mtx D_own
    hbb0 rfl rfl hfdt (specMap_get_of_perm_sorted hsorted1 hperm1' (by simp)) hfa0 (specMap_get_of_perm_sorted hsorted1 hperm1' (by simp)) hwf_dt hwf_a0
    cfg.hrty_ty cfg.tuple_layout? gcfg.hmtx_pt_lay gcfg.hmtx_pt_inh (by omega) (by simp [SpecList.len]) rfl cfg.hdt_lay hfit_dt hinb_off_dt
    hal_m hmeta_m hpos_m hal_addr_m hinb_m hf_dt_inb hsz_inb_m hvs_own (Or.inr ⟨.Mutable, dtPt, rfl, hdt_pt_lay, hdt_pt_inh, hdt_al_addr, hsz_inb_dt⟩))
  inext; isplitl [Hun_dtr]; { iexact Hun_dtr }; isplitl [Hp0]; { iexact Hp0 }; isplitl [Hown_mtx]; { dsimp only [D_own]; isplitr; { iexact Hinb_m }; iexact Hown_mtx }
  iintro Hpt_dtr Hp0 ⟨_, Hown_mtx⟩; rw [show ({ fr0 with locals := locs1, next_stmt := 2 } : StackFrame (BasicMem T)).next_stmt + 1 = 3 from rfl]
  -- 2. Open `spinMutex_get_mut_hiPlace_acc` right before `Call dtGetMutFn` (whose `▷` strips `▷ ∃ x`)
  iapply LCfgWP_fupd
  imod (spinMutex_get_mut_hiPlace_acc cfg Inv γt_canon mtxSem br γt p_mtx a v_mtx ⊤ (CoPset.subseteq_trans (spinMutexN_sub_syncN a.cid_lk) CoPset.subseteq_top)) $$ Hown_mtx with
    ⟨%inner_mv, Hpts_dt, Hlater_x, Hclose_mtx⟩
  imodintro
  have hfit_zero : Size.ZERO.raw + cfg.dtSz.raw ≤ cfg.dtSz.raw := by change 0 + cfg.dtSz.raw ≤ cfg.dtSz.raw; omega
  have hp_dt_zero : (placeOffset p_dt Size.ZERO).ptr.thin_pointer = p_dt.ptr.thin_pointer := by simp [placeOffset, Size.ZERO, Size.bytes, ThinPointer.widen]
  ihave Hacc := live_place_pts_to_ptr_inbounds_offset_acc pc.env p_dt (.own 1) inner_mv H_T.semInterp.resolvedTy.ty cfg.dtSz cfg.dtAl Size.ZERO cfg.dtSz cfg.hT_lay hfit_zero $$ [Hpts_dt]
  · isplitl [Hpts_dt]; { iexact Hpts_dt }; iexact Hinb_dt
  icases Hacc with ⟨%dq_dt, Hraw_dt, Hpi_dt, Hback_dt⟩
  irevert Hpi_dt Hback_dt; rw [hp_dt_zero]; iintro Hpi_dt Hback_dt
  let D_pi : IProp GF := ptr_inbounds_alive T p_dt.ptr.thin_pointer cfg.dtSz.bytes dq_dt
  have hd_dt : D_pi ⊢ WPi (embedLangStep tid (pc.env.checkValueDerefLang (.Ptr p_dt.ptr) (.Ptr (.Ref .Mutable dtPt))).run) @> langH T (threadWP pc.env TermPost) NoErrPost; ⊤ {{ fun () => D_pi }} := by
    refine iwp_checkValueDerefLang_ptr_inbounds_vs (threadWP pc.env TermPost) NoErrPost tid (Ms := ⊤) (E := ⊤) pc.env p_dt.ptr (.Ref .Mutable dtPt) dtPt cfg.dtSz _ _ rfl hsz_dt_c ?_
    iintro Hpi; imodintro; iexists dq_dt; isplitl [Hpi]; { iexact Hpi }; iintro Hpi'; imodintro; iexact Hpi'
  have hd_out : D_pi ⊢ WPi (embedLangStep tid (pc.env.checkValueDerefLang (.Ptr p_dt.ptr) (.Ptr (.Ref .Mutable outPt))).run) @> langH T (threadWP pc.env TermPost) NoErrPost; ⊤ {{ fun () => D_pi }} := by
    refine iwp_checkValueDerefLang_ptr_inbounds_vs (threadWP pc.env TermPost) NoErrPost tid (Ms := ⊤) (E := ⊤) pc.env p_dt.ptr (.Ref .Mutable outPt) outPt cfg.dtSz _ _ rfl hsz_out_c ?_
    iintro Hpi; imodintro; iexists dq_dt; isplitl [Hpi]; { iexact Hpi }; iintro Hpi'; imodintro; iexact Hpi'
  iapply (sm_lcfg_call_1arg_live hwide κ γt γf TermPost tid _ (callers ++ [caller_fr]) { fr0 with locals := locs1, next_stmt := 3 } up _ dtGetMutName dtGetMutFn dtGetMutPtr t_dt_ref ret uc0
    (.Ptr (.Ref .Mutable dtPt)) (.Ptr (.Ref .Mutable dtPt)) (.Ptr (.Ref .Mutable outPt)) (.Ptr (.Ref .Mutable outPt)) p_dtr ret_ptr (.Ptr p_dt.ptr) b1 u1
    (spinMutexUnsyncSpec
      (fun _ args => iprop(⌜args = [(.Ptr p_dt.ptr, .Ptr (.Ref .Mutable dtPt))]⌝ ∗ D_pi))
      (fun _ rv => iprop(⌜rv = .Ptr p_dt.ptr⌝ ∗ D_pi)))
    D_pi (NaPool γt (↑unsyncN)) iprop(emp)
    hbb0 rfl rfl hfdt (specMap_get_of_perm_sorted hsorted1 hperm1' (by simp)) hwf_dt hfret (specMap_get_of_perm_sorted hsorted1 hperm1' (by simp))
    hDtPtr hDtFrom hDtWf hDtLoc hDtConv hDtRet hcompat_out hDtArgs hDtA0 hcompat_dt hd_dt
    (by iintro ⟨Hpi, Hp⟩; dsimp only [spinMutexUnsyncSpec]; isplitl [Hpi Hp]; { isplitl [Hpi]; { isplitr; { ipureintro; rfl }; iexact Hpi }; iexact Hp }; itrivial))
  inext; isplitl [Hun_ret]; { iexact Hun_ret }; isplitl [Hpt_dtr]; { iexact Hpt_dtr }; isplitl [Hpi_dt]; { iexact Hpi_dt }
  isplitr; { iapply hDtSpec $$ %dq_dt }; isplitl [Hpu]; { iexact Hpu }
  icases Hlater_x with ⟨%x, Hx, HInv⟩
  iintro %rv_dt Hpost_dt Hun_dtr _ Hpret; irevert Hpost_dt; dsimp only [spinMutexUnsyncSpec]; iintro ⟨⟨%hrv_dt, Hpi_dt⟩, Hpu⟩; subst rv_dt
  -- 3. b1: opt validate ret, StorageDead t_dt_ref, Return
  let frB1 := ({ fr0 with locals := locs1, next_stmt := 3 } : StackFrame (BasicMem T)).jumpToBlock b1
  have hb1_eq : b1_stmts = if (b1_stmts != []) then [.Validate (.Local ret) false] else [] := by rcases hb1 with rfl | rfl <;> rfl
  iapply (sm_lcfg_opt_validate hwide κ γt γf TermPost tid _ (callers ++ [caller_fr]) frB1 up (b1_stmts != []) [] [.StorageDead t_dt_ref] .Return .Regular
    ret (.Ptr (.Ref .Mutable outPt)) ret_ptr (.Ptr p_dt.ptr) D_pi
    (by have h := hbb1; rw [hb1_eq] at h; simpa [frB1, StackFrame.jumpToBlock, List.append_assoc] using h) rfl hfret (specMap_get_of_perm_sorted hsorted1 hperm1' (by simp)) hwf_ret hd_out)
  isplitl [Hpret]; { iexact Hpret }; isplitl [Hpi_dt]; { iexact Hpi_dt }; iintro Hpret Hpi_dt
  let frD1 : StackFrame (BasicMem T) := { frB1 with next_stmt := ([] : List Statement).length + if (b1_stmts != []) then 1 else 0 }
  iapply (sm_lcfg_storageDead_uninit κ γt γf TermPost tid _ (callers ++ [caller_fr]) frD1 up _ t_dt_ref (.Ptr (.Ref .Mutable dtPt)) (Target.ptrSize T) (Target.ptrAlign T) p_dtr id_dtr
    hbb1 (by rcases hb1 with rfl | rfl <;> rfl) (by rcases hb1 with rfl | rfl <;> rfl) hfdt hlay_dt hsorted1 (specMap_get_of_perm_sorted hsorted1 hperm1' (by simp)) hpr_dtr)
  inext; isplitl [Htok_dtr]; { iexact Htok_dtr }; isplitl [Hun_dtr]; { iexact Hun_dtr }; iintro %locs2 %⟨hsorted2, hperm2_raw⟩
  have hperm2 : locs2.entries.Perm [(ret, ret_ptr), (a0, p0)] := (hperm2_raw.symm.trans hperm1').cons_inv
  let frEnd : StackFrame (BasicMem T) := { frD1 with locals := locs2, next_stmt := frD1.next_stmt + 1 }
  have hfn_end : frEnd.func = func := rfl
  have hperm_end : List.Perm frEnd.locals.entries ((frEnd.func.ret, ret_ptr) :: [(a0, p0)]) := by rw [hfn_end, hret]; exact hperm2
  iapply (sm_return_live hwide κ γt γf TermPost tid _ caller_fr frEnd callers up _ nb ub caller_ret_ptr ret_ptr (.Ptr (.Ref .Mutable outPt)) (.Ptr p_dt.ptr)
    id_ret (Target.ptrSize T) (Target.ptrAlign T) [(a0, p0)] D_pi hbb1 (by rcases hb1 with rfl | rfl <;> rfl) rfl rfl (by rw [hfn_end, hret]; exact hfret) hsorted2 hperm_end hprov_ret hlay_ret hwf_ret hd_out)
  isplitl [Hpi_dt]; { iexact Hpi_dt }; isplitl [Htok_ret]; { iexact Htok_ret }; isplitl [Hpret]; { iexact Hpret }
  isplitl [Htok0 Hp0]; { dsimp only [listSep]; isplitl [Htok0 Hp0]; { rw [hfn_end]; iapply (live_local_slot_res_of_pts pc.env func a0 p0 id0 (Target.ptrSize T) (Target.ptrAlign T) (.Ptr p_mtx.ptr) (.Ptr (.Ref .Mutable gcfg.mtxPointee)) hfa0 hlay_a0 hprov0); iframe Htok0 Hp0 }; itrivial }
  isplitl [HdstU]; { iexact HdstU }; iintro Hpi_dt Hpo_f Hc_pts; iapply threadWP_fupd
  ihave Hpts_dt' := Hback_dt $$ Hraw_dt Hpi_dt
  imod (spinMutex_ownHiPlace_of_pts cfg γt p_dt x inner_mv) $$ [Hpts_dt' Hx] with ⟨%v_dt, Hown_dt⟩; · iframe Hpts_dt' Hx
  imodintro; iapply Hcont $$ [] [Hown_dt HInv Hclose_mtx Hpu] Hpo_f Hc_pts
  · ipureintro; exact Thread.jumpToBlock_append_singleton callers caller_fr .Enabled up nb
  · dsimp only [spinMutexGetMutAuthSpec, spinMutexUnsyncSpec]; isplitr [Hpu]
    · iexists x, v_dt; isplitr; { ipureintro; rfl }; isplitl [Hown_dt]; { iexact Hown_dt }; isplitr; { iexact Hinb_dt }; isplitl [HInv]; { iexact HInv }
      iintro %x_new %v_dt_new Hown_dt' HInv'
      icases spinMutex_pts_of_ownHiPlace cfg γt p_dt x_new v_dt_new $$ Hown_dt' with ⟨%inner_mv', Hpts_dt'', _, Hx'⟩
      iapply Hclose_mtx $$ %x_new %inner_mv' Hpts_dt'' Hx' HInv'
    · iexact Hpu

theorem spinMutexGetMut_hi_back_wp_lfn_wp (hwide : Target.WidePtrWf T) [hs_T : HiSend H_T]
    (cfg : SpinMutexLayoutCfg T pc H_T) (gcfg : SpinMutexGuardLayoutCfg T cfg)
    (Inv : H_T.HiTy → IProp GF) (γt_canon : LLBCThreadId) (mtxSem : SemTyInterp T GF pc) (br : SpinMutexSemBridge cfg mtxSem)
    {Eff : _root_.ITree.Effect.{0}} [SpinMutexE H_T.HiTy -< Eff] (MSpecs : MagicSpecs GF Eff)
    (ms : SpinMutexMagicSub GF Eff H_T.HiTy MSpecs)
    (TermPost : TerminationInfo → IProp GF) (func dtGetMutFn : Function) (dtGetMutName : FnName) (dtPt outPt : PointeeInfo)
    (ret a0 t_dt_ref uc0 : LocalName) (b0 b1 : BbName) (u1 : Option BbName) (b1_stmts : List Statement)
    (Φ : (H_T.HiTy × (H_T.HiTy → _root_.ITree.ITree (termE ⊕ₑ Eff) Unit)) → IProp GF)
    (p_mtx : MrPlace) (a : SpinMutexId) (v_mtx : LLBCVal)
    (hdt_pt_lay : dtPt.layout = .Sized cfg.dtSz cfg.dtAl) (hdt_pt_inh : dtPt.inhabited = true)
    (hout_pt_lay : outPt.layout = .Sized cfg.dtSz cfg.dtAl) (hout_pt_inh : outPt.inhabited = true)
    (hlk_pos : cfg.lkSz.bytesNat > 0)
    (hal_m : p_mtx.aligned = true) (hmeta_m : p_mtx.ptr.metadata = none) (hpos_m : 0 < p_mtx.ptr.thin_pointer.addr)
    (hal_addr_m : cfg.head.align.isAligned p_mtx.ptr.thin_pointer.addr = true) (hinb_m : SpecInt.inBounds p_mtx.ptr.thin_pointer.addr .Unsigned (Target.ptrSize T) = true)
    (hfit_dt : cfg.off_dt.raw + cfg.dtSz.raw ≤ cfg.head.headSizeAndAlign.1.raw)
    (hinb_off_dt : SpecInt.inBounds cfg.off_dt.bytes .Signed (Target.ptrSize T) = true)
    (hf_dt_inb : SpecInt.inBounds (p_mtx.ptr.thin_pointer.addr + cfg.off_dt.bytes) .Unsigned (Target.ptrSize T) = true)
    (hdt_al_addr : cfg.dtAl.isAligned (p_mtx.ptr.thin_pointer.addr + cfg.off_dt.bytes) = true)
    (hsz_inb_m : SpecInt.inBounds cfg.head.headSizeAndAlign.1.bytes .Signed (Target.ptrSize T) = true)
    (hsz_inb_dt : SpecInt.inBounds cfg.dtSz.bytes .Signed (Target.ptrSize T) = true)
    (hwf : func.Wf T pc.env.prog) (hargs : func.args = [a0]) (hret : func.ret = ret) (hstart : func.start = b0)
    (hdist : t_dt_ref ≠ ret ∧ t_dt_ref ≠ a0)
    (hfret : func.locals.get ret = some (.Ptr (.Ref .Mutable outPt))) (hfa0 : func.locals.get a0 = some (.Ptr (.Ref .Mutable gcfg.mtxPointee)))
    (hfdt : func.locals.get t_dt_ref = some (.Ptr (.Ref .Mutable dtPt)))
    (hcompat_dt : checkAbiCompatibility (.Ptr (.Ref .Mutable dtPt)) (.Ptr (.Ref .Mutable dtPt)) = .ret true)
    (hcompat_out : checkAbiCompatibility (.Ptr (.Ref .Mutable outPt)) (.Ptr (.Ref .Mutable outPt)) = .ret true)
    (hbb0 : func.blocks.get b0 = some ⟨[.Validate (.Local a0) true, .StorageLive t_dt_ref,
        .Assign (.Local t_dt_ref) (.AddrOf (.Field (.Deref (.Load (.Local a0)) cfg.rty.ty) 1) (.Ref .Mutable dtPt))],
      .Call (.Constant (.FnPointer dtGetMutName) (.Ptr .FnPtr)) func.calling_convention [.InPlace (.Local t_dt_ref)] (.Local ret) (some b1) u1, .Regular⟩)
    (hbb1 : func.blocks.get b1 = some ⟨b1_stmts ++ [.StorageDead t_dt_ref], .Return, .Regular⟩)
    (hb1 : b1_stmts = [] ∨ b1_stmts = [.Validate (.Local ret) false])
    (dtGetMutPtr : ThinPointer (BasicProvenance Unit))
    (hDtPtr : pc.env.fn_ptrs.get dtGetMutName = some dtGetMutPtr) (hDtFrom : (pc.env.fnFromPtr (.Ptr (dtGetMutPtr.widen none))).run = .ret (.ok dtGetMutFn))
    (hDtWf : Function.Wf T dtGetMutFn pc.env.prog) (hDtLoc : dtGetMutFn.localsValidSize T = true) (hDtConv : func.calling_convention = dtGetMutFn.calling_convention)
    (hDtRet : dtGetMutFn.locals.get dtGetMutFn.ret = some (.Ptr (.Ref .Mutable outPt))) (hDtArgs : dtGetMutFn.args = [uc0]) (hDtA0 : dtGetMutFn.locals.get uc0 = some (.Ptr (.Ref .Mutable dtPt)))
    (hDtSpec : ⊢@{IProp GF} ∀ dq_dt : DFrac, lfn_spec pc TermPost dtGetMutFn
      (spinMutexUnsyncSpec
        (fun _ args => iprop(⌜args = [(.Ptr (placeOffset p_mtx cfg.off_dt).ptr, .Ptr (.Ref .Mutable dtPt))]⌝ ∗
          ptr_inbounds_alive T (placeOffset p_mtx cfg.off_dt).ptr.thin_pointer cfg.dtSz.bytes dq_dt))
        (fun _ rv => iprop(⌜rv = .Ptr (placeOffset p_mtx cfg.off_dt).ptr⌝ ∗
          ptr_inbounds_alive T (placeOffset p_mtx cfg.off_dt).ptr.thin_pointer cfg.dtSz.bytes dq_dt)))) :
    ⊢@{IProp GF} lfn_wp pc TermPost func (spinMutexGetMutHiBackWpSpec cfg gcfg Inv γt_canon mtxSem br MSpecs TermPost Φ p_mtx a v_mtx) := by
  iapply (spinMutexGetMut_hi_back_wp_lfn_wp_of_auth cfg gcfg Inv γt_canon mtxSem br MSpecs ms TermPost func Φ p_mtx a v_mtx)
  exact spinMutexGetMut_auth_lfn_wp hwide cfg gcfg Inv γt_canon mtxSem br TermPost func dtGetMutFn dtGetMutName dtPt outPt
    ret a0 t_dt_ref uc0 b0 b1 u1 b1_stmts p_mtx a v_mtx
    hdt_pt_lay hdt_pt_inh hout_pt_lay hout_pt_inh hlk_pos hal_m hmeta_m hpos_m hal_addr_m hinb_m hfit_dt hinb_off_dt hf_dt_inb hdt_al_addr hsz_inb_m hsz_inb_dt
    hwf hargs hret hstart hdist hfret hfa0 hfdt hcompat_dt hcompat_out hbb0 hbb1 hb1 dtGetMutPtr hDtPtr hDtFrom hDtWf hDtLoc hDtConv hDtRet hDtArgs hDtA0 hDtSpec

/-- `NaPool`-absorbing `Auth` `LFnSpec` for `SpinMutex::into_inner(self) -> T`. -/
noncomputable def spinMutexIntoInnerAuthSpec (cfg : SpinMutexLayoutCfg T pc H_T) (Inv : H_T.HiTy → IProp GF) (γt_canon : LLBCThreadId)
    (mtxSem : SemTyInterp T GF pc) (br : SpinMutexSemBridge cfg mtxSem) (a : SpinMutexId) (mv_mtx : MrValue) : LFnSpec GF :=
  spinMutexUnsyncSpec
    (fun γt args => iprop(⌜args = [(mv_mtx, cfg.rty.ty)]⌝ ∗ (spinMutexHiTyRelWithSem cfg Inv γt_canon mtxSem br).hiOwnVal γt a mv_mtx))
    (fun γt rv => iprop(∃ x : H_T.HiTy, H_T.hiOwnVal γt x rv ∗ Inv x))

/-- Consuming-polarity `wpWith`-coupled `LFnSpec` for `SpinMutex::into_inner(self) -> T`. -/
noncomputable def spinMutexIntoInnerWpSpec (cfg : SpinMutexLayoutCfg T pc H_T) (Inv : H_T.HiTy → IProp GF) (γt_canon : LLBCThreadId)
    (mtxSem : SemTyInterp T GF pc) (br : SpinMutexSemBridge cfg mtxSem) {Eff : _root_.ITree.Effect.{0}} [SpinMutexE H_T.HiTy -< Eff]
    (MSpecs : MagicSpecs GF Eff) (TermPost : TerminationInfo → IProp GF) (Φ : H_T.HiTy → IProp GF) (a : SpinMutexId) (mv_mtx : MrValue) : LFnSpec GF :=
  spinMutexUnsyncSpec
    (fun γt args => iprop(⌜args = [(mv_mtx, cfg.rty.ty)]⌝ ∗ (spinMutexHiTyRelWithSem cfg Inv γt_canon mtxSem br).hiOwnVal γt a mv_mtx ∗
      wpWith MSpecs ⊤ TermPost (spin_mutex_into_inner_itree (Eff := Eff) a.mutexId) Φ))
    (fun γt rv => iprop(∃ x : H_T.HiTy, H_T.hiOwnVal γt x rv ∗ Inv x ∗ Φ x))

theorem spinMutexIntoInner_wp_lfn_wp_of_auth (cfg : SpinMutexLayoutCfg T pc H_T) (Inv : H_T.HiTy → IProp GF) (γt_canon : LLBCThreadId)
    (mtxSem : SemTyInterp T GF pc) (br : SpinMutexSemBridge cfg mtxSem) {Eff : _root_.ITree.Effect.{0}} [SpinMutexE H_T.HiTy -< Eff]
    (MSpecs : MagicSpecs GF Eff) (ms : SpinMutexMagicSub GF Eff H_T.HiTy MSpecs) (TermPost : TerminationInfo → IProp GF)
    (func : Function) (Φ : H_T.HiTy → IProp GF) (a : SpinMutexId) (mv_mtx : MrValue) :
    lfn_wp pc TermPost func (spinMutexIntoInnerAuthSpec cfg Inv γt_canon mtxSem br a mv_mtx) ⊢@{IProp GF}
      lfn_wp pc TermPost func (spinMutexIntoInnerWpSpec cfg Inv γt_canon mtxSem br MSpecs TermPost Φ a mv_mtx) := by
  refine lfn_wp_spinMutex_frame_fupd pc TermPost func _ _
      (fun _ => wpWith MSpecs ⊤ TermPost (spin_mutex_into_inner_itree (Eff := Eff) a.mutexId) Φ) ?_ ?_
  · intro γt args; dsimp only [spinMutexIntoInnerWpSpec, spinMutexIntoInnerAuthSpec, spinMutexUnsyncSpec]
    iintro ⟨⟨%ha, Ho, Hwp⟩, Hpu⟩; imodintro; isplitr [Hwp]; { isplitl [Ho]; { isplitr; { ipureintro; exact ha }; iexact Ho }; iexact Hpu }; iexact Hwp
  · intro γt rv; dsimp only [spinMutexIntoInnerWpSpec, spinMutexIntoInnerAuthSpec, spinMutexUnsyncSpec]
    iintro ⟨⟨⟨%x, Hx, HInv⟩, Hpu⟩, Hwp⟩
    imod (wpWith_spin_mutex_into_inner_consume ms a.mutexId x Φ) $$ Hwp with HΦ
    imodintro; isplitr [Hpu]; { iexists x; iframe Hx HInv HΦ }; iexact Hpu

/-- `lfn_wp` verification of `SpinMutex::into_inner(self) -> T` consuming exclusive `H_mtx.hiOwnVal`. -/
theorem spinMutexIntoInner_auth_lfn_wp (hwide : Target.WidePtrWf T) [hs_T : HiSend H_T]
    (cfg : SpinMutexLayoutCfg T pc H_T) (Inv : H_T.HiTy → IProp GF) (γt_canon : LLBCThreadId) (mtxSem : SemTyInterp T GF pc) (br : SpinMutexSemBridge cfg mtxSem)
    (TermPost : TerminationInfo → IProp GF) (func dtIntoInnerFn : Function) (dtIntoInnerName : FnName)
    (ret a0 t_dt dc0 : LocalName) (b0 b1 : BbName) (u1 : Option BbName) (b1_stmts : List Statement)
    (a : SpinMutexId) (mv_mtx : MrValue)
    (hfit_dt : cfg.off_dt.raw + cfg.dtSz.raw ≤ cfg.head.headSizeAndAlign.1.raw)
    (hinb_off_dt : SpecInt.inBounds cfg.off_dt.bytes .Signed (Target.ptrSize T) = true)
    (hwf : func.Wf T pc.env.prog) (hargs : func.args = [a0]) (hret : func.ret = ret) (hstart : func.start = b0)
    (hdist : t_dt ≠ ret ∧ t_dt ≠ a0)
    (hfret : func.locals.get ret = some H_T.semInterp.resolvedTy.ty) (hfa0 : func.locals.get a0 = some cfg.rty.ty) (hfdt : func.locals.get t_dt = some cfg.dtTy)
    (hcompat_dt : checkAbiCompatibility cfg.dtTy cfg.dtTy = .ret true)
    (hcompat_ret : checkAbiCompatibility H_T.semInterp.resolvedTy.ty H_T.semInterp.resolvedTy.ty = .ret true)
    (hbb0 : func.blocks.get b0 = some ⟨[.Validate (.Local a0) true, .StorageLive t_dt,
        .Assign (.Local t_dt) (.Load (.Field (.Local a0) 1))],
      .Call (.Constant (.FnPointer dtIntoInnerName) (.Ptr .FnPtr)) func.calling_convention [.InPlace (.Local t_dt)] (.Local ret) (some b1) u1, .Regular⟩)
    (hbb1 : func.blocks.get b1 = some ⟨b1_stmts ++ [.StorageDead t_dt], .Return, .Regular⟩)
    (hb1 : b1_stmts = [] ∨ b1_stmts = [.Validate (.Local ret) false])
    (dtPtr : ThinPointer (BasicProvenance Unit))
    (hDtPtr : pc.env.fn_ptrs.get dtIntoInnerName = some dtPtr) (hDtFrom : (pc.env.fnFromPtr (.Ptr (dtPtr.widen none))).run = .ret (.ok dtIntoInnerFn))
    (hDtWf : Function.Wf T dtIntoInnerFn pc.env.prog) (hDtLoc : dtIntoInnerFn.localsValidSize T = true) (hDtConv : func.calling_convention = dtIntoInnerFn.calling_convention)
    (hDtRet : dtIntoInnerFn.locals.get dtIntoInnerFn.ret = some H_T.semInterp.resolvedTy.ty) (hDtArgs : dtIntoInnerFn.args = [dc0]) (hDtA0 : dtIntoInnerFn.locals.get dc0 = some cfg.dtTy)
    (hDtSpec : ⊢@{IProp GF} ∀ inner_mv : MrValue, lfn_spec pc TermPost dtIntoInnerFn
      (spinMutexUnsyncSpec (fun _ args => iprop(⌜args = [(cfg.dtWrapMv inner_mv, cfg.dtTy)]⌝)) (fun _ rv => iprop(⌜rv = inner_mv⌝)))) :
    ⊢@{IProp GF} lfn_wp pc TermPost func (spinMutexIntoInnerAuthSpec cfg Inv γt_canon mtxSem br a mv_mtx) := by
  have hwf_ret := (Function.wf_locals_get hwf hfret).1; have hwf_a0 := (Function.wf_locals_get hwf hfa0).1
  have hwf_dt := (Function.wf_locals_get hwf hfdt).1
  have hsz_dt := ty_wf_layout_sized_validSize T pc.env.prog cfg.dtTy cfg.dtSz cfg.dtAl cfg.hdt_wf cfg.hdt_lay
  refine sm_enter_1arg_inbounds TermPost func ret a0 b0 cfg.rty.ty H_T.semInterp.resolvedTy.ty cfg.head.headSizeAndAlign.1 cfg.dtSz cfg.head.align cfg.dtAl
    mv_mtx (spinMutexIntoInnerAuthSpec cfg Inv γt_canon mtxSem br a mv_mtx)
    (fun γt => iprop((spinMutexHiTyRelWithSem cfg Inv γt_canon mtxSem br).hiOwnVal γt a mv_mtx ∗ NaPool γt (↑unsyncN)))
    hargs hret hstart hfret hfa0 cfg.tuple_layout? cfg.hT_lay (fun γt args => by
      dsimp only [spinMutexIntoInnerAuthSpec, spinMutexUnsyncSpec]
      iintro ⟨⟨%ha, Ho⟩, Hpu⟩; isplitr; { ipureintro; exact ha }; iframe Ho Hpu) ?_
  intro γt γf F tid callers caller_fr nb ub caller_ret_ptr up fr_locals ret_ptr p0 id_ret id0 hprov_ret hprov0 ⟨hpos0, hal0, hinb0⟩ hsorted hperm0
  iintro ⟨⟨Hown_mtx, Hpu⟩, Htok_ret, Hun_ret, Htok0, Hp0, HdstU, Hcont⟩
  let κ := InstCtx.empty (T := T) (GF := GF) (pc := pc) (sem := SemCtx.empty)
  let fr0 : StackFrame (BasicMem T) := ⟨func, fr_locals, .BackToCaller (some nb) ub caller_ret_ptr, b0, 0, ()⟩
  -- 1. Eliminate `H_mtx.hiOwnVal` at `⊤` before `Validate a0 true` (whose `▷` unwraps `▷ ∃ x`)
  iapply LCfgWP_fupd
  imod (spinMutex_into_inner_hiOwnVal_elim cfg Inv γt_canon mtxSem br γt a mv_mtx ⊤ (CoPset.subseteq_trans (spinMutexN_sub_syncN a.cid_lk) CoPset.subseteq_top)) $$ Hown_mtx with
    ⟨%b, %mv_dt, %inner_mv, %⟨hmv_eq, hmw⟩, Hlater_x⟩
  imodintro; subst hmv_eq hmw
  have hd_tok : H_T.hiDerefTok inner_mv ⊢@{IProp GF} WPi (embedLangStep tid (pc.env.checkValueDerefLang inner_mv H_T.semInterp.resolvedTy.ty).run) @>
      langH T (threadWP pc.env TermPost) NoErrPost; ⊤ {{ fun () => H_T.hiDerefTok inner_mv }} := H_T.hi_check_deref (threadWP pc.env TermPost) ⊤ tid inner_mv
  have hd_dt : H_T.hiDerefTok inner_mv ⊢@{IProp GF} WPi (embedLangStep tid (pc.env.checkValueDerefLang (cfg.dtWrapMv inner_mv) cfg.dtTy).run) @>
      langH T (threadWP pc.env TermPost) NoErrPost; ⊤ {{ fun () => H_T.hiDerefTok inner_mv }} := cfg.hdt_check_deref (threadWP pc.env TermPost) ⊤ tid inner_mv _ _ hd_tok
  have hd_rty : H_T.hiDerefTok inner_mv ⊢@{IProp GF} WPi (embedLangStep tid (pc.env.checkValueDerefLang (.Tuple [cfg.lkValOfBool b, cfg.dtWrapMv inner_mv]) cfg.rty.ty).run) @>
      langH T (threadWP pc.env TermPost) NoErrPost; ⊤ {{ fun () => H_T.hiDerefTok inner_mv }} := by
    have hw_lk : ⊢@{IProp GF} WPi (embedLangStep tid (pc.env.checkValueDerefLang (cfg.lkValOfBool b) cfg.lkTy).run) @> langH T (threadWP pc.env TermPost) NoErrPost; ⊤ {{ fun () => emp }} := by
      iapply (iwp_checkValueDerefLang_of_noSafePtrs (threadWP pc.env TermPost) NoErrPost tid (Ms := ⊤) pc.env (cfg.lkValOfBool b) cfg.lkTy cfg.hlk_noSafe); iapply cfg.lk_live_pts_val_valid
    rw [cfg.hrty_ty]
    iapply (iwp_checkValueDerefLang_tuple (threadWP pc.env TermPost) NoErrPost tid pc.env [cfg.lkValOfBool b, cfg.dtWrapMv inner_mv] [(cfg.off_lk, cfg.lkTy), (cfg.off_dt, cfg.dtTy)] cfg.head)
    iapply (iwp_checkTupleFieldsDerefLang_cons (threadWP pc.env TermPost) NoErrPost tid pc.env (cfg.lkValOfBool b) [cfg.dtWrapMv inner_mv] cfg.off_lk cfg.lkTy [(cfg.off_dt, cfg.dtTy)]
      (H_T.hiDerefTok inner_mv) (H_T.hiDerefTok inner_mv) (H_T.hiDerefTok inner_mv))
    · iintro Htok; ihave Hw := hw_lk; iapply wpi_wand $$ Hw; iintro %_ _; iexact Htok
    · iapply (iwp_checkTupleFieldsDerefLang_cons (threadWP pc.env TermPost) NoErrPost tid pc.env (cfg.dtWrapMv inner_mv) [] cfg.off_dt cfg.dtTy []
        (H_T.hiDerefTok inner_mv) (H_T.hiDerefTok inner_mv) (H_T.hiDerefTok inner_mv))
      · exact hd_dt
      · iintro Htok; iapply (iwp_checkTupleFieldsDerefLang_nil (threadWP pc.env TermPost) NoErrPost tid pc.env); iexact Htok
  -- 2. Validate a0 (strip ▷ to extract `x, hiOwnVal, Inv x, hiDerefTok`)
  iapply (sm_lcfg_validate hwide κ γt γf TermPost tid _ (callers ++ [caller_fr]) fr0 up _ a0 true cfg.rty.ty p0 (.Tuple [cfg.lkValOfBool b, cfg.dtWrapMv inner_mv]) (H_T.hiDerefTok inner_mv)
    hbb0 rfl rfl hfa0 (specMap_get_of_perm_sorted hsorted hperm0 (by simp)) hwf_a0 hd_rty)
  inext; icases Hlater_x with ⟨%x, Hx, HInv⟩; icases H_T.hiOwnVal_acc_deref γt x inner_mv $$ Hx with ⟨Hdtok, Hwand_d⟩
  isplitl [Hp0]; { iexact Hp0 }; isplitl [Hdtok]; { iexact Hdtok }; iintro Hp0 Hdtok; rw [show fr0.next_stmt + 1 = 1 from rfl]
  -- 3. StorageLive t_dt, Assign t_dt := a0.1
  have hnone1 : fr0.locals.get t_dt = none := specMap_get_none_of_perm_not_mem hsorted hperm0 (fun _ hm => by simp [hdist.1, hdist.2] at hm)
  iapply (sm_lcfg_storageLive κ γt γf TermPost tid _ (callers ++ [caller_fr]) { fr0 with next_stmt := 1 } up _ t_dt cfg.dtTy cfg.dtSz cfg.dtAl hbb0 rfl rfl hfdt cfg.hdt_lay hnone1 hsz_dt hsorted)
  inext; iintro %id_dt %addr_dt %⟨_, _, _, hsorted1, hperm1⟩ Htok_dt Hun_dt; rw [show ({ fr0 with next_stmt := 1 } : StackFrame (BasicMem T)).next_stmt + 1 = 2 from rfl]
  let p_dt : ThinPointer (BasicProvenance Unit) := { addr := addr_dt, provenance := some (id_dt, ()) }
  let locs1 := fr0.locals.insertOnly t_dt p_dt
  have hperm1' : locs1.entries.Perm [(t_dt, p_dt), (ret, ret_ptr), (a0, p0)] := hperm1.trans (List.Perm.cons _ hperm0)
  iapply (sm_lcfg_assign_load_spinMutex_data_uninit hwide κ γt γf TermPost tid _ (callers ++ [caller_fr]) { fr0 with locals := locs1, next_stmt := 2 } up _ cfg t_dt a0 p_dt p0 id0 b inner_mv (H_T.hiDerefTok inner_mv)
    hbb0 rfl rfl hfdt (specMap_get_of_perm_sorted hsorted1 hperm1' (by simp)) hfa0 (specMap_get_of_perm_sorted hsorted1 hperm1' (by simp)) hprov0 hpos0 hal0 hinb0 hfit_dt hinb_off_dt hd_dt)
  inext; isplitl [Hun_dt]; { iexact Hun_dt }; isplitl [Htok0]; { iexact Htok0 }; isplitl [Hp0]; { iexact Hp0 }; isplitl [Hdtok]; { iexact Hdtok }
  iintro Hpt_dt Htok0 Hun0 Hdtok; rw [show ({ fr0 with locals := locs1, next_stmt := 2 } : StackFrame (BasicMem T)).next_stmt + 1 = 3 from rfl]
  -- 4. Call dtIntoInnerFn [t_dt] -> ret
  iapply (sm_lcfg_call_1arg_live hwide κ γt γf TermPost tid _ (callers ++ [caller_fr]) { fr0 with locals := locs1, next_stmt := 3 } up _ dtIntoInnerName dtIntoInnerFn dtPtr t_dt ret dc0
    cfg.dtTy cfg.dtTy H_T.semInterp.resolvedTy.ty H_T.semInterp.resolvedTy.ty p_dt ret_ptr (cfg.dtWrapMv inner_mv) b1 u1
    (spinMutexUnsyncSpec (fun _ args => iprop(⌜args = [(cfg.dtWrapMv inner_mv, cfg.dtTy)]⌝)) (fun _ rv => iprop(⌜rv = inner_mv⌝)))
    (H_T.hiDerefTok inner_mv) (NaPool γt (↑unsyncN)) (H_T.hiDerefTok inner_mv)
    hbb0 rfl rfl hfdt (specMap_get_of_perm_sorted hsorted1 hperm1' (by simp)) hwf_dt hfret (specMap_get_of_perm_sorted hsorted1 hperm1' (by simp))
    hDtPtr hDtFrom hDtWf hDtLoc hDtConv hDtRet hcompat_ret hDtArgs hDtA0 hcompat_dt hd_dt
    (by iintro ⟨Hdt, Hp⟩; dsimp only [spinMutexUnsyncSpec]; isplitr [Hdt]; { isplitr; { ipureintro; rfl }; iexact Hp }; iexact Hdt))
  inext; isplitl [Hun_ret]; { iexact Hun_ret }; isplitl [Hpt_dt]; { iexact Hpt_dt }; isplitl [Hdtok]; { iexact Hdtok }
  isplitr; { iapply hDtSpec $$ %inner_mv }; isplitl [Hpu]; { iexact Hpu }
  iintro %rv_in Hpost_in Hun_dt Hdtok Hpret; irevert Hpost_in; dsimp only [spinMutexUnsyncSpec]; iintro ⟨%hrv_in, Hpu⟩; subst rv_in
  -- 5. b1: opt validate ret, StorageDead t_dt, Return
  let frB1 := ({ fr0 with locals := locs1, next_stmt := 3 } : StackFrame (BasicMem T)).jumpToBlock b1
  have hb1_eq : b1_stmts = if (b1_stmts != []) then [.Validate (.Local ret) false] else [] := by rcases hb1 with rfl | rfl <;> rfl
  iapply (sm_lcfg_opt_validate hwide κ γt γf TermPost tid _ (callers ++ [caller_fr]) frB1 up (b1_stmts != []) [] [.StorageDead t_dt] .Return .Regular
    ret H_T.semInterp.resolvedTy.ty ret_ptr inner_mv (H_T.hiDerefTok inner_mv)
    (by have h := hbb1; rw [hb1_eq] at h; simpa [frB1, StackFrame.jumpToBlock, List.append_assoc] using h) rfl hfret (specMap_get_of_perm_sorted hsorted1 hperm1' (by simp)) hwf_ret hd_tok)
  isplitl [Hpret]; { iexact Hpret }; isplitl [Hdtok]; { iexact Hdtok }; iintro Hpret Hdtok
  let frD1 : StackFrame (BasicMem T) := { frB1 with next_stmt := ([] : List Statement).length + if (b1_stmts != []) then 1 else 0 }
  iapply (sm_lcfg_storageDead_uninit κ γt γf TermPost tid _ (callers ++ [caller_fr]) frD1 up _ t_dt cfg.dtTy cfg.dtSz cfg.dtAl p_dt id_dt
    hbb1 (by rcases hb1 with rfl | rfl <;> rfl) (by rcases hb1 with rfl | rfl <;> rfl) hfdt cfg.hdt_lay hsorted1 (specMap_get_of_perm_sorted hsorted1 hperm1' (by simp)) rfl)
  inext; isplitl [Htok_dt]; { iexact Htok_dt }; isplitl [Hun_dt]; { iexact Hun_dt }; iintro %locs2 %⟨hsorted2, hperm2_raw⟩
  have hperm2 : locs2.entries.Perm [(ret, ret_ptr), (a0, p0)] := (hperm2_raw.symm.trans hperm1').cons_inv
  let frEnd : StackFrame (BasicMem T) := { frD1 with locals := locs2, next_stmt := frD1.next_stmt + 1 }
  have hfn_end : frEnd.func = func := rfl
  have hperm_end : List.Perm frEnd.locals.entries ((frEnd.func.ret, ret_ptr) :: [(a0, p0)]) := by rw [hfn_end, hret]; exact hperm2
  iapply (sm_return_live hwide κ γt γf TermPost tid _ caller_fr frEnd callers up _ nb ub caller_ret_ptr ret_ptr H_T.semInterp.resolvedTy.ty inner_mv
    id_ret cfg.dtSz cfg.dtAl [(a0, p0)] (H_T.hiDerefTok inner_mv) hbb1 (by rcases hb1 with rfl | rfl <;> rfl) rfl rfl (by rw [hfn_end, hret]; exact hfret) hsorted2 hperm_end hprov_ret cfg.hT_lay hwf_ret hd_tok)
  isplitl [Hdtok]; { iexact Hdtok }; isplitl [Htok_ret]; { iexact Htok_ret }; isplitl [Hpret]; { iexact Hpret }
  isplitl [Htok0 Hun0]; { dsimp only [listSep]; isplitl [Htok0 Hun0]; { rw [hfn_end]; iapply (live_local_slot_res_of_uninit pc.env func a0 p0 id0 cfg.head.headSizeAndAlign.1 cfg.head.align cfg.rty.ty hfa0 cfg.tuple_layout? hprov0); iframe Htok0 Hun0 }; itrivial }
  isplitl [HdstU]; { iexact HdstU }; iintro Hdtok Hpo_f Hc_pts
  ihave Hx' := Hwand_d $$ Hdtok
  iapply Hcont $$ [] [Hx' HInv Hpu] Hpo_f Hc_pts
  · ipureintro; exact Thread.jumpToBlock_append_singleton callers caller_fr .Enabled up nb
  · dsimp only [spinMutexIntoInnerAuthSpec, spinMutexUnsyncSpec]; isplitr [Hpu]
    · iexists x; iframe Hx' HInv
    · iexact Hpu

theorem spinMutexIntoInner_wp_lfn_wp (hwide : Target.WidePtrWf T) [hs_T : HiSend H_T]
    (cfg : SpinMutexLayoutCfg T pc H_T) (Inv : H_T.HiTy → IProp GF) (γt_canon : LLBCThreadId) (mtxSem : SemTyInterp T GF pc) (br : SpinMutexSemBridge cfg mtxSem)
    {Eff : _root_.ITree.Effect.{0}} [SpinMutexE H_T.HiTy -< Eff] (MSpecs : MagicSpecs GF Eff) (ms : SpinMutexMagicSub GF Eff H_T.HiTy MSpecs)
    (TermPost : TerminationInfo → IProp GF) (func dtIntoInnerFn : Function) (dtIntoInnerName : FnName)
    (ret a0 t_dt dc0 : LocalName) (b0 b1 : BbName) (u1 : Option BbName) (b1_stmts : List Statement)
    (Φ : H_T.HiTy → IProp GF) (a : SpinMutexId) (mv_mtx : MrValue)
    (hfit_dt : cfg.off_dt.raw + cfg.dtSz.raw ≤ cfg.head.headSizeAndAlign.1.raw)
    (hinb_off_dt : SpecInt.inBounds cfg.off_dt.bytes .Signed (Target.ptrSize T) = true)
    (hwf : func.Wf T pc.env.prog) (hargs : func.args = [a0]) (hret : func.ret = ret) (hstart : func.start = b0)
    (hdist : t_dt ≠ ret ∧ t_dt ≠ a0)
    (hfret : func.locals.get ret = some H_T.semInterp.resolvedTy.ty) (hfa0 : func.locals.get a0 = some cfg.rty.ty) (hfdt : func.locals.get t_dt = some cfg.dtTy)
    (hcompat_dt : checkAbiCompatibility cfg.dtTy cfg.dtTy = .ret true)
    (hcompat_ret : checkAbiCompatibility H_T.semInterp.resolvedTy.ty H_T.semInterp.resolvedTy.ty = .ret true)
    (hbb0 : func.blocks.get b0 = some ⟨[.Validate (.Local a0) true, .StorageLive t_dt,
        .Assign (.Local t_dt) (.Load (.Field (.Local a0) 1))],
      .Call (.Constant (.FnPointer dtIntoInnerName) (.Ptr .FnPtr)) func.calling_convention [.InPlace (.Local t_dt)] (.Local ret) (some b1) u1, .Regular⟩)
    (hbb1 : func.blocks.get b1 = some ⟨b1_stmts ++ [.StorageDead t_dt], .Return, .Regular⟩)
    (hb1 : b1_stmts = [] ∨ b1_stmts = [.Validate (.Local ret) false])
    (dtPtr : ThinPointer (BasicProvenance Unit))
    (hDtPtr : pc.env.fn_ptrs.get dtIntoInnerName = some dtPtr) (hDtFrom : (pc.env.fnFromPtr (.Ptr (dtPtr.widen none))).run = .ret (.ok dtIntoInnerFn))
    (hDtWf : Function.Wf T dtIntoInnerFn pc.env.prog) (hDtLoc : dtIntoInnerFn.localsValidSize T = true) (hDtConv : func.calling_convention = dtIntoInnerFn.calling_convention)
    (hDtRet : dtIntoInnerFn.locals.get dtIntoInnerFn.ret = some H_T.semInterp.resolvedTy.ty) (hDtArgs : dtIntoInnerFn.args = [dc0]) (hDtA0 : dtIntoInnerFn.locals.get dc0 = some cfg.dtTy)
    (hDtSpec : ⊢@{IProp GF} ∀ inner_mv : MrValue, lfn_spec pc TermPost dtIntoInnerFn
      (spinMutexUnsyncSpec (fun _ args => iprop(⌜args = [(cfg.dtWrapMv inner_mv, cfg.dtTy)]⌝)) (fun _ rv => iprop(⌜rv = inner_mv⌝)))) :
    ⊢@{IProp GF} lfn_wp pc TermPost func (spinMutexIntoInnerWpSpec cfg Inv γt_canon mtxSem br MSpecs TermPost Φ a mv_mtx) := by
  iapply (spinMutexIntoInner_wp_lfn_wp_of_auth cfg Inv γt_canon mtxSem br MSpecs ms TermPost func Φ a mv_mtx)
  exact spinMutexIntoInner_auth_lfn_wp hwide cfg Inv γt_canon mtxSem br TermPost func dtIntoInnerFn dtIntoInnerName
    ret a0 t_dt dc0 b0 b1 u1 b1_stmts a mv_mtx hfit_dt hinb_off_dt
    hwf hargs hret hstart hdist hfret hfa0 hfdt hcompat_dt hcompat_ret hbb0 hbb1 hb1
    dtPtr hDtPtr hDtFrom hDtWf hDtLoc hDtConv hDtRet hDtArgs hDtA0 hDtSpec

end SpinMutexExclusiveOps

/-! ## Section 6: Silent Kernel Sanity Canaries (`0` Banned Tokens) -/

section SpinMutexGuardCanaries

private example {GF : BundledGFunctors} {hlc : HasLC} [InvGS_gen hlc GF]
    {TermPost : TerminationInfo → IProp GF} (g : SpinMutexGuardVal Nat)
    (Φ : Nat × (Nat → _root_.ITree.ITree (termE ⊕ₑ SpinMutexE Nat) (SpinMutexGuardVal Nat)) → IProp GF) :
    Φ (g.val, fun x_new => pure (g.setVal x_new)) ⊢@{IProp GF}
      wpWith (spinMutexCoupledMagicSpecs Nat) ⊤ TermPost (spin_mutex_guard_deref_mut_back_itree g) Φ :=
  wpWith_spin_mutex_guard_deref_mut_back_coupled (spinMutexCoupledMagicSpecs Nat) g Φ

private example {GF : BundledGFunctors} {hlc : HasLC} [InvGS_gen hlc GF]
    {TermPost : TerminationInfo → IProp GF} (mid : MutexId) (x_old : Nat)
    (Φ : Nat × (Nat → _root_.ITree.ITree (termE ⊕ₑ SpinMutexE Nat) Unit) → IProp GF) :
    wpWith (spinMutexCoupledMagicSpecs Nat) ⊤ TermPost (spin_mutex_get_mut_back_closure_itree mid) Φ ⊢@{IProp GF}
      |={⊤}=> Φ (x_old, fun x_new => spin_mutex_get_mut_back_itree mid x_new) :=
  wpWith_spin_mutex_get_mut_back_closure_consume (SpinMutexMagicSub.ofCoupled Nat) mid x_old Φ

private example {GF : BundledGFunctors} {hlc : HasLC} [InvGS_gen hlc GF]
    {TermPost : TerminationInfo → IProp GF} (mid : MutexId) (x_new : Nat) (Ψ : Unit → IProp GF) :
    wpWith (spinMutexCoupledMagicSpecs Nat) ⊤ TermPost (SpinMutexE.release (Eff := termE ⊕ₑ SpinMutexE Nat) mid x_new) Ψ ⊢@{IProp GF} |={⊤}=> Ψ () :=
  wpWith_spin_mutex_release_consume (SpinMutexMagicSub.ofCoupled Nat) mid x_new Ψ

private theorem spinMutexGuard_canary_deref_hi {T : Type} [Target T] {GF : BundledGFunctors} {hlc : HasLC}
    [InvGS_gen hlc GF] [BasicMemGS T GF] [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF] [LLBCBaseGS GF]
    {Eff₀ : _root_.ITree.Effect.{0}} {pc : ProgCtx T} {H_T : HiTyRel T GF Eff₀ pc}
    (cfg : SpinMutexLayoutCfg T pc H_T) (gcfg : SpinMutexGuardLayoutCfg T cfg) (dtBr : SpinMutexDtPlaceBridge cfg)
    (Inv : H_T.HiTy → IProp GF) (γt_canon : LLBCThreadId) (mtxSem : SemTyInterp T GF pc) (br : SpinMutexSemBridge cfg mtxSem)
    (gdPt : PointeeInfo) (TermPost : TerminationInfo → IProp GF) (func : Function) (Φ : H_T.HiTy → IProp GF)
    (p_gd p_mtx : MrPlace) (a : SpinMutexId) (u : LLBCVal) (x : H_T.HiTy)
    (hfit_dt : cfg.off_dt.raw + cfg.dtSz.raw ≤ cfg.head.headSizeAndAlign.1.raw) :
    lfn_wp pc TermPost func (spinMutexGuardDerefAuthSpec cfg gcfg Inv γt_canon mtxSem br gdPt 1 p_gd p_mtx a u x) ⊢@{IProp GF}
      lfn_wp pc TermPost func (spinMutexGuardDerefHiWpSpec cfg gcfg Inv γt_canon mtxSem br gdPt
        (spinMutexCoupledMagicSpecs H_T.HiTy) TermPost Φ 1 p_gd p_mtx a u x) :=
  spinMutexGuardDeref_hi_wp_lfn_wp_of_auth cfg gcfg dtBr Inv γt_canon mtxSem br gdPt
    (spinMutexCoupledMagicSpecs H_T.HiTy) TermPost func Φ 1 p_gd p_mtx a u x hfit_dt (Or.inl rfl)

private theorem spinMutexGuard_canary_derefMut_hiBack {T : Type} [Target T] {GF : BundledGFunctors} {hlc : HasLC}
    [InvGS_gen hlc GF] [BasicMemGS T GF] [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF] [LLBCBaseGS GF]
    {Eff₀ : _root_.ITree.Effect.{0}} {pc : ProgCtx T} {H_T : HiTyRel T GF Eff₀ pc}
    (cfg : SpinMutexLayoutCfg T pc H_T) (gcfg : SpinMutexGuardLayoutCfg T cfg) (dtBr : SpinMutexDtPlaceBridge cfg)
    (Inv : H_T.HiTy → IProp GF) (γt_canon : LLBCThreadId) (mtxSem : SemTyInterp T GF pc) (br : SpinMutexSemBridge cfg mtxSem)
    (gdPt : PointeeInfo) (TermPost : TerminationInfo → IProp GF) (func : Function)
    (Φ : (H_T.HiTy × (H_T.HiTy → _root_.ITree.ITree (termE ⊕ₑ SpinMutexE H_T.HiTy) (SpinMutexGuardVal H_T.HiTy))) → IProp GF)
    (p_gd p_mtx : MrPlace) (a : SpinMutexId) (u : LLBCVal) (x : H_T.HiTy)
    (hfit_dt : cfg.off_dt.raw + cfg.dtSz.raw ≤ cfg.head.headSizeAndAlign.1.raw) :
    lfn_wp pc TermPost func (spinMutexGuardDerefMutAuthSpec cfg gcfg Inv γt_canon mtxSem br gdPt 1 p_gd p_mtx a u x) ⊢@{IProp GF}
      lfn_wp pc TermPost func (spinMutexGuardDerefMutHiBackWpSpec cfg gcfg Inv γt_canon mtxSem br gdPt
        (spinMutexCoupledMagicSpecs H_T.HiTy) TermPost Φ 1 p_gd p_mtx a u x) :=
  spinMutexGuardDerefMut_hi_back_wp_lfn_wp_of_auth cfg gcfg dtBr Inv γt_canon mtxSem br gdPt
    (spinMutexCoupledMagicSpecs H_T.HiTy) TermPost func Φ 1 p_gd p_mtx a u x hfit_dt (Or.inl rfl)

private theorem spinMutexGuard_canary_dropGlue_consume {T : Type} [Target T] {GF : BundledGFunctors} {hlc : HasLC}
    [InvGS_gen hlc GF] [BasicMemGS T GF] [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF] [LLBCBaseGS GF]
    {Eff₀ : _root_.ITree.Effect.{0}} {pc : ProgCtx T} {H_T : HiTyRel T GF Eff₀ pc}
    (cfg : SpinMutexLayoutCfg T pc H_T) (gcfg : SpinMutexGuardLayoutCfg T cfg)
    (Inv : H_T.HiTy → IProp GF) (γt_canon : LLBCThreadId) (mtxSem : SemTyInterp T GF pc) (br : SpinMutexSemBridge cfg mtxSem)
    (TermPost : TerminationInfo → IProp GF) (func : Function) (Φ : Unit → IProp GF)
    (q : Qp) (p_gd p_mtx : MrPlace) (a : SpinMutexId) (u : LLBCVal) (x : H_T.HiTy) :
    lfn_wp pc TermPost func (spinMutexGuardDropGlueAuthSpec cfg gcfg Inv γt_canon mtxSem br q p_gd p_mtx a u x) ⊢@{IProp GF}
      lfn_wp pc TermPost func (spinMutexGuardDropGlueWpSpec cfg gcfg Inv γt_canon mtxSem br
        (spinMutexCoupledMagicSpecs H_T.HiTy) TermPost Φ q p_gd p_mtx a u x) :=
  spinMutexGuardDropGlue_wp_lfn_wp_of_auth cfg gcfg Inv γt_canon mtxSem br
    (spinMutexCoupledMagicSpecs H_T.HiTy) (SpinMutexMagicSub.ofCoupled H_T.HiTy) TermPost func Φ q p_gd p_mtx a u x

private theorem spinMutex_canary_getMut_hiBack {T : Type} [Target T] {GF : BundledGFunctors} {hlc : HasLC}
    [InvGS_gen hlc GF] [BasicMemGS T GF] [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF] [LLBCBaseGS GF]
    {Eff₀ : _root_.ITree.Effect.{0}} {pc : ProgCtx T} {H_T : HiTyRel T GF Eff₀ pc}
    (cfg : SpinMutexLayoutCfg T pc H_T) (gcfg : SpinMutexGuardLayoutCfg T cfg)
    (Inv : H_T.HiTy → IProp GF) (γt_canon : LLBCThreadId) (mtxSem : SemTyInterp T GF pc) (br : SpinMutexSemBridge cfg mtxSem)
    (TermPost : TerminationInfo → IProp GF) (func : Function)
    (Φ : (H_T.HiTy × (H_T.HiTy → _root_.ITree.ITree (termE ⊕ₑ SpinMutexE H_T.HiTy) Unit)) → IProp GF)
    (p_mtx : MrPlace) (a : SpinMutexId) (v_mtx : LLBCVal) :
    lfn_wp pc TermPost func (spinMutexGetMutAuthSpec cfg gcfg Inv γt_canon mtxSem br p_mtx a v_mtx) ⊢@{IProp GF}
      lfn_wp pc TermPost func (spinMutexGetMutHiBackWpSpec cfg gcfg Inv γt_canon mtxSem br
        (spinMutexCoupledMagicSpecs H_T.HiTy) TermPost Φ p_mtx a v_mtx) :=
  spinMutexGetMut_hi_back_wp_lfn_wp_of_auth cfg gcfg Inv γt_canon mtxSem br
    (spinMutexCoupledMagicSpecs H_T.HiTy) (SpinMutexMagicSub.ofCoupled H_T.HiTy) TermPost func Φ p_mtx a v_mtx

private theorem spinMutex_canary_intoInner {T : Type} [Target T] {GF : BundledGFunctors} {hlc : HasLC}
    [InvGS_gen hlc GF] [BasicMemGS T GF] [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF] [LLBCBaseGS GF]
    {Eff₀ : _root_.ITree.Effect.{0}} {pc : ProgCtx T} {H_T : HiTyRel T GF Eff₀ pc}
    (cfg : SpinMutexLayoutCfg T pc H_T) (Inv : H_T.HiTy → IProp GF) (γt_canon : LLBCThreadId) (mtxSem : SemTyInterp T GF pc)
    (br : SpinMutexSemBridge cfg mtxSem) (TermPost : TerminationInfo → IProp GF) (func : Function) (Φ : H_T.HiTy → IProp GF)
    (a : SpinMutexId) (mv_mtx : MrValue) :
    lfn_wp pc TermPost func (spinMutexIntoInnerAuthSpec cfg Inv γt_canon mtxSem br a mv_mtx) ⊢@{IProp GF}
      lfn_wp pc TermPost func (spinMutexIntoInnerWpSpec cfg Inv γt_canon mtxSem br
        (spinMutexCoupledMagicSpecs H_T.HiTy) TermPost Φ a mv_mtx) :=
  spinMutexIntoInner_wp_lfn_wp_of_auth cfg Inv γt_canon mtxSem br
    (spinMutexCoupledMagicSpecs H_T.HiTy) (SpinMutexMagicSub.ofCoupled H_T.HiTy) TermPost func Φ a mv_mtx

end SpinMutexGuardCanaries

end Aeneas.Stdlib
