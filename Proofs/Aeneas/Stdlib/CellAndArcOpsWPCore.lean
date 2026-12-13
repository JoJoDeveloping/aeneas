/-
  Standard Library `Cell<T>` Core WP Specifications (`Aeneas.Stdlib.CellAndArcOpsWPCore`).

  Wave-4A Part A companion module (`M72a1`, decoupled from `OwnVal*` / `OwnState*`;
  see `ArcOpsWPCore` for Part B `alloc::sync::Arc<T>`) providing:
  - **Section 1**: `NaPool γt (↑unsyncN)` absorption & view-shift combinators for `LFnSpec` / `lfn_wp`,
    plus Layer-2 `Cell<T>` operational/inbounds bridges over `CellAndArcHiRel`.
  - **Section 2 (Part A Layer 1)**: `core::cell::Cell<T>` functional `ITree` models
    (`cell_new_itree`, `cell_get_itree`, `cell_set_itree`, `cell_replace_itree`,
    `cell_get_mut_itree`, `cell_into_inner_itree`) over `[CellE α -< Eff]` and `wpWith` coupling
    laws (`CellMagicCompat`, `CellMagicSub`, `cellMagicSpecs`).
  - **Section 3 (Part A Layer 2)**: `NaPool γt (↑unsyncN)`-absorbing `LFnSpec`s and parametric
    MiniRust CFG `lfn_wp` proofs for `Cell::{new, get, set, replace, get_mut, into_inner}`
    (both `cellLogicalAuth`-indexed and `wpWith`-coupled via `cellMagicSpecs`, with explicit
    `(p : MrPlace)` parameters on every `&self` / `&mut self` spec).
  - **Section 4**: Silent `Cell<T>` kernel sanity checks (`0` banned tokens).
-/
import Proofs.Aeneas.Stdlib.CellAndArcHiRel
import Proofs.Aeneas.Stdlib.PromotedCache4
import Proofs.Aeneas.ITree.Tactics
import Proofs.LLBC.Showcases.UnsafeCellAndArcImportedCell
import Proofs.LLBC.Showcases.UnsafeCellAndArcImportedArc
import Proofs.LLBC.Showcases.UnsafeCellAndArcImportedShims

set_option autoImplicit false
set_option relaxedAutoImplicit false

local stepindex Nat

namespace Aeneas.Stdlib

open _root_.Iris _root_.Iris.Std _root_.Iris.Algebra _root_.Iris.BI _root_.Iris.ProofMode
open _root_.IrisITree
open _root_.Specr _root_.MiniRust _root_.MiniRust.Iris
open _root_.LLBC _root_.LLBC.IrisExt _root_.LLBC.Lib _root_.LLBC.Showcases
open _root_.Aeneas.HiRel
open _root_.Aeneas.ITree hiding NoErrPost

/-! ## Section 1: `NaPool γt (↑unsyncN)` Absorption, `lfn_wp` View-Shifts, & Layer-2 Bridges -/

section NaPoolAndLfnWpCombinators

variable {T : Type} [Target T] {hlc : HasLC} {GF : BundledGFunctors}
  [InvGS_gen hlc GF] [BasicMemGS T GF] [LLBCBaseGS GF]

/-- Combine `NaPool γt (↑unsyncN)` with an arbitrary caller frame pool `NaPool γt F`. -/
theorem naPool_combine_unsyncN (γt : LLBCThreadId) (F : CoPset) :
    NaPool γt (↑unsyncN) ∗ NaPool γt F ⊢@{IProp GF}
      ⌜(↑unsyncN : CoPset) ⊆ (↑unsyncN ∪ F) ∧ F ## (↑unsyncN : CoPset)⌝ ∗
      NaPool γt (↑unsyncN ∪ F) := by
  iintro ⟨Hu, HF⟩
  icases NaPool_disjoint $$ Hu HF with %hdisj
  isplitr
  · ipureintro; exact ⟨fun x hx => LawfulSet.mem_union.mpr (Or.inl hx), LawfulSet.disjoint_symm hdisj⟩
  · iapply (NaPool_union hdisj).mpr; isplitl [Hu]; { iexact Hu }; iexact HF

/-- Split `NaPool γt (↑unsyncN ∪ F)` back into `NaPool γt (↑unsyncN) ∗ NaPool γt F`. -/
theorem naPool_split_unsyncN (γt : LLBCThreadId) (F : CoPset) (hdisj : F ## (↑unsyncN : CoPset)) :
    NaPool γt (↑unsyncN ∪ F) ⊢@{IProp GF} NaPool γt (↑unsyncN) ∗ NaPool γt F :=
  (NaPool_union (LawfulSet.disjoint_symm hdisj)).mp

/-- Package a `(Pre, Post)` pair into an `NaPool γt (↑unsyncN)`-absorbing `LFnSpec`. -/
noncomputable def mkUnsyncLFnSpec
    (Pre : LLBCThreadId → SpecList (MrValue × Ty) → IProp GF)
    (Post : LLBCThreadId → MrValue → IProp GF) : LFnSpec GF where
  Pre := fun γt args => iprop(Pre γt args ∗ NaPool γt (↑unsyncN))
  Post := fun γt rv => iprop(Post γt rv ∗ NaPool γt (↑unsyncN))

section LfnWpFupdCombinators

variable [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF]

/-- Fancy-update monotonicity for `lfn_wp`. -/
theorem lfn_wp_mono_fupd (pc : ProgCtx T) (TermPost : TerminationInfo → IProp GF)
    (func : Function) (spec₁ spec₂ : LFnSpec GF)
    (hPre : ∀ γt args, spec₂.Pre γt args ⊢@{IProp GF} |={⊤}=> spec₁.Pre γt args)
    (hPost : ∀ γt rv, spec₁.Post γt rv ⊢@{IProp GF} |={⊤}=> spec₂.Post γt rv) :
    lfn_wp pc TermPost func spec₁ ⊢@{IProp GF} lfn_wp pc TermPost func spec₂ := by
  unfold lfn_wp live_fn_wp
  iintro Hwp %γt %F %tid %callers %caller_fr %nb %ub %caller_ret_ptr %st %up
    %callee_fr %ret_ptr %arg_ptrs %args %callee_ret_ty %hp ⟨Hpre2, Hpool⟩ Hret Hargs Hdst Hcont
  iapply threadWP_fupd; imod (hPre γt args) $$ Hpre2 with Hpre1; imodintro
  iapply Hwp $$ %γt %F %tid %callers %caller_fr %nb %ub %caller_ret_ptr %st %up
    %callee_fr %ret_ptr %arg_ptrs %args %callee_ret_ty [] [Hpre1 Hpool] Hret Hargs Hdst [Hcont]
  · ipureintro; exact hp
  · isplitl [Hpre1]; { iexact Hpre1 }; iexact Hpool
  · iintro %rv %cth %hjmp ⟨Hp1, Hpool'⟩ Hpts
    iapply threadWP_fupd; imod (hPost γt rv) $$ Hp1 with Hp2; imodintro
    iapply Hcont $$ [] [Hp2 Hpool'] Hpts
    · ipureintro; exact hjmp
    · isplitl [Hp2]; { iexact Hp2 }; iexact Hpool'

/-- Fancy-update framing for `lfn_wp`: threads an extra thread-indexed resource `R γt`
    from `spec₂.Pre` across `spec₁` into `spec₂.Post`. -/
theorem lfn_wp_frame_fupd (pc : ProgCtx T) (TermPost : TerminationInfo → IProp GF)
    (func : Function) (spec₁ spec₂ : LFnSpec GF) (R : LLBCThreadId → IProp GF)
    (hPre : ∀ γt args, spec₂.Pre γt args ⊢@{IProp GF} |={⊤}=> spec₁.Pre γt args ∗ R γt)
    (hPost : ∀ γt rv, spec₁.Post γt rv ∗ R γt ⊢@{IProp GF} |={⊤}=> spec₂.Post γt rv) :
    lfn_wp pc TermPost func spec₁ ⊢@{IProp GF} lfn_wp pc TermPost func spec₂ := by
  unfold lfn_wp live_fn_wp
  iintro Hwp %γt %F %tid %callers %caller_fr %nb %ub %caller_ret_ptr %st %up
    %callee_fr %ret_ptr %arg_ptrs %args %callee_ret_ty %hp ⟨Hpre2, Hpool⟩ Hret Hargs Hdst Hcont
  iapply threadWP_fupd; imod (hPre γt args) $$ Hpre2 with ⟨Hpre1, HR⟩; imodintro
  iapply Hwp $$ %γt %F %tid %callers %caller_fr %nb %ub %caller_ret_ptr %st %up
    %callee_fr %ret_ptr %arg_ptrs %args %callee_ret_ty [] [Hpre1 Hpool] Hret Hargs Hdst [HR Hcont]
  · ipureintro; exact hp
  · isplitl [Hpre1]; { iexact Hpre1 }; iexact Hpool
  · iintro %rv %cth %hjmp ⟨Hp1, Hpool'⟩ Hpts
    iapply threadWP_fupd; imod (hPost γt rv) $$ [Hp1 HR] with Hp2; { iframe Hp1 HR }; imodintro
    iapply Hcont $$ [] [Hp2 Hpool'] Hpts
    · ipureintro; exact hjmp
    · isplitl [Hp2]; { iexact Hp2 }; iexact Hpool'

/-- Persistent `lfn_spec` counterpart of `lfn_wp_mono_fupd`. -/
theorem lfn_spec_mono_fupd (pc : ProgCtx T) (TermPost : TerminationInfo → IProp GF)
    (func : Function) (spec₁ spec₂ : LFnSpec GF)
    (hPre : ∀ γt args, spec₂.Pre γt args ⊢@{IProp GF} |={⊤}=> spec₁.Pre γt args)
    (hPost : ∀ γt rv, spec₁.Post γt rv ⊢@{IProp GF} |={⊤}=> spec₂.Post γt rv) :
    lfn_spec pc TermPost func spec₁ ⊢@{IProp GF} lfn_spec pc TermPost func spec₂ := by
  unfold lfn_spec; iintro #H; imodintro
  iapply (lfn_wp_mono_fupd pc TermPost func spec₁ spec₂ hPre hPost); iexact H

/-- Persistent `lfn_spec` counterpart of `lfn_wp_frame_fupd`. -/
theorem lfn_spec_frame_fupd (pc : ProgCtx T) (TermPost : TerminationInfo → IProp GF)
    (func : Function) (spec₁ spec₂ : LFnSpec GF) (R : LLBCThreadId → IProp GF)
    (hPre : ∀ γt args, spec₂.Pre γt args ⊢@{IProp GF} |={⊤}=> spec₁.Pre γt args ∗ R γt)
    (hPost : ∀ γt rv, spec₁.Post γt rv ∗ R γt ⊢@{IProp GF} |={⊤}=> spec₂.Post γt rv) :
    lfn_spec pc TermPost func spec₁ ⊢@{IProp GF} lfn_spec pc TermPost func spec₂ := by
  unfold lfn_spec; iintro #H; imodintro
  iapply (lfn_wp_frame_fupd pc TermPost func spec₁ spec₂ R hPre hPost); iexact H

/-- Lift any `(∀ γt F_all, ↑unsyncN ⊆ F_all → live_fn_spec ... (Pre ∗ NaPool γt F_all) ...)`
    proof into `lfn_wp` over `mkUnsyncLFnSpec Pre Post`. -/
theorem lfn_wp_of_pool_sub (pc : ProgCtx T) (TermPost : TerminationInfo → IProp GF) (func : Function)
    (Pre : LLBCThreadId → SpecList (MrValue × Ty) → IProp GF) (Post : LLBCThreadId → MrValue → IProp GF)
    (h : ∀ (γt : LLBCThreadId) (F_all : CoPset), (↑unsyncN : CoPset) ⊆ F_all →
      ⊢@{IProp GF} live_fn_spec pc.env TermPost func
        (fun args => iprop(Pre γt args ∗ NaPool γt F_all)) (fun rv => iprop(Post γt rv ∗ NaPool γt F_all))) :
    ⊢@{IProp GF} lfn_wp pc TermPost func (mkUnsyncLFnSpec Pre Post) := by
  unfold lfn_wp live_fn_wp; dsimp only [mkUnsyncLFnSpec]
  iintro %γt %F %tid %callers %caller_fr %nb %ub %caller_ret_ptr %st %up
    %callee_fr %ret_ptr %arg_ptrs %args %callee_ret_ty %hp ⟨⟨Hpre, Hu⟩, HF⟩ Hret Hargs Hdst Hcont
  icases naPool_combine_unsyncN γt F $$ [Hu HF] with ⟨%⟨hsub, hdisj⟩, HpoolU⟩; { iframe Hu HF }
  have hlive := h γt (↑unsyncN ∪ F) hsub; unfold live_fn_spec live_fn_wp at hlive; ihave #Hlive := hlive
  iapply Hlive $$ %tid %callers %caller_fr %nb %ub %caller_ret_ptr %st %up
    %callee_fr %ret_ptr %arg_ptrs %args %callee_ret_ty [] [Hpre HpoolU] Hret Hargs Hdst [Hcont]
  · ipureintro; exact hp
  · isplitl [Hpre]; { iexact Hpre }; iexact HpoolU
  · iintro %rv %cth %hjmp ⟨Hpost, HpoolU'⟩ Hpts
    icases naPool_split_unsyncN γt F hdisj $$ HpoolU' with ⟨Hu', HF'⟩
    iapply Hcont $$ [] [Hpost Hu' HF'] Hpts
    · ipureintro; exact hjmp
    · isplitl [Hpost Hu']; { isplitl [Hpost]; { iexact Hpost }; iexact Hu' }; iexact HF'

/-- Persistent `lfn_spec` wrapper around `lfn_wp_of_pool_sub`. -/
theorem lfn_spec_of_pool_sub (pc : ProgCtx T) (TermPost : TerminationInfo → IProp GF) (func : Function)
    (Pre : LLBCThreadId → SpecList (MrValue × Ty) → IProp GF) (Post : LLBCThreadId → MrValue → IProp GF)
    (h : ∀ (γt : LLBCThreadId) (F_all : CoPset), (↑unsyncN : CoPset) ⊆ F_all →
      ⊢@{IProp GF} live_fn_spec pc.env TermPost func
        (fun args => iprop(Pre γt args ∗ NaPool γt F_all)) (fun rv => iprop(Post γt rv ∗ NaPool γt F_all))) :
    ⊢@{IProp GF} lfn_spec pc TermPost func (mkUnsyncLFnSpec Pre Post) := by
  unfold lfn_spec; imodintro; exact lfn_wp_of_pool_sub pc TermPost func Pre Post h

/-- Frame any `lfn_wp` with `mkUnsyncLFnSpec` from an un-pooled `live_fn_spec` family. -/
theorem lfn_wp_of_live_fn_spec_unsyncN (pc : ProgCtx T) (TermPost : TerminationInfo → IProp GF) (func : Function)
    (Pre : LLBCThreadId → SpecList (MrValue × Ty) → IProp GF) (Post : LLBCThreadId → MrValue → IProp GF)
    (h : ∀ γt, ⊢@{IProp GF} live_fn_spec pc.env TermPost func (Pre γt) (Post γt)) :
    ⊢@{IProp GF} lfn_wp pc TermPost func (mkUnsyncLFnSpec Pre Post) := by
  unfold lfn_wp live_fn_wp; dsimp only [mkUnsyncLFnSpec]
  iintro %γt %F %tid %callers %caller_fr %nb %ub %caller_ret_ptr %st %up
    %callee_fr %ret_ptr %arg_ptrs %args %callee_ret_ty %hp ⟨⟨Hpre, Hu⟩, HF⟩ Hret Hargs Hdst Hcont
  have hlive := h γt; unfold live_fn_spec live_fn_wp at hlive; ihave #Hlive := hlive
  iapply Hlive $$ %tid %callers %caller_fr %nb %ub %caller_ret_ptr %st %up
    %callee_fr %ret_ptr %arg_ptrs %args %callee_ret_ty [] Hpre Hret Hargs Hdst [Hu HF Hcont]
  · ipureintro; exact hp
  · iintro %rv %cth %hjmp Hpost Hpts
    iapply Hcont $$ [] [Hpost Hu HF] Hpts
    · ipureintro; exact hjmp
    · isplitl [Hpost Hu]; { isplitl [Hpost]; { iexact Hpost }; iexact Hu }; iexact HF

end LfnWpFupdCombinators

end NaPoolAndLfnWpCombinators

section CellAndArcLayer2Bridges

variable {T : Type} [Target T] {hlc : HasLC} {GF : BundledGFunctors}
  [InvGS_gen hlc GF] [BasicMemGS T GF] [LLBCBaseGS GF]
  {Eff : _root_.ITree.Effect.{0}} {pc : ProgCtx T}

/-- Extract persistent alignment/metadata facts from `(cellHiTyRelWithSem H_T cellSem br).shrHiPlace`
    without opening `NaCInv` or `pcell`. -/
theorem cell_shrHiPlace_extract_meta [CellLibGS GF]
    (H_T : HiTyRel T GF Eff pc) [HiCopy H_T]
    (cellSem : SemTyInterp T GF pc) (br : CellSemBridge pc H_T.semInterp cellSem)
    (γt : LLBCThreadId) (q : Qp) (p : MrPlace) (a : _root_.Aeneas.ITree.CellId) (γ_na : GName) (u : LLBCVal) :
    (cellHiTyRelWithSem H_T cellSem br).shrHiPlace γt q p a γ_na u ⊢@{IProp GF}
      ⌜p.aligned = true ∧ br.al.isAligned p.ptr.thin_pointer.addr = true⌝ ∗
      (cellHiTyRelWithSem H_T cellSem br).shrHiPlace γt q p a γ_na u := by
  unfold HiTyRel.shrHiPlace
  cases u with
  | tuple fs =>
    rcases fs with _ | ⟨f, _ | _⟩
    · simp only [cellHiTyRelWithSem, cellShrRel]; iintro ⟨%hf, _⟩; cases hf
    · cases f with
      | unsafeCellShr cid γ_sh =>
        dsimp only [cellHiTyRelWithSem, cellShrRel]
        iintro ⟨Hshr, Hspl⟩
        ihave Hspl' := (br.shrPlace_iff γt q p (.tuple [.unsafeCellShr cid γ_sh])).mp $$ Hspl
        iunfold cellShrPlace at Hspl'
        icases Hspl' with ⟨%id, %off, %kind, %ba, %asz, %aal, %hpos, Hpm, #Hi, Hal, #Hinv_pc, Hown_pc⟩
        iunfold place_meta at Hpm
        icases Hpm with ⟨%k', %ba', %asz', %aal', %sz', %al', %hp, #Hi'⟩
        have hal_eq : al' = br.al := by have h := hp.2.2.2.1; rw [br.hCellLay] at h; cases h; rfl
        isplitr; · ipureintro; exact ⟨hp.1, hal_eq ▸ hp.2.2.2.2.2⟩
        isplitl [Hshr]; { iexact Hshr }
        iapply (br.shrPlace_iff γt q p (.tuple [.unsafeCellShr cid γ_sh])).mpr
        dsimp only [cellShrPlace]; iexists id, off, kind, ba, asz, aal
        isplitr; { ipureintro; exact hpos }
        isplitr; { unfold place_meta; iexists k', ba', asz', aal', sz', al'; isplitr; { ipureintro; exact hp }; iexact Hi' }
        iframe Hi Hal Hinv_pc Hown_pc
      | _ => simp only [cellHiTyRelWithSem, cellShrRel]; iintro ⟨%hf, _⟩; cases hf
    · simp only [cellHiTyRelWithSem, cellShrRel]; iintro ⟨%hf, _⟩; cases hf
  | _ => simp only [cellHiTyRelWithSem, cellShrRel]; iintro ⟨%hf, _⟩; cases hf

/-- Mask-opening `ptr_inbounds_alive` view-shift (`E = ⊤`) for `&Cell<T>` backed by
    `shrHiPlace ∗ cellLogicalAuth ∗ NaPool ∗ live_place_inbounds`, allowing
    `UnsafeCell::get` to validate `&UnsafeCell<T>` inside `NaCInv` without extra `alloc_alive`. -/
theorem cell_shrHiPlace_ptr_inbounds_vs [CellLibGS GF]
    (H_T : HiTyRel T GF Eff pc) [HiCopy H_T]
    (cellSem : SemTyInterp T GF pc) (br : CellSemBridge pc H_T.semInterp cellSem)
    (γt : LLBCThreadId) (q : Qp) (p : MrPlace) (a : _root_.Aeneas.ITree.CellId)
    (γ_na : GName) (u : LLBCVal) (x : H_T.HiTy) {F : CoPset} (hunsync_F : ↑unsyncN ⊆ F) :
    let D := iprop((cellHiTyRelWithSem H_T cellSem br).shrHiPlace γt q p a γ_na u ∗
      cellLogicalAuth H_T γt a x ∗ NaPool γt F ∗ live_place_inbounds T p br.sz);
    D ⊢@{IProp GF} |={⊤, ⊤}=> ∃ dq : DFrac,
      ptr_inbounds_alive T p.ptr.thin_pointer br.sz.bytes dq ∗
      (ptr_inbounds_alive T p.ptr.thin_pointer br.sz.bytes dq ={⊤, ⊤}=∗ D) := by
  intro D
  by_cases hz : br.sz.bytesNat = 0
  · have hzb : br.sz.bytes = 0 := by simp [Size.bytes]; exact hz
    iintro HD; imodintro; iexists .discard
    isplitr; { unfold ptr_inbounds_alive; simp only [hzb, ↓reduceIte]; itrivial }
    · iintro _; imodintro; iexact HD
  · have hpos : br.sz.bytesNat > 0 := Nat.pos_of_ne_zero hz
    have hne : br.sz.bytes ≠ 0 := by simp [Size.bytes]; exact hz
    have hgt0 : br.sz.bytes > 0 := by change (br.sz.raw : Int) > 0; simp [Size.bytesNat] at hpos; omega
    have hinb_eq : live_place_inbounds (T := T) (GF := GF) p br.sz =
        iprop(∃ id kind ba asz aal, ⌜p.ptr.thin_pointer.provenance = some (id, ()) ∧
          0 ≤ p.ptr.thin_pointer.addr - ba ∧ (p.ptr.thin_pointer.addr - ba) + br.sz.bytes ≤ asz.bytes⌝ ∗
          alloc_info (T := T) id kind ba asz aal) := by unfold live_place_inbounds; simp only [hz, ↓reduceIte]
    have hpi_eq : ∀ dq', (ptr_inbounds_alive (T := T) (GF := GF) p.ptr.thin_pointer br.sz.bytes dq' : IProp GF) =
        iprop(∃ id kind base_addr alloc_sz alloc_al, ⌜p.ptr.thin_pointer.provenance = some (id, ()) ∧
          0 ≤ p.ptr.thin_pointer.addr - base_addr ∧ (p.ptr.thin_pointer.addr - base_addr) + (br.sz.bytes.natAbs : Int) ≤ alloc_sz.bytes⌝ ∗
          alloc_info (T := T) id kind base_addr alloc_sz alloc_al ∗ alloc_alive (T := T) id kind alloc_sz dq') := by
      intro dq'; unfold ptr_inbounds_alive; simp only [hne, hgt0, ↓reduceIte]
    iintro ⟨Hshr, Hauth, Hpool, #Hinb⟩
    icases (show live_place_inbounds (T := T) (GF := GF) p br.sz ⊢
        iprop(∃ id kind ba asz aal, ⌜p.ptr.thin_pointer.provenance = some (id, ()) ∧
          0 ≤ p.ptr.thin_pointer.addr - ba ∧ (p.ptr.thin_pointer.addr - ba) + br.sz.bytes ≤ asz.bytes⌝ ∗
          alloc_info (T := T) id kind ba asz aal) from by rw [hinb_eq]) $$ Hinb with
      ⟨%id0, %kind0, %ba0, %asz0, %aal0, %⟨hprov0, hge0, hle0⟩, #Hinfo0⟩
    imod (cell_shrHiPlace_checkout_acc_withSem H_T cellSem br γt q p a γ_na u x
      (CoPset.subseteq_trans unsyncN_sub_syncN CoPset.subseteq_top) hunsync_F
      (CoPset.subseteq_trans pcellN_sub_syncN CoPset.subseteq_top)) $$ [Hshr Hauth Hpool] with
      ⟨%id, %kind, %ba, %asz, %aal, %mv_in, %⟨hprov, hpos_imp⟩, #Hinfo, Hal, Hpts, #Hhi, Hclose⟩; { iframe Hshr Hauth Hpool }
    have hid : id = id0 := by rw [hprov0] at hprov; cases hprov; rfl
    subst hid
    ihave %heq := alloc_info_agree (T := T) id kind kind0 ba ba0 asz asz0 aal aal0 $$ Hinfo Hinfo0
    obtain ⟨rfl, rfl, rfl, rfl⟩ := heq
    have hasz : asz.bytesNat > 0 := hpos_imp hpos
    have hhal : (if h : asz.bytesNat > 0 then alloc_alive_nat T id kind asz (.own q) (qp_nat_inv asz.bytesNat h) br.sz.bytesNat else emp) ⊢@{IProp GF}
        alloc_alive (T := T) id kind asz (scaleDFrac (.own q) (qpMulNat br.sz.bytesNat hpos (qp_nat_inv asz.bytesNat hasz))) := by
      rw [dite_eq_left_of_eq_true (eq_true hasz)]
      exact (alloc_alive_nat_pos id kind asz (.own q) (qp_nat_inv asz.bytesNat hasz) br.sz.bytesNat hpos).1
    ihave Hal' := hhal $$ Hal
    let dq_al := scaleDFrac (.own q) (qpMulNat br.sz.bytesNat hpos (qp_nat_inv asz.bytesNat hasz))
    imodintro; iexists dq_al
    isplitl [Hal']
    · rw [hpi_eq dq_al]; have hlen_nat : (br.sz.bytes.natAbs : Int) = br.sz.bytes := by simp [Size.bytes]
      iexists id, kind, ba, asz, aal; isplitr; { ipureintro; refine ⟨hprov0, hge0, ?_⟩; rw [hlen_nat]; exact hle0 }; iframe Hinfo0 Hal'
    · iintro Hpi'; rw [hpi_eq dq_al]
      icases Hpi' with ⟨%id', %k', %ba', %asz', %aal', %⟨hprov', _, _⟩, #Hi', Hal'⟩
      have hid' : id = id' := by rw [hprov'] at hprov; cases hprov; rfl
      subst hid'; ihave %heq' := alloc_info_agree (T := T) id kind k' ba ba' asz asz' aal aal' $$ Hinfo0 Hi'
      obtain ⟨rfl, rfl, rfl, rfl⟩ := heq'
      have Hal_nat : alloc_alive (T := T) id kind asz dq_al ⊢@{IProp GF}
          if h : asz.bytesNat > 0 then alloc_alive_nat T id kind asz (.own q) (qp_nat_inv asz.bytesNat h) br.sz.bytesNat else emp := by
        rw [dite_eq_left_of_eq_true (eq_true hasz)]
        exact (alloc_alive_nat_pos (T := T) (GF := GF) id kind asz (.own q) (qp_nat_inv asz.bytesNat hasz) br.sz.bytesNat hpos).2
      ihave Hal_nat' := Hal_nat $$ Hal'
      imod Hclose $$ %mv_in %x Hpts Hhi Hal_nat' with ⟨Hshr', Hauth', Hpool'⟩
      imodintro; dsimp only [D]; iframe Hshr' Hauth' Hpool' Hinb

/-- Unwrap `cellHiTyRelWithSem.hiOwnVal` + `cellLogicalAuth` into the inner `mv_in : T_ty`
    with `val_valid` and `H_T.hiOwnVal γt x mv_in`, while preserving `cellLogicalAuth H_T γt a x`
    for `Cell::into_inner`. -/
theorem cell_hiOwnVal_unwrap_withSem [CellLibGS GF]
    (H_T : HiTyRel T GF Eff pc) [HiCopy H_T]
    (cellSem : SemTyInterp T GF pc) (br : CellSemBridge pc H_T.semInterp cellSem)
    (γt : LLBCThreadId) (a : _root_.Aeneas.ITree.CellId) (x : H_T.HiTy) (mv_cell : MrValue) :
    (cellHiTyRelWithSem H_T cellSem br).hiOwnVal γt a mv_cell ∗ cellLogicalAuth H_T γt a x ⊢@{IProp GF}
      ∃ mv_in : MrValue, ⌜mv_cell = .Tuple [.Tuple [mv_in]]⌝ ∗
        val_valid T pc.env mv_in H_T.semInterp.resolvedTy.ty ∗
        H_T.hiOwnVal γt x mv_in ∗ cellLogicalAuth H_T γt a x := by
  cases mv_cell with
  | Tuple fs =>
    rcases fs with _ | ⟨f, _ | _⟩
    · simp only [cellHiTyRelWithSem, cellHiOwnVal]; iintro ⟨%hf, _⟩; cases hf
    · cases f with
      | Tuple fs' =>
        rcases fs' with _ | ⟨mv_in, _ | _⟩
        · simp only [cellHiTyRelWithSem, cellHiOwnVal]; iintro ⟨%hf, _⟩; cases hf
        · dsimp only [cellHiTyRelWithSem, cellHiOwnVal]
          iintro ⟨⟨%cid, %bs, %x_r, %hp, #Hval, _, _, _, _, Hcval⟩, Hauth_l⟩
          icases cellLogical_agree_eq H_T γt a x mv_in $$ Hauth_l Hcval with ⟨Hghost_l, _, #Hhi_l⟩
          iexists mv_in; isplitr; { ipureintro; rfl }
          isplitr; { iexact Hval }; isplitr; { iexact Hhi_l }
          unfold cellLogicalAuth; iexists mv_in; iframe Hghost_l Hhi_l
        · simp only [cellHiTyRelWithSem, cellHiOwnVal]; iintro ⟨%hf, _⟩; cases hf
      | _ => simp only [cellHiTyRelWithSem, cellHiOwnVal]; iintro ⟨%hf, _⟩; cases hf
    · simp only [cellHiTyRelWithSem, cellHiOwnVal]; iintro ⟨%hf, _⟩; cases hf
  | _ => simp only [cellHiTyRelWithSem, cellHiOwnVal]; iintro ⟨%hf, _⟩; cases hf

/-- Exclusive accessor for `Cell::get_mut(&mut self) -> &mut T`: opens `(ownHiPlace ∗ cellLogicalAuth a x_old)`
    into `live_place_pts T pc.env p (.own 1) mv_old T_ty ∗ val_valid ∗ H_T.hiOwnVal γt x_old mv_old`,
    with a frame-preserving view-shift wand repacking any updated `(mv_new, x_new)` back into the
    same logical cell `a`. -/
theorem cell_get_mut_acc_withSem [CellLibGS GF]
    (H_T : HiTyRel T GF Eff pc) [HiCopy H_T]
    (cellSem : SemTyInterp T GF pc) (br : CellSemBridge pc H_T.semInterp cellSem)
    (γt : LLBCThreadId) (p : MrPlace) (a : _root_.Aeneas.ITree.CellId) (x_old : H_T.HiTy) (v : LLBCVal) :
    (cellHiTyRelWithSem H_T cellSem br).ownHiPlace γt p a v ∗ cellLogicalAuth H_T γt a x_old ⊢@{IProp GF}
      ∃ mv_old : MrValue,
        ⌜∀ cid bs, v = .tuple [.unsafeCell cid bs] → OptionT.run (H_T.semInterp.resolvedTy.ty.decode T bs) = Specr.ITree.ret (some mv_old)⌝ ∗
        live_place_pts T pc.env p (.own 1) mv_old H_T.semInterp.resolvedTy.ty ∗
        val_valid T pc.env mv_old H_T.semInterp.resolvedTy.ty ∗ H_T.hiOwnVal γt x_old mv_old ∗
        (∀ (mv_new : MrValue) (x_new : H_T.HiTy),
          live_place_pts T pc.env p (.own 1) mv_new H_T.semInterp.resolvedTy.ty -∗
          H_T.hiOwnVal γt x_new mv_new ==∗
          ∃ v_new : LLBCVal, (cellHiTyRelWithSem H_T cellSem br).ownHiPlace γt p a v_new ∗ cellLogicalAuth H_T γt a x_new) := by
  unfold HiTyRel.ownHiPlace
  cases v with
  | tuple fs =>
    rcases fs with _ | ⟨f, _ | _⟩
    · simp only [cellHiTyRelWithSem, cellOwnRel]; iintro ⟨⟨%hf, _⟩, _⟩; cases hf
    · cases f with
      | unsafeCell cid bs =>
        dsimp only [cellHiTyRelWithSem, cellOwnRel, cellPayload]
        iintro ⟨⟨⟨%hlen, %x_r, %mv_old, %hdec, #Hval, Hfrag, _, Hcval⟩, Hpl⟩, Hauth_l⟩
        ihave Hpl' := (br.ownPlace_iff γt p (.tuple [.unsafeCell cid bs])).mp $$ Hpl
        iunfold cellOwnPlace at Hpl'; icases Hpl' with ⟨_, Hraw, Hauth_pc, Hpark⟩
        icases cellLogical_agree_eq H_T γt a x_old mv_old $$ Hauth_l Hcval with ⟨Hghost_old, Hcval_old, #Hhi_old⟩
        have hlay_in : H_T.semInterp.resolvedTy.ty.layout? T = some (.Sized br.sz br.al) := br.hInnerLay ▸ H_T.semInterp.tyWf.layout_eq
        iexists mv_old
        isplitr; { ipureintro; intro _ _ heq; cases heq; exact hdec }
        isplitl [Hraw]
        · iapply (live_place_pts_of_decode pc.env p (.own 1) mv_old bs H_T.semInterp.resolvedTy.ty hdec) $$ [Hraw] Hval
          iapply (live_place_pts_raw_layout_congr pc.env p (.own 1) bs (br.hCellLay.trans hlay_in.symm)).mp; iexact Hraw
        isplitr; { iexact Hval }; isplitr; { iexact Hhi_old }
        iintro %mv_new %x_new Hpts_new #Hhi_new
        icases live_place_pts_decode pc.env p (.own 1) mv_new H_T.semInterp.resolvedTy.ty $$ Hpts_new with ⟨%bs_new, %hdec_new, Hraw_new, #Hval_new⟩
        icases live_place_pts_raw_extract_layout pc.env p (.own 1) bs_new H_T.semInterp.resolvedTy.ty $$ Hraw_new with ⟨%sz', %al', %hlay_raw, Hraw_new⟩
        have hsz_eq : sz' = br.sz := by have h1 := hlay_raw.1; rw [hlay_in] at h1; cases h1; rfl
        have hlen_new : bs_new.length = br.sz.bytesNat := by rw [← hsz_eq]; exact hlay_raw.2.2.2.2
        iunfold cellLogicalFrag at Hcval_old
        imod (pcellAuth_frag_update (some bs_new)) $$ Hauth_pc Hfrag with ⟨Hauth_pc', Hfrag'⟩
        imod (cell_ghost_update mv_new) $$ Hghost_old Hcval_old with ⟨Hghost_new, Hcval_new⟩
        imodintro; iexists (.tuple [.unsafeCell cid bs_new])
        isplitr [Hghost_new]
        · isplitl [Hfrag' Hcval_new]
          · isplitr; { ipureintro; exact hlen_new }
            iexists x_new, mv_new; isplitr; { ipureintro; exact hdec_new }
            isplitr; { iexact Hval_new }; isplitl [Hfrag']; { iexact Hfrag' }; isplitr; { iexact Hhi_new }
            unfold cellLogicalFrag; iexact Hcval_new
          · iapply (br.ownPlace_iff γt p (.tuple [.unsafeCell cid bs_new])).mpr; dsimp only [cellOwnPlace]
            isplitr; { ipureintro; exact hlen_new }
            isplitl [Hraw_new]
            · iapply (live_place_pts_raw_layout_congr pc.env p (.own 1) bs_new (hlay_in.trans br.hCellLay.symm)).mp; iexact Hraw_new
            · iframe Hauth_pc' Hpark
        · unfold cellLogicalAuth; iexists mv_new; iframe Hghost_new Hhi_new
      | _ => simp only [cellHiTyRelWithSem, cellOwnRel]; iintro ⟨⟨%hf, _⟩, _⟩; cases hf
    · simp only [cellHiTyRelWithSem, cellOwnRel]; iintro ⟨⟨%hf, _⟩, _⟩; cases hf
  | _ => simp only [cellHiTyRelWithSem, cellOwnRel]; iintro ⟨⟨%hf, _⟩, _⟩; cases hf

end CellAndArcLayer2Bridges

/-! ## Section 2 (Part A Layer 1): `Cell<T>` `ITree` Models over `CellE` & `wpWith` Laws -/

section CellITreeLayer1

/-- Layer-1 `ITree` model of `core::cell::Cell::new`. -/
def cell_new_itree {Eff : _root_.ITree.Effect.{0}} {α : Type} [CellE α -< Eff] (x : α) :
    _root_.ITree.ITree (termE ⊕ₑ Eff) _root_.Aeneas.ITree.CellId := CellE.new x

/-- Layer-1 `ITree` model of `core::cell::Cell::get`. -/
def cell_get_itree {Eff : _root_.ITree.Effect.{0}} {α : Type} [CellE α -< Eff]
    (a : _root_.Aeneas.ITree.CellId) : _root_.ITree.ITree (termE ⊕ₑ Eff) α := CellE.get a

/-- Layer-1 `ITree` model of `core::cell::Cell::set`. -/
def cell_set_itree {Eff : _root_.ITree.Effect.{0}} {α : Type} [CellE α -< Eff]
    (a : _root_.Aeneas.ITree.CellId) (x : α) : _root_.ITree.ITree (termE ⊕ₑ Eff) Unit := CellE.set a x

/-- Layer-1 `ITree` model of `core::cell::Cell::replace`. -/
def cell_replace_itree {Eff : _root_.ITree.Effect.{0}} {α : Type} [CellE α -< Eff]
    (a : _root_.Aeneas.ITree.CellId) (x_new : α) : _root_.ITree.ITree (termE ⊕ₑ Eff) α := do
  let x_old ← CellE.get a; CellE.set a x_new; pure x_old

/-- Layer-1 `ITree` model of `core::cell::Cell::get_mut`. -/
def cell_get_mut_itree {Eff : _root_.ITree.Effect.{0}} {α β : Type} [CellE α -< Eff]
    (a : _root_.Aeneas.ITree.CellId) (f : α → α × β) : _root_.ITree.ITree (termE ⊕ₑ Eff) β := do
  let x_old ← CellE.get a; let (x_new, res) := f x_old; CellE.set a x_new; pure res

/-- Backward-closure Layer-1 `ITree` model of `core::cell::Cell<T>::get_mut(&'a mut self) -> &'a mut T`
    matching `ReturnAndBackTuple`: reads `x_old ← CellE.get a` at call entry and defers
    `CellE.set a x_new; pure a` to the region-ending backward closure. -/
def cell_get_mut_back_itree {Eff : _root_.ITree.Effect.{0}} {α : Type} [CellE α -< Eff]
    (a : _root_.Aeneas.ITree.CellId) :
    _root_.ITree.ITree (termE ⊕ₑ Eff)
      (α × (α → _root_.ITree.ITree (termE ⊕ₑ Eff) _root_.Aeneas.ITree.CellId)) := do
  let x_old ← CellE.get a; pure (x_old, fun x_new => do CellE.set a x_new; pure a)

/-- Layer-1 `ITree` model of `core::cell::Cell::into_inner`. -/
def cell_into_inner_itree {Eff : _root_.ITree.Effect.{0}} {α : Type} [CellE α -< Eff]
    (a : _root_.Aeneas.ITree.CellId) : _root_.ITree.ITree (termE ⊕ₑ Eff) α := CellE.get a

/-- Forward compatibility (`cellMagicSpecs ⊢ MSpecs`) enabling client `wpWith` proofs. -/
def CellMagicCompat {T : Type} [Target T] {hlc : HasLC} {GF : BundledGFunctors}
    [InvGS_gen hlc GF] [BasicMemGS T GF] [LLBCBaseGS GF] [CellLibGS GF]
    {Eff₀ Eff : _root_.ITree.Effect.{0}} {pc : ProgCtx T}
    (H_T : HiTyRel T GF Eff₀ pc) (γt : LLBCThreadId) [sub : CellE H_T.HiTy -< Eff] (MSpecs : MagicSpecs GF Eff) : Prop :=
  ∀ (q : (CellE H_T.HiTy).I) (M : CoPset) (Ψ : (CellE H_T.HiTy).O q → IProp GF),
    (cellMagicSpecs H_T γt).run q M Ψ ⊢@{IProp GF} MSpecs.run (sub.map q).1 M (fun o => Ψ ((sub.map q).2 o))

/-- Backward unpacking (`MSpecs ⊢ cellMagicSpecs`) used by Rust `lfn_wp` proofs. -/
def CellMagicSub {T : Type} [Target T] {hlc : HasLC} {GF : BundledGFunctors}
    [InvGS_gen hlc GF] [BasicMemGS T GF] [LLBCBaseGS GF] [CellLibGS GF]
    {Eff₀ Eff : _root_.ITree.Effect.{0}} {pc : ProgCtx T}
    (H_T : HiTyRel T GF Eff₀ pc) (γt : LLBCThreadId) [sub : CellE H_T.HiTy -< Eff] (MSpecs : MagicSpecs GF Eff) : Prop :=
  ∀ (q : (CellE H_T.HiTy).I) (M : CoPset) (Ψ : (CellE H_T.HiTy).O q → IProp GF),
    MSpecs.run (sub.map q).1 M (fun o => Ψ ((sub.map q).2 o)) ⊢@{IProp GF} (cellMagicSpecs H_T γt).run q M Ψ

section CellMagicSpecLemmas

variable {T : Type} [Target T] {hlc : HasLC} {GF : BundledGFunctors}
  [InvGS_gen hlc GF] [BasicMemGS T GF] [LLBCBaseGS GF] [CellLibGS GF] {Eff₀ : _root_.ITree.Effect.{0}} {pc : ProgCtx T}

theorem cellMagicCompat_self (H_T : HiTyRel T GF Eff₀ pc) (γt : LLBCThreadId) :
    CellMagicCompat H_T γt (cellMagicSpecs H_T γt) := fun _ _ _ => .rfl

theorem cellMagicSub_self (H_T : HiTyRel T GF Eff₀ pc) (γt : LLBCThreadId) :
    CellMagicSub H_T γt (cellMagicSpecs H_T γt) := fun _ _ _ => .rfl

theorem cellMagicCompat_sum_left {E₁ E₂ : _root_.ITree.Effect.{0}} (H_T : HiTyRel T GF Eff₀ pc) (γt : LLBCThreadId)
    [sub : CellE H_T.HiTy -< E₁] (ms₁ : MagicSpecs GF E₁) (ms₂ : MagicSpecs GF E₂) (h : CellMagicCompat H_T γt ms₁) :
    CellMagicCompat H_T γt (sub := @_root_.ITree.instSubSumL (CellE H_T.HiTy) E₁ E₂ sub) (ms₁.sum ms₂) := fun q M Ψ => h q M Ψ

theorem cellMagicCompat_sum_right {E₁ E₂ : _root_.ITree.Effect.{0}} (H_T : HiTyRel T GF Eff₀ pc) (γt : LLBCThreadId)
    [sub : CellE H_T.HiTy -< E₂] (ms₁ : MagicSpecs GF E₁) (ms₂ : MagicSpecs GF E₂) (h : CellMagicCompat H_T γt ms₂) :
    CellMagicCompat H_T γt (sub := @_root_.ITree.instSubSumR (CellE H_T.HiTy) E₂ E₁ sub) (ms₁.sum ms₂) := fun q M Ψ => h q M Ψ

theorem cellMagicSub_sum_left {E₁ E₂ : _root_.ITree.Effect.{0}} (H_T : HiTyRel T GF Eff₀ pc) (γt : LLBCThreadId)
    [sub : CellE H_T.HiTy -< E₁] (ms₁ : MagicSpecs GF E₁) (ms₂ : MagicSpecs GF E₂) (h : CellMagicSub H_T γt ms₁) :
    CellMagicSub H_T γt (sub := @_root_.ITree.instSubSumL (CellE H_T.HiTy) E₁ E₂ sub) (ms₁.sum ms₂) := fun q M Ψ => h q M Ψ

theorem cellMagicSub_sum_right {E₁ E₂ : _root_.ITree.Effect.{0}} (H_T : HiTyRel T GF Eff₀ pc) (γt : LLBCThreadId)
    [sub : CellE H_T.HiTy -< E₂] (ms₁ : MagicSpecs GF E₁) (ms₂ : MagicSpecs GF E₂) (h : CellMagicSub H_T γt ms₂) :
    CellMagicSub H_T γt (sub := @_root_.ITree.instSubSumR (CellE H_T.HiTy) E₂ E₁ sub) (ms₁.sum ms₂) := fun q M Ψ => h q M Ψ

omit [LLBCBaseGS GF] [CellLibGS GF] in
private theorem wpWith_trigger_sub_eq {Eff : _root_.ITree.Effect.{0}} (MSpecs : MagicSpecs GF Eff)
    {M : CoPset} {TermPost : TerminationInfo → IProp GF} {E₁ : _root_.ITree.Effect.{0}} [sub : E₁ -< Eff]
    (q : E₁.I) (Ψ : E₁.O q → IProp GF) :
    wpWith MSpecs M TermPost (_root_.ITree.Effect.trigger (E₁ := E₁) (E₂ := termE ⊕ₑ Eff) q) Ψ =
      MSpecs.run (sub.map q).1 M (fun o => Ψ ((sub.map q).2 o)) := by
  have ht : (_root_.ITree.Effect.trigger (E₁ := E₁) (E₂ := termE ⊕ₑ Eff) q : _root_.ITree.ITree (termE ⊕ₑ Eff) (E₁.O q)) =
      _root_.ITree.ITree.vis (E := termE ⊕ₑ Eff) (Sum.inr (sub.map q).1) (fun o => _root_.ITree.ITree.ret ((sub.map q).2 o)) := rfl
  rw [ht, wpWith_vis_eff]; simp only [wpWith_ret, MSpecs.run_fupd]

/-- Forward `wpWith` introduction rule for `cell_new_itree`. -/
theorem wpWith_cell_new_itree (H_T : HiTyRel T GF Eff₀ pc) (γt : LLBCThreadId)
    {Eff : _root_.ITree.Effect.{0}} [sub : CellE H_T.HiTy -< Eff] {MSpecs : MagicSpecs GF Eff}
    (hcompat : CellMagicCompat H_T γt MSpecs) {M : CoPset} {TermPost : TerminationInfo → IProp GF}
    (x : H_T.HiTy) (Φ : _root_.Aeneas.ITree.CellId → IProp GF) :
    (∀ a, cellLogicalAuth H_T γt a x ={M}=∗ Φ a) ⊢ wpWith MSpecs M TermPost (cell_new_itree (Eff := Eff) x) Φ := by
  unfold cell_new_itree CellE.new; rw [wpWith_trigger_sub_eq]
  refine (wpWith_cellE_new H_T γt (TermPost := TermPost) x Φ).trans ?_
  rw [wpWith_trigger_eff (MSpecs := cellMagicSpecs H_T γt) (M := M) (TermPost := TermPost)]; exact hcompat (.new x) M Φ

/-- Forward `wpWith` introduction rule for `cell_get_itree`. -/
theorem wpWith_cell_get_itree (H_T : HiTyRel T GF Eff₀ pc) (γt : LLBCThreadId)
    {Eff : _root_.ITree.Effect.{0}} [sub : CellE H_T.HiTy -< Eff] {MSpecs : MagicSpecs GF Eff}
    (hcompat : CellMagicCompat H_T γt MSpecs) {M : CoPset} {TermPost : TerminationInfo → IProp GF}
    (a : _root_.Aeneas.ITree.CellId) (x : H_T.HiTy) (Φ : H_T.HiTy → IProp GF) :
    cellLogicalAuth H_T γt a x ∗ (cellLogicalAuth H_T γt a x ={M}=∗ Φ x) ⊢
      wpWith MSpecs M TermPost (cell_get_itree (Eff := Eff) a) Φ := by
  unfold cell_get_itree CellE.get; rw [wpWith_trigger_sub_eq]
  refine (wpWith_cellE_get H_T γt (TermPost := TermPost) a x Φ).trans ?_
  rw [wpWith_trigger_eff (MSpecs := cellMagicSpecs H_T γt) (M := M) (TermPost := TermPost)]; exact hcompat (.get a) M Φ

/-- Forward `wpWith` introduction rule for `cell_set_itree`. -/
theorem wpWith_cell_set_itree (H_T : HiTyRel T GF Eff₀ pc) (γt : LLBCThreadId)
    {Eff : _root_.ITree.Effect.{0}} [sub : CellE H_T.HiTy -< Eff] {MSpecs : MagicSpecs GF Eff}
    (hcompat : CellMagicCompat H_T γt MSpecs) {M : CoPset} {TermPost : TerminationInfo → IProp GF}
    (a : _root_.Aeneas.ITree.CellId) (x_old x_new : H_T.HiTy) (Φ : Unit → IProp GF) :
    cellLogicalAuth H_T γt a x_old ∗ (cellLogicalAuth H_T γt a x_new ={M}=∗ Φ ()) ⊢
      wpWith MSpecs M TermPost (cell_set_itree (Eff := Eff) a x_new) Φ := by
  unfold cell_set_itree CellE.set; rw [wpWith_trigger_sub_eq]
  refine (wpWith_cellE_set H_T γt (TermPost := TermPost) a x_old x_new Φ).trans ?_
  rw [wpWith_trigger_eff (MSpecs := cellMagicSpecs H_T γt) (M := M) (TermPost := TermPost)]; exact hcompat (.set a x_new) M Φ

/-- Forward `wpWith` introduction rule for `cell_replace_itree`. -/
theorem wpWith_cell_replace_itree (H_T : HiTyRel T GF Eff₀ pc) (γt : LLBCThreadId)
    {Eff : _root_.ITree.Effect.{0}} [sub : CellE H_T.HiTy -< Eff] {MSpecs : MagicSpecs GF Eff}
    (hcompat : CellMagicCompat H_T γt MSpecs) {M : CoPset} {TermPost : TerminationInfo → IProp GF}
    (a : _root_.Aeneas.ITree.CellId) (x_old x_new : H_T.HiTy) (Φ : H_T.HiTy → IProp GF) :
    cellLogicalAuth H_T γt a x_old ∗ (cellLogicalAuth H_T γt a x_new ={M}=∗ Φ x_old) ⊢
      wpWith MSpecs M TermPost (cell_replace_itree (Eff := Eff) a x_new) Φ := by
  unfold cell_replace_itree; iintro ⟨Ha, Hk⟩
  rw [show (CellE.get (E := termE ⊕ₑ Eff) a) = cell_get_itree (Eff := Eff) a from rfl]
  iapply wpWith_bind; iapply (wpWith_cell_get_itree H_T γt hcompat a x_old (M := M) (TermPost := TermPost) (Eff := Eff))
  isplitl [Ha]; { iexact Ha }; iintro Ha'; imodintro
  rw [show (CellE.set (E := termE ⊕ₑ Eff) a x_new) = cell_set_itree (Eff := Eff) a x_new from rfl]
  iapply wpWith_bind; iapply (wpWith_cell_set_itree H_T γt hcompat a x_old x_new (M := M) (TermPost := TermPost) (Eff := Eff))
  isplitl [Ha']; { iexact Ha' }; iintro Ha''; imodintro; rw [wpWith_pure]; iapply Hk $$ Ha''

/-- Forward `wpWith` introduction rule for `cell_get_mut_itree`. -/
theorem wpWith_cell_get_mut_itree (H_T : HiTyRel T GF Eff₀ pc) (γt : LLBCThreadId)
    {Eff : _root_.ITree.Effect.{0}} [sub : CellE H_T.HiTy -< Eff] {MSpecs : MagicSpecs GF Eff}
    (hcompat : CellMagicCompat H_T γt MSpecs) {M : CoPset} {TermPost : TerminationInfo → IProp GF} {β : Type}
    (a : _root_.Aeneas.ITree.CellId) (x_old : H_T.HiTy) (f : H_T.HiTy → H_T.HiTy × β) (Φ : β → IProp GF) :
    cellLogicalAuth H_T γt a x_old ∗ (cellLogicalAuth H_T γt a (f x_old).1 ={M}=∗ Φ (f x_old).2) ⊢
      wpWith MSpecs M TermPost (cell_get_mut_itree (Eff := Eff) a f) Φ := by
  unfold cell_get_mut_itree; iintro ⟨Ha, Hk⟩
  rw [show (CellE.get (E := termE ⊕ₑ Eff) a) = cell_get_itree (Eff := Eff) a from rfl]
  iapply wpWith_bind; iapply (wpWith_cell_get_itree H_T γt hcompat a x_old (M := M) (TermPost := TermPost) (Eff := Eff))
  isplitl [Ha]; { iexact Ha }; iintro Ha'; imodintro; dsimp only
  rw [show (CellE.set (E := termE ⊕ₑ Eff) a (f x_old).1) = cell_set_itree (Eff := Eff) a (f x_old).1 from rfl]
  iapply wpWith_bind; iapply (wpWith_cell_set_itree H_T γt hcompat a x_old (f x_old).1 (M := M) (TermPost := TermPost) (Eff := Eff))
  isplitl [Ha']; { iexact Ha' }; iintro Ha''; imodintro; rw [wpWith_pure]; iapply Hk $$ Ha''

/-- Forward `wpWith` introduction rule for `cell_get_mut_back_itree`. -/
theorem wpWith_cell_get_mut_back_itree (H_T : HiTyRel T GF Eff₀ pc) (γt : LLBCThreadId)
    {Eff : _root_.ITree.Effect.{0}} [sub : CellE H_T.HiTy -< Eff] {MSpecs : MagicSpecs GF Eff}
    (hcompat : CellMagicCompat H_T γt MSpecs) {M : CoPset} {TermPost : TerminationInfo → IProp GF}
    (a : _root_.Aeneas.ITree.CellId) (x_old : H_T.HiTy)
    (Φ : (H_T.HiTy × (H_T.HiTy → _root_.ITree.ITree (termE ⊕ₑ Eff) _root_.Aeneas.ITree.CellId)) → IProp GF) :
    cellLogicalAuth H_T γt a x_old ∗
        (cellLogicalAuth H_T γt a x_old ={M}=∗ Φ (x_old, fun x_new => do CellE.set a x_new; pure a)) ⊢
      wpWith MSpecs M TermPost (cell_get_mut_back_itree (Eff := Eff) a) Φ := by
  unfold cell_get_mut_back_itree; iintro ⟨Ha, Hk⟩
  rw [show (CellE.get (E := termE ⊕ₑ Eff) a) = cell_get_itree (Eff := Eff) a from rfl]
  iapply wpWith_bind; iapply (wpWith_cell_get_itree H_T γt hcompat a x_old (M := M) (TermPost := TermPost) (Eff := Eff))
  isplitl [Ha]; { iexact Ha }; iintro Ha'; imodintro; rw [wpWith_pure]; iapply Hk $$ Ha'

/-- Forward `wpWith` introduction rule for the deferred `cell_get_mut_back_itree` backward closure. -/
theorem wpWith_cell_get_mut_back_closure (H_T : HiTyRel T GF Eff₀ pc) (γt : LLBCThreadId)
    {Eff : _root_.ITree.Effect.{0}} [sub : CellE H_T.HiTy -< Eff] {MSpecs : MagicSpecs GF Eff}
    (hcompat : CellMagicCompat H_T γt MSpecs) {M : CoPset} {TermPost : TerminationInfo → IProp GF}
    (a : _root_.Aeneas.ITree.CellId) (x_old x_new : H_T.HiTy) (Ψ : _root_.Aeneas.ITree.CellId → IProp GF) :
    cellLogicalAuth H_T γt a x_old ∗ (cellLogicalAuth H_T γt a x_new ={M}=∗ Ψ a) ⊢
      wpWith MSpecs M TermPost (do CellE.set (E := termE ⊕ₑ Eff) a x_new; pure a) Ψ := by
  iintro ⟨Ha, Hk⟩
  rw [show (CellE.set (E := termE ⊕ₑ Eff) a x_new) = cell_set_itree (Eff := Eff) a x_new from rfl]
  iapply wpWith_bind; iapply (wpWith_cell_set_itree H_T γt hcompat a x_old x_new (M := M) (TermPost := TermPost) (Eff := Eff))
  isplitl [Ha]; { iexact Ha }; iintro Ha'; imodintro; rw [wpWith_pure]; iapply Hk $$ Ha'

/-- Forward `wpWith` introduction rule for `cell_into_inner_itree`. -/
theorem wpWith_cell_into_inner_itree (H_T : HiTyRel T GF Eff₀ pc) (γt : LLBCThreadId)
    {Eff : _root_.ITree.Effect.{0}} [sub : CellE H_T.HiTy -< Eff] {MSpecs : MagicSpecs GF Eff}
    (hcompat : CellMagicCompat H_T γt MSpecs) {M : CoPset} {TermPost : TerminationInfo → IProp GF}
    (a : _root_.Aeneas.ITree.CellId) (x : H_T.HiTy) (Φ : H_T.HiTy → IProp GF) :
    cellLogicalAuth H_T γt a x ∗ (cellLogicalAuth H_T γt a x ={M}=∗ Φ x) ⊢
      wpWith MSpecs M TermPost (cell_into_inner_itree (Eff := Eff) a) Φ :=
  wpWith_cell_get_itree H_T γt hcompat a x Φ

/-- Unpack `wpWith ... (cell_new_itree x) Φ` via `CellMagicSub`. -/
theorem wpWith_cell_new_itree_unpack (H_T : HiTyRel T GF Eff₀ pc) (γt : LLBCThreadId)
    {Eff : _root_.ITree.Effect.{0}} [sub : CellE H_T.HiTy -< Eff] {MSpecs : MagicSpecs GF Eff}
    (hsub : CellMagicSub H_T γt MSpecs) {M : CoPset} {TermPost : TerminationInfo → IProp GF}
    (x : H_T.HiTy) (Φ : _root_.Aeneas.ITree.CellId → IProp GF) :
    wpWith MSpecs M TermPost (cell_new_itree (Eff := Eff) x) Φ ⊢ |={M}=> ∀ a, cellLogicalAuth H_T γt a x ={M}=∗ Φ a := by
  unfold cell_new_itree CellE.new; rw [wpWith_trigger_sub_eq]; refine (hsub (.new x) M Φ).trans ?_
  dsimp only [cellMagicSpecs, MagicSpecs.ofHoareAll, MagicSpecs.ofHoare, cellHoareSpec]
  iintro H; imod H with ⟨%_, %idx, _, Hk⟩; imodintro; iintro %a Ha; iapply Hk $$ %a Ha

/-- Unpack `wpWith ... (cell_get_itree a) Φ` via `CellMagicSub`. -/
theorem wpWith_cell_get_itree_unpack (H_T : HiTyRel T GF Eff₀ pc) (γt : LLBCThreadId)
    {Eff : _root_.ITree.Effect.{0}} [sub : CellE H_T.HiTy -< Eff] {MSpecs : MagicSpecs GF Eff}
    (hsub : CellMagicSub H_T γt MSpecs) {M : CoPset} {TermPost : TerminationInfo → IProp GF}
    (a : _root_.Aeneas.ITree.CellId) (Φ : H_T.HiTy → IProp GF) :
    wpWith MSpecs M TermPost (cell_get_itree (Eff := Eff) a) Φ ⊢
      |={M}=> ∃ x : H_T.HiTy, cellLogicalAuth H_T γt a x ∗ (cellLogicalAuth H_T γt a x ={M}=∗ Φ x) := by
  unfold cell_get_itree CellE.get; rw [wpWith_trigger_sub_eq]; refine (hsub (.get a) M Φ).trans ?_
  dsimp only [cellMagicSpecs, MagicSpecs.ofHoareAll, MagicSpecs.ofHoare, cellHoareSpec]
  iintro H; imod H with ⟨%_, %x, Ha, Hk⟩; imodintro; iexists x
  isplitl [Ha]; { iexact Ha }; iintro Ha'; iapply Hk $$ %x [Ha']; isplitr; { ipureintro; rfl }; iexact Ha'

/-- Unpack `wpWith ... (cell_set_itree a x_new) Φ` via `CellMagicSub`. -/
theorem wpWith_cell_set_itree_unpack (H_T : HiTyRel T GF Eff₀ pc) (γt : LLBCThreadId)
    {Eff : _root_.ITree.Effect.{0}} [sub : CellE H_T.HiTy -< Eff] {MSpecs : MagicSpecs GF Eff}
    (hsub : CellMagicSub H_T γt MSpecs) {M : CoPset} {TermPost : TerminationInfo → IProp GF}
    (a : _root_.Aeneas.ITree.CellId) (x_new : H_T.HiTy) (Φ : Unit → IProp GF) :
    wpWith MSpecs M TermPost (cell_set_itree (Eff := Eff) a x_new) Φ ⊢
      |={M}=> ∃ x_old : H_T.HiTy, cellLogicalAuth H_T γt a x_old ∗ (cellLogicalAuth H_T γt a x_new ={M}=∗ Φ ()) := by
  unfold cell_set_itree CellE.set; rw [wpWith_trigger_sub_eq]; refine (hsub (.set a x_new) M Φ).trans ?_
  dsimp only [cellMagicSpecs, MagicSpecs.ofHoareAll, MagicSpecs.ofHoare, cellHoareSpec]
  iintro H; imod H with ⟨%_, %x_old, Ha, Hk⟩; imodintro; iexists x_old
  isplitl [Ha]; { iexact Ha }; iintro Ha'; iapply Hk $$ %() Ha'

/-- Unpack `cell_replace_itree` via `CellMagicSub`. -/
theorem wpWith_cell_replace_itree_unpack_step1 (H_T : HiTyRel T GF Eff₀ pc) (γt : LLBCThreadId)
    {Eff : _root_.ITree.Effect.{0}} [sub : CellE H_T.HiTy -< Eff] {MSpecs : MagicSpecs GF Eff}
    (hsub : CellMagicSub H_T γt MSpecs) {M : CoPset} {TermPost : TerminationInfo → IProp GF}
    (a : _root_.Aeneas.ITree.CellId) (x_new : H_T.HiTy) (Φ : H_T.HiTy → IProp GF) :
    wpWith MSpecs M TermPost (cell_replace_itree (Eff := Eff) a x_new) Φ ⊢
      |={M}=> ∃ x1 : H_T.HiTy, cellLogicalAuth H_T γt a x1 ∗
        (cellLogicalAuth H_T γt a x1 ={M}=∗
          ∃ x2 : H_T.HiTy, cellLogicalAuth H_T γt a x2 ∗ (cellLogicalAuth H_T γt a x_new ={M}=∗ |={M}=> Φ x1)) := by
  unfold cell_replace_itree
  rw [show ((CellE.get (E := termE ⊕ₑ Eff) a) >>= fun x_old =>
        (CellE.set (E := termE ⊕ₑ Eff) a x_new) >>= fun () => pure x_old) =
      (cell_get_itree (Eff := Eff) a >>= fun x_old =>
        cell_set_itree (Eff := Eff) a x_new >>= fun () => pure x_old) from rfl, wpWith_bind_eq]
  iintro H
  imod (wpWith_cell_get_itree_unpack H_T γt hsub a
    (fun x1 => wpWith MSpecs M TermPost (cell_set_itree (Eff := Eff) a x_new >>= fun () => pure x1) Φ)) $$ H with ⟨%x1, Ha1, Hk1⟩
  imodintro; iexists x1; isplitl [Ha1]; { iexact Ha1 }; iintro Ha1'; ihave H2 := Hk1 $$ Ha1'; imod H2 with Hset
  have hbw : wpWith MSpecs M TermPost (cell_set_itree (Eff := Eff) a x_new >>= fun () => pure x1) Φ ⊢@{IProp GF}
      wpWith MSpecs M TermPost (cell_set_itree (Eff := Eff) a x_new) (fun _ => wpWith MSpecs M TermPost (pure x1) Φ) := by rw [wpWith_bind_eq]
  ihave Hset' := hbw $$ Hset
  imod (wpWith_cell_set_itree_unpack H_T γt hsub a x_new (fun _ => wpWith MSpecs M TermPost (pure x1) Φ)) $$ Hset' with ⟨%x2, Ha2, Hk2⟩
  imodintro; iexists x2; isplitl [Ha2]; { iexact Ha2 }; iintro Ha2'; ihave Hfin := Hk2 $$ Ha2'; imod Hfin with Hret; rw [wpWith_pure]; iexact Hret

end CellMagicSpecLemmas

end CellITreeLayer1

/-! ## Section 3 (Part A Layer 2): `Cell<T>` `NaPool`-Absorbing `LFnSpec`s & MiniRust `lfn_wp` Proofs -/

section CellOpsLayer2WP

variable {T : Type} [Target T] {hlc : HasLC} {GF : BundledGFunctors} [InvGS_gen hlc GF] [BasicMemGS T GF]

/-- Shared tuple-unwrapping helper for `Cell<T>` / `UnsafeCell<T>` (`tuple1_zero`). -/
private theorem cell_tuple1_zero_pts_iff (env : GlobalEnv (BasicMem T))
    (p : MrPlace) (dq : DFrac) (v : MrValue) (innerTy tupTy : Ty) (head : TupleHeadLayout) (sz : Size) (al : Align)
    (htup : tupTy = .Tuple [(Size.ZERO, innerTy)] head none)
    (hlay_in : innerTy.layout? T = some (.Sized sz al)) (hlay_tup : tupTy.layout? T = some (.Sized sz al))
    (_haligned : al.isAligned p.ptr.thin_pointer.addr = true) (_hmeta : p.ptr.metadata = none) :
    live_place_pts T env p dq (.Tuple [v]) tupTy ⊣⊢@{IProp GF} live_place_pts T env p dq v innerTy := by
  have hhead : head.headSizeAndAlign = (sz, al) := by
    rw [htup] at hlay_tup; unfold Ty.layout? at hlay_tup
    cases hh : head.headSizeAndAlign with | mk s a => simp only [hh] at hlay_tup; cases hlay_tup; rfl
  isplit
  · iintro Hpts
    icases live_place_pts_decode env p dq (.Tuple [v]) tupTy $$ Hpts with ⟨%bs, %hdec_tup, Hraw, #Hv_tup⟩
    icases live_place_pts_raw_extract_layout env p dq bs tupTy $$ Hraw with ⟨%sz', %al', %hlay_r, Hraw⟩
    have hsz' : sz' = sz := by have h := hlay_r.1; rw [hlay_tup] at h; cases h; rfl
    have hlen : bs.length = sz.bytesNat := hsz' ▸ hlay_r.2.2.2.2
    rw [htup] at hdec_tup
    have hdec_in := (tuple1_zero_decode_iff innerTy head sz al hhead hlay_in bs hlen v).mp hdec_tup
    have hv_in : val_valid T env (.Tuple [v]) tupTy ⊢@{IProp GF} val_valid T env v innerTy := by
      rw [htup]; exact (tuple1_zero_val_valid_iff env v innerTy head).mp
    ihave #Hv_in := hv_in $$ Hv_tup
    iapply (live_place_pts_of_decode env p dq v bs innerTy hdec_in) $$ [Hraw] Hv_in
    iapply (live_place_pts_raw_layout_congr env p dq bs (hlay_tup.trans hlay_in.symm)).mp; iexact Hraw
  · iintro Hpts
    icases live_place_pts_decode env p dq v innerTy $$ Hpts with ⟨%bs, %hdec_in, Hraw, #Hv_in⟩
    icases live_place_pts_raw_extract_layout env p dq bs innerTy $$ Hraw with ⟨%sz', %al', %hlay_r, Hraw⟩
    have hsz' : sz' = sz := by have h := hlay_r.1; rw [hlay_in] at h; cases h; rfl
    have hlen : bs.length = sz.bytesNat := hsz' ▸ hlay_r.2.2.2.2
    have hdec_tup : OptionT.run (tupTy.decode T bs) = Specr.ITree.ret (some (.Tuple [v])) := by
      rw [htup]; exact (tuple1_zero_decode_iff innerTy head sz al hhead hlay_in bs hlen v).mpr hdec_in
    have hv_tup : val_valid T env v innerTy ⊢@{IProp GF} val_valid T env (.Tuple [v]) tupTy := by
      rw [htup]; exact (tuple1_zero_val_valid_iff env v innerTy head).mpr
    ihave #Hv_tup := hv_tup $$ Hv_in
    iapply (live_place_pts_of_decode env p dq (.Tuple [v]) bs tupTy hdec_tup) $$ [Hraw] Hv_tup
    iapply (live_place_pts_raw_layout_congr env p dq bs (hlay_in.trans hlay_tup.symm)).mp; iexact Hraw

variable [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF] [LLBCBaseGS GF] [CellLibGS GF]
  {Eff₀ : _root_.ITree.Effect.{0}} {pc : ProgCtx T}

/-! ### 3.1 `Cell::new` (`NaPool γt (↑unsyncN)`-Absorbing `LFnSpec` & `lfn_wp`) -/

/-- Direct `cellLogicalAuth`-returning `LFnSpec` for `Cell<T>::new(val) -> Cell<T>`. -/
noncomputable def cellNewAuthSpec (H_T : HiTyRel T GF Eff₀ pc) [HiCopy H_T]
    (cellSem : SemTyInterp T GF pc) (br : CellSemBridge pc H_T.semInterp cellSem)
    (x : H_T.HiTy) (mv_in : MrValue) : LFnSpec GF :=
  mkUnsyncLFnSpec
    (fun γt args => iprop(⌜args = [(mv_in, H_T.semInterp.resolvedTy.ty)]⌝ ∗ H_T.hiOwnVal γt x mv_in))
    (fun γt rv => iprop(∃ a : _root_.Aeneas.ITree.CellId,
      (cellHiTyRelWithSem H_T cellSem br).hiOwnVal γt a rv ∗ cellLogicalAuth H_T γt a x))

/-- `wpWith`-coupled `LFnSpec` for `Cell<T>::new(val) -> Cell<T>` over `cellMagicSpecs`. -/
noncomputable def cellNewWpSpec (H_T : HiTyRel T GF Eff₀ pc) [HiCopy H_T]
    (cellSem : SemTyInterp T GF pc) (br : CellSemBridge pc H_T.semInterp cellSem)
    {Eff : _root_.ITree.Effect.{0}} [CellE H_T.HiTy -< Eff] (MSpecs : MagicSpecs GF Eff)
    (TermPost : TerminationInfo → IProp GF) (Φ : _root_.Aeneas.ITree.CellId → IProp GF)
    (x : H_T.HiTy) (mv_in : MrValue) : LFnSpec GF :=
  mkUnsyncLFnSpec
    (fun γt args => iprop(⌜args = [(mv_in, H_T.semInterp.resolvedTy.ty)]⌝ ∗ H_T.hiOwnVal γt x mv_in ∗
      wpWith MSpecs ⊤ TermPost (cell_new_itree (Eff := Eff) x) Φ))
    (fun γt rv => iprop(∃ a : _root_.Aeneas.ITree.CellId,
      (cellHiTyRelWithSem H_T cellSem br).hiOwnVal γt a rv ∗ Φ a))

/-- Lift `cellNewAuthSpec` directly to `cellNewWpSpec` via `lfn_wp_frame_fupd` (`CellMagicSub`). -/
theorem cellNew_wp_lfn_wp_of_auth (H_T : HiTyRel T GF Eff₀ pc) [HiCopy H_T]
    (cellSem : SemTyInterp T GF pc) (br : CellSemBridge pc H_T.semInterp cellSem)
    {Eff : _root_.ITree.Effect.{0}} [CellE H_T.HiTy -< Eff] (MSpecs : MagicSpecs GF Eff)
    (hsub : ∀ γt, CellMagicSub H_T γt MSpecs) (TermPost : TerminationInfo → IProp GF) (func : Function)
    (Φ : _root_.Aeneas.ITree.CellId → IProp GF) (x : H_T.HiTy) (mv_in : MrValue) :
    lfn_wp pc TermPost func (cellNewAuthSpec H_T cellSem br x mv_in) ⊢@{IProp GF}
      lfn_wp pc TermPost func (cellNewWpSpec H_T cellSem br MSpecs TermPost Φ x mv_in) := by
  refine lfn_wp_frame_fupd pc TermPost func (cellNewAuthSpec H_T cellSem br x mv_in)
    (cellNewWpSpec H_T cellSem br MSpecs TermPost Φ x mv_in)
    (fun γt => iprop(∀ a, cellLogicalAuth H_T γt a x ={⊤}=∗ Φ a)) ?_ ?_
  · intro γt args; dsimp only [cellNewWpSpec, cellNewAuthSpec, mkUnsyncLFnSpec]
    iintro ⟨⟨%ha, Hhi, Hwp⟩, Hpool⟩
    imod (wpWith_cell_new_itree_unpack H_T γt (hsub γt) x Φ) $$ Hwp with Hk; imodintro
    isplitl [Hhi Hpool]; { isplitl [Hhi]; { isplitr; { ipureintro; exact ha }; iexact Hhi }; iexact Hpool }; iexact Hk
  · intro γt rv; dsimp only [cellNewWpSpec, cellNewAuthSpec, mkUnsyncLFnSpec]
    iintro ⟨⟨⟨%a, Hhi_c, Ha⟩, Hpool⟩, Hk⟩; imod Hk $$ %a Ha with HΦ; imodintro
    isplitl [Hhi_c HΦ]; { iexists a; iframe Hhi_c HΦ }; iexact Hpool

/-- Reusable `evalArgsWP` step for `.InPlace (.Local loc)` backed by `D` (`checkValueDerefLang`). -/
private theorem cell_evalArgsWP_inPlace_local_ptr {T : Type} [Target T] {hlc : HasLC} {GF : BundledGFunctors}
    [InvGS_gen hlc GF] [BasicMemGS T GF] [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF]
    (env : GlobalEnv (BasicMem T)) (TermPost : TerminationInfo → IProp GF) (tid : ThreadId)
    (loc : LocalName) (rest : SpecList ArgumentExpr) (callers : SpecList (StackFrame (BasicMem T)))
    (fr : StackFrame (BasicMem T)) (up : SpecList (ThinPointer (BasicProvenance Unit)))
    (ty : Ty) (ptr : ThinPointer (BasicProvenance Unit)) (v : MrValue) (D : IProp GF)
    (hfty : fr.func.locals.get loc = some ty) (hget : fr.locals.get loc = some ptr) (hwf : ty.Wf T env.prog)
    (hd : D ⊢ WPi (embedLangStep tid (env.checkValueDerefLang v ty).run) @> langH T (threadWP env TermPost) NoErrPost; ⊤ {{ fun () => D }})
    (Φ : SpecList (MrValue × Ty) × Thread (BasicMem T) → IProp GF) :
    live_place_pts T env { ptr := ptr.widen none, aligned := true } (.own 1) v ty ∗ D ∗
      (live_place_pts_uninit T env { ptr := ptr.widen none, aligned := true } (.own 1) ty -∗ val_valid T env v ty -∗ D -∗
        evalArgsWP (threadWP env TermPost) tid env rest { stack := callers ++ [fr], state := .Enabled, unwind_payloads := up } (fun (vs, th') => Φ ((v, ty) :: vs, th'))) ⊢@{IProp GF}
      evalArgsWP (threadWP env TermPost) tid env (.InPlace (.Local loc) :: rest) { stack := callers ++ [fr], state := .Enabled, unwind_payloads := up } Φ := by
  dsimp only [evalArgsWP]
  refine iwp_evalArgumentLang_inPlace_live (threadWP env TermPost) NoErrPost tid { stack := callers ++ [fr], state := .Enabled, unwind_payloads := up } env (.Local loc) _ _ ?_
  iintro ⟨Hpts, HD, Hcont⟩
  ihave Hpl := iwp_evalPlace_local (threadWP env TermPost) NoErrPost tid (Ms := ⊤) { stack := callers ++ [fr], state := .Enabled, unwind_payloads := up } env loc fr ty ptr (Thread.curFrame_append_singleton callers fr .Enabled up) hfty hget $$ []; { itrivial }
  iapply wpi_wand $$ Hpl; iintro %res %hres; rcases res with ⟨⟨p', ty'⟩, th1⟩; rcases Prod.mk.inj hres.symm with ⟨hpt, rfl⟩; rcases Prod.mk.inj hpt with ⟨rfl, rfl⟩
  iexists v, D; isplitr; { ipureintro; exact ⟨hwf, hd⟩ }; isplitl [Hpts]; { iexact Hpts }; isplitl [HD]; { iexact HD }; iintro ⟨Hun, Hv, HD'⟩; iapply Hcont $$ Hun Hv HD'

/-- Reusable `Terminator.Return` (`.BackToCaller`) step over `D` (`hDeref`). -/
private theorem cell_wp_return_ptr_live {T : Type} [Target T] (hwide : Target.WidePtrWf T)
    {hlc : HasLC} {GF : BundledGFunctors} [InvGS_gen hlc GF] [BasicMemGS T GF] [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF]
    (env : GlobalEnv (BasicMem T)) (TermPost : TerminationInfo → IProp GF) (tid : ThreadId)
    (exits : BbName → Thread (BasicMem T) → IProp GF) (caller_fr fr : StackFrame (BasicMem T))
    (callers : SpecList (StackFrame (BasicMem T))) (up : SpecList (ThinPointer (BasicProvenance Unit)))
    (blk : BasicBlock) (nb : BbName) (ub : Option BbName) (caller_ret_ptr ret_local_ptr : ThinPointer (BasicProvenance Unit))
    (callee_ty : Ty) (ret_val : MrValue) (ret_id : AllocId) (ret_sz : Size) (ret_al : Align)
    (rest : List (LocalName × ThinPointer (BasicProvenance Unit))) (D : IProp GF)
    (hblk : fr.func.blocks.get fr.next_block = some blk) (heq : (fr.next_stmt == blk.statements.len) = true)
    (hterm : blk.terminator = .Return) (hpop : fr.stack_pop_action = .BackToCaller (some nb) ub caller_ret_ptr)
    (hret : fr.func.locals.get fr.func.ret = some callee_ty) (hloc : fr.locals.get fr.func.ret = some ret_local_ptr)
    (hperm : List.Perm fr.locals.entries ((fr.func.ret, ret_local_ptr) :: rest)) (hprov : ret_local_ptr.provenance = some (ret_id, ()))
    (hlay : callee_ty.layout? T = some (.Sized ret_sz ret_al)) (hwf : callee_ty.Wf T env.prog)
    (hDeref : D ⊢ WPi (embedLangStep tid (env.checkValueDerefLang ret_val callee_ty).run) @> langH T (threadWP env TermPost) NoErrPost; ⊤ {{ fun () => D }}) :
    D ∗ stackSlotTok T ret_id .Stack ret_local_ptr.addr ret_sz ret_al ∗ live_place_pts T env { ptr := ret_local_ptr.widen none, aligned := true } (.own 1) ret_val callee_ty ∗
      listSep (live_local_slot_res T env fr.func) rest ∗ live_place_pts_uninit T env { ptr := caller_ret_ptr.widen none, aligned := true } (.own 1) callee_ty ∗
      (D -∗ live_place_pts T env { ptr := caller_ret_ptr.widen none, aligned := true } (.own 1) ret_val callee_ty -∗
        cfg_region_wp env TermPost tid exits { stack := callers ++ [caller_fr.jumpToBlock nb], state := .Enabled, unwind_payloads := up }) ⊢@{IProp GF}
      cfg_region_wp env TermPost tid exits { stack := callers ++ [caller_fr, fr], state := .Enabled, unwind_payloads := up } := by
  obtain ⟨pref, suff, hentries⟩ := List.append_of_mem (hperm.mem_iff.mpr (List.mem_cons_self ..))
  iintro ⟨HD, Htok, Hret_pts, Hrest, Hdst, Hcont⟩
  iapply (cfg_region_wp_return_backToCaller_live hwide env TermPost tid exits caller_fr fr callers up blk nb ub caller_ret_ptr ret_local_ptr callee_ty ret_val pref suff D hblk heq hterm hpop hret hloc hentries hwf hDeref)
  isplitl [HD]; { iexact HD }; isplitl [Htok]; { iexists ret_id, ret_sz, ret_al; isplitr; { ipureintro; exact ⟨hprov, hlay⟩ }; iexact Htok }
  isplitl [Hret_pts]; { iexact Hret_pts }; isplitl [Hrest]; { iapply (listSep_perm (live_local_slot_res T env fr.func) (((hperm.symm.trans (by rw [hentries])).trans List.perm_middle).cons_inv)).mp; iexact Hrest }
  isplitl [Hdst]; { iexact Hdst }; exact .rfl

/-- Optional `.Validate (.Local loc) false` stepper in `cfg_region_wp` (preserving `D`). -/
private theorem cell_opt_validate_local_ptr {T : Type} [Target T] {hlc : HasLC} {GF : BundledGFunctors}
    [InvGS_gen hlc GF] [BasicMemGS T GF] [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF]
    (hwide : Target.WidePtrWf T) (env : GlobalEnv (BasicMem T)) (TermPost : TerminationInfo → IProp GF)
    (tid : ThreadId) (exits : BbName → Thread (BasicMem T) → IProp GF) (callers : SpecList (StackFrame (BasicMem T))) (fr : StackFrame (BasicMem T))
    (up : SpecList (ThinPointer (BasicProvenance Unit))) (retag : Bool) (pre post : SpecList Statement) (term : Terminator) (kind : BbKind)
    (loc : LocalName) (ty : Ty) (p : ThinPointer (BasicProvenance Unit)) (v : MrValue) (D : IProp GF)
    (hblk : fr.func.blocks.get fr.next_block = some ⟨pre ++ (if retag then [.Validate (.Local loc) false] else []) ++ post, term, kind⟩)
    (hn : fr.next_stmt = pre.length) (hfloc : fr.func.locals.get loc = some ty) (hloc : fr.locals.get loc = some p)
    (hwf : ty.Wf T env.prog) (hd : D ⊢ WPi embedLangStep tid (ExceptT.run (env.checkValueDerefLang v ty)) @> langH T (threadWP env TermPost) NoErrPost; ⊤ {{ _u, D }}) :
    (live_place_pts T env { ptr := p.widen none, aligned := true } (.own 1) v ty ∗ D ∗
      (live_place_pts T env { ptr := p.widen none, aligned := true } (.own 1) v ty -∗ D -∗
        cfg_region_wp env TermPost tid exits { stack := callers ++ [{ fr with next_stmt := pre.length + (if retag then 1 else 0) }], state := .Enabled, unwind_payloads := up })) ⊢
      cfg_region_wp env TermPost tid exits { stack := callers ++ [fr], state := .Enabled, unwind_payloads := up } := by
  iintro ⟨Hp, HD, Hk⟩; cases retag
  · have hfr : ({ fr with next_stmt := pre.length + if false = true then 1 else 0 } : StackFrame (BasicMem T)) = fr := by cases fr; dsimp at hn ⊢; rw [hn]; rfl
    rw [hfr]; iapply Hk $$ Hp HD
  · simp only [ite_true] at hblk ⊢
    have hne : (fr.next_stmt == SpecList.len (pre ++ [Statement.Validate (PlaceExpr.Local loc) false] ++ post)) = false := by rw [hn]; simp [SpecList.len]; omega
    have hidx : SpecList.indexAtM (pre ++ [Statement.Validate (PlaceExpr.Local loc) false] ++ post) fr.next_stmt = .ret (Statement.Validate (PlaceExpr.Local loc) false) := by rw [hn, List.append_assoc]; simp [SpecList.indexAtM, assertM, Option.unwrapM]; rfl
    iapply (live_wp_validate_local_ptr hwide env TermPost tid exits callers fr up _ loc false ty p v D hblk hne hidx hfloc hloc hwf hd)
    inext; isplitl [Hp]; { iexact Hp }; isplitl [HD]; { iexact HD }; iintro Hp' HD'; rw [← hn]; iapply Hk $$ Hp' HD'

/-- Optional `.Validate (.Local loc) false` post-call block (`[]` or `[Validate loc false]`, `.Goto nb`). -/
private theorem cell_opt_validate_goto {T : Type} [Target T] {hlc : HasLC} {GF : BundledGFunctors}
    [InvGS_gen hlc GF] [BasicMemGS T GF] [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF]
    (hwide : Target.WidePtrWf T) (env : GlobalEnv (BasicMem T)) (TermPost : TerminationInfo → IProp GF)
    (tid : ThreadId) (exits : BbName → Thread (BasicMem T) → IProp GF) (callers : SpecList (StackFrame (BasicMem T))) (fr : StackFrame (BasicMem T))
    (up : SpecList (ThinPointer (BasicProvenance Unit))) (stmts : List Statement) (b_cur b_next : BbName) (loc : LocalName) (ty : Ty) (p : ThinPointer (BasicProvenance Unit)) (v : MrValue) (D : IProp GF)
    (hcur : fr.next_block = b_cur) (hn : fr.next_stmt = 0) (hblk : fr.func.blocks.get b_cur = some ⟨stmts, .Goto b_next, .Regular⟩)
    (hs : stmts = [] ∨ stmts = [.Validate (.Local loc) false]) (hfloc : fr.func.locals.get loc = some ty) (hloc : fr.locals.get loc = some p)
    (hwf : ty.Wf T env.prog) (hd : D ⊢ WPi embedLangStep tid (ExceptT.run (env.checkValueDerefLang v ty)) @> langH T (threadWP env TermPost) NoErrPost; ⊤ {{ _u, D }}) :
    (live_place_pts T env { ptr := p.widen none, aligned := true } (.own 1) v ty ∗ D ∗
      (live_place_pts T env { ptr := p.widen none, aligned := true } (.own 1) v ty -∗ D -∗
        cfg_region_wp env TermPost tid exits { stack := callers ++ [fr.jumpToBlock b_next], state := .Enabled, unwind_payloads := up })) ⊢
      cfg_region_wp env TermPost tid exits { stack := callers ++ [fr], state := .Enabled, unwind_payloads := up } := by
  iintro ⟨Hp, HD, Hk⟩; rcases hs with rfl | rfl
  · iapply (live_wp_goto env TermPost tid exits callers fr up _ b_next (by rw [hcur]; exact hblk) (by rw [hn]; rfl) rfl); inext; iapply Hk $$ Hp HD
  · iapply (live_wp_validate_local_ptr hwide env TermPost tid exits callers fr up _ loc false ty p v D (by rw [hcur]; exact hblk) (by rw [hn]; rfl) (by rw [hn]; rfl) hfloc hloc hwf hd)
    inext; isplitl [Hp]; { iexact Hp }; isplitl [HD]; { iexact HD }; iintro Hp' HD'
    iapply (live_wp_goto env TermPost tid exits callers { fr with next_stmt := fr.next_stmt + 1 } up _ b_next (by rw [hcur]; exact hblk) (by rw [hn]; rfl) rfl)
    inext; dsimp only [StackFrame.jumpToBlock]; iapply Hk $$ Hp' HD'

/-- Helper for `Assign (.Local dst) (.Tuple [.Load (.Local src)] wrapTy)` over arbitrary `D` (`hDeref`). -/
private theorem cell_wp_assign_tuple1_uninit {T : Type} [Target T] (hwide : Target.WidePtrWf T)
    {hlc : HasLC} {GF : BundledGFunctors} [InvGS_gen hlc GF] [BasicMemGS T GF] [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF]
    (env : GlobalEnv (BasicMem T)) (TermPost : TerminationInfo → IProp GF) (tid : ThreadId)
    (exits : BbName → Thread (BasicMem T) → IProp GF) (callers : SpecList (StackFrame (BasicMem T)))
    (fr : StackFrame (BasicMem T)) (up : SpecList (ThinPointer (BasicProvenance Unit))) (blk : BasicBlock)
    (dst src : LocalName) (innerTy wrapTy : Ty) (headLay : TupleHeadLayout) (dst_ptr src_ptr : ThinPointer (BasicProvenance Unit)) (dq_src : DFrac) (v : MrValue) (D : IProp GF)
    (hwrap : wrapTy = .Tuple [(Size.ZERO, innerTy)] headLay none) (hblk : fr.func.blocks.get fr.next_block = some blk)
    (hne : (fr.next_stmt == blk.statements.len) = false) (hstmt : blk.statements.indexAtM fr.next_stmt = .ret (.Assign (.Local dst) (.Tuple [.Load (.Local src)] wrapTy)))
    (hfdst : fr.func.locals.get dst = some wrapTy) (hdst : fr.locals.get dst = some dst_ptr) (hfsrc : fr.func.locals.get src = some innerTy) (hsrc : fr.locals.get src = some src_ptr)
    (hwf_dst : wrapTy.Wf T env.prog) (hwf_src : innerTy.Wf T env.prog) (hd : D ⊢ WPi (embedLangStep tid (env.checkValueDerefLang v innerTy).run) @> langH T (threadWP env TermPost) NoErrPost; ⊤ {{ fun () => D }}) :
    ▷ (live_place_pts_uninit T env { ptr := dst_ptr.widen none, aligned := true } (.own 1) wrapTy ∗ live_place_pts T env { ptr := src_ptr.widen none, aligned := true } dq_src v innerTy ∗ D ∗
      (live_place_pts T env { ptr := dst_ptr.widen none, aligned := true } (.own 1) (.Tuple [v]) wrapTy -∗ live_place_pts T env { ptr := src_ptr.widen none, aligned := true } dq_src v innerTy -∗ D -∗
        cfg_region_wp env TermPost tid exits { stack := callers ++ [{ fr with next_stmt := fr.next_stmt + 1 }], state := .Enabled, unwind_payloads := up })) ⊢
      cfg_region_wp env TermPost tid exits { stack := callers ++ [fr], state := .Enabled, unwind_payloads := up } := by
  subst hwrap
  refine live_wp_assign_place_uninit env TermPost tid exits callers fr up blk (.Local dst) (.Tuple [.Load (.Local src)] (.Tuple [(Size.ZERO, innerTy)] headLay none)) _ hblk hne hstmt ?_
  iintro ⟨Hdst, Hsrc, HD, Hk⟩
  ihave Hpl := iwp_evalPlace_local (threadWP env TermPost) NoErrPost tid (Ms := ⊤) { stack := callers ++ [fr], state := .Enabled, unwind_payloads := up } env dst fr (.Tuple [(Size.ZERO, innerTy)] headLay none) dst_ptr (Thread.curFrame_append_singleton ..) hfdst hdst $$ []; { itrivial }
  iapply wpi_wand $$ Hpl; iintro %res %hres; subst hres; dsimp only; apply (iwp_evalValue_tuple (threadWP env TermPost) NoErrPost tid); apply (iwp_evalValueList_cons (threadWP env TermPost) NoErrPost tid)
  iintro ⟨⟨⟨Hdst, Hsrc⟩, HD⟩, Hk⟩
  ihave Hld := iwp_evalValue_load_local_live (threadWP env TermPost) NoErrPost tid { stack := callers ++ [fr], state := .Enabled, unwind_payloads := up } env fr src innerTy src_ptr dq_src v D (Thread.curFrame_append_singleton ..) hfsrc hsrc hwf_src hd $$ [Hsrc HD]; { iframe Hsrc HD }
  iapply wpi_wand $$ Hld; iintro %res2 ⟨%hres2, Hsrc', HD'⟩; subst hres2; dsimp only
  ihave Hnil := iwp_evalValueList_nil (threadWP env TermPost) NoErrPost tid (Ms := ⊤) { stack := callers ++ [fr], state := .Enabled, unwind_payloads := up } env $$ []; { itrivial }
  iapply wpi_wand $$ Hnil; iintro %res3 %hres3; rcases res3 with ⟨vs, th3⟩; rcases Prod.mk.inj hres3.symm with ⟨hvs, rfl⟩; subst hvs; dsimp only
  icases live_place_pts_extract_val_valid env { ptr := src_ptr.widen none, aligned := true } dq_src v innerTy $$ Hsrc' with ⟨Hsrc', #Hv⟩
  isplitr; { ipureintro; exact ⟨rfl, hwide, hwf_dst⟩ }; isplitl [Hdst]; { iexact Hdst }; isplitr; { iapply (tuple1_zero_val_valid_iff env v innerTy headLay).mpr; iexact Hv }
  iintro Hdst'; iexists callers, fr; isplitr; { ipureintro; exact ⟨rfl, rfl⟩ }; iapply Hk $$ Hdst' Hsrc' HD'

/-- Parametric MiniRust CFG `lfn_wp` proof for `core::cell::Cell<T>::new(val) -> Cell<T>`. -/
theorem cellNew_auth_lfn_wp (hwide : Target.WidePtrWf T) (H_T : HiTyRel T GF Eff₀ pc) [HiCopy H_T]
    (cellSem : SemTyInterp T GF pc) (br : CellSemBridge pc H_T.semInterp cellSem)
    (TermPost : TerminationInfo → IProp GF) (func ucNewFn : Function) (ucNewName : FnName)
    (ret a0 t2 : LocalName) (b0 b1 b_ret : BbName) (bu : Option BbName) (b1_stmts : List Statement)
    (retagRet : Bool) (x : H_T.HiTy) (mv_in : MrValue)
    (hwf : func.Wf T pc.env.prog) (hargs : func.args = [a0]) (hret : func.ret = ret) (hstart : func.start = b0)
    (hdist : t2 ≠ ret ∧ t2 ≠ a0) (hfret : func.locals.get ret = some cellSem.resolvedTy.ty)
    (hfa0 : func.locals.get a0 = some H_T.semInterp.resolvedTy.ty) (hft2 : func.locals.get t2 = some br.ucTy)
    (hlay_uc : br.ucTy.layout? T = some (.Sized br.sz br.al)) (hwf_uc : br.ucTy.Wf T pc.env.prog)
    (hcompat_uc : checkAbiCompatibility br.ucTy br.ucTy = .ret true)
    (hcompat_in : checkAbiCompatibility H_T.semInterp.resolvedTy.ty H_T.semInterp.resolvedTy.ty = .ret true)
    (hbb0 : func.blocks.get b0 = some ⟨[.Validate (.Local a0) true, .StorageLive t2],
      .Call (.Constant (.FnPointer ucNewName) (.Ptr .FnPtr)) func.calling_convention [.InPlace (.Local a0)] (.Local t2) (some b1) bu, .Regular⟩)
    (hbb1 : func.blocks.get b1 = some ⟨b1_stmts, .Goto b_ret, .Regular⟩) (hb1 : b1_stmts = [] ∨ b1_stmts = [.Validate (.Local t2) false])
    (hbbret : func.blocks.get b_ret = some ⟨[.Assign (.Local ret) (.Tuple [.Load (.Local t2)] cellSem.resolvedTy.ty)] ++
      (if retagRet then [.Validate (.Local ret) false] else []) ++ [.StorageDead t2], .Return, .Regular⟩)
    (ucNewPtr : ThinPointer (BasicProvenance Unit)) (hUcPtr : pc.env.fn_ptrs.get ucNewName = some ucNewPtr)
    (hUcFrom : (pc.env.fnFromPtr (.Ptr (ucNewPtr.widen none))).run = .ret (.ok ucNewFn))
    (hUcWf : Function.Wf T ucNewFn pc.env.prog) (hUcLoc : ucNewFn.localsValidSize T = true) (hUcConv : func.calling_convention = ucNewFn.calling_convention)
    (hUcRet : ucNewFn.locals.get ucNewFn.ret = some br.ucTy) (uc0 : LocalName) (hUcArgs : ucNewFn.args = [uc0])
    (hUcA0 : ucNewFn.locals.get uc0 = some H_T.semInterp.resolvedTy.ty)
    (hUcSpec : ∀ γt, ⊢@{IProp GF} live_fn_spec pc.env TermPost ucNewFn
      (fun args => iprop(⌜args = [(mv_in, H_T.semInterp.resolvedTy.ty)]⌝ ∗ H_T.hiOwnVal γt x mv_in))
      (fun rv => iprop(⌜rv = .Tuple [mv_in]⌝ ∗ H_T.hiOwnVal γt x mv_in))) :
    ⊢@{IProp GF} lfn_wp pc TermPost func (cellNewAuthSpec H_T cellSem br x mv_in) := by
  refine lfn_wp_of_pool_sub pc TermPost func _ _ ?_; intro γt F_all _
  have hlay_in : H_T.semInterp.resolvedTy.ty.layout? T = some (.Sized br.sz br.al) := br.hInnerLay ▸ H_T.semInterp.tyWf.layout_eq
  have hwf_in : H_T.semInterp.resolvedTy.ty.Wf T pc.env.prog := H_T.semInterp.tyWf.ty_wf
  have hwf_cell : cellSem.resolvedTy.ty.Wf T pc.env.prog := (Function.wf_locals_get hwf hfret).1
  have hsz_uc : Target.validSize T br.sz = true := ty_wf_layout_sized_validSize T pc.env.prog br.ucTy br.sz br.al hwf_uc hlay_uc
  unfold live_fn_spec live_fn_wp; imodintro
  iintro %tid %callers %caller_fr %nb %ub %caller_ret_ptr %st %up %callee_fr %ret_ptr %arg_ptrs %args %callee_ret_ty %hp ⟨⟨%ha_eq, #Hhi_in⟩, Hpool⟩ Hret_fr Hargs_fr HdstU Hcont
  subst ha_eq; rcases hp with ⟨rfl, hret_ty, rfl, hspa, hnb_start, hns0, hex, hperm, hlen1, hlen2, hsorted⟩
  rw [hret, hfret] at hret_ty; cases hret_ty
  rcases arg_ptrs with _ | ⟨p0, _ | _⟩
  · simp at hlen2
  · icases live_frame_ret_pts_unpack pc.env callee_fr ret_ptr cellSem.resolvedTy.ty br.sz br.al br.hCellLay $$ Hret_fr with ⟨%id_ret, %⟨hloc_ret, hprov_ret, _, _, _⟩, Htok_ret, Hun_ret⟩
    icases live_frame_args_pts_cons pc.env callee_fr callee_fr.func.args a0 [] hargs p0 [] (mv_in, H_T.semInterp.resolvedTy.ty) [] $$ Hargs_fr with ⟨Harg0, _⟩
    icases live_frame_arg_pts_unpack pc.env callee_fr a0 p0 mv_in H_T.semInterp.resolvedTy.ty H_T.semInterp.resolvedTy.ty br.sz br.al hfa0 hlay_in $$ Harg0 with ⟨%id0, %⟨hloc0, _, hprov0, _, _, _⟩, Htok0, Hp0⟩
    rw [show callers ++ [caller_fr, callee_fr] = (callers ++ [caller_fr]) ++ [callee_fr] by simp [List.append_assoc]]
    iapply (cfg_region_wp_adequacy pc.env TermPost tid (fun _ _ => iprop(False)) { stack := (callers ++ [caller_fr]) ++ [callee_fr], state := .Enabled, unwind_payloads := up })
    isplitr []
    · let fr0 : StackFrame (BasicMem T) := ⟨callee_fr.func, callee_fr.locals, .BackToCaller (some nb) ub caller_ret_ptr, b0, 0, ()⟩
      have hnb_b0 : callee_fr.next_block = b0 := hnb_start.trans hstart
      have hfr0_eq : callee_fr = fr0 := by cases callee_fr; dsimp only [fr0] at hspa hnb_b0 hns0 hex ⊢; subst hspa hnb_b0 hns0 hex; rfl
      rw [hfr0_eq]
      have hd_in : H_T.hiOwnVal γt x mv_in ⊢@{IProp GF} WPi (embedLangStep tid (pc.env.checkValueDerefLang mv_in H_T.semInterp.resolvedTy.ty).run) @> langH T (threadWP pc.env TermPost) NoErrPost; ⊤ {{ fun () => H_T.hiOwnVal γt x mv_in }} :=
        H_T.hiOwnVal_check_deref (threadWP pc.env TermPost) ⊤ tid γt x mv_in
      iapply (live_wp_validate_local_ptr hwide pc.env TermPost tid (fun _ _ => iprop(False)) (callers ++ [caller_fr]) fr0 up _ a0 true H_T.semInterp.resolvedTy.ty p0 mv_in (H_T.hiOwnVal γt x mv_in) hbb0 rfl rfl hfa0 hloc0 hwf_in hd_in)
      inext; isplitl [Hp0]; { iexact Hp0 }; isplitr; { iexact Hhi_in }; iintro Hp0 _; rw [show fr0.next_stmt + 1 = 1 from rfl]
      have hnone_t2 : callee_fr.locals.get t2 = none := by
        apply specMap_get_none_of_perm_not_mem hsorted hperm; intro v hm
        simp only [hret, hargs, List.zip_cons_cons, List.zip_nil_left, List.mem_cons, List.not_mem_nil, _root_.or_false, Prod.mk.injEq] at hm
        rcases hm with ⟨h1, _⟩ | ⟨h2, _⟩
        · exact hdist.1 h1
        · exact hdist.2 h2
      iapply (live_wp_storageLive_fresh pc.env TermPost tid (fun _ _ => iprop(False)) (callers ++ [caller_fr]) { fr0 with next_stmt := 1 } up _ t2 br.ucTy br.sz br.al hbb0 rfl rfl hft2 hlay_uc hnone_t2 hsz_uc)
      inext; iintro %id2 %ba2 %⟨_, _, _⟩ Htok2 Hun2
      let pt2 : ThinPointer (BasicProvenance Unit) := { addr := ba2, provenance := some (id2, ()) }
      let fr1 : StackFrame (BasicMem T) := { fr0 with locals := fr0.locals.insertOnly t2 pt2, next_stmt := 2 }
      have hfr1_rw : ({ { fr0 with next_stmt := 1 } with locals := fr0.locals.insertOnly t2 pt2, next_stmt := ({ fr0 with next_stmt := 1 } : StackFrame (BasicMem T)).next_stmt + 1 } : StackFrame (BasicMem T)) = fr1 := rfl
      rw [hfr1_rw]
      have hsorted1 : specMapSorted fr1.locals := specMapSorted_insertOnly _ t2 pt2 hsorted
      have hperm1 : fr1.locals.entries.Perm [(t2, pt2), (ret, ret_ptr), (a0, p0)] := by
        dsimp only [fr1, fr0]; refine (LLBC.specMap_perm_insertOnly_of_get_none _ t2 pt2 hnone_t2).trans ?_; rw [hret, hargs] at hperm; exact List.Perm.cons (t2, pt2) hperm
      have hget1_t2 : fr1.locals.get t2 = some pt2 := specMap_get_of_perm_sorted hsorted1 hperm1 (by simp)
      have hget1_a0 : fr1.locals.get a0 = some p0 := specMap_get_of_perm_sorted hsorted1 hperm1 (by simp)
      have hget1_ret : fr1.locals.get ret = some ret_ptr := specMap_get_of_perm_sorted hsorted1 hperm1 (by simp)
      iapply (live_wp_call_frame hwide pc.env TermPost tid (fun _ _ => iprop(False)) (callers ++ [caller_fr]) fr1 up _ ucNewName (.Ptr .FnPtr) callee_fr.func.calling_convention
        [.InPlace (.Local a0)] t2 b1 bu ucNewFn ucNewPtr pt2 br.ucTy br.ucTy
        (fun args => iprop(⌜args = [(mv_in, H_T.semInterp.resolvedTy.ty)]⌝ ∗ H_T.hiOwnVal γt x mv_in)) (fun rv => iprop(⌜rv = .Tuple [mv_in]⌝ ∗ H_T.hiOwnVal γt x mv_in))
        hbb0 rfl rfl hft2 hget1_t2 hUcPtr hUcFrom hUcWf hUcLoc hUcConv hUcRet rfl hcompat_uc
        iprop(live_place_pts T pc.env { ptr := p0.widen none, aligned := true } (.own 1) mv_in H_T.semInterp.resolvedTy.ty ∗ H_T.hiOwnVal γt x mv_in)
        (live_place_pts_uninit T pc.env { ptr := p0.widen none, aligned := true } (.own 1) H_T.semInterp.resolvedTy.ty) [(mv_in, H_T.semInterp.resolvedTy.ty)] ?_ (by simp [hUcArgs]) ?_)
      · iintro ⟨Hp0, #Hhi_k⟩
        iapply (cell_evalArgsWP_inPlace_local_ptr pc.env TermPost tid a0 [] (callers ++ [caller_fr]) fr1 up H_T.semInterp.resolvedTy.ty p0 mv_in (H_T.hiOwnVal γt x mv_in) hfa0 hget1_a0 hwf_in hd_in _)
        isplitl [Hp0]; { iexact Hp0 }; isplitr; { iexact Hhi_k }; iintro Hun0 #Hv_in _
        iapply evalArgsWP_nil; isplitr; { ipureintro; exact ⟨rfl, rfl⟩ }; isplitr; { dsimp only [listSep]; isplitr; { iexact Hv_in }; itrivial }
        isplitr; { isplitr; { ipureintro; rfl }; iexact Hhi_k }; iexact Hun0
      · intro loc cval cty hm; rw [hUcArgs] at hm; simp only [List.zip_cons_cons, List.zip_nil_left, List.mem_singleton, Prod.mk.injEq] at hm
        rcases hm with ⟨rfl, rfl, rfl⟩; exact ⟨H_T.semInterp.resolvedTy.ty, hUcA0, hcompat_in, hwf_in⟩
      · inext; isplitl [Hun2]; { iexact Hun2 }; isplitl [Hp0]; { iframe Hp0 Hhi_in }; isplitr; { iapply hUcSpec γt }
        iintro %rv_uc Hun0 ⟨%hrv_uc, _⟩ Hpt2; subst hrv_uc
        iapply (cell_opt_validate_goto hwide pc.env TermPost tid (fun _ _ => iprop(False)) (callers ++ [caller_fr]) (fr1.jumpToBlock b1) up b1_stmts b1 b_ret t2 br.ucTy pt2
          (.Tuple [mv_in]) (H_T.hiOwnVal γt x mv_in) rfl rfl hbb1 hb1 hft2 hget1_t2 hwf_uc
          (by rw [br.hUcTy]; exact iwp_checkValueDerefLang_tuple1 (threadWP pc.env TermPost) NoErrPost tid pc.env mv_in H_T.semInterp.resolvedTy.ty br.ucHead (H_T.hiOwnVal γt x mv_in) _ hd_in))
        isplitl [Hpt2]; { iexact Hpt2 }; isplitr; { iexact Hhi_in }; iintro Hpt2' _
        let frR : StackFrame (BasicMem T) := (fr1.jumpToBlock b1).jumpToBlock b_ret
        have hd_uc : H_T.hiOwnVal γt x mv_in ⊢@{IProp GF} WPi (embedLangStep tid (pc.env.checkValueDerefLang (.Tuple [mv_in]) br.ucTy).run) @> langH T (threadWP pc.env TermPost) NoErrPost; ⊤ {{ fun () => H_T.hiOwnVal γt x mv_in }} := by
          rw [br.hUcTy]; exact iwp_checkValueDerefLang_tuple1 (threadWP pc.env TermPost) NoErrPost tid pc.env mv_in H_T.semInterp.resolvedTy.ty br.ucHead (H_T.hiOwnVal γt x mv_in) _ hd_in
        have hd_cell : H_T.hiOwnVal γt x mv_in ⊢@{IProp GF} WPi (embedLangStep tid (pc.env.checkValueDerefLang (.Tuple [.Tuple [mv_in]]) cellSem.resolvedTy.ty).run) @> langH T (threadWP pc.env TermPost) NoErrPost; ⊤ {{ fun () => H_T.hiOwnVal γt x mv_in }} := by
          rw [br.hCellTy]; exact iwp_checkValueDerefLang_tuple1 (threadWP pc.env TermPost) NoErrPost tid pc.env (.Tuple [mv_in]) br.ucTy br.cellHead (H_T.hiOwnVal γt x mv_in) _ hd_uc
        iapply (cell_wp_assign_tuple1_uninit hwide pc.env TermPost tid (fun _ _ => iprop(False)) (callers ++ [caller_fr]) frR up _ ret t2 br.ucTy cellSem.resolvedTy.ty br.cellHead
          ret_ptr pt2 (.own 1) (.Tuple [mv_in]) (H_T.hiOwnVal γt x mv_in) br.hCellTy hbbret (by cases retagRet <;> simp [frR, StackFrame.jumpToBlock, SpecList.len]) (by cases retagRet <;> rfl) hfret hget1_ret hft2 hget1_t2 hwf_cell hwf_uc hd_uc)
        inext; isplitl [Hun_ret]; { iexact Hun_ret }; isplitl [Hpt2']; { iexact Hpt2' }; isplitr; { iexact Hhi_in }; iintro Hpret Hpt2''' _; rw [show frR.next_stmt + 1 = 1 from rfl]
        let preRet : SpecList Statement := [.Assign (.Local ret) (.Tuple [.Load (.Local t2)] cellSem.resolvedTy.ty)]
        iapply (cell_opt_validate_local_ptr hwide pc.env TermPost tid (fun _ _ => iprop(False)) (callers ++ [caller_fr]) { frR with next_stmt := 1 } up retagRet preRet [.StorageDead t2] .Return .Regular
          ret cellSem.resolvedTy.ty ret_ptr (.Tuple [.Tuple [mv_in]]) (H_T.hiOwnVal γt x mv_in) (by dsimp only [frR, fr1, fr0, StackFrame.jumpToBlock, preRet]; simpa [List.append_assoc] using hbbret) rfl hfret hget1_ret hwf_cell hd_cell)
        isplitl [Hpret]; { iexact Hpret }; isplitr; { iexact Hhi_in }; iintro Hpret' _
        have hremR_t2 : ({ frR with next_stmt := preRet.length + if retagRet then 1 else 0 } : StackFrame (BasicMem T)).locals.remove t2 = (some pt2, fr0.locals) :=
          specMap_insertOnly_remove_of_get_none fr0.locals t2 pt2 hnone_t2
        iapply (live_wp_storageDead pc.env TermPost tid (fun _ _ => iprop(False)) (callers ++ [caller_fr]) { frR with next_stmt := preRet.length + if retagRet then 1 else 0 } up
          _ t2 br.ucTy br.sz br.al pt2 fr0.locals id2 (.Tuple [mv_in]) hbbret (by cases retagRet <;> simp [preRet, SpecList.len]) (by cases retagRet <;> rfl) hft2 hlay_uc hremR_t2 rfl)
        inext; isplitl [Htok2]; { iexact Htok2 }; isplitl [Hpt2''']; { iexact Hpt2''' }
        let frEnd : StackFrame (BasicMem T) := { { frR with next_stmt := preRet.length + if retagRet then 1 else 0 } with locals := fr0.locals, next_stmt := (preRet.length + if retagRet then 1 else 0) + 1 }
        have hperm_end : List.Perm frEnd.locals.entries ((callee_fr.func.ret, ret_ptr) :: [(a0, p0)]) := by dsimp only [frEnd, fr0, frR, fr1, StackFrame.jumpToBlock]; rw [hargs] at hperm; exact hperm
        have hrl_end : frEnd.func.locals.get frEnd.func.ret = some cellSem.resolvedTy.ty := by dsimp only [frEnd, frR, fr1, fr0, StackFrame.jumpToBlock]; rw [hret]; exact hfret
        have hloc_end : frEnd.locals.get frEnd.func.ret = some ret_ptr := specMap_get_of_perm_sorted hsorted hperm_end (by dsimp only [frEnd, frR, fr1, fr0, StackFrame.jumpToBlock]; simp)
        dsimp only; rw [show ({ stack := callers ++ [caller_fr] ++ [frEnd], state := .Enabled, unwind_payloads := up } : Thread (BasicMem T)) = { stack := callers ++ [caller_fr, frEnd], state := .Enabled, unwind_payloads := up } by simp [List.append_assoc]]
        iapply (cell_wp_return_ptr_live hwide pc.env TermPost tid (fun _ _ => iprop(False)) caller_fr frEnd callers up _ nb ub caller_ret_ptr ret_ptr cellSem.resolvedTy.ty (.Tuple [.Tuple [mv_in]]) id_ret br.sz br.al [(a0, p0)] (H_T.hiOwnVal γt x mv_in)
          hbbret (by cases retagRet <;> simp [frEnd, preRet, SpecList.len]) rfl rfl hrl_end hloc_end hperm_end hprov_ret br.hCellLay hwf_cell hd_cell)
        isplitr; { iexact Hhi_in }; isplitl [Htok_ret]; { iexact Htok_ret }; isplitl [Hpret']; { iexact Hpret' }
        isplitl [Htok0 Hun0]
        · dsimp only [listSep]; isplitl [Htok0 Hun0]; { iapply (live_local_slot_res_of_uninit pc.env frEnd.func a0 p0 id0 br.sz br.al H_T.semInterp.resolvedTy.ty (by dsimp only [frEnd, frR, fr1, fr0, StackFrame.jumpToBlock]; exact hfa0) hlay_in hprov0); iframe Htok0 Hun0 }; itrivial
        isplitl [HdstU]; { iexact HdstU }; iintro _ Hcaller_pts; iapply threadWP_to_cfg_region_wp; iapply threadWP_fupd
        let c_pl : MrPlace := { ptr := caller_ret_ptr.widen none, aligned := true }
        icases live_place_pts_decode pc.env c_pl (.own 1) (.Tuple [.Tuple [mv_in]]) cellSem.resolvedTy.ty $$ Hcaller_pts with ⟨%bs, %hdec_cell, Hraw, #Hv_cell⟩
        icases live_place_pts_raw_extract_layout pc.env c_pl (.own 1) bs cellSem.resolvedTy.ty $$ Hraw with ⟨%sz', %al', %hlay_r, Hraw⟩
        have hsz' : sz' = br.sz := by have h := hlay_r.1; rw [br.hCellLay] at h; cases h; rfl
        have hlen : bs.length = br.sz.bytesNat := hsz' ▸ hlay_r.2.2.2.2
        have hdec_uc : OptionT.run (br.ucTy.decode T bs) = Specr.ITree.ret (some (.Tuple [mv_in])) := by rw [br.hCellTy] at hdec_cell; exact (tuple1_zero_decode_iff br.ucTy br.cellHead br.sz br.al br.hCellHead (by rw [br.hUcTy]; simp [Ty.layout?, br.hUcHead]) bs hlen (.Tuple [mv_in])).mp hdec_cell
        have hdec_in : OptionT.run (H_T.semInterp.resolvedTy.ty.decode T bs) = Specr.ITree.ret (some mv_in) := by rw [br.hUcTy] at hdec_uc; exact (tuple1_zero_decode_iff H_T.semInterp.resolvedTy.ty br.ucHead br.sz br.al br.hUcHead hlay_in bs hlen mv_in).mp hdec_uc
        have hv_in : val_valid T pc.env (.Tuple [.Tuple [mv_in]]) cellSem.resolvedTy.ty ⊢@{IProp GF} val_valid T pc.env mv_in H_T.semInterp.resolvedTy.ty := by
          refine BI.Entails.trans (Q := val_valid T pc.env (.Tuple [mv_in]) br.ucTy) ?_ ?_
          · rw [br.hCellTy]; exact (tuple1_zero_val_valid_iff pc.env (.Tuple [mv_in]) br.ucTy br.cellHead).mp
          · rw [br.hUcTy]; exact (tuple1_zero_val_valid_iff pc.env mv_in H_T.semInterp.resolvedTy.ty br.ucHead).mp
        ihave #Hv_in := hv_in $$ Hv_cell
        ihave Hcaller_pts' := (live_place_pts_of_decode pc.env c_pl (.own 1) (.Tuple [.Tuple [mv_in]]) bs cellSem.resolvedTy.ty hdec_cell) $$ Hraw Hv_cell
        imod pcell_alloc (GF := GF) bs with ⟨%cid, Hauth_pc, Hfrag_pc, Hpark_pc⟩
        imod (cell_val_alloc (GF := GF) mv_in) with ⟨%a, Hghost, Hcval⟩; imodintro
        iapply Hcont $$ [] [Hauth_pc Hfrag_pc Hpark_pc Hghost Hcval Hpool] Hcaller_pts'
        · ipureintro; exact Thread.jumpToBlock_append_singleton callers caller_fr .Enabled up nb
        · isplitl [Hauth_pc Hfrag_pc Hpark_pc Hcval Hghost]
          · iexists a; isplitl [Hauth_pc Hfrag_pc Hpark_pc Hcval]
            · dsimp only [cellHiTyRelWithSem, cellHiOwnVal, cellLogicalFrag]; iexists cid, bs, x
              isplitr; { ipureintro; exact ⟨hlen, hdec_in⟩ }; isplitr; { iexact Hv_in }
              isplitl [Hauth_pc]; { iexact Hauth_pc }; isplitl [Hpark_pc]; { iexists (1 : Qp); iexact Hpark_pc }
              isplitl [Hfrag_pc]; { iexact Hfrag_pc }; isplitr; { iexact Hhi_in }; iexact Hcval
            · unfold cellLogicalAuth; iexists mv_in; iframe Hghost Hhi_in
          · iexact Hpool
    · iintro %bb %th' _ Hfalse; iexfalso; iexact Hfalse
  · simp at hlen2

/-- `wpWith`-coupled `lfn_wp` for `core::cell::Cell<T>::new(val) -> Cell<T>`. -/
theorem cellNew_wp_lfn_wp (hwide : Target.WidePtrWf T) (H_T : HiTyRel T GF Eff₀ pc) [HiCopy H_T]
    (cellSem : SemTyInterp T GF pc) (br : CellSemBridge pc H_T.semInterp cellSem)
    {Eff : _root_.ITree.Effect.{0}} [CellE H_T.HiTy -< Eff] (MSpecs : MagicSpecs GF Eff)
    (hsub : ∀ γt, CellMagicSub H_T γt MSpecs) (TermPost : TerminationInfo → IProp GF) (func ucNewFn : Function) (ucNewName : FnName)
    (ret a0 t2 : LocalName) (b0 b1 b_ret : BbName) (bu : Option BbName) (b1_stmts : List Statement)
    (retagRet : Bool) (Φ : _root_.Aeneas.ITree.CellId → IProp GF) (x : H_T.HiTy) (mv_in : MrValue)
    (hwf : func.Wf T pc.env.prog) (hargs : func.args = [a0]) (hret : func.ret = ret) (hstart : func.start = b0)
    (hdist : t2 ≠ ret ∧ t2 ≠ a0) (hfret : func.locals.get ret = some cellSem.resolvedTy.ty)
    (hfa0 : func.locals.get a0 = some H_T.semInterp.resolvedTy.ty) (hft2 : func.locals.get t2 = some br.ucTy)
    (hlay_uc : br.ucTy.layout? T = some (.Sized br.sz br.al)) (hwf_uc : br.ucTy.Wf T pc.env.prog)
    (hcompat_uc : checkAbiCompatibility br.ucTy br.ucTy = .ret true)
    (hcompat_in : checkAbiCompatibility H_T.semInterp.resolvedTy.ty H_T.semInterp.resolvedTy.ty = .ret true)
    (hbb0 : func.blocks.get b0 = some ⟨[.Validate (.Local a0) true, .StorageLive t2],
      .Call (.Constant (.FnPointer ucNewName) (.Ptr .FnPtr)) func.calling_convention [.InPlace (.Local a0)] (.Local t2) (some b1) bu, .Regular⟩)
    (hbb1 : func.blocks.get b1 = some ⟨b1_stmts, .Goto b_ret, .Regular⟩) (hb1 : b1_stmts = [] ∨ b1_stmts = [.Validate (.Local t2) false])
    (hbbret : func.blocks.get b_ret = some ⟨[.Assign (.Local ret) (.Tuple [.Load (.Local t2)] cellSem.resolvedTy.ty)] ++
      (if retagRet then [.Validate (.Local ret) false] else []) ++ [.StorageDead t2], .Return, .Regular⟩)
    (ucNewPtr : ThinPointer (BasicProvenance Unit)) (hUcPtr : pc.env.fn_ptrs.get ucNewName = some ucNewPtr)
    (hUcFrom : (pc.env.fnFromPtr (.Ptr (ucNewPtr.widen none))).run = .ret (.ok ucNewFn))
    (hUcWf : Function.Wf T ucNewFn pc.env.prog) (hUcLoc : ucNewFn.localsValidSize T = true) (hUcConv : func.calling_convention = ucNewFn.calling_convention)
    (hUcRet : ucNewFn.locals.get ucNewFn.ret = some br.ucTy) (uc0 : LocalName) (hUcArgs : ucNewFn.args = [uc0])
    (hUcA0 : ucNewFn.locals.get uc0 = some H_T.semInterp.resolvedTy.ty)
    (hUcSpec : ∀ γt, ⊢@{IProp GF} live_fn_spec pc.env TermPost ucNewFn
      (fun args => iprop(⌜args = [(mv_in, H_T.semInterp.resolvedTy.ty)]⌝ ∗ H_T.hiOwnVal γt x mv_in))
      (fun rv => iprop(⌜rv = .Tuple [mv_in]⌝ ∗ H_T.hiOwnVal γt x mv_in))) :
    ⊢@{IProp GF} lfn_wp pc TermPost func (cellNewWpSpec H_T cellSem br MSpecs TermPost Φ x mv_in) := by
  iapply (cellNew_wp_lfn_wp_of_auth H_T cellSem br MSpecs hsub TermPost func Φ x mv_in)
  exact cellNew_auth_lfn_wp hwide H_T cellSem br TermPost func ucNewFn ucNewName ret a0 t2 b0 b1 b_ret bu
    b1_stmts retagRet x mv_in hwf hargs hret hstart hdist hfret hfa0 hft2 hlay_uc hwf_uc hcompat_uc
    hcompat_in hbb0 hbb1 hb1 hbbret ucNewPtr hUcPtr hUcFrom hUcWf hUcLoc hUcConv hUcRet uc0 hUcArgs hUcA0 hUcSpec

/-! ### 3.2 Shared `Cell<T>` CFG Preamble & Memory-Cell Assignment Helpers -/

private theorem cell_zero_inBounds_signed {T : Type} [Target T] (hpos : 0 < (Target.ptrSize T).raw) :
    SpecInt.inBounds Size.ZERO.bytes .Signed (Target.ptrSize T) = true := by
  unfold SpecInt.inBounds Size.ZERO Size.bytes
  have hnz : (Target.ptrSize T).isZero = false := by unfold Size.isZero; cases h : (Target.ptrSize T).raw with | zero => omega | succ _ => rfl
  simp only [SpecInt.bringInBounds, hnz, Bool.not_false, Bool.true_and, beq_iff_eq]
  have hpow_pos : (0 : Int) < Int.ofNat (2 ^ ((Target.ptrSize T).raw * 8 - 1)) :=
    Int.ofNat_lt.mpr (Nat.pow_pos (n := (Target.ptrSize T).raw * 8 - 1) (by decide : 0 < 2))
  have hzero_mod : (Int.ofNat 0).emod (Int.ofNat (2 ^ ((Target.ptrSize T).raw * 8))) = 0 := Int.zero_emod _
  rw [hzero_mod, ite_eq_right (fun h => absurd h (Int.not_le_of_gt hpow_pos))]; rfl

private theorem cell_get_placeLoad_wp_valid (H_T : HiTyRel T GF Eff₀ pc) [HiCopy H_T]
    (cellSem : SemTyInterp T GF pc) (br : CellSemBridge pc H_T.semInterp cellSem)
    (TermPost : TerminationInfo → IProp GF) (tid : ThreadId) (γt : LLBCThreadId) (q : Qp) (p : MrPlace)
    (a : _root_.Aeneas.ITree.CellId) (γ_na : GName) (u : LLBCVal) (x : H_T.HiTy) {F : CoPset} (hunsync_F : ↑unsyncN ⊆ F) :
    (cellHiTyRelWithSem H_T cellSem br).shrHiPlace γt q p a γ_na u ∗ cellLogicalAuth H_T γt a x ∗ NaPool γt F ⊢
      WPi (embedLangStep tid (pc.env.placeLoadLang p H_T.semInterp.resolvedTy.ty).run) @> langH T (threadWP pc.env TermPost) NoErrPost; ⊤
        {{ res, val_valid T pc.env res H_T.semInterp.resolvedTy.ty ∗ H_T.hiOwnVal γt x res ∗
          (cellHiTyRelWithSem H_T cellSem br).shrHiPlace γt q p a γ_na u ∗ cellLogicalAuth H_T γt a x ∗ NaPool γt F }} := by
  iintro H
  imod (cell_shrHiPlace_checkout_acc_withSem H_T cellSem br γt q p a γ_na u x
      (CoPset.subseteq_trans unsyncN_sub_syncN CoPset.subseteq_top) hunsync_F (CoPset.subseteq_trans pcellN_sub_syncN CoPset.subseteq_top)) $$ H with
    ⟨%id, %kind, %ba, %asz, %aal, %mv_in, _, _, Hal, Hpts, #Hhi, Hclose⟩
  icases place_pts_decode T pc.env p (.own 1) mv_in H_T.semInterp.resolvedTy.ty $$ Hpts with ⟨%bs, %hdec, Hraw, #Hval⟩
  have hmk : place_pts_raw T pc.env p (.own 1) bs H_T.semInterp.resolvedTy.ty ∗ val_valid T pc.env mv_in H_T.semInterp.resolvedTy.ty ⊢@{IProp GF}
      place_pts T pc.env p (.own 1) mv_in H_T.semInterp.resolvedTy.ty := by
    iintro ⟨Hr, #Hv⟩; unfold place_pts; iexists bs; isplitr; { ipureintro; exact hdec }; iframe Hr Hv
  ihave Hpts' := hmk $$ [Hraw]; { iframe Hraw Hval }
  icases H_T.hiOwnVal_acc_deref γt x mv_in $$ Hhi with ⟨Htok, _⟩
  ihave Hwp := iwp_placeLoad (threadWP pc.env TermPost) NoErrPost tid pc.env p (.own 1) mv_in
    H_T.semInterp.resolvedTy.ty (H_T.hiDerefTok mv_in) H_T.semInterp.tyWf.ty_wf (H_T.hi_check_deref (threadWP pc.env TermPost) ⊤ tid mv_in) $$ [Hpts' Htok]; { iframe Hpts' Htok }
  iapply wpi_fupd; iapply (wpi_wand (PROP := IProp GF)) $$ Hwp
  iintro %res ⟨%hres, Hpts'', _⟩; subst hres
  imod Hclose $$ %res %x Hpts'' Hhi Hal with ⟨Hshr', Hauth', Hpool'⟩; imodintro; iframe Hval Hhi Hshr' Hauth' Hpool'

/-- Step `Assign (.Local dst) (.AddrOf (.Field (.Deref (.Load (.Local src)) cellTy) 0) (.Ref .Immutable ucPt))`. -/
private theorem cell_wp_assign_uc_ref_of_shr (hwide : Target.WidePtrWf T) (H_T : HiTyRel T GF Eff₀ pc) [HiCopy H_T]
    (cellSem : SemTyInterp T GF pc) (br : CellSemBridge pc H_T.semInterp cellSem)
    (cellPt ucPt : PointeeInfo) (hCellPt : cellPt.layout = .Sized br.sz br.al) (hUcPt : ucPt.layout = .Sized br.sz br.al) (hUcInh : ucPt.inhabited = true)
    (TermPost : TerminationInfo → IProp GF) (tid : ThreadId) (exits : BbName → Thread (BasicMem T) → IProp GF)
    (callers : SpecList (StackFrame (BasicMem T))) (fr : StackFrame (BasicMem T)) (up : SpecList (ThinPointer (BasicProvenance Unit))) (blk : BasicBlock)
    (dst src : LocalName) (dst_ptr src_ptr : ThinPointer (BasicProvenance Unit))
    (γt : LLBCThreadId) (q : Qp) (p : MrPlace) (a : _root_.Aeneas.ITree.CellId) (γ_na : GName) (u : LLBCVal) (x : H_T.HiTy) {F_all : CoPset}
    (hunsync : ↑unsyncN ⊆ F_all) (hp_al : p.aligned = true) (hp_meta : p.ptr.metadata = none)
    (hp_pos : 0 < p.ptr.thin_pointer.addr) (hp_align : br.al.isAligned p.ptr.thin_pointer.addr = true)
    (hp_inb : SpecInt.inBounds p.ptr.thin_pointer.addr .Unsigned (Target.ptrSize T) = true) (hsz_inb : SpecInt.inBounds br.sz.bytes .Signed (Target.ptrSize T) = true)
    (hblk : fr.func.blocks.get fr.next_block = some blk) (hne : (fr.next_stmt == blk.statements.len) = false)
    (hstmt : blk.statements.indexAtM fr.next_stmt = .ret (.Assign (.Local dst) (.AddrOf (.Field (.Deref (.Load (.Local src)) cellSem.resolvedTy.ty) 0) (.Ref .Immutable ucPt))))
    (hfdst : fr.func.locals.get dst = some (.Ptr (.Ref .Immutable ucPt))) (hdst : fr.locals.get dst = some dst_ptr)
    (hfsrc : fr.func.locals.get src = some (.Ptr (.Ref .Immutable cellPt))) (hsrc : fr.locals.get src = some src_ptr)
    (hwf_dst : (Ty.Ptr (.Ref .Immutable ucPt)).Wf T pc.env.prog) (hwf_src : (Ty.Ptr (.Ref .Immutable cellPt)).Wf T pc.env.prog) :
    let D := iprop((cellHiTyRelWithSem H_T cellSem br).shrHiPlace γt q p a γ_na u ∗ cellLogicalAuth H_T γt a x ∗ NaPool γt F_all ∗ live_place_inbounds T p br.sz);
    ▷ (live_place_pts_uninit T pc.env { ptr := dst_ptr.widen none, aligned := true } (.own 1) (.Ptr (.Ref .Immutable ucPt)) ∗
      live_place_pts T pc.env { ptr := src_ptr.widen none, aligned := true } (.own 1) (.Ptr p.ptr) (.Ptr (.Ref .Immutable cellPt)) ∗ D ∗
      (live_place_pts T pc.env { ptr := dst_ptr.widen none, aligned := true } (.own 1) (.Ptr p.ptr) (.Ptr (.Ref .Immutable ucPt)) -∗
        live_place_pts T pc.env { ptr := src_ptr.widen none, aligned := true } (.own 1) (.Ptr p.ptr) (.Ptr (.Ref .Immutable cellPt)) -∗ D -∗
        cfg_region_wp pc.env TermPost tid exits { stack := callers ++ [{ fr with next_stmt := fr.next_stmt + 1 }], state := .Enabled, unwind_payloads := up })) ⊢
      cfg_region_wp pc.env TermPost tid exits { stack := callers ++ [fr], state := .Enabled, unwind_payloads := up } := by
  intro D
  have hvs := cell_shrHiPlace_ptr_inbounds_vs H_T cellSem br γt q p a γ_na u x hunsync
  have hlay_uc : br.ucTy.layout? T = some (.Sized br.sz br.al) := by rw [br.hUcTy]; simp [Ty.layout?, br.hUcHead]
  have hcell_ret := Ty.layout_eq_ret_of_layout? T _ _ br.hCellLay
  have huc_ret := Ty.layout_eq_ret_of_layout? T _ _ hlay_uc
  have hsz_cell : pc.env.computeSize cellPt.layout p.ptr.metadata = .ret br.sz := by rw [hCellPt, hp_meta]; rfl
  have hal_cell : pc.env.computeAlign cellPt.layout p.ptr.metadata = .ret br.al := by rw [hCellPt, hp_meta]; rfl
  have hsz_uc : pc.env.computeSize ucPt.layout p.ptr.metadata = .ret br.sz := by rw [hUcPt, hp_meta]; rfl
  have hal_uc : pc.env.computeAlign ucPt.layout p.ptr.metadata = .ret br.al := by rw [hUcPt, hp_meta]; rfl
  have hd_cell : D ⊢ WPi (embedLangStep tid (pc.env.checkValueDerefLang (.Ptr p.ptr) (.Ptr (.Ref .Immutable cellPt))).run) @> langH T (threadWP pc.env TermPost) NoErrPost; ⊤ {{ fun () => D }} :=
    iwp_checkValueDerefLang_ptr_inbounds_vs (threadWP pc.env TermPost) NoErrPost tid pc.env p.ptr (.Ref .Immutable cellPt) cellPt br.sz D D rfl hsz_cell hvs
  have hd_uc : D ⊢ WPi (embedLangStep tid (pc.env.checkPtrDerefLang p.ptr (.Ref .Immutable ucPt)).run) @> langH T (threadWP pc.env TermPost) NoErrPost; ⊤ {{ fun () => D }} :=
    iwp_checkPtrDerefLang_inbounds_vs (threadWP pc.env TermPost) NoErrPost tid pc.env p.ptr (.Ref .Immutable ucPt) ucPt br.sz D D rfl hsz_uc hvs
  have hz_inb : SpecInt.inBounds Size.ZERO.bytes .Signed (Target.ptrSize T) = true := cell_zero_inBounds_signed (specInt_inBounds_pos_raw hp_inb)
  have hp_nz : p.ptr.thin_pointer.addr ≠ 0 := Int.ne_of_gt hp_pos
  have hp_mk : (PtrType.Ref .Immutable ucPt).metaKind = .None := by simp [PtrType.metaKind, LayoutStrategy.metaKind, hUcPt]
  have hval_uc : ⊢@{IProp GF} ptr_valid T pc.env p.ptr (.Ref .Immutable ucPt) := by
    unfold ptr_valid PtrType.safePointee; isplitr; { ipureintro; exact hp_inb }; isplitr; { ipureintro; rw [hp_mk, hp_meta]; trivial }
    iexists br.sz, br.al; ipureintro; exact ⟨hsz_uc, hal_uc, hsz_inb, hp_nz, hp_align, hUcInh⟩
  refine live_wp_assign_place_uninit pc.env TermPost tid exits callers fr up blk (.Local dst) (.AddrOf (.Field (.Deref (.Load (.Local src)) cellSem.resolvedTy.ty) 0) (.Ref .Immutable ucPt)) _ hblk hne hstmt ?_
  let th0 : Thread (BasicMem T) := { stack := callers ++ [fr], state := .Enabled, unwind_payloads := up }
  let S_src : IProp GF := iprop(live_place_pts T pc.env { ptr := src_ptr.widen none, aligned := true } (.own 1) (.Ptr p.ptr) (.Ptr (.Ref .Immutable cellPt)) ∗ D)
  have hp_eq : ({ ptr := p.ptr, aligned := br.al.isAligned p.ptr.thin_pointer.addr } : MrPlace) = p := by rcases p with ⟨ptr, alg⟩; dsimp only at hp_al hp_align ⊢; rw [hp_al, hp_align]
  have hoff_p : ({ p with ptr := if !LayoutStrategy.isSized (.Sized br.sz br.al) then ({ addr := p.ptr.thin_pointer.addr + Size.ZERO.bytes, provenance := p.ptr.thin_pointer.provenance } : ThinPointer (BasicProvenance Unit)).widen p.ptr.metadata else ({ addr := p.ptr.thin_pointer.addr + Size.ZERO.bytes, provenance := p.ptr.thin_pointer.provenance } : ThinPointer (BasicProvenance Unit)).widen none } : MrPlace) = p := by
    rcases p with ⟨⟨tp, md⟩, alg⟩; dsimp only at hp_meta ⊢; subst hp_meta; cases tp; simp [Size.ZERO, Size.bytes, ThinPointer.widen]
  have h_deref : S_src ⊢@{IProp GF} WPi (embedLangStep tid (th0.evalPlaceLang pc.env (.Deref (.Load (.Local src)) cellSem.resolvedTy.ty)).run) @> langH T (threadWP pc.env TermPost) NoErrPost; ⊤ {{ fun (pt_out, th1) => iprop(⌜pt_out = (p, cellSem.resolvedTy.ty) ∧ th1 = th0⌝ ∗ S_src) }} := by
    apply (iwp_evalPlace_deref_safe_inbounds_vs (threadWP pc.env TermPost) NoErrPost tid (Ms := ⊤) th0 pc.env (.Load (.Local src)) cellSem.resolvedTy.ty)
    iintro ⟨Hsrc, HD⟩; ihave Hld := iwp_evalValue_load_local_live (threadWP pc.env TermPost) NoErrPost tid th0 pc.env fr src (.Ptr (.Ref .Immutable cellPt)) src_ptr (.own 1) (.Ptr p.ptr) D (Thread.curFrame_append_singleton ..) hfsrc hsrc hwf_src hd_cell $$ [Hsrc HD]; { iframe Hsrc HD }
    iapply wpi_wand $$ Hld; iintro %res2 ⟨%hres2, Hsrc', HD'⟩; subst hres2; dsimp only
    iexists p.ptr, (.Ref .Immutable cellPt), cellPt, br.al, br.sz, (.Sized br.sz br.al), br.al, ⊤, S_src
    isplitr
    · ipureintro; refine ⟨rfl, rfl, rfl, hal_cell, hp_align, hsz_cell, hcell_ret, by rw [hp_meta]; rfl, ?_⟩
      iintro ⟨Hsrc0, HD0⟩; imod hvs $$ HD0 with ⟨%dq, Hpi, Hcl⟩; imodintro; iexists dq; isplitl [Hpi]; { iexact Hpi }
      iintro Hpi'; imod Hcl $$ Hpi' with HD''; imodintro; isplitr; { ipureintro; exact ⟨congrArg (·, cellSem.resolvedTy.ty) hp_eq, rfl⟩ }; dsimp only [S_src]; iframe Hsrc0 HD''
    · dsimp only [S_src]; iframe Hsrc' HD'
  have h_field : S_src ⊢@{IProp GF} WPi (embedLangStep tid (th0.evalPlaceLang pc.env (.Field (.Deref (.Load (.Local src)) cellSem.resolvedTy.ty) 0)).run) @> langH T (threadWP pc.env TermPost) NoErrPost; ⊤ {{ fun (pt_out, th1) => iprop(⌜pt_out = (p, br.ucTy) ∧ th1 = th0⌝ ∗ S_src) }} := by
    apply (iwp_evalPlace_field (threadWP pc.env TermPost) NoErrPost tid (Ms := ⊤) th0 pc.env (.Deref (.Load (.Local src)) cellSem.resolvedTy.ty) 0)
    iintro HS; ihave Hd := h_deref $$ HS; iapply wpi_wand $$ Hd; iintro %res ⟨%hres, HS'⟩; rcases res with ⟨⟨p', ty'⟩, th1'⟩; rcases hres with ⟨hpt, hth⟩; rcases Prod.mk.inj hpt with ⟨rfl, rfl⟩; subst hth; dsimp only
    iexists [(Size.ZERO, br.ucTy)], br.cellHead, none, Size.ZERO, br.ucTy, (.Sized br.sz br.al), br.sz, (.Sized br.sz br.al), (.own 1)
    isplitr; { ipureintro; refine ⟨br.hCellTy, by decide, by simp [SpecList.len], rfl, hcell_ret, by rw [hp_meta]; rfl, Nat.zero_le _, huc_ret, hz_inb, by simpa [Size.ZERO, Size.bytes] using hp_inb⟩ }
    isplitr; { unfold ptr_inbounds_alive; simp [Size.ZERO, Size.bytes]; itrivial }; iintro _; rw [hoff_p]; isplitr; { ipureintro; exact ⟨rfl, rfl⟩ }; iexact HS'
  have h_addr : S_src ⊢@{IProp GF} WPi (embedLangStep tid (th0.evalValueLang pc.env (.AddrOf (.Field (.Deref (.Load (.Local src)) cellSem.resolvedTy.ty) 0) (.Ref .Immutable ucPt))).run) @> langH T (threadWP pc.env TermPost) NoErrPost; ⊤ {{ fun (v_out, th1) => iprop(⌜v_out = (.Ptr p.ptr, .Ptr (.Ref .Immutable ucPt)) ∧ th1 = th0⌝ ∗ S_src) }} := by
    apply (iwp_evalValue_addrOf (threadWP pc.env TermPost) NoErrPost tid (Ms := ⊤) th0 pc.env (.Field (.Deref (.Load (.Local src)) cellSem.resolvedTy.ty) 0) (.Ref .Immutable ucPt))
    iintro HS; ihave Hf := h_field $$ HS; iapply wpi_wand $$ Hf; iintro %res ⟨%hres, ⟨Hsrc0, HD0⟩⟩; rcases res with ⟨⟨p', ty'⟩, th1'⟩; rcases hres with ⟨hpt, hth⟩; rcases Prod.mk.inj hpt with ⟨rfl, rfl⟩; subst hth; dsimp only
    iexists callers, fr, D; isplitr; { ipureintro; exact ⟨rfl, hd_uc⟩ }; isplitr; { iapply hval_uc }; isplitl [HD0]; { iexact HD0 }
    iintro ⟨#Hpv_uc, HD1⟩; isplitr; { ipureintro; exact ⟨rfl, rfl⟩ }; dsimp only [S_src]; iframe Hsrc0 HD1
  iintro ⟨HunD, Hsrc, HD, Hk⟩
  ihave Hpl := iwp_evalPlace_local (threadWP pc.env TermPost) NoErrPost tid (Ms := ⊤) th0 pc.env dst fr (.Ptr (.Ref .Immutable ucPt)) dst_ptr (Thread.curFrame_append_singleton ..) hfdst hdst $$ []; { itrivial }
  iapply wpi_wand $$ Hpl; iintro %res %hres; subst hres; dsimp only
  ihave Hva := h_addr $$ [Hsrc HD]; { dsimp only [S_src]; iframe Hsrc HD }; iapply wpi_wand $$ Hva; iintro %res_va ⟨%hres_va, Hsrc', HD'⟩
  rcases res_va with ⟨⟨v_va, ty_va⟩, th_va⟩; rcases hres_va with ⟨hvt, rfl⟩; rcases Prod.mk.inj hvt with ⟨rfl, rfl⟩
  isplitr; { ipureintro; exact ⟨rfl, hwide, hwf_dst⟩ }; isplitl [HunD]; { iexact HunD }; isplitr; { unfold val_valid; iapply hval_uc }
  iintro Hdst'; iexists callers, fr; isplitr; { ipureintro; exact ⟨rfl, rfl⟩ }; iapply Hk $$ Hdst' Hsrc' HD'

/-- Shared CFG preamble for `Cell::{get, set, replace}` (after initial `pre0` `.Validate`s):
    allocates `t_raw : *mut T` and `t_uc : &UnsafeCell<T>`, projects `&self.value`,
    calls `UnsafeCell::get`, and steps optional `Validate t_raw false`. -/
private theorem specList_indexAtM_append_getElem {α : Type _} (pre post : List α) (k : Nat) (hk : k < post.length) :
    SpecList.indexAtM (pre ++ post) (↑(pre.length + k)) = .ret post[k] := by
  simp only [SpecList.indexAtM, assertM, Option.unwrapM, Int.toNat_natCast, ge_iff_le]
  rw [ite_eq_left (decide_eq_true (Int.natCast_nonneg (pre.length + k)))]
  simp only [Pure.pure, Bind.bind, Specr.ITree.pure, Specr.ITree.bind, List.getElem?_append_right (Nat.le_add_right pre.length k),
    Nat.add_sub_cancel_left, List.getElem?_eq_getElem hk]

private theorem cell_wp_uc_get_preamble (hwide : Target.WidePtrWf T) (H_T : HiTyRel T GF Eff₀ pc) [HiCopy H_T]
    (cellSem : SemTyInterp T GF pc) (br : CellSemBridge pc H_T.semInterp cellSem)
    (cellPt ucPt : PointeeInfo) (hCellPt : cellPt.layout = .Sized br.sz br.al) (hUcPt : ucPt.layout = .Sized br.sz br.al) (hUcInh : ucPt.inhabited = true)
    (TermPost : TerminationInfo → IProp GF) (tid : ThreadId) (func ucGetFn : Function) (ucGetName : FnName)
    (pre0 : List Statement) (a0 t_raw t_uc uc0 : LocalName) (b0 b1 b2 : BbName) (bu : Option BbName) (b1_stmts : List Statement)
    (γt : LLBCThreadId) (q : Qp) (p : MrPlace) (a : _root_.Aeneas.ITree.CellId) (γ_na : GName) (u : LLBCVal) (x : H_T.HiTy) {F_all : CoPset}
    (hunsync : ↑unsyncN ⊆ F_all) (hp_al : p.aligned = true) (hp_meta : p.ptr.metadata = none)
    (hp_pos : 0 < p.ptr.thin_pointer.addr) (hp_align : br.al.isAligned p.ptr.thin_pointer.addr = true)
    (hp_inb : SpecInt.inBounds p.ptr.thin_pointer.addr .Unsigned (Target.ptrSize T) = true) (hsz_inb : SpecInt.inBounds br.sz.bytes .Signed (Target.ptrSize T) = true)
    (hwf : func.Wf T pc.env.prog) (hfa0 : func.locals.get a0 = some (.Ptr (.Ref .Immutable cellPt)))
    (hfraw : func.locals.get t_raw = some (.Ptr (.Raw .None))) (hfuc : func.locals.get t_uc = some (.Ptr (.Ref .Immutable ucPt)))
    (fr_init : List (LocalName × ThinPointer (BasicProvenance Unit)))
    (hdist : t_raw ≠ t_uc ∧ t_raw ∉ fr_init.map Prod.fst ∧ t_uc ∉ fr_init.map Prod.fst)
    (hbb0 : func.blocks.get b0 = some ⟨pre0 ++ [.StorageLive t_raw, .StorageLive t_uc,
      .Assign (.Local t_uc) (.AddrOf (.Field (.Deref (.Load (.Local a0)) cellSem.resolvedTy.ty) 0) (.Ref .Immutable ucPt))],
      .Call (.Constant (.FnPointer ucGetName) (.Ptr .FnPtr)) func.calling_convention [.InPlace (.Local t_uc)] (.Local t_raw) (some b1) bu, .Regular⟩)
    (hbb1 : func.blocks.get b1 = some ⟨b1_stmts, .Goto b2, .Regular⟩) (hb1 : b1_stmts = [] ∨ b1_stmts = [.Validate (.Local t_raw) false])
    (ucGetPtr : ThinPointer (BasicProvenance Unit)) (hUgPtr : pc.env.fn_ptrs.get ucGetName = some ucGetPtr)
    (hUgFrom : (pc.env.fnFromPtr (.Ptr (ucGetPtr.widen none))).run = .ret (.ok ucGetFn))
    (hUgWf : Function.Wf T ucGetFn pc.env.prog) (hUgLoc : ucGetFn.localsValidSize T = true) (hUgConv : func.calling_convention = ucGetFn.calling_convention)
    (hUgRet : ucGetFn.locals.get ucGetFn.ret = some (.Ptr (.Raw .None))) (hUgArgs : ucGetFn.args = [uc0]) (hUgA0 : ucGetFn.locals.get uc0 = some (.Ptr (.Ref .Immutable ucPt)))
    (hUgSpec : ⊢@{IProp GF} live_fn_spec pc.env TermPost ucGetFn
      (fun args => iprop(⌜args = [(.Ptr p.ptr, .Ptr (.Ref .Immutable ucPt))]⌝ ∗ (cellHiTyRelWithSem H_T cellSem br).shrHiPlace γt q p a γ_na u ∗ cellLogicalAuth H_T γt a x ∗ NaPool γt F_all ∗ live_place_inbounds T p br.sz))
      (fun rv => iprop(⌜rv = .Ptr p.ptr⌝ ∗ (cellHiTyRelWithSem H_T cellSem br).shrHiPlace γt q p a γ_na u ∗ cellLogicalAuth H_T γt a x ∗ NaPool γt F_all ∗ live_place_inbounds T p br.sz)))
    (exits : BbName → Thread (BasicMem T) → IProp GF) (callers : SpecList (StackFrame (BasicMem T))) (fr0 : StackFrame (BasicMem T))
    (up : SpecList (ThinPointer (BasicProvenance Unit))) (p0 : ThinPointer (BasicProvenance Unit))
    (hfr0_func : fr0.func = func) (hfr0_nb : fr0.next_block = b0) (hfr0_ns : fr0.next_stmt = pre0.length)
    (hsorted0 : specMapSorted fr0.locals) (hperm0 : fr0.locals.entries.Perm fr_init) (ha0_mem : (a0, p0) ∈ fr_init) :
    let D := iprop((cellHiTyRelWithSem H_T cellSem br).shrHiPlace γt q p a γ_na u ∗ cellLogicalAuth H_T γt a x ∗ NaPool γt F_all ∗ live_place_inbounds T p br.sz);
    (live_place_pts T pc.env { ptr := p0.widen none, aligned := true } (.own 1) (.Ptr p.ptr) (.Ptr (.Ref .Immutable cellPt)) ∗ D ∗
      (∀ (pt_raw pt_uc : ThinPointer (BasicProvenance Unit)) (id_raw id_uc : AllocId) (locs2 : SpecMap LocalName (ThinPointer (BasicProvenance Unit))),
        ⌜pt_raw.provenance = some (id_raw, ()) ∧ pt_uc.provenance = some (id_uc, ()) ∧ specMapSorted locs2 ∧ locs2.entries.Perm ((t_uc, pt_uc) :: (t_raw, pt_raw) :: fr_init)⌝ -∗
        stackSlotTok T id_raw .Stack pt_raw.addr (Target.ptrSize T) (Target.ptrAlign T) -∗
        stackSlotTok T id_uc .Stack pt_uc.addr (Target.ptrSize T) (Target.ptrAlign T) -∗
        live_place_pts T pc.env { ptr := pt_raw.widen none, aligned := true } (.own 1) (.Ptr p.ptr) (.Ptr (.Raw .None)) -∗
        live_place_pts_uninit T pc.env { ptr := pt_uc.widen none, aligned := true } (.own 1) (.Ptr (.Ref .Immutable ucPt)) -∗
        live_place_pts T pc.env { ptr := p0.widen none, aligned := true } (.own 1) (.Ptr p.ptr) (.Ptr (.Ref .Immutable cellPt)) -∗ D -∗
        cfg_region_wp pc.env TermPost tid exits { stack := callers ++ [{ fr0 with locals := locs2, next_block := b2, next_stmt := 0 }], state := .Enabled, unwind_payloads := up })) ⊢
      cfg_region_wp pc.env TermPost tid exits { stack := callers ++ [fr0], state := .Enabled, unwind_payloads := up } := by
  intro D
  have hwf_ref_cell := (Function.wf_locals_get hwf hfa0).1
  have hwf_raw := (Function.wf_locals_get hwf hfraw).1
  have hwf_ref_uc := (Function.wf_locals_get hwf hfuc).1
  have hno_raw : (Ty.Ptr (.Raw .None)).hasNoSafePtrs = true := by simp [Ty.hasNoSafePtrs, PtrType.safePointee]
  have hlay_raw : (Ty.Ptr (.Raw .None)).layout? T = some (.Sized (Target.ptrSize T) (Target.ptrAlign T)) := rfl
  have hmk_uc : (PtrType.Ref .Immutable ucPt).metaKind = .None := by simp [PtrType.metaKind, LayoutStrategy.metaKind, hUcPt]
  have hsz_ptr := ty_wf_layout_sized_validSize T pc.env.prog (.Ptr (.Raw .None)) _ _ hwf_raw hlay_raw
  have hlay_ref_uc : (Ty.Ptr (.Ref .Immutable ucPt)).layout? T = some (.Sized (Target.ptrSize T) (Target.ptrAlign T)) := by unfold Ty.layout?; simp [hmk_uc]
  have hcompat_raw : checkAbiCompatibility (.Ptr (.Raw .None)) (.Ptr (.Raw .None)) = .ret true := by rw [checkAbiCompatibility.eq_def]; simp [PtrType.metaKind]; rfl
  have hcompat_uc : checkAbiCompatibility (.Ptr (.Ref .Immutable ucPt)) (.Ptr (.Ref .Immutable ucPt)) = .ret true := by rw [checkAbiCompatibility.eq_def]; simp [hmk_uc]; rfl
  have hd_uc : D ⊢ WPi (embedLangStep tid (pc.env.checkValueDerefLang (.Ptr p.ptr) (.Ptr (.Ref .Immutable ucPt))).run) @> langH T (threadWP pc.env TermPost) NoErrPost; ⊤ {{ fun () => D }} :=
    iwp_checkValueDerefLang_ptr_inbounds_vs (threadWP pc.env TermPost) NoErrPost tid pc.env p.ptr (.Ref .Immutable ucPt) ucPt br.sz D D rfl (by rw [hUcPt, hp_meta]; rfl) (cell_shrHiPlace_ptr_inbounds_vs H_T cellSem br γt q p a γ_na u x hunsync)
  have hd_raw : ⊢@{IProp GF} (iprop(emp) : IProp GF) -∗ WPi (embedLangStep tid (pc.env.checkValueDerefLang (.Ptr p.ptr) (.Ptr (.Raw .None))).run) @> langH T (threadWP pc.env TermPost) NoErrPost; ⊤ {{ fun () => iprop(emp) }} := by
    iintro _; iapply (iwp_checkValueDerefLang_of_noSafePtrs (threadWP pc.env TermPost) NoErrPost tid (Ms := ⊤) pc.env (.Ptr p.ptr) (.Ptr (.Raw .None)) hno_raw)
    unfold val_valid ptr_valid PtrType.safePointee; isplitr; { ipureintro; exact hp_inb }; isplitr; { ipureintro; rw [hp_meta]; trivial }; itrivial
  let stmts0 := pre0 ++ [.StorageLive t_raw, .StorageLive t_uc, .Assign (.Local t_uc) (.AddrOf (.Field (.Deref (.Load (.Local a0)) cellSem.resolvedTy.ty) 0) (.Ref .Immutable ucPt))]
  have hbb0' : fr0.func.blocks.get fr0.next_block = some ⟨stmts0, .Call (.Constant (.FnPointer ucGetName) (.Ptr .FnPtr)) func.calling_convention [.InPlace (.Local t_uc)] (.Local t_raw) (some b1) bu, .Regular⟩ := by rw [hfr0_func, hfr0_nb]; exact hbb0
  have hnone_raw : fr0.locals.get t_raw = none := specMap_get_none_of_perm_not_mem hsorted0 hperm0 (fun v hm => hdist.2.1 (List.mem_map.mpr ⟨(t_raw, v), hm, rfl⟩))
  have hidx0 : SpecList.indexAtM stmts0 fr0.next_stmt = .ret (.StorageLive t_raw) := by rw [hfr0_ns]; simpa [stmts0, Nat.add_zero] using specList_indexAtM_append_getElem pre0 [.StorageLive t_raw, .StorageLive t_uc, .Assign (.Local t_uc) (.AddrOf (.Field (.Deref (.Load (.Local a0)) cellSem.resolvedTy.ty) 0) (.Ref .Immutable ucPt))] 0 (by simp)
  have hne0 : (fr0.next_stmt == SpecList.len stmts0) = false := by rw [hfr0_ns]; apply beq_false_of_ne; simp [stmts0, SpecList.len]; intro h; have h2 := Int.ofNat.inj h; omega
  iintro ⟨Hp0, HD, Hcont⟩
  iapply (live_wp_storageLive_fresh pc.env TermPost tid exits callers fr0 up _ t_raw (.Ptr (.Raw .None)) (Target.ptrSize T) (Target.ptrAlign T) hbb0' hne0 hidx0 (hfr0_func ▸ hfraw) hlay_raw hnone_raw hsz_ptr)
  inext; iintro %id_raw %ba_raw %⟨_, _, _⟩ Htok_raw Hun_raw
  let pt_raw : ThinPointer (BasicProvenance Unit) := { addr := ba_raw, provenance := some (id_raw, ()) }
  let fr1 : StackFrame (BasicMem T) := { fr0 with locals := fr0.locals.insertOnly t_raw pt_raw, next_stmt := (pre0.length : Int) + 1 }
  rw [show ({ fr0 with locals := fr0.locals.insertOnly t_raw pt_raw, next_stmt := fr0.next_stmt + 1 } : StackFrame (BasicMem T)) = fr1 by dsimp only [fr1]; rw [hfr0_ns]]
  have hsorted1 := specMapSorted_insertOnly _ t_raw pt_raw hsorted0
  have hperm1 : fr1.locals.entries.Perm ((t_raw, pt_raw) :: fr_init) := (LLBC.specMap_perm_insertOnly_of_get_none _ t_raw pt_raw hnone_raw).trans (List.Perm.cons _ hperm0)
  have hnone_uc : fr1.locals.get t_uc = none := specMap_get_none_of_perm_not_mem hsorted1 hperm1 fun v hm => by rcases List.mem_cons.mp hm with h1 | h2; exact hdist.1 (Prod.mk.inj h1).1.symm; exact hdist.2.2 (List.mem_map.mpr ⟨(t_uc, v), h2, rfl⟩)
  have hidx1 : SpecList.indexAtM stmts0 fr1.next_stmt = .ret (.StorageLive t_uc) := by rw [show fr1.next_stmt = ↑(pre0.length + 1) from by dsimp only [fr1]; omega]; exact specList_indexAtM_append_getElem pre0 _ 1 (by simp)
  iapply (live_wp_storageLive_fresh pc.env TermPost tid exits callers fr1 up _ t_uc (.Ptr (.Ref .Immutable ucPt)) (Target.ptrSize T) (Target.ptrAlign T) hbb0' (by dsimp only [fr1, stmts0]; apply beq_false_of_ne; simp [SpecList.len]) hidx1 (hfr0_func ▸ hfuc) hlay_ref_uc hnone_uc hsz_ptr)
  inext; iintro %id_uc %ba_uc %⟨_, _, _⟩ Htok_uc Hun_uc
  let pt_uc : ThinPointer (BasicProvenance Unit) := { addr := ba_uc, provenance := some (id_uc, ()) }
  let locs2 := fr1.locals.insertOnly t_uc pt_uc
  let fr2 : StackFrame (BasicMem T) := { fr0 with locals := locs2, next_stmt := (pre0.length : Int) + 2 }
  rw [show ({ fr1 with locals := fr1.locals.insertOnly t_uc pt_uc, next_stmt := fr1.next_stmt + 1 } : StackFrame (BasicMem T)) = fr2 by dsimp only [fr2, fr1, locs2]; rw [Int.add_assoc]; rfl]
  have hsorted2 := specMapSorted_insertOnly _ t_uc pt_uc hsorted1
  have hperm2 : locs2.entries.Perm ((t_uc, pt_uc) :: (t_raw, pt_raw) :: fr_init) := (LLBC.specMap_perm_insertOnly_of_get_none _ t_uc pt_uc hnone_uc).trans (List.Perm.cons _ hperm1)
  have hget2_a0 : locs2.get a0 = some p0 := specMap_get_of_perm_sorted hsorted2 hperm2 (by simp [ha0_mem])
  have hget2_raw : locs2.get t_raw = some pt_raw := specMap_get_of_perm_sorted hsorted2 hperm2 (by simp)
  have hget2_uc : locs2.get t_uc = some pt_uc := specMap_get_of_perm_sorted hsorted2 hperm2 (by simp)
  have hidx2 : SpecList.indexAtM stmts0 fr2.next_stmt = .ret (.Assign (.Local t_uc) (.AddrOf (.Field (.Deref (.Load (.Local a0)) cellSem.resolvedTy.ty) 0) (.Ref .Immutable ucPt))) := by
    rw [show fr2.next_stmt = ↑(pre0.length + 2) from by dsimp only [fr2]; omega]; exact specList_indexAtM_append_getElem pre0 _ 2 (by simp)
  iapply (cell_wp_assign_uc_ref_of_shr hwide H_T cellSem br cellPt ucPt hCellPt hUcPt hUcInh TermPost tid exits callers fr2 up _ t_uc a0 pt_uc p0 γt q p a γ_na u x hunsync hp_al hp_meta hp_pos hp_align hp_inb hsz_inb hbb0' (by dsimp only [fr2, stmts0]; apply beq_false_of_ne; simp [SpecList.len]) hidx2 (hfr0_func ▸ hfuc) hget2_uc (hfr0_func ▸ hfa0) hget2_a0 hwf_ref_uc hwf_ref_cell)
  inext; isplitl [Hun_uc]; { iexact Hun_uc }; isplitl [Hp0]; { iexact Hp0 }; isplitl [HD]; { iexact HD }; iintro Hpt_uc Hp0 HD
  let fr3 : StackFrame (BasicMem T) := { fr0 with locals := locs2, next_stmt := (pre0.length : Int) + 3 }
  rw [show ({ fr2 with next_stmt := fr2.next_stmt + 1 } : StackFrame (BasicMem T)) = fr3 by dsimp only [fr3, fr2]; rw [Int.add_assoc]; rfl]
  iapply (live_wp_call_frame hwide pc.env TermPost tid exits callers fr3 up _ ucGetName (.Ptr .FnPtr) func.calling_convention [.InPlace (.Local t_uc)] t_raw b1 bu
    ucGetFn ucGetPtr pt_raw (.Ptr (.Raw .None)) (.Ptr (.Raw .None)) (fun args => iprop(⌜args = [(.Ptr p.ptr, .Ptr (.Ref .Immutable ucPt))]⌝ ∗ D)) (fun rv => iprop(⌜rv = .Ptr p.ptr⌝ ∗ D))
    hbb0' (beq_iff_eq.mpr (by dsimp only [fr3, stmts0]; simp [SpecList.len])) rfl (hfr0_func ▸ hfraw) hget2_raw hUgPtr hUgFrom hUgWf hUgLoc (hfr0_func ▸ hUgConv) hUgRet rfl hcompat_raw
    iprop(live_place_pts T pc.env { ptr := pt_uc.widen none, aligned := true } (.own 1) (.Ptr p.ptr) (.Ptr (.Ref .Immutable ucPt)) ∗ D)
    (live_place_pts_uninit T pc.env { ptr := pt_uc.widen none, aligned := true } (.own 1) (.Ptr (.Ref .Immutable ucPt)))
    [(.Ptr p.ptr, .Ptr (.Ref .Immutable ucPt))] ?_ (by simp [hUgArgs]) ?_)
  · iintro ⟨Hpt_uc', HD'⟩
    iapply (cell_evalArgsWP_inPlace_local_ptr pc.env TermPost tid t_uc [] callers fr3 up (.Ptr (.Ref .Immutable ucPt)) pt_uc (.Ptr p.ptr) D (hfr0_func ▸ hfuc) hget2_uc hwf_ref_uc hd_uc _)
    isplitl [Hpt_uc']; { iexact Hpt_uc' }; isplitl [HD']; { iexact HD' }; iintro Hun_uc' #Hv_uc HD''
    iapply evalArgsWP_nil; isplitr; { ipureintro; exact ⟨rfl, rfl⟩ }; isplitr; { dsimp only [listSep]; isplitr; { iexact Hv_uc }; itrivial }
    isplitl [HD'']; { isplitr; { ipureintro; rfl }; iexact HD'' }; iexact Hun_uc'
  · intro loc cval cty hm; rw [hUgArgs] at hm; simp only [List.zip_cons_cons, List.zip_nil_left, List.mem_singleton, Prod.mk.injEq] at hm
    rcases hm with ⟨rfl, rfl, rfl⟩; exact ⟨.Ptr (.Ref .Immutable ucPt), hUgA0, hcompat_uc, hwf_ref_uc⟩
  · inext; isplitl [Hun_raw]; { iexact Hun_raw }; isplitl [Hpt_uc HD]; { iframe Hpt_uc HD }; isplitr; { iapply hUgSpec }
    iintro %rv_raw Hun_uc' ⟨%hrv_raw, HD⟩ Hpt_raw; subst hrv_raw
    iapply (cell_opt_validate_goto hwide pc.env TermPost tid exits callers (fr3.jumpToBlock b1) up b1_stmts b1 b2 t_raw (.Ptr (.Raw .None)) pt_raw (.Ptr p.ptr) iprop(emp) rfl rfl (hfr0_func ▸ hbb1) hb1 (hfr0_func ▸ hfraw) hget2_raw hwf_raw (by iintro H; iapply hd_raw $$ H))
    isplitl [Hpt_raw]; { iexact Hpt_raw }; isplitr; { itrivial }; iintro Hpt_raw' _
    rw [show ((fr3.jumpToBlock b1).jumpToBlock b2 : StackFrame (BasicMem T)) = { fr0 with locals := locs2, next_block := b2, next_stmt := 0 } from rfl]
    iapply Hcont $$ %pt_raw %pt_uc %id_raw %id_uc %locs2 [] Htok_raw Htok_uc Hpt_raw' Hun_uc' Hp0 HD
    ipureintro; exact ⟨rfl, rfl, hsorted2, hperm2⟩

/-! ### 3.2 `Cell::get` (`[HiCopy H_T]`) -/

/-- Direct `cellLogicalAuth`-indexed `LFnSpec` for `Cell<T>::get(&self) -> T`. -/
noncomputable def cellGetAuthSpec (H_T : HiTyRel T GF Eff₀ pc) [HiCopy H_T]
    (cellSem : SemTyInterp T GF pc) (br : CellSemBridge pc H_T.semInterp cellSem)
    (cellPt : PointeeInfo) (p : MrPlace) (q : Qp) (a : _root_.Aeneas.ITree.CellId) (γ_na : GName) (u : LLBCVal) (x : H_T.HiTy) : LFnSpec GF :=
  mkUnsyncLFnSpec
    (fun γt args => iprop(⌜args = [(.Ptr p.ptr, .Ptr (.Ref .Immutable cellPt))] ∧ p.aligned = true ∧ p.ptr.metadata = none⌝ ∗
      (cellHiTyRelWithSem H_T cellSem br).shrHiPlace γt q p a γ_na u ∗ live_place_inbounds T p br.sz ∗ cellLogicalAuth H_T γt a x))
    (fun γt rv => iprop(H_T.hiOwnVal γt x rv ∗
      (cellHiTyRelWithSem H_T cellSem br).shrHiPlace γt q p a γ_na u ∗ live_place_inbounds T p br.sz ∗ cellLogicalAuth H_T γt a x))

/-- `wpWith`-coupled `LFnSpec` for `Cell<T>::get(&self) -> T` over `cellMagicSpecs`. -/
noncomputable def cellGetWpSpec (H_T : HiTyRel T GF Eff₀ pc) [HiCopy H_T]
    (cellSem : SemTyInterp T GF pc) (br : CellSemBridge pc H_T.semInterp cellSem)
    (cellPt : PointeeInfo) {Eff : _root_.ITree.Effect.{0}} [CellE H_T.HiTy -< Eff] (MSpecs : MagicSpecs GF Eff)
    (TermPost : TerminationInfo → IProp GF) (Φ : H_T.HiTy → IProp GF)
    (p : MrPlace) (q : Qp) (a : _root_.Aeneas.ITree.CellId) (γ_na : GName) (u : LLBCVal) : LFnSpec GF :=
  mkUnsyncLFnSpec
    (fun γt args => iprop(⌜args = [(.Ptr p.ptr, .Ptr (.Ref .Immutable cellPt))] ∧ p.aligned = true ∧ p.ptr.metadata = none⌝ ∗
      (cellHiTyRelWithSem H_T cellSem br).shrHiPlace γt q p a γ_na u ∗ live_place_inbounds T p br.sz ∗ wpWith MSpecs ⊤ TermPost (cell_get_itree (Eff := Eff) a) Φ))
    (fun γt rv => iprop(∃ x : H_T.HiTy, H_T.hiOwnVal γt x rv ∗
      (cellHiTyRelWithSem H_T cellSem br).shrHiPlace γt q p a γ_na u ∗ live_place_inbounds T p br.sz ∗ Φ x))

/-- Lift `cellGetAuthSpec` directly to `cellGetWpSpec` (`CellMagicSub`). -/
theorem cellGet_wp_lfn_wp_of_auth (H_T : HiTyRel T GF Eff₀ pc) [HiCopy H_T]
    (cellSem : SemTyInterp T GF pc) (br : CellSemBridge pc H_T.semInterp cellSem)
    (cellPt : PointeeInfo) {Eff : _root_.ITree.Effect.{0}} [CellE H_T.HiTy -< Eff]
    (MSpecs : MagicSpecs GF Eff) (hsub : ∀ γt, CellMagicSub H_T γt MSpecs) (TermPost : TerminationInfo → IProp GF)
    (func : Function) (Φ : H_T.HiTy → IProp GF) (p : MrPlace) (q : Qp) (a : _root_.Aeneas.ITree.CellId) (γ_na : GName) (u : LLBCVal)
    (hauth : ∀ x, ⊢@{IProp GF} lfn_wp pc TermPost func (cellGetAuthSpec H_T cellSem br cellPt p q a γ_na u x)) :
    ⊢@{IProp GF} lfn_wp pc TermPost func (cellGetWpSpec H_T cellSem br cellPt MSpecs TermPost Φ p q a γ_na u) := by
  unfold lfn_wp live_fn_wp
  iintro %γt %F_all %tid %callers %caller_fr %nb %ub %caller_ret_ptr %st %up %callee_fr %ret_ptr %arg_ptrs %args %callee_ret_ty %hp
  dsimp only [cellGetWpSpec, mkUnsyncLFnSpec]; iintro ⟨⟨⟨%hargs, Hshr, #Hinb, Hwp⟩, HpoolU⟩, Hpool⟩ Hret Hargs Hdst Hcont
  iapply threadWP_fupd; imod (wpWith_cell_get_itree_unpack H_T γt (hsub γt) a Φ) $$ Hwp with ⟨%x, Ha, Hk⟩; imodintro
  have hax := hauth x; unfold lfn_wp live_fn_wp at hax
  iapply hax $$ %γt %F_all %tid %callers %caller_fr %nb %ub %caller_ret_ptr %st %up %callee_fr %ret_ptr %arg_ptrs %args %callee_ret_ty [] [Hshr Ha HpoolU Hpool] Hret Hargs Hdst [Hcont Hk]
  · ipureintro; exact hp
  · dsimp only [cellGetAuthSpec, mkUnsyncLFnSpec]; isplitr [Hpool]; { isplitr [HpoolU]; { isplitr; { ipureintro; exact hargs }; iframe Hshr Hinb Ha }; iexact HpoolU }; iexact Hpool
  · iintro %rv %cth %hjmp Hpost Hpts; iunfold cellGetAuthSpec at Hpost; iunfold mkUnsyncLFnSpec at Hpost
    icases Hpost with ⟨⟨⟨Hhi, Hshr', _, Ha'⟩, HpoolU'⟩, Hpool'⟩
    iapply threadWP_fupd; imod Hk $$ Ha' with HΦ; imodintro
    iapply Hcont $$ [] [Hhi Hshr' HΦ HpoolU' Hpool'] Hpts
    · ipureintro; exact hjmp
    · isplitr [Hpool']; { isplitr [HpoolU']; { iexists x; iframe Hhi Hshr' Hinb HΦ }; iexact HpoolU' }; iexact Hpool'

/-- Shared helper for `Assign (.Local dst) (.Load (.Deref (.Load (.Local ptrLoc)) T_ty))`. -/
private theorem cell_wp_assign_load_deref_raw_cell (hwide : Target.WidePtrWf T) (H_T : HiTyRel T GF Eff₀ pc) [HiCopy H_T]
    (cellSem : SemTyInterp T GF pc) (br : CellSemBridge pc H_T.semInterp cellSem)
    (TermPost : TerminationInfo → IProp GF) (tid : ThreadId) (exits : BbName → Thread (BasicMem T) → IProp GF)
    (callers : SpecList (StackFrame (BasicMem T))) (fr : StackFrame (BasicMem T)) (up : SpecList (ThinPointer (BasicProvenance Unit))) (blk : BasicBlock)
    (dst ptrLoc : LocalName) (dst_ptr raw_ptr : ThinPointer (BasicProvenance Unit))
    (γt : LLBCThreadId) (q : Qp) (p : MrPlace) (a : _root_.Aeneas.ITree.CellId) (γ_na : GName) (u : LLBCVal) (x : H_T.HiTy) {F_all : CoPset}
    (hunsync : ↑unsyncN ⊆ F_all) (hp_al : p.aligned = true) (hp_meta : p.ptr.metadata = none) (hp_align : br.al.isAligned p.ptr.thin_pointer.addr = true)
    (hblk : fr.func.blocks.get fr.next_block = some blk) (hne : (fr.next_stmt == blk.statements.len) = false)
    (hstmt : blk.statements.indexAtM fr.next_stmt = .ret (.Assign (.Local dst) (.Load (.Deref (.Load (.Local ptrLoc)) H_T.semInterp.resolvedTy.ty))))
    (hfdst : fr.func.locals.get dst = some H_T.semInterp.resolvedTy.ty) (hdst : fr.locals.get dst = some dst_ptr)
    (hfptr : fr.func.locals.get ptrLoc = some (.Ptr (.Raw .None))) (hptr : fr.locals.get ptrLoc = some raw_ptr)
    (hwf_raw : (Ty.Ptr (.Raw .None)).Wf T pc.env.prog) :
    let T_ty := H_T.semInterp.resolvedTy.ty;
    let D := iprop((cellHiTyRelWithSem H_T cellSem br).shrHiPlace γt q p a γ_na u ∗ cellLogicalAuth H_T γt a x ∗ NaPool γt F_all ∗ live_place_inbounds T p br.sz);
    ▷ (live_place_pts_uninit T pc.env { ptr := dst_ptr.widen none, aligned := true } (.own 1) T_ty ∗
      live_place_pts T pc.env { ptr := raw_ptr.widen none, aligned := true } (.own 1) (.Ptr p.ptr) (.Ptr (.Raw .None)) ∗ D ∗
      (∀ rv : MrValue, val_valid T pc.env rv T_ty -∗ H_T.hiOwnVal γt x rv -∗
        live_place_pts T pc.env { ptr := dst_ptr.widen none, aligned := true } (.own 1) rv T_ty -∗
        live_place_pts T pc.env { ptr := raw_ptr.widen none, aligned := true } (.own 1) (.Ptr p.ptr) (.Ptr (.Raw .None)) -∗ D -∗
        cfg_region_wp pc.env TermPost tid exits { stack := callers ++ [{ fr with next_stmt := fr.next_stmt + 1 }], state := .Enabled, unwind_payloads := up })) ⊢
      cfg_region_wp pc.env TermPost tid exits { stack := callers ++ [fr], state := .Enabled, unwind_payloads := up } := by
  intro T_ty D
  have hwf_in : T_ty.Wf T pc.env.prog := H_T.semInterp.tyWf.ty_wf
  have hret_in : T_ty.layout T = .ret (.Sized br.sz br.al) := Ty.layout_eq_ret_of_layout? T T_ty (.Sized br.sz br.al) (br.hInnerLay ▸ H_T.semInterp.tyWf.layout_eq)
  have hno_raw : (Ty.Ptr (.Raw .None)).hasNoSafePtrs = true := by simp [Ty.hasNoSafePtrs, PtrType.safePointee]
  refine live_wp_assign_place_uninit pc.env TermPost tid exits callers fr up blk (.Local dst) (.Load (.Deref (.Load (.Local ptrLoc)) T_ty)) _ hblk hne hstmt ?_
  have h_deref : live_place_pts T pc.env { ptr := raw_ptr.widen none, aligned := true } (.own 1) (.Ptr p.ptr) (.Ptr (.Raw .None)) ⊢@{IProp GF}
      WPi (embedLangStep tid (({ stack := callers ++ [fr], state := .Enabled, unwind_payloads := up } : Thread (BasicMem T)).evalPlaceLang pc.env (.Deref (.Load (.Local ptrLoc)) T_ty)).run) @> langH T (threadWP pc.env TermPost) NoErrPost; ⊤
        {{ fun ((p', ty'), th1) => iprop(⌜p' = p ∧ ty' = T_ty ∧ th1 = { stack := callers ++ [fr], state := .Enabled, unwind_payloads := up }⌝ ∗
          live_place_pts T pc.env { ptr := raw_ptr.widen none, aligned := true } (.own 1) (.Ptr p.ptr) (.Ptr (.Raw .None))) }} := by
    apply (iwp_evalPlace_deref_raw (threadWP pc.env TermPost) NoErrPost tid (Ms := ⊤) { stack := callers ++ [fr], state := .Enabled, unwind_payloads := up } pc.env (.Load (.Local ptrLoc)) T_ty)
    iintro Hptr
    ihave Hld := iwp_evalValue_load_local_noSafePtrs_live (threadWP pc.env TermPost) NoErrPost tid { stack := callers ++ [fr], state := .Enabled, unwind_payloads := up } pc.env fr ptrLoc (.Ptr (.Raw .None)) raw_ptr (.own 1) (.Ptr p.ptr) (Thread.curFrame_append_singleton ..) hfptr hptr hwf_raw hno_raw $$ Hptr
    iapply wpi_wand $$ Hld; iintro %r2 ⟨%hr2, Hptr'⟩; subst hr2; dsimp only
    iexists p.ptr, (.Raw .None), (.Sized br.sz br.al), br.al; isplitr; { ipureintro; exact ⟨rfl, rfl, rfl, hret_in, by rw [hp_meta]; rfl⟩ }
    have hp_eq : ({ ptr := p.ptr, aligned := br.al.isAligned p.ptr.thin_pointer.addr } : MrPlace) = p := by rcases p with ⟨ptr, alg⟩; dsimp only at hp_al hp_align ⊢; rw [hp_al, hp_align]
    rw [hp_eq]; isplitr; { ipureintro; exact ⟨rfl, rfl, rfl⟩ }; iexact Hptr'
  iintro ⟨HunD, Hptr, ⟨Hshr, Ha, Hpool, #Hinb⟩, Hk⟩
  ihave Hpl := iwp_evalPlace_local (threadWP pc.env TermPost) NoErrPost tid (Ms := ⊤) { stack := callers ++ [fr], state := .Enabled, unwind_payloads := up } pc.env dst fr T_ty dst_ptr (Thread.curFrame_append_singleton ..) hfdst hdst $$ []; { itrivial }
  iapply wpi_wand $$ Hpl; iintro %res %hres; subst hres; dsimp only; unfold Thread.evalValueLang
  iapply (wpi_lang_noErr_bind (threadWP pc.env TermPost) NoErrPost tid ⊤ ⊤ ⊤); ihave Hp_deref := h_deref $$ Hptr; iapply wpi_wand $$ Hp_deref
  iintro %res2 ⟨%hres2, Hptr'⟩; rcases res2 with ⟨⟨p', ty'⟩, th1⟩; rcases hres2 with ⟨hp_eq', hty_eq', hth_eq'⟩; dsimp only at hp_eq' hty_eq' hth_eq'; subst p' ty' th1; dsimp only
  iapply (wpi_lang_noErr_bind (threadWP pc.env TermPost) NoErrPost tid ⊤ ⊤ ⊤)
  ihave Hpld := cell_get_placeLoad_wp_valid H_T cellSem br TermPost tid γt q p a γ_na u x hunsync $$ [Hshr Ha Hpool]; { iframe Hshr Ha Hpool }
  iapply wpi_wand $$ Hpld; iintro %rv ⟨#Hv_rv, #Hhi_rv, Hshr', Ha', Hpool'⟩; rw [embedLangStep_pure]; iapply wpi_pure
  isplitr; { ipureintro; exact ⟨rfl, hwide, hwf_in⟩ }; isplitl [HunD]; { iexact HunD }; isplitr; { iexact Hv_rv }
  iintro Hdst'; iexists callers, fr; isplitr; { ipureintro; exact ⟨rfl, rfl⟩ }; iapply Hk $$ %rv Hv_rv Hhi_rv Hdst' Hptr' [Hshr' Ha' Hpool']; dsimp only [D]; iframe Hshr' Ha' Hpool' Hinb

/-- Shared helper for `Assign (.Deref (.Load (.Local ptrLoc)) T_ty) (.Load (.Local valLoc))`. -/
private theorem cell_wp_assign_deref_raw_store_cell (hwide : Target.WidePtrWf T) (H_T : HiTyRel T GF Eff₀ pc) [HiCopy H_T]
    (cellSem : SemTyInterp T GF pc) (br : CellSemBridge pc H_T.semInterp cellSem)
    (TermPost : TerminationInfo → IProp GF) (tid : ThreadId) (exits : BbName → Thread (BasicMem T) → IProp GF)
    (callers : SpecList (StackFrame (BasicMem T))) (fr : StackFrame (BasicMem T)) (up : SpecList (ThinPointer (BasicProvenance Unit))) (blk : BasicBlock)
    (ptrLoc valLoc : LocalName) (raw_ptr val_ptr : ThinPointer (BasicProvenance Unit))
    (γt : LLBCThreadId) (q : Qp) (p : MrPlace) (a : _root_.Aeneas.ITree.CellId) (γ_na : GName) (u : LLBCVal) (x_old x_new : H_T.HiTy) (mv_new : MrValue) {F_all : CoPset}
    (hunsync : ↑unsyncN ⊆ F_all) (hp_al : p.aligned = true) (hp_meta : p.ptr.metadata = none) (hp_align : br.al.isAligned p.ptr.thin_pointer.addr = true)
    (hblk : fr.func.blocks.get fr.next_block = some blk) (hne : (fr.next_stmt == blk.statements.len) = false)
    (hstmt : blk.statements.indexAtM fr.next_stmt = .ret (.Assign (.Deref (.Load (.Local ptrLoc)) H_T.semInterp.resolvedTy.ty) (.Load (.Local valLoc))))
    (hfptr : fr.func.locals.get ptrLoc = some (.Ptr (.Raw .None))) (hptr : fr.locals.get ptrLoc = some raw_ptr)
    (hfval : fr.func.locals.get valLoc = some H_T.semInterp.resolvedTy.ty) (hval : fr.locals.get valLoc = some val_ptr)
    (hwf_raw : (Ty.Ptr (.Raw .None)).Wf T pc.env.prog) :
    let T_ty := H_T.semInterp.resolvedTy.ty;
    let D := fun x' => iprop((cellHiTyRelWithSem H_T cellSem br).shrHiPlace γt q p a γ_na u ∗ cellLogicalAuth H_T γt a x' ∗ NaPool γt F_all ∗ live_place_inbounds T p br.sz);
    ▷ (live_place_pts T pc.env { ptr := raw_ptr.widen none, aligned := true } (.own 1) (.Ptr p.ptr) (.Ptr (.Raw .None)) ∗
      live_place_pts T pc.env { ptr := val_ptr.widen none, aligned := true } (.own 1) mv_new T_ty ∗ H_T.hiOwnVal γt x_new mv_new ∗ D x_old ∗
      (live_place_pts T pc.env { ptr := raw_ptr.widen none, aligned := true } (.own 1) (.Ptr p.ptr) (.Ptr (.Raw .None)) -∗
        live_place_pts T pc.env { ptr := val_ptr.widen none, aligned := true } (.own 1) mv_new T_ty -∗ D x_new -∗
        cfg_region_wp pc.env TermPost tid exits { stack := callers ++ [{ fr with next_stmt := fr.next_stmt + 1 }], state := .Enabled, unwind_payloads := up })) ⊢
      cfg_region_wp pc.env TermPost tid exits { stack := callers ++ [fr], state := .Enabled, unwind_payloads := up } := by
  intro T_ty D
  have hwf_in : T_ty.Wf T pc.env.prog := H_T.semInterp.tyWf.ty_wf
  have hret_in : T_ty.layout T = .ret (.Sized br.sz br.al) := Ty.layout_eq_ret_of_layout? T T_ty (.Sized br.sz br.al) (br.hInnerLay ▸ H_T.semInterp.tyWf.layout_eq)
  have hno_raw : (Ty.Ptr (.Raw .None)).hasNoSafePtrs = true := by simp [Ty.hasNoSafePtrs, PtrType.safePointee]
  have hd_val : H_T.hiOwnVal γt x_new mv_new ⊢@{IProp GF} WPi (embedLangStep tid (pc.env.checkValueDerefLang mv_new T_ty).run) @> langH T (threadWP pc.env TermPost) NoErrPost; ⊤ {{ fun () => H_T.hiOwnVal γt x_new mv_new }} :=
    H_T.hiOwnVal_check_deref (threadWP pc.env TermPost) ⊤ tid γt x_new mv_new
  have h_deref : live_place_pts T pc.env { ptr := raw_ptr.widen none, aligned := true } (.own 1) (.Ptr p.ptr) (.Ptr (.Raw .None)) ⊢@{IProp GF}
      WPi (embedLangStep tid (({ stack := callers ++ [fr], state := .Enabled, unwind_payloads := up } : Thread (BasicMem T)).evalPlaceLang pc.env (.Deref (.Load (.Local ptrLoc)) T_ty)).run) @> langH T (threadWP pc.env TermPost) NoErrPost; ⊤
        {{ fun ((p', ty'), th1) => iprop(⌜p' = p ∧ ty' = T_ty ∧ th1 = { stack := callers ++ [fr], state := .Enabled, unwind_payloads := up }⌝ ∗
          live_place_pts T pc.env { ptr := raw_ptr.widen none, aligned := true } (.own 1) (.Ptr p.ptr) (.Ptr (.Raw .None))) }} := by
    apply (iwp_evalPlace_deref_raw (threadWP pc.env TermPost) NoErrPost tid (Ms := ⊤) { stack := callers ++ [fr], state := .Enabled, unwind_payloads := up } pc.env (.Load (.Local ptrLoc)) T_ty)
    iintro Hptr
    ihave Hld := iwp_evalValue_load_local_noSafePtrs_live (threadWP pc.env TermPost) NoErrPost tid { stack := callers ++ [fr], state := .Enabled, unwind_payloads := up } pc.env fr ptrLoc (.Ptr (.Raw .None)) raw_ptr (.own 1) (.Ptr p.ptr) (Thread.curFrame_append_singleton ..) hfptr hptr hwf_raw hno_raw $$ Hptr
    iapply wpi_wand $$ Hld; iintro %r2 ⟨%hr2, Hptr'⟩; subst hr2; dsimp only
    iexists p.ptr, (.Raw .None), (.Sized br.sz br.al), br.al; isplitr; { ipureintro; exact ⟨rfl, rfl, rfl, hret_in, by rw [hp_meta]; rfl⟩ }
    have hp_eq : ({ ptr := p.ptr, aligned := br.al.isAligned p.ptr.thin_pointer.addr } : MrPlace) = p := by rcases p with ⟨ptr, alg⟩; dsimp only at hp_al hp_align ⊢; rw [hp_al, hp_align]
    rw [hp_eq]; isplitr; { ipureintro; exact ⟨rfl, rfl, rfl⟩ }; iexact Hptr'
  refine cfg_region_wp_stmt pc.env TermPost tid exits callers fr up blk (.Assign (.Deref (.Load (.Local ptrLoc)) T_ty) (.Load (.Local valLoc))) hblk hne hstmt _ ?_
  iintro ⟨Hptr, Hval_pts, #Hhi_new, ⟨Hshr, Ha, Hpool, #Hinb⟩, Hcont⟩; unfold Thread.evalStatementLang; dsimp only
  iapply (wpi_lang_noErr_bind (threadWP pc.env TermPost) NoErrPost tid ⊤ ⊤ ⊤); ihave Hp_deref := h_deref $$ Hptr; iapply wpi_wand $$ Hp_deref
  iintro %res1 ⟨%hres1, Hptr'⟩; rcases res1 with ⟨⟨p', ty'⟩, th1⟩; rcases hres1 with ⟨hp_eq', hty_eq', hth_eq'⟩; dsimp only at hp_eq' hty_eq' hth_eq'; subst p' ty' th1; dsimp only
  iapply (wpi_lang_noErr_bind (threadWP pc.env TermPost) NoErrPost tid ⊤ ⊤ ⊤)
  ihave Hlv := iwp_evalValue_load_local_live (threadWP pc.env TermPost) NoErrPost tid { stack := callers ++ [fr], state := .Enabled, unwind_payloads := up } pc.env fr valLoc T_ty val_ptr (.own 1) mv_new (H_T.hiOwnVal γt x_new mv_new) (Thread.curFrame_append_singleton ..) hfval hval hwf_in hd_val $$ [Hval_pts]; { iframe Hval_pts Hhi_new }
  iapply wpi_wand $$ Hlv; iintro %res2 ⟨%hr2, Hval_pts', _⟩; subst hr2; dsimp only
  icases live_place_pts_extract_val_valid pc.env { ptr := val_ptr.widen none, aligned := true } (.own 1) mv_new T_ty $$ Hval_pts' with ⟨Hval_pts', #Hv_new⟩
  iapply (wpi_lang_noErr_bind (threadWP pc.env TermPost) NoErrPost tid ⊤ ⊤ ⊤)
  ihave Hst := cell_set_placeStore_wp_withSem hwide (threadWP pc.env TermPost) NoErrPost tid H_T cellSem br γt q p a γ_na u x_old x_new mv_new hunsync $$ [Hshr Ha Hpool]; { iframe Hv_new Hhi_new Hshr Ha Hpool }
  iapply wpi_wand $$ Hst; iintro %u' ⟨Hshr', Ha', Hpool'⟩; cases u'; rw [embedLangStep_pure]; iapply wpi_pure
  iexists callers, fr; isplitr; { ipureintro; exact ⟨rfl, rfl⟩ }; iapply Hcont $$ Hptr' Hval_pts' [Hshr' Ha' Hpool']; dsimp only [D]; iframe Hshr' Ha' Hpool' Hinb

/-- Parametric MiniRust CFG `lfn_wp` proof for `core::cell::Cell<T>::get(&self) -> T`. -/
theorem cellGet_auth_lfn_wp (hwide : Target.WidePtrWf T) (H_T : HiTyRel T GF Eff₀ pc) [HiCopy H_T]
    (cellSem : SemTyInterp T GF pc) (br : CellSemBridge pc H_T.semInterp cellSem)
    (cellPt ucPt : PointeeInfo) (hCellPt : cellPt.layout = .Sized br.sz br.al) (hUcPt : ucPt.layout = .Sized br.sz br.al) (hUcInh : ucPt.inhabited = true)
    (TermPost : TerminationInfo → IProp GF) (func ucGetFn : Function) (ucGetName : FnName)
    (ret a0 t_raw t_uc uc0 : LocalName) (b0 b1 b_ret : BbName) (bu : Option BbName) (b1_stmts : List Statement)
    (retagRet : Bool) (p : MrPlace) (q : Qp) (a : _root_.Aeneas.ITree.CellId) (γ_na : GName) (u : LLBCVal) (x : H_T.HiTy)
    (hp_pos : 0 < p.ptr.thin_pointer.addr) (hp_align : br.al.isAligned p.ptr.thin_pointer.addr = true)
    (hp_inb : SpecInt.inBounds p.ptr.thin_pointer.addr .Unsigned (Target.ptrSize T) = true) (hsz_inb : SpecInt.inBounds br.sz.bytes .Signed (Target.ptrSize T) = true)
    (hwf : func.Wf T pc.env.prog) (hargs : func.args = [a0]) (hret : func.ret = ret) (hstart : func.start = b0)
    (hdist : t_raw ≠ ret ∧ t_raw ≠ a0 ∧ t_uc ≠ ret ∧ t_uc ≠ a0 ∧ t_raw ≠ t_uc)
    (hfret : func.locals.get ret = some H_T.semInterp.resolvedTy.ty) (hfa0 : func.locals.get a0 = some (.Ptr (.Ref .Immutable cellPt)))
    (hfraw : func.locals.get t_raw = some (.Ptr (.Raw .None))) (hfuc : func.locals.get t_uc = some (.Ptr (.Ref .Immutable ucPt)))
    (hbb0 : func.blocks.get b0 = some ⟨[.Validate (.Local a0) true, .StorageLive t_raw, .StorageLive t_uc,
      .Assign (.Local t_uc) (.AddrOf (.Field (.Deref (.Load (.Local a0)) cellSem.resolvedTy.ty) 0) (.Ref .Immutable ucPt))],
      .Call (.Constant (.FnPointer ucGetName) (.Ptr .FnPtr)) func.calling_convention [.InPlace (.Local t_uc)] (.Local t_raw) (some b1) bu, .Regular⟩)
    (hbb1 : func.blocks.get b1 = some ⟨b1_stmts, .Goto b_ret, .Regular⟩) (hb1 : b1_stmts = [] ∨ b1_stmts = [.Validate (.Local t_raw) false])
    (hbbret : func.blocks.get b_ret = some ⟨[.StorageDead t_uc,
      .Assign (.Local ret) (.Load (.Deref (.Load (.Local t_raw)) H_T.semInterp.resolvedTy.ty))] ++
      (if retagRet then [.Validate (.Local ret) false] else []) ++ [.StorageDead t_raw], .Return, .Regular⟩)
    (ucGetPtr : ThinPointer (BasicProvenance Unit)) (hUgPtr : pc.env.fn_ptrs.get ucGetName = some ucGetPtr)
    (hUgFrom : (pc.env.fnFromPtr (.Ptr (ucGetPtr.widen none))).run = .ret (.ok ucGetFn))
    (hUgWf : Function.Wf T ucGetFn pc.env.prog) (hUgLoc : ucGetFn.localsValidSize T = true) (hUgConv : func.calling_convention = ucGetFn.calling_convention)
    (hUgRet : ucGetFn.locals.get ucGetFn.ret = some (.Ptr (.Raw .None))) (hUgArgs : ucGetFn.args = [uc0]) (hUgA0 : ucGetFn.locals.get uc0 = some (.Ptr (.Ref .Immutable ucPt)))
    (hUgSpec : ∀ γt F_all, ↑unsyncN ⊆ F_all → ⊢@{IProp GF} live_fn_spec pc.env TermPost ucGetFn
      (fun args => iprop(⌜args = [(.Ptr p.ptr, .Ptr (.Ref .Immutable ucPt))]⌝ ∗ (cellHiTyRelWithSem H_T cellSem br).shrHiPlace γt q p a γ_na u ∗ cellLogicalAuth H_T γt a x ∗ NaPool γt F_all ∗ live_place_inbounds T p br.sz))
      (fun rv => iprop(⌜rv = .Ptr p.ptr⌝ ∗ (cellHiTyRelWithSem H_T cellSem br).shrHiPlace γt q p a γ_na u ∗ cellLogicalAuth H_T γt a x ∗ NaPool γt F_all ∗ live_place_inbounds T p br.sz))) :
    ⊢@{IProp GF} lfn_wp pc TermPost func (cellGetAuthSpec H_T cellSem br cellPt p q a γ_na u x) := by
  refine lfn_wp_of_pool_sub pc TermPost func _ _ ?_; intro γt F_all hunsync
  have hlay_in : H_T.semInterp.resolvedTy.ty.layout? T = some (.Sized br.sz br.al) := br.hInnerLay ▸ H_T.semInterp.tyWf.layout_eq
  have hwf_in := H_T.semInterp.tyWf.ty_wf
  have hmk_cell : (PtrType.Ref .Immutable cellPt).metaKind = .None := by simp [PtrType.metaKind, LayoutStrategy.metaKind, hCellPt]
  have hmk_uc : (PtrType.Ref .Immutable ucPt).metaKind = .None := by simp [PtrType.metaKind, LayoutStrategy.metaKind, hUcPt]
  have hlay_ref_cell : (Ty.Ptr (.Ref .Immutable cellPt)).layout? T = some (.Sized (Target.ptrSize T) (Target.ptrAlign T)) := by unfold Ty.layout?; simp [hmk_cell]
  have hlay_ref_uc : (Ty.Ptr (.Ref .Immutable ucPt)).layout? T = some (.Sized (Target.ptrSize T) (Target.ptrAlign T)) := by unfold Ty.layout?; simp [hmk_uc]
  have hlay_raw : (Ty.Ptr (.Raw .None)).layout? T = some (.Sized (Target.ptrSize T) (Target.ptrAlign T)) := rfl
  have hwf_raw := (Function.wf_locals_get hwf hfraw).1
  have hwf_ref_cell := (Function.wf_locals_get hwf hfa0).1
  have hvs := cell_shrHiPlace_ptr_inbounds_vs H_T cellSem br γt q p a γ_na u x hunsync
  unfold live_fn_spec live_fn_wp; imodintro
  iintro %tid %callers %caller_fr %nb %ub %caller_ret_ptr %st %up %callee_fr %ret_ptr %arg_ptrs %args %callee_ret_ty %hp
  dsimp only [cellGetAuthSpec, mkUnsyncLFnSpec]; iintro ⟨⟨%⟨ha_eq, hp_al, hp_meta⟩, Hshr, #Hinb, Ha⟩, Hpool⟩ Hret_fr Hargs_fr HdstU Hcont; subst ha_eq
  rcases hp with ⟨rfl, hret_ty, rfl, hspa, hnb_start, hns0, hex, hperm, hlen1, hlen2, hsorted⟩
  rw [hret, hfret] at hret_ty; cases hret_ty; rcases arg_ptrs with _ | ⟨p0, _ | _⟩
  · simp at hlen2
  · icases live_frame_ret_pts_unpack pc.env callee_fr ret_ptr H_T.semInterp.resolvedTy.ty br.sz br.al hlay_in $$ Hret_fr with ⟨%id_ret, %⟨_, hprov_ret, _, _, _⟩, Htok_ret, Hun_ret⟩
    icases live_frame_args_pts_cons pc.env callee_fr callee_fr.func.args a0 [] hargs p0 [] (.Ptr p.ptr, .Ptr (.Ref .Immutable cellPt)) [] $$ Hargs_fr with ⟨Harg0, _⟩
    icases live_frame_arg_pts_unpack pc.env callee_fr a0 p0 (.Ptr p.ptr) (.Ptr (.Ref .Immutable cellPt)) (.Ptr (.Ref .Immutable cellPt)) (Target.ptrSize T) (Target.ptrAlign T) hfa0 hlay_ref_cell $$ Harg0 with ⟨%id0, %⟨_, _, hprov0, _, _, _⟩, Htok0, Hp0⟩
    rw [show callers ++ [caller_fr, callee_fr] = (callers ++ [caller_fr]) ++ [callee_fr] by simp [List.append_assoc]]
    iapply (cfg_region_wp_adequacy pc.env TermPost tid (fun _ _ => iprop(False)) { stack := (callers ++ [caller_fr]) ++ [callee_fr], state := .Enabled, unwind_payloads := up })
    isplitr []
    · let fr0 : StackFrame (BasicMem T) := ⟨callee_fr.func, callee_fr.locals, .BackToCaller (some nb) ub caller_ret_ptr, b0, 0, ()⟩
      have hnb_b0 : callee_fr.next_block = b0 := hnb_start.trans hstart
      have hfr0_eq : callee_fr = fr0 := by cases callee_fr; dsimp only [fr0] at hspa hnb_b0 hns0 hex ⊢; subst hspa hnb_b0 hns0 hex; rfl
      rw [hfr0_eq]
      have hperm0 : fr0.locals.entries.Perm [(ret, ret_ptr), (a0, p0)] := by dsimp only [fr0]; rw [hret, hargs] at hperm; exact hperm
      have hget0_a0 : fr0.locals.get a0 = some p0 := specMap_get_of_perm_sorted hsorted hperm0 (by simp)
      let D := iprop((cellHiTyRelWithSem H_T cellSem br).shrHiPlace γt q p a γ_na u ∗ cellLogicalAuth H_T γt a x ∗ NaPool γt F_all ∗ live_place_inbounds T p br.sz)
      have hd_cell : D ⊢ WPi (embedLangStep tid (pc.env.checkValueDerefLang (.Ptr p.ptr) (.Ptr (.Ref .Immutable cellPt))).run) @> langH T (threadWP pc.env TermPost) NoErrPost; ⊤ {{ fun () => D }} :=
        iwp_checkValueDerefLang_ptr_inbounds_vs (threadWP pc.env TermPost) NoErrPost tid pc.env p.ptr (.Ref .Immutable cellPt) cellPt br.sz D D rfl (by rw [hCellPt, hp_meta]; rfl) hvs
      iapply (live_wp_validate_local_ptr hwide pc.env TermPost tid (fun _ _ => iprop(False)) (callers ++ [caller_fr]) fr0 up _ a0 true (.Ptr (.Ref .Immutable cellPt)) p0 (.Ptr p.ptr) D hbb0 rfl rfl hfa0 hget0_a0 hwf_ref_cell hd_cell)
      inext; isplitl [Hp0]; { iexact Hp0 }; isplitl [Hshr Ha Hpool]; { dsimp only [D]; iframe Hshr Ha Hpool Hinb }; iintro Hp0 ⟨Hshr, Ha, Hpool, _⟩
      rw [show fr0.next_stmt + 1 = ([Statement.Validate (.Local a0) true] : List Statement).length from rfl]
      iapply (cell_wp_uc_get_preamble hwide H_T cellSem br cellPt ucPt hCellPt hUcPt hUcInh TermPost tid callee_fr.func ucGetFn ucGetName [.Validate (.Local a0) true] a0 t_raw t_uc uc0 b0 b1 b_ret bu b1_stmts
        γt q p a γ_na u x hunsync hp_al hp_meta hp_pos hp_align hp_inb hsz_inb hwf hfa0 hfraw hfuc [(ret, ret_ptr), (a0, p0)] ⟨hdist.2.2.2.2, by simp [hdist.1, hdist.2.1], by simp [hdist.2.2.1, hdist.2.2.2.1]⟩
        hbb0 hbb1 hb1 ucGetPtr hUgPtr hUgFrom hUgWf hUgLoc hUgConv hUgRet hUgArgs hUgA0 (hUgSpec γt F_all hunsync) (fun _ _ => iprop(False)) (callers ++ [caller_fr]) { fr0 with next_stmt := ([Statement.Validate (.Local a0) true] : List Statement).length } up p0 rfl rfl rfl hsorted hperm0 (by simp))
      isplitl [Hp0]; { iexact Hp0 }; isplitl [Hshr Ha Hpool]; { iframe Hshr Ha Hpool Hinb }
      iintro %pt_raw %pt_uc %id_raw %id_uc %locs2 %⟨hpr_raw, hpr_uc, hsorted2, hperm2⟩ Htok_raw Htok_uc Hpt_raw Hun_uc Hp0 ⟨Hshr, Ha, Hpool, _⟩
      let frB := ({ { fr0 with next_stmt := 1 } with locals := locs2, next_block := b_ret, next_stmt := 0 } : StackFrame (BasicMem T))
      have hget2_uc : locs2.get t_uc = some pt_uc := specMap_get_of_perm_sorted hsorted2 hperm2 (by simp)
      obtain ⟨locs3, hrem_uc_eq, hsorted3, _, _⟩ := specMap_remove_of_sorted_get_some locs2 t_uc pt_uc hsorted2 hget2_uc
      have hperm3 : locs3.entries.Perm ((t_raw, pt_raw) :: [(ret, ret_ptr), (a0, p0)]) := by
        have hrem_rw : (locs2.remove t_uc).2 = locs3 := by rw [hrem_uc_eq]
        have hperm_rem := (specMap_perm_remove_of_sorted_get_some locs2 t_uc pt_uc hsorted2 hget2_uc).symm.trans hperm2
        rw [hrem_rw] at hperm_rem; exact hperm_rem.cons_inv
      iapply (live_wp_storageDead_uninit pc.env TermPost tid (fun _ _ => iprop(False)) (callers ++ [caller_fr]) frB up _ t_uc (.Ptr (.Ref .Immutable ucPt)) (Target.ptrSize T) (Target.ptrAlign T) pt_uc locs3 id_uc hbbret rfl rfl hfuc hlay_ref_uc hrem_uc_eq hpr_uc)
      inext; isplitl [Htok_uc]; { iexact Htok_uc }; isplitl [Hun_uc]; { iexact Hun_uc }; rw [show frB.next_stmt + 1 = 1 from rfl]
      let frC := ({ frB with locals := locs3, next_stmt := 1 } : StackFrame (BasicMem T))
      have hget3_ret : locs3.get ret = some ret_ptr := specMap_get_of_perm_sorted hsorted3 hperm3 (by simp)
      have hget3_raw : locs3.get t_raw = some pt_raw := specMap_get_of_perm_sorted hsorted3 hperm3 (by simp)
      iapply (cell_wp_assign_load_deref_raw_cell hwide H_T cellSem br TermPost tid (fun _ _ => iprop(False)) (callers ++ [caller_fr]) frC up _ ret t_raw ret_ptr pt_raw γt q p a γ_na u x hunsync hp_al hp_meta hp_align hbbret rfl rfl hfret hget3_ret hfraw hget3_raw hwf_raw)
      inext; isplitl [Hun_ret]; { iexact Hun_ret }; isplitl [Hpt_raw]; { iexact Hpt_raw }; isplitl [Hshr Ha Hpool]; { iframe Hshr Ha Hpool Hinb }
      iintro %rv #Hv_rv #Hhi_rv Hpret Hpt_raw ⟨Hshr, Ha, Hpool, _⟩; rw [show frC.next_stmt + 1 = 2 from rfl]
      have hd_rv : H_T.hiOwnVal γt x rv ⊢@{IProp GF} WPi (embedLangStep tid (pc.env.checkValueDerefLang rv H_T.semInterp.resolvedTy.ty).run) @> langH T (threadWP pc.env TermPost) NoErrPost; ⊤ {{ fun () => H_T.hiOwnVal γt x rv }} :=
        H_T.hiOwnVal_check_deref (threadWP pc.env TermPost) ⊤ tid γt x rv
      let preRet : SpecList Statement := [.StorageDead t_uc, .Assign (.Local ret) (.Load (.Deref (.Load (.Local t_raw)) H_T.semInterp.resolvedTy.ty))]
      iapply (cell_opt_validate_local_ptr hwide pc.env TermPost tid (fun _ _ => iprop(False)) (callers ++ [caller_fr]) { frC with next_stmt := 2 } up retagRet preRet [.StorageDead t_raw] .Return .Regular
        ret H_T.semInterp.resolvedTy.ty ret_ptr rv (H_T.hiOwnVal γt x rv) (by dsimp only [frC, frB, fr0, preRet]; simpa [List.append_assoc] using hbbret) rfl hfret hget3_ret hwf_in hd_rv)
      isplitl [Hpret]; { iexact Hpret }; isplitr; { iexact Hhi_rv }; iintro Hpret' _
      obtain ⟨locs4, hrem_raw_eq, hsorted4, _, _⟩ := specMap_remove_of_sorted_get_some locs3 t_raw pt_raw hsorted3 hget3_raw
      have hperm4 : locs4.entries.Perm [(ret, ret_ptr), (a0, p0)] := by
        have hrem_rw : (locs3.remove t_raw).2 = locs4 := by rw [hrem_raw_eq]
        have hperm_rem := (specMap_perm_remove_of_sorted_get_some locs3 t_raw pt_raw hsorted3 hget3_raw).symm.trans hperm3
        rw [hrem_rw] at hperm_rem; exact hperm_rem.cons_inv
      iapply (live_wp_storageDead pc.env TermPost tid (fun _ _ => iprop(False)) (callers ++ [caller_fr]) { frC with next_stmt := preRet.length + if retagRet then 1 else 0 } up
        _ t_raw (.Ptr (.Raw .None)) (Target.ptrSize T) (Target.ptrAlign T) pt_raw locs4 id_raw (.Ptr p.ptr) hbbret (by cases retagRet <;> simp [preRet, SpecList.len]) (by cases retagRet <;> rfl) hfraw hlay_raw hrem_raw_eq hpr_raw)
      inext; isplitl [Htok_raw]; { iexact Htok_raw }; isplitl [Hpt_raw]; { iexact Hpt_raw }
      let frEnd : StackFrame (BasicMem T) := { { frC with next_stmt := preRet.length + if retagRet then 1 else 0 } with locals := locs4, next_stmt := (preRet.length + if retagRet then 1 else 0) + 1 }
      have hperm_end : List.Perm frEnd.locals.entries ((callee_fr.func.ret, ret_ptr) :: [(a0, p0)]) := by dsimp only [frEnd, frC, frB, fr0]; rw [hret]; exact hperm4
      have hrl_end : frEnd.func.locals.get frEnd.func.ret = some H_T.semInterp.resolvedTy.ty := by dsimp only [frEnd, frC, frB, fr0]; rw [hret]; exact hfret
      have hloc_end : frEnd.locals.get frEnd.func.ret = some ret_ptr := specMap_get_of_perm_sorted hsorted4 hperm_end (by dsimp only [frEnd, frC, frB, fr0]; simp)
      dsimp only; rw [show ({ stack := callers ++ [caller_fr] ++ [frEnd], state := .Enabled, unwind_payloads := up } : Thread (BasicMem T)) = { stack := callers ++ [caller_fr, frEnd], state := .Enabled, unwind_payloads := up } by simp [List.append_assoc]]
      iapply (cell_wp_return_ptr_live hwide pc.env TermPost tid (fun _ _ => iprop(False)) caller_fr frEnd callers up _ nb ub caller_ret_ptr ret_ptr H_T.semInterp.resolvedTy.ty rv id_ret br.sz br.al [(a0, p0)] (H_T.hiOwnVal γt x rv)
        hbbret (by cases retagRet <;> simp [frEnd, preRet, SpecList.len]) rfl rfl hrl_end hloc_end hperm_end hprov_ret hlay_in hwf_in hd_rv)
      isplitr; { iexact Hhi_rv }; isplitl [Htok_ret]; { iexact Htok_ret }; isplitl [Hpret']; { iexact Hpret' }
      isplitl [Htok0 Hp0]
      · dsimp only [listSep]; isplitl [Htok0 Hp0]; { iapply (live_local_slot_res_of_pts pc.env frEnd.func a0 p0 id0 (Target.ptrSize T) (Target.ptrAlign T) (.Ptr p.ptr) (.Ptr (.Ref .Immutable cellPt)) (by dsimp only [frEnd, frC, frB, fr0]; exact hfa0) hlay_ref_cell hprov0); iframe Htok0 Hp0 }; itrivial
      isplitl [HdstU]; { iexact HdstU }; iintro _ Hcaller_pts; iapply threadWP_to_cfg_region_wp
      iapply Hcont $$ [] [Hshr Ha Hpool] Hcaller_pts
      · ipureintro; exact Thread.jumpToBlock_append_singleton callers caller_fr .Enabled up nb
      · iframe Hhi_rv Hshr Hinb Ha Hpool
    · iintro %bb %th' _ Hfalse; iexfalso; iexact Hfalse
  · simp at hlen2

/-- `wpWith`-coupled `lfn_wp` for `core::cell::Cell<T>::get(&self) -> T`. -/
theorem cellGet_wp_lfn_wp (hwide : Target.WidePtrWf T) (H_T : HiTyRel T GF Eff₀ pc) [HiCopy H_T]
    (cellSem : SemTyInterp T GF pc) (br : CellSemBridge pc H_T.semInterp cellSem)
    (cellPt ucPt : PointeeInfo) (hCellPt : cellPt.layout = .Sized br.sz br.al) (hUcPt : ucPt.layout = .Sized br.sz br.al) (hUcInh : ucPt.inhabited = true)
    {Eff : _root_.ITree.Effect.{0}} [CellE H_T.HiTy -< Eff] (MSpecs : MagicSpecs GF Eff) (hsub : ∀ γt, CellMagicSub H_T γt MSpecs)
    (TermPost : TerminationInfo → IProp GF) (func ucGetFn : Function) (ucGetName : FnName)
    (ret a0 t_raw t_uc uc0 : LocalName) (b0 b1 b_ret : BbName) (bu : Option BbName) (b1_stmts : List Statement)
    (retagRet : Bool) (Φ : H_T.HiTy → IProp GF) (p : MrPlace) (q : Qp) (a : _root_.Aeneas.ITree.CellId) (γ_na : GName) (u : LLBCVal)
    (hp_pos : 0 < p.ptr.thin_pointer.addr) (hp_align : br.al.isAligned p.ptr.thin_pointer.addr = true)
    (hp_inb : SpecInt.inBounds p.ptr.thin_pointer.addr .Unsigned (Target.ptrSize T) = true) (hsz_inb : SpecInt.inBounds br.sz.bytes .Signed (Target.ptrSize T) = true)
    (hwf : func.Wf T pc.env.prog) (hargs : func.args = [a0]) (hret : func.ret = ret) (hstart : func.start = b0)
    (hdist : t_raw ≠ ret ∧ t_raw ≠ a0 ∧ t_uc ≠ ret ∧ t_uc ≠ a0 ∧ t_raw ≠ t_uc)
    (hfret : func.locals.get ret = some H_T.semInterp.resolvedTy.ty) (hfa0 : func.locals.get a0 = some (.Ptr (.Ref .Immutable cellPt)))
    (hfraw : func.locals.get t_raw = some (.Ptr (.Raw .None))) (hfuc : func.locals.get t_uc = some (.Ptr (.Ref .Immutable ucPt)))
    (hbb0 : func.blocks.get b0 = some ⟨[.Validate (.Local a0) true, .StorageLive t_raw, .StorageLive t_uc,
      .Assign (.Local t_uc) (.AddrOf (.Field (.Deref (.Load (.Local a0)) cellSem.resolvedTy.ty) 0) (.Ref .Immutable ucPt))],
      .Call (.Constant (.FnPointer ucGetName) (.Ptr .FnPtr)) func.calling_convention [.InPlace (.Local t_uc)] (.Local t_raw) (some b1) bu, .Regular⟩)
    (hbb1 : func.blocks.get b1 = some ⟨b1_stmts, .Goto b_ret, .Regular⟩) (hb1 : b1_stmts = [] ∨ b1_stmts = [.Validate (.Local t_raw) false])
    (hbbret : func.blocks.get b_ret = some ⟨[.StorageDead t_uc,
      .Assign (.Local ret) (.Load (.Deref (.Load (.Local t_raw)) H_T.semInterp.resolvedTy.ty))] ++
      (if retagRet then [.Validate (.Local ret) false] else []) ++ [.StorageDead t_raw], .Return, .Regular⟩)
    (ucGetPtr : ThinPointer (BasicProvenance Unit)) (hUgPtr : pc.env.fn_ptrs.get ucGetName = some ucGetPtr)
    (hUgFrom : (pc.env.fnFromPtr (.Ptr (ucGetPtr.widen none))).run = .ret (.ok ucGetFn))
    (hUgWf : Function.Wf T ucGetFn pc.env.prog) (hUgLoc : ucGetFn.localsValidSize T = true) (hUgConv : func.calling_convention = ucGetFn.calling_convention)
    (hUgRet : ucGetFn.locals.get ucGetFn.ret = some (.Ptr (.Raw .None))) (hUgArgs : ucGetFn.args = [uc0]) (hUgA0 : ucGetFn.locals.get uc0 = some (.Ptr (.Ref .Immutable ucPt)))
    (hUgSpec : ∀ γt F_all x, ↑unsyncN ⊆ F_all → ⊢@{IProp GF} live_fn_spec pc.env TermPost ucGetFn
      (fun args => iprop(⌜args = [(.Ptr p.ptr, .Ptr (.Ref .Immutable ucPt))]⌝ ∗ (cellHiTyRelWithSem H_T cellSem br).shrHiPlace γt q p a γ_na u ∗ cellLogicalAuth H_T γt a x ∗ NaPool γt F_all ∗ live_place_inbounds T p br.sz))
      (fun rv => iprop(⌜rv = .Ptr p.ptr⌝ ∗ (cellHiTyRelWithSem H_T cellSem br).shrHiPlace γt q p a γ_na u ∗ cellLogicalAuth H_T γt a x ∗ NaPool γt F_all ∗ live_place_inbounds T p br.sz))) :
    ⊢@{IProp GF} lfn_wp pc TermPost func (cellGetWpSpec H_T cellSem br cellPt MSpecs TermPost Φ p q a γ_na u) := by
  refine cellGet_wp_lfn_wp_of_auth H_T cellSem br cellPt MSpecs hsub TermPost func Φ p q a γ_na u (fun x => ?_)
  exact cellGet_auth_lfn_wp hwide H_T cellSem br cellPt ucPt hCellPt hUcPt hUcInh TermPost func ucGetFn ucGetName
    ret a0 t_raw t_uc uc0 b0 b1 b_ret bu b1_stmts retagRet p q a γ_na u x
    hp_pos hp_align hp_inb hsz_inb hwf hargs hret hstart hdist hfret hfa0 hfraw hfuc hbb0 hbb1 hb1 hbbret
    ucGetPtr hUgPtr hUgFrom hUgWf hUgLoc hUgConv hUgRet hUgArgs hUgA0 (fun γt F_all h => hUgSpec γt F_all x h)

/-- Shared `cfg_region_wp` entry + `Validate a0/a1` + `cell_wp_uc_get_preamble` + `StorageDead t_uc`
    for 2-arg `&Cell<T>` methods (`Cell::set`, `Cell::replace`). -/
private theorem cell_wp_2arg_entry_uc_get (hwide : Target.WidePtrWf T) (H_T : HiTyRel T GF Eff₀ pc) [HiCopy H_T]
    (cellSem : SemTyInterp T GF pc) (br : CellSemBridge pc H_T.semInterp cellSem)
    (cellPt ucPt : PointeeInfo) (hCellPt : cellPt.layout = .Sized br.sz br.al) (hUcPt : ucPt.layout = .Sized br.sz br.al) (hUcInh : ucPt.inhabited = true)
    (TermPost : TerminationInfo → IProp GF) (func ucGetFn : Function) (ucGetName : FnName)
    (ret a0 a1 t_raw t_uc uc0 : LocalName) (b0 b1 b_ret : BbName) (bu : Option BbName) (b1_stmts : List Statement)
    (retTy : Ty) (retSz : Size) (retAl : Align) (hlay_ret : retTy.layout? T = some (.Sized retSz retAl))
    (b_ret_stmts : List Statement)
    (hbb_ret : func.blocks.get b_ret = some ⟨.StorageDead t_uc :: b_ret_stmts, .Return, .Regular⟩)
    (γt : LLBCThreadId) (F_all : CoPset) (hunsync : ↑unsyncN ⊆ F_all)
    (p : MrPlace) (q : Qp) (a : _root_.Aeneas.ITree.CellId) (γ_na : GName) (u : LLBCVal) (x_cur x_new : H_T.HiTy) (mv_new : MrValue)
    (hp_pos : 0 < p.ptr.thin_pointer.addr) (hp_align : br.al.isAligned p.ptr.thin_pointer.addr = true)
    (hp_inb : SpecInt.inBounds p.ptr.thin_pointer.addr .Unsigned (Target.ptrSize T) = true) (hsz_inb : SpecInt.inBounds br.sz.bytes .Signed (Target.ptrSize T) = true)
    (hwf : func.Wf T pc.env.prog) (hargs : func.args = [a0, a1]) (hret : func.ret = ret) (hstart : func.start = b0)
    (hdist : t_raw ≠ ret ∧ t_raw ≠ a0 ∧ t_raw ≠ a1 ∧ t_uc ≠ ret ∧ t_uc ≠ a0 ∧ t_uc ≠ a1 ∧ t_raw ≠ t_uc)
    (hfret : func.locals.get ret = some retTy) (hfa0 : func.locals.get a0 = some (.Ptr (.Ref .Immutable cellPt)))
    (hfa1 : func.locals.get a1 = some H_T.semInterp.resolvedTy.ty) (hfraw : func.locals.get t_raw = some (.Ptr (.Raw .None))) (hfuc : func.locals.get t_uc = some (.Ptr (.Ref .Immutable ucPt)))
    (hbb0 : func.blocks.get b0 = some ⟨[.Validate (.Local a0) true, .Validate (.Local a1) true, .StorageLive t_raw, .StorageLive t_uc,
      .Assign (.Local t_uc) (.AddrOf (.Field (.Deref (.Load (.Local a0)) cellSem.resolvedTy.ty) 0) (.Ref .Immutable ucPt))],
      .Call (.Constant (.FnPointer ucGetName) (.Ptr .FnPtr)) func.calling_convention [.InPlace (.Local t_uc)] (.Local t_raw) (some b1) bu, .Regular⟩)
    (hbb1 : func.blocks.get b1 = some ⟨b1_stmts, .Goto b_ret, .Regular⟩) (hb1 : b1_stmts = [] ∨ b1_stmts = [.Validate (.Local t_raw) false])
    (ucGetPtr : ThinPointer (BasicProvenance Unit)) (hUgPtr : pc.env.fn_ptrs.get ucGetName = some ucGetPtr)
    (hUgFrom : (pc.env.fnFromPtr (.Ptr (ucGetPtr.widen none))).run = .ret (.ok ucGetFn))
    (hUgWf : Function.Wf T ucGetFn pc.env.prog) (hUgLoc : ucGetFn.localsValidSize T = true) (hUgConv : func.calling_convention = ucGetFn.calling_convention)
    (hUgRet : ucGetFn.locals.get ucGetFn.ret = some (.Ptr (.Raw .None))) (hUgArgs : ucGetFn.args = [uc0]) (hUgA0 : ucGetFn.locals.get uc0 = some (.Ptr (.Ref .Immutable ucPt)))
    (hUgSpec : ⊢@{IProp GF} live_fn_spec pc.env TermPost ucGetFn
      (fun args => iprop(⌜args = [(.Ptr p.ptr, .Ptr (.Ref .Immutable ucPt))]⌝ ∗ (cellHiTyRelWithSem H_T cellSem br).shrHiPlace γt q p a γ_na u ∗ cellLogicalAuth H_T γt a x_cur ∗ NaPool γt F_all ∗ live_place_inbounds T p br.sz))
      (fun rv => iprop(⌜rv = .Ptr p.ptr⌝ ∗ (cellHiTyRelWithSem H_T cellSem br).shrHiPlace γt q p a γ_na u ∗ cellLogicalAuth H_T γt a x_cur ∗ NaPool γt F_all ∗ live_place_inbounds T p br.sz)))
    (Extra : IProp GF) (EndPost : MrValue → IProp GF) :
    (∀ (tid : ThreadId) (callers : SpecList (StackFrame (BasicMem T))) (caller_fr : StackFrame (BasicMem T))
      (nb : BbName) (ub : Option BbName) (caller_ret_ptr ret_ptr p0 p1 pt_raw : ThinPointer (BasicProvenance Unit))
      (id_ret id0 id1 id_raw : AllocId) (up : SpecList (ThinPointer (BasicProvenance Unit)))
      (locs3 : SpecMap LocalName (ThinPointer (BasicProvenance Unit))),
      p.aligned = true → p.ptr.metadata = none → pt_raw.provenance = some (id_raw, ()) → p0.provenance = some (id0, ()) → p1.provenance = some (id1, ()) →
      ret_ptr.provenance = some (id_ret, ()) → specMapSorted locs3 →
      locs3.entries.Perm ((t_raw, pt_raw) :: [(ret, ret_ptr), (a0, p0), (a1, p1)]) →
      Extra -∗ stackSlotTok T id_ret .Stack ret_ptr.addr retSz retAl -∗
      live_place_pts_uninit T pc.env { ptr := ret_ptr.widen none, aligned := true } (.own 1) retTy -∗
      stackSlotTok T id0 .Stack p0.addr (Target.ptrSize T) (Target.ptrAlign T) -∗
      live_place_pts T pc.env { ptr := p0.widen none, aligned := true } (.own 1) (.Ptr p.ptr) (.Ptr (.Ref .Immutable cellPt)) -∗
      stackSlotTok T id1 .Stack p1.addr br.sz br.al -∗
      live_place_pts T pc.env { ptr := p1.widen none, aligned := true } (.own 1) mv_new H_T.semInterp.resolvedTy.ty -∗
      H_T.hiOwnVal γt x_new mv_new -∗ stackSlotTok T id_raw .Stack pt_raw.addr (Target.ptrSize T) (Target.ptrAlign T) -∗
      live_place_pts T pc.env { ptr := pt_raw.widen none, aligned := true } (.own 1) (.Ptr p.ptr) (.Ptr (.Raw .None)) -∗
      (cellHiTyRelWithSem H_T cellSem br).shrHiPlace γt q p a γ_na u -∗ live_place_inbounds T p br.sz -∗
      cellLogicalAuth H_T γt a x_cur -∗ NaPool γt F_all -∗
      live_place_pts_uninit T pc.env { ptr := caller_ret_ptr.widen none, aligned := true } (.own 1) retTy -∗
      (∀ ret_val caller_th', ⌜({ stack := callers ++ [caller_fr], state := .Enabled, unwind_payloads := up } : Thread (BasicMem T)).jumpToBlock nb = .ret caller_th'⌝ -∗
        (EndPost ret_val ∗ NaPool γt F_all) -∗ live_place_pts T pc.env { ptr := caller_ret_ptr.widen none, aligned := true } (.own 1) ret_val retTy -∗
        threadWP pc.env TermPost tid caller_th') -∗
      cfg_region_wp pc.env TermPost tid (fun _ _ => iprop(False))
        { stack := (callers ++ [caller_fr]) ++ [{ func := func, locals := locs3, stack_pop_action := .BackToCaller (some nb) ub caller_ret_ptr, next_block := b_ret, next_stmt := 1, extra := () }], state := .Enabled, unwind_payloads := up }) →
    ⊢@{IProp GF} live_fn_spec pc.env TermPost func
      (fun args => iprop(⌜args = [(.Ptr p.ptr, .Ptr (.Ref .Immutable cellPt)), (mv_new, H_T.semInterp.resolvedTy.ty)] ∧
          p.aligned = true ∧ p.ptr.metadata = none⌝ ∗
        (cellHiTyRelWithSem H_T cellSem br).shrHiPlace γt q p a γ_na u ∗ live_place_inbounds T p br.sz ∗
        cellLogicalAuth H_T γt a x_cur ∗ H_T.hiOwnVal γt x_new mv_new ∗ Extra ∗ NaPool γt F_all))
      (fun rv => iprop(EndPost rv ∗ NaPool γt F_all)) := by
  intro hcont_body
  have hlay_in : H_T.semInterp.resolvedTy.ty.layout? T = some (.Sized br.sz br.al) := br.hInnerLay ▸ H_T.semInterp.tyWf.layout_eq
  have hwf_in : H_T.semInterp.resolvedTy.ty.Wf T pc.env.prog := H_T.semInterp.tyWf.ty_wf
  have hmk_cell : (PtrType.Ref .Immutable cellPt).metaKind = .None := by simp [PtrType.metaKind, LayoutStrategy.metaKind, hCellPt]
  have hmk_uc : (PtrType.Ref .Immutable ucPt).metaKind = .None := by simp [PtrType.metaKind, LayoutStrategy.metaKind, hUcPt]
  have hlay_ref_cell : (Ty.Ptr (.Ref .Immutable cellPt)).layout? T = some (.Sized (Target.ptrSize T) (Target.ptrAlign T)) := by unfold Ty.layout?; simp [hmk_cell]
  have hlay_ref_uc : (Ty.Ptr (.Ref .Immutable ucPt)).layout? T = some (.Sized (Target.ptrSize T) (Target.ptrAlign T)) := by unfold Ty.layout?; simp [hmk_uc]
  have hwf_ref_cell : (Ty.Ptr (.Ref .Immutable cellPt)).Wf T pc.env.prog := (Function.wf_locals_get hwf hfa0).1
  have hvs := cell_shrHiPlace_ptr_inbounds_vs H_T cellSem br γt q p a γ_na u x_cur hunsync
  unfold live_fn_spec live_fn_wp; imodintro
  iintro %tid %callers %caller_fr %nb %ub %caller_ret_ptr %st %up %callee_fr %ret_ptr %arg_ptrs %args %callee_ret_ty %hp
  iintro ⟨%⟨ha_eq, hp_al, hp_meta⟩, Hshr, #Hinb, Ha, #Hhi_new, Hext, Hpool⟩ Hret_fr Hargs_fr HdstU Hcont; subst ha_eq
  rcases hp with ⟨rfl, hret_ty, rfl, hspa, hnb_start, hns0, hex, hperm, hlen1, hlen2, hsorted⟩
  rw [hret, hfret] at hret_ty; cases hret_ty; rcases arg_ptrs with _ | ⟨p0, _ | ⟨p1, _ | _⟩⟩
  · simp at hlen2
  · simp at hlen2
  · icases live_frame_ret_pts_unpack pc.env callee_fr ret_ptr retTy retSz retAl hlay_ret $$ Hret_fr with ⟨%id_ret, %⟨_, hprov_ret, _, _, _⟩, Htok_ret, Hun_ret⟩
    icases live_frame_args_pts_cons pc.env callee_fr callee_fr.func.args a0 [a1] hargs p0 [p1]
      (.Ptr p.ptr, .Ptr (.Ref .Immutable cellPt)) [(mv_new, H_T.semInterp.resolvedTy.ty)] $$ Hargs_fr with ⟨Harg0, Hargs_fr⟩
    icases live_frame_args_pts_cons pc.env callee_fr [a1] a1 [] rfl p1 [] (mv_new, H_T.semInterp.resolvedTy.ty) [] $$ Hargs_fr with ⟨Harg1, _⟩
    icases live_frame_arg_pts_unpack pc.env callee_fr a0 p0 (.Ptr p.ptr) (.Ptr (.Ref .Immutable cellPt)) (.Ptr (.Ref .Immutable cellPt)) (Target.ptrSize T) (Target.ptrAlign T) hfa0 hlay_ref_cell $$ Harg0 with ⟨%id0, %⟨_, _, hprov0, _, _, _⟩, Htok0, Hp0⟩
    icases live_frame_arg_pts_unpack pc.env callee_fr a1 p1 mv_new H_T.semInterp.resolvedTy.ty H_T.semInterp.resolvedTy.ty br.sz br.al hfa1 hlay_in $$ Harg1 with ⟨%id1, %⟨_, _, hprov1, _, _, _⟩, Htok1, Hp1⟩
    rw [show callers ++ [caller_fr, callee_fr] = (callers ++ [caller_fr]) ++ [callee_fr] by simp [List.append_assoc]]
    iapply (cfg_region_wp_adequacy pc.env TermPost tid (fun _ _ => iprop(False)) { stack := (callers ++ [caller_fr]) ++ [callee_fr], state := .Enabled, unwind_payloads := up })
    isplitr []
    · let fr0 : StackFrame (BasicMem T) := ⟨callee_fr.func, callee_fr.locals, .BackToCaller (some nb) ub caller_ret_ptr, b0, 0, ()⟩
      have hnb_b0 : callee_fr.next_block = b0 := hnb_start.trans hstart
      have hfr0_eq : callee_fr = fr0 := by cases callee_fr; dsimp only [fr0] at hspa hnb_b0 hns0 hex ⊢; subst hspa hnb_b0 hns0 hex; rfl
      rw [hfr0_eq]
      have hperm0 : fr0.locals.entries.Perm [(ret, ret_ptr), (a0, p0), (a1, p1)] := by dsimp only [fr0]; rw [hret, hargs] at hperm; exact hperm
      have hget0_a0 : fr0.locals.get a0 = some p0 := specMap_get_of_perm_sorted hsorted hperm0 (by simp)
      have hget0_a1 : fr0.locals.get a1 = some p1 := specMap_get_of_perm_sorted hsorted hperm0 (by simp)
      let D := iprop((cellHiTyRelWithSem H_T cellSem br).shrHiPlace γt q p a γ_na u ∗ cellLogicalAuth H_T γt a x_cur ∗ NaPool γt F_all ∗ live_place_inbounds T p br.sz)
      have hd_cell : D ⊢ WPi (embedLangStep tid (pc.env.checkValueDerefLang (.Ptr p.ptr) (.Ptr (.Ref .Immutable cellPt))).run) @> langH T (threadWP pc.env TermPost) NoErrPost; ⊤ {{ fun () => D }} :=
        iwp_checkValueDerefLang_ptr_inbounds_vs (threadWP pc.env TermPost) NoErrPost tid pc.env p.ptr (.Ref .Immutable cellPt) cellPt br.sz D D rfl (by rw [hCellPt, hp_meta]; rfl) hvs
      have hd_in : H_T.hiOwnVal γt x_new mv_new ⊢@{IProp GF} WPi (embedLangStep tid (pc.env.checkValueDerefLang mv_new H_T.semInterp.resolvedTy.ty).run) @> langH T (threadWP pc.env TermPost) NoErrPost; ⊤ {{ fun () => H_T.hiOwnVal γt x_new mv_new }} :=
        H_T.hiOwnVal_check_deref (threadWP pc.env TermPost) ⊤ tid γt x_new mv_new
      iapply (live_wp_validate_local_ptr hwide pc.env TermPost tid (fun _ _ => iprop(False)) (callers ++ [caller_fr]) fr0 up _ a0 true (.Ptr (.Ref .Immutable cellPt)) p0 (.Ptr p.ptr) D hbb0 rfl rfl hfa0 hget0_a0 hwf_ref_cell hd_cell)
      inext; isplitl [Hp0]; { iexact Hp0 }; isplitl [Hshr Ha Hpool]; { dsimp only [D]; iframe Hshr Ha Hpool Hinb }; iintro Hp0 ⟨Hshr, Ha, Hpool, _⟩
      let pre0 : List Statement := [.Validate (.Local a0) true, .Validate (.Local a1) true]
      rw [show fr0.next_stmt + 1 = 1 from rfl]
      iapply (live_wp_validate_local_ptr hwide pc.env TermPost tid (fun _ _ => iprop(False)) (callers ++ [caller_fr]) { fr0 with next_stmt := 1 } up _ a1 true H_T.semInterp.resolvedTy.ty p1 mv_new (H_T.hiOwnVal γt x_new mv_new) hbb0 rfl rfl hfa1 hget0_a1 hwf_in hd_in)
      inext; isplitl [Hp1]; { iexact Hp1 }; isplitr; { iexact Hhi_new }; iintro Hp1 _
      rw [show (({ fr0 with next_stmt := 1 } : StackFrame (BasicMem T)).next_stmt + 1) = (pre0.length : Int) from rfl]
      iapply (cell_wp_uc_get_preamble hwide H_T cellSem br cellPt ucPt hCellPt hUcPt hUcInh TermPost tid callee_fr.func ucGetFn ucGetName pre0 a0 t_raw t_uc uc0 b0 b1 b_ret bu b1_stmts
        γt q p a γ_na u x_cur hunsync hp_al hp_meta hp_pos hp_align hp_inb hsz_inb hwf hfa0 hfraw hfuc [(ret, ret_ptr), (a0, p0), (a1, p1)]
        ⟨hdist.2.2.2.2.2.2, by simp [hdist.1, hdist.2.1, hdist.2.2.1], by simp [hdist.2.2.2.1, hdist.2.2.2.2.1, hdist.2.2.2.2.2.1]⟩
        hbb0 hbb1 hb1 ucGetPtr hUgPtr hUgFrom hUgWf hUgLoc hUgConv hUgRet hUgArgs hUgA0 hUgSpec (fun _ _ => iprop(False)) (callers ++ [caller_fr]) { fr0 with next_stmt := pre0.length } up p0 rfl rfl rfl hsorted hperm0 (by simp))
      isplitl [Hp0]; { iexact Hp0 }; isplitl [Hshr Ha Hpool]; { iframe Hshr Ha Hpool Hinb }
      iintro %pt_raw %pt_uc %id_raw %id_uc %locs2 %⟨hpr_raw, hpr_uc, hsorted2, hperm2⟩ Htok_raw Htok_uc Hpt_raw Hun_uc Hp0 ⟨Hshr, Ha, Hpool, _⟩
      let frB := ({ { fr0 with next_stmt := 2 } with locals := locs2, next_block := b_ret, next_stmt := 0 } : StackFrame (BasicMem T))
      have hget2_uc : locs2.get t_uc = some pt_uc := specMap_get_of_perm_sorted hsorted2 hperm2 (by simp)
      obtain ⟨locs3, hrem_uc_eq, hsorted3, _, _⟩ := specMap_remove_of_sorted_get_some locs2 t_uc pt_uc hsorted2 hget2_uc
      have hperm3 : locs3.entries.Perm ((t_raw, pt_raw) :: [(ret, ret_ptr), (a0, p0), (a1, p1)]) := by
        have hrem_rw : (locs2.remove t_uc).2 = locs3 := by rw [hrem_uc_eq]
        have hperm_rem := (specMap_perm_remove_of_sorted_get_some locs2 t_uc pt_uc hsorted2 hget2_uc).symm.trans hperm2
        rw [hrem_rw] at hperm_rem; exact hperm_rem.cons_inv
      iapply (live_wp_storageDead_uninit pc.env TermPost tid (fun _ _ => iprop(False)) (callers ++ [caller_fr]) frB up _ t_uc (.Ptr (.Ref .Immutable ucPt)) (Target.ptrSize T) (Target.ptrAlign T) pt_uc locs3 id_uc hbb_ret rfl rfl hfuc hlay_ref_uc hrem_uc_eq hpr_uc)
      inext; isplitl [Htok_uc]; { iexact Htok_uc }; isplitl [Hun_uc]; { iexact Hun_uc }; rw [show frB.next_stmt + 1 = 1 from rfl]
      iapply (hcont_body tid callers caller_fr nb ub caller_ret_ptr ret_ptr p0 p1 pt_raw id_ret id0 id1 id_raw up locs3
        hp_al hp_meta hpr_raw hprov0 hprov1 hprov_ret hsorted3 hperm3) $$ Hext Htok_ret Hun_ret Htok0 Hp0 Htok1 Hp1 Hhi_new Htok_raw Hpt_raw Hshr Hinb Ha Hpool HdstU Hcont
    · iintro %bb %th' _ Hfalse; iexfalso; iexact Hfalse
  · simp at hlen2

/-- Direct `cellLogicalAuth`-indexed `LFnSpec` for `Cell<T>::set(&self, val)`. -/
noncomputable def cellSetAuthSpec (H_T : HiTyRel T GF Eff₀ pc) [HiCopy H_T]
    (cellSem : SemTyInterp T GF pc) (br : CellSemBridge pc H_T.semInterp cellSem)
    (cellPt : PointeeInfo) (p : MrPlace) (q : Qp) (a : _root_.Aeneas.ITree.CellId) (γ_na : GName) (u : LLBCVal)
    (x_old x_new : H_T.HiTy) (mv_new : MrValue) : LFnSpec GF :=
  mkUnsyncLFnSpec
    (fun γt args => iprop(⌜args = [(.Ptr p.ptr, .Ptr (.Ref .Immutable cellPt)), (mv_new, H_T.semInterp.resolvedTy.ty)] ∧
        p.aligned = true ∧ p.ptr.metadata = none⌝ ∗
      (cellHiTyRelWithSem H_T cellSem br).shrHiPlace γt q p a γ_na u ∗ live_place_inbounds T p br.sz ∗
      cellLogicalAuth H_T γt a x_old ∗ H_T.hiOwnVal γt x_new mv_new))
    (fun γt rv => iprop(⌜rv = .Tuple []⌝ ∗
      (cellHiTyRelWithSem H_T cellSem br).shrHiPlace γt q p a γ_na u ∗ live_place_inbounds T p br.sz ∗
      cellLogicalAuth H_T γt a x_new))

/-- `wpWith`-coupled `LFnSpec` for `Cell<T>::set(&self, val)` over `cellMagicSpecs`. -/
noncomputable def cellSetWpSpec (H_T : HiTyRel T GF Eff₀ pc) [HiCopy H_T]
    (cellSem : SemTyInterp T GF pc) (br : CellSemBridge pc H_T.semInterp cellSem)
    (cellPt : PointeeInfo) {Eff : _root_.ITree.Effect.{0}} [CellE H_T.HiTy -< Eff] (MSpecs : MagicSpecs GF Eff)
    (TermPost : TerminationInfo → IProp GF) (Φ : Unit → IProp GF)
    (p : MrPlace) (q : Qp) (a : _root_.Aeneas.ITree.CellId) (γ_na : GName) (u : LLBCVal)
    (x_new : H_T.HiTy) (mv_new : MrValue) : LFnSpec GF :=
  mkUnsyncLFnSpec
    (fun γt args => iprop(⌜args = [(.Ptr p.ptr, .Ptr (.Ref .Immutable cellPt)), (mv_new, H_T.semInterp.resolvedTy.ty)] ∧
        p.aligned = true ∧ p.ptr.metadata = none⌝ ∗
      (cellHiTyRelWithSem H_T cellSem br).shrHiPlace γt q p a γ_na u ∗ live_place_inbounds T p br.sz ∗
      H_T.hiOwnVal γt x_new mv_new ∗ wpWith MSpecs ⊤ TermPost (cell_set_itree (Eff := Eff) a x_new) Φ))
    (fun γt rv => iprop(⌜rv = .Tuple []⌝ ∗
      (cellHiTyRelWithSem H_T cellSem br).shrHiPlace γt q p a γ_na u ∗ live_place_inbounds T p br.sz ∗ Φ ()))

/-- Lift `cellSetAuthSpec` directly to `cellSetWpSpec` (`CellMagicSub`). -/
theorem cellSet_wp_lfn_wp_of_auth (H_T : HiTyRel T GF Eff₀ pc) [HiCopy H_T]
    (cellSem : SemTyInterp T GF pc) (br : CellSemBridge pc H_T.semInterp cellSem)
    (cellPt : PointeeInfo) {Eff : _root_.ITree.Effect.{0}} [CellE H_T.HiTy -< Eff]
    (MSpecs : MagicSpecs GF Eff) (hsub : ∀ γt, CellMagicSub H_T γt MSpecs) (TermPost : TerminationInfo → IProp GF)
    (func : Function) (Φ : Unit → IProp GF) (p : MrPlace) (q : Qp) (a : _root_.Aeneas.ITree.CellId) (γ_na : GName) (u : LLBCVal)
    (x_new : H_T.HiTy) (mv_new : MrValue)
    (hauth : ∀ x_old, ⊢@{IProp GF} lfn_wp pc TermPost func (cellSetAuthSpec H_T cellSem br cellPt p q a γ_na u x_old x_new mv_new)) :
    ⊢@{IProp GF} lfn_wp pc TermPost func (cellSetWpSpec H_T cellSem br cellPt MSpecs TermPost Φ p q a γ_na u x_new mv_new) := by
  unfold lfn_wp live_fn_wp
  iintro %γt %F_all %tid %callers %caller_fr %nb %ub %caller_ret_ptr %st %up %callee_fr %ret_ptr %arg_ptrs %args %callee_ret_ty %hp
  dsimp only [cellSetWpSpec, mkUnsyncLFnSpec]; iintro ⟨⟨⟨%hargs, Hshr, #Hinb, #Hhi_new, Hwp⟩, HpoolU⟩, Hpool⟩ Hret Hargs Hdst Hcont
  iapply threadWP_fupd; imod (wpWith_cell_set_itree_unpack H_T γt (hsub γt) a x_new Φ) $$ Hwp with ⟨%x_old, Ha, Hk⟩; imodintro
  have hax := hauth x_old; unfold lfn_wp live_fn_wp at hax
  iapply hax $$ %γt %F_all %tid %callers %caller_fr %nb %ub %caller_ret_ptr %st %up %callee_fr %ret_ptr %arg_ptrs %args %callee_ret_ty [] [Hshr Ha HpoolU Hpool] Hret Hargs Hdst [Hcont Hk]
  · ipureintro; exact hp
  · dsimp only [cellSetAuthSpec, mkUnsyncLFnSpec]; isplitr [Hpool]; { isplitr [HpoolU]; { isplitr; { ipureintro; exact hargs }; iframe Hshr Hinb Ha Hhi_new }; iexact HpoolU }; iexact Hpool
  · iintro %rv %cth %hjmp Hpost Hpts; iunfold cellSetAuthSpec at Hpost; iunfold mkUnsyncLFnSpec at Hpost
    icases Hpost with ⟨⟨⟨%hrv, Hshr', _, Ha'⟩, HpoolU'⟩, Hpool'⟩
    iapply threadWP_fupd; imod Hk $$ Ha' with HΦ; imodintro
    iapply Hcont $$ [] [Hshr' HΦ HpoolU' Hpool'] Hpts
    · ipureintro; exact hjmp
    · isplitr [Hpool']; { isplitr [HpoolU']; { isplitr; { ipureintro; exact hrv }; iframe Hshr' Hinb HΦ }; iexact HpoolU' }; iexact Hpool'

/-- Parametric MiniRust CFG `lfn_wp` proof for `core::cell::Cell<T>::set(&self, val)`. -/
theorem cellSet_auth_lfn_wp (hwide : Target.WidePtrWf T) (H_T : HiTyRel T GF Eff₀ pc) [HiCopy H_T]
    (cellSem : SemTyInterp T GF pc) (br : CellSemBridge pc H_T.semInterp cellSem)
    (cellPt ucPt : PointeeInfo) (hCellPt : cellPt.layout = .Sized br.sz br.al) (hUcPt : ucPt.layout = .Sized br.sz br.al) (hUcInh : ucPt.inhabited = true)
    (TermPost : TerminationInfo → IProp GF) (func ucGetFn : Function) (ucGetName : FnName)
    (ret a0 a1 t_raw t_uc uc0 : LocalName) (b0 b1 b_ret : BbName) (bu : Option BbName) (b1_stmts : List Statement)
    (p : MrPlace) (q : Qp) (a : _root_.Aeneas.ITree.CellId) (γ_na : GName) (u : LLBCVal) (x_old x_new : H_T.HiTy) (mv_new : MrValue)
    (hp_pos : 0 < p.ptr.thin_pointer.addr) (hp_align : br.al.isAligned p.ptr.thin_pointer.addr = true)
    (hp_inb : SpecInt.inBounds p.ptr.thin_pointer.addr .Unsigned (Target.ptrSize T) = true) (hsz_inb : SpecInt.inBounds br.sz.bytes .Signed (Target.ptrSize T) = true)
    (hwf : func.Wf T pc.env.prog) (hargs : func.args = [a0, a1]) (hret : func.ret = ret) (hstart : func.start = b0)
    (hdist : t_raw ≠ ret ∧ t_raw ≠ a0 ∧ t_raw ≠ a1 ∧ t_uc ≠ ret ∧ t_uc ≠ a0 ∧ t_uc ≠ a1 ∧ t_raw ≠ t_uc)
    (hfret : func.locals.get ret = some unitTy) (hfa0 : func.locals.get a0 = some (.Ptr (.Ref .Immutable cellPt)))
    (hfa1 : func.locals.get a1 = some H_T.semInterp.resolvedTy.ty)
    (hfraw : func.locals.get t_raw = some (.Ptr (.Raw .None))) (hfuc : func.locals.get t_uc = some (.Ptr (.Ref .Immutable ucPt)))
    (hbb0 : func.blocks.get b0 = some ⟨[.Validate (.Local a0) true, .Validate (.Local a1) true, .StorageLive t_raw, .StorageLive t_uc,
      .Assign (.Local t_uc) (.AddrOf (.Field (.Deref (.Load (.Local a0)) cellSem.resolvedTy.ty) 0) (.Ref .Immutable ucPt))],
      .Call (.Constant (.FnPointer ucGetName) (.Ptr .FnPtr)) func.calling_convention [.InPlace (.Local t_uc)] (.Local t_raw) (some b1) bu, .Regular⟩)
    (hbb1 : func.blocks.get b1 = some ⟨b1_stmts, .Goto b_ret, .Regular⟩) (hb1 : b1_stmts = [] ∨ b1_stmts = [.Validate (.Local t_raw) false])
    (hbbret : func.blocks.get b_ret = some ⟨[.StorageDead t_uc,
      .Assign (.Deref (.Load (.Local t_raw)) H_T.semInterp.resolvedTy.ty) (.Load (.Local a1)),
      .Assign (.Local ret) (.Tuple [] unitTy), .StorageDead t_raw], .Return, .Regular⟩)
    (ucGetPtr : ThinPointer (BasicProvenance Unit)) (hUgPtr : pc.env.fn_ptrs.get ucGetName = some ucGetPtr)
    (hUgFrom : (pc.env.fnFromPtr (.Ptr (ucGetPtr.widen none))).run = .ret (.ok ucGetFn))
    (hUgWf : Function.Wf T ucGetFn pc.env.prog) (hUgLoc : ucGetFn.localsValidSize T = true) (hUgConv : func.calling_convention = ucGetFn.calling_convention)
    (hUgRet : ucGetFn.locals.get ucGetFn.ret = some (.Ptr (.Raw .None))) (hUgArgs : ucGetFn.args = [uc0]) (hUgA0 : ucGetFn.locals.get uc0 = some (.Ptr (.Ref .Immutable ucPt)))
    (hUgSpec : ∀ γt F_all, ↑unsyncN ⊆ F_all → ⊢@{IProp GF} live_fn_spec pc.env TermPost ucGetFn
      (fun args => iprop(⌜args = [(.Ptr p.ptr, .Ptr (.Ref .Immutable ucPt))]⌝ ∗ (cellHiTyRelWithSem H_T cellSem br).shrHiPlace γt q p a γ_na u ∗ cellLogicalAuth H_T γt a x_old ∗ NaPool γt F_all ∗ live_place_inbounds T p br.sz))
      (fun rv => iprop(⌜rv = .Ptr p.ptr⌝ ∗ (cellHiTyRelWithSem H_T cellSem br).shrHiPlace γt q p a γ_na u ∗ cellLogicalAuth H_T γt a x_old ∗ NaPool γt F_all ∗ live_place_inbounds T p br.sz))) :
    ⊢@{IProp GF} lfn_wp pc TermPost func (cellSetAuthSpec H_T cellSem br cellPt p q a γ_na u x_old x_new mv_new) := by
  refine lfn_wp_of_pool_sub pc TermPost func _ _ ?_; intro γt F_all hunsync
  have hwf_unit : unitTy.Wf T pc.env.prog := (Function.wf_locals_get hwf hfret).1
  have hlay_unit : unitTy.layout? T = some (.Sized Size.ZERO Align.ONE) := box_unitTy_layout? T
  have hmk_cell : (PtrType.Ref .Immutable cellPt).metaKind = .None := by simp [PtrType.metaKind, LayoutStrategy.metaKind, hCellPt]
  have hlay_ref_cell : (Ty.Ptr (.Ref .Immutable cellPt)).layout? T = some (.Sized (Target.ptrSize T) (Target.ptrAlign T)) := by unfold Ty.layout?; simp [hmk_cell]
  have hlay_in : H_T.semInterp.resolvedTy.ty.layout? T = some (.Sized br.sz br.al) := br.hInnerLay ▸ H_T.semInterp.tyWf.layout_eq
  have hlay_raw : (Ty.Ptr (.Raw .None)).layout? T = some (.Sized (Target.ptrSize T) (Target.ptrAlign T)) := rfl
  have hwf_raw : (Ty.Ptr (.Raw .None)).Wf T pc.env.prog := (Function.wf_locals_get hwf hfraw).1
  have hent := cell_wp_2arg_entry_uc_get hwide H_T cellSem br cellPt ucPt hCellPt hUcPt hUcInh TermPost func ucGetFn ucGetName
    ret a0 a1 t_raw t_uc uc0 b0 b1 b_ret bu b1_stmts unitTy Size.ZERO Align.ONE hlay_unit
    [.Assign (.Deref (.Load (.Local t_raw)) H_T.semInterp.resolvedTy.ty) (.Load (.Local a1)), .Assign (.Local ret) (.Tuple [] unitTy), .StorageDead t_raw]
    hbbret γt F_all hunsync p q a γ_na u x_old x_new mv_new hp_pos hp_align hp_inb hsz_inb hwf hargs hret hstart hdist hfret hfa0 hfa1 hfraw hfuc
    hbb0 hbb1 hb1 ucGetPtr hUgPtr hUgFrom hUgWf hUgLoc hUgConv hUgRet hUgArgs hUgA0 (hUgSpec γt F_all hunsync) iprop(emp)
    (fun rv => iprop(⌜rv = .Tuple []⌝ ∗ (cellHiTyRelWithSem H_T cellSem br).shrHiPlace γt q p a γ_na u ∗ live_place_inbounds T p br.sz ∗ cellLogicalAuth H_T γt a x_new)) ?_
  · unfold live_fn_spec live_fn_wp at hent ⊢; imodintro
    iintro %tid %callers %caller_fr %nb %ub %caller_ret_ptr %st %up %callee_fr %ret_ptr %arg_ptrs %args %callee_ret_ty %hp
    iintro ⟨⟨%hargs_p, Hshr, #Hinb, Ha, #Hhi_new⟩, Hpool⟩ Hret_fr Hargs_fr HdstU Hcont
    iapply hent $$ %tid %callers %caller_fr %nb %ub %caller_ret_ptr %st %up %callee_fr %ret_ptr %arg_ptrs %args %callee_ret_ty [] [Hshr Ha Hpool] Hret_fr Hargs_fr HdstU [Hcont]
    · ipureintro; exact hp
    · isplitr; { ipureintro; exact hargs_p }; isplitl [Hshr]; { iexact Hshr }; isplitr; { iexact Hinb }; isplitl [Ha]; { iexact Ha }; isplitr; { iexact Hhi_new }; isplitr; { itrivial }; iexact Hpool
    · iintro %rv %cth %hjmp ⟨Hpost, Hpool'⟩ Hpts; iapply Hcont $$ [] [Hpost Hpool'] Hpts; { ipureintro; exact hjmp }; dsimp only [cellSetAuthSpec, mkUnsyncLFnSpec]; iframe Hpost Hpool'
  · intro tid callers caller_fr nb ub caller_ret_ptr ret_ptr p0 p1 pt_raw id_ret id0 id1 id_raw up locs3 hp_al hp_meta hpr_raw hprov0 hprov1 hprov_ret hsorted3 hperm3
    iintro _ Htok_ret Hun_ret Htok0 Hp0 Htok1 Hp1 #Hhi_new Htok_raw Hpt_raw Hshr #Hinb Ha Hpool HdstU Hcont
    let frC : StackFrame (BasicMem T) := { func := func, locals := locs3, stack_pop_action := .BackToCaller (some nb) ub caller_ret_ptr, next_block := b_ret, next_stmt := 1, extra := () }
    have hget3_ret : locs3.get ret = some ret_ptr := specMap_get_of_perm_sorted hsorted3 hperm3 (by simp)
    have hget3_a1 : locs3.get a1 = some p1 := specMap_get_of_perm_sorted hsorted3 hperm3 (by simp)
    have hget3_raw : locs3.get t_raw = some pt_raw := specMap_get_of_perm_sorted hsorted3 hperm3 (by simp)
    iapply (cell_wp_assign_deref_raw_store_cell hwide H_T cellSem br TermPost tid (fun _ _ => iprop(False)) (callers ++ [caller_fr]) frC up _ t_raw a1 pt_raw p1 γt q p a γ_na u x_old x_new mv_new hunsync hp_al hp_meta hp_align hbbret rfl rfl hfraw hget3_raw hfa1 hget3_a1 hwf_raw)
    inext; isplitl [Hpt_raw]; { iexact Hpt_raw }; isplitl [Hp1]; { iexact Hp1 }; isplitr; { iexact Hhi_new }
    isplitl [Hshr Ha Hpool]; { isplitl [Hshr]; { iexact Hshr }; isplitl [Ha]; { iexact Ha }; isplitl [Hpool]; { iexact Hpool }; iexact Hinb }
    iintro Hpt_raw Hp1 ⟨Hshr, Ha_new, Hpool, _⟩; rw [show frC.next_stmt + 1 = 2 from rfl]
    iapply (live_wp_assign_unit_tuple_uninit hwide pc.env TermPost tid (fun _ _ => iprop(False)) (callers ++ [caller_fr]) { frC with next_stmt := 2 } up _ ret ret_ptr hbbret rfl rfl hfret hget3_ret hwf_unit)
    inext; isplitl [Hun_ret]; { iexact Hun_ret }; iintro Hpret
    obtain ⟨locs4, hrem_raw_eq, hsorted4, _, _⟩ := specMap_remove_of_sorted_get_some locs3 t_raw pt_raw hsorted3 hget3_raw
    have hperm4 : locs4.entries.Perm [(ret, ret_ptr), (a0, p0), (a1, p1)] := by
      have hrem_rw : (locs3.remove t_raw).2 = locs4 := by rw [hrem_raw_eq]
      have hperm_rem := (specMap_perm_remove_of_sorted_get_some locs3 t_raw pt_raw hsorted3 hget3_raw).symm.trans hperm3
      rw [hrem_rw] at hperm_rem; exact hperm_rem.cons_inv
    rw [show ({ frC with next_stmt := 2 } : StackFrame (BasicMem T)).next_stmt + 1 = 3 from rfl]
    iapply (live_wp_storageDead pc.env TermPost tid (fun _ _ => iprop(False)) (callers ++ [caller_fr]) { frC with next_stmt := 3 } up
      _ t_raw (.Ptr (.Raw .None)) (Target.ptrSize T) (Target.ptrAlign T) pt_raw locs4 id_raw (.Ptr p.ptr) hbbret rfl rfl hfraw hlay_raw hrem_raw_eq hpr_raw)
    inext; isplitl [Htok_raw]; { iexact Htok_raw }; isplitl [Hpt_raw]; { iexact Hpt_raw }
    let frEnd : StackFrame (BasicMem T) := { { frC with next_stmt := 3 } with locals := locs4, next_stmt := 3 + 1 }
    have hperm_end : List.Perm frEnd.locals.entries ((frEnd.func.ret, ret_ptr) :: [(a0, p0), (a1, p1)]) := by rw [show frEnd.func.ret = ret from hret]; exact hperm4
    have hrl_end : frEnd.func.locals.get frEnd.func.ret = some unitTy := by rw [show frEnd.func.ret = ret from hret]; exact hfret
    have hloc_end : frEnd.locals.get frEnd.func.ret = some ret_ptr := specMap_get_of_perm_sorted hsorted4 hperm_end (by simp)
    have hd_unit : (iprop(emp) : IProp GF) ⊢@{IProp GF} WPi (embedLangStep tid (pc.env.checkValueDerefLang unitValue unitTy).run) @> langH T (threadWP pc.env TermPost) NoErrPost; ⊤ {{ fun () => iprop(emp) }} := by
      iintro _; iapply (iwp_checkValueDerefLang_of_noSafePtrs (threadWP pc.env TermPost) NoErrPost tid (Ms := ⊤) pc.env unitValue unitTy (by simp [unitTy, Ty.hasNoSafePtrs, Ty.hasNoSafePtrsFields]))
      unfold val_valid; dsimp only [unitTy, unitValue]; unfold tuple_fields_valid; isplitr; { ipureintro; rfl }; itrivial
    dsimp only; rw [show ({ stack := callers ++ [caller_fr] ++ [frEnd], state := .Enabled, unwind_payloads := up } : Thread (BasicMem T)) = { stack := callers ++ [caller_fr, frEnd], state := .Enabled, unwind_payloads := up } by simp [List.append_assoc]]
    iapply (cell_wp_return_ptr_live hwide pc.env TermPost tid (fun _ _ => iprop(False)) caller_fr frEnd callers up _ nb ub caller_ret_ptr ret_ptr unitTy unitValue id_ret Size.ZERO Align.ONE [(a0, p0), (a1, p1)] iprop(emp) hbbret rfl rfl rfl hrl_end hloc_end hperm_end hprov_ret hlay_unit hwf_unit hd_unit)
    isplitr; { itrivial }; isplitl [Htok_ret]; { iexact Htok_ret }; isplitl [Hpret]; { iexact Hpret }
    isplitl [Htok0 Hp0 Htok1 Hp1]
    · dsimp only [listSep]
      isplitl [Htok0 Hp0]; { iapply (live_local_slot_res_of_pts pc.env frEnd.func a0 p0 id0 (Target.ptrSize T) (Target.ptrAlign T) (.Ptr p.ptr) (.Ptr (.Ref .Immutable cellPt)) hfa0 hlay_ref_cell hprov0); iframe Htok0 Hp0 }
      isplitl [Htok1 Hp1]; { iapply (live_local_slot_res_of_pts pc.env frEnd.func a1 p1 id1 br.sz br.al mv_new H_T.semInterp.resolvedTy.ty hfa1 hlay_in hprov1); iframe Htok1 Hp1 }
      itrivial
    isplitl [HdstU]; { iexact HdstU }; iintro _ Hcaller_pts; iapply threadWP_to_cfg_region_wp
    iapply Hcont $$ [] [Hshr Ha_new Hpool] Hcaller_pts
    · ipureintro; exact Thread.jumpToBlock_append_singleton callers caller_fr .Enabled up nb
    · isplitl [Hshr Ha_new]; { isplitr; { ipureintro; rfl }; iframe Hshr Hinb Ha_new }; iexact Hpool

/-- `wpWith`-coupled `lfn_wp` for `core::cell::Cell<T>::set(&self, val)`. -/
theorem cellSet_wp_lfn_wp (hwide : Target.WidePtrWf T) (H_T : HiTyRel T GF Eff₀ pc) [HiCopy H_T]
    (cellSem : SemTyInterp T GF pc) (br : CellSemBridge pc H_T.semInterp cellSem)
    (cellPt ucPt : PointeeInfo) (hCellPt : cellPt.layout = .Sized br.sz br.al) (hUcPt : ucPt.layout = .Sized br.sz br.al) (hUcInh : ucPt.inhabited = true)
    {Eff : _root_.ITree.Effect.{0}} [CellE H_T.HiTy -< Eff] (MSpecs : MagicSpecs GF Eff) (hsub : ∀ γt, CellMagicSub H_T γt MSpecs)
    (TermPost : TerminationInfo → IProp GF) (func ucGetFn : Function) (ucGetName : FnName)
    (ret a0 a1 t_raw t_uc uc0 : LocalName) (b0 b1 b_ret : BbName) (bu : Option BbName) (b1_stmts : List Statement)
    (Φ : Unit → IProp GF) (p : MrPlace) (q : Qp) (a : _root_.Aeneas.ITree.CellId) (γ_na : GName) (u : LLBCVal) (x_new : H_T.HiTy) (mv_new : MrValue)
    (hp_pos : 0 < p.ptr.thin_pointer.addr) (hp_align : br.al.isAligned p.ptr.thin_pointer.addr = true)
    (hp_inb : SpecInt.inBounds p.ptr.thin_pointer.addr .Unsigned (Target.ptrSize T) = true) (hsz_inb : SpecInt.inBounds br.sz.bytes .Signed (Target.ptrSize T) = true)
    (hwf : func.Wf T pc.env.prog) (hargs : func.args = [a0, a1]) (hret : func.ret = ret) (hstart : func.start = b0)
    (hdist : t_raw ≠ ret ∧ t_raw ≠ a0 ∧ t_raw ≠ a1 ∧ t_uc ≠ ret ∧ t_uc ≠ a0 ∧ t_uc ≠ a1 ∧ t_raw ≠ t_uc)
    (hfret : func.locals.get ret = some unitTy) (hfa0 : func.locals.get a0 = some (.Ptr (.Ref .Immutable cellPt)))
    (hfa1 : func.locals.get a1 = some H_T.semInterp.resolvedTy.ty)
    (hfraw : func.locals.get t_raw = some (.Ptr (.Raw .None))) (hfuc : func.locals.get t_uc = some (.Ptr (.Ref .Immutable ucPt)))
    (hbb0 : func.blocks.get b0 = some ⟨[.Validate (.Local a0) true, .Validate (.Local a1) true, .StorageLive t_raw, .StorageLive t_uc,
      .Assign (.Local t_uc) (.AddrOf (.Field (.Deref (.Load (.Local a0)) cellSem.resolvedTy.ty) 0) (.Ref .Immutable ucPt))],
      .Call (.Constant (.FnPointer ucGetName) (.Ptr .FnPtr)) func.calling_convention [.InPlace (.Local t_uc)] (.Local t_raw) (some b1) bu, .Regular⟩)
    (hbb1 : func.blocks.get b1 = some ⟨b1_stmts, .Goto b_ret, .Regular⟩) (hb1 : b1_stmts = [] ∨ b1_stmts = [.Validate (.Local t_raw) false])
    (hbbret : func.blocks.get b_ret = some ⟨[.StorageDead t_uc,
      .Assign (.Deref (.Load (.Local t_raw)) H_T.semInterp.resolvedTy.ty) (.Load (.Local a1)),
      .Assign (.Local ret) (.Tuple [] unitTy), .StorageDead t_raw], .Return, .Regular⟩)
    (ucGetPtr : ThinPointer (BasicProvenance Unit)) (hUgPtr : pc.env.fn_ptrs.get ucGetName = some ucGetPtr)
    (hUgFrom : (pc.env.fnFromPtr (.Ptr (ucGetPtr.widen none))).run = .ret (.ok ucGetFn))
    (hUgWf : Function.Wf T ucGetFn pc.env.prog) (hUgLoc : ucGetFn.localsValidSize T = true) (hUgConv : func.calling_convention = ucGetFn.calling_convention)
    (hUgRet : ucGetFn.locals.get ucGetFn.ret = some (.Ptr (.Raw .None))) (hUgArgs : ucGetFn.args = [uc0]) (hUgA0 : ucGetFn.locals.get uc0 = some (.Ptr (.Ref .Immutable ucPt)))
    (hUgSpec : ∀ γt F_all x_old, ↑unsyncN ⊆ F_all → ⊢@{IProp GF} live_fn_spec pc.env TermPost ucGetFn
      (fun args => iprop(⌜args = [(.Ptr p.ptr, .Ptr (.Ref .Immutable ucPt))]⌝ ∗ (cellHiTyRelWithSem H_T cellSem br).shrHiPlace γt q p a γ_na u ∗ cellLogicalAuth H_T γt a x_old ∗ NaPool γt F_all ∗ live_place_inbounds T p br.sz))
      (fun rv => iprop(⌜rv = .Ptr p.ptr⌝ ∗ (cellHiTyRelWithSem H_T cellSem br).shrHiPlace γt q p a γ_na u ∗ cellLogicalAuth H_T γt a x_old ∗ NaPool γt F_all ∗ live_place_inbounds T p br.sz))) :
    ⊢@{IProp GF} lfn_wp pc TermPost func (cellSetWpSpec H_T cellSem br cellPt MSpecs TermPost Φ p q a γ_na u x_new mv_new) := by
  refine cellSet_wp_lfn_wp_of_auth H_T cellSem br cellPt MSpecs hsub TermPost func Φ p q a γ_na u x_new mv_new (fun x_old => ?_)
  exact cellSet_auth_lfn_wp hwide H_T cellSem br cellPt ucPt hCellPt hUcPt hUcInh TermPost func ucGetFn ucGetName
    ret a0 a1 t_raw t_uc uc0 b0 b1 b_ret bu b1_stmts p q a γ_na u x_old x_new mv_new
    hp_pos hp_align hp_inb hsz_inb hwf hargs hret hstart hdist hfret hfa0 hfa1 hfraw hfuc hbb0 hbb1 hb1 hbbret
    ucGetPtr hUgPtr hUgFrom hUgWf hUgLoc hUgConv hUgRet hUgArgs hUgA0 (fun γt F_all h => hUgSpec γt F_all x_old h)

/-! ### 3.4 `Cell::replace` (`[HiCopy H_T]`) -/

/-- Direct `cellLogicalAuth`-indexed `LFnSpec` for `Cell<T>::replace(&self, val) -> T`. -/
noncomputable def cellReplaceAuthSpec (H_T : HiTyRel T GF Eff₀ pc) [HiCopy H_T]
    (cellSem : SemTyInterp T GF pc) (br : CellSemBridge pc H_T.semInterp cellSem)
    (cellPt : PointeeInfo) (p : MrPlace) (q : Qp) (a : _root_.Aeneas.ITree.CellId) (γ_na : GName) (u : LLBCVal)
    (x_old x_new : H_T.HiTy) (mv_new : MrValue) : LFnSpec GF :=
  mkUnsyncLFnSpec
    (fun γt args => iprop(⌜args = [(.Ptr p.ptr, .Ptr (.Ref .Immutable cellPt)), (mv_new, H_T.semInterp.resolvedTy.ty)] ∧
        p.aligned = true ∧ p.ptr.metadata = none⌝ ∗
      (cellHiTyRelWithSem H_T cellSem br).shrHiPlace γt q p a γ_na u ∗ live_place_inbounds T p br.sz ∗
      cellLogicalAuth H_T γt a x_old ∗ H_T.hiOwnVal γt x_new mv_new))
    (fun γt rv => iprop(H_T.hiOwnVal γt x_old rv ∗
      (cellHiTyRelWithSem H_T cellSem br).shrHiPlace γt q p a γ_na u ∗ live_place_inbounds T p br.sz ∗
      cellLogicalAuth H_T γt a x_new))

/-- `wpWith`-coupled `LFnSpec` for `Cell<T>::replace(&self, val) -> T` over `cellMagicSpecs`. -/
noncomputable def cellReplaceWpSpec (H_T : HiTyRel T GF Eff₀ pc) [HiCopy H_T]
    (cellSem : SemTyInterp T GF pc) (br : CellSemBridge pc H_T.semInterp cellSem)
    (cellPt : PointeeInfo) {Eff : _root_.ITree.Effect.{0}} [CellE H_T.HiTy -< Eff] (MSpecs : MagicSpecs GF Eff)
    (TermPost : TerminationInfo → IProp GF) (Φ : H_T.HiTy → IProp GF)
    (p : MrPlace) (q : Qp) (a : _root_.Aeneas.ITree.CellId) (γ_na : GName) (u : LLBCVal)
    (x_new : H_T.HiTy) (mv_new : MrValue) : LFnSpec GF :=
  mkUnsyncLFnSpec
    (fun γt args => iprop(⌜args = [(.Ptr p.ptr, .Ptr (.Ref .Immutable cellPt)), (mv_new, H_T.semInterp.resolvedTy.ty)] ∧
        p.aligned = true ∧ p.ptr.metadata = none⌝ ∗
      (cellHiTyRelWithSem H_T cellSem br).shrHiPlace γt q p a γ_na u ∗ live_place_inbounds T p br.sz ∗
      H_T.hiOwnVal γt x_new mv_new ∗ wpWith MSpecs ⊤ TermPost (cell_replace_itree (Eff := Eff) a x_new) Φ))
    (fun γt rv => iprop(∃ x_old : H_T.HiTy, H_T.hiOwnVal γt x_old rv ∗
      (cellHiTyRelWithSem H_T cellSem br).shrHiPlace γt q p a γ_na u ∗ live_place_inbounds T p br.sz ∗ Φ x_old))

/-- Shared `cfg_region_wp` core for `Cell<T>::replace(&self, val) -> T` supporting both
    direct `cellLogicalAuth` and two-step `wpWith_cell_replace_itree_unpack_step1` continuations. -/
private theorem cellReplace_core_live_fn_spec (hwide : Target.WidePtrWf T) (H_T : HiTyRel T GF Eff₀ pc) [HiCopy H_T]
    (cellSem : SemTyInterp T GF pc) (br : CellSemBridge pc H_T.semInterp cellSem)
    (cellPt ucPt : PointeeInfo) (hCellPt : cellPt.layout = .Sized br.sz br.al) (hUcPt : ucPt.layout = .Sized br.sz br.al) (hUcInh : ucPt.inhabited = true)
    (TermPost : TerminationInfo → IProp GF) (func ucGetFn : Function) (ucGetName : FnName)
    (ret a0 a1 t_raw t_uc uc0 : LocalName) (b0 b1 b_ret : BbName) (bu : Option BbName) (b1_stmts : List Statement)
    (retagRet : Bool) (γt : LLBCThreadId) (F_all : CoPset) (hunsync : ↑unsyncN ⊆ F_all)
    (p : MrPlace) (q : Qp) (a : _root_.Aeneas.ITree.CellId) (γ_na : GName) (u : LLBCVal) (x1 x_new : H_T.HiTy) (mv_new : MrValue)
    (K : IProp GF) (EndPost : MrValue → IProp GF)
    (hStep : ∀ rv, K ∗ H_T.hiOwnVal γt x1 rv ∗ cellLogicalAuth H_T γt a x1 ⊢@{IProp GF}
      |={⊤}=> ∃ x2 : H_T.HiTy, cellLogicalAuth H_T γt a x2 ∗ (cellLogicalAuth H_T γt a x_new ={⊤}=∗ EndPost rv))
    (hp_pos : 0 < p.ptr.thin_pointer.addr) (hp_align : br.al.isAligned p.ptr.thin_pointer.addr = true)
    (hp_inb : SpecInt.inBounds p.ptr.thin_pointer.addr .Unsigned (Target.ptrSize T) = true) (hsz_inb : SpecInt.inBounds br.sz.bytes .Signed (Target.ptrSize T) = true)
    (hwf : func.Wf T pc.env.prog) (hargs : func.args = [a0, a1]) (hret : func.ret = ret) (hstart : func.start = b0)
    (hdist : t_raw ≠ ret ∧ t_raw ≠ a0 ∧ t_raw ≠ a1 ∧ t_uc ≠ ret ∧ t_uc ≠ a0 ∧ t_uc ≠ a1 ∧ t_raw ≠ t_uc)
    (hfret : func.locals.get ret = some H_T.semInterp.resolvedTy.ty) (hfa0 : func.locals.get a0 = some (.Ptr (.Ref .Immutable cellPt)))
    (hfa1 : func.locals.get a1 = some H_T.semInterp.resolvedTy.ty)
    (hfraw : func.locals.get t_raw = some (.Ptr (.Raw .None))) (hfuc : func.locals.get t_uc = some (.Ptr (.Ref .Immutable ucPt)))
    (hbb0 : func.blocks.get b0 = some ⟨[.Validate (.Local a0) true, .Validate (.Local a1) true, .StorageLive t_raw, .StorageLive t_uc,
      .Assign (.Local t_uc) (.AddrOf (.Field (.Deref (.Load (.Local a0)) cellSem.resolvedTy.ty) 0) (.Ref .Immutable ucPt))],
      .Call (.Constant (.FnPointer ucGetName) (.Ptr .FnPtr)) func.calling_convention [.InPlace (.Local t_uc)] (.Local t_raw) (some b1) bu, .Regular⟩)
    (hbb1 : func.blocks.get b1 = some ⟨b1_stmts, .Goto b_ret, .Regular⟩) (hb1 : b1_stmts = [] ∨ b1_stmts = [.Validate (.Local t_raw) false])
    (hbbret : func.blocks.get b_ret = some ⟨[.StorageDead t_uc,
      .Assign (.Local ret) (.Load (.Deref (.Load (.Local t_raw)) H_T.semInterp.resolvedTy.ty))] ++
      (if retagRet then [.Validate (.Local ret) false] else []) ++
      [.Assign (.Deref (.Load (.Local t_raw)) H_T.semInterp.resolvedTy.ty) (.Load (.Local a1)), .StorageDead t_raw], .Return, .Regular⟩)
    (ucGetPtr : ThinPointer (BasicProvenance Unit)) (hUgPtr : pc.env.fn_ptrs.get ucGetName = some ucGetPtr)
    (hUgFrom : (pc.env.fnFromPtr (.Ptr (ucGetPtr.widen none))).run = .ret (.ok ucGetFn))
    (hUgWf : Function.Wf T ucGetFn pc.env.prog) (hUgLoc : ucGetFn.localsValidSize T = true) (hUgConv : func.calling_convention = ucGetFn.calling_convention)
    (hUgRet : ucGetFn.locals.get ucGetFn.ret = some (.Ptr (.Raw .None))) (hUgArgs : ucGetFn.args = [uc0]) (hUgA0 : ucGetFn.locals.get uc0 = some (.Ptr (.Ref .Immutable ucPt)))
    (hUgSpec : ⊢@{IProp GF} live_fn_spec pc.env TermPost ucGetFn
      (fun args => iprop(⌜args = [(.Ptr p.ptr, .Ptr (.Ref .Immutable ucPt))]⌝ ∗ (cellHiTyRelWithSem H_T cellSem br).shrHiPlace γt q p a γ_na u ∗ cellLogicalAuth H_T γt a x1 ∗ NaPool γt F_all ∗ live_place_inbounds T p br.sz))
      (fun rv => iprop(⌜rv = .Ptr p.ptr⌝ ∗ (cellHiTyRelWithSem H_T cellSem br).shrHiPlace γt q p a γ_na u ∗ cellLogicalAuth H_T γt a x1 ∗ NaPool γt F_all ∗ live_place_inbounds T p br.sz))) :
    ⊢@{IProp GF} live_fn_spec pc.env TermPost func
      (fun args => iprop(⌜args = [(.Ptr p.ptr, .Ptr (.Ref .Immutable cellPt)), (mv_new, H_T.semInterp.resolvedTy.ty)] ∧
          p.aligned = true ∧ p.ptr.metadata = none⌝ ∗
        (cellHiTyRelWithSem H_T cellSem br).shrHiPlace γt q p a γ_na u ∗ live_place_inbounds T p br.sz ∗
        cellLogicalAuth H_T γt a x1 ∗ H_T.hiOwnVal γt x_new mv_new ∗ K ∗ NaPool γt F_all))
      (fun rv => iprop((cellHiTyRelWithSem H_T cellSem br).shrHiPlace γt q p a γ_na u ∗ live_place_inbounds T p br.sz ∗ EndPost rv ∗ NaPool γt F_all)) := by
  have hlay_in : H_T.semInterp.resolvedTy.ty.layout? T = some (.Sized br.sz br.al) := br.hInnerLay ▸ H_T.semInterp.tyWf.layout_eq
  have hwf_in : H_T.semInterp.resolvedTy.ty.Wf T pc.env.prog := H_T.semInterp.tyWf.ty_wf
  have hmk_cell : (PtrType.Ref .Immutable cellPt).metaKind = .None := by simp [PtrType.metaKind, LayoutStrategy.metaKind, hCellPt]
  have hlay_ref_cell : (Ty.Ptr (.Ref .Immutable cellPt)).layout? T = some (.Sized (Target.ptrSize T) (Target.ptrAlign T)) := by unfold Ty.layout?; simp [hmk_cell]
  have hlay_raw : (Ty.Ptr (.Raw .None)).layout? T = some (.Sized (Target.ptrSize T) (Target.ptrAlign T)) := rfl
  have hwf_raw : (Ty.Ptr (.Raw .None)).Wf T pc.env.prog := (Function.wf_locals_get hwf hfraw).1
  have hent := cell_wp_2arg_entry_uc_get hwide H_T cellSem br cellPt ucPt hCellPt hUcPt hUcInh TermPost func ucGetFn ucGetName
    ret a0 a1 t_raw t_uc uc0 b0 b1 b_ret bu b1_stmts H_T.semInterp.resolvedTy.ty br.sz br.al hlay_in
    ([.Assign (.Local ret) (.Load (.Deref (.Load (.Local t_raw)) H_T.semInterp.resolvedTy.ty))] ++
      (if retagRet then [.Validate (.Local ret) false] else []) ++
      [.Assign (.Deref (.Load (.Local t_raw)) H_T.semInterp.resolvedTy.ty) (.Load (.Local a1)), .StorageDead t_raw])
    (by simpa [List.append_assoc] using hbbret) γt F_all hunsync p q a γ_na u x1 x_new mv_new hp_pos hp_align hp_inb hsz_inb
    hwf hargs hret hstart hdist hfret hfa0 hfa1 hfraw hfuc hbb0 hbb1 hb1 ucGetPtr hUgPtr hUgFrom hUgWf hUgLoc hUgConv hUgRet hUgArgs hUgA0 hUgSpec K
    (fun rv => iprop((cellHiTyRelWithSem H_T cellSem br).shrHiPlace γt q p a γ_na u ∗ live_place_inbounds T p br.sz ∗ EndPost rv)) ?_
  · unfold live_fn_spec live_fn_wp at hent ⊢; imodintro
    iintro %tid %callers %caller_fr %nb %ub %caller_ret_ptr %st %up %callee_fr %ret_ptr %arg_ptrs %args %callee_ret_ty %hp
    iintro ⟨%hargs_p, Hshr, #Hinb, Ha, #Hhi_new, HK, Hpool⟩ Hret_fr Hargs_fr HdstU Hcont
    iapply hent $$ %tid %callers %caller_fr %nb %ub %caller_ret_ptr %st %up %callee_fr %ret_ptr %arg_ptrs %args %callee_ret_ty [] [Hshr Ha HK Hpool] Hret_fr Hargs_fr HdstU [Hcont]
    · ipureintro; exact hp
    · isplitr; { ipureintro; exact hargs_p }; iframe Hshr Hinb Ha Hhi_new HK Hpool
    · iintro %rv %cth %hjmp ⟨⟨Hshr', _, Hend⟩, Hpool'⟩ Hpts
      iapply Hcont $$ [] [Hshr' Hend Hpool'] Hpts; { ipureintro; exact hjmp }
      isplitl [Hshr']; { iexact Hshr' }; isplitr; { iexact Hinb }; iframe Hend Hpool'
  · intro tid callers caller_fr nb ub caller_ret_ptr ret_ptr p0 p1 pt_raw id_ret id0 id1 id_raw up locs3 hp_al hp_meta hpr_raw hprov0 hprov1 hprov_ret hsorted3 hperm3
    iintro HK Htok_ret Hun_ret Htok0 Hp0 Htok1 Hp1 #Hhi_new Htok_raw Hpt_raw Hshr #Hinb Ha Hpool HdstU Hcont
    let frC : StackFrame (BasicMem T) := { func := func, locals := locs3, stack_pop_action := .BackToCaller (some nb) ub caller_ret_ptr, next_block := b_ret, next_stmt := 1, extra := () }
    have hget3_ret : locs3.get ret = some ret_ptr := specMap_get_of_perm_sorted hsorted3 hperm3 (by simp)
    have hget3_a1 : locs3.get a1 = some p1 := specMap_get_of_perm_sorted hsorted3 hperm3 (by simp)
    have hget3_raw : locs3.get t_raw = some pt_raw := specMap_get_of_perm_sorted hsorted3 hperm3 (by simp)
    iapply (cell_wp_assign_load_deref_raw_cell hwide H_T cellSem br TermPost tid (fun _ _ => iprop(False)) (callers ++ [caller_fr]) frC up _ ret t_raw ret_ptr pt_raw γt q p a γ_na u x1 hunsync hp_al hp_meta hp_align (by simpa [List.append_assoc] using hbbret) rfl rfl hfret hget3_ret hfraw hget3_raw hwf_raw)
    inext; isplitl [Hun_ret]; { iexact Hun_ret }; isplitl [Hpt_raw]; { iexact Hpt_raw }; isplitl [Hshr Ha Hpool]; { isplitl [Hshr]; { iexact Hshr }; isplitl [Ha]; { iexact Ha }; isplitl [Hpool]; { iexact Hpool }; iexact Hinb }
    iintro %rv #Hv_rv #Hhi_rv Hpret Hpt_raw ⟨Hshr, Ha, Hpool, _⟩; rw [show frC.next_stmt + 1 = 2 from rfl]
    have hd_rv : H_T.hiOwnVal γt x1 rv ⊢@{IProp GF} WPi (embedLangStep tid (pc.env.checkValueDerefLang rv H_T.semInterp.resolvedTy.ty).run) @> langH T (threadWP pc.env TermPost) NoErrPost; ⊤ {{ fun () => H_T.hiOwnVal γt x1 rv }} :=
      H_T.hiOwnVal_check_deref (threadWP pc.env TermPost) ⊤ tid γt x1 rv
    let preRet : SpecList Statement := [.StorageDead t_uc, .Assign (.Local ret) (.Load (.Deref (.Load (.Local t_raw)) H_T.semInterp.resolvedTy.ty))]
    let postRet : SpecList Statement := [.Assign (.Deref (.Load (.Local t_raw)) H_T.semInterp.resolvedTy.ty) (.Load (.Local a1)), .StorageDead t_raw]
    iapply (cell_opt_validate_local_ptr hwide pc.env TermPost tid (fun _ _ => iprop(False)) (callers ++ [caller_fr]) { frC with next_stmt := 2 } up retagRet preRet postRet .Return .Regular
      ret H_T.semInterp.resolvedTy.ty ret_ptr rv (H_T.hiOwnVal γt x1 rv) (by dsimp only [frC, preRet, postRet]; simpa [List.append_assoc] using hbbret) rfl hfret hget3_ret hwf_in hd_rv)
    isplitl [Hpret]; { iexact Hpret }; isplitr; { iexact Hhi_rv }; iintro Hpret' _; iapply cfg_region_wp_fupd
    imod (hStep rv) $$ [HK Ha] with ⟨%x2, Ha2, Hfin⟩; { iframe HK Hhi_rv Ha }; imodintro
    let frD : StackFrame (BasicMem T) := { frC with next_stmt := preRet.length + if retagRet then 1 else 0 }
    let preAll : SpecList Statement := preRet ++ if retagRet then [.Validate (.Local ret) false] else []
    have hidx_st : (preAll ++ postRet).indexAtM frD.next_stmt = .ret (.Assign (.Deref (.Load (.Local t_raw)) H_T.semInterp.resolvedTy.ty) (.Load (.Local a1))) := by
      cases retagRet <;> simpa [frD, preAll, preRet, postRet] using specList_indexAtM_append_getElem preAll postRet 0 (by simp [postRet])
    have hne_st : (frD.next_stmt == (preAll ++ postRet).len) = false := by dsimp only [frD, preAll, preRet, postRet]; cases retagRet <;> simp [SpecList.len]
    iapply (cell_wp_assign_deref_raw_store_cell hwide H_T cellSem br TermPost tid (fun _ _ => iprop(False)) (callers ++ [caller_fr]) frD up _ t_raw a1 pt_raw p1 γt q p a γ_na u x2 x_new mv_new hunsync hp_al hp_meta hp_align (by simpa [preAll, preRet, postRet, List.append_assoc] using hbbret) hne_st hidx_st hfraw hget3_raw hfa1 hget3_a1 hwf_raw)
    inext; isplitl [Hpt_raw]; { iexact Hpt_raw }; isplitl [Hp1]; { iexact Hp1 }; isplitr; { iexact Hhi_new }; isplitl [Hshr Ha2 Hpool]; { isplitl [Hshr]; { iexact Hshr }; isplitl [Ha2]; { iexact Ha2 }; isplitl [Hpool]; { iexact Hpool }; iexact Hinb }
    iintro Hpt_raw Hp1 ⟨Hshr, Ha_new, Hpool, _⟩
    obtain ⟨locs4, hrem_raw_eq, hsorted4, _, _⟩ := specMap_remove_of_sorted_get_some locs3 t_raw pt_raw hsorted3 hget3_raw
    have hperm4 : locs4.entries.Perm [(ret, ret_ptr), (a0, p0), (a1, p1)] := by
      have hrem_rw : (locs3.remove t_raw).2 = locs4 := by rw [hrem_raw_eq]
      have hperm_rem := (specMap_perm_remove_of_sorted_get_some locs3 t_raw pt_raw hsorted3 hget3_raw).symm.trans hperm3
      rw [hrem_rw] at hperm_rem; exact hperm_rem.cons_inv
    have hidx_sd : (preAll ++ postRet).indexAtM (frD.next_stmt + 1) = .ret (.StorageDead t_raw) := by
      cases retagRet <;> simpa [frD, preAll, preRet, postRet] using specList_indexAtM_append_getElem preAll postRet 1 (by simp [postRet])
    have hne_sd : (frD.next_stmt + 1 == (preAll ++ postRet).len) = false := by dsimp only [frD, preAll, preRet, postRet]; cases retagRet <;> simp [SpecList.len]
    iapply (live_wp_storageDead pc.env TermPost tid (fun _ _ => iprop(False)) (callers ++ [caller_fr]) { frD with next_stmt := frD.next_stmt + 1 } up
      _ t_raw (.Ptr (.Raw .None)) (Target.ptrSize T) (Target.ptrAlign T) pt_raw locs4 id_raw (.Ptr p.ptr) (by simpa [preAll, preRet, postRet, List.append_assoc] using hbbret) hne_sd hidx_sd hfraw hlay_raw hrem_raw_eq hpr_raw)
    inext; isplitl [Htok_raw]; { iexact Htok_raw }; isplitl [Hpt_raw]; { iexact Hpt_raw }
    let frEnd : StackFrame (BasicMem T) := { { frD with next_stmt := frD.next_stmt + 1 } with locals := locs4, next_stmt := (frD.next_stmt + 1) + 1 }
    have hperm_end : List.Perm frEnd.locals.entries ((frEnd.func.ret, ret_ptr) :: [(a0, p0), (a1, p1)]) := by rw [show frEnd.func.ret = ret from hret]; exact hperm4
    have hrl_end : frEnd.func.locals.get frEnd.func.ret = some H_T.semInterp.resolvedTy.ty := by rw [show frEnd.func.ret = ret from hret]; exact hfret
    have hloc_end : frEnd.locals.get frEnd.func.ret = some ret_ptr := specMap_get_of_perm_sorted hsorted4 hperm_end (by simp)
    iapply cfg_region_wp_fupd; imod Hfin $$ Ha_new with Hend; imodintro
    dsimp only; rw [show ({ stack := callers ++ [caller_fr] ++ [frEnd], state := .Enabled, unwind_payloads := up } : Thread (BasicMem T)) = { stack := callers ++ [caller_fr, frEnd], state := .Enabled, unwind_payloads := up } by simp [List.append_assoc]]
    iapply (cell_wp_return_ptr_live hwide pc.env TermPost tid (fun _ _ => iprop(False)) caller_fr frEnd callers up _ nb ub caller_ret_ptr ret_ptr H_T.semInterp.resolvedTy.ty rv id_ret br.sz br.al [(a0, p0), (a1, p1)] (H_T.hiOwnVal γt x1 rv)
      hbbret (by dsimp only [frEnd, frD, preRet, postRet]; cases retagRet <;> simp [SpecList.len]) rfl rfl hrl_end hloc_end hperm_end hprov_ret hlay_in hwf_in hd_rv)
    isplitr; { iexact Hhi_rv }; isplitl [Htok_ret]; { iexact Htok_ret }; isplitl [Hpret']; { iexact Hpret' }
    isplitl [Htok0 Hp0 Htok1 Hp1]
    · dsimp only [listSep]
      isplitl [Htok0 Hp0]; { iapply (live_local_slot_res_of_pts pc.env frEnd.func a0 p0 id0 (Target.ptrSize T) (Target.ptrAlign T) (.Ptr p.ptr) (.Ptr (.Ref .Immutable cellPt)) hfa0 hlay_ref_cell hprov0); iframe Htok0 Hp0 }
      isplitl [Htok1 Hp1]; { iapply (live_local_slot_res_of_pts pc.env frEnd.func a1 p1 id1 br.sz br.al mv_new H_T.semInterp.resolvedTy.ty hfa1 hlay_in hprov1); iframe Htok1 Hp1 }
      itrivial
    isplitl [HdstU]; { iexact HdstU }; iintro _ Hcaller_pts; iapply threadWP_to_cfg_region_wp
    iapply Hcont $$ [] [Hshr Hend Hpool] Hcaller_pts; { ipureintro; exact Thread.jumpToBlock_append_singleton callers caller_fr .Enabled up nb }; iframe Hshr Hinb Hend Hpool

/-- Parametric MiniRust CFG `lfn_wp` proof for `core::cell::Cell<T>::replace(&self, val) -> T`. -/
theorem cellReplace_auth_lfn_wp (hwide : Target.WidePtrWf T) (H_T : HiTyRel T GF Eff₀ pc) [HiCopy H_T]
    (cellSem : SemTyInterp T GF pc) (br : CellSemBridge pc H_T.semInterp cellSem)
    (cellPt ucPt : PointeeInfo) (hCellPt : cellPt.layout = .Sized br.sz br.al) (hUcPt : ucPt.layout = .Sized br.sz br.al) (hUcInh : ucPt.inhabited = true)
    (TermPost : TerminationInfo → IProp GF) (func ucGetFn : Function) (ucGetName : FnName)
    (ret a0 a1 t_raw t_uc uc0 : LocalName) (b0 b1 b_ret : BbName) (bu : Option BbName) (b1_stmts : List Statement)
    (retagRet : Bool) (p : MrPlace) (q : Qp) (a : _root_.Aeneas.ITree.CellId) (γ_na : GName) (u : LLBCVal) (x_old x_new : H_T.HiTy) (mv_new : MrValue)
    (hp_pos : 0 < p.ptr.thin_pointer.addr) (hp_align : br.al.isAligned p.ptr.thin_pointer.addr = true)
    (hp_inb : SpecInt.inBounds p.ptr.thin_pointer.addr .Unsigned (Target.ptrSize T) = true) (hsz_inb : SpecInt.inBounds br.sz.bytes .Signed (Target.ptrSize T) = true)
    (hwf : func.Wf T pc.env.prog) (hargs : func.args = [a0, a1]) (hret : func.ret = ret) (hstart : func.start = b0)
    (hdist : t_raw ≠ ret ∧ t_raw ≠ a0 ∧ t_raw ≠ a1 ∧ t_uc ≠ ret ∧ t_uc ≠ a0 ∧ t_uc ≠ a1 ∧ t_raw ≠ t_uc)
    (hfret : func.locals.get ret = some H_T.semInterp.resolvedTy.ty) (hfa0 : func.locals.get a0 = some (.Ptr (.Ref .Immutable cellPt)))
    (hfa1 : func.locals.get a1 = some H_T.semInterp.resolvedTy.ty)
    (hfraw : func.locals.get t_raw = some (.Ptr (.Raw .None))) (hfuc : func.locals.get t_uc = some (.Ptr (.Ref .Immutable ucPt)))
    (hbb0 : func.blocks.get b0 = some ⟨[.Validate (.Local a0) true, .Validate (.Local a1) true, .StorageLive t_raw, .StorageLive t_uc,
      .Assign (.Local t_uc) (.AddrOf (.Field (.Deref (.Load (.Local a0)) cellSem.resolvedTy.ty) 0) (.Ref .Immutable ucPt))],
      .Call (.Constant (.FnPointer ucGetName) (.Ptr .FnPtr)) func.calling_convention [.InPlace (.Local t_uc)] (.Local t_raw) (some b1) bu, .Regular⟩)
    (hbb1 : func.blocks.get b1 = some ⟨b1_stmts, .Goto b_ret, .Regular⟩) (hb1 : b1_stmts = [] ∨ b1_stmts = [.Validate (.Local t_raw) false])
    (hbbret : func.blocks.get b_ret = some ⟨[.StorageDead t_uc,
      .Assign (.Local ret) (.Load (.Deref (.Load (.Local t_raw)) H_T.semInterp.resolvedTy.ty))] ++
      (if retagRet then [.Validate (.Local ret) false] else []) ++
      [.Assign (.Deref (.Load (.Local t_raw)) H_T.semInterp.resolvedTy.ty) (.Load (.Local a1)), .StorageDead t_raw], .Return, .Regular⟩)
    (ucGetPtr : ThinPointer (BasicProvenance Unit)) (hUgPtr : pc.env.fn_ptrs.get ucGetName = some ucGetPtr)
    (hUgFrom : (pc.env.fnFromPtr (.Ptr (ucGetPtr.widen none))).run = .ret (.ok ucGetFn))
    (hUgWf : Function.Wf T ucGetFn pc.env.prog) (hUgLoc : ucGetFn.localsValidSize T = true) (hUgConv : func.calling_convention = ucGetFn.calling_convention)
    (hUgRet : ucGetFn.locals.get ucGetFn.ret = some (.Ptr (.Raw .None))) (hUgArgs : ucGetFn.args = [uc0]) (hUgA0 : ucGetFn.locals.get uc0 = some (.Ptr (.Ref .Immutable ucPt)))
    (hUgSpec : ∀ γt F_all, ↑unsyncN ⊆ F_all → ⊢@{IProp GF} live_fn_spec pc.env TermPost ucGetFn
      (fun args => iprop(⌜args = [(.Ptr p.ptr, .Ptr (.Ref .Immutable ucPt))]⌝ ∗ (cellHiTyRelWithSem H_T cellSem br).shrHiPlace γt q p a γ_na u ∗ cellLogicalAuth H_T γt a x_old ∗ NaPool γt F_all ∗ live_place_inbounds T p br.sz))
      (fun rv => iprop(⌜rv = .Ptr p.ptr⌝ ∗ (cellHiTyRelWithSem H_T cellSem br).shrHiPlace γt q p a γ_na u ∗ cellLogicalAuth H_T γt a x_old ∗ NaPool γt F_all ∗ live_place_inbounds T p br.sz))) :
    ⊢@{IProp GF} lfn_wp pc TermPost func (cellReplaceAuthSpec H_T cellSem br cellPt p q a γ_na u x_old x_new mv_new) := by
  refine lfn_wp_of_pool_sub pc TermPost func _ _ ?_; intro γt F_all hunsync
  have hcore := cellReplace_core_live_fn_spec hwide H_T cellSem br cellPt ucPt hCellPt hUcPt hUcInh TermPost func ucGetFn ucGetName
    ret a0 a1 t_raw t_uc uc0 b0 b1 b_ret bu b1_stmts retagRet γt F_all hunsync p q a γ_na u x_old x_new mv_new iprop(emp)
    (fun rv => iprop(H_T.hiOwnVal γt x_old rv ∗ cellLogicalAuth H_T γt a x_new))
    (fun rv => by iintro ⟨_, Hhi, Ha⟩; imodintro; iexists x_old; isplitl [Ha]; { iexact Ha }; iintro Ha'; imodintro; iframe Hhi Ha')
    hp_pos hp_align hp_inb hsz_inb hwf hargs hret hstart hdist hfret hfa0 hfa1 hfraw hfuc hbb0 hbb1 hb1 hbbret
    ucGetPtr hUgPtr hUgFrom hUgWf hUgLoc hUgConv hUgRet hUgArgs hUgA0 (hUgSpec γt F_all hunsync)
  unfold live_fn_spec live_fn_wp at hcore ⊢; imodintro
  iintro %tid %callers %caller_fr %nb %ub %caller_ret_ptr %st %up %callee_fr %ret_ptr %arg_ptrs %args %callee_ret_ty %hp
  iintro ⟨⟨%hargs_p, Hshr, #Hinb, Ha, #Hhi_new⟩, Hpool⟩ Hret_fr Hargs_fr HdstU Hcont
  iapply hcore $$ %tid %callers %caller_fr %nb %ub %caller_ret_ptr %st %up %callee_fr %ret_ptr %arg_ptrs %args %callee_ret_ty [] [Hshr Ha Hpool] Hret_fr Hargs_fr HdstU [Hcont]
  · ipureintro; exact hp
  · isplitr; { ipureintro; exact hargs_p }; isplitl [Hshr]; { iexact Hshr }; isplitr; { iexact Hinb }; isplitl [Ha]; { iexact Ha }; isplitr; { iexact Hhi_new }; isplitr; { itrivial }; iexact Hpool
  · iintro %rv %cth %hjmp ⟨Hshr', _, ⟨Hhi_old, Ha_new⟩, Hpool'⟩ Hpts
    iapply Hcont $$ [] [Hhi_old Hshr' Ha_new Hpool'] Hpts; { ipureintro; exact hjmp }
    dsimp only [cellReplaceAuthSpec, mkUnsyncLFnSpec]; isplitl [Hhi_old Hshr' Ha_new]; { iframe Hhi_old Hshr' Hinb Ha_new }; iexact Hpool'

/-- `wpWith`-coupled `lfn_wp` for `core::cell::Cell<T>::replace(&self, val) -> T`. -/
theorem cellReplace_wp_lfn_wp (hwide : Target.WidePtrWf T) (H_T : HiTyRel T GF Eff₀ pc) [HiCopy H_T]
    (cellSem : SemTyInterp T GF pc) (br : CellSemBridge pc H_T.semInterp cellSem)
    (cellPt ucPt : PointeeInfo) (hCellPt : cellPt.layout = .Sized br.sz br.al) (hUcPt : ucPt.layout = .Sized br.sz br.al) (hUcInh : ucPt.inhabited = true)
    {Eff : _root_.ITree.Effect.{0}} [CellE H_T.HiTy -< Eff] (MSpecs : MagicSpecs GF Eff) (hsub : ∀ γt, CellMagicSub H_T γt MSpecs)
    (TermPost : TerminationInfo → IProp GF) (func ucGetFn : Function) (ucGetName : FnName)
    (ret a0 a1 t_raw t_uc uc0 : LocalName) (b0 b1 b_ret : BbName) (bu : Option BbName) (b1_stmts : List Statement)
    (retagRet : Bool) (Φ : H_T.HiTy → IProp GF) (p : MrPlace) (q : Qp) (a : _root_.Aeneas.ITree.CellId) (γ_na : GName) (u : LLBCVal) (x_new : H_T.HiTy) (mv_new : MrValue)
    (hp_pos : 0 < p.ptr.thin_pointer.addr) (hp_align : br.al.isAligned p.ptr.thin_pointer.addr = true)
    (hp_inb : SpecInt.inBounds p.ptr.thin_pointer.addr .Unsigned (Target.ptrSize T) = true) (hsz_inb : SpecInt.inBounds br.sz.bytes .Signed (Target.ptrSize T) = true)
    (hwf : func.Wf T pc.env.prog) (hargs : func.args = [a0, a1]) (hret : func.ret = ret) (hstart : func.start = b0)
    (hdist : t_raw ≠ ret ∧ t_raw ≠ a0 ∧ t_raw ≠ a1 ∧ t_uc ≠ ret ∧ t_uc ≠ a0 ∧ t_uc ≠ a1 ∧ t_raw ≠ t_uc)
    (hfret : func.locals.get ret = some H_T.semInterp.resolvedTy.ty) (hfa0 : func.locals.get a0 = some (.Ptr (.Ref .Immutable cellPt)))
    (hfa1 : func.locals.get a1 = some H_T.semInterp.resolvedTy.ty)
    (hfraw : func.locals.get t_raw = some (.Ptr (.Raw .None))) (hfuc : func.locals.get t_uc = some (.Ptr (.Ref .Immutable ucPt)))
    (hbb0 : func.blocks.get b0 = some ⟨[.Validate (.Local a0) true, .Validate (.Local a1) true, .StorageLive t_raw, .StorageLive t_uc,
      .Assign (.Local t_uc) (.AddrOf (.Field (.Deref (.Load (.Local a0)) cellSem.resolvedTy.ty) 0) (.Ref .Immutable ucPt))],
      .Call (.Constant (.FnPointer ucGetName) (.Ptr .FnPtr)) func.calling_convention [.InPlace (.Local t_uc)] (.Local t_raw) (some b1) bu, .Regular⟩)
    (hbb1 : func.blocks.get b1 = some ⟨b1_stmts, .Goto b_ret, .Regular⟩) (hb1 : b1_stmts = [] ∨ b1_stmts = [.Validate (.Local t_raw) false])
    (hbbret : func.blocks.get b_ret = some ⟨[.StorageDead t_uc,
      .Assign (.Local ret) (.Load (.Deref (.Load (.Local t_raw)) H_T.semInterp.resolvedTy.ty))] ++
      (if retagRet then [.Validate (.Local ret) false] else []) ++
      [.Assign (.Deref (.Load (.Local t_raw)) H_T.semInterp.resolvedTy.ty) (.Load (.Local a1)), .StorageDead t_raw], .Return, .Regular⟩)
    (ucGetPtr : ThinPointer (BasicProvenance Unit)) (hUgPtr : pc.env.fn_ptrs.get ucGetName = some ucGetPtr)
    (hUgFrom : (pc.env.fnFromPtr (.Ptr (ucGetPtr.widen none))).run = .ret (.ok ucGetFn))
    (hUgWf : Function.Wf T ucGetFn pc.env.prog) (hUgLoc : ucGetFn.localsValidSize T = true) (hUgConv : func.calling_convention = ucGetFn.calling_convention)
    (hUgRet : ucGetFn.locals.get ucGetFn.ret = some (.Ptr (.Raw .None))) (hUgArgs : ucGetFn.args = [uc0]) (hUgA0 : ucGetFn.locals.get uc0 = some (.Ptr (.Ref .Immutable ucPt)))
    (hUgSpec : ∀ γt F_all x1, ↑unsyncN ⊆ F_all → ⊢@{IProp GF} live_fn_spec pc.env TermPost ucGetFn
      (fun args => iprop(⌜args = [(.Ptr p.ptr, .Ptr (.Ref .Immutable ucPt))]⌝ ∗ (cellHiTyRelWithSem H_T cellSem br).shrHiPlace γt q p a γ_na u ∗ cellLogicalAuth H_T γt a x1 ∗ NaPool γt F_all ∗ live_place_inbounds T p br.sz))
      (fun rv => iprop(⌜rv = .Ptr p.ptr⌝ ∗ (cellHiTyRelWithSem H_T cellSem br).shrHiPlace γt q p a γ_na u ∗ cellLogicalAuth H_T γt a x1 ∗ NaPool γt F_all ∗ live_place_inbounds T p br.sz))) :
    ⊢@{IProp GF} lfn_wp pc TermPost func (cellReplaceWpSpec H_T cellSem br cellPt MSpecs TermPost Φ p q a γ_na u x_new mv_new) := by
  refine lfn_wp_of_pool_sub pc TermPost func _ _ ?_; intro γt F_all hunsync
  unfold live_fn_spec live_fn_wp; dsimp only [cellReplaceWpSpec, mkUnsyncLFnSpec]; imodintro
  iintro %tid %callers %caller_fr %nb %ub %caller_ret_ptr %st %up %callee_fr %ret_ptr %arg_ptrs %args %callee_ret_ty %hp
  iintro ⟨⟨%hargs_p, Hshr, #Hinb, #Hhi_new, Hwp⟩, Hpool⟩ Hret_fr Hargs_fr HdstU Hcont
  iapply threadWP_fupd; imod (wpWith_cell_replace_itree_unpack_step1 H_T γt (hsub γt) a x_new Φ) $$ Hwp with ⟨%x1, Ha1, Hk1⟩; imodintro
  let K : IProp GF := iprop(cellLogicalAuth H_T γt a x1 ={⊤}=∗ ∃ x2 : H_T.HiTy, cellLogicalAuth H_T γt a x2 ∗ (cellLogicalAuth H_T γt a x_new ={⊤}=∗ |={⊤}=> Φ x1))
  have hcore := cellReplace_core_live_fn_spec hwide H_T cellSem br cellPt ucPt hCellPt hUcPt hUcInh TermPost func ucGetFn ucGetName
    ret a0 a1 t_raw t_uc uc0 b0 b1 b_ret bu b1_stmts retagRet γt F_all hunsync p q a γ_na u x1 x_new mv_new K
    (fun rv => iprop(H_T.hiOwnVal γt x1 rv ∗ Φ x1))
    (fun rv => by
      iintro ⟨Hk1, #Hhi, Ha1⟩; imod Hk1 $$ Ha1 with ⟨%x2, Ha2, Hk2⟩; imodintro; iexists x2; isplitl [Ha2]; { iexact Ha2 }
      iintro Ha_new; imod Hk2 $$ Ha_new with HΦ'; imod HΦ' with HΦ; imodintro; iframe Hhi HΦ)
    hp_pos hp_align hp_inb hsz_inb hwf hargs hret hstart hdist hfret hfa0 hfa1 hfraw hfuc hbb0 hbb1 hb1 hbbret
    ucGetPtr hUgPtr hUgFrom hUgWf hUgLoc hUgConv hUgRet hUgArgs hUgA0 (hUgSpec γt F_all x1 hunsync)
  unfold live_fn_spec live_fn_wp at hcore
  iapply hcore $$ %tid %callers %caller_fr %nb %ub %caller_ret_ptr %st %up %callee_fr %ret_ptr %arg_ptrs %args %callee_ret_ty [] [Hshr Ha1 Hk1 Hpool] Hret_fr Hargs_fr HdstU [Hcont]
  · ipureintro; exact hp
  · isplitr; { ipureintro; exact hargs_p }; isplitl [Hshr]; { iexact Hshr }; isplitr; { iexact Hinb }; isplitl [Ha1]; { iexact Ha1 }; isplitr; { iexact Hhi_new }; isplitl [Hk1]; { iexact Hk1 }; iexact Hpool
  · iintro %rv %cth %hjmp ⟨Hshr', _, ⟨Hhi1, HΦ⟩, Hpool'⟩ Hpts
    iapply Hcont $$ [] [Hhi1 Hshr' HΦ Hpool'] Hpts; { ipureintro; exact hjmp }
    isplitl [Hhi1 Hshr' HΦ]; { iexists x1; iframe Hhi1 Hshr' Hinb HΦ }; iexact Hpool'

/-! ### 3.5 `Cell::get_mut` & `Cell::into_inner` (`[HiCopy H_T]`) -/

/-- Direct `liveMutRefD`-indexed `LFnSpec` for `Cell<T>::get_mut(&mut self) -> &mut T`. -/
noncomputable def cellGetMutSpec (H_T : HiTyRel T GF Eff₀ pc)
    (cellSem : SemTyInterp T GF pc) (br : CellSemBridge pc H_T.semInterp cellSem)
    (cellPt : PointeeInfo) (p : MrPlace) (mv_old : MrValue) (Back : MrValue → IProp GF) : LFnSpec GF :=
  mkUnsyncLFnSpec
    (fun _ args => iprop(⌜args = [(.Ptr p.ptr, .Ptr (.Ref .Mutable cellPt))] ∧
        p.aligned = true ∧ p.ptr.metadata = none ∧ br.al.isAligned p.ptr.thin_pointer.addr = true⌝ ∗
      liveMutRefD T pc.env cellSem.resolvedTy.ty br.sz p (.Tuple [.Tuple [mv_old]]) Back))
    (fun _ rv => iprop(⌜rv = .Ptr p.ptr⌝ ∗
      liveMutRefD T pc.env H_T.semInterp.resolvedTy.ty br.sz p mv_old (fun mv_new => Back (.Tuple [.Tuple [mv_new]]))))

/-- `wpWith`-coupled `LFnSpec` for `Cell<T>::get_mut(&mut self) -> &mut T` over `cellMagicSpecs`
    and `ownHiPlace`. -/
noncomputable def cellGetMutWpSpec (H_T : HiTyRel T GF Eff₀ pc) [HiCopy H_T]
    (cellSem : SemTyInterp T GF pc) (br : CellSemBridge pc H_T.semInterp cellSem)
    (cellPt : PointeeInfo) {Eff : _root_.ITree.Effect.{0}} [CellE H_T.HiTy -< Eff] (MSpecs : MagicSpecs GF Eff)
    (TermPost : TerminationInfo → IProp GF) {β : Type} (f : H_T.HiTy → H_T.HiTy × β) (Φ : β → IProp GF)
    (p : MrPlace) (v : LLBCVal) : LFnSpec GF :=
  mkUnsyncLFnSpec
    (fun γt args => iprop(∃ (a : _root_.Aeneas.ITree.CellId),
      ⌜args = [(.Ptr p.ptr, .Ptr (.Ref .Mutable cellPt))] ∧
        p.aligned = true ∧ p.ptr.metadata = none ∧ br.al.isAligned p.ptr.thin_pointer.addr = true⌝ ∗
      (cellHiTyRelWithSem H_T cellSem br).ownHiPlace γt p a v ∗ live_place_inbounds T p br.sz ∗
      wpWith MSpecs ⊤ TermPost (cell_get_mut_itree (Eff := Eff) a f) Φ))
    (fun γt rv => iprop(∃ (a : _root_.Aeneas.ITree.CellId) (x_old : H_T.HiTy) (mv_old : MrValue),
      ⌜rv = .Ptr p.ptr⌝ ∗ H_T.hiOwnVal γt x_old mv_old ∗
      liveMutRefD T pc.env H_T.semInterp.resolvedTy.ty br.sz p mv_old
        (fun mv_new => iprop(H_T.hiOwnVal γt (f x_old).1 mv_new -∗
          |={⊤}=> ∃ v_new, (cellHiTyRelWithSem H_T cellSem br).ownHiPlace γt p a v_new ∗
            live_place_inbounds T p br.sz ∗ Φ (f x_old).2))))

private theorem ptrSize_pos_of_inBounds {T : Type} [Target T] {addr : Int}
    (h : SpecInt.inBounds addr .Unsigned (Target.ptrSize T) = true) : 0 < (Target.ptrSize T).raw := by
  unfold SpecInt.inBounds SpecInt.bringInBounds at h
  cases hz : (Target.ptrSize T).isZero
  · simp only [Size.isZero, beq_eq_false_iff_ne] at hz; omega
  · rw [hz] at h; cases h

private theorem cell_uc_lay {T : Type} [Target T] {hlc : HasLC} {GF : BundledGFunctors} [InvGS_gen hlc GF]
    [BasicMemGS T GF] [LLBCBaseGS GF] {Eff₀ : _root_.ITree.Effect.{0}} {pc : ProgCtx T}
    (H_T : HiTyRel T GF Eff₀ pc) (cellSem : SemTyInterp T GF pc) (br : CellSemBridge pc H_T.semInterp cellSem) :
    br.ucTy.layout? T = some (.Sized br.sz br.al) := by
  rw [br.hUcTy]; unfold Ty.layout?; rw [br.hUcHead]

omit [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF] [CellLibGS GF] in
/-- View-shift bridge turning `(ownHiPlace ∗ cellLogicalAuth a x_old ∗ live_place_inbounds)`
    into `liveMutRefD` over `cellSem.resolvedTy.ty`, ready for `cellGetMutSpec`. -/
theorem cell_get_mut_mutRef_of_ownHiPlace [CellLibGS GF]
    (H_T : HiTyRel T GF Eff₀ pc) [HiCopy H_T]
    (cellSem : SemTyInterp T GF pc) (br : CellSemBridge pc H_T.semInterp cellSem)
    (γt : LLBCThreadId) (p : MrPlace) (a : _root_.Aeneas.ITree.CellId) (x_old : H_T.HiTy) (v : LLBCVal)
    (hp_meta : p.ptr.metadata = none) (hp_align : br.al.isAligned p.ptr.thin_pointer.addr = true) :
    (cellHiTyRelWithSem H_T cellSem br).ownHiPlace γt p a v ∗ cellLogicalAuth H_T γt a x_old ∗ live_place_inbounds T p br.sz ⊢@{IProp GF}
      ∃ mv_old : MrValue,
        ⌜∀ cid bs, v = .tuple [.unsafeCell cid bs] → OptionT.run (H_T.semInterp.resolvedTy.ty.decode T bs) = Specr.ITree.ret (some mv_old)⌝ ∗
        H_T.hiOwnVal γt x_old mv_old ∗
        liveMutRefD T pc.env cellSem.resolvedTy.ty br.sz p (.Tuple [.Tuple [mv_old]])
          (fun mv_cell_new => iprop(∃ mv_new : MrValue, ⌜mv_cell_new = .Tuple [.Tuple [mv_new]]⌝ ∗
            (∀ x_new, H_T.hiOwnVal γt x_new mv_new ==∗
              ∃ v_new : LLBCVal, (cellHiTyRelWithSem H_T cellSem br).ownHiPlace γt p a v_new ∗ cellLogicalAuth H_T γt a x_new ∗ live_place_inbounds T p br.sz))) := by
  have hlay_in : H_T.semInterp.resolvedTy.ty.layout? T = some (.Sized br.sz br.al) := br.hInnerLay ▸ H_T.semInterp.tyWf.layout_eq
  have hUcLay : br.ucTy.layout? T = some (.Sized br.sz br.al) := cell_uc_lay H_T cellSem br
  iintro ⟨Hown, Ha, #Hinb⟩
  icases cell_get_mut_acc_withSem H_T cellSem br γt p a x_old v $$ [Hown Ha] with ⟨%mv_old, %hdec_v, Hpts_in, _, #Hhi_old, Hclose⟩; { iframe Hown Ha }
  ihave Hpts_uc := (cell_tuple1_zero_pts_iff pc.env p (.own 1) mv_old H_T.semInterp.resolvedTy.ty br.ucTy br.ucHead br.sz br.al br.hUcTy hlay_in hUcLay hp_align hp_meta).mpr $$ Hpts_in
  ihave Hpts_cell := (cell_tuple1_zero_pts_iff pc.env p (.own 1) (.Tuple [mv_old]) br.ucTy cellSem.resolvedTy.ty br.cellHead br.sz br.al br.hCellTy hUcLay br.hCellLay hp_align hp_meta).mpr $$ Hpts_uc
  iexists mv_old; isplitr; { ipureintro; exact hdec_v }; isplitr; { iexact Hhi_old }
  iapply liveMutRefD_pack; isplitl [Hpts_cell]; { iexact Hpts_cell }; isplitr; { iexact Hinb }
  iintro %mv_cell_new ⟨Hpts_cell', _⟩
  icases live_place_pts_decode pc.env p (.own 1) mv_cell_new cellSem.resolvedTy.ty $$ Hpts_cell' with ⟨%bs, %hdec_cell, Hraw, #Hv_cell⟩
  icases live_place_pts_raw_extract_layout pc.env p (.own 1) bs cellSem.resolvedTy.ty $$ Hraw with ⟨%sz', %al', %hlay_r, Hraw⟩
  have hsz' : sz' = br.sz := by have h := hlay_r.1; rw [br.hCellLay] at h; cases h; rfl
  have hlen : bs.length = br.sz.bytesNat := hsz' ▸ hlay_r.2.2.2.2
  rw [br.hCellTy] at hdec_cell
  obtain ⟨mv_uc, rfl, hdec_uc⟩ := (tuple1_zero_decode_exists_iff br.ucTy br.cellHead br.sz br.al br.hCellHead hUcLay bs hlen mv_cell_new).mp hdec_cell
  rw [br.hUcTy] at hdec_uc
  obtain ⟨mv_new, rfl, hdec_in⟩ := (tuple1_zero_decode_exists_iff H_T.semInterp.resolvedTy.ty br.ucHead br.sz br.al br.hUcHead hlay_in bs hlen mv_uc).mp hdec_uc
  have hv_in : val_valid T pc.env (.Tuple [.Tuple [mv_new]]) cellSem.resolvedTy.ty ⊢@{IProp GF} val_valid T pc.env mv_new H_T.semInterp.resolvedTy.ty := by
    refine BI.Entails.trans (Q := val_valid T pc.env (.Tuple [mv_new]) br.ucTy) ?_ ?_
    · rw [br.hCellTy]; exact (tuple1_zero_val_valid_iff pc.env (.Tuple [mv_new]) br.ucTy br.cellHead).mp
    · rw [br.hUcTy]; exact (tuple1_zero_val_valid_iff pc.env mv_new H_T.semInterp.resolvedTy.ty br.ucHead).mp
  ihave #Hv_in := hv_in $$ Hv_cell
  ihave Hraw_in := (live_place_pts_raw_layout_congr pc.env p (.own 1) bs (br.hCellLay.trans hlay_in.symm)).mp $$ Hraw
  ihave Hpts_in := (live_place_pts_of_decode pc.env p (.own 1) mv_new bs H_T.semInterp.resolvedTy.ty hdec_in) $$ Hraw_in Hv_in
  imodintro; iexists mv_new; isplitr; { ipureintro; rfl }
  iintro %x_new #Hhi_new; ihave Hcl := Hclose $$ %mv_new %x_new Hpts_in Hhi_new; imod Hcl with ⟨%v_new, Hown_new, Ha_new⟩
  imodintro; iexists v_new; iframe Hown_new Ha_new Hinb

omit [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF] [CellLibGS GF] in
private theorem cell_ownHiPlace_agree_hiOwnVal [CellLibGS GF]
    (H_T : HiTyRel T GF Eff₀ pc) [HiCopy H_T]
    (cellSem : SemTyInterp T GF pc) (br : CellSemBridge pc H_T.semInterp cellSem)
    (γt : LLBCThreadId) (p : MrPlace) (a : _root_.Aeneas.ITree.CellId) (x : H_T.HiTy) (v : LLBCVal) :
    (cellHiTyRelWithSem H_T cellSem br).ownHiPlace γt p a v ∗ cellLogicalAuth H_T γt a x ⊢@{IProp GF}
      ∃ mv : MrValue,
        ⌜∃ cid bs, v = .tuple [.unsafeCell cid bs] ∧ OptionT.run (H_T.semInterp.resolvedTy.ty.decode T bs) = Specr.ITree.ret (some mv)⌝ ∗
        H_T.hiOwnVal γt x mv ∗
        (cellHiTyRelWithSem H_T cellSem br).ownHiPlace γt p a v ∗ cellLogicalAuth H_T γt a x := by
  unfold HiTyRel.ownHiPlace
  cases v with
  | tuple fs =>
    rcases fs with _ | ⟨f, _ | _⟩
    · simp only [cellHiTyRelWithSem, cellOwnRel]; iintro ⟨⟨%hf, _⟩, _⟩; cases hf
    · cases f with
      | unsafeCell cid bs =>
        dsimp only [cellHiTyRelWithSem, cellOwnRel, cellPayload]
        iintro ⟨⟨⟨%hlen, %x_r, %mv, %hdec, #Hval, Hfrag, #Hhi_r, Hcval⟩, Hpl⟩, Hauth_l⟩
        icases cellLogical_agree_eq H_T γt a x mv $$ Hauth_l Hcval with ⟨Hghost_l, Hcval', #Hhi_l⟩
        iexists mv; isplitr; { ipureintro; exact ⟨cid, bs, rfl, hdec⟩ }; isplitr; { iexact Hhi_l }; isplitl [Hfrag Hcval' Hpl]
        · isplitr [Hpl]; { isplitr; { ipureintro; exact hlen }; iexists x_r, mv; isplitr; { ipureintro; exact hdec }; isplitr; { iexact Hval }; isplitl [Hfrag]; { iexact Hfrag }; isplitr; { iexact Hhi_r }; iexact Hcval' }; iexact Hpl
        · unfold cellLogicalAuth; iexists mv; iframe Hghost_l Hhi_l
      | _ => simp only [cellHiTyRelWithSem, cellOwnRel]; iintro ⟨⟨%hf, _⟩, _⟩; cases hf
    · simp only [cellHiTyRelWithSem, cellOwnRel]; iintro ⟨⟨%hf, _⟩, _⟩; cases hf
  | _ => simp only [cellHiTyRelWithSem, cellOwnRel]; iintro ⟨⟨%hf, _⟩, _⟩; cases hf

/-- Lift `cellGetMutSpec` to `cellGetMutWpSpec` over `cell_get_mut_itree` and `ownHiPlace`. -/
theorem cellGetMut_wp_lfn_wp_of_mutRef (H_T : HiTyRel T GF Eff₀ pc) [HiCopy H_T]
    (cellSem : SemTyInterp T GF pc) (br : CellSemBridge pc H_T.semInterp cellSem)
    (cellPt : PointeeInfo) {Eff : _root_.ITree.Effect.{0}} [CellE H_T.HiTy -< Eff]
    (MSpecs : MagicSpecs GF Eff) (hsub : ∀ γt, CellMagicSub H_T γt MSpecs) (TermPost : TerminationInfo → IProp GF)
    {β : Type} (func : Function) (f : H_T.HiTy → H_T.HiTy × β) (Φ : β → IProp GF)
    (p : MrPlace) (v : LLBCVal)
    (hmut : ∀ mv_old Back, ⊢@{IProp GF} lfn_wp pc TermPost func (cellGetMutSpec H_T cellSem br cellPt p mv_old Back)) :
    ⊢@{IProp GF} lfn_wp pc TermPost func (cellGetMutWpSpec H_T cellSem br cellPt MSpecs TermPost f Φ p v) := by
  unfold lfn_wp live_fn_wp
  iintro %γt %F_all %tid %callers %caller_fr %nb %ub %caller_ret_ptr %st %up %callee_fr %ret_ptr %arg_ptrs %args %callee_ret_ty %hp
  dsimp only [cellGetMutWpSpec, mkUnsyncLFnSpec]
  iintro ⟨⟨⟨%a, %hargs, Hown, #Hinb, Hwp⟩, HpoolU⟩, Hpool⟩ Hret Hargs Hdst Hcont
  iapply threadWP_fupd
  have hwp_eq : cell_get_mut_itree (Eff := Eff) a f =
      (cell_get_itree (Eff := Eff) a >>= fun x_old =>
        cell_set_itree (Eff := Eff) a (f x_old).1 >>= fun () => pure (f x_old).2) := rfl
  irevert Hwp; rw [hwp_eq, wpWith_bind_eq]; iintro Hwp
  imod (wpWith_cell_get_itree_unpack H_T γt (hsub γt) a _) $$ Hwp with ⟨%x_old, Ha_old, Hk1⟩
  icases cell_ownHiPlace_agree_hiOwnVal H_T cellSem br γt p a x_old v $$ [Hown Ha_old] with ⟨%mv_old0, %⟨cid_v, bs_v, hv_eq, hdec0⟩, #Hhi_old, Hown, Ha_old⟩; { iframe Hown Ha_old }
  imod Hk1 $$ Ha_old with Hset
  have hset_w : wpWith MSpecs ⊤ TermPost (cell_set_itree (Eff := Eff) a (f x_old).1 >>= fun () => pure (f x_old).2) Φ ⊢@{IProp GF}
      wpWith MSpecs ⊤ TermPost (cell_set_itree (Eff := Eff) a (f x_old).1) (fun () => wpWith MSpecs ⊤ TermPost (pure (f x_old).2) Φ) := by rw [wpWith_bind_eq]
  ihave Hset' := hset_w $$ Hset
  imod (wpWith_cell_set_itree_unpack H_T γt (hsub γt) a (f x_old).1 _) $$ Hset' with ⟨%x_old', Ha_old', Hk2⟩
  icases cell_get_mut_mutRef_of_ownHiPlace H_T cellSem br γt p a x_old' v hargs.2.2.1 hargs.2.2.2 $$ [Hown Ha_old'] with ⟨%mv_old, %hdec_v, _, Hmut⟩; { iframe Hown Ha_old' Hinb }
  have hmv_old_eq : mv_old = mv_old0 := by
    have heq := (hdec_v cid_v bs_v hv_eq).symm.trans hdec0
    cases Option.some.inj (Specr.ITree.ret.inj heq); rfl
  subst hmv_old_eq
  imodintro
  let Back : MrValue → IProp GF := fun mv_cell_new =>
    iprop(∃ mv_new : MrValue, ⌜mv_cell_new = .Tuple [.Tuple [mv_new]]⌝ ∗
      (∀ x_new, H_T.hiOwnVal γt x_new mv_new ==∗
        ∃ v_new : LLBCVal, (cellHiTyRelWithSem H_T cellSem br).ownHiPlace γt p a v_new ∗ cellLogicalAuth H_T γt a x_new ∗ live_place_inbounds T p br.sz))
  have hspec := hmut mv_old Back; unfold lfn_wp live_fn_wp at hspec
  iapply hspec $$ %γt %F_all %tid %callers %caller_fr %nb %ub %caller_ret_ptr %st %up %callee_fr %ret_ptr %arg_ptrs %args %callee_ret_ty [] [Hmut HpoolU Hpool] Hret Hargs Hdst [Hk2 Hcont]
  · ipureintro; exact hp
  · dsimp only [cellGetMutSpec, mkUnsyncLFnSpec]; isplitr [Hpool]; { isplitr [HpoolU]; { isplitr; { ipureintro; exact hargs }; iexact Hmut }; iexact HpoolU }; iexact Hpool
  · iintro %rv %cth %hjmp Hpost Hpts; iunfold cellGetMutSpec at Hpost; iunfold mkUnsyncLFnSpec at Hpost
    icases Hpost with ⟨⟨⟨%hrv, Hmut'⟩, HpoolU'⟩, Hpool'⟩
    iunfold liveMutRefD at Hmut'; iunfold mutRefHandle at Hmut'; icases Hmut' with ⟨⟨Hpts_in, #Hinb_in⟩, Hbk⟩
    iapply Hcont $$ [] [Hpts_in Hbk Hk2 HpoolU' Hpool'] Hpts
    · ipureintro; exact hjmp
    · isplitr [Hpool']
      · isplitr [HpoolU']
        · iexists a, x_old, mv_old; isplitr; { ipureintro; exact hrv }; isplitr; { iexact Hhi_old }
          iapply liveMutRefD_pack; isplitl [Hpts_in]; { iexact Hpts_in }; isplitr; { iexact Hinb_in }
          iintro %mv_new ⟨Hpts_new, _⟩; imodintro; iintro #Hhi_new
          ihave Hbk1 := Hbk $$ %mv_new [Hpts_new]; { isplitl [Hpts_new]; { iexact Hpts_new }; iexact Hinb_in }
          imod Hbk1 with ⟨%mv_new', %heq, Hcl⟩
          have hmv_eq : mv_new = mv_new' := by cases heq with | refl => rfl
          subst hmv_eq
          let x_next := (f x_old).1
          ihave Hcl1 := Hcl $$ %x_next Hhi_new; imod Hcl1 with ⟨%v_new, Hown_new, Ha_new, #Hinb'⟩
          imod Hk2 $$ Ha_new with Hwp_pure; irevert Hwp_pure; rw [wpWith_pure]; iintro Hwp_pure; imod Hwp_pure with HΦ
          imodintro; iexists v_new; iframe Hown_new Hinb' HΦ
        · iexact HpoolU'
      · iexact Hpool'

omit [CellLibGS GF] in
private theorem cell_wp_assign_mut_uc_ref_of_mutRef (hwide : Target.WidePtrWf T) (H_T : HiTyRel T GF Eff₀ pc)
    (cellSem : SemTyInterp T GF pc) (br : CellSemBridge pc H_T.semInterp cellSem)
    (cellPt ucPt : PointeeInfo) (hCellPt : cellPt.layout = .Sized br.sz br.al) (hUcPt : ucPt.layout = .Sized br.sz br.al) (hUcInh : ucPt.inhabited = true)
    (TermPost : TerminationInfo → IProp GF) (tid : ThreadId) (exits : BbName → Thread (BasicMem T) → IProp GF)
    (callers : SpecList (StackFrame (BasicMem T))) (fr : StackFrame (BasicMem T)) (up : SpecList (ThinPointer (BasicProvenance Unit))) (blk : BasicBlock)
    (dst src : LocalName) (dst_ptr src_ptr : ThinPointer (BasicProvenance Unit)) (p : MrPlace) (mv_old : MrValue) (Back : MrValue → IProp GF)
    (hp_al : p.aligned = true) (hp_meta : p.ptr.metadata = none) (hp_pos : 0 < p.ptr.thin_pointer.addr) (hp_align : br.al.isAligned p.ptr.thin_pointer.addr = true)
    (hp_inb : SpecInt.inBounds p.ptr.thin_pointer.addr .Unsigned (Target.ptrSize T) = true) (hsz_inb : SpecInt.inBounds br.sz.bytes .Signed (Target.ptrSize T) = true)
    (hblk : fr.func.blocks.get fr.next_block = some blk) (hne : (fr.next_stmt == blk.statements.len) = false)
    (hstmt : blk.statements.indexAtM fr.next_stmt = .ret (.Assign (.Local dst) (.AddrOf (.Field (.Deref (.Load (.Local src)) cellSem.resolvedTy.ty) 0) (.Ref .Mutable ucPt))))
    (hfdst : fr.func.locals.get dst = some (.Ptr (.Ref .Mutable ucPt))) (hdst : fr.locals.get dst = some dst_ptr)
    (hfsrc : fr.func.locals.get src = some (.Ptr (.Ref .Mutable cellPt))) (hsrc : fr.locals.get src = some src_ptr)
    (hwf_uc : (Ty.Ptr (.Ref .Mutable ucPt)).Wf T pc.env.prog) (hwf_cell : (Ty.Ptr (.Ref .Mutable cellPt)).Wf T pc.env.prog) :
    ▷ (live_place_pts_uninit T pc.env { ptr := dst_ptr.widen none, aligned := true } (.own 1) (.Ptr (.Ref .Mutable ucPt)) ∗
      live_place_pts T pc.env { ptr := src_ptr.widen none, aligned := true } (.own 1) (.Ptr p.ptr) (.Ptr (.Ref .Mutable cellPt)) ∗
      liveMutRefD T pc.env cellSem.resolvedTy.ty br.sz p (.Tuple [.Tuple [mv_old]]) Back ∗
      (live_place_pts T pc.env { ptr := dst_ptr.widen none, aligned := true } (.own 1) (.Ptr p.ptr) (.Ptr (.Ref .Mutable ucPt)) -∗
        live_place_pts T pc.env { ptr := src_ptr.widen none, aligned := true } (.own 1) (.Ptr p.ptr) (.Ptr (.Ref .Mutable cellPt)) -∗
        liveMutRefD T pc.env br.ucTy br.sz p (.Tuple [mv_old]) (fun w => Back (.Tuple [w])) -∗
        cfg_region_wp pc.env TermPost tid exits { stack := callers ++ [{ fr with next_stmt := fr.next_stmt + 1 }], state := .Enabled, unwind_payloads := up })) ⊢
      cfg_region_wp pc.env TermPost tid exits { stack := callers ++ [fr], state := .Enabled, unwind_payloads := up } := by
  let th0 : Thread (BasicMem T) := { stack := callers ++ [fr], state := .Enabled, unwind_payloads := up }
  have hUcLay := cell_uc_lay H_T cellSem br
  have hcell_ret := Ty.layout_eq_ret_of_layout? T _ _ br.hCellLay; have huc_ret := Ty.layout_eq_ret_of_layout? T _ _ hUcLay
  have hal_cell : pc.env.computeAlign cellPt.layout p.ptr.metadata = .ret br.al := by rw [hCellPt, hp_meta]; rfl
  have hsz_cell : pc.env.computeSize cellPt.layout p.ptr.metadata = .ret br.sz := by rw [hCellPt, hp_meta]; rfl
  have hal_uc : pc.env.computeAlign ucPt.layout p.ptr.metadata = .ret br.al := by rw [hUcPt, hp_meta]; rfl
  have hsz_uc : pc.env.computeSize ucPt.layout p.ptr.metadata = .ret br.sz := by rw [hUcPt, hp_meta]; rfl
  have hmk_uc : (PtrType.Ref .Mutable ucPt).metaKind = .None := by simp [PtrType.metaKind, LayoutStrategy.metaKind, hUcPt]
  have hz_inb := cell_zero_inBounds_signed (T := T) (ptrSize_pos_of_inBounds hp_inb)
  have hval_uc : ⊢@{IProp GF} ptr_valid T pc.env p.ptr (.Ref .Mutable ucPt) := by
    unfold ptr_valid PtrType.safePointee; isplitr; { ipureintro; exact hp_inb }; isplitr; { ipureintro; rw [hmk_uc, hp_meta]; trivial }
    iexists br.sz, br.al; ipureintro; exact ⟨hsz_uc, hal_uc, hsz_inb, Int.ne_of_gt hp_pos, hp_align, hUcInh⟩
  have hoff_p : ({ p with ptr := if !LayoutStrategy.isSized (.Sized br.sz br.al) then ({ addr := p.ptr.thin_pointer.addr + Size.ZERO.bytes, provenance := p.ptr.thin_pointer.provenance } : ThinPointer (BasicProvenance Unit)).widen p.ptr.metadata else ({ addr := p.ptr.thin_pointer.addr + Size.ZERO.bytes, provenance := p.ptr.thin_pointer.provenance } : ThinPointer (BasicProvenance Unit)).widen none } : MrPlace) = p := by
    rcases p with ⟨⟨tp, md⟩, alg⟩; dsimp only at hp_meta ⊢; subst hp_meta; cases tp; simp [Size.ZERO, Size.bytes, ThinPointer.widen]
  have hp_eq : ({ ptr := p.ptr, aligned := br.al.isAligned p.ptr.thin_pointer.addr } : MrPlace) = p := by rcases p with ⟨ptr, alg⟩; dsimp only at hp_al hp_align ⊢; rw [hp_al, hp_align]
  refine live_wp_assign_place_uninit pc.env TermPost tid exits callers fr up blk (.Local dst) (.AddrOf (.Field (.Deref (.Load (.Local src)) cellSem.resolvedTy.ty) 0) (.Ref .Mutable ucPt)) _ hblk hne hstmt ?_
  iintro ⟨HunD, Hsrc, Hmut, Hk⟩; iunfold liveMutRefD at Hmut; iunfold mutRefHandle at Hmut; icases Hmut with ⟨⟨Hpts_cell, #Hinb⟩, Hback⟩
  have hvs_c : iprop(live_place_pts T pc.env p (.own 1) (.Tuple [.Tuple [mv_old]]) cellSem.resolvedTy.ty ∗ live_place_inbounds T p br.sz) ⊢@{IProp GF}
      |={⊤}=> ∃ dq : DFrac, ptr_inbounds_alive T p.ptr.thin_pointer br.sz.bytes dq ∗
        (ptr_inbounds_alive T p.ptr.thin_pointer br.sz.bytes dq ={⊤}=∗ live_place_pts T pc.env p (.own 1) (.Tuple [.Tuple [mv_old]]) cellSem.resolvedTy.ty ∗ live_place_inbounds T p br.sz) := by
    iintro ⟨Hpts, #Hi⟩; icases ptr_inbounds_alive_of_live_place_pts_sized pc.env p (.own 1) (.Tuple [.Tuple [mv_old]]) cellSem.resolvedTy.ty br.sz br.al br.hCellLay $$ [Hpts] with ⟨%dq, Hpi, Hcl⟩; { iframe Hpts Hi }
    imodintro; iexists dq; isplitl [Hpi]; { iexact Hpi }; iintro Hpi'; imodintro; ihave Hpts' := Hcl $$ Hpi'; iframe Hpts' Hi
  have hd_cell := iwp_checkValueDerefLang_ptr_inbounds_vs (threadWP pc.env TermPost) NoErrPost tid pc.env p.ptr (.Ref .Mutable cellPt) cellPt br.sz _ _ rfl hsz_cell hvs_c
  let S_src : IProp GF := iprop(live_place_pts T pc.env { ptr := src_ptr.widen none, aligned := true } (.own 1) (.Ptr p.ptr) (.Ptr (.Ref .Mutable cellPt)) ∗ live_place_pts T pc.env p (.own 1) (.Tuple [.Tuple [mv_old]]) cellSem.resolvedTy.ty ∗ live_place_inbounds T p br.sz)
  ihave Hpl := iwp_evalPlace_local (threadWP pc.env TermPost) NoErrPost tid (Ms := ⊤) th0 pc.env dst fr (.Ptr (.Ref .Mutable ucPt)) dst_ptr (Thread.curFrame_append_singleton ..) hfdst hdst $$ []; { itrivial }
  iapply wpi_wand $$ Hpl; iintro %res %hres; subst hres; dsimp only
  have h_addr : S_src ⊢@{IProp GF} WPi (embedLangStep tid (th0.evalValueLang pc.env (.AddrOf (.Field (.Deref (.Load (.Local src)) cellSem.resolvedTy.ty) 0) (.Ref .Mutable ucPt))).run) @> langH T (threadWP pc.env TermPost) NoErrPost; ⊤ {{ fun (v_out, th1) => iprop(⌜v_out = (.Ptr p.ptr, .Ptr (.Ref .Mutable ucPt)) ∧ th1 = th0⌝ ∗ S_src) }} := by
    apply (iwp_evalValue_addrOf (threadWP pc.env TermPost) NoErrPost tid (Ms := ⊤) th0 pc.env (.Field (.Deref (.Load (.Local src)) cellSem.resolvedTy.ty) 0) (.Ref .Mutable ucPt)); iintro HS
    have h_field : S_src ⊢@{IProp GF} WPi (embedLangStep tid (th0.evalPlaceLang pc.env (.Field (.Deref (.Load (.Local src)) cellSem.resolvedTy.ty) 0)).run) @> langH T (threadWP pc.env TermPost) NoErrPost; ⊤ {{ fun (pt_out, th1) => iprop(⌜pt_out = (p, br.ucTy) ∧ th1 = th0⌝ ∗ S_src) }} := by
      apply (iwp_evalPlace_field (threadWP pc.env TermPost) NoErrPost tid (Ms := ⊤) th0 pc.env (.Deref (.Load (.Local src)) cellSem.resolvedTy.ty) 0); iintro HS0
      have h_deref : S_src ⊢@{IProp GF} WPi (embedLangStep tid (th0.evalPlaceLang pc.env (.Deref (.Load (.Local src)) cellSem.resolvedTy.ty)).run) @> langH T (threadWP pc.env TermPost) NoErrPost; ⊤ {{ fun (pt_out, th1) => iprop(⌜pt_out = (p, cellSem.resolvedTy.ty) ∧ th1 = th0⌝ ∗ S_src) }} := by
        apply (iwp_evalPlace_deref_safe_inbounds_vs (threadWP pc.env TermPost) NoErrPost tid (Ms := ⊤) th0 pc.env (.Load (.Local src)) cellSem.resolvedTy.ty)
        iintro ⟨Hsrc'', Hpts'', #Hinb''⟩
        ihave Hld := iwp_evalValue_load_local_live (threadWP pc.env TermPost) NoErrPost tid th0 pc.env fr src (.Ptr (.Ref .Mutable cellPt)) src_ptr (.own 1) (.Ptr p.ptr) iprop(live_place_pts T pc.env p (.own 1) (.Tuple [.Tuple [mv_old]]) cellSem.resolvedTy.ty ∗ live_place_inbounds T p br.sz) (Thread.curFrame_append_singleton ..) hfsrc hsrc hwf_cell hd_cell $$ [Hsrc'' Hpts'']; { iframe Hsrc'' Hpts'' Hinb'' }
        iapply wpi_wand $$ Hld; iintro %res2 ⟨%hres2, Hsrc2, Hpts2, #Hinb2⟩; subst hres2; dsimp only
        iexists p.ptr, (.Ref .Mutable cellPt), cellPt, br.al, br.sz, (.Sized br.sz br.al), br.al, ⊤, S_src
        isplitr
        · ipureintro; refine ⟨rfl, rfl, rfl, hal_cell, hp_align, hsz_cell, hcell_ret, by rw [hp_meta]; rfl, ?_⟩
          iintro ⟨Hs0, Hp0, #Hi0⟩; imod hvs_c $$ [Hp0] with ⟨%dq, Hpi, Hcl⟩; { iframe Hp0 Hi0 }; imodintro; iexists dq; isplitl [Hpi]; { iexact Hpi }
          iintro Hpi'; imod Hcl $$ Hpi' with ⟨Hp1, _⟩; imodintro; isplitr; { ipureintro; exact ⟨congrArg (·, cellSem.resolvedTy.ty) hp_eq, rfl⟩ }; dsimp only [S_src]; iframe Hs0 Hp1 Hi0
        · dsimp only [S_src]; iframe Hsrc2 Hpts2 Hinb2
      ihave Hd := h_deref $$ HS0; iapply wpi_wand $$ Hd
      iintro %res ⟨%hres, HS'⟩; rcases res with ⟨⟨p', ty'⟩, th1'⟩; rcases hres with ⟨hpt, hth⟩; obtain ⟨hp', hty'⟩ := Prod.mk.inj hpt; rw [hp', hty']; dsimp only at hth; rw [hth]
      iexists [(Size.ZERO, br.ucTy)], br.cellHead, none, Size.ZERO, br.ucTy, (.Sized br.sz br.al), br.sz, (.Sized br.sz br.al), (.own 1)
      isplitr; { ipureintro; refine ⟨br.hCellTy, by decide, by simp [SpecList.len], rfl, hcell_ret, by rw [hp_meta]; rfl, Nat.zero_le _, huc_ret, hz_inb, by simpa [Size.ZERO, Size.bytes] using hp_inb⟩ }
      isplitr; { unfold ptr_inbounds_alive; simp [Size.ZERO, Size.bytes]; itrivial }; iintro _; dsimp only; rw [hoff_p]; isplitr; { ipureintro; exact ⟨rfl, rfl⟩ }; iexact HS'
    ihave Hf := h_field $$ HS; iapply wpi_wand $$ Hf; iintro %res ⟨%hres, Hsrc', Hpts', #Hinb'⟩
    rcases res with ⟨⟨p', ty'⟩, th1'⟩; rcases hres with ⟨hpt, hth⟩; obtain ⟨hp', hty'⟩ := Prod.mk.inj hpt; rw [hp', hty']; dsimp only at hth; rw [hth]
    ihave Hpts_uc := (cell_tuple1_zero_pts_iff pc.env p (.own 1) (.Tuple [mv_old]) br.ucTy cellSem.resolvedTy.ty br.cellHead br.sz br.al br.hCellTy hUcLay br.hCellLay hp_align hp_meta).mp $$ Hpts'
    have hvs_u : iprop(live_place_pts T pc.env p (.own 1) (.Tuple [mv_old]) br.ucTy ∗ live_place_inbounds T p br.sz) ⊢@{IProp GF}
        |={⊤}=> ∃ dq : DFrac, ptr_inbounds_alive T p.ptr.thin_pointer br.sz.bytes dq ∗ (ptr_inbounds_alive T p.ptr.thin_pointer br.sz.bytes dq ={⊤}=∗ live_place_pts T pc.env p (.own 1) (.Tuple [mv_old]) br.ucTy ∗ live_place_inbounds T p br.sz) := by
      iintro ⟨Hpu, #Hiu⟩; icases ptr_inbounds_alive_of_live_place_pts_sized pc.env p (.own 1) (.Tuple [mv_old]) br.ucTy br.sz br.al hUcLay $$ [Hpu] with ⟨%dq, Hpi, Hcl⟩; { iframe Hpu Hiu }
      imodintro; iexists dq; isplitl [Hpi]; { iexact Hpi }; iintro Hpi'; imodintro; ihave Hpu' := Hcl $$ Hpi'; iframe Hpu' Hiu
    have hd_uc := iwp_checkPtrDerefLang_inbounds_vs (threadWP pc.env TermPost) NoErrPost tid pc.env p.ptr (.Ref .Mutable ucPt) ucPt br.sz _ _ rfl hsz_uc hvs_u
    iexists callers, fr, iprop(live_place_pts T pc.env p (.own 1) (.Tuple [mv_old]) br.ucTy ∗ live_place_inbounds T p br.sz)
    isplitr; { ipureintro; exact ⟨rfl, hd_uc⟩ }; isplitr; { iapply hval_uc }; isplitl [Hpts_uc]; { iframe Hpts_uc Hinb' }
    iintro ⟨#Hpv_uc, ⟨Hpts_uc', _⟩⟩; ihave Hpts_cell' := (cell_tuple1_zero_pts_iff pc.env p (.own 1) (.Tuple [mv_old]) br.ucTy cellSem.resolvedTy.ty br.cellHead br.sz br.al br.hCellTy hUcLay br.hCellLay hp_align hp_meta).mpr $$ Hpts_uc'
    isplitr; { ipureintro; exact ⟨rfl, rfl⟩ }; dsimp only [S_src]; iframe Hsrc' Hpts_cell' Hinb'
  ihave Hva := h_addr $$ [Hsrc Hpts_cell]; { dsimp only [S_src]; iframe Hsrc Hpts_cell Hinb }; iapply wpi_wand $$ Hva; iintro %res_va ⟨%hres_va, Hsrc', Hpts_cell', _⟩
  rcases res_va with ⟨⟨v_va, ty_va⟩, th_va⟩; rcases hres_va with ⟨hvt, rfl⟩; rcases Prod.mk.inj hvt with ⟨rfl, rfl⟩
  isplitr; { ipureintro; exact ⟨rfl, hwide, hwf_uc⟩ }; isplitl [HunD]; { iexact HunD }; isplitr; { unfold val_valid; iapply hval_uc }
  iintro Hdst'; iexists callers, fr; isplitr; { ipureintro; exact ⟨rfl, rfl⟩ }
  ihave Hpts_uc' := (cell_tuple1_zero_pts_iff pc.env p (.own 1) (.Tuple [mv_old]) br.ucTy cellSem.resolvedTy.ty br.cellHead br.sz br.al br.hCellTy hUcLay br.hCellLay hp_align hp_meta).mp $$ Hpts_cell'
  iapply Hk $$ Hdst' Hsrc'; iapply liveMutRefD_pack; isplitl [Hpts_uc']; { iexact Hpts_uc' }; isplitr; { iexact Hinb }
  iintro %w ⟨Hpts_w, _⟩; ihave Hpts_cw := (cell_tuple1_zero_pts_iff pc.env p (.own 1) w br.ucTy cellSem.resolvedTy.ty br.cellHead br.sz br.al br.hCellTy hUcLay br.hCellLay hp_align hp_meta).mpr $$ Hpts_w
  iapply Hback $$ %(.Tuple [w]) [Hpts_cw]; iframe Hpts_cw Hinb

omit [CellLibGS GF] in
/-- Parametric MiniRust CFG `lfn_wp` proof for `core::cell::Cell<T>::get_mut(&mut self) -> &mut T`. -/
theorem cellGetMut_lfn_wp (hwide : Target.WidePtrWf T) (H_T : HiTyRel T GF Eff₀ pc)
    (cellSem : SemTyInterp T GF pc) (br : CellSemBridge pc H_T.semInterp cellSem)
    (cellPt ucPt TPt : PointeeInfo) (hCellPt : cellPt.layout = .Sized br.sz br.al) (hUcPt : ucPt.layout = .Sized br.sz br.al) (hUcInh : ucPt.inhabited = true)
    (hTPt : TPt.layout = .Sized br.sz br.al)
    (TermPost : TerminationInfo → IProp GF) (func ucGetMutFn : Function) (ucGetMutName : FnName)
    (ret a0 t_uc uc0 : LocalName) (b0 b1 : BbName) (bu : Option BbName) (retagRet : Bool)
    (p : MrPlace) (mv_old : MrValue) (Back : MrValue → IProp GF)
    (hp_pos : 0 < p.ptr.thin_pointer.addr) (hp_inb : SpecInt.inBounds p.ptr.thin_pointer.addr .Unsigned (Target.ptrSize T) = true)
    (hsz_inb : SpecInt.inBounds br.sz.bytes .Signed (Target.ptrSize T) = true)
    (hwf : func.Wf T pc.env.prog) (hargs : func.args = [a0]) (hret : func.ret = ret) (hstart : func.start = b0)
    (hdist : t_uc ≠ ret ∧ t_uc ≠ a0)
    (hfret : func.locals.get ret = some (.Ptr (.Ref .Mutable TPt))) (hfa0 : func.locals.get a0 = some (.Ptr (.Ref .Mutable cellPt)))
    (hfuc : func.locals.get t_uc = some (.Ptr (.Ref .Mutable ucPt)))
    (hbb0 : func.blocks.get b0 = some ⟨[.Validate (.Local a0) true, .StorageLive t_uc,
      .Assign (.Local t_uc) (.AddrOf (.Field (.Deref (.Load (.Local a0)) cellSem.resolvedTy.ty) 0) (.Ref .Mutable ucPt))],
      .Call (.Constant (.FnPointer ucGetMutName) (.Ptr .FnPtr)) func.calling_convention [.InPlace (.Local t_uc)] (.Local ret) (some b1) bu, .Regular⟩)
    (hbb1 : func.blocks.get b1 = some ⟨(if retagRet then [.Validate (.Local ret) false] else []) ++ [.StorageDead t_uc], .Return, .Regular⟩)
    (ucGetMutPtr : ThinPointer (BasicProvenance Unit)) (hUgmPtr : pc.env.fn_ptrs.get ucGetMutName = some ucGetMutPtr)
    (hUgmFrom : (pc.env.fnFromPtr (.Ptr (ucGetMutPtr.widen none))).run = .ret (.ok ucGetMutFn))
    (hUgmWf : Function.Wf T ucGetMutFn pc.env.prog) (hUgmLoc : ucGetMutFn.localsValidSize T = true) (hUgmConv : func.calling_convention = ucGetMutFn.calling_convention)
    (hUgmRet : ucGetMutFn.locals.get ucGetMutFn.ret = some (.Ptr (.Ref .Mutable TPt))) (hUgmArgs : ucGetMutFn.args = [uc0]) (hUgmA0 : ucGetMutFn.locals.get uc0 = some (.Ptr (.Ref .Mutable ucPt)))
    (hUgmSpec : ∀ (Back_uc : MrValue → IProp GF), ⊢@{IProp GF} live_fn_spec pc.env TermPost ucGetMutFn
      (fun args => iprop(⌜args = [(.Ptr p.ptr, .Ptr (.Ref .Mutable ucPt))]⌝ ∗ liveMutRefD T pc.env br.ucTy br.sz p (.Tuple [mv_old]) Back_uc))
      (fun rv => iprop(⌜rv = .Ptr p.ptr⌝ ∗ liveMutRefD T pc.env H_T.semInterp.resolvedTy.ty br.sz p mv_old (fun w => Back_uc (.Tuple [w]))))) :
    ⊢@{IProp GF} lfn_wp pc TermPost func (cellGetMutSpec H_T cellSem br cellPt p mv_old Back) := by
  refine lfn_wp_of_pool_sub pc TermPost func _ _ ?_; intro γt F_all _
  have hmk_cell : (PtrType.Ref .Mutable cellPt).metaKind = .None := by simp [PtrType.metaKind, LayoutStrategy.metaKind, hCellPt]
  have hmk_uc : (PtrType.Ref .Mutable ucPt).metaKind = .None := by simp [PtrType.metaKind, LayoutStrategy.metaKind, hUcPt]
  have hmk_t : (PtrType.Ref .Mutable TPt).metaKind = .None := by simp [PtrType.metaKind, LayoutStrategy.metaKind, hTPt]
  have hlay_ref_cell : (Ty.Ptr (.Ref .Mutable cellPt)).layout? T = some (.Sized (Target.ptrSize T) (Target.ptrAlign T)) := by unfold Ty.layout?; simp [hmk_cell]
  have hlay_ref_uc : (Ty.Ptr (.Ref .Mutable ucPt)).layout? T = some (.Sized (Target.ptrSize T) (Target.ptrAlign T)) := by unfold Ty.layout?; simp [hmk_uc]
  have hlay_ref_t : (Ty.Ptr (.Ref .Mutable TPt)).layout? T = some (.Sized (Target.ptrSize T) (Target.ptrAlign T)) := by unfold Ty.layout?; simp [hmk_t]
  have hwf_ref_cell := (Function.wf_locals_get hwf hfa0).1; have hwf_ref_uc := (Function.wf_locals_get hwf hfuc).1; have hwf_ref_t := (Function.wf_locals_get hwf hfret).1
  have hcompat_uc : checkAbiCompatibility (.Ptr (.Ref .Mutable ucPt)) (.Ptr (.Ref .Mutable ucPt)) = .ret true := by rw [checkAbiCompatibility.eq_def]; simp [hmk_uc]; rfl
  have hcompat_t : checkAbiCompatibility (.Ptr (.Ref .Mutable TPt)) (.Ptr (.Ref .Mutable TPt)) = .ret true := by rw [checkAbiCompatibility.eq_def]; simp [hmk_t]; rfl
  have hsz_ptr := ty_wf_layout_sized_validSize T pc.env.prog _ _ _ hwf_ref_uc hlay_ref_uc
  have hlay_in : H_T.semInterp.resolvedTy.ty.layout? T = some (.Sized br.sz br.al) := br.hInnerLay ▸ H_T.semInterp.tyWf.layout_eq
  have hUcLay := cell_uc_lay H_T cellSem br
  unfold live_fn_spec live_fn_wp; dsimp only [cellGetMutSpec, mkUnsyncLFnSpec]; imodintro
  iintro %tid %callers %caller_fr %nb %ub %caller_ret_ptr %st %up %callee_fr %ret_ptr %arg_ptrs %args %callee_ret_ty %hp
  iintro ⟨⟨%⟨ha_eq, hp_al, hp_meta, hp_align⟩, Hmut⟩, Hpool⟩ Hret_fr Hargs_fr HdstU Hcont; subst ha_eq
  rcases hp with ⟨rfl, hret_ty, rfl, hspa, hnb_start, hns0, hex, hperm, hlen1, hlen2, hsorted⟩
  rw [hret, hfret] at hret_ty; cases hret_ty; rcases arg_ptrs with _ | ⟨p0, _ | _⟩
  · simp at hlen2
  · icases live_frame_ret_pts_unpack pc.env callee_fr ret_ptr (.Ptr (.Ref .Mutable TPt)) (Target.ptrSize T) (Target.ptrAlign T) hlay_ref_t $$ Hret_fr with ⟨%id_ret, %⟨_, hprov_ret, _, _, _⟩, Htok_ret, Hun_ret⟩
    icases live_frame_args_pts_cons pc.env callee_fr callee_fr.func.args a0 [] hargs p0 [] (.Ptr p.ptr, .Ptr (.Ref .Mutable cellPt)) [] $$ Hargs_fr with ⟨Harg0, _⟩
    icases live_frame_arg_pts_unpack pc.env callee_fr a0 p0 (.Ptr p.ptr) (.Ptr (.Ref .Mutable cellPt)) (.Ptr (.Ref .Mutable cellPt)) (Target.ptrSize T) (Target.ptrAlign T) hfa0 hlay_ref_cell $$ Harg0 with ⟨%id0, %⟨_, _, hprov0, _, _, _⟩, Htok0, Hp0⟩
    rw [show callers ++ [caller_fr, callee_fr] = (callers ++ [caller_fr]) ++ [callee_fr] by simp [List.append_assoc]]
    iapply (cfg_region_wp_adequacy pc.env TermPost tid (fun _ _ => iprop(False)) { stack := (callers ++ [caller_fr]) ++ [callee_fr], state := .Enabled, unwind_payloads := up })
    isplitr []
    · let fr0 : StackFrame (BasicMem T) := ⟨callee_fr.func, callee_fr.locals, .BackToCaller (some nb) ub caller_ret_ptr, b0, 0, ()⟩
      have hnb_b0 : callee_fr.next_block = b0 := hnb_start.trans hstart
      have hfr0_eq : callee_fr = fr0 := by cases callee_fr; dsimp only [fr0] at hspa hnb_b0 hns0 hex ⊢; subst hspa hnb_b0 hns0 hex; rfl
      rw [hfr0_eq]
      have hperm0 : fr0.locals.entries.Perm [(ret, ret_ptr), (a0, p0)] := by dsimp only [fr0]; rw [hret, hargs] at hperm; exact hperm
      have hget0_a0 : fr0.locals.get a0 = some p0 := specMap_get_of_perm_sorted hsorted hperm0 (by simp)
      have hd_mut : ∀ {mv : MrValue} {ty_m : Ty} {pt_m : PointeeInfo} {Back_m : MrValue → IProp GF},
          pt_m.layout = .Sized br.sz br.al → ty_m.layout? T = some (.Sized br.sz br.al) →
          liveMutRefD T pc.env ty_m br.sz p mv Back_m ⊢@{IProp GF} WPi (embedLangStep tid (pc.env.checkValueDerefLang (.Ptr p.ptr) (.Ptr (.Ref .Mutable pt_m))).run) @> langH T (threadWP pc.env TermPost) NoErrPost; ⊤ {{ fun () => liveMutRefD T pc.env ty_m br.sz p mv Back_m }} := by
        intro mv ty_m pt_m Back_m hpm htm; iintro Hhm; iunfold liveMutRefD at Hhm; iunfold mutRefHandle at Hhm; icases Hhm with ⟨⟨Hp_m, #Hi_m⟩, Hbk_m⟩
        ihave Hw := live_checkValueDeref_ptr_sized (threadWP pc.env TermPost) NoErrPost tid pc.env p (.own 1) mv ty_m (.Ref .Mutable pt_m) pt_m br.sz br.al rfl (by rw [hpm, hp_meta]; rfl) htm $$ [Hp_m]; { iframe Hp_m Hi_m }
        iapply wpi_wand $$ Hw; iintro %_ ⟨Hp_m', _⟩; iapply liveMutRefD_pack; isplitl [Hp_m']; { iexact Hp_m' }; isplitr; { iexact Hi_m }; iexact Hbk_m
      iapply (live_wp_validate_local_ptr hwide pc.env TermPost tid (fun _ _ => iprop(False)) (callers ++ [caller_fr]) fr0 up _ a0 true (.Ptr (.Ref .Mutable cellPt)) p0 (.Ptr p.ptr) _ hbb0 rfl rfl hfa0 hget0_a0 hwf_ref_cell (hd_mut hCellPt br.hCellLay))
      inext; isplitl [Hp0]; { iexact Hp0 }; isplitl [Hmut]; { iexact Hmut }; iintro Hp0 Hmut; rw [show fr0.next_stmt + 1 = 1 from rfl]
      have hnone_uc : fr0.locals.get t_uc = none := specMap_get_none_of_perm_not_mem hsorted hperm0 fun v hm => by
        simp only [List.mem_cons, List.not_mem_nil, _root_.or_false, Prod.mk.injEq] at hm
        rcases hm with ⟨rfl, _⟩ | ⟨rfl, _⟩; exact hdist.1 rfl; exact hdist.2 rfl
      let fr0_1 : StackFrame (BasicMem T) := { fr0 with next_stmt := 1 }
      iapply (live_wp_storageLive_fresh pc.env TermPost tid (fun _ _ => iprop(False)) (callers ++ [caller_fr]) fr0_1 up _ t_uc (.Ptr (.Ref .Mutable ucPt)) (Target.ptrSize T) (Target.ptrAlign T) hbb0 rfl rfl hfuc hlay_ref_uc hnone_uc hsz_ptr)
      inext; iintro %id_uc %ba_uc %⟨_, _, _⟩ Htok_uc Hun_uc
      let pt_uc : ThinPointer (BasicProvenance Unit) := { addr := ba_uc, provenance := some (id_uc, ()) }
      let fr1 : StackFrame (BasicMem T) := { fr0 with locals := fr0.locals.insertOnly t_uc pt_uc, next_stmt := 2 }
      have hfr1_rw : ({ fr0_1 with locals := fr0_1.locals.insertOnly t_uc pt_uc, next_stmt := fr0_1.next_stmt + 1 } : StackFrame (BasicMem T)) = fr1 := rfl
      rw [hfr1_rw]
      have hsorted1 := specMapSorted_insertOnly _ t_uc pt_uc hsorted
      have hperm1 : fr1.locals.entries.Perm ((t_uc, pt_uc) :: [(ret, ret_ptr), (a0, p0)]) := (LLBC.specMap_perm_insertOnly_of_get_none _ t_uc pt_uc hnone_uc).trans (List.Perm.cons _ hperm0)
      have hget1_ret : fr1.locals.get ret = some ret_ptr := specMap_get_of_perm_sorted hsorted1 hperm1 (by simp)
      have hget1_a0 : fr1.locals.get a0 = some p0 := specMap_get_of_perm_sorted hsorted1 hperm1 (by simp)
      have hget1_uc : fr1.locals.get t_uc = some pt_uc := specMap_get_of_perm_sorted hsorted1 hperm1 (by simp)
      iapply (cell_wp_assign_mut_uc_ref_of_mutRef hwide H_T cellSem br cellPt ucPt hCellPt hUcPt hUcInh TermPost tid (fun _ _ => iprop(False)) (callers ++ [caller_fr]) fr1 up _ t_uc a0 pt_uc p0 p mv_old Back hp_al hp_meta hp_pos hp_align hp_inb hsz_inb hbb0 rfl rfl hfuc hget1_uc hfa0 hget1_a0 hwf_ref_uc hwf_ref_cell)
      inext; isplitl [Hun_uc]; { iexact Hun_uc }; isplitl [Hp0]; { iexact Hp0 }; isplitl [Hmut]; { iexact Hmut }; iintro Hpt_uc Hp0 Hmut_uc; rw [show fr1.next_stmt + 1 = 3 from rfl]
      let Back_uc : MrValue → IProp GF := fun w => Back (.Tuple [w])
      iapply (live_wp_call_frame hwide pc.env TermPost tid (fun _ _ => iprop(False)) (callers ++ [caller_fr]) { fr1 with next_stmt := 3 } up _ ucGetMutName (.Ptr .FnPtr) callee_fr.func.calling_convention [.InPlace (.Local t_uc)] ret b1 bu
        ucGetMutFn ucGetMutPtr ret_ptr (.Ptr (.Ref .Mutable TPt)) (.Ptr (.Ref .Mutable TPt))
        (fun args => iprop(⌜args = [(.Ptr p.ptr, .Ptr (.Ref .Mutable ucPt))]⌝ ∗ liveMutRefD T pc.env br.ucTy br.sz p (.Tuple [mv_old]) Back_uc))
        (fun rv => iprop(⌜rv = .Ptr p.ptr⌝ ∗ liveMutRefD T pc.env H_T.semInterp.resolvedTy.ty br.sz p mv_old (fun w => Back_uc (.Tuple [w]))))
        hbb0 rfl rfl hfret hget1_ret hUgmPtr hUgmFrom hUgmWf hUgmLoc hUgmConv hUgmRet rfl hcompat_t
        iprop(live_place_pts T pc.env { ptr := pt_uc.widen none, aligned := true } (.own 1) (.Ptr p.ptr) (.Ptr (.Ref .Mutable ucPt)) ∗ liveMutRefD T pc.env br.ucTy br.sz p (.Tuple [mv_old]) Back_uc)
        (live_place_pts_uninit T pc.env { ptr := pt_uc.widen none, aligned := true } (.own 1) (.Ptr (.Ref .Mutable ucPt))) [(.Ptr p.ptr, .Ptr (.Ref .Mutable ucPt))] ?_ (by simp [hUgmArgs]) ?_)
      · iintro ⟨Hpt_uc', Hmut'⟩
        iapply (cell_evalArgsWP_inPlace_local_ptr pc.env TermPost tid t_uc [] (callers ++ [caller_fr]) { fr1 with next_stmt := 3 } up (.Ptr (.Ref .Mutable ucPt)) pt_uc (.Ptr p.ptr) _ hfuc hget1_uc hwf_ref_uc (hd_mut hUcPt hUcLay) _)
        isplitl [Hpt_uc']; { iexact Hpt_uc' }; isplitl [Hmut']; { iexact Hmut' }; iintro Hun_uc' #Hv_uc Hmut''
        iapply evalArgsWP_nil; isplitr; { ipureintro; exact ⟨rfl, rfl⟩ }; isplitr; { dsimp only [listSep]; isplitr; { iexact Hv_uc }; itrivial }
        isplitl [Hmut'']; { isplitr; { ipureintro; rfl }; iexact Hmut'' }; iexact Hun_uc'
      · intro loc cval cty hm; rw [hUgmArgs] at hm; simp only [List.zip_cons_cons, List.zip_nil_left, List.mem_singleton, Prod.mk.injEq] at hm
        rcases hm with ⟨rfl, rfl, rfl⟩; exact ⟨.Ptr (.Ref .Mutable ucPt), hUgmA0, hcompat_uc, hwf_ref_uc⟩
      · inext; isplitl [Hun_ret]; { iexact Hun_ret }; isplitl [Hpt_uc Hmut_uc]; { iframe Hpt_uc Hmut_uc }; isplitr; { iapply hUgmSpec Back_uc }
        iintro %rv_ret Hun_uc' ⟨%hrv, Hmut_in⟩ Hpret; subst hrv
        let frB : StackFrame (BasicMem T) := ({ fr1 with next_stmt := 3 } : StackFrame (BasicMem T)).jumpToBlock b1
        iapply (cell_opt_validate_local_ptr hwide pc.env TermPost tid (fun _ _ => iprop(False)) (callers ++ [caller_fr]) frB up retagRet [] [.StorageDead t_uc] .Return .Regular ret (.Ptr (.Ref .Mutable TPt)) ret_ptr (.Ptr p.ptr) _ hbb1 rfl hfret hget1_ret hwf_ref_t (hd_mut hTPt hlay_in))
        isplitl [Hpret]; { iexact Hpret }; isplitl [Hmut_in]; { iexact Hmut_in }; iintro Hpret' Hmut_in'
        iapply (live_wp_storageDead_uninit pc.env TermPost tid (fun _ _ => iprop(False)) (callers ++ [caller_fr]) { frB with next_stmt := ([] : List Statement).length + if retagRet then 1 else 0 } up
          _ t_uc (.Ptr (.Ref .Mutable ucPt)) (Target.ptrSize T) (Target.ptrAlign T) pt_uc fr0.locals id_uc hbb1 (by cases retagRet <;> simp [SpecList.len]) (by cases retagRet <;> rfl) hfuc hlay_ref_uc (specMap_insertOnly_remove_of_get_none fr0.locals t_uc pt_uc hnone_uc) rfl)
        inext; isplitl [Htok_uc]; { iexact Htok_uc }; isplitl [Hun_uc']; { iexact Hun_uc' }
        let frEnd : StackFrame (BasicMem T) := { { frB with next_stmt := ([] : List Statement).length + if retagRet then 1 else 0 } with locals := fr0.locals, next_stmt := (([] : List Statement).length + if retagRet then 1 else 0) + 1 }
        have hperm_end : List.Perm frEnd.locals.entries ((frEnd.func.ret, ret_ptr) :: [(a0, p0)]) := by dsimp only [frEnd, frB, fr1, fr0, StackFrame.jumpToBlock]; rw [hret]; exact hperm0
        have hrl_end : frEnd.func.locals.get frEnd.func.ret = some (.Ptr (.Ref .Mutable TPt)) := by dsimp only [frEnd, frB, fr1, fr0, StackFrame.jumpToBlock]; rw [hret]; exact hfret
        have hloc_end : frEnd.locals.get frEnd.func.ret = some ret_ptr := specMap_get_of_perm_sorted hsorted hperm_end (by simp)
        dsimp only; rw [show ({ stack := callers ++ [caller_fr] ++ [frEnd], state := .Enabled, unwind_payloads := up } : Thread (BasicMem T)) = { stack := callers ++ [caller_fr, frEnd], state := .Enabled, unwind_payloads := up } by simp [List.append_assoc]]
        iapply (cell_wp_return_ptr_live hwide pc.env TermPost tid (fun _ _ => iprop(False)) caller_fr frEnd callers up _ nb ub caller_ret_ptr ret_ptr (.Ptr (.Ref .Mutable TPt)) (.Ptr p.ptr) id_ret (Target.ptrSize T) (Target.ptrAlign T) [(a0, p0)] _
          hbb1 (by cases retagRet <;> simp [frEnd, SpecList.len]) rfl rfl hrl_end hloc_end hperm_end hprov_ret hlay_ref_t hwf_ref_t (hd_mut hTPt hlay_in))
        isplitl [Hmut_in']; { iexact Hmut_in' }; isplitl [Htok_ret]; { iexact Htok_ret }; isplitl [Hpret']; { iexact Hpret' }
        isplitl [Htok0 Hp0]; · dsimp only [listSep]; isplitl [Htok0 Hp0]; { iapply (live_local_slot_res_of_pts pc.env frEnd.func a0 p0 id0 (Target.ptrSize T) (Target.ptrAlign T) (.Ptr p.ptr) (.Ptr (.Ref .Mutable cellPt)) (by dsimp only [frEnd, frB, fr1, fr0, StackFrame.jumpToBlock]; exact hfa0) hlay_ref_cell hprov0); iframe Htok0 Hp0 }; itrivial
        isplitl [HdstU]; { iexact HdstU }; iintro Hmut_fin Hcaller_pts; iapply threadWP_to_cfg_region_wp
        iapply Hcont $$ [] [Hmut_fin Hpool] Hcaller_pts; · ipureintro; exact Thread.jumpToBlock_append_singleton callers caller_fr .Enabled up nb
        · isplitl [Hmut_fin]; { isplitr; { ipureintro; rfl }; iexact Hmut_fin }; iexact Hpool
    · iintro %bb %th' _ Hfalse; iexfalso; iexact Hfalse
  · simp at hlen2

/-- `wpWith`-coupled `lfn_wp` for `core::cell::Cell<T>::get_mut(&mut self) -> &mut T`. -/
theorem cellGetMut_wp_lfn_wp (hwide : Target.WidePtrWf T) (H_T : HiTyRel T GF Eff₀ pc) [HiCopy H_T]
    (cellSem : SemTyInterp T GF pc) (br : CellSemBridge pc H_T.semInterp cellSem)
    (cellPt ucPt TPt : PointeeInfo) (hCellPt : cellPt.layout = .Sized br.sz br.al) (hUcPt : ucPt.layout = .Sized br.sz br.al) (hUcInh : ucPt.inhabited = true)
    (hTPt : TPt.layout = .Sized br.sz br.al)
    {Eff : _root_.ITree.Effect.{0}} [CellE H_T.HiTy -< Eff] (MSpecs : MagicSpecs GF Eff) (hsub : ∀ γt, CellMagicSub H_T γt MSpecs)
    (TermPost : TerminationInfo → IProp GF) {β : Type} (func ucGetMutFn : Function) (ucGetMutName : FnName)
    (ret a0 t_uc uc0 : LocalName) (b0 b1 : BbName) (bu : Option BbName) (retagRet : Bool)
    (f : H_T.HiTy → H_T.HiTy × β) (Φ : β → IProp GF) (p : MrPlace) (v : LLBCVal)
    (hp_pos : 0 < p.ptr.thin_pointer.addr) (hp_inb : SpecInt.inBounds p.ptr.thin_pointer.addr .Unsigned (Target.ptrSize T) = true)
    (hsz_inb : SpecInt.inBounds br.sz.bytes .Signed (Target.ptrSize T) = true)
    (hwf : func.Wf T pc.env.prog) (hargs : func.args = [a0]) (hret : func.ret = ret) (hstart : func.start = b0)
    (hdist : t_uc ≠ ret ∧ t_uc ≠ a0)
    (hfret : func.locals.get ret = some (.Ptr (.Ref .Mutable TPt))) (hfa0 : func.locals.get a0 = some (.Ptr (.Ref .Mutable cellPt)))
    (hfuc : func.locals.get t_uc = some (.Ptr (.Ref .Mutable ucPt)))
    (hbb0 : func.blocks.get b0 = some ⟨[.Validate (.Local a0) true, .StorageLive t_uc,
      .Assign (.Local t_uc) (.AddrOf (.Field (.Deref (.Load (.Local a0)) cellSem.resolvedTy.ty) 0) (.Ref .Mutable ucPt))],
      .Call (.Constant (.FnPointer ucGetMutName) (.Ptr .FnPtr)) func.calling_convention [.InPlace (.Local t_uc)] (.Local ret) (some b1) bu, .Regular⟩)
    (hbb1 : func.blocks.get b1 = some ⟨(if retagRet then [.Validate (.Local ret) false] else []) ++ [.StorageDead t_uc], .Return, .Regular⟩)
    (ucGetMutPtr : ThinPointer (BasicProvenance Unit)) (hUgmPtr : pc.env.fn_ptrs.get ucGetMutName = some ucGetMutPtr)
    (hUgmFrom : (pc.env.fnFromPtr (.Ptr (ucGetMutPtr.widen none))).run = .ret (.ok ucGetMutFn))
    (hUgmWf : Function.Wf T ucGetMutFn pc.env.prog) (hUgmLoc : ucGetMutFn.localsValidSize T = true) (hUgmConv : func.calling_convention = ucGetMutFn.calling_convention)
    (hUgmRet : ucGetMutFn.locals.get ucGetMutFn.ret = some (.Ptr (.Ref .Mutable TPt))) (hUgmArgs : ucGetMutFn.args = [uc0]) (hUgmA0 : ucGetMutFn.locals.get uc0 = some (.Ptr (.Ref .Mutable ucPt)))
    (hUgmSpec : ∀ (mv_old : MrValue) (Back_uc : MrValue → IProp GF), ⊢@{IProp GF} live_fn_spec pc.env TermPost ucGetMutFn
      (fun args => iprop(⌜args = [(.Ptr p.ptr, .Ptr (.Ref .Mutable ucPt))]⌝ ∗ liveMutRefD T pc.env br.ucTy br.sz p (.Tuple [mv_old]) Back_uc))
      (fun rv => iprop(⌜rv = .Ptr p.ptr⌝ ∗ liveMutRefD T pc.env H_T.semInterp.resolvedTy.ty br.sz p mv_old (fun w => Back_uc (.Tuple [w]))))) :
    ⊢@{IProp GF} lfn_wp pc TermPost func (cellGetMutWpSpec H_T cellSem br cellPt MSpecs TermPost f Φ p v) :=
  cellGetMut_wp_lfn_wp_of_mutRef H_T cellSem br cellPt MSpecs hsub TermPost func f Φ p v (fun mv_old Back =>
    cellGetMut_lfn_wp hwide H_T cellSem br cellPt ucPt TPt hCellPt hUcPt hUcInh hTPt TermPost func ucGetMutFn ucGetMutName
      ret a0 t_uc uc0 b0 b1 bu retagRet p mv_old Back hp_pos hp_inb hsz_inb hwf hargs hret hstart hdist hfret hfa0 hfuc hbb0 hbb1
      ucGetMutPtr hUgmPtr hUgmFrom hUgmWf hUgmLoc hUgmConv hUgmRet hUgmArgs hUgmA0 (hUgmSpec mv_old))

/-- Backward-closure `wpWith`-coupled `LFnSpec` for `Cell<T>::get_mut(&'a mut self) -> &'a mut T`
    matching Aeneas's `ReturnAndBackTuple`: discharges `x_old ← CellE.get a` at call entry and
    defers `CellE.set a x_new; pure a` to the region-ending `liveMutRefD` wand (`[P1-2]`). -/
noncomputable def cellGetMutBackWpSpec (H_T : HiTyRel T GF Eff₀ pc) [HiCopy H_T]
    (cellSem : SemTyInterp T GF pc) (br : CellSemBridge pc H_T.semInterp cellSem)
    (cellPt : PointeeInfo) {Eff : _root_.ITree.Effect.{0}} [CellE H_T.HiTy -< Eff] (MSpecs : MagicSpecs GF Eff)
    (TermPost : TerminationInfo → IProp GF)
    (Φ : (H_T.HiTy × (H_T.HiTy → _root_.ITree.ITree (termE ⊕ₑ Eff) _root_.Aeneas.ITree.CellId)) → IProp GF)
    (p : MrPlace) (v : LLBCVal) : LFnSpec GF :=
  mkUnsyncLFnSpec
    (fun γt args => iprop(∃ (a : _root_.Aeneas.ITree.CellId),
      ⌜args = [(.Ptr p.ptr, .Ptr (.Ref .Mutable cellPt))] ∧
        p.aligned = true ∧ p.ptr.metadata = none ∧ br.al.isAligned p.ptr.thin_pointer.addr = true⌝ ∗
      (cellHiTyRelWithSem H_T cellSem br).ownHiPlace γt p a v ∗ live_place_inbounds T p br.sz ∗
      wpWith MSpecs ⊤ TermPost (cell_get_mut_back_itree (Eff := Eff) a) Φ))
    (fun γt rv => iprop(∃ (a : _root_.Aeneas.ITree.CellId) (x_old : H_T.HiTy) (mv_old : MrValue),
      ⌜rv = .Ptr p.ptr⌝ ∗ H_T.hiOwnVal γt x_old mv_old ∗
      Φ (x_old, fun x_new => do CellE.set (E := termE ⊕ₑ Eff) a x_new; pure a) ∗
      liveMutRefD T pc.env H_T.semInterp.resolvedTy.ty br.sz p mv_old
        (fun mv_new => iprop(∀ (x_new : H_T.HiTy) (Ψ_back : _root_.Aeneas.ITree.CellId → IProp GF),
          H_T.hiOwnVal γt x_new mv_new -∗
          wpWith MSpecs ⊤ TermPost (do CellE.set (E := termE ⊕ₑ Eff) a x_new; pure a) Ψ_back -∗
          |={⊤}=> ∃ v_new, (cellHiTyRelWithSem H_T cellSem br).ownHiPlace γt p a v_new ∗
            live_place_inbounds T p br.sz ∗ Ψ_back a))))

/-- `H_T.ownHiPlace`-exposing backward-closure `LFnSpec` for `Cell<T>::get_mut`, directly
    composable with `OwnStateSpecs.aeneasPolyFnSpec`. -/
noncomputable def cellGetMutBackOwnSpec (H_T : HiTyRel T GF Eff₀ pc) [HiCopy H_T]
    (cellSem : SemTyInterp T GF pc) (br : CellSemBridge pc H_T.semInterp cellSem)
    (cellPt : PointeeInfo) {Eff : _root_.ITree.Effect.{0}} [CellE H_T.HiTy -< Eff] (MSpecs : MagicSpecs GF Eff)
    (TermPost : TerminationInfo → IProp GF)
    (Φ : (H_T.HiTy × (H_T.HiTy → _root_.ITree.ITree (termE ⊕ₑ Eff) _root_.Aeneas.ITree.CellId)) → IProp GF)
    (p : MrPlace) (v : LLBCVal) : LFnSpec GF :=
  mkUnsyncLFnSpec
    (fun γt args => iprop(∃ (a : _root_.Aeneas.ITree.CellId),
      ⌜args = [(.Ptr p.ptr, .Ptr (.Ref .Mutable cellPt))] ∧
        p.aligned = true ∧ p.ptr.metadata = none ∧ br.al.isAligned p.ptr.thin_pointer.addr = true⌝ ∗
      (cellHiTyRelWithSem H_T cellSem br).ownHiPlace γt p a v ∗ live_place_inbounds T p br.sz ∗
      wpWith MSpecs ⊤ TermPost (cell_get_mut_back_itree (Eff := Eff) a) Φ))
    (fun γt rv => iprop(∃ (a : _root_.Aeneas.ITree.CellId) (x_old : H_T.HiTy) (v_in : LLBCVal),
      ⌜rv = .Ptr p.ptr⌝ ∗
      Φ (x_old, fun x_new => do CellE.set (E := termE ⊕ₑ Eff) a x_new; pure a) ∗
      H_T.ownHiPlace γt p x_old v_in ∗ live_place_inbounds T p br.sz ∗
      (∀ (x_new : H_T.HiTy) (v_new_in : LLBCVal) (Ψ_back : _root_.Aeneas.ITree.CellId → IProp GF),
        H_T.ownHiPlace γt p x_new v_new_in -∗
        wpWith MSpecs ⊤ TermPost (do CellE.set (E := termE ⊕ₑ Eff) a x_new; pure a) Ψ_back -∗
        |={⊤}=> ∃ v_new, (cellHiTyRelWithSem H_T cellSem br).ownHiPlace γt p a v_new ∗
          live_place_inbounds T p br.sz ∗ Ψ_back a)))

/-- Lift `cellGetMutSpec` to `cellGetMutBackWpSpec` over `cell_get_mut_back_itree` (`[P1-2]`). -/
theorem cellGetMutBack_wp_lfn_wp_of_mutRef (H_T : HiTyRel T GF Eff₀ pc) [HiCopy H_T]
    (cellSem : SemTyInterp T GF pc) (br : CellSemBridge pc H_T.semInterp cellSem)
    (cellPt : PointeeInfo) {Eff : _root_.ITree.Effect.{0}} [CellE H_T.HiTy -< Eff]
    (MSpecs : MagicSpecs GF Eff) (hsub : ∀ γt, CellMagicSub H_T γt MSpecs) (TermPost : TerminationInfo → IProp GF)
    (func : Function)
    (Φ : (H_T.HiTy × (H_T.HiTy → _root_.ITree.ITree (termE ⊕ₑ Eff) _root_.Aeneas.ITree.CellId)) → IProp GF)
    (p : MrPlace) (v : LLBCVal)
    (hmut : ∀ mv_old Back, ⊢@{IProp GF} lfn_wp pc TermPost func (cellGetMutSpec H_T cellSem br cellPt p mv_old Back)) :
    ⊢@{IProp GF} lfn_wp pc TermPost func (cellGetMutBackWpSpec H_T cellSem br cellPt MSpecs TermPost Φ p v) := by
  have hlay_in : H_T.semInterp.resolvedTy.ty.layout? T = some (.Sized br.sz br.al) := br.hInnerLay ▸ H_T.semInterp.tyWf.layout_eq
  have hUcLay : br.ucTy.layout? T = some (.Sized br.sz br.al) := cell_uc_lay H_T cellSem br
  unfold lfn_wp live_fn_wp
  iintro %γt %F_all %tid %callers %caller_fr %nb %ub %caller_ret_ptr %st %up %callee_fr %ret_ptr %arg_ptrs %args %callee_ret_ty %hp
  dsimp only [cellGetMutBackWpSpec, mkUnsyncLFnSpec]
  iintro ⟨⟨⟨%a, %hargs, Hown, #Hinb, Hwp⟩, HpoolU⟩, Hpool⟩ Hret Hargs Hdst Hcont; iapply threadWP_fupd
  let back : H_T.HiTy → _root_.ITree.ITree (termE ⊕ₑ Eff) _root_.Aeneas.ITree.CellId := fun x_new => do CellE.set a x_new; pure a
  have hwp_eq : cell_get_mut_back_itree (Eff := Eff) a = (cell_get_itree (Eff := Eff) a >>= fun x_old => pure (x_old, back)) := rfl
  irevert Hwp; rw [hwp_eq, wpWith_bind_eq]; iintro Hwp
  imod (wpWith_cell_get_itree_unpack H_T γt (hsub γt) a _) $$ Hwp with ⟨%x_old, Ha_old, Hk1⟩
  icases cell_ownHiPlace_agree_hiOwnVal H_T cellSem br γt p a x_old v $$ [Hown Ha_old] with ⟨%mv_old, %⟨cid_v, bs_v, hv_eq, hdec0⟩, #Hhi_old, Hown, Ha_old⟩; { iframe Hown Ha_old }
  subst hv_eq; imod Hk1 $$ Ha_old with Hwp_p; irevert Hwp_p; rw [wpWith_pure]; iintro Hwp_p; imod Hwp_p with HΦ
  have hown_unp : (cellHiTyRelWithSem H_T cellSem br).ownHiPlace γt p a (.tuple [.unsafeCell cid_v bs_v]) ⊢@{IProp GF}
      (⌜bs_v.length = br.sz.bytesNat⌝ ∗
        ∃ (x_r : H_T.HiTy) (mv_r : MrValue),
          ⌜OptionT.run (H_T.semInterp.resolvedTy.ty.decode T bs_v) = Specr.ITree.ret (some mv_r)⌝ ∗
          val_valid T pc.env mv_r H_T.semInterp.resolvedTy.ty ∗
          pcellFrag cid_v (some bs_v) ∗ H_T.hiOwnVal γt x_r mv_r ∗ cellLogicalFrag a mv_r) ∗
      cellSem.ownPlace γt p (.tuple [.unsafeCell cid_v bs_v]) := by
    dsimp only [HiTyRel.ownHiPlace, cellHiTyRelWithSem, cellOwnRel, cellPayload]; exact .rfl
  icases hown_unp $$ Hown with ⟨⟨%hlen, %x_r, %mv_r, %hdec_r, #Hval_r, Hfrag, _, Hcval⟩, Hpl⟩
  have hmv_eq : mv_r = mv_old := by have h := hdec_r.symm.trans hdec0; cases Option.some.inj (Specr.ITree.ret.inj h); rfl
  subst hmv_eq
  ihave Hpl' := (br.ownPlace_iff γt p (.tuple [.unsafeCell cid_v bs_v])).mp $$ Hpl
  iunfold cellOwnPlace at Hpl'; icases Hpl' with ⟨_, Hraw, Hauth_pc, Hpark⟩
  ihave Hraw_in := (live_place_pts_raw_layout_congr pc.env p (.own 1) bs_v (br.hCellLay.trans hlay_in.symm)).mp $$ Hraw
  ihave Hpts_in := (live_place_pts_of_decode pc.env p (.own 1) mv_r bs_v H_T.semInterp.resolvedTy.ty hdec_r) $$ Hraw_in Hval_r
  ihave Hpts_uc := (cell_tuple1_zero_pts_iff pc.env p (.own 1) mv_r H_T.semInterp.resolvedTy.ty br.ucTy br.ucHead br.sz br.al br.hUcTy hlay_in hUcLay hargs.2.2.2 hargs.2.2.1).mpr $$ Hpts_in
  ihave Hpts_cell := (cell_tuple1_zero_pts_iff pc.env p (.own 1) (.Tuple [mv_r]) br.ucTy cellSem.resolvedTy.ty br.cellHead br.sz br.al br.hCellTy hUcLay br.hCellLay hargs.2.2.2 hargs.2.2.1).mpr $$ Hpts_uc
  let Back : MrValue → IProp GF := fun mv_cell_new => iprop(∃ mv_new : MrValue, ⌜mv_cell_new = .Tuple [.Tuple [mv_new]]⌝ ∗
    (∀ (x_new : H_T.HiTy) (Ψ_back : _root_.Aeneas.ITree.CellId → IProp GF),
      H_T.hiOwnVal γt x_new mv_new -∗ wpWith MSpecs ⊤ TermPost (back x_new) Ψ_back -∗
      |={⊤}=> ∃ v_new, (cellHiTyRelWithSem H_T cellSem br).ownHiPlace γt p a v_new ∗ live_place_inbounds T p br.sz ∗ Ψ_back a))
  have Hmut : live_place_pts T pc.env p (.own 1) (.Tuple [.Tuple [mv_r]]) cellSem.resolvedTy.ty ∗ live_place_inbounds T p br.sz ∗ pcellAuth cid_v (some bs_v) ∗ (∃ q_idle, pcellPark cid_v 1 q_idle) ∗ pcellFrag cid_v (some bs_v) ∗ cellLogicalFrag a mv_r ⊢@{IProp GF}
      liveMutRefD T pc.env cellSem.resolvedTy.ty br.sz p (.Tuple [.Tuple [mv_r]]) Back := by
    iintro ⟨Hpc, #Hinb_m, Hauth_pc, Hpark, Hfrag, Hcval⟩; iapply liveMutRefD_pack; isplitl [Hpc]; { iexact Hpc }; isplitr; { iexact Hinb_m }
    iintro %mv_cell_new ⟨Hpts_cell', _⟩
    icases live_place_pts_decode pc.env p (.own 1) mv_cell_new cellSem.resolvedTy.ty $$ Hpts_cell' with ⟨%bs_new, %hdec_cell, Hraw', #Hv_cell⟩
    icases live_place_pts_raw_extract_layout pc.env p (.own 1) bs_new cellSem.resolvedTy.ty $$ Hraw' with ⟨%sz', %al', %hlay_r, Hraw'⟩
    have hsz' : sz' = br.sz := by have h := hlay_r.1; rw [br.hCellLay] at h; cases h; rfl
    have hlen_new : bs_new.length = br.sz.bytesNat := hsz' ▸ hlay_r.2.2.2.2
    rw [br.hCellTy] at hdec_cell
    obtain ⟨mv_uc, rfl, hdec_uc⟩ := (tuple1_zero_decode_exists_iff br.ucTy br.cellHead br.sz br.al br.hCellHead hUcLay bs_new hlen_new mv_cell_new).mp hdec_cell
    rw [br.hUcTy] at hdec_uc
    obtain ⟨mv_new, rfl, hdec_in⟩ := (tuple1_zero_decode_exists_iff H_T.semInterp.resolvedTy.ty br.ucHead br.sz br.al br.hUcHead hlay_in bs_new hlen_new mv_uc).mp hdec_uc
    have hv_in : val_valid T pc.env (.Tuple [.Tuple [mv_new]]) cellSem.resolvedTy.ty ⊢@{IProp GF} val_valid T pc.env mv_new H_T.semInterp.resolvedTy.ty := by
      refine BI.Entails.trans (Q := val_valid T pc.env (.Tuple [mv_new]) br.ucTy) ?_ ?_
      · rw [br.hCellTy]; exact (tuple1_zero_val_valid_iff pc.env (.Tuple [mv_new]) br.ucTy br.cellHead).mp
      · rw [br.hUcTy]; exact (tuple1_zero_val_valid_iff pc.env mv_new H_T.semInterp.resolvedTy.ty br.ucHead).mp
    ihave #Hv_in := hv_in $$ Hv_cell
    ihave Hraw_in' := (live_place_pts_raw_layout_congr pc.env p (.own 1) bs_new (br.hCellLay.trans hlay_in.symm)).mp $$ Hraw'
    imodintro; iexists mv_new; isplitr; { ipureintro; rfl }; iintro %x_new %Ψ_back #Hhi_new Hwp_back
    have hbw : wpWith MSpecs ⊤ TermPost (back x_new) Ψ_back ⊢@{IProp GF}
        wpWith MSpecs ⊤ TermPost (cell_set_itree (Eff := Eff) a x_new) (fun () => wpWith MSpecs ⊤ TermPost (pure a) Ψ_back) := by
      dsimp only [back]; rw [show (CellE.set (E := termE ⊕ₑ Eff) a x_new) = cell_set_itree (Eff := Eff) a x_new from rfl, wpWith_bind_eq]
    ihave Hwp_back' := hbw $$ Hwp_back
    imod (wpWith_cell_set_itree_unpack H_T γt (hsub γt) a x_new _) $$ Hwp_back' with ⟨%x_cur, Ha_cur, Hk2⟩
    icases cellLogical_agree_eq H_T γt a x_cur mv_r $$ Ha_cur Hcval with ⟨Hghost_old, Hcval_old, _⟩
    iunfold cellLogicalFrag at Hcval_old
    imod (pcellAuth_frag_update (some bs_new)) $$ Hauth_pc Hfrag with ⟨Hauth_pc', Hfrag'⟩
    imod (cell_ghost_update mv_new) $$ Hghost_old Hcval_old with ⟨Hghost_new, Hcval_new⟩
    imod Hk2 $$ [Hghost_new] with Hwp_ret
    · unfold cellLogicalAuth; iexists mv_new; iframe Hghost_new Hhi_new
    irevert Hwp_ret; rw [wpWith_pure]; iintro Hwp_ret; imod Hwp_ret with HΨ
    imodintro; iexists (.tuple [.unsafeCell cid_v bs_new]); isplitr [HΨ]
    · unfold HiTyRel.ownHiPlace; dsimp only [cellHiTyRelWithSem, cellOwnRel, cellPayload]
      isplitr [Hraw_in' Hauth_pc' Hpark]
      · isplitr; { ipureintro; exact hlen_new }
        iexists x_new, mv_new; isplitr; { ipureintro; exact hdec_in }; isplitr; { iexact Hv_in }; isplitl [Hfrag']; { iexact Hfrag' }; isplitr; { iexact Hhi_new }; unfold cellLogicalFrag; iexact Hcval_new
      · iapply (br.ownPlace_iff γt p (.tuple [.unsafeCell cid_v bs_new])).mpr; dsimp only [cellOwnPlace]
        isplitr; { ipureintro; exact hlen_new }
        isplitl [Hraw_in']; { iapply (live_place_pts_raw_layout_congr pc.env p (.own 1) bs_new (hlay_in.trans br.hCellLay.symm)).mp; iexact Hraw_in' }; iframe Hauth_pc' Hpark
    · isplitr; { iexact Hinb_m }; iexact HΨ
  ihave Hmut_r := Hmut $$ [Hpts_cell Hauth_pc Hpark Hfrag Hcval]; { iframe Hinb Hpts_cell Hauth_pc Hpark Hfrag Hcval }
  imodintro; have hspec := hmut mv_r Back; unfold lfn_wp live_fn_wp at hspec
  iapply hspec $$ %γt %F_all %tid %callers %caller_fr %nb %ub %caller_ret_ptr %st %up %callee_fr %ret_ptr %arg_ptrs %args %callee_ret_ty [] [Hmut_r HpoolU Hpool] Hret Hargs Hdst [HΦ Hcont]
  · ipureintro; exact hp
  · dsimp only [cellGetMutSpec, mkUnsyncLFnSpec]; isplitr [Hpool]; { isplitr [HpoolU]; { isplitr; { ipureintro; exact hargs }; iexact Hmut_r }; iexact HpoolU }; iexact Hpool
  · iintro %rv %cth %hjmp Hpost Hpts; iunfold cellGetMutSpec at Hpost; iunfold mkUnsyncLFnSpec at Hpost
    icases Hpost with ⟨⟨⟨%hrv, Hmut'⟩, HpoolU'⟩, Hpool'⟩
    iunfold liveMutRefD at Hmut'; iunfold mutRefHandle at Hmut'; icases Hmut' with ⟨⟨Hpts_in', #Hinb_in⟩, Hbk⟩
    iapply Hcont $$ [] [Hpts_in' Hbk HΦ HpoolU' Hpool'] Hpts; { ipureintro; exact hjmp }
    isplitr [Hpool']
    · isplitr [HpoolU']
      · iexists a, x_old, mv_r; isplitr; { ipureintro; exact hrv }; isplitr; { iexact Hhi_old }; isplitl [HΦ]; { iexact HΦ }
        iapply liveMutRefD_pack; isplitl [Hpts_in']; { iexact Hpts_in' }; isplitr; { iexact Hinb_in }
        iintro %mv_new ⟨Hpts_new, _⟩; imodintro; iintro %x_new %Ψ_back #Hhi_new Hwp_back
        ihave Hbk1 := Hbk $$ %mv_new [Hpts_new]; { isplitl [Hpts_new]; { iexact Hpts_new }; iexact Hinb_in }
        imod Hbk1 with ⟨%mv_new', %heq, Hcl⟩; have hmv_new_eq : mv_new = mv_new' := by cases heq with | refl => rfl
        subst hmv_new_eq; iapply Hcl $$ %x_new %Ψ_back Hhi_new Hwp_back
      · iexact HpoolU'
    · iexact Hpool'

/-- `wpWith`-coupled backward-closure `lfn_wp` for `core::cell::Cell<T>::get_mut(&'a mut self) -> &'a mut T` (`[P1-2]`). -/
theorem cellGetMutBack_wp_lfn_wp (hwide : Target.WidePtrWf T) (H_T : HiTyRel T GF Eff₀ pc) [HiCopy H_T]
    (cellSem : SemTyInterp T GF pc) (br : CellSemBridge pc H_T.semInterp cellSem)
    (cellPt ucPt TPt : PointeeInfo) (hCellPt : cellPt.layout = .Sized br.sz br.al) (hUcPt : ucPt.layout = .Sized br.sz br.al) (hUcInh : ucPt.inhabited = true) (hTPt : TPt.layout = .Sized br.sz br.al)
    {Eff : _root_.ITree.Effect.{0}} [CellE H_T.HiTy -< Eff] (MSpecs : MagicSpecs GF Eff) (hsub : ∀ γt, CellMagicSub H_T γt MSpecs) (TermPost : TerminationInfo → IProp GF)
    (func ucGetMutFn : Function) (ucGetMutName : FnName) (ret a0 t_uc uc0 : LocalName) (b0 b1 : BbName) (bu : Option BbName) (retagRet : Bool)
    (Φ : (H_T.HiTy × (H_T.HiTy → _root_.ITree.ITree (termE ⊕ₑ Eff) _root_.Aeneas.ITree.CellId)) → IProp GF) (p : MrPlace) (v : LLBCVal)
    (hp_pos : 0 < p.ptr.thin_pointer.addr) (hp_inb : SpecInt.inBounds p.ptr.thin_pointer.addr .Unsigned (Target.ptrSize T) = true) (hsz_inb : SpecInt.inBounds br.sz.bytes .Signed (Target.ptrSize T) = true)
    (hwf : func.Wf T pc.env.prog) (hargs : func.args = [a0]) (hret : func.ret = ret) (hstart : func.start = b0) (hdist : t_uc ≠ ret ∧ t_uc ≠ a0)
    (hfret : func.locals.get ret = some (.Ptr (.Ref .Mutable TPt))) (hfa0 : func.locals.get a0 = some (.Ptr (.Ref .Mutable cellPt))) (hfuc : func.locals.get t_uc = some (.Ptr (.Ref .Mutable ucPt)))
    (hbb0 : func.blocks.get b0 = some ⟨[.Validate (.Local a0) true, .StorageLive t_uc, .Assign (.Local t_uc) (.AddrOf (.Field (.Deref (.Load (.Local a0)) cellSem.resolvedTy.ty) 0) (.Ref .Mutable ucPt))],
      .Call (.Constant (.FnPointer ucGetMutName) (.Ptr .FnPtr)) func.calling_convention [.InPlace (.Local t_uc)] (.Local ret) (some b1) bu, .Regular⟩)
    (hbb1 : func.blocks.get b1 = some ⟨(if retagRet then [.Validate (.Local ret) false] else []) ++ [.StorageDead t_uc], .Return, .Regular⟩)
    (ucGetMutPtr : ThinPointer (BasicProvenance Unit)) (hUgmPtr : pc.env.fn_ptrs.get ucGetMutName = some ucGetMutPtr)
    (hUgmFrom : (pc.env.fnFromPtr (.Ptr (ucGetMutPtr.widen none))).run = .ret (.ok ucGetMutFn)) (hUgmWf : Function.Wf T ucGetMutFn pc.env.prog)
    (hUgmLoc : ucGetMutFn.localsValidSize T = true) (hUgmConv : func.calling_convention = ucGetMutFn.calling_convention)
    (hUgmRet : ucGetMutFn.locals.get ucGetMutFn.ret = some (.Ptr (.Ref .Mutable TPt))) (hUgmArgs : ucGetMutFn.args = [uc0]) (hUgmA0 : ucGetMutFn.locals.get uc0 = some (.Ptr (.Ref .Mutable ucPt)))
    (hUgmSpec : ∀ (mv_old : MrValue) (Back_uc : MrValue → IProp GF), ⊢@{IProp GF} live_fn_spec pc.env TermPost ucGetMutFn
      (fun args => iprop(⌜args = [(.Ptr p.ptr, .Ptr (.Ref .Mutable ucPt))]⌝ ∗ liveMutRefD T pc.env br.ucTy br.sz p (.Tuple [mv_old]) Back_uc))
      (fun rv => iprop(⌜rv = .Ptr p.ptr⌝ ∗ liveMutRefD T pc.env H_T.semInterp.resolvedTy.ty br.sz p mv_old (fun w => Back_uc (.Tuple [w]))))) :
    ⊢@{IProp GF} lfn_wp pc TermPost func (cellGetMutBackWpSpec H_T cellSem br cellPt MSpecs TermPost Φ p v) :=
  cellGetMutBack_wp_lfn_wp_of_mutRef H_T cellSem br cellPt MSpecs hsub TermPost func Φ p v (fun mv_old Back =>
    cellGetMut_lfn_wp hwide H_T cellSem br cellPt ucPt TPt hCellPt hUcPt hUcInh hTPt TermPost func ucGetMutFn ucGetMutName
      ret a0 t_uc uc0 b0 b1 bu retagRet p mv_old Back hp_pos hp_inb hsz_inb hwf hargs hret hstart hdist hfret hfa0 hfuc hbb0 hbb1
      ucGetMutPtr hUgmPtr hUgmFrom hUgmWf hUgmLoc hUgmConv hUgmRet hUgmArgs hUgmA0 (hUgmSpec mv_old))

/-- Corollary bridging `cellGetMutBackWpSpec`'s `liveMutRefD` directly to `H_T.ownHiPlace` for `M72`. -/
theorem cellGetMutBack_own_lfn_wp_of_wp (H_T : HiTyRel T GF Eff₀ pc) [HiCopy H_T]
    (cellSem : SemTyInterp T GF pc) (br : CellSemBridge pc H_T.semInterp cellSem)
    (cellPt : PointeeInfo) {Eff : _root_.ITree.Effect.{0}} [CellE H_T.HiTy -< Eff] (MSpecs : MagicSpecs GF Eff) (TermPost : TerminationInfo → IProp GF)
    (func : Function) (Φ : (H_T.HiTy × (H_T.HiTy → _root_.ITree.ITree (termE ⊕ₑ Eff) _root_.Aeneas.ITree.CellId)) → IProp GF) (p : MrPlace) (v : LLBCVal) :
    lfn_wp pc TermPost func (cellGetMutBackWpSpec H_T cellSem br cellPt MSpecs TermPost Φ p v) ⊢@{IProp GF}
      lfn_wp pc TermPost func (cellGetMutBackOwnSpec H_T cellSem br cellPt MSpecs TermPost Φ p v) := by
  have hsized : H_T.semInterp.resolvedTy.pointee.layout.isSized = true := by rw [br.hInnerLay]; rfl
  refine lfn_wp_mono_fupd pc TermPost func _ _ (fun _ _ => fupd_intro) (fun γt rv => ?_)
  dsimp only [cellGetMutBackWpSpec, cellGetMutBackOwnSpec, mkUnsyncLFnSpec]
  iintro ⟨⟨%a, %x_old, %mv_old, %hrv, #Hhi_old, HΦ, Hmut⟩, HpoolU⟩
  iunfold liveMutRefD at Hmut; iunfold mutRefHandle at Hmut; icases Hmut with ⟨⟨Hpts, #Hinb⟩, Hbk⟩
  imod (H_T.hi_store_val_hiPlace γt p x_old mv_old ⊤ hsized CoPset.subseteq_top) $$ [Hpts] with ⟨%v_in, Hown_in⟩; { iframe Hpts Hhi_old }
  imodintro
  isplitr [HpoolU]
  · iexists a, x_old, v_in
    isplitr; · ipureintro; exact hrv
    isplitl [HΦ]; · iexact HΦ
    isplitl [Hown_in]; · iexact Hown_in
    isplitr; · iexact Hinb
    iintro %x_new %v_new_in %Ψ_back Hown_new Hwp_back
    icases H_T.hi_load_val_hiPlace γt p x_new v_new_in hsized $$ Hown_new with ⟨%mv_new, Hpts_new, _, #Hhi_new⟩
    ihave Hbk1 := Hbk $$ %mv_new [Hpts_new]
    · isplitl [Hpts_new]; · iexact Hpts_new
      iexact Hinb
    imod Hbk1 with Hbk2
    iapply Hbk2 $$ %x_new %Ψ_back Hhi_new Hwp_back
  · iexact HpoolU

/-! ### 3.6 `Cell::into_inner` (`[HiCopy H_T]`) -/

/-- Direct `cellLogicalAuth`-indexed `LFnSpec` for `Cell<T>::into_inner(self) -> T`. -/
noncomputable def cellIntoInnerAuthSpec (H_T : HiTyRel T GF Eff₀ pc) [HiCopy H_T]
    (cellSem : SemTyInterp T GF pc) (br : CellSemBridge pc H_T.semInterp cellSem)
    (a : _root_.Aeneas.ITree.CellId) (x : H_T.HiTy) (mv_cell : MrValue) : LFnSpec GF :=
  mkUnsyncLFnSpec
    (fun γt args => iprop(⌜args = [(mv_cell, cellSem.resolvedTy.ty)]⌝ ∗
      (cellHiTyRelWithSem H_T cellSem br).hiOwnVal γt a mv_cell ∗ cellLogicalAuth H_T γt a x))
    (fun γt rv => iprop(H_T.hiOwnVal γt x rv ∗ cellLogicalAuth H_T γt a x))

/-- `wpWith`-coupled `LFnSpec` for `Cell<T>::into_inner(self) -> T` over `cellMagicSpecs`. -/
noncomputable def cellIntoInnerWpSpec (H_T : HiTyRel T GF Eff₀ pc) [HiCopy H_T]
    (cellSem : SemTyInterp T GF pc) (br : CellSemBridge pc H_T.semInterp cellSem)
    {Eff : _root_.ITree.Effect.{0}} [CellE H_T.HiTy -< Eff] (MSpecs : MagicSpecs GF Eff)
    (TermPost : TerminationInfo → IProp GF) (Φ : H_T.HiTy → IProp GF)
    (a : _root_.Aeneas.ITree.CellId) (mv_cell : MrValue) : LFnSpec GF :=
  mkUnsyncLFnSpec
    (fun γt args => iprop(⌜args = [(mv_cell, cellSem.resolvedTy.ty)]⌝ ∗
      (cellHiTyRelWithSem H_T cellSem br).hiOwnVal γt a mv_cell ∗
      wpWith MSpecs ⊤ TermPost (cell_into_inner_itree (Eff := Eff) a) Φ))
    (fun γt rv => iprop(∃ x : H_T.HiTy, H_T.hiOwnVal γt x rv ∗ Φ x))

/-- Lift `cellIntoInnerAuthSpec` to `cellIntoInnerWpSpec` (`CellMagicSub`). -/
theorem cellIntoInner_wp_lfn_wp_of_auth (H_T : HiTyRel T GF Eff₀ pc) [HiCopy H_T]
    (cellSem : SemTyInterp T GF pc) (br : CellSemBridge pc H_T.semInterp cellSem)
    {Eff : _root_.ITree.Effect.{0}} [CellE H_T.HiTy -< Eff]
    (MSpecs : MagicSpecs GF Eff) (hsub : ∀ γt, CellMagicSub H_T γt MSpecs) (TermPost : TerminationInfo → IProp GF)
    (func : Function) (Φ : H_T.HiTy → IProp GF) (a : _root_.Aeneas.ITree.CellId) (mv_cell : MrValue)
    (hauth : ∀ x, ⊢@{IProp GF} lfn_wp pc TermPost func (cellIntoInnerAuthSpec H_T cellSem br a x mv_cell)) :
    ⊢@{IProp GF} lfn_wp pc TermPost func (cellIntoInnerWpSpec H_T cellSem br MSpecs TermPost Φ a mv_cell) := by
  unfold lfn_wp live_fn_wp
  iintro %γt %F_all %tid %callers %caller_fr %nb %ub %caller_ret_ptr %st %up %callee_fr %ret_ptr %arg_ptrs %args %callee_ret_ty %hp
  dsimp only [cellIntoInnerWpSpec, mkUnsyncLFnSpec]; iintro ⟨⟨⟨%hargs, Hhi_c, Hwp⟩, HpoolU⟩, Hpool⟩ Hret Hargs Hdst Hcont
  irevert Hwp; rw [show cell_into_inner_itree (Eff := Eff) a = cell_get_itree (Eff := Eff) a from rfl]; iintro Hwp
  iapply threadWP_fupd; imod (wpWith_cell_get_itree_unpack H_T γt (hsub γt) a Φ) $$ Hwp with ⟨%x, Ha, Hk⟩; imodintro
  have hax := hauth x; unfold lfn_wp live_fn_wp at hax
  iapply hax $$ %γt %F_all %tid %callers %caller_fr %nb %ub %caller_ret_ptr %st %up %callee_fr %ret_ptr %arg_ptrs %args %callee_ret_ty [] [Hhi_c Ha HpoolU Hpool] Hret Hargs Hdst [Hcont Hk]
  · ipureintro; exact hp
  · dsimp only [cellIntoInnerAuthSpec, mkUnsyncLFnSpec]; isplitr [Hpool]; { isplitr [HpoolU]; { isplitr; { ipureintro; exact hargs }; iframe Hhi_c Ha }; iexact HpoolU }; iexact Hpool
  · iintro %rv %cth %hjmp Hpost Hpts
    iunfold cellIntoInnerAuthSpec at Hpost; iunfold mkUnsyncLFnSpec at Hpost
    icases Hpost with ⟨⟨⟨Hhi, Ha'⟩, HpoolU'⟩, Hpool'⟩
    iapply threadWP_fupd; imod Hk $$ Ha' with HΦ; imodintro
    iapply Hcont $$ [] [Hhi HΦ HpoolU' Hpool'] Hpts; { ipureintro; exact hjmp }
    isplitr [Hpool']; { isplitr [HpoolU']; { iexists x; iframe Hhi HΦ }; iexact HpoolU' }; iexact Hpool'

/-- Parametric MiniRust CFG `lfn_wp` proof for `core::cell::Cell<T>::into_inner(self) -> T`. -/
theorem cellIntoInner_auth_lfn_wp (hwide : Target.WidePtrWf T) (H_T : HiTyRel T GF Eff₀ pc) [HiCopy H_T]
    (cellSem : SemTyInterp T GF pc) (br : CellSemBridge pc H_T.semInterp cellSem)
    (TermPost : TerminationInfo → IProp GF) (func : Function) (ret a0 : LocalName) (b0 : BbName) (retagRet : Bool)
    (a : _root_.Aeneas.ITree.CellId) (x : H_T.HiTy) (mv_cell : MrValue)
    (hwf : func.Wf T pc.env.prog) (hargs : func.args = [a0]) (hret : func.ret = ret) (hstart : func.start = b0)
    (hfret : func.locals.get ret = some H_T.semInterp.resolvedTy.ty) (hfa0 : func.locals.get a0 = some cellSem.resolvedTy.ty)
    (hbb0 : func.blocks.get b0 = some ⟨[.Validate (.Local a0) true,
      .Assign (.Local ret) (.Load (.Field (.Field (.Local a0) 0) 0))] ++
      (if retagRet then [.Validate (.Local ret) false] else []), .Return, .Regular⟩) :
    ⊢@{IProp GF} lfn_wp pc TermPost func (cellIntoInnerAuthSpec H_T cellSem br a x mv_cell) := by
  refine lfn_wp_of_pool_sub pc TermPost func _ _ ?_; intro γt F_all _
  have hlay_in : H_T.semInterp.resolvedTy.ty.layout? T = some (.Sized br.sz br.al) := br.hInnerLay ▸ H_T.semInterp.tyWf.layout_eq
  have hUcLay : br.ucTy.layout? T = some (.Sized br.sz br.al) := cell_uc_lay H_T cellSem br
  have hwf_cell := cellSem.tyWf.ty_wf; have hwf_in := H_T.semInterp.tyWf.ty_wf
  have hcell_ret := Ty.layout_eq_ret_of_layout? T _ _ br.hCellLay
  have huc_ret := Ty.layout_eq_ret_of_layout? T _ _ hUcLay
  have hin_ret := Ty.layout_eq_ret_of_layout? T _ _ hlay_in
  unfold live_fn_spec live_fn_wp; dsimp only [cellIntoInnerAuthSpec, mkUnsyncLFnSpec]; imodintro
  iintro %tid %callers %caller_fr %nb %ub %caller_ret_ptr %st %up %callee_fr %ret_ptr %arg_ptrs %args %callee_ret_ty %hp
  iintro ⟨⟨%ha_eq, Hhi_c, Ha⟩, Hpool⟩ Hret_fr Hargs_fr HdstU Hcont; subst ha_eq
  icases cell_hiOwnVal_unwrap_withSem H_T cellSem br γt a x mv_cell $$ [Hhi_c Ha] with ⟨%mv_in, %hmv_c, #Hv_in, #Hhi_in, Ha⟩; { iframe Hhi_c Ha }
  subst hmv_c; rcases hp with ⟨rfl, hret_ty, rfl, hspa, hnb_start, hns0, hex, hperm, hlen1, hlen2, hsorted⟩
  rw [hret, hfret] at hret_ty; cases hret_ty; rcases arg_ptrs with _ | ⟨p0, _ | _⟩
  · simp at hlen2
  · icases live_frame_ret_pts_unpack pc.env callee_fr ret_ptr H_T.semInterp.resolvedTy.ty br.sz br.al hlay_in $$ Hret_fr with ⟨%id_ret, %⟨_, hprov_ret, _, _, _⟩, Htok_ret, Hun_ret⟩
    icases live_frame_args_pts_cons pc.env callee_fr callee_fr.func.args a0 [] hargs p0 [] (.Tuple [.Tuple [mv_in]], cellSem.resolvedTy.ty) [] $$ Hargs_fr with ⟨Harg0, _⟩
    icases live_frame_arg_pts_unpack pc.env callee_fr a0 p0 (.Tuple [.Tuple [mv_in]]) cellSem.resolvedTy.ty cellSem.resolvedTy.ty br.sz br.al hfa0 br.hCellLay $$ Harg0 with ⟨%id0, %⟨_, _, hprov0, hpos0, hal0, hinb0_sz⟩, Htok0, Hp0⟩
    have hinb0_0 := specInt_inBounds_unsigned_le (Int.le_of_lt hpos0) (Int.le_add_of_nonneg_right (Int.natCast_nonneg br.sz.raw)) hinb0_sz
    have hz_inb := cell_zero_inBounds_signed (T := T) (ptrSize_pos_of_inBounds hinb0_0)
    have hmeta0 : (p0.widen none).metadata = none := rfl
    have hoff_p0 : ({ ptr := if !LayoutStrategy.isSized (.Sized br.sz br.al) then ({ addr := (p0.widen none).thin_pointer.addr + Size.ZERO.bytes, provenance := (p0.widen none).thin_pointer.provenance } : ThinPointer (BasicProvenance Unit)).widen (p0.widen none).metadata else ({ addr := (p0.widen none).thin_pointer.addr + Size.ZERO.bytes, provenance := (p0.widen none).thin_pointer.provenance } : ThinPointer (BasicProvenance Unit)).widen none, aligned := true } : MrPlace) = { ptr := p0.widen none, aligned := true } := by cases p0; simp [LayoutStrategy.isSized, Size.ZERO, Size.bytes, ThinPointer.widen]
    rw [show callers ++ [caller_fr, callee_fr] = (callers ++ [caller_fr]) ++ [callee_fr] by simp [List.append_assoc]]
    iapply (cfg_region_wp_adequacy pc.env TermPost tid (fun _ _ => iprop(False)) { stack := (callers ++ [caller_fr]) ++ [callee_fr], state := .Enabled, unwind_payloads := up })
    isplitr []
    · let fr0 : StackFrame (BasicMem T) := ⟨callee_fr.func, callee_fr.locals, .BackToCaller (some nb) ub caller_ret_ptr, b0, 0, ()⟩
      have hnb_b0 : callee_fr.next_block = b0 := hnb_start.trans hstart
      have hfr0_eq : callee_fr = fr0 := by cases callee_fr; dsimp only [fr0] at hspa hnb_b0 hns0 hex ⊢; subst hspa hnb_b0 hns0 hex; rfl
      rw [hfr0_eq]
      have hperm0 : fr0.locals.entries.Perm [(ret, ret_ptr), (a0, p0)] := by dsimp only [fr0]; rw [hret, hargs] at hperm; exact hperm
      have hget0_ret : fr0.locals.get ret = some ret_ptr := specMap_get_of_perm_sorted hsorted hperm0 (by simp)
      have hget0_a0 : fr0.locals.get a0 = some p0 := specMap_get_of_perm_sorted hsorted hperm0 (by simp)
      have hd_in : H_T.hiOwnVal γt x mv_in ⊢@{IProp GF} WPi (embedLangStep tid (pc.env.checkValueDerefLang mv_in H_T.semInterp.resolvedTy.ty).run) @> langH T (threadWP pc.env TermPost) NoErrPost; ⊤ {{ fun () => H_T.hiOwnVal γt x mv_in }} :=
        H_T.hiOwnVal_check_deref (threadWP pc.env TermPost) ⊤ tid γt x mv_in
      have hd_uc : H_T.hiOwnVal γt x mv_in ⊢@{IProp GF} WPi (embedLangStep tid (pc.env.checkValueDerefLang (.Tuple [mv_in]) br.ucTy).run) @> langH T (threadWP pc.env TermPost) NoErrPost; ⊤ {{ fun () => H_T.hiOwnVal γt x mv_in }} := by
        rw [br.hUcTy]; exact iwp_checkValueDerefLang_tuple1 (threadWP pc.env TermPost) NoErrPost tid pc.env mv_in H_T.semInterp.resolvedTy.ty br.ucHead (H_T.hiOwnVal γt x mv_in) _ hd_in
      have hd_cell : H_T.hiOwnVal γt x mv_in ⊢@{IProp GF} WPi (embedLangStep tid (pc.env.checkValueDerefLang (.Tuple [.Tuple [mv_in]]) cellSem.resolvedTy.ty).run) @> langH T (threadWP pc.env TermPost) NoErrPost; ⊤ {{ fun () => H_T.hiOwnVal γt x mv_in }} := by
        rw [br.hCellTy]; exact iwp_checkValueDerefLang_tuple1 (threadWP pc.env TermPost) NoErrPost tid pc.env (.Tuple [mv_in]) br.ucTy br.cellHead (H_T.hiOwnVal γt x mv_in) _ hd_uc
      iapply (live_wp_validate_local_ptr hwide pc.env TermPost tid (fun _ _ => iprop(False)) (callers ++ [caller_fr]) fr0 up _ a0 true cellSem.resolvedTy.ty p0 (.Tuple [.Tuple [mv_in]]) (H_T.hiOwnVal γt x mv_in) hbb0 rfl rfl hfa0 hget0_a0 hwf_cell hd_cell)
      inext; isplitl [Hp0]; { iexact Hp0 }; isplitr; { iexact Hhi_in }; iintro Hp0 _; rw [show fr0.next_stmt + 1 = 1 from rfl]
      ihave Hp0_uc := (cell_tuple1_zero_pts_iff pc.env { ptr := p0.widen none, aligned := true } (.own 1) (.Tuple [mv_in]) br.ucTy cellSem.resolvedTy.ty br.cellHead br.sz br.al br.hCellTy hUcLay br.hCellLay hal0 hmeta0).mp $$ Hp0
      ihave Hp0_in := (cell_tuple1_zero_pts_iff pc.env { ptr := p0.widen none, aligned := true } (.own 1) mv_in H_T.semInterp.resolvedTy.ty br.ucTy br.ucHead br.sz br.al br.hUcTy hlay_in hUcLay hal0 hmeta0).mp $$ Hp0_uc
      let fr1 : StackFrame (BasicMem T) := { fr0 with next_stmt := 1 }
      let th1 : Thread (BasicMem T) := { stack := (callers ++ [caller_fr]) ++ [fr1], state := .Enabled, unwind_payloads := up }
      have h_f0 : (iprop(emp) : IProp GF) ⊢@{IProp GF} WPi (embedLangStep tid (th1.evalPlaceLang pc.env (.Field (.Local a0) 0)).run) @> langH T (threadWP pc.env TermPost) NoErrPost; ⊤ {{ fun (pt, th') => iprop(⌜pt = ({ ptr := p0.widen none, aligned := true }, br.ucTy) ∧ th' = th1⌝) }} := by
        apply (iwp_evalPlace_field (threadWP pc.env TermPost) NoErrPost tid (Ms := ⊤) th1 pc.env (.Local a0) 0)
        iintro _; ihave Hpla0 := iwp_evalPlace_local (threadWP pc.env TermPost) NoErrPost tid (Ms := ⊤) th1 pc.env a0 fr1 cellSem.resolvedTy.ty p0 (Thread.curFrame_append_singleton ..) hfa0 hget0_a0 $$ []; { itrivial }
        iapply wpi_wand $$ Hpla0; iintro %ra %hra; subst hra; dsimp only
        iexists [(Size.ZERO, br.ucTy)], br.cellHead, none, Size.ZERO, br.ucTy, (.Sized br.sz br.al), br.sz, (.Sized br.sz br.al), (.own 1)
        isplitr; { ipureintro; refine ⟨br.hCellTy, by decide, by simp [SpecList.len], rfl, hcell_ret, rfl, Nat.zero_le _, huc_ret, hz_inb, by simpa [Size.ZERO, Size.bytes, ThinPointer.widen] using hinb0_0⟩ }
        isplitr; { unfold ptr_inbounds_alive; simp [Size.ZERO, Size.bytes]; itrivial }; iintro _; rw [hoff_p0]; ipureintro; exact ⟨rfl, rfl⟩
      have h_f00 : (iprop(emp) : IProp GF) ⊢@{IProp GF} WPi (embedLangStep tid (th1.evalPlaceLang pc.env (.Field (.Field (.Local a0) 0) 0)).run) @> langH T (threadWP pc.env TermPost) NoErrPost; ⊤ {{ fun (pt, th') => iprop(⌜pt = ({ ptr := p0.widen none, aligned := true }, H_T.semInterp.resolvedTy.ty) ∧ th' = th1⌝) }} := by
        apply (iwp_evalPlace_field (threadWP pc.env TermPost) NoErrPost tid (Ms := ⊤) th1 pc.env (.Field (.Local a0) 0) 0)
        iintro _; ihave Hf0 := h_f0 $$ []; { itrivial }; iapply wpi_wand $$ Hf0; iintro %rf ⟨%hrf⟩; rcases rf with ⟨⟨pf, tf⟩, thf⟩; rcases hrf with ⟨hpf, rfl⟩; obtain ⟨hpf', htf'⟩ := Prod.mk.inj hpf; rw [hpf', htf']
        iexists [(Size.ZERO, H_T.semInterp.resolvedTy.ty)], br.ucHead, none, Size.ZERO, H_T.semInterp.resolvedTy.ty, (.Sized br.sz br.al), br.sz, (.Sized br.sz br.al), (.own 1)
        isplitr; { ipureintro; refine ⟨br.hUcTy, by decide, by simp [SpecList.len], rfl, huc_ret, rfl, Nat.zero_le _, hin_ret, hz_inb, by simpa [Size.ZERO, Size.bytes, ThinPointer.widen] using hinb0_0⟩ }
        isplitr; { unfold ptr_inbounds_alive; simp [Size.ZERO, Size.bytes]; itrivial }; iintro _; ipureintro
        exact ⟨by cases p0; dsimp only; simp [LayoutStrategy.isSized, Size.ZERO, Size.bytes, ThinPointer.widen], rfl⟩
      have hstep_ld : ▷ (H_T.hiOwnVal γt x mv_in ∗ live_place_pts_uninit T pc.env { ptr := ret_ptr.widen none, aligned := true } (.own 1) H_T.semInterp.resolvedTy.ty ∗ live_place_pts T pc.env { ptr := p0.widen none, aligned := true } (.own 1) mv_in H_T.semInterp.resolvedTy.ty ∗
          (live_place_pts T pc.env { ptr := ret_ptr.widen none, aligned := true } (.own 1) mv_in H_T.semInterp.resolvedTy.ty -∗ live_place_pts_uninit T pc.env { ptr := p0.widen none, aligned := true } (.own 1) H_T.semInterp.resolvedTy.ty -∗ cfg_region_wp pc.env TermPost tid (fun _ _ => iprop(False)) { stack := (callers ++ [caller_fr]) ++ [{ fr1 with next_stmt := 2 }], state := .Enabled, unwind_payloads := up })) ⊢
          cfg_region_wp pc.env TermPost tid (fun _ _ => iprop(False)) th1 := by
        refine live_wp_assign_place_uninit pc.env TermPost tid (fun _ _ => iprop(False)) (callers ++ [caller_fr]) fr1 up _ (.Local ret) (.Load (.Field (.Field (.Local a0) 0) 0)) _ hbb0 (by dsimp only [fr1, fr0]; cases retagRet <;> simp [SpecList.len]) (by cases retagRet <;> rfl) ?_
        iintro ⟨#Hhi_in', Hun_r, Hp0', Hk⟩
        ihave Hpl_r := iwp_evalPlace_local (threadWP pc.env TermPost) NoErrPost tid (Ms := ⊤) th1 pc.env ret fr1 H_T.semInterp.resolvedTy.ty ret_ptr (Thread.curFrame_append_singleton ..) hfret hget0_ret $$ []; { itrivial }
        iapply wpi_wand $$ Hpl_r; iintro %r1 %hr1; subst hr1; dsimp only; unfold Thread.evalValueLang
        iapply (wpi_lang_noErr_bind (threadWP pc.env TermPost) NoErrPost tid ⊤ ⊤ ⊤)
        ihave Hf00 := h_f00 $$ []; { itrivial }; iapply wpi_wand $$ Hf00; iintro %rf ⟨%hrf⟩; rcases rf with ⟨⟨pf, tf⟩, thf⟩; rcases hrf with ⟨hpf, rfl⟩; obtain ⟨hpf', htf'⟩ := Prod.mk.inj hpf; rw [hpf', htf']; dsimp only
        iapply (wpi_lang_noErr_bind (threadWP pc.env TermPost) NoErrPost tid ⊤ ⊤ ⊤)
        ihave Hld := iwp_placeLoad_live (threadWP pc.env TermPost) NoErrPost tid pc.env { ptr := p0.widen none, aligned := true } (.own 1) mv_in H_T.semInterp.resolvedTy.ty (H_T.hiOwnVal γt x mv_in) hwf_in hd_in $$ [Hp0']; { iframe Hp0' Hhi_in' }
        iapply wpi_wand $$ Hld; iintro %rv' ⟨%hrv', Hp0'', _⟩; rw [hrv', embedLangStep_pure]; iapply wpi_pure
        icases live_place_pts_extract_val_valid pc.env { ptr := p0.widen none, aligned := true } (.own 1) mv_in H_T.semInterp.resolvedTy.ty $$ Hp0'' with ⟨Hp0'', #Hv0'⟩
        isplitr; { ipureintro; exact ⟨rfl, hwide, hwf_in⟩ }; isplitl [Hun_r]; { iexact Hun_r }; isplitr; { iexact Hv0' }
        iintro Hpret; iexists (callers ++ [caller_fr]), fr1; isplitr; { ipureintro; exact ⟨rfl, rfl⟩ }
        rw [show fr1.next_stmt + 1 = 2 from rfl]; ihave Hun0' := live_place_pts_to_uninit pc.env { ptr := p0.widen none, aligned := true } (.own 1) mv_in H_T.semInterp.resolvedTy.ty $$ Hp0''
        iapply Hk $$ Hpret Hun0'
      iapply hstep_ld; inext; isplitr; { iexact Hhi_in }; isplitl [Hun_ret]; { iexact Hun_ret }; isplitl [Hp0_in]; { iexact Hp0_in }; iintro Hpret Hun0
      let preRet : SpecList Statement := [.Validate (.Local a0) true, .Assign (.Local ret) (.Load (.Field (.Field (.Local a0) 0) 0))]
      iapply (cell_opt_validate_local_ptr hwide pc.env TermPost tid (fun _ _ => iprop(False)) (callers ++ [caller_fr]) { fr1 with next_stmt := 2 } up retagRet preRet [] .Return .Regular
        ret H_T.semInterp.resolvedTy.ty ret_ptr mv_in (H_T.hiOwnVal γt x mv_in) (by dsimp only [fr1, fr0, preRet]; simpa [List.append_assoc] using hbb0) rfl hfret hget0_ret hwf_in hd_in)
      isplitl [Hpret]; { iexact Hpret }; isplitr; { iexact Hhi_in }; iintro Hpret' _
      let frEnd : StackFrame (BasicMem T) := { fr1 with next_stmt := preRet.length + if retagRet then 1 else 0 }
      have hperm_end : List.Perm frEnd.locals.entries ((frEnd.func.ret, ret_ptr) :: [(a0, p0)]) := by dsimp only [frEnd, fr1, fr0]; rw [hret]; exact hperm0
      have hrl_end : frEnd.func.locals.get frEnd.func.ret = some H_T.semInterp.resolvedTy.ty := by dsimp only [frEnd, fr1, fr0]; rw [hret]; exact hfret
      have hloc_end : frEnd.locals.get frEnd.func.ret = some ret_ptr := specMap_get_of_perm_sorted hsorted hperm_end (by simp)
      dsimp only; rw [show ({ stack := callers ++ [caller_fr] ++ [frEnd], state := .Enabled, unwind_payloads := up } : Thread (BasicMem T)) = { stack := callers ++ [caller_fr, frEnd], state := .Enabled, unwind_payloads := up } by simp [List.append_assoc]]
      iapply (cell_wp_return_ptr_live hwide pc.env TermPost tid (fun _ _ => iprop(False)) caller_fr frEnd callers up _ nb ub caller_ret_ptr ret_ptr H_T.semInterp.resolvedTy.ty mv_in id_ret br.sz br.al [(a0, p0)] (H_T.hiOwnVal γt x mv_in)
        hbb0 (by dsimp only [frEnd, fr1, preRet]; cases retagRet <;> simp [SpecList.len]) rfl rfl hrl_end hloc_end hperm_end hprov_ret hlay_in hwf_in hd_in)
      isplitr; { iexact Hhi_in }; isplitl [Htok_ret]; { iexact Htok_ret }; isplitl [Hpret']; { iexact Hpret' }
      isplitl [Htok0 Hun0]
      · dsimp only [listSep]; isplitl [Htok0 Hun0]
        · iapply (live_local_slot_res_of_uninit pc.env frEnd.func a0 p0 id0 br.sz br.al cellSem.resolvedTy.ty (by dsimp only [frEnd, fr1, fr0]; exact hfa0) br.hCellLay hprov0)
          isplitl [Htok0]; { iexact Htok0 }; unfold live_place_pts_uninit; icases Hun0 with ⟨%bs_u, Hraw_u⟩; iexists bs_u
          iapply (live_place_pts_raw_layout_congr pc.env { ptr := p0.widen none, aligned := true } (.own 1) bs_u (hlay_in.trans br.hCellLay.symm)).mp; iexact Hraw_u
        · itrivial
      isplitl [HdstU]; { iexact HdstU }; iintro _ Hcaller_pts; iapply threadWP_to_cfg_region_wp
      iapply Hcont $$ [] [Ha Hpool] Hcaller_pts; · ipureintro; exact Thread.jumpToBlock_append_singleton callers caller_fr .Enabled up nb
      · iframe Hhi_in Ha Hpool
    · iintro %bb %th' _ Hfalse; iexfalso; iexact Hfalse
  · simp at hlen2

/-- `wpWith`-coupled `lfn_wp` for `core::cell::Cell<T>::into_inner(self) -> T`. -/
theorem cellIntoInner_wp_lfn_wp (hwide : Target.WidePtrWf T) (H_T : HiTyRel T GF Eff₀ pc) [HiCopy H_T]
    (cellSem : SemTyInterp T GF pc) (br : CellSemBridge pc H_T.semInterp cellSem)
    {Eff : _root_.ITree.Effect.{0}} [CellE H_T.HiTy -< Eff] (MSpecs : MagicSpecs GF Eff) (hsub : ∀ γt, CellMagicSub H_T γt MSpecs)
    (TermPost : TerminationInfo → IProp GF) (func : Function) (ret a0 : LocalName) (b0 : BbName) (retagRet : Bool)
    (Φ : H_T.HiTy → IProp GF) (a : _root_.Aeneas.ITree.CellId) (mv_cell : MrValue)
    (hwf : func.Wf T pc.env.prog) (hargs : func.args = [a0]) (hret : func.ret = ret) (hstart : func.start = b0)
    (hfret : func.locals.get ret = some H_T.semInterp.resolvedTy.ty) (hfa0 : func.locals.get a0 = some cellSem.resolvedTy.ty)
    (hbb0 : func.blocks.get b0 = some ⟨[.Validate (.Local a0) true,
      .Assign (.Local ret) (.Load (.Field (.Field (.Local a0) 0) 0))] ++
      (if retagRet then [.Validate (.Local ret) false] else []), .Return, .Regular⟩) :
    ⊢@{IProp GF} lfn_wp pc TermPost func (cellIntoInnerWpSpec H_T cellSem br MSpecs TermPost Φ a mv_cell) := by
  refine cellIntoInner_wp_lfn_wp_of_auth H_T cellSem br MSpecs hsub TermPost func Φ a mv_cell (fun x => ?_)
  exact cellIntoInner_auth_lfn_wp hwide H_T cellSem br TermPost func ret a0 b0 retagRet a x mv_cell hwf hargs hret hstart hfret hfa0 hbb0

end CellOpsLayer2WP

/-! ## Section 4: Silent `Cell<T>` Kernel Sanity Canaries (`0` Banned Tokens) -/

section CellSanityChecks

private example {T : Type} [Target T] {GF : BundledGFunctors} {hlc : HasLC}
    [InvGS_gen hlc GF] [BasicMemGS T GF] [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF]
    [LLBCBaseGS GF] [CellLibGS GF] {Eff₀ : _root_.ITree.Effect.{0}} {pc : ProgCtx T}
    (H_T : HiTyRel T GF Eff₀ pc) [HiCopy H_T] (sz : Size) (al : Align)
    (hInner : H_T.semInterp.resolvedTy.pointee.layout = .Sized sz al) :
    CellSemBridge pc H_T.semInterp (cellSemTyInterp pc H_T.semInterp sz al hInner) :=
  cellSemBridge_direct pc H_T.semInterp sz al hInner

private example {T : Type} [Target T] {GF : BundledGFunctors} {hlc : HasLC}
    [InvGS_gen hlc GF] [BasicMemGS T GF] [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF]
    [LLBCBaseGS GF] [CellLibGS GF] {Eff₀ : _root_.ITree.Effect.{0}} {pc : ProgCtx T}
    (H_T : HiTyRel T GF Eff₀ pc) [HiCopy H_T] (cellSem : SemTyInterp T GF pc)
    (br : CellSemBridge pc H_T.semInterp cellSem) (cellPt : PointeeInfo)
    (γt : LLBCThreadId) (a : _root_.Aeneas.ITree.CellId) (p : MrPlace) (q : Qp) (γ_na : GName) (u : LLBCVal)
    (x : H_T.HiTy) (mv : MrValue) (v : LLBCVal) :
    CellMagicCompat H_T γt (cellMagicSpecs H_T γt) ∧
    CellMagicSub H_T γt (cellMagicSpecs H_T γt) ∧
    ((cellNewAuthSpec H_T cellSem br x mv).Pre γt [(mv, H_T.semInterp.resolvedTy.ty)] =
      iprop((⌜[(mv, H_T.semInterp.resolvedTy.ty)] = [(mv, H_T.semInterp.resolvedTy.ty)]⌝ ∗ H_T.hiOwnVal γt x mv) ∗ NaPool γt (↑unsyncN))) ∧
    ((cellGetWpSpec H_T cellSem br cellPt (cellMagicSpecs H_T γt) NoErrPost (fun _ => iprop(emp)) p q a γ_na u).Pre γt
        [(.Ptr p.ptr, .Ptr (.Ref .Immutable cellPt))] =
      iprop((⌜([(Value.Ptr p.ptr, Ty.Ptr (.Ref .Immutable cellPt))] : List (MrValue × Ty)) = [(Value.Ptr p.ptr, Ty.Ptr (.Ref .Immutable cellPt))] ∧
          p.aligned = true ∧ p.ptr.metadata = none⌝ ∗
        (cellHiTyRelWithSem H_T cellSem br).shrHiPlace γt q p a γ_na u ∗ live_place_inbounds T p br.sz ∗
        wpWith (cellMagicSpecs H_T γt) ⊤ NoErrPost (cell_get_itree (α := H_T.HiTy) (Eff := CellE H_T.HiTy) a) (fun _ => iprop(emp))) ∗
        NaPool γt (↑unsyncN))) ∧
    ((cellSetAuthSpec H_T cellSem br cellPt p q a γ_na u x x mv).Post γt (Value.Tuple []) =
      iprop((⌜(Value.Tuple [] : MrValue) = Value.Tuple []⌝ ∗ (cellHiTyRelWithSem H_T cellSem br).shrHiPlace γt q p a γ_na u ∗
        live_place_inbounds T p br.sz ∗ cellLogicalAuth H_T γt a x) ∗ NaPool γt (↑unsyncN))) ∧
    ((cellGetMutWpSpec H_T cellSem br cellPt (cellMagicSpecs H_T γt) NoErrPost (fun y => (y, ())) (fun _ => iprop(emp)) p v).Post γt (Value.Ptr p.ptr) =
      iprop((∃ (a' : _root_.Aeneas.ITree.CellId) (x_old : H_T.HiTy) (mv_old : MrValue),
        ⌜(Value.Ptr p.ptr : MrValue) = Value.Ptr p.ptr⌝ ∗ H_T.hiOwnVal γt x_old mv_old ∗
        liveMutRefD T pc.env H_T.semInterp.resolvedTy.ty br.sz p mv_old
          (fun mv_new => iprop(H_T.hiOwnVal γt (x_old, ()).1 mv_new -∗
            |={⊤}=> ∃ v_new, (cellHiTyRelWithSem H_T cellSem br).ownHiPlace γt p a' v_new ∗
              live_place_inbounds T p br.sz ∗ emp))) ∗ NaPool γt (↑unsyncN))) ∧
    ((cellIntoInnerAuthSpec H_T cellSem br a x mv).Post γt mv =
      iprop((H_T.hiOwnVal γt x mv ∗ cellLogicalAuth H_T γt a x) ∗ NaPool γt (↑unsyncN))) ∧
    (∀ f : _root_.Aeneas.ITree.CellId → IProp GF,
      (∀ a', cellLogicalAuth H_T γt a' x ={⊤}=∗ f a') ⊢
        wpWith (cellMagicSpecs H_T γt) ⊤ NoErrPost (cell_new_itree (Eff := CellE H_T.HiTy) x) f) := by
  refine ⟨cellMagicCompat_self H_T γt, cellMagicSub_self H_T γt, rfl, rfl, rfl, rfl, rfl, ?_⟩
  intro f; exact wpWith_cell_new_itree H_T γt (cellMagicCompat_self H_T γt) x f

private example {T : Type} [Target T] {GF : BundledGFunctors} {hlc : HasLC}
    [InvGS_gen hlc GF] [BasicMemGS T GF] [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF]
    [LLBCBaseGS GF] [CellLibGS GF] {Eff₀ : _root_.ITree.Effect.{0}} {pc : ProgCtx T}
    (H_T : HiTyRel T GF Eff₀ pc) [HiCopy H_T] (cellSem : SemTyInterp T GF pc)
    (br : CellSemBridge pc H_T.semInterp cellSem) (cellPt : PointeeInfo) (γt : LLBCThreadId)
    (a : _root_.Aeneas.ITree.CellId) (x_old x_new : H_T.HiTy) (p : MrPlace) (v : LLBCVal) :
    (∀ Φ, cellLogicalAuth H_T γt a x_old ∗ (cellLogicalAuth H_T γt a x_old ={⊤}=∗ Φ (x_old, fun x => do CellE.set a x; pure a)) ⊢
      wpWith (cellMagicSpecs H_T γt) ⊤ NoErrPost (cell_get_mut_back_itree (Eff := CellE H_T.HiTy) a) Φ) ∧
    (∀ Ψ, cellLogicalAuth H_T γt a x_old ∗ (cellLogicalAuth H_T γt a x_new ={⊤}=∗ Ψ a) ⊢
      wpWith (cellMagicSpecs H_T γt) ⊤ NoErrPost (do CellE.set (E := termE ⊕ₑ CellE H_T.HiTy) a x_new; pure a) Ψ) ∧
    ((cellGetMutBackOwnSpec H_T cellSem br cellPt (cellMagicSpecs H_T γt) NoErrPost (fun _ => iprop(emp)) p v).Pre γt [(.Ptr p.ptr, .Ptr (.Ref .Mutable cellPt))] =
      (cellGetMutBackWpSpec H_T cellSem br cellPt (cellMagicSpecs H_T γt) NoErrPost (fun _ => iprop(emp)) p v).Pre γt [(.Ptr p.ptr, .Ptr (.Ref .Mutable cellPt))]) :=
  ⟨fun Φ => wpWith_cell_get_mut_back_itree H_T γt (cellMagicCompat_self H_T γt) a x_old Φ,
   fun Ψ => wpWith_cell_get_mut_back_closure H_T γt (cellMagicCompat_self H_T γt) a x_old x_new Ψ, rfl⟩

end CellSanityChecks

end Aeneas.Stdlib
