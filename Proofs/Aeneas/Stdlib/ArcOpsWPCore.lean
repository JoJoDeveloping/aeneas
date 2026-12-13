/-
  Standard Library `alloc::sync::Arc<T>` Core WP Specifications (`Aeneas.Stdlib.ArcOpsWPCore`).

  Wave-4A Part B companion module (`M72a2`, decoupled from `OwnVal*` / `OwnState*` and
  parallel-safe with `CellAndArcOpsWPCore`; see `AENEAS_LLBC_PORT_PLAN.md` §3.6, §5.1, §8 `D6`):
  - **Section 1**: `NaPool γt (↑unsyncN)` absorption & view-shift combinators for `LFnSpec` / `lfn_wp`,
    plus Layer-2 `Arc<T>` operational, inbounds, and lock-free projection bridges over
    `CellAndArcHiRel`.
  - **Section 2 (Part B Layer 1)**: Pure-erased `Arc<T> ↦ α` (`D6`, Option 2, zero `ArcE`
    effect overhead) functional `ITree` models (`arcLayoutValid`, `arc_new_itree`,
    `arc_clone_itree`, `arc_deref_itree`, `arc_drop_itree`, `arc_hi_drop_itree`) and `wpWith`
    coupling laws (including `allowAbort` `TermPost .Abort` compatibility for layout invalidity
    and `MAX_REFCOUNT` overflow).
  - **Section 3 (Part B Layer 2)**: `NaPool γt (↑unsyncN)`-absorbing `LFnSpec`s (every `&self` /
    `&mut self` / `*mut self` spec takes `(p : MrPlace)` explicitly) and parametric MiniRust
    CFG `lfn_wp` proofs for `Arc::{new, clone, deref}` over `arcHiTyRelWithSem` / `arcHiTyRel`
    (see `ArcDropWPCore` for `Arc::{drop, drop_glue}`), handling atomic `fetch_add(1, Relaxed)`
    + `MAX_REFCOUNT` `.Intrinsic .Abort` and lock-free `Deref`.
  - **Section 4**: Silent `Arc<T>` kernel sanity checks (`0` banned tokens).
-/
import Proofs.Aeneas.Stdlib.CellAndArcHiRel
import Proofs.Aeneas.Stdlib.PromotedCache4
import Proofs.Aeneas.IrisWP.StaticGlobals
import Proofs.Aeneas.ITree.Effects
import Proofs.Aeneas.ITree.WeakestPreLaws
import Proofs.Aeneas.ITree.Tactics
import Proofs.LLBC.CallCoreWP
import Proofs.LLBC.Lib.CellAndArc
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

/-! ## Section 1: `NaPool γt (↑unsyncN)` Helpers & `Arc<T>` Layer-2 Operational Bridges -/

section ArcPoolAndLfnWpCombinators

variable {T : Type} [Target T] {hlc : HasLC} {GF : BundledGFunctors}
  [InvGS_gen hlc GF] [BasicMemGS T GF] [LLBCBaseGS GF]

/-- Combine `NaPool γt (↑unsyncN)` with an arbitrary caller frame pool `NaPool γt F`. -/
theorem arc_naPool_combine_unsyncN (γt : LLBCThreadId) (F : CoPset) :
    NaPool γt (↑unsyncN) ∗ NaPool γt F ⊢@{IProp GF}
      ⌜(↑unsyncN : CoPset) ⊆ (↑unsyncN ∪ F) ∧ F ## (↑unsyncN : CoPset)⌝ ∗
      NaPool γt (↑unsyncN ∪ F) := by
  iintro ⟨Hu, HF⟩
  icases NaPool_disjoint $$ Hu HF with %hdisj
  isplitr
  · ipureintro; exact ⟨fun x hx => LawfulSet.mem_union.mpr (Or.inl hx), LawfulSet.disjoint_symm hdisj⟩
  · iapply (NaPool_union hdisj).mpr; isplitl [Hu]; { iexact Hu }; iexact HF

/-- Split `NaPool γt (↑unsyncN ∪ F)` back into `NaPool γt (↑unsyncN) ∗ NaPool γt F`. -/
theorem arc_naPool_split_unsyncN (γt : LLBCThreadId) (F : CoPset) (hdisj : F ## (↑unsyncN : CoPset)) :
    NaPool γt (↑unsyncN ∪ F) ⊢@{IProp GF} NaPool γt (↑unsyncN) ∗ NaPool γt F :=
  (NaPool_union (LawfulSet.disjoint_symm hdisj)).mp

/-- Package a `(Pre, Post)` pair into an `NaPool γt (↑unsyncN)`-absorbing `LFnSpec`. -/
noncomputable def arcUnsyncLFnSpec
    (Pre : LLBCThreadId → SpecList (MrValue × Ty) → IProp GF)
    (Post : LLBCThreadId → MrValue → IProp GF) : LFnSpec GF where
  Pre := fun γt args => iprop(Pre γt args ∗ NaPool γt (↑unsyncN))
  Post := fun γt rv => iprop(Post γt rv ∗ NaPool γt (↑unsyncN))

section ArcLfnWpFupdCombinators

variable [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF]

/-- Fancy-update monotonicity for `lfn_wp`. -/
theorem arc_lfn_wp_mono_fupd (pc : ProgCtx T) (TermPost : TerminationInfo → IProp GF)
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

/-- Fancy-update framing for `lfn_wp`: threads a thread-indexed resource `R γt`
    from `spec₂.Pre` across `spec₁` into `spec₂.Post`. -/
theorem arc_lfn_wp_frame_fupd (pc : ProgCtx T) (TermPost : TerminationInfo → IProp GF)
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

/-- Lift any `(∀ γt F_all, ↑unsyncN ⊆ F_all → live_fn_spec ... (Pre ∗ NaPool γt F_all) ...)`
    proof into `lfn_wp` over `arcUnsyncLFnSpec Pre Post`. -/
theorem arc_lfn_wp_of_pool_sub (pc : ProgCtx T) (TermPost : TerminationInfo → IProp GF) (func : Function)
    (Pre : LLBCThreadId → SpecList (MrValue × Ty) → IProp GF) (Post : LLBCThreadId → MrValue → IProp GF)
    (h : ∀ (γt : LLBCThreadId) (F_all : CoPset), (↑unsyncN : CoPset) ⊆ F_all →
      ⊢@{IProp GF} live_fn_spec pc.env TermPost func
        (fun args => iprop(Pre γt args ∗ NaPool γt F_all)) (fun rv => iprop(Post γt rv ∗ NaPool γt F_all))) :
    ⊢@{IProp GF} lfn_wp pc TermPost func (arcUnsyncLFnSpec Pre Post) := by
  unfold lfn_wp live_fn_wp; dsimp only [arcUnsyncLFnSpec]
  iintro %γt %F %tid %callers %caller_fr %nb %ub %caller_ret_ptr %st %up
    %callee_fr %ret_ptr %arg_ptrs %args %callee_ret_ty %hp ⟨⟨Hpre, Hu⟩, HF⟩ Hret Hargs Hdst Hcont
  icases arc_naPool_combine_unsyncN γt F $$ [Hu HF] with ⟨%⟨hsub, hdisj⟩, HpoolU⟩; { iframe Hu HF }
  have hlive := h γt (↑unsyncN ∪ F) hsub; unfold live_fn_spec live_fn_wp at hlive; ihave #Hlive := hlive
  iapply Hlive $$ %tid %callers %caller_fr %nb %ub %caller_ret_ptr %st %up
    %callee_fr %ret_ptr %arg_ptrs %args %callee_ret_ty [] [Hpre HpoolU] Hret Hargs Hdst [Hcont]
  · ipureintro; exact hp
  · isplitl [Hpre]; { iexact Hpre }; iexact HpoolU
  · iintro %rv %cth %hjmp ⟨Hpost, HpoolU'⟩ Hpts
    icases arc_naPool_split_unsyncN γt F hdisj $$ HpoolU' with ⟨Hu', HF'⟩
    iapply Hcont $$ [] [Hpost Hu' HF'] Hpts
    · ipureintro; exact hjmp
    · isplitl [Hpost Hu']; { isplitl [Hpost]; { iexact Hpost }; iexact Hu' }; iexact HF'

/-- Lift an un-pooled `live_fn_spec` family directly into `lfn_wp` with `arcUnsyncLFnSpec`. -/
theorem arc_lfn_wp_of_live_fn_spec_unsyncN (pc : ProgCtx T) (TermPost : TerminationInfo → IProp GF) (func : Function)
    (Pre : LLBCThreadId → SpecList (MrValue × Ty) → IProp GF) (Post : LLBCThreadId → MrValue → IProp GF)
    (h : ∀ γt, ⊢@{IProp GF} live_fn_spec pc.env TermPost func (Pre γt) (Post γt)) :
    ⊢@{IProp GF} lfn_wp pc TermPost func (arcUnsyncLFnSpec Pre Post) := by
  unfold lfn_wp live_fn_wp; dsimp only [arcUnsyncLFnSpec]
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

/-- Lift `live_fn_spec` with `|={⊤}=>` entry/exit transformations framing `R` into `arcUnsyncLFnSpec`. -/
theorem arc_lfn_wp_of_live_fn_spec_fupd (pc : ProgCtx T) (TermPost : TerminationInfo → IProp GF)
    (func : Function) (Pre : LLBCThreadId → SpecList (MrValue × Ty) → IProp GF)
    (Post : LLBCThreadId → MrValue → IProp GF)
    (P : SpecList (MrValue × Ty) → IProp GF) (Q : MrValue → IProp GF)
    (hstep : ∀ (γt : LLBCThreadId) (args : SpecList (MrValue × Ty)),
      (Pre γt args ∗ NaPool γt (↑unsyncN)) ⊢@{IProp GF}
        |={⊤}=> ∃ R : IProp GF, P args ∗ R ∗ (∀ rv, Q rv ∗ R ={⊤}=∗ Post γt rv ∗ NaPool γt (↑unsyncN))) :
    live_fn_spec pc.env TermPost func P Q ⊢@{IProp GF}
      lfn_wp pc TermPost func (arcUnsyncLFnSpec Pre Post) := by
  unfold lfn_wp live_fn_wp; dsimp only [arcUnsyncLFnSpec]
  iintro Hspec %γt %F %tid %callers %caller_fr %nb %ub %caller_ret_ptr %st %up
    %callee_fr %ret_ptr %arg_ptrs %args %callee_ret_ty %hp ⟨Hpre, Hpool⟩ Hret Hargs Hdst Hcont
  ihave #Hspec' := Hspec
  iunfold live_fn_spec at Hspec'; iunfold live_fn_wp at Hspec'
  iapply threadWP_fupd
  imod (hstep γt args) $$ Hpre with ⟨%R, HP, HR, Hback⟩
  imodintro
  iapply Hspec' $$ %tid %callers %caller_fr %nb %ub %caller_ret_ptr %st %up
    %callee_fr %ret_ptr %arg_ptrs %args %callee_ret_ty [] HP Hret Hargs Hdst [HR Hback Hpool Hcont]
  · ipureintro; exact hp
  · iintro %rv %cth %hjmp HQ Hpts
    iapply threadWP_fupd
    imod Hback $$ [HQ HR] with Hpost; { iframe HQ HR }
    imodintro
    iapply Hcont $$ %rv %cth [] [Hpost Hpool] Hpts
    · ipureintro; exact hjmp
    · iframe Hpost Hpool

end ArcLfnWpFupdCombinators

end ArcPoolAndLfnWpCombinators

section ArcLayer2Bridges

variable {T : Type} [Target T] {hlc : HasLC} {GF : BundledGFunctors}
  [InvGS_gen hlc GF] [BasicMemGS T GF] [LLBCBaseGS GF]
  {Eff : _root_.ITree.Effect.{0}} {pc : ProgCtx T}

/-- Pack `(mv = br.mkMrVal ptr ∧ RawPtrValid T pc.env .None (ptr.widen none))` and `arcOwnRel`
    into `(arcHiTyRelWithSem H_T L arcSem br).hiOwnVal γt x mv`. -/
theorem arc_hiOwnVal_pack [ArcLibGS GF]
    (H_T : HiTyRel T GF Eff pc) (L : ArcInnerLayout T)
    (arcSem : SemTyInterp T GF pc) (br : ArcPtrBridge pc arcSem)
    (γt : LLBCThreadId) (x : H_T.HiTy) (ptr : MrThinPtr) (mv : MrValue)
    (hmv : mv = br.mkMrVal ptr) (hvalid : RawPtrValid T pc.env .None (ptr.widen none)) :
    arcOwnRel H_T L arcSem br γt x (br.mkVal ptr) ⊢@{IProp GF}
      (arcHiTyRelWithSem H_T L arcSem br).hiOwnVal γt x mv := by
  iintro Hown
  dsimp only [arcHiTyRelWithSem, mkNoSafePtrHiTyRel]
  iexists br.mkVal ptr
  isplitr; · iapply (br.concretizes_iff (br.mkVal ptr) mv).mpr; ipureintro; exact ⟨ptr, rfl, hmv, hvalid⟩
  isplitr; · iapply (br.ownNoAddr_iff γt (br.mkVal ptr)).mpr; ipureintro; exact ⟨ptr, rfl, hvalid⟩
  iexact Hown

/-- Unpack `(arcHiTyRelWithSem H_T L arcSem br).hiOwnVal γt x mv` into
    `ptr : MrThinPtr`, `mv = br.mkMrVal ptr`, `RawPtrValid`, and `arcOwnRel`. -/
theorem arc_hiOwnVal_unpack [ArcLibGS GF]
    (H_T : HiTyRel T GF Eff pc) (L : ArcInnerLayout T)
    (arcSem : SemTyInterp T GF pc) (br : ArcPtrBridge pc arcSem)
    (γt : LLBCThreadId) (x : H_T.HiTy) (mv : MrValue) :
    (arcHiTyRelWithSem H_T L arcSem br).hiOwnVal γt x mv ⊢@{IProp GF}
      ∃ ptr : MrThinPtr,
        ⌜mv = br.mkMrVal ptr ∧ RawPtrValid T pc.env .None (ptr.widen none)⌝ ∗
        arcOwnRel H_T L arcSem br γt x (br.mkVal ptr) := by
  dsimp only [arcHiTyRelWithSem, mkNoSafePtrHiTyRel]
  iintro ⟨%v, Hc, Hna, Hown⟩
  icases (br.concretizes_iff v mv).mp $$ Hc with %⟨ptr, hv, hmv, hvalid⟩
  subst hv
  iexists ptr
  isplitr; · ipureintro; exact ⟨hmv, hvalid⟩
  iexact Hown

/-- Unpack `(arcHiTyRelWithSem H_T L arcSem br).shrHiPlace γt q p x w u` into
    `arcShrRel ∗ arcSem.shrPlace`. -/
theorem arc_shrHiPlace_unpack [ArcLibGS GF]
    (H_T : HiTyRel T GF Eff pc) (L : ArcInnerLayout T)
    (arcSem : SemTyInterp T GF pc) (br : ArcPtrBridge pc arcSem)
    (γt : LLBCThreadId) (q : Qp) (p : MrPlace) (x : H_T.HiTy)
    (w : ArcShrWit H_T.ShrWit) (u : LLBCVal) :
    (arcHiTyRelWithSem H_T L arcSem br).shrHiPlace γt q p x w u ⊢@{IProp GF}
      arcShrRel H_T L arcSem br γt q x w u ∗ arcSem.shrPlace γt q p u :=
  .rfl

/-- Pack `arcShrRel ∗ arcSem.shrPlace` back into
    `(arcHiTyRelWithSem H_T L arcSem br).shrHiPlace γt q p x w u`. -/
theorem arc_shrHiPlace_pack [ArcLibGS GF]
    (H_T : HiTyRel T GF Eff pc) (L : ArcInnerLayout T)
    (arcSem : SemTyInterp T GF pc) (br : ArcPtrBridge pc arcSem)
    (γt : LLBCThreadId) (q : Qp) (p : MrPlace) (x : H_T.HiTy)
    (w : ArcShrWit H_T.ShrWit) (u : LLBCVal) :
    arcShrRel H_T L arcSem br γt q x w u ∗ arcSem.shrPlace γt q p u ⊢@{IProp GF}
      (arcHiTyRelWithSem H_T L arcSem br).shrHiPlace γt q p x w u :=
  .rfl

/-- Allocate a fresh `Arc<T>` (`arcHiTyRelWithSem.hiOwnVal`) from pre-split heap `ArcInner`
    (`stackSlotTok`, `L.innerPlace` `live_place_pts` with `(count = 1, data = mv_in)`,
    `H_T.hiOwnVal γt x mv_in`, and `NaPool γt F`) for `Arc::new`. -/
theorem arc_hi_new_of_heap_inner [ArcLibGS GF]
    (H_T : HiTyRel T GF Eff pc) (L : ArcInnerLayout T)
    (arcSem : SemTyInterp T GF pc) (br : ArcPtrBridge pc arcSem)
    (γt : LLBCThreadId) (ptr : MrThinPtr) (id : AllocId)
    (x : H_T.HiTy) (mv_in : MrValue) {E F : CoPset}
    (hsub : ↑syncN ⊆ E)
    (hprov : ptr.provenance = some (id, ()))
    (hpos : 0 < ptr.addr)
    (hptr_al : L.innerAlign.isAligned ptr.addr = true)
    (hptr_inb : SpecInt.inBounds (ptr.addr + L.innerSize.bytes) .Unsigned (Target.ptrSize T) = true)
    (hptrValid : RawPtrValid T pc.env .None (ptr.widen none))
    (hwf : L.innerTy.Wf T pc.env.prog)
    (haligned : ∀ f ∈ L.sizedFields, ∀ fsz fal, f.2.layout? T = some (.Sized fsz fal) →
      fal.isAligned (ptr.addr + f.1.bytes) = true)
    (hdata_eq : L.dataTy = H_T.semInterp.resolvedTy.ty)
    (hsized : H_T.semInterp.resolvedTy.pointee.layout.isSized = true)
    (h1Rep : (IntType.usizeTy T).canRepresent 1 = true) :
    stackSlotTok T id .Heap ptr.addr L.innerSize L.innerAlign ∗
      live_place_pts T pc.env (L.innerPlace ptr) (.own 1)
        (.Tuple (if L.countIdx = 0 then [.Int 1, mv_in] else [mv_in, .Int 1])) L.innerTy ∗
      H_T.hiOwnVal γt x mv_in ∗
      NaPool γt F ⊢@{IProp GF}
      |={E}=> (arcHiTyRelWithSem H_T L arcSem br).hiOwnVal γt x (br.mkMrVal ptr) ∗ NaPool γt F := by
  iintro ⟨Hslot, Hinner, Hhi, Hpool⟩
  have hal_fields : ∀ f ∈ L.sizedFields, ∀ fsz fal, f.2.layout? T = some (.Sized fsz fal) →
      fal.isAligned ((L.innerPlace ptr).ptr.thin_pointer.addr + f.1.bytes) = true := by
    simpa [ArcInnerLayout.innerPlace, ThinPointer.widen] using haligned
  have hinner_eq : L.innerTy = .Tuple L.sizedFields L.headLay none := rfl
  irevert Hinner; rw [hinner_eq]; iintro Hinner
  icases (live_place_pts_tuple_split pc.env (L.innerPlace ptr) (.own 1)
      (if L.countIdx = 0 then [.Int 1, mv_in] else [mv_in, .Int 1])
      L.sizedFields L.headLay hwf hal_fields).mp $$ Hinner with
    ⟨%id', %off', Hmeta', %_, Hfs, Hpad⟩
  icases stackSlotTok_extract_info id .Heap ptr.addr L.innerSize L.innerAlign $$ Hslot with ⟨Hslot, #Hinfo⟩
  iunfold place_meta at Hmeta'
  icases Hmeta' with ⟨%k', %ba', %asz', %aal', %sz', %al', %hp', #Hi'⟩
  have hid_eq : id = id' := by
    have h1 : (L.innerPlace ptr).ptr.thin_pointer.provenance = some (id', ()) := hp'.2.1
    change ptr.provenance = some (id', ()) at h1
    rw [hprov] at h1; exact (Prod.mk.inj (Option.some.inj h1)).1
  subst id'
  ihave %heq := alloc_info_agree (T := T) id .Heap k' ptr.addr ba' L.innerSize asz' L.innerAlign aal' $$ Hinfo Hi'
  obtain ⟨rfl, rfl, rfl, rfl⟩ := heq
  have hoff_eq : off' = Size.ZERO := by
    cases off' with | mk r =>
    have hb : (r : Int) = (L.innerPlace ptr).ptr.thin_pointer.addr - ptr.addr := hp'.2.2.1
    change (r : Int) = ptr.addr - ptr.addr at hb
    rw [Int.sub_self] at hb; congr 1; omega
  subst off'
  have hpad_shift :
      ([∗list] g ∈ tuplePaddingGaps T L.headLay L.sizedFields,
        ∃ pad_bs : List _root_.MiniRust.Iris.ByteVal, ⌜pad_bs.length = g.2.bytesNat⌝ ∗
          live_slice_pts (T := T) id ⟨Size.ZERO.bytesNat + g.1.bytesNat⟩ (.own 1) pad_bs) ⊢@{IProp GF}
      ([∗list] g ∈ tuplePaddingGaps T L.headLay L.sizedFields,
        ∃ pad_bs : List _root_.MiniRust.Iris.ByteVal, ⌜pad_bs.length = g.2.bytesNat⌝ ∗
          live_slice_pts (T := T) id g.1 (.own 1) pad_bs) := by
    simp only [Size.ZERO, Size.bytesNat, Nat.zero_add]; exact .rfl
  ihave Hpad' := hpad_shift $$ Hpad
  have Hcnt_Hdata :
      ([∗list] f; x ∈ L.sizedFields; (if L.countIdx = 0 then [Value.Int 1, mv_in] else [mv_in, Value.Int 1]),
        live_place_pts T pc.env (placeOffset (L.innerPlace ptr) f.1) (.own 1) x f.2) ⊢@{IProp GF}
      live_place_pts T pc.env (L.countPlace ptr) (.own 1) (.Int 1) (.Int (IntType.usizeTy T)) ∗
      live_place_pts T pc.env (L.dataPlace ptr) (.own 1) mv_in H_T.semInterp.resolvedTy.ty := by
    rcases L.fields_cases with ⟨hc0, _, hsf⟩ | ⟨hc1, _, hsf⟩
    · simp only [hc0, ↓reduceIte]; rw [hsf]
      iintro Hfs
      icases BigSepL2.bigSepL2_cons.mp $$ Hfs with ⟨Hc, Hfs1⟩
      icases BigSepL2.bigSepL2_cons.mp $$ Hfs1 with ⟨Hd, _⟩
      isplitl [Hc]; · dsimp only [ArcInnerLayout.countPlace]; iexact Hc
      · dsimp only [ArcInnerLayout.dataPlace]; rw [← hdata_eq]; iexact Hd
    · simp only [hc1, (by decide : (1 = 0) = False), ↓reduceIte]; rw [hsf]
      iintro Hfs
      icases BigSepL2.bigSepL2_cons.mp $$ Hfs with ⟨Hd, Hfs1⟩
      icases BigSepL2.bigSepL2_cons.mp $$ Hfs1 with ⟨Hc, _⟩
      isplitl [Hc]; · dsimp only [ArcInnerLayout.countPlace]; iexact Hc
      · dsimp only [ArcInnerLayout.dataPlace]; rw [← hdata_eq]; iexact Hd
  icases Hcnt_Hdata $$ Hfs with ⟨Hcnt, Hdata⟩
  imod (H_T.hi_store_val γt (L.dataPlace ptr) x mv_in E hsized hsub) $$ [Hdata Hhi] with ⟨%v_in, Hown_in⟩
  · iframe Hdata Hhi
  have Hmeta_pack : alloc_info (T := T) id .Heap ptr.addr L.innerSize L.innerAlign ⊢@{IProp GF}
      place_meta T (L.innerPlace ptr) L.innerTy id Size.ZERO := by
    iintro #Hi0; unfold place_meta; iexists .Heap, ptr.addr, L.innerSize, L.innerAlign, sz', al'
    isplitr; · ipureintro; exact hp'
    · iexact Hi0
  ihave #Hmeta := Hmeta_pack $$ Hi'
  imod (H_T.hi_share_hiPlace γt (L.dataPlace ptr) x v_in E F hsub) $$ [Hown_in Hpool] with ⟨%w_in, %u_in, _, Hshr_in, Hpool'⟩
  · unfold HiTyRel.ownHiPlace; iframe Hown_in Hpool
  imod (arc_hi_new_alloc H_T L arcSem br γt ptr id x w_in u_in (E := E) hprov hpos hptr_al hptr_inb hptrValid hwf haligned h1Rep) $$
      [Hslot Hcnt Hpad' Hshr_in] with Hown_arc
  · iframe Hslot Hmeta Hcnt Hpad' Hshr_in
  imodintro
  isplitr [Hpool']
  · iapply (arc_hiOwnVal_pack H_T L arcSem br γt x ptr (br.mkMrVal ptr) rfl hptrValid) $$ Hown_arc
  · iexact Hpool'

/-- Mask-opening accessor exposing `stackSlotTok` and `live_place_pts` on `L.countPlace w.ptr`
    from `arcShrRel` without touching `pack.Core` or requiring `[HiSync H_T]`. -/
theorem arc_shrRel_slot_and_count_acc [ArcLibGS GF] {Ms : CoPset}
    (H_T : HiTyRel T GF Eff pc) (L : ArcInnerLayout T)
    (arcSem : SemTyInterp T GF pc) (br : ArcPtrBridge pc arcSem)
    (γt : LLBCThreadId) (q : Qp) (x : H_T.HiTy) (w : ArcShrWit H_T.ShrWit) (u : LLBCVal)
    (hMaskShr : ↑arcShrInvN ⊆ Ms) (hMaskInv : ↑(arcHiInvN w.γ) ⊆ Ms \ ↑arcShrInvN) :
    arcShrRel H_T L arcSem br γt q x w u ⊢@{IProp GF}
      |={Ms, (Ms \ ↑arcShrInvN) \ ↑(arcHiInvN w.γ)}=> ∃ n : PosNat,
        stackSlotTok T w.id .Heap w.ptr.addr L.innerSize L.innerAlign ∗
        live_place_pts T pc.env (L.countPlace w.ptr) (.own 1) (.Int (Int.ofNat n.val))
          (.Int (IntType.usizeTy T)) ∗
        (stackSlotTok T w.id .Heap w.ptr.addr L.innerSize L.innerAlign ∗
          live_place_pts T pc.env (L.countPlace w.ptr) (.own 1) (.Int (Int.ofNat n.val))
            (.Int (IntType.usizeTy T))
          ={((Ms \ ↑arcShrInvN) \ ↑(arcHiInvN w.γ)), Ms}=∗
          arcShrRel H_T L arcSem br γt q x w u) := by
  unfold arcShrRel
  iintro ⟨%hp, #Hinv_full, #Hcinv, Hown_sh, Hshr⟩
  ihave #Hinv_c := Hinv_full
  iunfold arcHiInv at Hinv_c
  icases Hinv_c with ⟨%hmeta, #Hspine, #Hinv⟩
  imod (CancelableInvariant.acc hMaskShr) $$ Hcinv Hown_sh with ⟨>Hfrag, Hown_sh, Hclose_sh⟩
  imod (inv_acc hMaskInv) $$ Hinv with ⟨Hbody, Hclose_inv⟩
  unfold arcHiInvBody
  ihave Hor := BI.later_or.mp $$ Hbody
  icases Hor with (Hlive | Hzero)
  · imod (BI.later_exists_false.trans fupd_intro |>.trans fupd_except0) $$ Hlive with ⟨%n, Hlive1⟩
    imod (BI.later_exists_false.trans fupd_intro |>.trans fupd_except0) $$ Hlive1 with ⟨%q_live, Hlive2⟩
    imod (BI.later_exists_false.trans fupd_intro |>.trans fupd_except0) $$ Hlive2 with ⟨%q_vault, Hlive3⟩
    unfold arcHiInvLiveCore
    icases Hlive3 with ⟨>%hq_sum, >Hauth, >Hcnt, >Hslot, >Hmeta, >Hpad, Hcore⟩
    imodintro; iexists n
    isplitl [Hslot]; · iexact Hslot
    isplitl [Hcnt]; · iexact Hcnt
    iintro ⟨Hslot', Hcnt'⟩
    imod Hclose_inv $$ [Hauth Hcnt' Hslot' Hmeta Hpad Hcore] with _
    · have hback :
          iprop(have pack := mkArcVaultPack H_T (L.dataPlace w.ptr) x w.w_in w.u_in;
            iprop(⌜q_live + q_vault = 1 ∧ (IntType.usizeTy T).canRepresent (Int.ofNat n.val) = true⌝ ∗
              arcHiAuthPos (GF := GF) w.γ n q_live ∗
              live_place_pts T pc.env (L.countPlace w.ptr) (.own 1) (.Int (Int.ofNat n.val)) (.Int (IntType.usizeTy T)) ∗
              stackSlotTok T w.id .Heap w.ptr.addr L.innerSize L.innerAlign ∗
              place_meta T (L.innerPlace w.ptr) L.innerTy w.id Size.ZERO ∗
              ([∗list] g ∈ tuplePaddingGaps T L.headLay L.sizedFields,
                ∃ pad_bs : List _root_.MiniRust.Iris.ByteVal, ⌜pad_bs.length = g.2.bytesNat⌝ ∗
                  live_slice_pts (T := T) w.id g.1 (.own 1) pad_bs) ∗
              pack.Core w.γt_orig q_vault)) ⊢@{IProp GF}
          ((∃ n q_live q_vault,
              have pack := mkArcVaultPack H_T (L.dataPlace w.ptr) x w.w_in w.u_in;
              iprop(⌜q_live + q_vault = 1 ∧ (IntType.usizeTy T).canRepresent (Int.ofNat n.val) = true⌝ ∗
                arcHiAuthPos (GF := GF) w.γ n q_live ∗
                live_place_pts T pc.env (L.countPlace w.ptr) (.own 1) (.Int (Int.ofNat n.val)) (.Int (IntType.usizeTy T)) ∗
                stackSlotTok T w.id .Heap w.ptr.addr L.innerSize L.innerAlign ∗
                place_meta T (L.innerPlace w.ptr) L.innerTy w.id Size.ZERO ∗
                ([∗list] g ∈ tuplePaddingGaps T L.headLay L.sizedFields,
                  ∃ pad_bs : List _root_.MiniRust.Iris.ByteVal, ⌜pad_bs.length = g.2.bytesNat⌝ ∗
                    live_slice_pts (T := T) w.id g.1 (.own 1) pad_bs) ∗
                pack.Core w.γt_orig q_vault)) ∨ arcHiAuthZero (GF := GF) w.γ) := by
        iintro H; ileft; iexists n, q_live, q_vault; iexact H
      iapply (BI.later_mono hback)
      iapply BI.later_sep.mpr; isplitr; · (iapply BI.later_intro; ipureintro; exact hq_sum)
      iapply BI.later_sep.mpr; isplitl [Hauth]; · iapply BI.later_intro; iexact Hauth
      iapply BI.later_sep.mpr; isplitl [Hcnt']; · iapply BI.later_intro; iexact Hcnt'
      iapply BI.later_sep.mpr; isplitl [Hslot']; · iapply BI.later_intro; iexact Hslot'
      iapply BI.later_sep.mpr; isplitl [Hmeta]; · iapply BI.later_intro; iexact Hmeta
      iapply BI.later_sep.mpr; isplitl [Hpad]; · iapply BI.later_intro; iexact Hpad
      iexact Hcore
    imod Hclose_sh $$ [Hfrag] with _
    · inext; iexact Hfrag
    imodintro
    isplitr; · ipureintro; exact hp
    isplitr; · iexact Hinv_full
    iframe Hcinv Hown_sh Hshr
  · imod Hzero with Hzero; iexfalso; iapply arcHiAuthZero_frag_false $$ Hzero Hfrag

private theorem arc_hiInvN_sub_top_diff (γ : GName) :
    (↑(arcHiInvN γ) : CoPset) ⊆ ⊤ \ ↑arcShrInvN :=
  fun x hx => LawfulSet.mem_diff.mpr
    ⟨CoPset.subseteq_top x hx, fun hshr => (arcHiInvN_disj_arcShrInvN γ) x ⟨hx, hshr⟩⟩

/-- Extract persistent `live_place_inbounds T (L.innerPlace w.ptr) L.innerSize` from `arcShrRel`
    (does NOT require `[HiSync H_T]`). -/
theorem arc_shrRel_extract_inner_inbounds [ArcLibGS GF]
    (H_T : HiTyRel T GF Eff pc) (L : ArcInnerLayout T)
    (arcSem : SemTyInterp T GF pc) (br : ArcPtrBridge pc arcSem)
    (γt : LLBCThreadId) (q : Qp) (x : H_T.HiTy) (w : ArcShrWit H_T.ShrWit) (u : LLBCVal) :
    arcShrRel H_T L arcSem br γt q x w u ⊢@{IProp GF}
      |={⊤}=> arcShrRel H_T L arcSem br γt q x w u ∗
        live_place_inbounds T (L.innerPlace w.ptr) L.innerSize := by
  iintro Hshr
  icases arc_shrRel_extract_meta H_T L arcSem br γt q x w u $$ Hshr with ⟨%⟨_, _, hprov, _, _⟩, Hshr⟩
  imod (arc_shrRel_slot_and_count_acc (Ms := ⊤) H_T L arcSem br γt q x w u
      (CoPset.subseteq_trans arcShrInvN_sub_syncN CoPset.subseteq_top)
      (arc_hiInvN_sub_top_diff w.γ)) $$ Hshr with ⟨%n, Hslot, Hcnt, Hclose⟩
  ihave Hst := stackSlotTok_to_live_place_inbounds (T := T) (GF := GF) w.id .Heap w.ptr.addr L.innerSize L.innerAlign $$ Hslot
  icases Hst with ⟨Hslot, #Hinb⟩
  have hp_eq : ({ ptr := ({ addr := w.ptr.addr, provenance := some (w.id, ()) } : MrThinPtr).widen none, aligned := true } : MrPlace) =
      L.innerPlace w.ptr := by
    dsimp only [ArcInnerLayout.innerPlace]
    rcases hpw : w.ptr with ⟨_, _⟩
    rw [hpw] at hprov; dsimp only at hprov; rw [hprov]
  irevert Hinb; rw [hp_eq]; iintro #Hinb
  imod Hclose $$ [Hslot Hcnt] with Hshr'; · iframe Hslot Hcnt
  imodintro; iframe Hshr' Hinb

/-- Extract persistent `live_place_inbounds T (L.dataPlace w.ptr) dSz` from `arcShrRel`
    without touching `H_T.shrHiPlace` (does NOT require `[HiSync H_T]`). -/
theorem arc_shrRel_extract_data_inbounds [ArcLibGS GF]
    (H_T : HiTyRel T GF Eff pc) (L : ArcInnerLayout T)
    (arcSem : SemTyInterp T GF pc) (br : ArcPtrBridge pc arcSem)
    (γt : LLBCThreadId) (q : Qp) (x : H_T.HiTy) (w : ArcShrWit H_T.ShrWit) (u : LLBCVal)
    (dSz : Size) (hfit : L.dataOff.raw + dSz.raw ≤ L.innerSize.raw) :
    arcShrRel H_T L arcSem br γt q x w u ⊢@{IProp GF}
      |={⊤}=> arcShrRel H_T L arcSem br γt q x w u ∗
        live_place_inbounds T (L.dataPlace w.ptr) dSz := by
  iintro Hshr
  imod (arc_shrRel_extract_inner_inbounds H_T L arcSem br γt q x w u) $$ Hshr with ⟨Hshr', #Hinb_in⟩
  ihave #Hinb_data := live_place_inbounds_offset (T := T) (GF := GF)
    (L.innerPlace w.ptr) L.innerSize L.dataOff dSz hfit $$ Hinb_in
  dsimp only [ArcInnerLayout.dataPlace]
  imodintro; iframe Hshr' Hinb_data

omit [LLBCBaseGS GF] in
theorem arc_ptr_inbounds_alive_of_inbounds_transfer
    (p1 p2 : MrPlace) (sz1 sz2 : Size) (dq : DFrac)
    (hpos1 : 0 < sz1.bytes) (hid : p1.ptr.thin_pointer.provenance = p2.ptr.thin_pointer.provenance) :
    live_place_inbounds T p1 sz1 ∗ live_place_inbounds T p2 sz2 ∗
      ptr_inbounds_alive T p1.ptr.thin_pointer sz1.bytes dq ⊢@{IProp GF}
      ∃ dq' : DFrac,
        ptr_inbounds_alive T p2.ptr.thin_pointer sz2.bytes dq' ∗
        (ptr_inbounds_alive T p2.ptr.thin_pointer sz2.bytes dq' -∗
          ptr_inbounds_alive T p1.ptr.thin_pointer sz1.bytes dq) := by
  have hne1 : sz1.bytes ≠ 0 := Int.ne_of_gt hpos1
  have hnz1 : sz1.bytesNat ≠ 0 := by
    intro h; apply hne1; change (sz1.raw : Int) = 0; change sz1.raw = 0 at h; omega
  have hpi1_eq : ∀ d, (ptr_inbounds_alive (T := T) (GF := GF) p1.ptr.thin_pointer sz1.bytes d : IProp GF) =
      iprop(∃ id kind base_addr alloc_sz alloc_al, ⌜p1.ptr.thin_pointer.provenance = some (id, ()) ∧
        0 ≤ p1.ptr.thin_pointer.addr - base_addr ∧ (p1.ptr.thin_pointer.addr - base_addr) + (sz1.bytes.natAbs : Int) ≤ alloc_sz.bytes⌝ ∗
        alloc_info (T := T) id kind base_addr alloc_sz alloc_al ∗ alloc_alive (T := T) id kind alloc_sz d) := by
    intro d; unfold ptr_inbounds_alive; simp only [hne1, hpos1, ↓reduceIte]
  have hinb1_eq : live_place_inbounds (T := T) (GF := GF) p1 sz1 =
      iprop(∃ id kind ba asz aal, ⌜p1.ptr.thin_pointer.provenance = some (id, ()) ∧
        0 ≤ p1.ptr.thin_pointer.addr - ba ∧ (p1.ptr.thin_pointer.addr - ba) + sz1.bytes ≤ asz.bytes⌝ ∗
        alloc_info (T := T) id kind ba asz aal) := by
    unfold live_place_inbounds; simp only [hnz1, ↓reduceIte]
  by_cases hz2 : sz2.bytes = 0
  · iintro ⟨_, _, Hpi1⟩; iexists DFrac.discard
    isplitr; · unfold ptr_inbounds_alive; simp only [hz2, ↓reduceIte]; itrivial
    · iintro _; iexact Hpi1
  · have hpos2 : 0 < sz2.bytes := Int.lt_iff_le_and_ne.mpr ⟨by simp [Size.bytes], Ne.symm hz2⟩
    have hnz2 : sz2.bytesNat ≠ 0 := by
      intro h; apply hz2; change (sz2.raw : Int) = 0; change sz2.raw = 0 at h; omega
    have hpi2_eq : ∀ d, (ptr_inbounds_alive (T := T) (GF := GF) p2.ptr.thin_pointer sz2.bytes d : IProp GF) =
        iprop(∃ id kind base_addr alloc_sz alloc_al, ⌜p2.ptr.thin_pointer.provenance = some (id, ()) ∧
          0 ≤ p2.ptr.thin_pointer.addr - base_addr ∧ (p2.ptr.thin_pointer.addr - base_addr) + (sz2.bytes.natAbs : Int) ≤ alloc_sz.bytes⌝ ∗
          alloc_info (T := T) id kind base_addr alloc_sz alloc_al ∗ alloc_alive (T := T) id kind alloc_sz d) := by
      intro d; unfold ptr_inbounds_alive; simp only [hz2, hpos2, ↓reduceIte]
    have hinb2_eq : live_place_inbounds (T := T) (GF := GF) p2 sz2 =
        iprop(∃ id kind ba asz aal, ⌜p2.ptr.thin_pointer.provenance = some (id, ()) ∧
          0 ≤ p2.ptr.thin_pointer.addr - ba ∧ (p2.ptr.thin_pointer.addr - ba) + sz2.bytes ≤ asz.bytes⌝ ∗
          alloc_info (T := T) id kind ba asz aal) := by
      unfold live_place_inbounds; simp only [hnz2, ↓reduceIte]
    iintro ⟨#Hinb1, #Hinb2, Hpi1⟩
    ihave Hinb1' := (show live_place_inbounds (T := T) (GF := GF) p1 sz1 ⊢
        iprop(∃ id kind ba asz aal, ⌜p1.ptr.thin_pointer.provenance = some (id, ()) ∧
          0 ≤ p1.ptr.thin_pointer.addr - ba ∧ (p1.ptr.thin_pointer.addr - ba) + sz1.bytes ≤ asz.bytes⌝ ∗
          alloc_info (T := T) id kind ba asz aal) from by rw [hinb1_eq]) $$ Hinb1
    icases Hinb1' with ⟨%id1, %k1, %ba1, %asz1, %aal1, %⟨hprov1, hge1, hle1⟩, #Hi1⟩
    ihave Hinb2' := (show live_place_inbounds (T := T) (GF := GF) p2 sz2 ⊢
        iprop(∃ id kind ba asz aal, ⌜p2.ptr.thin_pointer.provenance = some (id, ()) ∧
          0 ≤ p2.ptr.thin_pointer.addr - ba ∧ (p2.ptr.thin_pointer.addr - ba) + sz2.bytes ≤ asz.bytes⌝ ∗
          alloc_info (T := T) id kind ba asz aal) from by rw [hinb2_eq]) $$ Hinb2
    icases Hinb2' with ⟨%id2, %k2, %ba2, %asz2, %aal2, %⟨hprov2, hge2, hle2⟩, #Hi2⟩
    have hid_eq : id1 = id2 := by
      have h := (hprov1.symm.trans hid).trans hprov2
      exact (Prod.mk.inj (Option.some.inj h)).1
    subst id2
    ihave %heq12 := alloc_info_agree (T := T) id1 k1 k2 ba1 ba2 asz1 asz2 aal1 aal2 $$ Hi1 Hi2
    obtain ⟨rfl, rfl, rfl, rfl⟩ := heq12
    rw [hpi1_eq dq]
    icases Hpi1 with ⟨%id', %k', %ba', %asz', %aal', %⟨hprov', _⟩, #Hi', Hal⟩
    have hid' : id1 = id' := by
      have h := hprov1.symm.trans hprov'
      exact (Prod.mk.inj (Option.some.inj h)).1
    subst id'
    ihave %heq' := alloc_info_agree (T := T) id1 k1 k' ba1 ba' asz1 asz' aal1 aal' $$ Hi1 Hi'
    obtain ⟨rfl, rfl, rfl, rfl⟩ := heq'
    iexists dq
    isplitl [Hal]
    · rw [hpi2_eq dq]
      have hnat2 : (sz2.bytes.natAbs : Int) = sz2.bytes := by simp [Size.bytes]
      iexists id1, k1, ba1, asz1, aal1
      isplitr; · ipureintro; exact ⟨hprov2, hge2, hnat2 ▸ hle2⟩
      iframe Hi2 Hal
    · iintro Hpi2; irevert Hpi2; rw [hpi2_eq dq]; iintro Hpi2
      icases Hpi2 with ⟨%id'', %k'', %ba'', %asz'', %aal'', %⟨hprov'', _⟩, #Hi'', Hal'⟩
      have hid'' : id1 = id'' := by
        have h := hprov2.symm.trans hprov''
        exact (Prod.mk.inj (Option.some.inj h)).1
      subst id''
      ihave %heq'' := alloc_info_agree (T := T) id1 k1 k'' ba1 ba'' asz1 asz'' aal1 aal'' $$ Hi1 Hi''
      obtain ⟨rfl, rfl, rfl, rfl⟩ := heq''
      have hnat1 : (sz1.bytes.natAbs : Int) = sz1.bytes := by simp [Size.bytes]
      iexists id1, k1, ba1, asz1, aal1
      isplitr; · ipureintro; exact ⟨hprov1, hge1, hnat1 ▸ hle1⟩
      iframe Hi1 Hal'

/-- Mask-opening `ptr_inbounds_alive` view-shift (`E = (⊤ \ ↑arcShrInvN) \ ↑(arcHiInvN w.γ)`)
    for `&(*w.ptr).count` (`L.countPtr w.ptr`), used by `Arc::clone`'s `AtomicUsize::as_ptr`. -/
theorem arc_shrRel_count_inbounds_vs [ArcLibGS GF]
    (H_T : HiTyRel T GF Eff pc) (L : ArcInnerLayout T)
    (arcSem : SemTyInterp T GF pc) (br : ArcPtrBridge pc arcSem)
    (γt : LLBCThreadId) (q : Qp) (x : H_T.HiTy) (w : ArcShrWit H_T.ShrWit) (u : LLBCVal)
    (uSz : Size) (uAl : Align)
    (hlay_u : (Ty.Int (IntType.usizeTy T)).layout? T = some (.Sized uSz uAl))
    (hfit : L.countOff.raw + uSz.raw ≤ L.innerSize.raw) :
    arcShrRel H_T L arcSem br γt q x w u ⊢@{IProp GF}
      |={⊤, (⊤ \ ↑arcShrInvN) \ ↑(arcHiInvN w.γ)}=> ∃ dq : DFrac,
        ptr_inbounds_alive T (L.countPtr w.ptr) uSz.bytes dq ∗
        (ptr_inbounds_alive T (L.countPtr w.ptr) uSz.bytes dq
          ={((⊤ \ ↑arcShrInvN) \ ↑(arcHiInvN w.γ)), ⊤}=∗
          arcShrRel H_T L arcSem br γt q x w u) := by
  iintro Hshr
  icases arc_shrRel_extract_meta H_T L arcSem br γt q x w u $$ Hshr with ⟨%⟨_, _, hprov, _, _⟩, Hshr⟩
  imod (arc_shrRel_slot_and_count_acc (Ms := ⊤) H_T L arcSem br γt q x w u
      (CoPset.subseteq_trans arcShrInvN_sub_syncN CoPset.subseteq_top)
      (arc_hiInvN_sub_top_diff w.γ)) $$ Hshr with ⟨%n, Hslot, Hcnt, Hclose⟩
  ihave Hst := stackSlotTok_to_live_place_inbounds (T := T) (GF := GF) w.id .Heap w.ptr.addr L.innerSize L.innerAlign $$ Hslot
  icases Hst with ⟨Hslot, #Hinb_in⟩
  have hp_eq : ({ ptr := ({ addr := w.ptr.addr, provenance := some (w.id, ()) } : MrThinPtr).widen none, aligned := true } : MrPlace) =
      L.innerPlace w.ptr := by
    dsimp only [ArcInnerLayout.innerPlace]
    rcases hpw : w.ptr with ⟨_, _⟩
    rw [hpw] at hprov; dsimp only at hprov; rw [hprov]
  irevert Hinb_in; rw [hp_eq]; iintro #Hinb_in
  ihave #Hinb_cnt := live_place_inbounds_offset (T := T) (GF := GF)
    (L.innerPlace w.ptr) L.innerSize L.countOff uSz hfit $$ Hinb_in
  icases ptr_inbounds_alive_of_live_place_pts_sized pc.env (L.countPlace w.ptr) (.own 1)
      (.Int (Int.ofNat n.val)) (.Int (IntType.usizeTy T)) uSz uAl hlay_u $$ [Hcnt] with ⟨%dq, Hpi, Hback⟩
  · dsimp only [ArcInnerLayout.countPlace]; iframe Hcnt Hinb_cnt
  have hcp : (L.countPlace w.ptr).ptr.thin_pointer = L.countPtr w.ptr := rfl
  irevert Hpi Hback; rw [hcp]; iintro Hpi Hback
  imodintro; iexists dq; isplitl [Hpi]; · iexact Hpi
  iintro Hpi'; ihave Hcnt' := Hback $$ Hpi'
  iapply Hclose; iframe Hslot Hcnt'

/-- Mask-opening `ptr_inbounds_alive` view-shift (`E = (⊤ \ ↑arcShrInvN) \ ↑(arcHiInvN w.γ)`)
    for `&(*w.ptr).data` (`L.dataPlace w.ptr`), used lock-free by `Arc::deref` without touching
    `H_T.shrHiPlace` or requiring `[HiSync H_T]`! -/
theorem arc_shrRel_data_inbounds_vs [ArcLibGS GF]
    (H_T : HiTyRel T GF Eff pc) (L : ArcInnerLayout T)
    (arcSem : SemTyInterp T GF pc) (br : ArcPtrBridge pc arcSem)
    (γt : LLBCThreadId) (q : Qp) (x : H_T.HiTy) (w : ArcShrWit H_T.ShrWit) (u : LLBCVal)
    (uSz dSz : Size) (uAl : Align)
    (hu_pos : 0 < uSz.bytes)
    (hlay_u : (Ty.Int (IntType.usizeTy T)).layout? T = some (.Sized uSz uAl))
    (hfit_cnt : L.countOff.raw + uSz.raw ≤ L.innerSize.raw)
    (hfit_data : L.dataOff.raw + dSz.raw ≤ L.innerSize.raw) :
    arcShrRel H_T L arcSem br γt q x w u ⊢@{IProp GF}
      |={⊤, (⊤ \ ↑arcShrInvN) \ ↑(arcHiInvN w.γ)}=> ∃ dq : DFrac,
        ptr_inbounds_alive T (L.dataPlace w.ptr).ptr.thin_pointer dSz.bytes dq ∗
        (ptr_inbounds_alive T (L.dataPlace w.ptr).ptr.thin_pointer dSz.bytes dq
          ={((⊤ \ ↑arcShrInvN) \ ↑(arcHiInvN w.γ)), ⊤}=∗
          arcShrRel H_T L arcSem br γt q x w u) := by
  iintro Hshr
  icases arc_shrRel_extract_meta H_T L arcSem br γt q x w u $$ Hshr with ⟨%⟨_, _, hprov, _, _⟩, Hshr⟩
  imod (arc_shrRel_slot_and_count_acc (Ms := ⊤) H_T L arcSem br γt q x w u
      (CoPset.subseteq_trans arcShrInvN_sub_syncN CoPset.subseteq_top)
      (arc_hiInvN_sub_top_diff w.γ)) $$ Hshr with ⟨%n, Hslot, Hcnt, Hclose⟩
  ihave Hst := stackSlotTok_to_live_place_inbounds (T := T) (GF := GF) w.id .Heap w.ptr.addr L.innerSize L.innerAlign $$ Hslot
  icases Hst with ⟨Hslot, #Hinb_in⟩
  have hp_eq : ({ ptr := ({ addr := w.ptr.addr, provenance := some (w.id, ()) } : MrThinPtr).widen none, aligned := true } : MrPlace) =
      L.innerPlace w.ptr := by
    dsimp only [ArcInnerLayout.innerPlace]
    rcases hpw : w.ptr with ⟨_, _⟩
    rw [hpw] at hprov; dsimp only at hprov; rw [hprov]
  irevert Hinb_in; rw [hp_eq]; iintro #Hinb_in
  ihave #Hinb_cnt := live_place_inbounds_offset (T := T) (GF := GF)
    (L.innerPlace w.ptr) L.innerSize L.countOff uSz hfit_cnt $$ Hinb_in
  ihave #Hinb_data := live_place_inbounds_offset (T := T) (GF := GF)
    (L.innerPlace w.ptr) L.innerSize L.dataOff dSz hfit_data $$ Hinb_in
  icases ptr_inbounds_alive_of_live_place_pts_sized pc.env (L.countPlace w.ptr) (.own 1)
      (.Int (Int.ofNat n.val)) (.Int (IntType.usizeTy T)) uSz uAl hlay_u $$ [Hcnt] with ⟨%dq, Hpi_cnt, Hback⟩
  · dsimp only [ArcInnerLayout.countPlace]; iframe Hcnt Hinb_cnt
  have hprov_eq : (placeOffset (L.innerPlace w.ptr) L.countOff).ptr.thin_pointer.provenance =
      (placeOffset (L.innerPlace w.ptr) L.dataOff).ptr.thin_pointer.provenance := rfl
  icases arc_ptr_inbounds_alive_of_inbounds_transfer
      (placeOffset (L.innerPlace w.ptr) L.countOff)
      (placeOffset (L.innerPlace w.ptr) L.dataOff) uSz dSz dq hu_pos hprov_eq $$ [Hpi_cnt] with ⟨%dq', Hpi_data, Htr_back⟩
  · irevert Hpi_cnt; dsimp only [ArcInnerLayout.countPlace]; iintro Hpi_cnt; iframe Hinb_cnt Hinb_data Hpi_cnt
  dsimp only [ArcInnerLayout.dataPlace]
  imodintro; iexists dq'; isplitl [Hpi_data]; · iexact Hpi_data
  iintro Hpi_data'
  ihave Hpi_cnt' := Htr_back $$ Hpi_data'
  irevert Hback; dsimp only [ArcInnerLayout.countPlace]; iintro Hback
  ihave Hcnt' := Hback $$ Hpi_cnt'
  iapply Hclose; iframe Hslot Hcnt'

end ArcLayer2Bridges

/-! ## Section 2 (Part B Layer 1): Pure-Erased `Arc<T> ↦ α` (`D6`, Option 2) `ITree` Models -/

section ArcITreeLayer1

/-- Canonical `isize::MAX` saturation guard bound matching `alloc::sync::MAX_REFCOUNT`
    on `Target.ptrSize T`. -/
@[reducible] def arcMaxRefcount (T : Type) [Target T] : Int :=
  (2 : Int) ^ ((Target.ptrSize T).raw * 8 - 1) - 1

/-- Valid `Box` / `ArcInner<T>` heap layout predicate (`arc_new_itree` guard matching `D6` &
    `validBoxLayout`): `0 < innerSize`, power-of-2 alignment `< 2^64`, and
    `innerSize ≤ isize::MAX - (innerAlign - 1)`. -/
def arcLayoutValid (T : Type) [Target T] (L : ArcInnerLayout T) : Bool :=
  decide (0 < L.innerSize.bytes ∧
    L.innerSize.bytesNat ≤ (2 ^ 63 - 1) - (L.innerAlign.bytesNat - 1)) &&
  (List.range 64).any (fun k => L.innerAlign.bytesNat == 2 ^ k)

theorem arcLayoutValid_pos {T : Type} [Target T] {L : ArcInnerLayout T}
    (h : arcLayoutValid T L = true) : 0 < L.innerSize.bytes := by
  unfold arcLayoutValid at h
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h
  exact h.1.1

/-- Layer-1 `ITree` model for `Arc::new(x)` (`D6`, Option 2 pure erasure):
    returns `pure x` on valid `ArcInner<T>` layout and emits `TermE.term .Abort` if invalid. -/
def arc_new_itree {Eff : _root_.ITree.Effect.{0}} {α : Type} {T : Type} [Target T]
    (L : ArcInnerLayout T) (x : α) : _root_.ITree.ITree (termE ⊕ₑ Eff) α :=
  if arcLayoutValid T L then pure x else MiniRust.Iris.TermE.term .Abort

/-- Layer-1 `ITree` model for `<Arc<T> as Clone>::clone(&a)` (`D6`, Option 2 pure erasure:
    zero `ArcE` effect overhead; `MAX_REFCOUNT` overflow aborts cleanly via `TermPost .Abort`). -/
@[reducible] def arc_clone_itree {Eff : _root_.ITree.Effect.{0}} {α : Type}
    (x : α) : _root_.ITree.ITree (termE ⊕ₑ Eff) α :=
  pure x

/-- Layer-1 `ITree` model for `<Arc<T> as Deref>::deref(&a)` (`D6`, Option 2 pure erasure). -/
@[reducible] def arc_deref_itree {Eff : _root_.ITree.Effect.{0}} {α : Type}
    (x : α) : _root_.ITree.ITree (termE ⊕ₑ Eff) α :=
  pure x

/-- Layer-1 `ITree` model for `Arc::drop` parameterized by `is_last : Bool`:
    runs `H_T.dropItree x` on last reference drop (`prev == 1`) and `pure ()` otherwise. -/
@[reducible] def arc_drop_itree {T : Type} [Target T] {GF : BundledGFunctors} {hlc : HasLC}
    [InvGS_gen hlc GF] [BasicMemGS T GF] [LLBCBaseGS GF]
    {Eff : _root_.ITree.Effect.{0}} {pc : ProgCtx T}
    (H_T : HiTyRel T GF Eff pc) (is_last : Bool) (x : H_T.HiTy) :
    _root_.ITree.ITree (termE ⊕ₑ Eff) Unit :=
  if is_last then H_T.dropItree x else pure ()

/-- Canonical Option-2 pure-erased `Arc<T>` `dropItree` (`(arcHiTyRelWithSem H_T L arcSem br).dropItree x`). -/
@[reducible] noncomputable def arc_hi_drop_itree {T : Type} [Target T] {GF : BundledGFunctors} {hlc : HasLC}
    [InvGS_gen hlc GF] [BasicMemGS T GF] [LLBCBaseGS GF] [ArcLibGS GF]
    {Eff : _root_.ITree.Effect.{0}} {pc : ProgCtx T}
    (H_T : HiTyRel T GF Eff pc) (L : ArcInnerLayout T)
    (arcSem : SemTyInterp T GF pc) (br : ArcPtrBridge pc arcSem)
    (x : H_T.HiTy) : _root_.ITree.ITree (termE ⊕ₑ Eff) Unit :=
  (arcHiTyRelWithSem H_T L arcSem br).dropItree x

theorem arc_hi_drop_itree_eq_pure {T : Type} [Target T] {GF : BundledGFunctors} {hlc : HasLC}
    [InvGS_gen hlc GF] [BasicMemGS T GF] [LLBCBaseGS GF] [ArcLibGS GF]
    {Eff : _root_.ITree.Effect.{0}} {pc : ProgCtx T}
    (H_T : HiTyRel T GF Eff pc) (L : ArcInnerLayout T)
    (arcSem : SemTyInterp T GF pc) (br : ArcPtrBridge pc arcSem)
    (x : H_T.HiTy) :
    arc_hi_drop_itree H_T L arcSem br x = pure () :=
  (arcHiTyRelWithSem_hiPureDrop H_T L arcSem br).dropItree_eq x

theorem arc_drop_itree_pureDrop {T : Type} [Target T] {GF : BundledGFunctors} {hlc : HasLC}
    [InvGS_gen hlc GF] [BasicMemGS T GF] [LLBCBaseGS GF]
    {Eff : _root_.ITree.Effect.{0}} {pc : ProgCtx T}
    (H_T : HiTyRel T GF Eff pc) [hd : HiPureDrop H_T] (is_last : Bool) (x : H_T.HiTy) :
    arc_drop_itree H_T is_last x = pure () := by
  cases is_last <;> simp [arc_drop_itree, hd.dropItree_eq x]

section ArcITreeWpLaws

variable {GF : BundledGFunctors} {hlc : HasLC} [InvGS_gen hlc GF]
  {Eff : _root_.ITree.Effect.{0}} {MSpecs : MagicSpecs GF Eff} {M : CoPset}
  {TermPost : TerminationInfo → IProp GF}

theorem wpWith_arc_new_itree_valid_eq {T : Type} [Target T] {α : Type}
    {L : ArcInnerLayout T} (x : α) (h : arcLayoutValid T L = true) (Φ : α → IProp GF) :
    wpWith MSpecs M TermPost (arc_new_itree (Eff := Eff) L x) Φ = iprop(|={M}=> Φ x) := by
  unfold arc_new_itree; rw [h, ite_eq_left rfl, wpWith_pure]

theorem wpWith_arc_new_itree_valid {T : Type} [Target T] {α : Type}
    {L : ArcInnerLayout T} (x : α) (h : arcLayoutValid T L = true) (Φ : α → IProp GF) :
    Φ x ⊢@{IProp GF} wpWith MSpecs M TermPost (arc_new_itree (Eff := Eff) L x) Φ := by
  rw [wpWith_arc_new_itree_valid_eq x h]; exact fupd_intro

theorem wpWith_arc_new_itree_abort_eq {T : Type} [Target T] {α : Type}
    {L : ArcInnerLayout T} (x : α) (h : arcLayoutValid T L = false) (Φ : α → IProp GF) :
    wpWith MSpecs M TermPost (arc_new_itree (Eff := Eff) L x) Φ = iprop(|={M}=> TermPost .Abort) := by
  unfold arc_new_itree; rw [h, ite_eq_right Bool.false_ne_true, wpWith_term_eq]

theorem wpWith_arc_new_itree_abort {T : Type} [Target T] {α : Type}
    {L : ArcInnerLayout T} (x : α) (h : arcLayoutValid T L = false) (Φ : α → IProp GF) :
    TermPost .Abort ⊢@{IProp GF} wpWith MSpecs M TermPost (arc_new_itree (Eff := Eff) L x) Φ := by
  rw [wpWith_arc_new_itree_abort_eq x h]; exact fupd_intro

theorem wpWith_arc_new_itree_branch {T : Type} [Target T] {α : Type}
    (L : ArcInnerLayout T) (x : α) (Φ : α → IProp GF) :
    iprop((⌜arcLayoutValid T L = true⌝ -∗ Φ x) ∧ TermPost .Abort) ⊢@{IProp GF}
      wpWith MSpecs M TermPost (arc_new_itree (Eff := Eff) L x) Φ := by
  cases h : arcLayoutValid T L
  · exact and_elim_r.trans (wpWith_arc_new_itree_abort x h Φ)
  · refine and_elim_l.trans (.trans ?_ (wpWith_arc_new_itree_valid x h Φ))
    iintro H; iapply H; ipureintro; rfl

theorem wpWith_arc_clone_itree {α : Type} (x : α) (Φ : α → IProp GF) :
    Φ x ⊢@{IProp GF} wpWith MSpecs M TermPost (arc_clone_itree (Eff := Eff) x) Φ := by
  rw [arc_clone_itree, wpWith_pure]; exact fupd_intro

/-- `allowAbort` (`TermPost .Abort = True`) compatibility for `arc_clone_itree`:
    framing `TermPost .Abort` alongside `wpWith ... (arc_clone_itree x) Φ` matches the
    `MAX_REFCOUNT` abort guard in `<Arc<T> as Clone>::clone`. -/
theorem wpWith_arc_clone_itree_allowAbort {α : Type} (x : α) (Φ : α → IProp GF)
    (hallow : TermPost .Abort = iprop(⌜True⌝)) :
    wpWith MSpecs M TermPost (arc_clone_itree (Eff := Eff) x) Φ ⊢@{IProp GF}
      wpWith MSpecs M TermPost (arc_clone_itree (Eff := Eff) x) Φ ∗ TermPost .Abort := by
  iintro Hwp; isplitl [Hwp]; · iexact Hwp
  rw [hallow]; ipureintro; trivial

theorem wpWith_arc_deref_itree {α : Type} (x : α) (Φ : α → IProp GF) :
    Φ x ⊢@{IProp GF} wpWith MSpecs M TermPost (arc_deref_itree (Eff := Eff) x) Φ := by
  rw [arc_deref_itree, wpWith_pure]; exact fupd_intro

theorem wpWith_arc_drop_itree_last {T : Type} [Target T] [BasicMemGS T GF] [LLBCBaseGS GF]
    {pc : ProgCtx T} (H_T : HiTyRel T GF Eff pc) (x : H_T.HiTy) (Φ : Unit → IProp GF) :
    wpWith MSpecs M TermPost (H_T.dropItree x) Φ ⊢@{IProp GF}
      wpWith MSpecs M TermPost (arc_drop_itree H_T true x) Φ :=
  .rfl

theorem wpWith_arc_drop_itree_shared {T : Type} [Target T] [BasicMemGS T GF] [LLBCBaseGS GF]
    {pc : ProgCtx T} (H_T : HiTyRel T GF Eff pc) (x : H_T.HiTy) (Φ : Unit → IProp GF) :
    Φ () ⊢@{IProp GF} wpWith MSpecs M TermPost (arc_drop_itree H_T false x) Φ := by
  dsimp only [arc_drop_itree]; rw [ite_eq_right Bool.false_ne_true, wpWith_pure]; exact fupd_intro

theorem wpWith_arc_drop_itree_pureDrop {T : Type} [Target T] [BasicMemGS T GF] [LLBCBaseGS GF]
    {pc : ProgCtx T} (H_T : HiTyRel T GF Eff pc) [HiPureDrop H_T] (is_last : Bool)
    (x : H_T.HiTy) (Φ : Unit → IProp GF) :
    Φ () ⊢@{IProp GF} wpWith MSpecs M TermPost (arc_drop_itree H_T is_last x) Φ := by
  rw [arc_drop_itree_pureDrop H_T is_last x, wpWith_pure]; exact fupd_intro

theorem wpWith_arc_hi_drop_itree [ArcLibGS GF] {T : Type} [Target T] [BasicMemGS T GF] [LLBCBaseGS GF]
    {pc : ProgCtx T} (H_T : HiTyRel T GF Eff pc) (L : ArcInnerLayout T)
    (arcSem : SemTyInterp T GF pc) (br : ArcPtrBridge pc arcSem)
    (x : H_T.HiTy) (Φ : Unit → IProp GF) :
    Φ () ⊢@{IProp GF} wpWith MSpecs M TermPost (arc_hi_drop_itree H_T L arcSem br x) Φ := by
  rw [arc_hi_drop_itree_eq_pure, wpWith_pure]; exact fupd_intro

end ArcITreeWpLaws

end ArcITreeLayer1

/-! ## Section 3 (Part B Layer 2): `Arc<T>` `NaPool`-Absorbing `LFnSpec`s & `lfn_wp` Proofs -/

section ArcOpsLayer2WP

variable {T : Type} [Target T] {hlc : HasLC} {GF : BundledGFunctors}
  [InvGS_gen hlc GF] [BasicMemGS T GF]

section ArcCfgStepHelpers

theorem arc_tuple1_zero_pts_iff (env : GlobalEnv (BasicMem T))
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

theorem specMap_remove_perm_of_sorted {K V : Type} [Ord K] [Std.OrientedOrd K] [Std.TransOrd K] [Std.LawfulEqOrd K]
    (m : SpecMap K V) (k : K) (v : V) (hs : specMapSorted m) (hget : m.get k = some v) :
    (m.remove k).1 = some v ∧ specMapSorted (m.remove k).2 ∧ List.Perm m.entries ((k, v) :: (m.remove k).2.entries) := by
  obtain ⟨m', hrem, hs', _, _⟩ := specMap_remove_of_sorted_get_some m k v hs hget
  exact ⟨by rw [hrem], by rw [show (m.remove k).2 = m' by rw [hrem]]; exact hs', specMap_perm_remove_of_sorted_get_some m k v hs hget⟩

section CfgStepLems

variable [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF]

private theorem arc_evalArgsWP_inPlace_local_ptr (env : GlobalEnv (BasicMem T))
    (TermPost : TerminationInfo → IProp GF) (tid : ThreadId)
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
  ihave Hpl := iwp_evalPlace_local (threadWP env TermPost) NoErrPost tid (Ms := ⊤) { stack := callers ++ [fr], state := .Enabled, unwind_payloads := up } env loc fr ty ptr (Thread.curFrame_append_singleton ..) hfty hget $$ []; { itrivial }
  iapply wpi_wand $$ Hpl; iintro %res %hres; rcases res with ⟨⟨p', ty'⟩, th1⟩; rcases Prod.mk.inj hres.symm with ⟨hpt, rfl⟩; rcases Prod.mk.inj hpt with ⟨rfl, rfl⟩
  iexists v, D; isplitr; { ipureintro; exact ⟨hwf, hd⟩ }; isplitl [Hpts]; { iexact Hpts }; isplitl [HD]; { iexact HD }; iintro ⟨Hun, Hv, HD'⟩; iapply Hcont $$ Hun Hv HD'

private theorem arc_evalArgsWP_inPlace_local_noSafe (env : GlobalEnv (BasicMem T))
    (TermPost : TerminationInfo → IProp GF) (tid : ThreadId)
    (loc : LocalName) (rest : SpecList ArgumentExpr) (callers : SpecList (StackFrame (BasicMem T)))
    (fr : StackFrame (BasicMem T)) (up : SpecList (ThinPointer (BasicProvenance Unit)))
    (ty : Ty) (ptr : ThinPointer (BasicProvenance Unit)) (v : MrValue)
    (hfty : fr.func.locals.get loc = some ty) (hget : fr.locals.get loc = some ptr)
    (hwf : ty.Wf T env.prog) (hno : ty.hasNoSafePtrs = true)
    (Φ : SpecList (MrValue × Ty) × Thread (BasicMem T) → IProp GF) :
    live_place_pts T env { ptr := ptr.widen none, aligned := true } (.own 1) v ty ∗
      (live_place_pts_uninit T env { ptr := ptr.widen none, aligned := true } (.own 1) ty -∗ val_valid T env v ty -∗
        evalArgsWP (threadWP env TermPost) tid env rest { stack := callers ++ [fr], state := .Enabled, unwind_payloads := up } (fun (vs, th') => Φ ((v, ty) :: vs, th'))) ⊢@{IProp GF}
      evalArgsWP (threadWP env TermPost) tid env (.InPlace (.Local loc) :: rest) { stack := callers ++ [fr], state := .Enabled, unwind_payloads := up } Φ := by
  iintro ⟨Hpts, Hcont⟩
  icases live_place_pts_extract_val_valid env { ptr := ptr.widen none, aligned := true } (.own 1) v ty $$ Hpts with ⟨Hpts, #Hv⟩
  have hd_ns : val_valid T env v ty ⊢@{IProp GF}
      WPi (embedLangStep tid (env.checkValueDerefLang v ty).run) @> langH T (threadWP env TermPost) NoErrPost; ⊤ {{ fun () => val_valid T env v ty }} := by
    iintro #Hv'; ihave Hdf := iwp_checkValueDerefLang_of_noSafePtrs (threadWP env TermPost) NoErrPost tid (Ms := ⊤) env v ty hno $$ Hv'
    iapply wpi_wand $$ Hdf; iintro %_ _; iexact Hv'
  iapply (arc_evalArgsWP_inPlace_local_ptr env TermPost tid loc rest callers fr up ty ptr v (val_valid T env v ty) hfty hget hwf hd_ns Φ)
  isplitl [Hpts]; { iexact Hpts }; isplitr; { iexact Hv }
  iintro Hun _ _; iapply Hcont $$ Hun Hv

theorem arc_wp_return_ptr_live (hwide : Target.WidePtrWf T)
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

theorem arc_opt_validate_local_ptr (hwide : Target.WidePtrWf T)
    (env : GlobalEnv (BasicMem T)) (TermPost : TerminationInfo → IProp GF)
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

private theorem arc_opt_validate_goto_ptr (hwide : Target.WidePtrWf T)
    (env : GlobalEnv (BasicMem T)) (TermPost : TerminationInfo → IProp GF)
    (tid : ThreadId) (exits : BbName → Thread (BasicMem T) → IProp GF) (callers : SpecList (StackFrame (BasicMem T))) (fr : StackFrame (BasicMem T))
    (up : SpecList (ThinPointer (BasicProvenance Unit))) (stmts : List Statement) (b_cur b_next : BbName)
    (loc : LocalName) (ty : Ty) (p : ThinPointer (BasicProvenance Unit)) (v : MrValue) (D : IProp GF)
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

theorem arc_step_call1_ptr (hwide : Target.WidePtrWf T)
    (env : GlobalEnv (BasicMem T)) (TermPost : TerminationInfo → IProp GF) (tid : ThreadId)
    (exits : BbName → Thread (BasicMem T) → IProp GF) (callers : SpecList (StackFrame (BasicMem T)))
    (fr : StackFrame (BasicMem T)) (up : SpecList (ThinPointer (BasicProvenance Unit))) (blk : BasicBlock)
    (calleeName : FnName) (conv : CallingConvention) (a0Loc retLoc : LocalName) (nb : BbName) (ub : Option BbName)
    (callee : Function) (calleePtr : ThinPointer (BasicProvenance Unit)) (c_a0 : LocalName)
    (a0Ptr retPtr : ThinPointer (BasicProvenance Unit)) (a0Ty calA0Ty retTy : Ty) (a0Val : MrValue)
    (D P_pre D_out : IProp GF) (Pre : SpecList (MrValue × Ty) → IProp GF) (Post : MrValue → IProp GF)
    (hblk : fr.func.blocks.get fr.next_block = some blk) (hlen : (fr.next_stmt == blk.statements.len) = true)
    (hterm : blk.terminator = .Call (.Constant (.FnPointer calleeName) (.Ptr .FnPtr)) conv [.InPlace (.Local a0Loc)] (.Local retLoc) (some nb) ub)
    (hfa0 : fr.func.locals.get a0Loc = some a0Ty) (hga0 : fr.locals.get a0Loc = some a0Ptr) (hwf_a0 : a0Ty.Wf T env.prog)
    (hd : D ⊢ WPi (embedLangStep tid (env.checkValueDerefLang a0Val a0Ty).run) @> langH T (threadWP env TermPost) NoErrPost; ⊤ {{ fun () => D }})
    (hfret : fr.func.locals.get retLoc = some retTy) (hgret : fr.locals.get retLoc = some retPtr)
    (hCalPtr : env.fn_ptrs.get calleeName = some calleePtr) (hCalFrom : (env.fnFromPtr (.Ptr (calleePtr.widen none))).run = .ret (.ok callee))
    (hCalWf : Function.Wf T callee env.prog) (hCalLoc : callee.localsValidSize T = true) (hCalConv : conv = callee.calling_convention)
    (hCalRet : callee.locals.get callee.ret = some retTy) (hCalArgs : callee.args = [c_a0])
    (hCalA0 : callee.locals.get c_a0 = some calA0Ty) (hCompatRet : checkAbiCompatibility retTy retTy = .ret true)
    (hCompatArg : checkAbiCompatibility a0Ty calA0Ty = .ret true)
    (hPack : P_pre ∗ D ⊢ Pre [(a0Val, a0Ty)] ∗ D_out) :
    ▷ (live_place_pts_uninit T env { ptr := retPtr.widen none, aligned := true } (.own 1) retTy ∗
        live_place_pts T env { ptr := a0Ptr.widen none, aligned := true } (.own 1) a0Val a0Ty ∗ D ∗ P_pre ∗
        live_fn_spec env TermPost callee Pre Post ∗
        (∀ rv, D_out -∗ Post rv -∗ live_place_pts T env { ptr := retPtr.widen none, aligned := true } (.own 1) rv retTy -∗
          live_place_pts_uninit T env { ptr := a0Ptr.widen none, aligned := true } (.own 1) a0Ty -∗
          cfg_region_wp env TermPost tid exits { stack := callers ++ [fr.jumpToBlock nb], state := .Enabled, unwind_payloads := up })) ⊢
      cfg_region_wp env TermPost tid exits { stack := callers ++ [fr], state := .Enabled, unwind_payloads := up } := by
  iintro ⟨Hret, Ha0, HD, HP, Hfn, Hk⟩
  iapply (live_wp_call_frame hwide env TermPost tid exits callers fr up blk calleeName (.Ptr .FnPtr) conv
    [.InPlace (.Local a0Loc)] retLoc nb ub callee calleePtr retPtr retTy retTy Pre Post
    hblk hlen hterm hfret hgret hCalPtr hCalFrom hCalWf hCalLoc hCalConv hCalRet rfl hCompatRet
    iprop(live_place_pts T env { ptr := a0Ptr.widen none, aligned := true } (.own 1) a0Val a0Ty ∗ D ∗ P_pre)
    (iprop(live_place_pts_uninit T env { ptr := a0Ptr.widen none, aligned := true } (.own 1) a0Ty ∗ D_out)) [(a0Val, a0Ty)] ?_ (by simp [hCalArgs]) ?_)
  · iintro ⟨Ha0, HD, HP⟩
    iapply (arc_evalArgsWP_inPlace_local_ptr env TermPost tid a0Loc [] callers fr up a0Ty a0Ptr a0Val D hfa0 hga0 hwf_a0 hd)
    isplitl [Ha0]; { iexact Ha0 }; isplitl [HD]; { iexact HD }; iintro Hu #Hv HD'
    iapply evalArgsWP_nil; isplitr; { ipureintro; exact ⟨rfl, rfl⟩ }; isplitr; { dsimp only [listSep]; isplitr; { iexact Hv }; itrivial }
    icases hPack $$ [HP HD'] with ⟨Hpre, HD_out⟩; { iframe HP HD' }
    isplitl [Hpre]; { iexact Hpre }; iframe Hu HD_out
  · intro loc cval cty hc; rw [hCalArgs] at hc; simp only [List.zip_cons_cons, List.zip_nil_left, List.mem_singleton, Prod.mk.injEq] at hc
    rcases hc with ⟨rfl, rfl, rfl⟩; exact ⟨calA0Ty, hCalA0, hCompatArg, hwf_a0⟩
  · inext; isplitl [Hret]; { iexact Hret }; isplitl [Ha0 HD HP]; { iframe Ha0 HD HP }; isplitl [Hfn]; { iexact Hfn }
    iintro %rv ⟨Hu, HD_out⟩ Hpost Hpret; iapply Hk $$ HD_out Hpost Hpret Hu

private theorem arc_step_assign_tuple1_uninit (hwide : Target.WidePtrWf T)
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

private theorem arc_step_assign_tuple2_uninit (hwide : Target.WidePtrWf T)
    (env : GlobalEnv (BasicMem T)) (TermPost : TerminationInfo → IProp GF) (tid : ThreadId)
    (exits : BbName → Thread (BasicMem T) → IProp GF) (callers : SpecList (StackFrame (BasicMem T)))
    (fr : StackFrame (BasicMem T)) (up : SpecList (ThinPointer (BasicProvenance Unit))) (blk : BasicBlock)
    (dst s1 s2 : LocalName) (ty1 ty2 tupTy : Ty) (fs : SpecList (Offset × Ty)) (headLay : TupleHeadLayout)
    (dst_ptr p1 p2 : ThinPointer (BasicProvenance Unit)) (v1 v2 : MrValue) (D1 D2 : IProp GF)
    (hfs : tupTy = .Tuple fs headLay none)
    (hblk : fr.func.blocks.get fr.next_block = some blk) (hne : (fr.next_stmt == blk.statements.len) = false)
    (hstmt : blk.statements.indexAtM fr.next_stmt = .ret (.Assign (.Local dst) (.Tuple [.Load (.Local s1), .Load (.Local s2)] tupTy)))
    (hfdst : fr.func.locals.get dst = some tupTy) (hdst : fr.locals.get dst = some dst_ptr)
    (hfs1 : fr.func.locals.get s1 = some ty1) (hs1 : fr.locals.get s1 = some p1)
    (hfs2 : fr.func.locals.get s2 = some ty2) (hs2 : fr.locals.get s2 = some p2)
    (hwf_dst : tupTy.Wf T env.prog) (hwf1 : ty1.Wf T env.prog) (hwf2 : ty2.Wf T env.prog)
    (hd1 : D1 ⊢ WPi (embedLangStep tid (env.checkValueDerefLang v1 ty1).run) @> langH T (threadWP env TermPost) NoErrPost; ⊤ {{ fun () => D1 }})
    (hd2 : D2 ⊢ WPi (embedLangStep tid (env.checkValueDerefLang v2 ty2).run) @> langH T (threadWP env TermPost) NoErrPost; ⊤ {{ fun () => D2 }})
    (hval_tup : val_valid T env v1 ty1 ∗ val_valid T env v2 ty2 ⊢@{IProp GF} val_valid T env (.Tuple [v1, v2]) tupTy) :
    ▷ (live_place_pts_uninit T env { ptr := dst_ptr.widen none, aligned := true } (.own 1) tupTy ∗
      live_place_pts T env { ptr := p1.widen none, aligned := true } (.own 1) v1 ty1 ∗
      live_place_pts T env { ptr := p2.widen none, aligned := true } (.own 1) v2 ty2 ∗ D1 ∗ D2 ∗
      (live_place_pts T env { ptr := dst_ptr.widen none, aligned := true } (.own 1) (.Tuple [v1, v2]) tupTy -∗
        live_place_pts T env { ptr := p1.widen none, aligned := true } (.own 1) v1 ty1 -∗
        live_place_pts T env { ptr := p2.widen none, aligned := true } (.own 1) v2 ty2 -∗ D1 -∗ D2 -∗
        cfg_region_wp env TermPost tid exits { stack := callers ++ [{ fr with next_stmt := fr.next_stmt + 1 }], state := .Enabled, unwind_payloads := up })) ⊢
      cfg_region_wp env TermPost tid exits { stack := callers ++ [fr], state := .Enabled, unwind_payloads := up } := by
  subst hfs; refine live_wp_assign_place_uninit env TermPost tid exits callers fr up blk (.Local dst) (.Tuple [.Load (.Local s1), .Load (.Local s2)] (.Tuple fs headLay none)) _ hblk hne hstmt ?_
  iintro ⟨Hdst, Hp1, Hp2, HD1, HD2, Hk⟩
  ihave Hpl := iwp_evalPlace_local (threadWP env TermPost) NoErrPost tid (Ms := ⊤) { stack := callers ++ [fr], state := .Enabled, unwind_payloads := up } env dst fr (.Tuple fs headLay none) dst_ptr (Thread.curFrame_append_singleton ..) hfdst hdst $$ []; { itrivial }
  iapply wpi_wand $$ Hpl; iintro %res %hres; subst hres; dsimp only
  apply (iwp_evalValue_tuple (threadWP env TermPost) NoErrPost tid)
  apply (iwp_evalValueList_cons (threadWP env TermPost) NoErrPost tid)
  iintro ⟨⟨⟨⟨⟨Hdst, Hp1⟩, Hp2⟩, HD1⟩, HD2⟩, Hk⟩
  ihave Hld1 := iwp_evalValue_load_local_live (threadWP env TermPost) NoErrPost tid { stack := callers ++ [fr], state := .Enabled, unwind_payloads := up } env fr s1 ty1 p1 (.own 1) v1 D1 (Thread.curFrame_append_singleton ..) hfs1 hs1 hwf1 hd1 $$ [Hp1 HD1]; { iframe Hp1 HD1 }
  iapply wpi_wand $$ Hld1; iintro %res1 ⟨%hres1, Hp1', HD1'⟩; subst hres1; dsimp only
  istop; apply (iwp_evalValueList_cons (threadWP env TermPost) NoErrPost tid)
  iintro ⟨⟨⟨⟨⟨Hdst, Hp2⟩, HD2⟩, Hk⟩, Hp1'⟩, HD1'⟩
  ihave Hld2 := iwp_evalValue_load_local_live (threadWP env TermPost) NoErrPost tid { stack := callers ++ [fr], state := .Enabled, unwind_payloads := up } env fr s2 ty2 p2 (.own 1) v2 D2 (Thread.curFrame_append_singleton ..) hfs2 hs2 hwf2 hd2 $$ [Hp2 HD2]; { iframe Hp2 HD2 }
  iapply wpi_wand $$ Hld2; iintro %res2 ⟨%hres2, Hp2', HD2'⟩; subst hres2; dsimp only
  ihave Hnil := iwp_evalValueList_nil (threadWP env TermPost) NoErrPost tid (Ms := ⊤) { stack := callers ++ [fr], state := .Enabled, unwind_payloads := up } env $$ []; { itrivial }
  iapply wpi_wand $$ Hnil; iintro %res3 %hres3; rcases res3 with ⟨vs, th3⟩; rcases Prod.mk.inj hres3.symm with ⟨hvs, rfl⟩; subst hvs; dsimp only
  icases live_place_pts_extract_val_valid env { ptr := p1.widen none, aligned := true } (.own 1) v1 ty1 $$ Hp1' with ⟨Hp1', #Hv1⟩
  icases live_place_pts_extract_val_valid env { ptr := p2.widen none, aligned := true } (.own 1) v2 ty2 $$ Hp2' with ⟨Hp2', #Hv2⟩
  isplitr; { ipureintro; exact ⟨rfl, hwide, hwf_dst⟩ }; isplitl [Hdst]; { iexact Hdst }
  isplitr; { iapply hval_tup; iframe Hv1 Hv2 }
  iintro Hdst'; iexists callers, fr; isplitr; { ipureintro; exact ⟨rfl, rfl⟩ }; iapply Hk $$ Hdst' Hp1' Hp2' HD1' HD2'

private theorem arc_abort_evalArgs_nil (TermPost : TerminationInfo → IProp GF) (tid : ThreadId)
    (env : GlobalEnv (BasicMem T)) (th : Thread (BasicMem T)) :
    TermPost .Abort ⊢@{IProp GF}
      WPi (embedLangStep tid (ExceptT.run (SpecList.mapStateM [] th (fun arg th' => th'.evalValueLang env arg)))) @>
        langH T (threadWP env TermPost) NoErrPost; ⊤ {{ fun _ => TermPost .Abort }} := by
  iintro Ht
  rw [show (embedLangStep tid (ExceptT.run (SpecList.mapStateM [] th (fun arg th' => th'.evalValueLang env arg)))) = Pure.pure ([], th) from rfl]
  iapply wpi_pure; iexact Ht

end CfgStepLems

end ArcCfgStepHelpers

variable [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF] [LLBCBaseGS GF] [ArcLibGS GF]
  {Eff₀ : _root_.ITree.Effect.{0}} {pc : ProgCtx T}

/-! ### 3.1 `Arc::new` (`D6` Option 2 Pure-Erased `Arc<T> ↦ H_T.HiTy`) -/

/-- Direct `arcHiTyRelWithSem`-returning `LFnSpec` for `alloc::sync::Arc<T>::new(data) -> Arc<T>`. -/
noncomputable def arcNewSpec (H_T : HiTyRel T GF Eff₀ pc) (L : ArcInnerLayout T)
    (arcSem : SemTyInterp T GF pc) (br : ArcPtrBridge pc arcSem)
    (x : H_T.HiTy) (mv_in : MrValue) : LFnSpec GF :=
  arcUnsyncLFnSpec
    (fun γt args => iprop(⌜args = [(mv_in, H_T.semInterp.resolvedTy.ty)]⌝ ∗ H_T.hiOwnVal γt x mv_in))
    (fun γt rv => (arcHiTyRelWithSem H_T L arcSem br).hiOwnVal γt x rv)

/-- `wpWith`-coupled `LFnSpec` for `alloc::sync::Arc<T>::new(data) -> Arc<T>` over `arc_new_itree`. -/
noncomputable def arcNewWpSpec (H_T : HiTyRel T GF Eff₀ pc) (L : ArcInnerLayout T)
    (arcSem : SemTyInterp T GF pc) (br : ArcPtrBridge pc arcSem)
    {Eff : _root_.ITree.Effect.{0}} (MSpecs : MagicSpecs GF Eff)
    (TermPost : TerminationInfo → IProp GF) (Φ : H_T.HiTy → IProp GF)
    (x : H_T.HiTy) (mv_in : MrValue) : LFnSpec GF :=
  arcUnsyncLFnSpec
    (fun γt args => iprop(⌜args = [(mv_in, H_T.semInterp.resolvedTy.ty)]⌝ ∗
      H_T.hiOwnVal γt x mv_in ∗
      wpWith MSpecs ⊤ TermPost (arc_new_itree (Eff := Eff) L x) Φ))
    (fun γt rv => iprop((arcHiTyRelWithSem H_T L arcSem br).hiOwnVal γt x rv ∗ Φ x))

/-- Lift `arcNewSpec` to `arcNewWpSpec` when `arcLayoutValid T L = true` via `arc_lfn_wp_frame_fupd`. -/
theorem arcNew_wp_lfn_wp_of_spec (H_T : HiTyRel T GF Eff₀ pc) (L : ArcInnerLayout T)
    (arcSem : SemTyInterp T GF pc) (br : ArcPtrBridge pc arcSem)
    {Eff : _root_.ITree.Effect.{0}} (MSpecs : MagicSpecs GF Eff)
    (TermPost : TerminationInfo → IProp GF) (func : Function) (Φ : H_T.HiTy → IProp GF)
    (x : H_T.HiTy) (mv_in : MrValue) (hvalid : arcLayoutValid T L = true) :
    lfn_wp pc TermPost func (arcNewSpec H_T L arcSem br x mv_in) ⊢@{IProp GF}
      lfn_wp pc TermPost func (arcNewWpSpec H_T L arcSem br MSpecs TermPost Φ x mv_in) := by
  refine arc_lfn_wp_frame_fupd pc TermPost func (arcNewSpec H_T L arcSem br x mv_in)
    (arcNewWpSpec H_T L arcSem br MSpecs TermPost Φ x mv_in) (fun _ => Φ x) ?_ ?_
  · intro γt args; dsimp only [arcNewWpSpec, arcNewSpec, arcUnsyncLFnSpec]
    iintro ⟨⟨%ha, Hhi, Hwp⟩, Hpool⟩
    irevert Hwp; rw [wpWith_arc_new_itree_valid_eq x hvalid]; iintro >HΦ; imodintro
    isplitl [Hhi Hpool]; { isplitl [Hhi]; { isplitr; { ipureintro; exact ha }; iexact Hhi }; iexact Hpool }; iexact HΦ
  · intro γt rv; dsimp only [arcNewWpSpec, arcNewSpec, arcUnsyncLFnSpec]
    iintro ⟨⟨Hhi, Hpool⟩, HΦ⟩; imodintro; isplitl [Hhi HΦ]; { iframe Hhi HΦ }; iexact Hpool

/-- Abort-branch `lfn_wp` for `arcNewWpSpec` when `arcLayoutValid T L = false` and entry hits `.Intrinsic .Abort`. -/
theorem arcNew_abort_lfn_wp (hwide : Target.WidePtrWf T)
    (H_T : HiTyRel T GF Eff₀ pc) (L : ArcInnerLayout T)
    (arcSem : SemTyInterp T GF pc) (br : ArcPtrBridge pc arcSem)
    {Eff : _root_.ITree.Effect.{0}} (MSpecs : MagicSpecs GF Eff)
    (TermPost : TerminationInfo → IProp GF) (func : Function)
    (ret a0 : LocalName) (b0 : BbName) (retag : Bool) (nb : Option BbName)
    (Φ : H_T.HiTy → IProp GF) (x : H_T.HiTy) (mv_in : MrValue)
    (hinvalid : arcLayoutValid T L = false)
    (hargs : func.args = [a0]) (hret : func.ret = ret) (hstart : func.start = b0)
    (hfret : func.locals.get ret = some arcSem.resolvedTy.ty)
    (hfa0 : func.locals.get a0 = some H_T.semInterp.resolvedTy.ty)
    (hbb0 : func.blocks.get b0 = some ⟨(if retag then [.Validate (.Local a0) true] else []),
      .Intrinsic .Abort [] (.Local ret) nb, .Regular⟩) :
    ⊢@{IProp GF} lfn_wp pc TermPost func (arcNewWpSpec H_T L arcSem br MSpecs TermPost Φ x mv_in) := by
  unfold lfn_wp live_fn_wp; dsimp only [arcNewWpSpec, arcUnsyncLFnSpec]
  iintro %γt %F %tid %callers %caller_fr %nb_c %ub_c %caller_ret_ptr %st %up
    %callee_fr %ret_ptr %arg_ptrs %args %callee_ret_ty %hp ⟨⟨⟨%ha_eq, Hhi, Hwp⟩, _⟩, _⟩ Hret Hargs HdstU _
  subst ha_eq; irevert Hwp; rw [wpWith_arc_new_itree_abort_eq x hinvalid]; iintro Hwp
  iapply threadWP_fupd; imod Hwp with Hterm; imodintro
  rcases hp with ⟨rfl, hret_ty, rfl, hspa, hnb_start, hns0, hex, hperm, _, hlen2, hsorted⟩
  rw [hret, hfret] at hret_ty; cases hret_ty
  rcases arg_ptrs with _ | ⟨p0, _ | _⟩
  · simp at hlen2
  · rw [show callers ++ [caller_fr, callee_fr] = (callers ++ [caller_fr]) ++ [callee_fr] by simp [List.append_assoc]]
    iapply (cfg_region_wp_adequacy pc.env TermPost tid (fun _ _ => iprop(False))
      { stack := (callers ++ [caller_fr]) ++ [callee_fr], state := .Enabled, unwind_payloads := up })
    isplitr []
    · let fr0 : StackFrame (BasicMem T) := ⟨callee_fr.func, callee_fr.locals, .BackToCaller (some nb_c) ub_c caller_ret_ptr, b0, 0, ()⟩
      have hnb_b0 : callee_fr.next_block = b0 := hnb_start.trans hstart
      have hfr0_eq : callee_fr = fr0 := by cases callee_fr; dsimp only [fr0] at hspa hnb_b0 hns0 hex ⊢; subst hspa hnb_b0 hns0 hex; rfl
      have hperm0 : fr0.locals.entries.Perm [(ret, ret_ptr), (a0, p0)] := by dsimp only [fr0]; rw [hret, hargs] at hperm; exact hperm
      have hget0_ret : fr0.locals.get ret = some ret_ptr := specMap_get_of_perm_sorted hsorted hperm0 (by simp)
      have hget0_a0 : fr0.locals.get a0 = some p0 := specMap_get_of_perm_sorted hsorted hperm0 (by simp)
      have hfin : ∀ fr' : StackFrame (BasicMem T),
          fr'.func = fr0.func → fr'.next_block = b0 → fr'.next_stmt = (if retag then 1 else 0) →
          fr'.locals.get ret = some ret_ptr →
          (TermPost .Abort : IProp GF) ⊢@{IProp GF}
            cfg_region_wp pc.env TermPost tid (fun _ _ => iprop(False))
              { stack := (callers ++ [caller_fr]) ++ [fr'], state := .Enabled, unwind_payloads := up } := by
        intro fr' hff hnb' hns' hgr; iintro Ht
        iapply (cfg_region_wp_abort pc.env TermPost tid (fun _ _ => iprop(False)) (callers ++ [caller_fr]) fr' up
          _ [] (.Local ret) nb (hff ▸ hnb' ▸ hbb0) (by cases retag <;> simp [hns', SpecList.len]) rfl iprop(TermPost .Abort))
        · iintro Ht'
          ihave Hpl := iwp_evalPlace_local (threadWP pc.env TermPost) NoErrPost tid (Ms := ⊤)
            { stack := (callers ++ [caller_fr]) ++ [fr'], state := .Enabled, unwind_payloads := up }
            pc.env ret fr' arcSem.resolvedTy.ty ret_ptr (Thread.curFrame_append_singleton ..) (hff ▸ hfret) hgr $$ []; { itrivial }
          iapply wpi_wand $$ Hpl; iintro %r %hr; subst hr; dsimp only
          iapply arc_abort_evalArgs_nil; iexact Ht'
        · inext; iexact Ht
      cases retag
      · rw [hfr0_eq]; iapply hfin fr0 rfl rfl rfl hget0_ret $$ Hterm
      · icases live_frame_args_pts_cons pc.env callee_fr callee_fr.func.args a0 [] hargs p0 [] (mv_in, H_T.semInterp.resolvedTy.ty) [] $$ Hargs with ⟨Harg0, _⟩
        iunfold live_frame_arg_pts at Harg0
        icases Harg0 with ⟨%id0, %sz0, %al0, %cty0, %⟨_, hfc0, _, _, _, _, _, _⟩, _, Hp0⟩
        rw [hfr0_eq] at hfc0 ⊢; dsimp only [fr0] at hfc0; rw [hfa0] at hfc0; cases hfc0
        have hwf_in : H_T.semInterp.resolvedTy.ty.Wf T pc.env.prog := H_T.semInterp.tyWf.ty_wf
        have hd_in : H_T.hiOwnVal γt x mv_in ⊢@{IProp GF}
            WPi (embedLangStep tid (pc.env.checkValueDerefLang mv_in H_T.semInterp.resolvedTy.ty).run) @> langH T (threadWP pc.env TermPost) NoErrPost; ⊤ {{ fun () => H_T.hiOwnVal γt x mv_in }} :=
          H_T.hiOwnVal_check_deref (threadWP pc.env TermPost) ⊤ tid γt x mv_in
        iapply (live_wp_validate_local_ptr hwide pc.env TermPost tid (fun _ _ => iprop(False)) (callers ++ [caller_fr]) fr0 up _ a0 true H_T.semInterp.resolvedTy.ty p0 mv_in (H_T.hiOwnVal γt x mv_in) hbb0 rfl rfl hfa0 hget0_a0 hwf_in hd_in)
        inext; isplitl [Hp0]; { iexact Hp0 }; isplitl [Hhi]; { iexact Hhi }; iintro _ _
        rw [show ({ fr0 with next_stmt := fr0.next_stmt + 1 } : StackFrame (BasicMem T)) = { fr0 with next_stmt := 1 } from rfl]
        iapply (hfin { fr0 with next_stmt := 1 } rfl rfl rfl hget0_ret) $$ Hterm
    · iintro %bb %th' _ Hfalse; iexfalso; iexact Hfalse
  · simp at hlen2

/-- Parametric MiniRust CFG `lfn_wp` proof for `alloc::sync::Arc<T>::new(data) -> Arc<T>`.
    Composes `AtomicUsize::new(1)`, `Box::new(ArcInner)`, `Box::into_raw`, and `Arc { ptr }`,
    storing `H_T` and allocating `arcHiInv` via `arc_hi_new_of_heap_inner`. -/
theorem arcNew_lfn_wp (hwide : Target.WidePtrWf T)
    (H_T : HiTyRel T GF Eff₀ pc) (L : ArcInnerLayout T)
    (arcSem : SemTyInterp T GF pc) (br : ArcPtrBridge pc arcSem)
    (TermPost : TerminationInfo → IProp GF)
    (func atomicNewFn boxNewFn boxIntoRawFn : Function)
    (atomicNewName boxNewName boxIntoRawName : FnName)
    (ret a0 t_one t_cnt t_inn t_box t_raw c_an c_bn c_br : LocalName)
    (b0 b1 b2 b_ret : BbName) (ub1 ub2 ub3 : Option BbName)
    (b1_pre b2_pre bret_pre : List Statement) (retagRet : Bool)
    (atomTy innerRawTy boxTy rawPtrTy : Ty) (boxPointee : PointeeInfo)
    (atomOneVal : MrValue) (inSz uSz : Size) (inAl uAl : Align)
    (inFs : SpecList (Offset × Ty)) (inHead : TupleHeadLayout)
    (x : H_T.HiTy) (mv_in : MrValue)
    (hdata_eq : L.dataTy = H_T.semInterp.resolvedTy.ty)
    (hsized : H_T.semInterp.resolvedTy.pointee.layout.isSized = true)
    (h1Rep : (IntType.usizeTy T).canRepresent 1 = true)
    (hinnerSz : L.innerSize = inSz) (hinnerAl : L.innerAlign = inAl)
    (hinRaw : innerRawTy = .Tuple inFs inHead none)
    (hinFs : inFs = if L.countIdx = 0 then [(L.countOff, atomTy), (L.dataOff, H_T.semInterp.resolvedTy.ty)]
      else [(L.dataOff, H_T.semInterp.resolvedTy.ty), (L.countOff, atomTy)])
    (hlay_in : L.innerTy.layout? T = some (.Sized inSz inAl))
    (hlay_raw : innerRawTy.layout? T = some (.Sized inSz inAl))
    (hlay_u : (Ty.Int (IntType.usizeTy T)).layout? T = some (.Sized uSz uAl))
    (hlay_atom : atomTy.layout? T = some (.Sized uSz uAl))
    (hbox : boxTy = stdBoxTy boxPointee) (hbx_lay : boxPointee.layout = .Sized inSz inAl) (hbx_inh : boxPointee.inhabited = true)
    (hwf_linner : L.innerTy.Wf T pc.env.prog)
    (haligned_fields : ∀ ptr : MrThinPtr, inAl.isAligned ptr.addr = true →
      ∀ f ∈ L.sizedFields, ∀ fsz fal, f.2.layout? T = some (.Sized fsz fal) →
        fal.isAligned (ptr.addr + f.1.bytes) = true)
    (hraw_ty : rawPtrTy = .Ptr (.Raw .None))
    (harc_ty : arcSem.resolvedTy.ty = .Tuple [(Size.ZERO, rawPtrTy)] (arcTupleHead T) none)
    (harc_lay : arcSem.resolvedTy.ty.layout? T = some (.Sized (Target.ptrSize T) (Target.ptrAlign T)))
    (hmr : ∀ ptr : MrThinPtr, br.mkMrVal ptr = .Tuple [.Ptr (ptr.widen none)])
    (hno_atom : atomTy.hasNoSafePtrs = true)
    (hno_u : (Ty.Int (IntType.usizeTy T)).hasNoSafePtrs = true) (hno_raw : rawPtrTy.hasNoSafePtrs = true)
    (hcompat_u : checkAbiCompatibility (.Int (IntType.usizeTy T)) (.Int (IntType.usizeTy T)) = .ret true)
    (hcompat_atom : checkAbiCompatibility atomTy atomTy = .ret true)
    (hcompat_inn : checkAbiCompatibility innerRawTy innerRawTy = .ret true)
    (hcompat_box : checkAbiCompatibility boxTy boxTy = .ret true)
    (hcompat_raw : checkAbiCompatibility rawPtrTy rawPtrTy = .ret true)
    (hval_inn : val_valid T pc.env atomOneVal atomTy ∗ val_valid T pc.env mv_in H_T.semInterp.resolvedTy.ty ⊢@{IProp GF}
      val_valid T pc.env (.Tuple (if L.countIdx = 0 then [atomOneVal, mv_in] else [mv_in, atomOneVal])) innerRawTy)
    (hInnerBridge : ∀ (env : GlobalEnv (BasicMem T)) (p : MrPlace) (dq : DFrac) (n_val : MrValue) (n : Int),
      n_val = atomOneVal → n = 1 →
      live_place_pts T env p dq (.Tuple (if L.countIdx = 0 then [n_val, mv_in] else [mv_in, n_val])) innerRawTy ⊢@{IProp GF}
      live_place_pts T env p dq (.Tuple (if L.countIdx = 0 then [.Int n, mv_in] else [mv_in, .Int n])) L.innerTy)
    (hwf : func.Wf T pc.env.prog) (hargs : func.args = [a0]) (hret : func.ret = ret) (hstart : func.start = b0)
    (hnd : [ret, a0, t_one, t_cnt, t_inn, t_box, t_raw].Nodup)
    (hfret : func.locals.get ret = some arcSem.resolvedTy.ty) (hfa0 : func.locals.get a0 = some H_T.semInterp.resolvedTy.ty)
    (hf1 : func.locals.get t_one = some (.Int (IntType.usizeTy T))) (hfcnt : func.locals.get t_cnt = some atomTy)
    (hfinn : func.locals.get t_inn = some innerRawTy) (hfbox : func.locals.get t_box = some boxTy)
    (hfraw : func.locals.get t_raw = some rawPtrTy)
    (hbb0 : func.blocks.get b0 = some ⟨[.Validate (.Local a0) true, .StorageLive t_one,
      .Assign (.Local t_one) (.Constant (.Int 1) (.Int (IntType.usizeTy T))), .StorageLive t_cnt],
      .Call (.Constant (.FnPointer atomicNewName) (.Ptr .FnPtr)) func.calling_convention [.InPlace (.Local t_one)] (.Local t_cnt) (some b1) ub1, .Regular⟩)
    (hbb1 : func.blocks.get b1 = some ⟨b1_pre ++ [.StorageDead t_one, .StorageLive t_inn,
      .Assign (.Local t_inn) (.Tuple (if L.countIdx = 0 then [.Load (.Local t_cnt), .Load (.Local a0)] else [.Load (.Local a0), .Load (.Local t_cnt)]) innerRawTy),
      .StorageLive t_box],
      .Call (.Constant (.FnPointer boxNewName) (.Ptr .FnPtr)) func.calling_convention [.InPlace (.Local t_inn)] (.Local t_box) (some b2) ub2, .Regular⟩)
    (hb1_pre : b1_pre = [] ∨ b1_pre = [.Validate (.Local t_cnt) false])
    (hbb2 : func.blocks.get b2 = some ⟨b2_pre ++ [.StorageDead t_inn, .StorageDead t_cnt, .StorageLive t_raw],
      .Call (.Constant (.FnPointer boxIntoRawName) (.Ptr .FnPtr)) func.calling_convention [.InPlace (.Local t_box)] (.Local t_raw) (some b_ret) ub3, .Regular⟩)
    (hb2_pre : b2_pre = [] ∨ b2_pre = [.Validate (.Local t_box) false])
    (hbbRet : func.blocks.get b_ret = some ⟨bret_pre ++ [.StorageDead t_box,
      .Assign (.Local ret) (.Tuple [.Load (.Local t_raw)] arcSem.resolvedTy.ty)] ++
      (if retagRet then [.Validate (.Local ret) false] else []) ++ [.StorageDead t_raw], .Return, .Regular⟩)
    (hbret_pre : bret_pre = [] ∨ bret_pre = [.Validate (.Local t_raw) false])
    (anPtr bnPtr brPtr : ThinPointer (BasicProvenance Unit))
    (hAnPtr : pc.env.fn_ptrs.get atomicNewName = some anPtr) (hAnFrom : (pc.env.fnFromPtr (.Ptr (anPtr.widen none))).run = .ret (.ok atomicNewFn))
    (hAnWf : Function.Wf T atomicNewFn pc.env.prog) (hAnLoc : atomicNewFn.localsValidSize T = true) (hAnConv : func.calling_convention = atomicNewFn.calling_convention)
    (hAnRet : atomicNewFn.locals.get atomicNewFn.ret = some atomTy) (hAnArgs : atomicNewFn.args = [c_an]) (hAnA0 : atomicNewFn.locals.get c_an = some (.Int (IntType.usizeTy T)))
    (hBnPtr : pc.env.fn_ptrs.get boxNewName = some bnPtr) (hBnFrom : (pc.env.fnFromPtr (.Ptr (bnPtr.widen none))).run = .ret (.ok boxNewFn))
    (hBnWf : Function.Wf T boxNewFn pc.env.prog) (hBnLoc : boxNewFn.localsValidSize T = true) (hBnConv : func.calling_convention = boxNewFn.calling_convention)
    (hBnRet : boxNewFn.locals.get boxNewFn.ret = some boxTy) (hBnArgs : boxNewFn.args = [c_bn]) (hBnA0 : boxNewFn.locals.get c_bn = some innerRawTy)
    (hBrPtr : pc.env.fn_ptrs.get boxIntoRawName = some brPtr) (hBrFrom : (pc.env.fnFromPtr (.Ptr (brPtr.widen none))).run = .ret (.ok boxIntoRawFn))
    (hBrWf : Function.Wf T boxIntoRawFn pc.env.prog) (hBrLoc : boxIntoRawFn.localsValidSize T = true) (hBrConv : func.calling_convention = boxIntoRawFn.calling_convention)
    (hBrRet : boxIntoRawFn.locals.get boxIntoRawFn.ret = some rawPtrTy) (hBrArgs : boxIntoRawFn.args = [c_br]) (hBrA0 : boxIntoRawFn.locals.get c_br = some boxTy)
    (hAnSpec : ⊢@{IProp GF} live_fn_spec pc.env TermPost atomicNewFn
      (fun args => iprop(⌜args = [(.Int 1, .Int (IntType.usizeTy T))]⌝))
      (fun rv => iprop(⌜rv = atomOneVal⌝)))
    (hBnSpec : ⊢@{IProp GF} live_fn_spec pc.env TermPost boxNewFn
      (fun args => iprop(⌜args = [(.Tuple (if L.countIdx = 0 then [atomOneVal, mv_in] else [mv_in, atomOneVal]), innerRawTy)]⌝))
      (fun rv => iprop(∃ (aid : AllocId) (ptr : MrThinPtr),
        ⌜rv = .Ptr (ptr.widen none) ∧ ptr.addr > 0 ∧ inAl.isAligned ptr.addr = true ∧
          SpecInt.inBounds (ptr.addr + inSz.bytes) .Unsigned (Target.ptrSize T) = true ∧
          SpecInt.inBounds ptr.addr .Unsigned (Target.ptrSize T) = true ∧
          ptr.provenance = some (aid, ())⌝ ∗
        stackSlotTok T aid .Heap ptr.addr inSz inAl ∗
        live_place_pts T pc.env { ptr := ptr.widen none, aligned := true } (.own 1)
          (.Tuple (if L.countIdx = 0 then [atomOneVal, mv_in] else [mv_in, atomOneVal])) innerRawTy)))
    (hBrSpec : ∀ (aid : AllocId) (ptr : MrThinPtr),
      ⊢@{IProp GF} live_fn_spec pc.env TermPost boxIntoRawFn
        (fun args => iprop(⌜args = [(.Ptr (ptr.widen none), boxTy)]⌝ ∗
          stackSlotTok T aid .Heap ptr.addr inSz inAl ∗
          live_place_pts T pc.env { ptr := ptr.widen none, aligned := true } (.own 1)
            (.Tuple (if L.countIdx = 0 then [atomOneVal, mv_in] else [mv_in, atomOneVal])) innerRawTy))
        (fun rv => iprop(⌜rv = .Ptr (ptr.widen none)⌝ ∗
          stackSlotTok T aid .Heap ptr.addr inSz inAl ∗
          live_place_pts T pc.env { ptr := ptr.widen none, aligned := true } (.own 1)
            (.Tuple (if L.countIdx = 0 then [atomOneVal, mv_in] else [mv_in, atomOneVal])) innerRawTy))) :
    ⊢@{IProp GF} lfn_wp pc TermPost func (arcNewSpec H_T L arcSem br x mv_in) := by
  refine arc_lfn_wp_of_pool_sub pc TermPost func _ _ ?_; intro γt F_all hF_unsync
  let _ := hlay_in; let _ := hbx_inh
  have hwf_ret := arcSem.tyWf.ty_wf; have hwf_in : H_T.semInterp.resolvedTy.ty.Wf T pc.env.prog := H_T.semInterp.tyWf.ty_wf
  have hwf_u := (Function.wf_locals_get hwf hf1).1; have hwf_atom := (Function.wf_locals_get hwf hfcnt).1
  have hwf_inn := (Function.wf_locals_get hwf hfinn).1; have hwf_box := (Function.wf_locals_get hwf hfbox).1
  have hwf_raw := (Function.wf_locals_get hwf hfraw).1
  have hsz_u := ty_wf_layout_sized_validSize T pc.env.prog _ uSz uAl hwf_u hlay_u
  have hsz_atom := ty_wf_layout_sized_validSize T pc.env.prog atomTy uSz uAl hwf_atom hlay_atom
  have hsz_inn := ty_wf_layout_sized_validSize T pc.env.prog innerRawTy inSz inAl hwf_inn hlay_raw
  have hlay_box : boxTy.layout? T = some (.Sized (Target.ptrSize T) (Target.ptrAlign T)) := by
    rw [hbox]; exact box_ptr_layout?_none (.Box boxPointee) (by simp [PtrType.metaKind, LayoutStrategy.metaKind, hbx_lay])
  have hsz_box := ty_wf_layout_sized_validSize T pc.env.prog boxTy (Target.ptrSize T) (Target.ptrAlign T) hwf_box hlay_box
  have hlay_rawp : rawPtrTy.layout? T = some (.Sized (Target.ptrSize T) (Target.ptrAlign T)) := by rw [hraw_ty]; rfl
  have hsz_raw := ty_wf_layout_sized_validSize T pc.env.prog rawPtrTy (Target.ptrSize T) (Target.ptrAlign T) hwf_raw hlay_rawp
  have hne_one : t_one ≠ ret ∧ t_one ≠ a0 := ⟨by rintro rfl; simp at hnd, by rintro rfl; simp at hnd⟩
  have hne_cnt : t_cnt ≠ t_one ∧ t_cnt ≠ ret ∧ t_cnt ≠ a0 := ⟨by rintro rfl; simp at hnd, by rintro rfl; simp at hnd, by rintro rfl; simp at hnd⟩
  have hne_inn : t_inn ≠ t_cnt ∧ t_inn ≠ t_one ∧ t_inn ≠ ret ∧ t_inn ≠ a0 := ⟨by rintro rfl; simp at hnd, by rintro rfl; simp at hnd, by rintro rfl; simp at hnd, by rintro rfl; simp at hnd⟩
  have hne_box : t_box ≠ t_inn ∧ t_box ≠ t_cnt ∧ t_box ≠ t_one ∧ t_box ≠ ret ∧ t_box ≠ a0 := ⟨by rintro rfl; simp at hnd, by rintro rfl; simp at hnd, by rintro rfl; simp at hnd, by rintro rfl; simp at hnd, by rintro rfl; simp at hnd⟩
  have hne_raw : t_raw ≠ t_box ∧ t_raw ≠ t_inn ∧ t_raw ≠ t_cnt ∧ t_raw ≠ ret ∧ t_raw ≠ a0 := ⟨by rintro rfl; simp at hnd, by rintro rfl; simp at hnd, by rintro rfl; simp at hnd, by rintro rfl; simp at hnd, by rintro rfl; simp at hnd⟩
  obtain ⟨a0Sz, a0Al, hlay_a0⟩ : ∃ a0Sz a0Al, H_T.semInterp.resolvedTy.ty.layout? T = some (.Sized a0Sz a0Al) := by
    cases hl : H_T.semInterp.resolvedTy.pointee.layout with
    | Sized s a => exact ⟨s, a, hl ▸ H_T.semInterp.tyWf.layout_eq⟩
    | _ => simp [hl, LayoutStrategy.isSized] at hsized
  unfold live_fn_spec live_fn_wp; imodintro
  iintro %tid %callers %caller_fr %nb %ub %caller_ret_ptr %st %up %callee_fr %ret_ptr %arg_ptrs %args %callee_ret_ty %hp ⟨⟨%ha_eq, Hhi⟩, Hpool⟩ Hret_fr Hargs_fr HdstU Hcont
  subst ha_eq; rcases hp with ⟨rfl, hret_ty, rfl, hspa, hnb_start, hns0, hex, hperm, _, hlen2, hsorted⟩
  rw [hret, hfret] at hret_ty; cases hret_ty
  rcases arg_ptrs with _ | ⟨p0, _ | _⟩
  · simp at hlen2
  · icases live_frame_ret_pts_unpack pc.env callee_fr ret_ptr arcSem.resolvedTy.ty (Target.ptrSize T) (Target.ptrAlign T) harc_lay $$ Hret_fr with ⟨%id_ret, %⟨_, hprov_ret, _, _, _⟩, Htok_ret, Hun_ret⟩
    icases live_frame_args_pts_cons pc.env callee_fr callee_fr.func.args a0 [] hargs p0 [] (mv_in, H_T.semInterp.resolvedTy.ty) [] $$ Hargs_fr with ⟨Harg0, _⟩
    icases live_frame_arg_pts_unpack pc.env callee_fr a0 p0 mv_in H_T.semInterp.resolvedTy.ty H_T.semInterp.resolvedTy.ty a0Sz a0Al hfa0 hlay_a0 $$ Harg0 with ⟨%id0, %⟨_, _, hprov0, _, _, _⟩, Htok0, Hp0⟩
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
      -- [b0.0] Validate a0
      iapply (live_wp_validate_local_ptr hwide pc.env TermPost tid (fun _ _ => iprop(False)) (callers ++ [caller_fr]) fr0 up _ a0 true H_T.semInterp.resolvedTy.ty p0 mv_in (H_T.hiOwnVal γt x mv_in) hbb0 rfl rfl hfa0 hget0_a0 hwf_in hd_in)
      inext; isplitl [Hp0]; { iexact Hp0 }; isplitl [Hhi]; { iexact Hhi }; iintro Hp0 Hhi; dsimp only
      -- [b0.1] StorageLive t_one
      have hnone_1 : fr0.locals.get t_one = none := specMap_get_none_of_perm_not_mem hsorted hperm0 fun v hm => by simp only [List.mem_cons, List.not_mem_nil, _root_.or_false, Prod.mk.injEq] at hm; rcases hm with ⟨rfl, _⟩ | ⟨rfl, _⟩; exact hne_one.1 rfl; exact hne_one.2 rfl
      let fr0_1 : StackFrame (BasicMem T) := { fr0 with next_stmt := 1 }
      rw [show ({ fr0 with next_stmt := fr0.next_stmt + 1 } : StackFrame (BasicMem T)) = fr0_1 from rfl]
      iapply (live_wp_storageLive_fresh pc.env TermPost tid (fun _ _ => iprop(False)) (callers ++ [caller_fr]) fr0_1 up _ t_one (.Int (IntType.usizeTy T)) uSz uAl hbb0 rfl rfl hf1 hlay_u hnone_1 hsz_u)
      inext; iintro %id_1 %ba_1 %_ Htok_1 Hun_1
      let pt_1 : ThinPointer (BasicProvenance Unit) := { addr := ba_1, provenance := some (id_1, ()) }
      let fr1 : StackFrame (BasicMem T) := { fr0 with locals := fr0.locals.insertOnly t_one pt_1, next_stmt := 2 }
      have hfr1_rw : ({ fr0_1 with locals := fr0_1.locals.insertOnly t_one pt_1, next_stmt := fr0_1.next_stmt + 1 } : StackFrame (BasicMem T)) = fr1 := rfl
      have hsorted1 := specMapSorted_insertOnly _ t_one pt_1 hsorted
      have hperm1 := (LLBC.specMap_perm_insertOnly_of_get_none _ t_one pt_1 hnone_1).trans (List.Perm.cons _ hperm0)
      rw [hfr1_rw]
      -- [b0.2] t_one := 1
      iapply (live_wp_assign_const_int_uninit hwide pc.env TermPost tid (fun _ _ => iprop(False)) (callers ++ [caller_fr]) fr1 up _ t_one 1 (IntType.usizeTy T) pt_1 hbb0 rfl rfl hf1 (specMap_get_of_perm_sorted hsorted1 hperm1 (by simp)) hwf_u h1Rep)
      inext; isplitl [Hun_1]; { iexact Hun_1 }; iintro Hpt_1
      -- [b0.3] StorageLive t_cnt
      have hnone_c : fr1.locals.get t_cnt = none := specMap_get_none_of_perm_not_mem hsorted1 hperm1 fun v hm => by simp only [List.mem_cons, List.not_mem_nil, _root_.or_false, Prod.mk.injEq] at hm; rcases hm with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩; exact hne_cnt.1 rfl; exact hne_cnt.2.1 rfl; exact hne_cnt.2.2 rfl
      let fr1_3 : StackFrame (BasicMem T) := { fr1 with next_stmt := 3 }
      rw [show ({ fr1 with next_stmt := fr1.next_stmt + 1 } : StackFrame (BasicMem T)) = fr1_3 from rfl]
      iapply (live_wp_storageLive_fresh pc.env TermPost tid (fun _ _ => iprop(False)) (callers ++ [caller_fr]) fr1_3 up _ t_cnt atomTy uSz uAl hbb0 rfl rfl hfcnt hlay_atom hnone_c hsz_atom)
      inext; iintro %id_c %ba_c %_ Htok_c Hun_c
      let pt_c : ThinPointer (BasicProvenance Unit) := { addr := ba_c, provenance := some (id_c, ()) }
      let fr2 : StackFrame (BasicMem T) := { fr1 with locals := fr1.locals.insertOnly t_cnt pt_c, next_stmt := 4 }
      have hfr2_rw : ({ fr1_3 with locals := fr1_3.locals.insertOnly t_cnt pt_c, next_stmt := fr1_3.next_stmt + 1 } : StackFrame (BasicMem T)) = fr2 := rfl
      have hsorted2 := specMapSorted_insertOnly _ t_cnt pt_c hsorted1
      have hperm2 := (LLBC.specMap_perm_insertOnly_of_get_none _ t_cnt pt_c hnone_c).trans (List.Perm.cons _ hperm1)
      rw [hfr2_rw]
      -- [b0.call] t_cnt := AtomicUsize::new(t_one)
      have hd_u : (val_valid T pc.env (.Int 1) (.Int (IntType.usizeTy T)) : IProp GF) ⊢@{IProp GF}
          WPi (embedLangStep tid (pc.env.checkValueDerefLang (.Int 1) (.Int (IntType.usizeTy T))).run) @> langH T (threadWP pc.env TermPost) NoErrPost; ⊤ {{ fun () => val_valid T pc.env (.Int 1) (.Int (IntType.usizeTy T)) }} := by
        iintro #Hv; ihave Hdf := iwp_checkValueDerefLang_of_noSafePtrs (threadWP pc.env TermPost) NoErrPost tid (Ms := ⊤) pc.env (.Int 1) (.Int (IntType.usizeTy T)) hno_u $$ Hv; iapply wpi_wand $$ Hdf; iintro %_ _; iexact Hv
      iapply (arc_step_call1_ptr hwide pc.env TermPost tid (fun _ _ => iprop(False)) (callers ++ [caller_fr]) fr2 up _ atomicNewName fr2.func.calling_convention t_one t_cnt b1 ub1 atomicNewFn anPtr c_an pt_1 pt_c (.Int (IntType.usizeTy T)) (.Int (IntType.usizeTy T)) atomTy (.Int 1) (val_valid T pc.env (.Int 1) (.Int (IntType.usizeTy T))) iprop(emp) iprop(emp)
        (fun args => iprop(⌜args = [(.Int 1, .Int (IntType.usizeTy T))]⌝)) (fun rv => iprop(⌜rv = atomOneVal⌝))
        hbb0 rfl rfl hf1 (specMap_get_of_perm_sorted hsorted2 hperm2 (by simp)) hwf_u hd_u hfcnt (specMap_get_of_perm_sorted hsorted2 hperm2 (by simp)) hAnPtr hAnFrom hAnWf hAnLoc hAnConv hAnRet hAnArgs hAnA0 hcompat_atom hcompat_u (by iintro ⟨_, _⟩; isplitr; { ipureintro; rfl }; itrivial))
      inext; isplitl [Hun_c]; { iexact Hun_c }; isplitl [Hpt_1]; { iexact Hpt_1 }; isplitr; { unfold val_valid; ipureintro; exact h1Rep }; isplitr; { itrivial }; isplitr; { iapply hAnSpec }
      iintro %rv_an _ %hrv_an Hpt_c Hun_1; subst rv_an
      icases live_place_pts_extract_val_valid pc.env { ptr := pt_c.widen none, aligned := true } (.own 1) atomOneVal atomTy $$ Hpt_c with ⟨Hpt_c, #Hv_at⟩
      have hd_at : (val_valid T pc.env atomOneVal atomTy : IProp GF) ⊢@{IProp GF}
          WPi (embedLangStep tid (pc.env.checkValueDerefLang atomOneVal atomTy).run) @> langH T (threadWP pc.env TermPost) NoErrPost; ⊤ {{ fun () => val_valid T pc.env atomOneVal atomTy }} := by
        iintro #Hv; ihave Hdf := iwp_checkValueDerefLang_of_noSafePtrs (threadWP pc.env TermPost) NoErrPost tid (Ms := ⊤) pc.env atomOneVal atomTy hno_atom $$ Hv; iapply wpi_wand $$ Hdf; iintro %_ _; iexact Hv
      -- [b1.pre] optional Validate t_cnt
      let frB1 : StackFrame (BasicMem T) := { fr2 with next_block := b1, next_stmt := 0 }
      have hjb1 : fr2.jumpToBlock b1 = frB1 := rfl
      rw [hjb1]
      have hstep_b1_pre : (live_place_pts T pc.env { ptr := pt_c.widen none, aligned := true } (.own 1) atomOneVal atomTy ∗
          val_valid T pc.env atomOneVal atomTy ∗
          (live_place_pts T pc.env { ptr := pt_c.widen none, aligned := true } (.own 1) atomOneVal atomTy -∗
            cfg_region_wp pc.env TermPost tid (fun _ _ => iprop(False)) { stack := (callers ++ [caller_fr]) ++ [{ frB1 with next_stmt := b1_pre.length }], state := .Enabled, unwind_payloads := up })) ⊢
          cfg_region_wp pc.env TermPost tid (fun _ _ => iprop(False)) { stack := (callers ++ [caller_fr]) ++ [frB1], state := .Enabled, unwind_payloads := up } := by
        iintro ⟨Hp, #Hv, Hk⟩; rcases hb1_pre with rfl | rfl
        · iapply Hk $$ Hp
        · iapply (live_wp_validate_local_ptr hwide pc.env TermPost tid (fun _ _ => iprop(False)) (callers ++ [caller_fr]) frB1 up _ t_cnt false atomTy pt_c atomOneVal (val_valid T pc.env atomOneVal atomTy) hbb1 rfl rfl hfcnt (specMap_get_of_perm_sorted hsorted2 hperm2 (by simp)) hwf_atom hd_at)
          inext; isplitl [Hp]; { iexact Hp }; isplitr; { iexact Hv }; iintro Hp' _
          rw [show ({ frB1 with next_stmt := frB1.next_stmt + 1 } : StackFrame (BasicMem T)) = { frB1 with next_stmt := ↑[Statement.Validate (.Local t_cnt) false].length } from rfl]
          iapply Hk $$ Hp'
      iapply hstep_b1_pre; isplitl [Hpt_c]; { iexact Hpt_c }; isplitr; { iexact Hv_at }; iintro Hpt_c
      -- [b1] StorageDead t_one, StorageLive t_inn, Assign t_inn, StorageLive t_box, Call boxNew
      let frB1_sd1 : StackFrame (BasicMem T) := { frB1 with next_stmt := b1_pre.length }
      have hrem2_1 := specMap_remove_perm_of_sorted frB1_sd1.locals t_one pt_1 hsorted2 (specMap_get_of_perm_sorted hsorted2 hperm2 (by simp))
      iapply (live_wp_storageDead_uninit pc.env TermPost tid (fun _ _ => iprop(False)) (callers ++ [caller_fr]) frB1_sd1 up _ t_one (.Int (IntType.usizeTy T)) uSz uAl pt_1 (frB1_sd1.locals.remove t_one).2 id_1 hbb1 (by rcases hb1_pre with rfl | rfl <;> simp [frB1_sd1, SpecList.len]) (by rcases hb1_pre with rfl | rfl <;> rfl) hf1 hlay_u (Prod.ext hrem2_1.1 rfl) rfl)
      inext; isplitl [Htok_1]; { iexact Htok_1 }; isplitl [Hun_1]; { iexact Hun_1 }
      let locs3 := (frB1_sd1.locals.remove t_one).2
      have hsorted3 := hrem2_1.2.1
      have hperm3 : List.Perm locs3.entries ((t_cnt, pt_c) :: [(ret, ret_ptr), (a0, p0)]) := ((hrem2_1.2.2.symm.trans hperm2).trans (List.Perm.swap ..)).cons_inv
      have hnone_inn : locs3.get t_inn = none := specMap_get_none_of_perm_not_mem hsorted3 hperm3 fun v hm => by simp only [List.mem_cons, List.not_mem_nil, _root_.or_false, Prod.mk.injEq] at hm; rcases hm with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩; exact hne_inn.1 rfl; exact hne_inn.2.2.1 rfl; exact hne_inn.2.2.2 rfl
      let frB1_slI : StackFrame (BasicMem T) := { frB1_sd1 with locals := locs3, next_stmt := b1_pre.length + 1 }
      iapply (live_wp_storageLive_fresh pc.env TermPost tid (fun _ _ => iprop(False)) (callers ++ [caller_fr]) frB1_slI up _ t_inn innerRawTy inSz inAl hbb1 (by rcases hb1_pre with rfl | rfl <;> simp [frB1_slI, SpecList.len]) (by rcases hb1_pre with rfl | rfl <;> rfl) hfinn hlay_raw hnone_inn hsz_inn)
      inext; iintro %id_inn %ba_inn %_ Htok_inn Hun_inn
      let pt_inn : ThinPointer (BasicProvenance Unit) := { addr := ba_inn, provenance := some (id_inn, ()) }
      let locs4 := locs3.insertOnly t_inn pt_inn
      let frB1_ass : StackFrame (BasicMem T) := { frB1_slI with locals := locs4, next_stmt := b1_pre.length + 2 }
      rw [show ({ frB1_slI with locals := frB1_slI.locals.insertOnly t_inn pt_inn, next_stmt := frB1_slI.next_stmt + 1 } : StackFrame (BasicMem T)) = frB1_ass from by dsimp only [frB1_slI, frB1_ass, locs4]; simp [Int.add_assoc]]
      have hsorted4 := specMapSorted_insertOnly locs3 t_inn pt_inn hsorted3
      have hperm4 : List.Perm locs4.entries ((t_inn, pt_inn) :: (t_cnt, pt_c) :: [(ret, ret_ptr), (a0, p0)]) := (LLBC.specMap_perm_insertOnly_of_get_none locs3 t_inn pt_inn hnone_inn).trans (List.Perm.cons _ hperm3)
      have hass_ok : (live_place_pts_uninit T pc.env { ptr := pt_inn.widen none, aligned := true } (.own 1) innerRawTy ∗
          live_place_pts T pc.env { ptr := pt_c.widen none, aligned := true } (.own 1) atomOneVal atomTy ∗
          live_place_pts T pc.env { ptr := p0.widen none, aligned := true } (.own 1) mv_in H_T.semInterp.resolvedTy.ty ∗
          val_valid T pc.env atomOneVal atomTy ∗ H_T.hiOwnVal γt x mv_in ∗
          (live_place_pts T pc.env { ptr := pt_inn.widen none, aligned := true } (.own 1) (.Tuple (if L.countIdx = 0 then [atomOneVal, mv_in] else [mv_in, atomOneVal])) innerRawTy -∗
            live_place_pts T pc.env { ptr := pt_c.widen none, aligned := true } (.own 1) atomOneVal atomTy -∗
            live_place_pts T pc.env { ptr := p0.widen none, aligned := true } (.own 1) mv_in H_T.semInterp.resolvedTy.ty -∗
            H_T.hiOwnVal γt x mv_in -∗
            cfg_region_wp pc.env TermPost tid (fun _ _ => iprop(False)) { stack := (callers ++ [caller_fr]) ++ [{ frB1_ass with next_stmt := frB1_ass.next_stmt + 1 }], state := .Enabled, unwind_payloads := up })) ⊢
          cfg_region_wp pc.env TermPost tid (fun _ _ => iprop(False)) { stack := (callers ++ [caller_fr]) ++ [frB1_ass], state := .Enabled, unwind_payloads := up } := by
        iintro ⟨Hui, Hpc, Hp0', #Hva, Hhi', Hk⟩
        rcases L.fields_cases with ⟨hc0, _, _⟩ | ⟨hc1, _, _⟩
        · simp only [hc0, ↓reduceIte]
          iapply (arc_step_assign_tuple2_uninit hwide pc.env TermPost tid (fun _ _ => iprop(False)) (callers ++ [caller_fr]) frB1_ass up _ t_inn t_cnt a0 atomTy H_T.semInterp.resolvedTy.ty innerRawTy inFs inHead pt_inn pt_c p0 atomOneVal mv_in (val_valid T pc.env atomOneVal atomTy) (H_T.hiOwnVal γt x mv_in)
            hinRaw hbb1 (by rcases hb1_pre with rfl | rfl <;> rfl) (by rcases hb1_pre with rfl | rfl <;> (dsimp [frB1_ass, frB1_slI, frB1_sd1, frB1]; simp only [hc0, ↓reduceIte]) <;> rfl)
            hfinn (specMap_get_of_perm_sorted hsorted4 hperm4 (by simp)) hfcnt (specMap_get_of_perm_sorted hsorted4 hperm4 (by simp))
            hfa0 (specMap_get_of_perm_sorted hsorted4 hperm4 (by simp)) hwf_inn hwf_atom hwf_in hd_at hd_in (by simpa [hc0] using hval_inn))
          inext; isplitl [Hui]; { iexact Hui }; isplitl [Hpc]; { iexact Hpc }; isplitl [Hp0']; { iexact Hp0' }
          isplitr; { iexact Hva }; isplitl [Hhi']; { iexact Hhi' }
          iintro Hinn' Hpc' Hp0'' _ Hhi''; iapply Hk $$ Hinn' Hpc' Hp0'' Hhi''
        · simp only [hc1, (by decide : (1 = 0) = False), ↓reduceIte]
          iapply (arc_step_assign_tuple2_uninit hwide pc.env TermPost tid (fun _ _ => iprop(False)) (callers ++ [caller_fr]) frB1_ass up _ t_inn a0 t_cnt H_T.semInterp.resolvedTy.ty atomTy innerRawTy inFs inHead pt_inn p0 pt_c mv_in atomOneVal (H_T.hiOwnVal γt x mv_in) (val_valid T pc.env atomOneVal atomTy)
            hinRaw hbb1 (by rcases hb1_pre with rfl | rfl <;> rfl) (by rcases hb1_pre with rfl | rfl <;> (dsimp [frB1_ass, frB1_slI, frB1_sd1, frB1]; simp only [hc1, (by decide : (1 = 0) = False), ↓reduceIte]) <;> rfl)
            hfinn (specMap_get_of_perm_sorted hsorted4 hperm4 (by simp)) hfa0 (specMap_get_of_perm_sorted hsorted4 hperm4 (by simp))
            hfcnt (specMap_get_of_perm_sorted hsorted4 hperm4 (by simp)) hwf_inn hwf_in hwf_atom hd_in hd_at (by simp only [hc1, (by decide : (1 = 0) = False), ↓reduceIte] at hval_inn; iintro ⟨H1, H2⟩; iapply hval_inn; iframe H2 H1))
          inext; isplitl [Hui]; { iexact Hui }; isplitl [Hp0']; { iexact Hp0' }; isplitl [Hpc]; { iexact Hpc }
          isplitl [Hhi']; { iexact Hhi' }; isplitr; { iexact Hva }
          iintro Hinn' Hp0'' Hpc' Hhi'' _; iapply Hk $$ Hinn' Hpc' Hp0'' Hhi''
      iapply hass_ok; isplitl [Hun_inn]; { iexact Hun_inn }; isplitl [Hpt_c]; { iexact Hpt_c }; isplitl [Hp0]; { iexact Hp0 }; isplitr; { iexact Hv_at }; isplitl [Hhi]; { iexact Hhi }; iintro Hpt_inn Hpt_c Hp0 Hhi
      have hnone_bx : locs4.get t_box = none := specMap_get_none_of_perm_not_mem hsorted4 hperm4 fun v hm => by simp only [List.mem_cons, List.not_mem_nil, _root_.or_false, Prod.mk.injEq] at hm; rcases hm with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩; exact hne_box.1 rfl; exact hne_box.2.1 rfl; exact hne_box.2.2.2.1 rfl; exact hne_box.2.2.2.2 rfl
      let frB1_slB : StackFrame (BasicMem T) := { frB1_ass with next_stmt := b1_pre.length + 3 }
      rw [show ({ frB1_ass with next_stmt := frB1_ass.next_stmt + 1 } : StackFrame (BasicMem T)) = frB1_slB from by dsimp only [frB1_ass, frB1_slB]; simp [Int.add_assoc]]
      iapply (live_wp_storageLive_fresh pc.env TermPost tid (fun _ _ => iprop(False)) (callers ++ [caller_fr]) frB1_slB up _ t_box boxTy (Target.ptrSize T) (Target.ptrAlign T) hbb1 (by rcases hb1_pre with rfl | rfl <;> simp [frB1_slB, SpecList.len]) (by rcases hb1_pre with rfl | rfl <;> rfl) hfbox hlay_box hnone_bx hsz_box)
      inext; iintro %id_bx %ba_bx %_ Htok_bx Hun_bx
      let pt_bx : ThinPointer (BasicProvenance Unit) := { addr := ba_bx, provenance := some (id_bx, ()) }
      let locs5 := locs4.insertOnly t_box pt_bx
      let frB1_call : StackFrame (BasicMem T) := { frB1_slB with locals := locs5, next_stmt := b1_pre.length + 4 }
      rw [show ({ frB1_slB with locals := frB1_slB.locals.insertOnly t_box pt_bx, next_stmt := frB1_slB.next_stmt + 1 } : StackFrame (BasicMem T)) = frB1_call from by dsimp only [frB1_slB, frB1_ass, frB1_call, locs5]; simp [Int.add_assoc]]
      have hsorted5 := specMapSorted_insertOnly locs4 t_box pt_bx hsorted4
      have hperm5 : List.Perm locs5.entries ((t_box, pt_bx) :: (t_inn, pt_inn) :: (t_cnt, pt_c) :: [(ret, ret_ptr), (a0, p0)]) := (LLBC.specMap_perm_insertOnly_of_get_none locs4 t_box pt_bx hnone_bx).trans (List.Perm.cons _ hperm4)
      have hd_inn : iprop(val_valid T pc.env atomOneVal atomTy ∗ H_T.hiOwnVal γt x mv_in) ⊢@{IProp GF}
          WPi (embedLangStep tid (pc.env.checkValueDerefLang (.Tuple (if L.countIdx = 0 then [atomOneVal, mv_in] else [mv_in, atomOneVal])) innerRawTy).run) @> langH T (threadWP pc.env TermPost) NoErrPost; ⊤
            {{ fun () => iprop(val_valid T pc.env atomOneVal atomTy ∗ H_T.hiOwnVal γt x mv_in) }} := by
        let D_inn : IProp GF := iprop(val_valid T pc.env atomOneVal atomTy ∗ H_T.hiOwnVal γt x mv_in)
        rw [hinRaw, hinFs]
        rcases L.fields_cases with ⟨hc0, _, _⟩ | ⟨hc1, _, _⟩
        · simp only [hc0, ↓reduceIte]
          apply iwp_checkValueDerefLang_tuple
          refine iwp_checkTupleFieldsDerefLang_cons (threadWP pc.env TermPost) NoErrPost tid pc.env atomOneVal [mv_in] L.countOff atomTy [(L.dataOff, H_T.semInterp.resolvedTy.ty)] D_inn D_inn D_inn ?_ ?_
          · iintro ⟨#Hva, Hhi'⟩; ihave Hdf := hd_at $$ Hva; iapply wpi_wand $$ Hdf; iintro %_ _; isplitr; { iexact Hva }; iexact Hhi'
          · refine iwp_checkTupleFieldsDerefLang_cons (threadWP pc.env TermPost) NoErrPost tid pc.env mv_in [] L.dataOff H_T.semInterp.resolvedTy.ty [] D_inn D_inn D_inn ?_ (iwp_checkTupleFieldsDerefLang_nil _ _ tid pc.env _)
            iintro ⟨#Hva, Hhi'⟩; ihave Hdf := hd_in $$ Hhi'; iapply wpi_wand $$ Hdf; iintro %_ Hhi''; isplitr; { iexact Hva }; iexact Hhi''
        · simp only [hc1, (by decide : (1 = 0) = False), ↓reduceIte]
          apply iwp_checkValueDerefLang_tuple
          refine iwp_checkTupleFieldsDerefLang_cons (threadWP pc.env TermPost) NoErrPost tid pc.env mv_in [atomOneVal] L.dataOff H_T.semInterp.resolvedTy.ty [(L.countOff, atomTy)] D_inn D_inn D_inn ?_ ?_
          · iintro ⟨#Hva, Hhi'⟩; ihave Hdf := hd_in $$ Hhi'; iapply wpi_wand $$ Hdf; iintro %_ Hhi''; isplitr; { iexact Hva }; iexact Hhi''
          · refine iwp_checkTupleFieldsDerefLang_cons (threadWP pc.env TermPost) NoErrPost tid pc.env atomOneVal [] L.countOff atomTy [] D_inn D_inn D_inn ?_ (iwp_checkTupleFieldsDerefLang_nil _ _ tid pc.env _)
            iintro ⟨#Hva, Hhi'⟩; ihave Hdf := hd_at $$ Hva; iapply wpi_wand $$ Hdf; iintro %_ _; isplitr; { iexact Hva }; iexact Hhi'
      iapply (arc_step_call1_ptr hwide pc.env TermPost tid (fun _ _ => iprop(False)) (callers ++ [caller_fr]) frB1_call up _ boxNewName frB1_call.func.calling_convention t_inn t_box b2 ub2 boxNewFn bnPtr c_bn pt_inn pt_bx innerRawTy innerRawTy boxTy (.Tuple (if L.countIdx = 0 then [atomOneVal, mv_in] else [mv_in, atomOneVal]))
        (iprop(val_valid T pc.env atomOneVal atomTy ∗ H_T.hiOwnVal γt x mv_in)) iprop(emp) (H_T.hiOwnVal γt x mv_in)
        (fun args => iprop(⌜args = [(.Tuple (if L.countIdx = 0 then [atomOneVal, mv_in] else [mv_in, atomOneVal]), innerRawTy)]⌝))
        (fun rv => iprop(∃ (aid : AllocId) (ptr : MrThinPtr),
          ⌜rv = .Ptr (ptr.widen none) ∧ ptr.addr > 0 ∧ inAl.isAligned ptr.addr = true ∧
            SpecInt.inBounds (ptr.addr + inSz.bytes) .Unsigned (Target.ptrSize T) = true ∧
            SpecInt.inBounds ptr.addr .Unsigned (Target.ptrSize T) = true ∧
            ptr.provenance = some (aid, ())⌝ ∗
          stackSlotTok T aid .Heap ptr.addr inSz inAl ∗
          live_place_pts T pc.env { ptr := ptr.widen none, aligned := true } (.own 1)
            (.Tuple (if L.countIdx = 0 then [atomOneVal, mv_in] else [mv_in, atomOneVal])) innerRawTy))
        hbb1 (by rcases hb1_pre with rfl | rfl <;> simp [frB1_call, SpecList.len]) (by rcases hb1_pre with rfl | rfl <;> rfl) hfinn (specMap_get_of_perm_sorted hsorted5 hperm5 (by simp)) hwf_inn hd_inn hfbox (specMap_get_of_perm_sorted hsorted5 hperm5 (by simp))
        hBnPtr hBnFrom hBnWf hBnLoc hBnConv hBnRet hBnArgs hBnA0 hcompat_box hcompat_inn (by iintro ⟨_, _, Hhi'⟩; isplitr; { ipureintro; rfl }; iexact Hhi'))
      inext; isplitl [Hun_bx]; { iexact Hun_bx }; isplitl [Hpt_inn]; { iexact Hpt_inn }; isplitl [Hhi]; { isplitr; { iexact Hv_at }; iexact Hhi }; isplitr; { itrivial }; isplitr; { iapply hBnSpec }
      iintro %rv_bn Hhi ⟨%aid, %ptr, %⟨hrv_bn, hptr_pos, hptr_al, hptr_inb_sz, hptr_inb0, hptr_prov⟩, Hslot, Hheap_pts⟩ Hpt_bx Hun_inn; subst hrv_bn
      -- [b2.pre] optional Validate t_box
      obtain ⟨locs5', hlocs5'⟩ : ∃ l, l = locs5 := ⟨locs5, rfl⟩
      have hsorted5' : specMapSorted locs5' := hlocs5' ▸ hsorted5
      have hperm5' : List.Perm locs5'.entries ((t_box, pt_bx) :: (t_inn, pt_inn) :: (t_cnt, pt_c) :: [(ret, ret_ptr), (a0, p0)]) := hlocs5' ▸ hperm5
      let mkFr (locs : SpecMap LocalName (ThinPointer (BasicProvenance Unit))) (bb : BbName) (ns : Int) : StackFrame (BasicMem T) :=
        ⟨callee_fr.func, locs, .BackToCaller (some nb) ub caller_ret_ptr, bb, ns, ()⟩
      let frB2 := mkFr locs5' b2 0
      have hjb2 : frB1_call.jumpToBlock b2 = frB2 := by dsimp only [frB1_call, frB2, mkFr, StackFrame.jumpToBlock]; rw [hlocs5']
      rw [hjb2]
      let D_bx : IProp GF := iprop(stackSlotTok T aid .Heap ptr.addr inSz inAl ∗
        live_place_pts T pc.env { ptr := ptr.widen none, aligned := true } (.own 1) (.Tuple (if L.countIdx = 0 then [atomOneVal, mv_in] else [mv_in, atomOneVal])) innerRawTy)
      have hd_bx : D_bx ⊢@{IProp GF}
          WPi (embedLangStep tid (pc.env.checkValueDerefLang (.Ptr (ptr.widen none)) boxTy).run) @> langH T (threadWP pc.env TermPost) NoErrPost; ⊤ {{ fun () => D_bx }} := by
        iintro ⟨Hsl, Hp_h⟩
        icases stackSlotTok_to_live_place_inbounds aid .Heap ptr.addr inSz inAl $$ Hsl with ⟨Hsl', #Hinb_h⟩
        have hp_h_eq : ({ ptr := ({ addr := ptr.addr, provenance := some (aid, ()) } : MrThinPtr).widen none, aligned := true } : MrPlace) =
            { ptr := ptr.widen none, aligned := true } := by cases ptr; cases hptr_prov; rfl
        irevert Hinb_h; rw [hp_h_eq]; iintro #Hinb_h
        have hd0 := live_checkValueDeref_ptr_sized (threadWP pc.env TermPost) NoErrPost tid (Ms := ⊤) pc.env { ptr := ptr.widen none, aligned := true } (.own 1) (.Tuple (if L.countIdx = 0 then [atomOneVal, mv_in] else [mv_in, atomOneVal])) innerRawTy (.Box boxPointee) boxPointee inSz inAl rfl (by rw [hbx_lay]; rfl) hlay_raw
        rw [hbox]; ihave Hw := hd0 $$ [Hp_h]; { iframe Hp_h Hinb_h }
        iapply wpi_wand $$ Hw; iintro %_ ⟨Hp_h', _⟩; dsimp only [D_bx]; isplitl [Hsl']; { iexact Hsl' }; iexact Hp_h'
      have hstep_b2_pre : (live_place_pts T pc.env { ptr := pt_bx.widen none, aligned := true } (.own 1) (.Ptr (ptr.widen none)) boxTy ∗ D_bx ∗
          (live_place_pts T pc.env { ptr := pt_bx.widen none, aligned := true } (.own 1) (.Ptr (ptr.widen none)) boxTy -∗ D_bx -∗
            cfg_region_wp pc.env TermPost tid (fun _ _ => iprop(False)) { stack := (callers ++ [caller_fr]) ++ [mkFr locs5' b2 b2_pre.length], state := .Enabled, unwind_payloads := up })) ⊢
          cfg_region_wp pc.env TermPost tid (fun _ _ => iprop(False)) { stack := (callers ++ [caller_fr]) ++ [frB2], state := .Enabled, unwind_payloads := up } := by
        iintro ⟨Hpb, Hdb, Hk⟩; rcases hb2_pre with rfl | rfl
        · iapply Hk $$ Hpb Hdb
        · iapply (live_wp_validate_local_ptr hwide pc.env TermPost tid (fun _ _ => iprop(False)) (callers ++ [caller_fr]) frB2 up _ t_box false boxTy pt_bx (.Ptr (ptr.widen none)) D_bx hbb2 rfl rfl hfbox (specMap_get_of_perm_sorted hsorted5' hperm5' (by simp)) hwf_box hd_bx)
          inext; isplitl [Hpb]; { iexact Hpb }; isplitl [Hdb]; { iexact Hdb }; iintro Hpb' Hdb'
          rw [show ({ frB2 with next_stmt := frB2.next_stmt + 1 } : StackFrame (BasicMem T)) = mkFr locs5' b2 [Statement.Validate (.Local t_box) false].length from rfl]
          iapply Hk $$ Hpb' Hdb'
      iapply hstep_b2_pre; isplitl [Hpt_bx]; { iexact Hpt_bx }; isplitl [Hslot Hheap_pts]; { dsimp only [D_bx]; iframe Hslot Hheap_pts }; iintro Hpt_bx Hdb
      -- [b2] StorageDead t_inn, StorageDead t_cnt, StorageLive t_raw, Call boxIntoRaw
      let frB2_sdI := mkFr locs5' b2 b2_pre.length
      have hperm5_I : List.Perm frB2_sdI.locals.entries ((t_inn, pt_inn) :: (t_box, pt_bx) :: (t_cnt, pt_c) :: [(ret, ret_ptr), (a0, p0)]) := hperm5'.trans (List.Perm.swap ..)
      have hrem5_I := specMap_remove_perm_of_sorted frB2_sdI.locals t_inn pt_inn hsorted5' (specMap_get_of_perm_sorted hsorted5' hperm5' (by simp))
      iapply (live_wp_storageDead_uninit pc.env TermPost tid (fun _ _ => iprop(False)) (callers ++ [caller_fr]) frB2_sdI up _ t_inn innerRawTy inSz inAl pt_inn (frB2_sdI.locals.remove t_inn).2 id_inn hbb2 (by rcases hb2_pre with rfl | rfl <;> simp [frB2_sdI, mkFr, SpecList.len]) (by rcases hb2_pre with rfl | rfl <;> rfl) hfinn hlay_raw (Prod.ext hrem5_I.1 rfl) rfl)
      inext; isplitl [Htok_inn]; { iexact Htok_inn }; isplitl [Hun_inn]; { iexact Hun_inn }
      let locs6 := (frB2_sdI.locals.remove t_inn).2
      have hsorted6 := hrem5_I.2.1
      have hperm6 : List.Perm locs6.entries ((t_cnt, pt_c) :: (t_box, pt_bx) :: [(ret, ret_ptr), (a0, p0)]) := ((hrem5_I.2.2.symm.trans hperm5_I).cons_inv).trans (List.Perm.swap ..)
      have hrem6_c := specMap_remove_perm_of_sorted locs6 t_cnt pt_c hsorted6 (specMap_get_of_perm_sorted hsorted6 hperm6 (by simp))
      let frB2_sdC := mkFr locs6 b2 (b2_pre.length + 1)
      iapply (live_wp_storageDead pc.env TermPost tid (fun _ _ => iprop(False)) (callers ++ [caller_fr]) frB2_sdC up _ t_cnt atomTy uSz uAl pt_c (locs6.remove t_cnt).2 id_c atomOneVal hbb2 (by rcases hb2_pre with rfl | rfl <;> simp [frB2_sdC, mkFr, SpecList.len]) (by rcases hb2_pre with rfl | rfl <;> rfl) hfcnt hlay_atom (Prod.ext hrem6_c.1 rfl) rfl)
      inext; isplitl [Htok_c]; { iexact Htok_c }; isplitl [Hpt_c]; { iexact Hpt_c }
      let locs7 := (locs6.remove t_cnt).2
      have hsorted7 := hrem6_c.2.1
      have hperm7 : List.Perm locs7.entries ((t_box, pt_bx) :: [(ret, ret_ptr), (a0, p0)]) := (hrem6_c.2.2.symm.trans hperm6).cons_inv
      have hnone_raw : locs7.get t_raw = none := specMap_get_none_of_perm_not_mem hsorted7 hperm7 fun v hm => by simp only [List.mem_cons, List.not_mem_nil, _root_.or_false, Prod.mk.injEq] at hm; rcases hm with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩; exact hne_raw.1 rfl; exact hne_raw.2.2.2.1 rfl; exact hne_raw.2.2.2.2 rfl
      let frB2_slR := mkFr locs7 b2 (b2_pre.length + 2)
      rw [show ({ frB2_sdC with locals := (locs6.remove t_cnt).2, next_stmt := frB2_sdC.next_stmt + 1 } : StackFrame (BasicMem T)) = frB2_slR from by dsimp only [frB2_sdC, frB2_slR, mkFr, locs7]; simp [Int.add_assoc]]
      let b2_suf : SpecList Statement := [.StorageDead t_inn, .StorageDead t_cnt, .StorageLive t_raw]
      have hne_b2r : (frB2_slR.next_stmt == SpecList.len (b2_pre ++ b2_suf)) = false := by
        rcases hb2_pre with rfl | rfl <;> simp [frB2_slR, mkFr, b2_suf, SpecList.len]
      have hst_b2r : SpecList.indexAtM (b2_pre ++ b2_suf) frB2_slR.next_stmt = .ret (.StorageLive t_raw) := by
        rcases hb2_pre with rfl | rfl <;> rfl
      iapply (live_wp_storageLive_fresh pc.env TermPost tid (fun _ _ => iprop(False)) (callers ++ [caller_fr]) frB2_slR up _ t_raw rawPtrTy (Target.ptrSize T) (Target.ptrAlign T) hbb2 hne_b2r hst_b2r hfraw hlay_rawp hnone_raw hsz_raw)
      inext; iintro %id_raw %ba_raw %_ Htok_raw Hun_raw
      let pt_raw : ThinPointer (BasicProvenance Unit) := { addr := ba_raw, provenance := some (id_raw, ()) }
      let locs8 := locs7.insertOnly t_raw pt_raw
      let frB2_call := mkFr locs8 b2 (b2_pre.length + 3)
      rw [show ({ frB2_slR with locals := frB2_slR.locals.insertOnly t_raw pt_raw, next_stmt := frB2_slR.next_stmt + 1 } : StackFrame (BasicMem T)) = frB2_call from by dsimp only [frB2_slR, frB2_call, mkFr, locs8]; simp [Int.add_assoc]]
      have hsorted8 := specMapSorted_insertOnly locs7 t_raw pt_raw hsorted7
      have hperm8 : List.Perm locs8.entries ((t_raw, pt_raw) :: (t_box, pt_bx) :: [(ret, ret_ptr), (a0, p0)]) := (LLBC.specMap_perm_insertOnly_of_get_none locs7 t_raw pt_raw hnone_raw).trans (List.Perm.cons _ hperm7)
      have hlen_b2c : (frB2_call.next_stmt == SpecList.len (b2_pre ++ b2_suf)) = true := by
        rcases hb2_pre with rfl | rfl <;> simp [frB2_call, mkFr, b2_suf, SpecList.len]
      have htm_b2c : (Terminator.Call (.Constant (.FnPointer boxIntoRawName) (.Ptr .FnPtr)) callee_fr.func.calling_convention [.InPlace (.Local t_box)] (.Local t_raw) (some b_ret) ub3) =
          (.Call (.Constant (.FnPointer boxIntoRawName) (.Ptr .FnPtr)) callee_fr.func.calling_convention [.InPlace (.Local t_box)] (.Local t_raw) (some b_ret) ub3) := rfl
      iapply (arc_step_call1_ptr hwide pc.env TermPost tid (fun _ _ => iprop(False)) (callers ++ [caller_fr]) frB2_call up _ boxIntoRawName callee_fr.func.calling_convention t_box t_raw b_ret ub3 boxIntoRawFn brPtr c_br pt_bx pt_raw boxTy boxTy rawPtrTy (.Ptr (ptr.widen none)) D_bx iprop(emp) iprop(emp)
        (fun args => iprop(⌜args = [(.Ptr (ptr.widen none), boxTy)]⌝ ∗ stackSlotTok T aid .Heap ptr.addr inSz inAl ∗ live_place_pts T pc.env { ptr := ptr.widen none, aligned := true } (.own 1) (.Tuple (if L.countIdx = 0 then [atomOneVal, mv_in] else [mv_in, atomOneVal])) innerRawTy))
        (fun rv => iprop(⌜rv = .Ptr (ptr.widen none)⌝ ∗ stackSlotTok T aid .Heap ptr.addr inSz inAl ∗ live_place_pts T pc.env { ptr := ptr.widen none, aligned := true } (.own 1) (.Tuple (if L.countIdx = 0 then [atomOneVal, mv_in] else [mv_in, atomOneVal])) innerRawTy))
        hbb2 hlen_b2c htm_b2c hfbox (specMap_get_of_perm_sorted hsorted8 hperm8 (by simp)) hwf_box hd_bx hfraw (specMap_get_of_perm_sorted hsorted8 hperm8 (by simp)) hBrPtr hBrFrom hBrWf hBrLoc hBrConv hBrRet hBrArgs hBrA0 hcompat_raw hcompat_box (by iintro ⟨_, Hd⟩; isplitl [Hd]; { isplitr; { ipureintro; rfl }; dsimp only [D_bx]; iexact Hd }; itrivial))
      inext; isplitl [Hun_raw]; { iexact Hun_raw }; isplitl [Hpt_bx]; { iexact Hpt_bx }; isplitl [Hdb]; { iexact Hdb }; isplitr; { itrivial }; isplitr; { iapply hBrSpec aid ptr }
      iintro %rv_br _ ⟨%hrv_br, Hslot, Hheap_pts⟩ Hpt_raw Hun_bx; subst hrv_br
      -- [b_ret] optional Validate t_raw, StorageDead t_box, Assign ret := Tuple [.Load t_raw], opt Validate ret, StorageDead t_raw, Return
      let frR := mkFr locs8 b_ret 0
      have hjbR : frB2_call.jumpToBlock b_ret = frR := rfl
      rw [hjbR]
      icases live_place_pts_extract_val_valid pc.env { ptr := pt_raw.widen none, aligned := true } (.own 1) (.Ptr (ptr.widen none)) rawPtrTy $$ Hpt_raw with ⟨Hpt_raw, #Hv_rp⟩
      have hd_rp : (val_valid T pc.env (.Ptr (ptr.widen none)) rawPtrTy : IProp GF) ⊢@{IProp GF}
          WPi (embedLangStep tid (pc.env.checkValueDerefLang (.Ptr (ptr.widen none)) rawPtrTy).run) @> langH T (threadWP pc.env TermPost) NoErrPost; ⊤ {{ fun () => val_valid T pc.env (.Ptr (ptr.widen none)) rawPtrTy }} := by
        iintro #Hv; ihave Hdf := iwp_checkValueDerefLang_of_noSafePtrs (threadWP pc.env TermPost) NoErrPost tid (Ms := ⊤) pc.env (.Ptr (ptr.widen none)) rawPtrTy hno_raw $$ Hv; iapply wpi_wand $$ Hdf; iintro %_ _; iexact Hv
      have hstep_r_pre : (live_place_pts T pc.env { ptr := pt_raw.widen none, aligned := true } (.own 1) (.Ptr (ptr.widen none)) rawPtrTy ∗
          val_valid T pc.env (.Ptr (ptr.widen none)) rawPtrTy ∗
          (live_place_pts T pc.env { ptr := pt_raw.widen none, aligned := true } (.own 1) (.Ptr (ptr.widen none)) rawPtrTy -∗
            cfg_region_wp pc.env TermPost tid (fun _ _ => iprop(False)) { stack := (callers ++ [caller_fr]) ++ [mkFr locs8 b_ret bret_pre.length], state := .Enabled, unwind_payloads := up })) ⊢
          cfg_region_wp pc.env TermPost tid (fun _ _ => iprop(False)) { stack := (callers ++ [caller_fr]) ++ [frR], state := .Enabled, unwind_payloads := up } := by
        iintro ⟨Hp, #Hv, Hk⟩; rcases hbret_pre with rfl | rfl
        · iapply Hk $$ Hp
        · iapply (live_wp_validate_local_ptr hwide pc.env TermPost tid (fun _ _ => iprop(False)) (callers ++ [caller_fr]) frR up _ t_raw false rawPtrTy pt_raw (.Ptr (ptr.widen none)) (val_valid T pc.env (.Ptr (ptr.widen none)) rawPtrTy) hbbRet rfl rfl hfraw (specMap_get_of_perm_sorted hsorted8 hperm8 (by simp)) hwf_raw hd_rp)
          inext; isplitl [Hp]; { iexact Hp }; isplitr; { iexact Hv }; iintro Hp' _
          rw [show ({ frR with next_stmt := frR.next_stmt + 1 } : StackFrame (BasicMem T)) = mkFr locs8 b_ret [Statement.Validate (.Local t_raw) false].length from rfl]
          iapply Hk $$ Hp'
      iapply hstep_r_pre; isplitl [Hpt_raw]; { iexact Hpt_raw }; isplitr; { iexact Hv_rp }; iintro Hpt_raw
      let frR_sdB := mkFr locs8 b_ret bret_pre.length
      have hperm8_B : List.Perm frR_sdB.locals.entries ((t_box, pt_bx) :: (t_raw, pt_raw) :: [(ret, ret_ptr), (a0, p0)]) := hperm8.trans (List.Perm.swap ..)
      have hrem8_B := specMap_remove_perm_of_sorted frR_sdB.locals t_box pt_bx hsorted8 (specMap_get_of_perm_sorted hsorted8 hperm8 (by simp))
      iapply (live_wp_storageDead_uninit pc.env TermPost tid (fun _ _ => iprop(False)) (callers ++ [caller_fr]) frR_sdB up _ t_box boxTy (Target.ptrSize T) (Target.ptrAlign T) pt_bx (frR_sdB.locals.remove t_box).2 id_bx hbbRet (by rcases hbret_pre with rfl | rfl <;> cases retagRet <;> simp [frR_sdB, mkFr, SpecList.len]) (by rcases hbret_pre with rfl | rfl <;> cases retagRet <;> rfl) hfbox hlay_box (Prod.ext hrem8_B.1 rfl) rfl)
      inext; isplitl [Htok_bx]; { iexact Htok_bx }; isplitl [Hun_bx]; { iexact Hun_bx }
      let locs9 := (frR_sdB.locals.remove t_box).2
      have hsorted9 := hrem8_B.2.1
      have hperm9 : List.Perm locs9.entries ((t_raw, pt_raw) :: [(ret, ret_ptr), (a0, p0)]) := (hrem8_B.2.2.symm.trans hperm8_B).cons_inv
      let frR_ass := mkFr locs9 b_ret (bret_pre.length + 1)
      iapply (arc_step_assign_tuple1_uninit hwide pc.env TermPost tid (fun _ _ => iprop(False)) (callers ++ [caller_fr]) frR_ass up _ ret t_raw rawPtrTy arcSem.resolvedTy.ty (arcTupleHead T) ret_ptr pt_raw (.own 1) (.Ptr (ptr.widen none)) (val_valid T pc.env (.Ptr (ptr.widen none)) rawPtrTy)
        harc_ty hbbRet (by rcases hbret_pre with rfl | rfl <;> cases retagRet <;> simp [frR_ass, mkFr, SpecList.len]) (by rcases hbret_pre with rfl | rfl <;> cases retagRet <;> rfl) hfret (specMap_get_of_perm_sorted hsorted9 hperm9 (by simp)) hfraw (specMap_get_of_perm_sorted hsorted9 hperm9 (by simp)) hwf_ret hwf_raw hd_rp)
      inext; isplitl [Hun_ret]; { iexact Hun_ret }; isplitl [Hpt_raw]; { iexact Hpt_raw }; isplitr; { iexact Hv_rp }; iintro Hpret Hpt_raw _
      -- Materialize `arcRel.hiOwnVal γt x (br.mkMrVal ptr)` via `arc_hi_new_of_heap_inner`!
      have hptrValid : RawPtrValid T pc.env .None (ptr.widen none) := by refine ⟨hptr_inb0, trivial⟩
      have haligned_in : ∀ f ∈ L.sizedFields, ∀ fsz fal, f.2.layout? T = some (.Sized fsz fal) →
          fal.isAligned (ptr.addr + f.1.bytes) = true := haligned_fields ptr hptr_al
      ihave Hheap_lin := hInnerBridge pc.env { ptr := ptr.widen none, aligned := true } (.own 1) atomOneVal 1 rfl rfl $$ Hheap_pts
      iapply cfg_region_wp_fupd
      imod (arc_hi_new_of_heap_inner H_T L arcSem br γt ptr aid x mv_in (E := ⊤) (F := F_all)
          CoPset.subseteq_top hptr_prov hptr_pos (hinnerAl ▸ hptr_al) (hinnerSz ▸ hptr_inb_sz) hptrValid hwf_linner haligned_in hdata_eq hsized h1Rep) $$
          [Hslot Hheap_lin Hhi Hpool] with ⟨Harc_hi, Hpool'⟩
      · rw [hinnerSz, hinnerAl]; dsimp only [ArcInnerLayout.innerPlace]; iframe Hslot Hheap_lin Hhi Hpool
      imodintro
      have hd_arc : (arcHiTyRelWithSem H_T L arcSem br).hiOwnVal γt x (br.mkMrVal ptr) ⊢@{IProp GF}
          WPi (embedLangStep tid (pc.env.checkValueDerefLang (br.mkMrVal ptr) arcSem.resolvedTy.ty).run) @>
            langH T (threadWP pc.env TermPost) NoErrPost; ⊤
            {{ fun () => (arcHiTyRelWithSem H_T L arcSem br).hiOwnVal γt x (br.mkMrVal ptr) }} :=
        (arcHiTyRelWithSem H_T L arcSem br).hiOwnVal_check_deref (threadWP pc.env TermPost) ⊤ tid γt x (br.mkMrVal ptr)
      irevert Hpret; rw [← hmr ptr]; iintro Hpret
      let preRet : SpecList Statement := bret_pre ++ [.StorageDead t_box, .Assign (.Local ret) (.Tuple [.Load (.Local t_raw)] arcSem.resolvedTy.ty)]
      let frR_val := mkFr locs9 b_ret preRet.length
      rw [show ({ frR_ass with next_stmt := frR_ass.next_stmt + 1 } : StackFrame (BasicMem T)) = frR_val from by dsimp only [frR_ass, frR_val, mkFr, preRet]; rcases hbret_pre with rfl | rfl <;> simp]
      iapply (arc_opt_validate_local_ptr hwide pc.env TermPost tid (fun _ _ => iprop(False)) (callers ++ [caller_fr])
        frR_val up retagRet preRet [.StorageDead t_raw] .Return .Regular
        ret arcSem.resolvedTy.ty ret_ptr (br.mkMrVal ptr) ((arcHiTyRelWithSem H_T L arcSem br).hiOwnVal γt x (br.mkMrVal ptr))
        (by dsimp only [frR_val, mkFr, preRet]; rcases hbret_pre with rfl | rfl <;> simpa [List.append_assoc] using hbbRet)
        rfl hfret (specMap_get_of_perm_sorted hsorted9 hperm9 (by simp)) hwf_ret hd_arc)
      isplitl [Hpret]; { iexact Hpret }; isplitl [Harc_hi]; { iexact Harc_hi }; iintro Hpret Harc_hi
      let frR_sdR := mkFr locs9 b_ret (preRet.length + if retagRet then 1 else 0)
      rw [show ({ frR_val with next_stmt := ↑preRet.length + if retagRet then 1 else 0 } : StackFrame (BasicMem T)) = frR_sdR from rfl]
      have hrem9_R := specMap_remove_perm_of_sorted locs9 t_raw pt_raw hsorted9 (specMap_get_of_perm_sorted hsorted9 hperm9 (by simp))
      iapply (live_wp_storageDead pc.env TermPost tid (fun _ _ => iprop(False)) (callers ++ [caller_fr]) frR_sdR up _ t_raw rawPtrTy (Target.ptrSize T) (Target.ptrAlign T) pt_raw (locs9.remove t_raw).2 id_raw (.Ptr (ptr.widen none))
        hbbRet (by dsimp only [frR_sdR, mkFr, preRet]; rcases hbret_pre with rfl | rfl <;> cases retagRet <;> simp [SpecList.len])
        (by dsimp only [frR_sdR, mkFr, preRet]; rcases hbret_pre with rfl | rfl <;> cases retagRet <;> rfl) hfraw hlay_rawp (Prod.ext hrem9_R.1 rfl) rfl)
      inext; isplitl [Htok_raw]; { iexact Htok_raw }; isplitl [Hpt_raw]; { iexact Hpt_raw }
      let frEnd := mkFr (locs9.remove t_raw).2 b_ret (preRet.length + (if retagRet then 1 else 0) + 1)
      rw [show ({ frR_sdR with locals := (locs9.remove t_raw).2, next_stmt := frR_sdR.next_stmt + 1 } : StackFrame (BasicMem T)) = frEnd from by rcases hbret_pre with rfl | rfl <;> cases retagRet <;> rfl]
      have hsorted_end := hrem9_R.2.1
      have hperm_end : List.Perm frEnd.locals.entries ((frEnd.func.ret, ret_ptr) :: [(a0, p0)]) := by
        dsimp only [frEnd, mkFr]; rw [hret]; exact (hrem9_R.2.2.symm.trans hperm9).cons_inv
      have hrl_end : frEnd.func.locals.get frEnd.func.ret = some arcSem.resolvedTy.ty := by
        dsimp only [frEnd, mkFr]; rw [hret]; exact hfret
      have hloc_end : frEnd.locals.get frEnd.func.ret = some ret_ptr := specMap_get_of_perm_sorted hsorted_end hperm_end (by simp)
      rw [show ({ stack := callers ++ [caller_fr] ++ [frEnd], state := .Enabled, unwind_payloads := up } : Thread (BasicMem T)) = { stack := callers ++ [caller_fr, frEnd], state := .Enabled, unwind_payloads := up } by simp [List.append_assoc]]
      iapply (arc_wp_return_ptr_live hwide pc.env TermPost tid (fun _ _ => iprop(False)) caller_fr frEnd callers up _ nb ub caller_ret_ptr ret_ptr arcSem.resolvedTy.ty (br.mkMrVal ptr) id_ret (Target.ptrSize T) (Target.ptrAlign T) [(a0, p0)] ((arcHiTyRelWithSem H_T L arcSem br).hiOwnVal γt x (br.mkMrVal ptr))
        hbbRet (by dsimp only [frEnd, mkFr, preRet]; rcases hbret_pre with rfl | rfl <;> cases retagRet <;> simp [SpecList.len]) rfl rfl hrl_end hloc_end hperm_end hprov_ret harc_lay hwf_ret hd_arc)
      isplitl [Harc_hi]; { iexact Harc_hi }; isplitl [Htok_ret]; { iexact Htok_ret }; isplitl [Hpret]; { iexact Hpret }
      isplitl [Htok0 Hp0]
      · dsimp only [listSep]; isplitl [Htok0 Hp0]
        · iapply (live_local_slot_res_of_pts pc.env frEnd.func a0 p0 id0 a0Sz a0Al mv_in H_T.semInterp.resolvedTy.ty hfa0 hlay_a0 hprov0)
          iframe Htok0 Hp0
        · itrivial
      isplitl [HdstU]; { iexact HdstU }; iintro Harc_hi Hcaller_pts; iapply threadWP_to_cfg_region_wp
      iapply Hcont $$ [] [Harc_hi Hpool'] Hcaller_pts; · ipureintro; exact Thread.jumpToBlock_append_singleton callers caller_fr .Enabled up nb
      · iframe Harc_hi Hpool'
    · iintro %bb %th' _ Hfalse; iexfalso; iexact Hfalse
  · simp at hlen2

/-- `wpWith`-coupled `lfn_wp` for `alloc::sync::Arc<T>::new(data) -> Arc<T>` when
    `arcLayoutValid T L = true` (combining `arcNew_lfn_wp` + `arcNew_wp_lfn_wp_of_spec`). -/
theorem arcNew_wp_lfn_wp (hwide : Target.WidePtrWf T)
    (H_T : HiTyRel T GF Eff₀ pc) (L : ArcInnerLayout T)
    (arcSem : SemTyInterp T GF pc) (br : ArcPtrBridge pc arcSem)
    {Eff : _root_.ITree.Effect.{0}} (MSpecs : MagicSpecs GF Eff)
    (TermPost : TerminationInfo → IProp GF) (Φ : H_T.HiTy → IProp GF)
    (func atomicNewFn boxNewFn boxIntoRawFn : Function)
    (atomicNewName boxNewName boxIntoRawName : FnName)
    (ret a0 t_one t_cnt t_inn t_box t_raw c_an c_bn c_br : LocalName)
    (b0 b1 b2 b_ret : BbName) (ub1 ub2 ub3 : Option BbName)
    (b1_pre b2_pre bret_pre : List Statement) (retagRet : Bool)
    (atomTy innerRawTy boxTy rawPtrTy : Ty) (boxPointee : PointeeInfo)
    (atomOneVal : MrValue) (inSz uSz : Size) (inAl uAl : Align)
    (inFs : SpecList (Offset × Ty)) (inHead : TupleHeadLayout)
    (x : H_T.HiTy) (mv_in : MrValue)
    (hvalid : arcLayoutValid T L = true)
    (hdata_eq : L.dataTy = H_T.semInterp.resolvedTy.ty)
    (hsized : H_T.semInterp.resolvedTy.pointee.layout.isSized = true)
    (h1Rep : (IntType.usizeTy T).canRepresent 1 = true)
    (hinnerSz : L.innerSize = inSz) (hinnerAl : L.innerAlign = inAl)
    (hinRaw : innerRawTy = .Tuple inFs inHead none)
    (hinFs : inFs = if L.countIdx = 0 then [(L.countOff, atomTy), (L.dataOff, H_T.semInterp.resolvedTy.ty)]
      else [(L.dataOff, H_T.semInterp.resolvedTy.ty), (L.countOff, atomTy)])
    (hlay_in : L.innerTy.layout? T = some (.Sized inSz inAl))
    (hlay_raw : innerRawTy.layout? T = some (.Sized inSz inAl))
    (hlay_u : (Ty.Int (IntType.usizeTy T)).layout? T = some (.Sized uSz uAl))
    (hlay_atom : atomTy.layout? T = some (.Sized uSz uAl))
    (hbox : boxTy = stdBoxTy boxPointee) (hbx_lay : boxPointee.layout = .Sized inSz inAl) (hbx_inh : boxPointee.inhabited = true)
    (hwf_linner : L.innerTy.Wf T pc.env.prog)
    (haligned_fields : ∀ ptr : MrThinPtr, inAl.isAligned ptr.addr = true →
      ∀ f ∈ L.sizedFields, ∀ fsz fal, f.2.layout? T = some (.Sized fsz fal) →
        fal.isAligned (ptr.addr + f.1.bytes) = true)
    (hraw_ty : rawPtrTy = .Ptr (.Raw .None))
    (harc_ty : arcSem.resolvedTy.ty = .Tuple [(Size.ZERO, rawPtrTy)] (arcTupleHead T) none)
    (harc_lay : arcSem.resolvedTy.ty.layout? T = some (.Sized (Target.ptrSize T) (Target.ptrAlign T)))
    (hmr : ∀ ptr : MrThinPtr, br.mkMrVal ptr = .Tuple [.Ptr (ptr.widen none)])
    (hno_atom : atomTy.hasNoSafePtrs = true)
    (hno_u : (Ty.Int (IntType.usizeTy T)).hasNoSafePtrs = true) (hno_raw : rawPtrTy.hasNoSafePtrs = true)
    (hcompat_u : checkAbiCompatibility (.Int (IntType.usizeTy T)) (.Int (IntType.usizeTy T)) = .ret true)
    (hcompat_atom : checkAbiCompatibility atomTy atomTy = .ret true)
    (hcompat_inn : checkAbiCompatibility innerRawTy innerRawTy = .ret true)
    (hcompat_box : checkAbiCompatibility boxTy boxTy = .ret true)
    (hcompat_raw : checkAbiCompatibility rawPtrTy rawPtrTy = .ret true)
    (hval_inn : val_valid T pc.env atomOneVal atomTy ∗ val_valid T pc.env mv_in H_T.semInterp.resolvedTy.ty ⊢@{IProp GF}
      val_valid T pc.env (.Tuple (if L.countIdx = 0 then [atomOneVal, mv_in] else [mv_in, atomOneVal])) innerRawTy)
    (hInnerBridge : ∀ (env : GlobalEnv (BasicMem T)) (p : MrPlace) (dq : DFrac) (n_val : MrValue) (n : Int),
      n_val = atomOneVal → n = 1 →
      live_place_pts T env p dq (.Tuple (if L.countIdx = 0 then [n_val, mv_in] else [mv_in, n_val])) innerRawTy ⊢@{IProp GF}
      live_place_pts T env p dq (.Tuple (if L.countIdx = 0 then [.Int n, mv_in] else [mv_in, .Int n])) L.innerTy)
    (hwf : func.Wf T pc.env.prog) (hargs : func.args = [a0]) (hret : func.ret = ret) (hstart : func.start = b0)
    (hnd : [ret, a0, t_one, t_cnt, t_inn, t_box, t_raw].Nodup)
    (hfret : func.locals.get ret = some arcSem.resolvedTy.ty) (hfa0 : func.locals.get a0 = some H_T.semInterp.resolvedTy.ty)
    (hf1 : func.locals.get t_one = some (.Int (IntType.usizeTy T))) (hfcnt : func.locals.get t_cnt = some atomTy)
    (hfinn : func.locals.get t_inn = some innerRawTy) (hfbox : func.locals.get t_box = some boxTy)
    (hfraw : func.locals.get t_raw = some rawPtrTy)
    (hbb0 : func.blocks.get b0 = some ⟨[.Validate (.Local a0) true, .StorageLive t_one,
      .Assign (.Local t_one) (.Constant (.Int 1) (.Int (IntType.usizeTy T))), .StorageLive t_cnt],
      .Call (.Constant (.FnPointer atomicNewName) (.Ptr .FnPtr)) func.calling_convention [.InPlace (.Local t_one)] (.Local t_cnt) (some b1) ub1, .Regular⟩)
    (hbb1 : func.blocks.get b1 = some ⟨b1_pre ++ [.StorageDead t_one, .StorageLive t_inn,
      .Assign (.Local t_inn) (.Tuple (if L.countIdx = 0 then [.Load (.Local t_cnt), .Load (.Local a0)] else [.Load (.Local a0), .Load (.Local t_cnt)]) innerRawTy),
      .StorageLive t_box],
      .Call (.Constant (.FnPointer boxNewName) (.Ptr .FnPtr)) func.calling_convention [.InPlace (.Local t_inn)] (.Local t_box) (some b2) ub2, .Regular⟩)
    (hb1_pre : b1_pre = [] ∨ b1_pre = [.Validate (.Local t_cnt) false])
    (hbb2 : func.blocks.get b2 = some ⟨b2_pre ++ [.StorageDead t_inn, .StorageDead t_cnt, .StorageLive t_raw],
      .Call (.Constant (.FnPointer boxIntoRawName) (.Ptr .FnPtr)) func.calling_convention [.InPlace (.Local t_box)] (.Local t_raw) (some b_ret) ub3, .Regular⟩)
    (hb2_pre : b2_pre = [] ∨ b2_pre = [.Validate (.Local t_box) false])
    (hbbRet : func.blocks.get b_ret = some ⟨bret_pre ++ [.StorageDead t_box,
      .Assign (.Local ret) (.Tuple [.Load (.Local t_raw)] arcSem.resolvedTy.ty)] ++
      (if retagRet then [.Validate (.Local ret) false] else []) ++ [.StorageDead t_raw], .Return, .Regular⟩)
    (hbret_pre : bret_pre = [] ∨ bret_pre = [.Validate (.Local t_raw) false])
    (anPtr bnPtr brPtr : ThinPointer (BasicProvenance Unit))
    (hAnPtr : pc.env.fn_ptrs.get atomicNewName = some anPtr) (hAnFrom : (pc.env.fnFromPtr (.Ptr (anPtr.widen none))).run = .ret (.ok atomicNewFn))
    (hAnWf : Function.Wf T atomicNewFn pc.env.prog) (hAnLoc : atomicNewFn.localsValidSize T = true) (hAnConv : func.calling_convention = atomicNewFn.calling_convention)
    (hAnRet : atomicNewFn.locals.get atomicNewFn.ret = some atomTy) (hAnArgs : atomicNewFn.args = [c_an]) (hAnA0 : atomicNewFn.locals.get c_an = some (.Int (IntType.usizeTy T)))
    (hBnPtr : pc.env.fn_ptrs.get boxNewName = some bnPtr) (hBnFrom : (pc.env.fnFromPtr (.Ptr (bnPtr.widen none))).run = .ret (.ok boxNewFn))
    (hBnWf : Function.Wf T boxNewFn pc.env.prog) (hBnLoc : boxNewFn.localsValidSize T = true) (hBnConv : func.calling_convention = boxNewFn.calling_convention)
    (hBnRet : boxNewFn.locals.get boxNewFn.ret = some boxTy) (hBnArgs : boxNewFn.args = [c_bn]) (hBnA0 : boxNewFn.locals.get c_bn = some innerRawTy)
    (hBrPtr : pc.env.fn_ptrs.get boxIntoRawName = some brPtr) (hBrFrom : (pc.env.fnFromPtr (.Ptr (brPtr.widen none))).run = .ret (.ok boxIntoRawFn))
    (hBrWf : Function.Wf T boxIntoRawFn pc.env.prog) (hBrLoc : boxIntoRawFn.localsValidSize T = true) (hBrConv : func.calling_convention = boxIntoRawFn.calling_convention)
    (hBrRet : boxIntoRawFn.locals.get boxIntoRawFn.ret = some rawPtrTy) (hBrArgs : boxIntoRawFn.args = [c_br]) (hBrA0 : boxIntoRawFn.locals.get c_br = some boxTy)
    (hAnSpec : ⊢@{IProp GF} live_fn_spec pc.env TermPost atomicNewFn
      (fun args => iprop(⌜args = [(.Int 1, .Int (IntType.usizeTy T))]⌝))
      (fun rv => iprop(⌜rv = atomOneVal⌝)))
    (hBnSpec : ⊢@{IProp GF} live_fn_spec pc.env TermPost boxNewFn
      (fun args => iprop(⌜args = [(.Tuple (if L.countIdx = 0 then [atomOneVal, mv_in] else [mv_in, atomOneVal]), innerRawTy)]⌝))
      (fun rv => iprop(∃ (aid : AllocId) (ptr : MrThinPtr),
        ⌜rv = .Ptr (ptr.widen none) ∧ ptr.addr > 0 ∧ inAl.isAligned ptr.addr = true ∧
          SpecInt.inBounds (ptr.addr + inSz.bytes) .Unsigned (Target.ptrSize T) = true ∧
          SpecInt.inBounds ptr.addr .Unsigned (Target.ptrSize T) = true ∧
          ptr.provenance = some (aid, ())⌝ ∗
        stackSlotTok T aid .Heap ptr.addr inSz inAl ∗
        live_place_pts T pc.env { ptr := ptr.widen none, aligned := true } (.own 1)
          (.Tuple (if L.countIdx = 0 then [atomOneVal, mv_in] else [mv_in, atomOneVal])) innerRawTy)))
    (hBrSpec : ∀ (aid : AllocId) (ptr : MrThinPtr),
      ⊢@{IProp GF} live_fn_spec pc.env TermPost boxIntoRawFn
        (fun args => iprop(⌜args = [(.Ptr (ptr.widen none), boxTy)]⌝ ∗
          stackSlotTok T aid .Heap ptr.addr inSz inAl ∗
          live_place_pts T pc.env { ptr := ptr.widen none, aligned := true } (.own 1)
            (.Tuple (if L.countIdx = 0 then [atomOneVal, mv_in] else [mv_in, atomOneVal])) innerRawTy))
        (fun rv => iprop(⌜rv = .Ptr (ptr.widen none)⌝ ∗
          stackSlotTok T aid .Heap ptr.addr inSz inAl ∗
          live_place_pts T pc.env { ptr := ptr.widen none, aligned := true } (.own 1)
            (.Tuple (if L.countIdx = 0 then [atomOneVal, mv_in] else [mv_in, atomOneVal])) innerRawTy))) :
    ⊢@{IProp GF} lfn_wp pc TermPost func (arcNewWpSpec H_T L arcSem br MSpecs TermPost Φ x mv_in) := by
  iapply (arcNew_wp_lfn_wp_of_spec H_T L arcSem br MSpecs TermPost func Φ x mv_in hvalid)
  exact arcNew_lfn_wp hwide H_T L arcSem br TermPost func atomicNewFn boxNewFn boxIntoRawFn atomicNewName boxNewName boxIntoRawName
    ret a0 t_one t_cnt t_inn t_box t_raw c_an c_bn c_br b0 b1 b2 b_ret ub1 ub2 ub3 b1_pre b2_pre bret_pre retagRet
    atomTy innerRawTy boxTy rawPtrTy boxPointee atomOneVal inSz uSz inAl uAl inFs inHead x mv_in
    hdata_eq hsized h1Rep hinnerSz hinnerAl hinRaw hinFs hlay_in hlay_raw hlay_u hlay_atom
    hbox hbx_lay hbx_inh hwf_linner haligned_fields hraw_ty harc_ty harc_lay hmr hno_atom hno_u hno_raw
    hcompat_u hcompat_atom hcompat_inn hcompat_box hcompat_raw hval_inn hInnerBridge
    hwf hargs hret hstart hnd hfret hfa0 hf1 hfcnt hfinn hfbox hfraw hbb0 hbb1 hb1_pre hbb2 hb2_pre hbbRet hbret_pre
    anPtr bnPtr brPtr hAnPtr hAnFrom hAnWf hAnLoc hAnConv hAnRet hAnArgs hAnA0
    hBnPtr hBnFrom hBnWf hBnLoc hBnConv hBnRet hBnArgs hBnA0 hBrPtr hBrFrom hBrWf hBrLoc hBrConv hBrRet hBrArgs hBrA0
    hAnSpec hBnSpec hBrSpec

/-! ### 3.2 `<Arc<T> as Clone>::clone` (`[HiSend H_T] [HiSync H_T]`, with `MAX_REFCOUNT` `TermPost .Abort` Guard) -/

/-- Direct `arcHiTyRelWithSem`-returning `LFnSpec` for `<Arc<T> as Clone>::clone(&self) -> Arc<T>`
    with explicit `(p : MrPlace)` parameter and `TermPost .Abort` for the cold `MAX_REFCOUNT` overflow guard. -/
noncomputable def arcCloneSpec (H_T : HiTyRel T GF Eff₀ pc) (L : ArcInnerLayout T)
    (arcSem : SemTyInterp T GF pc) (br : ArcPtrBridge pc arcSem)
    (arcPt : PointeeInfo) (TermPost : TerminationInfo → IProp GF)
    (p : MrPlace) (q : Qp) (x : H_T.HiTy) (w : ArcShrWit H_T.ShrWit) (u : LLBCVal) : LFnSpec GF :=
  arcUnsyncLFnSpec
    (fun γt args => iprop(
      ⌜args = [(.Ptr p.ptr, .Ptr (.Ref .Immutable arcPt))] ∧
        p.aligned = true ∧ p.ptr.metadata = none⌝ ∗
      (arcHiTyRelWithSem H_T L arcSem br).shrHiPlace γt q p x w u ∗
      live_place_inbounds T p (Target.ptrSize T) ∗
      TermPost .Abort))
    (fun γt rv => iprop(
      ⌜rv = br.mkMrVal w.ptr⌝ ∗
      (arcHiTyRelWithSem H_T L arcSem br).hiOwnVal γt x rv ∗
      (arcHiTyRelWithSem H_T L arcSem br).shrHiPlace γt q p x w u ∗
      live_place_inbounds T p (Target.ptrSize T)))

/-- `wpWith`-coupled `LFnSpec` for `<Arc<T> as Clone>::clone(&self) -> Arc<T>` over `arc_clone_itree`. -/
noncomputable def arcCloneWpSpec (H_T : HiTyRel T GF Eff₀ pc) (L : ArcInnerLayout T)
    (arcSem : SemTyInterp T GF pc) (br : ArcPtrBridge pc arcSem)
    (arcPt : PointeeInfo) {Eff : _root_.ITree.Effect.{0}} (MSpecs : MagicSpecs GF Eff)
    (TermPost : TerminationInfo → IProp GF) (Φ : H_T.HiTy → IProp GF)
    (p : MrPlace) (q : Qp) (x : H_T.HiTy) (w : ArcShrWit H_T.ShrWit) (u : LLBCVal) : LFnSpec GF :=
  arcUnsyncLFnSpec
    (fun γt args => iprop(
      ⌜args = [(.Ptr p.ptr, .Ptr (.Ref .Immutable arcPt))] ∧
        p.aligned = true ∧ p.ptr.metadata = none⌝ ∗
      (arcHiTyRelWithSem H_T L arcSem br).shrHiPlace γt q p x w u ∗
      live_place_inbounds T p (Target.ptrSize T) ∗
      wpWith MSpecs ⊤ TermPost (arc_clone_itree (Eff := Eff) x) Φ ∗
      TermPost .Abort))
    (fun γt rv => iprop(
      ⌜rv = br.mkMrVal w.ptr⌝ ∗
      (arcHiTyRelWithSem H_T L arcSem br).hiOwnVal γt x rv ∗
      (arcHiTyRelWithSem H_T L arcSem br).shrHiPlace γt q p x w u ∗
      live_place_inbounds T p (Target.ptrSize T) ∗
      Φ x))

/-- Lift `arcCloneSpec` to `arcCloneWpSpec` via `arc_lfn_wp_frame_fupd`. -/
theorem arcClone_wp_lfn_wp_of_spec (H_T : HiTyRel T GF Eff₀ pc) (L : ArcInnerLayout T)
    (arcSem : SemTyInterp T GF pc) (br : ArcPtrBridge pc arcSem)
    (arcPt : PointeeInfo) {Eff : _root_.ITree.Effect.{0}} (MSpecs : MagicSpecs GF Eff)
    (TermPost : TerminationInfo → IProp GF) (func : Function) (Φ : H_T.HiTy → IProp GF)
    (p : MrPlace) (q : Qp) (x : H_T.HiTy) (w : ArcShrWit H_T.ShrWit) (u : LLBCVal) :
    lfn_wp pc TermPost func (arcCloneSpec H_T L arcSem br arcPt TermPost p q x w u) ⊢@{IProp GF}
      lfn_wp pc TermPost func (arcCloneWpSpec H_T L arcSem br arcPt MSpecs TermPost Φ p q x w u) := by
  refine arc_lfn_wp_frame_fupd pc TermPost func
    (arcCloneSpec H_T L arcSem br arcPt TermPost p q x w u)
    (arcCloneWpSpec H_T L arcSem br arcPt MSpecs TermPost Φ p q x w u) (fun _ => Φ x) ?_ ?_
  · intro γt args; dsimp only [arcCloneWpSpec, arcCloneSpec, arcUnsyncLFnSpec]
    iintro ⟨⟨%ha, Hshr, Hinb, Hwp, Hterm⟩, Hpool⟩
    irevert Hwp; rw [arc_clone_itree, wpWith_pure]; iintro >HΦ; imodintro
    isplitl [Hshr Hinb Hterm Hpool]; { isplitr [Hpool]; { isplitr; { ipureintro; exact ha }; iframe Hshr Hinb Hterm }; iexact Hpool }; iexact HΦ
  · intro γt rv; dsimp only [arcCloneWpSpec, arcCloneSpec, arcUnsyncLFnSpec]
    iintro ⟨⟨⟨%hrv, Hown, Hshr, Hinb⟩, Hpool⟩, HΦ⟩
    imodintro; isplitr [Hpool]; { isplitr; { ipureintro; exact hrv }; iframe Hown Hshr Hinb HΦ }; iexact Hpool

/-- Atomic `fetch_add(1, Ordering::Relaxed)` step for `Arc::clone` over `arcShrRel` (`[HiSync H_T]`).
    - When `oldCount ≤ maxRefcount`: increments count and mints a fresh `arcOwnRel` (`arcRel.hiOwnVal`).
    - When `oldCount > maxRefcount`: closes read-only keeping `&self`'s `arcShrRel` intact for `.Intrinsic .Abort`. -/
theorem arc_hi_clone_atomicAdd_step
    (SpawnOblig : ThreadId → Thread (BasicMem T) → IProp GF)
    (TermPost : TerminationInfo → IProp GF) (tid : ThreadId)
    (self : Thread (BasicMem T))
    (H_T : HiTyRel T GF Eff₀ pc) [hsy : HiSync H_T]
    (L : ArcInnerLayout T) (arcSem : SemTyInterp T GF pc) (br : ArcPtrBridge pc arcSem)
    (γt : LLBCThreadId) (q : Qp) (x : H_T.HiTy) (w : ArcShrWit H_T.ShrWit) (u : LLBCVal)
    (ptrTy : Ty) (uSz : Size) (uAl atomAl : Align) (maxRefcount : Nat)
    (hlay : (Ty.Int (IntType.usizeTy T)).layout T = .ret (.Sized uSz uAl))
    (hab : Align.fromBytes uSz.bytes = some atomAl)
    (hmax : ¬ (uSz > Target.maxAtomicSize T))
    (hcnt_al : ∀ addr : Address, L.innerAlign.isAligned addr = true → atomAl.isAligned (addr + L.countOff.bytes) = true)
    (hcap : ∀ n : Nat, 1 ≤ n → (IntType.usizeTy T).canRepresent (Int.ofNat n) = true →
      (IntType.usizeTy T).canRepresent (Int.ofNat (n + 1)) = true) :
    arcShrRel H_T L arcSem br γt q x w u ⊢@{IProp GF}
      WPi (embedLangStep tid
        (self.evalIntrinsicLang pc.env (.AtomicFetchAndOp .Add)
          [(.Ptr ((L.countPtr w.ptr).widen none), ptrTy), (.Int 1, .Int (IntType.usizeTy T))]
          (.Int (IntType.usizeTy T))).run) @>
        langH T SpawnOblig TermPost; ⊤
        {{ res, ∃ oldCount : Nat,
          ⌜res = (.Int (Int.ofNat oldCount), self) ∧ 1 ≤ oldCount ∧
            (IntType.usizeTy T).canRepresent (Int.ofNat oldCount) = true⌝ ∗
          arcShrRel H_T L arcSem br γt q x w u ∗
          (if oldCount ≤ maxRefcount then
            arcOwnRel H_T L arcSem br γt x (br.mkVal w.ptr)
          else emp) }} := by
  iintro Hshr
  icases arc_shrRel_extract_meta H_T L arcSem br γt q x w u $$ Hshr with ⟨%⟨_, _, _, _, hw_al, _⟩, Hshr⟩
  have hal : atomAl.isAligned (L.countPtr w.ptr).addr = true := hcnt_al w.ptr.addr hw_al
  iapply (iwp_evalIntrinsic_atomicFetchAdd_live SpawnOblig TermPost tid self pc.env
    (L.countPtr w.ptr) ptrTy (IntType.usizeTy T) 1 uSz uAl atomAl hlay hab hmax hal)
  iexists ((⊤ \ ↑arcShrInvN) \ ↑(arcHiInvN w.γ))
  imod (arc_hi_clone_acc (Ms := ⊤) H_T L arcSem br γt q x w u
      (CoPset.subseteq_trans arcShrInvN_sub_syncN CoPset.subseteq_top)
      (arc_hiInvN_sub_top_diff w.γ)) $$ Hshr with ⟨%oldCount, %⟨hle1, hnRep⟩, Hcnt, Hcloses⟩
  have hsuccRep : (IntType.usizeTy T).canRepresent (Int.ofNat (oldCount + 1)) = true := hcap oldCount hle1 hnRep
  have heq_int : Int.ofNat oldCount + 1 = Int.ofNat (oldCount + 1) := by rw [Int.ofNat_eq_natCast, Int.ofNat_eq_natCast]; omega
  imodintro; iexists (Int.ofNat oldCount)
  isplitr; · ipureintro; rw [heq_int]; exact hsuccRep
  have hcp_eq : ({ ptr := (L.countPtr w.ptr).widen none, aligned := true } : MrPlace) = L.countPlace w.ptr := rfl
  rw [hcp_eq]
  isplitl [Hcnt]; · iexact Hcnt
  iintro Hcnt'
  ihave Hcnt'' := (show live_place_pts T pc.env (L.countPlace w.ptr) (.own 1)
      (.Int (Int.ofNat oldCount + 1)) (.Int (IntType.usizeTy T)) ⊢@{IProp GF}
      live_place_pts T pc.env (L.countPlace w.ptr) (.own 1)
      (.Int (Int.ofNat (oldCount + 1))) (.Int (IntType.usizeTy T)) from by rw [heq_int]) $$ Hcnt'
  ihave Hinc := BI.and_elim_r $$ Hcloses
  imod Hinc $$ %hsuccRep Hcnt'' with ⟨Hshr', Hown'⟩
  imodintro; iexists oldCount
  isplitr; · ipureintro; exact ⟨rfl, hle1, hnRep⟩
  isplitl [Hshr']; · iexact Hshr'
  split
  · iexact Hown'
  · itrivial

omit [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF] [ArcLibGS GF] in
/-- `shrPlace` to `live_place_pts` equivalence for `arcTupleSemTyInterp` (`arcPtrBridge_direct`). -/
theorem arcPtrBridge_direct_shrPlace_iff (γt : LLBCThreadId) (q : Qp) (p : MrPlace) (ptr : MrThinPtr)
    (hvalid : RawPtrValid T pc.env .None (ptr.widen none)) :
    (arcTupleSemTyInterp (GF := GF) pc).shrPlace γt q p ((arcPtrBridge_direct (GF := GF) pc).mkVal ptr) ⊣⊢@{IProp GF}
      live_place_pts T pc.env p (.own q) ((arcPtrBridge_direct (GF := GF) pc).mkMrVal ptr) (arcTupleSemTyInterp (GF := GF) pc).resolvedTy.ty := by
  dsimp only [arcTupleSemTyInterp, arcPtrBridge_direct, mkPrimSemTyInterp]
  rw [show (LLBCVal.tuple [LLBCVal.rawPtr (ptr.widen none)]).hasOuterLoan = false from rfl]
  simp only [Bool.false_eq_true, ↓reduceIte]
  isplit
  · iintro ⟨%mv, Hpts, %h1, _⟩
    rcases h1 with ⟨ptr', hmk, rfl, _⟩
    cases (arcPtrBridge_direct (GF := GF) pc).mkVal_inj hmk
    iexact Hpts
  · iintro Hpts
    iexists (.Tuple [.Ptr (ptr.widen none)])
    isplitl [Hpts]; · iexact Hpts
    isplitr
    · ipureintro; exact ⟨ptr, rfl, rfl, hvalid⟩
    · ipureintro; exact ⟨.Tuple [.Ptr (ptr.widen none)], ptr, rfl, rfl, hvalid⟩

omit [ArcLibGS GF] in
/-- Helper loading `w.ptr` (`(.Ptr (w.ptr.widen none))`) from `&Arc<T>` (`a0` pointing to `p`) via
    `arcSem.shrPlace` and `live_place_inbounds T p (Target.ptrSize T)`. -/
private theorem arc_evalValue_load_arc_field0 (TermPost : TerminationInfo → IProp GF) (tid : ThreadId)
    (H_T : HiTyRel T GF Eff₀ pc) (_L : ArcInnerLayout T) (arcSem : SemTyInterp T GF pc) (br : ArcPtrBridge pc arcSem)
    (γt : LLBCThreadId) (q : Qp) (p : MrPlace) (w : ArcShrWit H_T.ShrWit)
    (th : Thread (BasicMem T)) (fr : StackFrame (BasicMem T))
    (a0 : LocalName) (p0 : ThinPointer (BasicProvenance Unit)) (arcPt : PointeeInfo) (rawPtrTy : Ty)
    (hcur : th.curFrame = .ret fr) (hfa0 : fr.func.locals.get a0 = some (.Ptr (.Ref .Immutable arcPt)))
    (hga0 : fr.locals.get a0 = some p0)
    (_hp_al : p.aligned = true) (hp_meta : p.ptr.metadata = none)
    (_hp_pos : 0 < p.ptr.thin_pointer.addr) (hp_align : (Target.ptrAlign T).isAligned p.ptr.thin_pointer.addr = true)
    (hp_inb : SpecInt.inBounds p.ptr.thin_pointer.addr .Unsigned (Target.ptrSize T) = true)
    (hwf_ref : (Ty.Ptr (.Ref .Immutable arcPt)).Wf T pc.env.prog)
    (harcPt_lay : arcPt.layout = .Sized (Target.ptrSize T) (Target.ptrAlign T))
    (hraw_ty : rawPtrTy = .Ptr (.Raw .None))
    (harc_ty : arcSem.resolvedTy.ty = .Tuple [(Size.ZERO, rawPtrTy)] (arcTupleHead T) none)
    (harc_lay : arcSem.resolvedTy.ty.layout? T = some (.Sized (Target.ptrSize T) (Target.ptrAlign T)))
    (hmr : br.mkMrVal w.ptr = .Tuple [.Ptr (w.ptr.widen none)])
    (hShrPts : arcSem.shrPlace γt q p (br.mkVal w.ptr) ⊣⊢@{IProp GF}
      live_place_pts T pc.env p (.own q) (br.mkMrVal w.ptr) arcSem.resolvedTy.ty)
    (hd_arc : iprop(live_place_pts T pc.env p (.own q) (br.mkMrVal w.ptr) arcSem.resolvedTy.ty ∗ live_place_inbounds T p (Target.ptrSize T)) ⊢@{IProp GF}
      WPi (embedLangStep tid (pc.env.checkValueDerefLang (.Ptr p.ptr) (.Ptr (.Ref .Immutable arcPt))).run) @>
        langH T (threadWP pc.env TermPost) NoErrPost; ⊤
        {{ fun () => iprop(live_place_pts T pc.env p (.own q) (br.mkMrVal w.ptr) arcSem.resolvedTy.ty ∗ live_place_inbounds T p (Target.ptrSize T)) }}) :
    live_place_pts T pc.env { ptr := p0.widen none, aligned := true } (.own 1) (.Ptr p.ptr) (.Ptr (.Ref .Immutable arcPt)) ∗
      arcSem.shrPlace γt q p (br.mkVal w.ptr) ∗ live_place_inbounds T p (Target.ptrSize T) ⊢@{IProp GF}
      WPi (embedLangStep tid (th.evalValueLang pc.env (.Load (.Field (.Deref (.Load (.Local a0)) arcSem.resolvedTy.ty) 0))).run) @>
        langH T (threadWP pc.env TermPost) NoErrPost; ⊤
        {{ fun (res, th') => iprop(⌜res = (.Ptr (w.ptr.widen none), rawPtrTy) ∧ th' = th⌝ ∗
          live_place_pts T pc.env { ptr := p0.widen none, aligned := true } (.own 1) (.Ptr p.ptr) (.Ptr (.Ref .Immutable arcPt)) ∗
          arcSem.shrPlace γt q p (br.mkVal w.ptr) ∗ live_place_inbounds T p (Target.ptrSize T)) }} := by
  have hoff0 : placeOffset p Size.ZERO = p := by
    rcases p with ⟨⟨tp, md⟩, alg⟩; dsimp only at hp_meta; subst hp_meta; cases tp; simp [placeOffset, ThinPointer.widen, Size.ZERO, Size.bytes]
  have hlay_raw : rawPtrTy.layout? T = some (.Sized (Target.ptrSize T) (Target.ptrAlign T)) := by rw [hraw_ty]; rfl
  have hno_raw : rawPtrTy.hasNoSafePtrs = true := by rw [hraw_ty]; simp [Ty.hasNoSafePtrs, PtrType.safePointee]
  have hwf_raw : rawPtrTy.Wf T pc.env.prog := by rw [hraw_ty]; exact (rawPtrResolvedTy_wf pc .None rfl).ty_wf
  have hptr_sz_pos : 0 < (Target.ptrSize T).raw := by
    unfold SpecInt.inBounds SpecInt.bringInBounds at hp_inb
    cases hz : (Target.ptrSize T).isZero
    · simp only [Size.isZero, beq_eq_false_iff_ne] at hz; omega
    · rw [hz] at hp_inb; cases hp_inb
  have hz_inb : SpecInt.inBounds Size.ZERO.bytes .Signed (Target.ptrSize T) = true := by
    have hnz : (Target.ptrSize T).isZero = false := by simp [Size.isZero]; omega
    have hp2 : (0 : Int) < (2 : Int) ^ ((Target.ptrSize T).raw * 8 - 1) := Int.pow_pos (by omega)
    unfold SpecInt.inBounds SpecInt.bringInBounds Size.ZERO Size.bytes
    simp only [hnz, Bool.not_false, Bool.false_eq_true, ↓reduceIte, Bool.true_and, beq_iff_eq]
    have h0m : (Int.ofNat 0).emod (Int.ofNat (2 ^ ((Target.ptrSize T).raw * 8))) = Int.ofNat 0 := rfl
    rw [h0m]; change Int.ofNat 0 = if (2 : Int) ^ ((Target.ptrSize T).raw * 8 - 1) ≤ (0 : Int) then _ else 0
    simp only [Int.not_le.mpr hp2, ↓reduceIte]; rfl
  have hp_raw : live_place_pts T pc.env p (.own q) (br.mkMrVal w.ptr) arcSem.resolvedTy.ty ⊢@{IProp GF}
      live_place_pts T pc.env p (.own q) (.Ptr (w.ptr.widen none)) rawPtrTy := by
    rw [hmr]; exact (arc_tuple1_zero_pts_iff pc.env p (.own q) (.Ptr (w.ptr.widen none)) rawPtrTy arcSem.resolvedTy.ty (arcTupleHead T) (Target.ptrSize T) (Target.ptrAlign T) harc_ty hlay_raw harc_lay hp_align hp_meta).mp
  have hp_back : live_place_pts T pc.env p (.own q) (.Ptr (w.ptr.widen none)) rawPtrTy ⊢@{IProp GF}
      live_place_pts T pc.env p (.own q) (br.mkMrVal w.ptr) arcSem.resolvedTy.ty := by
    rw [hmr]; exact (arc_tuple1_zero_pts_iff pc.env p (.own q) (.Ptr (w.ptr.widen none)) rawPtrTy arcSem.resolvedTy.ty (arcTupleHead T) (Target.ptrSize T) (Target.ptrAlign T) harc_ty hlay_raw harc_lay hp_align hp_meta).mpr
  apply (iwp_evalValue_load_noSafePtrs_live (threadWP pc.env TermPost) NoErrPost tid th pc.env)
  apply (iwp_evalPlace_field (threadWP pc.env TermPost) NoErrPost tid th pc.env)
  apply (iwp_evalPlace_deref_safe_live (threadWP pc.env TermPost) NoErrPost tid th pc.env)
  iintro ⟨Hp0, Hspl, #Hinb_p⟩
  ihave Hpts_p := hShrPts.mp $$ Hspl
  ihave Hld0 := iwp_evalValue_load_local_live (threadWP pc.env TermPost) NoErrPost tid th pc.env fr a0 (.Ptr (.Ref .Immutable arcPt)) p0 (.own 1) (.Ptr p.ptr) _ hcur hfa0 hga0 hwf_ref hd_arc $$ [Hp0 Hpts_p]
  · iframe Hp0 Hpts_p Hinb_p
  iapply wpi_wand $$ Hld0; iintro %r0 ⟨%hr0, Hp0', Hpts_p', _⟩; subst hr0; dsimp only
  have hp_eq : ({ ptr := p.ptr, aligned := true } : MrPlace) = p := by
    cases p; dsimp only at _hp_al; subst _hp_al; rfl
  let tp0 : ThinPointer (BasicProvenance Unit) := { addr := p.ptr.thin_pointer.addr + Size.ZERO.bytes, provenance := p.ptr.thin_pointer.provenance }
  have hoff0_mr : ({ ptr := if (!(LayoutStrategy.Sized (Target.ptrSize T) (Target.ptrAlign T)).isSized) = true then tp0.widen p.ptr.metadata else tp0.widen none, aligned := true } : MrPlace) = p := by
    rcases p with ⟨⟨tp, md⟩, alg⟩; dsimp only at hp_meta _hp_al; subst hp_meta _hp_al; cases tp
    simp [tp0, LayoutStrategy.isSized, Size.ZERO, Size.bytes, ThinPointer.widen]
  iexists p.ptr, (.Ref .Immutable arcPt), arcPt, (Target.ptrAlign T), (Target.ptrSize T), (.Sized (Target.ptrSize T) (Target.ptrAlign T)), (Target.ptrAlign T), (.own q), (br.mkMrVal w.ptr), arcSem.resolvedTy.ty, (Target.ptrAlign T)
  isplitr; · ipureintro; refine ⟨rfl, rfl, rfl, by rw [harcPt_lay, hp_meta]; rfl, hp_align, by rw [harcPt_lay, hp_meta]; rfl, Ty.layout_eq_ret_of_layout? T _ _ harc_lay, by rw [hp_meta]; rfl, harc_lay⟩
  rw [hp_align, hp_eq]; isplitl [Hpts_p']; · iexact Hpts_p'
  isplitr; · iexact Hinb_p
  iintro Hpts_p''
  iexists [(Size.ZERO, rawPtrTy)], (arcTupleHead T), none, Size.ZERO, rawPtrTy, (.Sized (Target.ptrSize T) (Target.ptrAlign T)), (Target.ptrSize T), (.Sized (Target.ptrSize T) (Target.ptrAlign T)), (.own 1)
  isplitr; · ipureintro; refine ⟨harc_ty, by omega, by change (0 : Int) < 1; omega, rfl, Ty.layout_eq_ret_of_layout? T _ _ harc_lay, by rw [hp_meta]; rfl, by change (0 : Nat) ≤ (Target.ptrSize T).raw; omega, Ty.layout_eq_ret_of_layout? T _ _ hlay_raw, hz_inb, by simpa [Size.ZERO, Size.bytes, ThinPointer.widen] using hp_inb⟩
  isplitr; · unfold ptr_inbounds_alive; simp [Size.ZERO, Size.bytes]; itrivial
  iintro _; rw [hoff0_mr]
  ihave Hpts_r' := hp_raw $$ Hpts_p''
  iexists (.own q), (.Ptr (w.ptr.widen none))
  isplitr; · ipureintro; exact ⟨hwf_raw, hno_raw⟩
  isplitl [Hpts_r']; · iexact Hpts_r'
  iintro Hpts_r''
  ihave Hpts_p''' := hp_back $$ Hpts_r''
  ihave Hspl' := hShrPts.mpr $$ Hpts_p'''
  isplitr; · ipureintro; exact ⟨rfl, rfl⟩
  iframe Hp0' Hspl' Hinb_p

/-- Parametric MiniRust CFG `lfn_wp` proof for `<Arc<T> as Clone>::clone(&self) -> Arc<T>`
    with explicit `MAX_REFCOUNT` overflow abort guard (`Switch (old > maxRefcount)` → `.Intrinsic .Abort`),
    closing cleanly against `TermPost .Abort` via `cfg_region_wp_abort`. -/
theorem arcClone_lfn_wp (hwide : Target.WidePtrWf T)
    (H_T : HiTyRel T GF Eff₀ pc) [HiSend H_T] [HiSync H_T]
    (L : ArcInnerLayout T) (arcSem : SemTyInterp T GF pc) (br : ArcPtrBridge pc arcSem)
    (arcPt : PointeeInfo) (TermPost : TerminationInfo → IProp GF)
    (func fetchAddFn : Function) (fetchAddName : FnName)
    (ret a0 t_ptr t_old t_cmp c_ptr : LocalName)
    (b0 b_ok b_abort b_ret : BbName) (ub_fa ub_ab : Option BbName) (b_ok_pre : List Statement)
    (retagRet : Bool) (rawPtrTy u8Ty : Ty) (uSz : Size) (uAl : Align)
    (maxRefcount : Nat) (p : MrPlace) (q : Qp) (x : H_T.HiTy) (w : ArcShrWit H_T.ShrWit) (u : LLBCVal)
    (harcPt_lay : arcPt.layout = .Sized (Target.ptrSize T) (Target.ptrAlign T)) (_harcPt_inh : arcPt.inhabited = true)
    (hraw_ty : rawPtrTy = .Ptr (.Raw .None))
    (harc_ty : arcSem.resolvedTy.ty = .Tuple [(Size.ZERO, rawPtrTy)] (arcTupleHead T) none)
    (harc_lay : arcSem.resolvedTy.ty.layout? T = some (.Sized (Target.ptrSize T) (Target.ptrAlign T)))
    (hlay_u : (Ty.Int (IntType.usizeTy T)).layout? T = some (.Sized uSz uAl))
    (hmr : ∀ ptr : MrThinPtr, br.mkMrVal ptr = .Tuple [.Ptr (ptr.widen none)])
    (hno_raw : rawPtrTy.hasNoSafePtrs = true)
    (hu8_ty : u8Ty = .Int ⟨.Unsigned, Size.fromBytesConst 1⟩)
    (_hmax_rep : (IntType.usizeTy T).canRepresent (Int.ofNat maxRefcount) = true)
    (hShrPts : ∀ γt, arcSem.shrPlace γt q p (br.mkVal w.ptr) ⊣⊢@{IProp GF}
      live_place_pts T pc.env p (.own q) (br.mkMrVal w.ptr) arcSem.resolvedTy.ty)
    (hwf : func.Wf T pc.env.prog) (hargs : func.args = [a0]) (hret : func.ret = ret) (hstart : func.start = b0)
    (hnd : [ret, a0, t_ptr, t_old, t_cmp].Nodup)
    (hfret : func.locals.get ret = some arcSem.resolvedTy.ty) (hfa0 : func.locals.get a0 = some (.Ptr (.Ref .Immutable arcPt)))
    (hfptr : func.locals.get t_ptr = some rawPtrTy) (hfold : func.locals.get t_old = some (.Int (IntType.usizeTy T)))
    (hfcmp : func.locals.get t_cmp = some .Bool)
    (hcompat_u : checkAbiCompatibility (.Int (IntType.usizeTy T)) (.Int (IntType.usizeTy T)) = .ret true)
    (hcompat_raw : checkAbiCompatibility rawPtrTy rawPtrTy = .ret true)
    (hbb0 : func.blocks.get b0 = some ⟨[.Validate (.Local a0) true, .StorageLive t_ptr,
      .Assign (.Local t_ptr) (.Load (.Field (.Deref (.Load (.Local a0)) arcSem.resolvedTy.ty) 0)),
      .StorageLive t_old],
      .Call (.Constant (.FnPointer fetchAddName) (.Ptr .FnPtr)) func.calling_convention
        [.InPlace (.Local t_ptr)] (.Local t_old) (some b_ok) ub_fa, .Regular⟩)
    (hbbOk : func.blocks.get b_ok = some ⟨b_ok_pre ++ [.StorageLive t_cmp,
      .Assign (.Local t_cmp) (.BinOp (.Rel .Gt) (.Load (.Local t_old)) (.Constant (.Int (Int.ofNat maxRefcount)) (.Int (IntType.usizeTy T))))],
      .Switch (.UnOp (.Cast (.Transmute u8Ty)) (.Load (.Local t_cmp))) ⟨[(0, b_ret)]⟩ b_abort, .Regular⟩)
    (hb_ok_pre : b_ok_pre = [] ∨ b_ok_pre = [.Validate (.Local t_old) false])
    (hbbAbort : func.blocks.get b_abort = some ⟨[], .Intrinsic .Abort [] (.Local ret) ub_ab, .Regular⟩)
    (hbbRet : func.blocks.get b_ret = some ⟨[.StorageDead t_cmp, .StorageDead t_old,
      .Assign (.Local t_ptr) (.Load (.Field (.Deref (.Load (.Local a0)) arcSem.resolvedTy.ty) 0)),
      .Assign (.Local ret) (.Tuple [.Load (.Local t_ptr)] arcSem.resolvedTy.ty)] ++
      (if retagRet then [.Validate (.Local ret) false] else []) ++ [.StorageDead t_ptr], .Return, .Regular⟩)
    (faPtr : ThinPointer (BasicProvenance Unit))
    (hFaPtr : pc.env.fn_ptrs.get fetchAddName = some faPtr)
    (hFaFrom : (pc.env.fnFromPtr (.Ptr (faPtr.widen none))).run = .ret (.ok fetchAddFn))
    (hFaWf : Function.Wf T fetchAddFn pc.env.prog) (hFaLoc : fetchAddFn.localsValidSize T = true)
    (hFaConv : func.calling_convention = fetchAddFn.calling_convention)
    (hFaRet : fetchAddFn.locals.get fetchAddFn.ret = some (.Int (IntType.usizeTy T)))
    (hFaArgs : fetchAddFn.args = [c_ptr]) (hFaA0 : fetchAddFn.locals.get c_ptr = some rawPtrTy)
    (hFaSpec : ∀ γt, ⊢@{IProp GF} live_fn_spec pc.env TermPost fetchAddFn
      (fun args => iprop(⌜args = [(.Ptr (w.ptr.widen none), rawPtrTy)]⌝ ∗ arcShrRel H_T L arcSem br γt q x w u))
      (fun rv => iprop(∃ oldCount : Nat,
        ⌜rv = .Int (Int.ofNat oldCount) ∧ 1 ≤ oldCount ∧ (IntType.usizeTy T).canRepresent (Int.ofNat oldCount) = true⌝ ∗
        arcShrRel H_T L arcSem br γt q x w u ∗
        (if oldCount ≤ maxRefcount then arcOwnRel H_T L arcSem br γt x (br.mkVal w.ptr) else emp)))) :
    ⊢@{IProp GF} lfn_wp pc TermPost func (arcCloneSpec H_T L arcSem br arcPt TermPost p q x w u) := by
  refine arc_lfn_wp_of_pool_sub pc TermPost func _ _ ?_; intro γt F_all _
  have hwf_ret := arcSem.tyWf.ty_wf; have hwf_a0 := (Function.wf_locals_get hwf hfa0).1
  have hwf_raw := (Function.wf_locals_get hwf hfptr).1; have hwf_u := (Function.wf_locals_get hwf hfold).1
  have hwf_b := (Function.wf_locals_get hwf hfcmp).1
  have hlay_a0 : (Ty.Ptr (.Ref .Immutable arcPt)).layout? T = some (.Sized (Target.ptrSize T) (Target.ptrAlign T)) :=
    box_ptr_layout?_none (.Ref .Immutable arcPt) (by simp [PtrType.metaKind, LayoutStrategy.metaKind, harcPt_lay])
  have hlay_raw : rawPtrTy.layout? T = some (.Sized (Target.ptrSize T) (Target.ptrAlign T)) := by rw [hraw_ty]; rfl
  have hlay_b : Ty.Bool.layout? T = some (.Sized ⟨1⟩ ⟨0⟩) := rfl
  have hsz_raw := ty_wf_layout_sized_validSize T pc.env.prog rawPtrTy _ _ hwf_raw hlay_raw
  have hsz_u := ty_wf_layout_sized_validSize T pc.env.prog (.Int (IntType.usizeTy T)) _ _ hwf_u hlay_u
  have hsz_b := ty_wf_layout_sized_validSize T pc.env.prog .Bool ⟨1⟩ ⟨0⟩ hwf_b hlay_b
  have hno_u : (Ty.Int (IntType.usizeTy T)).hasNoSafePtrs = true := by simp [Ty.hasNoSafePtrs]
  have hne_ptr : t_ptr ≠ ret ∧ t_ptr ≠ a0 := ⟨by rintro rfl; simp at hnd, by rintro rfl; simp at hnd⟩
  have hne_old : t_old ≠ t_ptr ∧ t_old ≠ ret ∧ t_old ≠ a0 := ⟨by rintro rfl; simp at hnd, by rintro rfl; simp at hnd, by rintro rfl; simp at hnd⟩
  have hne_cmp : t_cmp ≠ t_old ∧ t_cmp ≠ t_ptr ∧ t_cmp ≠ ret ∧ t_cmp ≠ a0 := ⟨by rintro rfl; simp at hnd, by rintro rfl; simp at hnd, by rintro rfl; simp at hnd, by rintro rfl; simp at hnd⟩
  unfold live_fn_spec live_fn_wp; imodintro
  iintro %tid %callers %caller_fr %nb %ub %caller_ret_ptr %st %up %callee_fr %ret_ptr %arg_ptrs %args %callee_ret_ty %hp ⟨⟨%⟨ha_eq, hp_al, hp_meta⟩, Hshr_hi, #Hinb_p, Hterm⟩, Hpool⟩ Hret_fr Hargs_fr HdstU Hcont
  subst ha_eq; rcases hp with ⟨rfl, hret_ty, rfl, hspa, hnb_start, hns0, hex, hperm, _, hlen2, hsorted⟩
  rw [hret, hfret] at hret_ty; cases hret_ty
  rcases arg_ptrs with _ | ⟨p0, _ | _⟩
  · simp at hlen2
  · icases live_frame_ret_pts_unpack pc.env callee_fr ret_ptr arcSem.resolvedTy.ty (Target.ptrSize T) (Target.ptrAlign T) harc_lay $$ Hret_fr with ⟨%id_ret, %⟨_, hprov_ret, _, _, _⟩, Htok_ret, Hun_ret⟩
    icases live_frame_args_pts_cons pc.env callee_fr callee_fr.func.args a0 [] hargs p0 [] (.Ptr p.ptr, .Ptr (.Ref .Immutable arcPt)) [] $$ Hargs_fr with ⟨Harg0, _⟩
    icases live_frame_arg_pts_unpack pc.env callee_fr a0 p0 (.Ptr p.ptr) (.Ptr (.Ref .Immutable arcPt)) (.Ptr (.Ref .Immutable arcPt)) (Target.ptrSize T) (Target.ptrAlign T) hfa0 hlay_a0 $$ Harg0 with ⟨%id0, %⟨_, _, hprov0, _, _, _⟩, Htok0, Hp0⟩
    iunfold HiTyRel.shrHiPlace at Hshr_hi
    irevert Hshr_hi; dsimp only [arcHiTyRelWithSem, mkNoSafePtrHiTyRel]; iintro Hshr_hi
    icases Hshr_hi with ⟨Hshr, Hspl⟩
    icases arc_shrRel_extract_meta H_T L arcSem br γt q x w u $$ Hshr with ⟨%⟨hu_eq, hw_valid, _⟩, Hshr⟩
    subst hu_eq
    have hp_pts_tmp := (hShrPts γt).mp
    ihave Hpts_p := hp_pts_tmp $$ Hspl
    icases live_place_pts_extract_layout pc.env p (.own q) (br.mkMrVal w.ptr) arcSem.resolvedTy.ty $$ Hpts_p with ⟨%_, %_, %⟨hlay_p, _, hp_align, _⟩, Hpts_p⟩
    rw [harc_lay] at hlay_p; cases (LayoutStrategy.Sized.inj (Option.some.inj hlay_p)).2
    ihave Hspl := (hShrPts γt).mpr $$ Hpts_p
    icases live_place_pts_extract_val_valid pc.env { ptr := p0.widen none, aligned := true } (.own 1) (.Ptr p.ptr) (.Ptr (.Ref .Immutable arcPt)) $$ Hp0 with ⟨Hp0, #Hv_p0⟩
    icases (show val_valid T pc.env (.Ptr p.ptr) (.Ptr (.Ref .Immutable arcPt)) ⊢@{IProp GF} ⌜SpecInt.inBounds p.ptr.thin_pointer.addr .Unsigned (Target.ptrSize T) = true ∧ p.ptr.thin_pointer.addr ≠ 0⌝ from by
      unfold val_valid ptr_valid PtrType.safePointee; iintro ⟨%hinb, _, %_, %_, %⟨_, _, _, hnz, _, _⟩⟩; ipureintro; exact ⟨hinb, hnz⟩) $$ Hv_p0 with %⟨hp_inb, hp_nz⟩
    have hp_pos : 0 < p.ptr.thin_pointer.addr := by
      have hlo : 0 ≤ p.ptr.thin_pointer.addr := ((specInt_inBounds_unsigned_iff (specInt_inBounds_pos_raw hp_inb)).mp hp_inb).1
      exact Int.lt_iff_le_and_ne.mpr ⟨hlo, Ne.symm hp_nz⟩
    have hd_arc : iprop(live_place_pts T pc.env p (.own q) (br.mkMrVal w.ptr) arcSem.resolvedTy.ty ∗ live_place_inbounds T p (Target.ptrSize T)) ⊢@{IProp GF}
        WPi (embedLangStep tid (pc.env.checkValueDerefLang (.Ptr p.ptr) (.Ptr (.Ref .Immutable arcPt))).run) @> langH T (threadWP pc.env TermPost) NoErrPost; ⊤
          {{ fun () => iprop(live_place_pts T pc.env p (.own q) (br.mkMrVal w.ptr) arcSem.resolvedTy.ty ∗ live_place_inbounds T p (Target.ptrSize T)) }} :=
      live_checkValueDeref_ptr_sized (threadWP pc.env TermPost) NoErrPost tid pc.env p (.own q) (br.mkMrVal w.ptr) arcSem.resolvedTy.ty (.Ref .Immutable arcPt) arcPt (Target.ptrSize T) (Target.ptrAlign T) rfl (by rw [harcPt_lay, hp_meta]; rfl) harc_lay
    rw [show callers ++ [caller_fr, callee_fr] = (callers ++ [caller_fr]) ++ [callee_fr] by simp [List.append_assoc]]
    iapply (cfg_region_wp_adequacy pc.env TermPost tid (fun _ _ => iprop(False)) { stack := (callers ++ [caller_fr]) ++ [callee_fr], state := .Enabled, unwind_payloads := up })
    isplitr []
    · let fr0 : StackFrame (BasicMem T) := ⟨callee_fr.func, callee_fr.locals, .BackToCaller (some nb) ub caller_ret_ptr, b0, 0, ()⟩
      have hnb_b0 : callee_fr.next_block = b0 := hnb_start.trans hstart
      have hfr0_eq : callee_fr = fr0 := by cases callee_fr; dsimp only [fr0] at hspa hnb_b0 hns0 hex ⊢; subst hspa hnb_b0 hns0 hex; rfl
      rw [hfr0_eq]
      have hperm0 : fr0.locals.entries.Perm [(ret, ret_ptr), (a0, p0)] := by dsimp only [fr0]; rw [hret, hargs] at hperm; exact hperm
      have hget0_a0 : fr0.locals.get a0 = some p0 := specMap_get_of_perm_sorted hsorted hperm0 (by simp)
      -- [b0.0] Validate a0
      iapply (live_wp_validate_local_ptr hwide pc.env TermPost tid (fun _ _ => iprop(False)) (callers ++ [caller_fr]) fr0 up _ a0 true (.Ptr (.Ref .Immutable arcPt)) p0 (.Ptr p.ptr) _ hbb0 rfl rfl hfa0 hget0_a0 hwf_a0 hd_arc)
      inext; isplitl [Hp0]; { iexact Hp0 }; isplitl [Hspl]; { ihave Hpts := (hShrPts γt).mp $$ Hspl; iframe Hpts Hinb_p }; iintro Hp0 ⟨Hpts_p, _⟩
      ihave Hspl := (hShrPts γt).mpr $$ Hpts_p
      -- [b0.1] StorageLive t_ptr
      have hnone_ptr : fr0.locals.get t_ptr = none := specMap_get_none_of_perm_not_mem hsorted hperm0 fun v hm => by simp only [List.mem_cons, List.not_mem_nil, _root_.or_false, Prod.mk.injEq] at hm; rcases hm with ⟨rfl, _⟩ | ⟨rfl, _⟩; exact hne_ptr.1 rfl; exact hne_ptr.2 rfl
      let fr0_1 : StackFrame (BasicMem T) := { fr0 with next_stmt := 1 }
      rw [show ({ fr0 with next_stmt := fr0.next_stmt + 1 } : StackFrame (BasicMem T)) = fr0_1 from rfl]
      iapply (live_wp_storageLive_fresh pc.env TermPost tid (fun _ _ => iprop(False)) (callers ++ [caller_fr]) fr0_1 up _ t_ptr rawPtrTy (Target.ptrSize T) (Target.ptrAlign T) hbb0 rfl rfl hfptr hlay_raw hnone_ptr hsz_raw)
      inext; iintro %id_ptr %ba_ptr %_ Htok_ptr Hun_ptr
      let pt_ptr : ThinPointer (BasicProvenance Unit) := { addr := ba_ptr, provenance := some (id_ptr, ()) }
      let fr1 : StackFrame (BasicMem T) := { fr0 with locals := fr0.locals.insertOnly t_ptr pt_ptr, next_stmt := 2 }
      have hfr1_rw : ({ fr0_1 with locals := fr0_1.locals.insertOnly t_ptr pt_ptr, next_stmt := fr0_1.next_stmt + 1 } : StackFrame (BasicMem T)) = fr1 := rfl
      have hsorted1 := specMapSorted_insertOnly _ t_ptr pt_ptr hsorted
      have hperm1 := (LLBC.specMap_perm_insertOnly_of_get_none _ t_ptr pt_ptr hnone_ptr).trans (List.Perm.cons _ hperm0)
      rw [hfr1_rw]
      -- [b0.2] t_ptr := Load (Field (Deref (Load a0)) 0)
      have hstep_ld_ptr : ▷ (live_place_pts_uninit T pc.env { ptr := pt_ptr.widen none, aligned := true } (.own 1) rawPtrTy ∗
          live_place_pts T pc.env { ptr := p0.widen none, aligned := true } (.own 1) (.Ptr p.ptr) (.Ptr (.Ref .Immutable arcPt)) ∗
          arcSem.shrPlace γt q p (br.mkVal w.ptr) ∗
          live_place_inbounds T p (Target.ptrSize T) ∗
          (live_place_pts T pc.env { ptr := pt_ptr.widen none, aligned := true } (.own 1) (.Ptr (w.ptr.widen none)) rawPtrTy -∗
            live_place_pts T pc.env { ptr := p0.widen none, aligned := true } (.own 1) (.Ptr p.ptr) (.Ptr (.Ref .Immutable arcPt)) -∗
            arcSem.shrPlace γt q p (br.mkVal w.ptr) -∗
            cfg_region_wp pc.env TermPost tid (fun _ _ => iprop(False)) { stack := (callers ++ [caller_fr]) ++ [{ fr1 with next_stmt := fr1.next_stmt + 1 }], state := .Enabled, unwind_payloads := up })) ⊢
          cfg_region_wp pc.env TermPost tid (fun _ _ => iprop(False)) { stack := (callers ++ [caller_fr]) ++ [fr1], state := .Enabled, unwind_payloads := up } := by
        refine live_wp_assign_place_uninit pc.env TermPost tid (fun _ _ => iprop(False)) (callers ++ [caller_fr]) fr1 up _ (.Local t_ptr) (.Load (.Field (.Deref (.Load (.Local a0)) arcSem.resolvedTy.ty) 0)) _ hbb0 rfl rfl ?_
        iintro ⟨Hun_p, Hp0', Hspl', #Hinb_p', Hk⟩
        let th1 : Thread (BasicMem T) := { stack := (callers ++ [caller_fr]) ++ [fr1], state := .Enabled, unwind_payloads := up }
        ihave Hpl := iwp_evalPlace_local (threadWP pc.env TermPost) NoErrPost tid (Ms := ⊤) th1 pc.env t_ptr fr1 rawPtrTy pt_ptr (Thread.curFrame_append_singleton ..) hfptr (specMap_get_of_perm_sorted hsorted1 hperm1 (by simp)) $$ []; { itrivial }
        iapply wpi_wand $$ Hpl; iintro %r1 %hr1; subst hr1; dsimp only
        ihave Hld := arc_evalValue_load_arc_field0 TermPost tid H_T L arcSem br γt q p w th1 fr1 a0 p0 arcPt rawPtrTy (Thread.curFrame_append_singleton ..) hfa0 (specMap_get_of_perm_sorted hsorted1 hperm1 (by simp)) hp_al hp_meta hp_pos hp_align hp_inb hwf_a0 harcPt_lay hraw_ty harc_ty harc_lay (hmr w.ptr) (hShrPts γt) hd_arc $$ [Hp0' Hspl']; { isplitl [Hp0']; { iexact Hp0' }; isplitl [Hspl']; { iexact Hspl' }; iexact Hinb_p' }
        iapply wpi_wand $$ Hld; iintro %r2 ⟨%hr2, Hp0'', Hspl'', _⟩; obtain ⟨hr2a, hr2b⟩ := hr2; rw [hr2a, hr2b]; dsimp only
        isplitr; { ipureintro; exact ⟨rfl, hwide, hwf_raw⟩ }; isplitl [Hun_p]; { iexact Hun_p }
        isplitr; { unfold val_valid ptr_valid PtrType.safePointee; rw [hraw_ty]; isplitr; { ipureintro; exact hw_valid.1 }; isplitr; { ipureintro; exact hw_valid.2 }; itrivial }
        iintro Hpt_ptr; iexists (callers ++ [caller_fr]), fr1; isplitr; { ipureintro; exact ⟨rfl, rfl⟩ }; iapply Hk $$ Hpt_ptr Hp0'' Hspl''
      iapply hstep_ld_ptr; inext; isplitl [Hun_ptr]; { iexact Hun_ptr }; isplitl [Hp0]; { iexact Hp0 }; isplitl [Hspl]; { iexact Hspl }; isplitr; { iexact Hinb_p }; iintro Hpt_ptr Hp0 Hspl
      -- [b0.3] StorageLive t_old
      have hnone_old : fr1.locals.get t_old = none := specMap_get_none_of_perm_not_mem hsorted1 hperm1 fun v hm => by simp only [List.mem_cons, List.not_mem_nil, _root_.or_false, Prod.mk.injEq] at hm; rcases hm with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩; exact hne_old.1 rfl; exact hne_old.2.1 rfl; exact hne_old.2.2 rfl
      let fr1_3 : StackFrame (BasicMem T) := { fr1 with next_stmt := 3 }
      rw [show ({ fr1 with next_stmt := fr1.next_stmt + 1 } : StackFrame (BasicMem T)) = fr1_3 from rfl]
      iapply (live_wp_storageLive_fresh pc.env TermPost tid (fun _ _ => iprop(False)) (callers ++ [caller_fr]) fr1_3 up _ t_old (.Int (IntType.usizeTy T)) uSz uAl hbb0 rfl rfl hfold hlay_u hnone_old hsz_u)
      inext; iintro %id_old %ba_old %_ Htok_old Hun_old
      let pt_old : ThinPointer (BasicProvenance Unit) := { addr := ba_old, provenance := some (id_old, ()) }
      let fr2 : StackFrame (BasicMem T) := { fr1 with locals := fr1.locals.insertOnly t_old pt_old, next_stmt := 4 }
      have hfr2_rw : ({ fr1_3 with locals := fr1_3.locals.insertOnly t_old pt_old, next_stmt := fr1_3.next_stmt + 1 } : StackFrame (BasicMem T)) = fr2 := rfl
      have hsorted2 := specMapSorted_insertOnly _ t_old pt_old hsorted1
      have hperm2 := (LLBC.specMap_perm_insertOnly_of_get_none _ t_old pt_old hnone_old).trans (List.Perm.cons _ hperm1)
      rw [hfr2_rw]
      -- [b0.call] t_old := fetchAdd(t_ptr)
      icases live_place_pts_extract_val_valid pc.env { ptr := pt_ptr.widen none, aligned := true } (.own 1) (.Ptr (w.ptr.widen none)) rawPtrTy $$ Hpt_ptr with ⟨Hpt_ptr, #Hv_raw⟩
      have hd_raw : (val_valid T pc.env (.Ptr (w.ptr.widen none)) rawPtrTy : IProp GF) ⊢@{IProp GF}
          WPi (embedLangStep tid (pc.env.checkValueDerefLang (.Ptr (w.ptr.widen none)) rawPtrTy).run) @> langH T (threadWP pc.env TermPost) NoErrPost; ⊤ {{ fun () => val_valid T pc.env (.Ptr (w.ptr.widen none)) rawPtrTy }} := by
        iintro #Hv; ihave Hdf := iwp_checkValueDerefLang_of_noSafePtrs (threadWP pc.env TermPost) NoErrPost tid (Ms := ⊤) pc.env (.Ptr (w.ptr.widen none)) rawPtrTy hno_raw $$ Hv; iapply wpi_wand $$ Hdf; iintro %_ _; iexact Hv
      iapply (arc_step_call1_ptr hwide pc.env TermPost tid (fun _ _ => iprop(False)) (callers ++ [caller_fr]) fr2 up _ fetchAddName fr2.func.calling_convention t_ptr t_old b_ok ub_fa fetchAddFn faPtr c_ptr pt_ptr pt_old rawPtrTy rawPtrTy (.Int (IntType.usizeTy T)) (.Ptr (w.ptr.widen none)) (val_valid T pc.env (.Ptr (w.ptr.widen none)) rawPtrTy) (arcShrRel H_T L arcSem br γt q x w (br.mkVal w.ptr)) iprop(emp)
        (fun args => iprop(⌜args = [(.Ptr (w.ptr.widen none), rawPtrTy)]⌝ ∗ arcShrRel H_T L arcSem br γt q x w (br.mkVal w.ptr)))
        (fun rv => iprop(∃ oldCount : Nat, ⌜rv = .Int (Int.ofNat oldCount) ∧ 1 ≤ oldCount ∧ (IntType.usizeTy T).canRepresent (Int.ofNat oldCount) = true⌝ ∗ arcShrRel H_T L arcSem br γt q x w (br.mkVal w.ptr) ∗ (if oldCount ≤ maxRefcount then arcOwnRel H_T L arcSem br γt x (br.mkVal w.ptr) else emp)))
        hbb0 rfl rfl hfptr (specMap_get_of_perm_sorted hsorted2 hperm2 (by simp)) hwf_raw hd_raw hfold (specMap_get_of_perm_sorted hsorted2 hperm2 (by simp)) hFaPtr hFaFrom hFaWf hFaLoc hFaConv hFaRet hFaArgs hFaA0 hcompat_u hcompat_raw (by iintro ⟨Hs, _⟩; isplitl [Hs]; { isplitr; { ipureintro; rfl }; iexact Hs }; itrivial))
      inext; isplitl [Hun_old]; { iexact Hun_old }; isplitl [Hpt_ptr]; { iexact Hpt_ptr }; isplitr; { iexact Hv_raw }; isplitl [Hshr]; { iexact Hshr }; isplitr; { iapply hFaSpec γt }
      iintro %rv_fa _ ⟨%oldCount, %⟨hrv_fa, hle1, hnRep⟩, Hshr, Hown_opt⟩ Hpt_old Hun_ptr; subst hrv_fa
      let frOk : StackFrame (BasicMem T) := { fr2 with next_block := b_ok, next_stmt := 0 }
      have hjbOk : fr2.jumpToBlock b_ok = frOk := rfl; rw [hjbOk]
      icases live_place_pts_extract_val_valid pc.env { ptr := pt_old.widen none, aligned := true } (.own 1) (.Int (Int.ofNat oldCount)) (.Int (IntType.usizeTy T)) $$ Hpt_old with ⟨Hpt_old, #Hv_old⟩
      have hd_old : (val_valid T pc.env (.Int (Int.ofNat oldCount)) (.Int (IntType.usizeTy T)) : IProp GF) ⊢@{IProp GF}
          WPi (embedLangStep tid (pc.env.checkValueDerefLang (.Int (Int.ofNat oldCount)) (.Int (IntType.usizeTy T))).run) @> langH T (threadWP pc.env TermPost) NoErrPost; ⊤ {{ fun () => val_valid T pc.env (.Int (Int.ofNat oldCount)) (.Int (IntType.usizeTy T)) }} := by
        iintro #Hv; ihave Hdf := iwp_checkValueDerefLang_of_noSafePtrs (threadWP pc.env TermPost) NoErrPost tid (Ms := ⊤) pc.env (.Int (Int.ofNat oldCount)) (.Int (IntType.usizeTy T)) hno_u $$ Hv; iapply wpi_wand $$ Hdf; iintro %_ _; iexact Hv
      have hstep_ok_pre : (live_place_pts T pc.env { ptr := pt_old.widen none, aligned := true } (.own 1) (.Int (Int.ofNat oldCount)) (.Int (IntType.usizeTy T)) ∗
          val_valid T pc.env (.Int (Int.ofNat oldCount)) (.Int (IntType.usizeTy T)) ∗
          (live_place_pts T pc.env { ptr := pt_old.widen none, aligned := true } (.own 1) (.Int (Int.ofNat oldCount)) (.Int (IntType.usizeTy T)) -∗
            cfg_region_wp pc.env TermPost tid (fun _ _ => iprop(False)) { stack := (callers ++ [caller_fr]) ++ [{ frOk with next_stmt := b_ok_pre.length }], state := .Enabled, unwind_payloads := up })) ⊢
          cfg_region_wp pc.env TermPost tid (fun _ _ => iprop(False)) { stack := (callers ++ [caller_fr]) ++ [frOk], state := .Enabled, unwind_payloads := up } := by
        iintro ⟨Hp, #Hv, Hk⟩; rcases hb_ok_pre with rfl | rfl
        · iapply Hk $$ Hp
        · iapply (live_wp_validate_local_ptr hwide pc.env TermPost tid (fun _ _ => iprop(False)) (callers ++ [caller_fr]) frOk up _ t_old false (.Int (IntType.usizeTy T)) pt_old (.Int (Int.ofNat oldCount)) (val_valid T pc.env (.Int (Int.ofNat oldCount)) (.Int (IntType.usizeTy T))) hbbOk rfl rfl hfold (specMap_get_of_perm_sorted hsorted2 hperm2 (by simp)) hwf_u hd_old)
          inext; isplitl [Hp]; { iexact Hp }; isplitr; { iexact Hv }; iintro Hp' _
          rw [show ({ frOk with next_stmt := frOk.next_stmt + 1 } : StackFrame (BasicMem T)) = { frOk with next_stmt := ↑[Statement.Validate (.Local t_old) false].length } from rfl]
          iapply Hk $$ Hp'
      iapply hstep_ok_pre; isplitl [Hpt_old]; { iexact Hpt_old }; isplitr; { iexact Hv_old }; iintro Hpt_old
      -- [b_ok] StorageLive t_cmp, Assign t_cmp := t_old > maxRefcount, Switch t_cmp
      have hnone_cmp : frOk.locals.get t_cmp = none := specMap_get_none_of_perm_not_mem hsorted2 hperm2 fun v hm => by simp only [List.mem_cons, List.not_mem_nil, _root_.or_false, Prod.mk.injEq] at hm; rcases hm with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩; exact hne_cmp.1 rfl; exact hne_cmp.2.1 rfl; exact hne_cmp.2.2.1 rfl; exact hne_cmp.2.2.2 rfl
      let frOk_sl : StackFrame (BasicMem T) := { frOk with next_stmt := b_ok_pre.length }
      iapply (live_wp_storageLive_fresh pc.env TermPost tid (fun _ _ => iprop(False)) (callers ++ [caller_fr]) frOk_sl up _ t_cmp .Bool ⟨1⟩ ⟨0⟩ hbbOk (by rcases hb_ok_pre with rfl | rfl <;> simp [frOk_sl, SpecList.len]) (by rcases hb_ok_pre with rfl | rfl <;> rfl) hfcmp hlay_b hnone_cmp hsz_b)
      inext; iintro %id_cmp %ba_cmp %_ Htok_cmp Hun_cmp
      let pt_cmp : ThinPointer (BasicProvenance Unit) := { addr := ba_cmp, provenance := some (id_cmp, ()) }
      let locs3 := frOk_sl.locals.insertOnly t_cmp pt_cmp
      let frOk_ass : StackFrame (BasicMem T) := { frOk_sl with locals := locs3, next_stmt := b_ok_pre.length + 1 }
      have hsorted3 := specMapSorted_insertOnly _ t_cmp pt_cmp hsorted2
      have hperm3 := (LLBC.specMap_perm_insertOnly_of_get_none _ t_cmp pt_cmp hnone_cmp).trans (List.Perm.cons _ hperm2)
      iapply (live_wp_assign_binop_rel_lc_uninit hwide pc.env TermPost tid (fun _ _ => iprop(False)) (callers ++ [caller_fr]) frOk_ass up _ t_cmp .Gt t_old (Int.ofNat maxRefcount) (IntType.usizeTy T) pt_cmp pt_old (.own 1) (Int.ofNat oldCount)
        hbbOk (by rcases hb_ok_pre with rfl | rfl <;> simp [frOk_ass, SpecList.len]) (by rcases hb_ok_pre with rfl | rfl <;> rfl) hfcmp hfold (specMap_get_of_perm_sorted hsorted3 hperm3 (by simp)) (specMap_get_of_perm_sorted hsorted3 hperm3 (by simp)) hwf_b hwf_u (by intro h; cases h))
      inext; isplitl [Hun_cmp]; { iexact Hun_cmp }; isplitl [Hpt_old]; { iexact Hpt_old }; iintro Hpt_cmp Hpt_old
      let frOk_sw : StackFrame (BasicMem T) := { frOk_ass with next_stmt := b_ok_pre.length + 2 }
      rw [show ({ frOk_ass with next_stmt := frOk_ass.next_stmt + 1 } : StackFrame (BasicMem T)) = frOk_sw from by dsimp only [frOk_ass, frOk_sw]; simp [Int.add_assoc]]
      have hbbOk_sw := hbbOk; rw [hu8_ty] at hbbOk_sw
      iapply (live_wp_switch_bool_transmute pc.env TermPost tid (fun _ _ => iprop(False)) (callers ++ [caller_fr]) frOk_sw up _ t_cmp ⟨[(0, b_ret)]⟩ b_abort b_abort b_ret pt_cmp (.own 1) (evalIntRelBool .Gt (Int.ofNat oldCount) (Int.ofNat maxRefcount))
        hbbOk_sw (by rcases hb_ok_pre with rfl | rfl <;> simp [frOk_sw, SpecList.len]) rfl rfl rfl hfcmp (specMap_get_of_perm_sorted hsorted3 hperm3 (by simp)) hwf_b)
      inext; isplitl [Hpt_cmp]; { iexact Hpt_cmp }
      isplit
      · -- True branch (`oldCount > maxRefcount`): cold `.Intrinsic .Abort` discharged cleanly by `TermPost .Abort`!
        iintro _ _; dsimp only [StackFrame.jumpToBlock]
        let frAb : StackFrame (BasicMem T) := { frOk_sw with next_block := b_abort, next_stmt := 0 }
        iapply (cfg_region_wp_abort pc.env TermPost tid (fun _ _ => iprop(False)) (callers ++ [caller_fr]) frAb up _ [] (.Local ret) ub_ab hbbAbort rfl rfl iprop(TermPost .Abort))
        · iintro Ht'
          ihave Hpl := iwp_evalPlace_local (threadWP pc.env TermPost) NoErrPost tid (Ms := ⊤)
            { stack := (callers ++ [caller_fr]) ++ [frAb], state := .Enabled, unwind_payloads := up }
            pc.env ret frAb arcSem.resolvedTy.ty ret_ptr (Thread.curFrame_append_singleton ..) hfret (specMap_get_of_perm_sorted hsorted3 hperm3 (by simp)) $$ []; { itrivial }
          iapply wpi_wand $$ Hpl; iintro %r %hr; subst hr; dsimp only
          iapply arc_abort_evalArgs_nil; iexact Ht'
        · inext; iexact Hterm
      · -- False branch (`oldCount ≤ maxRefcount`): construct `Arc { ptr }`, pack `arcRel.hiOwnVal`, return!
        iintro %heval_f Hpt_cmp; dsimp only [StackFrame.jumpToBlock]
        have hle_max : oldCount ≤ maxRefcount := by
          have hgt_f : ¬ (maxRefcount < oldCount) := by
            intro hgt
            have hbt : evalIntRelBool .Gt (Int.ofNat oldCount) (Int.ofNat maxRefcount) = true := by
              change decide ((Int.ofNat maxRefcount : Int) < Int.ofNat oldCount) = true
              exact decide_eq_true (Int.ofNat_lt.mpr hgt)
            rw [hbt] at heval_f; cases heval_f
          omega
        irevert Hown_opt; simp only [hle_max, ↓reduceIte]; iintro Hown_opt
        let frR : StackFrame (BasicMem T) := { frOk_sw with next_block := b_ret, next_stmt := 0 }
        have hrem3_c := specMap_remove_perm_of_sorted locs3 t_cmp pt_cmp hsorted3 (specMap_get_of_perm_sorted hsorted3 hperm3 (by simp))
        iapply (live_wp_storageDead pc.env TermPost tid (fun _ _ => iprop(False)) (callers ++ [caller_fr]) frR up _ t_cmp .Bool ⟨1⟩ ⟨0⟩ pt_cmp (locs3.remove t_cmp).2 id_cmp (.Bool false) hbbRet
          (by cases retagRet <;> simp [frR, SpecList.len]) (by cases retagRet <;> rfl) hfcmp hlay_b (Prod.ext hrem3_c.1 rfl) rfl)
        inext; isplitl [Htok_cmp]; { iexact Htok_cmp }; isplitl [Hpt_cmp]; { iexact Hpt_cmp }
        let locs4 := (locs3.remove t_cmp).2
        have hsorted4 := hrem3_c.2.1
        have hperm4 : List.Perm locs4.entries ((t_old, pt_old) :: (t_ptr, pt_ptr) :: [(ret, ret_ptr), (a0, p0)]) := (hrem3_c.2.2.symm.trans hperm3).cons_inv
        have hrem4_o := specMap_remove_perm_of_sorted locs4 t_old pt_old hsorted4 (specMap_get_of_perm_sorted hsorted4 hperm4 (by simp))
        let frR_sdO : StackFrame (BasicMem T) := { frR with locals := locs4, next_stmt := 1 }
        rw [show ({ frR with locals := (locs3.remove t_cmp).2, next_stmt := frR.next_stmt + 1 } : StackFrame (BasicMem T)) = frR_sdO from rfl]
        iapply (live_wp_storageDead pc.env TermPost tid (fun _ _ => iprop(False)) (callers ++ [caller_fr]) frR_sdO up _ t_old (.Int (IntType.usizeTy T)) uSz uAl pt_old (locs4.remove t_old).2 id_old (.Int (Int.ofNat oldCount)) hbbRet
          (by cases retagRet <;> simp [frR_sdO, SpecList.len]) (by cases retagRet <;> rfl) hfold hlay_u (Prod.ext hrem4_o.1 rfl) rfl)
        inext; isplitl [Htok_old]; { iexact Htok_old }; isplitl [Hpt_old]; { iexact Hpt_old }
        let locs5 := (locs4.remove t_old).2
        have hsorted5 := hrem4_o.2.1
        have hperm5 : List.Perm locs5.entries ((t_ptr, pt_ptr) :: [(ret, ret_ptr), (a0, p0)]) := (hrem4_o.2.2.symm.trans hperm4).cons_inv
        let frR_assP : StackFrame (BasicMem T) := { frR_sdO with locals := locs5, next_stmt := 2 }
        rw [show ({ frR_sdO with locals := (locs4.remove t_old).2, next_stmt := frR_sdO.next_stmt + 1 } : StackFrame (BasicMem T)) = frR_assP from by dsimp only [frR_sdO, frR_assP, locs5]; rfl]
        have hassP : ▷ (live_place_pts_uninit T pc.env { ptr := pt_ptr.widen none, aligned := true } (.own 1) rawPtrTy ∗
            live_place_pts T pc.env { ptr := p0.widen none, aligned := true } (.own 1) (.Ptr p.ptr) (.Ptr (.Ref .Immutable arcPt)) ∗
            arcSem.shrPlace γt q p (br.mkVal w.ptr) ∗
            live_place_inbounds T p (Target.ptrSize T) ∗
            (live_place_pts T pc.env { ptr := pt_ptr.widen none, aligned := true } (.own 1) (.Ptr (w.ptr.widen none)) rawPtrTy -∗
              live_place_pts T pc.env { ptr := p0.widen none, aligned := true } (.own 1) (.Ptr p.ptr) (.Ptr (.Ref .Immutable arcPt)) -∗
              arcSem.shrPlace γt q p (br.mkVal w.ptr) -∗
              cfg_region_wp pc.env TermPost tid (fun _ _ => iprop(False)) { stack := (callers ++ [caller_fr]) ++ [{ frR_assP with next_stmt := frR_assP.next_stmt + 1 }], state := .Enabled, unwind_payloads := up })) ⊢
            cfg_region_wp pc.env TermPost tid (fun _ _ => iprop(False)) { stack := (callers ++ [caller_fr]) ++ [frR_assP], state := .Enabled, unwind_payloads := up } := by
          refine live_wp_assign_place_uninit pc.env TermPost tid (fun _ _ => iprop(False)) (callers ++ [caller_fr]) frR_assP up _ (.Local t_ptr) (.Load (.Field (.Deref (.Load (.Local a0)) arcSem.resolvedTy.ty) 0)) _ hbbRet (by cases retagRet <;> simp [frR_assP, SpecList.len]) (by cases retagRet <;> rfl) ?_
          iintro ⟨Hup, Hp0', Hspl', #Hinb_p', Hk⟩
          let thR : Thread (BasicMem T) := { stack := (callers ++ [caller_fr]) ++ [frR_assP], state := .Enabled, unwind_payloads := up }
          ihave Hpl := iwp_evalPlace_local (threadWP pc.env TermPost) NoErrPost tid (Ms := ⊤) thR pc.env t_ptr frR_assP rawPtrTy pt_ptr (Thread.curFrame_append_singleton ..) hfptr (specMap_get_of_perm_sorted hsorted5 hperm5 (by simp)) $$ []; { itrivial }
          iapply wpi_wand $$ Hpl; iintro %r1 %hr1; subst hr1; dsimp only
          ihave Hld := arc_evalValue_load_arc_field0 TermPost tid H_T L arcSem br γt q p w thR frR_assP a0 p0 arcPt rawPtrTy (Thread.curFrame_append_singleton ..) hfa0 (specMap_get_of_perm_sorted hsorted5 hperm5 (by simp)) hp_al hp_meta hp_pos hp_align hp_inb hwf_a0 harcPt_lay hraw_ty harc_ty harc_lay (hmr w.ptr) (hShrPts γt) hd_arc $$ [Hp0' Hspl']; { isplitl [Hp0']; { iexact Hp0' }; isplitl [Hspl']; { iexact Hspl' }; iexact Hinb_p' }
          iapply wpi_wand $$ Hld; iintro %r2 ⟨%hr2, Hp0'', Hspl'', _⟩; obtain ⟨hr2a, hr2b⟩ := hr2; rw [hr2a, hr2b]; dsimp only
          isplitr; { ipureintro; exact ⟨rfl, hwide, hwf_raw⟩ }; isplitl [Hup]; { iexact Hup }
          isplitr; { unfold val_valid ptr_valid PtrType.safePointee; rw [hraw_ty]; isplitr; { ipureintro; exact hw_valid.1 }; isplitr; { ipureintro; exact hw_valid.2 }; itrivial }
          iintro Hpt_ptr'; iexists (callers ++ [caller_fr]), frR_assP; isplitr; { ipureintro; exact ⟨rfl, rfl⟩ }; iapply Hk $$ Hpt_ptr' Hp0'' Hspl''
        iapply hassP; inext; isplitl [Hun_ptr]; { iexact Hun_ptr }; isplitl [Hp0]; { iexact Hp0 }; isplitl [Hspl]; { iexact Hspl }; isplitr; { iexact Hinb_p }; iintro Hpt_ptr Hp0 Hspl
        let frR_ass : StackFrame (BasicMem T) := { frR_assP with next_stmt := 3 }
        rw [show ({ frR_assP with next_stmt := frR_assP.next_stmt + 1 } : StackFrame (BasicMem T)) = frR_ass from rfl]
        iapply (arc_step_assign_tuple1_uninit hwide pc.env TermPost tid (fun _ _ => iprop(False)) (callers ++ [caller_fr]) frR_ass up _ ret t_ptr rawPtrTy arcSem.resolvedTy.ty (arcTupleHead T) ret_ptr pt_ptr (.own 1) (.Ptr (w.ptr.widen none)) (val_valid T pc.env (.Ptr (w.ptr.widen none)) rawPtrTy)
          harc_ty hbbRet (by cases retagRet <;> simp [frR_ass, SpecList.len]) (by cases retagRet <;> rfl) hfret (specMap_get_of_perm_sorted hsorted5 hperm5 (by simp)) hfptr (specMap_get_of_perm_sorted hsorted5 hperm5 (by simp)) hwf_ret hwf_raw hd_raw)
        inext; isplitl [Hun_ret]; { iexact Hun_ret }; isplitl [Hpt_ptr]; { iexact Hpt_ptr }; isplitr; { iexact Hv_raw }; iintro Hpret Hpt_ptr _
        ihave Hown_hi := (arc_hiOwnVal_pack H_T L arcSem br γt x w.ptr (br.mkMrVal w.ptr) rfl hw_valid) $$ Hown_opt
        have hd_arc_ret : (arcHiTyRelWithSem H_T L arcSem br).hiOwnVal γt x (br.mkMrVal w.ptr) ⊢@{IProp GF}
            WPi (embedLangStep tid (pc.env.checkValueDerefLang (br.mkMrVal w.ptr) arcSem.resolvedTy.ty).run) @>
              langH T (threadWP pc.env TermPost) NoErrPost; ⊤
              {{ fun () => (arcHiTyRelWithSem H_T L arcSem br).hiOwnVal γt x (br.mkMrVal w.ptr) }} :=
          (arcHiTyRelWithSem H_T L arcSem br).hiOwnVal_check_deref (threadWP pc.env TermPost) ⊤ tid γt x (br.mkMrVal w.ptr)
        irevert Hpret; rw [← hmr w.ptr]; iintro Hpret
        let preRet : SpecList Statement := [.StorageDead t_cmp, .StorageDead t_old,
          .Assign (.Local t_ptr) (.Load (.Field (.Deref (.Load (.Local a0)) arcSem.resolvedTy.ty) 0)),
          .Assign (.Local ret) (.Tuple [.Load (.Local t_ptr)] arcSem.resolvedTy.ty)]
        rw [show ({ frR_ass with next_stmt := frR_ass.next_stmt + 1 } : StackFrame (BasicMem T)) = { frR_ass with next_stmt := 4 } from rfl]
        iapply (arc_opt_validate_local_ptr hwide pc.env TermPost tid (fun _ _ => iprop(False)) (callers ++ [caller_fr])
          { frR_ass with next_stmt := 4 } up retagRet preRet [.StorageDead t_ptr] .Return .Regular
          ret arcSem.resolvedTy.ty ret_ptr (br.mkMrVal w.ptr) ((arcHiTyRelWithSem H_T L arcSem br).hiOwnVal γt x (br.mkMrVal w.ptr))
          (by dsimp only [frR_ass, frR_assP, frR_sdO, frR, preRet]; simpa [List.append_assoc] using hbbRet)
          rfl hfret (specMap_get_of_perm_sorted hsorted5 hperm5 (by simp)) hwf_ret hd_arc_ret)
        isplitl [Hpret]; { iexact Hpret }; isplitl [Hown_hi]; { iexact Hown_hi }; iintro Hpret Hown_hi
        let frR_sdP : StackFrame (BasicMem T) := { frR_ass with next_stmt := preRet.length + if retagRet then 1 else 0 }
        have hrem5_P := specMap_remove_perm_of_sorted locs5 t_ptr pt_ptr hsorted5 (specMap_get_of_perm_sorted hsorted5 hperm5 (by simp))
        iapply (live_wp_storageDead pc.env TermPost tid (fun _ _ => iprop(False)) (callers ++ [caller_fr]) frR_sdP up _ t_ptr rawPtrTy (Target.ptrSize T) (Target.ptrAlign T) pt_ptr (locs5.remove t_ptr).2 id_ptr (.Ptr (w.ptr.widen none))
          hbbRet (by dsimp only [frR_sdP, preRet]; cases retagRet <;> rfl) (by dsimp only [frR_sdP, preRet]; cases retagRet <;> rfl) hfptr hlay_raw (Prod.ext hrem5_P.1 rfl) rfl)
        inext; isplitl [Htok_ptr]; { iexact Htok_ptr }; isplitl [Hpt_ptr]; { iexact Hpt_ptr }
        let frEnd : StackFrame (BasicMem T) := { frR_sdP with locals := (locs5.remove t_ptr).2, next_stmt := preRet.length + (if retagRet then 1 else 0) + 1 }
        rw [show ({ frR_sdP with locals := (locs5.remove t_ptr).2, next_stmt := frR_sdP.next_stmt + 1 } : StackFrame (BasicMem T)) = frEnd from by cases retagRet <;> rfl]
        have hsorted_end := hrem5_P.2.1
        have hperm_end : List.Perm frEnd.locals.entries ((frEnd.func.ret, ret_ptr) :: [(a0, p0)]) := by
          dsimp only [frEnd, frR_sdP, frR_ass, frR_assP, frR_sdO, frR, frOk_sw, frOk_ass, frOk_sl, frOk, fr2, fr1, fr0]
          rw [hret]; exact (hrem5_P.2.2.symm.trans hperm5).cons_inv
        have hrl_end : frEnd.func.locals.get frEnd.func.ret = some arcSem.resolvedTy.ty := by
          dsimp only [frEnd, frR_sdP, frR_ass, frR_assP, frR_sdO, frR, frOk_sw, frOk_ass, frOk_sl, frOk, fr2, fr1, fr0]; rw [hret]; exact hfret
        have hloc_end : frEnd.locals.get frEnd.func.ret = some ret_ptr := specMap_get_of_perm_sorted hsorted_end hperm_end (by simp)
        rw [show ({ stack := callers ++ [caller_fr] ++ [frEnd], state := .Enabled, unwind_payloads := up } : Thread (BasicMem T)) = { stack := callers ++ [caller_fr, frEnd], state := .Enabled, unwind_payloads := up } by simp [List.append_assoc]]
        iapply (arc_wp_return_ptr_live hwide pc.env TermPost tid (fun _ _ => iprop(False)) caller_fr frEnd callers up _ nb ub caller_ret_ptr ret_ptr arcSem.resolvedTy.ty (br.mkMrVal w.ptr) id_ret (Target.ptrSize T) (Target.ptrAlign T) [(a0, p0)] ((arcHiTyRelWithSem H_T L arcSem br).hiOwnVal γt x (br.mkMrVal w.ptr))
          hbbRet (by dsimp only [frEnd, frR_sdP, preRet]; cases retagRet <;> simp [SpecList.len]) rfl rfl hrl_end hloc_end hperm_end hprov_ret harc_lay hwf_ret hd_arc_ret)
        isplitl [Hown_hi]; { iexact Hown_hi }; isplitl [Htok_ret]; { iexact Htok_ret }; isplitl [Hpret]; { iexact Hpret }
        isplitl [Htok0 Hp0]
        · dsimp only [listSep]; isplitl [Htok0 Hp0]
          · iapply (live_local_slot_res_of_pts pc.env frEnd.func a0 p0 id0 (Target.ptrSize T) (Target.ptrAlign T) (.Ptr p.ptr) (.Ptr (.Ref .Immutable arcPt))
              (by dsimp only [frEnd, frR_sdP, frR_ass, frR_assP, frR_sdO, frR, frOk_sw, frOk_ass, frOk_sl, frOk, fr2, fr1, fr0]; exact hfa0) hlay_a0 hprov0)
            iframe Htok0 Hp0
          · itrivial
        isplitl [HdstU]; { iexact HdstU }; iintro Hown_hi Hcaller_pts; iapply threadWP_to_cfg_region_wp
        iapply Hcont $$ [] [Hown_hi Hshr Hspl Hpool] Hcaller_pts; · ipureintro; exact Thread.jumpToBlock_append_singleton callers caller_fr .Enabled up nb
        · isplitr [Hpool]
          · isplitr; { ipureintro; rfl }
            isplitl [Hown_hi]; { irevert Hown_hi; unfold HiTyRel.hiOwnVal; dsimp only [arcHiTyRelWithSem, mkNoSafePtrHiTyRel]; iintro Hown_hi; iexact Hown_hi }
            isplitl [Hshr Hspl]; { unfold HiTyRel.shrHiPlace; dsimp only [arcHiTyRelWithSem, mkNoSafePtrHiTyRel]; iframe Hshr Hspl }; iexact Hinb_p
          · iexact Hpool
    · iintro %bb %th' _ Hfalse; iexfalso; iexact Hfalse
  · simp at hlen2

/-! ### 3.3 `<Arc<T> as Deref>::deref` (Lock-Free `&T` Projection, Arbitrary `H_T`) -/

/-- Direct lock-free `LFnSpec` for `<Arc<T> as Deref>::deref(&self) -> &T` with explicit `(p : MrPlace)`.
    Exposes `H_T.shrHiPlace γt (q * w.q_arc) (L.dataPlace w.ptr) x w.w_in w.u_in`, persistent
    `live_place_inbounds T (L.dataPlace w.ptr) dSz`, `arcSem.shrPlace γt q p u`, and the 0-step restore
    wand back into `(arcHiTyRelWithSem H_T L arcSem br).shrHiPlace γt q p x w u`! -/
noncomputable def arcDerefSpec (H_T : HiTyRel T GF Eff₀ pc) (L : ArcInnerLayout T)
    (arcSem : SemTyInterp T GF pc) (br : ArcPtrBridge pc arcSem)
    (arcPt : PointeeInfo) (dSz : Size)
    (p : MrPlace) (q : Qp) (x : H_T.HiTy) (w : ArcShrWit H_T.ShrWit) (u : LLBCVal) : LFnSpec GF :=
  arcUnsyncLFnSpec
    (fun γt args => iprop(
      ⌜args = [(.Ptr p.ptr, .Ptr (.Ref .Immutable arcPt))] ∧
        p.aligned = true ∧ p.ptr.metadata = none⌝ ∗
      (arcHiTyRelWithSem H_T L arcSem br).shrHiPlace γt q p x w u ∗
      live_place_inbounds T p (Target.ptrSize T)))
    (fun γt rv => iprop(
      ⌜rv = .Ptr (L.dataPlace w.ptr).ptr ∧
        0 < (L.dataPlace w.ptr).ptr.thin_pointer.addr ∧
        SpecInt.inBounds ((L.dataPlace w.ptr).ptr.thin_pointer.addr + dSz.bytes) .Unsigned (Target.ptrSize T) = true⌝ ∗
      H_T.shrHiPlace γt (q * w.q_arc) (L.dataPlace w.ptr) x w.w_in w.u_in ∗
      live_place_inbounds T (L.dataPlace w.ptr) dSz ∗
      arcSem.shrPlace γt q p u ∗
      live_place_inbounds T p (Target.ptrSize T) ∗
      (H_T.shrHiPlace γt (q * w.q_arc) (L.dataPlace w.ptr) x w.w_in w.u_in -∗
        arcSem.shrPlace γt q p u -∗
        (arcHiTyRelWithSem H_T L arcSem br).shrHiPlace γt q p x w u)))

/-- `wpWith`-coupled `LFnSpec` for `<Arc<T> as Deref>::deref(&self) -> &T` over `arc_deref_itree`. -/
noncomputable def arcDerefWpSpec (H_T : HiTyRel T GF Eff₀ pc) (L : ArcInnerLayout T)
    (arcSem : SemTyInterp T GF pc) (br : ArcPtrBridge pc arcSem)
    (arcPt : PointeeInfo) (dSz : Size) {Eff : _root_.ITree.Effect.{0}} (MSpecs : MagicSpecs GF Eff)
    (TermPost : TerminationInfo → IProp GF) (Φ : H_T.HiTy → IProp GF)
    (p : MrPlace) (q : Qp) (x : H_T.HiTy) (w : ArcShrWit H_T.ShrWit) (u : LLBCVal) : LFnSpec GF :=
  arcUnsyncLFnSpec
    (fun γt args => iprop(
      ⌜args = [(.Ptr p.ptr, .Ptr (.Ref .Immutable arcPt))] ∧
        p.aligned = true ∧ p.ptr.metadata = none⌝ ∗
      (arcHiTyRelWithSem H_T L arcSem br).shrHiPlace γt q p x w u ∗
      live_place_inbounds T p (Target.ptrSize T) ∗
      wpWith MSpecs ⊤ TermPost (arc_deref_itree (Eff := Eff) x) Φ))
    (fun γt rv => iprop(
      ⌜rv = .Ptr (L.dataPlace w.ptr).ptr ∧
        0 < (L.dataPlace w.ptr).ptr.thin_pointer.addr ∧
        SpecInt.inBounds ((L.dataPlace w.ptr).ptr.thin_pointer.addr + dSz.bytes) .Unsigned (Target.ptrSize T) = true⌝ ∗
      H_T.shrHiPlace γt (q * w.q_arc) (L.dataPlace w.ptr) x w.w_in w.u_in ∗
      live_place_inbounds T (L.dataPlace w.ptr) dSz ∗
      arcSem.shrPlace γt q p u ∗
      live_place_inbounds T p (Target.ptrSize T) ∗
      (H_T.shrHiPlace γt (q * w.q_arc) (L.dataPlace w.ptr) x w.w_in w.u_in -∗
        arcSem.shrPlace γt q p u -∗
        (arcHiTyRelWithSem H_T L arcSem br).shrHiPlace γt q p x w u) ∗
      Φ x))

/-- Lift `arcDerefSpec` to `arcDerefWpSpec` via `arc_lfn_wp_frame_fupd`. -/
theorem arcDeref_wp_lfn_wp_of_spec (H_T : HiTyRel T GF Eff₀ pc) (L : ArcInnerLayout T)
    (arcSem : SemTyInterp T GF pc) (br : ArcPtrBridge pc arcSem)
    (arcPt : PointeeInfo) (dSz : Size) {Eff : _root_.ITree.Effect.{0}} (MSpecs : MagicSpecs GF Eff)
    (TermPost : TerminationInfo → IProp GF) (func : Function) (Φ : H_T.HiTy → IProp GF)
    (p : MrPlace) (q : Qp) (x : H_T.HiTy) (w : ArcShrWit H_T.ShrWit) (u : LLBCVal) :
    lfn_wp pc TermPost func (arcDerefSpec H_T L arcSem br arcPt dSz p q x w u) ⊢@{IProp GF}
      lfn_wp pc TermPost func (arcDerefWpSpec H_T L arcSem br arcPt dSz MSpecs TermPost Φ p q x w u) := by
  refine arc_lfn_wp_frame_fupd pc TermPost func
    (arcDerefSpec H_T L arcSem br arcPt dSz p q x w u)
    (arcDerefWpSpec H_T L arcSem br arcPt dSz MSpecs TermPost Φ p q x w u) (fun _ => Φ x) ?_ ?_
  · intro γt args; dsimp only [arcDerefWpSpec, arcDerefSpec, arcUnsyncLFnSpec]
    iintro ⟨⟨%ha, Hshr, Hinb, Hwp⟩, Hpool⟩
    irevert Hwp; rw [arc_deref_itree, wpWith_pure]; iintro >HΦ; imodintro
    isplitl [Hshr Hinb Hpool]; { isplitr [Hpool]; { isplitr; { ipureintro; exact ha }; iframe Hshr Hinb }; iexact Hpool }; iexact HΦ
  · intro γt rv; dsimp only [arcDerefWpSpec, arcDerefSpec, arcUnsyncLFnSpec]
    iintro ⟨⟨⟨%hrv, Hd, Hinbd, Hspl, Hinbp, Hbk⟩, Hpool⟩, HΦ⟩
    imodintro; isplitr [Hpool]; { isplitr; { ipureintro; exact hrv }; iframe Hd Hinbd Hspl Hinbp Hbk HΦ }; iexact Hpool

omit [LLBCBaseGS GF] [ArcLibGS GF] in
private theorem arc_ptrOffsetInboundsLang_vs (TermPost : TerminationInfo → IProp GF) (tid : ThreadId)
    {E : CoPset} (env : GlobalEnv (BasicMem T)) (ptr : ThinPointer (BasicProvenance Unit))
    (offset : Int) (P Q : IProp GF)
    (hoff : SpecInt.inBounds offset .Signed (Target.ptrSize T) = true)
    (hres : SpecInt.inBounds (ptr.addr + offset) .Unsigned (Target.ptrSize T) = true)
    (hpos_off : 0 ≤ offset)
    (hvs : 0 < offset → P ⊢@{IProp GF} |={⊤, E}=> ∃ dq : DFrac,
      ptr_inbounds_alive T ptr offset dq ∗ (ptr_inbounds_alive T ptr offset dq ={E, ⊤}=∗ Q))
    (hz : offset = 0 → P ⊢@{IProp GF} Q) :
    P ⊢@{IProp GF} WPi (embedLangStep tid (env.ptrOffsetInboundsLang ptr offset).run) @>
      langH T (threadWP env TermPost) NoErrPost; ⊤
      {{ fun p' => iprop(⌜p' = { addr := ptr.addr + offset, provenance := ptr.provenance }⌝ ∗ Q) }} := by
  have ha1 : (liftM (assertM (SpecInt.inBounds offset .Signed (Target.ptrSize (Memory.T (BasicMem T))))
      "ptr_offset_inbounds: offset out of isize") : LangStepM (BasicMem T) Unit) = pure () := by simp [Memory.T, hoff, assertM]
  have ha2 : (liftM (assertM (SpecInt.inBounds (ptr.addr + offset) .Unsigned (Target.ptrSize (Memory.T (BasicMem T))))
      "ptr_offset_inbounds: ptr + offset out of usize") : LangStepM (BasicMem T) Unit) = pure () := by simp [Memory.T, hres, assertM]
  have htail : ∀ (m : LangStepM (BasicMem T) Unit),
      (m >>= fun _ => (liftM (assertM (SpecInt.inBounds offset .Signed (Target.ptrSize (Memory.T (BasicMem T)))) "ptr_offset_inbounds: offset out of isize") : LangStepM (BasicMem T) Unit) >>= fun _ =>
        (liftM (assertM (SpecInt.inBounds (ptr.addr + offset) .Unsigned (Target.ptrSize (Memory.T (BasicMem T)))) "ptr_offset_inbounds: ptr + offset out of usize") : LangStepM (BasicMem T) Unit) >>= fun _ =>
        pure ({ addr := ptr.addr + offset, provenance := ptr.provenance } : ThinPointer (BasicProvenance Unit))) =
      (m >>= fun _ => pure ({ addr := ptr.addr + offset, provenance := ptr.provenance } : ThinPointer (BasicProvenance Unit))) := by
    intro m; congr 1; funext _; rw [ha1, pure_bind, ha2, pure_bind]
  by_cases h0 : offset = 0
  · have hrun : (env.ptrOffsetInboundsLang ptr offset).run =
        (triggerMem (.dereferenceable { addr := ptr.addr + offset, provenance := ptr.provenance } ⟨0⟩) >>= fun _ =>
          pure ({ addr := ptr.addr + offset, provenance := ptr.provenance } : ThinPointer (BasicProvenance Unit))).run := by
      unfold GlobalEnv.ptrOffsetInboundsLang signedDereferenceableLang; rw [htail]; simp [h0, Option.unwrapM, Size.fromBytes]
    rw [hrun]; iintro HP
    iapply (wpi_lang_noErr_bind (threadWP env TermPost) NoErrPost tid ⊤ ⊤ ⊤ (triggerMem (.dereferenceable { addr := ptr.addr + offset, provenance := ptr.provenance } ⟨0⟩)))
    rw [embedLangStep_triggerMem]
    iapply (wpi_mem_dereferenceable_zero (T := T) (H := langH T (threadWP env TermPost) NoErrPost) ⊤ ⊤ _ ⟨0⟩ rfl)
    imodintro; rw [embedLangStep_pure]; iapply wpi_pure; isplitr; { ipureintro; rfl }; iapply (hz h0); iexact HP
  · have hpos : 0 < offset := Int.lt_iff_le_and_ne.mpr ⟨hpos_off, Ne.symm h0⟩
    have hsz : Size.fromBytes offset = some ⟨offset.toNat⟩ := by simp [Size.fromBytes]; omega
    have hnz : (⟨offset.toNat⟩ : Size).isZero = false := by simp [Size.isZero]; omega
    have hrun : (env.ptrOffsetInboundsLang ptr offset).run =
        (triggerMem (.dereferenceable ptr ⟨offset.toNat⟩) >>= fun () => pure { addr := ptr.addr + offset, provenance := ptr.provenance }).run := by
      unfold GlobalEnv.ptrOffsetInboundsLang signedDereferenceableLang; rw [htail]; simp [hpos, Option.unwrapM, hsz, pure_bind]
    rw [hrun]; iintro HP; ihave Hopen := (hvs hpos) $$ HP; imod Hopen with ⟨%dq, Halive, Hclose⟩
    have hpi_unpack : ptr_inbounds_alive (T := T) (GF := GF) ptr offset dq ⊢@{IProp GF}
        ∃ id kind base_addr alloc_sz alloc_al, ⌜ptr.provenance = some (id, ()) ∧
          0 ≤ ptr.addr - base_addr ∧ (ptr.addr - base_addr) + (offset.natAbs : Int) ≤ alloc_sz.bytes⌝ ∗
          alloc_info (T := T) id kind base_addr alloc_sz alloc_al ∗ alloc_alive (T := T) id kind alloc_sz dq := by
      unfold ptr_inbounds_alive; simp only [h0, hpos, ↓reduceIte]; iintro H; iexact H
    icases hpi_unpack $$ Halive with ⟨%id, %kind, %ba, %asz, %aal, ⟨%hprov, %hge, %hle⟩, #Hinfo, Hal⟩
    iapply (wpi_lang_noErr_bind (threadWP env TermPost) NoErrPost tid E ⊤ ⊤ (triggerMem (.dereferenceable ptr ⟨offset.toNat⟩)))
    rw [embedLangStep_triggerMem]
    have hlen_pos : (⟨offset.toNat⟩ : Size).bytes = (offset.natAbs : Int) := by
      simp only [Size.bytes, Int.ofNat_natAbs_of_nonneg hpos_off]; exact Int.toNat_of_nonneg hpos_off
    iapply (wpi_mem_dereferenceable_alive (T := T) (H := langH T (threadWP env TermPost) NoErrPost) E ⊤ ptr ⟨offset.toNat⟩ id kind ba asz aal dq hnz hprov hge (by simpa [hlen_pos] using hle)) $$ Hinfo Hal
    iintro Hal'
    have hpi_mk : alloc_info (T := T) id kind ba asz aal ∗ alloc_alive (T := T) id kind asz dq ⊢@{IProp GF} ptr_inbounds_alive T ptr offset dq := by
      iintro ⟨#Hi, Hal''⟩; unfold ptr_inbounds_alive; simp only [h0, hpos, ↓reduceIte]
      iexists id, kind, ba, asz, aal; isplitr; { ipureintro; exact ⟨hprov, hge, hle⟩ }; isplitr; { iexact Hi }; iexact Hal''
    ihave Hpi' := hpi_mk $$ [Hal']; { isplitr; { iexact Hinfo }; iexact Hal' }
    ihave Hcq := Hclose $$ Hpi'
    imod Hcq with HQ; imodintro; rw [embedLangStep_pure]; iapply wpi_pure; isplitr; { ipureintro; rfl }; iexact HQ

private theorem arc_step_assign_addrOf_data_uninit (hwide : Target.WidePtrWf T)
    (TermPost : TerminationInfo → IProp GF) (tid : ThreadId)
    (callers : SpecList (StackFrame (BasicMem T))) (fr : StackFrame (BasicMem T)) (up : SpecList (ThinPointer (BasicProvenance Unit)))
    (blk : BasicBlock) (dst src : LocalName) (dPt : PointeeInfo) (dSz uSz : Size) (dAl uAl : Align) (rawPtrTy : Ty)
    (H_T : HiTyRel T GF Eff₀ pc) (L : ArcInnerLayout T) (arcSem : SemTyInterp T GF pc) (br : ArcPtrBridge pc arcSem)
    (γt : LLBCThreadId) (q : Qp) (x : H_T.HiTy) (w : ArcShrWit H_T.ShrWit)
    (dst_ptr ptr_loc : ThinPointer (BasicProvenance Unit))
    (hblk : fr.func.blocks.get fr.next_block = some blk) (hne : (fr.next_stmt == blk.statements.len) = false)
    (hstmt : blk.statements.indexAtM fr.next_stmt = .ret (.Assign (.Local dst) (.AddrOf (.Field (.Deref (.Load (.Local src)) L.innerTy) L.dataIdx) (.Ref .Immutable dPt))))
    (hfdst : fr.func.locals.get dst = some (.Ptr (.Ref .Immutable dPt))) (hdst : fr.locals.get dst = some dst_ptr)
    (hfsrc : fr.func.locals.get src = some rawPtrTy) (hsrc : fr.locals.get src = some ptr_loc)
    (hwf_dst : (Ty.Ptr (.Ref .Immutable dPt)).Wf T pc.env.prog) (hwf_raw : rawPtrTy.Wf T pc.env.prog)
    (hraw_ty : rawPtrTy = .Ptr (.Raw .None)) (hdata_eq : L.dataTy = H_T.semInterp.resolvedTy.ty)
    (hlay_in : L.innerTy.layout? T = some (.Sized L.innerSize L.innerAlign))
    (hlay_d : H_T.semInterp.resolvedTy.ty.layout? T = some (.Sized dSz dAl))
    (hdPt_lay : dPt.layout = .Sized dSz dAl) (hdPt_inh : dPt.inhabited = true)
    (hlay_u : (Ty.Int (IntType.usizeTy T)).layout? T = some (.Sized uSz uAl)) (hu_pos : 0 < uSz.bytes)
    (hfit_cnt : L.countOff.raw + uSz.raw ≤ L.innerSize.raw) (hfit_data : L.dataOff.raw + dSz.raw ≤ L.innerSize.raw)
    (hw_al : L.innerAlign.isAligned w.ptr.addr = true) (hd_al : dAl.isAligned (L.dataPlace w.ptr).ptr.thin_pointer.addr = true)
    (hd_nz : (L.dataPlace w.ptr).ptr.thin_pointer.addr ≠ 0)
    (hd_inb : SpecInt.inBounds (L.dataPlace w.ptr).ptr.thin_pointer.addr .Unsigned (Target.ptrSize T) = true)
    (hd_sz_inb : SpecInt.inBounds dSz.bytes .Signed (Target.ptrSize T) = true)
    (hoff_inb : SpecInt.inBounds L.dataOff.bytes .Signed (Target.ptrSize T) = true) :
    ▷ (live_place_pts_uninit T pc.env { ptr := dst_ptr.widen none, aligned := true } (.own 1) (.Ptr (.Ref .Immutable dPt)) ∗
        live_place_pts T pc.env { ptr := ptr_loc.widen none, aligned := true } (.own 1) (.Ptr (w.ptr.widen none)) rawPtrTy ∗
        arcShrRel H_T L arcSem br γt q x w (br.mkVal w.ptr) ∗
        (live_place_pts T pc.env { ptr := dst_ptr.widen none, aligned := true } (.own 1) (.Ptr (L.dataPlace w.ptr).ptr) (.Ptr (.Ref .Immutable dPt)) -∗
          live_place_pts T pc.env { ptr := ptr_loc.widen none, aligned := true } (.own 1) (.Ptr (w.ptr.widen none)) rawPtrTy -∗
          arcShrRel H_T L arcSem br γt q x w (br.mkVal w.ptr) -∗
          cfg_region_wp pc.env TermPost tid (fun _ _ => iprop(False)) { stack := callers ++ [{ fr with next_stmt := fr.next_stmt + 1 }], state := .Enabled, unwind_payloads := up })) ⊢
      cfg_region_wp pc.env TermPost tid (fun _ _ => iprop(False)) { stack := callers ++ [fr], state := .Enabled, unwind_payloads := up } := by
  let in_th : Thread (BasicMem T) := { stack := callers ++ [fr], state := .Enabled, unwind_payloads := up }
  refine live_wp_assign_place_uninit pc.env TermPost tid (fun _ _ => iprop(False)) callers fr up blk (.Local dst) (.AddrOf (.Field (.Deref (.Load (.Local src)) L.innerTy) L.dataIdx) (.Ref .Immutable dPt)) _ hblk hne hstmt ?_
  iintro ⟨Hdst, Hsrc, Hshr, Hk⟩
  have hno_raw : rawPtrTy.hasNoSafePtrs = true := by rw [hraw_ty]; simp [Ty.hasNoSafePtrs, PtrType.safePointee]
  have hsz_d : pc.env.computeSize dPt.layout (L.dataPlace w.ptr).ptr.metadata = .ret dSz := by rw [hdPt_lay]; rfl
  have hvs_d : arcShrRel H_T L arcSem br γt q x w (br.mkVal w.ptr) ⊢@{IProp GF} |={⊤, (⊤ \ ↑arcShrInvN) \ ↑(arcHiInvN w.γ)}=> ∃ dq,
      ptr_inbounds_alive T (L.dataPlace w.ptr).ptr.thin_pointer dSz.bytes dq ∗
      (ptr_inbounds_alive T (L.dataPlace w.ptr).ptr.thin_pointer dSz.bytes dq ={((⊤ \ ↑arcShrInvN) \ ↑(arcHiInvN w.γ)), ⊤}=∗
        arcShrRel H_T L arcSem br γt q x w (br.mkVal w.ptr)) :=
    arc_shrRel_data_inbounds_vs H_T L arcSem br γt q x w (br.mkVal w.ptr) uSz dSz uAl hu_pos hlay_u hfit_cnt hfit_data
  have hpv_d : ⊢@{IProp GF} ptr_valid T pc.env (L.dataPlace w.ptr).ptr (.Ref .Immutable dPt) := by
    unfold ptr_valid PtrType.safePointee
    have hmk : PtrType.metaKind (.Ref .Immutable dPt) = .None := by simp [PtrType.metaKind, LayoutStrategy.metaKind, hdPt_lay]
    isplitr; { ipureintro; exact hd_inb }
    isplitr; { ipureintro; rw [hmk]; trivial }
    iexists dSz, dAl; ipureintro; exact ⟨by rw [hdPt_lay]; rfl, by rw [hdPt_lay]; rfl, hd_sz_inb, hd_nz, hd_al, hdPt_inh⟩
  ihave #Hpv_d := hpv_d
  ihave Hpl := iwp_evalPlace_local (threadWP pc.env TermPost) NoErrPost tid (Ms := ⊤) in_th pc.env dst fr (.Ptr (.Ref .Immutable dPt)) dst_ptr (Thread.curFrame_append_singleton ..) hfdst hdst $$ []; { itrivial }
  iapply wpi_wand $$ Hpl; iintro %res %hres; subst hres; dsimp only
  apply (iwp_evalValue_addrOf (threadWP pc.env TermPost) NoErrPost tid)
  iintro ⟨⟨⟨⟨Hdst, Hsrc⟩, Hshr⟩, Hk⟩, #Hpv_d⟩
  -- Step `.Field (.Deref (.Load (.Local src)) L.innerTy) L.dataIdx` directly
  unfold Thread.evalPlaceLang
  iapply (wpi_lang_noErr_bind (threadWP pc.env TermPost) NoErrPost tid ⊤ ⊤ ⊤ (in_th.evalPlaceLang pc.env (.Deref (.Load (.Local src)) L.innerTy)))
  have hd_raw_place : live_place_pts T pc.env { ptr := ptr_loc.widen none, aligned := true } (.own 1) (.Ptr (w.ptr.widen none)) rawPtrTy ⊢@{IProp GF}
      WPi (embedLangStep tid (in_th.evalPlaceLang pc.env (.Deref (.Load (.Local src)) L.innerTy)).run) @> langH T (threadWP pc.env TermPost) NoErrPost; ⊤
        {{ fun ((root, ty), th1) => iprop(⌜root = { ptr := w.ptr.widen none, aligned := true } ∧ ty = L.innerTy ∧ th1 = in_th⌝ ∗
          live_place_pts T pc.env { ptr := ptr_loc.widen none, aligned := true } (.own 1) (.Ptr (w.ptr.widen none)) rawPtrTy) }} := by
    apply (iwp_evalPlace_deref_raw (threadWP pc.env TermPost) NoErrPost tid)
    iintro Hp_src
    ihave Hld := iwp_evalValue_load_local_noSafePtrs_live (threadWP pc.env TermPost) NoErrPost tid in_th pc.env fr src rawPtrTy ptr_loc (.own 1) (.Ptr (w.ptr.widen none)) (Thread.curFrame_append_singleton ..) hfsrc hsrc hwf_raw hno_raw $$ Hp_src
    iapply wpi_wand $$ Hld; iintro %r ⟨%hr, Hp_src'⟩; subst hr; dsimp only
    iexists (w.ptr.widen none), (.Raw .None), (.Sized L.innerSize L.innerAlign), L.innerAlign
    isplitr; { ipureintro; exact ⟨rfl, hraw_ty, rfl, Ty.layout_eq_ret_of_layout? T _ _ hlay_in, rfl⟩ }
    isplitr; { ipureintro; simp [ThinPointer.widen, hw_al] }; iexact Hp_src'
  ihave Hroot := hd_raw_place $$ Hsrc
  iapply wpi_wand $$ Hroot; iintro %r ⟨⟨%hr1, %hr2, %hr3⟩, Hsrc⟩; rcases r with ⟨⟨root, ty⟩, th1⟩; subst hr1 hr2 hr3
  have hcond : (decide (↑L.dataIdx ≥ (0 : Int)) && decide (↑L.dataIdx < SpecList.len L.sizedFields)) = true := by
    rcases L.fields_cases with ⟨_, hd1, _⟩ | ⟨_, hd0, _⟩
    · simp [hd1, L.hLen, SpecList.len]
    · simp [hd0, L.hLen, SpecList.len]
  have hidx_f : (liftM (SpecList.indexAtM L.sizedFields L.dataIdx) : LangStepM (BasicMem T) (Offset × Ty)) = pure (L.dataOff, H_T.semInterp.resolvedTy.ty) := by
    change Specr.ITree.liftPanic (Functor.map Except.ok _) = _
    rcases L.fields_cases with ⟨_, hd1, hsf⟩ | ⟨_, hd0, hsf⟩
    · simp [hd1, hsf, SpecList.indexAtM, Option.unwrapM, hdata_eq]; rfl
    · simp [hd0, hsf, SpecList.indexAtM, Option.unwrapM, hdata_eq]; rfl
  have hlay_l : (liftM ((Ty.Tuple L.sizedFields L.headLay none).layout (Memory.T (BasicMem T))) : LangStepM (BasicMem T) LayoutStrategy) = pure (.Sized L.innerSize L.innerAlign) := by
    have hlay_in' : (Ty.Tuple L.sizedFields L.headLay none).layout? T = some (.Sized L.innerSize L.innerAlign) := hlay_in
    change Specr.ITree.liftPanic (Functor.map Except.ok ((Ty.Tuple L.sizedFields L.headLay none).layout T)) = _
    rw [Ty.layout_eq_ret_of_layout? T _ _ hlay_in']; rfl
  have hsz_l : (liftM (pc.env.computeSize (.Sized L.innerSize L.innerAlign) (w.ptr.widen none).metadata) : LangStepM (BasicMem T) Size) = pure L.innerSize := rfl
  have hle_d : (liftM (assertM (L.dataOff ≤ L.innerSize) "evalPlace Field: offset exceeds type size") : LangStepM (BasicMem T) Unit) = pure () := by
    have hle : L.dataOff ≤ L.innerSize := by change L.dataOff.raw ≤ L.innerSize.raw; omega
    simp [hle, assertM]
  have hflay_l : (liftM (H_T.semInterp.resolvedTy.ty.layout (Memory.T (BasicMem T))) : LangStepM (BasicMem T) LayoutStrategy) = pure (.Sized dSz dAl) := by
    change Specr.ITree.liftPanic (Functor.map Except.ok (H_T.semInterp.resolvedTy.ty.layout T)) = _
    rw [Ty.layout_eq_ret_of_layout? T _ _ hlay_d]; rfl
  dsimp only [ArcInnerLayout.innerTy]; rw [hcond]; simp only [↓reduceIte]; rw [hidx_f, pure_bind]; dsimp only; rw [hlay_l, pure_bind, hsz_l, pure_bind, hle_d, pure_bind]
  iapply (wpi_lang_noErr_bind (threadWP pc.env TermPost) NoErrPost tid ⊤ ⊤ ⊤ (pc.env.ptrOffsetInboundsLang (w.ptr.widen none).thin_pointer L.dataOff.bytes))
  have hd_inb_w : SpecInt.inBounds ((w.ptr.widen none).thin_pointer.addr + L.dataOff.bytes) .Unsigned (Target.ptrSize T) = true := hd_inb
  have hvs_off : 0 < L.dataOff.bytes → arcShrRel H_T L arcSem br γt q x w (br.mkVal w.ptr) ∗ live_place_pts T pc.env { ptr := ptr_loc.widen none, aligned := true } (.own 1) (.Ptr (w.ptr.widen none)) rawPtrTy ⊢@{IProp GF}
      |={⊤, (⊤ \ ↑arcShrInvN) \ ↑(arcHiInvN w.γ)}=> ∃ dq,
        ptr_inbounds_alive T (w.ptr.widen none).thin_pointer L.dataOff.bytes dq ∗
        (ptr_inbounds_alive T (w.ptr.widen none).thin_pointer L.dataOff.bytes dq ={((⊤ \ ↑arcShrInvN) \ ↑(arcHiInvN w.γ)), ⊤}=∗
          arcShrRel H_T L arcSem br γt q x w (br.mkVal w.ptr) ∗ live_place_pts T pc.env { ptr := ptr_loc.widen none, aligned := true } (.own 1) (.Ptr (w.ptr.widen none)) rawPtrTy) := by
    intro hpos
    iintro ⟨Hshr', Hsrc'⟩
    imod (arc_shrRel_extract_inner_inbounds H_T L arcSem br γt q x w (br.mkVal w.ptr)) $$ Hshr' with ⟨Hshr', #Hinb_in⟩
    ihave Hopen_cnt := arc_shrRel_count_inbounds_vs H_T L arcSem br γt q x w (br.mkVal w.ptr) uSz uAl hlay_u hfit_cnt $$ Hshr'
    imod Hopen_cnt with ⟨%dq0, Hpi_cnt, Hclose_cnt⟩
    have hfit_o : Size.ZERO.raw + L.dataOff.raw ≤ L.innerSize.raw := by simp [Size.ZERO]; omega
    ihave #Hinb_o := live_place_inbounds_offset (T := T) (GF := GF) (L.innerPlace w.ptr) L.innerSize Size.ZERO L.dataOff hfit_o $$ Hinb_in
    have hoff_z : placeOffset (L.innerPlace w.ptr) Size.ZERO = L.innerPlace w.ptr := by cases w.ptr; simp [placeOffset, ArcInnerLayout.innerPlace, ThinPointer.widen, Size.ZERO, Size.bytes]
    irevert Hinb_o; rw [hoff_z]; iintro #Hinb_o
    have hfit_c : L.countOff.raw + uSz.raw ≤ L.innerSize.raw := hfit_cnt
    ihave #Hinb_c := live_place_inbounds_offset (T := T) (GF := GF) (L.innerPlace w.ptr) L.innerSize L.countOff uSz hfit_c $$ Hinb_in
    have hprov_eq : (placeOffset (L.innerPlace w.ptr) L.countOff).ptr.thin_pointer.provenance = (L.innerPlace w.ptr).ptr.thin_pointer.provenance := rfl
    have hcp : (placeOffset (L.innerPlace w.ptr) L.countOff).ptr.thin_pointer = L.countPtr w.ptr := rfl
    icases arc_ptr_inbounds_alive_of_inbounds_transfer (placeOffset (L.innerPlace w.ptr) L.countOff) (L.innerPlace w.ptr) uSz L.dataOff dq0 hu_pos hprov_eq $$ [Hpi_cnt] with ⟨%dq1, Hpi_o, Htr⟩
    · isplitr; { iexact Hinb_c }; isplitr; { iexact Hinb_o }; rw [hcp]; iexact Hpi_cnt
    imodintro; iexists dq1
    isplitl [Hpi_o]; { irevert Hpi_o; dsimp only [ArcInnerLayout.innerPlace]; iintro Hpi_o; iexact Hpi_o }
    iintro Hpi_o'
    ihave Hpi_cnt' := Htr $$ [Hpi_o']; { irevert Hpi_o'; dsimp only [ArcInnerLayout.innerPlace]; iintro Hpi_o'; iexact Hpi_o' }
    ihave Hcl_cnt := Hclose_cnt $$ [Hpi_cnt']; { rw [← hcp]; iexact Hpi_cnt' }
    imod Hcl_cnt with Hshr''; imodintro; iframe Hshr'' Hsrc'
  ihave Hpo := (arc_ptrOffsetInboundsLang_vs TermPost tid (E := (⊤ \ ↑arcShrInvN) \ ↑(arcHiInvN w.γ)) pc.env (w.ptr.widen none).thin_pointer L.dataOff.bytes
    iprop(arcShrRel H_T L arcSem br γt q x w (br.mkVal w.ptr) ∗ live_place_pts T pc.env { ptr := ptr_loc.widen none, aligned := true } (.own 1) (.Ptr (w.ptr.widen none)) rawPtrTy)
    iprop(arcShrRel H_T L arcSem br γt q x w (br.mkVal w.ptr) ∗ live_place_pts T pc.env { ptr := ptr_loc.widen none, aligned := true } (.own 1) (.Ptr (w.ptr.widen none)) rawPtrTy)
    hoff_inb hd_inb_w (by change (0 : Int) ≤ L.dataOff.bytes; simp [Size.bytes]) hvs_off (fun _ => .rfl)) $$ [Hshr Hsrc]
  · iframe Hshr Hsrc
  iapply wpi_wand $$ Hpo; iintro %p' ⟨%hp', Hshr, Hsrc⟩; subst hp'; rw [hflay_l, pure_bind, embedLangStep_pure]; iapply wpi_pure
  simp only [LayoutStrategy.isSized, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
  have hp_d_ptr : ({ addr := (w.ptr.widen none).thin_pointer.addr + L.dataOff.bytes, provenance := (w.ptr.widen none).thin_pointer.provenance } : ThinPointer (BasicProvenance Unit)).widen none = (L.dataPlace w.ptr).ptr := rfl
  rw [hp_d_ptr]
  iexists callers, fr, (arcShrRel H_T L arcSem br γt q x w (br.mkVal w.ptr))
  isplitr
  · ipureintro; refine ⟨rfl, iwp_checkPtrDerefLang_inbounds_vs (threadWP pc.env TermPost) NoErrPost tid pc.env (L.dataPlace w.ptr).ptr (.Ref .Immutable dPt) dPt dSz _ _ rfl hsz_d hvs_d⟩
  isplitr; { iexact Hpv_d }; isplitl [Hshr]; { iexact Hshr }
  iintro ⟨#Hpv', Hshr⟩
  isplitr; { ipureintro; exact ⟨trivial, hwide, hwf_dst⟩ }; isplitl [Hdst]; { iexact Hdst }
  isplitr; { iapply live_val_valid_ptr $$ Hpv' }; iintro Hdst'
  iexists callers, fr; isplitr; { ipureintro; exact ⟨rfl, rfl⟩ }; iapply Hk $$ Hdst' Hsrc Hshr

private theorem arc_step_assign_addrOf_deref_ref_data_uninit (hwide : Target.WidePtrWf T)
    (TermPost : TerminationInfo → IProp GF) (tid : ThreadId)
    (callers : SpecList (StackFrame (BasicMem T))) (fr : StackFrame (BasicMem T)) (up : SpecList (ThinPointer (BasicProvenance Unit)))
    (blk : BasicBlock) (dst src : LocalName) (dPt : PointeeInfo) (dSz uSz : Size) (dAl uAl : Align)
    (H_T : HiTyRel T GF Eff₀ pc) (L : ArcInnerLayout T) (arcSem : SemTyInterp T GF pc) (br : ArcPtrBridge pc arcSem)
    (γt : LLBCThreadId) (q : Qp) (x : H_T.HiTy) (w : ArcShrWit H_T.ShrWit)
    (dst_ptr src_ptr : ThinPointer (BasicProvenance Unit))
    (hblk : fr.func.blocks.get fr.next_block = some blk) (hne : (fr.next_stmt == blk.statements.len) = false)
    (hstmt : blk.statements.indexAtM fr.next_stmt = .ret (.Assign (.Local dst) (.AddrOf (.Deref (.Load (.Local src)) H_T.semInterp.resolvedTy.ty) (.Ref .Immutable dPt))))
    (hfdst : fr.func.locals.get dst = some (.Ptr (.Ref .Immutable dPt))) (hdst : fr.locals.get dst = some dst_ptr)
    (hfsrc : fr.func.locals.get src = some (.Ptr (.Ref .Immutable dPt))) (hsrc : fr.locals.get src = some src_ptr)
    (hwf_ref : (Ty.Ptr (.Ref .Immutable dPt)).Wf T pc.env.prog)
    (hlay_d : H_T.semInterp.resolvedTy.ty.layout? T = some (.Sized dSz dAl)) (hdPt_lay : dPt.layout = .Sized dSz dAl)
    (hlay_u : (Ty.Int (IntType.usizeTy T)).layout? T = some (.Sized uSz uAl)) (hu_pos : 0 < uSz.bytes)
    (hfit_cnt : L.countOff.raw + uSz.raw ≤ L.innerSize.raw) (hfit_data : L.dataOff.raw + dSz.raw ≤ L.innerSize.raw)
    (hd_al : dAl.isAligned (L.dataPlace w.ptr).ptr.thin_pointer.addr = true) :
    ▷ (live_place_pts_uninit T pc.env { ptr := dst_ptr.widen none, aligned := true } (.own 1) (.Ptr (.Ref .Immutable dPt)) ∗
        live_place_pts T pc.env { ptr := src_ptr.widen none, aligned := true } (.own 1) (.Ptr (L.dataPlace w.ptr).ptr) (.Ptr (.Ref .Immutable dPt)) ∗
        arcShrRel H_T L arcSem br γt q x w (br.mkVal w.ptr) ∗
        (live_place_pts T pc.env { ptr := dst_ptr.widen none, aligned := true } (.own 1) (.Ptr (L.dataPlace w.ptr).ptr) (.Ptr (.Ref .Immutable dPt)) -∗
          live_place_pts T pc.env { ptr := src_ptr.widen none, aligned := true } (.own 1) (.Ptr (L.dataPlace w.ptr).ptr) (.Ptr (.Ref .Immutable dPt)) -∗
          arcShrRel H_T L arcSem br γt q x w (br.mkVal w.ptr) -∗
          cfg_region_wp pc.env TermPost tid (fun _ _ => iprop(False)) { stack := callers ++ [{ fr with next_stmt := fr.next_stmt + 1 }], state := .Enabled, unwind_payloads := up })) ⊢
      cfg_region_wp pc.env TermPost tid (fun _ _ => iprop(False)) { stack := callers ++ [fr], state := .Enabled, unwind_payloads := up } := by
  let in_th : Thread (BasicMem T) := { stack := callers ++ [fr], state := .Enabled, unwind_payloads := up }
  refine live_wp_assign_place_uninit pc.env TermPost tid (fun _ _ => iprop(False)) callers fr up blk (.Local dst) (.AddrOf (.Deref (.Load (.Local src)) H_T.semInterp.resolvedTy.ty) (.Ref .Immutable dPt)) _ hblk hne hstmt ?_
  iintro ⟨Hdst, Hsrc, Hshr, Hk⟩
  icases live_place_pts_extract_val_valid pc.env { ptr := src_ptr.widen none, aligned := true } (.own 1) (.Ptr (L.dataPlace w.ptr).ptr) (.Ptr (.Ref .Immutable dPt)) $$ Hsrc with ⟨Hsrc, #Hv_s⟩
  icases live_ptr_valid_of_val_valid pc.env (.Ptr (L.dataPlace w.ptr).ptr) (.Ref .Immutable dPt) $$ Hv_s with ⟨%p', %heq_p, #Hpv⟩
  cases heq_p
  have hal_d : pc.env.computeAlign dPt.layout (L.dataPlace w.ptr).ptr.metadata = .ret dAl := by rw [hdPt_lay]; rfl
  have hsz_d : pc.env.computeSize dPt.layout (L.dataPlace w.ptr).ptr.metadata = .ret dSz := by rw [hdPt_lay]; rfl
  have hvs_d : arcShrRel H_T L arcSem br γt q x w (br.mkVal w.ptr) ⊢@{IProp GF} |={⊤, (⊤ \ ↑arcShrInvN) \ ↑(arcHiInvN w.γ)}=> ∃ dq,
      ptr_inbounds_alive T (L.dataPlace w.ptr).ptr.thin_pointer dSz.bytes dq ∗
      (ptr_inbounds_alive T (L.dataPlace w.ptr).ptr.thin_pointer dSz.bytes dq ={((⊤ \ ↑arcShrInvN) \ ↑(arcHiInvN w.γ)), ⊤}=∗
        arcShrRel H_T L arcSem br γt q x w (br.mkVal w.ptr)) :=
    arc_shrRel_data_inbounds_vs H_T L arcSem br γt q x w (br.mkVal w.ptr) uSz dSz uAl hu_pos hlay_u hfit_cnt hfit_data
  have hd_val := iwp_checkValueDerefLang_ptr_inbounds_vs (threadWP pc.env TermPost) NoErrPost tid pc.env (L.dataPlace w.ptr).ptr (.Ref .Immutable dPt) dPt dSz _ _ rfl hsz_d hvs_d
  have hd_ptr := iwp_checkPtrDerefLang_inbounds_vs (threadWP pc.env TermPost) NoErrPost tid pc.env (L.dataPlace w.ptr).ptr (.Ref .Immutable dPt) dPt dSz _ _ rfl hsz_d hvs_d
  ihave Hpl := iwp_evalPlace_local (threadWP pc.env TermPost) NoErrPost tid (Ms := ⊤) in_th pc.env dst fr (.Ptr (.Ref .Immutable dPt)) dst_ptr (Thread.curFrame_append_singleton ..) hfdst hdst $$ []; { itrivial }
  iapply wpi_wand $$ Hpl; iintro %res %hres; subst hres; dsimp only
  ihave Hld := iwp_evalValue_load_local_live (threadWP pc.env TermPost) NoErrPost tid in_th pc.env fr src (.Ptr (.Ref .Immutable dPt)) src_ptr (.own 1) (.Ptr (L.dataPlace w.ptr).ptr) _ (Thread.curFrame_append_singleton ..) hfsrc hsrc hwf_ref hd_val $$ [Hsrc Hshr]; { iframe Hsrc Hshr }
  apply (iwp_evalValue_addrOf (threadWP pc.env TermPost) NoErrPost tid)
  apply (iwp_evalPlace_deref_safe_inbounds_vs (threadWP pc.env TermPost) NoErrPost tid)
  iintro ⟨⟨⟨Hdst_Hk, #Hv_s'⟩, #Hpv'⟩, Hld⟩
  icases Hdst_Hk with ⟨Hdst, Hk⟩
  iapply wpi_wand $$ Hld; iintro %r ⟨%hr, Hsrc', Hshr'⟩; subst hr; dsimp only
  iexists (L.dataPlace w.ptr).ptr, (.Ref .Immutable dPt), dPt, dAl, dSz, (.Sized dSz dAl), dAl, ((⊤ \ ↑arcShrInvN) \ ↑(arcHiInvN w.γ)),
    iprop(□ ptr_valid T pc.env (L.dataPlace w.ptr).ptr (.Ref .Immutable dPt) ∗ arcShrRel H_T L arcSem br γt q x w (br.mkVal w.ptr) ∗ live_place_pts_uninit T pc.env { ptr := dst_ptr.widen none, aligned := true } (.own 1) (.Ptr (.Ref .Immutable dPt)) ∗ live_place_pts T pc.env { ptr := src_ptr.widen none, aligned := true } (.own 1) (.Ptr (L.dataPlace w.ptr).ptr) (.Ptr (.Ref .Immutable dPt)) ∗
      (live_place_pts T pc.env { ptr := dst_ptr.widen none, aligned := true } (.own 1) (.Ptr (L.dataPlace w.ptr).ptr) (.Ptr (.Ref .Immutable dPt)) -∗
        live_place_pts T pc.env { ptr := src_ptr.widen none, aligned := true } (.own 1) (.Ptr (L.dataPlace w.ptr).ptr) (.Ptr (.Ref .Immutable dPt)) -∗
        arcShrRel H_T L arcSem br γt q x w (br.mkVal w.ptr) -∗
        cfg_region_wp pc.env TermPost tid (fun _ _ => iprop(False)) { stack := callers ++ [{ fr with next_stmt := fr.next_stmt + 1 }], state := .Enabled, unwind_payloads := up }))
  isplitr
  · ipureintro; refine ⟨rfl, rfl, rfl, hal_d, hd_al, hsz_d, Ty.layout_eq_ret_of_layout? T _ _ hlay_d, rfl, ?_⟩
    iintro ⟨#Hpv0, Hshr'', Hdst'', Hsrc'', Hk''⟩
    ihave Hopen := hvs_d $$ Hshr''
    imod Hopen with ⟨%dq, Hpi, Hback⟩; imodintro; iexists dq; isplitl [Hpi]; { iexact Hpi }; iintro Hpi'
    ihave Hcl := Hback $$ Hpi'
    imod Hcl with Hshr'''; imodintro
    iexists callers, fr, (arcShrRel H_T L arcSem br γt q x w (br.mkVal w.ptr))
    isplitr; { ipureintro; exact ⟨rfl, hd_ptr⟩ }
    isplitr; { iexact Hpv0 }; isplitl [Hshr''']; { iexact Hshr''' }
    iintro ⟨#Hpv'', Hshr''''⟩; isplitr; { ipureintro; exact ⟨rfl, hwide, hwf_ref⟩ }; isplitl [Hdst'']; { iexact Hdst'' }
    isplitr; { iapply live_val_valid_ptr $$ Hpv'' }; iintro Hdst'''; iexists callers, fr; isplitr; { ipureintro; exact ⟨rfl, rfl⟩ }
    iapply Hk'' $$ Hdst''' Hsrc'' Hshr''''
  isplitr; { iexact Hpv' }; isplitl [Hshr']; { iexact Hshr' }; isplitl [Hdst]; { iexact Hdst }; isplitl [Hsrc']; { iexact Hsrc' }; iexact Hk

/-- Parametric lock-free MiniRust CFG `lfn_wp` proof for `<Arc<T> as Deref>::deref(&self) -> &T`
    for arbitrary `H_T` (requiring neither `[HiSend H_T]` nor `[HiSync H_T]`). -/
theorem arcDeref_lfn_wp (hwide : Target.WidePtrWf T)
    (H_T : HiTyRel T GF Eff₀ pc) (L : ArcInnerLayout T)
    (arcSem : SemTyInterp T GF pc) (br : ArcPtrBridge pc arcSem)
    (arcPt dPt : PointeeInfo) (TermPost : TerminationInfo → IProp GF)
    (func : Function) (ret a0 t_ptr t_ref : LocalName) (b0 : BbName) (retagRet : Bool)
    (rawPtrTy : Ty) (dSz uSz : Size) (dAl uAl : Align)
    (p : MrPlace) (q : Qp) (x : H_T.HiTy) (w : ArcShrWit H_T.ShrWit) (u : LLBCVal)
    (hdata_eq : L.dataTy = H_T.semInterp.resolvedTy.ty)
    (harcPt_lay : arcPt.layout = .Sized (Target.ptrSize T) (Target.ptrAlign T))
    (hdPt_lay : dPt.layout = .Sized dSz dAl) (hdPt_inh : dPt.inhabited = true)
    (hraw_ty : rawPtrTy = .Ptr (.Raw .None))
    (harc_ty : arcSem.resolvedTy.ty = .Tuple [(Size.ZERO, rawPtrTy)] (arcTupleHead T) none)
    (harc_lay : arcSem.resolvedTy.ty.layout? T = some (.Sized (Target.ptrSize T) (Target.ptrAlign T)))
    (hlay_in : L.innerTy.layout? T = some (.Sized L.innerSize L.innerAlign))
    (hlay_d : H_T.semInterp.resolvedTy.ty.layout? T = some (.Sized dSz dAl))
    (hlay_u : (Ty.Int (IntType.usizeTy T)).layout? T = some (.Sized uSz uAl)) (hu_pos : 0 < uSz.bytes)
    (hfit_cnt : L.countOff.raw + uSz.raw ≤ L.innerSize.raw) (hfit_data : L.dataOff.raw + dSz.raw ≤ L.innerSize.raw)
    (hd_sz_inb : SpecInt.inBounds dSz.bytes .Signed (Target.ptrSize T) = true)
    (hoff_inb : SpecInt.inBounds L.dataOff.bytes .Signed (Target.ptrSize T) = true)
    (hmr : ∀ ptr : MrThinPtr, br.mkMrVal ptr = .Tuple [.Ptr (ptr.widen none)])
    (hShrPts : ∀ γt, arcSem.shrPlace γt q p (br.mkVal w.ptr) ⊣⊢@{IProp GF}
      live_place_pts T pc.env p (.own q) (br.mkMrVal w.ptr) arcSem.resolvedTy.ty)
    (hwf : func.Wf T pc.env.prog) (hargs : func.args = [a0]) (hret : func.ret = ret) (hstart : func.start = b0)
    (hnd : [ret, a0, t_ptr, t_ref].Nodup)
    (hfret : func.locals.get ret = some (.Ptr (.Ref .Immutable dPt)))
    (hfa0 : func.locals.get a0 = some (.Ptr (.Ref .Immutable arcPt)))
    (hfptr : func.locals.get t_ptr = some rawPtrTy)
    (hfref : func.locals.get t_ref = some (.Ptr (.Ref .Immutable dPt)))
    (hbb0 : func.blocks.get b0 = some ⟨
      [.Validate (.Local a0) true, .StorageLive t_ptr,
       .Assign (.Local t_ptr) (.Load (.Field (.Deref (.Load (.Local a0)) arcSem.resolvedTy.ty) 0)),
       .StorageLive t_ref,
       .Assign (.Local t_ref) (.AddrOf (.Field (.Deref (.Load (.Local t_ptr)) L.innerTy) L.dataIdx) (.Ref .Immutable dPt)),
       .Assign (.Local ret) (.AddrOf (.Deref (.Load (.Local t_ref)) H_T.semInterp.resolvedTy.ty) (.Ref .Immutable dPt))] ++
      (if retagRet then [.Validate (.Local ret) false] else []) ++ [.StorageDead t_ref, .StorageDead t_ptr],
      .Return, .Regular⟩) :
    ⊢@{IProp GF} lfn_wp pc TermPost func (arcDerefSpec H_T L arcSem br arcPt dSz p q x w u) := by
  refine arc_lfn_wp_of_pool_sub pc TermPost func _ _ ?_; intro γt F_all _
  have hwf_ref := (Function.wf_locals_get hwf hfret).1; have hwf_a0 := (Function.wf_locals_get hwf hfa0).1
  have hwf_raw := (Function.wf_locals_get hwf hfptr).1
  have hlay_a0 : (Ty.Ptr (.Ref .Immutable arcPt)).layout? T = some (.Sized (Target.ptrSize T) (Target.ptrAlign T)) :=
    box_ptr_layout?_none (.Ref .Immutable arcPt) (by simp [PtrType.metaKind, LayoutStrategy.metaKind, harcPt_lay])
  have hlay_ref : (Ty.Ptr (.Ref .Immutable dPt)).layout? T = some (.Sized (Target.ptrSize T) (Target.ptrAlign T)) :=
    box_ptr_layout?_none (.Ref .Immutable dPt) (by simp [PtrType.metaKind, LayoutStrategy.metaKind, hdPt_lay])
  have hlay_raw : rawPtrTy.layout? T = some (.Sized (Target.ptrSize T) (Target.ptrAlign T)) := by rw [hraw_ty]; rfl
  have hsz_raw := ty_wf_layout_sized_validSize T pc.env.prog rawPtrTy _ _ hwf_raw hlay_raw
  have hsz_ref := ty_wf_layout_sized_validSize T pc.env.prog _ _ _ hwf_ref hlay_ref
  have hne_ptr : t_ptr ≠ ret ∧ t_ptr ≠ a0 := ⟨by rintro rfl; simp at hnd, by rintro rfl; simp at hnd⟩
  have hne_ref : t_ref ≠ t_ptr ∧ t_ref ≠ ret ∧ t_ref ≠ a0 := ⟨by rintro rfl; simp at hnd, by rintro rfl; simp at hnd, by rintro rfl; simp at hnd⟩
  unfold live_fn_spec live_fn_wp; imodintro
  iintro %tid %callers %caller_fr %nb %ub %caller_ret_ptr %st %up %callee_fr %ret_ptr %arg_ptrs %args %callee_ret_ty %hp ⟨⟨%⟨ha_eq, hp_al, hp_meta⟩, Hshr_hi, #Hinb_p⟩, Hpool⟩ Hret_fr Hargs_fr HdstU Hcont
  subst ha_eq; rcases hp with ⟨rfl, hret_ty, rfl, hspa, hnb_start, hns0, hex, hperm, _, hlen2, hsorted⟩
  rw [hret, hfret] at hret_ty; cases hret_ty
  rcases arg_ptrs with _ | ⟨p0, _ | _⟩
  · simp at hlen2
  · icases live_frame_ret_pts_unpack pc.env callee_fr ret_ptr (.Ptr (.Ref .Immutable dPt)) (Target.ptrSize T) (Target.ptrAlign T) hlay_ref $$ Hret_fr with ⟨%id_ret, %⟨_, hprov_ret, _, _, _⟩, Htok_ret, Hun_ret⟩
    icases live_frame_args_pts_cons pc.env callee_fr callee_fr.func.args a0 [] hargs p0 [] (.Ptr p.ptr, .Ptr (.Ref .Immutable arcPt)) [] $$ Hargs_fr with ⟨Harg0, _⟩
    icases live_frame_arg_pts_unpack pc.env callee_fr a0 p0 (.Ptr p.ptr) (.Ptr (.Ref .Immutable arcPt)) (.Ptr (.Ref .Immutable arcPt)) (Target.ptrSize T) (Target.ptrAlign T) hfa0 hlay_a0 $$ Harg0 with ⟨%id0, %⟨_, _, hprov0, _, _, _⟩, Htok0, Hp0⟩
    iunfold HiTyRel.shrHiPlace at Hshr_hi
    irevert Hshr_hi; dsimp only [arcHiTyRelWithSem, mkNoSafePtrHiTyRel]; iintro Hshr_hi
    icases Hshr_hi with ⟨Hshr, Hspl⟩
    icases arc_shrRel_extract_meta H_T L arcSem br γt q x w u $$ Hshr with ⟨%⟨hu_eq, hw_valid, _hw_prov, hw_pos, hw_al, hw_inb, _hw_wf, hfs_al⟩, Hshr⟩
    subst hu_eq
    have hd_mem : (L.dataOff, L.dataTy) ∈ L.sizedFields := by
      rcases L.fields_cases with ⟨_, _, hsf⟩ | ⟨_, _, hsf⟩ <;> simp [hsf]
    have hd_al : dAl.isAligned (L.dataPlace w.ptr).ptr.thin_pointer.addr = true :=
      hfs_al (L.dataOff, L.dataTy) hd_mem dSz dAl (hdata_eq ▸ hlay_d)
    have hw_pos' : (0 : Int) < w.ptr.addr := hw_pos
    have h0_off : (0 : Int) ≤ L.dataOff.bytes := by simp [Size.bytes]
    have h0_dsz : (0 : Int) ≤ dSz.bytes := by simp [Size.bytes]
    have hfit_bytes : L.dataOff.bytes + dSz.bytes ≤ L.innerSize.bytes := by
      change Int.ofNat (L.dataOff.raw + dSz.raw) ≤ Int.ofNat L.innerSize.raw
      exact Int.ofNat_le.mpr hfit_data
    have hd_pos : (0 : Int) < (L.dataPlace w.ptr).ptr.thin_pointer.addr := by
      change (0 : Int) < w.ptr.addr + L.dataOff.bytes; exact Int.add_pos_of_pos_of_nonneg hw_pos' h0_off
    have hd_nz : (L.dataPlace w.ptr).ptr.thin_pointer.addr ≠ 0 := Int.ne_of_gt hd_pos
    have hd_inb : SpecInt.inBounds (L.dataPlace w.ptr).ptr.thin_pointer.addr .Unsigned (Target.ptrSize T) = true := by
      refine specInt_inBounds_unsigned_le ?_ ?_ hw_inb
      · change (0 : Int) ≤ w.ptr.addr + L.dataOff.bytes; exact Int.le_of_lt hd_pos
      · change w.ptr.addr + L.dataOff.bytes ≤ w.ptr.addr + L.innerSize.bytes
        exact Int.add_le_add_left (Int.le_trans (Int.le_add_of_nonneg_right h0_dsz) hfit_bytes) _
    have hd_end_inb : SpecInt.inBounds ((L.dataPlace w.ptr).ptr.thin_pointer.addr + dSz.bytes) .Unsigned (Target.ptrSize T) = true := by
      refine specInt_inBounds_unsigned_le ?_ ?_ hw_inb
      · change (0 : Int) ≤ (w.ptr.addr + L.dataOff.bytes) + dSz.bytes
        exact Int.add_nonneg (Int.le_of_lt hd_pos) h0_dsz
      · change (w.ptr.addr + L.dataOff.bytes) + dSz.bytes ≤ w.ptr.addr + L.innerSize.bytes
        rw [Int.add_assoc]; exact Int.add_le_add_left hfit_bytes _
    have hp_pts_tmp := (hShrPts γt).mp; ihave Hpts_p := hp_pts_tmp $$ Hspl
    icases live_place_pts_extract_layout pc.env p (.own q) (br.mkMrVal w.ptr) arcSem.resolvedTy.ty $$ Hpts_p with ⟨%_, %_, %⟨hlay_p, _, hp_align, _⟩, Hpts_p⟩
    rw [harc_lay] at hlay_p; cases (LayoutStrategy.Sized.inj (Option.some.inj hlay_p)).2
    ihave Hspl := (hShrPts γt).mpr $$ Hpts_p
    icases live_place_pts_extract_val_valid pc.env { ptr := p0.widen none, aligned := true } (.own 1) (.Ptr p.ptr) (.Ptr (.Ref .Immutable arcPt)) $$ Hp0 with ⟨Hp0, #Hv_p0⟩
    icases (show val_valid T pc.env (.Ptr p.ptr) (.Ptr (.Ref .Immutable arcPt)) ⊢@{IProp GF} ⌜SpecInt.inBounds p.ptr.thin_pointer.addr .Unsigned (Target.ptrSize T) = true ∧ p.ptr.thin_pointer.addr ≠ 0⌝ from by
      unfold val_valid ptr_valid PtrType.safePointee; iintro ⟨%hinb, _, %_, %_, %⟨_, _, _, hnz, _, _⟩⟩; ipureintro; exact ⟨hinb, hnz⟩) $$ Hv_p0 with %⟨hp_inb, hp_nz⟩
    have hp_pos : 0 < p.ptr.thin_pointer.addr := Int.lt_iff_le_and_ne.mpr ⟨((specInt_inBounds_unsigned_iff (specInt_inBounds_pos_raw hp_inb)).mp hp_inb).1, Ne.symm hp_nz⟩
    have hd_arc : iprop(live_place_pts T pc.env p (.own q) (br.mkMrVal w.ptr) arcSem.resolvedTy.ty ∗ live_place_inbounds T p (Target.ptrSize T)) ⊢@{IProp GF}
        WPi (embedLangStep tid (pc.env.checkValueDerefLang (.Ptr p.ptr) (.Ptr (.Ref .Immutable arcPt))).run) @> langH T (threadWP pc.env TermPost) NoErrPost; ⊤
          {{ fun () => iprop(live_place_pts T pc.env p (.own q) (br.mkMrVal w.ptr) arcSem.resolvedTy.ty ∗ live_place_inbounds T p (Target.ptrSize T)) }} :=
      live_checkValueDeref_ptr_sized (threadWP pc.env TermPost) NoErrPost tid pc.env p (.own q) (br.mkMrVal w.ptr) arcSem.resolvedTy.ty (.Ref .Immutable arcPt) arcPt (Target.ptrSize T) (Target.ptrAlign T) rfl (by rw [harcPt_lay, hp_meta]; rfl) harc_lay
    rw [show callers ++ [caller_fr, callee_fr] = (callers ++ [caller_fr]) ++ [callee_fr] by simp [List.append_assoc]]
    iapply (cfg_region_wp_adequacy pc.env TermPost tid (fun _ _ => iprop(False)) { stack := (callers ++ [caller_fr]) ++ [callee_fr], state := .Enabled, unwind_payloads := up })
    isplitr []
    · iapply cfg_region_wp_fupd
      imod (arc_shrRel_extract_data_inbounds H_T L arcSem br γt q x w (br.mkVal w.ptr) dSz hfit_data) $$ Hshr with ⟨Hshr, #Hinb_d⟩
      imodintro
      let mkFr (locs : SpecMap LocalName (ThinPointer (BasicProvenance Unit))) (ns : Int) : StackFrame (BasicMem T) :=
        ⟨callee_fr.func, locs, .BackToCaller (some nb) ub caller_ret_ptr, b0, ns, ()⟩
      have hnb_b0 : callee_fr.next_block = b0 := hnb_start.trans hstart
      have hfr0_eq : callee_fr = mkFr callee_fr.locals 0 := by cases callee_fr; dsimp only [mkFr] at hspa hnb_b0 hns0 hex ⊢; subst hspa hnb_b0 hns0 hex; rfl
      rw [hfr0_eq]
      have hperm0 : callee_fr.locals.entries.Perm [(ret, ret_ptr), (a0, p0)] := by rw [hret, hargs] at hperm; exact hperm
      have hget0_a0 : callee_fr.locals.get a0 = some p0 := specMap_get_of_perm_sorted hsorted hperm0 (by simp)
      -- [b0.0] Validate a0
      iapply (live_wp_validate_local_ptr hwide pc.env TermPost tid (fun _ _ => iprop(False)) (callers ++ [caller_fr]) (mkFr callee_fr.locals 0) up _ a0 true (.Ptr (.Ref .Immutable arcPt)) p0 (.Ptr p.ptr) _ hbb0 (by cases retagRet <;> rfl) rfl hfa0 hget0_a0 hwf_a0 hd_arc)
      inext; isplitl [Hp0]; { iexact Hp0 }; isplitl [Hspl]; { ihave Hpts := (hShrPts γt).mp $$ Hspl; isplitl [Hpts]; { iexact Hpts }; iexact Hinb_p }; iintro Hp0 ⟨Hpts_p, _⟩
      ihave Hspl := (hShrPts γt).mpr $$ Hpts_p
      -- [b0.1] StorageLive t_ptr
      have hnone_ptr : callee_fr.locals.get t_ptr = none := specMap_get_none_of_perm_not_mem hsorted hperm0 fun v hm => by simp only [List.mem_cons, List.not_mem_nil, _root_.or_false, Prod.mk.injEq] at hm; rcases hm with ⟨rfl, _⟩ | ⟨rfl, _⟩; exact hne_ptr.1 rfl; exact hne_ptr.2 rfl
      rw [show ({ mkFr callee_fr.locals 0 with next_stmt := (mkFr callee_fr.locals 0).next_stmt + 1 } : StackFrame (BasicMem T)) = mkFr callee_fr.locals 1 from rfl]
      iapply (live_wp_storageLive_fresh pc.env TermPost tid (fun _ _ => iprop(False)) (callers ++ [caller_fr]) (mkFr callee_fr.locals 1) up _ t_ptr rawPtrTy (Target.ptrSize T) (Target.ptrAlign T) hbb0 (by cases retagRet <;> rfl) rfl hfptr hlay_raw hnone_ptr hsz_raw)
      inext; iintro %id_ptr %ba_ptr %_ Htok_ptr Hun_ptr
      let pt_ptr : ThinPointer (BasicProvenance Unit) := { addr := ba_ptr, provenance := some (id_ptr, ()) }
      let locs1 := callee_fr.locals.insertOnly t_ptr pt_ptr
      have hsorted1 := specMapSorted_insertOnly _ t_ptr pt_ptr hsorted
      have hperm1 := (LLBC.specMap_perm_insertOnly_of_get_none _ t_ptr pt_ptr hnone_ptr).trans (List.Perm.cons _ hperm0)
      rw [show ({ mkFr callee_fr.locals 1 with locals := locs1, next_stmt := (mkFr callee_fr.locals 1).next_stmt + 1 } : StackFrame (BasicMem T)) = mkFr locs1 2 from rfl]
      -- [b0.2] t_ptr := Load (Field (Deref (Load a0)) 0)
      have hstep_ld_ptr : ▷ (live_place_pts_uninit T pc.env { ptr := pt_ptr.widen none, aligned := true } (.own 1) rawPtrTy ∗
          live_place_pts T pc.env { ptr := p0.widen none, aligned := true } (.own 1) (.Ptr p.ptr) (.Ptr (.Ref .Immutable arcPt)) ∗
          arcSem.shrPlace γt q p (br.mkVal w.ptr) ∗ live_place_inbounds T p (Target.ptrSize T) ∗
          (live_place_pts T pc.env { ptr := pt_ptr.widen none, aligned := true } (.own 1) (.Ptr (w.ptr.widen none)) rawPtrTy -∗
            live_place_pts T pc.env { ptr := p0.widen none, aligned := true } (.own 1) (.Ptr p.ptr) (.Ptr (.Ref .Immutable arcPt)) -∗
            arcSem.shrPlace γt q p (br.mkVal w.ptr) -∗
            cfg_region_wp pc.env TermPost tid (fun _ _ => iprop(False)) { stack := (callers ++ [caller_fr]) ++ [mkFr locs1 3], state := .Enabled, unwind_payloads := up })) ⊢
          cfg_region_wp pc.env TermPost tid (fun _ _ => iprop(False)) { stack := (callers ++ [caller_fr]) ++ [mkFr locs1 2], state := .Enabled, unwind_payloads := up } := by
        refine live_wp_assign_place_uninit pc.env TermPost tid (fun _ _ => iprop(False)) (callers ++ [caller_fr]) (mkFr locs1 2) up _ (.Local t_ptr) (.Load (.Field (.Deref (.Load (.Local a0)) arcSem.resolvedTy.ty) 0)) _ hbb0 (by cases retagRet <;> rfl) rfl ?_
        iintro ⟨Hun_p, Hp0', Hspl', #Hinb_p', Hk⟩
        let th1 : Thread (BasicMem T) := { stack := (callers ++ [caller_fr]) ++ [mkFr locs1 2], state := .Enabled, unwind_payloads := up }
        ihave Hpl := iwp_evalPlace_local (threadWP pc.env TermPost) NoErrPost tid (Ms := ⊤) th1 pc.env t_ptr (mkFr locs1 2) rawPtrTy pt_ptr (Thread.curFrame_append_singleton ..) hfptr (specMap_get_of_perm_sorted hsorted1 hperm1 (by simp)) $$ []; { itrivial }
        iapply wpi_wand $$ Hpl; iintro %r1 %hr1; subst hr1; dsimp only
        ihave Hld := arc_evalValue_load_arc_field0 TermPost tid H_T L arcSem br γt q p w th1 (mkFr locs1 2) a0 p0 arcPt rawPtrTy (Thread.curFrame_append_singleton ..) hfa0 (specMap_get_of_perm_sorted hsorted1 hperm1 (by simp)) hp_al hp_meta hp_pos hp_align hp_inb hwf_a0 harcPt_lay hraw_ty harc_ty harc_lay (hmr w.ptr) (hShrPts γt) hd_arc $$ [Hp0' Hspl']; { isplitl [Hp0']; { iexact Hp0' }; isplitl [Hspl']; { iexact Hspl' }; iexact Hinb_p' }
        iapply wpi_wand $$ Hld; iintro %r2 ⟨%hr2, Hp0'', Hspl'', _⟩; obtain ⟨hr2a, hr2b⟩ := hr2; rw [hr2a, hr2b]; dsimp only
        isplitr; { ipureintro; exact ⟨rfl, hwide, hwf_raw⟩ }; isplitl [Hun_p]; { iexact Hun_p }
        isplitr; { unfold val_valid ptr_valid PtrType.safePointee; rw [hraw_ty]; isplitr; { ipureintro; exact hw_valid.1 }; isplitr; { ipureintro; exact hw_valid.2 }; itrivial }
        iintro Hpt_ptr; iexists (callers ++ [caller_fr]), (mkFr locs1 2); isplitr; { ipureintro; exact ⟨rfl, rfl⟩ }
        rw [show ({ mkFr locs1 2 with next_stmt := (mkFr locs1 2).next_stmt + 1 } : StackFrame (BasicMem T)) = mkFr locs1 3 from rfl]
        iapply Hk $$ Hpt_ptr Hp0'' Hspl''
      iapply hstep_ld_ptr; inext; isplitl [Hun_ptr]; { iexact Hun_ptr }; isplitl [Hp0]; { iexact Hp0 }; isplitl [Hspl]; { iexact Hspl }; isplitr; { iexact Hinb_p }; iintro Hpt_ptr Hp0 Hspl
      -- [b0.3] StorageLive t_ref
      have hnone_ref : locs1.get t_ref = none := specMap_get_none_of_perm_not_mem hsorted1 hperm1 fun v hm => by simp only [List.mem_cons, List.not_mem_nil, _root_.or_false, Prod.mk.injEq] at hm; rcases hm with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩; exact hne_ref.1 rfl; exact hne_ref.2.1 rfl; exact hne_ref.2.2 rfl
      iapply (live_wp_storageLive_fresh pc.env TermPost tid (fun _ _ => iprop(False)) (callers ++ [caller_fr]) (mkFr locs1 3) up _ t_ref (.Ptr (.Ref .Immutable dPt)) (Target.ptrSize T) (Target.ptrAlign T) hbb0 (by cases retagRet <;> rfl) rfl hfref hlay_ref hnone_ref hsz_ref)
      inext; iintro %id_ref %ba_ref %_ Htok_ref Hun_ref
      let pt_ref : ThinPointer (BasicProvenance Unit) := { addr := ba_ref, provenance := some (id_ref, ()) }
      let locs2 := locs1.insertOnly t_ref pt_ref
      have hsorted2 := specMapSorted_insertOnly _ t_ref pt_ref hsorted1
      have hperm2 := (LLBC.specMap_perm_insertOnly_of_get_none _ t_ref pt_ref hnone_ref).trans (List.Perm.cons _ hperm1)
      rw [show ({ mkFr locs1 3 with locals := locs2, next_stmt := (mkFr locs1 3).next_stmt + 1 } : StackFrame (BasicMem T)) = mkFr locs2 4 from rfl]
      -- [b0.4] t_ref := &((*t_ptr).dataIdx)
      iapply (arc_step_assign_addrOf_data_uninit hwide TermPost tid (callers ++ [caller_fr]) (mkFr locs2 4) up _ t_ref t_ptr dPt dSz uSz dAl uAl rawPtrTy H_T L arcSem br γt q x w pt_ref pt_ptr
        hbb0 (by cases retagRet <;> rfl) rfl hfref (specMap_get_of_perm_sorted hsorted2 hperm2 (by simp)) hfptr (specMap_get_of_perm_sorted hsorted2 hperm2 (by simp))
        hwf_ref hwf_raw hraw_ty hdata_eq hlay_in hlay_d hdPt_lay hdPt_inh hlay_u hu_pos hfit_cnt hfit_data hw_al hd_al hd_nz hd_inb hd_sz_inb hoff_inb)
      inext; isplitl [Hun_ref]; { iexact Hun_ref }; isplitl [Hpt_ptr]; { iexact Hpt_ptr }; isplitl [Hshr]; { iexact Hshr }; iintro Hpt_ref Hpt_ptr Hshr
      rw [show ({ mkFr locs2 4 with next_stmt := (mkFr locs2 4).next_stmt + 1 } : StackFrame (BasicMem T)) = mkFr locs2 5 from rfl]
      -- [b0.5] ret := &(*t_ref)
      iapply (arc_step_assign_addrOf_deref_ref_data_uninit hwide TermPost tid (callers ++ [caller_fr]) (mkFr locs2 5) up _ ret t_ref dPt dSz uSz dAl uAl H_T L arcSem br γt q x w ret_ptr pt_ref
        hbb0 (by cases retagRet <;> rfl) rfl hfret (specMap_get_of_perm_sorted hsorted2 hperm2 (by simp)) hfref (specMap_get_of_perm_sorted hsorted2 hperm2 (by simp))
        hwf_ref hlay_d hdPt_lay hlay_u hu_pos hfit_cnt hfit_data hd_al)
      inext; isplitl [Hun_ret]; { iexact Hun_ret }; isplitl [Hpt_ref]; { iexact Hpt_ref }; isplitl [Hshr]; { iexact Hshr }; iintro Hpret Hpt_ref Hshr
      rw [show ({ mkFr locs2 5 with next_stmt := (mkFr locs2 5).next_stmt + 1 } : StackFrame (BasicMem T)) = mkFr locs2 6 from rfl]
      -- [b0.6] optional Validate ret false
      have hsz_d : pc.env.computeSize dPt.layout (L.dataPlace w.ptr).ptr.metadata = .ret dSz := by rw [hdPt_lay]; rfl
      let D_shr : IProp GF := iprop(arcShrRel H_T L arcSem br γt q x w (br.mkVal w.ptr) ∗ arcSem.shrPlace γt q p (br.mkVal w.ptr))
      have hd_ret : D_shr ⊢@{IProp GF} WPi (embedLangStep tid (pc.env.checkValueDerefLang (.Ptr (L.dataPlace w.ptr).ptr) (.Ptr (.Ref .Immutable dPt))).run) @> langH T (threadWP pc.env TermPost) NoErrPost; ⊤ {{ fun () => D_shr }} := by
        iintro ⟨Hshr', Hspl'⟩
        ihave Hw := iwp_checkValueDerefLang_ptr_inbounds_vs (threadWP pc.env TermPost) NoErrPost tid pc.env (L.dataPlace w.ptr).ptr (.Ref .Immutable dPt) dPt dSz _ _ rfl hsz_d
          (arc_shrRel_data_inbounds_vs H_T L arcSem br γt q x w (br.mkVal w.ptr) uSz dSz uAl hu_pos hlay_u hfit_cnt hfit_data) $$ Hshr'
        iapply wpi_wand $$ Hw; iintro %_ Hshr''; dsimp only [D_shr]; isplitl [Hshr'']; { iexact Hshr'' }; iexact Hspl'
      let preRet : SpecList Statement := [.Validate (.Local a0) true, .StorageLive t_ptr,
        .Assign (.Local t_ptr) (.Load (.Field (.Deref (.Load (.Local a0)) arcSem.resolvedTy.ty) 0)),
        .StorageLive t_ref,
        .Assign (.Local t_ref) (.AddrOf (.Field (.Deref (.Load (.Local t_ptr)) L.innerTy) L.dataIdx) (.Ref .Immutable dPt)),
        .Assign (.Local ret) (.AddrOf (.Deref (.Load (.Local t_ref)) H_T.semInterp.resolvedTy.ty) (.Ref .Immutable dPt))]
      iapply (arc_opt_validate_local_ptr hwide pc.env TermPost tid (fun _ _ => iprop(False)) (callers ++ [caller_fr])
        (mkFr locs2 6) up retagRet preRet [.StorageDead t_ref, .StorageDead t_ptr] .Return .Regular
        ret (.Ptr (.Ref .Immutable dPt)) ret_ptr (.Ptr (L.dataPlace w.ptr).ptr) D_shr
        (by dsimp only [mkFr, preRet]; simpa [List.append_assoc] using hbb0) rfl hfret (specMap_get_of_perm_sorted hsorted2 hperm2 (by simp)) hwf_ref hd_ret)
      isplitl [Hpret]; { iexact Hpret }; isplitl [Hshr Hspl]; { dsimp only [D_shr]; iframe Hshr Hspl }; iintro Hpret HD_shr
      let ns7 : Int := preRet.length + if retagRet then 1 else 0
      rw [show ({ mkFr locs2 6 with next_stmt := ns7 } : StackFrame (BasicMem T)) = mkFr locs2 ns7 from rfl]
      -- [b0.7] StorageDead t_ref
      have hrem2_R := specMap_remove_perm_of_sorted locs2 t_ref pt_ref hsorted2 (specMap_get_of_perm_sorted hsorted2 hperm2 (by simp))
      iapply (live_wp_storageDead pc.env TermPost tid (fun _ _ => iprop(False)) (callers ++ [caller_fr]) (mkFr locs2 ns7) up _ t_ref (.Ptr (.Ref .Immutable dPt)) (Target.ptrSize T) (Target.ptrAlign T) pt_ref (locs2.remove t_ref).2 id_ref (.Ptr (L.dataPlace w.ptr).ptr)
        hbb0 (by dsimp only [mkFr, ns7, preRet]; cases retagRet <;> rfl) (by dsimp only [mkFr, ns7, preRet]; cases retagRet <;> rfl) hfref hlay_ref (Prod.ext hrem2_R.1 rfl) rfl)
      inext; isplitl [Htok_ref]; { iexact Htok_ref }; isplitl [Hpt_ref]; { iexact Hpt_ref }
      let locs3 := (locs2.remove t_ref).2
      have hsorted3 := hrem2_R.2.1
      have hperm3 : List.Perm locs3.entries ((t_ptr, pt_ptr) :: [(ret, ret_ptr), (a0, p0)]) := (hrem2_R.2.2.symm.trans hperm2).cons_inv
      rw [show ({ mkFr locs2 ns7 with locals := locs3, next_stmt := (mkFr locs2 ns7).next_stmt + 1 } : StackFrame (BasicMem T)) = mkFr locs3 (ns7 + 1) from rfl]
      -- [b0.8] StorageDead t_ptr
      have hrem3_P := specMap_remove_perm_of_sorted locs3 t_ptr pt_ptr hsorted3 (specMap_get_of_perm_sorted hsorted3 hperm3 (by simp))
      iapply (live_wp_storageDead pc.env TermPost tid (fun _ _ => iprop(False)) (callers ++ [caller_fr]) (mkFr locs3 (ns7 + 1)) up _ t_ptr rawPtrTy (Target.ptrSize T) (Target.ptrAlign T) pt_ptr (locs3.remove t_ptr).2 id_ptr (.Ptr (w.ptr.widen none))
        hbb0 (by dsimp only [mkFr, ns7, preRet]; cases retagRet <;> rfl) (by dsimp only [mkFr, ns7, preRet]; cases retagRet <;> rfl) hfptr hlay_raw (Prod.ext hrem3_P.1 rfl) rfl)
      inext; isplitl [Htok_ptr]; { iexact Htok_ptr }; isplitl [Hpt_ptr]; { iexact Hpt_ptr }
      let frEnd := mkFr (locs3.remove t_ptr).2 (ns7 + 2)
      rw [show ({ mkFr locs3 (ns7 + 1) with locals := (locs3.remove t_ptr).2, next_stmt := (mkFr locs3 (ns7 + 1)).next_stmt + 1 } : StackFrame (BasicMem T)) = frEnd from by dsimp only [frEnd, mkFr]; simp [Int.add_assoc]]
      have hsorted_end := hrem3_P.2.1
      have hperm_end : List.Perm frEnd.locals.entries ((frEnd.func.ret, ret_ptr) :: [(a0, p0)]) := by dsimp only [frEnd, mkFr]; rw [hret]; exact (hrem3_P.2.2.symm.trans hperm3).cons_inv
      have hrl_end : frEnd.func.locals.get frEnd.func.ret = some (.Ptr (.Ref .Immutable dPt)) := by dsimp only [frEnd, mkFr]; rw [hret]; exact hfret
      have hloc_end : frEnd.locals.get frEnd.func.ret = some ret_ptr := specMap_get_of_perm_sorted hsorted_end hperm_end (by simp)
      rw [show ({ stack := callers ++ [caller_fr] ++ [frEnd], state := .Enabled, unwind_payloads := up } : Thread (BasicMem T)) = { stack := callers ++ [caller_fr, frEnd], state := .Enabled, unwind_payloads := up } by simp [List.append_assoc]]
      iapply (arc_wp_return_ptr_live hwide pc.env TermPost tid (fun _ _ => iprop(False)) caller_fr frEnd callers up _ nb ub caller_ret_ptr ret_ptr (.Ptr (.Ref .Immutable dPt)) (.Ptr (L.dataPlace w.ptr).ptr) id_ret (Target.ptrSize T) (Target.ptrAlign T) [(a0, p0)] D_shr
        hbb0 (by dsimp only [frEnd, mkFr, ns7, preRet]; cases retagRet <;> rfl) rfl rfl hrl_end hloc_end hperm_end hprov_ret hlay_ref hwf_ref hd_ret)
      isplitl [HD_shr]; { iexact HD_shr }; isplitl [Htok_ret]; { iexact Htok_ret }; isplitl [Hpret]; { iexact Hpret }
      isplitl [Htok0 Hp0]
      · dsimp only [listSep]; isplitl [Htok0 Hp0]
        · iapply (live_local_slot_res_of_pts pc.env frEnd.func a0 p0 id0 (Target.ptrSize T) (Target.ptrAlign T) (.Ptr p.ptr) (.Ptr (.Ref .Immutable arcPt)) hfa0 hlay_a0 hprov0); iframe Htok0 Hp0
        · itrivial
      isplitl [HdstU]; { iexact HdstU }; iintro ⟨Hshr, Hspl⟩ Hcaller_pts; iapply threadWP_to_cfg_region_wp
      icases (arc_hi_deref_read H_T L arcSem br γt q x w (br.mkVal w.ptr)) $$ Hshr with ⟨Hdata_shr, Hback_shr⟩
      iapply Hcont $$ [] [Hdata_shr Hback_shr Hspl Hpool] Hcaller_pts; · ipureintro; exact Thread.jumpToBlock_append_singleton callers caller_fr .Enabled up nb
      · isplitr [Hpool]
        · isplitr; { ipureintro; exact ⟨rfl, hd_pos, hd_end_inb⟩ }
          isplitl [Hdata_shr]; { iexact Hdata_shr }; isplitr; { iexact Hinb_d }; isplitl [Hspl]; { iexact Hspl }; isplitr; { iexact Hinb_p }
          iintro Hd Hspl'
          have hpack := arc_shrHiPlace_pack H_T L arcSem br γt q p x w (br.mkVal w.ptr)
          dsimp only [arcHiTyRelWithSem, mkNoSafePtrHiTyRel] at hpack
          iapply hpack; isplitl [Hd Hback_shr]; { iapply Hback_shr $$ Hd }; iexact Hspl'
        · iexact Hpool
    · iintro %bb %th' _ Hfalse; iexfalso; iexact Hfalse
  · simp at hlen2


end ArcOpsLayer2WP

/-! ## Section 4: Silent `Arc<T>` Kernel Sanity Checks (`0` Banned Tokens) -/

section ArcSanityChecks

private example {GF : BundledGFunctors} {hlc : HasLC} [InvGS_gen hlc GF]
    {Eff : _root_.ITree.Effect.{0}} {MSpecs : MagicSpecs GF Eff}
    {TermPost : TerminationInfo → IProp GF} (x : Nat) (Φ : Nat → IProp GF)
    (hallow : TermPost .Abort = iprop(⌜True⌝)) :
    wpWith MSpecs ⊤ TermPost (arc_clone_itree (Eff := Eff) x) Φ ⊢@{IProp GF}
      wpWith MSpecs ⊤ TermPost (arc_clone_itree (Eff := Eff) x) Φ ∗ TermPost .Abort :=
  wpWith_arc_clone_itree_allowAbort x Φ hallow

private example {GF : BundledGFunctors} {hlc : HasLC} [InvGS_gen hlc GF]
    {Eff : _root_.ITree.Effect.{0}} {MSpecs : MagicSpecs GF Eff}
    {TermPost : TerminationInfo → IProp GF} (x : Nat) (Φ : Nat → IProp GF) :
    Φ x ⊢@{IProp GF} wpWith MSpecs ⊤ TermPost (arc_deref_itree (Eff := Eff) x) Φ :=
  wpWith_arc_deref_itree x Φ

end ArcSanityChecks

end Aeneas.Stdlib
