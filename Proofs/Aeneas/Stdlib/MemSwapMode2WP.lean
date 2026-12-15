/-
  Mode-2 Borrow-Generalized `core::mem::swap` (`Aeneas.Stdlib.MemSwapMode2WP`),
  companion to `MemAndSliceOpsWP` (`M68b`):
  - **2B.0**: `safeRefHiTyRel`, `ElemShrInboundsAcc`, `ptr_inbounds_alive_split_two`,
    `memSwapMode2_sig_eq` / `memSwapMode2_slot_lists`, and shared `memSwapMode2_run_outer_core`.
  - **2B.1**: `core::mem::swap<&'2 U>` directly into `OwnStateSpecs.aeneasMode2FnSpec` +
    `CrateMode2FnEntry` (`memSwap_shrRef_mode2FnSpec_of_core` & `mkMemSwapShrRefMode2Entry_sound`).
  (Companion `MemSwapMutRefMode2WP.lean` houses **2B.2** `core::mem::swap<&'2 mut U>`.)
-/
import Proofs.Aeneas.Stdlib.MemAndSliceOpsWP

set_option autoImplicit false
set_option relaxedAutoImplicit false

local stepindex Nat

namespace Aeneas.Stdlib

open _root_.Iris _root_.Iris.Std _root_.Iris.Algebra _root_.Iris.BI _root_.Iris.ProofMode
open _root_.IrisITree
open _root_.Specr _root_.MiniRust _root_.MiniRust.Poly _root_.MiniRust.Iris _root_.MiniRust.LLBC
open _root_.LLBC _root_.LLBC.Poly _root_.LLBC.IrisExt _root_.LLBC.Showcases
open _root_.Aeneas.Std _root_.Aeneas.HiRel _root_.Aeneas.IrisWP _root_.Aeneas.Sym _root_.Aeneas.ITree

section MemSwapMode2

variable {T : Type} [Target T] {GF : BundledGFunctors} {hlc : HasLC}
  [InvGS_gen hlc GF] [BasicMemGS T GF] [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF]
  [LLBCBaseGS GF]
  {Eff : _root_.ITree.Effect.{0}} {pc : ProgCtx T}

/-- Pure pointer validity matching `val_valid T env (.Ptr ptr) (.Ptr (.Ref mutk pi))`
    for sized `pi.layout = .Sized sz al`. -/
def SafeRefPtrPureValid (T : Type) [Target T] (ptr : MrPtr)
    (pi : PointeeInfo) (sz : Size) (al : Align) : Prop :=
  SpecInt.inBounds ptr.thin_pointer.addr .Unsigned (Target.ptrSize T) = true ∧
  ptr.metadata = none ∧
  SpecInt.inBounds sz.bytes .Signed (Target.ptrSize T) = true ∧
  ptr.thin_pointer.addr ≠ 0 ∧
  al.isAligned ptr.thin_pointer.addr = true ∧
  pi.inhabited = true

omit [InvGS_gen hlc GF] [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF] [LLBCBaseGS GF] in
theorem val_valid_safeRef_iff (env : GlobalEnv (BasicMem T)) (mutk : Mutability)
    (pi : PointeeInfo) (sz : Size) (al : Align) (hlay : pi.layout = .Sized sz al) (ptr : MrPtr) :
    val_valid T env (.Ptr ptr) (.Ptr (.Ref mutk pi)) ⊣⊢@{IProp GF}
      ⌜SafeRefPtrPureValid T ptr pi sz al⌝ := by
  simp only [val_valid, ptr_valid, PtrType.metaKind, PtrType.safePointee, hlay, LayoutStrategy.metaKind,
    SafeRefPtrPureValid]
  cases hm : ptr.metadata with
  | some _ =>
    isplit
    · iintro ⟨_, %hf, _⟩; exact False.elim hf
    · iintro %h; exact False.elim (by cases h.2.1)
  | none =>
    isplit
    · iintro ⟨%h1, _, %sz', %al', %⟨hsz, hal, h3, h4, h5, h6⟩⟩
      simp only [GlobalEnv.computeSize, GlobalEnv.computeAlign] at hsz hal
      cases hsz; cases hal
      ipureintro; exact ⟨h1, rfl, h3, h4, h5, h6⟩
    · iintro %⟨h1, _, h3, h4, h5, h6⟩
      isplitr; · ipureintro; exact h1
      isplitr; · ipureintro; trivial
      iexists sz, al
      ipureintro
      simp only [GlobalEnv.computeSize, GlobalEnv.computeAlign]
      exact ⟨rfl, rfl, h3, h4, h5, h6⟩

omit [InvGS_gen hlc GF] [BasicMemGS T GF] [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF] [LLBCBaseGS GF] in
private theorem ref_sized_ty_wf (pc : ProgCtx T) (mutk : Mutability) (pi : PointeeInfo)
    {sz : Size} {al : Align} (hlay : pi.layout = .Sized sz al)
    (hpwf : pi.checkWf T pc.env.prog = .ok ()) :
    (Ty.Ptr (.Ref mutk pi)).Wf T pc.env.prog := by
  have htwf := pc.polyTysWf.target_wf
  unfold LLBC.Poly.TargetBasicWf at htwf
  simp only [Bool.and_eq_true, beq_iff_eq] at htwf
  have hvptr : Target.validSize T (Target.ptrSize T) = true := htwf.1.1.2
  have hmod : (Target.ptrSize T).bytes % (Target.ptrAlign T).bytes = 0 := htwf.2
  have hlay_ptr : (Ty.Ptr (.Ref mutk pi)).layout? T = some (.Sized (Target.ptrSize T) (Target.ptrAlign T)) := by
    simp [Ty.layout?, PtrType.metaKind, hlay, LayoutStrategy.metaKind]
  rw [Ty.Wf]
  have hchk : (Ty.Ptr (.Ref mutk pi)).checkWf T pc.env.prog = .ok () := by
    unfold Ty.checkWf PtrType.checkWf
    dsimp only
    rw [hpwf]
    show (do
      let some layout := (Ty.Ptr (.Ref mutk pi)).layout? T | throwWf "Type: invalid layout"
      layout.checkWf T pc.env.prog
      layout.checkAligned
      ensureWfPure (layout.metaKind == (Ty.Ptr (.Ref mutk pi)).metaKind)
        "Type::meta_kind() must match the Type::layout()'s kind") = .ok ()
    rw [hlay_ptr]
    simp [Ty.metaKind, LayoutStrategy.metaKind,
      LayoutStrategy.checkWf, LayoutStrategy.checkAligned, ensureWfPure, hvptr, hmod]
    rfl
  simp [hchk, Except.isOk, Except.toBool]

/-- Canonical `ResolvedTy` for `&'a U` or `&'a mut U` whose pointee `pi` is sized. -/
def safeRefResolvedTy (T : Type) [Target T] (mutk : Mutability) (pi : PointeeInfo) : ResolvedTy where
  ty := .Ptr (.Ref mutk pi)
  pointee := {
    layout := .Sized (Target.ptrSize T) (Target.ptrAlign T)
    inhabited := pi.inhabited
    unsafe_cells := .Sized []
    freeze := true
    unpin := true
  }

omit [InvGS_gen hlc GF] [BasicMemGS T GF] [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF] [LLBCBaseGS GF] in
theorem safeRefResolvedTy_wf (pc : ProgCtx T) (mutk : Mutability) (pi : PointeeInfo)
    {sz : Size} {al : Align} (hlay : pi.layout = .Sized sz al)
    (hpwf : pi.checkWf T pc.env.prog = .ok ()) :
    LLBC.Poly.ResolvedTyWf T pc.env.prog (safeRefResolvedTy T mutk pi) := by
  have htwf := pc.polyTysWf.target_wf
  unfold LLBC.Poly.TargetBasicWf at htwf
  simp only [Bool.and_eq_true, beq_iff_eq] at htwf
  have hvptr : Target.validSize T (Target.ptrSize T) = true := htwf.1.1.2
  have hmod : (Target.ptrSize T).bytes % (Target.ptrAlign T).bytes = 0 := htwf.2
  have hcells0 : UnsafeCellStrategy.checkCells [] (Target.ptrSize T) = .ok () := by
    have hle : Size.ZERO ≤ Target.ptrSize T := Nat.zero_le _
    simp [UnsafeCellStrategy.checkCells, ensureWfPure, hle]
  refine ⟨ref_sized_ty_wf pc mutk pi hlay hpwf, ?_, ?_, trivial⟩
  · simp [safeRefResolvedTy, Ty.layout?, PtrType.metaKind, hlay, LayoutStrategy.metaKind]
  · simp [safeRefResolvedTy, PointeeInfo.checkWf, LayoutStrategy.checkWf,
      UnsafeCellStrategy.checkWf, ensureWfPure, hvptr, bind, Except.bind, hcells0]

omit [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF] [LLBCBaseGS GF] in
private theorem ptr_inbounds_alive_scaleDFrac_split
    (ptr : MrThinPtr) (off : Int) (q₁ q₂ : Qp) (dq_al : DFrac) :
    ptr_inbounds_alive T ptr off (scaleDFrac dq_al (q₁ + q₂)) ⊣⊢@{IProp GF}
      ptr_inbounds_alive T ptr off (scaleDFrac dq_al q₁) ∗
      ptr_inbounds_alive T ptr off (scaleDFrac dq_al q₂) := by
  by_cases h0 : off = 0
  · subst h0; unfold ptr_inbounds_alive; simp only [↓reduceIte]
    isplit <;> iintro H
    · isplitl [H]; · iexact H
      itrivial
    · itrivial
  · unfold ptr_inbounds_alive; simp only [h0, ↓reduceIte]
    isplit
    · iintro ⟨%id, %kind, %ba, %asz, %aal, %hp, #Hinfo, Hal⟩
      irevert Hal; rw [scaleDFrac_add_right]; iintro Hal
      icases (alloc_alive_op_iff id kind asz _ _).mp $$ Hal with ⟨Hal1, Hal2⟩
      isplitl [Hal1]
      · iexists id, kind, ba, asz, aal; isplitr; · ipureintro; exact hp
        iframe Hinfo Hal1
      · iexists id, kind, ba, asz, aal; isplitr; · ipureintro; exact hp
        iframe Hinfo Hal2
    · iintro ⟨⟨%id1, %k1, %ba1, %asz1, %al1, %hp1, #Hi1, Hal1⟩,
              ⟨%id2, %k2, %ba2, %asz2, %al2, %hp2, #Hi2, Hal2⟩⟩
      have hid : id1 = id2 := by have h := hp1.1; rw [hp2.1] at h; cases h; rfl
      subst hid
      ihave %heq := alloc_info_agree (T := T) id1 k1 k2 ba1 ba2 asz1 asz2 al1 al2 $$ Hi1 Hi2
      obtain ⟨rfl, rfl, rfl, rfl⟩ := heq
      iexists id1, k1, ba1, asz1, al1
      isplitr; · ipureintro; exact hp1
      isplitr; · iexact Hi1
      rw [scaleDFrac_add_right]
      iapply (alloc_alive_op_iff id1 k1 asz1 _ _).mpr
      iframe Hal1 Hal2

private theorem safeRefResolvedTy_isCycleStub (mutk : Mutability) (pi : PointeeInfo) :
    (safeRefResolvedTy T mutk pi).isCycleStub = false := rfl

private theorem safeRefResolvedTy_isSized (mutk : Mutability) (pi : PointeeInfo) :
    (safeRefResolvedTy T mutk pi).pointee.layout.isSized = true := rfl

omit [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF] in
private noncomputable def safeRefSemInterp (pc : ProgCtx T) (mutk : Mutability) (pi : PointeeInfo)
    {sz : Size} {al : Align} (hlay : pi.layout = .Sized sz al)
    (hpwf : pi.checkWf T pc.env.prog = .ok ()) : SemTyInterp T GF pc :=
  mkPrimSemTyInterp pc (safeRefResolvedTy T mutk pi)
    (safeRefResolvedTy_wf pc mutk pi hlay hpwf) (safeRefResolvedTy_isCycleStub mutk pi)
    (fun v mv => ∃ ptr : MrPtr, v = .rawPtr ptr ∧ mv = .Ptr ptr ∧ SafeRefPtrPureValid T ptr pi sz al)
    (by
      rintro v mv ⟨ptr, rfl, rfl, hvalid⟩
      exact (BI.pure_intro hvalid).trans (val_valid_safeRef_iff pc.env mutk pi sz al hlay ptr).mpr)
    (by rintro v mv ⟨ptr, rfl, rfl, _⟩; exact ShareRel.rawPtr ptr)

omit [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF] in
private theorem safeRefSemInterp_resolvedTy (pc : ProgCtx T) (mutk : Mutability) (pi : PointeeInfo)
    {sz : Size} {al : Align} (hlay : pi.layout = .Sized sz al)
    (hpwf : pi.checkWf T pc.env.prog = .ok ()) :
    (safeRefSemInterp (GF := GF) pc mutk pi hlay hpwf).resolvedTy = safeRefResolvedTy T mutk pi := rfl

omit [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF] in
private theorem safeRefSemInterp_concretizes (pc : ProgCtx T) (mutk : Mutability) (pi : PointeeInfo)
    {sz : Size} {al : Align} (hlay : pi.layout = .Sized sz al)
    (hpwf : pi.checkWf T pc.env.prog = .ok ()) (v : LLBCVal) (mv : MrValue) :
    (safeRefSemInterp (GF := GF) pc mutk pi hlay hpwf).concretizes v mv =
      iprop(⌜∃ ptr : MrPtr, v = .rawPtr ptr ∧ mv = .Ptr ptr ∧ SafeRefPtrPureValid T ptr pi sz al⌝) := rfl

omit [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF] in
private theorem safeRefSemInterp_ownNoAddr (pc : ProgCtx T) (mutk : Mutability) (pi : PointeeInfo)
    {sz : Size} {al : Align} (hlay : pi.layout = .Sized sz al)
    (hpwf : pi.checkWf T pc.env.prog = .ok ()) (γt : LLBCThreadId) (v : LLBCVal) :
    (safeRefSemInterp (GF := GF) pc mutk pi hlay hpwf).ownNoAddr γt v =
      iprop(⌜∃ mv : MrValue, ∃ ptr : MrPtr,
        v = .rawPtr ptr ∧ mv = .Ptr ptr ∧ SafeRefPtrPureValid T ptr pi sz al⌝) := rfl

/-- Low-level 0-step Layer-2 `HiTyRel` for safe pointers `.Ptr (.Ref mutk pi)` (`HiTy := MrPtr`)
    parameterized by a pointer-indexed fraction `dqOf : MrPtr → DFrac` for `ptr_inbounds_alive`. -/
noncomputable def safeRefHiTyRel (pc : ProgCtx T) (mutk : Mutability) (pi : PointeeInfo)
    {sz : Size} {al : Align} (hlay : pi.layout = .Sized sz al)
    (hpwf : pi.checkWf T pc.env.prog = .ok ()) (dqOf : MrPtr → DFrac) : HiTyRel T GF Eff pc where
  HiTy := MrPtr
  ShrWit := Unit
  inh := ⟨⟨⟨0, none⟩, none⟩⟩
  semInterp := safeRefSemInterp pc mutk pi hlay hpwf
  zeroShareSteps _ := ⟨rfl, rfl⟩
  ownRel _ ptr v := iprop(⌜v = .rawPtr ptr ∧ SafeRefPtrPureValid T ptr pi sz al⌝ ∗
    ptr_inbounds_alive T ptr.thin_pointer sz.bytes (dqOf ptr))
  hiOwnVal _ ptr mv := iprop(⌜mv = .Ptr ptr ∧ SafeRefPtrPureValid T ptr pi sz al⌝ ∗
    ptr_inbounds_alive T ptr.thin_pointer sz.bytes (dqOf ptr))
  shrRel _ q ptr _ u := iprop(⌜u = .rawPtr ptr ∧ SafeRefPtrPureValid T ptr pi sz al⌝ ∗
    ptr_inbounds_alive T ptr.thin_pointer sz.bytes (scaleDFrac (dqOf ptr) q))
  ownRel_wf _ _ v := by
    iintro ⟨⟨%hv, _⟩, _⟩; subst hv; ipureintro; simp [LLBCVal.hasNoOuterAdt]
  shrRel_wf _ _ _ _ u := by
    iintro ⟨⟨%hu, _⟩, _⟩; subst hu; ipureintro; simp [LLBCVal.hasNoOuterAdt]
  shrRel_fractional _ ptr _ u := by
    constructor; intro q₁ q₂
    isplit
    · iintro ⟨%hp, Hal⟩
      icases (ptr_inbounds_alive_scaleDFrac_split ptr.thin_pointer sz.bytes q₁ q₂ (dqOf ptr)).mp $$ Hal with ⟨H1, H2⟩
      isplitl [H1]
      · isplitr; · { ipureintro; exact hp }; iexact H1
      · isplitr; · { ipureintro; exact hp }; iexact H2
    · iintro ⟨⟨%hp, H1⟩, ⟨_, H2⟩⟩
      isplitr; · ipureintro; exact hp
      iapply (ptr_inbounds_alive_scaleDFrac_split ptr.thin_pointer sz.bytes q₁ q₂ (dqOf ptr)).mpr
      iframe H1 H2
  hiUnshareMask _ _ _ := ∅
  hiUnshareMask_sub _ _ _ := LawfulSet.empty_subset
  hi_share γt p ptr v E F _ := by
    iintro ⟨⟨%⟨hv, hval⟩, Hal⟩, Hpl, Hpool⟩
    subst hv
    imod ((safeRefSemInterp pc mutk pi hlay hpwf).share_keyed_zero γt p (.rawPtr ptr) E F
        (by rfl) (by rfl) rfl) $$ [Hpl Hpool] with ⟨%u, %hsh, Hspl, Hpool'⟩
    · iframe Hpl Hpool
    cases hsh with | rawPtr _ =>
    imodintro; iexists (), (.rawPtr ptr)
    isplitr; · ipureintro; exact ShareRel.rawPtr ptr
    isplitl [Hal]
    · isplitr; · ipureintro; exact ⟨rfl, hval⟩
      rw [scaleDFrac_one]; iexact Hal
    · iframe Hspl Hpool'
  hi_unshare γt p ptr _ u E F _ := by
    iintro ⟨⟨%⟨hu, hval⟩, Hal⟩, Hspl, Hpool⟩
    imod ((safeRefSemInterp pc mutk pi hlay hpwf).unshare_keyed_zero γt p u E F
        LawfulSet.empty_subset rfl) $$ [Hspl Hpool] with ⟨%v', %hsh, Hpl, Hpool'⟩
    · iframe Hspl Hpool
    subst hu
    have hv' : v' = .rawPtr ptr := by cases hsh; rfl
    subst hv'
    imodintro; iexists (.rawPtr ptr)
    isplitr; · ipureintro; exact ShareRel.rawPtr ptr
    isplitl [Hal]
    · isplitr; · ipureintro; exact ⟨rfl, hval⟩
      irevert Hal; rw [scaleDFrac_one]; iintro Hal; iexact Hal
    · iframe Hpl Hpool'
  hi_load_val γt p ptr v hsized := by
    iintro ⟨⟨%⟨hv, hval⟩, Hal⟩, Hpl⟩
    subst hv
    icases ((safeRefSemInterp pc mutk pi hlay hpwf).ownPlace_to_ownVal γt p (.rawPtr ptr) hsized
        (by simp) (by simp) (by simp [LLBCVal.hasNoOuterUnsafeCell])
        (Or.inr (by simp [LLBCVal.hasNoOuterAdt]))) $$ Hpl with ⟨%mv, Hpts, Hconc, _⟩
    irevert Hconc; rw [safeRefSemInterp_concretizes]; iintro %⟨ptr', hv', hmv, _⟩
    cases hv'; subst hmv
    iexists (.Ptr ptr)
    isplitl [Hpts]; · irevert Hpts; rw [safeRefSemInterp_resolvedTy]; iintro Hpts; iexact Hpts
    isplitr
    · rw [safeRefSemInterp_resolvedTy]; dsimp only [safeRefResolvedTy]
      iapply (val_valid_safeRef_iff pc.env mutk pi sz al hlay ptr).mpr; ipureintro; exact hval
    isplitr; · ipureintro; exact ⟨rfl, hval⟩
    iexact Hal
  hiDerefTok mv := iprop(∃ ptr : MrPtr,
    ⌜mv = .Ptr ptr ∧ SafeRefPtrPureValid T ptr pi sz al⌝ ∗
    ptr_inbounds_alive T ptr.thin_pointer sz.bytes (dqOf ptr))
  hiDerefTok_timeless _ := inferInstance
  hiOwnVal_acc_deref _ ptr mv := by
    iintro ⟨%⟨hmv, hval⟩, Hal⟩
    subst hmv
    isplitl [Hal]
    · iexists ptr; isplitr; · ipureintro; exact ⟨rfl, hval⟩
      iexact Hal
    · iintro ⟨%ptr', %⟨hmv', _⟩, Hal'⟩
      cases hmv'
      isplitr; · ipureintro; exact ⟨rfl, hval⟩
      iexact Hal'
  hi_check_deref SpawnOblig Ms tid mv := by
    iintro ⟨%ptr, %⟨hmv, hval⟩, Hal⟩
    subst hmv
    rw [safeRefSemInterp_resolvedTy]; dsimp only [safeRefResolvedTy]
    have hsz_eq : pc.env.computeSize pi.layout ptr.metadata = .ret sz := by
      simp [GlobalEnv.computeSize, hlay, hval.2.1, LayoutStrategy.computeSizeAndAlign]; rfl
    ihave Hwp := iwp_checkValueDerefLang_ptr SpawnOblig _root_.MiniRust.Iris.NoErrPost tid pc.env ptr
      (.Ref mutk pi) (ptr_inbounds_alive T ptr.thin_pointer sz.bytes (dqOf ptr)) _
      (iwp_checkPtrDerefLang_inbounds_alive SpawnOblig _root_.MiniRust.Iris.NoErrPost tid (Ms := Ms)
        pc.env ptr (.Ref mutk pi) pi sz (dqOf ptr) rfl hsz_eq) $$ Hal
    iapply wpi_wand $$ Hwp
    iintro %u Hal'; cases u
    iexists ptr; isplitr; · ipureintro; exact ⟨rfl, hval⟩
    iexact Hal'
  hi_store_val γt p' ptr mv E hsized _ := by
    iintro ⟨Hpts, %⟨hmv, hval⟩, Hal⟩
    subst hmv
    ihave Hpl := ((safeRefSemInterp pc mutk pi hlay hpwf).ownPlace_of_ownVal γt p' (.rawPtr ptr) hsized
        (by simp) (by simp) (by simp [LLBCVal.hasNoOuterUnsafeCell])
        (Or.inr (by simp [LLBCVal.hasNoOuterAdt]))) $$ [Hpts]
    · iexists (.Ptr ptr)
      isplitl [Hpts]; · rw [safeRefSemInterp_resolvedTy]; iexact Hpts
      isplitr
      · rw [safeRefSemInterp_concretizes]; ipureintro; exact ⟨ptr, rfl, rfl, hval⟩
      · rw [safeRefSemInterp_ownNoAddr]; ipureintro; exact ⟨.Ptr ptr, ptr, rfl, rfl, hval⟩
    imodintro; iexists (.rawPtr ptr)
    isplitr [Hpl]; · isplitr; · { ipureintro; exact ⟨rfl, hval⟩ }; iexact Hal
    iexact Hpl

omit [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF] in
private theorem safeRef_pack (mutk : Mutability) (pi : PointeeInfo)
    {sz : Size} {al : Align} (hlay : pi.layout = .Sized sz al)
    (hpwf : pi.checkWf T pc.env.prog = .ok ()) (dqOf : MrPtr → DFrac)
    (γt : LLBCThreadId) (p : MrPlace) (ptr : MrPtr) :
    live_place_pts T pc.env p (.own 1) (.Ptr ptr) (.Ptr (.Ref mutk pi)) ∗
      ptr_inbounds_alive T ptr.thin_pointer sz.bytes (dqOf ptr) ⊢@{IProp GF}
      ∃ v : LLBCVal, (safeRefHiTyRel (Eff := Eff) pc mutk pi hlay hpwf dqOf).ownHiPlace γt p ptr v := by
  iintro ⟨Hpts, Hal⟩
  icases live_place_pts_extract_val_valid pc.env p (.own 1) (.Ptr ptr) (.Ptr (.Ref mutk pi)) $$ Hpts with
    ⟨Hpts, #Hv⟩
  ihave %hval := (val_valid_safeRef_iff pc.env mutk pi sz al hlay ptr).mp $$ Hv
  iexists (.rawPtr ptr)
  unfold HiTyRel.ownHiPlace safeRefHiTyRel
  dsimp only
  isplitl [Hal]
  · isplitr; · { ipureintro; exact ⟨rfl, hval⟩ }; iexact Hal
  · iapply ((safeRefSemInterp pc mutk pi hlay hpwf).ownPlace_of_ownVal γt p (.rawPtr ptr)
        (safeRefResolvedTy_isSized mutk pi) (by simp) (by simp)
        (by simp [LLBCVal.hasNoOuterUnsafeCell]) (Or.inr (by simp [LLBCVal.hasNoOuterAdt])))
    iexists (.Ptr ptr)
    isplitl [Hpts]; · rw [safeRefSemInterp_resolvedTy]; dsimp only [safeRefResolvedTy]; iexact Hpts
    isplitr
    · rw [safeRefSemInterp_concretizes]; ipureintro; exact ⟨ptr, rfl, rfl, hval⟩
    · rw [safeRefSemInterp_ownNoAddr]; ipureintro; exact ⟨.Ptr ptr, ptr, rfl, rfl, hval⟩

omit [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF] in
private theorem safeRef_unpack (mutk : Mutability) (pi : PointeeInfo)
    {sz : Size} {al : Align} (hlay : pi.layout = .Sized sz al)
    (hpwf : pi.checkWf T pc.env.prog = .ok ()) (dqOf : MrPtr → DFrac)
    (γt : LLBCThreadId) (p : MrPlace) (ptr : MrPtr) (v : LLBCVal) :
    (safeRefHiTyRel (Eff := Eff) pc mutk pi hlay hpwf dqOf).ownHiPlace γt p ptr v ⊢@{IProp GF}
      live_place_pts T pc.env p (.own 1) (.Ptr ptr) (.Ptr (.Ref mutk pi)) ∗
      ptr_inbounds_alive T ptr.thin_pointer sz.bytes (dqOf ptr) := by
  unfold HiTyRel.ownHiPlace safeRefHiTyRel
  dsimp only
  iintro ⟨⟨%⟨hv, _⟩, Hal⟩, Hpl⟩
  subst hv
  icases ((safeRefSemInterp pc mutk pi hlay hpwf).ownPlace_to_ownVal γt p (.rawPtr ptr)
      (safeRefResolvedTy_isSized mutk pi) (by simp) (by simp)
      (by simp [LLBCVal.hasNoOuterUnsafeCell]) (Or.inr (by simp [LLBCVal.hasNoOuterAdt]))) $$ Hpl with
    ⟨%mv, Hpts, Hconc, _⟩
  irevert Hconc; rw [safeRefSemInterp_concretizes]; iintro %⟨ptr', hv', hmv, _⟩
  cases hv'; subst hmv
  irevert Hpts; rw [safeRefSemInterp_resolvedTy]; dsimp only [safeRefResolvedTy]; iintro Hpts
  iframe Hpts Hal

/-- Reversible `ptr_inbounds_alive` accessor for a shared place `H_U.shrHiPlace`
    paired with `live_place_inbounds`, matching `SliceShrInboundsAcc` (`MemAndSliceOpsWPCore`). -/
def ElemShrInboundsAcc (H_U : HiTyRel T GF Eff pc)
    (hsized : H_U.semInterp.resolvedTy.pointee.layout.isSized = true) : Prop :=
  ∀ (γt : LLBCThreadId) (q : Qp) (p : MrPlace) (x : H_U.HiTy) (w : H_U.ShrWit) (u : LLBCVal),
    let elemSz := sliceElemSz H_U hsized
    H_U.shrHiPlace γt q p x w u ∗ live_place_inbounds T p elemSz ⊢@{IProp GF}
      ∃ dq_al : DFrac,
        ptr_inbounds_alive T p.ptr.thin_pointer elemSz.bytes dq_al ∗
        (ptr_inbounds_alive T p.ptr.thin_pointer elemSz.bytes dq_al -∗
          H_U.shrHiPlace γt q p x w u)

omit [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF] in
/-- Automatic `ElemShrInboundsAcc` for any `UnsafeCell`-free `H_U` satisfying `IsShrCopyInterp`. -/
theorem elemShrInboundsAcc_of_shrCopy (H_U : HiTyRel T GF Eff pc)
    (hsized : H_U.semInterp.resolvedTy.pointee.layout.isSized = true)
    (hShrCopy : IsShrCopyInterp pc H_U.semInterp) :
    ElemShrInboundsAcc H_U hsized := by
  intro γt q p x w u
  dsimp only
  let elemSz := sliceElemSz H_U hsized
  let elemAl := sliceElemAl H_U hsized
  have helay := sliceElem_layout H_U hsized
  unfold HiTyRel.shrHiPlace
  iintro ⟨⟨Hshr, Hspl⟩, #Hinb⟩
  icases hShrCopy γt q p u $$ Hspl with ⟨%mv, _, Hpts, Hclose_u, _, _⟩
  icases live_place_pts_to_ptr_inbounds_acc pc.env p (.own q) mv H_U.semInterp.resolvedTy.ty
      elemSz elemAl helay $$ [Hpts] with ⟨%dq_al, Hraw, Hal, Hclose_pts⟩
  · iframe Hpts Hinb
  iexists dq_al
  isplitl [Hal]; · iexact Hal
  iintro Hal'
  ihave Hpts' := Hclose_pts $$ Hraw Hal'
  ihave Hspl' := Hclose_u $$ Hpts'
  iframe Hshr Hspl'

omit [Target T] [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF] [LLBCBaseGS GF] in
private theorem alloc_alive_split_two_id (id : AllocId) (kind : AllocationKind) (asz : Size)
    (dq₁ dq₂ : DFrac) :
    alloc_alive (T := T) id kind asz dq₁ ∗ alloc_alive (T := T) id kind asz dq₂ ⊢@{IProp GF}
      ∃ dq_h : DFrac,
        alloc_alive (T := T) id kind asz dq_h ∗
        alloc_alive (T := T) id kind asz dq_h ∗
        (alloc_alive (T := T) id kind asz dq_h -∗
         alloc_alive (T := T) id kind asz dq_h -∗
          alloc_alive (T := T) id kind asz dq₁ ∗ alloc_alive (T := T) id kind asz dq₂) := by
  cases dq₁ with
  | own q₁ =>
    cases dq₂ with
    | own q₂ =>
      have hsp : (DFrac.own q₁ • DFrac.own q₂ : DFrac) =
          (DFrac.own (q₁ + q₂).half • DFrac.own (q₁ + q₂).half : DFrac) := by
        change DFrac.own (q₁ + q₂) = DFrac.own ((q₁ + q₂).half + (q₁ + q₂).half)
        rw [Qp.half_add_half]
      iintro ⟨H1, H2⟩
      icombine H1 H2 as Hc
      irevert Hc; rw [hsp]; iintro Hc
      icases (alloc_alive_op_iff id kind asz _ _).mp $$ Hc with ⟨Ha, Hb⟩
      iexists (.own (q₁ + q₂).half)
      iframe Ha Hb
      iintro Ha' Hb'
      icombine Ha' Hb' as Hc'
      irevert Hc'; rw [← hsp]; iintro Hc'
      iapply (alloc_alive_op_iff id kind asz (.own q₁) (.own q₂)).mp
      iexact Hc'
    | discard =>
      iintro ⟨H1, #H2⟩
      iexists .discard
      isplitr; · iexact H2
      isplitr; · iexact H2
      iintro _ _; isplitl [H1]; · iexact H1
      iexact H2
    | ownDiscard q₂ =>
      iintro ⟨H1, H2⟩
      have hd : DFrac.ownDiscard q₂ = DFrac.own q₂ • (.discard : DFrac) := rfl
      irevert H2; rw [hd]; iintro H2
      icases (alloc_alive_op_iff id kind asz (.own q₂) .discard).mp $$ H2 with ⟨Hq2, #Hdis⟩
      have hsp : (DFrac.own q₁ • DFrac.own q₂ : DFrac) =
          (DFrac.own (q₁ + q₂).half • DFrac.own (q₁ + q₂).half : DFrac) := by
        change DFrac.own (q₁ + q₂) = DFrac.own ((q₁ + q₂).half + (q₁ + q₂).half)
        rw [Qp.half_add_half]
      icombine H1 Hq2 as Hc
      irevert Hc; rw [hsp]; iintro Hc
      icases (alloc_alive_op_iff id kind asz _ _).mp $$ Hc with ⟨Ha, Hb⟩
      iexists (.ownDiscard (q₁ + q₂).half)
      have hd' : DFrac.ownDiscard (q₁ + q₂).half = DFrac.own (q₁ + q₂).half • DFrac.discard := rfl
      isplitl [Ha]
      · rw [hd']; iapply (alloc_alive_op_iff id kind asz _ _).mpr; isplitl [Ha]; · iexact Ha
        iexact Hdis
      isplitl [Hb]
      · rw [hd']; iapply (alloc_alive_op_iff id kind asz _ _).mpr; isplitl [Hb]; · iexact Hb
        iexact Hdis
      · iintro Ha' Hb'
        irevert Ha' Hb'; rw [hd']; iintro Ha' Hb'
        icases (alloc_alive_op_iff id kind asz _ .discard).mp $$ Ha' with ⟨Ha'', _⟩
        icases (alloc_alive_op_iff id kind asz _ .discard).mp $$ Hb' with ⟨Hb'', _⟩
        icombine Ha'' Hb'' as Hc'
        irevert Hc'; rw [← hsp]; iintro Hc'
        icases (alloc_alive_op_iff id kind asz (.own q₁) (.own q₂)).mp $$ Hc' with ⟨Hq1', Hq2'⟩
        isplitl [Hq1']; · iexact Hq1'
        iapply (alloc_alive_op_iff id kind asz (.own q₂) .discard).mpr
        isplitl [Hq2']; · iexact Hq2'
        iexact Hdis
  | discard =>
    iintro ⟨#H1, H2⟩
    iexists .discard
    isplitr; · iexact H1
    isplitr; · iexact H1
    iintro _ _; isplitr; · iexact H1
    iexact H2
  | ownDiscard q₁ =>
    iintro ⟨H1, H2⟩
    have hd : DFrac.ownDiscard q₁ = DFrac.own q₁ • (.discard : DFrac) := rfl
    irevert H1; rw [hd]; iintro H1
    icases (alloc_alive_op_iff id kind asz (.own q₁) .discard).mp $$ H1 with ⟨Hq1, #Hdis⟩
    iexists .discard
    isplitr; · iexact Hdis
    isplitr; · iexact Hdis
    iintro _ _
    isplitl [Hq1]
    · iapply (alloc_alive_op_iff id kind asz (.own q₁) .discard).mpr
      isplitl [Hq1]; · iexact Hq1
      iexact Hdis
    · iexact H2

omit [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF] [LLBCBaseGS GF] in
private theorem ptr_inbounds_alive_split_two (ptr₁ ptr₂ : MrPtr) (sz : Size)
    (dq₁ dq₂ : DFrac) :
    ptr_inbounds_alive T ptr₁.thin_pointer sz.bytes dq₁ ∗
      ptr_inbounds_alive T ptr₂.thin_pointer sz.bytes dq₂ ⊢@{IProp GF}
      ∃ dqOf : MrPtr → DFrac,
        ptr_inbounds_alive T ptr₁.thin_pointer sz.bytes (dqOf ptr₁) ∗
        ptr_inbounds_alive T ptr₂.thin_pointer sz.bytes (dqOf ptr₂) ∗
        (ptr_inbounds_alive T ptr₁.thin_pointer sz.bytes (dqOf ptr₁) -∗
         ptr_inbounds_alive T ptr₂.thin_pointer sz.bytes (dqOf ptr₂) -∗
          ptr_inbounds_alive T ptr₁.thin_pointer sz.bytes dq₁ ∗
          ptr_inbounds_alive T ptr₂.thin_pointer sz.bytes dq₂) := by
  by_cases heq : ptr₁ = ptr₂
  · subst heq
    by_cases h0 : sz.bytes = 0
    · iintro _
      iexists (fun _ => dq₁)
      unfold ptr_inbounds_alive; rw [h0]; simp only [↓reduceIte]
      isplitr; · itrivial
      isplitr; · itrivial
      iintro _ _; isplitr <;> itrivial
    · unfold ptr_inbounds_alive; simp only [h0, ↓reduceIte]
      iintro ⟨⟨%id1, %k1, %ba1, %asz1, %al1, %hp1, #Hi1, Hal1⟩,
              ⟨%id2, %k2, %ba2, %asz2, %al2, %hp2, #Hi2, Hal2⟩⟩
      have hid : id1 = id2 := by have h := hp1.1; rw [hp2.1] at h; cases h; rfl
      subst hid
      ihave %heq_i := alloc_info_agree (T := T) id1 k1 k2 ba1 ba2 asz1 asz2 al1 al2 $$ Hi1 Hi2
      obtain ⟨rfl, rfl, rfl, rfl⟩ := heq_i
      icases (alloc_alive_split_two_id id1 k1 asz1 dq₁ dq₂) $$ [Hal1 Hal2] with
        ⟨%dq_h, Ha, Hb, Hback⟩
      · iframe Hal1 Hal2
      iexists (fun _ => dq_h)
      isplitl [Ha]; · iexists id1, k1, ba1, asz1, al1; isplitr; · { ipureintro; exact hp1 }; iframe Hi1 Ha
      isplitl [Hb]; · iexists id1, k1, ba1, asz1, al1; isplitr; · { ipureintro; exact hp1 }; iframe Hi1 Hb
      iintro ⟨%id_a, %k_a, %ba_a, %asz_a, %al_a, %hp_a, #Hi_a, Ha'⟩
        ⟨%id_b, %k_b, %ba_b, %asz_b, %al_b, %hp_b, #Hi_b, Hb'⟩
      have hida : id1 = id_a := by have h := hp1.1; rw [hp_a.1] at h; cases h; rfl
      have hidb : id1 = id_b := by have h := hp1.1; rw [hp_b.1] at h; cases h; rfl
      subst hida hidb
      ihave %ha_i := alloc_info_agree (T := T) id1 k1 k_a ba1 ba_a asz1 asz_a al1 al_a $$ Hi1 Hi_a
      ihave %hb_i := alloc_info_agree (T := T) id1 k1 k_b ba1 ba_b asz1 asz_b al1 al_b $$ Hi1 Hi_b
      obtain ⟨rfl, rfl, rfl, rfl⟩ := ha_i; obtain ⟨rfl, rfl, rfl, rfl⟩ := hb_i
      ihave ⟨Hq1, Hq2⟩ := Hback $$ Ha' Hb'
      isplitl [Hq1]; · iexists id1, k1, ba1, asz1, al1; isplitr; · { ipureintro; exact hp1 }; iframe Hi1 Hq1
      · iexists id1, k1, ba1, asz1, al1; isplitr; · { ipureintro; exact hp2 }; iframe Hi1 Hq2
  · iintro ⟨H1, H2⟩
    iexists (fun p => if p = ptr₁ then dq₁ else dq₂)
    simp only [↓reduceIte, show (ptr₂ = ptr₁) = False from propext ⟨Ne.symm heq, False.elim⟩]
    isplitl [H1]; · iexact H1
    isplitl [H2]; · iexact H2
    iintro H1' H2'; iframe H1' H2'

omit [InvGS_gen hlc GF] [BasicMemGS T GF] [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF] [LLBCBaseGS GF] in
private theorem collectNestedOuterRegions_eq_nil_of_hb (r : RegionVar) :
    ∀ (t : SymTy), t.hasBorrows = false → t.collectNestedOuterRegions r = []
  | .tuple elems, hb => by
    rw [SymTy.collectNestedOuterRegions.eq_def]
    dsimp only
    simp only [SymTy.hasBorrows, List.any_eq_false, List.mem_attach, true_implies, Bool.not_eq_true] at hb
    have hf : (elems.attach.flatMap fun x => x.1.collectNestedOuterRegions r) = [] := by
      rw [List.flatMap_eq_nil_iff]
      rintro ⟨e, he⟩ _
      have : sizeOf e < sizeOf (SymTy.tuple elems) := SymTy.mem_tuple_sizeOf_lt he
      exact collectNestedOuterRegions_eq_nil_of_hb r e (hb ⟨e, he⟩)
    rw [hf]; rfl
  | .box inner, hb => by
    rw [SymTy.collectNestedOuterRegions.eq_def]
    exact collectNestedOuterRegions_eq_nil_of_hb r inner (by simpa [SymTy.hasBorrows] using hb)
  | .pattern inner _, hb => by
    rw [SymTy.collectNestedOuterRegions.eq_def]
    exact collectNestedOuterRegions_eq_nil_of_hb r inner (by simpa [SymTy.hasBorrows] using hb)
  | .ref _ _ k, hb => by cases k <;> rw [SymTy.hasBorrows.eq_def] at hb <;> cases hb
  | .scalar _, _ | .array _ _, _ | .slice _, _ | .rawPtr _ _, _ | .fnDef _ _, _
  | .fnPtr _ _, _ | .adt _ _ _ _ _, _ | .typeVar _, _ | .never, _ | .traitType _ _, _ => by
    rw [SymTy.collectNestedOuterRegions.eq_def]
termination_by t _ => sizeOf t

omit [InvGS_gen hlc GF] [BasicMemGS T GF] [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF] [LLBCBaseGS GF] in
theorem memSwapMode2_sig_eq (gs : Gen.GenSubst) (ntc : Nat)
    (callerOutlives : List (RegionVar × RegionVar))
    (ρ₀ ρ₁ ρ₂ : RegionVar) (mutk : RefKind) (innerU : SymTy)
    (hreg_nr : 2 ≤ gs.numRegions) (hty_nt : 1 ≤ gs.numTypes)
    (hreg₀ : gs.regSubst 0 = ρ₀) (hreg₁ : gs.regSubst 1 = ρ₁)
    (hty₀ : gs.tySubst 0 = .ref ρ₂ innerU mutk)
    (hne₀ : ρ₀ ≠ .erased) (hne₁ : ρ₁ ≠ .erased) (hne₂ : ρ₂ ≠ .erased)
    (hdiff₀₁ : ρ₀ ≠ ρ₁) (hdiff₀₂ : ρ₀ ≠ ρ₂) (hdiff₁₂ : ρ₁ ≠ ρ₂)
    (hbU : innerU.hasBorrows = false) (hnoRegU : innerU.hasNoRegions = true) :
    let sig' := Gen.substGSymFunSig memSwapPolySig gs ntc callerOutlives
    sig'.inputs = [.ref ρ₀ (.ref ρ₂ innerU mutk) .Mut, .ref ρ₁ (.ref ρ₂ innerU mutk) .Mut] ∧
    sig'.output = .unit ∧
    sig'.regions = [ρ₀, ρ₁, ρ₂] ∧
    sig'.activeRegions = [ρ₀, ρ₁, ρ₂] ∧
    sig'.outlives = [(ρ₂, ρ₀), (ρ₂, ρ₁)] ∧
    sig'.hasNonStaticMutSignature = true ∧
    sig'.nestedInnerRegions = [ρ₂] ∧
    (∀ ρ, outlivesChildrenFor sig' ρ = []) ∧
    (inferSigSlots sig').outlivesDagOrder = [ρ₀, ρ₁, ρ₂] ∧
    inferRemEdgeSlotTys sig' = [] := by
  have h0t : 0 < gs.numTypes := hty_nt
  have h0r : 0 < gs.numRegions := Nat.lt_of_lt_of_le (by decide) hreg_nr
  have h1r : 1 < gs.numRegions := hreg_nr
  have hnest2 : Gen.instSigGNested2OutlivesOfTy (.ref ρ₂ innerU mutk) = [] := by
    cases mutk <;> cases innerU <;> simp [Gen.instSigGNested2OutlivesOfTy, SymTy.hasBorrows] at hbU ⊢
  have hsub_u : gs.substSymTy ntc (.typeVar 0) = .ref ρ₂ innerU mutk := by
    rw [gs.substSymTy_typeVar ntc (vid := 0) h0t, hty₀]
  have hmap0 : gs.mapRegionSingle (.free 0) = ρ₀ := by
    simp [Gen.GenSubst.mapRegionSingle, h0r, hreg₀]
  have hmap1 : gs.mapRegionSingle (.free 1) = ρ₁ := by
    simp [Gen.GenSubst.mapRegionSingle, h1r, hreg₁]
  have hin' : (Gen.substGSymFunSig memSwapPolySig gs ntc callerOutlives).inputs =
      [.ref ρ₀ (.ref ρ₂ innerU mutk) .Mut, .ref ρ₁ (.ref ρ₂ innerU mutk) .Mut] := by
    simp [Gen.substGSymFunSig, memSwapPolySig, Gen.GenSubst.substSymTy_ref, hmap0, hmap1, hsub_u]
  have hout' : (Gen.substGSymFunSig memSwapPolySig gs ntc callerOutlives).output = .unit := by
    simp [Gen.substGSymFunSig, memSwapPolySig, Gen.GenSubst.substSymTy_tuple]
  have hnoReg_all := (SymTy.hasNoRegions_iff_allRegions_nil innerU).mp hnoRegU
  have hact_ref : Gen.activeRegionsOf (.ref ρ₂ innerU mutk) = [ρ₂] := by
    simp [Gen.activeRegionsOf, SymTy.allRegions, hnoReg_all, hne₂, Gen.dedupRegions, Gen.dedupRegionsAux]
  have hact_in0 : Gen.activeRegionsOf (.ref ρ₀ (.ref ρ₂ innerU mutk) .Mut) = [ρ₀, ρ₂] := by
    simp [Gen.activeRegionsOf, SymTy.allRegions, hnoReg_all, hne₀, hne₂,
      Gen.dedupRegions, Gen.dedupRegionsAux, hdiff₀₂.symm]
  have hact_in1 : Gen.activeRegionsOf (.ref ρ₁ (.ref ρ₂ innerU mutk) .Mut) = [ρ₁, ρ₂] := by
    simp [Gen.activeRegionsOf, SymTy.allRegions, hnoReg_all, hne₁, hne₂,
      Gen.dedupRegions, Gen.dedupRegionsAux, hdiff₁₂.symm]
  have hact_u : Gen.activeRegionsOf .unit = [] := by
    simp [Gen.activeRegionsOf, SymTy.allRegions, Gen.dedupRegions, Gen.dedupRegionsAux]
  have hregs' : (Gen.substGSymFunSig memSwapPolySig gs ntc callerOutlives).regions = [ρ₀, ρ₁, ρ₂] := by
    dsimp only [Gen.substGSymFunSig]
    rw [show (memSwapPolySig.inputs.map (gs.substSymTy ntc)) =
        [.ref ρ₀ (.ref ρ₂ innerU mutk) .Mut, .ref ρ₁ (.ref ρ₂ innerU mutk) .Mut] from hin',
      show gs.substSymTy ntc memSwapPolySig.output = .unit from hout']
    dsimp only [Gen.instSigGRegions]
    rw [show (memSwapPolySig.regions.map gs.mapRegionSingle).filter (· != .erased) = [ρ₀, ρ₁] by
      simp [memSwapPolySig, hmap0, hmap1, hne₀, hne₁]]
    simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil, hact_in0, hact_in1, hact_u]
    simp [Gen.dedupRegions, Gen.dedupRegionsAux, hdiff₀₁.symm, hdiff₀₂.symm, hdiff₁₂.symm]
  have hact' : (Gen.substGSymFunSig memSwapPolySig gs ntc callerOutlives).activeRegions = [ρ₀, ρ₁, ρ₂] := by
    rw [SymFunSig.activeRegions, hregs']
    simp [hne₀, hne₁, hne₂, beq_false_of_ne hdiff₀₁.symm, beq_false_of_ne hdiff₀₂.symm,
      beq_false_of_ne hdiff₁₂.symm, List.eraseDups, List.eraseDupsBy, List.eraseDupsBy.loop]
  have houtl' : (Gen.substGSymFunSig memSwapPolySig gs ntc callerOutlives).outlives = [(ρ₂, ρ₀), (ρ₂, ρ₁)] := by
    dsimp only [Gen.substGSymFunSig]
    rw [show Gen.instSigGRegions memSwapPolySig gs _ _ = [ρ₀, ρ₁, ρ₂] from hregs']
    dsimp only [Gen.instSigGOutlives]
    have hscp : (memSwapPolySig.inputs.flatMap Gen.instSigGCarrierPairsOfTy) ++
        Gen.instSigGCarrierPairsOfTy memSwapPolySig.output = [(0, 0), (1, 0)] := by
      simp [memSwapPolySig, Gen.instSigGCarrierPairsOfTy, SymTy.allTypeVars]
    have htvs : (memSwapPolySig.inputs.flatMap SymTy.allTypeVars) ++ memSwapPolySig.output.allTypeVars = [0, 0] := by
      simp [memSwapPolySig, SymTy.allTypeVars]
    rw [hscp, htvs]
    simp only [memSwapPolySig, List.map_nil, List.flatMap_cons, List.flatMap_nil, List.nil_append,
      List.append_nil, hty₀, hact_ref, h0r, h1r, h0t, ↓reduceIte, hreg₀, hreg₁, hnest2, List.filter_nil]
    simp [Gen.dedupOutlives, Gen.dedupOutlivesAux, hdiff₀₁.symm,
      show (ρ₂ != ρ₀) = true from bne_iff_ne.mpr hdiff₀₂.symm,
      show (ρ₂ != ρ₁) = true from bne_iff_ne.mpr hdiff₁₂.symm]
  let sig' := Gen.substGSymFunSig memSwapPolySig gs ntc callerOutlives
  have hmut' : sig'.hasNonStaticMutSignature = true := by
    unfold SymFunSig.hasNonStaticMutSignature
    rw [hact', hin']
    simp only [List.isEmpty_cons, Bool.not_false, List.any_cons, Bool.true_and, Bool.or_eq_true]
    left; left; rw [SymTy.hasMutBorrowIn.eq_def]; simp
  have hbor_ref : (SymTy.ref ρ₂ innerU mutk).hasBorrows = true := by
    cases mutk <;> rw [SymTy.hasBorrows.eq_def]
  have hsh_ref : (SymTy.ref ρ₂ innerU mutk).nestedMutShapeOk = true := by
    rw [SymTy.nestedMutShapeOk.eq_def]
    cases mutk with
    | Shared => exact SymTy.hasBorrows_false_imp_flatMut innerU hbU
    | Mut => exact SymTy.hasBorrows_false_imp_nestedMutShapeOk innerU hbU
  have hcol_inner : ∀ r, SymTy.collectNestedOuterRegions r (.ref ρ₂ innerU mutk) = [] := fun r => by
    rw [SymTy.collectNestedOuterRegions.eq_def]
    cases mutk with
    | Shared => dsimp only; exact collectNestedOuterRegions_eq_nil_of_hb r innerU hbU
    | Mut =>
      dsimp only
      have hc0 := collectNestedOuterRegions_eq_nil_of_hb r innerU hbU
      simp [hbU, hc0]
  have hcol_mut : ∀ r r', SymTy.collectNestedOuterRegions r (.ref r' (.ref ρ₂ innerU mutk) .Mut) =
      if r' != .erased && r' != r && (r == ρ₂) then [r'] else [] := fun r r' => by
    rw [SymTy.collectNestedOuterRegions.eq_def]; dsimp only
    have hcon : (SymTy.ref ρ₂ innerU mutk).containsRegion r = (r == ρ₂) := by
      cases h : (r == ρ₂)
      · simp [SymTy.containsRegion, SymTy.allRegions, hnoReg_all]; intro heq; simp [heq] at h
      · simp [SymTy.containsRegion, SymTy.allRegions, hnoReg_all]; exact beq_iff_eq.mp h
    rw [hcol_inner, hbor_ref, hsh_ref, hcon]
    by_cases hc : (r' != .erased && r' != r && (r == ρ₂)) = true
    · simp [hc, List.eraseDups, List.eraseDupsBy, List.eraseDupsBy.loop]
    · simp [hc]
  have hcol_u : ∀ r, SymTy.collectNestedOuterRegions r .unit = [] := fun r => by
    rw [SymTy.collectNestedOuterRegions.eq_def]; rfl
  have houter0 : sig'.outerRegionsOfInner ρ₀ = [] := by
    unfold SymFunSig.outerRegionsOfInner; rw [hin', hout']
    simp [hcol_mut, hcol_u, hdiff₀₂]
  have houter1 : sig'.outerRegionsOfInner ρ₁ = [] := by
    unfold SymFunSig.outerRegionsOfInner; rw [hin', hout']
    simp [hcol_mut, hcol_u, hdiff₀₁, hdiff₁₂]
  have houter2 : sig'.outerRegionsOfInner ρ₂ = [ρ₀, ρ₁] := by
    unfold SymFunSig.outerRegionsOfInner; rw [hin', hout']
    simp [hcol_mut, hcol_u, hne₀, hne₁, hdiff₀₂, hdiff₁₂, beq_false_of_ne hdiff₀₁.symm,
      List.eraseDups, List.eraseDupsBy, List.eraseDupsBy.loop]
  have hni' : sig'.nestedInnerRegions = [ρ₂] := by
    unfold SymFunSig.nestedInnerRegions SymFunSig.isNestedInnerRegion
    rw [hact']
    simp [houter0, houter1, houter2, hne₂]
  have houtl_ch : ∀ ρ, outlivesChildrenFor sig' ρ = [] := fun ρ => by
    unfold outlivesChildrenFor; dsimp only
    rw [houtl', hni', hact']
    by_cases hρ : ρ = ρ₂
    · subst hρ; rw [houter2]
      simp [hdiff₀₂, hdiff₁₂]
    · simp [Ne.symm hρ]
  have hdag' : (inferSigSlots sig').outlivesDagOrder = [ρ₀, ρ₁, ρ₂] := by
    dsimp only [inferSigSlots, outlivesDagOrder]
    rw [show outlivesChildrenFor sig' = fun _ => [] from funext houtl_ch, hact']
    rfl
  have hrem_e : inferRemEdgeSlotTys sig' = [] := by
    dsimp only [inferRemEdgeSlotTys]
    rw [houtl', hact', show outlivesChildrenFor sig' = fun _ => [] from funext houtl_ch]
    simp
  exact ⟨hin', hout', hregs', hact', houtl', hmut', hni', houtl_ch, hdag', hrem_e⟩

omit [InvGS_gen hlc GF] [BasicMemGS T GF] [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF] [LLBCBaseGS GF] in
theorem memSwapMode2_slot_lists (gs : Gen.GenSubst) (ntc : Nat)
    (callerOutlives : List (RegionVar × RegionVar))
    (ρ₀ ρ₁ ρ₂ : RegionVar) (mutk : RefKind) (innerU : SymTy)
    (hreg_nr : 2 ≤ gs.numRegions) (hty_nt : 1 ≤ gs.numTypes)
    (hreg₀ : gs.regSubst 0 = ρ₀) (hreg₁ : gs.regSubst 1 = ρ₁)
    (hty₀ : gs.tySubst 0 = .ref ρ₂ innerU mutk)
    (hne₀ : ρ₀ ≠ .erased) (hne₁ : ρ₁ ≠ .erased) (hne₂ : ρ₂ ≠ .erased)
    (hdiff₀₁ : ρ₀ ≠ ρ₁) (hdiff₀₂ : ρ₀ ≠ ρ₂) (hdiff₁₂ : ρ₁ ≠ ρ₂)
    (hbU : innerU.hasBorrows = false) (hnoRegU : innerU.hasNoRegions = true) :
    let info := mode2SigInfo memSwapPolySig gs ntc callerOutlives
    let s := innerU.eraseSlotTy
    let rem2 := if mutk = .Mut then [s, s] else []
    info.remSlotTysFor ρ₂ = rem2 ∧
    pipeInSlotTysAt info ρ₂ = rem2 ∧ pipeOutSlotTysAt info ρ₂ = rem2 ∧
    mainInSlotTysAt info ρ₂ = rem2 ∧ mainOutSlotTysAt info ρ₂ = rem2 ∧
    mainInSlotTysAt info ρ₀ = [] ∧ mainOutSlotTysAt info ρ₀ = [s] ∧
    mainInSlotTysAt info ρ₁ = [] ∧ mainOutSlotTysAt info ρ₁ = [s] := by
  obtain ⟨hin', hout', _, hact', _, _, hni', houtl_ch, _, _⟩ :=
    memSwapMode2_sig_eq gs ntc callerOutlives ρ₀ ρ₁ ρ₂ mutk innerU hreg_nr hty_nt
      hreg₀ hreg₁ hty₀ hne₀ hne₁ hne₂ hdiff₀₁ hdiff₀₂ hdiff₁₂ hbU hnoRegU
  let sig' := Gen.substGSymFunSig memSwapPolySig gs ntc callerOutlives
  have hnoReg_all := (SymTy.hasNoRegions_iff_allRegions_nil innerU).mp hnoRegU
  have hnest_in2 : sig'.inputs.flatMap (SymTy.nestedMutInnerSlotsAt ρ₂) =
      if mutk = .Mut then [innerU.eraseSlotTy, innerU.eraseSlotTy] else [] := by
    rw [hin', List.flatMap_cons, List.flatMap_cons, List.flatMap_nil, List.append_nil]
    rw [SymTy.nestedMutInnerSlotsAt.eq_def, SymTy.nestedMutInnerSlotsAt.eq_def]
    cases mutk with
    | Shared =>
      have hgb_s : (SymTy.ref ρ₂ innerU .Shared).giveBackSlotTy? [ρ₂] = none := by
        rw [SymTy.giveBackSlotTy?.eq_def]
      simp [hgb_s]
    | Mut =>
      have hbor_ref : (SymTy.ref ρ₂ innerU .Mut).hasBorrows = true := by rw [SymTy.hasBorrows.eq_def]
      have hsh_ref : (SymTy.ref ρ₂ innerU .Mut).nestedMutShapeOk = true := by
        rw [SymTy.nestedMutShapeOk.eq_def]; exact SymTy.hasBorrows_false_imp_nestedMutShapeOk innerU hbU
      have hcon_ref : (SymTy.ref ρ₂ innerU .Mut).containsRegion ρ₂ = true := by
        simp [SymTy.containsRegion, SymTy.allRegions, hnoReg_all]
      have hgb_ref : (SymTy.ref ρ₂ innerU .Mut).giveBackSlotTy? [ρ₂] = some innerU.eraseSlotTy := by
        rw [SymTy.giveBackSlotTy?.eq_def]; dsimp only; simp
      dsimp only
      have hc1 : (ρ₂ != .erased && ρ₀ != .erased && ρ₀ != ρ₂ &&
          (SymTy.ref ρ₂ innerU .Mut).hasBorrows && (SymTy.ref ρ₂ innerU .Mut).nestedMutShapeOk &&
          (SymTy.ref ρ₂ innerU .Mut).containsRegion ρ₂) = true := by
        simp [hne₀, hne₂, hdiff₀₂, hbor_ref, hsh_ref, hcon_ref]
      have hc2 : (ρ₂ != .erased && ρ₁ != .erased && ρ₁ != ρ₂ &&
          (SymTy.ref ρ₂ innerU .Mut).hasBorrows && (SymTy.ref ρ₂ innerU .Mut).nestedMutShapeOk &&
          (SymTy.ref ρ₂ innerU .Mut).containsRegion ρ₂) = true := by
        simp [hne₁, hne₂, hdiff₁₂, hbor_ref, hsh_ref, hcon_ref]
      simp only [hc1, hc2, ↓reduceIte, hgb_ref]
      rfl
  have hnest_out : ∀ r, sig'.output.nestedMutInnerSlotsAt r = [] := fun r => by
    rw [hout', SymTy.nestedMutInnerSlotsAt.eq_def]; rfl
  have hrem2 : (inferSigSlots sig').remSlotTysFor ρ₂ =
      if mutk = .Mut then [innerU.eraseSlotTy, innerU.eraseSlotTy] else [] := by
    unfold InferredSigSlots.remSlotTysFor inferSigSlots inferRemSlotTys lookupSlotTys
    dsimp only
    rw [hni', List.filterMap_cons, List.filterMap_nil, hnest_in2, hnest_out]
    cases mutk <;> simp [subtractSlotTys, eraseAllExact?]
  have hmut_u : ∀ r, sig'.output.mutBorrowSlotTysAt r = [] := fun r => by
    rw [hout']; simp [SymTy.mutBorrowSlotTysAt, SymTy.directMutSlotTysAt, SymTy.projMutSlotTysAt]
  have hback0 : sig'.backOutSlotTysAt ρ₀ = [innerU.eraseSlotTy] := by
    rw [SymFunSig.backOutSlotTysAt, hin']
    simp [SymTy.directMutSlotTysAt, SymTy.projMutSlotTysAt, hdiff₀₁.symm]
  have hback1 : sig'.backOutSlotTysAt ρ₁ = [innerU.eraseSlotTy] := by
    rw [SymFunSig.backOutSlotTysAt, hin']
    simp [SymTy.directMutSlotTysAt, SymTy.projMutSlotTysAt, hdiff₀₁]
  have hback2 : sig'.backOutSlotTysAt ρ₂ = [] := by
    rw [SymFunSig.backOutSlotTysAt, hin']
    simp [SymTy.directMutSlotTysAt, SymTy.projMutSlotTysAt, hdiff₀₂, hdiff₁₂]
  have hd_u : ∀ r₁ r₂, SymTy.dagOuterEdgeSlotTysFor r₁ r₂ sig'.output = [] := fun r₁ r₂ => by
    rw [hout']; simp [SymTy.dagOuterEdgeSlotTysFor]
  have hmain_out_gen : ∀ ρ,
      mainOutSlotTysAt (inferSigSlots sig') ρ =
        sig'.backOutSlotTysAt ρ ++
          (if ρ == ρ₂ then sig'.inputs.flatMap (SymTy.nestedMutInnerSlotsAt ρ₂) else []) := fun ρ => by
    unfold mainOutSlotTysAt outerChildSlotTysAt
    dsimp only
    rw [show (inferSigSlots sig').sig = sig' from rfl, hni', hact',
      show outlivesChildrenFor sig' = fun _ => [] from funext houtl_ch]
    simp only [hd_u, List.contains_nil, List.filter_cons, List.filter_nil, Bool.false_eq_true,
      ↓reduceIte, List.flatMap_nil, List.append_nil]
    have hf0 : ∀ l : List RegionVar, l.flatMap (fun _ => ([] : List SymTy)) = [] := fun l =>
      List.flatMap_eq_nil_iff.mpr fun _ _ => rfl
    rw [hf0, List.append_nil]
    by_cases hρ : ρ = ρ₂
    · subst hρ; simp
    · simp [hρ]
  have hmain_in_gen : ∀ ρ,
      mainInSlotTysAt (inferSigSlots sig') ρ =
        if ρ == ρ₂ then (inferSigSlots sig').remSlotTysFor ρ₂ else [] := fun ρ => by
    unfold mainInSlotTysAt outlInSlotTysAt
    rw [show (inferSigSlots sig').sig = sig' from rfl, hmut_u, hni', hout',
      show outlivesChildrenFor sig' = fun _ => [] from funext houtl_ch]
    have hns_u : SymTy.nestedMutInnerSlotsAt ρ .unit = [] := by
      rw [SymTy.nestedMutInnerSlotsAt.eq_def]; rfl
    rw [hns_u]
    by_cases hρ : ρ = ρ₂
    · subst hρ; simp
    · simp [hρ]
  refine ⟨hrem2, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · unfold pipeInSlotTysAt; dsimp only [mode2SigInfo]
    rw [show (inferSigSlots sig').sig = sig' from rfl, hnest_in2]
    have hl : (List.filter (fun x => sig'.activeRegions.contains x) (sig'.outerRegionsOfInner ρ₂)).flatMap
        (fun ρ' => SymTy.dagOuterEdgeSlotTysFor ρ' ρ₂ sig'.output) = [] := by
      simp [hd_u]
    rw [hl, List.append_nil]
  · unfold pipeOutSlotTysAt; dsimp only [mode2SigInfo]
    rw [show (inferSigSlots sig').sig = sig' from rfl, hnest_out, hrem2, List.nil_append]
  · dsimp only [mode2SigInfo]; rw [hmain_in_gen ρ₂, beq_self_eq_true, hrem2]; simp
  · dsimp only [mode2SigInfo]; rw [hmain_out_gen ρ₂, hback2, beq_self_eq_true, hnest_in2]; simp
  · dsimp only [mode2SigInfo]; rw [hmain_in_gen ρ₀, beq_false_of_ne hdiff₀₂]; simp
  · dsimp only [mode2SigInfo]; rw [hmain_out_gen ρ₀, hback0, beq_false_of_ne hdiff₀₂]; simp
  · dsimp only [mode2SigInfo]; rw [hmain_in_gen ρ₁, beq_false_of_ne hdiff₁₂]; simp
  · dsimp only [mode2SigInfo]; rw [hmain_out_gen ρ₁, hback1, beq_false_of_ne hdiff₁₂]; simp

omit [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF] in
theorem mem_popCallValBinds_ref_mut_nested {ρ : RegionVar} {inner : SymTy}
    (cur : CallBindCursor T GF Eff pc) (hne : ρ ≠ .erased) (hbor : inner.hasBorrows = true)
    {b : MutPlaceBind T GF Eff pc} {cur₁ : CallBindCursor T GF Eff pc}
    (hpop : popCallMutBind false cur ρ = (some b, cur₁)) :
    popCallValBinds false (.ref ρ inner .Mut) cur = popCallValBinds true inner cur₁ := by
  have hne_er : (ρ == .erased) = false := beq_false_of_ne hne
  have h_mut : (SymTy.ref ρ inner .Mut).hasBorrows = true := by rw [SymTy.hasBorrows.eq_def]
  rw [popCallValBinds.eq_def]
  simp [h_mut, hne_er, hpop, hbor]

omit [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF] in
theorem mem_popCallValBindsVal_ref_mut_nested {krate : Crate} {fd : FunDecl}
    (ctx : PolyTyCtx Eff krate fd) (opaqueSpec : OpaqueBorrowAdtSpec T GF Eff pc)
    (γt : LLBCThreadId) {ρ : RegionVar} {inner : SymTy}
    (a_l1 : ctx.carrier (.ref ρ inner .Mut))
    (cur : CallBindCursor T GF Eff pc) (hne : ρ ≠ .erased) (hbor : inner.hasBorrows = true)
    {b : MutPlaceBind T GF Eff pc} {cur₁ : CallBindCursor T GF Eff pc}
    (hpop : popCallMutBind false cur ρ = (some b, cur₁)) :
    popCallValBindsVal ctx opaqueSpec γt false (.ref ρ inner .Mut) a_l1 cur =
      popCallValBindsVal ctx opaqueSpec γt true inner (cast (ctx.carrier_ref ρ inner .Mut) a_l1) cur₁ := by
  have hne_er : (ρ == .erased) = false := beq_false_of_ne hne
  have h_mut : (SymTy.ref ρ inner .Mut).hasBorrows = true := by rw [SymTy.hasBorrows.eq_def]
  rw [popCallValBindsVal.eq_def]
  simp [h_mut, hne_er, hpop, hbor]

omit [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF] in
theorem mem_ownCallValCore_ref_mut_nested {krate : Crate} {fd : FunDecl}
    (env : HiTypeEnv T GF Eff pc) (ctx : PolyTyCtx Eff krate fd) (bridge : HiCarrierBridge env ctx)
    (opaqueSpec : OpaqueBorrowAdtSpec T GF Eff pc)
    (γt : LLBCThreadId) (ρ : RegionVar) (inner : SymTy)
    (a_l1 : ctx.carrier (.ref ρ inner .Mut)) (mv : MrValue) (ty_mr : _root_.MiniRust.Ty)
    (cur : CallBindCursor T GF Eff pc) (cur₁ : CallBindCursor T GF Eff pc)
    (b : MutPlaceBind T GF Eff pc) (hne : ρ ≠ .erased) (hbor : inner.hasBorrows = true)
    (hpop : popCallMutBind false cur ρ = (some b, cur₁)) :
    ownCallValCore env ctx bridge opaqueSpec γt 32 false false (.ref ρ inner .Mut) a_l1 mv ty_mr cur ⊢@{IProp GF}
      ∃ (pt : PointeeInfo) (mv_in : MrValue),
        ⌜mv = .Ptr b.place.ptr ∧ ty_mr = .Ptr (.Ref .Mutable pt) ∧
          b.ty_mr.layout? T = some pt.layout ∧ b.place.aligned = true ∧
          b.innerTy = inner ∧ b.innerTy.hasBorrows = true ∧
          env.resolve? b.innerTy = none ∧
          b.H_in.semInterp.resolvedTy.ty.layout? T = some pt.layout⌝ ∗
        (b.loan ↦addr b.place) ∗
        live_place_pts T pc.env b.place (.own 1) mv_in b.ty_mr ∗
        PlaceInboundsForTy T b.ty_mr b.place ∗
        ownCallValCore env ctx bridge opaqueSpec γt 32 true false inner
          (cast (ctx.carrier_ref ρ inner .Mut) a_l1) mv_in b.ty_mr cur₁ := by
  have hne_er : (ρ == .erased) = false := beq_false_of_ne hne
  have h_mut : (SymTy.ref ρ inner .Mut).hasBorrows = true := by rw [SymTy.hasBorrows.eq_def]
  rw [ownCallValCore.eq_def]
  simp only [h_mut, Bool.not_true, Bool.false_and, Bool.false_eq_true, ↓reduceIte, hne_er, hpop, hbor]
  exact .rfl

omit [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF] in
private theorem mem_popCallValBinds_ref_shr_borrowFree (underMut : Bool) {ρ : RegionVar} {inner : SymTy}
    (cur : CallBindCursor T GF Eff pc) (hnb : inner.hasBorrows = false) :
    popCallValBinds underMut (.ref ρ inner .Shared) cur =
      let (ob, cur₁) := popCallShrBind cur ρ
      (ob.isSome, cur₁) := by
  have h_shr : (SymTy.ref ρ inner .Shared).hasBorrows = true := by rw [SymTy.hasBorrows.eq_def]
  rw [popCallValBinds.eq_def]
  simp [h_shr, hnb]

omit [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF] in
private theorem mem_popCallValBindsVal_ref_shr_borrowFree {krate : Crate} {fd : FunDecl}
    (ctx : PolyTyCtx Eff krate fd) (opaqueSpec : OpaqueBorrowAdtSpec T GF Eff pc)
    (γt : LLBCThreadId) (underMut : Bool) {ρ : RegionVar} {inner : SymTy}
    (a_l1 : ctx.carrier (.ref ρ inner .Shared))
    (cur : CallBindCursor T GF Eff pc) (hnb : inner.hasBorrows = false) :
    popCallValBindsVal ctx opaqueSpec γt underMut (.ref ρ inner .Shared) a_l1 cur =
      let (ob, cur₁) := popCallShrBind cur ρ
      (ob.isSome, cur₁) := by
  have h_shr : (SymTy.ref ρ inner .Shared).hasBorrows = true := by rw [SymTy.hasBorrows.eq_def]
  rw [popCallValBindsVal.eq_def]
  simp [h_shr, hnb]

omit [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF] in
private theorem mem_ownCallValCore_ref_shr_none_false {krate : Crate} {fd : FunDecl}
    (env : HiTypeEnv T GF Eff pc) (ctx : PolyTyCtx Eff krate fd) (bridge : HiCarrierBridge env ctx)
    (opaqueSpec : OpaqueBorrowAdtSpec T GF Eff pc)
    (γt : LLBCThreadId) (underMut : Bool) (ρ : RegionVar) (inner : SymTy)
    (a_l1 : ctx.carrier (.ref ρ inner .Shared)) (mv : MrValue) (ty_mr : _root_.MiniRust.Ty)
    (cur cur₁ : CallBindCursor T GF Eff pc)
    (hnb : inner.hasBorrows = false) (hpop : popCallShrBind cur ρ = (none, cur₁)) :
    ownCallValCore env ctx bridge opaqueSpec γt 32 underMut false (.ref ρ inner .Shared) a_l1 mv ty_mr cur ⊢@{IProp GF}
      ⌜False⌝ := by
  have h_shr : (SymTy.ref ρ inner .Shared).hasBorrows = true := by rw [SymTy.hasBorrows.eq_def]
  rw [ownCallValCore.eq_def]
  simp [h_shr, hnb, hpop]

omit [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF] in
private theorem mem_ownCallValCore_ref_shr_elim {krate : Crate} {fd : FunDecl}
    (env : HiTypeEnv T GF Eff pc) (ctx : PolyTyCtx Eff krate fd) (bridge : HiCarrierBridge env ctx)
    (opaqueSpec : OpaqueBorrowAdtSpec T GF Eff pc)
    (γt : LLBCThreadId) (underMut : Bool) (ρ : RegionVar) (inner : SymTy)
    (a_l1 : ctx.carrier (.ref ρ inner .Shared)) (mv : MrValue) (ty_mr : _root_.MiniRust.Ty)
    (cur cur₁ : CallBindCursor T GF Eff pc) (b : ShrPlaceBind T GF Eff pc)
    (hnb : inner.hasBorrows = false) (hpop : popCallShrBind cur ρ = (some b, cur₁))
    {H_in : HiTyRel T GF Eff pc} (hres : env.resolve? inner = some H_in) :
    ownCallValCore env ctx bridge opaqueSpec γt 32 underMut false (.ref ρ inner .Shared) a_l1 mv ty_mr cur ⊢@{IProp GF}
      ∃ hH : b.H_in = H_in,
        ⌜mv = .Ptr b.place.ptr ∧
          ty_mr = .Ptr (.Ref .Immutable H_in.semInterp.resolvedTy.pointee) ∧
          b.place.aligned = true ∧
          b.innerTy.eraseSlotTy = inner.eraseSlotTy ∧
          b.innerTy.hasBorrows = false ∧
          bridge.rel inner H_in hres (cast (ctx.carrier_ref ρ inner .Shared) a_l1) (hH ▸ b.a_hi)⌝ ∗
        (b.loan ↦addr b.place) ∗
        b.H_in.shrHiPlace γt b.q b.place b.a_hi b.w b.u ∗
        PlaceInboundsFor b.H_in b.place := by
  have h_shr : (SymTy.ref ρ inner .Shared).hasBorrows = true := by rw [SymTy.hasBorrows.eq_def]
  rw [ownCallValCore.eq_def]
  simp only [h_shr, hpop, hnb, Bool.not_true, Bool.not_false, Bool.false_and, Bool.false_eq_true, ↓reduceIte]
  split
  · rename_i hnone; rw [hres] at hnone; cases hnone
  · rename_i H' h'; rw [hres] at h'; cases h'; exact .rfl

omit [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF] in
theorem mem_ownCallValCore_ref_mut_underMut_elim {krate : Crate} {fd : FunDecl}
    (env : HiTypeEnv T GF Eff pc) (ctx : PolyTyCtx Eff krate fd) (bridge : HiCarrierBridge env ctx)
    (opaqueSpec : OpaqueBorrowAdtSpec T GF Eff pc)
    (γt : LLBCThreadId) (ρ : RegionVar) (inner : SymTy)
    (a_l1 : ctx.carrier (.ref ρ inner .Mut)) (mv : MrValue) (ty_mr : _root_.MiniRust.Ty)
    (cur cur₁ : CallBindCursor T GF Eff pc) (b : MutPlaceBind T GF Eff pc)
    (hne : ρ ≠ .erased) (hnb : inner.hasBorrows = false)
    (hpop : popCallMutBind true cur ρ = (some b, cur₁))
    {H_in : HiTyRel T GF Eff pc} (hres : env.resolve? inner = some H_in) :
    ownCallValCore env ctx bridge opaqueSpec γt 32 true false (.ref ρ inner .Mut) a_l1 mv ty_mr cur ⊢@{IProp GF}
      ∃ (v_in : LLBCVal) (a_hi : H_in.HiTy),
        ⌜mv = .Ptr b.place.ptr ∧
          ty_mr = .Ptr (.Ref .Mutable H_in.semInterp.resolvedTy.pointee) ∧
          b.place.aligned = true ∧
          b.innerTy.eraseSlotTy = inner.eraseSlotTy ∧
          b.innerTy.hasBorrows = false ∧
          b.H_in = H_in ∧
          bridge.rel inner H_in hres (cast (ctx.carrier_ref ρ inner .Mut) a_l1) a_hi⌝ ∗
        (b.loan ↦addr b.place) ∗
        H_in.ownHiPlace γt b.place a_hi v_in ∗
        PlaceInboundsFor H_in b.place := by
  have hne_er : (ρ == .erased) = false := beq_false_of_ne hne
  have h_mut : (SymTy.ref ρ inner .Mut).hasBorrows = true := by rw [SymTy.hasBorrows.eq_def]
  rw [ownCallValCore.eq_def]
  simp only [h_mut, hne_er, hpop, hnb, Bool.not_true, Bool.not_false, Bool.false_and, Bool.false_eq_true, ↓reduceIte]
  split
  · rename_i hnone; rw [hres] at hnone; cases hnone
  · rename_i H' h'; rw [hres] at h'; cases h'; exact .rfl

omit [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF] in
theorem mem_ownCallValCore_ref_mut_underMut_none_false {krate : Crate} {fd : FunDecl}
    (env : HiTypeEnv T GF Eff pc) (ctx : PolyTyCtx Eff krate fd) (bridge : HiCarrierBridge env ctx)
    (opaqueSpec : OpaqueBorrowAdtSpec T GF Eff pc)
    (γt : LLBCThreadId) (ρ : RegionVar) (inner : SymTy)
    (a_l1 : ctx.carrier (.ref ρ inner .Mut)) (mv : MrValue) (ty_mr : _root_.MiniRust.Ty)
    (cur cur₁ : CallBindCursor T GF Eff pc)
    (hne : ρ ≠ .erased) (hpop : popCallMutBind true cur ρ = (none, cur₁)) :
    ownCallValCore env ctx bridge opaqueSpec γt 32 true false (.ref ρ inner .Mut) a_l1 mv ty_mr cur ⊢@{IProp GF}
      ⌜False⌝ := by
  have hne_er : (ρ == .erased) = false := beq_false_of_ne hne
  have h_mut : (SymTy.ref ρ inner .Mut).hasBorrows = true := by rw [SymTy.hasBorrows.eq_def]
  rw [ownCallValCore.eq_def]
  simp [h_mut, hne_er, hpop]

omit [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF] in
theorem mem_ownCallValCore_ref_mut_nested_none_false {krate : Crate} {fd : FunDecl}
    (env : HiTypeEnv T GF Eff pc) (ctx : PolyTyCtx Eff krate fd) (bridge : HiCarrierBridge env ctx)
    (opaqueSpec : OpaqueBorrowAdtSpec T GF Eff pc)
    (γt : LLBCThreadId) (ρ : RegionVar) (inner : SymTy)
    (a_l1 : ctx.carrier (.ref ρ inner .Mut)) (mv : MrValue) (ty_mr : _root_.MiniRust.Ty)
    (cur cur₁ : CallBindCursor T GF Eff pc)
    (hne : ρ ≠ .erased) (hpop : popCallMutBind false cur ρ = (none, cur₁)) :
    ownCallValCore env ctx bridge opaqueSpec γt 32 false false (.ref ρ inner .Mut) a_l1 mv ty_mr cur ⊢@{IProp GF}
      ⌜False⌝ := by
  have hne_er : (ρ == .erased) = false := beq_false_of_ne hne
  have h_mut : (SymTy.ref ρ inner .Mut).hasBorrows = true := by rw [SymTy.hasBorrows.eq_def]
  rw [ownCallValCore.eq_def]
  simp [h_mut, hne_er, hpop]

private theorem checkAbiCompatibility_ref_mut_congr
    (pt0 pt_tgt : PointeeInfo)
    (hmk0 : (PtrType.Ref .Mutable pt0).metaKind = .None)
    (hmkt : (PtrType.Ref .Mutable pt_tgt).metaKind = .None) :
    ∀ cty : _root_.MiniRust.Ty,
      checkAbiCompatibility (.Ptr (.Ref .Mutable pt0)) cty = .ret true →
      checkAbiCompatibility (.Ptr (.Ref .Mutable pt_tgt)) cty = .ret true
  | .Ptr _, habi => by
    simp only [checkAbiCompatibility] at habi ⊢
    rwa [hmkt, ← hmk0]
  | .PatternedPrim pty pat, habi => by
    have hcb : ∀ pt, checkAbiCompatibility (.Ptr (.Ref .Mutable pt)) (.PatternedPrim pty pat) =
        checkAbiCompatibility (.Ptr (.Ref .Mutable pt)) pty := fun pt => by
      rw [checkAbiCompatibility.eq_def]
    rw [hcb pt_tgt]; rw [hcb pt0] at habi
    exact checkAbiCompatibility_ref_mut_congr pt0 pt_tgt hmk0 hmkt pty habi
  | .Int _, habi | .Bool, habi | .Tuple _ _ _, habi | .Array _ _, habi | .Slice _, habi
  | .Union _ _ _ _, habi | .Enum _ _ _ _ _, habi | .TraitObject _, habi => by
    rw [checkAbiCompatibility.eq_def] at habi; cases habi
termination_by cty => sizeOf cty

omit [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF] [LLBCBaseGS GF] in
private theorem live_frame_arg_pts_ref_cast_pt
    (fr : StackFrame (BasicMem T)) (a : LocalName) (ap : ThinPointer (BasicProvenance Unit))
    (ptr : MrPtr) (pt0 pt_tgt : PointeeInfo)
    (hlay0 : pt0.layout = .Sized (Target.ptrSize T) (Target.ptrAlign T))
    (hlay_tgt : pt_tgt.layout = .Sized (Target.ptrSize T) (Target.ptrAlign T))
    (hinh_tgt : pt_tgt.inhabited = true) :
    live_frame_arg_pts T pc.env fr (a, ap, (.Ptr ptr, .Ptr (.Ref .Mutable pt0))) ⊢@{IProp GF}
      live_frame_arg_pts T pc.env fr (a, ap, (.Ptr ptr, .Ptr (.Ref .Mutable pt_tgt))) := by
  have hmk0 : (PtrType.Ref .Mutable pt0).metaKind = .None := by simp [PtrType.metaKind, hlay0, LayoutStrategy.metaKind]
  have hmkt : (PtrType.Ref .Mutable pt_tgt).metaKind = .None := by simp [PtrType.metaKind, hlay_tgt, LayoutStrategy.metaKind]
  have hlay_eq0 : (Ty.Ptr (.Ref .Mutable pt0)).layout? T = some (.Sized (Target.ptrSize T) (Target.ptrAlign T)) := by
    simp [Ty.layout?, hmk0]
  have hlay_eqt : (Ty.Ptr (.Ref .Mutable pt_tgt)).layout? T = some (.Sized (Target.ptrSize T) (Target.ptrAlign T)) := by
    simp [Ty.layout?, hmkt]
  have hlay_raw0 : (Ty.Ptr (.Ref .Mutable pt0)).layout T = .ret (.Sized (Target.ptrSize T) (Target.ptrAlign T)) :=
    Ty.layout_eq_ret_of_layout? T _ _ hlay_eq0
  have hlay_rawt : (Ty.Ptr (.Ref .Mutable pt_tgt)).layout T = .ret (.Sized (Target.ptrSize T) (Target.ptrAlign T)) :=
    Ty.layout_eq_ret_of_layout? T _ _ hlay_eqt
  have hdec_eq : ∀ {Prov : Type} [BEq Prov] (bs : SpecList (AbstractByte Prov)),
      (Ty.Ptr (.Ref .Mutable pt0)).decode T bs = (Ty.Ptr (.Ref .Mutable pt_tgt)).decode T bs := by
    have h_dec : ∀ (pt : PointeeInfo) (hw : (PtrType.Ref .Mutable pt).asWidePair T = .ret none)
        {Prov : Type} [BEq Prov] (bs : SpecList (AbstractByte Prov)),
        OptionT.run ((Ty.Ptr (.Ref .Mutable pt)).decode T bs) =
          OptionT.run (OptionT.bind (decodePtr T bs) (fun ptr => pure (.Ptr (ptr.widen none)))) := by
      intro pt hw Prov _ bs
      rw [Ty.decode.eq_def]
      change OptionT.run ((liftM ((PtrType.Ref .Mutable pt).asWidePair T) : OptionM PanicSig (Option _root_.MiniRust.Ty)) >>= _) = _
      have hl : OptionT.run (liftM ((PtrType.Ref .Mutable pt).asWidePair T) : OptionM PanicSig (Option _root_.MiniRust.Ty)) = .ret (some none) := by
        simp only [OptionT.run, liftM, monadLift, MonadLift.monadLift, OptionT.lift, OptionT.mk,
          Bind.bind, Specr.ITree.bind, hw]
        rfl
      rw [OptionT.run_bind, hl]
      dsimp only [Option.elimM]; rfl
    intro Prov _ bs
    have hw0 : (PtrType.Ref .Mutable pt0).asWidePair T = .ret none := by simp [PtrType.asWidePair, hmk0]; rfl
    have hwt : (PtrType.Ref .Mutable pt_tgt).asWidePair T = .ret none := by simp [PtrType.asWidePair, hmkt]; rfl
    exact OptionT.ext ((h_dec pt0 hw0 bs).trans (h_dec pt_tgt hwt bs).symm)
  unfold live_frame_arg_pts
  iintro ⟨%id, %sz, %al, %cty, %⟨h1, h2, habi, h4, h5, h6, h7, h8⟩, Htok, Hpts⟩
  have habi' := checkAbiCompatibility_ref_mut_congr pt0 pt_tgt hmk0 hmkt cty habi
  iexists id, sz, al, cty
  isplitr; · ipureintro; exact ⟨h1, h2, habi', h4, h5, h6, h7, h8⟩
  isplitl [Htok]; · iexact Htok
  unfold live_place_pts live_place_pts_raw
  icases Hpts with ⟨%bs, %hdec, ⟨%id', %k', %ba', %asz', %aal', %off', %sz', %al', %hp, #Hi, Hsl⟩, Hvv⟩
  iexists bs
  isplitr; · ipureintro; rw [← hdec_eq bs]; exact hdec
  isplitl [Hsl]
  · iexists id', k', ba', asz', aal', off', sz', al'
    isplitr
    · ipureintro
      refine ⟨hp.1, hp.2.1, hp.2.2.1, ?_, ?_, hp.2.2.2.2.2.1, hp.2.2.2.2.2.2⟩
      · have he := hp.2.2.2.1; rw [hlay_eq0] at he; cases he; exact hlay_eqt
      · have he := hp.2.2.2.1; rw [hlay_eq0] at he; cases he; exact hlay_rawt
    · iframe Hi Hsl
  · iunfold val_valid at Hvv
    iunfold ptr_valid at Hvv
    iunfold PtrType.safePointee at Hvv
    unfold val_valid ptr_valid PtrType.safePointee
    irevert Hvv; rw [hmk0]; iintro Hvv; rw [hmkt]
    icases Hvv with ⟨%h1v, %h2v, %szv, %alv, %⟨hszv, halv, h3v, h4v, h5v, _⟩⟩
    simp only [GlobalEnv.computeSize, GlobalEnv.computeAlign, hlay0] at hszv halv
    isplitr; · ipureintro; exact h1v
    isplitr; · ipureintro; exact h2v
    iexists szv, alv
    ipureintro
    simp only [GlobalEnv.computeSize, GlobalEnv.computeAlign, hlay_tgt]
    exact ⟨hszv, halv, h3v, h4v, h5v, hinh_tgt⟩

omit [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF] [LLBCBaseGS GF] in
private theorem live_frame_args_pts_2_cast_ref
    (fr : StackFrame (BasicMem T)) (a0 a1 : LocalName) (ap0 ap1 : ThinPointer (BasicProvenance Unit))
    (ptr0 ptr1 : MrPtr) (pt0 pt1 pt_tgt : PointeeInfo)
    (hlay0 : pt0.layout = .Sized (Target.ptrSize T) (Target.ptrAlign T))
    (hlay1 : pt1.layout = .Sized (Target.ptrSize T) (Target.ptrAlign T))
    (hlay_tgt : pt_tgt.layout = .Sized (Target.ptrSize T) (Target.ptrAlign T))
    (hinh_tgt : pt_tgt.inhabited = true) :
    live_frame_args_pts T pc.env fr [a0, a1] [ap0, ap1]
        [(.Ptr ptr0, .Ptr (.Ref .Mutable pt0)), (.Ptr ptr1, .Ptr (.Ref .Mutable pt1))] ⊢@{IProp GF}
      live_frame_args_pts T pc.env fr [a0, a1] [ap0, ap1]
        [(.Ptr ptr0, .Ptr (.Ref .Mutable pt_tgt)), (.Ptr ptr1, .Ptr (.Ref .Mutable pt_tgt))] := by
  unfold live_frame_args_pts
  simp only [List.zip_cons_cons, List.zip_nil_left, listSep]
  iintro ⟨H0, H1, Hnil⟩
  isplitl [H0]
  · iapply (live_frame_arg_pts_ref_cast_pt fr a0 ap0 ptr0 pt0 pt_tgt hlay0 hlay_tgt hinh_tgt)
    iexact H0
  isplitl [H1]
  · iapply (live_frame_arg_pts_ref_cast_pt fr a1 ap1 ptr1 pt1 pt_tgt hlay1 hlay_tgt hinh_tgt)
    iexact H1
  iexact Hnil

private theorem mem_list_map_attach_eq {α β : Type} (l : List α) (f : α → β) :
    (l.attach.map fun x => f x.1) = l.map f := by
  induction l <;> simp_all

mutual
  private theorem mem_eraseSlotRegions_idem : ∀ tr : SymTraitRef, tr.eraseSlotRegions.eraseSlotRegions = tr.eraseSlotRegions
    | .clause _ | .selfId => by simp [SymTraitRef.eraseSlotRegions]
    | .parentClause b _ | .itemClause b _ _ => by simp [SymTraitRef.eraseSlotRegions, mem_eraseSlotRegions_idem b]
    | .traitImpl id rs ts cs trs => by
      simp only [SymTraitRef.eraseSlotRegions]
      rw [mem_list_map_attach_eq ts SymTy.eraseSlotTy, mem_list_map_attach_eq trs SymTraitRef.eraseSlotRegions,
          mem_list_map_attach_eq, mem_list_map_attach_eq, List.map_map, List.map_map, List.map_map]
      congr 1
      · exact List.map_congr_left fun t ht => have := @SymTraitRef.mem_traitImpl_types_sizeOf_lt id rs ts cs trs t ht; mem_eraseSlotTy_idem t
      · exact List.map_congr_left fun r hr => have := @SymTraitRef.mem_traitImpl_traitRefs_sizeOf_lt id rs ts cs trs r hr; mem_eraseSlotRegions_idem r
    | .builtinOrAuto tid assocTys => by
      simp only [SymTraitRef.eraseSlotRegions]
      rw [mem_list_map_attach_eq assocTys (fun p => (p.1, p.2.eraseSlotTy)),
          mem_list_map_attach_eq (assocTys.map (fun p => (p.1, p.2.eraseSlotTy))) (fun p => (p.1, p.2.eraseSlotTy)),
          List.map_map]
      congr 1
      exact List.map_congr_left fun ⟨a, t⟩ ht =>
        have h1 := SymTraitRef.mem_builtinOrAuto_assocTys_sizeOf_lt (tid := tid) ht
        have : sizeOf t < 1 + tid + sizeOf assocTys := by simp only [SymTraitRef.builtinOrAuto.sizeOf_spec] at h1; exact h1
        Prod.ext rfl (mem_eraseSlotTy_idem t)
  termination_by tr => sizeOf tr

  private theorem mem_eraseSlotTy_idem : ∀ t : SymTy, t.eraseSlotTy.eraseSlotTy = t.eraseSlotTy
    | .scalar _ | .typeVar _ | .fnDef _ _ | .never => by simp [SymTy.eraseSlotTy]
    | .tuple elems => by
      simp only [SymTy.eraseSlotTy]
      rw [mem_list_map_attach_eq elems SymTy.eraseSlotTy, mem_list_map_attach_eq, List.map_map]
      congr 1
      exact List.map_congr_left fun e he => have := SymTy.mem_tuple_sizeOf_lt he; mem_eraseSlotTy_idem e
    | .array e _ | .slice e | .box e | .pattern e _ | .rawPtr e _ => by
      rw [SymTy.eraseSlotTy.eq_def, SymTy.eraseSlotTy.eq_def]; simp [mem_eraseSlotTy_idem e]
    | .ref _ e _ => by
      have h1 : ∀ r' e' k', (SymTy.ref r' e' k').eraseSlotTy = e'.eraseSlotTy := fun _ _ _ => by
        rw [SymTy.eraseSlotTy.eq_def]
      rw [h1]; exact mem_eraseSlotTy_idem e
    | .fnPtr inputs output => by
      simp only [SymTy.eraseSlotTy]
      rw [mem_list_map_attach_eq inputs SymTy.eraseSlotTy, mem_list_map_attach_eq, List.map_map]
      exact congr (congrArg SymTy.fnPtr (List.map_congr_left fun e he =>
        have := @SymTy.mem_fnPtr_inputs_sizeOf_lt inputs output e he; mem_eraseSlotTy_idem e))
        (mem_eraseSlotTy_idem output)
    | .adt id rs ts cs trs => by
      simp only [SymTy.eraseSlotTy]
      rw [mem_list_map_attach_eq ts SymTy.eraseSlotTy, mem_list_map_attach_eq trs SymTraitRef.eraseSlotRegions,
          mem_list_map_attach_eq, mem_list_map_attach_eq, List.map_map, List.map_map, List.map_map]
      congr 1
      · exact List.map_congr_left fun e he => have := @SymTy.mem_adt_types_sizeOf_lt id rs ts cs trs e he; mem_eraseSlotTy_idem e
      · exact List.map_congr_left fun r hr => have := @SymTy.mem_adt_traitRefs_sizeOf_lt id rs ts cs trs r hr; mem_eraseSlotRegions_idem r
    | .traitType tr _ => by simp [SymTy.eraseSlotTy, mem_eraseSlotRegions_idem tr]
  termination_by t => sizeOf t
end

omit [InvGS_gen hlc GF] [BasicMemGS T GF] [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF] [LLBCBaseGS GF] in
theorem evalHiCarrier_eraseSlotTy_eq (krate : Crate) (fd : FunDecl)
    (tyCarriers : Fin fd.generics.numTypes → Type) (constVals : Fin fd.generics.numConsts → Int)
    (layouts : Fin fd.generics.numTypes → RustLayout)
    (dicts : TraitDictTuple Eff krate fd tyCarriers constVals layouts) (adtMap : AdtCarrierMap)
    (t : SymTy) :
    evalHiCarrier krate fd tyCarriers constVals dicts t.eraseSlotTy adtMap 64 =
      evalHiCarrier krate fd tyCarriers constVals dicts t adtMap 64 := by
  let l1 : CrateL1Env Eff krate fd adtMap 64 := {}
  let ctx0 : PolyTyCtx Eff krate fd :=
    { tyCarriers := tyCarriers, constVals := constVals, layouts := layouts, dicts := dicts,
      adtMap := adtMap, aliasFuel := 64,
      adtCodec := l1.adtCodecOf tyCarriers constVals layouts dicts,
      copyOracle := l1.copyOracleOf tyCarriers constVals layouts dicts }
  exact ctx0.carrier_eq_of_eraseSlotTy_eq (mem_eraseSlotTy_idem t)

omit [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF] in
theorem mem_mode2_itree_eq {krate : Crate} {fd_poly fd_inst : FunDecl}
    {adtMap : AdtCarrierMap} {aliasFuel : Nat} {l1Env : CrateL1Env Eff krate fd_inst adtMap aliasFuel}
    (hvalid : ValidHiInst T GF Eff pc krate fd_inst adtMap aliasFuel l1Env) (hadt : hvalid.ctx.adtMap = adtMap)
    (sig_poly : SymFunSig) (gs : Gen.GenSubst) (callerOutlives : List (RegionVar × RegionVar)) :
    let info := mode2SigInfo sig_poly gs fd_poly.generics.numTraitClauses callerOutlives
    _root_.ITree.ITree (termE ⊕ₑ Eff)
      (if info.sig.hasNonStaticMutSignature then
        evalHiCarrier krate fd_inst hvalid.ctx.tyCarriers hvalid.ctx.constVals hvalid.ctx.dicts info.sig.output adtMap 64 ×
        BackClosureTuple Eff krate fd_inst hvalid.ctx.tyCarriers hvalid.ctx.constVals hvalid.ctx.dicts info adtMap
      else evalHiCarrier krate fd_inst hvalid.ctx.tyCarriers hvalid.ctx.constVals hvalid.ctx.dicts info.sig.output adtMap 64) =
    _root_.ITree.ITree (termE ⊕ₑ Eff)
      (if info.sig.hasNonStaticMutSignature then
        hvalid.ctx.carrier info.sig.output ×
        BackClosureTuple Eff krate fd_inst hvalid.ctx.tyCarriers hvalid.ctx.constVals hvalid.ctx.dicts info hvalid.ctx.adtMap
      else hvalid.ctx.carrier info.sig.output) := by
  intro info
  have hc := congrFun (mem_carrier_adtMap_eq hvalid hadt) info.sig.output
  unfold PolyTyCtx.carrier at hc ⊢
  rw [hadt]

omit [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF] in
theorem mem_mode2_param_eq {krate : Crate} {fd_poly fd_inst : FunDecl}
    {adtMap : AdtCarrierMap} {aliasFuel : Nat} {l1Env : CrateL1Env Eff krate fd_inst adtMap aliasFuel}
    (hvalid : ValidHiInst T GF Eff pc krate fd_inst adtMap aliasFuel l1Env) (hadt : hvalid.ctx.adtMap = adtMap)
    (sig_poly : SymFunSig) (gs : Gen.GenSubst) (callerOutlives : List (RegionVar × RegionVar)) :
    let info := mode2SigInfo sig_poly gs fd_poly.generics.numTraitClauses callerOutlives
    rightProdType (info.sig.inputs.map hvalid.ctx.carrier) =
      rightProdType (info.sig.inputs.map
        (evalHiCarrier krate fd_inst hvalid.ctx.tyCarriers hvalid.ctx.constVals hvalid.ctx.dicts · adtMap 64)) :=
  (congrArg (fun f => rightProdType ((mode2SigInfo sig_poly gs fd_poly.generics.numTraitClauses callerOutlives).sig.inputs.map f))
    (mem_carrier_adtMap_eq hvalid hadt)).symm

omit [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF] in
private theorem mem_shrHiPlace_congr_H {H₁ H₂ : HiTyRel T GF Eff pc} (h : H₁ = H₂)
    (γt : LLBCThreadId) (q : Qp) (p : MrPlace) (a : H₁.HiTy) (w : H₁.ShrWit) (u : LLBCVal) :
    H₁.shrHiPlace γt q p a w u ⊢@{IProp GF} H₂.shrHiPlace γt q p (h ▸ a) (h ▸ w) u := by
  subst h; iintro H; iexact H

omit [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF] in
private theorem mem_shrHiPlace_congr_H_symm {H₁ H₂ : HiTyRel T GF Eff pc} (h : H₁ = H₂)
    (γt : LLBCThreadId) (q : Qp) (p : MrPlace) (a : H₁.HiTy) (w : H₁.ShrWit) (u : LLBCVal) :
    H₂.shrHiPlace γt q p (h ▸ a) (h ▸ w) u ⊢@{IProp GF} H₁.shrHiPlace γt q p a w u := by
  subst h; iintro H; iexact H

/-- Shared outer execution engine for Mode-2 `core::mem::swap<T>` (`T = &'2 U` and `T = &'2 mut U`):
    packs `b_x.place` / `b_y.place` into `safeRefHiTyRel`, runs `memSwapLFnSpec` via `Hcore`,
    unpacks the swapped pointers, and returns the exact `dqOf` shares of `ptr_inbounds_alive`. -/
theorem memSwapMode2_run_outer_core
    (MSpecs : LLBCThreadId → MagicSpecs GF Eff) (TermPost : TerminationInfo → IProp GF)
    (func : Function) (hargs_fn : ∃ a0 a1, func.args = [a0, a1])
    (mrMutk : Mutability) (pi_U : PointeeInfo)
    {sz_U : Size} {al_U : Align} (hlay_U : pi_U.layout = .Sized sz_U al_U)
    (hpwf_U : pi_U.checkWf T pc.env.prog = .ok ())
    (b_x b_y : MutPlaceBind T GF Eff pc) (ptr_x ptr_y : MrPtr)
    (pt0 pt1 : PointeeInfo)
    (hlay0 : pt0.layout = .Sized (Target.ptrSize T) (Target.ptrAlign T))
    (hlay1 : pt1.layout = .Sized (Target.ptrSize T) (Target.ptrAlign T))
    (hal_x : b_x.place.aligned = true) (hal_y : b_y.place.aligned = true)
    (dq_x dq_y : DFrac)
    (γt : LLBCThreadId) (F : CoPset) (tid : ThreadId)
    (callers : SpecList (StackFrame (BasicMem T))) (caller_fr : StackFrame (BasicMem T))
    (nb : BbName) (ub : Option BbName) (caller_ret_ptr : ThinPointer (BasicProvenance Unit))
    (st : ThreadState) (up : SpecList (ThinPointer (BasicProvenance Unit)))
    (callee_fr : StackFrame (BasicMem T)) (ret_ptr : ThinPointer (BasicProvenance Unit))
    (arg_ptrs : SpecList (ThinPointer (BasicProvenance Unit))) (callee_ret_ty : _root_.MiniRust.Ty)
    (hp :
      st = .Enabled ∧
        func.locals.get func.ret = some callee_ret_ty ∧
        callee_fr.func = func ∧
        callee_fr.stack_pop_action = .BackToCaller (some nb) ub caller_ret_ptr ∧
        callee_fr.next_block = func.start ∧
        callee_fr.next_stmt = 0 ∧
        callee_fr.extra = () ∧
        List.Perm callee_fr.locals.entries ((func.ret, ret_ptr) :: func.args.zip arg_ptrs) ∧
        func.args.length = [(Value.Ptr b_x.place.ptr, Ty.Ptr (.Ref .Mutable pt0)), (Value.Ptr b_y.place.ptr, Ty.Ptr (.Ref .Mutable pt1))].length ∧
        arg_ptrs.length = [(Value.Ptr b_x.place.ptr, Ty.Ptr (.Ref .Mutable pt0)), (Value.Ptr b_y.place.ptr, Ty.Ptr (.Ref .Mutable pt1))].length ∧
        specMapSorted callee_fr.locals)
    (Ψ_it : Unit → IProp GF) (it : _root_.ITree.ITree (termE ⊕ₑ Eff) Unit)
    (hit : ∀ γt', wpWith (MSpecs γt') ⊤ TermPost it Ψ_it ⊢@{IProp GF}
      wpWith (MSpecs γt') ⊤ TermPost (mem_swap_itree ptr_x ptr_y) (fun _ => Ψ_it ()))
    (Φ_post : MrValue → IProp GF) :
    (∀ (H_T : HiTyRel T GF Eff pc) (hsized : H_T.semInterp.resolvedTy.pointee.layout.isSized = true)
        (p_x p_y : MrPlace) (a_x a_y : H_T.HiTy) (v_x v_y : LLBCVal)
        (Ψ : Unit × H_T.HiTy × H_T.HiTy → IProp GF),
      ⌜H_T.semInterp.resolvedTy.ty = .Ptr (.Ref mrMutk pi_U) ∧
        H_T.semInterp.resolvedTy.pointee = (safeRefResolvedTy T mrMutk pi_U).pointee⌝ -∗
      lfn_wp pc TermPost func (memSwapLFnSpec MSpecs TermPost H_T hsized p_x p_y a_x a_y v_x v_y Ψ)) -∗
    (∀ rv, ⌜rv = .Tuple []⌝ ∗ NaPool γt (↑unsyncN) ∗
      live_place_pts T pc.env b_x.place (.own 1) (.Ptr ptr_y) (.Ptr (.Ref mrMutk pi_U)) ∗
      live_place_pts T pc.env b_y.place (.own 1) (.Ptr ptr_x) (.Ptr (.Ref mrMutk pi_U)) ∗
      ptr_inbounds_alive T ptr_x.thin_pointer sz_U.bytes dq_x ∗
      ptr_inbounds_alive T ptr_y.thin_pointer sz_U.bytes dq_y ∗
      Ψ_it () -∗ |={⊤}=> Φ_post rv) -∗
    NaPool γt F -∗
    NaPool γt (↑unsyncN) -∗
    wpWith (MSpecs γt) ⊤ TermPost it Ψ_it -∗
    live_place_pts T pc.env b_x.place (.own 1) (.Ptr ptr_x) (.Ptr (.Ref mrMutk pi_U)) -∗
    live_place_pts T pc.env b_y.place (.own 1) (.Ptr ptr_y) (.Ptr (.Ref mrMutk pi_U)) -∗
    live_place_inbounds T b_x.place (Target.ptrSize T) -∗
    live_place_inbounds T b_y.place (Target.ptrSize T) -∗
    ptr_inbounds_alive T ptr_x.thin_pointer sz_U.bytes dq_x -∗
    ptr_inbounds_alive T ptr_y.thin_pointer sz_U.bytes dq_y -∗
    live_frame_ret_pts T pc.env callee_fr ret_ptr callee_ret_ty -∗
    live_frame_args_pts T pc.env callee_fr func.args arg_ptrs
      [(Value.Ptr b_x.place.ptr, Ty.Ptr (.Ref .Mutable pt0)), (Value.Ptr b_y.place.ptr, Ty.Ptr (.Ref .Mutable pt1))] -∗
    live_place_pts_uninit T pc.env { ptr := caller_ret_ptr.widen none, aligned := true } (.own 1) callee_ret_ty -∗
    (∀ ret_val caller_th',
      ⌜({ stack := callers ++ [caller_fr], state := st, unwind_payloads := up } : Thread (BasicMem T)).jumpToBlock nb =
          .ret caller_th'⌝ -∗
      (Φ_post ret_val ∗ NaPool γt F) -∗
      live_place_pts T pc.env { ptr := caller_ret_ptr.widen none, aligned := true } (.own 1) ret_val callee_ret_ty -∗
      threadWP pc.env TermPost tid caller_th') -∗
    threadWP pc.env TermPost tid { stack := callers ++ [caller_fr, callee_fr], state := st, unwind_payloads := up } := by
  iintro Hcore Hpost Hpool Hpool_u Hwp Hpts_x Hpts_y #Hinb_x #Hinb_y Hal_x Hal_y Hret Hargs Hdst Hcont
  rcases hargs_fn with ⟨a0, a1, hfloc_eq⟩
  have hlen_ap := hp.2.2.2.2.2.2.2.2.2.1
  rcases arg_ptrs with _ | ⟨p0, _ | ⟨p1, _ | _⟩⟩ <;> simp at hlen_ap
  irevert Hargs; rw [hfloc_eq]; iintro Hargs
  iapply threadWP_fupd
  icases (ptr_inbounds_alive_split_two ptr_x ptr_y sz_U dq_x dq_y) $$ [Hal_x Hal_y] with
    ⟨%dqOf, Hdx, Hdy, Hback_al⟩
  · iframe Hal_x Hal_y
  let H_outer : HiTyRel T GF Eff pc := safeRefHiTyRel pc mrMutk pi_U hlay_U hpwf_U dqOf
  have hsized_outer : H_outer.semInterp.resolvedTy.pointee.layout.isSized = true :=
    safeRefResolvedTy_isSized mrMutk pi_U
  icases live_place_pts_extract_val_valid pc.env b_x.place (.own 1) (.Ptr ptr_x) (.Ptr (.Ref mrMutk pi_U)) $$ Hpts_x with
    ⟨Hpts_x, #Hv_x⟩
  ihave %hval_x := (val_valid_safeRef_iff pc.env mrMutk pi_U sz_U al_U hlay_U ptr_x).mp $$ Hv_x
  have hinh_outer : H_outer.semInterp.resolvedTy.pointee.inhabited = true := hval_x.2.2.2.2.2
  icases (safeRef_pack mrMutk pi_U hlay_U hpwf_U dqOf γt b_x.place ptr_x) $$ [Hpts_x Hdx] with
    ⟨%v_x, Hown_x⟩
  · iframe Hpts_x Hdx
  icases (safeRef_pack mrMutk pi_U hlay_U hpwf_U dqOf γt b_y.place ptr_y) $$ [Hpts_y Hdy] with
    ⟨%v_y, Hown_y⟩
  · iframe Hpts_y Hdy
  have hmk_outer : H_outer.semInterp.resolvedTy.pointee.layout.metaKind = .None := by
    dsimp only [H_outer, safeRefHiTyRel, safeRefSemInterp]; rfl
  icases (live_frame_args_pts_2_cast_ref callee_fr a0 a1 p0 p1 b_x.place.ptr b_y.place.ptr
      pt0 pt1 H_outer.semInterp.resolvedTy.pointee hlay0 hlay1 rfl hinh_outer) $$ Hargs with Hargs'
  icases (extract_ptr_meta_nz_of_frame_args2 .Mutable .Mutable
      H_outer.semInterp.resolvedTy.pointee H_outer.semInterp.resolvedTy.pointee hmk_outer hmk_outer
      callee_fr a0 a1 p0 p1 b_x.place b_y.place) $$ Hargs' with
    ⟨%⟨hmeta_x, _, hmeta_y, _⟩, Hargs''⟩
  imodintro
  ihave Hms := Hcore $$ %H_outer %hsized_outer %b_x.place %b_y.place %ptr_x %ptr_y %v_x %v_y
    %(fun _ => Ψ_it ()) []
  · ipureintro; exact ⟨rfl, rfl⟩
  iunfold lfn_wp at Hms
  iunfold live_fn_wp at Hms
  irevert Hargs''; rw [← hfloc_eq]; iintro Hargs''
  iapply Hms $$ %γt %F %tid %callers %caller_fr %nb %ub %caller_ret_ptr %st %up
    %callee_fr %ret_ptr %([p0, p1])
    %([(Value.Ptr b_x.place.ptr, Ty.Ptr (.Ref .Mutable H_outer.semInterp.resolvedTy.pointee)),
       (Value.Ptr b_y.place.ptr, Ty.Ptr (.Ref .Mutable H_outer.semInterp.resolvedTy.pointee))])
    %callee_ret_ty [] [Hown_x Hown_y Hpool_u Hwp Hpool] Hret Hargs'' Hdst [Hcont Hback_al Hpost]
  · ipureintro; exact hp
  · isplitr [Hpool]
    · have hsz_outer : sliceElemSz H_outer hsized_outer = Target.ptrSize T := by
        have hel := sliceElem_layout H_outer hsized_outer
        have hlay : H_outer.semInterp.resolvedTy.ty.layout? T =
            some (.Sized (Target.ptrSize T) (Target.ptrAlign T)) :=
          H_outer.semInterp.tyWf.layout_eq
        rw [hlay] at hel; injection hel with h1; injection h1 with hsz _; exact hsz.symm
      unfold memSwapLFnSpec
      isplitr; · ipureintro; exact ⟨rfl, hmeta_x, hal_x, hmeta_y, hal_y⟩
      isplitl [Hpool_u]; · iexact Hpool_u
      isplitl [Hown_x]; · iexact Hown_x
      isplitr
      · rw [hsz_outer]; iexact Hinb_x
      isplitl [Hown_y]; · iexact Hown_y
      isplitr
      · rw [hsz_outer]; iexact Hinb_y
      dsimp only [H_outer, safeRefHiTyRel]
      iapply (hit γt); iexact Hwp
    · iexact Hpool
  · iintro %rv %cth %hjmp ⟨Hpost, Hpool'⟩ Hpts
    iunfold memSwapLFnSpec at Hpost
    icases Hpost with ⟨%hrv, Hpool_u', ⟨%v_x', %v_y', Hown_x', Hown_y'⟩, _, _, Hψ⟩
    icases (safeRef_unpack mrMutk pi_U hlay_U hpwf_U dqOf γt b_x.place ptr_y v_x') $$ Hown_x' with
      ⟨Hpts_x', Hdy'⟩
    icases (safeRef_unpack mrMutk pi_U hlay_U hpwf_U dqOf γt b_y.place ptr_x v_y') $$ Hown_y' with
      ⟨Hpts_y', Hdx'⟩
    ihave ⟨Hal_x', Hal_y'⟩ := Hback_al $$ Hdx' Hdy'
    ihave Hf := Hpost $$ %rv [Hpool_u' Hpts_x' Hpts_y' Hal_x' Hal_y' Hψ]
    · isplitr; · ipureintro; exact hrv
      iframe Hpool_u' Hpts_x' Hpts_y' Hal_x' Hal_y' Hψ
    iapply threadWP_fupd
    imod Hf with HΦ
    imodintro
    iapply Hcont $$ %rv %cth [] [HΦ Hpool'] Hpts
    · ipureintro; exact hjmp
    · iframe HΦ Hpool'

omit [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF] in
theorem popCallMutBind_true_fields {cur cur' : CallBindCursor T GF Eff pc}
    {ρ : RegionVar} {b : MutPlaceBind T GF Eff pc}
    (h : popCallMutBind true cur ρ = (some b, cur')) :
    cur'.mutBinds = cur.mutBinds ∧
    cur'.shrBinds = cur.shrBinds ∧
    cur'.compoundShrBinds = cur.compoundShrBinds ∧
    cur'.projMutBinds = cur.projMutBinds ∧
    cur'.nestedProjMutBinds = cur.nestedProjMutBinds := by
  unfold popCallMutBind at h
  cases hlist : cur.nestedMutBinds ρ <;> rw [hlist] at h <;> cases h
  exact ⟨rfl, rfl, rfl, rfl, rfl⟩

omit [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF] in
theorem popCallShrBind_fields {cur cur' : CallBindCursor T GF Eff pc}
    {ρ : RegionVar} {b : ShrPlaceBind T GF Eff pc}
    (h : popCallShrBind cur ρ = (some b, cur')) :
    cur'.mutBinds = cur.mutBinds ∧
    cur'.nestedMutBinds = cur.nestedMutBinds ∧
    cur'.compoundShrBinds = cur.compoundShrBinds ∧
    cur'.projMutBinds = cur.projMutBinds ∧
    cur'.nestedProjMutBinds = cur.nestedProjMutBinds := by
  unfold popCallShrBind at h
  cases hlist : cur.shrBinds ρ <;> rw [hlist] at h <;> cases h
  exact ⟨rfl, rfl, rfl, rfl, rfl⟩

omit [InvGS_gen hlc GF] [BasicMemGS T GF] [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF] [LLBCBaseGS GF] in
theorem mem_nestedMutOrigInnerTysAt_flatMap_nil {inputs : List SymTy} {ρ : RegionVar}
    (hn0 : (inputs.flatMap (SymTy.nestedMutInnerSlotsAt ρ)).length = 0) :
    inputs.flatMap (SymTy.nestedMutOrigInnerTysAt ρ) = [] := by
  apply List.eq_nil_of_length_eq_zero
  simp only [List.length_flatMap] at hn0 ⊢
  simpa [SymTy.nestedMutOrigInnerTysAt_length] using hn0

omit [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF] in
theorem ownMutBindPlace_none_intro {krate : Crate} {fd : FunDecl}
    (env : HiTypeEnv T GF Eff pc) (ctx : PolyTyCtx Eff krate fd) (bridge : HiCarrierBridge env ctx)
    (γt : LLBCThreadId) (b : MutPlaceBind T GF Eff pc) (slotTy : SymTy) (a_slot : ctx.carrier slotTy)
    (shrPool : RegionVar → List (ShrPlaceBind T GF Eff pc))
    (mutNestedTicket : RegionVar → LLBC.Loan → Nat → MrPlace → IProp GF)
    (opaqueSpec : OpaqueBorrowAdtSpec T GF Eff pc)
    (hres : env.resolve? b.innerTy = none)
    (he : slotTy.eraseSlotTy = b.innerTy.eraseSlotTy)
    (hal : b.place.aligned = true)
    (mv_in : MrValue) :
    (b.loan ↦addr b.place) ∗
      live_place_pts T pc.env b.place (.own 1) mv_in b.ty_mr ∗
      PlaceInboundsForTy T b.ty_mr b.place ∗
      ownNestedMutTargetValCore env ctx bridge opaqueSpec shrPool mutNestedTicket γt b.loan
        32 b.innerTy (cast (ctx.carrier_eq_of_eraseSlotTy_eq he) a_slot) mv_in b.ty_mr (fun _ => 0) ⊢@{IProp GF}
      OwnMutBindPlace env ctx bridge γt b slotTy a_slot shrPool mutNestedTicket opaqueSpec := by
  unfold OwnMutBindPlace
  split
  · rename_i _ hsome; rw [hres] at hsome; cases hsome
  · rw [dite_eq_left he]
    iintro ⟨Haddr, Hpts, Hinb, Hnest⟩
    iexists mv_in
    isplitr; · ipureintro; exact hal
    isplitl [Haddr]; · iexact Haddr
    isplitl [Hpts]; · iexact Hpts
    isplitl [Hinb]; · iexact Hinb
    iexact Hnest

omit [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF] in
private theorem ownMutBindPlace_restore_shrRef {krate : Crate} {fd : FunDecl}
    (env : HiTypeEnv T GF Eff pc) (ctx : PolyTyCtx Eff krate fd) (bridge : HiCarrierBridge env ctx)
    (γt : LLBCThreadId) (b : MutPlaceBind T GF Eff pc) (ρ_sh : RegionVar) (innerU : SymTy)
    {H_U : HiTyRel T GF Eff pc} (hbU : innerU.hasBorrows = false)
    (hres_U : env.resolve? innerU = some H_U)
    (hb_in : b.innerTy = .ref ρ_sh innerU .Shared)
    (hty_b : b.ty_mr = .Ptr (.Ref .Immutable H_U.semInterp.resolvedTy.pointee))
    (hal : b.place.aligned = true)
    (h_er_car : ctx.carrier innerU.eraseSlotTy = ctx.carrier innerU)
    (a_u : ctx.carrier innerU)
    (b_shr : ShrPlaceBind T GF Eff pc) (hH_shr : b_shr.H_in = H_U)
    (shrPool : RegionVar → List (ShrPlaceBind T GF Eff pc))
    (hmem_shr : b_shr ∈ shrPool ρ_sh)
    (hrel : bridge.rel innerU H_U hres_U a_u (hH_shr ▸ b_shr.a_hi))
    (mutNestedTicket : RegionVar → LLBC.Loan → Nat → MrPlace → IProp GF)
    (opaqueSpec : OpaqueBorrowAdtSpec T GF Eff pc) :
    (b.loan ↦addr b.place) ∗
      live_place_pts T pc.env b.place (.own 1) (.Ptr b_shr.place.ptr)
        (.Ptr (.Ref .Immutable H_U.semInterp.resolvedTy.pointee)) ∗
      PlaceInboundsForTy T b.ty_mr b.place ⊢@{IProp GF}
      OwnMutBindPlace env ctx bridge γt b innerU.eraseSlotTy (cast h_er_car.symm a_u)
        shrPool mutNestedTicket opaqueSpec := by
  rcases b with ⟨b_inner, b_H, b_pl, b_ln, b_ty⟩
  dsimp only at hb_in hty_b hal ⊢
  subst hb_in
  have hres_none : env.resolve? (.ref ρ_sh innerU .Shared) = none := by
    simp [HiTypeEnv.resolve?, resolveSymHiTyRel?.eq_def]
  have he : innerU.eraseSlotTy.eraseSlotTy = (SymTy.ref ρ_sh innerU .Shared).eraseSlotTy := by
    rw [mem_eraseSlotTy_idem]; symm; rw [SymTy.eraseSlotTy.eq_def]
  iintro ⟨Haddr, Hpts, Hinb⟩
  iapply (ownMutBindPlace_none_intro env ctx bridge γt _ _ _ shrPool mutNestedTicket opaqueSpec
    hres_none he hal (.Ptr b_shr.place.ptr))
  isplitl [Haddr]; · iexact Haddr
  isplitl [Hpts]; · rw [hty_b]; iexact Hpts
  isplitl [Hinb]; · iexact Hinb
  have hbor_sh : (SymTy.ref ρ_sh innerU .Shared).hasBorrows = true := by rw [SymTy.hasBorrows.eq_def]
  rw [ownNestedMutTargetValCore.eq_def]
  simp only [hbor_sh, Bool.not_true, Bool.false_eq_true, ↓reduceIte, hbU, Bool.not_false]
  split
  · rename_i H' h'; rw [hres_U] at h'; cases h'
    ileft
    iexists b_shr, hH_shr
    ipureintro
    refine ⟨hmem_shr, rfl, hty_b, ?_⟩
    simpa [cast_cast] using hrel
  · rename_i hnone; rw [hres_U] at hnone; cases hnone

/-! #### 2B.1: `core::mem::swap<&'2 U>` (`OwnStateSpecs.aeneasMode2FnSpec` + `CrateMode2FnEntry`) -/

/-- Mode-2 Layer-1 `ITree` model for `core::mem::swap<&'2 U>(&'0 mut &'2 U, &'1 mut &'2 U)` (`Shared`). -/
noncomputable def memSwapShrRefITree {krate : Crate} (fd_poly fd_inst : FunDecl)
    (adtMap : AdtCarrierMap) (gs : Gen.GenSubst) (callerOutlives : List (RegionVar × RegionVar))
    (ρ₀ ρ₁ ρ₂ : RegionVar) (innerU : SymTy)
    (hreg_nr : 2 ≤ gs.numRegions) (hty_nt : 1 ≤ gs.numTypes)
    (hreg₀ : gs.regSubst 0 = ρ₀) (hreg₁ : gs.regSubst 1 = ρ₁)
    (hty₀ : gs.tySubst 0 = .ref ρ₂ innerU .Shared)
    (hne₀ : ρ₀ ≠ .erased) (hne₁ : ρ₁ ≠ .erased) (hne₂ : ρ₂ ≠ .erased)
    (hdiff₀₁ : ρ₀ ≠ ρ₁) (hdiff₀₂ : ρ₀ ≠ ρ₂) (hdiff₁₂ : ρ₁ ≠ ρ₂)
    (hbU : innerU.hasBorrows = false) (hnoRegU : innerU.hasNoRegions = true) :
    ∀ (tyCarriers : Fin fd_inst.generics.numTypes → Type)
      (constVals : Fin fd_inst.generics.numConsts → Int)
      (layouts : Fin fd_inst.generics.numTypes → RustLayout)
      (dicts : TraitDictTuple Eff krate fd_inst tyCarriers constVals layouts),
      let info := mode2SigInfo memSwapPolySig gs fd_poly.generics.numTraitClauses callerOutlives
      rightProdType (info.sig.inputs.map (evalHiCarrier krate fd_inst tyCarriers constVals dicts · adtMap 64)) →
      _root_.ITree.ITree (termE ⊕ₑ Eff)
        (if info.sig.hasNonStaticMutSignature then
          evalHiCarrier krate fd_inst tyCarriers constVals dicts info.sig.output adtMap 64 ×
          BackClosureTuple Eff krate fd_inst tyCarriers constVals dicts info adtMap
        else evalHiCarrier krate fd_inst tyCarriers constVals dicts info.sig.output adtMap 64) :=
  fun tyCarriers constVals layouts dicts a_args =>
    let ntc := fd_poly.generics.numTraitClauses
    let sig_m := memSwapMode2_sig_eq gs ntc callerOutlives ρ₀ ρ₁ ρ₂ .Shared innerU hreg_nr hty_nt
      hreg₀ hreg₁ hty₀ hne₀ hne₁ hne₂ hdiff₀₁ hdiff₀₂ hdiff₁₂ hbU hnoRegU
    let sl_m := memSwapMode2_slot_lists gs ntc callerOutlives ρ₀ ρ₁ ρ₂ .Shared innerU hreg_nr hty_nt
      hreg₀ hreg₁ hty₀ hne₀ hne₁ hne₂ hdiff₀₁ hdiff₀₂ hdiff₁₂ hbU hnoRegU
    let hin' := sig_m.1
    let hout' := sig_m.2.1
    let hmut' := sig_m.2.2.2.2.2.1
    let hni' := sig_m.2.2.2.2.2.2.1
    let hdag' := sig_m.2.2.2.2.2.2.2.2.1
    let hpi2 := sl_m.2.1
    let hpo2 := sl_m.2.2.1
    let hmi2 := sl_m.2.2.2.1
    let hmo2 := sl_m.2.2.2.2.1
    let hmi0 := sl_m.2.2.2.2.2.1
    let hmo0 := sl_m.2.2.2.2.2.2.1
    let hmi1 := sl_m.2.2.2.2.2.2.2.1
    let hmo1 := sl_m.2.2.2.2.2.2.2.2
    let pair : evalHiCarrier krate fd_inst tyCarriers constVals dicts innerU adtMap 64 ×
        evalHiCarrier krate fd_inst tyCarriers constVals dicts innerU adtMap 64 :=
      cast (by
        dsimp only [mode2SigInfo]
        rw [show (inferSigSlots (Gen.substGSymFunSig memSwapPolySig gs ntc callerOutlives)).sig =
            Gen.substGSymFunSig memSwapPolySig gs ntc callerOutlives from rfl, hin']
        dsimp only [List.map, rightProdType]
        rw [mem_evalHiCarrier_ref_adt, mem_evalHiCarrier_ref_adt,
            mem_evalHiCarrier_ref_adt, mem_evalHiCarrier_ref_adt]) a_args
    let bk0 : BackRegionClosure Eff krate fd_inst tyCarriers constVals dicts
        (mode2SigInfo memSwapPolySig gs ntc callerOutlives) ρ₀ adtMap :=
      cast (by
        dsimp only [BackRegionClosure]
        have hno0 : (mode2SigInfo memSwapPolySig gs ntc callerOutlives).sig.nestedInnerRegions.contains ρ₀ = false := by
          dsimp only [mode2SigInfo]
          rw [show (inferSigSlots (Gen.substGSymFunSig memSwapPolySig gs ntc callerOutlives)).sig =
              Gen.substGSymFunSig memSwapPolySig gs ntc callerOutlives from rfl, hni']
          simp; exact hdiff₀₂
        rw [hno0]; simp only [Bool.false_eq_true, ↓reduceIte, BackSlotClosure, hmi0, hmo0]
        dsimp only [List.map, rightProdType]
        rw [evalHiCarrier_eraseSlotTy_eq krate fd_inst tyCarriers constVals layouts dicts adtMap innerU])
        (fun (_ : Unit) => (pure pair.2 : _root_.ITree.ITree (termE ⊕ₑ Eff) _))
    let bk1 : BackRegionClosure Eff krate fd_inst tyCarriers constVals dicts
        (mode2SigInfo memSwapPolySig gs ntc callerOutlives) ρ₁ adtMap :=
      cast (by
        dsimp only [BackRegionClosure]
        have hno1 : (mode2SigInfo memSwapPolySig gs ntc callerOutlives).sig.nestedInnerRegions.contains ρ₁ = false := by
          dsimp only [mode2SigInfo]
          rw [show (inferSigSlots (Gen.substGSymFunSig memSwapPolySig gs ntc callerOutlives)).sig =
              Gen.substGSymFunSig memSwapPolySig gs ntc callerOutlives from rfl, hni']
          simp; exact hdiff₁₂
        rw [hno1]; simp only [Bool.false_eq_true, ↓reduceIte, BackSlotClosure, hmi1, hmo1]
        dsimp only [List.map, rightProdType]
        rw [evalHiCarrier_eraseSlotTy_eq krate fd_inst tyCarriers constVals layouts dicts adtMap innerU])
        (fun (_ : Unit) => (pure pair.1 : _root_.ITree.ITree (termE ⊕ₑ Eff) _))
    let bk2 : BackRegionClosure Eff krate fd_inst tyCarriers constVals dicts
        (mode2SigInfo memSwapPolySig gs ntc callerOutlives) ρ₂ adtMap :=
      cast (by
        dsimp only [BackRegionClosure]
        have hyes2 : (mode2SigInfo memSwapPolySig gs ntc callerOutlives).sig.nestedInnerRegions.contains ρ₂ = true := by
          dsimp only [mode2SigInfo]
          rw [show (inferSigSlots (Gen.substGSymFunSig memSwapPolySig gs ntc callerOutlives)).sig =
              Gen.substGSymFunSig memSwapPolySig gs ntc callerOutlives from rfl, hni']
          simp
        rw [hyes2]; simp only [↓reduceIte, BackSlotClosure, hpi2, hpo2, hmi2, hmo2]; rfl)
        ((fun (_ : Unit) => (pure () : _root_.ITree.ITree (termE ⊕ₑ Eff) Unit)),
         (fun (_ : Unit) => (pure () : _root_.ITree.ITree (termE ⊕ₑ Eff) Unit)))
    let bk_all : BackClosureTuple Eff krate fd_inst tyCarriers constVals dicts
        (mode2SigInfo memSwapPolySig gs ntc callerOutlives) adtMap :=
      cast (by
        dsimp only [BackClosureTuple]
        have hd_eq : (mode2SigInfo memSwapPolySig gs ntc callerOutlives).outlivesDagOrder = [ρ₀, ρ₁, ρ₂] := hdag'
        rw [hd_eq]; rfl) (bk0, bk1, bk2)
    let u_out : evalHiCarrier krate fd_inst tyCarriers constVals dicts
        (mode2SigInfo memSwapPolySig gs ntc callerOutlives).sig.output adtMap 64 :=
      cast (by
        dsimp only [mode2SigInfo]
        rw [show (inferSigSlots (Gen.substGSymFunSig memSwapPolySig gs ntc callerOutlives)).sig =
            Gen.substGSymFunSig memSwapPolySig gs ntc callerOutlives from rfl, hout']
        exact (mem_evalHiCarrier_unit_adt tyCarriers constVals dicts adtMap).symm) ()
    cast (by
      have hm : (mode2SigInfo memSwapPolySig gs ntc callerOutlives).sig.hasNonStaticMutSignature = true := hmut'
      rw [ite_eq_left_of_eq_true _ _ (eq_true hm)])
      (pure (u_out, bk_all) : _root_.ITree.ITree (termE ⊕ₑ Eff)
        (evalHiCarrier krate fd_inst tyCarriers constVals dicts
          (mode2SigInfo memSwapPolySig gs ntc callerOutlives).sig.output adtMap 64 ×
         BackClosureTuple Eff krate fd_inst tyCarriers constVals dicts
          (mode2SigInfo memSwapPolySig gs ntc callerOutlives) adtMap))

omit [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF] in
theorem backTupleSpecAux_triple_01_2 {krate : Crate} {fd : FunDecl}
    (env : HiTypeEnv T GF Eff pc) (ctx : PolyTyCtx Eff krate fd) (bridge : HiCarrierBridge env ctx)
    (opaqueSpec : OpaqueBorrowAdtSpec T GF Eff pc)
    (MSpecs : LLBCThreadId → MagicSpecs GF Eff) (TermPost : TerminationInfo → IProp GF)
    {info : InferredSigSlots} (binds : AeneasCallBinds T GF Eff pc ctx info)
    (retCur : CallBindCursor T GF Eff pc) (wirePreds : DagWirePreds T GF Eff pc ctx)
    (γt : LLBCThreadId) {ρ₀ ρ₁ ρ₂ : RegionVar} (regs : List RegionVar) (hdag : regs = [ρ₀, ρ₁, ρ₂])
    (hni0 : info.sig.nestedInnerRegions.contains ρ₀ = false)
    (hni1 : info.sig.nestedInnerRegions.contains ρ₁ = false)
    (hni2 : info.sig.nestedInnerRegions.contains ρ₂ = true)
    (backs : rightProdType (regs.map (BackRegionClosure Eff krate fd ctx.tyCarriers ctx.constVals ctx.dicts info · ctx.adtMap))) :
    let p :
        BackSlotClosure Eff krate fd ctx.tyCarriers ctx.constVals ctx.dicts (mainInSlotTysAt info ρ₀) (mainOutSlotTysAt info ρ₀) ctx.adtMap ×
        BackSlotClosure Eff krate fd ctx.tyCarriers ctx.constVals ctx.dicts (mainInSlotTysAt info ρ₁) (mainOutSlotTysAt info ρ₁) ctx.adtMap ×
        (BackSlotClosure Eff krate fd ctx.tyCarriers ctx.constVals ctx.dicts (pipeInSlotTysAt info ρ₂) (pipeOutSlotTysAt info ρ₂) ctx.adtMap ×
         BackSlotClosure Eff krate fd ctx.tyCarriers ctx.constVals ctx.dicts (mainInSlotTysAt info ρ₂) (mainOutSlotTysAt info ρ₂) ctx.adtMap) :=
      cast (by
        rw [hdag]; dsimp only [List.map, rightProdType, BackRegionClosure]
        simp only [hni0, hni1, hni2, Bool.false_eq_true, ↓reduceIte]) backs
    BackTupleSpecAux env ctx bridge opaqueSpec MSpecs TermPost binds retCur wirePreds γt regs backs =
      iprop(MainBackClosureSpec env ctx bridge opaqueSpec MSpecs TermPost binds retCur wirePreds γt ρ₀ p.1 ∗
        MainBackClosureSpec env ctx bridge opaqueSpec MSpecs TermPost binds retCur wirePreds γt ρ₁ p.2.1 ∗
        PipeBackClosureSpec env ctx bridge opaqueSpec MSpecs TermPost binds retCur wirePreds γt ρ₂ p.2.2.1 ∗
        MainBackClosureSpec env ctx bridge opaqueSpec MSpecs TermPost binds retCur wirePreds γt ρ₂ p.2.2.2) := by
  subst hdag
  rcases backs with ⟨b₀, b₁, b₂⟩
  rw [BackTupleSpecAux.eq_def]; dsimp only
  rw [BackTupleSpecAux.eq_def, BackTupleSpecAux.eq_def]; dsimp only
  rw [BackTupleSpecAux.eq_def, BackTupleSpecAux.eq_def]; dsimp only
  simp only [hni0, hni1, hni2, Bool.false_eq_true]
  have hcp : ∀ {A₁ A₂ B₁ B₂ : Type} (hP : (A₁ × B₁) = (A₂ × B₂)) (hA : A₁ = A₂) (hB : B₁ = B₂)
      (a : A₁) (b : B₁), cast hP (a, b) = (cast hA a, cast hB b) := fun _ hA hB _ _ => by
    subst hA; subst hB; rfl
  rw [hcp _
    (by dsimp only [BackRegionClosure]; simp only [hni0, Bool.false_eq_true, ↓reduceIte])
    (by dsimp only [List.map, rightProdType, BackRegionClosure]; simp only [hni1, hni2, Bool.false_eq_true, ↓reduceIte])]
  rw [hcp _
    (by dsimp only [BackRegionClosure]; simp only [hni1, Bool.false_eq_true, ↓reduceIte])
    (by dsimp only [List.map, rightProdType, BackRegionClosure]; simp only [hni2, ↓reduceIte])]
  rfl

omit [InvGS_gen hlc GF] [BasicMemGS T GF] [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF] [LLBCBaseGS GF] in
theorem mem_cast_triple_01_2_proj {B₀ B₁ B₂ C₀ C₁ C₂ : Type}
    (hT : (B₀ × B₁ × B₂) = (C₀ × C₁ × C₂)) (h0 : B₀ = C₀) (h1 : B₁ = C₁) (h2 : B₂ = C₂)
    (b₀ : B₀) (b₁ : B₁) (b₂ : B₂) :
    cast hT (b₀, b₁, b₂) = (cast h0 b₀, cast h1 b₁, cast h2 b₂) := by
  subst h0; subst h1; subst h2; rfl

omit [InvGS_gen hlc GF] [BasicMemGS T GF] [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF] [LLBCBaseGS GF] in
theorem mem_cast_bk1_heq {A B C : Type}
    (hFn : (Unit → _root_.ITree.ITree (termE ⊕ₑ Eff) A) = C)
    (hAB : A = B) (x : A) (y : B) (hy : cast hAB x = y) :
    HEq (cast hFn (fun (_ : Unit) => (Pure.pure x : _root_.ITree.ITree (termE ⊕ₑ Eff) A)))
      (fun (_ : Unit) => (Pure.pure y : _root_.ITree.ITree (termE ⊕ₑ Eff) B)) := by
  subst hAB; subst hy; exact cast_heq _ _

omit [InvGS_gen hlc GF] [BasicMemGS T GF] [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF] [LLBCBaseGS GF] in
theorem mem_cast_triple_eq_of_heq {A₀ A₁ A₂ B₀ B₁ B₂ T₁ T₂ : Type}
    (hT1 : (A₀ × A₁ × A₂) = T₁) (hT12 : T₁ = T₂) (hT2 : (B₀ × B₁ × B₂) = T₂)
    (h0eq : A₀ = B₀) (h1eq : A₁ = B₁) (h2eq : A₂ = B₂)
    {a₀ : A₀} {a₁ : A₁} {a₂ : A₂} {b₀ : B₀} {b₁ : B₁} {b₂ : B₂}
    (h0 : HEq a₀ b₀) (h1 : HEq a₁ b₁) (h2 : HEq a₂ b₂) :
    cast hT12 (cast hT1 (a₀, a₁, a₂)) = cast hT2 (b₀, b₁, b₂) := by
  subst h0eq; subst h1eq; subst h2eq
  cases eq_of_heq h0; cases eq_of_heq h1; cases eq_of_heq h2
  exact eq_of_heq ((cast_heq _ _).trans ((cast_heq _ _).trans (cast_heq _ _).symm))

/-- Unconditional Mode-2 bridge lifting `memSwapLFnSpec` directly into `OwnStateSpecs.aeneasMode2FnSpec`
    for `core::mem::swap<&'2 U>` (`Shared`). -/
theorem memSwap_shrRef_mode2FnSpec_of_core
    {krate : Crate} {fd_poly fd_inst : FunDecl} {adtMap : AdtCarrierMap} {aliasFuel : Nat}
    {l1Env : CrateL1Env Eff krate fd_inst adtMap aliasFuel}
    (MSpecs : LLBCThreadId → MagicSpecs GF Eff) (TermPost : TerminationInfo → IProp GF)
    (hvalid : ValidHiInst T GF Eff pc krate fd_inst adtMap aliasFuel l1Env)
    (hadt : hvalid.ctx.adtMap = adtMap)
    (gs : Gen.GenSubst) (callerOutlives : List (RegionVar × RegionVar))
    (ρ₀ ρ₁ ρ₂ : RegionVar) (innerU : SymTy) (H_U : HiTyRel T GF Eff pc)
    (hreg_nr : 2 ≤ gs.numRegions) (hty_nt : 1 ≤ gs.numTypes)
    (hreg₀ : gs.regSubst 0 = ρ₀) (hreg₁ : gs.regSubst 1 = ρ₁)
    (hty₀ : gs.tySubst 0 = .ref ρ₂ innerU .Shared)
    (hne₀ : ρ₀ ≠ .erased) (hne₁ : ρ₁ ≠ .erased) (hne₂ : ρ₂ ≠ .erased)
    (hdiff₀₁ : ρ₀ ≠ ρ₁) (hdiff₀₂ : ρ₀ ≠ ρ₂) (hdiff₁₂ : ρ₁ ≠ ρ₂)
    (hbU : innerU.hasBorrows = false) (hnoRegU : innerU.hasNoRegions = true)
    (hres_U : hvalid.env.resolve? innerU = some H_U)
    (hsized_U : H_U.semInterp.resolvedTy.pointee.layout.isSized = true)
    (hElemInb : ElemShrInboundsAcc H_U hsized_U)
    (binds : AeneasCallBinds T GF Eff pc hvalid.ctx
      (mode2SigInfo memSwapPolySig gs fd_poly.generics.numTraitClauses callerOutlives))
    (func : Function) (hargs_fn : ∃ a0 a1, func.args = [a0, a1])
    (opaqueSpec : OpaqueBorrowAdtSpec T GF Eff pc := OpaqueBorrowAdtSpec.empty) :
    (∀ (H_T : HiTyRel T GF Eff pc) (hsized : H_T.semInterp.resolvedTy.pointee.layout.isSized = true)
        (p_x p_y : MrPlace) (a_x a_y : H_T.HiTy) (v_x v_y : LLBCVal)
        (Ψ : Unit × H_T.HiTy × H_T.HiTy → IProp GF),
      ⌜H_T.semInterp.resolvedTy.ty = .Ptr (.Ref .Immutable H_U.semInterp.resolvedTy.pointee) ∧
        H_T.semInterp.resolvedTy.pointee = (safeRefResolvedTy T .Immutable H_U.semInterp.resolvedTy.pointee).pointee⌝ -∗
      lfn_wp pc TermPost func (memSwapLFnSpec MSpecs TermPost H_T hsized p_x p_y a_x a_y v_x v_y Ψ)) ⊢@{IProp GF}
      lfn_wp pc TermPost func
        (aeneasMode2FnSpec MSpecs TermPost hvalid memSwapPolySig gs fd_poly.generics.numTraitClauses
          callerOutlives
          (fun a_args =>
            cast (mem_mode2_itree_eq hvalid hadt memSwapPolySig gs callerOutlives)
              (memSwapShrRefITree fd_poly fd_inst adtMap gs callerOutlives ρ₀ ρ₁ ρ₂ innerU
                hreg_nr hty_nt hreg₀ hreg₁ hty₀ hne₀ hne₁ hne₂ hdiff₀₁ hdiff₀₂ hdiff₁₂ hbU hnoRegU
                hvalid.ctx.tyCarriers hvalid.ctx.constVals hvalid.ctx.layouts hvalid.ctx.dicts
                (cast (mem_mode2_param_eq hvalid hadt memSwapPolySig gs callerOutlives) a_args)))
          binds opaqueSpec) := by
  let ntc := fd_poly.generics.numTraitClauses
  let info := mode2SigInfo memSwapPolySig gs ntc callerOutlives
  have sig_m := memSwapMode2_sig_eq gs ntc callerOutlives ρ₀ ρ₁ ρ₂ .Shared innerU hreg_nr hty_nt
    hreg₀ hreg₁ hty₀ hne₀ hne₁ hne₂ hdiff₀₁ hdiff₀₂ hdiff₁₂ hbU hnoRegU
  have sl_m := memSwapMode2_slot_lists gs ntc callerOutlives ρ₀ ρ₁ ρ₂ .Shared innerU hreg_nr hty_nt
    hreg₀ hreg₁ hty₀ hne₀ hne₁ hne₂ hdiff₀₁ hdiff₀₂ hdiff₁₂ hbU hnoRegU
  have hsig_in : info.sig.inputs = [.ref ρ₀ (.ref ρ₂ innerU .Shared) .Mut, .ref ρ₁ (.ref ρ₂ innerU .Shared) .Mut] := sig_m.1
  have hsig_out : info.sig.output = .unit := sig_m.2.1
  have hact_eq : info.sig.activeRegions = [ρ₀, ρ₁, ρ₂] := sig_m.2.2.2.1
  have hmut_true : info.sig.hasNonStaticMutSignature = true := sig_m.2.2.2.2.2.1
  have hni_eq : info.sig.nestedInnerRegions = [ρ₂] := sig_m.2.2.2.2.2.2.1
  have hdag_eq : info.outlivesDagOrder = [ρ₀, ρ₁, ρ₂] := sig_m.2.2.2.2.2.2.2.2.1
  have hno_ni0 : info.sig.nestedInnerRegions.contains ρ₀ = false := by rw [hni_eq]; simp; exact hdiff₀₂
  have hno_ni1 : info.sig.nestedInnerRegions.contains ρ₁ = false := by rw [hni_eq]; simp; exact hdiff₁₂
  have hyes_ni2 : info.sig.nestedInnerRegions.contains ρ₂ = true := by rw [hni_eq]; simp
  have hpi2 : pipeInSlotTysAt info ρ₂ = [] := sl_m.2.1
  have hpo2 : pipeOutSlotTysAt info ρ₂ = [] := sl_m.2.2.1
  have hmi2 : mainInSlotTysAt info ρ₂ = [] := sl_m.2.2.2.1
  have hmo2 : mainOutSlotTysAt info ρ₂ = [] := sl_m.2.2.2.2.1
  have hmi0 : mainInSlotTysAt info ρ₀ = [] := sl_m.2.2.2.2.2.1
  have hmo0 : mainOutSlotTysAt info ρ₀ = [innerU.eraseSlotTy] := sl_m.2.2.2.2.2.2.1
  have hmi1 : mainInSlotTysAt info ρ₁ = [] := sl_m.2.2.2.2.2.2.2.1
  have hmo1 : mainOutSlotTysAt info ρ₁ = [innerU.eraseSlotTy] := sl_m.2.2.2.2.2.2.2.2
  have hbor_ref : (SymTy.ref ρ₂ innerU .Shared).hasBorrows = true := by rw [SymTy.hasBorrows.eq_def]
  have hb_unit : (SymTy.unit).hasBorrows = false := by rw [SymTy.hasBorrows.eq_def]; rfl
  iintro Hcore
  unfold lfn_wp live_fn_wp
  iintro %γt %F %tid %callers %caller_fr %nb %ub %caller_ret_ptr %st %up
    %callee_fr %ret_ptr %arg_ptrs %args %callee_ret_ty %hp ⟨Hpre, Hpool⟩ Hret Hargs Hdst Hcont
  iunfold aeneasMode2FnSpec at Hpre
  iunfold aeneasSigFnSpec at Hpre
  icases Hpre with ⟨HownArgs, Hpool_u, Hwp⟩
  icases (mem_ownCallArgs_2 hvalid.env hvalid.ctx hvalid.bridge opaqueSpec binds γt args
      (.ref ρ₀ (.ref ρ₂ innerU .Shared) .Mut) (.ref ρ₁ (.ref ρ₂ innerU .Shared) .Mut) hsig_in) $$ HownArgs with
    ⟨%mv0, %ty0, %mv1, %ty1, %hargs_eq, %hrem_ok, Hhd, Htl⟩
  subst hargs_eq
  cases hpop0 : popCallMutBind false binds.toCursor ρ₀ with
  | mk obx cur1 =>
    cases obx with
    | none =>
      icases (mem_ownCallValCore_ref_mut_nested_none_false hvalid.env hvalid.ctx hvalid.bridge opaqueSpec
          γt ρ₀ (.ref ρ₂ innerU .Shared) _ mv0 ty0 binds.toCursor cur1 hne₀ hpop0) $$ Hhd with %hf
      exact False.elim hf
    | some b_x =>
      icases (mem_ownCallValCore_ref_mut_nested hvalid.env hvalid.ctx hvalid.bridge opaqueSpec
          γt ρ₀ (.ref ρ₂ innerU .Shared) _ mv0 ty0 binds.toCursor cur1 b_x hne₀ hbor_ref hpop0) $$ Hhd with
        ⟨%pt0, %mv_in_x, %⟨hmv0, hty0, hlay_in_x, hal_x, hb_x_in, _, _, _⟩, #Haddr_x, Hpts_x, #Hinb_x, Hhd2⟩
      subst hmv0; subst hty0
      cases hpop0_2 : popCallShrBind cur1 ρ₂ with
      | mk obx2 cur1_2 =>
        cases obx2 with
        | none =>
          icases (mem_ownCallValCore_ref_shr_none_false hvalid.env hvalid.ctx hvalid.bridge opaqueSpec
              γt true ρ₂ innerU _ mv_in_x b_x.ty_mr cur1 cur1_2 hbU hpop0_2) $$ Hhd2 with %hf
          exact False.elim hf
        | some b_x2 =>
          icases (mem_ownCallValCore_ref_shr_elim hvalid.env hvalid.ctx hvalid.bridge opaqueSpec
              γt true ρ₂ innerU _ mv_in_x b_x.ty_mr cur1 cur1_2 b_x2 hbU hpop0_2 hres_U) $$ Hhd2 with
            ⟨%hHx2, %⟨hmv_ix, hty_ix, _, _, _, hrel_x2⟩, #Haddr_x2, Hshr_x2, #Hinb_x2⟩
          subst hmv_ix
          have hstep1 :
              (popCallValBindsVal hvalid.ctx opaqueSpec γt false
                (.ref ρ₀ (.ref ρ₂ innerU .Shared) .Mut)
                (cast (by rw [hsig_in]; rfl :
                  rightProdType (info.sig.inputs.map hvalid.ctx.carrier) =
                    (hvalid.ctx.carrier (.ref ρ₀ (.ref ρ₂ innerU .Shared) .Mut) ×
                     hvalid.ctx.carrier (.ref ρ₁ (.ref ρ₂ innerU .Shared) .Mut))) binds.a_args).1
                binds.toCursor).2 = cur1_2 := by
            rw [mem_popCallValBindsVal_ref_mut_nested _ _ _ _ _ hne₀ hbor_ref hpop0,
                mem_popCallValBindsVal_ref_shr_borrowFree _ _ _ _ _ _ hbU, hpop0_2]
          irevert Htl; rw [hstep1]; iintro Htl
          cases hpop1 : popCallMutBind false cur1_2 ρ₁ with
          | mk oby cur2 =>
            cases oby with
            | none =>
              icases (mem_ownCallValCore_ref_mut_nested_none_false hvalid.env hvalid.ctx hvalid.bridge opaqueSpec
                  γt ρ₁ (.ref ρ₂ innerU .Shared) _ mv1 ty1 cur1_2 cur2 hne₁ hpop1) $$ Htl with %hf
              exact False.elim hf
            | some b_y =>
              icases (mem_ownCallValCore_ref_mut_nested hvalid.env hvalid.ctx hvalid.bridge opaqueSpec
                  γt ρ₁ (.ref ρ₂ innerU .Shared) _ mv1 ty1 cur1_2 cur2 b_y hne₁ hbor_ref hpop1) $$ Htl with
                ⟨%pt1, %mv_in_y, %⟨hmv1, hty1, hlay_in_y, hal_y, hb_y_in, _, _, _⟩, #Haddr_y, Hpts_y, #Hinb_y, Htl2⟩
              subst hmv1; subst hty1
              cases hpop1_2 : popCallShrBind cur2 ρ₂ with
              | mk oby2 cur_end =>
                cases oby2 with
                | none =>
                  icases (mem_ownCallValCore_ref_shr_none_false hvalid.env hvalid.ctx hvalid.bridge opaqueSpec
                      γt true ρ₂ innerU _ mv_in_y b_y.ty_mr cur2 cur_end hbU hpop1_2) $$ Htl2 with %hf
                  exact False.elim hf
                | some b_y2 =>
                  icases (mem_ownCallValCore_ref_shr_elim hvalid.env hvalid.ctx hvalid.bridge opaqueSpec
                      γt true ρ₂ innerU _ mv_in_y b_y.ty_mr cur2 cur_end b_y2 hbU hpop1_2 hres_U) $$ Htl2 with
                    ⟨%hHy2, %⟨hmv_iy, hty_iy, _, _, _, hrel_y2⟩, #Haddr_y2, Hshr_y2, #Hinb_y2⟩
                  subst hmv_iy
                  have hrem' : ∀ r, cur_end.mutBinds r = [] ∧ cur_end.nestedMutBinds r = [] ∧
                      cur_end.shrBinds r = [] ∧ cur_end.compoundShrBinds r = [] ∧
                      cur_end.projMutBinds r = [] ∧ cur_end.nestedProjMutBinds r = [] := by
                    have h := hrem_ok.2.2
                    rw [hstep1,
                        mem_popCallValBindsVal_ref_mut_nested _ _ _ _ cur1_2 hne₁ hbor_ref hpop1,
                        mem_popCallValBindsVal_ref_shr_borrowFree _ _ _ _ _ cur2 hbU, hpop1_2] at h
                    exact h
                  have hf0 := popCallMutBind_false_fields hpop0
                  have hf02 := popCallShrBind_fields hpop0_2
                  have hf1 := popCallMutBind_false_fields hpop1
                  have hf12 := popCallShrBind_fields hpop1_2
                  have hcomp_nil : ∀ r, binds.compoundShrBinds r = [] := fun r =>
                    ((congrFun (hf12.2.2.1.trans (hf1.2.2.1.trans (hf02.2.2.1.trans hf0.2.2.1))) r).symm).trans
                      (hrem' r).2.2.2.1
                  have hproj_nil : ∀ r, binds.projMutBinds r = [] := fun r =>
                    ((congrFun (hf12.2.2.2.1.trans (hf1.2.2.2.1.trans (hf02.2.2.2.1.trans hf0.2.2.2.1))) r).symm).trans
                      (hrem' r).2.2.2.2.1
                  have hnest_proj_nil : ∀ r, binds.nestedProjMutBinds r = [] := fun r =>
                    ((congrFun (hf12.2.2.2.2.trans (hf1.2.2.2.2.trans (hf02.2.2.2.2.trans hf0.2.2.2.2))) r).symm).trans
                      (hrem' r).2.2.2.2.2
                  have hmut0_eq : binds.mutBinds ρ₀ = [b_x] := by
                    unfold popCallMutBind AeneasCallBinds.toCursor at hpop0; dsimp only at hpop0
                    cases h0 : binds.mutBinds ρ₀ with
                    | nil => rw [h0] at hpop0; cases hpop0
                    | cons bx' tl0 =>
                      rw [h0] at hpop0; dsimp only at hpop0; injection hpop0 with hbx' hc1
                      have hcur1_1 : cur1_2.mutBinds ρ₀ = cur1.mutBinds ρ₀ := congrFun hf02.1 ρ₀
                      have hcur2_1 : cur2.mutBinds ρ₀ = cur1_2.mutBinds ρ₀ := by
                        unfold popCallMutBind at hpop1
                        cases hm1 : cur1_2.mutBinds ρ₁ with
                        | nil => rw [hm1] at hpop1; cases hpop1
                        | cons _ _ => rw [hm1] at hpop1; cases hpop1; simp [beq_false_of_ne hdiff₀₁]
                      have hce : cur_end.mutBinds ρ₀ = cur2.mutBinds ρ₀ := congrFun hf12.1 ρ₀
                      have h0' := (hrem' ρ₀).1; rw [hce, hcur2_1, hcur1_1, ← hc1] at h0'
                      simp only [beq_self_eq_true, ↓reduceIte] at h0'
                      cases hbx'; subst h0'; rfl
                  have hmut1_eq : binds.mutBinds ρ₁ = [b_y] := by
                    have hc1_1 : cur1.mutBinds ρ₁ = binds.mutBinds ρ₁ := by
                      unfold popCallMutBind AeneasCallBinds.toCursor at hpop0; dsimp only at hpop0
                      cases h0 : binds.mutBinds ρ₀ <;> rw [h0] at hpop0 <;> cases hpop0; simp [beq_false_of_ne hdiff₀₁.symm]
                    have hc12_1 : cur1_2.mutBinds ρ₁ = cur1.mutBinds ρ₁ := congrFun hf02.1 ρ₁
                    unfold popCallMutBind at hpop1
                    cases hm1 : cur1_2.mutBinds ρ₁ with
                    | nil => rw [hm1] at hpop1; cases hpop1
                    | cons by' tl1 =>
                      rw [hm1] at hpop1; dsimp only at hpop1; injection hpop1 with hby' hc2
                      have hce : cur_end.mutBinds ρ₁ = cur2.mutBinds ρ₁ := congrFun hf12.1 ρ₁
                      have h1' := (hrem' ρ₁).1; rw [hce, ← hc2] at h1'
                      simp only [beq_self_eq_true, ↓reduceIte] at h1'
                      cases hby'; subst h1'; rw [← hc1_1, ← hc12_1, hm1]
                  have hmut2_eq : binds.mutBinds ρ₂ = [] := by
                    have hc1 : cur1.mutBinds ρ₂ = binds.mutBinds ρ₂ := by
                      unfold popCallMutBind AeneasCallBinds.toCursor at hpop0; dsimp only at hpop0
                      cases h0 : binds.mutBinds ρ₀ <;> rw [h0] at hpop0 <;> cases hpop0; simp [beq_false_of_ne hdiff₀₂.symm]
                    have hc12 : cur1_2.mutBinds ρ₂ = cur1.mutBinds ρ₂ := congrFun hf02.1 ρ₂
                    have hc2 : cur2.mutBinds ρ₂ = cur1_2.mutBinds ρ₂ := by
                      unfold popCallMutBind at hpop1
                      cases hm1 : cur1_2.mutBinds ρ₁ <;> rw [hm1] at hpop1 <;> cases hpop1; simp [beq_false_of_ne hdiff₁₂.symm]
                    have hce : cur_end.mutBinds ρ₂ = cur2.mutBinds ρ₂ := congrFun hf12.1 ρ₂
                    have hr2 := (hrem' ρ₂).1; rwa [hce, hc2, hc12, hc1] at hr2
                  have hshr_nil : ∀ r, r = ρ₀ ∨ r = ρ₁ → binds.shrBinds r = [] := fun r hr => by
                    have hne_r2 : r ≠ ρ₂ := hr.elim (fun h => h ▸ hdiff₀₂) (fun h => h ▸ hdiff₁₂)
                    have ha : cur1.shrBinds r = binds.shrBinds r := congrFun hf0.2.1 r
                    have hb : cur1_2.shrBinds r = cur1.shrBinds r := by
                      unfold popCallShrBind at hpop0_2
                      cases hs : cur1.shrBinds ρ₂ <;> rw [hs] at hpop0_2 <;> cases hpop0_2; simp [beq_false_of_ne hne_r2]
                    have hc : cur2.shrBinds r = cur1_2.shrBinds r := congrFun hf1.2.1 r
                    have hd : cur_end.shrBinds r = cur2.shrBinds r := by
                      unfold popCallShrBind at hpop1_2
                      cases hs : cur2.shrBinds ρ₂ <;> rw [hs] at hpop1_2 <;> cases hpop1_2; simp [beq_false_of_ne hne_r2]
                    have hr' := (hrem' r).2.2.1; rwa [hd, hc, hb, ha] at hr'
                  have hshr2_eq : binds.shrBinds ρ₂ = [b_x2, b_y2] := by
                    have ha : cur1.shrBinds ρ₂ = binds.shrBinds ρ₂ := congrFun hf0.2.1 ρ₂
                    have hc : cur2.shrBinds ρ₂ = cur1_2.shrBinds ρ₂ := congrFun hf1.2.1 ρ₂
                    unfold popCallShrBind at hpop0_2
                    cases hs0 : cur1.shrBinds ρ₂ with
                    | nil => rw [hs0] at hpop0_2; cases hpop0_2
                    | cons bx2' tl0 =>
                      rw [hs0] at hpop0_2; dsimp only at hpop0_2; injection hpop0_2 with hbx2' hc12
                      unfold popCallShrBind at hpop1_2
                      cases hs1 : cur2.shrBinds ρ₂ with
                      | nil => rw [hs1] at hpop1_2; cases hpop1_2
                      | cons by2' tl1 =>
                        rw [hs1] at hpop1_2; dsimp only at hpop1_2; injection hpop1_2 with hby2' hce
                        have h2' := (hrem' ρ₂).2.2.1; rw [← hce] at h2'
                        simp only [beq_self_eq_true, ↓reduceIte] at h2'
                        rw [hc, ← hc12] at hs1; simp only [beq_self_eq_true, ↓reduceIte] at hs1
                        cases hbx2'; cases hby2'; subst h2'; rw [← ha, hs0, hs1]
                  have hnest_nil : ∀ r, binds.nestedMutBinds r = [] := fun r =>
                    ((congrFun (hf12.2.1.trans (hf1.1.trans (hf02.2.1.trans hf0.1))) r).symm).trans
                      (hrem' r).2.1
                  obtain ⟨sz_U, al_U, hlay_U_pt, hpt_U, _⟩ := hiTyRel_sized_layout H_U hsized_U
                  have hpwf_U : H_U.semInterp.resolvedTy.pointee.checkWf T pc.env.prog = .ok () :=
                    H_U.semInterp.tyWf.pointee_wf
                  have hmk_U : H_U.semInterp.resolvedTy.pointee.layout.metaKind = .None := by rw [hpt_U]; rfl
                  have hl_imm_U : (Ty.Ptr (.Ref .Immutable H_U.semInterp.resolvedTy.pointee)).layout? T =
                      some (.Sized (Target.ptrSize T) (Target.ptrAlign T)) := by
                    simp [Ty.layout?, PtrType.metaKind, hmk_U]
                  have hlay_ptr0 : pt0.layout = .Sized (Target.ptrSize T) (Target.ptrAlign T) := by
                    rw [hty_ix, hl_imm_U] at hlay_in_x
                    injection hlay_in_x with h1; exact h1.symm
                  have hlay_ptr1 : pt1.layout = .Sized (Target.ptrSize T) (Target.ptrAlign T) := by
                    rw [hty_iy, hl_imm_U] at hlay_in_y
                    injection hlay_in_y with h1; exact h1.symm
                  have h_inb_ptr : ∀ (p : MrPlace) (ty : _root_.MiniRust.Ty),
                      ty = .Ptr (.Ref .Immutable H_U.semInterp.resolvedTy.pointee) →
                      (PlaceInboundsForTy T ty p ⊢@{IProp GF} live_place_inbounds T p (Target.ptrSize T)) := by
                    intro p ty hty; subst hty; unfold PlaceInboundsForTy; rw [hl_imm_U]
                    iintro ⟨_, #H⟩; iexact H
                  icases (h_inb_ptr b_x.place b_x.ty_mr hty_ix) $$ Hinb_x with #Hinb_x_sz
                  icases (h_inb_ptr b_y.place b_y.ty_mr hty_iy) $$ Hinb_y with #Hinb_y_sz
                  icases (by rw [hHx2] :
                      PlaceInboundsFor b_x2.H_in b_x2.place ⊢@{IProp GF} PlaceInboundsFor H_U b_x2.place) $$ Hinb_x2 with #Hinb_x2_U
                  icases (by rw [hHy2] :
                      PlaceInboundsFor b_y2.H_in b_y2.place ⊢@{IProp GF} PlaceInboundsFor H_U b_y2.place) $$ Hinb_y2 with #Hinb_y2_U
                  icases (placeInboundsFor_sized_live hsized_U b_x2.place) $$ Hinb_x2_U with #Hinb_x2_sz
                  icases (placeInboundsFor_sized_live hsized_U b_y2.place) $$ Hinb_y2_U with #Hinb_y2_sz
                  icases (mem_shrHiPlace_congr_H hHx2 γt b_x2.q b_x2.place b_x2.a_hi b_x2.w b_x2.u) $$ Hshr_x2 with Hshr_x2_U
                  icases (mem_shrHiPlace_congr_H hHy2 γt b_y2.q b_y2.place b_y2.a_hi b_y2.w b_y2.u) $$ Hshr_y2 with Hshr_y2_U
                  icases (hElemInb γt b_x2.q b_x2.place (hHx2 ▸ b_x2.a_hi) (hHx2 ▸ b_x2.w) b_x2.u) $$
                    [Hshr_x2_U Hinb_x2_sz] with ⟨%dq_x2, Hal_x2, Hclose_x2⟩
                  · iframe Hshr_x2_U Hinb_x2_sz
                  icases (hElemInb γt b_y2.q b_y2.place (hHy2 ▸ b_y2.a_hi) (hHy2 ▸ b_y2.w) b_y2.u) $$
                    [Hshr_y2_U Hinb_y2_sz] with ⟨%dq_y2, Hal_y2, Hclose_y2⟩
                  · iframe Hshr_y2_U Hinb_y2_sz
                  have hsz_U_eq : sliceElemSz H_U hsized_U = sz_U := by
                    have h := sliceElem_layout H_U hsized_U; rw [hlay_U_pt] at h; cases h; rfl
                  irevert Hal_x2 Hclose_x2 Hal_y2 Hclose_y2; rw [hsz_U_eq]
                  iintro Hal_x2 Hclose_x2 Hal_y2 Hclose_y2
                  let a_in_pair : hvalid.ctx.carrier innerU × hvalid.ctx.carrier innerU :=
                    cast (by rw [hsig_in]; simp [rightProdType, PolyTyCtx.carrier_ref]) binds.a_args
                  have hc_adt_in :
                      rightProdType ((mode2SigInfo memSwapPolySig gs ntc callerOutlives).sig.inputs.map
                        (evalHiCarrier krate fd_inst hvalid.ctx.tyCarriers hvalid.ctx.constVals hvalid.ctx.dicts · adtMap 64)) =
                      (evalHiCarrier krate fd_inst hvalid.ctx.tyCarriers hvalid.ctx.constVals hvalid.ctx.dicts innerU adtMap 64 ×
                       evalHiCarrier krate fd_inst hvalid.ctx.tyCarriers hvalid.ctx.constVals hvalid.ctx.dicts innerU adtMap 64) := by
                    dsimp only [mode2SigInfo]
                    rw [show (inferSigSlots (Gen.substGSymFunSig memSwapPolySig gs ntc callerOutlives)).sig =
                        Gen.substGSymFunSig memSwapPolySig gs ntc callerOutlives from rfl,
                      show Gen.substGSymFunSig memSwapPolySig gs ntc callerOutlives = info.sig from rfl, hsig_in]
                    dsimp only [List.map, rightProdType]
                    rw [mem_evalHiCarrier_ref_adt, mem_evalHiCarrier_ref_adt,
                        mem_evalHiCarrier_ref_adt, mem_evalHiCarrier_ref_adt]
                  have h_adt_er : evalHiCarrier krate fd_inst hvalid.ctx.tyCarriers hvalid.ctx.constVals hvalid.ctx.dicts
                      innerU.eraseSlotTy hvalid.ctx.adtMap 64 = hvalid.ctx.carrier innerU :=
                    evalHiCarrier_eraseSlotTy_eq krate fd_inst hvalid.ctx.tyCarriers hvalid.ctx.constVals
                        hvalid.ctx.layouts hvalid.ctx.dicts hvalid.ctx.adtMap innerU
                  have hbk_type :
                      ((Unit → _root_.ITree.ITree (termE ⊕ₑ Eff) (hvalid.ctx.carrier innerU)) ×
                       (Unit → _root_.ITree.ITree (termE ⊕ₑ Eff) (hvalid.ctx.carrier innerU)) ×
                       ((Unit → _root_.ITree.ITree (termE ⊕ₑ Eff) Unit) × (Unit → _root_.ITree.ITree (termE ⊕ₑ Eff) Unit))) =
                      BackClosureTuple Eff krate fd_inst hvalid.ctx.tyCarriers hvalid.ctx.constVals hvalid.ctx.dicts info hvalid.ctx.adtMap := by
                    dsimp only [BackClosureTuple]
                    rw [hdag_eq]; dsimp only [List.map, rightProdType, BackRegionClosure]
                    simp only [hno_ni0, hno_ni1, hyes_ni2, Bool.false_eq_true, ↓reduceIte, BackSlotClosure,
                      hmi0, hmo0, hmi1, hmo1, hpi2, hpo2, hmi2, hmo2]
                    dsimp only [List.map, rightProdType]
                    rw [h_adt_er]
                  let bk_raw : BackClosureTuple Eff krate fd_inst hvalid.ctx.tyCarriers hvalid.ctx.constVals
                      hvalid.ctx.dicts info hvalid.ctx.adtMap :=
                    cast hbk_type
                      ((fun (_ : Unit) => (pure a_in_pair.2 : _root_.ITree.ITree (termE ⊕ₑ Eff) (hvalid.ctx.carrier innerU))),
                       (fun (_ : Unit) => (pure a_in_pair.1 : _root_.ITree.ITree (termE ⊕ₑ Eff) (hvalid.ctx.carrier innerU))),
                       ((fun (_ : Unit) => (pure () : _root_.ITree.ITree (termE ⊕ₑ Eff) Unit)),
                        (fun (_ : Unit) => (pure () : _root_.ITree.ITree (termE ⊕ₑ Eff) Unit))))
                  let res_val :
                      (if info.sig.hasNonStaticMutSignature then
                        hvalid.ctx.carrier info.sig.output ×
                        BackClosureTuple Eff krate fd_inst hvalid.ctx.tyCarriers hvalid.ctx.constVals hvalid.ctx.dicts info hvalid.ctx.adtMap
                      else hvalid.ctx.carrier info.sig.output) :=
                    cast (by simp [hmut_true])
                      ((cast (by rw [hsig_out, PolyTyCtx.carrier_unit]) () : hvalid.ctx.carrier info.sig.output), bk_raw)
                  have hit_eq :
                      (cast (mem_mode2_itree_eq hvalid hadt memSwapPolySig gs callerOutlives)
                        (memSwapShrRefITree fd_poly fd_inst adtMap gs callerOutlives ρ₀ ρ₁ ρ₂ innerU
                          hreg_nr hty_nt hreg₀ hreg₁ hty₀ hne₀ hne₁ hne₂ hdiff₀₁ hdiff₀₂ hdiff₁₂ hbU hnoRegU
                          hvalid.ctx.tyCarriers hvalid.ctx.constVals hvalid.ctx.layouts hvalid.ctx.dicts
                          (cast (mem_mode2_param_eq hvalid hadt memSwapPolySig gs callerOutlives) binds.a_args))) =
                        pure res_val := by
                    unfold memSwapShrRefITree
                    dsimp only
                    rw [cast_cast]
                    have hc_pair := mem_cast_prod_compat
                      (B := evalHiCarrier krate fd_inst hvalid.ctx.tyCarriers hvalid.ctx.constVals hvalid.ctx.dicts innerU adtMap 64)
                      (C := evalHiCarrier krate fd_inst hvalid.ctx.tyCarriers hvalid.ctx.constVals hvalid.ctx.dicts innerU adtMap 64)
                      (D := hvalid.ctx.carrier innerU) (E := hvalid.ctx.carrier innerU)
                      hc_adt_in
                      ((mem_mode2_param_eq hvalid hadt memSwapPolySig gs callerOutlives).symm.trans
                        (by rw [hsig_in]; simp [rightProdType, PolyTyCtx.carrier_ref]))
                      (by unfold PolyTyCtx.carrier; rw [hadt]) (by unfold PolyTyCtx.carrier; rw [hadt])
                      (cast (mem_mode2_param_eq hvalid hadt memSwapPolySig gs callerOutlives) binds.a_args)
                    have h_out_eq : evalHiCarrier krate fd_inst hvalid.ctx.tyCarriers hvalid.ctx.constVals hvalid.ctx.dicts
                        info.sig.output adtMap 64 = hvalid.ctx.carrier info.sig.output := by
                      unfold PolyTyCtx.carrier; rw [hadt]
                    have h_bk_adt_eq : BackClosureTuple Eff krate fd_inst hvalid.ctx.tyCarriers hvalid.ctx.constVals
                        hvalid.ctx.dicts info adtMap =
                        BackClosureTuple Eff krate fd_inst hvalid.ctx.tyCarriers hvalid.ctx.constVals
                          hvalid.ctx.dicts info hvalid.ctx.adtMap := by
                      rw [hadt]
                    have h_it_ret_eq :
                        (hvalid.ctx.carrier info.sig.output ×
                          BackClosureTuple Eff krate fd_inst hvalid.ctx.tyCarriers hvalid.ctx.constVals
                            hvalid.ctx.dicts info hvalid.ctx.adtMap) =
                        (if info.sig.hasNonStaticMutSignature then
                          hvalid.ctx.carrier info.sig.output ×
                          BackClosureTuple Eff krate fd_inst hvalid.ctx.tyCarriers hvalid.ctx.constVals
                            hvalid.ctx.dicts info hvalid.ctx.adtMap
                        else hvalid.ctx.carrier info.sig.output) := by
                      simp [hmut_true]
                    refine mem_cast_itree_pair_eq _ h_out_eq h_bk_adt_eq h_it_ret_eq _ _ _ _ ?_ ?_
                    · have h_u_eq : evalHiCarrier krate fd_inst hvalid.ctx.tyCarriers hvalid.ctx.constVals hvalid.ctx.dicts
                          info.sig.output adtMap 64 = Unit := by
                        rw [hsig_out]
                        exact mem_evalHiCarrier_unit_adt hvalid.ctx.tyCarriers hvalid.ctx.constVals hvalid.ctx.dicts adtMap
                      exact eq_of_heq ((cast_heq _ _).trans ((cast_heq _ _).trans (cast_heq _ _).symm))
                    · dsimp only [bk_raw]
                      have h_inner_eq : (evalHiCarrier krate fd_inst hvalid.ctx.tyCarriers hvalid.ctx.constVals hvalid.ctx.dicts innerU adtMap 64) =
                          hvalid.ctx.carrier innerU := by unfold PolyTyCtx.carrier; rw [hadt]
                      have h_tup_t :
                          (BackRegionClosure Eff krate fd_inst hvalid.ctx.tyCarriers hvalid.ctx.constVals hvalid.ctx.dicts info ρ₀ adtMap ×
                           BackRegionClosure Eff krate fd_inst hvalid.ctx.tyCarriers hvalid.ctx.constVals hvalid.ctx.dicts info ρ₁ adtMap ×
                           BackRegionClosure Eff krate fd_inst hvalid.ctx.tyCarriers hvalid.ctx.constVals hvalid.ctx.dicts info ρ₂ adtMap) =
                          BackClosureTuple Eff krate fd_inst hvalid.ctx.tyCarriers hvalid.ctx.constVals hvalid.ctx.dicts info adtMap := by
                        dsimp only [BackClosureTuple]; rw [hdag_eq]; rfl
                      have h_b0_t : BackRegionClosure Eff krate fd_inst hvalid.ctx.tyCarriers hvalid.ctx.constVals hvalid.ctx.dicts info ρ₀ adtMap =
                          (Unit → _root_.ITree.ITree (termE ⊕ₑ Eff) (hvalid.ctx.carrier innerU)) := by
                        dsimp only [BackRegionClosure]
                        simp only [hno_ni0, Bool.false_eq_true, ↓reduceIte, BackSlotClosure, hmi0, hmo0]
                        dsimp only [List.map, rightProdType]
                        rw [evalHiCarrier_eraseSlotTy_eq krate fd_inst hvalid.ctx.tyCarriers hvalid.ctx.constVals hvalid.ctx.layouts hvalid.ctx.dicts adtMap innerU]
                        unfold PolyTyCtx.carrier; rw [hadt]
                      have h_b1_t : BackRegionClosure Eff krate fd_inst hvalid.ctx.tyCarriers hvalid.ctx.constVals hvalid.ctx.dicts info ρ₁ adtMap =
                          (Unit → _root_.ITree.ITree (termE ⊕ₑ Eff) (hvalid.ctx.carrier innerU)) := by
                        dsimp only [BackRegionClosure]
                        simp only [hno_ni1, Bool.false_eq_true, ↓reduceIte, BackSlotClosure, hmi1, hmo1]
                        dsimp only [List.map, rightProdType]
                        rw [evalHiCarrier_eraseSlotTy_eq krate fd_inst hvalid.ctx.tyCarriers hvalid.ctx.constVals hvalid.ctx.layouts hvalid.ctx.dicts adtMap innerU]
                        unfold PolyTyCtx.carrier; rw [hadt]
                      have h_b2_t : BackRegionClosure Eff krate fd_inst hvalid.ctx.tyCarriers hvalid.ctx.constVals hvalid.ctx.dicts info ρ₂ adtMap =
                          ((Unit → _root_.ITree.ITree (termE ⊕ₑ Eff) Unit) × (Unit → _root_.ITree.ITree (termE ⊕ₑ Eff) Unit)) := by
                        dsimp only [BackRegionClosure]
                        simp only [hyes_ni2, ↓reduceIte, BackSlotClosure, hpi2, hpo2, hmi2, hmo2]; rfl
                      have hc2_eq : cast h_inner_eq
                          (cast hc_adt_in (cast (mem_mode2_param_eq hvalid hadt memSwapPolySig gs callerOutlives) binds.a_args)).2 =
                          a_in_pair.2 :=
                        hc_pair.2.trans (by dsimp only [a_in_pair]; rw [cast_cast])
                      have hc1_eq : cast h_inner_eq
                          (cast hc_adt_in (cast (mem_mode2_param_eq hvalid hadt memSwapPolySig gs callerOutlives) binds.a_args)).1 =
                          a_in_pair.1 :=
                        hc_pair.1.trans (by dsimp only [a_in_pair]; rw [cast_cast])
                      exact mem_cast_triple_eq_of_heq h_tup_t h_bk_adt_eq hbk_type h_b0_t h_b1_t h_b2_t
                        (mem_cast_bk1_heq _ h_inner_eq
                          (cast hc_adt_in (cast (mem_mode2_param_eq hvalid hadt memSwapPolySig gs callerOutlives) binds.a_args)).2
                          a_in_pair.2 hc2_eq)
                        (mem_cast_bk1_heq _ h_inner_eq
                          (cast hc_adt_in (cast (mem_mode2_param_eq hvalid hadt memSwapPolySig gs callerOutlives) binds.a_args)).1
                          a_in_pair.1 hc1_eq)
                        (cast_heq h_b2_t.symm ((fun (_ : Unit) => (pure () : _root_.ITree.ITree (termE ⊕ₑ Eff) Unit)),
                                               (fun (_ : Unit) => (pure () : _root_.ITree.ITree (termE ⊕ₑ Eff) Unit))))
                  irevert Hwp; dsimp only; rw [hit_eq, wpWith_pure]; iintro Hwp
                  iapply threadWP_fupd
                  imod Hwp with Hψ_it
                  imodintro
                  irevert Hpts_x; rw [hty_ix]; iintro Hpts_x
                  irevert Hpts_y; rw [hty_iy]; iintro Hpts_y
                  let Φ_p := (aeneasMode2FnSpec MSpecs TermPost hvalid memSwapPolySig gs ntc callerOutlives
                    (fun a_args =>
                      cast (mem_mode2_itree_eq hvalid hadt memSwapPolySig gs callerOutlives)
                        (memSwapShrRefITree fd_poly fd_inst adtMap gs callerOutlives ρ₀ ρ₁ ρ₂ innerU
                          hreg_nr hty_nt hreg₀ hreg₁ hty₀ hne₀ hne₁ hne₂ hdiff₀₁ hdiff₀₂ hdiff₁₂ hbU hnoRegU
                          hvalid.ctx.tyCarriers hvalid.ctx.constVals hvalid.ctx.layouts hvalid.ctx.dicts
                          (cast (mem_mode2_param_eq hvalid hadt memSwapPolySig gs callerOutlives) a_args)))
                    binds opaqueSpec).Post γt
                  iapply (memSwapMode2_run_outer_core MSpecs TermPost func hargs_fn .Immutable
                    H_U.semInterp.resolvedTy.pointee hpt_U hpwf_U b_x b_y b_x2.place.ptr b_y2.place.ptr
                    pt0 pt1 hlay_ptr0 hlay_ptr1 hal_x hal_y dq_x2 dq_y2
                    γt F tid callers caller_fr nb ub caller_ret_ptr st up callee_fr ret_ptr arg_ptrs
                    callee_ret_ty hp (fun _ => binds.Ψ res_val) (pure ())
                    (by intro γt'; rw [wpWith_pure, mem_swap_itree, wpWith_pure])
                    Φ_p) $$ [Hcore] [Hclose_x2 Hclose_y2] Hpool Hpool_u [Hψ_it] Hpts_x Hpts_y Hinb_x_sz Hinb_y_sz Hal_x2 Hal_y2 Hret Hargs Hdst Hcont
                  · iintro %H_T %hsized %p_x %p_y %a_x %a_y %v_x %v_y %Ψ %hH_T
                    unfold lfn_wp live_fn_wp
                    iapply Hcore $$ %H_T %hsized %p_x %p_y %a_x %a_y %v_x %v_y %Ψ []
                    ipureintro; exact hH_T
                  · iintro %rv ⟨%hrv, Hpool_u', Hpts_x', Hpts_y', Hal_x2', Hal_y2', Hψ⟩
                    imodintro
                    ihave Hshr_x_rest := Hclose_x2 $$ Hal_x2'
                    ihave Hshr_y_rest := Hclose_y2 $$ Hal_y2'
                    ihave Hbx2_rest := (mem_shrHiPlace_congr_H_symm hHx2 γt b_x2.q b_x2.place b_x2.a_hi b_x2.w b_x2.u) $$ Hshr_x_rest
                    ihave Hby2_rest := (mem_shrHiPlace_congr_H_symm hHy2 γt b_y2.q b_y2.place b_y2.a_hi b_y2.w b_y2.u) $$ Hshr_y_rest
                    iunfold Φ_p
                    iunfold aeneasMode2FnSpec
                    iunfold aeneasSigFnSpec
                    dsimp only
                    iexists res_val, ({} : CallBindCursor T GF Eff pc), ({} : DagWirePreds T GF Eff pc hvalid.ctx)
                    isplitl [Hψ]; · iexact Hψ
                    isplitl [Hpool_u']; · iexact Hpool_u'
                    rw [show res_val = cast (by simp [hmut_true])
                        ((cast (by rw [hsig_out, PolyTyCtx.carrier_unit]) () : hvalid.ctx.carrier info.sig.output), bk_raw) from rfl,
                      ownCallRetAndBacks_true _ _ _ _ _ _ _ _ _ _ hmut_true]
                    isplitr [Hpts_x' Hpts_y' Hbx2_rest Hby2_rest]
                    · have hres_u : hvalid.env.resolve? .unit = some (unitHiTyRel pc) := by
                        dsimp only [HiTypeEnv.resolve?]; exact resolveSymHiTyRel?_unit hvalid.env
                      iapply (mem_ownCallRet_borrowFree hvalid.env hvalid.ctx hvalid.bridge opaqueSpec _ γt _ rv
                        .unit hsig_out hb_unit hres_u (fun _ => ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩) ()
                        ((hvalid.bridge.rel_unit hres_u _ ()).mpr trivial))
                      iapply (unitHiTyRel_hiOwnVal_iff pc γt () rv).mpr
                      ipureintro; exact hrv
                    isplitl [Hpts_x' Hpts_y']
                    · unfold BackTupleSpec
                      rw [backTupleSpecAux_triple_01_2 _ _ _ _ _ _ _ _ _ _ _ hdag_eq hno_ni0 hno_ni1 hyes_ni2]
                      have h_bk_tup :
                          BackClosureTuple Eff krate fd_inst hvalid.ctx.tyCarriers hvalid.ctx.constVals
                            hvalid.ctx.dicts info hvalid.ctx.adtMap =
                          (BackSlotClosure Eff krate fd_inst hvalid.ctx.tyCarriers hvalid.ctx.constVals hvalid.ctx.dicts
                              (mainInSlotTysAt info ρ₀) (mainOutSlotTysAt info ρ₀) hvalid.ctx.adtMap ×
                           BackSlotClosure Eff krate fd_inst hvalid.ctx.tyCarriers hvalid.ctx.constVals hvalid.ctx.dicts
                              (mainInSlotTysAt info ρ₁) (mainOutSlotTysAt info ρ₁) hvalid.ctx.adtMap ×
                           (BackSlotClosure Eff krate fd_inst hvalid.ctx.tyCarriers hvalid.ctx.constVals hvalid.ctx.dicts
                              (pipeInSlotTysAt info ρ₂) (pipeOutSlotTysAt info ρ₂) hvalid.ctx.adtMap ×
                            BackSlotClosure Eff krate fd_inst hvalid.ctx.tyCarriers hvalid.ctx.constVals hvalid.ctx.dicts
                              (mainInSlotTysAt info ρ₂) (mainOutSlotTysAt info ρ₂) hvalid.ctx.adtMap)) := by
                        dsimp only [BackClosureTuple]; rw [hdag_eq]; dsimp only [List.map, rightProdType, BackRegionClosure]
                        simp only [hno_ni0, hno_ni1, hyes_ni2, Bool.false_eq_true, ↓reduceIte]
                      have h_c0 :
                          (Unit → _root_.ITree.ITree (termE ⊕ₑ Eff) (hvalid.ctx.carrier innerU)) =
                          BackSlotClosure Eff krate fd_inst hvalid.ctx.tyCarriers hvalid.ctx.constVals hvalid.ctx.dicts
                            (mainInSlotTysAt info ρ₀) (mainOutSlotTysAt info ρ₀) hvalid.ctx.adtMap := by
                        dsimp only [BackSlotClosure]; rw [hmi0, hmo0]; dsimp only [List.map, rightProdType]; rw [h_adt_er]
                      have h_c1 :
                          (Unit → _root_.ITree.ITree (termE ⊕ₑ Eff) (hvalid.ctx.carrier innerU)) =
                          BackSlotClosure Eff krate fd_inst hvalid.ctx.tyCarriers hvalid.ctx.constVals hvalid.ctx.dicts
                            (mainInSlotTysAt info ρ₁) (mainOutSlotTysAt info ρ₁) hvalid.ctx.adtMap := by
                        dsimp only [BackSlotClosure]; rw [hmi1, hmo1]; dsimp only [List.map, rightProdType]; rw [h_adt_er]
                      have h_c2 :
                          ((Unit → _root_.ITree.ITree (termE ⊕ₑ Eff) Unit) × (Unit → _root_.ITree.ITree (termE ⊕ₑ Eff) Unit)) =
                          (BackSlotClosure Eff krate fd_inst hvalid.ctx.tyCarriers hvalid.ctx.constVals hvalid.ctx.dicts
                              (pipeInSlotTysAt info ρ₂) (pipeOutSlotTysAt info ρ₂) hvalid.ctx.adtMap ×
                           BackSlotClosure Eff krate fd_inst hvalid.ctx.tyCarriers hvalid.ctx.constVals hvalid.ctx.dicts
                              (mainInSlotTysAt info ρ₂) (mainOutSlotTysAt info ρ₂) hvalid.ctx.adtMap) := by
                        dsimp only [BackSlotClosure]; rw [hpi2, hpo2, hmi2, hmo2]; rfl
                      have h_bk_proj :
                          cast h_bk_tup bk_raw =
                            (cast h_c0 (fun (_ : Unit) => (_root_.Pure.pure a_in_pair.2 : _root_.ITree.ITree (termE ⊕ₑ Eff) (hvalid.ctx.carrier innerU))),
                             cast h_c1 (fun (_ : Unit) => (_root_.Pure.pure a_in_pair.1 : _root_.ITree.ITree (termE ⊕ₑ Eff) (hvalid.ctx.carrier innerU))),
                             cast h_c2 ((fun (_ : Unit) => (_root_.Pure.pure () : _root_.ITree.ITree (termE ⊕ₑ Eff) Unit)),
                                        (fun (_ : Unit) => (_root_.Pure.pure () : _root_.ITree.ITree (termE ⊕ₑ Eff) Unit)))) := by
                        dsimp only [bk_raw]; rw [cast_cast]
                        exact mem_cast_triple_01_2_proj (hbk_type.trans h_bk_tup) h_c0 h_c1 h_c2 _ _ _
                      have hc_swap := mem_cast_prod_compat
                        (B := hvalid.ctx.carrier (.ref ρ₀ (.ref ρ₂ innerU .Shared) .Mut))
                        (C := hvalid.ctx.carrier (.ref ρ₁ (.ref ρ₂ innerU .Shared) .Mut))
                        (D := hvalid.ctx.carrier innerU)
                        (E := hvalid.ctx.carrier innerU)
                        (by rw [hsig_in]; rfl)
                        (by rw [hsig_in]; simp [rightProdType, PolyTyCtx.carrier_ref])
                        ((hvalid.ctx.carrier_ref ρ₀ (.ref ρ₂ innerU .Shared) .Mut).trans
                          (hvalid.ctx.carrier_ref ρ₂ innerU .Shared))
                        ((hvalid.ctx.carrier_ref ρ₁ (.ref ρ₂ innerU .Shared) .Mut).trans
                          (hvalid.ctx.carrier_ref ρ₂ innerU .Shared))
                        binds.a_args
                      have hrel_y2_u : hvalid.bridge.rel innerU H_U hres_U a_in_pair.2 (hHy2 ▸ b_y2.a_hi) := by
                        have heq2 : cast (hvalid.ctx.carrier_ref ρ₂ innerU .Shared)
                            (cast (hvalid.ctx.carrier_ref ρ₁ (.ref ρ₂ innerU .Shared) .Mut)
                              (cast (by rw [hsig_in]; rfl :
                                rightProdType (info.sig.inputs.map hvalid.ctx.carrier) =
                                  (hvalid.ctx.carrier (.ref ρ₀ (.ref ρ₂ innerU .Shared) .Mut) ×
                                   hvalid.ctx.carrier (.ref ρ₁ (.ref ρ₂ innerU .Shared) .Mut))) binds.a_args).2) =
                            a_in_pair.2 := by
                          rw [cast_cast]; exact hc_swap.2
                        rwa [← heq2]
                      have hrel_x2_u : hvalid.bridge.rel innerU H_U hres_U a_in_pair.1 (hHx2 ▸ b_x2.a_hi) := by
                        have heq1 : cast (hvalid.ctx.carrier_ref ρ₂ innerU .Shared)
                            (cast (hvalid.ctx.carrier_ref ρ₀ (.ref ρ₂ innerU .Shared) .Mut)
                              (cast (by rw [hsig_in]; rfl :
                                rightProdType (info.sig.inputs.map hvalid.ctx.carrier) =
                                  (hvalid.ctx.carrier (.ref ρ₀ (.ref ρ₂ innerU .Shared) .Mut) ×
                                   hvalid.ctx.carrier (.ref ρ₁ (.ref ρ₂ innerU .Shared) .Mut))) binds.a_args).1) =
                            a_in_pair.1 := by
                          rw [cast_cast]; exact hc_swap.1
                        rwa [← heq1]
                      isplitl [Hpts_x']
                      · unfold MainBackClosureSpec
                        iintro %TermPost' %a_in %Ψ_back Hpool_b _ Hwp_back
                        let a_out0 : rightProdType ((mainOutSlotTysAt info ρ₀).map hvalid.ctx.carrier) :=
                          cast (by rw [hmo0]; simp [rightProdType]; exact h_adt_er.symm) a_in_pair.2
                        have hcl_eq : (cast h_bk_tup bk_raw).1 a_in = _root_.Pure.pure a_out0 := by
                          rw [h_bk_proj]
                          exact mem_cast_closure1_app h_c0 rfl (by rw [hmi0]; rfl)
                            (by rw [hmo0]; simp [rightProdType]; exact h_adt_er.symm) a_in_pair.2 a_in
                        irevert Hwp_back; rw [hcl_eq, wpWith_pure]; iintro Hwp_back
                        imod Hwp_back with Hψ_back; imodintro
                        iexists a_out0
                        isplitl [Hpool_b]; · iexact Hpool_b
                        isplitr [Hψ_back]
                        · have hunp0 : unpackRightProd hvalid.ctx (mainOutSlotTysAt info ρ₀) a_out0 =
                              [⟨innerU.eraseSlotTy, cast h_adt_er.symm a_in_pair.2⟩] := by
                            dsimp only [a_out0]
                            have h := mem_unpackRightProd_singleton_cast hvalid.ctx hmo0 (cast h_adt_er.symm a_in_pair.2)
                            rwa [cast_cast] at h
                          rw [hmut0_eq, hproj_nil ρ₀, hnest_nil ρ₀, hnest_proj_nil ρ₀, hunp0]
                          have hd1 : (info.sig.inputs.flatMap (SymTy.directMutSlotTysAt ρ₀)).length = 1 := by
                            rw [hsig_in]; simp [SymTy.directMutSlotTysAt.eq_def, hdiff₀₁.symm]
                          have hp0 : (info.sig.inputs.flatMap (SymTy.projMutSlotTysAt ρ₀)).length = 0 := by
                            rw [hsig_in, List.flatMap_cons, List.flatMap_cons, List.flatMap_nil]
                            rw [SymTy.projMutSlotTysAt.eq_def, SymTy.projMutSlotTysAt.eq_def]; simp
                          have hn0 : (if info.sig.nestedInnerRegions.contains ρ₀ then
                              info.sig.inputs.flatMap (SymTy.nestedMutInnerSlotsAt ρ₀) else []).length = 0 := by
                            rw [hno_ni0]; rfl
                          have hno0_orig : (if info.sig.nestedInnerRegions.contains ρ₀ then
                              info.sig.inputs.flatMap (SymTy.nestedMutOrigInnerTysAt ρ₀) else []) = [] := by
                            rw [hno_ni0]; rfl
                          iapply (ownMainSlotTuple_direct_singleton_mpr hvalid.env hvalid.ctx hvalid.bridge opaqueSpec
                            γt ρ₀ _ _ _ _ _ hd1 hp0 hn0 (mem_projMutOrigAdtTysAt_flatMap_nil hp0) hno0_orig
                            b_x innerU.eraseSlotTy (cast h_adt_er.symm a_in_pair.2)
                            (({} : DagWirePreds T GF Eff pc hvalid.ctx).mainOutWire ρ₀)
                            (fun r => binds.shrBinds r ++ ({} : CallBindCursor T GF Eff pc).shrBinds r)
                            ({} : DagWirePreds T GF Eff pc hvalid.ctx).nestedInTicket)
                          iapply (ownMutBindPlace_restore_shrRef hvalid.env hvalid.ctx hvalid.bridge γt b_x ρ₂ innerU
                            hbU hres_U hb_x_in hty_ix hal_x h_adt_er a_in_pair.2 b_y2 hHy2
                            (fun r => binds.shrBinds r ++ ({} : CallBindCursor T GF Eff pc).shrBinds r)
                            (by simp [hshr2_eq]) hrel_y2_u
                            ({} : DagWirePreds T GF Eff pc hvalid.ctx).nestedInTicket opaqueSpec)
                          isplitr; · iexact Haddr_x
                          isplitl [Hpts_x']; · iexact Hpts_x'
                          rw [hty_ix]; iexact Hinb_x
                        · iexact Hψ_back
                      isplitl [Hpts_y']
                      · unfold MainBackClosureSpec
                        iintro %TermPost' %a_in %Ψ_back Hpool_b _ Hwp_back
                        let a_out1 : rightProdType ((mainOutSlotTysAt info ρ₁).map hvalid.ctx.carrier) :=
                          cast (by rw [hmo1]; simp [rightProdType]; exact h_adt_er.symm) a_in_pair.1
                        have hcl_eq : (cast h_bk_tup bk_raw).2.1 a_in = _root_.Pure.pure a_out1 := by
                          rw [h_bk_proj]
                          exact mem_cast_closure1_app h_c1 rfl (by rw [hmi1]; rfl)
                            (by rw [hmo1]; simp [rightProdType]; exact h_adt_er.symm) a_in_pair.1 a_in
                        irevert Hwp_back; rw [hcl_eq, wpWith_pure]; iintro Hwp_back
                        imod Hwp_back with Hψ_back; imodintro
                        iexists a_out1
                        isplitl [Hpool_b]; · iexact Hpool_b
                        isplitr [Hψ_back]
                        · have hunp1 : unpackRightProd hvalid.ctx (mainOutSlotTysAt info ρ₁) a_out1 =
                              [⟨innerU.eraseSlotTy, cast h_adt_er.symm a_in_pair.1⟩] := by
                            dsimp only [a_out1]
                            have h := mem_unpackRightProd_singleton_cast hvalid.ctx hmo1 (cast h_adt_er.symm a_in_pair.1)
                            rwa [cast_cast] at h
                          rw [hmut1_eq, hproj_nil ρ₁, hnest_nil ρ₁, hnest_proj_nil ρ₁, hunp1]
                          have hd1 : (info.sig.inputs.flatMap (SymTy.directMutSlotTysAt ρ₁)).length = 1 := by
                            rw [hsig_in]; simp [SymTy.directMutSlotTysAt.eq_def, hdiff₀₁]
                          have hp0 : (info.sig.inputs.flatMap (SymTy.projMutSlotTysAt ρ₁)).length = 0 := by
                            rw [hsig_in, List.flatMap_cons, List.flatMap_cons, List.flatMap_nil]
                            rw [SymTy.projMutSlotTysAt.eq_def, SymTy.projMutSlotTysAt.eq_def]; simp
                          have hn0 : (if info.sig.nestedInnerRegions.contains ρ₁ then
                              info.sig.inputs.flatMap (SymTy.nestedMutInnerSlotsAt ρ₁) else []).length = 0 := by
                            rw [hno_ni1]; rfl
                          have hno1_orig : (if info.sig.nestedInnerRegions.contains ρ₁ then
                              info.sig.inputs.flatMap (SymTy.nestedMutOrigInnerTysAt ρ₁) else []) = [] := by
                            rw [hno_ni1]; rfl
                          iapply (ownMainSlotTuple_direct_singleton_mpr hvalid.env hvalid.ctx hvalid.bridge opaqueSpec
                            γt ρ₁ _ _ _ _ _ hd1 hp0 hn0 (mem_projMutOrigAdtTysAt_flatMap_nil hp0) hno1_orig
                            b_y innerU.eraseSlotTy (cast h_adt_er.symm a_in_pair.1)
                            (({} : DagWirePreds T GF Eff pc hvalid.ctx).mainOutWire ρ₁)
                            (fun r => binds.shrBinds r ++ ({} : CallBindCursor T GF Eff pc).shrBinds r)
                            ({} : DagWirePreds T GF Eff pc hvalid.ctx).nestedInTicket)
                          iapply (ownMutBindPlace_restore_shrRef hvalid.env hvalid.ctx hvalid.bridge γt b_y ρ₂ innerU
                            hbU hres_U hb_y_in hty_iy hal_y h_adt_er a_in_pair.1 b_x2 hHx2
                            (fun r => binds.shrBinds r ++ ({} : CallBindCursor T GF Eff pc).shrBinds r)
                            (by simp [hshr2_eq]) hrel_x2_u
                            ({} : DagWirePreds T GF Eff pc hvalid.ctx).nestedInTicket opaqueSpec)
                          isplitr; · iexact Haddr_y
                          isplitl [Hpts_y']; · iexact Hpts_y'
                          rw [hty_iy]; iexact Hinb_y
                        · iexact Hψ_back
                      have h_unp_nil : ∀ {ms : List SymTy} (hm : ms = []),
                          unpackRightProd hvalid.ctx ms (cast (by rw [hm]; rfl) ()) = [] := by
                        intro ms hm; subst hm; rfl
                      isplitr
                      · unfold PipeBackClosureSpec
                        iintro %TermPost' %a_in %Ψ_pipe Hpool_b _ _ Hwp_pipe
                        let a_out_p : rightProdType ((pipeOutSlotTysAt info ρ₂).map hvalid.ctx.carrier) :=
                          cast (by rw [hpo2]; rfl) ()
                        have hcl_eq : (cast h_bk_tup bk_raw).2.2.1 a_in = _root_.Pure.pure a_out_p := by
                          rw [h_bk_proj]
                          exact mem_cast_closure2_app_1 h_c2 rfl (by rw [hpi2]; rfl) (by rw [hpo2]; rfl)
                            (by rw [hmi2]; rfl) (by rw [hmo2]; rfl) () () a_in
                        irevert Hwp_pipe; rw [hcl_eq, wpWith_pure]; iintro Hwp_pipe
                        imod Hwp_pipe with Hψ_pipe; imodintro
                        iexists a_out_p
                        isplitl [Hpool_b]; · iexact Hpool_b
                        have hout_nest_orig : info.sig.output.nestedMutOrigInnerTysAt ρ₂ = [] := by
                          rw [hsig_out, SymTy.nestedMutOrigInnerTysAt.eq_def]; rfl
                        isplitr [Hψ_pipe]
                        · dsimp only [a_out_p]
                          rw [hout_nest_orig, h_unp_nil hpo2]
                          simp only [List.take_nil, OwnPipeOutNestedSlots]; itrivial
                        isplitr [Hψ_pipe]
                        · dsimp only [a_out_p]
                          rw [h_unp_nil hpo2]; simp only [List.drop_nil]
                          iapply (BigSepL.bigSepL_nil (PROP := IProp GF)).mpr; itrivial
                        · iexact Hψ_pipe
                      · unfold MainBackClosureSpec
                        iintro %TermPost' %a_in %Ψ_back Hpool_b _ Hwp_back
                        let a_out_m : rightProdType ((mainOutSlotTysAt info ρ₂).map hvalid.ctx.carrier) :=
                          cast (by rw [hmo2]; rfl) ()
                        have hcl_eq : (cast h_bk_tup bk_raw).2.2.2 a_in = _root_.Pure.pure a_out_m := by
                          rw [h_bk_proj]
                          exact mem_cast_closure2_app_2 h_c2 rfl (by rw [hpi2]; rfl) (by rw [hpo2]; rfl)
                            (by rw [hmi2]; rfl) (by rw [hmo2]; rfl) () () a_in
                        irevert Hwp_back; rw [hcl_eq, wpWith_pure]; iintro Hwp_back
                        imod Hwp_back with Hψ_back; imodintro
                        iexists a_out_m
                        isplitl [Hpool_b]; · iexact Hpool_b
                        isplitr [Hψ_back]
                        · have hp0_2 : (info.sig.inputs.flatMap (SymTy.projMutSlotTysAt ρ₂)).length = 0 := by
                            rw [hsig_in, List.flatMap_cons, List.flatMap_cons, List.flatMap_nil]
                            rw [SymTy.projMutSlotTysAt.eq_def, SymTy.projMutSlotTysAt.eq_def]; simp
                          have hn0_2 : (info.sig.inputs.flatMap (SymTy.nestedMutInnerSlotsAt ρ₂)).length = 0 := by
                            have hgb_s : (SymTy.ref ρ₂ innerU .Shared).giveBackSlotTy? [ρ₂] = none := by
                              rw [SymTy.giveBackSlotTy?.eq_def]
                            rw [hsig_in, List.flatMap_cons, List.flatMap_cons, List.flatMap_nil]
                            rw [SymTy.nestedMutInnerSlotsAt.eq_def, SymTy.nestedMutInnerSlotsAt.eq_def]
                            simp [hgb_s]
                          have hno2_orig : (if info.sig.nestedInnerRegions.contains ρ₂ then
                              info.sig.inputs.flatMap (SymTy.nestedMutOrigInnerTysAt ρ₂) else []) = [] := by
                            rw [hyes_ni2]; simp [mem_nestedMutOrigInnerTysAt_flatMap_nil hn0_2]
                          unfold OwnMainSlotTuple
                          dsimp only [a_out_m]
                          rw [hmut2_eq, hproj_nil ρ₂, hnest_nil ρ₂, hnest_proj_nil ρ₂,
                              mem_projMutOrigAdtTysAt_flatMap_nil hp0_2, hno2_orig, h_unp_nil hmo2]
                          simp only [List.take_nil, List.drop_nil, OwnMutBindSlotsExact,
                            OwnProjAdtSlotsExact, OwnNestedMutSlotsExact]
                          isplitr; · itrivial
                          isplitr; · itrivial
                          isplitr; · itrivial
                          iapply (BigSepL.bigSepL_nil (PROP := IProp GF)).mpr; itrivial
                        · iexact Hψ_back
                    · iapply (ShrReturnWands_of_noCompound binds {} γt (fun r _ => hcomp_nil r))
                      rw [hact_eq]
                      iapply (BigSepL.bigSepL_cons (PROP := IProp GF)).mpr
                      isplitr
                      · iintro _; rw [hshr_nil ρ₀ (Or.inl rfl)]; iapply (BigSepL.bigSepL_nil (PROP := IProp GF)).mpr; itrivial
                      · iapply (BigSepL.bigSepL_cons (PROP := IProp GF)).mpr
                        isplitr
                        · iintro _; rw [hshr_nil ρ₁ (Or.inr rfl)]; iapply (BigSepL.bigSepL_nil (PROP := IProp GF)).mpr; itrivial
                        · iapply (BigSepL.bigSepL_singleton (PROP := IProp GF)).mpr
                          iintro _; rw [hshr2_eq]
                          iapply (BigSepL.bigSepL_cons (PROP := IProp GF)).mpr
                          isplitl [Hbx2_rest]
                          · isplitr; · iexact Haddr_x2
                            iexact Hbx2_rest
                          · iapply (BigSepL.bigSepL_singleton (PROP := IProp GF)).mpr
                            isplitr; · iexact Haddr_y2
                            iexact Hby2_rest
                  · rw [wpWith_pure]; imodintro; iexact Hψ_it

/-- `ShrCopy`-backed `core::mem::swap<&'2 U>` convenience specialization (`OwnStateSpecs.aeneasMode2FnSpec`). -/
theorem memSwap_shrRef_mode2FnSpec_of_shrCopy
    {krate : Crate} {fd_poly fd_inst : FunDecl} {adtMap : AdtCarrierMap} {aliasFuel : Nat}
    {l1Env : CrateL1Env Eff krate fd_inst adtMap aliasFuel}
    (MSpecs : LLBCThreadId → MagicSpecs GF Eff) (TermPost : TerminationInfo → IProp GF)
    (hvalid : ValidHiInst T GF Eff pc krate fd_inst adtMap aliasFuel l1Env)
    (hadt : hvalid.ctx.adtMap = adtMap)
    (gs : Gen.GenSubst) (callerOutlives : List (RegionVar × RegionVar))
    (ρ₀ ρ₁ ρ₂ : RegionVar) (innerU : SymTy) (H_U : HiTyRel T GF Eff pc)
    (hreg_nr : 2 ≤ gs.numRegions) (hty_nt : 1 ≤ gs.numTypes)
    (hreg₀ : gs.regSubst 0 = ρ₀) (hreg₁ : gs.regSubst 1 = ρ₁)
    (hty₀ : gs.tySubst 0 = .ref ρ₂ innerU .Shared)
    (hne₀ : ρ₀ ≠ .erased) (hne₁ : ρ₁ ≠ .erased) (hne₂ : ρ₂ ≠ .erased)
    (hdiff₀₁ : ρ₀ ≠ ρ₁) (hdiff₀₂ : ρ₀ ≠ ρ₂) (hdiff₁₂ : ρ₁ ≠ ρ₂)
    (hbU : innerU.hasBorrows = false) (hnoRegU : innerU.hasNoRegions = true)
    (hres_U : hvalid.env.resolve? innerU = some H_U)
    (hsized_U : H_U.semInterp.resolvedTy.pointee.layout.isSized = true)
    (hShrCopy : IsShrCopyInterp pc H_U.semInterp)
    (binds : AeneasCallBinds T GF Eff pc hvalid.ctx
      (mode2SigInfo memSwapPolySig gs fd_poly.generics.numTraitClauses callerOutlives))
    (func : Function) (hargs_fn : ∃ a0 a1, func.args = [a0, a1])
    (opaqueSpec : OpaqueBorrowAdtSpec T GF Eff pc := OpaqueBorrowAdtSpec.empty) :
    (∀ (H_T : HiTyRel T GF Eff pc) (hsized : H_T.semInterp.resolvedTy.pointee.layout.isSized = true)
        (p_x p_y : MrPlace) (a_x a_y : H_T.HiTy) (v_x v_y : LLBCVal)
        (Ψ : Unit × H_T.HiTy × H_T.HiTy → IProp GF),
      ⌜H_T.semInterp.resolvedTy.ty = .Ptr (.Ref .Immutable H_U.semInterp.resolvedTy.pointee) ∧
        H_T.semInterp.resolvedTy.pointee = (safeRefResolvedTy T .Immutable H_U.semInterp.resolvedTy.pointee).pointee⌝ -∗
      lfn_wp pc TermPost func (memSwapLFnSpec MSpecs TermPost H_T hsized p_x p_y a_x a_y v_x v_y Ψ)) ⊢@{IProp GF}
      lfn_wp pc TermPost func
        (aeneasMode2FnSpec MSpecs TermPost hvalid memSwapPolySig gs fd_poly.generics.numTraitClauses
          callerOutlives
          (fun a_args =>
            cast (mem_mode2_itree_eq hvalid hadt memSwapPolySig gs callerOutlives)
              (memSwapShrRefITree fd_poly fd_inst adtMap gs callerOutlives ρ₀ ρ₁ ρ₂ innerU
                hreg_nr hty_nt hreg₀ hreg₁ hty₀ hne₀ hne₁ hne₂ hdiff₀₁ hdiff₀₂ hdiff₁₂ hbU hnoRegU
                hvalid.ctx.tyCarriers hvalid.ctx.constVals hvalid.ctx.layouts hvalid.ctx.dicts
                (cast (mem_mode2_param_eq hvalid hadt memSwapPolySig gs callerOutlives) a_args)))
          binds opaqueSpec) :=
  memSwap_shrRef_mode2FnSpec_of_core MSpecs TermPost hvalid hadt gs callerOutlives ρ₀ ρ₁ ρ₂ innerU H_U
    hreg_nr hty_nt hreg₀ hreg₁ hty₀ hne₀ hne₁ hne₂ hdiff₀₁ hdiff₀₂ hdiff₁₂ hbU hnoRegU hres_U
    hsized_U (elemShrInboundsAcc_of_shrCopy H_U hsized_U hShrCopy) binds func hargs_fn opaqueSpec

/-- Canonical `CrateMode2FnEntry` builder for `core::mem::swap<&'2 U>`. -/
noncomputable def mkMemSwapShrRefMode2Entry {krate : Crate}
    (polyFunId : FunDeclId) (fd_poly fd_inst : FunDecl)
    (adtMap : AdtCarrierMap) (gs : Gen.GenSubst) (callerOutlives : List (RegionVar × RegionVar))
    (fnName : FnName) (ρ₀ ρ₁ ρ₂ : RegionVar) (innerU : SymTy)
    (hreg_nr : 2 ≤ gs.numRegions) (hty_nt : 1 ≤ gs.numTypes)
    (hreg₀ : gs.regSubst 0 = ρ₀) (hreg₁ : gs.regSubst 1 = ρ₁)
    (hty₀ : gs.tySubst 0 = .ref ρ₂ innerU .Shared)
    (hne₀ : ρ₀ ≠ .erased) (hne₁ : ρ₁ ≠ .erased) (hne₂ : ρ₂ ≠ .erased)
    (hdiff₀₁ : ρ₀ ≠ ρ₁) (hdiff₀₂ : ρ₀ ≠ ρ₂) (hdiff₁₂ : ρ₁ ≠ ρ₂)
    (hbU : innerU.hasBorrows = false) (hnoRegU : innerU.hasNoRegions = true)
    (aliasFuel : Nat := 64) (l1Env : CrateL1Env Eff krate fd_inst adtMap aliasFuel := {}) :
    CrateMode2FnEntry Eff krate where
  polyFunId      := polyFunId
  fd_poly        := fd_poly
  fd_inst        := fd_inst
  adtMap         := adtMap
  aliasFuel      := aliasFuel
  l1Env          := l1Env
  sig_poly       := memSwapPolySig
  gs             := gs
  callerOutlives := callerOutlives
  fnName         := fnName
  fModel         := memSwapShrRefITree fd_poly fd_inst adtMap gs callerOutlives ρ₀ ρ₁ ρ₂ innerU
    hreg_nr hty_nt hreg₀ hreg₁ hty₀ hne₀ hne₁ hne₂ hdiff₀₁ hdiff₀₂ hdiff₁₂ hbU hnoRegU

/-- Soundness proof discharging `CrateFnSpecsCharon_loeb`'s `mode2Fns` obligation for `mkMemSwapShrRefMode2Entry`. -/
theorem mkMemSwapShrRefMode2Entry_sound {krate : Crate}
    (sglob : StaticGlobalEnv T GF Eff pc) (tbl : MonoTables)
    (TermPost : TerminationInfo → IProp GF) (MSpecs : LLBCThreadId → MagicSpecs GF Eff)
    (fnEnv : CrateFnEnv T GF Eff pc krate)
    (polyFunId : FunDeclId) (fd_poly fd_inst : FunDecl)
    (adtMap : AdtCarrierMap) (gs : Gen.GenSubst) (callerOutlives : List (RegionVar × RegionVar))
    (fnName : FnName) (ρ₀ ρ₁ ρ₂ : RegionVar) (innerU : SymTy)
    (hreg_nr : 2 ≤ gs.numRegions) (hty_nt : 1 ≤ gs.numTypes)
    (hreg₀ : gs.regSubst 0 = ρ₀) (hreg₁ : gs.regSubst 1 = ρ₁)
    (hty₀ : gs.tySubst 0 = .ref ρ₂ innerU .Shared)
    (hne₀ : ρ₀ ≠ .erased) (hne₁ : ρ₁ ≠ .erased) (hne₂ : ρ₂ ≠ .erased)
    (hdiff₀₁ : ρ₀ ≠ ρ₁) (hdiff₀₂ : ρ₀ ≠ ρ₂) (hdiff₁₂ : ρ₁ ≠ ρ₂)
    (hbU : innerU.hasBorrows = false) (hnoRegU : innerU.hasNoRegions = true)
    (aliasFuel : Nat := 64) (l1Env : CrateL1Env Eff krate fd_inst adtMap aliasFuel := {})
    (hCore :
      sglob.inv ∗ □ ▷ CrateFnSpecsCharon pc tbl TermPost MSpecs krate fnEnv ⊢@{IProp GF}
        ∀ (hvalid : ValidHiInst T GF Eff pc krate fd_inst adtMap aliasFuel l1Env)
          (mfn : Function) (H_U H_T : HiTyRel T GF Eff pc)
          (hsized : H_T.semInterp.resolvedTy.pointee.layout.isSized = true)
          (p_x p_y : MrPlace) (a_x a_y : H_T.HiTy) (v_x v_y : LLBCVal)
          (Ψ : Unit × H_T.HiTy × H_T.HiTy → IProp GF),
          ⌜pc.env.prog.functions.get fnName = some mfn ∧
            hvalid.env.resolve? innerU = some H_U ∧
            H_T.semInterp.resolvedTy.ty = .Ptr (.Ref .Immutable H_U.semInterp.resolvedTy.pointee) ∧
            H_T.semInterp.resolvedTy.pointee = (safeRefResolvedTy T .Immutable H_U.semInterp.resolvedTy.pointee).pointee⌝ -∗
          lfn_wp pc TermPost mfn (memSwapLFnSpec MSpecs TermPost H_T hsized p_x p_y a_x a_y v_x v_y Ψ))
    (hResolved :
      ∀ (hvalid : ValidHiInst T GF Eff pc krate fd_inst adtMap aliasFuel l1Env)
        (_hadt : hvalid.ctx.adtMap = adtMap) (mfn : Function),
        pc.env.prog.functions.get fnName = some mfn →
        ∃ (H_U : HiTyRel T GF Eff pc) (hsized_U : H_U.semInterp.resolvedTy.pointee.layout.isSized = true)
          (a0 a1 : LocalName),
          hvalid.env.resolve? innerU = some H_U ∧
          ElemShrInboundsAcc H_U hsized_U ∧
          mfn.args = [a0, a1]) :
    let e := mkMemSwapShrRefMode2Entry (Eff := Eff) polyFunId fd_poly fd_inst adtMap gs callerOutlives
      fnName ρ₀ ρ₁ ρ₂ innerU hreg_nr hty_nt hreg₀ hreg₁ hty₀ hne₀ hne₁ hne₂ hdiff₀₁ hdiff₀₂ hdiff₁₂
      hbU hnoRegU aliasFuel l1Env
    sglob.inv ∗ □ ▷ CrateFnSpecsCharon pc tbl TermPost MSpecs krate fnEnv ⊢@{IProp GF}
      ∀ (hvalid : ValidHiInst T GF Eff pc krate e.fd_inst e.adtMap e.aliasFuel e.l1Env)
        (hadt : hvalid.ctx.adtMap = e.adtMap) (mfn : Function)
        (binds : AeneasCallBinds T GF Eff pc hvalid.ctx
          (mode2SigInfo e.sig_poly e.gs e.fd_poly.generics.numTraitClauses e.callerOutlives)),
        ⌜pc.env.prog.functions.get e.fnName = some mfn⌝ -∗
        lfn_wp pc TermPost mfn
          (aeneasMode2FnSpec MSpecs TermPost hvalid e.sig_poly e.gs e.fd_poly.generics.numTraitClauses
            e.callerOutlives (e.evalWith pc hvalid hadt) binds fnEnv.opaqueSpec) := by
  intro e
  dsimp only [e, mkMemSwapShrRefMode2Entry, CrateMode2FnEntry.evalWith]
  iintro ⟨#Hsglob, #Hspecs⟩ %hvalid %hadt %mfn %binds %hfn
  obtain ⟨H_U, hsized_U, a0, a1, hres_U, hElemInb, hargs_fn⟩ := hResolved hvalid hadt mfn hfn
  iapply (memSwap_shrRef_mode2FnSpec_of_core MSpecs TermPost hvalid hadt gs callerOutlives
    ρ₀ ρ₁ ρ₂ innerU H_U hreg_nr hty_nt hreg₀ hreg₁ hty₀ hne₀ hne₁ hne₂ hdiff₀₁ hdiff₀₂ hdiff₁₂
    hbU hnoRegU hres_U hsized_U hElemInb binds mfn ⟨a0, a1, hargs_fn⟩ fnEnv.opaqueSpec)
  iintro %H_T %hsized %p_x %p_y %a_x %a_y %v_x %v_y %Ψ ⟨%hH_ty, %hH_pt⟩
  ihave Hc := hCore $$ [Hsglob Hspecs]
  · isplitr; · iexact Hsglob
    iexact Hspecs
  iapply Hc $$ %hvalid %mfn %H_U %H_T %hsized %p_x %p_y %a_x %a_y %v_x %v_y %Ψ []
  ipureintro; exact ⟨hfn, hres_U, hH_ty, hH_pt⟩

end MemSwapMode2

end Aeneas.Stdlib
