import Proofs.MiniRust.Iris.LangWP

/-! # Weakest-Precondition Rules for Remaining Intrinsics & `Unreachable` (Milestone 6B)

Provides `IrisITree` weakest-precondition rules (`WPi ... @> langH T SpawnOblig TermPost; ...`) for:
1. `Terminator.Unreachable`: `iwp_evalTerminator_unreachable`, `iwp_evalTerminator_unreachable_of`,
   and `iwp_stepLang_unreachable_singleton`.
2. `IntrinsicOp.Abort`: `iwp_evalIntrinsic_abort` and `iwp_evalTerminator_intrinsic_abort`.
3. `IntrinsicOp.Assume`: `iwp_evalIntrinsic_assume` and `iwp_evalIntrinsic_assume_bool`.
4. `IntrinsicOp.RawEq`: `iwp_evalIntrinsic_rawEq` (with fractional `dq1`, `dq2` slices of `.Init` bytes,
   covering both non-zero and zero sizes) and `iwp_evalIntrinsic_rawEq_zst`.
5. `IntrinsicOp.PointerWithExposedProvenance`: `iwp_evalIntrinsic_ptrWithExposedProvenance`,
   `iwp_evalIntrinsic_ptrWithExposedProvenance_none`, and
   `iwp_evalIntrinsic_ptrWithExposedProvenance_exposed`.
-/

namespace MiniRust.Iris

open _root_.Iris _root_.Iris.BI _root_.Iris.OFE _root_.Iris.Std _root_.Iris.ProofMode
open _root_.IrisITree
open Specr MiniRust

/-! ## Pure Operational Reduction Helpers -/

section ReductionHelpers

private theorem size_beq_refl (s : Size) : (s == s) = true := by
  cases s; simp [BEq.beq, instBEqSize.beq]

private theorem align_beq_refl (a : Align) : (a == a) = true := by
  cases a; simp [BEq.beq, instBEqAlign.beq]

private theorem traitName_beq_refl (t : TraitName) : (t == t) = true := by
  cases t with | mk r => cases r with | mk u =>
  change (u == u) = true
  exact beq_self_eq_true u

private theorem option_align_beq_refl (o : Option Align) : (o == o) = true := by
  cases o with
  | none => rfl
  | some a =>
    change (a == a) = true
    exact align_beq_refl a

private theorem tupleHeadLayout_beq_refl (l : TupleHeadLayout) : (l == l) = true := by
  cases l with | mk e a p =>
  change instBEqTupleHeadLayout.beq ⟨e, a, p⟩ ⟨e, a, p⟩ = true
  unfold instBEqTupleHeadLayout.beq
  have he : (e == e) = true := size_beq_refl e
  have ha : (a == a) = true := align_beq_refl a
  have hp : (p == p) = true := option_align_beq_refl p
  simp [he, ha, hp]

private theorem layoutStrategy_beq_refl (l : LayoutStrategy) : (l == l) = true := by
  induction l with
  | Sized s a =>
    change (s == s && a == a) = true
    rw [size_beq_refl s, align_beq_refl a]
  | Slice s a =>
    change (s == s && a == a) = true
    rw [size_beq_refl s, align_beq_refl a]
  | TraitObject tn =>
    change (tn == tn) = true
    exact traitName_beq_refl tn
  | Tuple h t ih =>
    change (h == h && t == t) = true
    rw [tupleHeadLayout_beq_refl h, ih]

private theorem offsetSizeList_beq_refl (xs : List (Offset × Size)) : (xs == xs) = true := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    rcases x with ⟨o, s⟩
    change ((o == o && s == s) && xs == xs) = true
    rw [size_beq_refl o, size_beq_refl s, ih]; rfl

private theorem unsafeCellStrategy_beq_refl (u : UnsafeCellStrategy) : (u == u) = true := by
  induction u with
  | Sized cs =>
    change (cs == cs) = true
    exact offsetSizeList_beq_refl cs
  | Slice cs =>
    change (cs == cs) = true
    exact offsetSizeList_beq_refl cs
  | TraitObject => rfl
  | Tuple h t ih =>
    change (h == h && t == t) = true
    rw [offsetSizeList_beq_refl h, ih]

private theorem pointeeInfo_beq_refl (p : PointeeInfo) : (p == p) = true := by
  cases p with | mk lay inh uc fr un =>
  change instBEqPointeeInfo.beq ⟨lay, inh, uc, fr, un⟩ ⟨lay, inh, uc, fr, un⟩ = true
  unfold instBEqPointeeInfo.beq
  have h1 : (lay == lay) = true := layoutStrategy_beq_refl lay
  have h2 : (uc == uc) = true := unsafeCellStrategy_beq_refl uc
  simp [h1, h2]

private theorem ptrType_beq_refl (p : PtrType) : (p == p) = true := by
  cases p with
  | Ref m pt =>
    have hm : (m == m) = true := by cases m <;> rfl
    change (m == m && pt == pt) = true
    rw [hm, pointeeInfo_beq_refl pt]
  | Box pt =>
    change (pt == pt) = true
    exact pointeeInfo_beq_refl pt
  | Raw mk =>
    have hmk : (mk == mk) = true := by
      cases mk with
      | None | ElementCount => rfl
      | VTablePointer tn => change (tn == tn) = true; exact traitName_beq_refl tn
    change (mk == mk) = true
    exact hmk
  | FnPtr => rfl
  | VTablePtr tn =>
    change (tn == tn) = true
    exact traitName_beq_refl tn

private theorem evalIntrinsicLang_abort {M : Type} [inst : Memory M]
    (self : Thread M) (env : GlobalEnv M)
    (args : SpecList (Value inst.Provenance × Ty)) (ret_ty : Ty) :
    (self.evalIntrinsicLang env .Abort args ret_ty).run = .ret (.error .Abort) := by
  unfold Thread.evalIntrinsicLang GlobalEnv.evalSharedIntrinsicLang
  rfl

private theorem evalIntrinsicLang_assume {M : Type} [inst : Memory M]
    (self : Thread M) (env : GlobalEnv M) (b : Bool) (argTy : Ty)
    (hb : b = true) :
    self.evalIntrinsicLang env .Assume [(.Bool b, argTy)] unitTy = pure (unitValue, self) := by
  subst hb
  unfold Thread.evalIntrinsicLang GlobalEnv.evalSharedIntrinsicLang
  have hunit : (unitTy == unitTy) = true := by
    simp [BEq.beq, unitTy]; unfold Ty.beq; simp [Ty.beqFields, Ty.beqOpt]; rfl
  simp [SpecList.len, SpecList.indexAtM, assertM, Option.unwrapM, bne, hunit]

private theorem evalIntrinsicLang_pointerWithExposedProvenance {M : Type} [inst : Memory M]
    (self : Thread M) (env : GlobalEnv M)
    (addr : Int) (argTy : Ty) (ret_ptr_ty : PtrType)
    (hmeta : ret_ptr_ty.metaKind = .None) :
    self.evalIntrinsicLang env .PointerWithExposedProvenance [(.Int addr, argTy)] (.Ptr ret_ptr_ty) = (do
      let ptr ← triggerCast (.int2ptr addr)
      return (.Ptr (ptr.widen none), self)) := by
  unfold Thread.evalIntrinsicLang GlobalEnv.evalSharedIntrinsicLang
  simp [SpecList.len, SpecList.indexAtM, assertM, Option.unwrapM, hmeta, bne]
  rfl

private theorem evalIntrinsicLang_rawEq {M : Type} [inst : Memory M]
    (self : Thread M) (env : GlobalEnv M)
    (leftPtr rightPtr : Pointer inst.Provenance)
    (mutbl : Mutability) (pointee : PointeeInfo) (size : Size) (align : Align)
    (hlay : pointee.layout = .Sized size align) :
    self.evalIntrinsicLang env .RawEq
      [(.Ptr leftPtr, .Ptr (.Ref mutbl pointee)), (.Ptr rightPtr, .Ptr (.Ref mutbl pointee))] .Bool = (do
      let left_bytes ← triggerMem (.load leftPtr.thin_pointer size align .None)
      let some left_data := left_bytes.mapM AbstractByte.data
        | throwUb "invalid argument to `RawEq` intrinsic: byte is uninitialized"
      let right_bytes ← triggerMem (.load rightPtr.thin_pointer size align .None)
      let some right_data := right_bytes.mapM AbstractByte.data
        | throwUb "invalid argument to `RawEq` intrinsic: byte is uninitialized"
      return (.Bool (left_data == right_data), self)) := by
  unfold Thread.evalIntrinsicLang GlobalEnv.evalSharedIntrinsicLang GlobalEnv.loadRawDataLang
  dsimp only
  have hbool : (Ty.Bool == Ty.Bool) = true := by
    simp [BEq.beq]; unfold Ty.beq; rfl
  have hptr : (Ty.Ptr (.Ref mutbl pointee) == Ty.Ptr (.Ref mutbl pointee)) = true := by
    simp [BEq.beq]; unfold Ty.beq; exact ptrType_beq_refl (.Ref mutbl pointee)
  have hlen2 : (SpecList.len [(Value.Ptr leftPtr, Ty.Ptr (.Ref mutbl pointee)),
      (Value.Ptr rightPtr, Ty.Ptr (.Ref mutbl pointee))] == 2) = true := rfl
  have hidx0 : (liftM (SpecList.indexAtM [(Value.Ptr leftPtr, Ty.Ptr (.Ref mutbl pointee)),
      (Value.Ptr rightPtr, Ty.Ptr (.Ref mutbl pointee))] 0) :
      LangStepM M (Value inst.Provenance × Ty)) =
      pure (Value.Ptr leftPtr, Ty.Ptr (.Ref mutbl pointee)) := by
    simp [SpecList.indexAtM, assertM, Option.unwrapM]
  have hidx1 : (liftM (SpecList.indexAtM [(Value.Ptr leftPtr, Ty.Ptr (.Ref mutbl pointee)),
      (Value.Ptr rightPtr, Ty.Ptr (.Ref mutbl pointee))] 1) :
      LangStepM M (Value inst.Provenance × Ty)) =
      pure (Value.Ptr rightPtr, Ty.Ptr (.Ref mutbl pointee)) := by
    simp [SpecList.indexAtM, assertM, Option.unwrapM]
  simp only [bne, hlen2, Bool.not_true, Bool.false_eq_true, ↓reduceIte, hbool, hidx0, pure_bind,
    hidx1, hptr, hlay, bind_assoc]
  congr 1
  funext left_bytes
  cases h : left_bytes.mapM AbstractByte.data with
  | none =>
    simp only [throwUb, throw, throwThe, MonadExceptOf.throw, Bind.bind, ExceptT.bind, ExceptT.mk]
    rfl
  | some left_data =>
    simp only [pure_bind]
    congr 1
    funext right_bytes
    cases right_bytes.mapM AbstractByte.data with
    | none =>
      simp only [throwUb, throw, throwThe, MonadExceptOf.throw, Bind.bind, ExceptT.bind, ExceptT.mk]
      rfl
    | some right_data =>
      simp only [pure_bind]

end ReductionHelpers

/-! ## 1. `Unreachable` Terminator -/

section UnreachableWP

/-- Exfalso rule for `Terminator.Unreachable` (`evalTerminatorLang`). -/
theorem iwp_evalTerminator_unreachable {T : Type} [Target T]
    {hlc : HasLC} {GF : BundledGFunctors}
    [InvGS_gen hlc GF] [BasicMemGS T GF] [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF]
    (SpawnOblig : ThreadId → Thread (BasicMem T) → IProp GF)
    (TermPost : TerminationInfo → IProp GF) (tid : ThreadId) {Ms : CoPset}
    (self : Thread (BasicMem T)) (env : GlobalEnv (BasicMem T))
    (Φ : Thread (BasicMem T) → IProp GF) :
    iprop(False) ⊢
      WPi (embedLangStep tid (self.evalTerminatorLang env .Unreachable).run) @>
        langH T SpawnOblig TermPost; Ms {{ Φ }} :=
  BI.false_elim

/-- Exfalso rule for `Terminator.Unreachable` framed with an arbitrary precondition `P ⊢ False`. -/
theorem iwp_evalTerminator_unreachable_of {T : Type} [Target T]
    {hlc : HasLC} {GF : BundledGFunctors}
    [InvGS_gen hlc GF] [BasicMemGS T GF] [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF]
    (SpawnOblig : ThreadId → Thread (BasicMem T) → IProp GF)
    (TermPost : TerminationInfo → IProp GF) (tid : ThreadId) {Ms : CoPset}
    (self : Thread (BasicMem T)) (env : GlobalEnv (BasicMem T))
    (Φ : Thread (BasicMem T) → IProp GF) (P : IProp GF)
    (hfalse : P ⊢ iprop(False)) :
    P ⊢
      WPi (embedLangStep tid (self.evalTerminatorLang env .Unreachable).run) @>
        langH T SpawnOblig TermPost; Ms {{ Φ }} :=
  hfalse.trans (iwp_evalTerminator_unreachable SpawnOblig TermPost tid self env Φ)

/-- `stepLang`-friendly exfalso rule for a singleton-stack block ending in `Terminator.Unreachable`. -/
theorem iwp_stepLang_unreachable_singleton {T : Type} [Target T]
    {hlc : HasLC} {GF : BundledGFunctors}
    [InvGS_gen hlc GF] [BasicMemGS T GF] [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF]
    (SpawnOblig : ThreadId → Thread (BasicMem T) → IProp GF)
    (TermPost : TerminationInfo → IProp GF) (tid : ThreadId) {Ms : CoPset}
    (fr : StackFrame (BasicMem T)) (st : ThreadState)
    (up : SpecList (ThinPointer (BasicProvenance Unit)))
    (env : GlobalEnv (BasicMem T)) (blk : BasicBlock)
    (hblk : fr.func.blocks.get fr.next_block = some blk)
    (heq : (fr.next_stmt == blk.statements.len) = true)
    (hterm : blk.terminator = .Unreachable)
    (Φ : Thread (BasicMem T) → IProp GF) :
    iprop(False) ⊢
      WPi (embedLangStep tid
        (({ stack := [fr], state := st, unwind_payloads := up } : Thread (BasicMem T)).stepLang env).run) @>
        langH T SpawnOblig TermPost; Ms {{ Φ }} := by
  refine iwp_stepLang_terminator_singleton SpawnOblig TermPost tid fr st up env blk hblk heq Φ iprop(False) ?_
  rw [hterm]
  exact iwp_evalTerminator_unreachable SpawnOblig TermPost tid _ env Φ

end UnreachableWP

/-! ## 2. `IntrinsicOp.Abort` -/

section AbortWP

/-- WP rule for `IntrinsicOp.Abort`: discharged directly via `TermPost .Abort` at mask `⊤`. -/
theorem iwp_evalIntrinsic_abort {T : Type} [Target T]
    {hlc : HasLC} {GF : BundledGFunctors}
    [InvGS_gen hlc GF] [BasicMemGS T GF] [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF]
    (SpawnOblig : ThreadId → Thread (BasicMem T) → IProp GF)
    (TermPost : TerminationInfo → IProp GF) (tid : ThreadId)
    (self : Thread (BasicMem T)) (env : GlobalEnv (BasicMem T))
    (args : SpecList (Value (BasicProvenance Unit) × Ty)) (ret_ty : Ty)
    (Φ : Value (BasicProvenance Unit) × Thread (BasicMem T) → IProp GF) :
    TermPost .Abort ⊢
      WPi (embedLangStep tid (self.evalIntrinsicLang env .Abort args ret_ty).run) @>
        langH T SpawnOblig TermPost; ⊤ {{ Φ }} := by
  rw [evalIntrinsicLang_abort, embedLangStep_ret_error]
  iintro H
  iapply (wpi_term (H := langH T SpawnOblig TermPost) (TermPost := TermPost) ⊤ .Abort Φ) $$ H

/-- Terminator-level WP rule for `.Intrinsic .Abort arguments ret_expr next_block`. -/
theorem iwp_evalTerminator_intrinsic_abort {T : Type} [Target T]
    {hlc : HasLC} {GF : BundledGFunctors}
    [InvGS_gen hlc GF] [BasicMemGS T GF] [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF]
    (SpawnOblig : ThreadId → Thread (BasicMem T) → IProp GF)
    (TermPost : TerminationInfo → IProp GF) (tid : ThreadId)
    (self : Thread (BasicMem T)) (env : GlobalEnv (BasicMem T))
    (arguments : SpecList ValueExpr) (ret_expr : PlaceExpr) (next_block : Option BbName)
    (Φ : Thread (BasicMem T) → IProp GF) (P : IProp GF)
    (hstep : P ⊢ WPi (embedLangStep tid (self.evalPlaceLang env ret_expr).run) @>
      langH T SpawnOblig NoErrPost; ⊤
      {{ fun ((_, _ret_ty), th1) =>
        WPi (embedLangStep tid
          (SpecList.mapStateM arguments th1 fun arg th => th.evalValueLang env arg).run) @>
          langH T SpawnOblig NoErrPost; ⊤
          {{ fun (_, _) => TermPost .Abort }} }}) :
    P ⊢
      WPi (embedLangStep tid
        (self.evalTerminatorLang env (.Intrinsic .Abort arguments ret_expr next_block)).run) @>
        langH T SpawnOblig TermPost; ⊤ {{ Φ }} := by
  iintro HP
  unfold Thread.evalTerminatorLang
  dsimp only
  iapply (wpi_lang_noErr_bind SpawnOblig TermPost tid ⊤ ⊤ ⊤)
  ihave H1 := hstep $$ HP
  iapply wpi_wand $$ H1
  iintro %res1 Hargs
  rcases res1 with ⟨⟨_, ret_ty⟩, th1⟩
  iapply (wpi_lang_noErr_bind SpawnOblig TermPost tid ⊤ ⊤ ⊤)
  iapply wpi_wand $$ Hargs
  iintro %res2 Habort
  rcases res2 with ⟨evalArgs, th2⟩
  rw [embedLangStep_bind]
  iapply (wpi_bind (A := Value (BasicProvenance Unit) × Thread (BasicMem T)))
  iapply (iwp_evalIntrinsic_abort SpawnOblig TermPost tid th2 env evalArgs ret_ty)
  iexact Habort

end AbortWP

/-! ## 3. `IntrinsicOp.Assume` -/

section AssumeWP

/-- WP rule for `IntrinsicOp.Assume` on `Value.Bool true`, returning `Value.Tuple []`. -/
theorem iwp_evalIntrinsic_assume {T : Type} [Target T]
    {hlc : HasLC} {GF : BundledGFunctors}
    [InvGS_gen hlc GF] [BasicMemGS T GF] [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF]
    (SpawnOblig : ThreadId → Thread (BasicMem T) → IProp GF)
    (TermPost : TerminationInfo → IProp GF) (tid : ThreadId) {Ms : CoPset}
    (self : Thread (BasicMem T)) (env : GlobalEnv (BasicMem T))
    (argTy : Ty) :
    (emp : IProp GF) ⊢
      WPi (embedLangStep tid (self.evalIntrinsicLang env .Assume [(.Bool true, argTy)] unitTy).run) @>
        langH T SpawnOblig TermPost; Ms
        {{ res, ⌜res = (.Tuple [], self)⌝ }} := by
  rw [evalIntrinsicLang_assume self env true argTy rfl, embedLangStep_pure]
  iintro _; iapply wpi_pure; ipureintro; rfl

/-- WP rule for `IntrinsicOp.Assume` parameterized by `b : Bool` with pure assumption `⌜b = true⌝`. -/
theorem iwp_evalIntrinsic_assume_bool {T : Type} [Target T]
    {hlc : HasLC} {GF : BundledGFunctors}
    [InvGS_gen hlc GF] [BasicMemGS T GF] [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF]
    (SpawnOblig : ThreadId → Thread (BasicMem T) → IProp GF)
    (TermPost : TerminationInfo → IProp GF) (tid : ThreadId) {Ms : CoPset}
    (self : Thread (BasicMem T)) (env : GlobalEnv (BasicMem T))
    (b : Bool) (argTy : Ty) :
    iprop(⌜b = true⌝) ⊢
      WPi (embedLangStep tid (self.evalIntrinsicLang env .Assume [(.Bool b, argTy)] unitTy).run) @>
        langH T SpawnOblig TermPost; Ms
        {{ res, ⌜res = (.Tuple [], self)⌝ }} := by
  iintro %hb
  subst hb
  iapply (iwp_evalIntrinsic_assume SpawnOblig TermPost tid self env argTy)
  itrivial

end AssumeWP

/-! ## 4. `IntrinsicOp.RawEq` -/

section RawEqWP

/-- Any list of `AbstractByte` with no `.Uninit` elements extracts to `some raw` under `List.mapM AbstractByte.data`. -/
theorem list_mapM_data_of_forall_init {Prov : Type} (bs : List (AbstractByte Prov))
    (hinit : ∀ b ∈ bs, b ≠ .Uninit) :
    ∃ raw : List UInt8, bs.mapM AbstractByte.data = some raw := by
  induction bs with
  | nil => exact ⟨[], rfl⟩
  | cons b bs ih =>
    have hb : b ≠ .Uninit := hinit b (by simp)
    obtain ⟨raw, hraw⟩ := ih (fun x hx => hinit x (by simp [hx]))
    cases b with
    | Uninit => exact absurd rfl hb
    | Init u _ =>
      refine ⟨u :: raw, ?_⟩
      simp only [List.mapM_cons, AbstractByte.data, Pure.pure, Option.bind_eq_bind, hraw, Option.bind_some]

private theorem iwp_loadSlice_eq {T : Type} [Target T]
    {hlc : HasLC} {GF : BundledGFunctors}
    [InvGS_gen hlc GF] [BasicMemGS T GF] [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF]
    (SpawnOblig : ThreadId → Thread (BasicMem T) → IProp GF)
    (TermPost : TerminationInfo → IProp GF) (tid : ThreadId)
    (ptr : ThinPointer (BasicProvenance Unit)) (size : Size) (align : Align)
    (id : AllocId) (kind : AllocationKind) (base_addr : Address)
    (alloc_sz : Size) (alloc_al : Align)
    (off : Offset) (dq : DFrac) (bs : List ByteVal)
    (hal : align.isAligned ptr.addr = true)
    (hprov : ptr.provenance = some (id, ()))
    (hoff : off.bytes = ptr.addr - base_addr)
    (hlen : bs.length = size.bytesNat) :
    alloc_info (T := T) id kind base_addr alloc_sz alloc_al ∗
      alloc_slice_pts (T := T) id off dq bs ⊢
      WPi (embedLangStep tid (triggerMem (M := BasicMem T) (.load ptr size align .None)).run) @>
        langH T SpawnOblig TermPost; ⊤
        {{ bs', ⌜bs' = bs⌝ ∗ alloc_slice_pts (T := T) id off dq bs }} := by
  iintro ⟨#Hi, Hs⟩
  rw [embedLangStep_triggerMem]
  iapply (wpi_mem_load_na (T := T) (H := langH T SpawnOblig TermPost) ⊤ ptr size align)
  unfold basicMem_load_spec
  isplitr; · ipureintro; exact hal
  by_cases hz : size.isZero = true
  · have hbs_nil : bs = [] :=
      List.length_eq_zero_iff.mp (hlen.trans (by simp [Size.isZero, Size.bytesNat] at hz ⊢; omega))
    ileft; isplitr; · ipureintro; exact hz
    subst hbs_nil
    imodintro
    isplitr; · ipureintro; rfl
    iexact Hs
  · have hnz : size.isZero = false := Bool.eq_false_iff.mpr hz
    iright; isplitr; · ipureintro; exact hnz
    iexists id, kind, base_addr, alloc_sz, alloc_al, off, dq, bs
    isplitr; · ipureintro; exact ⟨hprov, hoff, hlen⟩
    isplitr; · iexact Hi
    isplitl [Hs]; · iexact Hs
    iintro Hs'
    imodintro
    isplitr; · ipureintro; rfl
    iexact Hs'

/-- WP rule for `IntrinsicOp.RawEq` on fractional `dq1`, `dq2` slices of initialized bytes,
returning `Value.Bool (bs1_raw == bs2_raw)` and handing both slices back. Works for both
non-zero and zero `size` (when `alloc_info` and `alloc_slice_pts` are provided). -/
theorem iwp_evalIntrinsic_rawEq {T : Type} [Target T]
    {hlc : HasLC} {GF : BundledGFunctors}
    [InvGS_gen hlc GF] [BasicMemGS T GF] [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF]
    (SpawnOblig : ThreadId → Thread (BasicMem T) → IProp GF)
    (TermPost : TerminationInfo → IProp GF) (tid : ThreadId)
    (self : Thread (BasicMem T)) (env : GlobalEnv (BasicMem T))
    (leftPtr rightPtr : Pointer (BasicProvenance Unit))
    (mutbl : Mutability) (pointee : PointeeInfo) (size : Size) (align : Align)
    (id1 : AllocId) (kind1 : AllocationKind) (base1 : Address) (asz1 : Size) (aal1 : Align)
    (off1 : Offset) (dq1 : DFrac) (bs1 : List ByteVal) (bs1_raw : List UInt8)
    (id2 : AllocId) (kind2 : AllocationKind) (base2 : Address) (asz2 : Size) (aal2 : Align)
    (off2 : Offset) (dq2 : DFrac) (bs2 : List ByteVal) (bs2_raw : List UInt8)
    (hlay : pointee.layout = .Sized size align)
    (hal1 : align.isAligned leftPtr.thin_pointer.addr = true)
    (hprov1 : leftPtr.thin_pointer.provenance = some (id1, ()))
    (hoff1 : off1.bytes = leftPtr.thin_pointer.addr - base1)
    (hlen1 : bs1.length = size.bytesNat)
    (hinit1 : bs1.mapM AbstractByte.data = some bs1_raw)
    (hal2 : align.isAligned rightPtr.thin_pointer.addr = true)
    (hprov2 : rightPtr.thin_pointer.provenance = some (id2, ()))
    (hoff2 : off2.bytes = rightPtr.thin_pointer.addr - base2)
    (hlen2 : bs2.length = size.bytesNat)
    (hinit2 : bs2.mapM AbstractByte.data = some bs2_raw) :
    alloc_info (T := T) id1 kind1 base1 asz1 aal1 ∗
      alloc_slice_pts (T := T) id1 off1 dq1 bs1 ∗
      alloc_info (T := T) id2 kind2 base2 asz2 aal2 ∗
      alloc_slice_pts (T := T) id2 off2 dq2 bs2 ⊢
      WPi (embedLangStep tid
        (self.evalIntrinsicLang env .RawEq
          [(.Ptr leftPtr, .Ptr (.Ref mutbl pointee)),
           (.Ptr rightPtr, .Ptr (.Ref mutbl pointee))] .Bool).run) @>
        langH T SpawnOblig TermPost; ⊤
        {{ res, ⌜res = (.Bool (bs1_raw == bs2_raw), self)⌝ ∗
          alloc_slice_pts (T := T) id1 off1 dq1 bs1 ∗
          alloc_slice_pts (T := T) id2 off2 dq2 bs2 }} := by
  iintro ⟨Hinfo1, Hs1, Hinfo2, Hs2⟩
  rw [evalIntrinsicLang_rawEq self env leftPtr rightPtr mutbl pointee size align hlay]
  iapply (wpi_lang_noErr_bind SpawnOblig TermPost tid ⊤ ⊤ ⊤)
  ihave Hld1 := iwp_loadSlice_eq SpawnOblig NoErrPost tid leftPtr.thin_pointer size align
    id1 kind1 base1 asz1 aal1 off1 dq1 bs1 hal1 hprov1 hoff1 hlen1 $$ [Hinfo1 Hs1]
  · isplitl [Hinfo1]; · iexact Hinfo1
    · iexact Hs1
  iapply wpi_wand $$ Hld1
  iintro %left_bytes ⟨%hleft_eq, Hs1'⟩
  subst left_bytes
  rw [hinit1]
  dsimp only
  iapply (wpi_lang_noErr_bind SpawnOblig TermPost tid ⊤ ⊤ ⊤)
  ihave Hld2 := iwp_loadSlice_eq SpawnOblig NoErrPost tid rightPtr.thin_pointer size align
    id2 kind2 base2 asz2 aal2 off2 dq2 bs2 hal2 hprov2 hoff2 hlen2 $$ [Hinfo2 Hs2]
  · isplitl [Hinfo2]; · iexact Hinfo2
    · iexact Hs2
  iapply wpi_wand $$ Hld2
  iintro %right_bytes ⟨%hright_eq, Hs2'⟩
  subst right_bytes
  rw [hinit2]
  dsimp only
  rw [embedLangStep_pure]
  iapply wpi_pure
  isplitr; · ipureintro; rfl
  isplitl [Hs1']; · iexact Hs1'
  · iexact Hs2'

/-- ZST (`size.isZero = true`) WP rule for `IntrinsicOp.RawEq`, requiring only pointer alignment
(no provenance or allocation ownership needed) and returning `Value.Bool true`. -/
theorem iwp_evalIntrinsic_rawEq_zst {T : Type} [Target T]
    {hlc : HasLC} {GF : BundledGFunctors}
    [InvGS_gen hlc GF] [BasicMemGS T GF] [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF]
    (SpawnOblig : ThreadId → Thread (BasicMem T) → IProp GF)
    (TermPost : TerminationInfo → IProp GF) (tid : ThreadId)
    (self : Thread (BasicMem T)) (env : GlobalEnv (BasicMem T))
    (leftPtr rightPtr : Pointer (BasicProvenance Unit))
    (mutbl : Mutability) (pointee : PointeeInfo) (size : Size) (align : Align)
    (hlay : pointee.layout = .Sized size align)
    (hz : size.isZero = true)
    (hal1 : align.isAligned leftPtr.thin_pointer.addr = true)
    (hal2 : align.isAligned rightPtr.thin_pointer.addr = true) :
    (emp : IProp GF) ⊢
      WPi (embedLangStep tid
        (self.evalIntrinsicLang env .RawEq
          [(.Ptr leftPtr, .Ptr (.Ref mutbl pointee)),
           (.Ptr rightPtr, .Ptr (.Ref mutbl pointee))] .Bool).run) @>
        langH T SpawnOblig TermPost; ⊤
        {{ res, ⌜res = (.Bool true, self)⌝ }} := by
  iintro Hemp
  rw [evalIntrinsicLang_rawEq self env leftPtr rightPtr mutbl pointee size align hlay]
  have hload_zst : ∀ (p : ThinPointer (BasicProvenance Unit)),
      align.isAligned p.addr = true →
      (emp : IProp GF) ⊢
        WPi (embedLangStep tid (triggerMem (M := BasicMem T) (.load p size align .None)).run) @>
          langH T SpawnOblig NoErrPost; ⊤
          {{ bs, ⌜bs = []⌝ }} := by
    intro p halp
    iintro _
    rw [embedLangStep_triggerMem]
    iapply (wpi_mem_load_na (T := T) (H := langH T SpawnOblig NoErrPost) ⊤ p size align)
    unfold basicMem_load_spec
    isplitr; · ipureintro; exact halp
    ileft; isplitr; · ipureintro; exact hz
    imodintro; ipureintro; rfl
  iapply (wpi_lang_noErr_bind SpawnOblig TermPost tid ⊤ ⊤ ⊤)
  ihave H1 := hload_zst leftPtr.thin_pointer hal1 $$ Hemp
  iapply wpi_wand $$ H1
  iintro %left_bytes %hleft
  subst hleft
  dsimp only [List.mapM_nil, Pure.pure]
  iapply (wpi_lang_noErr_bind SpawnOblig TermPost tid ⊤ ⊤ ⊤)
  ihave H2 := hload_zst rightPtr.thin_pointer hal2 $$ []
  · itrivial
  iapply wpi_wand $$ H2
  iintro %right_bytes %hright
  subst hright
  dsimp only [List.mapM_nil, Pure.pure, ExceptT.pure, Specr.ITree.pure, ExceptT.run, ExceptT.mk]
  rw [embedLangStep_ret_ok]
  iapply wpi_pure
  ipureintro; rfl

end RawEqWP

/-! ## 5. `IntrinsicOp.PointerWithExposedProvenance` -/

section PtrWithExposedProvenanceWP

/-- Combined disjunctive WP rule for `IntrinsicOp.PointerWithExposedProvenance`, exposing both
branches of `wpi_cast_int2ptr`:
- Left branch: angelic choice yields `provenance := none`.
- Right branch: given `is_exposed p`, angelic `predict` yields `provenance := some p` and returns `is_exposed p`. -/
theorem iwp_evalIntrinsic_ptrWithExposedProvenance {T : Type} [Target T]
    {hlc : HasLC} {GF : BundledGFunctors}
    [InvGS_gen hlc GF] [BasicMemGS T GF] [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF]
    (SpawnOblig : ThreadId → Thread (BasicMem T) → IProp GF)
    (TermPost : TerminationInfo → IProp GF) (tid : ThreadId) {Ms : CoPset}
    (self : Thread (BasicMem T)) (env : GlobalEnv (BasicMem T))
    (addr : Int) (argTy : Ty) (ret_ptr_ty : PtrType)
    (hmk : ret_ptr_ty.metaKind = .None)
    (Φ : Value (BasicProvenance Unit) × Thread (BasicMem T) → IProp GF) :
    iprop(Φ (.Ptr (({ addr := addr, provenance := none } :
            ThinPointer (BasicProvenance Unit)).widen none), self) ∨
          (∃ p, is_exposed (T := T) p ∗
            (is_exposed (T := T) p -∗
              Φ (.Ptr (({ addr := addr, provenance := some p } :
                ThinPointer (BasicProvenance Unit)).widen none), self)))) ⊢
      WPi (embedLangStep tid
        (self.evalIntrinsicLang env .PointerWithExposedProvenance
          [(.Int addr, argTy)] (.Ptr ret_ptr_ty)).run) @>
        langH T SpawnOblig TermPost; Ms {{ Φ }} := by
  iintro Hpre
  rw [evalIntrinsicLang_pointerWithExposedProvenance self env addr argTy ret_ptr_ty hmk]
  iapply (wpi_lang_noErr_bind SpawnOblig TermPost tid Ms Ms Ms)
  rw [embedLangStep_triggerCast]
  iapply (wpi_cast_int2ptr (T := T) (H := langH T SpawnOblig NoErrPost) Ms Ms addr)
  icases Hpre with (Hnone | ⟨%p, Hexp, Hk⟩)
  · ileft
    imodintro
    rw [embedLangStep_pure]
    iapply wpi_pure
    iexact Hnone
  · iright
    iexists p
    isplitl [Hexp]; · iexact Hexp
    iintro Hexp'
    imodintro
    rw [embedLangStep_pure]
    iapply wpi_pure
    iapply Hk $$ Hexp'

/-- Branch 1 (`provenance := none`) of `IntrinsicOp.PointerWithExposedProvenance`. -/
theorem iwp_evalIntrinsic_ptrWithExposedProvenance_none {T : Type} [Target T]
    {hlc : HasLC} {GF : BundledGFunctors}
    [InvGS_gen hlc GF] [BasicMemGS T GF] [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF]
    (SpawnOblig : ThreadId → Thread (BasicMem T) → IProp GF)
    (TermPost : TerminationInfo → IProp GF) (tid : ThreadId) {Ms : CoPset}
    (self : Thread (BasicMem T)) (env : GlobalEnv (BasicMem T))
    (addr : Int) (argTy : Ty) (ret_ptr_ty : PtrType)
    (hmk : ret_ptr_ty.metaKind = .None) :
    (emp : IProp GF) ⊢
      WPi (embedLangStep tid
        (self.evalIntrinsicLang env .PointerWithExposedProvenance
          [(.Int addr, argTy)] (.Ptr ret_ptr_ty)).run) @>
        langH T SpawnOblig TermPost; Ms
        {{ res, ⌜res = (.Ptr (({ addr := addr, provenance := none } :
          ThinPointer (BasicProvenance Unit)).widen none), self)⌝ }} := by
  iintro _
  iapply (iwp_evalIntrinsic_ptrWithExposedProvenance SpawnOblig TermPost tid self env addr argTy ret_ptr_ty hmk)
  ileft; ipureintro; rfl

/-- Branch 2 (`provenance := some p`, given `is_exposed p`) of `IntrinsicOp.PointerWithExposedProvenance`. -/
theorem iwp_evalIntrinsic_ptrWithExposedProvenance_exposed {T : Type} [Target T]
    {hlc : HasLC} {GF : BundledGFunctors}
    [InvGS_gen hlc GF] [BasicMemGS T GF] [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF]
    (SpawnOblig : ThreadId → Thread (BasicMem T) → IProp GF)
    (TermPost : TerminationInfo → IProp GF) (tid : ThreadId) {Ms : CoPset}
    (self : Thread (BasicMem T)) (env : GlobalEnv (BasicMem T))
    (addr : Int) (argTy : Ty) (ret_ptr_ty : PtrType)
    (p : BasicProvenance Unit)
    (hmk : ret_ptr_ty.metaKind = .None) :
    is_exposed (T := T) p ⊢
      WPi (embedLangStep tid
        (self.evalIntrinsicLang env .PointerWithExposedProvenance
          [(.Int addr, argTy)] (.Ptr ret_ptr_ty)).run) @>
        langH T SpawnOblig TermPost; Ms
        {{ res, ⌜res = (.Ptr (({ addr := addr, provenance := some p } :
          ThinPointer (BasicProvenance Unit)).widen none), self)⌝ ∗ is_exposed (T := T) p }} := by
  iintro Hexp
  iapply (iwp_evalIntrinsic_ptrWithExposedProvenance SpawnOblig TermPost tid self env addr argTy ret_ptr_ty hmk)
  iright; iexists p
  isplitl [Hexp]; · iexact Hexp
  iintro Hexp'
  isplitr; · ipureintro; rfl
  · iexact Hexp'

end PtrWithExposedProvenanceWP

end MiniRust.Iris
