/-
  Layer-2 Pointer & DST `HiTyRel` Combinators (`Aeneas.HiRel.BoxAndSliceHiRel`).

  Implements `M16` over `SemCtx.empty` + `ValOwnDst` (`§3.2`, `§3.6`, `§4.3` items 6 & 7,
  `§5.2.4` `R4-P3-1`):
  - Section 1: `Box<T>` Layer-3 `SemTyInterp` (`boxSemTyInterp`) and `BoxSemBridge` supporting
      standalone `H_T`, built-in `PolyTyDef.Box`, and Charon `alloc::boxed::Box<T, Global>`
      (`adt.isBox`).
  - Section 2: `boxHiTyRel` (`Box<T> ↔ H_T.HiTy`, `ShrWit := H_T.ShrWit`), `HiPureDrop` /
      `HiSend` / `HiSync` / `HiAgree` instances, `hiOwnVal` / `hiDerefTok` (`Timeless`)
      checking, and inner-hole accessors (`box_ownHiPlace_acc`, `box_shrHiPlace_acc`).
  - Section 3: Unsized DST `[T]` Layer-3 `SemTyInterp` (`sliceSemTyInterp`,
      `sliceSemTyInterpOfDst`) built over `LLBC.ownSlicePlace` / `LLBC.shrSlicePlace`.
  - Section 4: `sliceHiTyRel` (`[T] ↔ List H_T.HiTy`, `ShrWit := List H_T.ShrWit`) with
      `deinitPlace := sliceDeinitPlace` (and `slice_deinitPlace_of_elems_uninit`),
      `hi_share`/`hi_unshare`, marker instances,
      element-indexing accessors (`slice_ownHiPlace_index_acc`, `slice_shrHiPlace_index`),
      and array-to-slice `Unsize` bridges (`ownHiPlace_array_to_slice`,
      `shrHiPlace_array_to_slice`).
-/
import Proofs.Aeneas.HiRel.HiTyRelLaws
import Proofs.Aeneas.HiRel.ValSubstByVal
import Proofs.LLBC.ValOwnDst
import Proofs.LLBC.ValOwnHoles

set_option autoImplicit false
set_option relaxedAutoImplicit false

local stepindex Nat

namespace Aeneas.HiRel

open _root_.Iris _root_.Iris.Std _root_.Iris.BI _root_.Iris.ProofMode
open _root_.IrisITree
open _root_.Specr _root_.MiniRust _root_.MiniRust.Poly _root_.MiniRust.Iris _root_.LLBC

section SharedHelpers

private theorem except_bind_ok {ε α β : Type} {x : Except ε α} {f : α → Except ε β} {b : β}
    (h : (x >>= f) = .ok b) : ∃ a, x = .ok a ∧ f a = .ok b := by
  cases hx : x <;> simp [hx, bind, Except.bind] at h; exact ⟨_, rfl, h⟩

private theorem except_bind_unit_ok {ε β : Type} {x : Except ε Unit} {f : Unit → Except ε β}
    {b : β} (h : (x >>= f) = .ok b) : x = .ok () ∧ f () = .ok b := by
  obtain ⟨u, hx, hf⟩ := except_bind_ok h; cases u; exact ⟨hx, hf⟩

private theorem ensureWfPure_ok {c : Bool} {msg : String} (h : ensureWfPure c msg = .ok ()) :
    c = true := by
  cases hc : c <;> simp [hc, ensureWfPure] at h; rfl

private theorem copset_union_subset {A B C : CoPset} (h : A ∪ B ⊆ C) : A ⊆ C ∧ B ⊆ C :=
  ⟨fun x hx => h x ((LawfulSet.mem_union).mpr (Or.inl hx)),
   fun x hx => h x ((LawfulSet.mem_union).mpr (Or.inr hx))⟩

private theorem copset_subset_union {A B C : CoPset} (hA : A ⊆ C) (hB : B ⊆ C) : A ∪ B ⊆ C := by
  intro x hx; rcases (LawfulSet.mem_union).mp hx with hx | hx; exact hA x hx; exact hB x hx

private theorem false_entails {GF : BundledGFunctors} {P : IProp GF} :
    iprop(⌜False⌝) ⊢@{IProp GF} P := by iintro %hf; cases hf

private theorem fractional_false {GF : BundledGFunctors} :
    Fractional (PROP := IProp GF) (fun _ => iprop(⌜False⌝)) := by
  constructor; intro _ _; isplit
  · iintro %hf; cases hf
  · iintro ⟨%hf, _⟩; ipureintro; exact hf

private theorem split_timeless_false {GF : BundledGFunctors}
    (P : LLBCThreadId → Qp → IProp GF) (hP : ∀ γt q, P γt q ⊢@{IProp GF} ⌜False⌝) :
    ∃ (Spine : IProp GF) (Core : Qp → IProp GF),
      Persistent (PROP := IProp GF) Spine ∧ Fractional (PROP := IProp GF) Core ∧
      (∀ q, Timeless (PROP := IProp GF) (Core q)) ∧
      (∀ γt q, P γt q ⊣⊢@{IProp GF} Spine ∗ Core q) := by
  refine ⟨iprop(⌜False⌝), fun _ => iprop(emp), inferInstance, inferInstance,
    fun _ => inferInstance, fun γt q => ?_⟩
  isplit
  · iintro H; isplitl [H]
    · iapply (hP γt q); iexact H
    · itrivial
  · iintro ⟨%hf, _⟩; cases hf

private theorem targetBasicWf_ptr_elim {T : Type} [Target T]
    (ht : LLBC.Poly.TargetBasicWf T = true) :
    Target.validSize T (Target.ptrSize T) = true ∧
    Target.validSize T ((Target.ptrSize T).mulNat 2) = true ∧
    (Target.ptrSize T).bytes % (Target.ptrAlign T).bytes = 0 := by
  unfold LLBC.Poly.TargetBasicWf at ht; simp only [Bool.and_eq_true, beq_iff_eq] at ht
  exact ⟨ht.1.1.2, ht.1.2, ht.2⟩

private theorem sized_layout_of_isSized {T : Type} [Target T] {prog : Program} {rty : ResolvedTy}
    (hwf : LLBC.Poly.ResolvedTyWf T prog rty) (hsized : rty.pointee.layout.isSized = true) :
    ∃ sz al, rty.pointee.layout = .Sized sz al ∧ rty.ty.layout? T = some (.Sized sz al) := by
  cases hl : rty.pointee.layout with
  | Sized sz al => exact ⟨sz, al, rfl, hl ▸ hwf.layout_eq⟩
  | _ => simp [hl, LayoutStrategy.isSized] at hsized

end SharedHelpers

/-! ## Section 1: `Box<T>` Layer-3 `SemTyInterp` & Built-in / `adt.isBox` Bridges -/

section BoxSemTyInterp

variable {T : Type} [Target T] {GF : BundledGFunctors} {hlc : HasLC}
  [InvGS_gen hlc GF] [BasicMemGS T GF] [LLBCBaseGS GF] {pc : ProgCtx T}

/-- Canonical `ResolvedTy` for `Box<T>` over `rInner : ResolvedTy`. -/
def boxResolvedTy (T : Type) [Target T] (rInner : ResolvedTy) : ResolvedTy where
  ty := .Ptr (.Box rInner.pointee)
  pointee := {
    layout := if rInner.pointee.layout.metaKind == .None
              then .Sized (Target.ptrSize T) (Target.ptrAlign T)
              else .Sized ((Target.ptrSize T).mulNat 2) (Target.ptrAlign T)
    inhabited := rInner.pointee.inhabited
    unsafe_cells := .Sized []
    freeze := true
    unpin := true
  }
  nominalKey := .box rInner.nominalKey none

omit [InvGS_gen hlc GF] [BasicMemGS T GF] [LLBCBaseGS GF] in
theorem boxResolvedTy_wf (pc : ProgCtx T) (rInner : ResolvedTy)
    (hInnerWf : LLBC.Poly.ResolvedTyWf T pc.env.prog rInner) :
    LLBC.Poly.ResolvedTyWf T pc.env.prog (boxResolvedTy T rInner) := by
  obtain ⟨hvptr, hvptr2, hmod⟩ := targetBasicWf_ptr_elim pc.polyTysWf.target_wf
  have hmod2 : ((Target.ptrSize T).mulNat 2).bytes % (Target.ptrAlign T).bytes = 0 := by
    have hm : ((Target.ptrSize T).mulNat 2).bytes = (Target.ptrSize T).bytes * 2 := by
      simp [Size.mulNat, Size.bytes, Int.natCast_mul]
    rw [hm, Int.mul_emod, hmod]; simp
  have hcells0 : ∀ sz : Size, UnsafeCellStrategy.checkCells [] sz = .ok () := fun sz => by
    have hle : Size.ZERO ≤ sz := by cases sz with | mk r => exact Nat.zero_le r
    simp [UnsafeCellStrategy.checkCells, ensureWfPure, hle]
  have hpt : (PtrType.Box rInner.pointee).checkWf T pc.env.prog = .ok () := hInnerWf.pointee_wf
  have mk_wf : ∀ (sz : Size),
      (Ty.Ptr (.Box rInner.pointee)).layout? T = some (.Sized sz (Target.ptrAlign T)) →
      Target.validSize T sz = true → sz.bytes % (Target.ptrAlign T).bytes = 0 →
      Ty.checkWf T pc.env.prog (.Ptr (.Box rInner.pointee)) = .ok () := by
    intro sz hlay hv hm; unfold Ty.checkWf; rw [hpt]
    show (do
      let some layout := (Ty.Ptr (.Box rInner.pointee)).layout? T | throwWf "Type: invalid layout"
      layout.checkWf T pc.env.prog
      layout.checkAligned
      ensureWfPure (layout.metaKind == (Ty.Ptr (.Box rInner.pointee)).metaKind)
        "Type::meta_kind() must match the Type::layout()'s kind") = .ok ()
    simp only [hlay, Ty.metaKind, LayoutStrategy.checkWf, LayoutStrategy.checkAligned,
      LayoutStrategy.metaKind, ensureWfPure, hv, hm, beq_self_eq_true, bind, Except.bind]; rfl
  cases hmk : (rInner.pointee.layout.metaKind == .None)
  · have hlay : (Ty.Ptr (.Box rInner.pointee)).layout? T =
        some (.Sized ((Target.ptrSize T).mulNat 2) (Target.ptrAlign T)) := by
      simp [Ty.layout?, PtrType.metaKind, hmk]
    refine ⟨by rw [boxResolvedTy, Ty.Wf, mk_wf _ hlay hvptr2 hmod2]; rfl,
      by simp [boxResolvedTy, hlay, hmk], ?_, trivial⟩
    simp only [boxResolvedTy, hmk, Bool.false_eq_true, ↓reduceIte, PointeeInfo.checkWf,
      LayoutStrategy.checkWf, UnsafeCellStrategy.checkWf, ensureWfPure, hvptr2, bind, Except.bind]
    exact hcells0 _
  · have hlay : (Ty.Ptr (.Box rInner.pointee)).layout? T =
        some (.Sized (Target.ptrSize T) (Target.ptrAlign T)) := by
      simp [Ty.layout?, PtrType.metaKind, hmk]
    refine ⟨by rw [boxResolvedTy, Ty.Wf, mk_wf _ hlay hvptr hmod]; rfl,
      by simp [boxResolvedTy, hlay, hmk], ?_, trivial⟩
    simp only [boxResolvedTy, hmk, ↓reduceIte, PointeeInfo.checkWf, LayoutStrategy.checkWf,
      UnsafeCellStrategy.checkWf, ensureWfPure, hvptr, bind, Except.bind]
    exact hcells0 _

/-- Owned heap-slot payload for `Box<T>` matching `ValOwnFix` (`.Box` and `adt.isBox`). -/
def boxInnerSlot (pc : ProgCtx T) (I_T : SemTyInterp T GF pc)
    (γt : LLBCThreadId) (p' : MrPlace) (inner_v : LLBCVal) : IProp GF :=
  iprop(∃ (id : AllocId) (sz : Size) (al : Align),
    ⌜p'.ptr.thin_pointer.provenance = some (id, ()) ∧
      p'.ptr.metadata = none ∧ p'.aligned = true ∧
      0 < p'.ptr.thin_pointer.addr ∧ al.isAligned p'.ptr.thin_pointer.addr = true ∧
      I_T.resolvedTy.ty.layout? T = some (.Sized sz al)⌝ ∗
    stackSlotTok T id .Heap p'.ptr.thin_pointer.addr sz al ∗ I_T.ownPlace γt p' inner_v)

/-- Shared heap-slot payload for `Box<T>` matching `ValOwnFix` (`.Box` and `adt.isBox`). -/
def boxShrInnerSlot (pc : ProgCtx T) (I_T : SemTyInterp T GF pc)
    (γt : LLBCThreadId) (q : Qp) (p' : MrPlace) (inner_u : LLBCVal) : IProp GF :=
  iprop(∃ (id : AllocId) (sz : Size) (al : Align),
    ⌜p'.ptr.thin_pointer.provenance = some (id, ()) ∧
      p'.ptr.metadata = none ∧ p'.aligned = true ∧
      0 < p'.ptr.thin_pointer.addr ∧ al.isAligned p'.ptr.thin_pointer.addr = true ∧
      I_T.resolvedTy.ty.layout? T = some (.Sized sz al)⌝ ∗
    alloc_info (T := T) id .Heap p'.ptr.thin_pointer.addr sz al ∗
    (if sz.bytesNat = 0 then alloc_alive (T := T) id .Heap sz (.own q) else emp) ∗
    I_T.shrPlace γt q p' inner_u)

/-- Layer-3 `ownPlace` predicate for `Box<T>` over an arbitrary `I_T : SemTyInterp`. -/
def boxOwnPlace (pc : ProgCtx T) (I_T : SemTyInterp T GF pc) (boxTy : Ty)
    (γt : LLBCThreadId) (p : MrPlace) : LLBCVal → IProp GF
  | .bot => live_place_pts_uninit T pc.env p (.own 1) boxTy
  | .loanMut ℓ | .loanShr ℓ _ => iprop(ℓ ↦addr p)
  | .box p' inner_v =>
    iprop(live_place_pts T pc.env p (.own 1) (.Ptr p'.ptr) boxTy ∗ boxInnerSlot pc I_T γt p' inner_v)
  | _ => iprop(⌜False⌝)

/-- Layer-3 `ownNoAddr` predicate for `Box<T>`. -/
def boxOwnNoAddr (pc : ProgCtx T) (I_T : SemTyInterp T GF pc)
    (γt : LLBCThreadId) : LLBCVal → IProp GF
  | .box p' inner_v => boxInnerSlot pc I_T γt p' inner_v
  | _ => iprop(⌜False⌝)

/-- Layer-3 `shrPlace` predicate for `Box<T>`. -/
def boxShrPlace (pc : ProgCtx T) (I_T : SemTyInterp T GF pc) (boxTy : Ty)
    (γt : LLBCThreadId) (q : Qp) (p : MrPlace) : LLBCVal → IProp GF
  | .box p' inner_u =>
    iprop(live_place_pts T pc.env p (.own q) (.Ptr p'.ptr) boxTy ∗ boxShrInnerSlot pc I_T γt q p' inner_u)
  | _ => iprop(⌜False⌝)

/-- Layer-3 `concretizes` predicate for `Box<T>`. -/
def boxConcretizes (pc : ProgCtx T) (boxTy : Ty) (v : LLBCVal) (mv : MrValue) : IProp GF :=
  iprop(∃ (p' : MrPlace) (_inner_v : LLBCVal),
    ⌜v = .box p' _inner_v ∧ mv = .Ptr p'.ptr⌝ ∗ val_valid T pc.env (.Ptr p'.ptr) boxTy)

private theorem boxShrInnerSlot_fractional (pc : ProgCtx T) (I_T : SemTyInterp T GF pc)
    (γt : LLBCThreadId) (p' : MrPlace) (inner_u : LLBCVal) :
    Fractional (PROP := IProp GF) (fun q => boxShrInnerSlot pc I_T γt q p' inner_u) := by
  constructor; intro q₁ q₂; dsimp only [boxShrInnerSlot]; isplit
  · iintro ⟨%id, %sz, %al, %hp, #Hinfo, Hal, Hin⟩
    have hal_sp : (if sz.bytesNat = 0 then alloc_alive (T := T) id .Heap sz (.own (q₁ + q₂)) else emp) ⊢@{IProp GF}
        (if sz.bytesNat = 0 then alloc_alive (T := T) id .Heap sz (.own q₁) else emp) ∗
        (if sz.bytesNat = 0 then alloc_alive (T := T) id .Heap sz (.own q₂) else emp) := by
      split
      · exact (alloc_alive_split id .Heap sz q₁ q₂).mp
      · iintro _; isplitl [] <;> itrivial
    ihave ⟨Ha1, Ha2⟩ := hal_sp $$ Hal
    icases (I_T.shrPlace_fractional γt p' inner_u).fractional q₁ q₂ |>.mp $$ Hin with ⟨Hi1, Hi2⟩
    isplitl [Ha1 Hi1]
    · iexists id, sz, al; isplitr; · { ipureintro; exact hp }; iframe Hinfo Ha1 Hi1
    · iexists id, sz, al; isplitr; · { ipureintro; exact hp }; iframe Hinfo Ha2 Hi2
  · iintro ⟨⟨%id₁, %sz₁, %al₁, %hp1, #Hi1, Ha1, Hin1⟩, ⟨%id₂, %sz₂, %al₂, %hp2, _, Ha2, Hin2⟩⟩
    have hid : id₁ = id₂ := by have h1 := hp1.1; have h2 := hp2.1; rw [h1] at h2; cases h2; rfl
    subst hid
    have hszal : sz₁ = sz₂ ∧ al₁ = al₂ := by
      have h1 := hp1.2.2.2.2.2; have h2 := hp2.2.2.2.2.2; rw [h1] at h2; cases h2; exact ⟨rfl, rfl⟩
    rcases hszal with ⟨rfl, rfl⟩
    iexists id₁, sz₁, al₁; isplitr; · { ipureintro; exact hp1 }
    isplitr; · iexact Hi1
    isplitl [Ha1 Ha2]
    · split
      · iapply (alloc_alive_split id₁ .Heap sz₁ q₁ q₂).mpr; iframe Ha1 Ha2
      · itrivial
    · iapply (I_T.shrPlace_fractional γt p' inner_u).fractional q₁ q₂ |>.mpr; iframe Hin1 Hin2

private theorem boxShrPlace_fractional (pc : ProgCtx T) (I_T : SemTyInterp T GF pc) (boxTy : Ty)
    (γt : LLBCThreadId) (p : MrPlace) (u : LLBCVal) :
    Fractional (PROP := IProp GF) (fun q => boxShrPlace pc I_T boxTy γt q p u) := by
  cases u with
  | box p' inner_u =>
    letI := boxShrInnerSlot_fractional pc I_T γt p' inner_u
    change Fractional (PROP := IProp GF)
      (fun q => iprop(live_place_pts T pc.env p (.own q) (.Ptr p'.ptr) boxTy ∗
        boxShrInnerSlot pc I_T γt q p' inner_u))
    infer_instance
  | _ => dsimp only [boxShrPlace]; exact fractional_false

private theorem boxInnerSlot_share (pc : ProgCtx T) (I_T : SemTyInterp T GF pc)
    (γt : LLBCThreadId) (p' : MrPlace) (inner_v : LLBCVal) (E F : CoPset)
    (hno : inner_v.hasNoLoans = true) (hbot : inner_v.hasNoBot = true) :
    boxInnerSlot pc I_T γt p' inner_v ∗ NaPool γt F ⊢@{IProp GF}
      |={E}[∅]▷=>^[I_T.shareSteps inner_v] |={E}=>
        ∃ inner_u, ⌜ShareRel inner_v inner_u⌝ ∗
          boxShrInnerSlot pc I_T γt 1 p' inner_u ∗ NaPool γt F := by
  unfold boxInnerSlot stackSlotTok boxShrInnerSlot
  have hre : (∃ id sz al, ⌜p'.ptr.thin_pointer.provenance = some (id, ()) ∧
      p'.ptr.metadata = none ∧ p'.aligned = true ∧ 0 < p'.ptr.thin_pointer.addr ∧
      al.isAligned p'.ptr.thin_pointer.addr = true ∧
      I_T.resolvedTy.ty.layout? T = some (.Sized sz al)⌝ ∗
      (alloc_info (T := T) id .Heap p'.ptr.thin_pointer.addr sz al ∗
        (if sz.bytesNat = 0 then alloc_alive (T := T) id .Heap sz (.own 1) else emp)) ∗
      I_T.ownPlace γt p' inner_v) ∗ NaPool γt F ⊢@{IProp GF}
      (∃ id sz al, ⌜p'.ptr.thin_pointer.provenance = some (id, ()) ∧
        p'.ptr.metadata = none ∧ p'.aligned = true ∧ 0 < p'.ptr.thin_pointer.addr ∧
        al.isAligned p'.ptr.thin_pointer.addr = true ∧
        I_T.resolvedTy.ty.layout? T = some (.Sized sz al)⌝ ∗
        alloc_info (T := T) id .Heap p'.ptr.thin_pointer.addr sz al ∗
        (if sz.bytesNat = 0 then alloc_alive (T := T) id .Heap sz (.own 1) else emp)) ∗
      (I_T.ownPlace γt p' inner_v ∗ NaPool γt F) := by
    iintro ⟨⟨%id, %sz, %al, %hp, ⟨#Hi, Hal⟩, Hin⟩, Hpool⟩
    isplitl [Hal]
    · iexists id, sz, al; isplitr; · { ipureintro; exact hp }; iframe Hi Hal
    · iframe Hin Hpool
  refine hre.trans ((BI.sep_mono_right (I_T.share_keyed γt p' inner_v E F hno hbot)).trans
    (step_fupdN_frame_left.trans (step_fupdN_mono (fupd_frame_left.trans (BIFUpdate.mono ?_)))))
  iintro ⟨⟨%id, %sz, %al, %hp, #Hi, Hal⟩, %inner_u, %hrel, Hshr, Hpool'⟩
  iexists inner_u; isplitr; · ipureintro; exact hrel
  isplitr [Hpool']
  · iexists id, sz, al; isplitr; · { ipureintro; exact hp }; iframe Hi Hal Hshr
  · iexact Hpool'

private theorem boxShrInnerSlot_unshare (pc : ProgCtx T) (I_T : SemTyInterp T GF pc)
    (γt : LLBCThreadId) (p' : MrPlace) (inner_u : LLBCVal) (E F : CoPset)
    (hmask : I_T.unshareMask inner_u ⊆ E) :
    boxShrInnerSlot pc I_T γt 1 p' inner_u ∗ NaPool γt F ⊢@{IProp GF}
      |={E}[∅]▷=>^[I_T.unshareSteps inner_u] |={E}=>
        ∃ inner_v, ⌜ShareRel inner_v inner_u⌝ ∗
          boxInnerSlot pc I_T γt p' inner_v ∗ NaPool γt F := by
  unfold boxShrInnerSlot boxInnerSlot stackSlotTok
  have hre : (∃ id sz al, ⌜p'.ptr.thin_pointer.provenance = some (id, ()) ∧
      p'.ptr.metadata = none ∧ p'.aligned = true ∧ 0 < p'.ptr.thin_pointer.addr ∧
      al.isAligned p'.ptr.thin_pointer.addr = true ∧
      I_T.resolvedTy.ty.layout? T = some (.Sized sz al)⌝ ∗
      alloc_info (T := T) id .Heap p'.ptr.thin_pointer.addr sz al ∗
      (if sz.bytesNat = 0 then alloc_alive (T := T) id .Heap sz (.own 1) else emp) ∗
      I_T.shrPlace γt 1 p' inner_u) ∗ NaPool γt F ⊢@{IProp GF}
      (∃ id sz al, ⌜p'.ptr.thin_pointer.provenance = some (id, ()) ∧
        p'.ptr.metadata = none ∧ p'.aligned = true ∧ 0 < p'.ptr.thin_pointer.addr ∧
        al.isAligned p'.ptr.thin_pointer.addr = true ∧
        I_T.resolvedTy.ty.layout? T = some (.Sized sz al)⌝ ∗
        alloc_info (T := T) id .Heap p'.ptr.thin_pointer.addr sz al ∗
        (if sz.bytesNat = 0 then alloc_alive (T := T) id .Heap sz (.own 1) else emp)) ∗
      (I_T.shrPlace γt 1 p' inner_u ∗ NaPool γt F) := by
    iintro ⟨⟨%id, %sz, %al, %hp, #Hi, Hal, Hshr⟩, Hpool⟩
    isplitl [Hal]
    · iexists id, sz, al; isplitr; · { ipureintro; exact hp }; iframe Hi Hal
    · iframe Hshr Hpool
  refine hre.trans ((BI.sep_mono_right (I_T.unshare_keyed γt p' inner_u E F hmask)).trans
    (step_fupdN_frame_left.trans (step_fupdN_mono (fupd_frame_left.trans (BIFUpdate.mono ?_)))))
  iintro ⟨⟨%id, %sz, %al, %hp, #Hi, Hal⟩, %inner_v, %hrel, Hown, Hpool'⟩
  iexists inner_v; isplitr; · ipureintro; exact hrel
  isplitr [Hpool']
  · iexists id, sz, al; isplitr; · { ipureintro; exact hp }; iframe Hi Hal Hown
  · iexact Hpool'

/-- Direct Layer-3 `SemTyInterp` for `Box<T>` over any sized `I_T : SemTyInterp T GF pc`. -/
def boxSemTyInterp (pc : ProgCtx T) (I_T : SemTyInterp T GF pc)
    (_hsized : I_T.resolvedTy.pointee.layout.isSized = true) : SemTyInterp T GF pc where
  resolvedTy := boxResolvedTy T I_T.resolvedTy
  tyWf := boxResolvedTy_wf pc I_T.resolvedTy I_T.tyWf
  isCycleStub_false := rfl
  concretizes := boxConcretizes pc (boxResolvedTy T I_T.resolvedTy).ty
  ownNoAddr := boxOwnNoAddr pc I_T
  ownPlace := boxOwnPlace pc I_T (boxResolvedTy T I_T.resolvedTy).ty
  shrPlace := boxShrPlace pc I_T (boxResolvedTy T I_T.resolvedTy).ty
  unshareMask := fun v_sh => match v_sh with | .box _ iu => I_T.unshareMask iu | _ => ∅
  unshareMask_sub := fun v_sh => by
    cases v_sh with | box _ iu => exact I_T.unshareMask_sub iu | _ => exact LawfulSet.empty_subset
  shareSteps := fun v => match v with | .box _ iv => I_T.shareSteps iv | _ => 0
  unshareSteps := fun v_sh => match v_sh with | .box _ iu => I_T.unshareSteps iu | _ => 0
  concretizes_persistent := fun _ _ => by unfold boxConcretizes; infer_instance
  concretizes_valid := fun _ _ => by
    unfold boxConcretizes; iintro ⟨%p', %_, ⟨_, %hmv⟩, Hv⟩; subst hmv; iexact Hv
  ownPlace_bot := fun _ _ _ => BIBase.BiEntails.rfl
  ownPlace_loanMut := fun _ _ _ => BIBase.BiEntails.rfl
  ownPlace_loanShr := fun _ _ _ _ => BIBase.BiEntails.rfl
  ownPlace_iff_ownVal := fun γt p v _ hno hbot _ _ => by
    cases v with
    | bot => simp at hbot
    | loanMut _ | loanShr _ _ => simp [LLBCVal.hasOuterLoan] at hno
    | box p' iv =>
      unfold boxOwnPlace boxConcretizes boxOwnNoAddr; isplit
      · iintro ⟨Hpts, Hslot⟩
        icases live_place_pts_extract_valid pc.env p (.own 1) (.Ptr p'.ptr)
            (boxResolvedTy T I_T.resolvedTy).ty $$ Hpts with ⟨Hpts', #Hv⟩
        iexists (.Ptr p'.ptr)
        isplitl [Hpts']
        · iexact Hpts'
        · isplitr [Hslot]
          · iexists p', iv; isplitr; · { ipureintro; exact ⟨rfl, rfl⟩ }; iexact Hv
          · iexact Hslot
      · iintro ⟨%mv, Hpts, ⟨%p'', %iv'', ⟨%hv, %hmv⟩, _⟩, Hslot⟩
        obtain ⟨rfl, rfl⟩ := LLBCVal.box.inj hv
        have hmv' : mv = .Ptr p'.ptr := hmv
        subst hmv'
        isplitl [Hpts]
        · iexact Hpts
        · iexact Hslot
    | _ =>
      unfold boxOwnPlace boxConcretizes boxOwnNoAddr; dsimp only; isplit
      · iintro %hf; cases hf
      · iintro ⟨%mv, _, ⟨%p', %_, ⟨%hf, _⟩, _⟩, _⟩; cases hf
  shrPlace_fractional := fun γt p u =>
    boxShrPlace_fractional pc I_T (boxResolvedTy T I_T.resolvedTy).ty γt p u
  share_keyed := fun γt p v E F hno hbot => by
    cases v with
    | bot => simp at hbot
    | loanMut _ | loanShr _ _ => simp at hno
    | box p' iv =>
      dsimp only [boxOwnPlace, boxShrPlace]
      have hno' : iv.hasNoLoans = true := by simpa using hno
      have hbot' : iv.hasNoBot = true := by simpa using hbot
      have hstep := boxInnerSlot_share pc I_T γt p' iv E F hno' hbot'
      refine (BI.sep_assoc.mp).trans ((BI.sep_mono_right hstep).trans
        (step_fupdN_frame_left.trans (step_fupdN_mono (fupd_frame_left.trans (BIFUpdate.mono ?_)))))
      iintro ⟨Hpts, %iu, %hrel, Hshr, Hpool'⟩
      iexists (.box p' iu); isplitr; · ipureintro; exact .box hrel
      isplitr [Hpool']
      · dsimp only [boxShrPlace]; iframe Hpts Hshr
      · iexact Hpool'
    | _ => dsimp only [boxOwnPlace, step_fupdN]; iintro ⟨%hf, _⟩; cases hf
  unshare_keyed := fun γt p v_sh E F hmask => by
    cases v_sh with
    | box p' iu =>
      dsimp only [boxShrPlace, boxOwnPlace] at hmask ⊢
      have hstep := boxShrInnerSlot_unshare pc I_T γt p' iu E F hmask
      refine (BI.sep_assoc.mp).trans ((BI.sep_mono_right hstep).trans
        (step_fupdN_frame_left.trans (step_fupdN_mono (fupd_frame_left.trans (BIFUpdate.mono ?_)))))
      iintro ⟨Hpts, %iv, %hrel, Hslot, Hpool'⟩
      iexists (.box p' iv); isplitr; · ipureintro; exact .box hrel
      isplitr [Hpool']
      · dsimp only [boxOwnPlace]; iframe Hpts Hslot
      · iexact Hpool'
    | _ => dsimp only [boxShrPlace, step_fupdN]; iintro ⟨%hf, _⟩; cases hf

theorem boxSemTyInterp_send (pc : ProgCtx T) (I_T : SemTyInterp T GF pc)
    (hsized : I_T.resolvedTy.pointee.layout.isSized = true) (hs : IsSemSend I_T) :
    IsSemSend (boxSemTyInterp pc I_T hsized) := by
  constructor
  · intro γt₁ γt₂ p v; cases v <;> dsimp only [boxSemTyInterp, boxOwnPlace, boxInnerSlot]
    all_goals try exact .rfl
    · iintro ⟨Hpts, %id, %sz, %al, %hp, Htok, Hin⟩
      isplitl [Hpts]; · iexact Hpts
      iexists id, sz, al; isplitr; · { ipureintro; exact hp }
      isplitl [Htok]; · iexact Htok
      iapply hs.1 γt₁ γt₂ _ _ $$ Hin
  · intro γt₁ γt₂ v; cases v <;> dsimp only [boxSemTyInterp, boxOwnNoAddr, boxInnerSlot]
    all_goals try exact .rfl
    · iintro ⟨%id, %sz, %al, %hp, Htok, Hin⟩
      iexists id, sz, al; isplitr; · { ipureintro; exact hp }
      isplitl [Htok]; · iexact Htok
      iapply hs.1 γt₁ γt₂ _ _ $$ Hin

theorem boxSemTyInterp_sync (pc : ProgCtx T) (I_T : SemTyInterp T GF pc)
    (hsized : I_T.resolvedTy.pointee.layout.isSized = true) (hs : IsSemSync I_T) :
    IsSemSync (boxSemTyInterp pc I_T hsized) := by
  intro γt₁ γt₂ q p u; cases u <;> dsimp only [boxSemTyInterp, boxShrPlace, boxShrInnerSlot]
  all_goals try exact .rfl
  · iintro ⟨Hpts, %id, %sz, %al, %hp, #Hi, Hal, Hin⟩
    isplitl [Hpts]; · iexact Hpts
    iexists id, sz, al; isplitr; · { ipureintro; exact hp }
    isplitr; · iexact Hi
    isplitl [Hal]; · iexact Hal
    iapply hs γt₁ γt₂ q _ _ $$ Hin

private theorem boxShrPlace_split_timeless_aux (pc : ProgCtx T) (I_T : SemTyInterp T GF pc)
    (boxTy : Ty)
    (hInnerSplit : ∀ p' u', ∃ (Spine : IProp GF) (Core : Qp → IProp GF),
      Persistent (PROP := IProp GF) Spine ∧ Fractional (PROP := IProp GF) Core ∧
      (∀ q, Timeless (PROP := IProp GF) (Core q)) ∧
      (∀ γt q, I_T.shrPlace γt q p' u' ⊣⊢@{IProp GF} Spine ∗ Core q))
    (p : MrPlace) (u : LLBCVal) :
    ∃ (Spine : IProp GF) (Core : Qp → IProp GF),
      Persistent (PROP := IProp GF) Spine ∧ Fractional (PROP := IProp GF) Core ∧
      (∀ q, Timeless (PROP := IProp GF) (Core q)) ∧
      (∀ γt q, boxShrPlace pc I_T boxTy γt q p u ⊣⊢@{IProp GF} Spine ∗ Core q) := by
  cases u with
  | box p' iu =>
    obtain ⟨S_in, C_in, hP_in, hF_in, hT_in, hEq_in⟩ := hInnerSplit p' iu
    cases hprov : p'.ptr.thin_pointer.provenance with
    | none =>
      refine split_timeless_false _ fun _ _ => ?_
      dsimp only [boxShrPlace, boxShrInnerSlot]; iintro ⟨_, %id, %sz, %al, %hp, _⟩
      have h1 := hp.1; rw [hprov] at h1; cases h1
    | some prov =>
      rcases prov with ⟨id, ⟨⟩⟩
      cases hlay : I_T.resolvedTy.ty.layout? T with
      | none =>
        refine split_timeless_false _ fun _ _ => ?_
        dsimp only [boxShrPlace, boxShrInnerSlot]; iintro ⟨_, %id', %sz, %al, %hp, _⟩
        have h1 := hp.2.2.2.2.2; rw [hlay] at h1; cases h1
      | some lay =>
        cases lay with
        | Sized sz al =>
          let cond : Prop := p'.ptr.metadata = none ∧ p'.aligned = true ∧
            0 < p'.ptr.thin_pointer.addr ∧ al.isAligned p'.ptr.thin_pointer.addr = true
          let Spine : IProp GF := iprop(⌜cond⌝ ∗
            alloc_info (T := T) id .Heap p'.ptr.thin_pointer.addr sz al ∗ S_in)
          let Core : Qp → IProp GF := fun q => iprop(
            live_place_pts T pc.env p (.own q) (.Ptr p'.ptr) boxTy ∗
            (if sz.bytesNat = 0 then alloc_alive (T := T) id .Heap sz (.own q) else emp) ∗
            C_in q)
          have hF_al : Fractional (PROP := IProp GF) (fun q =>
              if sz.bytesNat = 0 then alloc_alive (T := T) id .Heap sz (.own q) else emp) := by
            by_cases hz : sz.bytesNat = 0
            · simp only [hz, ↓reduceIte]; exact ⟨alloc_alive_split id .Heap sz⟩
            · simp only [hz, ↓reduceIte]; constructor; intro _ _
              isplit <;> iintro _
              · isplitl [] <;> itrivial
              · itrivial
          have hT_al : ∀ q, Timeless (PROP := IProp GF)
              (if sz.bytesNat = 0 then alloc_alive (T := T) id .Heap sz (.own q) else emp) := by
            intro q; split <;> infer_instance
          refine ⟨Spine, Core, inferInstance, inferInstance, fun q => inferInstance, fun γt q => ?_⟩
          dsimp only [boxShrPlace, boxShrInnerSlot, Spine, Core]; isplit
          · iintro ⟨Hpts, %id', %sz', %al', %hp, #Hi, Hal, Hin⟩
            have hid : id = id' := by have h := hp.1; rw [hprov] at h; cases h; rfl
            subst hid
            have hszal : sz = sz' ∧ al = al' := by
              have h := hp.2.2.2.2.2; rw [hlay] at h; cases h; exact ⟨rfl, rfl⟩
            rcases hszal with ⟨rfl, rfl⟩
            icases (hEq_in γt q).mp $$ Hin with ⟨#HS, HC⟩
            isplitl [Hi]
            · isplitr; · { ipureintro; exact ⟨hp.2.1, hp.2.2.1, hp.2.2.2.1, hp.2.2.2.2.1⟩ }
              iframe Hi HS
            · iframe Hpts Hal HC
          · iintro ⟨⟨%hc, #Hi, #HS⟩, Hpts, Hal, HC⟩
            isplitl [Hpts]; · iexact Hpts
            iexists id, sz, al; isplitr; · { ipureintro; exact ⟨hprov, hc.1, hc.2.1, hc.2.2.1, hc.2.2.2, hlay⟩ }
            isplitr; · iexact Hi
            isplitl [Hal]; · iexact Hal
            iapply (hEq_in γt q).mpr; iframe HS HC
        | _ =>
          refine split_timeless_false _ fun _ _ => ?_
          dsimp only [boxShrPlace, boxShrInnerSlot]; iintro ⟨_, %id', %sz, %al, %hp, _⟩
          have h1 := hp.2.2.2.2.2; rw [hlay] at h1; cases h1
  | _ => refine split_timeless_false _ fun _ _ => by dsimp only [boxShrPlace]; exact false_entails

/-- Bridge interface packaging any Layer-3 `boxSem : SemTyInterp T GF pc` (standalone
    `boxSemTyInterp`, built-in `PolyTyDef.Box`, or Charon `adt.isBox`) over `I_T`. -/
structure BoxSemBridge (pc : ProgCtx T) (I_T boxSem : SemTyInterp T GF pc) : Prop where
  innerSized : I_T.resolvedTy.pointee.layout.isSized = true
  box_ty_eq : ∃ innerPi : PointeeInfo,
    boxSem.resolvedTy.ty = .Ptr (.Box innerPi) ∧ innerPi.layout = I_T.resolvedTy.pointee.layout
  zeroShareSteps : ∀ v, boxSem.shareSteps v = 0 ∧ boxSem.unshareSteps v = 0
  ownPlace_iff : ∀ γt p v,
    boxSem.ownPlace γt p v ⊣⊢@{IProp GF} boxOwnPlace pc I_T boxSem.resolvedTy.ty γt p v
  shrPlace_iff : ∀ γt q p u,
    boxSem.shrPlace γt q p u ⊣⊢@{IProp GF} boxShrPlace pc I_T boxSem.resolvedTy.ty γt q p u
  unshareMask_box_sub : ∀ p' iu,
    boxSem.unshareMask (.box p' iu) ⊆ I_T.unshareMask iu
  send_of_inner : IsSemSend I_T → IsSemSend boxSem
  sync_of_inner : IsSemSync I_T → IsSemSync boxSem

theorem BoxSemBridge.shrPlace_split_timeless {I_T boxSem : SemTyInterp T GF pc}
    (br : BoxSemBridge pc I_T boxSem)
    (hInnerSplit : ∀ p' u', ∃ (Spine : IProp GF) (Core : Qp → IProp GF),
      Persistent (PROP := IProp GF) Spine ∧ Fractional (PROP := IProp GF) Core ∧
      (∀ q, Timeless (PROP := IProp GF) (Core q)) ∧
      (∀ γt q, I_T.shrPlace γt q p' u' ⊣⊢@{IProp GF} Spine ∗ Core q))
    (p : MrPlace) (u : LLBCVal) :
    ∃ (Spine : IProp GF) (Core : Qp → IProp GF),
      Persistent (PROP := IProp GF) Spine ∧ Fractional (PROP := IProp GF) Core ∧
      (∀ q, Timeless (PROP := IProp GF) (Core q)) ∧
      (∀ γt q, boxSem.shrPlace γt q p u ⊣⊢@{IProp GF} Spine ∗ Core q) := by
  obtain ⟨S, C, hP, hF, hT, hEq⟩ :=
    boxShrPlace_split_timeless_aux pc I_T boxSem.resolvedTy.ty hInnerSplit p u
  exact ⟨S, C, hP, hF, hT, fun γt q => (br.shrPlace_iff γt q p u).trans (hEq γt q)⟩

private theorem boxSemBridge_send_of_iff {I_T boxSem : SemTyInterp T GF pc}
    (hown : ∀ γt p v, boxSem.ownPlace γt p v ⊣⊢@{IProp GF} boxOwnPlace pc I_T boxSem.resolvedTy.ty γt p v)
    (hona : ∀ γt v, boxSem.ownNoAddr γt v ⊣⊢@{IProp GF} boxOwnNoAddr pc I_T γt v)
    (hs : IsSemSend I_T) : IsSemSend boxSem := by
  constructor
  · intro γt₁ γt₂ p v
    refine (hown γt₁ p v).1.trans (BI.Entails.trans ?_ (hown γt₂ p v).2)
    cases v <;> dsimp only [boxOwnPlace]
    all_goals try exact .rfl
    · dsimp only [boxInnerSlot]
      iintro ⟨Hpts, %id, %sz, %al, %hp, Htok, Hin⟩
      isplitl [Hpts]; · iexact Hpts
      iexists id, sz, al; isplitr; · { ipureintro; exact hp }
      isplitl [Htok]; · iexact Htok
      iapply hs.1 γt₁ γt₂ _ _ $$ Hin
  · intro γt₁ γt₂ v
    refine (hona γt₁ v).1.trans (BI.Entails.trans ?_ (hona γt₂ v).2)
    cases v <;> dsimp only [boxOwnNoAddr]
    all_goals try exact .rfl
    · dsimp only [boxInnerSlot]
      iintro ⟨%id, %sz, %al, %hp, Htok, Hin⟩
      iexists id, sz, al; isplitr; · { ipureintro; exact hp }
      isplitl [Htok]; · iexact Htok
      iapply hs.1 γt₁ γt₂ _ _ $$ Hin

private theorem boxSemBridge_sync_of_iff {I_T boxSem : SemTyInterp T GF pc}
    (hshr : ∀ γt q p u, boxSem.shrPlace γt q p u ⊣⊢@{IProp GF} boxShrPlace pc I_T boxSem.resolvedTy.ty γt q p u)
    (hs : IsSemSync I_T) : IsSemSync boxSem := by
  intro γt₁ γt₂ q p u
  refine (hshr γt₁ q p u).1.trans (BI.Entails.trans ?_ (hshr γt₂ q p u).2)
  cases u <;> dsimp only [boxShrPlace]
  all_goals try exact .rfl
  · dsimp only [boxShrInnerSlot]
    iintro ⟨Hpts, %id, %sz, %al, %hp, #Hi, Hal, Hin⟩
    isplitl [Hpts]; · iexact Hpts
    iexists id, sz, al; isplitr; · { ipureintro; exact hp }
    isplitr; · iexact Hi
    isplitl [Hal]; · iexact Hal
    iapply hs γt₁ γt₂ q _ _ $$ Hin

/-- Direct `BoxSemBridge` for `boxSemTyInterp pc I_T hsized`. -/
theorem boxSemBridge_direct (pc : ProgCtx T) (I_T : SemTyInterp T GF pc)
    (hsized : I_T.resolvedTy.pointee.layout.isSized = true)
    (hz : ∀ v, I_T.shareSteps v = 0 ∧ I_T.unshareSteps v = 0) :
    BoxSemBridge pc I_T (boxSemTyInterp pc I_T hsized) where
  innerSized := hsized
  box_ty_eq := ⟨I_T.resolvedTy.pointee, rfl, rfl⟩
  zeroShareSteps v := by cases v with | box _ iv => exact hz iv | _ => exact ⟨rfl, rfl⟩
  ownPlace_iff _ _ _ := .rfl
  shrPlace_iff _ _ _ _ := .rfl
  unshareMask_box_sub _ _ := CoPset.subseteq_refl
  send_of_inner hs := boxSemTyInterp_send pc I_T hsized hs
  sync_of_inner hs := boxSemTyInterp_sync pc I_T hsized hs

private theorem boxOwnSlot_iff_tyApp (κ : InstCtx T GF pc SemCtx.empty)
    {I_T : SemTyInterp T GF pc} {inner : PolyTyId} {boxTy : Ty}
    (hInnerRes : TyApp.resolve? T pc κ (TyApp.ofPoly κ inner) false 64 = .ok I_T.resolvedTy)
    (hInnerEquiv : SemTyPredsEquiv I_T.preds (evalTyAppPreds κ (TyApp.ofPoly κ inner)))
    (γt : LLBCThreadId) (p p' : MrPlace) (iv : LLBCVal) :
    (∃ id sz al, ⌜p'.ptr.thin_pointer.provenance = some (id, ()) ∧
      p'.ptr.metadata = none ∧ p'.aligned = true ∧
      0 < p'.ptr.thin_pointer.addr ∧ al.isAligned p'.ptr.thin_pointer.addr = true ∧
      match TyApp.resolve? T pc κ (TyApp.ofPoly κ inner) false 64 with
      | .ok rty' => rty'.ty.layout? T = some (.Sized sz al) | .error _ => False⌝ ∗
      live_place_pts T pc.env p (.own 1) (.Ptr p'.ptr) boxTy ∗
      stackSlotTok T id .Heap p'.ptr.thin_pointer.addr sz al ∗
      evalOwnPlace κ (evalTyAppPreds κ) (TyApp.ofPoly κ inner) γt p' iv 64) ⊣⊢@{IProp GF}
    boxOwnPlace pc I_T boxTy γt p (.box p' iv) := by
  dsimp only [boxOwnPlace, boxInnerSlot]; rw [hInnerRes, ← evalTyAppPreds_ownPlace]; dsimp only
  have heq : (evalTyAppPreds κ (TyApp.ofPoly κ inner)).ownPlace γt p' iv ⊣⊢@{IProp GF}
      I_T.ownPlace γt p' iv := (hInnerEquiv.ownPlace_iff γt p' iv).symm
  isplit
  · iintro ⟨%id, %sz, %al, %hp, Hpts, Htok, Hin⟩
    isplitl [Hpts]; · iexact Hpts
    iexists id, sz, al; isplitr; · { ipureintro; exact hp }
    isplitl [Htok]; · iexact Htok
    iapply heq.mp; iexact Hin
  · iintro ⟨Hpts, %id, %sz, %al, %hp, Htok, Hin⟩
    iexists id, sz, al; isplitr; · { ipureintro; exact hp }
    isplitl [Hpts]; · iexact Hpts
    isplitl [Htok]; · iexact Htok
    iapply heq.mpr; iexact Hin

private theorem boxShrSlot_iff_tyApp (κ : InstCtx T GF pc SemCtx.empty)
    {I_T : SemTyInterp T GF pc} {inner : PolyTyId} {boxTy : Ty}
    (hInnerRes : TyApp.resolve? T pc κ (TyApp.ofPoly κ inner) false 64 = .ok I_T.resolvedTy)
    (hInnerEquiv : SemTyPredsEquiv I_T.preds (evalTyAppPreds κ (TyApp.ofPoly κ inner)))
    (γt : LLBCThreadId) (q : Qp) (p p' : MrPlace) (iu : LLBCVal) :
    (∃ id sz al, ⌜p'.ptr.thin_pointer.provenance = some (id, ()) ∧
      p'.ptr.metadata = none ∧ p'.aligned = true ∧
      0 < p'.ptr.thin_pointer.addr ∧ al.isAligned p'.ptr.thin_pointer.addr = true ∧
      match TyApp.resolve? T pc κ (TyApp.ofPoly κ inner) false 64 with
      | .ok rty' => rty'.ty.layout? T = some (.Sized sz al) | .error _ => False⌝ ∗
      live_place_pts T pc.env p (.own q) (.Ptr p'.ptr) boxTy ∗
      alloc_info (T := T) id .Heap p'.ptr.thin_pointer.addr sz al ∗
      (if sz.bytesNat = 0 then alloc_alive (T := T) id .Heap sz (.own q) else emp) ∗
      evalShrPlace κ (evalTyAppPreds κ) (TyApp.ofPoly κ inner) γt q p' iu 64) ⊣⊢@{IProp GF}
    boxShrPlace pc I_T boxTy γt q p (.box p' iu) := by
  dsimp only [boxShrPlace, boxShrInnerSlot]; rw [hInnerRes, ← evalTyAppPreds_shrPlace]; dsimp only
  have heq : (evalTyAppPreds κ (TyApp.ofPoly κ inner)).shrPlace γt q p' iu ⊣⊢@{IProp GF}
      I_T.shrPlace γt q p' iu := (hInnerEquiv.shrPlace_iff γt q p' iu).symm
  isplit
  · iintro ⟨%id, %sz, %al, %hp, Hpts, #Hi, Hal, Hin⟩
    isplitl [Hpts]; · iexact Hpts
    iexists id, sz, al; isplitr; · { ipureintro; exact hp }
    isplitr; · iexact Hi
    isplitl [Hal]; · iexact Hal
    iapply heq.mp; iexact Hin
  · iintro ⟨Hpts, %id, %sz, %al, %hp, #Hi, Hal, Hin⟩
    iexists id, sz, al; isplitr; · { ipureintro; exact hp }
    isplitl [Hpts]; · iexact Hpts
    isplitr; · iexact Hi
    isplitl [Hal]; · iexact Hal
    iapply heq.mpr; iexact Hin

private theorem boxNoAddrSlot_iff_tyApp (κ : InstCtx T GF pc SemCtx.empty)
    {I_T : SemTyInterp T GF pc} {inner : PolyTyId}
    (hInnerRes : TyApp.resolve? T pc κ (TyApp.ofPoly κ inner) false 64 = .ok I_T.resolvedTy)
    (hInnerEquiv : SemTyPredsEquiv I_T.preds (evalTyAppPreds κ (TyApp.ofPoly κ inner)))
    (γt : LLBCThreadId) (p' : MrPlace) (iv : LLBCVal) :
    (∃ id sz al, ⌜p'.ptr.thin_pointer.provenance = some (id, ()) ∧
      p'.ptr.metadata = none ∧ p'.aligned = true ∧
      0 < p'.ptr.thin_pointer.addr ∧ al.isAligned p'.ptr.thin_pointer.addr = true ∧
      match TyApp.resolve? T pc κ (TyApp.ofPoly κ inner) false 64 with
      | .ok rty' => rty'.ty.layout? T = some (.Sized sz al) | .error _ => False⌝ ∗
      stackSlotTok T id .Heap p'.ptr.thin_pointer.addr sz al ∗
      evalOwnPlace κ (evalTyAppPreds κ) (TyApp.ofPoly κ inner) γt p' iv 64) ⊣⊢@{IProp GF}
    boxOwnNoAddr pc I_T γt (.box p' iv) := by
  dsimp only [boxOwnNoAddr, boxInnerSlot]; rw [hInnerRes, ← evalTyAppPreds_ownPlace]; dsimp only
  have heq : (evalTyAppPreds κ (TyApp.ofPoly κ inner)).ownPlace γt p' iv ⊣⊢@{IProp GF}
      I_T.ownPlace γt p' iv := (hInnerEquiv.ownPlace_iff γt p' iv).symm
  isplit <;> iintro ⟨%id, %sz, %al, %hp, Htok, Hin⟩ <;> iexists id, sz, al <;>
    (isplitr; · { ipureintro; exact hp }) <;> (isplitl [Htok]; · iexact Htok)
  · iapply heq.mp; iexact Hin
  · iapply heq.mpr; iexact Hin

/-- `BoxSemBridge` for built-in `PolyTyDef.Box inner alloc?` evaluated via `evalPolyTySem`. -/
theorem boxSemBridge_of_polyBox
    (hFuel : BundleFuelStable T pc.bundle) (κ : InstCtx T GF pc SemCtx.empty)
    {boxPty : PolyTyId} {rty : ResolvedTy} {inner : PolyTyId} {alloc? : Option PolyTyId}
    (hres : κ.resolvePoly? boxPty false 64 = .ok rty)
    (hgp : getPolyTy? pc.bundle boxPty = .ok (.Box inner alloc?))
    (hShareable : ShareablePoly κ boxPty) (I_T : SemTyInterp T GF pc)
    (hsized : I_T.resolvedTy.pointee.layout.isSized = true)
    (hz : ∀ v, I_T.shareSteps v = 0 ∧ I_T.unshareSteps v = 0)
    (hInnerRes : TyApp.resolve? T pc κ (TyApp.ofPoly κ inner) false 64 = .ok I_T.resolvedTy)
    (hInnerEquiv : SemTyPredsEquiv I_T.preds (evalTyAppPreds κ (TyApp.ofPoly κ inner)))
    (hInnerShare : ∀ iv, shareStepsApp κ (TyApp.ofPoly κ inner) iv 64 = I_T.shareSteps iv)
    (hInnerUnshare : ∀ iu, unshareStepsApp κ (TyApp.ofPoly κ inner) iu 64 = I_T.unshareSteps iu)
    (hInnerMask : ∀ iu, unshareMaskApp κ SemCtxShareWf.empty (TyApp.ofPoly κ inner) iu 64 ⊆ I_T.unshareMask iu)
    (hBoxPt : ∃ innerPi : PointeeInfo, rty.ty = .Ptr (.Box innerPi) ∧ innerPi.layout = I_T.resolvedTy.pointee.layout) :
    BoxSemBridge pc I_T
      (evalPolyTySem hFuel SemCtxPredsWf.empty SemCtxOwnValWf.empty SemCtxShareWf.empty
        κ hres hShareable) := by
  let boxSem := evalPolyTySem hFuel SemCtxPredsWf.empty SemCtxOwnValWf.empty SemCtxShareWf.empty
    κ hres hShareable
  have h1 : TyApp.resolve? T pc κ (TyApp.ofPoly κ boxPty) false 64 = .ok rty :=
    (TyApp.resolve?_ofPoly pc κ boxPty false 64).trans hres
  have h1w : TyApp.resolve? T pc κ (TyApp.polyWith true boxPty ((List.range κ.tyArgs.length).map .base)
      κ.constArgs ((List.range κ.traitArgs.length).map .clause)) false 64 = .ok rty := by
    simpa [TyApp.polyWith_true, TyApp.ofPoly] using h1
  unfold TyApp.ofPoly at h1
  have hrl := resolveList?_ofPoly_base κ 64
  have htrs := resolveTraitArgs?_ofPoly_clause κ
  have hown : ∀ γt p v, boxSem.ownPlace γt p v ⊣⊢@{IProp GF} boxOwnPlace pc I_T boxSem.resolvedTy.ty γt p v := by
    intro γt p v; change ownValPlace κ γt p boxPty v ⊣⊢@{IProp GF} boxOwnPlace pc I_T rty.ty γt p v
    unfold ownValPlace TyApp.ofPoly; rw [evalTyAppPreds_ownPlace, evalOwnPlace_poly]; unfold evalOwnPlacePoly
    simp only [TyApp.polyWith_true, h1, hrl, htrs, hgp]
    cases v with
    | bot | loanMut _ | loanShr _ _ => exact .rfl
    | box p' iv => exact boxOwnSlot_iff_tyApp κ hInnerRes hInnerEquiv γt p p' iv
    | _ => exact .rfl
  have hshr : ∀ γt q p u, boxSem.shrPlace γt q p u ⊣⊢@{IProp GF} boxShrPlace pc I_T boxSem.resolvedTy.ty γt q p u := by
    intro γt q p u; change shrValPlace κ γt q p boxPty u ⊣⊢@{IProp GF} boxShrPlace pc I_T rty.ty γt q p u
    unfold shrValPlace TyApp.ofPoly; rw [evalTyAppPreds_shrPlace, evalShrPlace_poly]; unfold evalShrPlacePoly
    simp only [TyApp.polyWith_true, h1, hrl, htrs, hgp]
    cases u with
    | box p' iu => exact boxShrSlot_iff_tyApp κ hInnerRes hInnerEquiv γt q p p' iu
    | _ => exact .rfl
  have hona : ∀ γt v, boxSem.ownNoAddr γt v ⊣⊢@{IProp GF} boxOwnNoAddr pc I_T γt v := by
    intro γt v; change ownValNoAddr κ γt boxPty v ⊣⊢@{IProp GF} boxOwnNoAddr pc I_T γt v
    unfold ownValNoAddr TyApp.ofPoly; rw [evalTyAppPreds_ownNoAddr, evalOwnNoAddr_poly]; unfold evalOwnNoAddrPoly
    simp only [TyApp.polyWith_true, h1, hrl, htrs, hgp]
    cases v with
    | box p' iv => exact boxNoAddrSlot_iff_tyApp κ hInnerRes hInnerEquiv γt p' iv
    | _ => exact .rfl
  refine ⟨hsized, hBoxPt, ?_, hown, hshr, ?_,
    boxSemBridge_send_of_iff hown hona, boxSemBridge_sync_of_iff hshr⟩
  · intro v; change shareStepsPoly κ boxPty v = 0 ∧ unshareStepsPoly κ boxPty v = 0
    unfold shareStepsPoly unshareStepsPoly TyApp.ofPoly
    rw [← TyApp.polyWith_true, shareStepsApp_polyWith, unshareStepsApp_polyWith]
    unfold shareStepsPolyApp unshareStepsPolyApp; simp only [h1w, hrl, htrs, hgp]
    cases v with
    | box _ iv =>
      change shareStepsApp κ (TyApp.ofPoly κ inner) iv 64 = 0 ∧
        unshareStepsApp κ (TyApp.ofPoly κ inner) iv 64 = 0
      rw [hInnerShare iv, hInnerUnshare iv]; exact hz iv
    | _ => exact ⟨rfl, rfl⟩
  · intro p' iu
    change unshareMaskPoly κ SemCtxShareWf.empty boxPty (.box p' iu) ⊆ I_T.unshareMask iu
    unfold unshareMaskPoly TyApp.ofPoly
    rw [← TyApp.polyWith_true, unshareMaskApp_box κ SemCtxShareWf.empty h1w hrl htrs hgp p' iu 64]
    exact hInnerMask iu

/-- `BoxSemBridge` for Charon `alloc::boxed::Box<T, Global>` (`adt.isBox = true`)
    evaluated via `evalPolyTySem`. -/
theorem boxSemBridge_of_adtBox
    (hFuel : BundleFuelStable T pc.bundle) (κ : InstCtx T GF pc SemCtx.empty)
    {boxPty : PolyTyId} {rty : ResolvedTy} {declId : Nat}
    {tArgs : List PolyTyId} {cArgs' : List PolyConst} {trArgs' : List TraitRefId}
    {adt : PolyAdtDecl} {mConsts' : List Int} {rTraits' : List ResolvedTraitRef} {inner : PolyTyId}
    (hres : κ.resolvePoly? boxPty false 64 = .ok rty)
    (hgp : getPolyTy? pc.bundle boxPty = .ok (.Adt declId tArgs cArgs' trArgs'))
    (hadt : findAdt? pc.bundle declId = .ok adt) (hna : ∀ inner', adt.kind ≠ .Alias inner')
    (hct : resolveConstsAndTraitsLocal T pc.bundle κ.monoEnv cArgs' trArgs' 63 = .ok (mConsts', rTraits'))
    (hbox : adt.isBox = true) (ht0 : tArgs[0]? = some inner)
    (hShareable : ShareablePoly κ boxPty) (I_T : SemTyInterp T GF pc)
    (hsized : I_T.resolvedTy.pointee.layout.isSized = true)
    (hz : ∀ v, I_T.shareSteps v = 0 ∧ I_T.unshareSteps v = 0)
    (hInnerRes : TyApp.resolve? T pc κ (TyApp.ofPoly κ inner) false 64 = .ok I_T.resolvedTy)
    (hInnerEquiv : SemTyPredsEquiv I_T.preds (evalTyAppPreds κ (TyApp.ofPoly κ inner)))
    (hInnerShare : ∀ iv, shareStepsApp κ (TyApp.ofPoly κ inner) iv 64 = I_T.shareSteps iv)
    (hInnerUnshare : ∀ iu, unshareStepsApp κ (TyApp.ofPoly κ inner) iu 64 = I_T.unshareSteps iu)
    (hInnerMask : ∀ iu, unshareMaskApp κ SemCtxShareWf.empty (TyApp.ofPoly κ inner) iu 64 ⊆ I_T.unshareMask iu)
    (hBoxPt : ∃ innerPi : PointeeInfo, rty.ty = .Ptr (.Box innerPi) ∧ innerPi.layout = I_T.resolvedTy.pointee.layout) :
    BoxSemBridge pc I_T
      (evalPolyTySem hFuel SemCtxPredsWf.empty SemCtxOwnValWf.empty SemCtxShareWf.empty
        κ hres hShareable) := by
  let boxSem := evalPolyTySem hFuel SemCtxPredsWf.empty SemCtxOwnValWf.empty SemCtxShareWf.empty
    κ hres hShareable
  have h1 : TyApp.resolve? T pc κ (TyApp.ofPoly κ boxPty) false 64 = .ok rty :=
    (TyApp.resolve?_ofPoly pc κ boxPty false 64).trans hres
  have h1w : TyApp.resolve? T pc κ (TyApp.polyWith true boxPty ((List.range κ.tyArgs.length).map .base)
      κ.constArgs ((List.range κ.traitArgs.length).map .clause)) false 64 = .ok rty := by
    simpa [TyApp.polyWith_true, TyApp.ofPoly] using h1
  unfold TyApp.ofPoly at h1
  have hrl := resolveList?_ofPoly_base κ 64
  have htrs := resolveTraitArgs?_ofPoly_clause κ
  dsimp only [InstCtx.monoEnv] at hct
  have hnone : (SemCtx.empty (T := T) (GF := GF) (pc := pc)).adtEnv declId = none := rfl
  have hown : ∀ γt p v, boxSem.ownPlace γt p v ⊣⊢@{IProp GF} boxOwnPlace pc I_T boxSem.resolvedTy.ty γt p v := by
    intro γt p v; change ownValPlace κ γt p boxPty v ⊣⊢@{IProp GF} boxOwnPlace pc I_T rty.ty γt p v
    unfold ownValPlace TyApp.ofPoly; rw [evalTyAppPreds_ownPlace, evalOwnPlace_poly]; unfold evalOwnPlacePoly
    simp only [TyApp.polyWith_true, h1, hrl, htrs, hgp]
    cases v with
    | bot | loanMut _ | loanShr _ _ => exact .rfl
    | box p' iv =>
      dsimp only; rw [hadt, hct]; dsimp only
      cases hk : adt.kind with
      | Alias inner' => exact absurd hk (hna inner')
      | _ => dsimp only; rw [hnone]; simp only [hbox, ht0, ↓reduceIte]; exact boxOwnSlot_iff_tyApp κ hInnerRes hInnerEquiv γt p p' iv
    | _ =>
      dsimp only [boxOwnPlace]; rw [hadt, hct]; dsimp only
      cases hk : adt.kind with
      | Alias inner' => exact absurd hk (hna inner')
      | _ => dsimp only; rw [hnone]; simp only [hbox, ht0, ↓reduceIte]; exact .rfl
  have hshr : ∀ γt q p u, boxSem.shrPlace γt q p u ⊣⊢@{IProp GF} boxShrPlace pc I_T boxSem.resolvedTy.ty γt q p u := by
    intro γt q p u; change shrValPlace κ γt q p boxPty u ⊣⊢@{IProp GF} boxShrPlace pc I_T rty.ty γt q p u
    unfold shrValPlace TyApp.ofPoly; rw [evalTyAppPreds_shrPlace, evalShrPlace_poly]; unfold evalShrPlacePoly
    simp only [TyApp.polyWith_true, h1, hrl, htrs, hgp]; rw [hadt, hct]; dsimp only
    cases hk : adt.kind with
    | Alias inner' => exact absurd hk (hna inner')
    | _ =>
      dsimp only; rw [hnone]; simp only [hbox, ht0, ↓reduceIte]
      cases u with
      | box p' iu => exact boxShrSlot_iff_tyApp κ hInnerRes hInnerEquiv γt q p p' iu
      | _ => exact .rfl
  have hona : ∀ γt v, boxSem.ownNoAddr γt v ⊣⊢@{IProp GF} boxOwnNoAddr pc I_T γt v := by
    intro γt v; change ownValNoAddr κ γt boxPty v ⊣⊢@{IProp GF} boxOwnNoAddr pc I_T γt v
    unfold ownValNoAddr TyApp.ofPoly; rw [evalTyAppPreds_ownNoAddr, evalOwnNoAddr_poly]; unfold evalOwnNoAddrPoly
    simp only [TyApp.polyWith_true, h1, hrl, htrs, hgp]
    cases v with
    | bot | loanMut _ | loanShr _ _ => exact .rfl
    | box p' iv =>
      dsimp only; rw [hadt, hct]; dsimp only
      cases hk : adt.kind with
      | Alias inner' => exact absurd hk (hna inner')
      | _ => dsimp only; rw [hnone]; simp only [hbox, ht0, ↓reduceIte]; exact boxNoAddrSlot_iff_tyApp κ hInnerRes hInnerEquiv γt p' iv
    | _ =>
      dsimp only [boxOwnNoAddr]; rw [hadt, hct]; dsimp only
      cases hk : adt.kind with
      | Alias inner' => exact absurd hk (hna inner')
      | _ => dsimp only; rw [hnone]; simp only [hbox, ht0, ↓reduceIte]; exact .rfl
  refine ⟨hsized, hBoxPt, ?_, hown, hshr, ?_,
    boxSemBridge_send_of_iff hown hona, boxSemBridge_sync_of_iff hshr⟩
  · intro v; change shareStepsPoly κ boxPty v = 0 ∧ unshareStepsPoly κ boxPty v = 0
    unfold shareStepsPoly unshareStepsPoly TyApp.ofPoly
    rw [← TyApp.polyWith_true, shareStepsApp_polyWith, unshareStepsApp_polyWith]
    unfold shareStepsPolyApp unshareStepsPolyApp; simp only [h1w, hrl, htrs, hgp]
    rw [hadt, hct]; dsimp only
    cases hk : adt.kind with
    | Alias inner' => exact absurd hk (hna inner')
    | _ =>
      dsimp only; rw [hnone]; simp only [hbox, ht0, ↓reduceIte]
      cases v with
      | box _ iv =>
        change shareStepsApp κ (TyApp.ofPoly κ inner) iv 64 = 0 ∧
          unshareStepsApp κ (TyApp.ofPoly κ inner) iv 64 = 0
        rw [hInnerShare iv, hInnerUnshare iv]; exact hz iv
      | _ => exact ⟨rfl, rfl⟩
  · intro p' iu
    change unshareMaskPoly κ SemCtxShareWf.empty boxPty (.box p' iu) ⊆ I_T.unshareMask iu
    unfold unshareMaskPoly TyApp.ofPoly
    rw [← TyApp.polyWith_true, unshareMaskApp_polyWith]
    unfold unshareMaskPolyApp; simp only [h1w, hrl, htrs, hgp]; rw [hadt, hct]; dsimp only
    cases hk : adt.kind with
    | Alias inner' => exact absurd hk (hna inner')
    | _ =>
      dsimp only
      split
      · rename_i hbad; rw [hnone] at hbad; cases hbad
      · simp only [hbox, ht0, ↓reduceIte]; exact hInnerMask iu

end BoxSemTyInterp

/-! ## Section 2: `boxHiTyRel` Combinator, Markers, & Inner-Hole Accessors -/

section BoxHiTyRelSection

variable {T : Type} [Target T] {GF : BundledGFunctors} {hlc : HasLC}
  [InvGS_gen hlc GF] [BasicMemGS T GF] [LLBCBaseGS GF]
  {Eff : _root_.ITree.Effect.{0}} {pc : ProgCtx T}

/-- Layer-2 `ownRel` for `Box<T>`. -/
def boxOwnRel (H_T : HiTyRel T GF Eff pc) (γt : LLBCThreadId) (a : H_T.HiTy) :
    LLBCVal → IProp GF
  | .box _ v_in => H_T.ownRel γt a v_in
  | _ => iprop(⌜False⌝)

/-- Layer-2 `shrRel` for `Box<T>` (indexed by `H_T.ShrWit`). -/
def boxShrRel (H_T : HiTyRel T GF Eff pc) (γt : LLBCThreadId) (q : Qp) (a : H_T.HiTy)
    (w : H_T.ShrWit) : LLBCVal → IProp GF
  | .box _ u_in => H_T.shrRel γt q a w u_in
  | _ => iprop(⌜False⌝)

/-- Layer-2 `hiOwnVal` for `Box<T>`: holds the heap `stackSlotTok`, decoded inner `MrValue`
    points-to, `val_valid`, and `H_T.hiOwnVal`. -/
def boxHiOwnVal (H_T : HiTyRel T GF Eff pc) (γt : LLBCThreadId) (a : H_T.HiTy) :
    MrValue → IProp GF
  | .Ptr ptr =>
    let p_heap : MrPlace := { ptr := ptr, aligned := true }
    iprop(∃ (id : AllocId) (sz : Size) (al : Align) (inner_mv : MrValue),
      ⌜ptr.thin_pointer.provenance = some (id, ()) ∧
        ptr.metadata = none ∧ 0 < ptr.thin_pointer.addr ∧
        al.isAligned ptr.thin_pointer.addr = true ∧
        H_T.semInterp.resolvedTy.ty.layout? T = some (.Sized sz al)⌝ ∗
      stackSlotTok T id .Heap ptr.thin_pointer.addr sz al ∗
      live_place_pts T pc.env p_heap (.own 1) inner_mv H_T.semInterp.resolvedTy.ty ∗
      val_valid T pc.env inner_mv H_T.semInterp.resolvedTy.ty ∗
      H_T.hiOwnVal γt a inner_mv)
  | _ => iprop(⌜False⌝)

/-- `Timeless` dereferenceability token for `Box<T>` (`alloc_info ∗ alloc_alive (.own 1)`),
    supporting `hi_check_deref` for arbitrary `H_T` (including `Cell<u32>`, `SpinMutex<u32>`,
    and open generic `T`). -/
def boxHiDerefTok (T : Type) [Target T] {GF : BundledGFunctors} {hlc : HasLC}
    [InvGS_gen hlc GF] [BasicMemGS T GF] [LLBCBaseGS GF]
    {Eff : _root_.ITree.Effect.{0}} {pc : ProgCtx T}
    (H_T : HiTyRel T GF Eff pc) : MrValue → IProp GF
  | .Ptr ptr =>
    iprop(∃ (id : AllocId) (sz : Size) (al : Align),
      ⌜ptr.thin_pointer.provenance = some (id, ()) ∧
        ptr.metadata = none ∧
        H_T.semInterp.resolvedTy.ty.layout? T = some (.Sized sz al)⌝ ∗
      alloc_info (T := T) id .Heap ptr.thin_pointer.addr sz al ∗
      alloc_alive (T := T) id .Heap sz (.own 1))
  | _ => iprop(⌜False⌝)

instance instTimelessBoxHiDerefTok (H_T : HiTyRel T GF Eff pc) (mv : MrValue) :
    Timeless (PROP := IProp GF) (boxHiDerefTok T H_T mv) := by
  cases mv <;> unfold boxHiDerefTok <;> infer_instance

private theorem boxHiOwnVal_acc_deref_aux (H_T : HiTyRel T GF Eff pc)
    (γt : LLBCThreadId) (a : H_T.HiTy) (mv : MrValue) :
    boxHiOwnVal H_T γt a mv ⊢@{IProp GF}
      boxHiDerefTok T H_T mv ∗ (boxHiDerefTok T H_T mv -∗ boxHiOwnVal H_T γt a mv) := by
  cases mv with
  | Ptr ptr =>
    dsimp only [boxHiOwnVal, boxHiDerefTok]
    let p_heap : MrPlace := { ptr := ptr, aligned := true }
    iintro ⟨%id, %sz, %al, %inner_mv, %hp, Htok, Hpts, #Hval, Hhi⟩
    have hprov : ptr.thin_pointer.provenance = some (id, ()) := hp.1
    have hmeta : ptr.metadata = none := hp.2.1
    have hlay : H_T.semInterp.resolvedTy.ty.layout? T = some (.Sized sz al) := hp.2.2.2.2
    by_cases hz : sz.bytesNat = 0
    · iunfold stackSlotTok at Htok
      icases Htok with ⟨#Hinfo, Hal⟩
      have Hal_eq : (if sz.bytesNat = 0 then alloc_alive (T := T) (GF := GF) id .Heap sz (.own 1) else emp) ⊢@{IProp GF}
          alloc_alive (T := T) id .Heap sz (.own 1) := by simp [hz]
      ihave Hal0 := Hal_eq $$ Hal
      isplitl [Hal0]
      · iexists id, sz, al; isplitr; · { ipureintro; exact ⟨hprov, hmeta, hlay⟩ }
        iframe Hinfo Hal0
      · iintro ⟨%id', %sz', %al', %hp', _, Hal'⟩
        have hid : id = id' := by have h := hp'.1; rw [hprov] at h; cases h; rfl
        subst hid
        have hsz : sz = sz' := by have h := hp'.2.2; rw [hlay] at h; cases h; rfl
        subst hsz
        iexists id, sz, al, inner_mv; isplitr; · { ipureintro; exact hp }
        isplitl [Hal']
        · unfold stackSlotTok; simp only [hz, ↓reduceIte]; iframe Hinfo Hal'
        · iframe Hpts Hval Hhi
    · have hpos : sz.bytesNat > 0 := Nat.pos_of_ne_zero hz
      have hdq : scaleDFrac (.own 1) (qpMulNat sz.bytesNat hpos (qp_nat_inv_default sz.bytesNat)) = .own 1 := by
        simp [scaleDFrac, qp_nat_inv_default_pos sz.bytesNat hpos, qpMulNat_qp_nat_inv, qp_one_mul]
      icases (live_place_pts_to_raw_and_alive pc.env p_heap (.own 1) inner_mv
          H_T.semInterp.resolvedTy.ty sz al hlay hpos).mp $$ Hpts with
        ⟨%id', %kind, %ba, %asz, %aal, %hpa, #Hinfo', Hpts_raw, Hal⟩
      have hid : id = id' := by
        have h1 : p_heap.ptr.thin_pointer.provenance = some (id, ()) := hprov
        rw [h1] at hpa; cases hpa.1; rfl
      subst hid
      iunfold stackSlotTok at Htok; icases Htok with ⟨#Hinfo, _⟩
      ihave %heq := alloc_info_agree (T := T) id .Heap kind ptr.thin_pointer.addr ba sz asz al aal $$ Hinfo Hinfo'
      obtain ⟨rfl, rfl, rfl, rfl⟩ := heq; rw [hdq]
      isplitl [Hal]
      · iexists id, sz, al; isplitr; · { ipureintro; exact ⟨hprov, hmeta, hlay⟩ }; iframe Hinfo Hal
      · iintro ⟨%id', %sz', %al', %hp', _, Hal'⟩
        have hid : id = id' := by have h := hp'.1; rw [hprov] at h; cases h; rfl
        subst hid
        have hsz : sz = sz' := by have h := hp'.2.2; rw [hlay] at h; cases h; rfl
        subst hsz
        iexists id, sz, al, inner_mv; isplitr; · { ipureintro; exact hp }
        isplitr [Hpts_raw Hal' Hhi]
        · unfold stackSlotTok; simp only [hz, ↓reduceIte]
          isplitr
          · iexact Hinfo
          · itrivial
        · isplitl [Hpts_raw Hal']
          · iapply (live_place_pts_to_raw_and_alive pc.env p_heap (.own 1) inner_mv
              H_T.semInterp.resolvedTy.ty sz al hlay hpos).mpr
            iexists id, .Heap, ptr.thin_pointer.addr, sz, al
            isplitr; · { ipureintro; exact hpa }
            isplitr; · iexact Hinfo
            isplitl [Hpts_raw]; · iexact Hpts_raw
            rw [hdq]; iexact Hal'
          · iframe Hval Hhi
  | _ => dsimp only [boxHiOwnVal]; exact false_entails

private theorem boxHiDerefTok_check_deref_aux (H_T : HiTyRel T GF Eff pc)
    (boxTy : Ty) (innerPi : PointeeInfo)
    (hty : boxTy = .Ptr (.Box innerPi))
    (hlay_pi : innerPi.layout = H_T.semInterp.resolvedTy.pointee.layout)
    [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF]
    (SpawnOblig : ThreadId → Thread (BasicMem T) → IProp GF)
    (Ms : CoPset) (tid : ThreadId) (mv : MrValue) :
    boxHiDerefTok T H_T mv ⊢@{IProp GF}
      WPi (embedLangStep tid (pc.env.checkValueDerefLang mv boxTy).run) @>
        langH T SpawnOblig NoErrPost; Ms {{ fun () => boxHiDerefTok T H_T mv }} := by
  subst hty
  cases mv with
  | Ptr ptr =>
    dsimp only [boxHiDerefTok]
    iintro ⟨%id, %sz, %al, %⟨hprov, hmeta, hlay⟩, #Hinfo, Hal⟩
    have hpt_lay : innerPi.layout = .Sized sz al := by
      have h1 := H_T.semInterp.tyWf.layout_eq; rw [hlay] at h1
      exact hlay_pi.trans (Option.some.inj h1).symm
    have hsz : pc.env.computeSize innerPi.layout ptr.metadata = .ret sz := by
      rw [hpt_lay, hmeta]; rfl
    have hge : 0 ≤ ptr.thin_pointer.addr - ptr.thin_pointer.addr := by
      rw [Int.sub_self]; exact Int.le_refl 0
    have hle : (ptr.thin_pointer.addr - ptr.thin_pointer.addr) + sz.bytes ≤ sz.bytes := by
      rw [Int.sub_self, Int.zero_add]; exact Int.le_refl _
    unfold GlobalEnv.checkValueDerefLang
    have Halive := iwp_checkPtrDerefLang_alive (T := T) (GF := GF) SpawnOblig NoErrPost tid (Ms := Ms)
      pc.env ptr (.Box innerPi) innerPi sz id .Heap ptr.thin_pointer.addr sz al (.own 1)
      rfl hsz hprov hge hle
    icases Halive $$ [Hal] with Hwp
    · iframe Hinfo Hal
    iapply wpi_wand $$ Hwp
    iintro %u Hal'; cases u
    iexists id, sz, al; isplitr; · { ipureintro; exact ⟨hprov, hmeta, hlay⟩ }
    iframe Hinfo Hal'
  | _ => dsimp only [boxHiDerefTok]; exact false_entails

/-- Generic Layer-2 `Box<T>` `HiTyRel` combinator over any `BoxSemBridge`. -/
def boxHiTyRelWithSem (H_T : HiTyRel T GF Eff pc) (boxSem : SemTyInterp T GF pc)
    (br : BoxSemBridge pc H_T.semInterp boxSem) : HiTyRel T GF Eff pc where
  HiTy := H_T.HiTy
  ShrWit := H_T.ShrWit
  inh := H_T.inh
  semInterp := boxSem
  zeroShareSteps := br.zeroShareSteps
  ownRel := boxOwnRel H_T
  hiOwnVal := boxHiOwnVal H_T
  shrRel := boxShrRel H_T
  ownRel_wf γt a v := by
    cases v with
    | box p' v_in =>
      dsimp only [boxOwnRel]; iintro Hown
      icases H_T.ownRel_wf γt a v_in $$ Hown with %hwf; ipureintro
      simp only [LLBCVal.isUnshared_box, LLBCVal.hasNoLoans_box, LLBCVal.hasNoBot_box, hasNoOuterAdt_box]
      exact ⟨hwf.1, hwf.2.1, hwf.2.2.1, trivial⟩
    | _ => dsimp only [boxOwnRel]; exact false_entails
  shrRel_wf γt q a w u := by
    cases u with
    | box p' u_in =>
      dsimp only [boxShrRel]; iintro Hshr
      icases H_T.shrRel_wf γt q a w u_in $$ Hshr with %hwf; ipureintro
      simp only [LLBCVal.hasNoLoans_box, LLBCVal.hasNoBot_box, hasNoOuterAdt_box]
      exact ⟨hwf.1, hwf.2.1, trivial⟩
    | _ => dsimp only [boxShrRel]; exact false_entails
  shrRel_fractional γt a w u := by
    cases u with
    | box _ u_in => exact H_T.shrRel_fractional γt a w u_in
    | _ => dsimp only [boxShrRel]; exact fractional_false
  hiUnshareMask a w u := match u with | .box _ u_in => H_T.hiUnshareMask a w u_in | _ => ∅
  hiUnshareMask_sub a w u := by
    cases u with | box _ u_in => exact H_T.hiUnshareMask_sub a w u_in | _ => exact LawfulSet.empty_subset
  hi_share γt p a v E F hsub := by
    cases v with
    | box p_heap v_in =>
      dsimp only [boxOwnRel, boxShrRel]; iintro ⟨Hown, Hpl, Hpool⟩
      icases (br.ownPlace_iff γt p (.box p_heap v_in)).mp $$ Hpl with Hpl'
      iunfold boxOwnPlace at Hpl'; iunfold boxInnerSlot at Hpl'
      icases Hpl' with ⟨Hpts, %id, %sz, %al, %hp, Htok, Hpl_in⟩
      imod (H_T.hi_share γt p_heap a v_in E F hsub) $$ [Hown Hpl_in Hpool] with
        ⟨%w, %u_in, %hsh, Hshr_in, Hspl_in, Hpool'⟩
      · iframe Hown Hpl_in Hpool
      imodintro; iexists w, (.box p_heap u_in)
      isplitr; · ipureintro; exact .box hsh
      isplitl [Hshr_in]; · iexact Hshr_in
      isplitr [Hpool']
      · iapply (br.shrPlace_iff γt 1 p (.box p_heap u_in)).mpr
        dsimp only [boxShrPlace, boxShrInnerSlot]; iunfold stackSlotTok at Htok
        icases Htok with ⟨#Hi, Hal⟩
        isplitl [Hpts]; · iexact Hpts
        iexists id, sz, al; isplitr; · { ipureintro; exact hp }
        iframe Hi Hal Hspl_in
      · iexact Hpool'
    | _ => dsimp only [boxOwnRel]; iintro ⟨%hf, _⟩; cases hf
  hi_unshare γt p a w u E F hsub := by
    cases u with
    | box p_heap u_in =>
      dsimp only [boxShrRel, boxOwnRel]; iintro ⟨Hshr, Hspl, Hpool⟩
      icases (br.shrPlace_iff γt 1 p (.box p_heap u_in)).mp $$ Hspl with Hspl'
      iunfold boxShrPlace at Hspl'; iunfold boxShrInnerSlot at Hspl'
      icases Hspl' with ⟨Hpts, %id, %sz, %al, %hp, #Hi, Hal, Hspl_in⟩
      imod (H_T.hi_unshare γt p_heap a w u_in E F hsub) $$ [Hshr Hspl_in Hpool] with
        ⟨%v_in', %hsh, Hown_in, Hpl_in, Hpool'⟩
      · iframe Hshr Hspl_in Hpool
      imodintro; iexists (.box p_heap v_in')
      isplitr; · ipureintro; exact .box hsh
      isplitl [Hown_in]; · iexact Hown_in
      isplitr [Hpool']
      · iapply (br.ownPlace_iff γt p (.box p_heap v_in')).mpr
        dsimp only [boxOwnPlace, boxInnerSlot]
        isplitl [Hpts]; · iexact Hpts
        iexists id, sz, al; isplitr; · { ipureintro; exact hp }
        isplitr [Hpl_in]
        · unfold stackSlotTok; iframe Hi Hal
        · iexact Hpl_in
      · iexact Hpool'
    | _ => dsimp only [boxShrRel]; iintro ⟨%hf, _⟩; cases hf
  hi_load_val γt p a v _ := by
    cases v with
    | box p_heap v_in =>
      dsimp only [boxOwnRel, boxHiOwnVal]; iintro ⟨Hown, Hpl⟩
      icases (br.ownPlace_iff γt p (.box p_heap v_in)).mp $$ Hpl with Hpl'
      iunfold boxOwnPlace at Hpl'; iunfold boxInnerSlot at Hpl'
      icases Hpl' with ⟨Hpts, %id, %sz, %al, %hp, Htok, Hpl_in⟩
      icases live_place_pts_extract_valid pc.env p (.own 1) (.Ptr p_heap.ptr)
          boxSem.resolvedTy.ty $$ Hpts with ⟨Hpts', #Hval_box⟩
      icases H_T.hi_load_val γt p_heap a v_in br.innerSized $$ [Hown Hpl_in] with
        ⟨%inner_mv, Hpts_in, #Hval_in, Hhi_in⟩
      · iframe Hown Hpl_in
      iexists (.Ptr p_heap.ptr)
      isplitl [Hpts']; · iexact Hpts'
      isplitr; · iexact Hval_box
      have hp_eq : ({ ptr := p_heap.ptr, aligned := true } : MrPlace) = p_heap := by
        rcases p_heap with ⟨ptr, al_b⟩; have hal_t : al_b = true := hp.2.2.1; subst hal_t; rfl
      iexists id, sz, al, inner_mv
      isplitr; · { ipureintro; exact ⟨hp.1, hp.2.1, hp.2.2.2.1, hp.2.2.2.2.1, hp.2.2.2.2.2⟩ }
      isplitl [Htok]; · iexact Htok
      isplitl [Hpts_in]; · rw [hp_eq]; iexact Hpts_in
      iframe Hval_in Hhi_in
    | _ => dsimp only [boxOwnRel]; iintro ⟨%hf, _⟩; cases hf
  hiDerefTok := boxHiDerefTok T H_T
  hiDerefTok_timeless := instTimelessBoxHiDerefTok H_T
  hiOwnVal_acc_deref := boxHiOwnVal_acc_deref_aux H_T
  hi_check_deref := by
    intro _ _ _ SpawnOblig Ms tid mv
    rcases br.box_ty_eq with ⟨innerPi, hty, hlay_pi⟩
    exact boxHiDerefTok_check_deref_aux H_T boxSem.resolvedTy.ty innerPi hty hlay_pi
      SpawnOblig Ms tid mv
  hi_store_val γt p' a mv E _ hsub := by
    cases mv with
    | Ptr ptr =>
      dsimp only [boxHiOwnVal, boxOwnRel]
      let p_heap : MrPlace := { ptr := ptr, aligned := true }
      iintro ⟨Hpts_box, ⟨%id, %sz, %al, %inner_mv, %hp, Htok, Hpts_in, _, Hhi_in⟩⟩
      imod (H_T.hi_store_val γt p_heap a inner_mv E br.innerSized hsub) $$ [Hpts_in Hhi_in] with
        ⟨%v_in', Hown_in, Hpl_in⟩
      · iframe Hpts_in Hhi_in
      imodintro; iexists (.box p_heap v_in')
      isplitl [Hown_in]; · iexact Hown_in
      iapply (br.ownPlace_iff γt p' (.box p_heap v_in')).mpr
      dsimp only [boxOwnPlace, boxInnerSlot]
      isplitl [Hpts_box]; · iexact Hpts_box
      iexists id, sz, al; isplitr; · { ipureintro; exact ⟨hp.1, hp.2.1, rfl, hp.2.2⟩ }
      iframe Htok Hpl_in
    | _ => dsimp only [boxHiOwnVal]; iintro ⟨_, %hf⟩; cases hf
  dropItree := H_T.dropItree

/-- Direct Layer-2 `Box<T>` `HiTyRel` combinator over `boxSemTyInterp`. -/
def boxHiTyRel (H_T : HiTyRel T GF Eff pc)
    (hsized : H_T.semInterp.resolvedTy.pointee.layout.isSized = true) :
    HiTyRel T GF Eff pc :=
  let boxSem := boxSemTyInterp pc H_T.semInterp hsized
  boxHiTyRelWithSem H_T boxSem (boxSemBridge_direct pc H_T.semInterp hsized H_T.zeroShareSteps)

/-- Layer-2 `Box<T>` `HiTyRel` combinator over built-in `PolyTyDef.Box`. -/
noncomputable def boxHiTyRel_of_polyBox
    (hFuel : BundleFuelStable T pc.bundle) (κ : InstCtx T GF pc SemCtx.empty)
    {boxPty : PolyTyId} {rty : ResolvedTy} {inner : PolyTyId} {alloc? : Option PolyTyId}
    (hres : κ.resolvePoly? boxPty false 64 = .ok rty)
    (hgp : getPolyTy? pc.bundle boxPty = .ok (.Box inner alloc?))
    (hShareable : ShareablePoly κ boxPty) (H_T : HiTyRel T GF Eff pc)
    (hsized : H_T.semInterp.resolvedTy.pointee.layout.isSized = true)
    (hInnerRes : TyApp.resolve? T pc κ (TyApp.ofPoly κ inner) false 64 = .ok H_T.semInterp.resolvedTy)
    (hInnerEquiv : SemTyPredsEquiv H_T.semInterp.preds (evalTyAppPreds κ (TyApp.ofPoly κ inner)))
    (hInnerShare : ∀ iv, shareStepsApp κ (TyApp.ofPoly κ inner) iv 64 = H_T.semInterp.shareSteps iv)
    (hInnerUnshare : ∀ iu, unshareStepsApp κ (TyApp.ofPoly κ inner) iu 64 = H_T.semInterp.unshareSteps iu)
    (hInnerMask : ∀ iu, unshareMaskApp κ SemCtxShareWf.empty (TyApp.ofPoly κ inner) iu 64 ⊆
      H_T.semInterp.unshareMask iu)
    (hBoxPt : ∃ innerPi : PointeeInfo,
      rty.ty = .Ptr (.Box innerPi) ∧ innerPi.layout = H_T.semInterp.resolvedTy.pointee.layout) :
    HiTyRel T GF Eff pc :=
  let boxSem := evalPolyTySem hFuel SemCtxPredsWf.empty SemCtxOwnValWf.empty SemCtxShareWf.empty
    κ hres hShareable
  boxHiTyRelWithSem H_T boxSem
    (boxSemBridge_of_polyBox hFuel κ hres hgp hShareable H_T.semInterp hsized H_T.zeroShareSteps
      hInnerRes hInnerEquiv hInnerShare hInnerUnshare hInnerMask hBoxPt)

/-- Layer-2 `Box<T>` `HiTyRel` combinator over Charon `alloc::boxed::Box<T, Global>` (`adt.isBox`). -/
noncomputable def boxHiTyRel_of_adtBox
    (hFuel : BundleFuelStable T pc.bundle) (κ : InstCtx T GF pc SemCtx.empty)
    {boxPty : PolyTyId} {rty : ResolvedTy} {declId : Nat}
    {tArgs : List PolyTyId} {cArgs' : List PolyConst} {trArgs' : List TraitRefId}
    {adt : PolyAdtDecl} {mConsts' : List Int} {rTraits' : List ResolvedTraitRef} {inner : PolyTyId}
    (hres : κ.resolvePoly? boxPty false 64 = .ok rty)
    (hgp : getPolyTy? pc.bundle boxPty = .ok (.Adt declId tArgs cArgs' trArgs'))
    (hadt : findAdt? pc.bundle declId = .ok adt) (hna : ∀ inner', adt.kind ≠ .Alias inner')
    (hct : resolveConstsAndTraitsLocal T pc.bundle κ.monoEnv cArgs' trArgs' 63 = .ok (mConsts', rTraits'))
    (hbox : adt.isBox = true) (ht0 : tArgs[0]? = some inner)
    (hShareable : ShareablePoly κ boxPty) (H_T : HiTyRel T GF Eff pc)
    (hsized : H_T.semInterp.resolvedTy.pointee.layout.isSized = true)
    (hInnerRes : TyApp.resolve? T pc κ (TyApp.ofPoly κ inner) false 64 = .ok H_T.semInterp.resolvedTy)
    (hInnerEquiv : SemTyPredsEquiv H_T.semInterp.preds (evalTyAppPreds κ (TyApp.ofPoly κ inner)))
    (hInnerShare : ∀ iv, shareStepsApp κ (TyApp.ofPoly κ inner) iv 64 = H_T.semInterp.shareSteps iv)
    (hInnerUnshare : ∀ iu, unshareStepsApp κ (TyApp.ofPoly κ inner) iu 64 = H_T.semInterp.unshareSteps iu)
    (hInnerMask : ∀ iu, unshareMaskApp κ SemCtxShareWf.empty (TyApp.ofPoly κ inner) iu 64 ⊆
      H_T.semInterp.unshareMask iu)
    (hBoxPt : ∃ innerPi : PointeeInfo,
      rty.ty = .Ptr (.Box innerPi) ∧ innerPi.layout = H_T.semInterp.resolvedTy.pointee.layout) :
    HiTyRel T GF Eff pc :=
  let boxSem := evalPolyTySem hFuel SemCtxPredsWf.empty SemCtxOwnValWf.empty SemCtxShareWf.empty
    κ hres hShareable
  boxHiTyRelWithSem H_T boxSem
    (boxSemBridge_of_adtBox hFuel κ hres hgp hadt hna hct hbox ht0 hShareable H_T.semInterp
      hsized H_T.zeroShareSteps hInnerRes hInnerEquiv hInnerShare hInnerUnshare hInnerMask hBoxPt)

section BoxMarkersAndAccessors

theorem boxHiTyRelWithSem_hiPureDrop (H_T : HiTyRel T GF Eff pc) (boxSem : SemTyInterp T GF pc)
    (br : BoxSemBridge pc H_T.semInterp boxSem) [hd : HiPureDrop H_T] :
    HiPureDrop (boxHiTyRelWithSem H_T boxSem br) :=
  ⟨fun a => hd.dropItree_eq a⟩

instance instHiPureDropBoxHiTyRel (H_T : HiTyRel T GF Eff pc)
    (hsized : H_T.semInterp.resolvedTy.pointee.layout.isSized = true) [HiPureDrop H_T] :
    HiPureDrop (boxHiTyRel H_T hsized) :=
  boxHiTyRelWithSem_hiPureDrop H_T _ (boxSemBridge_direct pc H_T.semInterp hsized H_T.zeroShareSteps)

theorem boxHiTyRelWithSem_hiSend (H_T : HiTyRel T GF Eff pc) (boxSem : SemTyInterp T GF pc)
    (br : BoxSemBridge pc H_T.semInterp boxSem) [hs : HiSend H_T] :
    HiSend (boxHiTyRelWithSem H_T boxSem br) where
  sem_send := br.send_of_inner hs.sem_send
  ownRel_send γt₁ γt₂ a v := by
    cases v with | box _ v_in => exact hs.ownRel_send γt₁ γt₂ a v_in | _ => exact .rfl
  hiOwnVal_send γt₁ γt₂ a mv := by
    cases mv with
    | Ptr ptr =>
      dsimp only [boxHiTyRelWithSem, boxHiOwnVal]
      iintro ⟨%id, %sz, %al, %inner_mv, %hp, Htok, Hpts, #Hval, Hhi⟩
      iexists id, sz, al, inner_mv; isplitr; · { ipureintro; exact hp }
      isplitl [Htok]; · iexact Htok
      isplitl [Hpts]; · iexact Hpts
      isplitr; · iexact Hval
      iapply hs.hiOwnVal_send γt₁ γt₂ a inner_mv $$ Hhi
    | _ => exact .rfl

instance instHiSendBoxHiTyRel (H_T : HiTyRel T GF Eff pc)
    (hsized : H_T.semInterp.resolvedTy.pointee.layout.isSized = true) [HiSend H_T] :
    HiSend (boxHiTyRel H_T hsized) :=
  boxHiTyRelWithSem_hiSend H_T _ (boxSemBridge_direct pc H_T.semInterp hsized H_T.zeroShareSteps)

theorem boxHiTyRelWithSem_hiSync (H_T : HiTyRel T GF Eff pc) (boxSem : SemTyInterp T GF pc)
    (br : BoxSemBridge pc H_T.semInterp boxSem) [hs : HiSync H_T] :
    HiSync (boxHiTyRelWithSem H_T boxSem br) where
  sem_sync := br.sync_of_inner hs.sem_sync
  shrRel_sync γt₁ γt₂ q a w u := by
    cases u with | box _ u_in => exact hs.shrRel_sync γt₁ γt₂ q a w u_in | _ => exact .rfl
  shrRel_split_timeless a w u := by
    cases u with
    | box _ u_in => exact hs.shrRel_split_timeless a w u_in
    | _ => exact split_timeless_false _ fun _ _ => by dsimp only [boxHiTyRelWithSem, boxShrRel]; exact .rfl
  shrPlace_split_timeless p u := br.shrPlace_split_timeless hs.shrPlace_split_timeless p u

instance instHiSyncBoxHiTyRel (H_T : HiTyRel T GF Eff pc)
    (hsized : H_T.semInterp.resolvedTy.pointee.layout.isSized = true) [HiSync H_T] :
    HiSync (boxHiTyRel H_T hsized) :=
  boxHiTyRelWithSem_hiSync H_T _ (boxSemBridge_direct pc H_T.semInterp hsized H_T.zeroShareSteps)

theorem boxHiTyRelWithSem_hiAgree (H_T : HiTyRel T GF Eff pc) (boxSem : SemTyInterp T GF pc)
    (br : BoxSemBridge pc H_T.semInterp boxSem) [ha : HiAgree H_T] :
    HiAgree (boxHiTyRelWithSem H_T boxSem br) where
  ownRel_agree γt a₁ a₂ v := by
    cases v with
    | box _ v_in => exact ha.ownRel_agree γt a₁ a₂ v_in
    | _ => dsimp only [boxHiTyRelWithSem, boxOwnRel]; iintro %hf _; cases hf
  shrRel_agree γt q₁ q₂ a₁ a₂ w₁ w₂ u := by
    cases u with
    | box _ u_in => exact ha.shrRel_agree γt q₁ q₂ a₁ a₂ w₁ w₂ u_in
    | _ => dsimp only [boxHiTyRelWithSem, boxShrRel]; iintro %hf _; cases hf

instance instHiAgreeBoxHiTyRel (H_T : HiTyRel T GF Eff pc)
    (hsized : H_T.semInterp.resolvedTy.pointee.layout.isSized = true) [HiAgree H_T] :
    HiAgree (boxHiTyRel H_T hsized) :=
  boxHiTyRelWithSem_hiAgree H_T _ (boxSemBridge_direct pc H_T.semInterp hsized H_T.zeroShareSteps)

/-- Focus the heap-allocated inner `H_T.ownHiPlace γt p_heap a v_in` out of `Box<T>`'s
    `ownHiPlace` (e.g., for `*b` / `SymVal.boxDerefPtr`), returning a frame-preserving
    update wand for any updated `(a', v_in')`. -/
theorem box_ownHiPlace_acc_withSem (H_T : HiTyRel T GF Eff pc) (boxSem : SemTyInterp T GF pc)
    (br : BoxSemBridge pc H_T.semInterp boxSem)
    (γt : LLBCThreadId) (p p_heap : MrPlace) (a : H_T.HiTy) (v_in : LLBCVal) :
    (boxHiTyRelWithSem H_T boxSem br).ownHiPlace γt p a (.box p_heap v_in) ⊢@{IProp GF}
      H_T.ownHiPlace γt p_heap a v_in ∗
      (∀ (a' : H_T.HiTy) (v_in' : LLBCVal),
        H_T.ownHiPlace γt p_heap a' v_in' -∗
        (boxHiTyRelWithSem H_T boxSem br).ownHiPlace γt p a' (.box p_heap v_in')) := by
  unfold HiTyRel.ownHiPlace; dsimp only [boxHiTyRelWithSem, boxOwnRel]; iintro ⟨Hown, Hpl⟩
  icases (br.ownPlace_iff γt p (.box p_heap v_in)).mp $$ Hpl with Hpl'
  iunfold boxOwnPlace at Hpl'; iunfold boxInnerSlot at Hpl'
  icases Hpl' with ⟨Hpts, %id, %sz, %al, %hp, Htok, Hpl_in⟩
  isplitl [Hown Hpl_in]; · iframe Hown Hpl_in
  iintro %a' %v_in' ⟨Hown', Hpl_in'⟩; isplitl [Hown']; · iexact Hown'
  iapply (br.ownPlace_iff γt p (.box p_heap v_in')).mpr
  dsimp only [boxOwnPlace, boxInnerSlot]; isplitl [Hpts]; · iexact Hpts
  iexists id, sz, al; isplitr; · { ipureintro; exact hp }; iframe Htok Hpl_in'

/-- Specialization of `box_ownHiPlace_acc_withSem` to `boxHiTyRel`. -/
theorem box_ownHiPlace_acc (H_T : HiTyRel T GF Eff pc)
    (hsized : H_T.semInterp.resolvedTy.pointee.layout.isSized = true)
    (γt : LLBCThreadId) (p p_heap : MrPlace) (a : H_T.HiTy) (v_in : LLBCVal) :
    (boxHiTyRel H_T hsized).ownHiPlace γt p a (.box p_heap v_in) ⊢@{IProp GF}
      H_T.ownHiPlace γt p_heap a v_in ∗
      (∀ (a' : H_T.HiTy) (v_in' : LLBCVal),
        H_T.ownHiPlace γt p_heap a' v_in' -∗
        (boxHiTyRel H_T hsized).ownHiPlace γt p a' (.box p_heap v_in')) :=
  box_ownHiPlace_acc_withSem H_T _ (boxSemBridge_direct pc H_T.semInterp hsized H_T.zeroShareSteps)
    γt p p_heap a v_in

/-- Variant of `box_ownHiPlace_acc` that also exposes the stack slot `live_place_pts` of `p`
    plus `p_heap` alignment/provenance facts. -/
theorem box_ownHiPlace_focus_withSem (H_T : HiTyRel T GF Eff pc) (boxSem : SemTyInterp T GF pc)
    (br : BoxSemBridge pc H_T.semInterp boxSem)
    (γt : LLBCThreadId) (p p_heap : MrPlace) (a : H_T.HiTy) (v_in : LLBCVal) :
    (boxHiTyRelWithSem H_T boxSem br).ownHiPlace γt p a (.box p_heap v_in) ⊢@{IProp GF}
      ⌜p_heap.ptr.metadata = none ∧ p_heap.aligned = true ∧ 0 < p_heap.ptr.thin_pointer.addr⌝ ∗
      live_place_pts T pc.env p (.own 1) (.Ptr p_heap.ptr) boxSem.resolvedTy.ty ∗
      H_T.ownHiPlace γt p_heap a v_in ∗
      (∀ (a' : H_T.HiTy) (v_in' : LLBCVal),
        live_place_pts T pc.env p (.own 1) (.Ptr p_heap.ptr) boxSem.resolvedTy.ty -∗
        H_T.ownHiPlace γt p_heap a' v_in' -∗
        (boxHiTyRelWithSem H_T boxSem br).ownHiPlace γt p a' (.box p_heap v_in')) := by
  unfold HiTyRel.ownHiPlace; dsimp only [boxHiTyRelWithSem, boxOwnRel]; iintro ⟨Hown, Hpl⟩
  icases (br.ownPlace_iff γt p (.box p_heap v_in)).mp $$ Hpl with Hpl'
  iunfold boxOwnPlace at Hpl'; iunfold boxInnerSlot at Hpl'
  icases Hpl' with ⟨Hpts, %id, %sz, %al, %hp, Htok, Hpl_in⟩
  isplitr; · { ipureintro; exact ⟨hp.2.1, hp.2.2.1, hp.2.2.2.1⟩ }
  isplitl [Hpts]; · iexact Hpts
  isplitl [Hown Hpl_in]; · iframe Hown Hpl_in
  iintro %a' %v_in' Hpts' ⟨Hown', Hpl_in'⟩; isplitl [Hown']; · iexact Hown'
  iapply (br.ownPlace_iff γt p (.box p_heap v_in')).mpr
  dsimp only [boxOwnPlace, boxInnerSlot]; isplitl [Hpts']; · iexact Hpts'
  iexists id, sz, al; isplitr; · { ipureintro; exact hp }; iframe Htok Hpl_in'

/-- Focus the shared heap-allocated inner `H_T.shrHiPlace γt q p_heap a w u_in` out of `Box<T>`'s
    `shrHiPlace`. -/
theorem box_shrHiPlace_acc_withSem (H_T : HiTyRel T GF Eff pc) (boxSem : SemTyInterp T GF pc)
    (br : BoxSemBridge pc H_T.semInterp boxSem)
    (γt : LLBCThreadId) (q : Qp) (p p_heap : MrPlace)
    (a : H_T.HiTy) (w : H_T.ShrWit) (u_in : LLBCVal) :
    (boxHiTyRelWithSem H_T boxSem br).shrHiPlace γt q p a w (.box p_heap u_in) ⊢@{IProp GF}
      H_T.shrHiPlace γt q p_heap a w u_in ∗
      (H_T.shrHiPlace γt q p_heap a w u_in -∗
        (boxHiTyRelWithSem H_T boxSem br).shrHiPlace γt q p a w (.box p_heap u_in)) := by
  unfold HiTyRel.shrHiPlace; dsimp only [boxHiTyRelWithSem, boxShrRel]; iintro ⟨Hshr, Hpl⟩
  icases (br.shrPlace_iff γt q p (.box p_heap u_in)).mp $$ Hpl with Hpl'
  iunfold boxShrPlace at Hpl'; iunfold boxShrInnerSlot at Hpl'
  icases Hpl' with ⟨Hpts, %id, %sz, %al, %hp, #Hi, Hal, Hpl_in⟩
  isplitl [Hshr Hpl_in]; · iframe Hshr Hpl_in
  iintro ⟨Hshr', Hpl_in'⟩; isplitl [Hshr']; · iexact Hshr'
  iapply (br.shrPlace_iff γt q p (.box p_heap u_in)).mpr
  dsimp only [boxShrPlace, boxShrInnerSlot]; isplitl [Hpts]; · iexact Hpts
  iexists id, sz, al; isplitr; · { ipureintro; exact hp }
  isplitr; · iexact Hi
  iframe Hal Hpl_in'

/-- Specialization of `box_shrHiPlace_acc_withSem` to `boxHiTyRel`. -/
theorem box_shrHiPlace_acc (H_T : HiTyRel T GF Eff pc)
    (hsized : H_T.semInterp.resolvedTy.pointee.layout.isSized = true)
    (γt : LLBCThreadId) (q : Qp) (p p_heap : MrPlace)
    (a : H_T.HiTy) (w : H_T.ShrWit) (u_in : LLBCVal) :
    (boxHiTyRel H_T hsized).shrHiPlace γt q p a w (.box p_heap u_in) ⊢@{IProp GF}
      H_T.shrHiPlace γt q p_heap a w u_in ∗
      (H_T.shrHiPlace γt q p_heap a w u_in -∗
        (boxHiTyRel H_T hsized).shrHiPlace γt q p a w (.box p_heap u_in)) :=
  box_shrHiPlace_acc_withSem H_T _ (boxSemBridge_direct pc H_T.semInterp hsized H_T.zeroShareSteps)
    γt q p p_heap a w u_in

end BoxMarkersAndAccessors

end BoxHiTyRelSection

/-! ## Section 3: Unsized DST `[T]` Layer-3 `SemTyInterp` (`ValOwnDst` Integration) -/

section SliceSemTyInterp

variable {T : Type} [Target T] {GF : BundledGFunctors} {hlc : HasLC}
  [InvGS_gen hlc GF] [BasicMemGS T GF] [LLBCBaseGS GF] {pc : ProgCtx T}

omit [InvGS_gen hlc GF] [BasicMemGS T GF] [LLBCBaseGS GF] in
private theorem sized_pointee_cells_of_wf {rElem : ResolvedTy}
    (hwf : LLBC.Poly.ResolvedTyWf T pc.env.prog rElem)
    (hsized : rElem.pointee.layout.isSized = true) :
    ∃ sz al ecells, rElem.pointee.layout = .Sized sz al ∧
      rElem.ty.layout? T = some (.Sized sz al) ∧
      rElem.pointee.unsafe_cells = .Sized ecells := by
  obtain ⟨sz, al, hpl, hlay⟩ := sized_layout_of_isSized hwf hsized
  have hp := hwf.pointee_wf; unfold PointeeInfo.checkWf UnsafeCellStrategy.checkWf at hp; rw [hpl] at hp
  obtain ⟨_, _, huc_wf⟩ := except_bind_ok hp
  cases huc : rElem.pointee.unsafe_cells with
  | Sized ecells => exact ⟨sz, al, ecells, hpl, hlay, rfl⟩
  | _ => simp [huc, ensureWfPure] at huc_wf

/-- Canonical unsized `ResolvedTy` for DST slice `[T]` over sized element `rElem`. -/
def sliceResolvedTy (T : Type) [Target T] (rElem : ResolvedTy) (sz : Size) (al : Align)
    (ecells : List (Offset × Size)) : ResolvedTy where
  ty := .Slice rElem.ty
  pointee := {
    layout := .Slice sz al
    inhabited := true
    unsafe_cells := .Slice ecells
    freeze := rElem.pointee.freeze
    unpin := rElem.pointee.unpin
  }
  isPointeeOnly := rElem.isPointeeOnly
  poTree := PointeeOnlyTree.mkArray rElem.poTree
  nominalKey := .slice rElem.nominalKey
  rawUnpin? := rElem.rawUnpin?
  rawUnsafeUnpin? := rElem.rawUnsafeUnpin?

omit [InvGS_gen hlc GF] [BasicMemGS T GF] [LLBCBaseGS GF] in
private theorem ty_wf_checkAligned_mod {prog : Program} {ty : Ty} {sz : Size} {al : Align}
    (hwf : ty.Wf T prog) (hlay : ty.layout? T = some (.Sized sz al)) :
    (sz.bytes % al.bytes == 0) = true := by
  have h1 : ty.checkWf T prog = .ok () := by
    rw [Ty.Wf] at hwf
    cases hx : ty.checkWf T prog with
    | ok u => cases u; rfl
    | error _ => simp [hx, Except.isOk, Except.toBool] at hwf
  have hcl : (do
      let some layout := ty.layout? T | throwWf "Type: invalid layout"
      layout.checkWf T prog
      layout.checkAligned
      ensureWfPure (layout.metaKind == ty.metaKind)
        "Type::meta_kind() must match the Type::layout()'s kind") = .ok () := by
    cases hty : ty <;> rw [hty] at h1 <;> unfold Ty.checkWf at h1
    · exact (except_bind_unit_ok h1).2
    · exact h1
    · exact (except_bind_unit_ok h1).2
    · have h2 := (except_bind_unit_ok h1).2; dsimp only at h2
      split at h2
      · exact (except_bind_unit_ok h2).2
      · exact h2
      · simp [throwWf, bind, Except.bind] at h2
    · obtain ⟨_, _, h2⟩ := except_bind_ok h1
      have h5 := (except_bind_unit_ok (except_bind_unit_ok (except_bind_unit_ok h2).2).2).2
      dsimp only at h5
      split at h5
      · exact (except_bind_unit_ok h5).2
      · exact h5
    · have h3 := (except_bind_unit_ok (except_bind_unit_ok h1).2).2; dsimp only at h3
      split at h3
      · exact (except_bind_unit_ok h3).2
      · simp [throwWf, bind, Except.bind] at h3
    · have h2 := (except_bind_unit_ok h1).2; dsimp only at h2
      split at h2
      · exact (except_bind_unit_ok h2).2
      · simp [throwWf, bind, Except.bind] at h2
    · obtain ⟨_, _, h3⟩ := except_bind_ok (except_bind_unit_ok h1).2
      exact (except_bind_unit_ok h3).2
    · exact (except_bind_unit_ok (except_bind_unit_ok (except_bind_unit_ok
        (except_bind_unit_ok (except_bind_unit_ok h1).2).2).2).2).2
    · exact (except_bind_unit_ok h1).2
  rw [hlay] at hcl
  have hca := (except_bind_unit_ok (except_bind_unit_ok hcl).2).1
  unfold LayoutStrategy.checkAligned at hca
  exact ensureWfPure_ok hca

omit [InvGS_gen hlc GF] [BasicMemGS T GF] [LLBCBaseGS GF] in
theorem sliceResolvedTy_wf (pc : ProgCtx T) (rElem : ResolvedTy)
    (sz : Size) (al : Align) (ecells : List (Offset × Size))
    (hElemWf : LLBC.Poly.ResolvedTyWf T pc.env.prog rElem)
    (hpl : rElem.pointee.layout = .Sized sz al)
    (huc : rElem.pointee.unsafe_cells = .Sized ecells) :
    LLBC.Poly.ResolvedTyWf T pc.env.prog (sliceResolvedTy T rElem sz al ecells) := by
  have helay : rElem.ty.layout? T = some (.Sized sz al) := by rw [hElemWf.layout_eq, hpl]
  have hewf : rElem.ty.checkWf T pc.env.prog = .ok () := by
    have h := hElemWf.ty_wf; rw [Ty.Wf] at h
    cases hx : rElem.ty.checkWf T pc.env.prog with
    | ok u => cases u; rfl
    | error _ => simp [hx, Except.isOk, Except.toBool] at h
  have hep := hElemWf.pointee_wf; unfold PointeeInfo.checkWf at hep; rw [hpl, huc] at hep
  obtain ⟨hlay_sz, huc_wf⟩ := except_bind_unit_ok hep
  have hvsz : Target.validSize T sz = true := by
    unfold LayoutStrategy.checkWf at hlay_sz; exact ensureWfPure_ok hlay_sz
  have hlay_ty_ok : (Ty.Slice rElem.ty).layout? T = some (.Slice sz al) := by simp [Ty.layout?, helay]
  have hmod := ty_wf_checkAligned_mod hElemWf.ty_wf helay
  have hlay_wf_sl : LayoutStrategy.checkWf T pc.env.prog (.Slice sz al) = .ok () := by
    unfold LayoutStrategy.checkWf; rw [hvsz]; rfl
  have hlay_al_sl : LayoutStrategy.checkAligned (.Slice sz al) = .ok () := by
    unfold LayoutStrategy.checkAligned ensureWfPure; simp [hmod]
  refine ⟨?_, hlay_ty_ok, ?_, trivial⟩
  · rw [Ty.Wf]
    have hchk : Ty.checkWf T pc.env.prog (.Slice rElem.ty) = .ok () := by
      unfold Ty.checkWf; simp only [hewf, helay, bind, Except.bind]
      change (do
        let some layout := (Ty.Slice rElem.ty).layout? T | throwWf "Type: invalid layout"
        layout.checkWf T pc.env.prog
        layout.checkAligned
        ensureWfPure (layout.metaKind == (Ty.Slice rElem.ty).metaKind)
          "Type::meta_kind() must match the Type::layout()'s kind") = .ok ()
      simp only [hlay_ty_ok, hlay_wf_sl, hlay_al_sl, LayoutStrategy.metaKind, Ty.metaKind,
        beq_self_eq_true, ensureWfPure, bind, Except.bind]; rfl
    simp [sliceResolvedTy, hchk, Except.isOk, Except.toBool]
  · unfold PointeeInfo.checkWf UnsafeCellStrategy.checkWf
    simp only [sliceResolvedTy, hlay_wf_sl, bind, Except.bind]; exact huc_wf

/-- Pure metadata / alignment / non-null / `usize`-bound side condition for a slice place `p`. -/
def SlicePlacePure (T : Type) [Target T] (p : MrPlace) (al : Align) (len : Nat) : Prop :=
  p.ptr.metadata = some (.ElementCount (Int.ofNat len)) ∧
  p.aligned = true ∧
  al.isAligned p.ptr.thin_pointer.addr = true ∧
  p.ptr.thin_pointer.addr ≠ 0 ∧
  (IntType.usizeTy T).canRepresent (Int.ofNat len) = true

/-- Layer-3 `ownPlace` for unsized `[T]` over element `I_T : SemTyInterp`. -/
def sliceOwnPlace (I_T : SemTyInterp T GF pc) (sz : Size) (al : Align)
    (γt : LLBCThreadId) (p : MrPlace) : LLBCVal → IProp GF
  | .loanMut ℓ | .loanShr ℓ _ => iprop(ℓ ↦addr p)
  | .slice vs =>
    iprop(⌜SlicePlacePure T p al vs.length⌝ ∗
      [∗list] i ↦ v ∈ vs, I_T.ownPlace γt (sliceElemPlace p sz i) v)
  | _ => iprop(⌜False⌝)

/-- Layer-3 `shrPlace` for unsized `[T]` over element `I_T : SemTyInterp`. -/
def sliceShrPlace (I_T : SemTyInterp T GF pc) (sz : Size) (al : Align)
    (γt : LLBCThreadId) (q : Qp) (p : MrPlace) : LLBCVal → IProp GF
  | .slice us =>
    iprop(⌜SlicePlacePure T p al us.length⌝ ∗
      [∗list] i ↦ u ∈ us, I_T.shrPlace γt q (sliceElemPlace p sz i) u)
  | _ => iprop(⌜False⌝)

/-- Unshare mask for `[T]` as the finite union of element `I_T.unshareMask`s. -/
def sliceUnshareMask (I_T : SemTyInterp T GF pc) : LLBCVal → CoPset
  | .slice us => us.foldr (fun u acc => I_T.unshareMask u ∪ acc) ∅
  | _ => ∅

private theorem foldr_union_sub {α : Type _} (f : α → CoPset) (E : CoPset)
    (h : ∀ x, f x ⊆ E) : ∀ xs : List α, xs.foldr (fun x acc => f x ∪ acc) ∅ ⊆ E
  | [] => LawfulSet.empty_subset
  | x :: xs => copset_subset_union (h x) (foldr_union_sub f E h xs)

omit [Target T] [InvGS_gen hlc GF] [BasicMemGS T GF] [LLBCBaseGS GF] in
private theorem fractional_bigSepL_sliceElems
    (P : Qp → MrPlace → LLBCVal → IProp GF)
    (hfrac : ∀ p' u, Fractional (PROP := IProp GF) (fun q => P q p' u))
    (p : MrPlace) (sz : Size) :
    ∀ (k : Nat) (us : List LLBCVal),
      Fractional (PROP := IProp GF)
        (fun q => [∗list] i ↦ u ∈ us, P q (sliceElemPlace p sz (k + i)) u)
  | _, [] => by
    constructor; intro q₁ q₂; simp only [BigSepL.bigSepL_nil.to_eq]
    isplit <;> iintro _
    · isplitl [] <;> itrivial
    · itrivial
  | k, u :: us => by
    have hf_hd := hfrac (sliceElemPlace p sz (k + 0)) u
    have hf_tl := fractional_bigSepL_sliceElems P hfrac p sz (k + 1) us
    have hcomm : (fun q => ([∗list] i ↦ w ∈ us,
          P q (sliceElemPlace p sz (k + (i + 1))) w : IProp GF)) =
        (fun q => ([∗list] i ↦ w ∈ us,
          P q (sliceElemPlace p sz (k + 1 + i)) w : IProp GF)) := by
      funext q; apply BigSepL.bigSepL_eq; intro i w _; rw [show k + (i + 1) = k + 1 + i by omega]
    constructor; intro q₁ q₂
    rw [BigSepL.bigSepL_cons.to_eq, BigSepL.bigSepL_cons.to_eq, BigSepL.bigSepL_cons.to_eq]
    rw [congrFun hcomm (q₁ + q₂), congrFun hcomm q₁, congrFun hcomm q₂]
    isplit
    · iintro ⟨Hh, Ht⟩
      icases (hf_hd.fractional q₁ q₂).mp $$ Hh with ⟨Hh1, Hh2⟩
      icases (hf_tl.fractional q₁ q₂).mp $$ Ht with ⟨Ht1, Ht2⟩
      isplitl [Hh1 Ht1]
      · iframe Hh1 Ht1
      · iframe Hh2 Ht2
    · iintro ⟨⟨Hh1, Ht1⟩, ⟨Hh2, Ht2⟩⟩
      isplitl [Hh1 Hh2]
      · iapply (hf_hd.fractional q₁ q₂).mpr; iframe Hh1 Hh2
      · iapply (hf_tl.fractional q₁ q₂).mpr; iframe Ht1 Ht2

private theorem sliceElems_share_generic
    (ownEl shrEl : MrPlace → LLBCVal → IProp GF)
    (γt : LLBCThreadId) (p : MrPlace) (sz : Size) (E : CoPset)
    (hstep : ∀ p' v F, v.hasNoLoans = true → v.hasNoBot = true →
      ownEl p' v ∗ NaPool γt F ⊢@{IProp GF}
        |={E}=> ∃ u, ⌜ShareRel v u⌝ ∗ shrEl p' u ∗ NaPool γt F) :
    ∀ (k : Nat) (vs : List LLBCVal) (F : CoPset),
      vs.all LLBCVal.hasNoLoans = true → vs.all LLBCVal.hasNoBot = true →
      ([∗list] i ↦ v ∈ vs, ownEl (sliceElemPlace p sz (k + i)) v) ∗ NaPool γt F ⊢@{IProp GF}
        |={E}=> ∃ us : List LLBCVal, ⌜List.Forall₂ ShareRel vs us⌝ ∗
          ([∗list] i ↦ u ∈ us, shrEl (sliceElemPlace p sz (k + i)) u) ∗ NaPool γt F
  | _, [], _, _, _ => by
    rw [BigSepL.bigSepL_nil.to_eq]; iintro ⟨_, Hpool⟩; imodintro; iexists []
    isplitr; · ipureintro; exact .nil
    isplitr; · { rw [BigSepL.bigSepL_nil.to_eq]; itrivial }; · iexact Hpool
  | k, v :: vs, F, hno, hbot => by
    simp only [List.all_cons, Bool.and_eq_true] at hno hbot
    have hc1 : ([∗list] i ↦ w ∈ vs, ownEl (sliceElemPlace p sz (k + (i + 1))) w : IProp GF) =
        ([∗list] i ↦ w ∈ vs, ownEl (sliceElemPlace p sz (k + 1 + i)) w) := by
      apply BigSepL.bigSepL_eq; intro i w _; rw [show k + (i + 1) = k + 1 + i by omega]
    have hc2 : ∀ us : List LLBCVal,
        ([∗list] i ↦ u ∈ us, shrEl (sliceElemPlace p sz (k + (i + 1))) u : IProp GF) =
        ([∗list] i ↦ u ∈ us, shrEl (sliceElemPlace p sz (k + 1 + i)) u) := by
      intro us; apply BigSepL.bigSepL_eq; intro i u _; rw [show k + (i + 1) = k + 1 + i by omega]
    rw [BigSepL.bigSepL_cons.to_eq, hc1]; iintro ⟨⟨Hhd, Htl⟩, Hpool⟩
    imod hstep (sliceElemPlace p sz (k + 0)) v F hno.1 hbot.1 $$ [Hhd Hpool] with ⟨%u, %hrel, Hsh, Hpool1⟩
    · iframe Hhd Hpool
    imod sliceElems_share_generic ownEl shrEl γt p sz E hstep (k + 1) vs F hno.2 hbot.2 $$
      [Htl Hpool1] with ⟨%us, %hfa, Hshs, Hpool2⟩
    · iframe Htl Hpool1
    imodintro; iexists (u :: us); isplitr; · ipureintro; exact .cons hrel hfa
    isplitl [Hsh Hshs]; · { rw [BigSepL.bigSepL_cons.to_eq, hc2 us]; iframe Hsh Hshs }; · iexact Hpool2

private theorem sliceElems_unshare_generic
    (ownEl shrEl : MrPlace → LLBCVal → IProp GF) (maskOf : LLBCVal → CoPset)
    (γt : LLBCThreadId) (p : MrPlace) (sz : Size) (E : CoPset)
    (hstep : ∀ p' u F, maskOf u ⊆ E →
      shrEl p' u ∗ NaPool γt F ⊢@{IProp GF}
        |={E}=> ∃ v, ⌜ShareRel v u⌝ ∗ ownEl p' v ∗ NaPool γt F) :
    ∀ (k : Nat) (us : List LLBCVal) (F : CoPset),
      us.foldr (fun u acc => maskOf u ∪ acc) ∅ ⊆ E →
      ([∗list] i ↦ u ∈ us, shrEl (sliceElemPlace p sz (k + i)) u) ∗ NaPool γt F ⊢@{IProp GF}
        |={E}=> ∃ vs : List LLBCVal, ⌜List.Forall₂ ShareRel vs us⌝ ∗
          ([∗list] i ↦ v ∈ vs, ownEl (sliceElemPlace p sz (k + i)) v) ∗ NaPool γt F
  | _, [], _, _ => by
    rw [BigSepL.bigSepL_nil.to_eq]; iintro ⟨_, Hpool⟩; imodintro; iexists []
    isplitr; · ipureintro; exact .nil
    isplitr; · { rw [BigSepL.bigSepL_nil.to_eq]; itrivial }; · iexact Hpool
  | k, u :: us, F, hmask => by
    dsimp only [List.foldr] at hmask; have ⟨hm1, hm2⟩ := copset_union_subset hmask
    have hc1 : ([∗list] i ↦ w ∈ us, shrEl (sliceElemPlace p sz (k + (i + 1))) w : IProp GF) =
        ([∗list] i ↦ w ∈ us, shrEl (sliceElemPlace p sz (k + 1 + i)) w) := by
      apply BigSepL.bigSepL_eq; intro i w _; rw [show k + (i + 1) = k + 1 + i by omega]
    have hc2 : ∀ vs : List LLBCVal,
        ([∗list] i ↦ v ∈ vs, ownEl (sliceElemPlace p sz (k + (i + 1))) v : IProp GF) =
        ([∗list] i ↦ v ∈ vs, ownEl (sliceElemPlace p sz (k + 1 + i)) v) := by
      intro vs; apply BigSepL.bigSepL_eq; intro i v _; rw [show k + (i + 1) = k + 1 + i by omega]
    rw [BigSepL.bigSepL_cons.to_eq, hc1]; iintro ⟨⟨Hhd, Htl⟩, Hpool⟩
    imod hstep (sliceElemPlace p sz (k + 0)) u F hm1 $$ [Hhd Hpool] with ⟨%v, %hrel, Hown, Hpool1⟩
    · iframe Hhd Hpool
    imod sliceElems_unshare_generic ownEl shrEl maskOf γt p sz E hstep (k + 1) us F hm2 $$
      [Htl Hpool1] with ⟨%vs, %hfa, Howns, Hpool2⟩
    · iframe Htl Hpool1
    imodintro; iexists (v :: vs); isplitr; · ipureintro; exact .cons hrel hfa
    isplitl [Hown Howns]; · { rw [BigSepL.bigSepL_cons.to_eq, hc2 vs]; iframe Hown Howns }; · iexact Hpool2

omit [InvGS_gen hlc GF] [BasicMemGS T GF] [LLBCBaseGS GF] in
private theorem bigSepL_shift_zero {f : Nat → LLBCVal → IProp GF} (xs : List LLBCVal) :
    ([∗list] i ↦ x ∈ xs, f i x) = ([∗list] i ↦ x ∈ xs, f (0 + i) x) := by
  apply BigSepL.bigSepL_eq; intro i x _; simp

/-- Layer-3 unsized `SemTyInterp` (`isSized = false`) for `[T]` directly over `I_T : SemTyInterp`. -/
noncomputable def sliceSemTyInterp (pc : ProgCtx T) (I_T : SemTyInterp T GF pc)
    (hsized : I_T.resolvedTy.pointee.layout.isSized = true)
    (hz : ∀ v, I_T.shareSteps v = 0 ∧ I_T.unshareSteps v = 0) :
    SemTyInterp T GF pc :=
  let sz := Classical.choose (sized_pointee_cells_of_wf (pc := pc) I_T.tyWf hsized)
  let h1 := Classical.choose_spec (sized_pointee_cells_of_wf (pc := pc) I_T.tyWf hsized)
  let al := Classical.choose h1
  let h2 := Classical.choose_spec h1
  let ecells := Classical.choose h2
  let hspec := Classical.choose_spec h2
  {
    resolvedTy := sliceResolvedTy T I_T.resolvedTy sz al ecells
    tyWf := sliceResolvedTy_wf pc I_T.resolvedTy sz al ecells I_T.tyWf hspec.1 hspec.2.2
    isCycleStub_false := rfl
    concretizes := fun _ _ => iprop(⌜False⌝)
    ownNoAddr := fun _ _ => iprop(⌜False⌝)
    ownPlace := sliceOwnPlace I_T sz al
    shrPlace := sliceShrPlace I_T sz al
    unshareMask := sliceUnshareMask I_T
    unshareMask_sub := fun v_sh => by
      cases v_sh with
      | slice us => exact foldr_union_sub I_T.unshareMask ↑syncN I_T.unshareMask_sub us
      | _ => exact LawfulSet.empty_subset
    concretizes_persistent := fun _ _ => inferInstance
    concretizes_valid := fun _ _ => false_entails
    ownPlace_bot := fun _ _ hsz => by simp [sliceResolvedTy, LayoutStrategy.isSized] at hsz
    ownPlace_loanMut := fun _ _ _ => .rfl
    ownPlace_loanShr := fun _ _ _ _ => .rfl
    ownPlace_iff_ownVal := fun _ _ _ hsz => by simp [sliceResolvedTy, LayoutStrategy.isSized] at hsz
    shrPlace_fractional := fun γt p u => by
      cases u with
      | slice us =>
        dsimp only [sliceShrPlace]
        have hf := fractional_bigSepL_sliceElems (I_T.shrPlace γt) (I_T.shrPlace_fractional γt) p sz 0 us
        constructor; intro q₁ q₂
        have hf' : ([∗list] i ↦ u_i ∈ us, I_T.shrPlace γt (q₁ + q₂) (sliceElemPlace p sz i) u_i) ⊣⊢@{IProp GF}
            ([∗list] i ↦ u_i ∈ us, I_T.shrPlace γt q₁ (sliceElemPlace p sz i) u_i) ∗
            ([∗list] i ↦ u_i ∈ us, I_T.shrPlace γt q₂ (sliceElemPlace p sz i) u_i) := by
          rw [bigSepL_shift_zero (f := fun i u => I_T.shrPlace γt (q₁ + q₂) (sliceElemPlace p sz i) u),
              bigSepL_shift_zero (f := fun i u => I_T.shrPlace γt q₁ (sliceElemPlace p sz i) u),
              bigSepL_shift_zero (f := fun i u => I_T.shrPlace γt q₂ (sliceElemPlace p sz i) u)]
          exact hf.fractional q₁ q₂
        isplit
        · iintro ⟨%hp, Helems⟩; icases hf'.mp $$ Helems with ⟨H1, H2⟩
          isplitl [H1]; · { isplitr; · { ipureintro; exact hp }; iexact H1 }
          · isplitr; · { ipureintro; exact hp }; iexact H2
        · iintro ⟨⟨%hp1, H1⟩, ⟨_, H2⟩⟩
          isplitr; · ipureintro; exact hp1
          iapply hf'.mpr; iframe H1 H2
      | _ => dsimp only [sliceShrPlace]; exact fractional_false
    share_keyed := fun γt p v E F hno hbot => by
      cases v with
      | bot => simp at hbot
      | loanMut _ | loanShr _ _ => simp at hno
      | slice vs =>
        dsimp only [sliceOwnPlace, sliceShrPlace, step_fupdN]
        have hno_l : vs.all LLBCVal.hasNoLoans = true := by simpa using hno
        have hbot_l : vs.all LLBCVal.hasNoBot = true := by simpa using hbot
        iintro ⟨⟨%hp, Helems⟩, Hpool⟩
        have hstep := sliceElems_share_generic (I_T.ownPlace γt) (I_T.shrPlace γt 1) γt p sz E
          (fun p' v' F' hn hb => I_T.share_keyed_zero γt p' v' E F' hn hb (hz v').1) 0 vs F hno_l hbot_l
        rw [← bigSepL_shift_zero (f := fun i v => I_T.ownPlace γt (sliceElemPlace p sz i) v)] at hstep
        imod hstep $$ [Helems Hpool] with ⟨%us, %hfa, Hshs, Hpool'⟩
        · iframe Helems Hpool
        imodintro; iexists (.slice us); isplitr; · ipureintro; exact .slice hfa
        isplitr [Hpool']
        · isplitr; · { ipureintro; rw [← hfa.length_eq]; exact hp }
          rw [bigSepL_shift_zero (f := fun i u => I_T.shrPlace γt 1 (sliceElemPlace p sz i) u)]; iexact Hshs
        · iexact Hpool'
      | _ => dsimp only [sliceOwnPlace, step_fupdN]; iintro ⟨%hf, _⟩; cases hf
    unshare_keyed := fun γt p v_sh E F hmask => by
      cases v_sh with
      | slice us =>
        dsimp only [sliceShrPlace, sliceOwnPlace, sliceUnshareMask, step_fupdN] at hmask ⊢
        iintro ⟨⟨%hp, Helems⟩, Hpool⟩
        have hstep := sliceElems_unshare_generic (I_T.ownPlace γt) (I_T.shrPlace γt 1) I_T.unshareMask
          γt p sz E (fun p' u' F' hm => I_T.unshare_keyed_zero γt p' u' E F' hm (hz u').2) 0 us F hmask
        rw [← bigSepL_shift_zero (f := fun i u => I_T.shrPlace γt 1 (sliceElemPlace p sz i) u)] at hstep
        imod hstep $$ [Helems Hpool] with ⟨%vs, %hfa, Howns, Hpool'⟩
        · iframe Helems Hpool
        imodintro; iexists (.slice vs); isplitr; · ipureintro; exact .slice hfa
        isplitr [Hpool']
        · isplitr; · { ipureintro; rw [hfa.length_eq]; exact hp }
          rw [bigSepL_shift_zero (f := fun i v => I_T.ownPlace γt (sliceElemPlace p sz i) v)]; iexact Howns
        · iexact Hpool'
      | _ => dsimp only [sliceShrPlace, step_fupdN]; iintro ⟨%hf, _⟩; cases hf
  }

/-- Layer-3 unsized `SemTyInterp` (`isSized = false`) for `[T]` constructed directly from
    `LLBC.ownSlicePlace` and `LLBC.shrSlicePlace`. -/
noncomputable def sliceSemTyInterpOfDst
    (κ : InstCtx T GF pc SemCtx.empty) (elem : PolyTyId)
    {rElem : ResolvedTy} {sz : Size} {al : Align} {ecells : List (Offset × Size)}
    (hres : κ.resolvePoly? elem false 64 = .ok rElem)
    (hpl : rElem.pointee.layout = .Sized sz al)
    (huc : rElem.pointee.unsafe_cells = .Sized ecells)
    (hShareable : ShareablePoly κ elem)
    (hz : ∀ v, shareStepsPoly κ elem v = 0 ∧ unshareStepsPoly κ elem v = 0) :
    SemTyInterp T GF pc where
  resolvedTy := sliceResolvedTy T rElem sz al ecells
  tyWf := sliceResolvedTy_wf pc rElem sz al ecells (κ.resolvePoly?_wf hres) hpl huc
  isCycleStub_false := rfl
  concretizes _ _ := iprop(⌜False⌝)
  ownNoAddr _ _ := iprop(⌜False⌝)
  ownPlace γt p v :=
    match v with
    | .loanMut ℓ | .loanShr ℓ _ => iprop(ℓ ↦addr p)
    | .slice vs => LLBC.ownSlicePlace κ γt p elem vs
    | _ => iprop(⌜False⌝)
  shrPlace γt q p u :=
    match u with
    | .slice us => LLBC.shrSlicePlace κ γt q p elem us
    | _ => iprop(⌜False⌝)
  unshareMask := fun v_sh =>
    match v_sh with
    | .slice us => us.foldr (fun u acc => unshareMaskPoly κ SemCtxShareWf.empty elem u ∪ acc) ∅
    | _ => ∅
  unshareMask_sub := fun v_sh => by
    cases v_sh with
    | slice us => exact foldr_union_sub _ ↑syncN (fun u => unshareMaskPoly_sub κ SemCtxShareWf.empty elem u) us
    | _ => exact LawfulSet.empty_subset
  concretizes_persistent _ _ := inferInstance
  concretizes_valid _ _ := false_entails
  ownPlace_bot _ _ hsz := by simp [sliceResolvedTy, LayoutStrategy.isSized] at hsz
  ownPlace_loanMut _ _ _ := .rfl
  ownPlace_loanShr _ _ _ _ := .rfl
  ownPlace_iff_ownVal _ _ _ hsz := by simp [sliceResolvedTy, LayoutStrategy.isSized] at hsz
  shrPlace_fractional γt p u := by
    cases u with
    | slice us => exact LLBC.instFractionalShrSlicePlace κ γt p elem us
    | _ => exact fractional_false
  share_keyed γt p v E F hno hbot := by
    cases v with
    | bot => simp at hbot
    | loanMut _ | loanShr _ _ => simp at hno
    | slice vs =>
      dsimp only [step_fupdN]
      have hno_l : vs.all LLBCVal.hasNoLoans = true := by simpa using hno
      have hbot_l : vs.all LLBCVal.hasNoBot = true := by simpa using hbot
      iintro ⟨Hsl, Hpool⟩; iunfold LLBC.ownSlicePlace at Hsl
      icases Hsl with ⟨%rty', %sz', %al', %hp, Helems⟩
      have hstep := sliceElems_share_generic (fun p' v' => ownValPlace κ γt p' elem v')
        (fun p' u' => shrValPlace κ γt 1 p' elem u') γt p sz' E
        (fun p' v' F' hn hb => by
          have hs := shareValPlace κ SemCtxShareWf.empty elem hShareable γt p' v' E F' hn hb
          rw [(hz v').1] at hs; exact hs) 0 vs F hno_l hbot_l
      rw [← bigSepL_shift_zero (f := fun i v => ownValPlace κ γt (sliceElemPlace p sz' i) elem v)] at hstep
      imod hstep $$ [Helems Hpool] with ⟨%us, %hfa, Hshs, Hpool'⟩
      · iframe Helems Hpool
      imodintro; iexists (.slice us); isplitr; · ipureintro; exact .slice hfa
      isplitr [Hpool']
      · unfold LLBC.shrSlicePlace; iexists rty', sz', al'
        isplitr; · { ipureintro; rw [← hfa.length_eq]; exact hp }
        rw [bigSepL_shift_zero (f := fun i u => shrValPlace κ γt 1 (sliceElemPlace p sz' i) elem u)]; iexact Hshs
      · iexact Hpool'
    | _ => dsimp only [step_fupdN]; iintro ⟨%hf, _⟩; cases hf
  unshare_keyed γt p v_sh E F hmask := by
    cases v_sh with
    | slice us =>
      dsimp only [step_fupdN] at hmask ⊢
      iintro ⟨Hsl, Hpool⟩; iunfold LLBC.shrSlicePlace at Hsl
      icases Hsl with ⟨%rty', %sz', %al', %hp, Helems⟩
      have hstep := sliceElems_unshare_generic (fun p' v' => ownValPlace κ γt p' elem v')
        (fun p' u' => shrValPlace κ γt 1 p' elem u')
        (unshareMaskPoly κ SemCtxShareWf.empty elem) γt p sz' E
        (fun p' u' F' hm => by
          have hs := unshareValPlace κ SemCtxShareWf.empty elem hShareable γt p' u' E F' hm
          rw [(hz u').2] at hs; exact hs) 0 us F hmask
      rw [← bigSepL_shift_zero (f := fun i u => shrValPlace κ γt 1 (sliceElemPlace p sz' i) elem u)] at hstep
      imod hstep $$ [Helems Hpool] with ⟨%vs, %hfa, Howns, Hpool'⟩
      · iframe Helems Hpool
      imodintro; iexists (.slice vs); isplitr; · ipureintro; exact .slice hfa
      isplitr [Hpool']
      · unfold LLBC.ownSlicePlace; iexists rty', sz', al'
        isplitr; · { ipureintro; rw [hfa.length_eq]; exact hp }
        rw [bigSepL_shift_zero (f := fun i v => ownValPlace κ γt (sliceElemPlace p sz' i) elem v)]; iexact Howns
      · iexact Hpool'
    | _ => dsimp only [step_fupdN]; iintro ⟨%hf, _⟩; cases hf

theorem sliceOwnPlace_iff_ownSlicePlace
    (κ : InstCtx T GF pc SemCtx.empty) (elem : PolyTyId)
    (I_T : SemTyInterp T GF pc) (sz : Size) (al : Align)
    (hres : κ.resolvePoly? elem false 64 = .ok I_T.resolvedTy)
    (hlay : I_T.resolvedTy.ty.layout? T = some (.Sized sz al))
    (helem_iff : ∀ γt p' v', ownValPlace κ γt p' elem v' ⊣⊢@{IProp GF} I_T.ownPlace γt p' v')
    (γt : LLBCThreadId) (p : MrPlace) (vs : List LLBCVal) :
    sliceOwnPlace I_T sz al γt p (.slice vs) ⊣⊢@{IProp GF}
      LLBC.ownSlicePlace κ γt p elem vs := by
  unfold sliceOwnPlace LLBC.ownSlicePlace
  have hbig : ([∗list] i ↦ v ∈ vs, I_T.ownPlace γt (sliceElemPlace p sz i) v) ⊣⊢@{IProp GF}
      ([∗list] i ↦ v ∈ vs, ownValPlace κ γt (sliceElemPlace p sz i) elem v) := by
    isplit <;> iintro H <;> iapply BigSepL.bigSepL_mono <;> try iexact H
    · intro i v _; exact (helem_iff γt (sliceElemPlace p sz i) v).mpr
    · intro i v _; exact (helem_iff γt (sliceElemPlace p sz i) v).mp
  isplit
  · iintro ⟨%hp, Helems⟩; iexists I_T.resolvedTy, sz, al
    isplitr; · { ipureintro; exact ⟨hres, hlay, hp⟩ }; iapply hbig.mp; iexact Helems
  · iintro ⟨%rty', %sz', %al', %hp, Helems⟩
    have hr : rty' = I_T.resolvedTy := Except.ok.inj (hp.1.symm.trans hres); subst hr
    have hszal : sz' = sz ∧ al' = al := by
      have h := Option.some.inj (hp.2.1.symm.trans hlay); cases h; exact ⟨rfl, rfl⟩
    obtain ⟨rfl, rfl⟩ := hszal
    isplitr; · { ipureintro; exact hp.2.2 }; iapply hbig.mpr; iexact Helems

theorem sliceShrPlace_iff_shrSlicePlace
    (κ : InstCtx T GF pc SemCtx.empty) (elem : PolyTyId)
    (I_T : SemTyInterp T GF pc) (sz : Size) (al : Align)
    (hres : κ.resolvePoly? elem false 64 = .ok I_T.resolvedTy)
    (hlay : I_T.resolvedTy.ty.layout? T = some (.Sized sz al))
    (helem_iff : ∀ γt q p' u', shrValPlace κ γt q p' elem u' ⊣⊢@{IProp GF} I_T.shrPlace γt q p' u')
    (γt : LLBCThreadId) (q : Qp) (p : MrPlace) (us : List LLBCVal) :
    sliceShrPlace I_T sz al γt q p (.slice us) ⊣⊢@{IProp GF}
      LLBC.shrSlicePlace κ γt q p elem us := by
  unfold sliceShrPlace LLBC.shrSlicePlace
  have hbig : ([∗list] i ↦ u ∈ us, I_T.shrPlace γt q (sliceElemPlace p sz i) u) ⊣⊢@{IProp GF}
      ([∗list] i ↦ u ∈ us, shrValPlace κ γt q (sliceElemPlace p sz i) elem u) := by
    isplit <;> iintro H <;> iapply BigSepL.bigSepL_mono <;> try iexact H
    · intro i u _; exact (helem_iff γt q (sliceElemPlace p sz i) u).mpr
    · intro i u _; exact (helem_iff γt q (sliceElemPlace p sz i) u).mp
  isplit
  · iintro ⟨%hp, Helems⟩; iexists I_T.resolvedTy, sz, al
    isplitr; · { ipureintro; exact ⟨hres, hlay, hp⟩ }; iapply hbig.mp; iexact Helems
  · iintro ⟨%rty', %sz', %al', %hp, Helems⟩
    have hr : rty' = I_T.resolvedTy := Except.ok.inj (hp.1.symm.trans hres); subst hr
    have hszal : sz' = sz ∧ al' = al := by
      have h := Option.some.inj (hp.2.1.symm.trans hlay); cases h; exact ⟨rfl, rfl⟩
    obtain ⟨rfl, rfl⟩ := hszal
    isplitr; · { ipureintro; exact hp.2.2 }; iapply hbig.mpr; iexact Helems

/-- Bridge interface packaging any unsized slice `SemTyInterp` (`sliceSemTyInterp` or
    `sliceSemTyInterpOfDst`) over `I_T`. -/
structure SliceSemBridge (pc : ProgCtx T) (I_T sliceSem : SemTyInterp T GF pc) : Type where
  elem_sz : Size
  elem_al : Align
  elem_layout : I_T.resolvedTy.ty.layout? T = some (.Sized elem_sz elem_al)
  slice_unsized : sliceSem.resolvedTy.pointee.layout.isSized = false
  zeroShareSteps : ∀ v, sliceSem.shareSteps v = 0 ∧ sliceSem.unshareSteps v = 0
  ownPlace_slice_iff : ∀ γt p vs,
    sliceSem.ownPlace γt p (.slice vs) ⊣⊢@{IProp GF} sliceOwnPlace I_T elem_sz elem_al γt p (.slice vs)
  ownPlace_nonSlice_wf : ∀ γt p v, v.isUnshared = true → v.hasNoLoans = true → v.hasNoBot = true →
    (∀ vs, v ≠ .slice vs) → sliceSem.ownPlace γt p v ⊢@{IProp GF} ⌜False⌝
  shrPlace_slice_iff : ∀ γt q p us,
    sliceSem.shrPlace γt q p (.slice us) ⊣⊢@{IProp GF} sliceShrPlace I_T elem_sz elem_al γt q p (.slice us)
  shrPlace_nonSlice_false : ∀ γt q p u,
    (∀ us, u ≠ .slice us) → sliceSem.shrPlace γt q p u ⊢@{IProp GF} ⌜False⌝
  send_of_elem : IsSemSend I_T → IsSemSend sliceSem
  sync_of_elem : IsSemSync I_T → IsSemSync sliceSem

private theorem sliceSemBridge_send_of_iff {I_T sliceSem : SemTyInterp T GF pc}
    {elem_sz : Size} {elem_al : Align}
    (hslice : ∀ γt p vs,
      sliceSem.ownPlace γt p (.slice vs) ⊣⊢@{IProp GF} sliceOwnPlace I_T elem_sz elem_al γt p (.slice vs))
    (hs_loanM : ∀ γt₁ γt₂ p ℓ, sliceSem.ownPlace γt₁ p (.loanMut ℓ) ⊢@{IProp GF} sliceSem.ownPlace γt₂ p (.loanMut ℓ))
    (hs_loanS : ∀ γt₁ γt₂ p ℓ s, sliceSem.ownPlace γt₁ p (.loanShr ℓ s) ⊢@{IProp GF} sliceSem.ownPlace γt₂ p (.loanShr ℓ s))
    (hs_other : ∀ γt₁ p (v : LLBCVal), (∀ vs, v ≠ .slice vs) → (∀ ℓ, v ≠ .loanMut ℓ) →
      (∀ ℓ s, v ≠ .loanShr ℓ s) → sliceSem.ownPlace γt₁ p v ⊢@{IProp GF} ⌜False⌝)
    (hs_na : ∀ γt₁ γt₂ v, sliceSem.ownNoAddr γt₁ v ⊢@{IProp GF} sliceSem.ownNoAddr γt₂ v)
    (hs : IsSemSend I_T) : IsSemSend sliceSem := by
  constructor
  · intro γt₁ γt₂ p v; cases v with
    | loanMut ℓ => exact hs_loanM γt₁ γt₂ p ℓ
    | loanShr ℓ s => exact hs_loanS γt₁ γt₂ p ℓ s
    | slice vs =>
      iintro H; icases (hslice γt₁ p vs).mp $$ H with H'
      iunfold sliceOwnPlace at H'; icases H' with ⟨%hp, Helems⟩
      iapply (hslice γt₂ p vs).mpr; dsimp only [sliceOwnPlace]
      isplitr; · ipureintro; exact hp
      iapply BigSepL.bigSepL_mono; · { intro i v _; exact hs.1 γt₁ γt₂ _ v }; iexact Helems
    | _ => exact (hs_other γt₁ p _ (fun _ h => by cases h) (fun _ h => by cases h)
      (fun _ _ h => by cases h)).trans false_entails
  · exact hs_na

private theorem sliceSemBridge_sync_of_iff {I_T sliceSem : SemTyInterp T GF pc}
    {elem_sz : Size} {elem_al : Align}
    (hslice : ∀ γt q p us,
      sliceSem.shrPlace γt q p (.slice us) ⊣⊢@{IProp GF} sliceShrPlace I_T elem_sz elem_al γt q p (.slice us))
    (hnon : ∀ γt q p (u : LLBCVal), (∀ us, u ≠ .slice us) → sliceSem.shrPlace γt q p u ⊢@{IProp GF} ⌜False⌝)
    (hs : IsSemSync I_T) : IsSemSync sliceSem := by
  intro γt₁ γt₂ q p u; cases u with
  | slice us =>
    iintro H; icases (hslice γt₁ q p us).mp $$ H with H'
    iunfold sliceShrPlace at H'; icases H' with ⟨%hp, Helems⟩
    iapply (hslice γt₂ q p us).mpr; dsimp only [sliceShrPlace]
    isplitr; · ipureintro; exact hp
    iapply BigSepL.bigSepL_mono; · { intro i u _; exact hs γt₁ γt₂ q _ u }; iexact Helems
  | _ => exact (hnon γt₁ q p _ (fun _ h => by cases h)).trans false_entails

noncomputable def sliceSemBridge_direct (pc : ProgCtx T) (I_T : SemTyInterp T GF pc)
    (hsized : I_T.resolvedTy.pointee.layout.isSized = true)
    (hz : ∀ v, I_T.shareSteps v = 0 ∧ I_T.unshareSteps v = 0) :
    SliceSemBridge pc I_T (sliceSemTyInterp pc I_T hsized hz) where
  elem_sz := Classical.choose (sized_pointee_cells_of_wf (pc := pc) I_T.tyWf hsized)
  elem_al := Classical.choose (Classical.choose_spec (sized_pointee_cells_of_wf (pc := pc) I_T.tyWf hsized))
  elem_layout :=
    (Classical.choose_spec (Classical.choose_spec
      (Classical.choose_spec (sized_pointee_cells_of_wf (pc := pc) I_T.tyWf hsized)))).2.1
  slice_unsized := rfl
  zeroShareSteps _ := ⟨rfl, rfl⟩
  ownPlace_slice_iff _ _ _ := .rfl
  ownPlace_nonSlice_wf _ _ v _ hno hbot hne := by
    cases v with
    | bot => simp at hbot
    | loanMut _ | loanShr _ _ => simp at hno
    | slice vs => exact absurd rfl (hne vs)
    | _ => dsimp only [sliceSemTyInterp, sliceOwnPlace]; exact .rfl
  shrPlace_slice_iff _ _ _ _ := .rfl
  shrPlace_nonSlice_false _ _ _ u hne := by
    cases u with
    | slice us => exact absurd rfl (hne us)
    | _ => dsimp only [sliceSemTyInterp, sliceShrPlace]; exact .rfl
  send_of_elem hs :=
    sliceSemBridge_send_of_iff (fun _ _ _ => .rfl) (fun _ _ _ _ => .rfl) (fun _ _ _ _ _ => .rfl)
      (fun _ _ v h1 h2 h3 => by
        cases v with
        | slice vs => exact absurd rfl (h1 vs)
        | loanMut ℓ => exact absurd rfl (h2 ℓ)
        | loanShr ℓ s => exact absurd rfl (h3 ℓ s)
        | _ => dsimp only [sliceSemTyInterp, sliceOwnPlace]; exact .rfl)
      (fun _ _ _ => .rfl) hs
  sync_of_elem hs :=
    sliceSemBridge_sync_of_iff (fun _ _ _ _ => .rfl)
      (fun _ _ _ u hne => by
        cases u with | slice us => exact absurd rfl (hne us) | _ => dsimp only [sliceSemTyInterp, sliceShrPlace]; exact .rfl)
      hs

noncomputable def sliceSemBridge_of_dst
    (κ : InstCtx T GF pc SemCtx.empty) (elem : PolyTyId) (I_T : SemTyInterp T GF pc)
    {sz : Size} {al : Align} {ecells : List (Offset × Size)}
    (hres : κ.resolvePoly? elem false 64 = .ok I_T.resolvedTy)
    (hpl : I_T.resolvedTy.pointee.layout = .Sized sz al)
    (hlay : I_T.resolvedTy.ty.layout? T = some (.Sized sz al))
    (huc : I_T.resolvedTy.pointee.unsafe_cells = .Sized ecells)
    (hShareable : ShareablePoly κ elem)
    (hz : ∀ v, shareStepsPoly κ elem v = 0 ∧ unshareStepsPoly κ elem v = 0)
    (hOwnEquiv : ∀ γt p' v', ownValPlace κ γt p' elem v' ⊣⊢@{IProp GF} I_T.ownPlace γt p' v')
    (hShrEquiv : ∀ γt q p' u', shrValPlace κ γt q p' elem u' ⊣⊢@{IProp GF} I_T.shrPlace γt q p' u') :
    SliceSemBridge pc I_T (sliceSemTyInterpOfDst κ elem hres hpl huc hShareable hz) where
  elem_sz := sz
  elem_al := al
  elem_layout := hlay
  slice_unsized := rfl
  zeroShareSteps _ := ⟨rfl, rfl⟩
  ownPlace_slice_iff γt p vs :=
    (sliceOwnPlace_iff_ownSlicePlace κ elem I_T sz al hres hlay hOwnEquiv γt p vs).symm
  ownPlace_nonSlice_wf _ _ v _ hno hbot hne := by
    cases v with
    | bot => simp at hbot
    | loanMut _ | loanShr _ _ => simp at hno
    | slice vs => exact absurd rfl (hne vs)
    | _ => exact .rfl
  shrPlace_slice_iff γt q p us :=
    (sliceShrPlace_iff_shrSlicePlace κ elem I_T sz al hres hlay hShrEquiv γt q p us).symm
  shrPlace_nonSlice_false _ _ _ u hne := by
    cases u with | slice us => exact absurd rfl (hne us) | _ => exact .rfl
  send_of_elem hs :=
    sliceSemBridge_send_of_iff
      (fun γt p vs => (sliceOwnPlace_iff_ownSlicePlace κ elem I_T sz al hres hlay hOwnEquiv γt p vs).symm)
      (fun _ _ _ _ => .rfl) (fun _ _ _ _ _ => .rfl)
      (fun _ _ v h1 h2 h3 => by
        cases v with
        | slice vs => exact absurd rfl (h1 vs)
        | loanMut ℓ => exact absurd rfl (h2 ℓ)
        | loanShr ℓ s => exact absurd rfl (h3 ℓ s)
        | _ => dsimp only [sliceSemTyInterpOfDst]; exact .rfl)
      (fun _ _ _ => .rfl) hs
  sync_of_elem hs :=
    sliceSemBridge_sync_of_iff
      (fun γt q p us => (sliceShrPlace_iff_shrSlicePlace κ elem I_T sz al hres hlay hShrEquiv γt q p us).symm)
      (fun _ _ _ u hne => by
        cases u with | slice us => exact absurd rfl (hne us) | _ => dsimp only [sliceSemTyInterpOfDst]; exact .rfl)
      hs

end SliceSemTyInterp

/-! ## Section 4: `sliceHiTyRel`, Markers, Element Indexing, & Array-to-Slice `Unsize` Bridges -/

section SliceHiTyRelSection

variable {T : Type} [Target T] {GF : BundledGFunctors} {hlc : HasLC}
  [InvGS_gen hlc GF] [BasicMemGS T GF] [LLBCBaseGS GF]
  {Eff : _root_.ITree.Effect.{0}} {pc : ProgCtx T}

/-- Layer-2 `ownRel` for `[T]`: pointwise `H_T.ownRel` across `xs : List H_T.HiTy` and `vs`. -/
def sliceOwnRel (H_T : HiTyRel T GF Eff pc) (γt : LLBCThreadId) (xs : List H_T.HiTy) :
    LLBCVal → IProp GF
  | .slice vs => iprop([∗list] a_i; v_i ∈ xs; vs, H_T.ownRel γt a_i v_i)
  | _ => iprop(⌜False⌝)

/-- Layer-2 `shrRel` for `[T]`: length-matched pointwise `H_T.shrRel` indexed by `ws : List H_T.ShrWit`. -/
def sliceShrRel (H_T : HiTyRel T GF Eff pc) (γt : LLBCThreadId) (q : Qp)
    (xs : List H_T.HiTy) (ws : List H_T.ShrWit) : LLBCVal → IProp GF
  | .slice us =>
    iprop(⌜ws.length = xs.length⌝ ∗
      [∗list] aw; u_i ∈ xs.zip ws; us, H_T.shrRel γt q aw.1 aw.2 u_i)
  | _ => iprop(⌜False⌝)

/-- Inductive 3-list helper equivalent to `sliceShrRel` on `.slice us`. -/
def sliceShrRelList (H_T : HiTyRel T GF Eff pc) (γt : LLBCThreadId) (q : Qp) :
    List H_T.HiTy → List H_T.ShrWit → List LLBCVal → IProp GF
  | [], [], [] => iprop(emp)
  | a :: xs, w :: ws, u :: us =>
    iprop(H_T.shrRel γt q a w u ∗ sliceShrRelList H_T γt q xs ws us)
  | _, _, _ => iprop(⌜False⌝)

theorem sliceShrRel_iff_list (H_T : HiTyRel T GF Eff pc) (γt : LLBCThreadId) (q : Qp) :
    ∀ (xs : List H_T.HiTy) (ws : List H_T.ShrWit) (us : List LLBCVal),
      sliceShrRel H_T γt q xs ws (.slice us) ⊣⊢@{IProp GF}
        sliceShrRelList H_T γt q xs ws us
  | [], [], [] => by
    unfold sliceShrRel sliceShrRelList; dsimp only; rw [List.zip_nil_left, BigSepL2.bigSepL2_nil.to_eq]
    isplit <;> iintro _
    · itrivial
    · isplitr; · { ipureintro; rfl }; · itrivial
  | [], _ :: _, _ => by
    unfold sliceShrRel sliceShrRelList; dsimp only; isplit
    · iintro ⟨%h, _⟩; simp at h
    · iintro %hf; cases hf
  | _ :: _, [], _ => by
    unfold sliceShrRel sliceShrRelList; dsimp only; isplit
    · iintro ⟨%h, _⟩; simp at h
    · iintro %hf; cases hf
  | _ :: _, _ :: _, [] => by
    unfold sliceShrRel sliceShrRelList; dsimp only; rw [List.zip_cons_cons]; isplit
    · iintro ⟨_, H⟩; ihave %hl := BigSepL2.bigSepL2_length $$ H; simp at hl
    · iintro %hf; cases hf
  | [], [], _ :: _ => by
    unfold sliceShrRel sliceShrRelList; dsimp only; rw [List.zip_nil_left]; isplit
    · iintro ⟨_, H⟩; ihave %hl := BigSepL2.bigSepL2_length $$ H; simp at hl
    · iintro %hf; cases hf
  | a :: xs, w :: ws, u :: us => by
    have ih := sliceShrRel_iff_list H_T γt q xs ws us
    unfold sliceShrRel at ih ⊢; unfold sliceShrRelList; dsimp only
    rw [List.zip_cons_cons, BigSepL2.bigSepL2_cons.to_eq]; isplit
    · iintro ⟨%hl, Hhd, Htl⟩; isplitl [Hhd]; · iexact Hhd
      iapply ih.mp; isplitr; · { ipureintro; simpa using hl }; iexact Htl
    · iintro ⟨Hhd, Htl⟩; icases ih.mpr $$ Htl with ⟨%hl, Htl'⟩
      isplitr; · { ipureintro; simp [hl] }; iframe Hhd Htl'

private theorem sliceShrRelList_fractional (H_T : HiTyRel T GF Eff pc) (γt : LLBCThreadId) :
    ∀ (xs : List H_T.HiTy) (ws : List H_T.ShrWit) (us : List LLBCVal),
      Fractional (PROP := IProp GF) (fun q => sliceShrRelList H_T γt q xs ws us)
  | [], [], [] => by
    constructor; intro _ _; unfold sliceShrRelList; isplit <;> iintro _
    · isplitl [] <;> itrivial
    · itrivial
  | a :: xs, w :: ws, u :: us => by
    have hf_hd := H_T.shrRel_fractional γt a w u
    have hf_tl := sliceShrRelList_fractional H_T γt xs ws us
    constructor; intro q₁ q₂; unfold sliceShrRelList; isplit
    · iintro ⟨Hhd, Htl⟩
      icases (hf_hd.fractional q₁ q₂).mp $$ Hhd with ⟨Hh1, Hh2⟩
      icases (hf_tl.fractional q₁ q₂).mp $$ Htl with ⟨Ht1, Ht2⟩
      isplitl [Hh1 Ht1]
      · iframe Hh1 Ht1
      · iframe Hh2 Ht2
    · iintro ⟨⟨Hh1, Ht1⟩, ⟨Hh2, Ht2⟩⟩
      isplitl [Hh1 Hh2]
      · iapply (hf_hd.fractional q₁ q₂).mpr; iframe Hh1 Hh2
      · iapply (hf_tl.fractional q₁ q₂).mpr; iframe Ht1 Ht2
  | [], _ :: _, _ | _ :: _, [], _ | _ :: _, _ :: _, [] | [], [], _ :: _ => by
    dsimp only [sliceShrRelList]; exact fractional_false

private theorem sliceOwnRel_wf_aux (H_T : HiTyRel T GF Eff pc) (γt : LLBCThreadId) :
    ∀ (xs : List H_T.HiTy) (vs : List LLBCVal),
      ([∗list] a_i; v_i ∈ xs; vs, H_T.ownRel γt a_i v_i) ⊢@{IProp GF}
        ⌜vs.all LLBCVal.isUnshared = true ∧ vs.all LLBCVal.hasNoLoans = true ∧
          vs.all LLBCVal.hasNoBot = true ∧
          vs.attach.all (fun ⟨x, _⟩ => x.hasNoOuterAdt) = true⌝
  | [], [] => by iintro _; ipureintro; simp
  | [], _ :: _ | _ :: _, [] => by
    iintro H; ihave %hl := BigSepL2.bigSepL2_length $$ H; simp at hl
  | a :: xs, v :: vs => by
    rw [BigSepL2.bigSepL2_cons.to_eq]; iintro ⟨Hhd, Htl⟩
    icases H_T.ownRel_wf γt a v $$ Hhd with %hwf_hd
    icases sliceOwnRel_wf_aux H_T γt xs vs $$ Htl with %hwf_tl
    ipureintro; simp only [List.all_cons, List.attach_cons, List.all_map, Bool.and_eq_true]
    refine ⟨⟨hwf_hd.1, hwf_tl.1⟩, ⟨hwf_hd.2.1, hwf_tl.2.1⟩, ⟨hwf_hd.2.2.1, hwf_tl.2.2.1⟩,
      hwf_hd.2.2.2, ?_⟩
    simpa [List.all_map, Function.comp_def] using hwf_tl.2.2.2

private theorem sliceShrRelList_wf_aux (H_T : HiTyRel T GF Eff pc) (γt : LLBCThreadId) (q : Qp) :
    ∀ (xs : List H_T.HiTy) (ws : List H_T.ShrWit) (us : List LLBCVal),
      sliceShrRelList H_T γt q xs ws us ⊢@{IProp GF}
        ⌜us.all LLBCVal.hasNoLoans = true ∧ us.all LLBCVal.hasNoBot = true ∧
          us.attach.all (fun ⟨x, _⟩ => x.hasNoOuterAdt) = true⌝
  | [], [], [] => by iintro _; ipureintro; simp
  | a :: xs, w :: ws, u :: us => by
    unfold sliceShrRelList; iintro ⟨Hhd, Htl⟩
    icases H_T.shrRel_wf γt q a w u $$ Hhd with %hwf_hd
    icases sliceShrRelList_wf_aux H_T γt q xs ws us $$ Htl with %hwf_tl
    ipureintro; simp only [List.all_cons, List.attach_cons, List.all_map, Bool.and_eq_true]
    refine ⟨⟨hwf_hd.1, hwf_tl.1⟩, ⟨hwf_hd.2.1, hwf_tl.2.1⟩, hwf_hd.2.2, ?_⟩
    simpa [List.all_map, Function.comp_def] using hwf_tl.2.2
  | [], _ :: _, _ | _ :: _, [], _ | _ :: _, _ :: _, [] | [], [], _ :: _ => by
    dsimp only [sliceShrRelList]; exact false_entails

/-- Unshare mask for `sliceHiTyRel`. -/
def sliceHiUnshareMask (H_T : HiTyRel T GF Eff pc) :
    List H_T.HiTy → List H_T.ShrWit → LLBCVal → CoPset
  | xs, ws, .slice us => sliceMaskAux H_T xs ws us
  | _, _, _ => ∅
where
  sliceMaskAux (H_T : HiTyRel T GF Eff pc) :
      List H_T.HiTy → List H_T.ShrWit → List LLBCVal → CoPset
    | a :: xs, w :: ws, u :: us => H_T.hiUnshareMask a w u ∪ sliceMaskAux H_T xs ws us
    | _, _, _ => ∅

private theorem sliceMaskAux_sub (H_T : HiTyRel T GF Eff pc) :
    ∀ (xs : List H_T.HiTy) (ws : List H_T.ShrWit) (us : List LLBCVal),
      sliceHiUnshareMask.sliceMaskAux H_T xs ws us ⊆ ↑syncN
  | a :: xs, w :: ws, u :: us => by
    unfold sliceHiUnshareMask.sliceMaskAux
    exact copset_subset_union (H_T.hiUnshareMask_sub a w u) (sliceMaskAux_sub H_T xs ws us)
  | [], _, _ | _ :: _, [], _ | _ :: _, _ :: _, [] => by
    unfold sliceHiUnshareMask.sliceMaskAux; exact LawfulSet.empty_subset

private theorem slice_hi_share_list (H_T : HiTyRel T GF Eff pc) (γt : LLBCThreadId)
    (p : MrPlace) (sz : Size) (E : CoPset) (hsub : ↑syncN ⊆ E) :
    ∀ (k : Nat) (xs : List H_T.HiTy) (vs : List LLBCVal) (F : CoPset),
      ([∗list] a_i; v_i ∈ xs; vs, H_T.ownRel γt a_i v_i) ∗
        ([∗list] i ↦ v_i ∈ vs, H_T.semInterp.ownPlace γt (sliceElemPlace p sz (k + i)) v_i) ∗
        NaPool γt F ⊢@{IProp GF}
        |={E}=> ∃ (ws : List H_T.ShrWit) (us : List LLBCVal),
          ⌜List.Forall₂ ShareRel vs us⌝ ∗
          sliceShrRelList H_T γt 1 xs ws us ∗
          ([∗list] i ↦ u_i ∈ us, H_T.semInterp.shrPlace γt 1 (sliceElemPlace p sz (k + i)) u_i) ∗
          NaPool γt F
  | _, [], [], F => by
    rw [BigSepL2.bigSepL2_nil.to_eq, BigSepL.bigSepL_nil.to_eq]
    iintro ⟨_, _, Hpool⟩; imodintro; iexists [], []
    isplitr; · ipureintro; exact .nil
    isplitr; · { unfold sliceShrRelList; itrivial }
    isplitr; · { rw [BigSepL.bigSepL_nil.to_eq]; itrivial }; · iexact Hpool
  | _, [], _ :: _, _ | _, _ :: _, [], _ => by
    iintro ⟨H, _⟩; ihave %hl := BigSepL2.bigSepL2_length $$ H; simp at hl
  | k, a :: xs, v :: vs, F => by
    have hc1 : ([∗list] i ↦ v_i ∈ vs,
          H_T.semInterp.ownPlace γt (sliceElemPlace p sz (k + (i + 1))) v_i : IProp GF) =
        ([∗list] i ↦ v_i ∈ vs,
          H_T.semInterp.ownPlace γt (sliceElemPlace p sz (k + 1 + i)) v_i) := by
      apply BigSepL.bigSepL_eq; intro i v _; rw [show k + (i + 1) = k + 1 + i by omega]
    have hc2 : ∀ us : List LLBCVal,
        ([∗list] i ↦ u_i ∈ us,
          H_T.semInterp.shrPlace γt 1 (sliceElemPlace p sz (k + (i + 1))) u_i : IProp GF) =
        ([∗list] i ↦ u_i ∈ us,
          H_T.semInterp.shrPlace γt 1 (sliceElemPlace p sz (k + 1 + i)) u_i) := by
      intro us; apply BigSepL.bigSepL_eq; intro i u _; rw [show k + (i + 1) = k + 1 + i by omega]
    rw [BigSepL2.bigSepL2_cons.to_eq, BigSepL.bigSepL_cons.to_eq, hc1]
    iintro ⟨⟨Hown_hd, Hown_tl⟩, ⟨Hpl_hd, Hpl_tl⟩, Hpool⟩
    imod (H_T.hi_share γt (sliceElemPlace p sz (k + 0)) a v E F hsub) $$
      [Hown_hd Hpl_hd Hpool] with ⟨%w0, %u0, %hrel0, Hshr_hd, Hspl_hd, Hpool1⟩
    · iframe Hown_hd Hpl_hd Hpool
    imod (slice_hi_share_list H_T γt p sz E hsub (k + 1) xs vs F) $$
      [Hown_tl Hpl_tl Hpool1] with ⟨%ws', %us', %hfa', Hshr_tl, Hspl_tl, Hpool2⟩
    · iframe Hown_tl Hpl_tl Hpool1
    imodintro; iexists (w0 :: ws'), (u0 :: us')
    isplitr; · ipureintro; exact .cons hrel0 hfa'
    isplitl [Hshr_hd Hshr_tl]
    · have hcons : sliceShrRelList H_T γt 1 (a :: xs) (w0 :: ws') (u0 :: us') =
          iprop(H_T.shrRel γt 1 a w0 u0 ∗ sliceShrRelList H_T γt 1 xs ws' us') := rfl
      rw [hcons]; iframe Hshr_hd Hshr_tl
    · isplitl [Hspl_hd Hspl_tl]
      · rw [BigSepL.bigSepL_cons.to_eq, hc2 us']; iframe Hspl_hd Hspl_tl
      · iexact Hpool2

private theorem slice_hi_unshare_list (H_T : HiTyRel T GF Eff pc) (γt : LLBCThreadId)
    (p : MrPlace) (sz : Size) (E : CoPset) :
    ∀ (k : Nat) (xs : List H_T.HiTy) (ws : List H_T.ShrWit) (us : List LLBCVal) (F : CoPset),
      sliceHiUnshareMask.sliceMaskAux H_T xs ws us ⊆ E →
      sliceShrRelList H_T γt 1 xs ws us ∗
        ([∗list] i ↦ u_i ∈ us, H_T.semInterp.shrPlace γt 1 (sliceElemPlace p sz (k + i)) u_i) ∗
        NaPool γt F ⊢@{IProp GF}
        |={E}=> ∃ (vs' : List LLBCVal),
          ⌜List.Forall₂ ShareRel vs' us⌝ ∗
          ([∗list] a_i; v_i ∈ xs; vs', H_T.ownRel γt a_i v_i) ∗
          ([∗list] i ↦ v_i ∈ vs', H_T.semInterp.ownPlace γt (sliceElemPlace p sz (k + i)) v_i) ∗
          NaPool γt F
  | _, [], [], [], F, _ => by
    rw [BigSepL.bigSepL_nil.to_eq]; iintro ⟨_, _, Hpool⟩; imodintro; iexists []
    isplitr; · ipureintro; exact .nil
    isplitr; · { rw [BigSepL2.bigSepL2_nil.to_eq]; itrivial }
    isplitr; · { rw [BigSepL.bigSepL_nil.to_eq]; itrivial }; · iexact Hpool
  | _, [], _ :: _, _, _, _ | _, _ :: _, [], _, _, _ | _, _ :: _, _ :: _, [], _, _ | _, [], [], _ :: _, _, _ => by
    dsimp only [sliceShrRelList]; iintro ⟨%hf, _⟩; cases hf
  | k, a :: xs, w :: ws, u :: us, F, hmask => by
    unfold sliceHiUnshareMask.sliceMaskAux at hmask
    have ⟨hm1, hm2⟩ := copset_union_subset hmask
    have hc1 : ([∗list] i ↦ u_i ∈ us,
          H_T.semInterp.shrPlace γt 1 (sliceElemPlace p sz (k + (i + 1))) u_i : IProp GF) =
        ([∗list] i ↦ u_i ∈ us,
          H_T.semInterp.shrPlace γt 1 (sliceElemPlace p sz (k + 1 + i)) u_i) := by
      apply BigSepL.bigSepL_eq; intro i u _; rw [show k + (i + 1) = k + 1 + i by omega]
    have hc2 : ∀ vs : List LLBCVal,
        ([∗list] i ↦ v_i ∈ vs,
          H_T.semInterp.ownPlace γt (sliceElemPlace p sz (k + (i + 1))) v_i : IProp GF) =
        ([∗list] i ↦ v_i ∈ vs,
          H_T.semInterp.ownPlace γt (sliceElemPlace p sz (k + 1 + i)) v_i) := by
      intro vs; apply BigSepL.bigSepL_eq; intro i v _; rw [show k + (i + 1) = k + 1 + i by omega]
    unfold sliceShrRelList; rw [BigSepL.bigSepL_cons.to_eq, hc1]
    iintro ⟨⟨Hshr_hd, Hshr_tl⟩, ⟨Hspl_hd, Hspl_tl⟩, Hpool⟩
    imod (H_T.hi_unshare γt (sliceElemPlace p sz (k + 0)) a w u E F hm1) $$
      [Hshr_hd Hspl_hd Hpool] with ⟨%v0, %hrel0, Hown_hd, Hpl_hd, Hpool1⟩
    · iframe Hshr_hd Hspl_hd Hpool
    imod (slice_hi_unshare_list H_T γt p sz E (k + 1) xs ws us F hm2) $$
      [Hshr_tl Hspl_tl Hpool1] with ⟨%vs', %hfa', Hown_tl, Hpl_tl, Hpool2⟩
    · iframe Hshr_tl Hspl_tl Hpool1
    imodintro; iexists (v0 :: vs')
    isplitr; · ipureintro; exact .cons hrel0 hfa'
    isplitl [Hown_hd Hown_tl]
    · rw [BigSepL2.bigSepL2_cons.to_eq]; iframe Hown_hd Hown_tl
    · isplitl [Hpl_hd Hpl_tl]
      · rw [BigSepL.bigSepL_cons.to_eq, hc2 vs']; iframe Hpl_hd Hpl_tl
      · iexact Hpool2

/-- Sequential element-by-element Layer-1 destructor ITree for `[T]`. -/
def sliceDropItree (H_T : HiTyRel T GF Eff pc) :
    List H_T.HiTy → _root_.ITree.ITree (termE ⊕ₑ Eff) Unit
  | [] => pure ()
  | a :: xs => do H_T.dropItree a; sliceDropItree H_T xs

/-- Post-drop uninitialized memory footprint of an unsized `[T]` slice place `p`:
    for `len = 0` (`&mut []`, which may be dangling aligned with `provenance = none`),
    asserts only `SlicePlacePure T p al 0`; for `len > 0`, asserts full
    `live_typed_slice_pts_uninit`. -/
def sliceDeinitPlace (pc : ProgCtx T) (elemTy : Ty) (al : Align) (p : MrPlace) : IProp GF :=
  iprop(∃ len : Nat, ⌜SlicePlacePure T p al len⌝ ∗
    if len = 0 then emp else live_typed_slice_pts_uninit T pc.env p (.own 1) elemTy)

/-- Generic Layer-2 unsized DST `[T]` `HiTyRel` combinator over any `SliceSemBridge`,
    setting `deinitPlace` to `sliceDeinitPlace` (`§5.2.4` `R4-P3-1`, supporting dangling empty slices). -/
def sliceHiTyRelWithSem (H_T : HiTyRel T GF Eff pc) (sliceSem : SemTyInterp T GF pc)
    (br : SliceSemBridge pc H_T.semInterp sliceSem) : HiTyRel T GF Eff pc where
  HiTy := List H_T.HiTy
  ShrWit := List H_T.ShrWit
  inh := ⟨[]⟩
  semInterp := sliceSem
  zeroShareSteps := br.zeroShareSteps
  ownRel := sliceOwnRel H_T
  hiOwnVal _ _ _ := iprop(⌜False⌝)
  shrRel := sliceShrRel H_T
  ownRel_wf γt xs v := by
    cases v with
    | slice vs =>
      dsimp only [sliceOwnRel]; iintro Hown
      icases sliceOwnRel_wf_aux H_T γt xs vs $$ Hown with %hwf; ipureintro
      simp only [LLBCVal.isUnshared_slice, LLBCVal.hasNoLoans_slice, LLBCVal.hasNoBot_slice,
        LLBCVal.hasNoOuterAdt]
      exact hwf
    | _ => dsimp only [sliceOwnRel]; exact false_entails
  shrRel_wf γt q xs ws u := by
    cases u with
    | slice us =>
      iintro Hshr
      icases (sliceShrRel_iff_list H_T γt q xs ws us).mp $$ Hshr with Hlist
      icases sliceShrRelList_wf_aux H_T γt q xs ws us $$ Hlist with %hwf; ipureintro
      simp only [LLBCVal.hasNoLoans_slice, LLBCVal.hasNoBot_slice, LLBCVal.hasNoOuterAdt]
      exact hwf
    | _ => dsimp only [sliceShrRel]; exact false_entails
  shrRel_fractional γt xs ws u := by
    cases u with
    | slice us =>
      have hiff := sliceShrRel_iff_list H_T γt
      constructor; intro q₁ q₂
      refine (hiff (q₁ + q₂) xs ws us).trans ((sliceShrRelList_fractional H_T γt xs ws us).fractional q₁ q₂ |>.trans ?_)
      isplit <;> iintro ⟨H1, H2⟩ <;> isplitl [H1]
      · iapply (hiff q₁ xs ws us).mpr; iexact H1
      · iapply (hiff q₂ xs ws us).mpr; iexact H2
      · iapply (hiff q₁ xs ws us).mp; iexact H1
      · iapply (hiff q₂ xs ws us).mp; iexact H2
    | _ => dsimp only [sliceShrRel]; exact fractional_false
  hiUnshareMask := sliceHiUnshareMask H_T
  hiUnshareMask_sub xs ws u := by
    cases u with | slice us => exact sliceMaskAux_sub H_T xs ws us | _ => exact LawfulSet.empty_subset
  hi_share γt p xs v E F hsub := by
    cases v with
    | slice vs =>
      dsimp only [sliceOwnRel]; iintro ⟨Hown, Hpl, Hpool⟩
      icases (br.ownPlace_slice_iff γt p vs).mp $$ Hpl with Hpl'
      iunfold sliceOwnPlace at Hpl'; icases Hpl' with ⟨%hp, Helems⟩
      have hstep := slice_hi_share_list H_T γt p br.elem_sz E hsub 0 xs vs F
      rw [← bigSepL_shift_zero (f := fun i v => H_T.semInterp.ownPlace γt (sliceElemPlace p br.elem_sz i) v)] at hstep
      imod hstep $$ [Hown Helems Hpool] with ⟨%ws, %us, %hfa, Hshr_l, Hspls, Hpool'⟩
      · iframe Hown Helems Hpool
      imodintro; iexists ws, (.slice us)
      isplitr; · ipureintro; exact .slice hfa
      isplitl [Hshr_l]
      · iapply (sliceShrRel_iff_list H_T γt 1 xs ws us).mpr; iexact Hshr_l
      isplitr [Hpool']
      · iapply (br.shrPlace_slice_iff γt 1 p us).mpr; dsimp only [sliceShrPlace]
        isplitr; · { ipureintro; rw [← hfa.length_eq]; exact hp }
        rw [bigSepL_shift_zero (f := fun i u => H_T.semInterp.shrPlace γt 1 (sliceElemPlace p br.elem_sz i) u)]
        iexact Hspls
      · iexact Hpool'
    | _ => dsimp only [sliceOwnRel]; iintro ⟨%hf, _⟩; cases hf
  hi_unshare γt p xs ws u E F hsub := by
    cases u with
    | slice us =>
      dsimp only [sliceOwnRel, sliceHiUnshareMask] at hsub ⊢
      iintro ⟨Hshr, Hspl, Hpool⟩
      icases (sliceShrRel_iff_list H_T γt 1 xs ws us).mp $$ Hshr with Hshr_l
      icases (br.shrPlace_slice_iff γt 1 p us).mp $$ Hspl with Hspl'
      iunfold sliceShrPlace at Hspl'; icases Hspl' with ⟨%hp, Helems⟩
      have hstep := slice_hi_unshare_list H_T γt p br.elem_sz E 0 xs ws us F hsub
      rw [← bigSepL_shift_zero (f := fun i u => H_T.semInterp.shrPlace γt 1 (sliceElemPlace p br.elem_sz i) u)] at hstep
      imod hstep $$ [Hshr_l Helems Hpool] with ⟨%vs', %hfa, Hown_l, Hpls, Hpool'⟩
      · iframe Hshr_l Helems Hpool
      imodintro; iexists (.slice vs')
      isplitr; · ipureintro; exact .slice hfa
      isplitl [Hown_l]; · iexact Hown_l
      isplitr [Hpool']
      · iapply (br.ownPlace_slice_iff γt p vs').mpr; dsimp only [sliceOwnPlace]
        isplitr; · { ipureintro; rw [hfa.length_eq]; exact hp }
        rw [bigSepL_shift_zero (f := fun i v => H_T.semInterp.ownPlace γt (sliceElemPlace p br.elem_sz i) v)]
        iexact Hpls
      · iexact Hpool'
    | _ => dsimp only [sliceShrRel]; iintro ⟨%hf, _⟩; cases hf
  hi_load_val _ _ _ _ hsz := by exfalso; rw [br.slice_unsized] at hsz; cases hsz
  hiDerefTok _ := iprop(⌜False⌝)
  hiDerefTok_timeless _ := inferInstance
  hiOwnVal_acc_deref _ _ _ := false_entails
  hi_check_deref _ _ _ _ := false_entails
  hi_store_val _ _ _ _ _ hsz _ := by exfalso; rw [br.slice_unsized] at hsz; cases hsz
  dropItree := sliceDropItree H_T
  deinitPlace := sliceDeinitPlace pc H_T.semInterp.resolvedTy.ty br.elem_al

/-- Direct Layer-2 unsized DST `[T]` `HiTyRel` combinator over `sliceSemTyInterp`. -/
noncomputable def sliceHiTyRel (H_T : HiTyRel T GF Eff pc)
    (hsized : H_T.semInterp.resolvedTy.pointee.layout.isSized = true) :
    HiTyRel T GF Eff pc :=
  sliceHiTyRelWithSem H_T (sliceSemTyInterp pc H_T.semInterp hsized H_T.zeroShareSteps)
    (sliceSemBridge_direct pc H_T.semInterp hsized H_T.zeroShareSteps)

/-- Layer-2 unsized DST `[T]` `HiTyRel` combinator constructed directly over
    `LLBC.ownSlicePlace` / `LLBC.shrSlicePlace`. -/
noncomputable def sliceHiTyRelOfDst
    (κ : InstCtx T GF pc SemCtx.empty) (elem : PolyTyId) (H_T : HiTyRel T GF Eff pc)
    {sz : Size} {al : Align} {ecells : List (Offset × Size)}
    (hres : κ.resolvePoly? elem false 64 = .ok H_T.semInterp.resolvedTy)
    (hpl : H_T.semInterp.resolvedTy.pointee.layout = .Sized sz al)
    (hlay : H_T.semInterp.resolvedTy.ty.layout? T = some (.Sized sz al))
    (huc : H_T.semInterp.resolvedTy.pointee.unsafe_cells = .Sized ecells)
    (hShareable : ShareablePoly κ elem)
    (hz : ∀ v, shareStepsPoly κ elem v = 0 ∧ unshareStepsPoly κ elem v = 0)
    (hOwnEquiv : ∀ γt p' v', ownValPlace κ γt p' elem v' ⊣⊢@{IProp GF} H_T.semInterp.ownPlace γt p' v')
    (hShrEquiv : ∀ γt q p' u', shrValPlace κ γt q p' elem u' ⊣⊢@{IProp GF} H_T.semInterp.shrPlace γt q p' u') :
    HiTyRel T GF Eff pc :=
  sliceHiTyRelWithSem H_T (sliceSemTyInterpOfDst κ elem hres hpl huc hShareable hz)
    (sliceSemBridge_of_dst κ elem H_T.semInterp hres hpl hlay huc hShareable hz hOwnEquiv hShrEquiv)

omit [InvGS_gen hlc GF] [LLBCBaseGS GF] in
private theorem live_place_pts_uninit_extract_place_meta
    (env : GlobalEnv (BasicMem T)) (p : MrPlace) (dq : DFrac) (ty : Ty) :
    live_place_pts_uninit T env p dq ty ⊢@{IProp GF}
      (∃ id off, place_meta T p ty id off) ∗ live_place_pts_uninit T env p dq ty := by
  unfold live_place_pts_uninit live_place_pts_raw
  iintro ⟨%bs, %id, %kind, %ba, %asz, %aal, %off, %sz, %al, %hp, #Hi, Hsl⟩
  isplitr
  · iexists id, off; unfold place_meta; iexists kind, ba, asz, aal, sz, al
    isplitr; · { ipureintro; exact ⟨hp.1, hp.2.1, hp.2.2.1, hp.2.2.2.1, hp.2.2.2.2.1, hp.2.2.2.2.2.1⟩ }
    iexact Hi
  · iexists bs, id, kind, ba, asz, aal, off, sz, al
    isplitr; · ipureintro; exact hp
    iframe Hi Hsl

omit [InvGS_gen hlc GF] [LLBCBaseGS GF] in
private theorem slice_meta_of_place_meta_zero'
    (p : MrPlace) (elem : Ty) (count : Int) (aid : AllocId) (off : Offset)
    (hmeta : p.ptr.metadata = some (.ElementCount count)) (hnn : 0 ≤ count) :
    place_meta T (placeOffset p Size.ZERO) elem aid off ⊢@{IProp GF}
      slice_meta T p elem count aid off := by
  unfold place_meta slice_meta
  iintro ⟨%kind, %ba, %asz, %aal, %elemSz, %elemAl, %hp, #Hi⟩
  iexists kind, ba, asz, aal, elemSz, elemAl
  isplitr
  · ipureintro
    refine ⟨hp.1, hmeta, hnn, hp.2.1, ?_, hp.2.2.2.1, hp.2.2.2.2.1, ?_⟩
    · simpa [placeOffset_addr, Size.ZERO, Size.bytes] using hp.2.2.1
    · simpa [placeOffset_addr, Size.ZERO, Size.bytes] using hp.2.2.2.2.2
  · iexact Hi

omit [InvGS_gen hlc GF] [LLBCBaseGS GF] in
/-- Recombine element-wise `live_place_pts_uninit` chunks into `sliceDeinitPlace`.
    Handles `len = 0` (`&mut []` with no provenance required) as well as `len = n + 1`
    (recovering `slice_meta` from element `0` and invoking `live_typed_slice_pts_uninit_split`). -/
theorem slice_deinitPlace_of_live_elems_uninit (pc : ProgCtx T)
    {elem : Ty} {elemSz : Size} {elemAl : Align}
    (hwf : elem.Wf T pc.env.prog) (helay : elem.layout? T = some (.Sized elemSz elemAl))
    (p : MrPlace) (len : Nat) (hp : SlicePlacePure T p elemAl len) :
    ([∗list] i ∈ List.range len,
      live_place_pts_uninit T pc.env (sliceElemPlace p elemSz i) (.own 1) elem) ⊢@{IProp GF}
      sliceDeinitPlace pc elem elemAl p := by
  unfold sliceDeinitPlace
  cases len with
  | zero =>
    iintro _; iexists 0
    isplitr
    · ipureintro; exact hp
    · simp only [↓reduceIte]; itrivial
  | succ n =>
    iintro Helems
    have hrange : List.range (n + 1) = 0 :: List.map Nat.succ (List.range n) :=
      List.range_succ_eq_map
    have hsplit0 : ([∗list] i ∈ List.range (n + 1),
          live_place_pts_uninit T pc.env (sliceElemPlace p elemSz i) (.own 1) elem) ⊢@{IProp GF}
        live_place_pts_uninit T pc.env (placeOffset p Size.ZERO) (.own 1) elem ∗
        ([∗list] i ∈ List.map Nat.succ (List.range n),
          live_place_pts_uninit T pc.env (sliceElemPlace p elemSz i) (.own 1) elem) := by
      rw [hrange, BigSepL.bigSepL_cons.to_eq, ← sliceElemPlace_zero p elemSz]
    icases hsplit0 $$ Helems with ⟨H0, Hrest⟩
    icases live_place_pts_uninit_extract_place_meta pc.env (placeOffset p Size.ZERO) (.own 1) elem $$
      H0 with ⟨⟨%aid, %off, #Hpm0⟩, H0'⟩
    ihave Hsm := (slice_meta_of_place_meta_zero' p elem (Int.ofNat (n + 1)) aid off
      hp.1 (Int.natCast_nonneg _)) $$ Hpm0
    have hrecomb : live_place_pts_uninit T pc.env (placeOffset p Size.ZERO) (.own 1) elem ∗
        ([∗list] i ∈ List.map Nat.succ (List.range n),
          live_place_pts_uninit T pc.env (sliceElemPlace p elemSz i) (.own 1) elem) ⊢@{IProp GF}
        [∗list] i ∈ List.range (Int.ofNat (n + 1)).toNat,
          live_place_pts_uninit T pc.env (placeOffset p ⟨i * elemSz.raw⟩) (.own 1) elem := by
      have hto : (Int.ofNat (n + 1)).toNat = n + 1 := rfl
      rw [hto, hrange, BigSepL.bigSepL_cons.to_eq]
      iintro ⟨H1, H2⟩
      isplitl [H1]
      · have hzero : ({ raw := 0 * elemSz.raw } : Offset) = Size.ZERO := by simp [Size.ZERO]
        rw [hzero]; iexact H1
      · simp only [sliceElemPlace]; iexact H2
    iexists (n + 1)
    isplitr
    · ipureintro; exact hp
    · simp only [Nat.succ_ne_zero, ↓reduceIte]
      iapply (live_typed_slice_pts_uninit_split pc.env p (.own 1) elem
        (Int.ofNat (n + 1)) elemSz elemAl hwf helay hp.1).mpr
      iexists aid, off
      isplitr
      · iexact Hsm
      · iapply hrecomb; iframe H0' Hrest

/-- Post-element-drop recombination for `(sliceHiTyRelWithSem H_T sliceSem br).deinitPlace`. -/
theorem slice_deinitPlace_of_elems_uninit (H_T : HiTyRel T GF Eff pc)
    (sliceSem : SemTyInterp T GF pc) (br : SliceSemBridge pc H_T.semInterp sliceSem)
    (hdeinit : ∀ p', H_T.deinitPlace p' ⊢@{IProp GF}
      live_place_pts_uninit T pc.env p' (.own 1) H_T.semInterp.resolvedTy.ty)
    (p : MrPlace) (len : Nat) (hp : SlicePlacePure T p br.elem_al len) :
    ([∗list] i ∈ List.range len, H_T.deinitPlace (sliceElemPlace p br.elem_sz i)) ⊢@{IProp GF}
      (sliceHiTyRelWithSem H_T sliceSem br).deinitPlace p := by
  refine (BigSepL.bigSepL_mono fun {_ i} _ => hdeinit (sliceElemPlace p br.elem_sz i)).trans ?_
  exact slice_deinitPlace_of_live_elems_uninit pc H_T.semInterp.tyWf.ty_wf br.elem_layout p len hp

/-- Specialization of `slice_deinitPlace_of_elems_uninit` to `sliceHiTyRel`. -/
theorem sliceHiTyRel_deinitPlace_of_elems_uninit (H_T : HiTyRel T GF Eff pc)
    (hsized : H_T.semInterp.resolvedTy.pointee.layout.isSized = true)
    (hdeinit : ∀ p', H_T.deinitPlace p' ⊢@{IProp GF}
      live_place_pts_uninit T pc.env p' (.own 1) H_T.semInterp.resolvedTy.ty)
    (p : MrPlace) (len : Nat)
    (hp : SlicePlacePure T p
      (Classical.choose (Classical.choose_spec
        (sized_pointee_cells_of_wf (pc := pc) H_T.semInterp.tyWf hsized))) len) :
    ([∗list] i ∈ List.range len,
      H_T.deinitPlace
        (sliceElemPlace p (Classical.choose (sized_pointee_cells_of_wf (pc := pc) H_T.semInterp.tyWf hsized)) i)) ⊢@{IProp GF}
      (sliceHiTyRel H_T hsized).deinitPlace p :=
  slice_deinitPlace_of_elems_uninit H_T _
    (sliceSemBridge_direct pc H_T.semInterp hsized H_T.zeroShareSteps) hdeinit p len hp

section SliceMarkers

theorem sliceHiTyRelWithSem_hiPureDrop (H_T : HiTyRel T GF Eff pc)
    (sliceSem : SemTyInterp T GF pc) (br : SliceSemBridge pc H_T.semInterp sliceSem)
    [hd : HiPureDrop H_T] :
    HiPureDrop (sliceHiTyRelWithSem H_T sliceSem br) := by
  constructor; intro xs; induction xs with
  | nil => rfl
  | cons a xs ih => change (do H_T.dropItree a; sliceDropItree H_T xs) = pure (); rw [hd.dropItree_eq a, pure_bind]; exact ih

instance instHiPureDropSliceHiTyRel (H_T : HiTyRel T GF Eff pc)
    (hsized : H_T.semInterp.resolvedTy.pointee.layout.isSized = true) [HiPureDrop H_T] :
    HiPureDrop (sliceHiTyRel H_T hsized) :=
  sliceHiTyRelWithSem_hiPureDrop H_T _ (sliceSemBridge_direct pc H_T.semInterp hsized H_T.zeroShareSteps)

private theorem sliceOwnRel_send_list (H_T : HiTyRel T GF Eff pc) [hs : HiSend H_T]
    (γt₁ γt₂ : LLBCThreadId) :
    ∀ (xs : List H_T.HiTy) (vs : List LLBCVal),
      ([∗list] a_i; v_i ∈ xs; vs, H_T.ownRel γt₁ a_i v_i) ⊢@{IProp GF}
        ([∗list] a_i; v_i ∈ xs; vs, H_T.ownRel γt₂ a_i v_i)
  | [], [] => .rfl
  | [], _ :: _ | _ :: _, [] => by
    iintro H; ihave %hl := BigSepL2.bigSepL2_length $$ H; simp at hl
  | a :: xs, v :: vs => by
    rw [BigSepL2.bigSepL2_cons.to_eq, BigSepL2.bigSepL2_cons.to_eq]; iintro ⟨Hhd, Htl⟩
    isplitl [Hhd]; · iapply hs.ownRel_send γt₁ γt₂ a v $$ Hhd
    · iapply sliceOwnRel_send_list H_T γt₁ γt₂ xs vs $$ Htl

theorem sliceHiTyRelWithSem_hiSend (H_T : HiTyRel T GF Eff pc)
    (sliceSem : SemTyInterp T GF pc) (br : SliceSemBridge pc H_T.semInterp sliceSem)
    [hs : HiSend H_T] :
    HiSend (sliceHiTyRelWithSem H_T sliceSem br) where
  sem_send := br.send_of_elem hs.sem_send
  ownRel_send γt₁ γt₂ xs v := by
    cases v with | slice vs => exact sliceOwnRel_send_list H_T γt₁ γt₂ xs vs | _ => exact .rfl
  hiOwnVal_send _ _ _ _ := .rfl

instance instHiSendSliceHiTyRel (H_T : HiTyRel T GF Eff pc)
    (hsized : H_T.semInterp.resolvedTy.pointee.layout.isSized = true) [HiSend H_T] :
    HiSend (sliceHiTyRel H_T hsized) :=
  sliceHiTyRelWithSem_hiSend H_T _ (sliceSemBridge_direct pc H_T.semInterp hsized H_T.zeroShareSteps)

private theorem sliceShrRelList_sync (H_T : HiTyRel T GF Eff pc) [hs : HiSync H_T]
    (γt₁ γt₂ : LLBCThreadId) (q : Qp) :
    ∀ (xs : List H_T.HiTy) (ws : List H_T.ShrWit) (us : List LLBCVal),
      sliceShrRelList H_T γt₁ q xs ws us ⊢@{IProp GF} sliceShrRelList H_T γt₂ q xs ws us
  | [], [], [] => .rfl
  | a :: xs, w :: ws, u :: us => by
    unfold sliceShrRelList; iintro ⟨Hhd, Htl⟩
    isplitl [Hhd]; · iapply hs.shrRel_sync γt₁ γt₂ q a w u $$ Hhd
    · iapply sliceShrRelList_sync H_T γt₁ γt₂ q xs ws us $$ Htl
  | [], _ :: _, _ | _ :: _, [], _ | _ :: _, _ :: _, [] | [], [], _ :: _ => .rfl

private theorem sliceShrRelList_split_timeless (H_T : HiTyRel T GF Eff pc) [hs : HiSync H_T] :
    ∀ (xs : List H_T.HiTy) (ws : List H_T.ShrWit) (us : List LLBCVal),
      ∃ (Spine : IProp GF) (Core : Qp → IProp GF),
        Persistent (PROP := IProp GF) Spine ∧ Fractional (PROP := IProp GF) Core ∧
        (∀ q, Timeless (PROP := IProp GF) (Core q)) ∧
        (∀ γt q, sliceShrRelList H_T γt q xs ws us ⊣⊢@{IProp GF} Spine ∗ Core q)
  | [], [], [] =>
    ⟨iprop(emp), fun _ => iprop(emp), inferInstance, inferInstance, fun _ => inferInstance,
      fun _ _ => BI.emp_sep.symm⟩
  | a :: xs, w :: ws, u :: us => by
    obtain ⟨S1, C1, hP1, hF1, hT1, hEq1⟩ := hs.shrRel_split_timeless a w u
    obtain ⟨S2, C2, hP2, hF2, hT2, hEq2⟩ := sliceShrRelList_split_timeless H_T xs ws us
    refine ⟨iprop(S1 ∗ S2), fun q => iprop(C1 q ∗ C2 q), inferInstance, inferInstance,
      fun _ => inferInstance, fun γt q => ?_⟩
    unfold sliceShrRelList; dsimp only; isplit
    · iintro ⟨H1, H2⟩
      icases (hEq1 γt q).mp $$ H1 with ⟨#HS1, HC1⟩
      icases (hEq2 γt q).mp $$ H2 with ⟨#HS2, HC2⟩
      isplitl []; · iframe HS1 HS2
      · iframe HC1 HC2
    · iintro ⟨⟨HS1, HS2⟩, ⟨HC1, HC2⟩⟩
      isplitl [HS1 HC1]; · { iapply (hEq1 γt q).mpr; iframe HS1 HC1 }
      · iapply (hEq2 γt q).mpr; iframe HS2 HC2
  | [], _ :: _, _ | _ :: _, [], _ | _ :: _, _ :: _, [] | [], [], _ :: _ =>
    split_timeless_false _ fun _ _ => by dsimp only [sliceShrRelList]; exact .rfl

private theorem sliceElems_split_timeless (I_T : SemTyInterp T GF pc)
    (hSplit : ∀ p' u', ∃ (Spine : IProp GF) (Core : Qp → IProp GF),
      Persistent (PROP := IProp GF) Spine ∧ Fractional (PROP := IProp GF) Core ∧
      (∀ q, Timeless (PROP := IProp GF) (Core q)) ∧
      (∀ γt q, I_T.shrPlace γt q p' u' ⊣⊢@{IProp GF} Spine ∗ Core q))
    (p : MrPlace) (sz : Size) :
    ∀ (k : Nat) (us : List LLBCVal),
      ∃ (Spine : IProp GF) (Core : Qp → IProp GF),
        Persistent (PROP := IProp GF) Spine ∧ Fractional (PROP := IProp GF) Core ∧
        (∀ q, Timeless (PROP := IProp GF) (Core q)) ∧
        (∀ γt q,
          ([∗list] i ↦ u ∈ us, I_T.shrPlace γt q (sliceElemPlace p sz (k + i)) u) ⊣⊢@{IProp GF}
            Spine ∗ Core q)
  | _, [] =>
    ⟨iprop(emp), fun _ => iprop(emp), inferInstance, inferInstance, fun _ => inferInstance,
      fun _ _ => by rw [BigSepL.bigSepL_nil.to_eq]; exact BI.emp_sep.symm⟩
  | k, u :: us => by
    obtain ⟨S1, C1, hP1, hF1, hT1, hEq1⟩ := hSplit (sliceElemPlace p sz (k + 0)) u
    obtain ⟨S2, C2, hP2, hF2, hT2, hEq2⟩ := sliceElems_split_timeless I_T hSplit p sz (k + 1) us
    have hcomm : ∀ (γt : LLBCThreadId) (q : Qp),
        (([∗list] i ↦ w ∈ us, I_T.shrPlace γt q (sliceElemPlace p sz (k + (i + 1))) w) : IProp GF) =
        ([∗list] i ↦ w ∈ us, I_T.shrPlace γt q (sliceElemPlace p sz (k + 1 + i)) w) := by
      intro γt q; apply BigSepL.bigSepL_eq; intro i w _; rw [show k + (i + 1) = k + 1 + i by omega]
    refine ⟨iprop(S1 ∗ S2), fun q => iprop(C1 q ∗ C2 q), inferInstance, inferInstance,
      fun _ => inferInstance, fun γt q => ?_⟩
    rw [BigSepL.bigSepL_cons.to_eq, hcomm γt q]; dsimp only; isplit
    · iintro ⟨H1, H2⟩
      icases (hEq1 γt q).mp $$ H1 with ⟨#HS1, HC1⟩
      icases (hEq2 γt q).mp $$ H2 with ⟨#HS2, HC2⟩
      isplitl []; · iframe HS1 HS2
      · iframe HC1 HC2
    · iintro ⟨⟨HS1, HS2⟩, ⟨HC1, HC2⟩⟩
      isplitl [HS1 HC1]; · { iapply (hEq1 γt q).mpr; iframe HS1 HC1 }
      · iapply (hEq2 γt q).mpr; iframe HS2 HC2

theorem sliceHiTyRelWithSem_hiSync (H_T : HiTyRel T GF Eff pc)
    (sliceSem : SemTyInterp T GF pc) (br : SliceSemBridge pc H_T.semInterp sliceSem)
    [hs : HiSync H_T] :
    HiSync (sliceHiTyRelWithSem H_T sliceSem br) where
  sem_sync := br.sync_of_elem hs.sem_sync
  shrRel_sync γt₁ γt₂ q xs ws u := by
    cases u with
    | slice us =>
      dsimp only [sliceHiTyRelWithSem]; iintro H
      iapply (sliceShrRel_iff_list H_T γt₂ q xs ws us).mpr
      iapply sliceShrRelList_sync H_T γt₁ γt₂ q xs ws us
      iapply (sliceShrRel_iff_list H_T γt₁ q xs ws us).mp; iexact H
    | _ => exact .rfl
  shrRel_split_timeless xs ws u := by
    cases u with
    | slice us =>
      obtain ⟨S, C, hP, hF, hT, hEq⟩ := sliceShrRelList_split_timeless H_T xs ws us
      exact ⟨S, C, hP, hF, hT, fun γt q => (sliceShrRel_iff_list H_T γt q xs ws us).trans (hEq γt q)⟩
    | _ => exact split_timeless_false _ fun _ _ => by dsimp only [sliceHiTyRelWithSem, sliceShrRel]; exact .rfl
  shrPlace_split_timeless p u := by
    cases u with
    | slice us =>
      obtain ⟨S_el, C_el, hP_el, hF_el, hT_el, hEq_el⟩ :=
        sliceElems_split_timeless H_T.semInterp hs.shrPlace_split_timeless p br.elem_sz 0 us
      refine ⟨iprop(⌜SlicePlacePure T p br.elem_al us.length⌝ ∗ S_el), C_el, inferInstance, hF_el, hT_el,
        fun γt q => (br.shrPlace_slice_iff γt q p us).trans ?_⟩
      dsimp only [sliceShrPlace]
      rw [bigSepL_shift_zero (f := fun i u => H_T.semInterp.shrPlace γt q (sliceElemPlace p br.elem_sz i) u)]
      isplit
      · iintro ⟨%hp, Helems⟩; icases (hEq_el γt q).mp $$ Helems with ⟨#HS, HC⟩
        isplitl []; · { isplitr; · { ipureintro; exact hp }; iexact HS }; iexact HC
      · iintro ⟨⟨%hp, #HS⟩, HC⟩
        isplitr; · { ipureintro; exact hp }; iapply (hEq_el γt q).mpr; iframe HS HC
    | _ => exact split_timeless_false _ fun γt q => br.shrPlace_nonSlice_false γt q p _ (fun _ h => by cases h)

instance instHiSyncSliceHiTyRel (H_T : HiTyRel T GF Eff pc)
    (hsized : H_T.semInterp.resolvedTy.pointee.layout.isSized = true) [HiSync H_T] :
    HiSync (sliceHiTyRel H_T hsized) :=
  sliceHiTyRelWithSem_hiSync H_T _ (sliceSemBridge_direct pc H_T.semInterp hsized H_T.zeroShareSteps)

private theorem sliceOwnRel_agree_list (H_T : HiTyRel T GF Eff pc) [ha : HiAgree H_T]
    (γt : LLBCThreadId) :
    ∀ (xs₁ xs₂ : List H_T.HiTy) (vs : List LLBCVal),
      ([∗list] a_i; v_i ∈ xs₁; vs, H_T.ownRel γt a_i v_i) -∗
      ([∗list] a_i; v_i ∈ xs₂; vs, H_T.ownRel γt a_i v_i) -∗
      (⌜xs₁ = xs₂⌝ : IProp GF)
  | [], [], [] => by iintro _ _; ipureintro; rfl
  | [], _ :: _, [] | _, [], _ :: _ => by
    iintro _ H; ihave %hl := BigSepL2.bigSepL2_length $$ H; ipureintro; exfalso; simp at hl
  | _ :: _, [], [] | [], _, _ :: _ | _ :: _, _ :: _, [] => by
    iintro H _; ihave %hl := BigSepL2.bigSepL2_length $$ H; ipureintro; exfalso; simp at hl
  | a₁ :: xs₁, a₂ :: xs₂, v :: vs => by
    rw [BigSepL2.bigSepL2_cons.to_eq, BigSepL2.bigSepL2_cons.to_eq]; iintro ⟨H1, Ht1⟩ ⟨H2, Ht2⟩
    ihave %heq := ha.ownRel_agree γt a₁ a₂ v $$ H1 H2
    ihave %htl := sliceOwnRel_agree_list H_T γt xs₁ xs₂ vs $$ Ht1 Ht2
    ipureintro; subst heq htl; rfl

private theorem sliceShrRelList_agree (H_T : HiTyRel T GF Eff pc) [ha : HiAgree H_T]
    (γt : LLBCThreadId) (q₁ q₂ : Qp) :
    ∀ (xs₁ xs₂ : List H_T.HiTy) (ws₁ ws₂ : List H_T.ShrWit) (us : List LLBCVal),
      sliceShrRelList H_T γt q₁ xs₁ ws₁ us -∗
      sliceShrRelList H_T γt q₂ xs₂ ws₂ us -∗
      (⌜xs₁ = xs₂⌝ : IProp GF) := by
  intro xs₁ xs₂ ws₁ ws₂ us
  induction us generalizing xs₁ xs₂ ws₁ ws₂ with
  | nil =>
    cases xs₁ <;> cases ws₁ <;> cases xs₂ <;> cases ws₂ <;> dsimp only [sliceShrRelList]
    · iintro _ _; ipureintro; rfl
    all_goals first | (iintro %hf _; cases hf) | (iintro _ %hf; cases hf)
  | cons u us ih =>
    cases xs₁ <;> cases ws₁ <;> cases xs₂ <;> cases ws₂ <;> dsimp only [sliceShrRelList]
    case cons.cons.cons.cons a₁ xs₁ w₁ ws₁ a₂ xs₂ w₂ ws₂ =>
      iintro ⟨H1, Ht1⟩ ⟨H2, Ht2⟩
      ihave %heq := ha.shrRel_agree γt q₁ q₂ a₁ a₂ w₁ w₂ u $$ H1 H2
      ihave %htl := ih xs₁ xs₂ ws₁ ws₂ $$ Ht1 Ht2
      ipureintro; subst heq htl; rfl
    all_goals first | (iintro %hf _; cases hf) | (iintro _ %hf; cases hf)

theorem sliceHiTyRelWithSem_hiAgree (H_T : HiTyRel T GF Eff pc)
    (sliceSem : SemTyInterp T GF pc) (br : SliceSemBridge pc H_T.semInterp sliceSem)
    [ha : HiAgree H_T] :
    HiAgree (sliceHiTyRelWithSem H_T sliceSem br) where
  ownRel_agree γt xs₁ xs₂ v := by
    cases v with
    | slice vs => exact sliceOwnRel_agree_list H_T γt xs₁ xs₂ vs
    | _ => dsimp only [sliceHiTyRelWithSem, sliceOwnRel]; iintro %hf _; cases hf
  shrRel_agree γt q₁ q₂ xs₁ xs₂ ws₁ ws₂ u := by
    cases u with
    | slice us =>
      dsimp only [sliceHiTyRelWithSem]; iintro H1 H2
      icases (sliceShrRel_iff_list H_T γt q₁ xs₁ ws₁ us).mp $$ H1 with H1'
      icases (sliceShrRel_iff_list H_T γt q₂ xs₂ ws₂ us).mp $$ H2 with H2'
      iapply sliceShrRelList_agree H_T γt q₁ q₂ xs₁ xs₂ ws₁ ws₂ us $$ H1' H2'
    | _ => dsimp only [sliceHiTyRelWithSem, sliceShrRel]; iintro %hf _; cases hf

instance instHiAgreeSliceHiTyRel (H_T : HiTyRel T GF Eff pc)
    (hsized : H_T.semInterp.resolvedTy.pointee.layout.isSized = true) [HiAgree H_T] :
    HiAgree (sliceHiTyRel H_T hsized) :=
  sliceHiTyRelWithSem_hiAgree H_T _ (sliceSemBridge_direct pc H_T.semInterp hsized H_T.zeroShareSteps)

end SliceMarkers

/-! ### Element Indexing Accessors & Array-to-Slice `Unsize` Bridges -/

section SliceAccessorsAndUnsize

/-- Extract length equality `vs.length = xs.length` and slice metadata from `sliceHiTyRel.ownHiPlace`. -/
theorem slice_ownHiPlace_meta_withSem (H_T : HiTyRel T GF Eff pc)
    (sliceSem : SemTyInterp T GF pc) (br : SliceSemBridge pc H_T.semInterp sliceSem)
    (γt : LLBCThreadId) (p : MrPlace) (xs : List H_T.HiTy) (vs : List LLBCVal) :
    (sliceHiTyRelWithSem H_T sliceSem br).ownHiPlace γt p xs (.slice vs) ⊢@{IProp GF}
      ⌜vs.length = xs.length ∧ SlicePlacePure T p br.elem_al vs.length⌝ ∗
      (sliceHiTyRelWithSem H_T sliceSem br).ownHiPlace γt p xs (.slice vs) := by
  unfold HiTyRel.ownHiPlace; dsimp only [sliceHiTyRelWithSem, sliceOwnRel]; iintro ⟨Hown, Hpl⟩
  ihave %hlen := BigSepL2.bigSepL2_length $$ Hown
  icases (br.ownPlace_slice_iff γt p vs).mp $$ Hpl with Hpl'; iunfold sliceOwnPlace at Hpl'
  icases Hpl' with ⟨%hp, Helems⟩
  isplitr; · { ipureintro; exact ⟨hlen.symm, hp⟩ }
  isplitl [Hown]; · iexact Hown
  iapply (br.ownPlace_slice_iff γt p vs).mpr; dsimp only [sliceOwnPlace]
  isplitr; · { ipureintro; exact hp }; iexact Helems

/-- Single-element write/update accessor for `(sliceHiTyRelWithSem ...).ownHiPlace` at index `i < vs.length`. -/
theorem slice_ownHiPlace_index_acc_withSem (H_T : HiTyRel T GF Eff pc)
    (sliceSem : SemTyInterp T GF pc) (br : SliceSemBridge pc H_T.semInterp sliceSem)
    (γt : LLBCThreadId) (p : MrPlace) (xs : List H_T.HiTy) (vs : List LLBCVal)
    {i : Nat} (hi : i < vs.length) :
    (sliceHiTyRelWithSem H_T sliceSem br).ownHiPlace γt p xs (.slice vs) ⊢@{IProp GF}
      ∃ (hix : i < xs.length),
        H_T.ownHiPlace γt (sliceElemPlace p br.elem_sz i) (xs[i]'hix) (vs[i]'hi) ∗
        (∀ (a' : H_T.HiTy) (v' : LLBCVal),
          H_T.ownHiPlace γt (sliceElemPlace p br.elem_sz i) a' v' -∗
          (sliceHiTyRelWithSem H_T sliceSem br).ownHiPlace γt p (xs.set i a') (.slice (vs.set i v'))) := by
  unfold HiTyRel.ownHiPlace; dsimp only [sliceHiTyRelWithSem, sliceOwnRel]; iintro ⟨Hown, Hpl⟩
  ihave %hlen := BigSepL2.bigSepL2_length $$ Hown
  have hix : i < xs.length := by omega
  have hgetx : xs[i]? = some (xs[i]'hix) := List.getElem?_eq_getElem hix
  have hgetv : vs[i]? = some (vs[i]'hi) := List.getElem?_eq_getElem hi
  icases (BigSepL2.bigSepL2_insert_acc (PROP := IProp GF) hgetx hgetv) $$ Hown with ⟨Hown_i, Hown_close⟩
  icases (br.ownPlace_slice_iff γt p vs).mp $$ Hpl with Hpl'; iunfold sliceOwnPlace at Hpl'
  icases Hpl' with ⟨%hp, Helems⟩
  icases (BigSepL.bigSepL_insert_acc (PROP := IProp GF) hgetv) $$ Helems with ⟨Hpl_i, Hpl_close⟩
  iexists hix; isplitl [Hown_i Hpl_i]; · iframe Hown_i Hpl_i
  iintro %a' %v' ⟨Hown_i', Hpl_i'⟩
  isplitl [Hown_i' Hown_close]; · { iapply Hown_close $$ %a' %v' Hown_i' }
  · iapply (br.ownPlace_slice_iff γt p (vs.set i v')).mpr; dsimp only [sliceOwnPlace]
    isplitr; · { ipureintro; simpa [SlicePlacePure, List.length_set] using hp }
    · iapply Hpl_close $$ %v' Hpl_i'

/-- Specialization of `slice_ownHiPlace_index_acc_withSem` to `sliceHiTyRel`. -/
theorem slice_ownHiPlace_index_acc (H_T : HiTyRel T GF Eff pc)
    (hsized : H_T.semInterp.resolvedTy.pointee.layout.isSized = true)
    (γt : LLBCThreadId) (p : MrPlace) (xs : List H_T.HiTy) (vs : List LLBCVal)
    {i : Nat} (hi : i < vs.length) :
    (sliceHiTyRel H_T hsized).ownHiPlace γt p xs (.slice vs) ⊢@{IProp GF}
      ∃ (hix : i < xs.length),
        H_T.ownHiPlace γt
          (sliceElemPlace p (Classical.choose (sized_pointee_cells_of_wf (pc := pc) H_T.semInterp.tyWf hsized)) i)
          (xs[i]'hix) (vs[i]'hi) ∗
        (∀ (a' : H_T.HiTy) (v' : LLBCVal),
          H_T.ownHiPlace γt
            (sliceElemPlace p (Classical.choose (sized_pointee_cells_of_wf (pc := pc) H_T.semInterp.tyWf hsized)) i)
            a' v' -∗
          (sliceHiTyRel H_T hsized).ownHiPlace γt p (xs.set i a') (.slice (vs.set i v'))) :=
  slice_ownHiPlace_index_acc_withSem H_T _ (sliceSemBridge_direct pc H_T.semInterp hsized H_T.zeroShareSteps)
    γt p xs vs hi

/-- Single-element read accessor for `(sliceHiTyRelWithSem ...).shrHiPlace` at index `i < us.length`. -/
theorem slice_shrHiPlace_index_withSem (H_T : HiTyRel T GF Eff pc)
    (sliceSem : SemTyInterp T GF pc) (br : SliceSemBridge pc H_T.semInterp sliceSem)
    (γt : LLBCThreadId) (q : Qp) (p : MrPlace)
    (xs : List H_T.HiTy) (ws : List H_T.ShrWit) (us : List LLBCVal)
    {i : Nat} (hi : i < us.length) :
    (sliceHiTyRelWithSem H_T sliceSem br).shrHiPlace γt q p xs ws (.slice us) ⊢@{IProp GF}
      ∃ (hix : i < xs.length) (hiw : i < ws.length),
        H_T.shrHiPlace γt q (sliceElemPlace p br.elem_sz i) (xs[i]'hix) (ws[i]'hiw) (us[i]'hi) ∗
        (H_T.shrHiPlace γt q (sliceElemPlace p br.elem_sz i) (xs[i]'hix) (ws[i]'hiw) (us[i]'hi) -∗
          (sliceHiTyRelWithSem H_T sliceSem br).shrHiPlace γt q p xs ws (.slice us)) := by
  unfold HiTyRel.shrHiPlace; dsimp only [sliceHiTyRelWithSem, sliceShrRel]; iintro ⟨⟨%hlenw, Hshr⟩, Hspl⟩
  ihave %hlenz := BigSepL2.bigSepL2_length $$ Hshr
  have hix : i < xs.length := by have hz : (xs.zip ws).length = min xs.length ws.length := List.length_zip; omega
  have hiw : i < ws.length := by omega
  have hiz : i < (xs.zip ws).length := by simp [List.length_zip]; omega
  have hgetz : (xs.zip ws)[i]? = some ((xs[i]'hix, ws[i]'hiw)) := by
    rw [List.getElem?_eq_getElem hiz, List.getElem_zip]
  have hgetu : us[i]? = some (us[i]'hi) := List.getElem?_eq_getElem hi
  icases (BigSepL2.bigSepL2_insert_acc (PROP := IProp GF) hgetz hgetu) $$ Hshr with ⟨Hshr_i, Hshr_close⟩
  icases (br.shrPlace_slice_iff γt q p us).mp $$ Hspl with Hspl'; iunfold sliceShrPlace at Hspl'
  icases Hspl' with ⟨%hp, Helems⟩
  icases (BigSepL.bigSepL_insert_acc (PROP := IProp GF) hgetu) $$ Helems with ⟨Hspl_i, Hspl_close⟩
  iexists hix, hiw; isplitl [Hshr_i Hspl_i]; · iframe Hshr_i Hspl_i
  iintro ⟨Hshr_i', Hspl_i'⟩
  isplitl [Hshr_i' Hshr_close]
  · isplitr; · { ipureintro; exact hlenw }
    let aw := (xs[i]'hix, ws[i]'hiw); let ui := us[i]'hi
    ihave Hshr' := Hshr_close $$ %aw %ui Hshr_i'
    iapply (show ([∗list] x; y ∈ (xs.zip ws).set i aw; us.set i ui, H_T.shrRel γt q x.1 x.2 y) ⊢@{IProp GF}
        ([∗list] x; y ∈ xs.zip ws; us, H_T.shrRel γt q x.1 x.2 y) from by
      have h1 : (xs.zip ws).set i aw = xs.zip ws := by
        simpa [aw, List.getElem_zip] using List.set_getElem_self hiz
      rw [h1, List.set_getElem_self hi])
    iexact Hshr'
  · iapply (br.shrPlace_slice_iff γt q p us).mpr; dsimp only [sliceShrPlace]
    isplitr; · { ipureintro; exact hp }
    let ui := us[i]'hi; ihave Helems' := Hspl_close $$ %ui Hspl_i'
    iapply (show ([∗list] k ↦ x ∈ us.set i ui,
          H_T.semInterp.shrPlace γt q (sliceElemPlace p br.elem_sz k) x) ⊢@{IProp GF}
        ([∗list] k ↦ x ∈ us, H_T.semInterp.shrPlace γt q (sliceElemPlace p br.elem_sz k) x) from by
      rw [List.set_getElem_self hi])
    iexact Helems'

/-- Specialization of `slice_shrHiPlace_index_withSem` to `sliceHiTyRel`. -/
theorem slice_shrHiPlace_index (H_T : HiTyRel T GF Eff pc)
    (hsized : H_T.semInterp.resolvedTy.pointee.layout.isSized = true)
    (γt : LLBCThreadId) (q : Qp) (p : MrPlace)
    (xs : List H_T.HiTy) (ws : List H_T.ShrWit) (us : List LLBCVal)
    {i : Nat} (hi : i < us.length) :
    (sliceHiTyRel H_T hsized).shrHiPlace γt q p xs ws (.slice us) ⊢@{IProp GF}
      ∃ (hix : i < xs.length) (hiw : i < ws.length),
        H_T.shrHiPlace γt q
          (sliceElemPlace p (Classical.choose (sized_pointee_cells_of_wf (pc := pc) H_T.semInterp.tyWf hsized)) i)
          (xs[i]'hix) (ws[i]'hiw) (us[i]'hi) ∗
        (H_T.shrHiPlace γt q
          (sliceElemPlace p (Classical.choose (sized_pointee_cells_of_wf (pc := pc) H_T.semInterp.tyWf hsized)) i)
          (xs[i]'hix) (ws[i]'hiw) (us[i]'hi) -∗
          (sliceHiTyRel H_T hsized).shrHiPlace γt q p xs ws (.slice us)) :=
  slice_shrHiPlace_index_withSem H_T _ (sliceSemBridge_direct pc H_T.semInterp hsized H_T.zeroShareSteps)
    γt q p xs ws us hi

/-- Array-to-slice `Unsize` coercion (`&mut [T; N] → &mut [T]`) wrapping
    `LLBC.ownValPlace_array_to_ownSlicePlace`. -/
theorem ownHiPlace_array_to_slice
    (κ : InstCtx T GF pc SemCtx.empty)
    {H_T : HiTyRel T GF Eff pc} (sliceSem : SemTyInterp T GF pc)
    (br : SliceSemBridge pc H_T.semInterp sliceSem)
    {arrPty : PolyTyId} {arrRty : ResolvedTy} {elem : PolyTyId} {count : PolyConst}
    {mCount : Int}
    (hres_arr : κ.resolvePoly? arrPty false 64 = .ok arrRty)
    (hgp : getPolyTy? pc.bundle arrPty = .ok (.Array elem count))
    (hres_elem : κ.resolvePoly? elem false 64 = .ok H_T.semInterp.resolvedTy)
    (harr : arrRty.ty = .Array H_T.semInterp.resolvedTy.ty mCount)
    (hOwnEquiv : ∀ γt' p' v', ownValPlace κ γt' p' elem v' ⊢@{IProp GF} H_T.semInterp.ownPlace γt' p' v')
    (γt : LLBCThreadId) (p : MrPlace) (xs : List H_T.HiTy) (vs : List LLBCVal)
    (hnz : p.ptr.thin_pointer.addr ≠ 0)
    (husize : (IntType.usizeTy T).canRepresent mCount = true) :
    sliceOwnRel H_T γt xs (.slice vs) ∗ ownValPlace κ γt p arrPty (.array vs) ⊢@{IProp GF}
      ⌜vs.length = mCount.toNat ∧ Int.ofNat vs.length = mCount⌝ ∗
      (sliceHiTyRelWithSem H_T sliceSem br).ownHiPlace γt
        { p with ptr := p.ptr.thin_pointer.widen (some (.ElementCount mCount)) }
        xs (.slice vs) := by
  let p_wide : MrPlace := { p with ptr := p.ptr.thin_pointer.widen (some (.ElementCount mCount)) }
  iintro ⟨Hown, Harr⟩
  icases LLBC.ownValPlace_array_to_ownSlicePlace κ hres_arr hgp hres_elem harr
      br.elem_layout γt p vs hnz husize $$ Harr with ⟨%hlen, Hsl⟩
  isplitr; · ipureintro; exact hlen
  unfold HiTyRel.ownHiPlace; dsimp only [sliceHiTyRelWithSem]; isplitl [Hown]; · iexact Hown
  iapply (br.ownPlace_slice_iff γt p_wide vs).mpr
  iunfold LLBC.ownSlicePlace at Hsl; dsimp only [sliceOwnPlace]
  icases Hsl with ⟨%rty', %sz', %al', %hp, Helems⟩
  have hr : rty' = H_T.semInterp.resolvedTy := Except.ok.inj (hp.1.symm.trans hres_elem); subst hr
  have hszal : sz' = br.elem_sz ∧ al' = br.elem_al := by
    have h := Option.some.inj (hp.2.1.symm.trans br.elem_layout); cases h; exact ⟨rfl, rfl⟩
  obtain ⟨rfl, rfl⟩ := hszal
  isplitr; · ipureintro; exact hp.2.2
  iapply BigSepL.bigSepL_mono; · { intro i v _; exact hOwnEquiv γt _ v }; iexact Helems

/-- Array-to-slice `Unsize` coercion (`&[T; N] → &[T]`) wrapping
    `LLBC.shrValPlace_array_to_shrSlicePlace`. -/
theorem shrHiPlace_array_to_slice
    (κ : InstCtx T GF pc SemCtx.empty)
    {H_T : HiTyRel T GF Eff pc} (sliceSem : SemTyInterp T GF pc)
    (br : SliceSemBridge pc H_T.semInterp sliceSem)
    {arrPty : PolyTyId} {arrRty : ResolvedTy} {elem : PolyTyId} {count : PolyConst}
    {mCount : Int}
    (hres_arr : κ.resolvePoly? arrPty false 64 = .ok arrRty)
    (hgp : getPolyTy? pc.bundle arrPty = .ok (.Array elem count))
    (hres_elem : κ.resolvePoly? elem false 64 = .ok H_T.semInterp.resolvedTy)
    (harr : arrRty.ty = .Array H_T.semInterp.resolvedTy.ty mCount)
    (hShrEquiv : ∀ γt' q' p' u',
      shrValPlace κ γt' q' p' elem u' ⊢@{IProp GF} H_T.semInterp.shrPlace γt' q' p' u')
    (γt : LLBCThreadId) (q : Qp) (p : MrPlace)
    (xs : List H_T.HiTy) (ws : List H_T.ShrWit) (us : List LLBCVal)
    (hnz : p.ptr.thin_pointer.addr ≠ 0)
    (husize : (IntType.usizeTy T).canRepresent mCount = true) :
    sliceShrRel H_T γt q xs ws (.slice us) ∗ shrValPlace κ γt q p arrPty (.array us) ⊢@{IProp GF}
      ⌜us.length = mCount.toNat ∧ Int.ofNat us.length = mCount⌝ ∗
      (sliceHiTyRelWithSem H_T sliceSem br).shrHiPlace γt q
        { p with ptr := p.ptr.thin_pointer.widen (some (.ElementCount mCount)) }
        xs ws (.slice us) := by
  let p_wide : MrPlace := { p with ptr := p.ptr.thin_pointer.widen (some (.ElementCount mCount)) }
  iintro ⟨Hshr, Harr⟩
  icases LLBC.shrValPlace_array_to_shrSlicePlace κ hres_arr hgp hres_elem harr
      br.elem_layout γt q p us hnz husize $$ Harr with ⟨%hlen, Hsl⟩
  isplitr; · ipureintro; exact hlen
  unfold HiTyRel.shrHiPlace; dsimp only [sliceHiTyRelWithSem]; isplitl [Hshr]; · iexact Hshr
  iapply (br.shrPlace_slice_iff γt q p_wide us).mpr
  iunfold LLBC.shrSlicePlace at Hsl; dsimp only [sliceShrPlace]
  icases Hsl with ⟨%rty', %sz', %al', %hp, Helems⟩
  have hr : rty' = H_T.semInterp.resolvedTy := Except.ok.inj (hp.1.symm.trans hres_elem); subst hr
  have hszal : sz' = br.elem_sz ∧ al' = br.elem_al := by
    have h := Option.some.inj (hp.2.1.symm.trans br.elem_layout); cases h; exact ⟨rfl, rfl⟩
  obtain ⟨rfl, rfl⟩ := hszal
  isplitr; · ipureintro; exact hp.2.2
  iapply BigSepL.bigSepL_mono; · { intro i u _; exact hShrEquiv γt q _ u }; iexact Helems

end SliceAccessorsAndUnsize

end SliceHiTyRelSection

end Aeneas.HiRel
