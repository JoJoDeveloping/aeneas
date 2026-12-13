/-
  Layer-2 `HiTyRel` Interpretations for `core::cell::Cell<T>` and Pure-Erased
  `alloc::sync::Arc<T>` (`Aeneas.Stdlib.CellAndArcHiRel`).

  Implements `M42` over untouched Layer-3 `SemCtx.empty`:
  - Section 1: Shared structural & 1-field wrapper helpers (`live_place_pts_raw_layout_congr`,
      `place_meta_layout_congr`, `tuple1_zero_decode_iff`, `tuple1_zero_val_valid_iff`,
      `iwp_checkValueDerefLang_tuple1`).
  - Section 2: `Cell<T>` Layer-3 `SemTyInterp` (`cellSemTyInterp`) & `CellSemBridge`
      (supporting both standalone `cellSemTyInterp` and Charon `core::cell::Cell<T>` via
      `evalPolyTySem`).
  - Section 3: `cellHiTyRel` (`Cell<T> ↔ CellId` for `[HiCopy H_T]`, `ShrWit := GName`),
      connecting `Aeneas.ITree.CellId` to `CellLibGS` (`cellGhost`/`cellVal`), `cellMagicSpecs`
      for `CellE H_T.HiTy`, 0-step `hi_load_val`/`hi_store_val` (`pcellAuth_frag_update`),
      0-step `hi_share`/`hi_unshare` (via `[HiCopy H_T]` `Timeless` + `NaCInv.cancel`),
      `[HiPureDrop]` & `[HiSend]`, plus Wave-4 `Cell::{new, get, set, into_inner}` helpers.
  - Section 4: `Arc<T>` Layer-3 `SemTyInterp` (`arcTupleSemTyInterp`) & `ArcPtrBridge`.
  - Section 5: `arcHiTyRel` (`D6` Option 2 pure erasure `Arc<T> ↔ H_T.HiTy`), `Fractional`
      `arcShrRel` via `CancelableInvariant` (`arcShrInvN`), `arcHiInv` (`arcHiInvN`),
      `[HiPureDrop]`, `[HiSend]`, `[HiSync]`, `[HiAgree]`, plus `M72` operational helpers
      (`arc_hi_new_alloc`, `arc_hi_deref_read`, `arc_hi_clone_acc`, `arc_hi_drop_acc`,
      `arc_hi_drop_unshare`, `arc_hi_drop_reassemble_uninit`).
  - Section 6: Silent `private example` surface/typeclass sanity checks.
-/
import Proofs.Aeneas.HiRel.HiTyRelLaws
import Proofs.Aeneas.ITree.WeakestPreLaws
import Proofs.LLBC.Lib.CellAndArc

set_option autoImplicit false
set_option relaxedAutoImplicit false

local stepindex Nat

namespace Aeneas.Stdlib

open _root_.Iris _root_.Iris.Std _root_.Iris.Algebra _root_.Iris.BI _root_.Iris.COFE _root_.Iris.ORA
open _root_.Iris.ProofMode
open _root_.IrisITree
open _root_.Specr _root_.MiniRust _root_.MiniRust.Poly _root_.MiniRust.Iris _root_.LLBC
open _root_.LLBC.Lib
open _root_.Aeneas.HiRel _root_.Aeneas.ITree

local notation "ByteVal" => _root_.LLBC.ByteVal

/-! ## Section 1: Shared Structural & 1-Field Transparent Wrapper Helpers -/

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

private theorem sized_layout_of_isSized {T : Type} [Target T] {prog : Program} {rty : ResolvedTy}
    (hwf : LLBC.Poly.ResolvedTyWf T prog rty) (hsized : rty.pointee.layout.isSized = true) :
    ∃ sz al, rty.pointee.layout = .Sized sz al ∧ rty.ty.layout? T = some (.Sized sz al) := by
  cases hl : rty.pointee.layout with
  | Sized sz al => exact ⟨sz, al, rfl, hl ▸ hwf.layout_eq⟩
  | _ => simp [hl, LayoutStrategy.isSized] at hsized

private theorem ty_wf_checkAligned_mod {T : Type} [Target T] {prog : Program} {ty : Ty}
    {sz : Size} {al : Align}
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

private theorem size_alignTo_self_of_mod {sz : Size} {al : Align}
    (hmod : (sz.bytes % al.bytes == 0) = true) : sz.alignTo al = sz := by
  have hmod0 : sz.bytes % al.bytes = 0 := beq_iff_eq.mp hmod
  have hnat_eq : sz.raw % al.bytesNat = 0 := by
    have h1 : (sz.raw : Int) % (al.bytesNat : Int) = 0 := by
      simpa [Size.bytes, Align.bytes, Align.bytesNat] using hmod0
    exact_mod_cast h1
  cases sz with | mk r =>
  simp only [Size.alignTo, Align.bytesNat] at hnat_eq ⊢
  congr 1
  have hal_nat_pos : 0 < 2 ^ al.log2 := Nat.pow_pos (by decide)
  have hdiv_mul : (r / 2 ^ al.log2) * 2 ^ al.log2 = r := by
    have hdm := Nat.div_add_mod r (2 ^ al.log2)
    rw [hnat_eq, Nat.add_zero, Nat.mul_comm] at hdm
    exact hdm
  have hnum : r + 2 ^ al.log2 - 1 = (2 ^ al.log2 - 1) + (r / 2 ^ al.log2) * 2 ^ al.log2 := by
    omega
  rw [hnum, Nat.add_mul_div_right _ _ hal_nat_pos,
    Nat.div_eq_of_lt (Nat.sub_lt hal_nat_pos Nat.zero_lt_one), Nat.zero_add, hdiv_mul]

theorem live_place_pts_raw_layout_congr {T : Type} [Target T] {GF : BundledGFunctors}
    [BasicMemGS T GF]
    (env : GlobalEnv (BasicMem T)) (p : MrPlace) (dq : DFrac) (bs : SpecList ByteVal)
    {ty₁ ty₂ : Ty} (hlay : ty₁.layout? T = ty₂.layout? T) :
    live_place_pts_raw T env p dq bs ty₁ ⊣⊢@{IProp GF}
      live_place_pts_raw T env p dq bs ty₂ := by
  unfold live_place_pts_raw
  isplit
  · iintro ⟨%id, %kind, %ba, %asz, %aal, %off, %sz, %al, %hp, #Hi, Hsl⟩
    have h2 : ty₂.layout? T = some (.Sized sz al) := hlay.symm.trans hp.2.2.2.1
    iexists id, kind, ba, asz, aal, off, sz, al
    isplitr
    · ipureintro
      exact ⟨hp.1, hp.2.1, hp.2.2.1, h2, Ty.layout_eq_ret_of_layout? T ty₂ (.Sized sz al) h2,
        hp.2.2.2.2.2⟩
    · iframe Hi Hsl
  · iintro ⟨%id, %kind, %ba, %asz, %aal, %off, %sz, %al, %hp, #Hi, Hsl⟩
    have h1 : ty₁.layout? T = some (.Sized sz al) := hlay.trans hp.2.2.2.1
    iexists id, kind, ba, asz, aal, off, sz, al
    isplitr
    · ipureintro
      exact ⟨hp.1, hp.2.1, hp.2.2.1, h1, Ty.layout_eq_ret_of_layout? T ty₁ (.Sized sz al) h1,
        hp.2.2.2.2.2⟩
    · iframe Hi Hsl

theorem place_meta_layout_congr {T : Type} [Target T] {GF : BundledGFunctors}
    [BasicMemGS T GF]
    (p : MrPlace) {ty₁ ty₂ : Ty} (id : AllocId) (off : Offset)
    (hlay : ty₁.layout? T = ty₂.layout? T) :
    place_meta T p ty₁ id off ⊣⊢@{IProp GF} place_meta T p ty₂ id off := by
  unfold place_meta
  isplit
  · iintro ⟨%kind, %ba, %asz, %aal, %sz, %al, %hp, #Hi⟩
    have h2 : ty₂.layout? T = some (.Sized sz al) := hlay.symm.trans hp.2.2.2.1
    iexists kind, ba, asz, aal, sz, al
    isplitr
    · ipureintro
      exact ⟨hp.1, hp.2.1, hp.2.2.1, h2, Ty.layout_eq_ret_of_layout? T ty₂ (.Sized sz al) h2,
        hp.2.2.2.2.2⟩
    · iexact Hi
  · iintro ⟨%kind, %ba, %asz, %aal, %sz, %al, %hp, #Hi⟩
    have h1 : ty₁.layout? T = some (.Sized sz al) := hlay.trans hp.2.2.2.1
    iexists kind, ba, asz, aal, sz, al
    isplitr
    · ipureintro
      exact ⟨hp.1, hp.2.1, hp.2.2.1, h1, Ty.layout_eq_ret_of_layout? T ty₁ (.Sized sz al) h1,
        hp.2.2.2.2.2⟩
    · iexact Hi

private theorem tuple1_zero_decode_eq {T : Type} [Target T]
    (innerTy : Ty) (head : TupleHeadLayout) (sz : Size) (al : Align)
    (hhead : head.headSizeAndAlign = (sz, al))
    (hlay : innerTy.layout? T = some (.Sized sz al))
    (bs : List ByteVal) (hlen : bs.length = sz.bytesNat) :
    OptionT.run ((Ty.Tuple [(Size.ZERO, innerTy)] head none).decode T bs) =
      OptionT.run (do let v ← innerTy.decode T bs; pure (Value.Tuple [v])) := by
  have hlay_ret : innerTy.layout T = .ret (.Sized sz al) :=
    Ty.layout_eq_ret_of_layout? T innerTy (.Sized sz al) hlay
  have hsub : SpecList.subsliceWithLengthM bs (Size.ZERO : Offset).bytes sz.bytes =
      Specr.ITree.ret bs := by
    have hnn : (0 : Int) ≤ Size.ZERO.bytes := by decide
    have hle : Size.ZERO.bytes.toNat + sz.bytes.toNat ≤ bs.length := by
      simp [Size.ZERO, Size.bytes, Size.bytesNat, hlen]
    have h := subsliceWithLengthM_eq_ret bs Size.ZERO.bytes sz.bytes hnn (by simp [Size.bytes]) hle
    have htake : List.take sz.raw bs = bs :=
      List.take_of_length_le (by simp [Size.bytesNat] at hlen; omega)
    simpa [Size.ZERO, Size.bytes, htake] using h
  have hlen_b : (SpecList.len bs != sz.bytes) = false := by
    simp [SpecList.len, Size.bytes, Size.bytesNat, hlen]
  conv =>
    lhs; arg 1
    unfold Ty.decode
  rw [hhead]
  simp only [Option.isNone_none, assertM, hlen_b, Bool.false_eq_true, ↓reduceIte,
    Bind.bind, Pure.pure, OptionT.bind, OptionT.pure,
    liftM, MonadLiftT.monadLift, MonadLift.monadLift, OptionT.lift,
    Specr.ITree.bind, Specr.ITree.pure]
  conv =>
    lhs; arg 1
    unfold Ty.decodeTupleFields
  rw [hlay_ret]
  simp only [OptionT.mk, OptionT.run, LayoutStrategy.expectSize, Bind.bind, Pure.pure,
    OptionT.bind, OptionT.pure, liftM, MonadLiftT.monadLift, MonadLift.monadLift,
    OptionT.lift, Specr.ITree.bind, Specr.ITree.pure]
  rw [hsub]
  have hnil : Ty.decodeTupleFields T bs (Prov := BasicProvenance Unit) [] =
      OptionT.mk (Specr.ITree.ret (some [])) := by unfold Ty.decodeTupleFields; rfl
  rw [hnil]
  simp only [OptionT.mk, Specr.ITree.bind]
  rw [Specr.ITree.bind_assoc]
  congr 1
  funext x
  cases x <;> rfl

theorem tuple1_zero_decode_iff {T : Type} [Target T]
    (innerTy : Ty) (head : TupleHeadLayout) (sz : Size) (al : Align)
    (hhead : head.headSizeAndAlign = (sz, al))
    (hlay : innerTy.layout? T = some (.Sized sz al))
    (bs : List ByteVal) (hlen : bs.length = sz.bytesNat) (mv : MrValue) :
    OptionT.run ((Ty.Tuple [(Size.ZERO, innerTy)] head none).decode T bs) =
        Specr.ITree.ret (some (.Tuple [mv])) ↔
      OptionT.run (innerTy.decode T bs) = Specr.ITree.ret (some mv) := by
  rw [tuple1_zero_decode_eq innerTy head sz al hhead hlay bs hlen]
  cases h : OptionT.run (innerTy.decode T bs) with
  | ret r =>
    cases r with
    | none =>
      have hnone : OptionT.run (do let v ← innerTy.decode T bs; pure (Value.Tuple [v])) =
          Specr.ITree.ret none := by
        change Specr.ITree.bind (OptionT.run (innerTy.decode T bs)) _ = _
        rw [h]; rfl
      rw [hnone]; constructor <;> intro h0 <;> cases h0
    | some v =>
      have hsome : OptionT.run (do let v ← innerTy.decode T bs; pure (Value.Tuple [v])) =
          Specr.ITree.ret (some (Value.Tuple [v])) := by
        change Specr.ITree.bind (OptionT.run (innerTy.decode T bs)) _ = _
        rw [h]; rfl
      rw [hsome]
      constructor <;> intro heq <;> cases heq <;> rfl
  | vis q k =>
    have hvis : ∃ k', OptionT.run (do let v ← innerTy.decode T bs; pure (Value.Tuple [v])) =
        Specr.ITree.vis q k' := by
      change ∃ k', Specr.ITree.bind (OptionT.run (innerTy.decode T bs)) _ = Specr.ITree.vis q k'
      rw [h]; exact ⟨_, rfl⟩
    obtain ⟨k', hvis⟩ := hvis
    rw [hvis]; constructor <;> intro h0 <;> cases h0

theorem tuple1_zero_decode_exists_iff {T : Type} [Target T]
    (innerTy : Ty) (head : TupleHeadLayout) (sz : Size) (al : Align)
    (hhead : head.headSizeAndAlign = (sz, al))
    (hlay : innerTy.layout? T = some (.Sized sz al))
    (bs : List ByteVal) (hlen : bs.length = sz.bytesNat) (mv_tup : MrValue) :
    OptionT.run ((Ty.Tuple [(Size.ZERO, innerTy)] head none).decode T bs) =
        Specr.ITree.ret (some mv_tup) ↔
      ∃ mv : MrValue, mv_tup = .Tuple [mv] ∧
        OptionT.run (innerTy.decode T bs) = Specr.ITree.ret (some mv) := by
  constructor
  · intro hdec
    rw [tuple1_zero_decode_eq innerTy head sz al hhead hlay bs hlen] at hdec
    cases h : OptionT.run (innerTy.decode T bs) with
    | vis q k =>
      have hvis : ∃ k', OptionT.run (do let v ← innerTy.decode T bs; pure (Value.Tuple [v])) =
          Specr.ITree.vis q k' := by
        change ∃ k', Specr.ITree.bind (OptionT.run (innerTy.decode T bs)) _ = Specr.ITree.vis q k'
        rw [h]; exact ⟨_, rfl⟩
      obtain ⟨k', hvis⟩ := hvis
      rw [hvis] at hdec; cases hdec
    | ret r =>
      cases r with
      | none =>
        have hnone : OptionT.run (do let v ← innerTy.decode T bs; pure (Value.Tuple [v])) =
            Specr.ITree.ret none := by
          change Specr.ITree.bind (OptionT.run (innerTy.decode T bs)) _ = _
          rw [h]; rfl
        rw [hnone] at hdec; cases hdec
      | some mv =>
        have hsome : OptionT.run (do let v ← innerTy.decode T bs; pure (Value.Tuple [v])) =
            Specr.ITree.ret (some (Value.Tuple [mv])) := by
          change Specr.ITree.bind (OptionT.run (innerTy.decode T bs)) _ = _
          rw [h]; rfl
        rw [hsome] at hdec
        cases hdec; exact ⟨mv, rfl, rfl⟩
  · rintro ⟨mv, rfl, h⟩
    exact (tuple1_zero_decode_iff innerTy head sz al hhead hlay bs hlen mv).mpr h

theorem tuple1_zero_val_valid_iff {T : Type} [Target T] {GF : BundledGFunctors}
    [BasicMemGS T GF]
    (env : GlobalEnv (BasicMem T)) (mv : MrValue) (innerTy : Ty) (head : TupleHeadLayout) :
    val_valid T env (.Tuple [mv]) (.Tuple [(Size.ZERO, innerTy)] head none) ⊣⊢@{IProp GF}
      val_valid T env mv innerTy := by
  simp only [val_valid, tuple_fields_valid, SpecList.len]
  isplit
  · iintro ⟨_, Hv, _⟩; iexact Hv
  · iintro Hv
    isplitr; · ipureintro; rfl
    isplitl [Hv]; · iexact Hv
    itrivial

theorem iwp_checkValueDerefLang_tuple1 {T : Type} [Target T] {hlc : HasLC}
    {GF : BundledGFunctors}
    [InvGS_gen hlc GF] [BasicMemGS T GF] [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF]
    (SpawnOblig : ThreadId → Thread (BasicMem T) → IProp GF)
    (TermPost : TerminationInfo → IProp GF) (tid : ThreadId) {Ms : CoPset}
    (env : GlobalEnv (BasicMem T)) (mv : MrValue) (innerTy : Ty) (head : TupleHeadLayout)
    (D D' : IProp GF)
    (h : D ⊢ WPi (embedLangStep tid (env.checkValueDerefLang mv innerTy).run) @>
      langH T SpawnOblig _root_.MiniRust.Iris.NoErrPost; Ms {{ fun () => D' }}) :
    D ⊢ WPi (embedLangStep tid
      (env.checkValueDerefLang (.Tuple [mv]) (.Tuple [(Size.ZERO, innerTy)] head none)).run) @>
      langH T SpawnOblig TermPost; Ms {{ fun () => D' }} := by
  iapply iwp_checkValueDerefLang_tuple
  exact iwp_checkTupleFieldsDerefLang_cons SpawnOblig TermPost tid env mv [] Size.ZERO innerTy []
    D D' D' h (iwp_checkTupleFieldsDerefLang_nil SpawnOblig TermPost tid env D')

end SharedHelpers

/-! ## Section 2: `Cell<T>` Layer-3 `SemTyInterp` & `CellSemBridge` -/

section CellSemTyInterp

variable {T : Type} [Target T] {GF : BundledGFunctors} {hlc : HasLC}
  [InvGS_gen hlc GF] [BasicMemGS T GF] [LLBCBaseGS GF] {pc : ProgCtx T}

/-- Canonical `TupleHeadLayout` for a 1-field `#[repr(transparent)]` wrapper of `(sz, al)`. -/
@[reducible] def cellTupleHead (sz : Size) (al : Align) : TupleHeadLayout where
  «end» := sz
  align := al
  packed_align := none

/-- Canonical `UnsafeCell<T>` type wrapping `innerTy` at offset `0`. -/
@[reducible] def cellUcTy (innerTy : Ty) (sz : Size) (al : Align) : Ty :=
  .Tuple [(Size.ZERO, innerTy)] (cellTupleHead sz al) none

/-- Canonical `Cell<T>` type wrapping `UnsafeCell<T>` at offset `0`. -/
@[reducible] def cellTupleTy (innerTy : Ty) (sz : Size) (al : Align) : Ty :=
  .Tuple [(Size.ZERO, cellUcTy innerTy sz al)] (cellTupleHead sz al) none

/-- Canonical Layer-3 `ResolvedTy` for `core::cell::Cell<T>` over `rT : ResolvedTy`. -/
def cellResolvedTy (rT : ResolvedTy) (sz : Size) (al : Align) : ResolvedTy where
  ty := cellTupleTy rT.ty sz al
  pointee := {
    layout := .Sized sz al
    inhabited := rT.pointee.inhabited
    unsafe_cells := .Sized [(Size.ZERO, sz)]
    freeze := false
    unpin := rT.pointee.unpin
  }

private theorem tuple1_zero_wf_of_inner {prog : Program} {innerTy : Ty} {sz : Size} {al : Align}
    (hwf : innerTy.Wf T prog) (hlay : innerTy.layout? T = some (.Sized sz al))
    (hsz : Target.validSize T sz = true) :
    (Ty.Tuple [(Size.ZERO, innerTy)] (cellTupleHead sz al) none).Wf T prog := by
  have hmod : (sz.bytes % al.bytes == 0) = true := ty_wf_checkAligned_mod hwf hlay
  have hhead : (cellTupleHead sz al).headSizeAndAlign = (sz, al) := by
    simp only [TupleHeadLayout.headSizeAndAlign]
    exact congrArg (·, al) (size_alignTo_self_of_mod hmod)
  have hinner_chk : innerTy.checkWf T prog = .ok () := by
    rw [Ty.Wf] at hwf
    cases hx : innerTy.checkWf T prog with
    | ok u => cases u; rfl
    | error _ => simp [hx, Except.isOk, Except.toBool] at hwf
  have hlay_tup : (Ty.Tuple [(Size.ZERO, innerTy)] (cellTupleHead sz al) none).layout? T =
      some (.Sized sz al) := by
    simp [Ty.layout?, hhead]
  have hle0 : decide (Size.ZERO ≥ Size.ZERO) = true := by decide
  have hle_sz : decide (sz ≥ Size.ZERO + sz) = true := by
    cases sz with | mk r => change decide (r ≥ 0 + r) = true; simp
  have hhead_wf : (cellTupleHead sz al).checkWf T = .ok () := by
    simp [TupleHeadLayout.checkWf, ensureWfPure, hsz]
  have hfor : (forIn ([(Size.ZERO, innerTy, Ty.checkWf T prog innerTy)] : List (Offset × Ty × WfM Unit)) Size.ZERO
      (fun (p : Offset × Ty × WfM Unit) (last_end : Size) => match p with
      | (offset, ty, wfAction) => do
        wfAction
        ensureWfPure (offset ≥ last_end) "Type::Tuple: overlapping fields"
        let some lay := ty.layout? T | throwWf "Type::Tuple: invalid field layout"
        let LayoutStrategy.Sized sz _ := lay | throwWf "Type::Tuple: unsized field type in head"
        Pure.pure (ForInStep.yield (offset + sz))) : WfM Size) =
      .ok (Size.ZERO + sz) := by
    simp only [List.forIn_cons, List.forIn_nil, hinner_chk, hlay, hle0, ensureWfPure,
      bind, Except.bind, Pure.pure, Except.pure]
    rfl
  have hchk : (Ty.Tuple [(Size.ZERO, innerTy)] (cellTupleHead sz al) none).checkWf T prog = .ok () := by
    unfold Ty.checkWf
    change (do
      let last_end ← forIn ([(Size.ZERO, innerTy, Ty.checkWf T prog innerTy)] : List (Offset × Ty × WfM Unit)) Size.ZERO
        (fun (p : Offset × Ty × WfM Unit) (last_end : Size) => match p with
        | (offset, ty, wfAction) => do
          wfAction
          ensureWfPure (offset ≥ last_end) "Type::Tuple: overlapping fields"
          let some lay := ty.layout? T | throwWf "Type::Tuple: invalid field layout"
          let LayoutStrategy.Sized sz _ := lay | throwWf "Type::Tuple: unsized field type in head"
          Pure.pure (ForInStep.yield (offset + sz)))
      Ty.checkUnsizedFieldWf T prog none
      TupleHeadLayout.checkWf T (cellTupleHead sz al)
      ensureWfPure (decide ((cellTupleHead sz al).«end» ≥ last_end))
        "Type::Tuple: size of fields is bigger than the end of the sized head"
      if (cellTupleHead sz al).packed_align.isSome then
        ensureWfPure (none : Option Ty).isSome "Type::Tuple: meaningless packed align for sized tuple"
      let some layout := (Ty.Tuple [(Size.ZERO, innerTy)] (cellTupleHead sz al) none).layout? T
        | throwWf "Type: invalid layout"
      layout.checkWf T prog
      layout.checkAligned
      ensureWfPure (layout.metaKind == (Ty.Tuple [(Size.ZERO, innerTy)] (cellTupleHead sz al) none).metaKind)
        "Type::meta_kind() must match the Type::layout()'s kind") = .ok ()
    rw [hfor]
    simp only [Ty.checkUnsizedFieldWf, hhead_wf, ensureWfPure, hle_sz, hlay_tup,
      Ty.metaKind, LayoutStrategy.checkWf, LayoutStrategy.checkAligned, LayoutStrategy.metaKind,
      hsz, hmod, beq_self_eq_true, bind, Except.bind]
    rfl
  rw [Ty.Wf, hchk]
  rfl

theorem cellResolvedTy_wf (pc : ProgCtx T) (rT : ResolvedTy) (sz : Size) (al : Align)
    (hTWf : LLBC.Poly.ResolvedTyWf T pc.env.prog rT)
    (hpl : rT.pointee.layout = .Sized sz al) :
    LLBC.Poly.ResolvedTyWf T pc.env.prog (cellResolvedTy rT sz al) := by
  have hlay_T : rT.ty.layout? T = some (.Sized sz al) := hpl ▸ hTWf.layout_eq
  have hmod : (sz.bytes % al.bytes == 0) = true := ty_wf_checkAligned_mod hTWf.ty_wf hlay_T
  have hhead : (cellTupleHead sz al).headSizeAndAlign = (sz, al) := by
    simp only [TupleHeadLayout.headSizeAndAlign]
    exact congrArg (·, al) (size_alignTo_self_of_mod hmod)
  have hsz : Target.validSize T sz = true := by
    have hp := hTWf.pointee_wf
    unfold PointeeInfo.checkWf LayoutStrategy.checkWf ensureWfPure at hp
    rw [hpl] at hp
    cases hv : Target.validSize T sz <;> simp [hv, bind, Except.bind] at hp
    rfl
  have hwf_uc := tuple1_zero_wf_of_inner hTWf.ty_wf hlay_T hsz
  have hlay_uc : (cellUcTy rT.ty sz al).layout? T = some (.Sized sz al) := by
    simp [Ty.layout?, hhead]
  have hwf_cell := tuple1_zero_wf_of_inner hwf_uc hlay_uc hsz
  have hlay_cell : (cellTupleTy rT.ty sz al).layout? T = some (.Sized sz al) := by
    simp [Ty.layout?, hhead]
  refine ⟨hwf_cell, hlay_cell, ?_, trivial⟩
  unfold PointeeInfo.checkWf UnsafeCellStrategy.checkWf LayoutStrategy.checkWf ensureWfPure
  simp only [cellResolvedTy, hsz, bind, Except.bind]
  have hcells : UnsafeCellStrategy.checkCells [(Size.ZERO, sz)] sz = .ok () := by
    unfold UnsafeCellStrategy.checkCells ensureWfPure
    have h0 : decide (Size.ZERO ≥ Size.ZERO) = true := by decide
    have h1 : decide (Size.ZERO + sz ≤ sz) = true := by
      cases sz with | mk r => change decide (0 + r ≤ r) = true; simp
    simp only [List.forIn_cons, List.forIn_nil, h0, Bool.not_true, Bool.false_eq_true, ↓reduceIte,
      bind, Except.bind, Pure.pure, Except.pure]
    simp only [h1, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
  rw [hcells]
  rfl

/-- Layer-3 `ownPlace` for `Cell<T>` (`v = .tuple [.unsafeCell cid bs]`). -/
def cellOwnPlace (pc : ProgCtx T) (cellTy : Ty) (sz : Size)
    (_γt : LLBCThreadId) (p : MrPlace) : LLBCVal → IProp GF
  | .bot => live_place_pts_uninit T pc.env p (.own 1) cellTy
  | .loanMut ℓ | .loanShr ℓ _ => iprop(ℓ ↦addr p)
  | .tuple [.unsafeCell cid bs] =>
    iprop(⌜bs.length = sz.bytesNat⌝ ∗
      live_place_pts_raw T pc.env p (.own 1) bs cellTy ∗
      pcellAuth cid (some bs) ∗
      (∃ q_idle, pcellPark cid 1 q_idle))
  | _ => iprop(⌜False⌝)

/-- Layer-3 `ownNoAddr` for `Cell<T>` (`v = .tuple [.unsafeCell cid bs]`). -/
def cellOwnNoAddr (sz : Size) (_γt : LLBCThreadId) (v : LLBCVal) : IProp GF :=
  match v with
  | .tuple [.unsafeCell cid bs] =>
    iprop(⌜bs.length = sz.bytesNat⌝ ∗ pcellAuth cid (some bs) ∗ (∃ q_idle, pcellPark cid 1 q_idle))
  | _ => iprop(⌜False⌝)

/-- Layer-3 `shrPlace` for `Cell<T>` (`u = .tuple [.unsafeCellShr cid γ_sh]`). -/
def cellShrPlace (_pc : ProgCtx T) (cellTy : Ty) (sz : Size)
    (_γt : LLBCThreadId) (q : Qp) (p : MrPlace) : LLBCVal → IProp GF
  | .tuple [.unsafeCellShr cid γ_sh] =>
    iprop(∃ id off kind ba asz aal,
      ⌜sz.bytesNat > 0 → asz.bytesNat > 0⌝ ∗
      place_meta T p cellTy id off ∗
      alloc_info (T := T) id kind ba asz aal ∗
      (if h : asz.bytesNat > 0 then
        alloc_alive_nat T id kind asz (.own q) (qp_nat_inv asz.bytesNat h) sz.bytesNat
       else emp) ∗
      pcellInv (hlc := hlc) T id off sz.bytesNat cid γ_sh ∗
      CancelableInvariant.own γ_sh q)
  | _ => iprop(⌜False⌝)

/-- Layer-3 `concretizes` for `Cell<T>`. -/
def cellConcretizes (pc : ProgCtx T) (rT_ty : Ty) (sz : Size)
    (v : LLBCVal) (mv : MrValue) : IProp GF :=
  iprop(∃ (cid : LLBC.CellId) (bs : List ByteVal) (mv_in : MrValue),
    ⌜v = .tuple [.unsafeCell cid bs] ∧ mv = .Tuple [.Tuple [mv_in]] ∧
      bs.length = sz.bytesNat ∧
      OptionT.run (rT_ty.decode T bs) = Specr.ITree.ret (some mv_in)⌝ ∗
    val_valid T pc.env mv_in rT_ty)

private theorem cellShrPlace_fractional (pc : ProgCtx T) (cellTy : Ty) (sz : Size)
    (γt : LLBCThreadId) (p : MrPlace) (u : LLBCVal) :
    Fractional (PROP := IProp GF) (fun q => cellShrPlace (hlc := hlc) pc cellTy sz γt q p u) := by
  cases u with
  | tuple fs =>
    cases fs with
    | nil => dsimp only [cellShrPlace]; exact fractional_false
    | cons f rest =>
      cases rest with
      | cons _ _ => simp only [cellShrPlace]; exact fractional_false
      | nil =>
        cases f with
        | unsafeCellShr cid γ_sh =>
          constructor; intro q₁ q₂; dsimp only [cellShrPlace]; isplit
          · iintro ⟨%id, %off, %kind, %ba, %asz, %aal, %hpos, #Hpm, #Hi, Hal, #Hinv, Hown⟩
            have hal_sp :
                (if h : asz.bytesNat > 0 then
                  alloc_alive_nat T id kind asz (.own (q₁ + q₂)) (qp_nat_inv asz.bytesNat h) sz.bytesNat
                 else emp) ⊢@{IProp GF}
                (if h : asz.bytesNat > 0 then
                  alloc_alive_nat T id kind asz (.own q₁) (qp_nat_inv asz.bytesNat h) sz.bytesNat
                 else emp) ∗
                (if h : asz.bytesNat > 0 then
                  alloc_alive_nat T id kind asz (.own q₂) (qp_nat_inv asz.bytesNat h) sz.bytesNat
                 else emp) := by
              split
              · next h =>
                by_cases hsz0 : sz.bytesNat = 0
                · simp only [hsz0, (alloc_alive_nat_zero id kind asz _ _).to_eq]
                  iintro _; isplitl [] <;> itrivial
                · have hsz_pos : sz.bytesNat > 0 := Nat.pos_of_ne_zero hsz0
                  rw [(alloc_alive_nat_pos id kind asz (.own (q₁ + q₂)) _ sz.bytesNat hsz_pos).to_eq,
                    (alloc_alive_nat_pos id kind asz (.own q₁) _ sz.bytesNat hsz_pos).to_eq,
                    (alloc_alive_nat_pos id kind asz (.own q₂) _ sz.bytesNat hsz_pos).to_eq,
                    scaleDFrac_own_add]
                  exact (alloc_alive_op_iff id kind asz _ _).mp
              · iintro _; isplitl [] <;> itrivial
            ihave ⟨Hal1, Hal2⟩ := hal_sp $$ Hal
            icases (CancelableInvariant.instFractionalOwn γ_sh).fractional q₁ q₂ |>.mp $$ Hown with ⟨Ho1, Ho2⟩
            isplitl [Hal1 Ho1]
            · iexists id, off, kind, ba, asz, aal
              isplitr; · ipureintro; exact hpos
              iframe Hpm Hi Hal1 Hinv Ho1
            · iexists id, off, kind, ba, asz, aal
              isplitr; · ipureintro; exact hpos
              iframe Hpm Hi Hal2 Hinv Ho2
          · iintro ⟨⟨%id₁, %off₁, %k₁, %ba₁, %asz₁, %aal₁, %hp₁, #Hpm₁, #Hi₁, Hal₁, #Hinv₁, Ho₁⟩,
                    ⟨%id₂, %off₂, %k₂, %ba₂, %asz₂, %aal₂, _, #Hpm₂, #Hi₂, Hal₂, _, Ho₂⟩⟩
            iunfold place_meta at Hpm₁ Hpm₂
            icases Hpm₁ with ⟨%k1', %ba1', %asz1', %aal1', %sz1', %al1', %hmeta1, #Hi1'⟩
            icases Hpm₂ with ⟨%k2', %ba2', %asz2', %aal2', %sz2', %al2', %hmeta2, #Hi2'⟩
            have hid : id₁ = id₂ := by
              have h1 := hmeta1.2.1; have h2 := hmeta2.2.1
              rw [h1] at h2; cases h2; rfl
            subst hid
            ihave %heq1 := alloc_info_agree (T := T) id₁ k₁ k1' ba₁ ba1' asz₁ asz1' aal₁ aal1' $$ Hi₁ Hi1'
            obtain ⟨rfl, rfl, rfl, rfl⟩ := heq1
            ihave %heq2 := alloc_info_agree (T := T) id₁ k₁ k₂ ba₁ ba₂ asz₁ asz₂ aal₁ aal₂ $$ Hi₁ Hi₂
            obtain ⟨rfl, rfl, rfl, rfl⟩ := heq2
            ihave %heq3 := alloc_info_agree (T := T) id₁ k₁ k2' ba₁ ba2' asz₁ asz2' aal₁ aal2' $$ Hi₁ Hi2'
            obtain ⟨rfl, rfl, rfl, rfl⟩ := heq3
            have hoff : off₁ = off₂ := by
              cases off₁ with | mk r1 => cases off₂ with | mk r2 =>
              have hb1 : (r1 : Int) = p.ptr.thin_pointer.addr - ba₁ := by
                simpa [Size.bytes] using hmeta1.2.2.1
              have hb2 : (r2 : Int) = p.ptr.thin_pointer.addr - ba₁ := by
                simpa [Size.bytes] using hmeta2.2.2.1
              congr 1; omega
            subst hoff
            iexists id₁, off₁, k₁, ba₁, asz₁, aal₁
            isplitr; · ipureintro; exact hp₁
            isplitr
            · unfold place_meta
              iexists k₁, ba₁, asz₁, aal₁, sz1', al1'
              isplitr; · ipureintro; exact hmeta1
              iexact Hi₁
            isplitr; · iexact Hi₁
            isplitl [Hal₁ Hal₂]
            · split
              · next h =>
                by_cases hsz0 : sz.bytesNat = 0
                · simp only [hsz0, (alloc_alive_nat_zero id₁ k₁ asz₁ _ _).to_eq]; itrivial
                · have hsz_pos : sz.bytesNat > 0 := Nat.pos_of_ne_zero hsz0
                  rw [(alloc_alive_nat_pos id₁ k₁ asz₁ (.own (q₁ + q₂)) _ sz.bytesNat hsz_pos).to_eq,
                    (alloc_alive_nat_pos id₁ k₁ asz₁ (.own q₁) _ sz.bytesNat hsz_pos).to_eq,
                    (alloc_alive_nat_pos id₁ k₁ asz₁ (.own q₂) _ sz.bytesNat hsz_pos).to_eq,
                    scaleDFrac_own_add]
                  iapply (alloc_alive_op_iff id₁ k₁ asz₁ _ _).mpr
                  iframe Hal₁ Hal₂
              · itrivial
            isplitr; · iexact Hinv₁
            iapply (CancelableInvariant.instFractionalOwn γ_sh).fractional q₁ q₂ |>.mpr
            iframe Ho₁ Ho₂
        | _ => dsimp only [cellShrPlace]; exact fractional_false
  | _ => dsimp only [cellShrPlace]; exact fractional_false

private theorem cellSem_share_helper (pc : ProgCtx T) (cellTy : Ty) (sz : Size) (al : Align)
    (hlay : cellTy.layout? T = some (.Sized sz al))
    (γt : LLBCThreadId) (p : MrPlace) (cid : LLBC.CellId) (bs : List ByteVal)
    (E F : CoPset) :
    iprop(⌜bs.length = sz.bytesNat⌝ ∗
      live_place_pts_raw T pc.env p (.own 1) bs cellTy ∗
      pcellAuth cid (some bs) ∗
      (∃ q_idle, pcellPark cid 1 q_idle)) ∗ NaPool γt F ⊢@{IProp GF}
      |={E}=> ∃ u : LLBCVal, ⌜ShareRel (.tuple [.unsafeCell cid bs]) u⌝ ∗
        cellShrPlace (hlc := hlc) pc cellTy sz γt 1 p u ∗ NaPool γt F := by
  iintro ⟨⟨%hlen, Hraw, Hauth, Hpark⟩, Hpool⟩
  unfold live_place_pts_raw
  icases Hraw with ⟨%id, %kind, %ba, %asz, %aal, %off, %sz', %al', %hp, #Hinfo, Hsl⟩
  have hsz_eq : sz' = sz := by have h1 := hp.2.2.2.1; rw [hlay] at h1; cases h1; rfl
  have hal_eq : al' = al := by have h1 := hp.2.2.2.1; rw [hlay] at h1; cases h1; rfl
  subst sz'; subst al'
  have hmeta : ⊢@{IProp GF} alloc_info (T := T) id kind ba asz aal -∗ place_meta T p cellTy id off := by
    iintro #Hi
    unfold place_meta
    iexists kind, ba, asz, aal, sz, al
    isplitr; · ipureintro; exact ⟨hp.1, hp.2.1, hp.2.2.1, hp.2.2.2.1, hp.2.2.2.2.1, hp.2.2.2.2.2.1⟩
    iexact Hi
  ihave #Hpm := hmeta $$ Hinfo
  by_cases hpos : sz.bytesNat > 0
  · have hbs_pos : bs.length > 0 := by omega
    icases (live_slice_pts_to_raw_and_alive id off (.own 1) bs hbs_pos).mp $$ Hsl with
      ⟨%k', %ba', %asz', %aal', %hasz', #Hi', Hslice, Hal⟩
    ihave %heq := alloc_info_agree (T := T) id kind k' ba ba' asz asz' aal aal' $$ Hinfo Hi'
    obtain ⟨rfl, rfl, rfl, rfl⟩ := heq
    imod pcell_share (T := T) (E := E) (id := id) (off := off) (len := sz.bytesNat)
        (cid := cid) (bs := bs) $$ Hslice [ ] Hauth Hpark with ⟨%γ_sh, #Hinv, Hown⟩
    · ipureintro; exact hlen
    imodintro
    iexists (.tuple [.unsafeCellShr cid γ_sh])
    isplitr; · ipureintro; exact .tuple (.cons (.unsafeCell cid bs γ_sh) .nil)
    dsimp only [cellShrPlace]
    isplitr [Hpool]
    · iexists id, off, kind, ba, asz, aal
      isplitr; · ipureintro; exact fun _ => hasz'
      isplitr; · iexact Hpm
      isplitr; · iexact Hinfo
      isplitl [Hal]
      · rw [dite_eq_left_of_eq_true (eq_true hasz')]
        rw [(alloc_alive_nat_pos id kind asz (.own 1) (qp_nat_inv asz.bytesNat hasz') sz.bytesNat hpos).to_eq]
        have hq : qpMulNat bs.length hbs_pos (qp_nat_inv_default asz.bytesNat) =
            qpMulNat sz.bytesNat hpos (qp_nat_inv asz.bytesNat hasz') := by
          rw [qp_nat_inv_default_pos asz.bytesNat hasz']; ext; simp [qpMulNat_val, hlen]
        rw [hq]; iexact Hal
      · iframe Hinv Hown
    · iexact Hpool
  · have hz : sz.bytesNat = 0 := by omega
    have hbs_nil : bs = [] := List.length_eq_zero_iff.mp (hlen.trans hz)
    subst hbs_nil
    have hslice_emp : ⊢@{IProp GF} alloc_slice_pts (T := T) id off (.own 1) [] := by
      unfold alloc_slice_pts; itrivial
    ihave Hslice := hslice_emp
    imod pcell_share (T := T) (E := E) (id := id) (off := off) (len := sz.bytesNat)
        (cid := cid) (bs := []) $$ Hslice [ ] Hauth Hpark with ⟨%γ_sh, #Hinv, Hown⟩
    · ipureintro; exact hlen
    imodintro
    iexists (.tuple [.unsafeCellShr cid γ_sh])
    isplitr; · ipureintro; exact .tuple (.cons (.unsafeCell cid [] γ_sh) .nil)
    dsimp only [cellShrPlace]
    isplitr [Hpool]
    · iexists id, off, kind, ba, asz, aal
      isplitr; · ipureintro; exact fun h => absurd h hpos
      isplitr; · iexact Hpm
      isplitr; · iexact Hinfo
      isplitr
      · split
        · next h =>
          rw [hz, (alloc_alive_nat_zero (T := T) id kind asz (.own 1) (qp_nat_inv asz.bytesNat h)).to_eq]
          itrivial
        · itrivial
      · iframe Hinv Hown
    · iexact Hpool

private theorem cellSem_unshare_helper (pc : ProgCtx T) (cellTy : Ty) (sz : Size) (al : Align)
    (hlay : cellTy.layout? T = some (.Sized sz al))
    (γt : LLBCThreadId) (p : MrPlace) (cid : LLBC.CellId) (γ_sh : GName)
    (E F : CoPset) (hsub : ↑(pcellN .@ cid) ⊆ E) :
    cellShrPlace (hlc := hlc) pc cellTy sz γt 1 p (.tuple [.unsafeCellShr cid γ_sh]) ∗ NaPool γt F ⊢@{IProp GF}
      |={E}=> ∃ v : LLBCVal, ⌜ShareRel v (.tuple [.unsafeCellShr cid γ_sh])⌝ ∗
        cellOwnPlace pc cellTy sz γt p v ∗ NaPool γt F := by
  dsimp only [cellShrPlace]
  iintro ⟨⟨%id, %off, %kind, %ba, %asz, %aal, %hpos_imp, Hpm, #Hinfo, Hal, #Hinv, Hown⟩, Hpool⟩
  unfold place_meta
  icases Hpm with ⟨%k', %ba', %asz', %aal', %sz', %al', %hp, #Hi'⟩
  ihave %heq := alloc_info_agree (T := T) id kind k' ba ba' asz asz' aal aal' $$ Hinfo Hi'
  obtain ⟨rfl, rfl, rfl, rfl⟩ := heq
  have hsz_eq : sz' = sz := by have h1 := hp.2.2.2.1; rw [hlay] at h1; cases h1; rfl
  have hal_eq : al' = al := by have h1 := hp.2.2.2.1; rw [hlay] at h1; cases h1; rfl
  subst sz'; subst al'
  imod pcell_unshare_at (T := T) (E := E) (id := id) (off := off) (len := sz.bytesNat)
      (cid := cid) (γ_sh := γ_sh) hsub $$ Hinv Hown with ⟨%bs, %hlen, Hslice, Hauth, Hpark⟩
  imodintro
  iexists (.tuple [.unsafeCell cid bs])
  isplitr; · ipureintro; exact .tuple (.cons (.unsafeCell cid bs γ_sh) .nil)
  dsimp only [cellOwnPlace]
  isplitr [Hpool]
  · isplitr; · ipureintro; exact hlen
    isplitr [Hauth Hpark]
    · by_cases hpos : sz.bytesNat > 0
      · have hasz : asz.bytesNat > 0 := hpos_imp hpos
        have hbs_pos : bs.length > 0 := by omega
        irevert Hal
        rw [dite_eq_left_of_eq_true (eq_true hasz)]
        rw [(alloc_alive_nat_pos id kind asz (.own 1) (qp_nat_inv asz.bytesNat hasz) sz.bytesNat hpos).to_eq]
        iintro Hal
        have hq : qpMulNat sz.bytesNat hpos (qp_nat_inv asz.bytesNat hasz) =
            qpMulNat bs.length hbs_pos (qp_nat_inv_default asz.bytesNat) := by
          rw [qp_nat_inv_default_pos asz.bytesNat hasz]; ext; simp [qpMulNat_val, hlen]
        unfold live_place_pts_raw
        iexists id, kind, ba, asz, aal, off, sz, al
        isplitr; · ipureintro; exact ⟨hp.1, hp.2.1, hp.2.2.1, hp.2.2.2.1, hp.2.2.2.2.1, hp.2.2.2.2.2, hlen⟩
        isplitr; · iexact Hinfo
        iapply (live_slice_pts_to_raw_and_alive id off (.own 1) bs hbs_pos).mpr
        iexists kind, ba, asz, aal
        isplitr; · ipureintro; exact hasz
        isplitr; · iexact Hinfo
        isplitl [Hslice]; · iexact Hslice
        rw [← hq]; iexact Hal
      · have hz : sz.bytesNat = 0 := by omega
        have hbs_nil : bs = [] := List.length_eq_zero_iff.mp (hlen.trans hz)
        subst hbs_nil
        unfold live_place_pts_raw
        iexists id, kind, ba, asz, aal, off, sz, al
        isplitr; · ipureintro; exact ⟨hp.1, hp.2.1, hp.2.2.1, hp.2.2.2.1, hp.2.2.2.2.1, hp.2.2.2.2.2, hlen⟩
        isplitr; · iexact Hinfo
        iapply (live_slice_pts_nil id off (.own 1)).mpr
        itrivial
    · iframe Hauth Hpark
  · iexact Hpool

/-- Direct Layer-3 `SemTyInterp` for `core::cell::Cell<T>` over any sized `I_T : SemTyInterp T GF pc`. -/
def cellSemTyInterp (pc : ProgCtx T) (I_T : SemTyInterp T GF pc) (sz : Size) (al : Align)
    (hpl : I_T.resolvedTy.pointee.layout = .Sized sz al) : SemTyInterp T GF pc where
  resolvedTy := cellResolvedTy I_T.resolvedTy sz al
  tyWf := cellResolvedTy_wf pc I_T.resolvedTy sz al I_T.tyWf hpl
  isCycleStub_false := rfl
  concretizes := cellConcretizes pc I_T.resolvedTy.ty sz
  ownNoAddr := cellOwnNoAddr sz
  ownPlace := cellOwnPlace pc (cellResolvedTy I_T.resolvedTy sz al).ty sz
  shrPlace := cellShrPlace (hlc := hlc) pc (cellResolvedTy I_T.resolvedTy sz al).ty sz
  unshareMask := fun u => match u with | .tuple [.unsafeCellShr cid _] => ↑(pcellN .@ cid) | _ => ∅
  unshareMask_sub := fun u => by
    cases u with
    | tuple fs =>
      cases fs with
      | nil => exact LawfulSet.empty_subset
      | cons f rest =>
        cases rest with
        | cons _ _ => simp only; exact LawfulSet.empty_subset
        | nil =>
          cases f with
          | unsafeCellShr cid _ => exact pcellN_cid_sub_syncN cid
          | _ => exact LawfulSet.empty_subset
    | _ => exact LawfulSet.empty_subset
  shareSteps := fun _ => 0
  unshareSteps := fun _ => 0
  concretizes_persistent := fun _ _ => by unfold cellConcretizes; infer_instance
  concretizes_valid := fun v mv => by
    unfold cellConcretizes
    iintro ⟨%cid, %bs, %mv_in, %hp, Hv⟩
    obtain ⟨_, rfl, _, _⟩ := hp
    dsimp only [cellResolvedTy, cellTupleTy, cellUcTy]
    iapply (tuple1_zero_val_valid_iff pc.env (.Tuple [mv_in]) (cellUcTy I_T.resolvedTy.ty sz al) (cellTupleHead sz al)).mpr
    iapply (tuple1_zero_val_valid_iff pc.env mv_in I_T.resolvedTy.ty (cellTupleHead sz al)).mpr
    iexact Hv
  ownPlace_bot := fun _ _ _ => BIBase.BiEntails.rfl
  ownPlace_loanMut := fun _ _ _ => BIBase.BiEntails.rfl
  ownPlace_loanShr := fun _ _ _ _ => BIBase.BiEntails.rfl
  ownPlace_iff_ownVal := fun _ p v _ hno hbot huc _ => by
    cases v with
    | bot => simp at hbot
    | loanMut _ | loanShr _ _ => simp at hno
    | tuple fs =>
      cases fs with
      | nil =>
        simp only [cellOwnPlace, cellConcretizes, cellOwnNoAddr]
        isplit
        · iintro %hf; cases hf
        · iintro ⟨%mv, _, ⟨%cid, %bs, %mv_in, ⟨%hf, _⟩, _⟩, _⟩; cases hf
      | cons f rest =>
        cases rest with
        | cons _ _ =>
          simp only [cellOwnPlace, cellConcretizes, cellOwnNoAddr]
          isplit
          · iintro %hf; cases hf
          · iintro ⟨%mv, _, ⟨%cid, %bs, %mv_in, ⟨%hf, _⟩, _⟩, _⟩; cases hf
        | nil =>
          cases f with
          | unsafeCell cid bs => simp [LLBCVal.hasNoOuterUnsafeCell] at huc
          | _ =>
            simp only [cellOwnPlace, cellConcretizes, cellOwnNoAddr]
            isplit
            · iintro %hf; cases hf
            · iintro ⟨%mv, _, ⟨%cid, %bs, %mv_in, ⟨%hf, _⟩, _⟩, _⟩; cases hf
    | _ =>
      simp only [cellOwnPlace, cellConcretizes, cellOwnNoAddr]
      isplit
      · iintro %hf; cases hf
      · iintro ⟨%mv, _, ⟨%cid, %bs, %mv_in, ⟨%hf, _⟩, _⟩, _⟩; cases hf
  shrPlace_fractional := fun γt p u =>
    cellShrPlace_fractional pc (cellResolvedTy I_T.resolvedTy sz al).ty sz γt p u
  share_keyed := fun γt p v E F hno hbot => by
    have hlay_cell : (cellResolvedTy I_T.resolvedTy sz al).ty.layout? T = some (.Sized sz al) := by
      have hwf := (cellResolvedTy_wf pc I_T.resolvedTy sz al I_T.tyWf hpl).layout_eq
      simpa [cellResolvedTy] using hwf
    cases v with
    | bot => simp at hbot
    | loanMut _ | loanShr _ _ => simp at hno
    | tuple fs =>
      cases fs with
      | nil => dsimp only [cellOwnPlace, step_fupdN]; iintro ⟨%hf, _⟩; cases hf
      | cons f rest =>
        cases rest with
        | cons _ _ => simp only [cellOwnPlace, step_fupdN]; iintro ⟨%hf, _⟩; cases hf
        | nil =>
          cases f with
          | unsafeCell cid bs =>
            dsimp only [cellOwnPlace, step_fupdN]
            exact cellSem_share_helper pc (cellResolvedTy I_T.resolvedTy sz al).ty sz al
              hlay_cell γt p cid bs E F
          | _ => dsimp only [cellOwnPlace, step_fupdN]; iintro ⟨%hf, _⟩; cases hf
    | _ => dsimp only [cellOwnPlace, step_fupdN]; iintro ⟨%hf, _⟩; cases hf
  unshare_keyed := fun γt p u E F hmask => by
    have hlay_cell : (cellResolvedTy I_T.resolvedTy sz al).ty.layout? T = some (.Sized sz al) := by
      have hwf := (cellResolvedTy_wf pc I_T.resolvedTy sz al I_T.tyWf hpl).layout_eq
      simpa [cellResolvedTy] using hwf
    cases u with
    | tuple fs =>
      cases fs with
      | nil => dsimp only [cellShrPlace, step_fupdN]; iintro ⟨%hf, _⟩; cases hf
      | cons f rest =>
        cases rest with
        | cons _ _ => simp only [cellShrPlace, step_fupdN]; iintro ⟨%hf, _⟩; cases hf
        | nil =>
          cases f with
          | unsafeCellShr cid γ_sh =>
            dsimp only [cellShrPlace, step_fupdN] at hmask ⊢
            exact cellSem_unshare_helper pc (cellResolvedTy I_T.resolvedTy sz al).ty sz al
              hlay_cell γt p cid γ_sh E F hmask
          | _ => dsimp only [cellShrPlace, step_fupdN]; iintro ⟨%hf, _⟩; cases hf
    | _ => dsimp only [cellShrPlace, step_fupdN]; iintro ⟨%hf, _⟩; cases hf

theorem cellSemTyInterp_send (pc : ProgCtx T) (I_T : SemTyInterp T GF pc) (sz : Size) (al : Align)
    (hpl : I_T.resolvedTy.pointee.layout = .Sized sz al) :
    IsSemSend (cellSemTyInterp (GF := GF) pc I_T sz al hpl) := by
  constructor
  · intro _ _ _ _; unfold cellSemTyInterp cellOwnPlace; iintro H; iexact H
  · intro _ _ _; unfold cellSemTyInterp cellOwnNoAddr; iintro H; iexact H

/-- Bridge packaging any Layer-3 `cellSem : SemTyInterp T GF pc` (either standalone
    `cellSemTyInterp` or `evalPolyTySem` for Charon `core::cell::Cell<T>`) over `I_T`. -/
structure CellSemBridge (pc : ProgCtx T) (I_T cellSem : SemTyInterp T GF pc) where
  sz : Size
  al : Align
  ucTy : Ty
  ucHead : TupleHeadLayout
  cellHead : TupleHeadLayout
  hInnerLay : I_T.resolvedTy.pointee.layout = .Sized sz al
  hUcTy : ucTy = .Tuple [(Size.ZERO, I_T.resolvedTy.ty)] ucHead none
  hCellTy : cellSem.resolvedTy.ty = .Tuple [(Size.ZERO, ucTy)] cellHead none
  hUcHead : ucHead.headSizeAndAlign = (sz, al)
  hCellHead : cellHead.headSizeAndAlign = (sz, al)
  hCellLay : cellSem.resolvedTy.ty.layout? T = some (.Sized sz al)
  zeroShareSteps : ∀ v, cellSem.shareSteps v = 0 ∧ cellSem.unshareSteps v = 0
  ownPlace_iff : ∀ γt p v,
    cellSem.ownPlace γt p v ⊣⊢@{IProp GF} cellOwnPlace pc cellSem.resolvedTy.ty sz γt p v
  ownNoAddr_iff : ∀ γt v,
    cellSem.ownNoAddr γt v ⊣⊢@{IProp GF} cellOwnNoAddr sz γt v
  shrPlace_iff : ∀ γt q p u,
    cellSem.shrPlace γt q p u ⊣⊢@{IProp GF}
      cellShrPlace (hlc := hlc) pc cellSem.resolvedTy.ty sz γt q p u
  unshareMask_cell_sub : ∀ cid γ_sh,
    cellSem.unshareMask (.tuple [.unsafeCellShr cid γ_sh]) ⊆ ↑(pcellN .@ cid)

theorem CellSemBridge.send {I_T cellSem : SemTyInterp T GF pc}
    (br : CellSemBridge pc I_T cellSem) : IsSemSend cellSem := by
  constructor
  · intro γt₁ γt₂ p v
    exact (br.ownPlace_iff γt₁ p v).1.trans (br.ownPlace_iff γt₂ p v).2
  · intro γt₁ γt₂ v
    exact (br.ownNoAddr_iff γt₁ v).1.trans (br.ownNoAddr_iff γt₂ v).2

/-- Direct `CellSemBridge` for `cellSemTyInterp pc I_T sz al hpl`. -/
def cellSemBridge_direct (pc : ProgCtx T) (I_T : SemTyInterp T GF pc) (sz : Size) (al : Align)
    (hpl : I_T.resolvedTy.pointee.layout = .Sized sz al) :
    CellSemBridge pc I_T (cellSemTyInterp pc I_T sz al hpl) where
  sz := sz
  al := al
  ucTy := cellUcTy I_T.resolvedTy.ty sz al
  ucHead := cellTupleHead sz al
  cellHead := cellTupleHead sz al
  hInnerLay := hpl
  hUcTy := rfl
  hCellTy := rfl
  hUcHead := by
    have hmod := ty_wf_checkAligned_mod I_T.tyWf.ty_wf (hpl ▸ I_T.tyWf.layout_eq)
    simp only [TupleHeadLayout.headSizeAndAlign]
    exact congrArg (·, al) (size_alignTo_self_of_mod hmod)
  hCellHead := by
    have hmod := ty_wf_checkAligned_mod I_T.tyWf.ty_wf (hpl ▸ I_T.tyWf.layout_eq)
    simp only [TupleHeadLayout.headSizeAndAlign]
    exact congrArg (·, al) (size_alignTo_self_of_mod hmod)
  hCellLay := by
    have hwf := (cellResolvedTy_wf pc I_T.resolvedTy sz al I_T.tyWf hpl).layout_eq
    exact hwf
  zeroShareSteps _ := ⟨rfl, rfl⟩
  ownPlace_iff _ _ _ := .rfl
  ownNoAddr_iff _ _ := .rfl
  shrPlace_iff _ _ _ _ := .rfl
  unshareMask_cell_sub _ _ := CoPset.subseteq_refl

end CellSemTyInterp

/-! ## Section 3: `Cell<T>` Layer-2 `cellHiTyRel`, `CellLibGS` State, `CellE` `MagicSpecs`, & Ops Helpers -/

section CellHiTyRelSection

variable {T : Type} [Target T] {GF : BundledGFunctors} {hlc : HasLC}
  [InvGS_gen hlc GF] [BasicMemGS T GF] [LLBCBaseGS GF] [CellLibGS GF]
  {Eff : _root_.ITree.Effect.{0}} {pc : ProgCtx T}

/-- Authoritative logical `CellE` state token linking `a : Aeneas.ITree.CellId` (`GName`)
    to its Layer-1 carrier `x : H_T.HiTy` via `CellLibGS.cellGhost` and persistent `H_T.hiOwnVal`. -/
def cellLogicalAuth (H_T : HiTyRel T GF Eff pc) (γt : LLBCThreadId)
    (a : _root_.Aeneas.ITree.CellId) (x : H_T.HiTy) : IProp GF :=
  iprop(∃ mv : MrValue, cellGhost (GF := GF) a mv ∗ H_T.hiOwnVal γt x mv)

/-- Fragmental logical `CellE` token owned inside `cellOwnRel` / `cellNaInvBody`,
    tying `a : Aeneas.ITree.CellId` to `mv : MrValue` via `CellLibGS.cellVal`. -/
def cellLogicalFrag (a : _root_.Aeneas.ITree.CellId) (mv : MrValue) : IProp GF :=
  cellVal (GF := GF) a mv

instance instTimelessCellLogicalAuth (H_T : HiTyRel T GF Eff pc) [HiCopy H_T]
    (γt : LLBCThreadId) (a : _root_.Aeneas.ITree.CellId) (x : H_T.HiTy) :
    Timeless (PROP := IProp GF) (cellLogicalAuth H_T γt a x) := by
  unfold cellLogicalAuth; infer_instance

instance instTimelessCellLogicalFrag (a : _root_.Aeneas.ITree.CellId) (mv : MrValue) :
    Timeless (PROP := IProp GF) (cellLogicalFrag (GF := GF) a mv) := by
  unfold cellLogicalFrag; infer_instance

theorem cellLogicalAuth_send (H_T : HiTyRel T GF Eff pc) [hs : HiSend H_T]
    (γt₁ γt₂ : LLBCThreadId) (a : _root_.Aeneas.ITree.CellId) (x : H_T.HiTy) :
    cellLogicalAuth H_T γt₁ a x ⊢@{IProp GF} cellLogicalAuth H_T γt₂ a x := by
  unfold cellLogicalAuth
  iintro ⟨%mv, Hg, Hmv⟩
  iexists mv
  isplitl [Hg]; · iexact Hg
  iapply hs.hiOwnVal_send γt₁ γt₂ x mv $$ Hmv

theorem cellLogical_agree (H_T : HiTyRel T GF Eff pc) (γt : LLBCThreadId)
    (a : _root_.Aeneas.ITree.CellId) (x : H_T.HiTy) (mv_f : MrValue) :
    cellLogicalAuth H_T γt a x -∗ cellLogicalFrag (GF := GF) a mv_f -∗
      ⌜mv_f = mv_f⌝ ∗ H_T.hiOwnVal γt x mv_f := by
  unfold cellLogicalAuth cellLogicalFrag
  iintro ⟨%mv_a, Hg, Hmv⟩ Hf
  icases cell_ghost_agree $$ Hg Hf with %heq
  subst heq
  isplitr; · ipureintro; rfl
  iexact Hmv

theorem cellLogical_agree_eq (H_T : HiTyRel T GF Eff pc) (γt : LLBCThreadId)
    (a : _root_.Aeneas.ITree.CellId) (x : H_T.HiTy) (mv_f : MrValue) :
    cellLogicalAuth H_T γt a x -∗ cellLogicalFrag (GF := GF) a mv_f -∗
      cellGhost (GF := GF) a mv_f ∗ cellLogicalFrag (GF := GF) a mv_f ∗ H_T.hiOwnVal γt x mv_f := by
  unfold cellLogicalAuth cellLogicalFrag
  iintro ⟨%mv_a, Hg, Hmv⟩ Hf
  icases cell_ghost_agree $$ Hg Hf with %heq
  subst heq
  iframe Hg Hf Hmv

/-- Total `HoareMagicSpec` table for `CellE H_T.HiTy` backed by `cellLogicalAuth`. -/
def cellHoareSpec (H_T : HiTyRel T GF Eff pc) (γt : LLBCThreadId) :
    ∀ q : (CellE H_T.HiTy).I, HoareMagicSpec GF (CellE H_T.HiTy) q
  | .new x => {
      Idx := Unit
      Pre := fun _ => iprop(emp)
      Post := fun _ a => cellLogicalAuth H_T γt a x
      mask := ∅
    }
  | .get a => {
      Idx := H_T.HiTy
      Pre := fun x => cellLogicalAuth H_T γt a x
      Post := fun x o => iprop(⌜o = x⌝ ∗ cellLogicalAuth H_T γt a x)
      mask := ∅
    }
  | .set a x_new => {
      Idx := H_T.HiTy
      Pre := fun x_old => cellLogicalAuth H_T γt a x_old
      Post := fun _ _ => cellLogicalAuth H_T γt a x_new
      mask := ∅
    }

/-- `MagicSpecs` for `CellE H_T.HiTy` over `CellLibGS`. -/
def cellMagicSpecs (H_T : HiTyRel T GF Eff pc) (γt : LLBCThreadId) :
    MagicSpecs GF (CellE H_T.HiTy) :=
  MagicSpecs.ofHoareAll (cellHoareSpec H_T γt)

theorem wpWith_cellE_new
    (H_T : HiTyRel T GF Eff pc) (γt : LLBCThreadId)
    {M : CoPset} {TermPost : TerminationInfo → IProp GF}
    (x : H_T.HiTy) (Φ : _root_.Aeneas.ITree.CellId → IProp GF) :
    (∀ a, cellLogicalAuth H_T γt a x ={M}=∗ Φ a) ⊢
      wpWith (cellMagicSpecs H_T γt) M TermPost
        (_root_.ITree.Effect.trigger (E₁ := CellE H_T.HiTy) (E₂ := termE ⊕ₑ CellE H_T.HiTy) (.new x)) Φ := by
  unfold cellMagicSpecs
  iintro Hk
  iapply (wpWith_hoareAll_trigger (cellHoareSpec H_T γt) (.new x) LawfulSet.empty_subset ())
  dsimp only [cellHoareSpec]
  isplitr; · itrivial
  iexact Hk

theorem wpWith_cellE_get
    (H_T : HiTyRel T GF Eff pc) (γt : LLBCThreadId)
    {M : CoPset} {TermPost : TerminationInfo → IProp GF}
    (a : _root_.Aeneas.ITree.CellId) (x : H_T.HiTy) (Φ : H_T.HiTy → IProp GF) :
    cellLogicalAuth H_T γt a x ∗ (cellLogicalAuth H_T γt a x ={M}=∗ Φ x) ⊢
      wpWith (cellMagicSpecs H_T γt) M TermPost
        (_root_.ITree.Effect.trigger (E₁ := CellE H_T.HiTy) (E₂ := termE ⊕ₑ CellE H_T.HiTy) (.get a)) Φ := by
  unfold cellMagicSpecs
  iintro ⟨Ha, Hk⟩
  iapply (wpWith_hoareAll_trigger (cellHoareSpec H_T γt) (.get a) LawfulSet.empty_subset x)
  dsimp only [cellHoareSpec]
  isplitl [Ha]; · iexact Ha
  iintro %o ⟨%ho, Ha'⟩
  subst ho
  iapply Hk $$ Ha'

theorem wpWith_cellE_set
    (H_T : HiTyRel T GF Eff pc) (γt : LLBCThreadId)
    {M : CoPset} {TermPost : TerminationInfo → IProp GF}
    (a : _root_.Aeneas.ITree.CellId) (x_old x_new : H_T.HiTy) (Φ : Unit → IProp GF) :
    cellLogicalAuth H_T γt a x_old ∗ (cellLogicalAuth H_T γt a x_new ={M}=∗ Φ ()) ⊢
      wpWith (cellMagicSpecs H_T γt) M TermPost
        (_root_.ITree.Effect.trigger (E₁ := CellE H_T.HiTy) (E₂ := termE ⊕ₑ CellE H_T.HiTy) (.set a x_new)) Φ := by
  unfold cellMagicSpecs
  iintro ⟨Ha, Hk⟩
  iapply (wpWith_hoareAll_trigger (cellHoareSpec H_T γt) (.set a x_new) LawfulSet.empty_subset x_old)
  dsimp only [cellHoareSpec]
  isplitl [Ha]; · iexact Ha
  iintro %u Ha'
  cases u
  iapply Hk $$ Ha'

/-- Logical cell payload stored inside both `cellOwnRel` and `cellNaInvBody` (at `cid, bs`). -/
def cellPayload (H_T : HiTyRel T GF Eff pc) (γt : LLBCThreadId)
    (a : _root_.Aeneas.ITree.CellId) (cid : LLBC.CellId) (bs : List ByteVal) : IProp GF :=
  iprop(∃ (x : H_T.HiTy) (mv_in : MrValue),
    ⌜OptionT.run (H_T.semInterp.resolvedTy.ty.decode T bs) = Specr.ITree.ret (some mv_in)⌝ ∗
    val_valid T pc.env mv_in H_T.semInterp.resolvedTy.ty ∗
    pcellFrag cid (some bs) ∗
    H_T.hiOwnVal γt x mv_in ∗
    cellLogicalFrag (GF := GF) a mv_in)

instance instTimelessCellPayload (H_T : HiTyRel T GF Eff pc) [HiCopy H_T]
    (γt : LLBCThreadId) (a : _root_.Aeneas.ITree.CellId) (cid : LLBC.CellId) (bs : List ByteVal) :
    Timeless (PROP := IProp GF) (cellPayload H_T γt a cid bs) := by
  unfold cellPayload; infer_instance

/-- Thread-pinned `NaCInv` body for `&Cell<T>`: existential over current byte contents `bs`,
    `Timeless` whenever `[HiCopy H_T]` so `hi_unshare` strips `▷` in 0 steps! -/
def cellNaInvBody (H_T : HiTyRel T GF Eff pc) (γt : LLBCThreadId)
    (a : _root_.Aeneas.ITree.CellId) (cid : LLBC.CellId) : IProp GF :=
  iprop(∃ bs : List ByteVal, cellPayload H_T γt a cid bs)

instance instTimelessCellNaInvBody (H_T : HiTyRel T GF Eff pc) [HiCopy H_T]
    (γt : LLBCThreadId) (a : _root_.Aeneas.ITree.CellId) (cid : LLBC.CellId) :
    Timeless (PROP := IProp GF) (cellNaInvBody H_T γt a cid) := by
  unfold cellNaInvBody; infer_instance

/-- Layer-2 `ownRel` for `Cell<T>`. -/
def cellOwnRel (H_T : HiTyRel T GF Eff pc) (sz : Size)
    (γt : LLBCThreadId) (a : _root_.Aeneas.ITree.CellId) : LLBCVal → IProp GF
  | .tuple [.unsafeCell cid bs] =>
    iprop(⌜bs.length = sz.bytesNat⌝ ∗ cellPayload H_T γt a cid bs)
  | _ => iprop(⌜False⌝)

/-- Layer-2 `hiOwnVal` for `Cell<T>` (holds `pcellAuth`, `pcellPark`, `pcellFrag`, `H_T.hiOwnVal`,
    and `cellLogicalFrag`, updating `pcellAuth`/`pcellFrag` on by-value moves). -/
def cellHiOwnVal (H_T : HiTyRel T GF Eff pc) (sz : Size)
    (γt : LLBCThreadId) (a : _root_.Aeneas.ITree.CellId) : MrValue → IProp GF
  | .Tuple [.Tuple [mv_in]] =>
    iprop(∃ (cid : LLBC.CellId) (bs : List ByteVal) (x : H_T.HiTy),
      ⌜bs.length = sz.bytesNat ∧
        OptionT.run (H_T.semInterp.resolvedTy.ty.decode T bs) = Specr.ITree.ret (some mv_in)⌝ ∗
      val_valid T pc.env mv_in H_T.semInterp.resolvedTy.ty ∗
      pcellAuth cid (some bs) ∗
      (∃ q_idle, pcellPark cid 1 q_idle) ∗
      pcellFrag cid (some bs) ∗
      H_T.hiOwnVal γt x mv_in ∗
      cellLogicalFrag (GF := GF) a mv_in)
  | _ => iprop(⌜False⌝)

/-- `Timeless` dereferenceability token for `Cell<T>`, delegating directly to `H_T.hiDerefTok`. -/
def cellHiDerefTok (T : Type) [Target T] {GF : BundledGFunctors} {hlc : HasLC}
    [InvGS_gen hlc GF] [BasicMemGS T GF] [LLBCBaseGS GF]
    {Eff : _root_.ITree.Effect.{0}} {pc : ProgCtx T}
    (H_T : HiTyRel T GF Eff pc) : MrValue → IProp GF
  | .Tuple [.Tuple [mv_in]] => H_T.hiDerefTok mv_in
  | _ => iprop(⌜False⌝)

instance instTimelessCellHiDerefTok (H_T : HiTyRel T GF Eff pc) (mv : MrValue) :
    Timeless (PROP := IProp GF) (cellHiDerefTok T H_T mv) := by
  cases mv with
  | Tuple fs =>
    cases fs with
    | nil => dsimp only [cellHiDerefTok]; infer_instance
    | cons f rest =>
      cases rest with
      | cons _ _ => simp only [cellHiDerefTok]; infer_instance
      | nil =>
        cases f with
        | Tuple fs' =>
          cases fs' with
          | nil => dsimp only [cellHiDerefTok]; infer_instance
          | cons f' rest' =>
            cases rest' with
            | cons _ _ => simp only [cellHiDerefTok]; infer_instance
            | nil => dsimp only [cellHiDerefTok]; exact H_T.hiDerefTok_timeless f'
        | _ => dsimp only [cellHiDerefTok]; infer_instance
  | _ => dsimp only [cellHiDerefTok]; infer_instance

/-- Layer-2 `shrRel` for `Cell<T>` indexed by explicit `γ_na : GName` (`ShrWit := GName`),
    genuinely `Fractional` in `q` with zero existentials over `γ_na`. -/
def cellShrRel (H_T : HiTyRel T GF Eff pc)
    (γt : LLBCThreadId) (q : Qp) (a : _root_.Aeneas.ITree.CellId) (γ_na : GName) :
    LLBCVal → IProp GF
  | .tuple [.unsafeCellShr cid _] =>
    iprop(NaCInv.na_cinv γt.naPool unsyncN γ_na (cellNaInvBody H_T γt a cid) ∗
          NaCInv.own γ_na q)
  | _ => iprop(⌜False⌝)

private theorem cellShrRel_fractional (H_T : HiTyRel T GF Eff pc)
    (γt : LLBCThreadId) (a : _root_.Aeneas.ITree.CellId) (γ_na : GName) (u : LLBCVal) :
    Fractional (PROP := IProp GF) (fun q => cellShrRel H_T γt q a γ_na u) := by
  cases u with
  | tuple fs =>
    cases fs with
    | nil => dsimp only [cellShrRel]; exact fractional_false
    | cons f rest =>
      cases rest with
      | cons _ _ => simp only [cellShrRel]; exact fractional_false
      | nil =>
        cases f with
        | unsafeCellShr cid γ_sh =>
          constructor; intro q₁ q₂; dsimp only [cellShrRel]; isplit
          · iintro ⟨#Hinv, Hown⟩
            icases (NaCInv.instFractionalOwn (GF := GF) γ_na).fractional q₁ q₂ |>.mp $$ Hown with ⟨Ho1, Ho2⟩
            isplitl [Ho1]
            · isplitr; · iexact Hinv
              iexact Ho1
            · isplitr; · iexact Hinv
              iexact Ho2
          · iintro ⟨⟨#Hinv, Ho1⟩, ⟨_, Ho2⟩⟩
            isplitr; · iexact Hinv
            iapply (NaCInv.instFractionalOwn (GF := GF) γ_na).fractional q₁ q₂ |>.mpr
            iframe Ho1 Ho2
        | _ => dsimp only [cellShrRel]; exact fractional_false
  | _ => dsimp only [cellShrRel]; exact fractional_false

/-- Generic Layer-2 `Cell<T>` `HiTyRel` combinator over any `CellSemBridge` (`[HiCopy H_T]`). -/
def cellHiTyRelWithSem (H_T : HiTyRel T GF Eff pc) [hc : HiCopy H_T]
    (cellSem : SemTyInterp T GF pc) (br : CellSemBridge pc H_T.semInterp cellSem) :
    HiTyRel T GF Eff pc where
  HiTy := _root_.Aeneas.ITree.CellId
  ShrWit := GName
  inh := ⟨0⟩
  semInterp := cellSem
  zeroShareSteps := br.zeroShareSteps
  ownRel := cellOwnRel H_T br.sz
  hiOwnVal := cellHiOwnVal H_T br.sz
  shrRel := cellShrRel H_T
  ownRel_wf γt a v := by
    cases v with
    | tuple fs =>
      cases fs with
      | nil => dsimp only [cellOwnRel]; exact false_entails
      | cons f rest =>
        cases rest with
        | cons _ _ => simp only [cellOwnRel]; exact false_entails
        | nil =>
          cases f with
          | unsafeCell cid bs =>
            dsimp only [cellOwnRel]; iintro _; ipureintro
            simp [LLBCVal.hasNoOuterAdt]
          | _ => dsimp only [cellOwnRel]; exact false_entails
    | _ => dsimp only [cellOwnRel]; exact false_entails
  shrRel_wf γt q a γ_na u := by
    cases u with
    | tuple fs =>
      cases fs with
      | nil => dsimp only [cellShrRel]; exact false_entails
      | cons f rest =>
        cases rest with
        | cons _ _ => simp only [cellShrRel]; exact false_entails
        | nil =>
          cases f with
          | unsafeCellShr cid γ_sh =>
            dsimp only [cellShrRel]; iintro _; ipureintro
            simp [LLBCVal.hasNoOuterAdt]
          | _ => dsimp only [cellShrRel]; exact false_entails
    | _ => dsimp only [cellShrRel]; exact false_entails
  shrRel_fractional := cellShrRel_fractional H_T
  hiUnshareMask _ _ u := match u with
    | .tuple [.unsafeCellShr cid _] => (↑unsyncN : CoPset) ∪ ↑(pcellN .@ cid)
    | _ => ∅
  hiUnshareMask_sub _ _ u := by
    cases u with
    | tuple fs =>
      cases fs with
      | nil => exact LawfulSet.empty_subset
      | cons f rest =>
        cases rest with
        | cons _ _ => simp only; exact LawfulSet.empty_subset (S := CoPset)
        | nil =>
          cases f with
          | unsafeCellShr cid _ => exact copset_subset_union unsyncN_sub_syncN (pcellN_cid_sub_syncN cid)
          | _ => exact LawfulSet.empty_subset
    | _ => exact LawfulSet.empty_subset
  hi_share γt p a v E F hsub := by
    cases v with
    | tuple fs =>
      cases fs with
      | nil => dsimp only [cellOwnRel]; iintro ⟨%hf, _⟩; cases hf
      | cons f rest =>
        cases rest with
        | cons _ _ => simp only [cellOwnRel]; iintro ⟨%hf, _⟩; cases hf
        | nil =>
          cases f with
          | unsafeCell cid bs =>
            dsimp only [cellOwnRel]
            iintro ⟨⟨%hlen, Hpay⟩, Hpl, Hpool⟩
            have hno : (LLBCVal.tuple [.unsafeCell cid bs]).hasNoLoans = true := by simp
            have hbot : (LLBCVal.tuple [.unsafeCell cid bs]).hasNoBot = true := by simp
            imod (cellSem.share_keyed_zero γt p _ E F hno hbot (br.zeroShareSteps _).1)
                $$ [Hpl Hpool] with ⟨%u, %hsh, Hspl, Hpool'⟩
            · iframe Hpl Hpool
            have hu : ∃ γ_sh : GName, u = .tuple [.unsafeCellShr cid γ_sh] := by
              cases hsh with
              | tuple hfa =>
                cases hfa with
                | cons hxy hnil =>
                  cases hnil
                  cases hxy with
                  | unsafeCell _ _ γ_sh => exact ⟨γ_sh, rfl⟩
            obtain ⟨γ_sh, rfl⟩ := hu
            imod (NaCInv.alloc (p := γt.naPool) (E := E) (N := unsyncN)
                (P := cellNaInvBody H_T γt a cid)) $$ [Hpay] with ⟨%γ_na, #Hcinv, Hown⟩
            · inext
              unfold cellNaInvBody
              iexists bs
              iexact Hpay
            imodintro
            iexists γ_na, (.tuple [.unsafeCellShr cid γ_sh])
            isplitr; · ipureintro; exact hsh
            dsimp only [cellShrRel]
            iframe Hcinv Hown Hspl Hpool'
          | _ => dsimp only [cellOwnRel]; iintro ⟨%hf, _⟩; cases hf
    | _ => dsimp only [cellOwnRel]; iintro ⟨%hf, _⟩; cases hf
  hi_unshare γt p a γ_na u E F hsub := by
    cases u with
    | tuple fs =>
      cases fs with
      | nil => dsimp only [cellShrRel]; iintro ⟨%hf, _⟩; cases hf
      | cons f rest =>
        cases rest with
        | cons _ _ => simp only [cellShrRel]; iintro ⟨%hf, _⟩; cases hf
        | nil =>
          cases f with
          | unsafeCellShr cid γ_sh =>
            dsimp only [cellShrRel] at hsub ⊢
            obtain ⟨hunsync, hpcell⟩ := copset_union_subset hsub
            have hsem_sub : cellSem.unshareMask (.tuple [.unsafeCellShr cid γ_sh]) ⊆ E :=
              CoPset.subseteq_trans (br.unshareMask_cell_sub cid γ_sh) hpcell
            iintro ⟨⟨#Hcinv, Hown⟩, Hspl, Hpool⟩
            imod (cellSem.unshare_keyed_zero γt p _ E F hsem_sub (br.zeroShareSteps _).2)
                $$ [Hspl Hpool] with ⟨%v', %hsh, Hpl, Hpool'⟩
            · iframe Hspl Hpool
            have hv' : ∃ bs' : List ByteVal, v' = .tuple [.unsafeCell cid bs'] := by
              cases hsh with
              | tuple hfa =>
                cases hfa with
                | cons hxy hnil =>
                  cases hnil
                  cases hxy with
                  | unsafeCell _ bs' _ => exact ⟨bs', rfl⟩
            obtain ⟨bs', rfl⟩ := hv'
            imod (NaCInv.cancel (p := γt.naPool) (E := E) (N := unsyncN) (γ := γ_na)
                (P := cellNaInvBody H_T γt a cid) hunsync) $$ Hcinv Hown with >Hbody
            iunfold cellNaInvBody at Hbody
            icases Hbody with ⟨%bs_inv, Hpay⟩
            iunfold cellPayload at Hpay
            icases Hpay with ⟨%x, %mv_in, %hdec, #Hval, Hfrag, Hhi, Hcval⟩
            ihave Hpl' := (br.ownPlace_iff γt p (.tuple [.unsafeCell cid bs'])).mp $$ Hpl
            iunfold cellOwnPlace at Hpl'
            icases Hpl' with ⟨%hlen', Hraw, Hauth, Hpark⟩
            icases pcellAuth_frag_agree $$ Hauth Hfrag with %heq_bs
            injection heq_bs with heq_bs'
            subst heq_bs'
            imodintro
            iexists (.tuple [.unsafeCell cid bs'])
            isplitr; · ipureintro; exact hsh
            isplitl [Hfrag Hhi Hcval]
            · dsimp only [cellOwnRel, cellPayload]
              isplitr; · ipureintro; exact hlen'
              iexists x, mv_in
              isplitr; · ipureintro; exact hdec
              iframe Hval Hfrag Hhi Hcval
            isplitr [Hpool']
            · iapply (br.ownPlace_iff γt p (.tuple [.unsafeCell cid bs'])).mpr
              dsimp only [cellOwnPlace]
              isplitr; · ipureintro; exact hlen'
              iframe Hraw Hauth Hpark
            · iexact Hpool'
          | _ => dsimp only [cellShrRel]; iintro ⟨%hf, _⟩; cases hf
    | _ => dsimp only [cellShrRel]; iintro ⟨%hf, _⟩; cases hf
  hi_load_val γt p a v _ := by
    cases v with
    | tuple fs =>
      cases fs with
      | nil => dsimp only [cellOwnRel]; iintro ⟨%hf, _⟩; cases hf
      | cons f rest =>
        cases rest with
        | cons _ _ => simp only [cellOwnRel]; iintro ⟨%hf, _⟩; cases hf
        | nil =>
          cases f with
          | unsafeCell cid bs =>
            dsimp only [cellOwnRel, cellPayload, cellHiOwnVal]
            iintro ⟨⟨%hlen, %x, %mv_in, %hdec, #Hval_in, Hfrag, Hhi, Hcval⟩, Hpl⟩
            ihave Hpl' := (br.ownPlace_iff γt p (.tuple [.unsafeCell cid bs])).mp $$ Hpl
            iunfold cellOwnPlace at Hpl'
            icases Hpl' with ⟨_, Hraw, Hauth, Hpark⟩
            have hlay_in : H_T.semInterp.resolvedTy.ty.layout? T = some (.Sized br.sz br.al) :=
              br.hInnerLay ▸ H_T.semInterp.tyWf.layout_eq
            have hlay_uc : br.ucTy.layout? T = some (.Sized br.sz br.al) := by
              rw [br.hUcTy]; simp [Ty.layout?, br.hUcHead]
            have hdec_uc : OptionT.run (br.ucTy.decode T bs) = Specr.ITree.ret (some (.Tuple [mv_in])) := by
              rw [br.hUcTy]
              exact (tuple1_zero_decode_iff H_T.semInterp.resolvedTy.ty br.ucHead br.sz br.al
                br.hUcHead hlay_in bs hlen mv_in).mpr hdec
            have hdec_cell : OptionT.run (cellSem.resolvedTy.ty.decode T bs) =
                Specr.ITree.ret (some (.Tuple [.Tuple [mv_in]])) := by
              rw [br.hCellTy]
              exact (tuple1_zero_decode_iff br.ucTy br.cellHead br.sz br.al
                br.hCellHead hlay_uc bs hlen (.Tuple [mv_in])).mpr hdec_uc
            have Hval_cell_ent :
                val_valid T pc.env mv_in H_T.semInterp.resolvedTy.ty ⊢@{IProp GF}
                val_valid T pc.env (.Tuple [.Tuple [mv_in]]) cellSem.resolvedTy.ty := by
              iintro Hv
              rw [br.hCellTy]
              iapply (tuple1_zero_val_valid_iff pc.env (.Tuple [mv_in]) br.ucTy br.cellHead).mpr
              rw [br.hUcTy]
              iapply (tuple1_zero_val_valid_iff pc.env mv_in H_T.semInterp.resolvedTy.ty br.ucHead).mpr
              iexact Hv
            ihave #Hval_cell := Hval_cell_ent $$ Hval_in
            iexists (.Tuple [.Tuple [mv_in]])
            isplitl [Hraw]
            · iapply (live_place_pts_of_decode pc.env p (.own 1) (.Tuple [.Tuple [mv_in]]) bs
                cellSem.resolvedTy.ty hdec_cell) $$ Hraw Hval_cell
            isplitr; · iexact Hval_cell
            iexists cid, bs, x
            isplitr; · ipureintro; exact ⟨hlen, hdec⟩
            iframe Hval_in Hauth Hpark Hfrag Hhi Hcval
          | _ => dsimp only [cellOwnRel]; iintro ⟨%hf, _⟩; cases hf
    | _ => dsimp only [cellOwnRel]; iintro ⟨%hf, _⟩; cases hf
  hiDerefTok := cellHiDerefTok T H_T
  hiDerefTok_timeless := instTimelessCellHiDerefTok H_T
  hiOwnVal_acc_deref γt a mv := by
    cases mv with
    | Tuple fs =>
      cases fs with
      | nil => dsimp only [cellHiOwnVal]; exact false_entails
      | cons f rest =>
        cases rest with
        | cons _ _ => simp only [cellHiOwnVal]; exact false_entails
        | nil =>
          cases f with
          | Tuple fs' =>
            cases fs' with
            | nil => dsimp only [cellHiOwnVal]; exact false_entails
            | cons mv_in rest' =>
              cases rest' with
              | cons _ _ => simp only [cellHiOwnVal]; exact false_entails
              | nil =>
                dsimp only [cellHiOwnVal, cellHiDerefTok]
                iintro ⟨%cid, %bs, %x, %hp, #Hval, Hauth, Hpark, Hfrag, Hhi, Hcval⟩
                icases H_T.hiOwnVal_acc_deref γt x mv_in $$ Hhi with ⟨Htok, Hback⟩
                isplitl [Htok]; · iexact Htok
                iintro Htok'
                iexists cid, bs, x
                isplitr; · ipureintro; exact hp
                isplitr; · iexact Hval
                isplitl [Hauth]; · iexact Hauth
                isplitl [Hpark]; · iexact Hpark
                isplitl [Hfrag]; · iexact Hfrag
                isplitl [Htok' Hback]; · iapply Hback $$ Htok'
                iexact Hcval
          | _ => dsimp only [cellHiOwnVal]; exact false_entails
    | _ => dsimp only [cellHiOwnVal]; exact false_entails
  hi_check_deref := by
    intro _ _ _ SpawnOblig Ms tid mv
    cases mv with
    | Tuple fs =>
      cases fs with
      | nil => dsimp only [cellHiDerefTok]; exact false_entails
      | cons f rest =>
        cases rest with
        | cons _ _ => simp only [cellHiDerefTok]; exact false_entails
        | nil =>
          cases f with
          | Tuple fs' =>
            cases fs' with
            | nil => dsimp only [cellHiDerefTok]; exact false_entails
            | cons mv_in rest' =>
              cases rest' with
              | cons _ _ => simp only [cellHiDerefTok]; exact false_entails
              | nil =>
                dsimp only [cellHiDerefTok]
                rw [br.hCellTy]
                apply iwp_checkValueDerefLang_tuple1
                rw [br.hUcTy]
                apply iwp_checkValueDerefLang_tuple1
                exact H_T.hi_check_deref SpawnOblig Ms tid mv_in
          | _ => dsimp only [cellHiDerefTok]; exact false_entails
    | _ => dsimp only [cellHiDerefTok]; exact false_entails
  hi_store_val γt p' a mv E _ _ := by
    cases mv with
    | Tuple fs =>
      cases fs with
      | nil => dsimp only [cellHiOwnVal]; iintro ⟨_, %hf⟩; cases hf
      | cons f rest =>
        cases rest with
        | cons _ _ => simp only [cellHiOwnVal]; iintro ⟨_, %hf⟩; cases hf
        | nil =>
          cases f with
          | Tuple fs' =>
            cases fs' with
            | nil => dsimp only [cellHiOwnVal]; iintro ⟨_, %hf⟩; cases hf
            | cons mv_in rest' =>
              cases rest' with
              | cons _ _ => simp only [cellHiOwnVal]; iintro ⟨_, %hf⟩; cases hf
              | nil =>
                dsimp only [cellHiOwnVal, cellOwnRel, cellPayload]
                iintro ⟨Hpts, ⟨%cid, %bs_old, %x, %hp, #Hval, Hauth, Hpark, Hfrag, Hhi, Hcval⟩⟩
                icases live_place_pts_decode pc.env p' (.own 1) (.Tuple [.Tuple [mv_in]])
                    cellSem.resolvedTy.ty $$ Hpts with ⟨%bs_new, %hdec_new, Hraw_new, _⟩
                icases live_place_pts_raw_extract_layout pc.env p' (.own 1) bs_new
                    cellSem.resolvedTy.ty $$ Hraw_new with ⟨%sz', %al', %hlay_raw, Hraw_new⟩
                have hsz_eq : sz' = br.sz := by
                  have h1 := hlay_raw.1; rw [br.hCellLay] at h1; cases h1; rfl
                have hlen_new : bs_new.length = br.sz.bytesNat := by
                  rw [← hsz_eq]; exact hlay_raw.2.2.2.2
                have hlay_in : H_T.semInterp.resolvedTy.ty.layout? T = some (.Sized br.sz br.al) :=
                  br.hInnerLay ▸ H_T.semInterp.tyWf.layout_eq
                have hlay_uc : br.ucTy.layout? T = some (.Sized br.sz br.al) := by
                  rw [br.hUcTy]; simp [Ty.layout?, br.hUcHead]
                rw [br.hCellTy] at hdec_new
                have hdec_uc := (tuple1_zero_decode_iff br.ucTy br.cellHead br.sz br.al
                  br.hCellHead hlay_uc bs_new hlen_new (.Tuple [mv_in])).mp hdec_new
                rw [br.hUcTy] at hdec_uc
                have hdec_in := (tuple1_zero_decode_iff H_T.semInterp.resolvedTy.ty br.ucHead br.sz br.al
                  br.hUcHead hlay_in bs_new hlen_new mv_in).mp hdec_uc
                imod (pcellAuth_frag_update (some bs_new)) $$ Hauth Hfrag with ⟨Hauth', Hfrag'⟩
                imodintro
                iexists (.tuple [.unsafeCell cid bs_new])
                isplitl [Hfrag' Hhi Hcval]
                · isplitr; · ipureintro; exact hlen_new
                  iexists x, mv_in
                  isplitr; · ipureintro; exact hdec_in
                  iframe Hval Hfrag' Hhi Hcval
                · iapply (br.ownPlace_iff γt p' (.tuple [.unsafeCell cid bs_new])).mpr
                  dsimp only [cellOwnPlace]
                  isplitr; · ipureintro; exact hlen_new
                  iframe Hraw_new Hauth' Hpark
          | _ => dsimp only [cellHiOwnVal]; iintro ⟨_, %hf⟩; cases hf
    | _ => dsimp only [cellHiOwnVal]; iintro ⟨_, %hf⟩; cases hf
  dropItree := fun _ => pure ()

/-- Canonical Layer-2 `HiTyRel` for `core::cell::Cell<T>` (`Cell<T> ↔ CellId` for `[HiCopy H_T]`,
    `ShrWit := GName`). -/
def cellHiTyRel (H_T : HiTyRel T GF Eff pc) [HiCopy H_T] (sz : Size) (al : Align)
    (hpl : H_T.semInterp.resolvedTy.pointee.layout = .Sized sz al) :
    HiTyRel T GF Eff pc :=
  cellHiTyRelWithSem H_T (cellSemTyInterp pc H_T.semInterp sz al hpl)
    (cellSemBridge_direct pc H_T.semInterp sz al hpl)

theorem cellHiTyRelWithSem_hiPureDrop (H_T : HiTyRel T GF Eff pc) [HiCopy H_T]
    (cellSem : SemTyInterp T GF pc) (br : CellSemBridge pc H_T.semInterp cellSem) :
    HiPureDrop (cellHiTyRelWithSem H_T cellSem br) :=
  ⟨fun _ => rfl⟩

instance instHiPureDropCellHiTyRel (H_T : HiTyRel T GF Eff pc) [HiCopy H_T]
    (sz : Size) (al : Align)
    (hpl : H_T.semInterp.resolvedTy.pointee.layout = .Sized sz al) :
    HiPureDrop (cellHiTyRel (GF := GF) (Eff := Eff) H_T sz al hpl) :=
  cellHiTyRelWithSem_hiPureDrop H_T _ (cellSemBridge_direct pc H_T.semInterp sz al hpl)

theorem cellHiTyRelWithSem_hiSend (H_T : HiTyRel T GF Eff pc) [HiCopy H_T] [hs : HiSend H_T]
    (cellSem : SemTyInterp T GF pc) (br : CellSemBridge pc H_T.semInterp cellSem) :
    HiSend (cellHiTyRelWithSem H_T cellSem br) where
  sem_send := br.send
  ownRel_send γt₁ γt₂ a v := by
    cases v with
    | tuple fs =>
      cases fs with
      | nil => exact .rfl
      | cons f rest =>
        cases rest with
        | cons _ _ => simp only [cellHiTyRelWithSem, cellOwnRel]; exact .rfl
        | nil =>
          cases f with
          | unsafeCell cid bs =>
            dsimp only [cellHiTyRelWithSem, cellOwnRel, cellPayload]
            iintro ⟨%hlen, %x, %mv_in, %hdec, #Hval, Hfrag, Hhi, Hcval⟩
            isplitr; · ipureintro; exact hlen
            iexists x, mv_in
            isplitr; · ipureintro; exact hdec
            isplitr; · iexact Hval
            isplitl [Hfrag]; · iexact Hfrag
            isplitr [Hcval]; · iapply hs.hiOwnVal_send γt₁ γt₂ x mv_in $$ Hhi
            iexact Hcval
          | _ => exact .rfl
    | _ => exact .rfl
  hiOwnVal_send γt₁ γt₂ a mv := by
    cases mv with
    | Tuple fs =>
      cases fs with
      | nil => exact .rfl
      | cons f rest =>
        cases rest with
        | cons _ _ => simp only [cellHiTyRelWithSem, cellHiOwnVal]; exact .rfl
        | nil =>
          cases f with
          | Tuple fs' =>
            cases fs' with
            | nil => exact .rfl
            | cons mv_in rest' =>
              cases rest' with
              | cons _ _ => simp only [cellHiTyRelWithSem, cellHiOwnVal]; exact .rfl
              | nil =>
                dsimp only [cellHiTyRelWithSem, cellHiOwnVal]
                iintro ⟨%cid, %bs, %x, %hp, #Hval, Hauth, Hpark, Hfrag, Hhi, Hcval⟩
                iexists cid, bs, x
                isplitr; · ipureintro; exact hp
                isplitr; · iexact Hval
                isplitl [Hauth]; · iexact Hauth
                isplitl [Hpark]; · iexact Hpark
                isplitl [Hfrag]; · iexact Hfrag
                isplitr [Hcval]; · iapply hs.hiOwnVal_send γt₁ γt₂ x mv_in $$ Hhi
                iexact Hcval
          | _ => exact .rfl
    | _ => exact .rfl

instance instHiSendCellHiTyRel (H_T : HiTyRel T GF Eff pc) [HiCopy H_T] [HiSend H_T]
    (sz : Size) (al : Align)
    (hpl : H_T.semInterp.resolvedTy.pointee.layout = .Sized sz al) :
    HiSend (cellHiTyRel (GF := GF) (Eff := Eff) H_T sz al hpl) :=
  cellHiTyRelWithSem_hiSend H_T _ (cellSemBridge_direct pc H_T.semInterp sz al hpl)

section CellOperationalHelpers

/-- Allocate a fresh `Cell<T>` (`ownHiPlace` + `cellLogicalAuth`) from an owned inner value
    `live_place_pts T pc.env p (.own 1) mv_in T_ty ∗ H_T.hiOwnVal γt x mv_in`. -/
theorem cell_new_alloc_withSem (H_T : HiTyRel T GF Eff pc) [HiCopy H_T]
    (cellSem : SemTyInterp T GF pc) (br : CellSemBridge pc H_T.semInterp cellSem)
    (γt : LLBCThreadId) (p : MrPlace) (x : H_T.HiTy) (mv_in : MrValue) {E : CoPset} :
    live_place_pts T pc.env p (.own 1) mv_in H_T.semInterp.resolvedTy.ty ∗
      H_T.hiOwnVal γt x mv_in ⊢@{IProp GF}
      |={E}=> ∃ (a : _root_.Aeneas.ITree.CellId) (cid : LLBC.CellId) (bs : List ByteVal),
        (cellHiTyRelWithSem H_T cellSem br).ownHiPlace γt p a (.tuple [.unsafeCell cid bs]) ∗
        cellLogicalAuth H_T γt a x := by
  iintro ⟨Hpts, #Hhi⟩
  icases live_place_pts_decode pc.env p (.own 1) mv_in H_T.semInterp.resolvedTy.ty $$ Hpts with
    ⟨%bs, %hdec, Hraw, #Hval⟩
  icases live_place_pts_raw_extract_layout pc.env p (.own 1) bs H_T.semInterp.resolvedTy.ty $$ Hraw with
    ⟨%sz', %al', %hlay_raw, Hraw⟩
  have hlay_in : H_T.semInterp.resolvedTy.ty.layout? T = some (.Sized br.sz br.al) :=
    br.hInnerLay ▸ H_T.semInterp.tyWf.layout_eq
  have hsz_eq : sz' = br.sz := by
    have h1 := hlay_raw.1; rw [hlay_in] at h1; cases h1; rfl
  have hlen : bs.length = br.sz.bytesNat := by rw [← hsz_eq]; exact hlay_raw.2.2.2.2
  imod pcell_alloc (GF := GF) bs with ⟨%cid, Hauth, Hfrag, Hpark⟩
  imod (cell_val_alloc (GF := GF) mv_in) with ⟨%a, Hghost, Hcval⟩
  imodintro
  iexists a, cid, bs
  isplitr [Hghost]
  · unfold HiTyRel.ownHiPlace
    dsimp only [cellHiTyRelWithSem, cellOwnRel, cellPayload, cellLogicalFrag]
    isplitl [Hfrag Hcval]
    · isplitr; · ipureintro; exact hlen
      iexists x, mv_in
      isplitr; · ipureintro; exact hdec
      iframe Hval Hfrag Hhi Hcval
    · iapply (br.ownPlace_iff γt p (.tuple [.unsafeCell cid bs])).mpr
      dsimp only [cellOwnPlace]
      isplitr; · ipureintro; exact hlen
      isplitl [Hraw]
      · iapply (live_place_pts_raw_layout_congr pc.env p (.own 1) bs
          (hlay_in.trans br.hCellLay.symm)).mp
        iexact Hraw
      · isplitl [Hauth]; · iexact Hauth
        iexists (1 : Qp); iexact Hpark
  · unfold cellLogicalAuth
    iexists mv_in
    iframe Hghost Hhi

/-- Unwrap an owned `Cell<T>` (`ownHiPlace` + `cellLogicalAuth`) into its inner
    `live_place_pts T pc.env p (.own 1) mv_in T_ty ∗ H_T.hiOwnVal γt x mv_in` (for `Cell::into_inner`). -/
theorem cell_into_inner_unwrap_withSem (H_T : HiTyRel T GF Eff pc) [HiCopy H_T]
    (cellSem : SemTyInterp T GF pc) (br : CellSemBridge pc H_T.semInterp cellSem)
    (γt : LLBCThreadId) (p : MrPlace) (a : _root_.Aeneas.ITree.CellId) (x : H_T.HiTy)
    (v : LLBCVal) :
    (cellHiTyRelWithSem H_T cellSem br).ownHiPlace γt p a v ∗
      cellLogicalAuth H_T γt a x ⊢@{IProp GF}
      ∃ mv_in : MrValue,
        live_place_pts T pc.env p (.own 1) mv_in H_T.semInterp.resolvedTy.ty ∗
        val_valid T pc.env mv_in H_T.semInterp.resolvedTy.ty ∗
        H_T.hiOwnVal γt x mv_in := by
  unfold HiTyRel.ownHiPlace
  cases v with
  | tuple fs =>
    cases fs with
    | nil => simp only [cellHiTyRelWithSem, cellOwnRel]; iintro ⟨⟨%hf, _⟩, _⟩; cases hf
    | cons f rest =>
      cases rest with
      | cons _ _ => simp only [cellHiTyRelWithSem, cellOwnRel]; iintro ⟨⟨%hf, _⟩, _⟩; cases hf
      | nil =>
        cases f with
        | unsafeCell cid bs =>
          dsimp only [cellHiTyRelWithSem, cellOwnRel, cellPayload]
          iintro ⟨⟨⟨%hlen, %x_r, %mv_in, %hdec, #Hval, Hfrag, Hhi_r, Hcval⟩, Hpl⟩, Hauth_l⟩
          ihave Hpl' := (br.ownPlace_iff γt p (.tuple [.unsafeCell cid bs])).mp $$ Hpl
          iunfold cellOwnPlace at Hpl'
          icases Hpl' with ⟨_, Hraw, _, _⟩
          icases cellLogical_agree H_T γt a x mv_in $$ Hauth_l Hcval with ⟨_, #Hhi_l⟩
          have hlay_in : H_T.semInterp.resolvedTy.ty.layout? T = some (.Sized br.sz br.al) :=
            br.hInnerLay ▸ H_T.semInterp.tyWf.layout_eq
          iexists mv_in
          isplitl [Hraw]
          · iapply (live_place_pts_of_decode pc.env p (.own 1) mv_in bs
              H_T.semInterp.resolvedTy.ty hdec) $$ [Hraw] Hval
            iapply (live_place_pts_raw_layout_congr pc.env p (.own 1) bs
              (br.hCellLay.trans hlay_in.symm)).mp
            iexact Hraw
          · iframe Hval Hhi_l
        | _ => simp only [cellHiTyRelWithSem, cellOwnRel]; iintro ⟨⟨%hf, _⟩, _⟩; cases hf
  | _ => simp only [cellHiTyRelWithSem, cellOwnRel]; iintro ⟨⟨%hf, _⟩, _⟩; cases hf

/-- Frame-preserving 0-step physical checkout from `(cellHiTyRelWithSem ...).shrHiPlace` +
    `cellLogicalAuth` + `NaPool γt F`:
    - Opens `NaCInv` (`unsyncN`) and runs `pcell_checkout` (`pcellN .@ cid`),
    - Exposes `place_pts T pc.env p (.own 1) mv_in T_ty`, optional `alloc_alive`, and `#H_T.hiOwnVal γt x mv_in`,
    - Returns a checkin wand accepting any updated `(mv_new, x_new)` (or unchanged `(mv_in, x)` for `get`)
      with `H_T.hiOwnVal γt x_new mv_new` and `place_pts T pc.env p (.own 1) mv_new T_ty`. -/
theorem cell_shrHiPlace_checkout_acc_withSem (H_T : HiTyRel T GF Eff pc) [HiCopy H_T]
    (cellSem : SemTyInterp T GF pc) (br : CellSemBridge pc H_T.semInterp cellSem)
    (γt : LLBCThreadId) (q : Qp) (p : MrPlace) (a : _root_.Aeneas.ITree.CellId)
    (γ_na : GName) (u : LLBCVal) (x : H_T.HiTy) {E F : CoPset}
    (hunsync_E : ↑unsyncN ⊆ E) (hunsync_F : ↑unsyncN ⊆ F) (hsync_E : ↑pcellN ⊆ E) :
    (cellHiTyRelWithSem H_T cellSem br).shrHiPlace γt q p a γ_na u ∗
      cellLogicalAuth H_T γt a x ∗ NaPool γt F ⊢@{IProp GF}
      |={E}=> ∃ (id : AllocId) (kind : AllocationKind) (ba : Address) (asz : Size) (aal : Align)
          (mv_in : MrValue),
        ⌜p.ptr.thin_pointer.provenance = some (id, ()) ∧
          (br.sz.bytesNat > 0 → asz.bytesNat > 0)⌝ ∗
        alloc_info (T := T) id kind ba asz aal ∗
        (if h : asz.bytesNat > 0 then
          alloc_alive_nat T id kind asz (.own q) (qp_nat_inv asz.bytesNat h) br.sz.bytesNat
         else emp) ∗
        place_pts T pc.env p (.own 1) mv_in H_T.semInterp.resolvedTy.ty ∗
        H_T.hiOwnVal γt x mv_in ∗
        (∀ (mv_new : MrValue) (x_new : H_T.HiTy),
          place_pts T pc.env p (.own 1) mv_new H_T.semInterp.resolvedTy.ty -∗
          H_T.hiOwnVal γt x_new mv_new -∗
          (if h : asz.bytesNat > 0 then
            alloc_alive_nat T id kind asz (.own q) (qp_nat_inv asz.bytesNat h) br.sz.bytesNat
           else emp) ={E}=∗
          (cellHiTyRelWithSem H_T cellSem br).shrHiPlace γt q p a γ_na u ∗
          cellLogicalAuth H_T γt a x_new ∗ NaPool γt F) := by
  unfold HiTyRel.shrHiPlace
  cases u with
  | tuple fs =>
    cases fs with
    | nil => simp only [cellHiTyRelWithSem, cellShrRel]; iintro ⟨⟨%hf, _⟩, _⟩; cases hf
    | cons f rest =>
      cases rest with
      | cons _ _ => simp only [cellHiTyRelWithSem, cellShrRel]; iintro ⟨⟨%hf, _⟩, _⟩; cases hf
      | nil =>
        cases f with
        | unsafeCellShr cid γ_sh =>
          dsimp only [cellHiTyRelWithSem, cellShrRel]
          iintro ⟨⟨⟨#Hcinv_na, Hown_na⟩, Hspl⟩, Hauth_l, Hpool⟩
          iunfold NaPool at Hpool
          ihave Hspl' := (br.shrPlace_iff γt q p (.tuple [.unsafeCellShr cid γ_sh])).mp $$ Hspl
          iunfold cellShrPlace at Hspl'
          icases Hspl' with ⟨%id, %off, %kind, %ba, %asz, %aal, %hpos_imp, Hpm, #Hinfo, Hal, #Hinv_pc, Hown_pc⟩
          unfold place_meta
          icases Hpm with ⟨%k', %ba', %asz', %aal', %sz', %al', %hp, #Hi'⟩
          ihave %heq := alloc_info_agree (T := T) id kind k' ba ba' asz asz' aal aal' $$ Hinfo Hi'
          obtain ⟨rfl, rfl, rfl, rfl⟩ := heq
          have hsz_eq : sz' = br.sz := by
            have h1 := hp.2.2.2.1; rw [br.hCellLay] at h1; cases h1; rfl
          have hal_eq : al' = br.al := by
            have h1 := hp.2.2.2.1; rw [br.hCellLay] at h1; cases h1; rfl
          subst sz'; subst al'
          imod (NaCInv.acc (p := γt.naPool) (E := E) (F := F) (N := unsyncN) (γ := γ_na) (q := q)
              (P := cellNaInvBody H_T γt a cid) hunsync_E hunsync_F) $$ Hcinv_na Hown_na Hpool with
            ⟨>Hbody, Hpool_diff, Hclose_na⟩
          iunfold cellNaInvBody at Hbody
          icases Hbody with ⟨%bs, Hpay⟩
          iunfold cellPayload at Hpay
          icases Hpay with ⟨%x_inv, %mv_in, %hdec, #Hval, Hfrag, _, Hcval⟩
          have hpcell_sub : ↑(pcellN .@ cid) ⊆ E :=
            CoPset.subseteq_trans (pcellN_cid_sub_pcellN cid) hsync_E
          imod (pcell_checkout (T := T) (E := E) (id := id) (off := off) (len := br.sz.bytesNat)
              (cid := cid) (γ_sh := γ_sh) (q := q) (bs := bs) hpcell_sub) $$
              Hinv_pc Hown_pc Hfrag with ⟨%hlen, Hslice, Hchk⟩
          have hlay_in : H_T.semInterp.resolvedTy.ty.layout? T = some (.Sized br.sz br.al) :=
            br.hInnerLay ▸ H_T.semInterp.tyWf.layout_eq
          have hlay_ret_in : H_T.semInterp.resolvedTy.ty.layout T = .ret (.Sized br.sz br.al) :=
            Ty.layout_eq_ret_of_layout? T H_T.semInterp.resolvedTy.ty (.Sized br.sz br.al) hlay_in
          icases cellLogical_agree_eq H_T γt a x mv_in $$ Hauth_l Hcval with ⟨Hghost_old, Hcval, #Hhi_l⟩
          have Hpts_in :
              alloc_info (T := T) id kind ba asz aal ∗
              val_valid T pc.env mv_in H_T.semInterp.resolvedTy.ty ∗
              alloc_slice_pts (T := T) id off (.own 1) bs ⊢@{IProp GF}
              place_pts T pc.env p (.own 1) mv_in H_T.semInterp.resolvedTy.ty := by
            iintro ⟨#Hi_in, #Hv_in, Hsl⟩
            unfold place_pts place_pts_raw
            iexists bs
            isplitr; · ipureintro; exact hdec
            isplitl [Hsl]
            · iexists id, kind, ba, asz, aal, off, br.sz, br.al
              isplitr; · ipureintro; exact ⟨hp.1, hp.2.1, hp.2.2.1, hlay_in, hlay_ret_in, hp.2.2.2.2.2, hlen⟩
              iframe Hi_in Hsl
            · iexact Hv_in
          ihave Hpts := Hpts_in $$ [Hslice]
          · isplitr; · iexact Hinfo
            isplitr; · iexact Hval
            iexact Hslice
          imodintro
          iexists id, kind, ba, asz, aal, mv_in
          isplitr; · ipureintro; exact ⟨hp.2.1, hpos_imp⟩
          isplitr; · iexact Hinfo
          isplitl [Hal]; · iexact Hal
          isplitl [Hpts]; · iexact Hpts
          isplitr; · iexact Hhi_l
          iintro %mv_new %x_new Hpts_new #Hhi_new Hal_new
          icases place_pts_decode T pc.env p (.own 1) mv_new H_T.semInterp.resolvedTy.ty $$ Hpts_new with
            ⟨%bs_new, %hdec_new, Hraw_new, #Hval_new⟩
          iunfold place_pts_raw at Hraw_new
          icases Hraw_new with ⟨%id2, %k2, %ba2, %asz2, %aal2, %off2, %sz2, %al2, %hp2, #Hi2, Hsl_new⟩
          have hid : id = id2 := by
            have h1 := hp.2.1; have h2 := hp2.2.1; rw [h1] at h2; cases h2; rfl
          subst hid
          ihave %heq2 := alloc_info_agree (T := T) id kind k2 ba ba2 asz asz2 aal aal2 $$ Hinfo Hi2
          obtain ⟨rfl, rfl, rfl, rfl⟩ := heq2
          have hoff : off = off2 := by
            cases off with | mk r1 => cases off2 with | mk r2 =>
            have hb1 : (r1 : Int) = p.ptr.thin_pointer.addr - ba := hp.2.2.1
            have hb2 : (r2 : Int) = p.ptr.thin_pointer.addr - ba := hp2.2.2.1
            congr 1; omega
          subst hoff
          have hsz2 : sz2 = br.sz := by
            have h1 := hp2.2.2.2.1; rw [hlay_in] at h1; cases h1; rfl
          have hlen_new : bs_new.length = br.sz.bytesNat := by rw [← hsz2]; exact hp2.2.2.2.2.2.2
          imod (pcell_checkin (T := T) (E := E) (id := id) (off := off) (len := br.sz.bytesNat)
              (cid := cid) (γ_sh := γ_sh) (q := q) (bs' := bs_new) hpcell_sub) $$
              Hinv_pc [] Hsl_new Hchk with ⟨Hfrag_new, Hown_pc'⟩
          · ipureintro; exact hlen_new
          unfold cellLogicalFrag
          imod (cell_ghost_update mv_new) $$ Hghost_old Hcval with ⟨Hghost_new, Hcval_new⟩
          imod Hclose_na $$ [Hfrag_new Hcval_new Hpool_diff] with ⟨Hown_na', Hpool'⟩
          · isplitr [Hpool_diff]
            · inext
              unfold cellNaInvBody cellPayload cellLogicalFrag
              iexists bs_new, x_new, mv_new
              isplitr; · ipureintro; exact hdec_new
              iframe Hval_new Hfrag_new Hhi_new Hcval_new
            · iexact Hpool_diff
          imodintro
          isplitr [Hghost_new Hpool']
          · isplitl [Hown_na']
            · isplitr; · iexact Hcinv_na
              iexact Hown_na'
            · iapply (br.shrPlace_iff γt q p (.tuple [.unsafeCellShr cid γ_sh])).mpr
              dsimp only [cellShrPlace]
              iexists id, off, kind, ba, asz, aal
              isplitr; · ipureintro; exact hpos_imp
              isplitr
              · unfold place_meta
                iexists kind, ba, asz, aal, br.sz, br.al
                isplitr; · ipureintro; exact hp
                iexact Hinfo
              isplitr; · iexact Hinfo
              isplitl [Hal_new]; · iexact Hal_new
              iframe Hinv_pc Hown_pc'
          · isplitr [Hpool']
            · unfold cellLogicalAuth
              iexists mv_new
              iframe Hghost_new Hhi_new
            · unfold NaPool; iexact Hpool'
        | _ => simp only [cellHiTyRelWithSem, cellShrRel]; iintro ⟨⟨%hf, _⟩, _⟩; cases hf
  | _ => simp only [cellHiTyRelWithSem, cellShrRel]; iintro ⟨⟨%hf, _⟩, _⟩; cases hf

/-- Operational `WPi` load rule for `Cell<T>::get` (`env.placeLoadLang p T_ty`) from
    `shrHiPlace ∗ cellLogicalAuth ∗ NaPool`. -/
theorem cell_get_placeLoad_wp_withSem [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF]
    (SpawnOblig : ThreadId → Thread (BasicMem T) → IProp GF)
    (TermPost : TerminationInfo → IProp GF) (tid : ThreadId)
    (H_T : HiTyRel T GF Eff pc) [HiCopy H_T]
    (cellSem : SemTyInterp T GF pc) (br : CellSemBridge pc H_T.semInterp cellSem)
    (γt : LLBCThreadId) (q : Qp) (p : MrPlace) (a : _root_.Aeneas.ITree.CellId)
    (γ_na : GName) (u : LLBCVal) (x : H_T.HiTy) {F : CoPset}
    (hunsync_F : ↑unsyncN ⊆ F) :
    (cellHiTyRelWithSem H_T cellSem br).shrHiPlace γt q p a γ_na u ∗
      cellLogicalAuth H_T γt a x ∗ NaPool γt F ⊢
      WPi (embedLangStep tid (pc.env.placeLoadLang p H_T.semInterp.resolvedTy.ty).run) @>
        langH T SpawnOblig TermPost; ⊤
        {{ res, H_T.hiOwnVal γt x res ∗
          (cellHiTyRelWithSem H_T cellSem br).shrHiPlace γt q p a γ_na u ∗
          cellLogicalAuth H_T γt a x ∗ NaPool γt F }} := by
  iintro H
  imod (cell_shrHiPlace_checkout_acc_withSem H_T cellSem br γt q p a γ_na u x
      (CoPset.subseteq_trans unsyncN_sub_syncN CoPset.subseteq_top)
      hunsync_F
      (CoPset.subseteq_trans pcellN_sub_syncN CoPset.subseteq_top)) $$ H with
    ⟨%id, %kind, %ba, %asz, %aal, %mv_in, _, _, Hal, Hpts, #Hhi, Hclose⟩
  icases H_T.hiOwnVal_acc_deref γt x mv_in $$ Hhi with ⟨Htok, _⟩
  ihave Hwp := iwp_placeLoad SpawnOblig TermPost tid pc.env p (.own 1) mv_in
    H_T.semInterp.resolvedTy.ty (H_T.hiDerefTok mv_in) H_T.semInterp.tyWf.ty_wf
    (H_T.hi_check_deref SpawnOblig ⊤ tid mv_in) $$ [Hpts Htok]
  · iframe Hpts Htok
  iapply wpi_fupd
  iapply (wpi_wand (PROP := IProp GF)) $$ Hwp
  iintro %res ⟨%hres, Hpts', _⟩
  subst hres
  imod Hclose $$ %res %x Hpts' Hhi Hal with ⟨Hshr', Hauth', Hpool'⟩
  imodintro
  iframe Hhi Hshr' Hauth' Hpool'

/-- Operational `WPi` store rule for `Cell<T>::set` (`env.placeStoreLang p mv_new T_ty`) from
    `shrHiPlace ∗ cellLogicalAuth ∗ NaPool`. -/
theorem cell_set_placeStore_wp_withSem (hwide : Target.WidePtrWf T)
    [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF]
    (SpawnOblig : ThreadId → Thread (BasicMem T) → IProp GF)
    (TermPost : TerminationInfo → IProp GF) (tid : ThreadId)
    (H_T : HiTyRel T GF Eff pc) [HiCopy H_T]
    (cellSem : SemTyInterp T GF pc) (br : CellSemBridge pc H_T.semInterp cellSem)
    (γt : LLBCThreadId) (q : Qp) (p : MrPlace) (a : _root_.Aeneas.ITree.CellId)
    (γ_na : GName) (u : LLBCVal) (x_old x_new : H_T.HiTy) (mv_new : MrValue)
    {F : CoPset} (hunsync_F : ↑unsyncN ⊆ F) :
    val_valid T pc.env mv_new H_T.semInterp.resolvedTy.ty ∗
      H_T.hiOwnVal γt x_new mv_new ∗
      (cellHiTyRelWithSem H_T cellSem br).shrHiPlace γt q p a γ_na u ∗
      cellLogicalAuth H_T γt a x_old ∗ NaPool γt F ⊢
      WPi (embedLangStep tid (pc.env.placeStoreLang p mv_new H_T.semInterp.resolvedTy.ty).run) @>
        langH T SpawnOblig TermPost; ⊤
        {{ fun () => iprop(
          (cellHiTyRelWithSem H_T cellSem br).shrHiPlace γt q p a γ_na u ∗
          cellLogicalAuth H_T γt a x_new ∗ NaPool γt F) }} := by
  iintro ⟨#Hval_new, #Hhi_new, H⟩
  imod (cell_shrHiPlace_checkout_acc_withSem H_T cellSem br γt q p a γ_na u x_old
      (CoPset.subseteq_trans unsyncN_sub_syncN CoPset.subseteq_top)
      hunsync_F
      (CoPset.subseteq_trans pcellN_sub_syncN CoPset.subseteq_top)) $$ H with
    ⟨%id, %kind, %ba, %asz, %aal, %mv_in, _, _, Hal, Hpts, _, Hclose⟩
  ihave Hwp := iwp_placeStore hwide SpawnOblig TermPost tid pc.env p mv_in mv_new
    H_T.semInterp.resolvedTy.ty H_T.semInterp.tyWf.ty_wf $$ [Hval_new Hpts]
  · iframe Hval_new Hpts
  iapply wpi_fupd
  iapply (wpi_wand (PROP := IProp GF)) $$ Hwp
  iintro %u' Hpts'; cases u'
  iapply Hclose $$ %mv_new %x_new Hpts' Hhi_new Hal

end CellOperationalHelpers

end CellHiTyRelSection

/-! ## Section 4: `Arc<T>` Layer-3 `SemTyInterp` & `ArcPtrBridge` -/

section ArcSemTyInterp

variable {T : Type} [Target T] {GF : BundledGFunctors} {hlc : HasLC}
  [InvGS_gen hlc GF] [BasicMemGS T GF] [LLBCBaseGS GF] {pc : ProgCtx T}

/-- Canonical `TupleHeadLayout` for a 1-pointer `Arc<T>` handle (`NonNull<ArcInner<T>>`). -/
@[reducible] def arcTupleHead (T : Type) [Target T] : TupleHeadLayout where
  «end» := Target.ptrSize T
  align := Target.ptrAlign T
  packed_align := none

/-- Canonical MiniRust `Ty` for `alloc::sync::Arc<T>` (thin raw pointer struct). -/
@[reducible] def arcTupleTy (T : Type) [Target T] : Ty :=
  .Tuple [(Size.ZERO, .Ptr (.Raw .None))] (arcTupleHead T) none

/-- Canonical Layer-3 `ResolvedTy` for `alloc::sync::Arc<T>`. -/
def arcTupleResolvedTy (T : Type) [Target T] : ResolvedTy where
  ty := arcTupleTy T
  pointee := {
    layout := .Sized (Target.ptrSize T) (Target.ptrAlign T)
    inhabited := true
    unsafe_cells := .Sized []
    freeze := true
    unpin := true
  }

theorem arcTupleResolvedTy_wf (pc : ProgCtx T) :
    LLBC.Poly.ResolvedTyWf T pc.env.prog (arcTupleResolvedTy T) := by
  have hraw := rawPtrResolvedTy_wf pc .None rfl
  have htwf := pc.polyTysWf.target_wf
  unfold LLBC.Poly.TargetBasicWf at htwf
  simp only [Bool.and_eq_true, beq_iff_eq] at htwf
  have hvptr : Target.validSize T (Target.ptrSize T) = true := htwf.1.1.2
  have hmod : (Target.ptrSize T).bytes % (Target.ptrAlign T).bytes = 0 := htwf.2
  have hmod_b : ((Target.ptrSize T).bytes % (Target.ptrAlign T).bytes == 0) = true :=
    beq_iff_eq.mpr hmod
  have hhead : (arcTupleHead T).headSizeAndAlign = (Target.ptrSize T, Target.ptrAlign T) := by
    simp only [TupleHeadLayout.headSizeAndAlign]
    exact congrArg (·, Target.ptrAlign T) (size_alignTo_self_of_mod hmod_b)
  have hwf_tup := tuple1_zero_wf_of_inner hraw.ty_wf hraw.layout_eq hvptr
  have hlay_tup : (arcTupleTy T).layout? T = some (.Sized (Target.ptrSize T) (Target.ptrAlign T)) := by
    simp [Ty.layout?, hhead]
  refine ⟨hwf_tup, hlay_tup, ?_, trivial⟩
  unfold PointeeInfo.checkWf UnsafeCellStrategy.checkWf LayoutStrategy.checkWf ensureWfPure
  have hle0 : Size.ZERO ≤ Target.ptrSize T := by cases Target.ptrSize T with | mk r => exact Nat.zero_le r
  simp only [arcTupleResolvedTy, UnsafeCellStrategy.checkCells, ensureWfPure, hvptr, hle0,
    List.forIn_nil, bind, Except.bind, Pure.pure, Except.pure, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
  rfl

private def arcTuplePred (pc : ProgCtx T) (v : LLBCVal) (mv : MrValue) : Prop :=
  ∃ ptr : MrThinPtr, v = .tuple [.rawPtr (ptr.widen none)] ∧
    mv = .Tuple [.Ptr (ptr.widen none)] ∧ RawPtrValid T pc.env .None (ptr.widen none)

omit [LLBCBaseGS GF] in
private theorem arcTuplePred_valid (pc : ProgCtx T) {v : LLBCVal} {mv : MrValue}
    (h : arcTuplePred pc v mv) : ⊢@{IProp GF} val_valid T pc.env mv (arcTupleResolvedTy T).ty := by
  rcases h with ⟨ptr, rfl, rfl, hvalid⟩
  dsimp only [arcTupleResolvedTy, arcTupleTy]
  refine (BI.pure_intro hvalid).trans ?_
  iintro %hv
  iapply (tuple1_zero_val_valid_iff pc.env (.Ptr (ptr.widen none)) (.Ptr (.Raw .None)) (arcTupleHead T)).mpr
  iapply (val_valid_rawPtr_iff (GF := GF) pc.env .None (ptr.widen none)).mpr
  ipureintro; exact hv

private theorem arcTuplePred_share (pc : ProgCtx T) {v : LLBCVal} {mv : MrValue}
    (h : arcTuplePred pc v mv) : ShareRel v v := by
  rcases h with ⟨ptr, rfl, rfl, _⟩
  exact ShareRel.tuple (.cons (.rawPtr (ptr.widen none)) .nil)

/-- Layer-3 semantic interpretation for the thin-pointer wrapper `arcTupleTy T`. -/
def arcTupleSemTyInterp (pc : ProgCtx T) : SemTyInterp T GF pc :=
  mkPrimSemTyInterp pc (arcTupleResolvedTy T) (arcTupleResolvedTy_wf pc) rfl
    (arcTuplePred pc) (arcTuplePred_valid pc) (arcTuplePred_share pc)

theorem arcTupleSemTyInterp_send (pc : ProgCtx T) :
    IsSemSend (arcTupleSemTyInterp (GF := GF) pc) :=
  mkPrimSemTyInterp_send pc _ _ _ _ (arcTuplePred_valid pc) (arcTuplePred_share pc)

theorem arcTupleSemTyInterp_sync (pc : ProgCtx T) :
    IsSemSync (arcTupleSemTyInterp (GF := GF) pc) :=
  mkPrimSemTyInterp_sync pc _ _ _ _ (arcTuplePred_valid pc) (arcTuplePred_share pc)

theorem arcTupleSemTyInterp_shrPlace_split_timeless (pc : ProgCtx T) (p : MrPlace) (u : LLBCVal) :
    ∃ (Spine : IProp GF) (Core : Qp → IProp GF),
      Persistent (PROP := IProp GF) Spine ∧ Fractional (PROP := IProp GF) Core ∧
      (∀ q, Timeless (PROP := IProp GF) (Core q)) ∧
      (∀ γt q, (arcTupleSemTyInterp (GF := GF) pc).shrPlace γt q p u ⊣⊢@{IProp GF} Spine ∗ Core q) :=
  mkPrimSemTyInterp_shrPlace_split_timeless pc _ _ _ _ (arcTuplePred_valid pc) (arcTuplePred_share pc) p u

/-- Bridge packaging any Layer-3 `arcSem : SemTyInterp T GF pc` representing a thin raw
    pointer (either `arcTupleSemTyInterp` or `evalPolyTySem` for Charon `Arc<T, Global>`). -/
structure ArcPtrBridge (pc : ProgCtx T) (arcSem : SemTyInterp T GF pc) where
  mkVal : MrThinPtr → LLBCVal
  mkMrVal : MrThinPtr → MrValue
  mkVal_inj : Function.Injective mkVal
  mkVal_wf : ∀ ptr,
    (mkVal ptr).isUnshared = true ∧ (mkVal ptr).hasNoLoans = true ∧
    (mkVal ptr).hasNoBot = true ∧ (mkVal ptr).hasNoOuterAdt = true ∧
    (mkVal ptr).hasNoOuterUnsafeCell = true ∧ (mkVal ptr).isDeepFreezeVal = true
  noSafePtrs : arcSem.resolvedTy.ty.hasNoSafePtrs = true
  zeroShareSteps : ∀ v, arcSem.shareSteps v = 0 ∧ arcSem.unshareSteps v = 0
  unshareMask_empty : ∀ u, arcSem.unshareMask u = ∅
  concretizes_iff : ∀ v mv,
    arcSem.concretizes v mv ⊣⊢@{IProp GF}
      ⌜∃ ptr : MrThinPtr, v = mkVal ptr ∧ mv = mkMrVal ptr ∧
        RawPtrValid T pc.env .None (ptr.widen none)⌝
  ownNoAddr_iff : ∀ γt v,
    arcSem.ownNoAddr γt v ⊣⊢@{IProp GF}
      ⌜∃ ptr : MrThinPtr, v = mkVal ptr ∧ RawPtrValid T pc.env .None (ptr.widen none)⌝

/-- Direct `ArcPtrBridge` for `arcTupleSemTyInterp pc`. -/
def arcPtrBridge_direct (pc : ProgCtx T) : ArcPtrBridge pc (arcTupleSemTyInterp (GF := GF) pc) where
  mkVal ptr := .tuple [.rawPtr (ptr.widen none)]
  mkMrVal ptr := .Tuple [.Ptr (ptr.widen none)]
  mkVal_inj ptr₁ ptr₂ h := by
    injection h with h1; injection h1 with h2
    cases ptr₁; cases ptr₂; simp only [ThinPointer.widen] at h2; cases h2; rfl
  mkVal_wf ptr := by simp [LLBCVal.hasNoOuterAdt, LLBCVal.hasNoOuterUnsafeCell, LLBCVal.isDeepFreezeVal]
  noSafePtrs := by
    unfold arcTupleSemTyInterp; dsimp only [mkPrimSemTyInterp, arcTupleResolvedTy, arcTupleTy]
    simp [Ty.hasNoSafePtrs, Ty.hasNoSafePtrsFields, PtrType.safePointee]
  zeroShareSteps _ := ⟨rfl, rfl⟩
  unshareMask_empty _ := rfl
  concretizes_iff _ _ := .rfl
  ownNoAddr_iff _ _ := by
    unfold arcTupleSemTyInterp; dsimp only [mkPrimSemTyInterp, arcTuplePred]
    isplit
    · iintro ⟨%mv, %ptr, %hv, _, %hvalid⟩; ipureintro; exact ⟨ptr, hv, hvalid⟩
    · iintro ⟨%ptr, %hv, %hvalid⟩; ipureintro; exact ⟨.Tuple [.Ptr (ptr.widen none)], ptr, hv, rfl, hvalid⟩

end ArcSemTyInterp

/-! ## Section 5: Pure-Erased `Arc<T>` Layer-2 `arcHiTyRel` (`D6`, Option 2) & `M72` Helpers -/

section ArcHiTyRelSection

variable {T : Type} [Target T] {GF : BundledGFunctors} {hlc : HasLC}
  [InvGS_gen hlc GF] [BasicMemGS T GF] [LLBCBaseGS GF] [A : ArcLibGS GF]
  {Eff : _root_.ITree.Effect.{0}} {pc : ProgCtx T}

/-- Sub-namespace for `Arc<T>` control-block invariants (`⊆ libSyncN ⊆ syncN`). -/
def arcHiInvN (γ : GName) : Namespace := (libSyncN .@ "arcHi") .@ γ

/-- Shared namespace for `&Arc<T>` cancelable fragment invariants (`⊆ libSyncN ⊆ syncN`). -/
def arcShrInvN : Namespace := libSyncN .@ "arcShr"

theorem arcHiInvN_sub_libSyncN (γ : GName) : (↑(arcHiInvN γ) : CoPset) ⊆ ↑libSyncN :=
  CoPset.subseteq_trans (nclose_subseteq (libSyncN .@ "arcHi") γ) (nclose_subseteq libSyncN "arcHi")

theorem arcShrInvN_sub_libSyncN : (↑arcShrInvN : CoPset) ⊆ ↑libSyncN :=
  nclose_subseteq _ _

theorem arcShrInvN_sub_syncN : (↑arcShrInvN : CoPset) ⊆ ↑syncN :=
  CoPset.subseteq_trans arcShrInvN_sub_libSyncN libSyncN_sub_syncN

theorem arcHiInvN_disj_arcShrInvN (γ : GName) : ↑(arcHiInvN γ) ## (↑arcShrInvN : CoPset) := by
  have h : (↑(libSyncN .@ "arcHi") : CoPset) ## (↑(libSyncN .@ "arcShr") : CoPset) :=
    ndot_ne_disjoint libSyncN (by decide)
  exact ndot_preserve_disjoint_l γ h

private abbrev ArcHiCountAuth := Auth (Option (PosNat × Qp))
private abbrev ArcHiCapAuth := Auth ArcNat
private abbrev arcPosOne : PosNat := ⟨1, Nat.zero_lt_one⟩
private abbrev arcPosTwo : PosNat := ⟨2, by decide⟩

private def arcHiAuthElem (n : PosNat) (q_live : Qp) : ArcGhostF.ap (IProp GF) :=
  ((Auth.auth (.own 1) (some (n, q_live)) : ArcHiCountAuth), (UORA.unit : ArcHiCapAuth), none)

private def arcHiZeroElem : ArcGhostF.ap (IProp GF) :=
  ((Auth.auth (.own 1) none : ArcHiCountAuth), (UORA.unit : ArcHiCapAuth), none)

private def arcHiFragElem (q : Qp) : ArcGhostF.ap (IProp GF) :=
  ((Auth.frag (some (arcPosOne, q)) : ArcHiCountAuth), (UORA.unit : ArcHiCapAuth), none)

/-- Authoritative live refcount `n > 0` and sum of live handle shares `q_live` in `ArcLibGS`. -/
def arcHiAuthPos (γ : GName) (n : PosNat) (q_live : Qp) : IProp GF :=
  iOwn (E := A.arcElem) γ (arcHiAuthElem n q_live)

/-- Authoritative deallocated state token (`n = 0`) in `ArcLibGS`. -/
def arcHiAuthZero (γ : GName) : IProp GF :=
  iOwn (E := A.arcElem) γ arcHiZeroElem

/-- Per-handle fragment proving `n ≥ 1` and owning share `q` of `q_live` in `ArcLibGS`. -/
def arcHiFrag (γ : GName) (q : Qp) : IProp GF :=
  iOwn (E := A.arcElem) γ (arcHiFragElem q)

instance instTimelessArcHiAuthPos (γ : GName) (n : PosNat) (q : Qp) :
    Timeless (PROP := IProp GF) (arcHiAuthPos γ n q) := by
  unfold arcHiAuthPos; infer_instance

instance instTimelessArcHiAuthZero (γ : GName) :
    Timeless (PROP := IProp GF) (arcHiAuthZero γ) := by
  unfold arcHiAuthZero; infer_instance

instance instTimelessArcHiFrag (γ : GName) (q : Qp) :
    Timeless (PROP := IProp GF) (arcHiFrag γ q) := by
  unfold arcHiFrag; infer_instance

omit [LLBCBaseGS GF] in
theorem arcHiAuthZero_frag_false {γ : GName} {q : Qp} :
    ⊢@{IProp GF} arcHiAuthZero (GF := GF) γ -∗ arcHiFrag γ q -∗ False := by
  unfold arcHiAuthZero arcHiFrag arcHiZeroElem arcHiFragElem
  iintro Hz Hf; icombine Hz Hf as H; ihave %hv := iOwn_cmraValid $$ H; iexfalso; ipureintro
  rcases Auth.auth_both_valid_discrete.mp hv.1 with ⟨⟨c, hc⟩, _⟩
  cases c <;> cases hc

omit [LLBCBaseGS GF] in
theorem arcHi_ghost_alloc_half :
    ⊢@{IProp GF} |==> ∃ γ : GName,
      arcHiAuthPos (GF := GF) γ arcPosOne (1 : Qp).half ∗
      arcHiFrag (GF := GF) γ (1 : Qp).half := by
  have hle_half : (1 : Qp).half.val ≤ 1 := by
    have h := Qp.half_add_half 1
    have h2 : (1 : Qp).half.val + (1 : Qp).half.val = 1 := congrArg Subtype.val h
    have hp := (1 : Qp).half.2
    grind
  have hv1 : ✓ ((Auth.auth (.own 1) (some (arcPosOne, (1 : Qp).half)) : ArcHiCountAuth) •
      Auth.frag (some (arcPosOne, (1 : Qp).half))) :=
    Auth.auth_both_valid_2 ⟨trivial, hle_half⟩ (ORA.inc_refl _)
  have hunit2 : (UORA.unit : ArcHiCapAuth) • (UORA.unit : ArcHiCapAuth) = (UORA.unit : ArcHiCapAuth) :=
    UORA.unit_left_id
  have hv_unit : ✓ ((UORA.unit : ArcHiCapAuth) • (UORA.unit : ArcHiCapAuth)) := by
    rw [hunit2]; exact UORA.unit_valid
  have hv : ✓ (arcHiAuthElem (GF := GF) arcPosOne (1 : Qp).half •
      arcHiFragElem (GF := GF) (1 : Qp).half) :=
    ⟨hv1, hv_unit, trivial⟩
  imod iOwn_alloc (E := A.arcElem) _ hv with ⟨%γ, Hown⟩
  imodintro; iexists γ; unfold arcHiAuthPos arcHiFrag
  iapply iOwn_op.mp; iexact Hown

omit [LLBCBaseGS GF] in
private theorem arcHi_clone_mint_upd {γ : GName} {n : PosNat} {q_live q_h q_new : Qp}
    (hv_sum : (q_live + q_new).val ≤ 1) :
    ⊢@{IProp GF} arcHiAuthPos (GF := GF) γ n q_live -∗ arcHiFrag γ q_h ==∗
      arcHiAuthPos γ ⟨n.val + 1, Nat.succ_pos n.val⟩ (q_live + q_new) ∗
      arcHiFrag γ q_h ∗ arcHiFrag γ q_new := by
  unfold arcHiAuthPos arcHiFrag
  iintro Ha Hf
  have hloc :
      (some (n, q_live), some (arcPosOne, q_h)) ~l~>
        (some (⟨n.val + 1, Nat.succ_pos n.val⟩, q_live + q_new), some (arcPosTwo, q_h + q_new)) := by
    intro _ mz _ hn
    replace hn : some (n, q_live) = some (arcPosOne, q_h) •? mz := OFE.discrete hn
    cases mz with
    | none =>
      cases hn
      exact ⟨⟨trivial, hv_sum⟩, OFE.Dist.of_eq (congrArg some (Prod.ext (by ext; rfl) rfl))⟩
    | some z =>
      cases z with
      | none =>
        cases hn
        exact ⟨⟨trivial, hv_sum⟩, OFE.Dist.of_eq (congrArg some (Prod.ext (by ext; rfl) rfl))⟩
      | some c =>
        cases hn
        refine ⟨⟨trivial, hv_sum⟩, OFE.Dist.of_eq (congrArg some (Prod.ext ?_ ?_))⟩
        · ext; change (arcPosOne.val + c.1.val) + 1 = arcPosTwo.val + c.1.val
          have hp1 : arcPosOne.val = 1 := rfl; have hp2 : arcPosTwo.val = 2 := rfl; omega
        · exact Subtype.ext (by change q_h.val + c.2.val + q_new.val = q_h.val + q_new.val + c.2.val; grind)
  have hupd1 :
      ((Auth.auth (.own 1) (some (n, q_live)) : ArcHiCountAuth) • Auth.frag (some (arcPosOne, q_h))) ~~>
      ((Auth.auth (.own 1) (some (⟨n.val + 1, Nat.succ_pos n.val⟩, q_live + q_new)) : ArcHiCountAuth) •
        Auth.frag (some (arcPosTwo, q_h + q_new))) := Auth.auth_update hloc
  have hunit2 : (UORA.unit : ArcHiCapAuth) = (UORA.unit : ArcHiCapAuth) • (UORA.unit : ArcHiCapAuth) :=
    UORA.unit_left_id.symm
  have hupd :
      (arcHiAuthElem (GF := GF) n q_live • arcHiFragElem (GF := GF) q_h) ~~>
      (arcHiAuthElem (GF := GF) ⟨n.val + 1, Nat.succ_pos n.val⟩ (q_live + q_new) •
        ((Auth.frag (some (arcPosTwo, q_h + q_new)) : ArcHiCountAuth), (UORA.unit : ArcHiCapAuth), none)) :=
    Update.prod _ hupd1 (Update.prod _ .id .id)
  imod (iOwn_update_op (E := A.arcElem) (γ := γ) hupd) $$ [Ha Hf] with H'
  · iframe
  imodintro
  icases iOwn_op.mp $$ H' with ⟨Ha', Hf2⟩
  have hfrag_eq :
      (((Auth.frag (some (arcPosTwo, q_h + q_new)) : ArcHiCountAuth), (UORA.unit : ArcHiCapAuth),
          (none : Option (Agree (DiscreteO MrValue)))) : ArcGhostF.ap (IProp GF)) =
      arcHiFragElem (GF := GF) q_h • arcHiFragElem (GF := GF) q_new := by
    have hop : (some (arcPosTwo, q_h + q_new) : Option (PosNat × Qp)) =
        some (arcPosOne, q_h) • some (arcPosOne, q_new) :=
      congrArg some (Prod.ext (by ext; rfl) rfl)
    refine Prod.ext ?_ (Prod.ext hunit2 rfl)
    exact (congrArg Auth.frag hop).trans Auth.frag_op
  rw [hfrag_eq]
  icases iOwn_op.mp $$ Hf2 with ⟨Hf_a, Hf_b⟩
  iframe

omit [LLBCBaseGS GF] in
private theorem arcHi_drop_gt1_upd {γ : GName} {n : PosNat} {q_live q_h : Qp} (hgt : 1 < n.val) :
    ⊢@{IProp GF} arcHiAuthPos (GF := GF) γ n q_live -∗ arcHiFrag γ q_h ==∗
      ∃ q_rem : Qp, ⌜q_live = q_h + q_rem⌝ ∗
        arcHiAuthPos γ ⟨n.val - 1, Nat.sub_pos_of_lt hgt⟩ q_rem := by
  unfold arcHiAuthPos arcHiFrag
  iintro Ha Hf; icombine Ha Hf as Hcomb; ihave %hv := iOwn_cmraValid $$ Hcomb
  have hv1 : ✓ ((Auth.auth (.own 1) (some (n, q_live)) : ArcHiCountAuth) •
      (Auth.frag (some (arcPosOne, q_h)) : ArcHiCountAuth)) := hv.1
  have ⟨⟨c, hc⟩, hv_auth⟩ := Auth.auth_both_valid_discrete.mp hv1
  have hq_rem : ∃ q_rem : Qp, q_live = q_h + q_rem := by
    cases c with
    | none => cases hc; have hp1 : arcPosOne.val = 1 := rfl; omega
    | some p => cases hc; exact ⟨p.2, rfl⟩
  obtain ⟨q_rem, hq_eq⟩ := hq_rem
  have hloc :
      (some (n, q_live), some (arcPosOne, q_h)) ~l~>
        (some (⟨n.val - 1, Nat.sub_pos_of_lt hgt⟩, q_rem), (none : Option (PosNat × Qp))) := by
    intro _ mz _ hn
    replace hn : some (n, q_live) = some (arcPosOne, q_h) •? mz := OFE.discrete hn
    have hqv : q_rem.val ≤ 1 := by
      have hqv' : q_live.val ≤ 1 := hv_auth.2; rw [hq_eq] at hqv'
      have := q_h.2; have := q_rem.2; simp [Qp.val_add] at hqv'; grind
    have hp1 : arcPosOne.val = 1 := rfl
    cases mz with
    | none => cases hn; omega
    | some z =>
      cases z with
      | none => cases hn; omega
      | some p =>
        cases hn
        refine ⟨⟨trivial, hqv⟩, OFE.Dist.of_eq (congrArg some (Prod.ext ?_ ?_))⟩
        · ext; change (arcPosOne.val + p.1.val) - 1 = p.1.val; omega
        · exact Subtype.ext (Rat.add_left_cancel q_h.val (congrArg Subtype.val hq_eq.symm))
  have hupd1 :
      ((Auth.auth (.own 1) (some (n, q_live)) : ArcHiCountAuth) • Auth.frag (some (arcPosOne, q_h))) ~~>
      (Auth.auth (.own 1) (some (⟨n.val - 1, Nat.sub_pos_of_lt hgt⟩, q_rem)) : ArcHiCountAuth) :=
    Auth.auth_update_dealloc hloc
  have hupd2 : ((UORA.unit : ArcHiCapAuth) • (UORA.unit : ArcHiCapAuth)) ~~> (UORA.unit : ArcHiCapAuth) :=
    (UORA.unit_left_id (α := ArcHiCapAuth) (x := UORA.unit)) ▸ .id
  have hupd :
      (arcHiAuthElem (GF := GF) n q_live • arcHiFragElem (GF := GF) q_h) ~~>
      arcHiAuthElem (GF := GF) ⟨n.val - 1, Nat.sub_pos_of_lt hgt⟩ q_rem :=
    Update.prod _ hupd1 (Update.prod _ hupd2 .id)
  imod (iOwn_update (E := A.arcElem) (γ := γ) hupd) $$ Hcomb with Ha'
  imodintro; iexists q_rem; isplitr; · ipureintro; exact hq_eq
  iexact Ha'

omit [LLBCBaseGS GF] in
private theorem arcHi_drop_eq1_upd {γ : GName} {n : PosNat} {q_live q_h : Qp} (heq1 : n.val = 1) :
    ⊢@{IProp GF} arcHiAuthPos (GF := GF) γ n q_live -∗ arcHiFrag γ q_h ==∗
      ⌜q_h = q_live⌝ ∗ arcHiAuthZero γ := by
  unfold arcHiAuthPos arcHiFrag arcHiAuthZero
  iintro Ha Hf; icombine Ha Hf as Hcomb; ihave %hv := iOwn_cmraValid $$ Hcomb
  have hv1 : ✓ ((Auth.auth (.own 1) (some (n, q_live)) : ArcHiCountAuth) •
      (Auth.frag (some (arcPosOne, q_h)) : ArcHiCountAuth)) := hv.1
  have ⟨⟨c, hc⟩, _⟩ := Auth.auth_both_valid_discrete.mp hv1
  have hp1 : arcPosOne.val = 1 := rfl
  have hq_eq : q_h = q_live := by
    cases c with
    | none => cases hc; rfl
    | some p => cases hc; have := p.1.pos; change (arcPosOne.val + p.1.val) = 1 at heq1; omega
  have hloc :
      (some (n, q_live), some (arcPosOne, q_h)) ~l~>
        ((none : Option (PosNat × Qp)), (none : Option (PosNat × Qp))) := by
    intro _ mz _ hn
    replace hn : some (n, q_live) = some (arcPosOne, q_h) •? mz := OFE.discrete hn
    cases mz with
    | none => exact ⟨trivial, OFE.Dist.of_eq rfl⟩
    | some z =>
      cases z with
      | none => exact ⟨trivial, OFE.Dist.of_eq rfl⟩
      | some p => cases hn; have := p.1.pos; change (arcPosOne.val + p.1.val) = 1 at heq1; omega
  have hupd1 :
      ((Auth.auth (.own 1) (some (n, q_live)) : ArcHiCountAuth) • Auth.frag (some (arcPosOne, q_h))) ~~>
      (Auth.auth (.own 1) (none : Option (PosNat × Qp)) : ArcHiCountAuth) :=
    Auth.auth_update_dealloc hloc
  have hupd2 : ((UORA.unit : ArcHiCapAuth) • (UORA.unit : ArcHiCapAuth)) ~~> (UORA.unit : ArcHiCapAuth) :=
    (UORA.unit_left_id (α := ArcHiCapAuth) (x := UORA.unit)) ▸ .id
  have hupd :
      (arcHiAuthElem (GF := GF) n q_live • arcHiFragElem (GF := GF) q_h) ~~>
      arcHiZeroElem (GF := GF) :=
    Update.prod _ hupd1 (Update.prod _ hupd2 .id)
  imod (iOwn_update (E := A.arcElem) (γ := γ) hupd) $$ Hcomb with Hz
  imodintro; isplitr; · ipureintro; exact hq_eq
  iexact Hz

/-- Vault decomposition for `H_T.shrHiPlace`: splits into persistent `Spine` and `Timeless`
    fractional `Core` whenever `HiSync H_T` holds, and keeps `H_T.shrHiPlace` intact otherwise. -/
structure ArcVaultPack (T : Type) [Target T] (GF : BundledGFunctors) {hlc : HasLC}
    [InvGS_gen hlc GF] [BasicMemGS T GF] [LLBCBaseGS GF]
    {Eff : _root_.ITree.Effect.{0}} {pc : ProgCtx T}
    (H_T : HiTyRel T GF Eff pc) (p : MrPlace) (x : H_T.HiTy) (w_in : H_T.ShrWit) (u_in : LLBCVal) where
  Spine : LLBCThreadId → IProp GF
  Core : LLBCThreadId → Qp → IProp GF
  spine_persistent : ∀ γt, Persistent (PROP := IProp GF) (Spine γt)
  core_fractional : ∀ γt, Fractional (PROP := IProp GF) (Core γt)
  is_sync : Bool
  core_timeless : is_sync = true → ∀ γt q, Timeless (PROP := IProp GF) (Core γt q)
  spine_sync : is_sync = true → ∀ γt₁ γt₂, Spine γt₁ ⊣⊢@{IProp GF} Spine γt₂
  core_sync : is_sync = true → ∀ γt₁ γt₂ q, Core γt₁ q ⊣⊢@{IProp GF} Core γt₂ q
  eqv : ∀ γt q, H_T.shrHiPlace γt q p x w_in u_in ⊣⊢@{IProp GF} Spine γt ∗ Core γt q

noncomputable def mkArcVaultPack (H_T : HiTyRel T GF Eff pc)
    (p : MrPlace) (x : H_T.HiTy) (w_in : H_T.ShrWit) (u_in : LLBCVal) :
    ArcVaultPack T GF H_T p x w_in u_in := by
  classical
  exact if hs : HiSync H_T then
    let ex := @HiSync.shrHiPlace_split_timeless T _ GF hlc _ _ _ Eff pc H_T hs p x w_in u_in
    { Spine := fun _ => Classical.choose ex
      Core := fun _ => Classical.choose (Classical.choose_spec ex)
      spine_persistent := fun _ => (Classical.choose_spec (Classical.choose_spec ex)).1
      core_fractional := fun _ => (Classical.choose_spec (Classical.choose_spec ex)).2.1
      is_sync := true
      core_timeless := fun _ _ q => (Classical.choose_spec (Classical.choose_spec ex)).2.2.1 q
      spine_sync := fun _ _ _ => .rfl
      core_sync := fun _ _ _ _ => .rfl
      eqv := fun γt q => (Classical.choose_spec (Classical.choose_spec ex)).2.2.2 γt q }
  else
    { Spine := fun _ => iprop(emp)
      Core := fun γt q => H_T.shrHiPlace γt q p x w_in u_in
      spine_persistent := fun _ => inferInstance
      core_fractional := fun γt => H_T.shrHiPlace_fractional γt p x w_in u_in
      is_sync := false
      core_timeless := fun h => by cases h
      spine_sync := fun h => by cases h
      core_sync := fun h => by cases h
      eqv := fun _ _ => BI.emp_sep.symm }

/-- Explicit shared witness for `&Arc<T>` so `arcShrRel` is 100% `Fractional` in `q`. -/
structure ArcShrWit (W_T : Type) where
  ptr : MrThinPtr
  id : AllocId
  γ : GName
  γt_orig : LLBCThreadId
  γ_sh : GName
  q_arc : Qp
  w_in : W_T
  u_in : LLBCVal

/-- Timeless-when-`HiSync` live control-block core for `Arc<T>` (`q_live + q_vault = 1`). -/
noncomputable def arcHiInvLiveCore (H_T : HiTyRel T GF Eff pc) (L : ArcInnerLayout T)
    (ptr : MrThinPtr) (id : AllocId) (γ : GName) (γt_orig : LLBCThreadId)
    (x : H_T.HiTy) (w_in : H_T.ShrWit) (u_in : LLBCVal)
    (n : PosNat) (q_live q_vault : Qp) : IProp GF :=
  let pack := mkArcVaultPack H_T (L.dataPlace ptr) x w_in u_in
  iprop(⌜q_live + q_vault = 1 ∧ (IntType.usizeTy T).canRepresent (Int.ofNat n.val) = true⌝ ∗
    arcHiAuthPos (GF := GF) γ n q_live ∗
    live_place_pts T pc.env (L.countPlace ptr) (.own 1) (.Int (Int.ofNat n.val))
      (.Int (IntType.usizeTy T)) ∗
    stackSlotTok T id .Heap ptr.addr L.innerSize L.innerAlign ∗
    place_meta T (L.innerPlace ptr) L.innerTy id Size.ZERO ∗
    ([∗list] g ∈ tuplePaddingGaps T L.headLay L.sizedFields,
      ∃ pad_bs : List ByteVal, ⌜pad_bs.length = g.2.bytesNat⌝ ∗
        live_slice_pts (T := T) id g.1 (.own 1) pad_bs) ∗
    pack.Core γt_orig q_vault)

/-- Control-block invariant body for `Arc<T>`. -/
noncomputable def arcHiInvBody (H_T : HiTyRel T GF Eff pc) (L : ArcInnerLayout T)
    (ptr : MrThinPtr) (id : AllocId) (γ : GName) (γt_orig : LLBCThreadId)
    (x : H_T.HiTy) (w_in : H_T.ShrWit) (u_in : LLBCVal) : IProp GF :=
  iprop((∃ (n : PosNat) (q_live q_vault : Qp),
      arcHiInvLiveCore H_T L ptr id γ γt_orig x w_in u_in n q_live q_vault) ∨
    arcHiAuthZero (GF := GF) γ)

/-- Persistent `Arc<T>` control-block invariant. -/
noncomputable def arcHiInv (H_T : HiTyRel T GF Eff pc) (L : ArcInnerLayout T)
    (ptr : MrThinPtr) (id : AllocId) (γ : GName) (γt_orig : LLBCThreadId)
    (x : H_T.HiTy) (w_in : H_T.ShrWit) (u_in : LLBCVal) : IProp GF :=
  let pack := mkArcVaultPack H_T (L.dataPlace ptr) x w_in u_in
  iprop(⌜ptr.provenance = some (id, ()) ∧
      0 < ptr.addr ∧
      L.innerAlign.isAligned ptr.addr = true ∧
      SpecInt.inBounds (ptr.addr + L.innerSize.bytes) .Unsigned (Target.ptrSize T) = true ∧
      L.innerTy.Wf T pc.env.prog ∧
      (∀ f ∈ L.sizedFields, ∀ fsz fal, f.2.layout? T = some (.Sized fsz fal) →
        fal.isAligned (ptr.addr + f.1.bytes) = true)⌝ ∗
    pack.Spine γt_orig ∗
    inv (arcHiInvN γ) (arcHiInvBody H_T L ptr id γ γt_orig x w_in u_in))

instance instPersistentArcHiInv (H_T : HiTyRel T GF Eff pc) (L : ArcInnerLayout T)
    (ptr : MrThinPtr) (id : AllocId) (γ : GName) (γt_orig : LLBCThreadId)
    (x : H_T.HiTy) (w_in : H_T.ShrWit) (u_in : LLBCVal) :
    Persistent (PROP := IProp GF) (arcHiInv H_T L ptr id γ γt_orig x w_in u_in) := by
  unfold arcHiInv
  haveI := (mkArcVaultPack H_T (L.dataPlace ptr) x w_in u_in).spine_persistent γt_orig
  infer_instance

/-- Layer-2 `ownRel` for `Arc<T>` (Option 2 `D6`: pure erasure `HiTy := H_T.HiTy`, no `arcCredit`). -/
noncomputable def arcOwnRel (H_T : HiTyRel T GF Eff pc) (L : ArcInnerLayout T)
    (arcSem : SemTyInterp T GF pc) (br : ArcPtrBridge pc arcSem)
    (γt : LLBCThreadId) (x : H_T.HiTy) (v : LLBCVal) : IProp GF :=
  iprop(∃ (ptr : MrThinPtr) (id : AllocId) (γ : GName) (γt_orig : LLBCThreadId)
      (q_arc : Qp) (w_in : H_T.ShrWit) (u_in : LLBCVal),
    ⌜v = br.mkVal ptr ∧ RawPtrValid T pc.env .None (ptr.widen none) ∧
      ((mkArcVaultPack H_T (L.dataPlace ptr) x w_in u_in).is_sync = true ∨ γt = γt_orig)⌝ ∗
    arcHiInv H_T L ptr id γ γt_orig x w_in u_in ∗
    arcHiFrag (GF := GF) γ q_arc ∗
    H_T.shrHiPlace γt q_arc (L.dataPlace ptr) x w_in u_in)

/-- Layer-2 `shrRel` for `&Arc<T>`, `Fractional` in `q` via explicit `w : ArcShrWit`. -/
noncomputable def arcShrRel (H_T : HiTyRel T GF Eff pc) (L : ArcInnerLayout T)
    (arcSem : SemTyInterp T GF pc) (br : ArcPtrBridge pc arcSem)
    (γt : LLBCThreadId) (q : Qp) (x : H_T.HiTy) (w : ArcShrWit H_T.ShrWit) (u : LLBCVal) : IProp GF :=
  iprop(⌜u = br.mkVal w.ptr ∧ RawPtrValid T pc.env .None (w.ptr.widen none) ∧
      ((mkArcVaultPack H_T (L.dataPlace w.ptr) x w.w_in w.u_in).is_sync = true ∨ γt = w.γt_orig)⌝ ∗
    arcHiInv H_T L w.ptr w.id w.γ w.γt_orig x w.w_in w.u_in ∗
    CancelableInvariant.cinv arcShrInvN w.γ_sh (arcHiFrag (GF := GF) w.γ w.q_arc) ∗
    CancelableInvariant.own w.γ_sh q ∗
    H_T.shrHiPlace γt (q * w.q_arc) (L.dataPlace w.ptr) x w.w_in w.u_in)

private theorem arcShrRel_fractional (H_T : HiTyRel T GF Eff pc) (L : ArcInnerLayout T)
    (arcSem : SemTyInterp T GF pc) (br : ArcPtrBridge pc arcSem)
    (γt : LLBCThreadId) (x : H_T.HiTy) (w : ArcShrWit H_T.ShrWit) (u : LLBCVal) :
    Fractional (PROP := IProp GF) (fun q => arcShrRel H_T L arcSem br γt q x w u) := by
  constructor; intro q₁ q₂; unfold arcShrRel
  have hmul : (q₁ + q₂) * w.q_arc = q₁ * w.q_arc + q₂ * w.q_arc :=
    Subtype.ext (Rat.add_mul q₁.val q₂.val w.q_arc.val)
  isplit
  · iintro ⟨%hp, #Hinv, #Hcinv, Hown, Hshr⟩
    icases (CancelableInvariant.instFractionalOwn w.γ_sh).fractional q₁ q₂ |>.mp $$ Hown with ⟨Ho1, Ho2⟩
    have hsp := H_T.shrHiPlace_split γt (q₁ * w.q_arc) (q₂ * w.q_arc) (L.dataPlace w.ptr) x w.w_in w.u_in
    rw [← hmul] at hsp
    icases hsp.mp $$ Hshr with ⟨Hs1, Hs2⟩
    isplitl [Ho1 Hs1]
    · isplitr; · ipureintro; exact hp
      iframe Hinv Hcinv Ho1 Hs1
    · isplitr; · ipureintro; exact hp
      iframe Hinv Hcinv Ho2 Hs2
  · iintro ⟨⟨%hp, #Hinv, #Hcinv, Ho1, Hs1⟩, ⟨_, _, _, Ho2, Hs2⟩⟩
    isplitr; · ipureintro; exact hp
    isplitr; · iexact Hinv
    isplitr; · iexact Hcinv
    isplitl [Ho1 Ho2]
    · iapply (CancelableInvariant.instFractionalOwn w.γ_sh).fractional q₁ q₂ |>.mpr; iframe Ho1 Ho2
    · rw [hmul]
      iapply (H_T.shrHiPlace_split γt (q₁ * w.q_arc) (q₂ * w.q_arc) (L.dataPlace w.ptr) x w.w_in w.u_in).mpr
      iframe Hs1 Hs2

/-- Generic Layer-2 `Arc<T>` `HiTyRel` combinator over any `ArcPtrBridge` (`D6` pure erasure). -/
noncomputable def arcHiTyRelWithSem (H_T : HiTyRel T GF Eff pc) (L : ArcInnerLayout T)
    (arcSem : SemTyInterp T GF pc) (br : ArcPtrBridge pc arcSem) : HiTyRel T GF Eff pc :=
  letI := H_T.inh
  mkNoSafePtrHiTyRel H_T.HiTy (ArcShrWit H_T.ShrWit) arcSem br.zeroShareSteps br.noSafePtrs
    (arcOwnRel H_T L arcSem br) (arcShrRel H_T L arcSem br)
    (fun γt x v => by
      unfold arcOwnRel
      iintro ⟨%ptr, %id, %γ, %γt_orig, %q_arc, %w_in, %u_in, ⟨%hv, _⟩, _⟩
      subst hv; ipureintro
      have hw := br.mkVal_wf ptr; exact ⟨hw.1, hw.2.1, hw.2.2.1, hw.2.2.2.1, hw.2.2.2.2.1⟩)
    (fun γt q x w u => by
      unfold arcShrRel
      iintro ⟨⟨%hu, _⟩, _⟩
      subst hu; ipureintro
      have hw := br.mkVal_wf w.ptr; exact ⟨hw.2.1, hw.2.2.1, hw.2.2.2.1⟩)
    (arcShrRel_fractional H_T L arcSem br)
    (fun _ _ _ => ↑arcShrInvN)
    (fun _ _ _ => arcShrInvN_sub_syncN)
    (fun _ _ u => by rw [br.unshareMask_empty u]; exact LawfulSet.empty_subset)
    (fun γt x v u E F _ hsh => by
      unfold arcOwnRel arcShrRel
      iintro ⟨⟨%ptr, %id, %γ, %γt_orig, %q_arc, %w_in, %u_in, ⟨%hv, %hval, %hsync⟩, #Hinv, Hfrag, Hshr⟩, Hpool⟩
      subst hv
      have hu : u = br.mkVal ptr := ShareRel.eq_of_isDeepFreezeVal_left hsh (br.mkVal_wf ptr).2.2.2.2.2
      subst hu
      imod (CancelableInvariant.alloc E arcShrInvN (arcHiFrag (GF := GF) γ q_arc)) $$ [Hfrag] with ⟨%γ_sh, #Hcinv, Hown⟩
      · inext; iexact Hfrag
      imodintro
      iexists ⟨ptr, id, γ, γt_orig, γ_sh, q_arc, w_in, u_in⟩
      isplitr [Hpool]
      · have hq1 : (1 : Qp) * q_arc = q_arc := Subtype.ext (Rat.one_mul q_arc.val)
        isplitr; · ipureintro; exact ⟨rfl, hval, hsync⟩
        isplitr; · iexact Hinv
        isplitr; · iexact Hcinv
        isplitl [Hown]; · iexact Hown
        rw [hq1]; iexact Hshr
      · iexact Hpool)
    (fun γt x w u v' E F hsub hsh => by
      unfold arcShrRel arcOwnRel
      iintro ⟨⟨⟨%hu, %hval, %hsync⟩, #Hinv, #Hcinv, Hown, Hshr⟩, Hpool⟩
      subst hu
      have hv' : v' = br.mkVal w.ptr := ShareRel.eq_of_isDeepFreezeVal_right hsh (br.mkVal_wf w.ptr).2.2.2.2.2
      subst hv'
      imod (CancelableInvariant.cancel E hsub) $$ Hcinv Hown with >Hfrag
      imodintro
      have hq1 : (1 : Qp) * w.q_arc = w.q_arc := Subtype.ext (Rat.one_mul w.q_arc.val)
      isplitr [Hpool]
      · iexists w.ptr, w.id, w.γ, w.γt_orig, w.q_arc, w.w_in, w.u_in
        isplitr; · ipureintro; exact ⟨rfl, hval, hsync⟩
        isplitr; · iexact Hinv
        isplitl [Hfrag]; · iexact Hfrag
        rw [hq1]; iexact Hshr
      · iexact Hpool)

/-- Canonical Layer-2 `HiTyRel` for pure-erased `alloc::sync::Arc<T>` (`D6`, Option 2). -/
noncomputable def arcHiTyRel (H_T : HiTyRel T GF Eff pc) (L : ArcInnerLayout T) :
    HiTyRel T GF Eff pc :=
  arcHiTyRelWithSem H_T L (arcTupleSemTyInterp pc) (arcPtrBridge_direct pc)

theorem arcHiTyRelWithSem_hiPureDrop (H_T : HiTyRel T GF Eff pc) (L : ArcInnerLayout T)
    (arcSem : SemTyInterp T GF pc) (br : ArcPtrBridge pc arcSem) :
    HiPureDrop (arcHiTyRelWithSem H_T L arcSem br) := by
  letI := H_T.inh
  exact mkNoSafePtrHiTyRel_hiPureDrop H_T.HiTy (ArcShrWit H_T.ShrWit) arcSem br.zeroShareSteps
    br.noSafePtrs (arcOwnRel H_T L arcSem br) (arcShrRel H_T L arcSem br) ..

instance instHiPureDropArcHiTyRel (H_T : HiTyRel T GF Eff pc) (L : ArcInnerLayout T) :
    HiPureDrop (arcHiTyRel (GF := GF) (Eff := Eff) H_T L) :=
  arcHiTyRelWithSem_hiPureDrop H_T L (arcTupleSemTyInterp pc) (arcPtrBridge_direct pc)

theorem arcHiTyRelWithSem_hiSend (H_T : HiTyRel T GF Eff pc) [HiSend H_T] [hsy : HiSync H_T]
    (L : ArcInnerLayout T) (arcSem : SemTyInterp T GF pc) (br : ArcPtrBridge pc arcSem)
    (hSemSend : IsSemSend arcSem) :
    HiSend (arcHiTyRelWithSem H_T L arcSem br) := by
  letI := H_T.inh
  refine mkNoSafePtrHiTyRel_hiSend H_T.HiTy (ArcShrWit H_T.ShrWit) arcSem br.zeroShareSteps
    br.noSafePtrs (arcOwnRel H_T L arcSem br) (arcShrRel H_T L arcSem br)
    _ _ _ _ _ _ _ _ (fun _ => pure ()) _ hSemSend (fun γt₁ γt₂ x v => ?_)
  unfold arcOwnRel
  iintro ⟨%ptr, %id, %γ, %γt_orig, %q_arc, %w_in, %u_in, ⟨%hv, %hval, %hsync⟩, #Hinv, Hfrag, Hshr⟩
  iexists ptr, id, γ, γt_orig, q_arc, w_in, u_in
  isplitr; · ipureintro; exact ⟨hv, hval, Or.inl (by unfold mkArcVaultPack; simp [dite_eq_left hsy])⟩
  isplitr; · iexact Hinv
  isplitl [Hfrag]; · iexact Hfrag
  iapply hsy.shrHiPlace γt₁ γt₂ q_arc (L.dataPlace ptr) x w_in u_in $$ Hshr

instance instHiSendArcHiTyRel (H_T : HiTyRel T GF Eff pc) [HiSend H_T] [HiSync H_T]
    (L : ArcInnerLayout T) :
    HiSend (arcHiTyRel (GF := GF) (Eff := Eff) H_T L) :=
  arcHiTyRelWithSem_hiSend H_T L (arcTupleSemTyInterp pc) (arcPtrBridge_direct pc)
    (arcTupleSemTyInterp_send pc)

theorem arcHiTyRelWithSem_hiSync (H_T : HiTyRel T GF Eff pc) [HiSend H_T] [hsy : HiSync H_T]
    (L : ArcInnerLayout T) (arcSem : SemTyInterp T GF pc) (br : ArcPtrBridge pc arcSem)
    (hSemSync : IsSemSync arcSem)
    (hShrPlaceSplit : ∀ p u, ∃ (Spine : IProp GF) (Core : Qp → IProp GF),
      Persistent (PROP := IProp GF) Spine ∧ Fractional (PROP := IProp GF) Core ∧
      (∀ q, Timeless (PROP := IProp GF) (Core q)) ∧
      (∀ γt q, arcSem.shrPlace γt q p u ⊣⊢@{IProp GF} Spine ∗ Core q)) :
    HiSync (arcHiTyRelWithSem H_T L arcSem br) where
  sem_sync := hSemSync
  shrRel_sync γt₁ γt₂ q x w u := by
    dsimp only [arcHiTyRelWithSem, mkNoSafePtrHiTyRel]
    let x' : H_T.HiTy := x
    let w' : ArcShrWit H_T.ShrWit := w
    change arcShrRel H_T L arcSem br γt₁ q x' w' u ⊢@{IProp GF}
      arcShrRel H_T L arcSem br γt₂ q x' w' u
    unfold arcShrRel
    haveI : Persistent (PROP := IProp GF)
        (arcHiInv H_T L w'.ptr w'.id w'.γ w'.γt_orig x' w'.w_in w'.u_in) :=
      instPersistentArcHiInv H_T L w'.ptr w'.id w'.γ w'.γt_orig x' w'.w_in w'.u_in
    iintro ⟨⟨%hu, %hval, _⟩, #Hinv, #Hcinv, Hown, Hshr⟩
    isplitr; · ipureintro; exact ⟨hu, hval, Or.inl (by unfold mkArcVaultPack; simp [dite_eq_left hsy])⟩
    isplitr; · iexact Hinv
    isplitr; · iexact Hcinv
    isplitl [Hown]; · iexact Hown
    iapply hsy.shrHiPlace γt₁ γt₂ (q * w'.q_arc) (L.dataPlace w'.ptr) x' w'.w_in w'.u_in $$ Hshr
  shrRel_split_timeless x w u := by
    let x' : H_T.HiTy := x
    let w' : ArcShrWit H_T.ShrWit := w
    obtain ⟨Spine_T, Core_T, hP_T, hF_T, hT_T, hEq_T⟩ :=
      hsy.shrHiPlace_split_timeless (L.dataPlace w'.ptr) x' w'.w_in w'.u_in
    have hsync_t : (mkArcVaultPack H_T (L.dataPlace w'.ptr) x' w'.w_in w'.u_in).is_sync = true := by
      unfold mkArcVaultPack; simp [dite_eq_left hsy]
    haveI : Persistent (PROP := IProp GF)
        (arcHiInv H_T L w'.ptr w'.id w'.γ w'.γt_orig x' w'.w_in w'.u_in) :=
      instPersistentArcHiInv H_T L w'.ptr w'.id w'.γ w'.γt_orig x' w'.w_in w'.u_in
    let Spine : IProp GF := iprop(
      ⌜u = br.mkVal w'.ptr ∧ RawPtrValid T pc.env .None (w'.ptr.widen none)⌝ ∗
      arcHiInv H_T L w'.ptr w'.id w'.γ w'.γt_orig x' w'.w_in w'.u_in ∗
      CancelableInvariant.cinv arcShrInvN w'.γ_sh (arcHiFrag (GF := GF) w'.γ w'.q_arc) ∗
      Spine_T)
    let Core : Qp → IProp GF := fun q =>
      iprop(CancelableInvariant.own w'.γ_sh q ∗ Core_T (q * w'.q_arc))
    have hP_Spine : Persistent (PROP := IProp GF) Spine := by dsimp only [Spine]; infer_instance
    have hfrac : Fractional (PROP := IProp GF) Core := by
      constructor; intro q₁ q₂
      have hmul : (q₁ + q₂) * w'.q_arc = q₁ * w'.q_arc + q₂ * w'.q_arc :=
        Subtype.ext (Rat.add_mul q₁.val q₂.val w'.q_arc.val)
      isplit
      · iintro ⟨Ho, Hc⟩
        icases (CancelableInvariant.instFractionalOwn w'.γ_sh).fractional q₁ q₂ |>.mp $$ Ho with ⟨Ho1, Ho2⟩
        have hc' := (hF_T.fractional (q₁ * w'.q_arc) (q₂ * w'.q_arc)).mp
        rw [← hmul] at hc'
        icases hc' $$ Hc with ⟨Hc1, Hc2⟩
        isplitl [Ho1 Hc1]
        · dsimp only [Core]; iframe Ho1 Hc1
        · dsimp only [Core]; iframe Ho2 Hc2
      · iintro ⟨⟨Ho1, Hc1⟩, ⟨Ho2, Hc2⟩⟩
        isplitl [Ho1 Ho2]
        · iapply (CancelableInvariant.instFractionalOwn w'.γ_sh).fractional q₁ q₂ |>.mpr; iframe Ho1 Ho2
        · rw [hmul]; iapply (hF_T.fractional (q₁ * w'.q_arc) (q₂ * w'.q_arc)).mpr; iframe Hc1 Hc2
    refine ⟨Spine, Core, hP_Spine, hfrac, fun q => by
        dsimp only [Core]; haveI := hT_T (q * w'.q_arc); infer_instance, fun γt q => ?_⟩
    change arcShrRel H_T L arcSem br γt q x' w' u ⊣⊢@{IProp GF} Spine ∗ Core q
    dsimp only [arcShrRel, Spine, Core]
    have hE := hEq_T γt (q * w'.q_arc)
    isplit
    · iintro ⟨⟨%hu, %hval, _⟩, #Hinv, #Hcinv, Hown, Hshr⟩
      icases hE.mp $$ Hshr with ⟨#Hsp, Hc⟩
      isplitl []
      · isplitr; · ipureintro; exact ⟨hu, hval⟩
        iframe Hinv Hcinv Hsp
      · iframe Hown Hc
    · iintro ⟨⟨⟨%hu, %hval⟩, #Hinv, #Hcinv, #Hsp⟩, ⟨Hown, Hc⟩⟩
      isplitr; · ipureintro; exact ⟨hu, hval, Or.inl hsync_t⟩
      isplitr; · iexact Hinv
      isplitr; · iexact Hcinv
      isplitl [Hown]; · iexact Hown
      iapply hE.mpr; iframe Hsp Hc
  shrPlace_split_timeless := hShrPlaceSplit

instance instHiSyncArcHiTyRel (H_T : HiTyRel T GF Eff pc) [HiSend H_T] [HiSync H_T]
    (L : ArcInnerLayout T) :
    HiSync (arcHiTyRel (GF := GF) (Eff := Eff) H_T L) :=
  arcHiTyRelWithSem_hiSync H_T L (arcTupleSemTyInterp pc) (arcPtrBridge_direct pc)
    (arcTupleSemTyInterp_sync pc)
    (arcTupleSemTyInterp_shrPlace_split_timeless pc)

theorem arcHiTyRelWithSem_hiAgree (H_T : HiTyRel T GF Eff pc) [ha : HiAgree H_T]
    (L : ArcInnerLayout T) (arcSem : SemTyInterp T GF pc) (br : ArcPtrBridge pc arcSem)
    (hShrValAgree : ∀ γt q₁ q₂ p u₁ u₂,
      H_T.semInterp.shrPlace γt q₁ p u₁ -∗ H_T.semInterp.shrPlace γt q₂ p u₂ -∗
        (⌜u₁ = u₂⌝ : IProp GF)) :
    HiAgree (arcHiTyRelWithSem H_T L arcSem br) := by
  letI := H_T.inh
  refine mkNoSafePtrHiTyRel_hiAgree H_T.HiTy (ArcShrWit H_T.ShrWit) arcSem br.zeroShareSteps
    br.noSafePtrs (arcOwnRel H_T L arcSem br) (arcShrRel H_T L arcSem br)
    _ _ _ _ _ _ _ _ (fun _ => pure ()) _ ?_ ?_
  · intro γt x₁ x₂ v
    unfold arcOwnRel
    iintro ⟨%ptr₁, %id₁, %γ₁, %γt₁, %q₁, %w₁, %u₁, ⟨%hv₁, _⟩, _, _, Hshr_hi₁⟩
      ⟨%ptr₂, %id₂, %γ₂, %γt₂, %q₂, %w₂, %u₂, ⟨%hv₂, _⟩, _, _, Hshr_hi₂⟩
    have hptr : ptr₁ = ptr₂ := br.mkVal_inj (hv₁.symm.trans hv₂)
    subst hptr
    iunfold HiTyRel.shrHiPlace at Hshr_hi₁ Hshr_hi₂
    icases Hshr_hi₁ with ⟨Hshr₁, Hspl₁⟩
    icases Hshr_hi₂ with ⟨Hshr₂, Hspl₂⟩
    ihave %hu := hShrValAgree γt q₁ q₂ (L.dataPlace ptr₁) u₁ u₂ $$ Hspl₁ Hspl₂
    subst hu
    iapply ha.shrRel_agree γt q₁ q₂ x₁ x₂ w₁ w₂ u₁ $$ Hshr₁ Hshr₂
  · intro γt q₁ q₂ x₁ x₂ w₁ w₂ u
    cases w₁ with | mk ptr₁ id₁ γ₁ γt₁ γsh₁ qa₁ win₁ uin₁ =>
    cases w₂ with | mk ptr₂ id₂ γ₂ γt₂ γsh₂ qa₂ win₂ uin₂ =>
    unfold arcShrRel
    iintro ⟨⟨%hu₁, _⟩, _, _, _, Hshr_hi₁⟩ ⟨⟨%hu₂, _⟩, _, _, _, Hshr_hi₂⟩
    have hptr : ptr₁ = ptr₂ := br.mkVal_inj (hu₁.symm.trans hu₂)
    subst hptr
    iunfold HiTyRel.shrHiPlace at Hshr_hi₁ Hshr_hi₂
    icases Hshr_hi₁ with ⟨Hshr₁, Hspl₁⟩
    icases Hshr_hi₂ with ⟨Hshr₂, Hspl₂⟩
    ihave %hu := hShrValAgree γt (q₁ * qa₁) (q₂ * qa₂) (L.dataPlace ptr₁) uin₁ uin₂ $$ Hspl₁ Hspl₂
    subst hu
    iapply ha.shrRel_agree γt (q₁ * qa₁) (q₂ * qa₂) x₁ x₂ win₁ win₂ uin₁ $$ Hshr₁ Hshr₂

section ArcOperationalHelpers

/-- Extract pure metadata/alignment/inbounds invariants from `arcShrRel`. -/
theorem arc_shrRel_extract_meta (H_T : HiTyRel T GF Eff pc) (L : ArcInnerLayout T)
    (arcSem : SemTyInterp T GF pc) (br : ArcPtrBridge pc arcSem)
    (γt : LLBCThreadId) (q : Qp) (x : H_T.HiTy) (w : ArcShrWit H_T.ShrWit) (u : LLBCVal) :
    arcShrRel H_T L arcSem br γt q x w u ⊢@{IProp GF}
      ⌜u = br.mkVal w.ptr ∧ RawPtrValid T pc.env .None (w.ptr.widen none) ∧
        w.ptr.provenance = some (w.id, ()) ∧
        0 < w.ptr.addr ∧
        L.innerAlign.isAligned w.ptr.addr = true ∧
        SpecInt.inBounds (w.ptr.addr + L.innerSize.bytes) .Unsigned (Target.ptrSize T) = true ∧
        L.innerTy.Wf T pc.env.prog ∧
        (∀ f ∈ L.sizedFields, ∀ fsz fal, f.2.layout? T = some (.Sized fsz fal) →
          fal.isAligned (w.ptr.addr + f.1.bytes) = true)⌝ ∗
      arcShrRel H_T L arcSem br γt q x w u := by
  unfold arcShrRel
  iintro ⟨%hp, #Hinv, #Hcinv, Hown, Hshr⟩
  ihave #Hinv_c := Hinv
  iunfold arcHiInv at Hinv_c
  icases Hinv_c with ⟨%hm, _⟩
  isplitr; · ipureintro; exact ⟨hp.1, hp.2.1, hm.1, hm.2.1, hm.2.2.1, hm.2.2.2.1, hm.2.2.2.2.1, hm.2.2.2.2.2⟩
  isplitr; · ipureintro; exact hp
  iframe Hinv Hcinv Hown Hshr

/-- Extract pure metadata/alignment/inbounds invariants from `arcOwnRel`. -/
theorem arc_ownRel_extract_meta (H_T : HiTyRel T GF Eff pc) (L : ArcInnerLayout T)
    (arcSem : SemTyInterp T GF pc) (br : ArcPtrBridge pc arcSem)
    (γt : LLBCThreadId) (x : H_T.HiTy) (v : LLBCVal) :
    arcOwnRel H_T L arcSem br γt x v ⊢@{IProp GF}
      ∃ (ptr : MrThinPtr) (id : AllocId),
        ⌜v = br.mkVal ptr ∧ RawPtrValid T pc.env .None (ptr.widen none) ∧
          ptr.provenance = some (id, ()) ∧
          0 < ptr.addr ∧
          L.innerAlign.isAligned ptr.addr = true ∧
          SpecInt.inBounds (ptr.addr + L.innerSize.bytes) .Unsigned (Target.ptrSize T) = true ∧
          L.innerTy.Wf T pc.env.prog ∧
          (∀ f ∈ L.sizedFields, ∀ fsz fal, f.2.layout? T = some (.Sized fsz fal) →
            fal.isAligned (ptr.addr + f.1.bytes) = true)⌝ ∗
        arcOwnRel H_T L arcSem br γt x v := by
  unfold arcOwnRel
  iintro ⟨%ptr, %id, %γ, %γt_orig, %q_arc, %w_in, %u_in, %hp, #Hinv, Hfrag, Hshr⟩
  ihave #Hinv_c := Hinv
  iunfold arcHiInv at Hinv_c
  icases Hinv_c with ⟨%hm, _⟩
  iexists ptr, id
  isplitr
  · ipureintro
    exact ⟨hp.1, hp.2.1, hm.1, hm.2.1, hm.2.2.1, hm.2.2.2.1, hm.2.2.2.2.1, hm.2.2.2.2.2⟩
  · iexists ptr, id, γ, γt_orig, q_arc, w_in, u_in
    isplitr; · ipureintro; exact hp
    iframe Hinv Hfrag Hshr

/-- Allocate an `Arc<T>` (`arcOwnRel`) from pre-split `ArcInner` control fields and full
    `H_T.shrHiPlace γt 1 (L.dataPlace ptr) x w_in u_in` (`Arc::new`). -/
theorem arc_hi_new_alloc (H_T : HiTyRel T GF Eff pc) (L : ArcInnerLayout T)
    (arcSem : SemTyInterp T GF pc) (br : ArcPtrBridge pc arcSem)
    (γt : LLBCThreadId) (ptr : MrThinPtr) (id : AllocId)
    (x : H_T.HiTy) (w_in : H_T.ShrWit) (u_in : LLBCVal) {E : CoPset}
    (hprov : ptr.provenance = some (id, ()))
    (hpos : 0 < ptr.addr)
    (hptr_al : L.innerAlign.isAligned ptr.addr = true)
    (hptr_inb : SpecInt.inBounds (ptr.addr + L.innerSize.bytes) .Unsigned (Target.ptrSize T) = true)
    (hptrValid : RawPtrValid T pc.env .None (ptr.widen none))
    (hwf : L.innerTy.Wf T pc.env.prog)
    (haligned : ∀ f ∈ L.sizedFields, ∀ fsz fal, f.2.layout? T = some (.Sized fsz fal) →
      fal.isAligned (ptr.addr + f.1.bytes) = true)
    (h1Rep : (IntType.usizeTy T).canRepresent 1 = true) :
    stackSlotTok T id .Heap ptr.addr L.innerSize L.innerAlign ∗
      place_meta T (L.innerPlace ptr) L.innerTy id Size.ZERO ∗
      live_place_pts T pc.env (L.countPlace ptr) (.own 1) (.Int 1) (.Int (IntType.usizeTy T)) ∗
      ([∗list] g ∈ tuplePaddingGaps T L.headLay L.sizedFields,
        ∃ pad_bs : List ByteVal, ⌜pad_bs.length = g.2.bytesNat⌝ ∗
          live_slice_pts (T := T) id g.1 (.own 1) pad_bs) ∗
      H_T.shrHiPlace γt 1 (L.dataPlace ptr) x w_in u_in ⊢@{IProp GF}
      |={E}=> arcOwnRel H_T L arcSem br γt x (br.mkVal ptr) := by
  iintro ⟨Hslot, #Hmeta, Hcnt, Hpad, Hshr⟩
  imod (arcHi_ghost_alloc_half (GF := GF)) with ⟨%γ, Hauth, Hfrag⟩
  have hhalf : (1 : Qp) = (1 : Qp).half + (1 : Qp).half := (Qp.half_add_half 1).symm
  have hsp := H_T.shrHiPlace_split γt (1 : Qp).half (1 : Qp).half (L.dataPlace ptr) x w_in u_in
  rw [← hhalf] at hsp
  icases hsp.mp $$ Hshr with ⟨Hshr_h, Hshr_v⟩
  let pack := mkArcVaultPack H_T (L.dataPlace ptr) x w_in u_in
  haveI := pack.spine_persistent γt
  icases (pack.eqv γt (1 : Qp).half).mp $$ Hshr_v with ⟨#Hspine, Hcore_v⟩
  imod (inv_alloc (arcHiInvN γ) E (arcHiInvBody H_T L ptr id γ γt x w_in u_in))
      $$ [Hauth Hcnt Hslot Hpad Hcore_v] with #Hinv
  · inext
    unfold arcHiInvBody arcHiInvLiveCore
    ileft; iexists arcPosOne, (1 : Qp).half, (1 : Qp).half
    isplitr; · ipureintro; exact ⟨Qp.half_add_half 1, h1Rep⟩
    iframe Hauth Hcnt Hslot Hmeta Hpad Hcore_v
  imodintro
  unfold arcOwnRel arcHiInv
  iexists ptr, id, γ, γt, (1 : Qp).half, w_in, u_in
  isplitr; · ipureintro; exact ⟨rfl, hptrValid, Or.inr rfl⟩
  isplitr
  · isplitr; · ipureintro; exact ⟨hprov, hpos, hptr_al, hptr_inb, hwf, haligned⟩
    iframe Hspine Hinv
  iframe Hfrag Hshr_h

/-- Lock-free 0-step `Arc<T>::deref` accessor from `arcShrRel` (without opening `arcHiInv`). -/
theorem arc_hi_deref_read (H_T : HiTyRel T GF Eff pc) (L : ArcInnerLayout T)
    (arcSem : SemTyInterp T GF pc) (br : ArcPtrBridge pc arcSem)
    (γt : LLBCThreadId) (q : Qp) (x : H_T.HiTy) (w : ArcShrWit H_T.ShrWit) (u : LLBCVal) :
    arcShrRel H_T L arcSem br γt q x w u ⊢@{IProp GF}
      H_T.shrHiPlace γt (q * w.q_arc) (L.dataPlace w.ptr) x w.w_in w.u_in ∗
      (H_T.shrHiPlace γt (q * w.q_arc) (L.dataPlace w.ptr) x w.w_in w.u_in -∗
        arcShrRel H_T L arcSem br γt q x w u) := by
  unfold arcShrRel
  iintro ⟨%hp, #Hinv, #Hcinv, Hown, Hshr⟩
  isplitl [Hshr]; · iexact Hshr
  iintro Hshr'; isplitr; · ipureintro; exact hp
  iframe Hinv Hcinv Hown Hshr'

/-- Mask-opening atomic accessor for `Arc<T>::clone(&self)` (`[HiSync H_T]`, 0-later!).
    Supports both read-only close (if `oldCount > isize::MAX` aborts) and increment close
    (producing a fresh `arcOwnRel` while keeping `&self`'s `arcShrRel` at `(q, w, u)` unchanged!). -/
theorem arc_hi_clone_acc {Ms : CoPset}
    (H_T : HiTyRel T GF Eff pc) [hsy : HiSync H_T]
    (L : ArcInnerLayout T) (arcSem : SemTyInterp T GF pc) (br : ArcPtrBridge pc arcSem)
    (γt : LLBCThreadId) (q : Qp) (x : H_T.HiTy) (w : ArcShrWit H_T.ShrWit) (u : LLBCVal)
    (hMaskShr : ↑arcShrInvN ⊆ Ms) (hMaskInv : ↑(arcHiInvN w.γ) ⊆ Ms \ ↑arcShrInvN) :
    arcShrRel H_T L arcSem br γt q x w u ⊢@{IProp GF}
      |={Ms, (Ms \ ↑arcShrInvN) \ ↑(arcHiInvN w.γ)}=> ∃ oldCount : Nat,
        ⌜1 ≤ oldCount ∧ (IntType.usizeTy T).canRepresent (Int.ofNat oldCount) = true⌝ ∗
        live_place_pts T pc.env (L.countPlace w.ptr) (.own 1) (.Int (Int.ofNat oldCount))
          (.Int (IntType.usizeTy T)) ∗
        ((live_place_pts T pc.env (L.countPlace w.ptr) (.own 1) (.Int (Int.ofNat oldCount))
            (.Int (IntType.usizeTy T))
            ={((Ms \ ↑arcShrInvN) \ ↑(arcHiInvN w.γ)), Ms}=∗
          arcShrRel H_T L arcSem br γt q x w u) ∧
         (∀ (_hsucc : (IntType.usizeTy T).canRepresent (Int.ofNat (oldCount + 1)) = true),
          live_place_pts T pc.env (L.countPlace w.ptr) (.own 1) (.Int (Int.ofNat (oldCount + 1)))
            (.Int (IntType.usizeTy T))
            ={((Ms \ ↑arcShrInvN) \ ↑(arcHiInvN w.γ)), Ms}=∗
          arcShrRel H_T L arcSem br γt q x w u ∗
          arcOwnRel H_T L arcSem br γt x (br.mkVal w.ptr))) := by
  unfold arcShrRel
  iintro ⟨%hp, #Hinv_full, #Hcinv, Hown_sh, Hshr⟩
  ihave #Hinv_copy := Hinv_full
  iunfold arcHiInv at Hinv_copy
  icases Hinv_copy with ⟨%hmeta, #Hspine, #Hinv⟩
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
    let pack := mkArcVaultPack H_T (L.dataPlace w.ptr) x w.w_in w.u_in
    have hsync_t : pack.is_sync = true := by unfold pack mkArcVaultPack; simp [dite_eq_left hsy]
    haveI : Timeless (PROP := IProp GF) (pack.Core w.γt_orig q_vault) := pack.core_timeless hsync_t _ q_vault
    imod Hcore with Hcore
    obtain ⟨hq_one, hnRep⟩ := hq_sum
    imodintro
    iexists n.val
    isplitr; · ipureintro; exact ⟨n.pos, hnRep⟩
    isplitl [Hcnt]; · iexact Hcnt
    isplit
    · iintro Hcnt'
      imod Hclose_inv $$ [Hauth Hcnt' Hslot Hmeta Hpad Hcore] with _
      · inext; ileft; iexists n, q_live, q_vault
        isplitr; · ipureintro; exact ⟨hq_one, hnRep⟩
        iframe Hauth Hcnt' Hslot Hmeta Hpad Hcore
      imod Hclose_sh $$ [Hfrag] with _
      · inext; iexact Hfrag
      imodintro
      isplitr; · ipureintro; exact hp
      isplitr; · iexact Hinv_full
      iframe Hcinv Hown_sh Hshr
    · iintro %hsucc Hcnt'
      have hv_sum : (q_live + q_vault.half).val ≤ 1 := by
        have h1 : q_live.val + q_vault.val = 1 := congrArg Subtype.val hq_one
        have h2 : q_vault.half.val + q_vault.half.val = q_vault.val :=
          congrArg Subtype.val (Qp.half_add_half q_vault)
        have hpos := q_vault.half.2
        simp [Qp.val_add]; grind
      imod (arcHi_clone_mint_upd (GF := GF) (n := n) (q_live := q_live) (q_h := w.q_arc)
          (q_new := q_vault.half) hv_sum) $$ Hauth Hfrag with ⟨Hauth', Hfrag_sh, Hfrag_new⟩
      have hqv_eq : q_vault = q_vault.half + q_vault.half := (Qp.half_add_half q_vault).symm
      have hcf := (pack.core_fractional w.γt_orig).fractional q_vault.half q_vault.half
      rw [← hqv_eq] at hcf
      icases hcf.mp $$ Hcore with ⟨Hcore_v, Hcore_new⟩
      have hsum_new : (q_live + q_vault.half) + q_vault.half = 1 := by
        ext; have := congrArg Subtype.val hq_one
        have := congrArg Subtype.val (Qp.half_add_half q_vault)
        simp [Qp.val_add] at *; grind
      imod Hclose_inv $$ [Hauth' Hcnt' Hslot Hmeta Hpad Hcore_v] with _
      · inext; ileft; iexists ⟨n.val + 1, Nat.succ_pos n.val⟩, (q_live + q_vault.half), q_vault.half
        isplitr; · ipureintro; exact ⟨hsum_new, hsucc⟩
        iframe Hauth' Hcnt' Hslot Hmeta Hpad Hcore_v
      imod Hclose_sh $$ [Hfrag_sh] with _
      · inext; iexact Hfrag_sh
      imodintro
      isplitl [Hown_sh Hshr]
      · isplitr; · ipureintro; exact hp
        isplitr; · iexact Hinv_full
        iframe Hcinv Hown_sh Hshr
      · unfold arcOwnRel
        iexists w.ptr, w.id, w.γ, w.γt_orig, q_vault.half, w.w_in, w.u_in
        isplitr; · ipureintro; exact ⟨rfl, hp.2.1, Or.inl hsync_t⟩
        isplitr; · iexact Hinv_full
        isplitl [Hfrag_new]; · iexact Hfrag_new
        ihave Hshr_orig := (pack.eqv w.γt_orig q_vault.half).mpr $$ [Hcore_new]
        · iframe Hspine Hcore_new
        iapply hsy.shrHiPlace w.γt_orig γt q_vault.half (L.dataPlace w.ptr) x w.w_in w.u_in $$ Hshr_orig
  · imod Hzero with Hzero; iexfalso; iapply arcHiAuthZero_frag_false $$ Hzero Hfrag

/-- Mask-opening atomic accessor for `Arc<T>::drop` (`[HiSync H_T]`, 0-later!).
    - If `prev > 1`, decrements `n` and deposits `q_arc` into the vault.
    - If `prev = 1` (last reference), transitions to `arcHiAuthZero` and returns `stackSlotTok`,
      `live_place_pts ... (.Int 0)` on `countPlace`, `place_meta`, padding gaps, and full
      `H_T.shrHiPlace γt 1 (L.dataPlace ptr) x w_in u_in`! -/
theorem arc_hi_drop_acc {Ms : CoPset}
    (H_T : HiTyRel T GF Eff pc) [hsy : HiSync H_T]
    (L : ArcInnerLayout T) (arcSem : SemTyInterp T GF pc) (br : ArcPtrBridge pc arcSem)
    (γt : LLBCThreadId) (x : H_T.HiTy) (v : LLBCVal)
    (hMaskInv : ↑libSyncN ⊆ Ms) :
    arcOwnRel H_T L arcSem br γt x v ⊢@{IProp GF}
      ∃ (ptr : MrThinPtr) (id : AllocId) (γ : GName),
        ⌜v = br.mkVal ptr ∧ ptr.provenance = some (id, ()) ∧
          0 < ptr.addr ∧
          L.innerAlign.isAligned ptr.addr = true ∧
          SpecInt.inBounds (ptr.addr + L.innerSize.bytes) .Unsigned (Target.ptrSize T) = true ∧
          L.innerTy.Wf T pc.env.prog ∧
          (∀ f ∈ L.sizedFields, ∀ fsz fal, f.2.layout? T = some (.Sized fsz fal) →
            fal.isAligned (ptr.addr + f.1.bytes) = true)⌝ ∗
        (|={Ms, Ms \ ↑(arcHiInvN γ)}=> ∃ prev : Nat,
          ⌜1 ≤ prev ∧ (IntType.usizeTy T).canRepresent (Int.ofNat prev) = true ∧
            (IntType.usizeTy T).canRepresent (Int.ofNat (prev - 1)) = true⌝ ∗
          live_place_pts T pc.env (L.countPlace ptr) (.own 1) (.Int (Int.ofNat prev))
            (.Int (IntType.usizeTy T)) ∗
          (live_place_pts T pc.env (L.countPlace ptr) (.own 1) (.Int (Int.ofNat (prev - 1)))
              (.Int (IntType.usizeTy T)) ={Ms \ ↑(arcHiInvN γ), Ms}=∗
            if prev = 1 then
              ∃ w_in u_in,
                stackSlotTok T id .Heap ptr.addr L.innerSize L.innerAlign ∗
                place_meta T (L.innerPlace ptr) L.innerTy id Size.ZERO ∗
                ([∗list] g ∈ tuplePaddingGaps T L.headLay L.sizedFields,
                  ∃ pad_bs : List ByteVal, ⌜pad_bs.length = g.2.bytesNat⌝ ∗
                    live_slice_pts (T := T) id g.1 (.own 1) pad_bs) ∗
                live_place_pts T pc.env (L.countPlace ptr) (.own 1) (.Int 0)
                  (.Int (IntType.usizeTy T)) ∗
                H_T.shrHiPlace γt 1 (L.dataPlace ptr) x w_in u_in
            else emp)) := by
  unfold arcOwnRel
  iintro ⟨%ptr, %id, %γ, %γt_orig, %q_arc, %w_in, %u_in, ⟨%hv, _, _⟩, #Hinv_full, Hfrag, Hshr⟩
  iunfold arcHiInv at Hinv_full
  icases Hinv_full with ⟨%hmeta, #Hspine, #Hinv⟩
  iexists ptr, id, γ
  isplitr; · ipureintro; exact ⟨hv, hmeta.1, hmeta.2.1, hmeta.2.2.1, hmeta.2.2.2.1, hmeta.2.2.2.2.1, hmeta.2.2.2.2.2⟩
  have hsub : ↑(arcHiInvN γ) ⊆ Ms := CoPset.subseteq_trans (arcHiInvN_sub_libSyncN γ) hMaskInv
  imod (inv_acc hsub) $$ Hinv with ⟨Hbody, Hclose⟩
  unfold arcHiInvBody
  ihave Hor := BI.later_or.mp $$ Hbody
  icases Hor with (Hlive | Hzero)
  · imod (BI.later_exists_false.trans fupd_intro |>.trans fupd_except0) $$ Hlive with ⟨%n, Hlive1⟩
    imod (BI.later_exists_false.trans fupd_intro |>.trans fupd_except0) $$ Hlive1 with ⟨%q_live, Hlive2⟩
    imod (BI.later_exists_false.trans fupd_intro |>.trans fupd_except0) $$ Hlive2 with ⟨%q_vault, Hlive3⟩
    unfold arcHiInvLiveCore
    icases Hlive3 with ⟨>%hq_sum, >Hauth, >Hcnt, >Hslot, >Hmeta, >Hpad, Hcore⟩
    let pack := mkArcVaultPack H_T (L.dataPlace ptr) x w_in u_in
    have hsync_t : pack.is_sync = true := by unfold pack mkArcVaultPack; simp [dite_eq_left hsy]
    haveI : Timeless (PROP := IProp GF) (pack.Core γt_orig q_vault) := pack.core_timeless hsync_t _ q_vault
    imod Hcore with Hcore
    obtain ⟨hq_one, hnRep⟩ := hq_sum
    have hpredRep : (IntType.usizeTy T).canRepresent (Int.ofNat (n.val - 1)) = true := by
      rw [canRepresent_iff_bounds] at hnRep ⊢
      simp only [IntType.usizeTy, intTypeBounds, Int.ofNat_eq_natCast] at hnRep ⊢
      obtain ⟨hpos, _, hlt⟩ := hnRep
      refine ⟨hpos, Int.natCast_nonneg _, by omega⟩
    imodintro
    iexists n.val
    isplitr; · ipureintro; exact ⟨n.pos, hnRep, hpredRep⟩
    isplitl [Hcnt]; · iexact Hcnt
    iintro Hcnt'
    by_cases hgt : 1 < n.val
    · have hneq1 : n.val ≠ 1 := by omega
      imod (arcHi_drop_gt1_upd (GF := GF) (n := n) (q_live := q_live) (q_h := q_arc) hgt)
          $$ Hauth Hfrag with ⟨%q_rem, %hq_split, Hauth'⟩
      ihave Hshr_orig := hsy.shrHiPlace γt γt_orig q_arc (L.dataPlace ptr) x w_in u_in $$ Hshr
      icases (pack.eqv γt_orig q_arc).mp $$ Hshr_orig with ⟨_, Hcore_arc⟩
      have hsum_rem : q_rem + (q_arc + q_vault) = 1 := by
        have hql := congrArg Subtype.val hq_one
        have hqs := congrArg Subtype.val hq_split
        ext; simp [Qp.val_add] at *; grind
      ihave Hcore_comb := (pack.core_fractional γt_orig).fractional q_arc q_vault |>.mpr
        $$ [Hcore_arc Hcore]
      · iframe Hcore_arc Hcore
      imod Hclose $$ [Hauth' Hcnt' Hslot Hmeta Hpad Hcore_comb] with _
      · inext; ileft; iexists ⟨n.val - 1, Nat.sub_pos_of_lt hgt⟩, q_rem, (q_arc + q_vault)
        isplitr; · ipureintro; exact ⟨hsum_rem, hpredRep⟩
        iframe Hauth' Hcnt' Hslot Hmeta Hpad Hcore_comb
      imodintro; simp only [hneq1, ↓reduceIte]; itrivial
    · have heq1 : n.val = 1 := by have := n.pos; omega
      imod (arcHi_drop_eq1_upd (GF := GF) (n := n) (q_live := q_live) (q_h := q_arc) heq1)
          $$ Hauth Hfrag with ⟨%hq_eq_live, Hz⟩
      imod Hclose $$ [Hz] with _
      · inext; iright; iexact Hz
      imodintro
      simp only [heq1, ↓reduceIte]
      have hq1 : q_arc + q_vault = 1 := by rw [hq_eq_live]; exact hq_one
      ihave Hshr_orig := hsy.shrHiPlace γt γt_orig q_arc (L.dataPlace ptr) x w_in u_in $$ Hshr
      icases (pack.eqv γt_orig q_arc).mp $$ Hshr_orig with ⟨_, Hcore_arc⟩
      ihave Hcore_comb := (pack.core_fractional γt_orig).fractional q_arc q_vault |>.mpr
        $$ [Hcore_arc Hcore]
      · iframe Hcore_arc Hcore
      have heq_comb : pack.Core γt_orig (q_arc + q_vault) ⊢@{IProp GF} pack.Core γt_orig 1 := by
        rw [hq1]
      ihave Hcore_1 := heq_comb $$ Hcore_comb
      ihave Hshr_1_orig := (pack.eqv γt_orig 1).mpr $$ [Hcore_1]
      · iframe Hspine Hcore_1
      ihave Hshr_1 := hsy.shrHiPlace γt_orig γt 1 (L.dataPlace ptr) x w_in u_in $$ Hshr_1_orig
      iexists w_in, u_in
      isplitl [Hslot]; · iexact Hslot
      isplitl [Hmeta]; · iexact Hmeta
      isplitl [Hpad]; · iexact Hpad
      isplitl [Hcnt']; · iexact Hcnt'
      iexact Hshr_1
  · imod Hzero with Hzero; iexfalso; iapply arcHiAuthZero_frag_false $$ Hzero Hfrag

omit A in
/-- Unshare the recovered `H_T.shrHiPlace γt 1 (L.dataPlace ptr)` on `prev = 1` into
    `H_T.ownHiPlace γt (L.dataPlace ptr) x v'` ready for `T`'s `drop_glue`. -/
theorem arc_hi_drop_unshare (H_T : HiTyRel T GF Eff pc)
    (L : ArcInnerLayout T) (γt : LLBCThreadId) (ptr : MrThinPtr)
    (x : H_T.HiTy) (w_in : H_T.ShrWit) (u_in : LLBCVal) {E F : CoPset} (hsub : ↑syncN ⊆ E) :
    H_T.shrHiPlace γt 1 (L.dataPlace ptr) x w_in u_in ∗ NaPool γt F ⊢@{IProp GF}
      |={E}=> ∃ v', H_T.ownHiPlace γt (L.dataPlace ptr) x v' ∗ NaPool γt F := by
  iintro ⟨Hshr, Hpool⟩
  imod (H_T.hi_unshare_hiPlace_syncN γt (L.dataPlace ptr) x w_in u_in E F hsub)
      $$ [Hshr Hpool] with ⟨%v', _, Hown, Hpool'⟩
  · iframe Hshr Hpool
  imodintro; iexists v'; iframe Hown Hpool'

omit [LLBCBaseGS GF] A in
/-- Reassemble `place_meta`, padding gaps, `countPlace = 0`, and `live_place_pts_uninit` on
    `dataPlace` (after `drop_glue`) into `live_place_pts_uninit ... L.innerTy` for `Deallocate`. -/
theorem arc_hi_drop_reassemble_uninit (L : ArcInnerLayout T) (ptr : MrThinPtr) (id : AllocId)
    (hwf : L.innerTy.Wf T pc.env.prog)
    (haligned : ∀ f ∈ L.sizedFields, ∀ fsz fal, f.2.layout? T = some (.Sized fsz fal) →
      fal.isAligned (ptr.addr + f.1.bytes) = true) :
    place_meta T (L.innerPlace ptr) L.innerTy id Size.ZERO ∗
      ([∗list] g ∈ tuplePaddingGaps T L.headLay L.sizedFields,
        ∃ pad_bs : List ByteVal, ⌜pad_bs.length = g.2.bytesNat⌝ ∗
          live_slice_pts (T := T) id g.1 (.own 1) pad_bs) ∗
      live_place_pts T pc.env (L.countPlace ptr) (.own 1) (.Int 0) (.Int (IntType.usizeTy T)) ∗
      live_place_pts_uninit T pc.env (L.dataPlace ptr) (.own 1) L.dataTy ⊢@{IProp GF}
      live_place_pts_uninit T pc.env (L.innerPlace ptr) (.own 1) L.innerTy := by
  iintro ⟨#Hmeta, Hpad, Hcnt, Hdata⟩
  ihave Hcnt' := live_place_pts_to_uninit pc.env (L.countPlace ptr) (.own 1) (.Int 0)
    (.Int (IntType.usizeTy T)) $$ Hcnt
  have hpad_shift :
      ([∗list] g ∈ tuplePaddingGaps T L.headLay L.sizedFields,
        ∃ pad_bs : List ByteVal, ⌜pad_bs.length = g.2.bytesNat⌝ ∗
          live_slice_pts (T := T) id g.1 (.own 1) pad_bs) ⊢@{IProp GF}
      ([∗list] g ∈ tuplePaddingGaps T L.headLay L.sizedFields,
        ∃ pad_bs : List ByteVal, ⌜pad_bs.length = g.2.bytesNat⌝ ∗
          live_slice_pts (T := T) id ⟨Size.ZERO.bytesNat + g.1.bytesNat⟩ (.own 1) pad_bs) := by
    simp only [Size.ZERO, Size.bytesNat, Nat.zero_add]; exact .rfl
  unfold ArcInnerLayout.innerTy
  iapply (live_place_pts_uninit_tuple_split pc.env (L.innerPlace ptr) (.own 1)
      L.sizedFields L.headLay hwf haligned).mpr
  iexists id, Size.ZERO
  isplitr; · iexact Hmeta
  isplitl [Hcnt' Hdata]
  · rcases L.fields_cases with ⟨_, _, hsf⟩ | ⟨_, _, hsf⟩
    · rw [hsf]
      iapply BigSepL.bigSepL_cons.mpr; isplitl [Hcnt']
      · dsimp only [ArcInnerLayout.countPlace]; iexact Hcnt'
      iapply BigSepL.bigSepL_cons.mpr; isplitl [Hdata]
      · dsimp only [ArcInnerLayout.dataPlace]; iexact Hdata
      iapply (BigSepL.bigSepL_nil (PROP := IProp GF)).mpr; itrivial
    · rw [hsf]
      iapply BigSepL.bigSepL_cons.mpr; isplitl [Hdata]
      · dsimp only [ArcInnerLayout.dataPlace]; iexact Hdata
      iapply BigSepL.bigSepL_cons.mpr; isplitl [Hcnt']
      · dsimp only [ArcInnerLayout.countPlace]; iexact Hcnt'
      iapply (BigSepL.bigSepL_nil (PROP := IProp GF)).mpr; itrivial
  · iapply hpad_shift $$ Hpad

end ArcOperationalHelpers

end ArcHiTyRelSection

/-! ## Section 6: Zero-Sorry Surface & Typeclass Sanity Checks -/

section SanityChecks

private example {T : Type} [Target T] {GF : BundledGFunctors} {hlc : HasLC}
    [InvGS_gen hlc GF] [BasicMemGS T GF] [LLBCBaseGS GF] [CellLibGS GF]
    {Eff : _root_.ITree.Effect.{0}} {pc : ProgCtx T}
    (H_T : HiTyRel T GF Eff pc) [HiCopy H_T] [HiSend H_T] (sz : Size) (al : Align)
    (hpl : H_T.semInterp.resolvedTy.pointee.layout = .Sized sz al) :
    HiPureDrop (cellHiTyRel (GF := GF) (Eff := Eff) H_T sz al hpl) ∧
      HiSend (cellHiTyRel (GF := GF) (Eff := Eff) H_T sz al hpl) :=
  ⟨inferInstance, inferInstance⟩

private example {T : Type} [Target T] {GF : BundledGFunctors} {hlc : HasLC}
    [InvGS_gen hlc GF] [BasicMemGS T GF] [LLBCBaseGS GF] [ArcLibGS GF]
    {Eff : _root_.ITree.Effect.{0}} {pc : ProgCtx T}
    (H_T : HiTyRel T GF Eff pc) [HiSend H_T] [HiSync H_T] (L : ArcInnerLayout T) :
    HiPureDrop (arcHiTyRel (GF := GF) (Eff := Eff) H_T L) ∧
      HiSend (arcHiTyRel (GF := GF) (Eff := Eff) H_T L) ∧
      HiSync (arcHiTyRel (GF := GF) (Eff := Eff) H_T L) :=
  ⟨inferInstance, inferInstance, inferInstance⟩

end SanityChecks

end Aeneas.Stdlib
