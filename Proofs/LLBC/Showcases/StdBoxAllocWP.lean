/-
  Standard Alloc `Box<T>` Allocation & Core WP Specifications (`Showcases/StdBoxAllocWP.lean`).

  Reusable, parametric `live_fn_spec` combinators matching the exact Charon `0.1.340`
  monomorphized MiniRust CFGs across `containers.llbc` and `arc.llbc`:

  - Section 1: Generic Box / Pointer / PlaceMention / Cast / Enum Helpers.
  - Section 2: `alloc::alloc::exchange_malloc` (`arc mono #22`, `bbs=29`).
  - Section 3: `ManuallyDrop::new` (`arc mono #23`, `.Validate`-aware),
    `Box::into_raw` (`arc mono #15`, `.Validate`-aware), `Box::from_raw` (`arc mono #19`,
    `containers mono #22`), `Box::new` via `exchange_malloc` (`arc mono #14`, `bbs=11`),
    and `Box::new` via `alloc::alloc::alloc` (`containers mono #6`, `bbs=22`).
  - See `Showcases/StdBoxWP.lean` for `Box::drop` and `Box<T>::DropGlue`.
-/

import Proofs.LLBC.Showcases.StdAllocPtrWP
import Proofs.LLBC.Showcases.StdAllocPtrExtWP
import Proofs.LLBC.Showcases.StdAllocLayoutWP
import Proofs.LLBC.Showcases.StdCoreShimsWP

set_option autoImplicit false
set_option relaxedAutoImplicit false

local stepindex Nat

namespace LLBC.Showcases

open _root_.Iris _root_.Iris.Std _root_.Iris.Algebra _root_.Iris.BI _root_.Iris.ProofMode
open _root_.IrisITree
open _root_.Specr _root_.MiniRust _root_.MiniRust.Iris
open _root_.LLBC _root_.LLBC.IrisExt

/-! ## Section 1: Canonical Box, Pointer, Cast, and Statement Helpers -/

section BoxHelpers

/-- Canonical `Box<T>` type (`Ty.Ptr (.Box elemPointee)`). -/
abbrev stdBoxTy (elemPointee : PointeeInfo) : Ty :=
  .Ptr (.Box elemPointee)

/-- Canonical `Target.ptrSize T`-sized thin `Box<T>` pointee metadata (`&mut Box<T>`). -/
def stdBoxPointee (T : Type) [Target T] : PointeeInfo :=
  { layout := .Sized (Target.ptrSize T) (Target.ptrAlign T),
    inhabited := true, unsafe_cells := .Sized [], freeze := true, unpin := true }

/-- Canonical thin raw address of `*boxPtr` in `Box::drop` and `Box::DropGlue`. -/
abbrev boxRawAddrExpr (boxRefLoc : LocalName) (boxTy : Ty) : ValueExpr :=
  .UnOp (.Cast (.Transmute (.Ptr (.Raw .None))))
    (.UnOp .GetThinPointer
      (.AddrOf (.Deref (.Load (.Local boxRefLoc)) boxTy) (.Raw .None)))

private theorem box_opt_bind_some {E : EffectSig} {α β : Type}
    (t : OptionM E α) (a : α) (f : α → OptionM E β)
    (ht : OptionT.run t = ITree.ret (some a)) :
    OptionT.run (t >>= f) = OptionT.run (f a) := by
  simp only [OptionT.run_bind, ht, Option.elimM]; rfl

private theorem box_opt_lift_ret {E : EffectSig} {α : Type} (t : ITree E α) (a : α)
    (ht : t = ITree.ret a) :
    OptionT.run (liftM t : OptionM E α) = ITree.ret (some a) := by
  simp only [OptionT.run, liftM, monadLift, MonadLift.monadLift, OptionT.lift, OptionT.mk,
    Bind.bind, ITree.bind, ht]
  rfl

theorem box_unitTy_layout? (T : Type) [Target T] :
    unitTy.layout? T = some (.Sized Size.ZERO Align.ONE) := by
  unfold unitTy Ty.layout? TupleHeadLayout.headSizeAndAlign Size.alignTo
  simp [Size.ZERO, Align.ONE, Align.bytesNat]

theorem box_ptr_layout?_none {T : Type} [Target T] (ptr_ty : PtrType)
    (hmk : ptr_ty.metaKind = .None) :
    (Ty.Ptr ptr_ty).layout? T = some (.Sized (Target.ptrSize T) (Target.ptrAlign T)) := by
  unfold Ty.layout?
  cases ptr_ty with
  | Ref _ pt | Box pt =>
    dsimp [PtrType.metaKind] at hmk
    simp [PtrType.metaKind, hmk]
    intro hc; cases hc
  | Raw mk =>
    dsimp [PtrType.metaKind] at hmk
    subst hmk; rfl
  | FnPtr | VTablePtr _ => rfl

private theorem box_ptr_val_valid_raw_none {T : Type} [Target T] {GF : BundledGFunctors}
    [BasicMemGS T GF] (env : GlobalEnv (BasicMem T)) (p : ThinPointer (BasicProvenance Unit))
    (hinb : SpecInt.inBounds p.addr .Unsigned (Target.ptrSize T) = true) :
    ⊢@{IProp GF} val_valid T env (.Ptr (p.widen none)) (.Ptr (.Raw .None)) := by
  unfold val_valid ptr_valid PtrType.metaKind PtrType.safePointee
  isplitr; · ipureintro; exact hinb
  isplitr; · ipureintro; trivial
  iempintro

theorem box_ptr_val_valid_box_of_alloc {T : Type} [Target T] {GF : BundledGFunctors}
    [BasicMemGS T GF] (env : GlobalEnv (BasicMem T))
    (elemPointee : PointeeInfo) (p : ThinPointer (BasicProvenance Unit))
    (sz : Size) (al : Align)
    (hmk : elemPointee.layout.metaKind = .None)
    (hlay_pt : elemPointee.layout = .Sized sz al)
    (hinh : elemPointee.inhabited = true)
    (hsz_inb : SpecInt.inBounds sz.bytes .Signed (Target.ptrSize T) = true)
    (hinb : SpecInt.inBounds p.addr .Unsigned (Target.ptrSize T) = true)
    (hnz : p.addr ≠ 0) (hal : al.isAligned p.addr = true) :
    ⊢@{IProp GF} val_valid T env (.Ptr (p.widen none)) (stdBoxTy elemPointee) := by
  have hmk' : (PtrType.Box elemPointee).metaKind = .None := hmk
  dsimp only [stdBoxTy]
  unfold val_valid ptr_valid PtrType.safePointee
  isplitr; · ipureintro; exact hinb
  isplitr; · ipureintro; rw [hmk']; trivial
  iexists sz, al
  ipureintro
  refine ⟨?_, ?_, hsz_inb, hnz, hal, hinh⟩
  · simp [hlay_pt, GlobalEnv.computeSize]; rfl
  · simp [hlay_pt, GlobalEnv.computeAlign]; rfl

theorem box_decode_ptr_none {T : Type} [Target T] (ptr_ty : PtrType)
    (bs : List ByteVal) (hmk : ptr_ty.metaKind = .None) :
    OptionT.run (@Ty.decode T _ (BasicProvenance Unit) instBEqProd (.Ptr ptr_ty) bs) =
      OptionT.run (@Ty.decode T _ (BasicProvenance Unit) instBEqProd (.Ptr (.Raw .None)) bs) := by
  have hpair : ptr_ty.asWidePair T = .ret none := by unfold PtrType.asWidePair; rw [hmk]; rfl
  have hpair_raw : (PtrType.Raw .None).asWidePair T = .ret none := rfl
  unfold Ty.decode
  dsimp only
  rw [box_opt_bind_some _ none _ (box_opt_lift_ret _ _ hpair)]
  rw [box_opt_bind_some _ none _ (box_opt_lift_ret _ _ hpair_raw)]

private theorem box_decode_tuple_eq {T : Type} [Target T] {Prov : Type} [BEq Prov]
    (fields : List (Offset × Ty)) (hl : TupleHeadLayout) (bs : List (AbstractByte Prov))
    (vals : List (Value Prov)) (sz : Size) (al : Align)
    (hhead : hl.headSizeAndAlign = (sz, al)) (hlen : bs.length = sz.bytesNat) :
    OptionT.run (@Ty.decode T _ Prov _ (.Tuple fields hl none) bs) = .ret (some (.Tuple vals)) ↔
      OptionT.run (Ty.decodeTupleFields T bs fields) = .ret (some vals) := by
  have hne_len : (SpecList.len bs != sz.bytes) = false := by
    simp [bne, SpecList.len, Size.bytes, Size.bytesNat, hlen]
  have hunfold :
      OptionT.run (@Ty.decode T _ Prov _ (.Tuple fields hl none) bs) =
        OptionT.run ((Ty.decodeTupleFields T bs fields) >>= fun vs => Pure.pure (Value.Tuple vs)) := by
    unfold Ty.decode
    dsimp only
    rw [hhead]
    dsimp only [Option.isNone, assertM, Pure.pure, Bind.bind, liftM, monadLift,
      MonadLift.monadLift, OptionT.lift, OptionT.mk, OptionT.bind, Specr.ITree.bind]
    simp only [Bool.false_eq_true, ↓reduceIte, hne_len]
    rfl
  rw [hunfold, OptionT.run_bind]
  constructor
  · intro h
    obtain ⟨ovs, h1, h2⟩ := panic_bind_eq_ret _ _ _ h
    cases ovs with
    | none => simp [Pure.pure, ITree.pure] at h2
    | some l =>
      have h2' : ITree.ret (some (Value.Tuple l)) = ITree.ret (some (Value.Tuple vals)) := h2
      cases Option.some.inj (ITree.ret.inj h2')
      exact h1
  · intro h
    rw [h]; rfl

private theorem box_rawTuple_decode_iff_ptr {T : Type} [Target T]
    (boxRawTy allocTy : Ty) (hdLay : TupleHeadLayout) (off1 : Offset)
    (allocHead : TupleHeadLayout)
    (bs : List ByteVal) (ptr : ThinPointer (BasicProvenance Unit))
    (hbr : boxRawTy = .Tuple [(Size.ZERO, nonNullTy .None), (off1, allocTy)] hdLay none)
    (hal : allocTy = .Tuple [] allocHead none)
    (hlay_al : allocTy.layout? T = some (.Sized Size.ZERO Align.ONE))
    (hlay_br : boxRawTy.layout? T = some (.Sized (Target.ptrSize T) (Target.ptrAlign T)))
    (hoff1 : off1.bytesNat ≤ (Target.ptrSize T).bytesNat)
    (hnz : ptr.addr ≠ 0)
    (hlen : bs.length = (Target.ptrSize T).bytesNat) :
    OptionT.run (@Ty.decode T _ (BasicProvenance Unit) instBEqProd boxRawTy bs) =
        .ret (some (.Tuple [.Ptr (ptr.widen none), .Tuple []])) ↔
      OptionT.run (@Ty.decode T _ (BasicProvenance Unit) instBEqProd (.Ptr (.Raw .None)) bs) =
        .ret (some (.Ptr (ptr.widen none))) := by
  have hhd0 : hdLay.headSizeAndAlign = (Target.ptrSize T, Target.ptrAlign T) := by
    rw [hbr] at hlay_br; unfold Ty.layout? at hlay_br
    cases h : hdLay.headSizeAndAlign with
    | mk s a => simp only [h] at hlay_br; cases hlay_br; rfl
  have hhd_al : allocHead.headSizeAndAlign = (Size.ZERO, Align.ONE) := by
    rw [hal] at hlay_al; unfold Ty.layout? at hlay_al
    cases h : allocHead.headSizeAndAlign with
    | mk s a => simp only [h] at hlay_al; cases hlay_al; rfl
  have hsub0 : SpecList.subsliceWithLengthM bs Size.ZERO.bytes (Target.ptrSize T).bytes = .ret bs := by
    have h := subsliceWithLengthM_eq_ret bs Size.ZERO.bytes (Target.ptrSize T).bytes
      (by simp [Size.ZERO, Size.bytes]) (by simp [Size.bytes])
      (by simp [Size.ZERO, Size.bytes, Size.bytesNat, hlen])
    have htake : List.take (Target.ptrSize T).raw bs = bs :=
      List.take_of_length_le (by rw [hlen]; exact Nat.le_refl _)
    simpa [Size.ZERO, Size.bytes, Size.bytesNat, htake] using h
  have hsub1 : SpecList.subsliceWithLengthM bs off1.bytes Size.ZERO.bytes = .ret [] := by
    have h := subsliceWithLengthM_eq_ret bs off1.bytes Size.ZERO.bytes
      (Int.natCast_nonneg _) (by simp [Size.ZERO, Size.bytes])
      (by simpa [Size.ZERO, Size.bytes, Size.bytesNat, hlen] using hoff1)
    simpa [Size.ZERO, Size.bytes] using h
  have hdec_al : OptionT.run (@Ty.decode T _ (BasicProvenance Unit) instBEqProd allocTy []) =
      .ret (some (.Tuple [])) := by
    rw [hal, box_decode_tuple_eq [] allocHead [] [] Size.ZERO Align.ONE hhd_al rfl,
      Ty.decodeTupleFields_nil]
  have hdec_nn :
      OptionT.run (@Ty.decode T _ (BasicProvenance Unit) instBEqProd (nonNullTy .None) bs) =
        .ret (some (.Ptr (ptr.widen none))) ↔
      OptionT.run (@Ty.decode T _ (BasicProvenance Unit) instBEqProd (.Ptr (.Raw .None)) bs) =
        .ret (some (.Ptr (ptr.widen none))) := by
    constructor
    · intro h
      unfold nonNullTy at h
      rw [Ty.decode] at h
      rw [OptionT.run_bind] at h
      obtain ⟨ov, hov, hrest⟩ := panic_bind_eq_ret _ _ _ h
      cases ov with
      | none => simp [Option.elim, Pure.pure, ITree.pure] at hrest
      | some v =>
        cases v with
        | Ptr q =>
          simp only [Option.elim, Pure.pure, OptionT.pure, OptionT.mk, ITree.pure] at hrest
          split at hrest
          · simp [OptionT.fail, Pure.pure, ITree.pure] at hrest
          · have hq : ITree.ret (some (Value.Ptr q)) = ITree.ret (some (Value.Ptr (ptr.widen none))) := hrest
            cases Option.some.inj (ITree.ret.inj hq)
            exact hov
        | Int _ | Bool _ | Tuple _ | Union _ | Variant _ _ =>
          simp only [Option.elim, OptionT.lift, OptionT.mk, liftM, monadLift,
            MonadLift.monadLift, specPanic, OptionT.run, Bind.bind, Specr.ITree.bind] at hrest
          cases hrest
    · intro h
      unfold nonNullTy
      rw [Ty.decode]
      rw [box_opt_bind_some _ (.Ptr (ptr.widen none)) _ h]
      have hnz_b : ((ptr.widen none).thin_pointer.addr == 0) = false :=
        beq_false_of_ne (by simpa [ThinPointer.widen] using hnz)
      simp only [OptionT.run, hnz_b, Bool.false_eq_true, ↓reduceIte]
      rfl
  have hlay_nn : (nonNullTy .None).layout? T = some (.Sized (Target.ptrSize T) (Target.ptrAlign T)) := rfl
  rw [hbr, box_decode_tuple_eq [(Size.ZERO, nonNullTy .None), (off1, allocTy)] hdLay bs
    [.Ptr (ptr.widen none), .Tuple []] (Target.ptrSize T) (Target.ptrAlign T) hhd0 hlen]
  rw [Ty.decodeTupleFields_cons_iff bs Size.ZERO (nonNullTy .None) [(off1, allocTy)]
    (Target.ptrSize T) (Target.ptrAlign T) hlay_nn]
  rw [← hdec_nn]
  constructor
  · rintro ⟨sub0, v0, vs, hsub0', hv0, _, hvals⟩
    rw [hsub0] at hsub0'; cases ITree.ret.inj hsub0'
    cases hvals; exact hv0
  · intro hv0
    refine ⟨bs, .Ptr (ptr.widen none), [.Tuple []], hsub0, hv0, ?_, rfl⟩
    rw [Ty.decodeTupleFields_cons_iff bs off1 allocTy [] Size.ZERO Align.ONE hlay_al]
    refine ⟨[], .Tuple [], [], hsub1, hdec_al, ?_, rfl⟩
    rw [Ty.decodeTupleFields_nil]

private theorem box_rawTuple_val_valid {T : Type} [Target T] {GF : BundledGFunctors}
    [BasicMemGS T GF] (env : GlobalEnv (BasicMem T))
    (boxRawTy allocTy : Ty) (hdLay allocHead : TupleHeadLayout) (off1 : Offset)
    (ptr : ThinPointer (BasicProvenance Unit))
    (hbr : boxRawTy = .Tuple [(Size.ZERO, nonNullTy .None), (off1, allocTy)] hdLay none)
    (hal : allocTy = .Tuple [] allocHead none)
    (hinb : SpecInt.inBounds ptr.addr .Unsigned (Target.ptrSize T) = true)
    (hnz : ptr.addr ≠ 0) :
    ⊢@{IProp GF} val_valid T env (.Tuple [.Ptr (ptr.widen none), .Tuple []]) boxRawTy := by
  rw [hbr]
  unfold val_valid tuple_fields_valid
  isplitr
  · ipureintro; rfl
  · isplitr
    · unfold nonNullTy val_valid
      isplitr
      · iapply (box_ptr_val_valid_raw_none env ptr hinb)
      · ipureintro; exact hnz
    · unfold tuple_fields_valid
      isplitr
      · rw [hal]; unfold val_valid tuple_fields_valid
        isplitr; · ipureintro; rfl
        · unfold tuple_fields_valid; itrivial
      · unfold tuple_fields_valid; itrivial

private theorem box_live_place_pts_cast_rawTuple {T : Type} [Target T] {hlc : HasLC}
    {GF : BundledGFunctors} [InvGS_gen hlc GF] [BasicMemGS T GF]
    (env : GlobalEnv (BasicMem T)) (rp : MrPlace) (dq : DFrac)
    (elemPointee : PointeeInfo) (boxTy boxRawTy allocTy : Ty)
    (hdLay allocHead : TupleHeadLayout) (off1 : Offset)
    (ptr : ThinPointer (BasicProvenance Unit))
    (hbox : boxTy = stdBoxTy elemPointee)
    (hmk : elemPointee.layout.metaKind = .None)
    (hbr : boxRawTy = .Tuple [(Size.ZERO, nonNullTy .None), (off1, allocTy)] hdLay none)
    (hal : allocTy = .Tuple [] allocHead none)
    (hlay_al : allocTy.layout? T = some (.Sized Size.ZERO Align.ONE))
    (hlay_br : boxRawTy.layout? T = some (.Sized (Target.ptrSize T) (Target.ptrAlign T)))
    (hoff1 : off1.bytesNat ≤ (Target.ptrSize T).bytesNat)
    (haligned : (Target.ptrAlign T).isAligned rp.ptr.thin_pointer.addr = true)
    (hinb : SpecInt.inBounds ptr.addr .Unsigned (Target.ptrSize T) = true)
    (hnz : ptr.addr ≠ 0)
    (hval_box : ⊢@{IProp GF} val_valid T env (.Ptr (ptr.widen none)) boxTy) :
    live_place_pts T env rp dq (.Ptr (ptr.widen none)) boxTy ⊣⊢@{IProp GF}
      live_place_pts T env rp dq (.Tuple [.Ptr (ptr.widen none), .Tuple []]) boxRawTy := by
  have hlay_box : boxTy.layout? T = some (.Sized (Target.ptrSize T) (Target.ptrAlign T)) := by
    rw [hbox]; exact box_ptr_layout?_none (.Box elemPointee) hmk
  isplit
  · iintro Hpts
    icases live_place_pts_decode env rp dq (.Ptr (ptr.widen none)) boxTy $$ Hpts with
      ⟨%bs, %hdec, Hraw, #Hv⟩
    ihave Hext := live_place_pts_raw_extract_layout env rp dq bs boxTy $$ Hraw
    icases Hext with ⟨%sz_r, %al_r, %⟨hlay_r, _, _, _, hlen_r⟩, Hraw'⟩
    have hEq := hlay_box.symm.trans hlay_r
    have hsz_eq : Target.ptrSize T = sz_r := by cases hEq; rfl
    have hlen : bs.length = (Target.ptrSize T).bytesNat := hsz_eq ▸ hlen_r
    have hdec_raw : OptionT.run (@Ty.decode T _ (BasicProvenance Unit) instBEqProd (.Ptr (.Raw .None)) bs) =
        .ret (some (.Ptr (ptr.widen none))) := by
      rw [hbox] at hdec
      rw [← box_decode_ptr_none (.Box elemPointee) bs hmk]; exact hdec
    have hdec_br := (box_rawTuple_decode_iff_ptr boxRawTy allocTy hdLay off1 allocHead bs ptr
      hbr hal hlay_al hlay_br hoff1 hnz hlen).mpr hdec_raw
    iapply (live_place_pts_of_decode env rp dq (.Tuple [.Ptr (ptr.widen none), .Tuple []]) bs boxRawTy hdec_br) $$ [Hraw']
    · iapply (live_place_pts_raw_cast_ty env rp dq bs boxTy boxRawTy (Target.ptrSize T)
        (Target.ptrAlign T) (Target.ptrAlign T) hlay_box hlay_br haligned); iexact Hraw'
    · iapply (box_rawTuple_val_valid env boxRawTy allocTy hdLay allocHead off1 ptr hbr hal hinb hnz)
  · iintro Hpts
    icases live_place_pts_decode env rp dq (.Tuple [.Ptr (ptr.widen none), .Tuple []]) boxRawTy $$ Hpts with
      ⟨%bs, %hdec_br, Hraw, #Hv⟩
    ihave Hext := live_place_pts_raw_extract_layout env rp dq bs boxRawTy $$ Hraw
    icases Hext with ⟨%sz_r, %al_r, %⟨hlay_r, _, _, _, hlen_r⟩, Hraw'⟩
    have hEq := hlay_br.symm.trans hlay_r
    have hsz_eq : Target.ptrSize T = sz_r := by cases hEq; rfl
    have hlen : bs.length = (Target.ptrSize T).bytesNat := hsz_eq ▸ hlen_r
    have hdec_raw := (box_rawTuple_decode_iff_ptr boxRawTy allocTy hdLay off1 allocHead bs ptr
      hbr hal hlay_al hlay_br hoff1 hnz hlen).mp hdec_br
    have hdec_box : OptionT.run (@Ty.decode T _ (BasicProvenance Unit) instBEqProd boxTy bs) =
        .ret (some (.Ptr (ptr.widen none))) := by
      rw [hbox, box_decode_ptr_none (.Box elemPointee) bs hmk]; exact hdec_raw
    iapply (live_place_pts_of_decode env rp dq (.Ptr (ptr.widen none)) bs boxTy hdec_box) $$ [Hraw']
    · iapply (live_place_pts_raw_cast_ty env rp dq bs boxRawTy boxTy (Target.ptrSize T)
        (Target.ptrAlign T) (Target.ptrAlign T) hlay_br hlay_box haligned); iexact Hraw'
    · iapply hval_box

theorem box_live_place_pts_unit_of_pts {T : Type} [Target T] {hlc : HasLC} {GF : BundledGFunctors}
    [InvGS_gen hlc GF] [BasicMemGS T GF]
    (env : GlobalEnv (BasicMem T)) (p : Pointer (BasicProvenance Unit))
    (dq : DFrac) (v : MrValue) (ty : Ty) (_hwf_u : unitTy.Wf T env.prog) :
    live_place_pts T env { ptr := p, aligned := true } dq v ty ⊢@{IProp GF}
      live_place_pts T env { ptr := p, aligned := true } dq v ty ∗
        live_place_pts T env { ptr := p, aligned := true } (.own 1) (.Tuple []) unitTy := by
  iintro Hpts
  icases live_place_pts_decode env { ptr := p, aligned := true } dq v ty $$ Hpts with
    ⟨%bs, %hdec, Hraw, #Hv⟩
  iunfold live_place_pts_raw at Hraw
  icases Hraw with ⟨%id, %kind, %ba, %asz, %aal, %off, %sz0, %al0, %hp, #Hi, Hsl⟩
  have hal_u : Align.ONE.isAligned p.thin_pointer.addr = true := by
    change (Int.emod p.thin_pointer.addr 1 == 0) = true
    rw [show ∀ z : Int, Int.emod z 1 = 0 from fun z => Int.emod_one z]; rfl
  have hdec_u : OptionT.run (@Ty.decode T _ (BasicProvenance Unit) instBEqProd unitTy
      ([] : SpecList (AbstractByte (BasicProvenance Unit)))) = .ret (some (.Tuple [] : MrValue)) := by
    rw [unitTy, Ty.decode.eq_def]
    simp only [Ty.decodeTupleFields.eq_def, SpecList.len, TupleHeadLayout.headSizeAndAlign, Size.ZERO,
      Size.bytes, List.length_nil]
    rfl
  have hp_u : ({ ptr := p, aligned := true } : MrPlace).aligned = true ∧
      ({ ptr := p, aligned := true } : MrPlace).ptr.thin_pointer.provenance = some (id, ()) ∧
      Size.bytes off = ({ ptr := p, aligned := true } : MrPlace).ptr.thin_pointer.addr - ba ∧
      unitTy.layout? T = some (.Sized Size.ZERO Align.ONE) ∧
      unitTy.layout T = .ret (.Sized Size.ZERO Align.ONE) ∧
      Align.ONE.isAligned ({ ptr := p, aligned := true } : MrPlace).ptr.thin_pointer.addr = true ∧
      ([] : SpecList (AbstractByte (BasicProvenance Unit))).length = Size.ZERO.bytesNat :=
    ⟨rfl, hp.2.1, hp.2.2.1, box_unitTy_layout? T,
      Ty.layout_eq_ret_of_layout? T unitTy _ (box_unitTy_layout? T), hal_u, rfl⟩
  isplitl [Hsl]
  · iapply (live_place_pts_of_decode env { ptr := p, aligned := true } dq v bs ty hdec) $$ [Hsl]
    · unfold live_place_pts_raw
      iexists id, kind, ba, asz, aal, off, sz0, al0
      isplitr; · ipureintro; exact hp
      iframe Hi Hsl
    · iexact Hv
  · iapply (live_place_pts_zst env { ptr := p, aligned := true } (.own 1) (.Tuple []) unitTy
      Size.ZERO Align.ONE (box_unitTy_layout? T) rfl).mpr
    unfold place_pts place_pts_raw
    iexists ([] : SpecList (AbstractByte (BasicProvenance Unit)))
    isplitr; · ipureintro; exact hdec_u
    isplitr
    · iexists id, kind, ba, asz, aal, off, Size.ZERO, Align.ONE
      isplitr; · ipureintro; exact hp_u
      isplitr; · iexact Hi
      simp [alloc_slice_pts]; iempintro
    · have hvu : (emp : IProp GF) ⊢ val_valid T env (.Tuple []) unitTy := by
        unfold val_valid unitTy
        iintro _; isplitr; · ipureintro; rfl
        · unfold tuple_fields_valid; iempintro
      iapply hvu; iempintro

private theorem box_inBounds_zero {T : Type} [Target T] {x : Int}
    (hx : SpecInt.inBounds x .Unsigned (Target.ptrSize T) = true) :
    SpecInt.inBounds Size.ZERO.bytes .Signed (Target.ptrSize T) = true := by
  have hpos : 0 < (Target.ptrSize T).raw := by
    cases hsz : (Target.ptrSize T).isZero
    · simp [Size.isZero] at hsz; omega
    · exfalso; unfold SpecInt.inBounds SpecInt.bringInBounds at hx
      simp [hsz] at hx
  have hnz_sz : (Target.ptrSize T).isZero = false := by simp [Size.isZero]; omega
  have hpos2 : (0 : Int) < (2 : Int) ^ ((Target.ptrSize T).raw * 8 - 1) := Int.pow_pos (by omega)
  have h0m : (Int.ofNat 0).emod (Int.ofNat (2 ^ ((Target.ptrSize T).raw * 8))) = Int.ofNat 0 := rfl
  unfold SpecInt.inBounds SpecInt.bringInBounds Size.ZERO Size.bytes
  simp only [hnz_sz, Bool.not_false, Bool.false_eq_true, ↓reduceIte, Bool.true_and, beq_iff_eq]
  rw [h0m]
  change Int.ofNat 0 = if (2 : Int) ^ ((Target.ptrSize T).raw * 8 - 1) ≤ (0 : Int) then _ else 0
  simp only [Int.not_le.mpr hpos2, ↓reduceIte]; rfl

private theorem box_evalValue_boxRawAddr {T : Type} [Target T] {hlc : HasLC} {GF : BundledGFunctors}
    [InvGS_gen hlc GF] [BasicMemGS T GF] [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF]
    (env : GlobalEnv (BasicMem T)) (TermPost : TerminationInfo → IProp GF) (tid : ThreadId)
    (callers : SpecList (StackFrame (BasicMem T))) (fr : StackFrame (BasicMem T))
    (up : SpecList (ThinPointer (BasicProvenance Unit)))
    (r : LocalName) (boxPointee : PointeeInfo) (boxTy : Ty)
    (r_ptr : ThinPointer (BasicProvenance Unit)) (p_ptr : Pointer (BasicProvenance Unit))
    (dq_r : DFrac) (boxVal : MrValue) (Back : MrValue → IProp GF)
    (hfr : fr.func.locals.get r = some (mutRefTy boxPointee)) (hr : fr.locals.get r = some r_ptr)
    (hwf_r : (mutRefTy boxPointee).Wf T env.prog) (_hwf_bx : boxTy.Wf T env.prog)
    (hmeta : p_ptr.metadata = none)
    (hbx_lay : boxPointee.layout = .Sized (Target.ptrSize T) (Target.ptrAlign T))
    (_hbx_inh : boxPointee.inhabited = true)
    (hlay_bx : boxTy.layout? T = some (.Sized (Target.ptrSize T) (Target.ptrAlign T)))
    (haligned : (Target.ptrAlign T).isAligned p_ptr.thin_pointer.addr = true) :
    let th : Thread (BasicMem T) := { stack := callers ++ [fr], state := .Enabled, unwind_payloads := up }
    let p : MrPlace := { ptr := p_ptr, aligned := true }
    live_place_pts T env { ptr := r_ptr.widen none, aligned := true } dq_r (.Ptr p_ptr) (mutRefTy boxPointee) ∗
      liveMutRefD T env boxTy (Target.ptrSize T) p boxVal Back ⊢
      WPi embedLangStep tid (ExceptT.run (th.evalValueLang env (boxRawAddrExpr r boxTy))) @>
        langH T (threadWP env TermPost) NoErrPost; ⊤{{ res,
        ∃ (box_ptr : Pointer (BasicProvenance Unit)),
          ⌜res = ((.Ptr (box_ptr.thin_pointer.widen none), .Ptr (.Raw .None)), th) ∧
            box_ptr.thin_pointer = p_ptr.thin_pointer ∧ box_ptr.metadata = none⌝ ∗
          live_place_pts T env { ptr := r_ptr.widen none, aligned := true } dq_r (.Ptr p_ptr) (mutRefTy boxPointee) ∗
          liveMutRefD T env boxTy (Target.ptrSize T) p boxVal Back }} := by
  intro th p
  iintro ⟨Hr, Hh⟩
  have hmk_r : boxPointee.layout.metaKind = .None := by rw [hbx_lay]; rfl
  have hsz_r : env.computeSize boxPointee.layout p_ptr.metadata = .ret (Target.ptrSize T) := by
    rw [hbx_lay, hmeta]; rfl
  have hal_r : env.computeAlign boxPointee.layout p_ptr.metadata = .ret (Target.ptrAlign T) := by
    rw [hbx_lay, hmeta]; rfl
  have hty_lay := Ty.layout_eq_ret_of_layout? T boxTy (.Sized (Target.ptrSize T) (Target.ptrAlign T)) hlay_bx
  refine (iwp_evalValue_unOp_cast_transmute_rawPtr (threadWP env TermPost) NoErrPost tid
    th env (.Raw .None) (.UnOp .GetThinPointer (.AddrOf (.Deref (.Load (.Local r)) boxTy) (.Raw .None)))
    rfl rfl (by intro _ hc; cases hc) (by intro hc; cases hc) _ _ ?_)
  apply (iwp_evalValue_unOp_getThinPointer (threadWP env TermPost) NoErrPost tid)
  apply (iwp_evalValue_addrOf (threadWP env TermPost) NoErrPost tid)
  apply (iwp_evalPlace_deref_safe_live (threadWP env TermPost) NoErrPost tid)
  iintro ⟨Hr, Hh⟩
  icases live_place_pts_extract_val_valid env { ptr := r_ptr.widen none, aligned := true } dq_r (.Ptr p_ptr)
    (mutRefTy boxPointee) $$ Hr with ⟨Hr, #Hv_r⟩
  icases live_ptr_valid_of_val_valid env (.Ptr p_ptr) (.Ref .Mutable boxPointee) $$ Hv_r with ⟨%p_ptr', %heq_p, #Hpv⟩
  cases heq_p
  ihave Hld := iwp_evalValue_load_local_live (threadWP env TermPost) NoErrPost tid th env fr r (mutRefTy boxPointee)
    r_ptr dq_r (.Ptr p_ptr) iprop(liveMutRefD T env boxTy (Target.ptrSize T) p boxVal Back)
    (Thread.curFrame_append_singleton callers fr .Enabled up) hfr hr hwf_r
    (live_checkValueDeref_mutRefHandle (threadWP env TermPost) NoErrPost tid env p boxVal boxTy
      (.Ref .Mutable boxPointee) boxPointee (Target.ptrSize T) (Target.ptrAlign T) Back rfl hsz_r hlay_bx) $$ [Hr Hh]
  · iframe Hr Hh
  iapply IrisITree.wpi_wand $$ Hld; iintro %res1 ⟨%hres1, Hr', Hh'⟩; subst hres1; dsimp only
  iexists p_ptr, (.Ref .Mutable boxPointee), boxPointee, (Target.ptrAlign T), (Target.ptrSize T),
    boxPointee.layout, (Target.ptrAlign T), (.own 1), boxVal, boxTy, (Target.ptrAlign T)
  isplitr
  · ipureintro
    exact ⟨rfl, rfl, rfl, hal_r, haligned, hsz_r, (by rw [hbx_lay]; exact hty_lay), hal_r, hlay_bx⟩
  simp only [haligned]
  iunfold liveMutRefD at Hh'
  iunfold mutRefHandle at Hh'
  icases Hh' with ⟨⟨Hpt, #Hinb⟩, Hback⟩
  isplitl [Hpt]; { iexact Hpt }
  isplitr; { iexact Hinb }
  iintro Hpt'
  iexists callers, fr, iprop(liveMutRefD T env boxTy (Target.ptrSize T) p boxVal Back)
  isplitr
  · ipureintro; refine ⟨rfl, ?_⟩
    iintro HD
    ihave Hns := iwp_checkPtrDerefLang_nonSafe (threadWP env TermPost) NoErrPost tid env
      p_ptr (.Raw .None) rfl $$ []
    · iempintro
    iapply IrisITree.wpi_wand $$ Hns; iintro %_ _; iexact HD
  isplitr
  · iunfold ptr_valid at Hpv; icases Hpv with ⟨%hinb0, _⟩
    unfold ptr_valid; dsimp only [PtrType.metaKind, PtrType.safePointee]
    ipureintro; refine ⟨hinb0, ?_, trivial⟩; rw [hmeta]; trivial
  isplitl [Hpt' Hback]
  · iunfold liveMutRefD; iunfold mutRefHandle
    isplitl [Hpt']; · dsimp only [p]; iframe Hpt' Hinb
    iexact Hback
  iintro ⟨#Hpv_raw, Hh''⟩
  iexists p_ptr, (.Raw .None)
  isplitr; · ipureintro; exact ⟨rfl, rfl⟩
  iexists (.Raw .None), p_ptr.thin_pointer
  isplitr
  · iunfold ptr_valid at Hpv_raw
    icases Hpv_raw with ⟨%hinb0, _⟩
    ipureintro; exact ⟨rfl, rfl, rfl, hinb0⟩
  iexists p_ptr
  isplitr; · ipureintro; exact ⟨rfl, rfl, hmeta⟩
  iframe Hr' Hh''

private theorem box_step_validate_deref_raw_local_noSafe {T : Type} [Target T] {hlc : HasLC} {GF : BundledGFunctors}
    [InvGS_gen hlc GF] [BasicMemGS T GF] [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF]
    (hwide : Target.WidePtrWf T) (env : GlobalEnv (BasicMem T)) (TermPost : TerminationInfo → IProp GF)
    (tid : ThreadId) (exits : BbName → Thread (BasicMem T) → IProp GF)
    (callers : SpecList (StackFrame (BasicMem T))) (fr : StackFrame (BasicMem T))
    (up : SpecList (ThinPointer (BasicProvenance Unit))) (blk : BasicBlock)
    (pLoc : LocalName) (elemTy : Ty) (p_loc_ptr : ThinPointer (BasicProvenance Unit))
    (dq_loc : DFrac) (ptr : Pointer (BasicProvenance Unit)) (v : MrValue) (sz : Size) (al : Align)
    (hblk : fr.func.blocks.get fr.next_block = some blk) (hne : (fr.next_stmt == blk.statements.len) = false)
    (hstmt : blk.statements.indexAtM fr.next_stmt =
      .ret (.Validate (.Deref (.Load (.Local pLoc)) elemTy) false))
    (hfp : fr.func.locals.get pLoc = some (.Ptr (.Raw .None)))
    (hp : fr.locals.get pLoc = some p_loc_ptr)
    (hwf_p : (Ty.Ptr (.Raw .None)).Wf T env.prog)
    (hwf_el : elemTy.Wf T env.prog) (hno_el : elemTy.hasNoSafePtrs = true)
    (hmeta : ptr.metadata = none)
    (hlay_el : elemTy.layout? T = some (.Sized sz al))
    (_hal_el : al.isAligned ptr.thin_pointer.addr = true) :
    let pl : MrPlace := { ptr := ptr, aligned := true }
    ▷ (live_place_pts T env { ptr := p_loc_ptr.widen none, aligned := true } dq_loc (.Ptr ptr) (.Ptr (.Raw .None)) ∗
        live_place_pts T env pl (.own 1) v elemTy ∗
        live_place_inbounds T pl sz ∗
        (live_place_pts T env { ptr := p_loc_ptr.widen none, aligned := true } dq_loc (.Ptr ptr) (.Ptr (.Raw .None)) -∗
          live_place_pts T env pl (.own 1) v elemTy -∗
          live_place_inbounds T pl sz -∗
          cfg_region_wp env TermPost tid exits
            { stack := callers ++ [{ fr with next_stmt := fr.next_stmt + 1 }], state := .Enabled, unwind_payloads := up })) ⊢
      cfg_region_wp env TermPost tid exits { stack := callers ++ [fr], state := .Enabled, unwind_payloads := up } := by
  intro pl
  refine cfg_region_wp_stmt env TermPost tid exits callers fr up blk
    (.Deref (.Load (.Local pLoc)) elemTy |> (.Validate · false)) hblk hne hstmt _ ?_
  apply (iwp_evalStatement_validate_live (threadWP env TermPost) NoErrPost tid)
  apply (iwp_evalPlace_deref_raw (threadWP env TermPost) NoErrPost tid)
  iintro ⟨Hp, Hpl, #Hinb, Hk⟩
  ihave Hld := iwp_evalValue_load_local_noSafePtrs_live (threadWP env TermPost) NoErrPost tid
    { stack := callers ++ [fr], state := .Enabled, unwind_payloads := up }
    env fr pLoc (.Ptr (.Raw .None)) p_loc_ptr dq_loc (.Ptr ptr)
    (Thread.curFrame_append_singleton callers fr .Enabled up) hfp hp hwf_p
    (by simp [Ty.hasNoSafePtrs, PtrType.safePointee]) $$ Hp
  iapply IrisITree.wpi_wand $$ Hld; iintro %res ⟨%hres, Hp'⟩; subst hres; dsimp only
  iexists ptr, (.Raw .None), (.Sized sz al), al
  isplitr
  · ipureintro; exact ⟨rfl, rfl, rfl, Ty.layout_eq_ret_of_layout? T elemTy (.Sized sz al) hlay_el,
      by rw [hmeta]; rfl⟩
  have hal_eq : al.isAligned ptr.thin_pointer.addr = true := _hal_el
  simp only [hal_eq]
  icases live_place_pts_extract_val_valid env pl (.own 1) v elemTy $$ Hpl with ⟨Hpl, #Hv_el⟩
  iexists v, (val_valid T env v elemTy : IProp GF)
  isplitr
  · ipureintro; refine ⟨hwf_el, hwide, ⟨callers, fr, rfl⟩, ?_⟩
    iintro #Hv_in
    ihave Hchk := iwp_checkValueDerefLang_of_noSafePtrs (threadWP env TermPost) NoErrPost tid
      env v elemTy hno_el $$ Hv_in
    iapply IrisITree.wpi_wand $$ Hchk; iintro %_ _; iexact Hv_in
  isplitl [Hpl]; · iexact Hpl
  isplitr; · iexact Hv_el
  · iintro ⟨Hpl', _⟩
    iexists callers, fr; isplitr; · ipureintro; exact ⟨rfl, trivial⟩
    iapply Hk $$ Hp' Hpl' Hinb

theorem box_step_placeMention_deref_raw_local {T : Type} [Target T] {hlc : HasLC} {GF : BundledGFunctors}
    [InvGS_gen hlc GF] [BasicMemGS T GF] [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF]
    (env : GlobalEnv (BasicMem T)) (TermPost : TerminationInfo → IProp GF)
    (tid : ThreadId) (exits : BbName → Thread (BasicMem T) → IProp GF)
    (callers : SpecList (StackFrame (BasicMem T))) (fr : StackFrame (BasicMem T))
    (up : SpecList (ThinPointer (BasicProvenance Unit))) (blk : BasicBlock)
    (pLoc : LocalName) (elemTy : Ty) (p_loc_ptr : ThinPointer (BasicProvenance Unit))
    (dq_loc : DFrac) (ptr : Pointer (BasicProvenance Unit)) (sz : Size) (al : Align)
    (hblk : fr.func.blocks.get fr.next_block = some blk) (hne : (fr.next_stmt == blk.statements.len) = false)
    (hstmt : blk.statements.indexAtM fr.next_stmt =
      .ret (.PlaceMention (.Deref (.Load (.Local pLoc)) elemTy)))
    (hfp : fr.func.locals.get pLoc = some (.Ptr (.Raw .None)))
    (hp : fr.locals.get pLoc = some p_loc_ptr)
    (hwf_p : (Ty.Ptr (.Raw .None)).Wf T env.prog)
    (hmeta : ptr.metadata = none)
    (hlay_el : elemTy.layout? T = some (.Sized sz al))
    (_hal_el : al.isAligned ptr.thin_pointer.addr = true) :
    ▷ (live_place_pts T env { ptr := p_loc_ptr.widen none, aligned := true } dq_loc (.Ptr ptr) (.Ptr (.Raw .None)) ∗
        (live_place_pts T env { ptr := p_loc_ptr.widen none, aligned := true } dq_loc (.Ptr ptr) (.Ptr (.Raw .None)) -∗
          cfg_region_wp env TermPost tid exits
            { stack := callers ++ [{ fr with next_stmt := fr.next_stmt + 1 }], state := .Enabled, unwind_payloads := up })) ⊢
      cfg_region_wp env TermPost tid exits { stack := callers ++ [fr], state := .Enabled, unwind_payloads := up } := by
  refine cfg_region_wp_stmt env TermPost tid exits callers fr up blk
    (.PlaceMention (.Deref (.Load (.Local pLoc)) elemTy)) hblk hne hstmt _ ?_
  apply (iwp_evalStatement_placeMention (threadWP env TermPost) NoErrPost tid)
  apply (iwp_evalPlace_deref_raw (threadWP env TermPost) NoErrPost tid)
  iintro ⟨Hp, Hk⟩
  ihave Hld := iwp_evalValue_load_local_noSafePtrs_live (threadWP env TermPost) NoErrPost tid
    { stack := callers ++ [fr], state := .Enabled, unwind_payloads := up }
    env fr pLoc (.Ptr (.Raw .None)) p_loc_ptr dq_loc (.Ptr ptr)
    (Thread.curFrame_append_singleton callers fr .Enabled up) hfp hp hwf_p
    (by simp [Ty.hasNoSafePtrs, PtrType.safePointee]) $$ Hp
  iapply IrisITree.wpi_wand $$ Hld; iintro %res ⟨%hres, Hp'⟩; subst hres; dsimp only
  iexists ptr, (.Raw .None), (.Sized sz al), al
  isplitr
  · ipureintro; exact ⟨rfl, rfl, rfl, Ty.layout_eq_ret_of_layout? T elemTy (.Sized sz al) hlay_el,
      by rw [hmeta]; rfl⟩
  iexists callers, fr; isplitr; · ipureintro; exact ⟨rfl, rfl⟩
  iapply Hk $$ Hp'

theorem box_step_placeMention_deref_boxUnit {T : Type} [Target T] {hlc : HasLC} {GF : BundledGFunctors}
    [InvGS_gen hlc GF] [BasicMemGS T GF] [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF]
    (env : GlobalEnv (BasicMem T)) (TermPost : TerminationInfo → IProp GF)
    (tid : ThreadId) (exits : BbName → Thread (BasicMem T) → IProp GF)
    (callers : SpecList (StackFrame (BasicMem T))) (fr : StackFrame (BasicMem T))
    (up : SpecList (ThinPointer (BasicProvenance Unit))) (blk : BasicBlock)
    (r : LocalName) (boxPointee : PointeeInfo) (boxTy : Ty)
    (r_ptr : ThinPointer (BasicProvenance Unit)) (p_ptr : Pointer (BasicProvenance Unit))
    (dq_r : DFrac) (boxVal : MrValue) (Back : MrValue → IProp GF)
    (hblk : fr.func.blocks.get fr.next_block = some blk) (hne : (fr.next_stmt == blk.statements.len) = false)
    (hstmt : blk.statements.indexAtM fr.next_stmt =
      .ret (.PlaceMention (.Deref (boxRawAddrExpr r boxTy) unitTy)))
    (hfr : fr.func.locals.get r = some (mutRefTy boxPointee)) (hr : fr.locals.get r = some r_ptr)
    (hwf_r : (mutRefTy boxPointee).Wf T env.prog) (hwf_bx : boxTy.Wf T env.prog)
    (hmeta : p_ptr.metadata = none)
    (hbx_lay : boxPointee.layout = .Sized (Target.ptrSize T) (Target.ptrAlign T))
    (hbx_inh : boxPointee.inhabited = true)
    (hlay_bx : boxTy.layout? T = some (.Sized (Target.ptrSize T) (Target.ptrAlign T)))
    (haligned : (Target.ptrAlign T).isAligned p_ptr.thin_pointer.addr = true) :
    let p : MrPlace := { ptr := p_ptr, aligned := true }
    ▷ (live_place_pts T env { ptr := r_ptr.widen none, aligned := true } dq_r (.Ptr p_ptr) (mutRefTy boxPointee) ∗
        liveMutRefD T env boxTy (Target.ptrSize T) p boxVal Back ∗
        (live_place_pts T env { ptr := r_ptr.widen none, aligned := true } dq_r (.Ptr p_ptr) (mutRefTy boxPointee) -∗
          liveMutRefD T env boxTy (Target.ptrSize T) p boxVal Back -∗
          cfg_region_wp env TermPost tid exits
            { stack := callers ++ [{ fr with next_stmt := fr.next_stmt + 1 }], state := .Enabled, unwind_payloads := up })) ⊢
      cfg_region_wp env TermPost tid exits { stack := callers ++ [fr], state := .Enabled, unwind_payloads := up } := by
  intro p
  refine cfg_region_wp_stmt env TermPost tid exits callers fr up blk
    (.PlaceMention (.Deref (boxRawAddrExpr r boxTy) unitTy)) hblk hne hstmt _ ?_
  apply (iwp_evalStatement_placeMention (threadWP env TermPost) NoErrPost tid)
  apply (iwp_evalPlace_deref_raw (threadWP env TermPost) NoErrPost tid)
  iintro ⟨Hr, Hh, Hk⟩
  ihave Hev := box_evalValue_boxRawAddr env TermPost tid callers fr up r boxPointee boxTy r_ptr p_ptr dq_r boxVal Back
    hfr hr hwf_r hwf_bx hmeta hbx_lay hbx_inh hlay_bx haligned $$ [Hr Hh]
  · iframe Hr Hh
  iapply IrisITree.wpi_wand $$ Hev; iintro %res ⟨%box_ptr, %⟨hres, _, hm0⟩, Hr', Hh'⟩; subst hres
  iexists (box_ptr.thin_pointer.widen none), (.Raw .None), (.Sized Size.ZERO Align.ONE), Align.ONE
  isplitr
  · ipureintro; exact ⟨rfl, rfl, rfl, Ty.layout_eq_ret_of_layout? T unitTy _ (box_unitTy_layout? T),
      by simp [ThinPointer.widen]; rfl⟩
  iexists callers, fr; isplitr; · ipureintro; exact ⟨rfl, rfl⟩
  iapply Hk $$ Hr' Hh'

theorem box_step_assign_addrOf_deref_unit_uninit {T : Type} [Target T] {hlc : HasLC} {GF : BundledGFunctors}
    [InvGS_gen hlc GF] [BasicMemGS T GF] [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF]
    (hwide : Target.WidePtrWf T) (env : GlobalEnv (BasicMem T)) (TermPost : TerminationInfo → IProp GF)
    (tid : ThreadId) (exits : BbName → Thread (BasicMem T) → IProp GF)
    (callers : SpecList (StackFrame (BasicMem T))) (fr : StackFrame (BasicMem T))
    (up : SpecList (ThinPointer (BasicProvenance Unit))) (blk : BasicBlock)
    (dst r : LocalName) (boxPointee : PointeeInfo) (boxTy : Ty)
    (dst_ptr r_ptr : ThinPointer (BasicProvenance Unit)) (p_ptr : Pointer (BasicProvenance Unit))
    (dq_r : DFrac) (boxVal : MrValue) (Back : MrValue → IProp GF)
    (hblk : fr.func.blocks.get fr.next_block = some blk) (hne : (fr.next_stmt == blk.statements.len) = false)
    (hstmt : blk.statements.indexAtM fr.next_stmt =
      .ret (.Assign (.Local dst) (.AddrOf (.Deref (boxRawAddrExpr r boxTy) unitTy) (.Ref .Immutable unitPointee))))
    (hfdst : fr.func.locals.get dst = some stdGlobalRefTy) (hdst : fr.locals.get dst = some dst_ptr)
    (hfr : fr.func.locals.get r = some (mutRefTy boxPointee)) (hr : fr.locals.get r = some r_ptr)
    (hwf_out : stdGlobalRefTy.Wf T env.prog)
    (hwf_r : (mutRefTy boxPointee).Wf T env.prog) (hwf_bx : boxTy.Wf T env.prog)
    (hmeta : p_ptr.metadata = none)
    (hbx_lay : boxPointee.layout = .Sized (Target.ptrSize T) (Target.ptrAlign T))
    (hbx_inh : boxPointee.inhabited = true)
    (hlay_bx : boxTy.layout? T = some (.Sized (Target.ptrSize T) (Target.ptrAlign T)))
    (haligned : (Target.ptrAlign T).isAligned p_ptr.thin_pointer.addr = true) :
    let p : MrPlace := { ptr := p_ptr, aligned := true }
    ▷ (live_place_pts_uninit T env { ptr := dst_ptr.widen none, aligned := true } (.own 1) stdGlobalRefTy ∗
        live_place_pts T env { ptr := r_ptr.widen none, aligned := true } dq_r (.Ptr p_ptr) (mutRefTy boxPointee) ∗
        liveMutRefD T env boxTy (Target.ptrSize T) p boxVal Back ∗
        (live_place_pts T env { ptr := dst_ptr.widen none, aligned := true } (.own 1)
          (.Ptr (p_ptr.thin_pointer.widen none)) stdGlobalRefTy -∗
          live_place_pts T env { ptr := r_ptr.widen none, aligned := true } dq_r (.Ptr p_ptr) (mutRefTy boxPointee) -∗
          liveMutRefD T env boxTy (Target.ptrSize T) p boxVal Back -∗
          cfg_region_wp env TermPost tid exits
            { stack := callers ++ [{ fr with next_stmt := fr.next_stmt + 1 }], state := .Enabled, unwind_payloads := up })) ⊢
      cfg_region_wp env TermPost tid exits { stack := callers ++ [fr], state := .Enabled, unwind_payloads := up } := by
  intro p; refine live_wp_assign_place_uninit env TermPost tid exits callers fr up blk (.Local dst) (.AddrOf (.Deref (boxRawAddrExpr r boxTy) unitTy) (.Ref .Immutable unitPointee)) _ hblk hne hstmt ?_
  iintro ⟨Hdst, Hr, Hh, Hk⟩; ihave Hpl := iwp_evalPlace_local (threadWP env TermPost) NoErrPost tid { stack := callers ++ [fr], state := .Enabled, unwind_payloads := up } env dst fr stdGlobalRefTy dst_ptr (Thread.curFrame_append_singleton callers fr .Enabled up) hfdst hdst $$ []
  · iempintro
  iapply IrisITree.wpi_wand $$ Hpl; iintro %_ %hres; subst hres; dsimp only; apply (iwp_evalValue_addrOf (threadWP env TermPost) NoErrPost tid); apply (iwp_evalPlace_deref_raw (threadWP env TermPost) NoErrPost tid)
  iintro ⟨⟨⟨Hdst, Hr⟩, Hh⟩, Hk⟩; icases live_place_pts_extract_val_valid env { ptr := r_ptr.widen none, aligned := true } dq_r (.Ptr p_ptr) (mutRefTy boxPointee) $$ Hr with ⟨Hr, #Hv_r⟩
  icases live_ptr_valid_of_val_valid env (.Ptr p_ptr) (.Ref .Mutable boxPointee) $$ Hv_r with ⟨%p_ptr', %heq_p, #Hpv⟩; cases heq_p
  have hinb_nz : ptr_valid T env p_ptr (.Ref .Mutable boxPointee) ⊢@{IProp GF} ⌜SpecInt.inBounds p_ptr.thin_pointer.addr .Unsigned (Target.ptrSize T) = true ∧ p_ptr.thin_pointer.addr ≠ 0⌝ := by
    unfold ptr_valid PtrType.safePointee; iintro ⟨%h, _, %_, %_, %⟨_, _, _, hnz, _⟩⟩; ipureintro; exact ⟨h, hnz⟩
  ihave %⟨hinb0, hnz0⟩ := hinb_nz $$ Hpv
  ihave Hev := box_evalValue_boxRawAddr env TermPost tid callers fr up r boxPointee boxTy r_ptr p_ptr dq_r boxVal Back hfr hr hwf_r hwf_bx hmeta hbx_lay hbx_inh hlay_bx haligned $$ [Hr Hh]
  · iframe Hr Hh
  iapply IrisITree.wpi_wand $$ Hev; iintro %res ⟨%box_ptr, %⟨hres, hthin, _⟩, Hr', Hh'⟩; subst hres
  have hal_u : Align.ONE.isAligned (box_ptr.thin_pointer.widen none).thin_pointer.addr = true := by
    change (Int.emod (box_ptr.thin_pointer.widen none).thin_pointer.addr 1 == 0) = true; rw [show ∀ z : Int, Int.emod z 1 = 0 from fun z => Int.emod_one z]; rfl
  have hsz_u : env.computeSize unitPointee.layout (box_ptr.thin_pointer.widen none).metadata = .ret Size.ZERO := by simp [unitPointee, ThinPointer.widen]; rfl
  have hal_c : env.computeAlign unitPointee.layout (box_ptr.thin_pointer.widen none).metadata = .ret Align.ONE := by simp [unitPointee, ThinPointer.widen]; rfl
  iexists (box_ptr.thin_pointer.widen none), (.Raw .None), (.Sized Size.ZERO Align.ONE), Align.ONE
  isplitr; · ipureintro; exact ⟨rfl, rfl, rfl, Ty.layout_eq_ret_of_layout? T unitTy _ (box_unitTy_layout? T), by simp [ThinPointer.widen]; rfl⟩
  rw [hal_u]; iexists callers, fr, (emp : IProp GF)
  isplitr; · ipureintro; refine ⟨rfl, iwp_checkPtrDerefLang_zst (threadWP env TermPost) NoErrPost tid env _ (.Ref .Immutable unitPointee) unitPointee Size.ZERO rfl hsz_u rfl⟩
  isplitr; · unfold ptr_valid; dsimp only [PtrType.metaKind, PtrType.safePointee, ThinPointer.widen, unitPointee]; isplitr; · ipureintro; rw [hthin]; exact hinb0
             isplitr; · ipureintro; trivial
             iexists Size.ZERO, Align.ONE; ipureintro; refine ⟨hsz_u, hal_c, box_inBounds_zero hinb0, ?_, hal_u, rfl⟩; simpa [hthin] using hnz0
  isplitr; · iempintro
  iintro ⟨#Hpv_u, _⟩; isplitr; · ipureintro; exact ⟨rfl, hwide, hwf_out⟩
  isplitl [Hdst]; · iexact Hdst
  isplitr; · iapply live_val_valid_ptr $$ Hpv_u
  · iintro Hdst'; iexists callers, fr; isplitr; · ipureintro; exact ⟨rfl, rfl⟩
    have hpt_eq : box_ptr.thin_pointer.widen none = p_ptr.thin_pointer.widen none := by cases box_ptr; cases p_ptr; simp [ThinPointer.widen] at hthin ⊢; exact hthin
    have hdst_rw : live_place_pts T env { ptr := dst_ptr.widen none, aligned := true } (.own 1) (.Ptr (box_ptr.thin_pointer.widen none)) stdGlobalRefTy ⊢@{IProp GF} live_place_pts T env { ptr := dst_ptr.widen none, aligned := true } (.own 1) (.Ptr (p_ptr.thin_pointer.widen none)) stdGlobalRefTy := by rw [hpt_eq]
    ihave Hdst'' := hdst_rw $$ Hdst'; iapply Hk $$ Hdst'' Hr' Hh'

theorem box_step_assign_load_deref_boxRawAddr_uninit {T : Type} [Target T] {hlc : HasLC} {GF : BundledGFunctors}
    [InvGS_gen hlc GF] [BasicMemGS T GF] [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF]
    (hwide : Target.WidePtrWf T) (env : GlobalEnv (BasicMem T)) (TermPost : TerminationInfo → IProp GF)
    (tid : ThreadId) (exits : BbName → Thread (BasicMem T) → IProp GF)
    (callers : SpecList (StackFrame (BasicMem T))) (fr : StackFrame (BasicMem T))
    (up : SpecList (ThinPointer (BasicProvenance Unit))) (blk : BasicBlock)
    (dst r : LocalName) (elemPointee boxPointee : PointeeInfo) (boxTy boxRawTy allocTy : Ty)
    (hdLay allocHead : TupleHeadLayout) (off1 : Offset)
    (dst_ptr r_ptr : ThinPointer (BasicProvenance Unit))
    (p_ptr : Pointer (BasicProvenance Unit)) (heapPtr : ThinPointer (BasicProvenance Unit))
    (dq_r : DFrac) (Back : MrValue → IProp GF)
    (hbox : boxTy = stdBoxTy elemPointee) (hmk : elemPointee.layout.metaKind = .None)
    (hbr : boxRawTy = .Tuple [(Size.ZERO, nonNullTy .None), (off1, allocTy)] hdLay none)
    (hal : allocTy = .Tuple [] allocHead none)
    (hlay_al : allocTy.layout? T = some (.Sized Size.ZERO Align.ONE))
    (hlay_br : boxRawTy.layout? T = some (.Sized (Target.ptrSize T) (Target.ptrAlign T)))
    (hoff1 : off1.bytesNat ≤ (Target.ptrSize T).bytesNat)
    (hno_al : allocTy.hasNoSafePtrs = true)
    (hblk : fr.func.blocks.get fr.next_block = some blk) (hne : (fr.next_stmt == blk.statements.len) = false)
    (hstmt : blk.statements.indexAtM fr.next_stmt =
      .ret (.Assign (.Local dst) (.Load (.Deref (boxRawAddrExpr r boxTy) boxRawTy))))
    (hfdst : fr.func.locals.get dst = some boxRawTy) (hdst : fr.locals.get dst = some dst_ptr)
    (hfr : fr.func.locals.get r = some (mutRefTy boxPointee)) (hr : fr.locals.get r = some r_ptr)
    (hwf_br : boxRawTy.Wf T env.prog) (hwf_r : (mutRefTy boxPointee).Wf T env.prog)
    (hwf_bx : boxTy.Wf T env.prog) (hmeta_p : p_ptr.metadata = none)
    (hbx_lay : boxPointee.layout = .Sized (Target.ptrSize T) (Target.ptrAlign T))
    (hbx_inh : boxPointee.inhabited = true)
    (haligned_p : (Target.ptrAlign T).isAligned p_ptr.thin_pointer.addr = true)
    (hinb_hp : SpecInt.inBounds heapPtr.addr .Unsigned (Target.ptrSize T) = true)
    (hnz_hp : heapPtr.addr ≠ 0)
    (hval_box : ⊢@{IProp GF} val_valid T env (.Ptr (heapPtr.widen none)) boxTy) :
    let p : MrPlace := { ptr := p_ptr, aligned := true }
    ▷ (live_place_pts_uninit T env { ptr := dst_ptr.widen none, aligned := true } (.own 1) boxRawTy ∗
        live_place_pts T env { ptr := r_ptr.widen none, aligned := true } dq_r (.Ptr p_ptr) (mutRefTy boxPointee) ∗
        liveMutRefD T env boxTy (Target.ptrSize T) p (.Ptr (heapPtr.widen none)) Back ∗
        (live_place_pts T env { ptr := dst_ptr.widen none, aligned := true } (.own 1)
          (.Tuple [.Ptr (heapPtr.widen none), .Tuple []]) boxRawTy -∗
          live_place_pts T env { ptr := r_ptr.widen none, aligned := true } dq_r (.Ptr p_ptr) (mutRefTy boxPointee) -∗
          liveMutRefD T env boxTy (Target.ptrSize T) p (.Ptr (heapPtr.widen none)) Back -∗
          cfg_region_wp env TermPost tid exits
            { stack := callers ++ [{ fr with next_stmt := fr.next_stmt + 1 }], state := .Enabled, unwind_payloads := up })) ⊢
      cfg_region_wp env TermPost tid exits { stack := callers ++ [fr], state := .Enabled, unwind_payloads := up } := by
  intro p
  have hlay_bx : boxTy.layout? T = some (.Sized (Target.ptrSize T) (Target.ptrAlign T)) := by rw [hbox]; exact box_ptr_layout?_none (.Box elemPointee) hmk
  have hno_br : boxRawTy.hasNoSafePtrs = true := by rw [hbr]; simp [Ty.hasNoSafePtrs, Ty.hasNoSafePtrsFields, nonNullTy, hno_al]; rfl
  refine live_wp_assign_place_uninit env TermPost tid exits callers fr up blk (.Local dst) (.Load (.Deref (boxRawAddrExpr r boxTy) boxRawTy)) _ hblk hne hstmt ?_
  iintro ⟨Hdst, Hr, Hh, Hk⟩
  ihave Hpl := iwp_evalPlace_local (threadWP env TermPost) NoErrPost tid { stack := callers ++ [fr], state := .Enabled, unwind_payloads := up } env dst fr boxRawTy dst_ptr (Thread.curFrame_append_singleton callers fr .Enabled up) hfdst hdst $$ []
  · iempintro
  iapply IrisITree.wpi_wand $$ Hpl; iintro %_ %hres; subst hres; dsimp only; apply (iwp_evalValue_load_noSafePtrs_live (threadWP env TermPost) NoErrPost tid); apply (iwp_evalPlace_deref_raw (threadWP env TermPost) NoErrPost tid)
  iintro ⟨⟨⟨Hdst, Hr⟩, Hh⟩, Hk⟩; ihave Hev := box_evalValue_boxRawAddr env TermPost tid callers fr up r boxPointee boxTy r_ptr p_ptr dq_r (.Ptr (heapPtr.widen none)) Back hfr hr hwf_r hwf_bx hmeta_p hbx_lay hbx_inh hlay_bx haligned_p $$ [Hr Hh]
  · iframe Hr Hh
  iapply IrisITree.wpi_wand $$ Hev; iintro %res ⟨%box_ptr, %⟨hres, hthin, _⟩, Hr', Hh'⟩; subst hres
  have hpt_eq : box_ptr.thin_pointer.widen none = p_ptr := by cases box_ptr; cases p_ptr; cases hmeta_p; simp [ThinPointer.widen] at hthin ⊢; exact hthin
  iexists (box_ptr.thin_pointer.widen none), (.Raw .None), (.Sized (Target.ptrSize T) (Target.ptrAlign T)), (Target.ptrAlign T)
  isplitr; · ipureintro; refine ⟨rfl, rfl, rfl, Ty.layout_eq_ret_of_layout? T boxRawTy _ hlay_br, ?_⟩; simp [ThinPointer.widen]; rfl
  have hal_bp : (Target.ptrAlign T).isAligned (box_ptr.thin_pointer.widen none).thin_pointer.addr = true := by rw [hpt_eq]; exact haligned_p
  rw [hal_bp]; iunfold liveMutRefD at Hh'; iunfold mutRefHandle at Hh'; icases Hh' with ⟨⟨Hpt, #Hinb⟩, Hback⟩
  have hiff := box_live_place_pts_cast_rawTuple env p (.own 1) elemPointee boxTy boxRawTy allocTy hdLay allocHead off1 heapPtr hbox hmk hbr hal hlay_al hlay_br hoff1 haligned_p hinb_hp hnz_hp hval_box
  ihave Hpt_br := hiff.mp $$ Hpt; iexists (.own 1), (.Tuple [.Ptr (heapPtr.widen none), .Tuple []])
  isplitr; · ipureintro; exact ⟨hwf_br, hno_br⟩
  isplitl [Hpt_br]; · rw [hpt_eq]; iexact Hpt_br
  iintro Hpt_br'; ihave Hpt_bx := hiff.mpr $$ [Hpt_br']
  · rw [hpt_eq]; iexact Hpt_br'
  isplitr; · ipureintro; exact ⟨rfl, hwide, hwf_br⟩
  isplitl [Hdst]; · iexact Hdst
  isplitr; · iapply (box_rawTuple_val_valid env boxRawTy allocTy hdLay allocHead off1 heapPtr hbr hal hinb_hp hnz_hp)
  iintro Hdst'; iexists callers, fr; isplitr; · ipureintro; exact ⟨rfl, rfl⟩
  iapply Hk $$ Hdst' Hr' [Hpt_bx Hback]; iunfold liveMutRefD; iunfold mutRefHandle; isplitl [Hpt_bx]; · dsimp only [p]; iframe Hpt_bx Hinb
  iexact Hback

theorem box_step_assign_transmute_field0_deref_boxRawAddr_uninit
    {T : Type} [Target T] {hlc : HasLC} {GF : BundledGFunctors}
    [InvGS_gen hlc GF] [BasicMemGS T GF] [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF]
    (hwide : Target.WidePtrWf T) (env : GlobalEnv (BasicMem T)) (TermPost : TerminationInfo → IProp GF)
    (tid : ThreadId) (exits : BbName → Thread (BasicMem T) → IProp GF)
    (callers : SpecList (StackFrame (BasicMem T))) (fr : StackFrame (BasicMem T))
    (up : SpecList (ThinPointer (BasicProvenance Unit))) (blk : BasicBlock)
    (dst r : LocalName) (elemPointee boxPointee : PointeeInfo) (boxTy boxRawTy allocTy : Ty)
    (hdLay allocHead : TupleHeadLayout) (off1 : Offset)
    (dst_ptr r_ptr : ThinPointer (BasicProvenance Unit))
    (p_ptr : Pointer (BasicProvenance Unit)) (heapPtr : ThinPointer (BasicProvenance Unit))
    (dq_r : DFrac) (Back : MrValue → IProp GF)
    (hbox : boxTy = stdBoxTy elemPointee) (hmk : elemPointee.layout.metaKind = .None)
    (hbr : boxRawTy = .Tuple [(Size.ZERO, nonNullTy .None), (off1, allocTy)] hdLay none)
    (hal : allocTy = .Tuple [] allocHead none)
    (hlay_al : allocTy.layout? T = some (.Sized Size.ZERO Align.ONE))
    (hlay_br : boxRawTy.layout? T = some (.Sized (Target.ptrSize T) (Target.ptrAlign T)))
    (hoff1 : off1.bytesNat ≤ (Target.ptrSize T).bytesNat)
    (hblk : fr.func.blocks.get fr.next_block = some blk) (hne : (fr.next_stmt == blk.statements.len) = false)
    (hstmt : blk.statements.indexAtM fr.next_stmt =
      .ret (.Assign (.Local dst)
        (.UnOp (.Cast (.Transmute (.Ptr (.Raw .None))))
          (.Load (.Field (.Deref (boxRawAddrExpr r boxTy) boxRawTy) 0)))))
    (hfdst : fr.func.locals.get dst = some (.Ptr (.Raw .None))) (hdst : fr.locals.get dst = some dst_ptr)
    (hfr : fr.func.locals.get r = some (mutRefTy boxPointee)) (hr : fr.locals.get r = some r_ptr)
    (hwf_dst : (Ty.Ptr (.Raw .None)).Wf T env.prog)
    (hwf_br : boxRawTy.Wf T env.prog) (hwf_nn : (nonNullTy .None).Wf T env.prog)
    (hwf_r : (mutRefTy boxPointee).Wf T env.prog)
    (hwf_bx : boxTy.Wf T env.prog) (hmeta_p : p_ptr.metadata = none)
    (hbx_lay : boxPointee.layout = .Sized (Target.ptrSize T) (Target.ptrAlign T))
    (hbx_inh : boxPointee.inhabited = true)
    (haligned_p : (Target.ptrAlign T).isAligned p_ptr.thin_pointer.addr = true)
    (hinb_hp : SpecInt.inBounds heapPtr.addr .Unsigned (Target.ptrSize T) = true)
    (hnz_hp : heapPtr.addr ≠ 0)
    (hval_box : ⊢@{IProp GF} val_valid T env (.Ptr (heapPtr.widen none)) boxTy) :
    let p : MrPlace := { ptr := p_ptr, aligned := true }
    ▷ (live_place_pts_uninit T env { ptr := dst_ptr.widen none, aligned := true } (.own 1) (.Ptr (.Raw .None)) ∗
        live_place_pts T env { ptr := r_ptr.widen none, aligned := true } dq_r (.Ptr p_ptr) (mutRefTy boxPointee) ∗
        liveMutRefD T env boxTy (Target.ptrSize T) p (.Ptr (heapPtr.widen none)) Back ∗
        (live_place_pts T env { ptr := dst_ptr.widen none, aligned := true } (.own 1)
          (.Ptr (heapPtr.widen none)) (.Ptr (.Raw .None)) -∗
          live_place_pts T env { ptr := r_ptr.widen none, aligned := true } dq_r (.Ptr p_ptr) (mutRefTy boxPointee) -∗
          liveMutRefD T env boxTy (Target.ptrSize T) p (.Ptr (heapPtr.widen none)) Back -∗
          cfg_region_wp env TermPost tid exits
            { stack := callers ++ [{ fr with next_stmt := fr.next_stmt + 1 }], state := .Enabled, unwind_payloads := up })) ⊢
      cfg_region_wp env TermPost tid exits { stack := callers ++ [fr], state := .Enabled, unwind_payloads := up } := by
  intro p
  have hlay_bx : boxTy.layout? T = some (.Sized (Target.ptrSize T) (Target.ptrAlign T)) := by rw [hbox]; exact box_ptr_layout?_none (.Box elemPointee) hmk
  have hlay_nn : (nonNullTy .None).layout? T = some (.Sized (Target.ptrSize T) (Target.ptrAlign T)) := by unfold nonNullTy; exact box_ptr_layout?_none (.Raw .None) rfl
  have hno_nn : (nonNullTy .None).hasNoSafePtrs = true := by simp [nonNullTy, Ty.hasNoSafePtrs, PtrType.safePointee]
  have hal_flds : ∀ f ∈ ([(Size.ZERO, nonNullTy .None), (off1, allocTy)] : List (Offset × Ty)), ∀ fsz fal, f.2.layout? T = some (.Sized fsz fal) → fal.isAligned (p_ptr.thin_pointer.addr + f.1.bytes) = true := by
    intro f hf fsz fal hfl; simp only [List.mem_cons, List.not_mem_nil] at hf
    rcases hf with rfl | h_or
    · rw [hlay_nn] at hfl; cases hfl; simpa [Size.ZERO, Size.bytes] using haligned_p
    · rcases h_or with rfl | hc
      · rw [hlay_al] at hfl; cases hfl; change (Int.emod (p_ptr.thin_pointer.addr + off1.bytes) 1 == 0) = true; rw [show ∀ z : Int, Int.emod z 1 = 0 from fun z => Int.emod_one z]; rfl
      · cases hc
  refine live_wp_assign_place_uninit env TermPost tid exits callers fr up blk (.Local dst) (.UnOp (.Cast (.Transmute (.Ptr (.Raw .None)))) (.Load (.Field (.Deref (boxRawAddrExpr r boxTy) boxRawTy) 0))) _ hblk hne hstmt ?_
  iintro ⟨Hdst, Hr, Hh, Hk⟩
  ihave Hpl := iwp_evalPlace_local (threadWP env TermPost) NoErrPost tid { stack := callers ++ [fr], state := .Enabled, unwind_payloads := up } env dst fr (.Ptr (.Raw .None)) dst_ptr (Thread.curFrame_append_singleton callers fr .Enabled up) hfdst hdst $$ []
  · iempintro
  iapply IrisITree.wpi_wand $$ Hpl; iintro %_ %hres; subst hres; dsimp only; apply (iwp_evalValue_unOp_cast_transmute (threadWP env TermPost) NoErrPost tid); apply (iwp_evalValue_load_noSafePtrs_live (threadWP env TermPost) NoErrPost tid); apply (iwp_evalPlace_field (threadWP env TermPost) NoErrPost tid); apply (iwp_evalPlace_deref_raw (threadWP env TermPost) NoErrPost tid)
  iintro ⟨⟨⟨Hdst, Hr⟩, Hh⟩, Hk⟩; icases live_place_pts_extract_val_valid env { ptr := r_ptr.widen none, aligned := true } dq_r (.Ptr p_ptr) (mutRefTy boxPointee) $$ Hr with ⟨Hr, #Hv_r⟩
  icases live_ptr_valid_of_val_valid env (.Ptr p_ptr) (.Ref .Mutable boxPointee) $$ Hv_r with ⟨%p_ptr', %heq_p, #Hpv⟩; cases heq_p; iunfold ptr_valid at Hpv; icases Hpv with ⟨%hinb_p, _⟩
  ihave Hev := box_evalValue_boxRawAddr env TermPost tid callers fr up r boxPointee boxTy r_ptr p_ptr dq_r (.Ptr (heapPtr.widen none)) Back hfr hr hwf_r hwf_bx hmeta_p hbx_lay hbx_inh hlay_bx haligned_p $$ [Hr Hh]
  · iframe Hr Hh
  iapply IrisITree.wpi_wand $$ Hev; iintro %res ⟨%box_ptr, %⟨hres, hthin, _⟩, Hr', Hh'⟩; subst hres
  have hpt_eq : box_ptr.thin_pointer.widen none = p_ptr := by cases box_ptr; cases p_ptr; cases hmeta_p; simp [ThinPointer.widen] at hthin ⊢; exact hthin
  iexists (box_ptr.thin_pointer.widen none), (.Raw .None), (.Sized (Target.ptrSize T) (Target.ptrAlign T)), (Target.ptrAlign T)
  isplitr; · ipureintro; refine ⟨rfl, rfl, rfl, Ty.layout_eq_ret_of_layout? T boxRawTy _ hlay_br, ?_⟩; simp [ThinPointer.widen]; rfl
  have hal_bp : (Target.ptrAlign T).isAligned (box_ptr.thin_pointer.widen none).thin_pointer.addr = true := by rw [hpt_eq]; exact haligned_p
  have h_eq_p : ({ ptr := box_ptr.thin_pointer.widen none, aligned := true } : MrPlace) = p := by rw [hpt_eq]
  rw [hal_bp, h_eq_p]; iunfold liveMutRefD at Hh'; iunfold mutRefHandle at Hh'; icases Hh' with ⟨⟨Hpt, #Hinb⟩, Hback⟩
  have hiff := box_live_place_pts_cast_rawTuple env p (.own 1) elemPointee boxTy boxRawTy allocTy hdLay allocHead off1 heapPtr hbox hmk hbr hal hlay_al hlay_br hoff1 haligned_p hinb_hp hnz_hp hval_box
  ihave Hpt_br := hiff.mp $$ Hpt; have hty_lay_br := Ty.layout_eq_ret_of_layout? T boxRawTy _ hlay_br; have hty_lay_nn := Ty.layout_eq_ret_of_layout? T (nonNullTy .None) _ hlay_nn
  have hcomp_br : env.computeSize (.Sized (Target.ptrSize T) (Target.ptrAlign T)) p.ptr.metadata = .ret (Target.ptrSize T) := by rw [show p.ptr.metadata = none from hmeta_p]; rfl
  have hidx_m : SpecList.indexAtM ([(Size.ZERO, nonNullTy .None), (off1, allocTy)] : List (Offset × Ty)) 0 = .ret (Size.ZERO, nonNullTy .None) := rfl
  have hlen_lt : (0 : Int) < SpecList.len ([(Size.ZERO, nonNullTy .None), (off1, allocTy)] : List (Offset × Ty)) := by simp [SpecList.len]
  have hplace_zero : (placeOffset p Size.ZERO).ptr.thin_pointer = p.ptr.thin_pointer := by simp [placeOffset, Size.ZERO, Size.bytes, ThinPointer.widen]
  have hacc_off := live_place_pts_to_ptr_inbounds_offset_acc (GF := GF) env p (.own 1) (.Tuple [.Ptr (heapPtr.widen none), .Tuple []]) boxRawTy (Target.ptrSize T) (Target.ptrAlign T) Size.ZERO Size.ZERO hlay_br (Nat.zero_le _)
  rw [hplace_zero] at hacc_off; icases hacc_off $$ [Hpt_br Hinb] with ⟨%dq_a, Hraw, Halive, Hclose_off⟩; · iframe Hpt_br Hinb
  iexists [(Size.ZERO, nonNullTy .None), (off1, allocTy)], hdLay, none, Size.ZERO, (nonNullTy .None), (.Sized (Target.ptrSize T) (Target.ptrAlign T)), (Target.ptrSize T), (.Sized (Target.ptrSize T) (Target.ptrAlign T)), dq_a
  isplitr; · ipureintro; have hinb_addr0 : SpecInt.inBounds (p.ptr.thin_pointer.addr + Size.ZERO.bytes) .Unsigned (Target.ptrSize T) = true := by simpa [Size.ZERO, Size.bytes, p] using hinb_p
             refine ⟨hbr, Int.le_refl _, hlen_lt, hidx_m, hty_lay_br, hcomp_br, Nat.zero_le _, hty_lay_nn, box_inBounds_zero hinb_hp, hinb_addr0⟩
  isplitl [Halive]; · iexact Halive
  iintro Halive'; simp only [show (!(LayoutStrategy.Sized (Target.ptrSize T) (Target.ptrAlign T)).isSized) = false from rfl, Bool.false_eq_true, ↓reduceIte]
  ihave Hpt_br' := Hclose_off $$ Hraw Halive'; have hwf_br_tup : (Ty.Tuple [(Size.ZERO, nonNullTy .None), (off1, allocTy)] hdLay none).Wf T env.prog := hbr ▸ hwf_br
  have hfld_mem : ([(Size.ZERO, nonNullTy .None), (off1, allocTy)] : List (Offset × Ty))[0]? = some (Size.ZERO, nonNullTy .None) := rfl
  have hcast_tup : live_place_pts T env p (.own 1) (.Tuple [.Ptr (heapPtr.widen none), .Tuple []]) boxRawTy ⊢@{IProp GF} live_place_pts T env p (.own 1) (.Tuple [.Ptr (heapPtr.widen none), .Tuple []]) (.Tuple [(Size.ZERO, nonNullTy .None), (off1, allocTy)] hdLay none) := by rw [hbr]
  ihave Hpt_tup := hcast_tup $$ Hpt_br'
  icases (live_place_pts_tuple_field_acc_read (GF := GF) env p (.own 1) [.Ptr (heapPtr.widen none), .Tuple []] [(Size.ZERO, nonNullTy .None), (off1, allocTy)] hdLay 0 Size.ZERO (nonNullTy .None) hwf_br_tup hal_flds hfld_mem) $$ Hpt_tup with ⟨%vi, %hvi, Hfld, Hclose_fld⟩
  have hveq : vi = .Ptr (heapPtr.widen none) := by simp at hvi; exact hvi.symm
  subst hveq; have hfl_al : (Target.ptrAlign T).isAligned (p.ptr.thin_pointer.addr + Size.ZERO.bytes) = true := by simpa [Size.ZERO, Size.bytes, p] using haligned_p
  let thp : ThinPointer (BasicProvenance Unit) := { addr := p.ptr.thin_pointer.addr + Size.ZERO.bytes, provenance := p.ptr.thin_pointer.provenance }
  let pl0 : MrPlace := { ptr := thp.widen none, aligned := p.aligned }
  have hfld_place_eq : pl0 = placeOffset p Size.ZERO := by simp [placeOffset, Size.ZERO, Size.bytes, ThinPointer.widen, pl0, thp]
  have hfld_rw : live_place_pts T env (placeOffset p Size.ZERO) (.own 1) (.Ptr (heapPtr.widen none)) (nonNullTy .None) ⊢@{IProp GF} live_place_pts T env pl0 (.own 1) (.Ptr (heapPtr.widen none)) (nonNullTy .None) := by rw [hfld_place_eq]
  have hfld_rw_back : live_place_pts T env pl0 (.own 1) (.Ptr (heapPtr.widen none)) (nonNullTy .None) ⊢@{IProp GF} live_place_pts T env (placeOffset p Size.ZERO) (.own 1) (.Ptr (heapPtr.widen none)) (nonNullTy .None) := by rw [← hfld_place_eq]
  ihave Hfld' := hfld_rw $$ Hfld; icases live_place_pts_extract_val_valid env pl0 (.own 1) (.Ptr (heapPtr.widen none)) (nonNullTy .None) $$ Hfld' with ⟨Hfld', #Hv_nn⟩
  iexists (.own 1), (.Ptr (heapPtr.widen none)); isplitr; · ipureintro; exact ⟨hwf_nn, hno_nn⟩
  isplitl [Hfld']; · iexact Hfld'
  iintro Hfld''; ihave Hfld''' := hfld_rw_back $$ Hfld''; ihave Hpt_tup' := Hclose_fld $$ Hfld'''
  have hcast_br : live_place_pts T env p (.own 1) (.Tuple [.Ptr (heapPtr.widen none), .Tuple []]) (.Tuple [(Size.ZERO, nonNullTy .None), (off1, allocTy)] hdLay none) ⊢@{IProp GF} live_place_pts T env p (.own 1) (.Tuple [.Ptr (heapPtr.widen none), .Tuple []]) boxRawTy := by rw [← hbr]
  ihave Hpt_br'' := hcast_br $$ Hpt_tup'; ihave Hpt_bx := hiff.mpr $$ Hpt_br''; obtain ⟨bs_u8, _, henc_raw, _⟩ := encodePtr_eq_ret T heapPtr hinb_hp
  let bs : SpecList (AbstractByte (BasicProvenance Unit)) := SpecList.mapWithIdx bs_u8 fun i b => AbstractByte.Init b (heapPtr.provenance.map fun pv => ⟨pv, i⟩)
  have hdec_ptr : OptionT.run (@decodePtr T _ (BasicProvenance Unit) instBEqProd bs) = .ret (some heapPtr) := decodePtr_encodePtr_ret T heapPtr bs ((runPanic_eq_ok_iff _ _).mpr henc_raw)
  have henc_nn : (nonNullTy .None).encode T (.Ptr (heapPtr.widen none)) = .ret bs := by
    unfold nonNullTy; rw [Ty.encode]; unfold Ty.encode; have hwp0 : (PtrType.Raw .None).asWidePair T = .ret none := rfl; simp only [ThinPointer.widen, hwp0, Option.isNone_none, assertM, ↓reduceIte, pure_bind]; exact henc_raw
  have hdec_raw_prod : OptionT.run (@Ty.decode T _ (BasicProvenance Unit) instBEqProd (.Ptr (.Raw .None)) bs) = .ret (some (.Ptr (heapPtr.widen none))) := by
    unfold Ty.decode; have hwp0 : (PtrType.Raw .None).asWidePair T = .ret none := rfl; rw [box_opt_bind_some _ none _ (box_opt_lift_ret _ none hwp0)]; dsimp only; rw [OptionT.run_bind, hdec_ptr]; rfl
  have hdec_raw : OptionT.run (@Ty.decode T _ (Memory.Provenance (BasicMem T)) instBEqOfDecidableEq (.Ptr (.Raw .None)) bs) = .ret (some (.Ptr (heapPtr.widen none))) := by rw [(std_basicProv_beq_eq (T := T))]; exact hdec_raw_prod
  iexists (Target.ptrAlign T), (Target.ptrAlign T), (Target.ptrSize T), bs, (.Ptr (heapPtr.widen none)), (emp : IProp GF)
  isplitr; · ipureintro; refine ⟨rfl, rfl, henc_nn, hdec_raw, ?_⟩; iintro _; iapply (iwp_checkValueDerefLang_of_noSafePtrs (threadWP env TermPost) NoErrPost tid env (.Ptr (heapPtr.widen none)) (.Ptr (.Raw .None)) (by simp [Ty.hasNoSafePtrs, PtrType.safePointee])); iapply (box_ptr_val_valid_raw_none env heapPtr hinb_hp)
  isplitr; · iapply (box_ptr_val_valid_raw_none env heapPtr hinb_hp)
  isplitr; · iempintro
  iintro ⟨_, _⟩; isplitr; · ipureintro; exact ⟨trivial, hwide, hwf_dst⟩
  isplitl [Hdst]; · iexact Hdst
  isplitr; · iapply (box_ptr_val_valid_raw_none env heapPtr hinb_hp)
  iintro Hdst'; iexists callers, fr; isplitr; · ipureintro; exact ⟨rfl, trivial⟩
  iapply Hk $$ Hdst' Hr' [Hpt_bx Hback]; iunfold liveMutRefD; iunfold mutRefHandle; isplitl [Hpt_bx]; · dsimp only [p]; iframe Hpt_bx Hinb
  iexact Hback

private theorem box_step_call_1_byValue_local {T : Type} [Target T] {hlc : HasLC} {GF : BundledGFunctors}
    [InvGS_gen hlc GF] [BasicMemGS T GF] [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF]
    (hwide : Target.WidePtrWf T) (env : GlobalEnv (BasicMem T)) (TermPost : TerminationInfo → IProp GF)
    (tid : ThreadId) (exits : BbName → Thread (BasicMem T) → IProp GF)
    (callers : SpecList (StackFrame (BasicMem T))) (caller_fr : StackFrame (BasicMem T))
    (up : SpecList (ThinPointer (BasicProvenance Unit))) (blk : BasicBlock)
    (fnName : FnName) (fnPtrTy : Ty) (conv : CallingConvention)
    (argLoc retLoc : LocalName) (nb : BbName) (ub : Option BbName) (callee : Function)
    (fnPtr argPtr retPtr : ThinPointer (BasicProvenance Unit))
    (arg_ty cal_arg_ty ret_ty : Ty) (argLocCal : LocalName) (argVal : MrValue)
    (Pre : SpecList (MrValue × Ty) → IProp GF) (Post : MrValue → IProp GF)
    (hbb : caller_fr.func.blocks.get caller_fr.next_block = some blk)
    (hlen : (caller_fr.next_stmt == blk.statements.len) = true)
    (hterm : blk.terminator =
      .Call (.Constant (.FnPointer fnName) fnPtrTy) conv [.ByValue (.Load (.Local argLoc))] (.Local retLoc) (some nb) ub)
    (hfty_arg : caller_fr.func.locals.get argLoc = some arg_ty) (hget_arg : caller_fr.locals.get argLoc = some argPtr)
    (hwf_arg : arg_ty.Wf T env.prog) (hno_arg : arg_ty.hasNoSafePtrs = true)
    (hfty_ret : caller_fr.func.locals.get retLoc = some ret_ty) (hget_ret : caller_fr.locals.get retLoc = some retPtr)
    (hfn_ptr : env.fn_ptrs.get fnName = some fnPtr) (hfn_from : (env.fnFromPtr (.Ptr (fnPtr.widen none))).run = .ret (.ok callee))
    (hwf_fn : Function.Wf T callee env.prog) (hvsz : Function.localsValidSize T callee = true)
    (hconv : conv = callee.calling_convention) (hcal_ret : callee.locals.get callee.ret = some ret_ty)
    (hret_compat : checkAbiCompatibility ret_ty ret_ty = .ret true)
    (hargs : callee.args = [argLocCal]) (hcal_arg : callee.locals.get argLocCal = some cal_arg_ty)
    (harg_compat : checkAbiCompatibility arg_ty cal_arg_ty = .ret true) :
    ▷ (live_place_pts_uninit T env { ptr := retPtr.widen none, aligned := true } (.own 1) ret_ty ∗
        live_place_pts T env { ptr := argPtr.widen none, aligned := true } (.own 1) argVal arg_ty ∗
        Pre [(argVal, arg_ty)] ∗
        live_fn_spec env TermPost callee Pre Post ∗
        (∀ ret_val, Post ret_val -∗ val_valid T env ret_val ret_ty -∗
          live_place_pts T env { ptr := retPtr.widen none, aligned := true } (.own 1) ret_val ret_ty -∗
          live_place_pts T env { ptr := argPtr.widen none, aligned := true } (.own 1) argVal arg_ty -∗
          cfg_region_wp env TermPost tid exits
            { stack := callers ++ [caller_fr.jumpToBlock nb], state := .Enabled, unwind_payloads := up })) ⊢
      cfg_region_wp env TermPost tid exits { stack := callers ++ [caller_fr], state := .Enabled, unwind_payloads := up } := by
  iintro ⟨Hret, Harg, Hpre, Hfn, Hk⟩
  let Q : IProp GF := live_place_pts T env { ptr := argPtr.widen none, aligned := true } (.own 1) argVal arg_ty
  iapply (live_wp_call_frame hwide env TermPost tid exits callers caller_fr up blk fnName fnPtrTy conv
    [.ByValue (.Load (.Local argLoc))] retLoc nb ub callee fnPtr retPtr ret_ty ret_ty Pre Post
    hbb hlen hterm hfty_ret hget_ret hfn_ptr hfn_from hwf_fn hvsz hconv hcal_ret rfl hret_compat
    iprop(live_place_pts T env { ptr := argPtr.widen none, aligned := true } (.own 1) argVal arg_ty ∗ Pre [(argVal, arg_ty)])
    Q [(argVal, arg_ty)] ?_ (by rw [hargs]; rfl) ?_)
  · dsimp only [evalArgsWP]
    apply (iwp_evalArgumentLang_byValue (threadWP env TermPost) NoErrPost tid)
    iintro ⟨Ha, Hp⟩
    ihave Hld := iwp_evalValue_load_local_noSafePtrs_live (threadWP env TermPost) NoErrPost tid
      { stack := callers ++ [caller_fr], state := .Enabled, unwind_payloads := up }
      env caller_fr argLoc arg_ty argPtr (.own 1) argVal
      (Thread.curFrame_append_singleton callers caller_fr .Enabled up) hfty_arg hget_arg hwf_arg hno_arg $$ Ha
    iapply IrisITree.wpi_wand $$ Hld; iintro %res ⟨%hres, Ha'⟩; subst hres
    icases live_place_pts_extract_val_valid env { ptr := argPtr.widen none, aligned := true } (.own 1) argVal arg_ty $$ Ha' with ⟨Ha'', #Hva⟩
    dsimp only [evalArgsWP, listSep]
    isplitr; · ipureintro; exact ⟨rfl, rfl⟩
    isplitr
    · isplitr; · iexact Hva
      ipureintro; trivial
    isplitl [Hp]; · iexact Hp
    iexact Ha''
  · intro loc cval cty hc; rw [hargs] at hc; simp at hc; rcases hc with ⟨rfl, rfl, rfl⟩
    exact ⟨cal_arg_ty, hcal_arg, harg_compat, hwf_arg⟩
  · inext; isplitl [Hret]; · iexact Hret
    isplitl [Harg Hpre]
    · isplitl [Harg]; · iexact Harg
      iexact Hpre
    isplitl [Hfn]; · iexact Hfn
    iintro %rv Hq Hp Hr
    icases live_place_pts_extract_val_valid env _ _ rv ret_ty $$ Hr with ⟨Hr, #Hv⟩
    iapply Hk $$ Hp Hv Hr Hq

private theorem box_step_opt_validate_box_local {T : Type} [Target T] {hlc : HasLC} {GF : BundledGFunctors}
    [InvGS_gen hlc GF] [BasicMemGS T GF] [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF]
    (hwide : Target.WidePtrWf T) (env : GlobalEnv (BasicMem T)) (TermPost : TerminationInfo → IProp GF)
    (tid : ThreadId) (exits : BbName → Thread (BasicMem T) → IProp GF)
    (callers : SpecList (StackFrame (BasicMem T))) (func : Function)
    (locals : SpecMap LocalName (ThinPointer (BasicProvenance Unit))) (pop : StackPopAction (Memory.Provenance (BasicMem T)))
    (up : SpecList (ThinPointer (BasicProvenance Unit)))
    (bb next_bb : BbName) (stmts : List Statement) (loc : LocalName)
    (ty : Ty) (ptr : ThinPointer (BasicProvenance Unit)) (v : MrValue) (D : IProp GF)
    (hblk : func.blocks.get bb = some ⟨stmts, .Goto next_bb, .Regular⟩)
    (hstmts : stmts = [] ∨ stmts = [.Validate (.Local loc) false])
    (hfty : func.locals.get loc = some ty) (hloc : locals.get loc = some ptr) (hwf : ty.Wf T env.prog)
    (hd : D ⊢ WPi embedLangStep tid (ExceptT.run (env.checkValueDerefLang v ty)) @> langH T (threadWP env TermPost) NoErrPost; ⊤{{ _u, D }}) :
    ▷ (live_place_pts T env { ptr := ptr.widen none, aligned := true } (.own 1) v ty ∗ D ∗
        (live_place_pts T env { ptr := ptr.widen none, aligned := true } (.own 1) v ty -∗ D -∗
          cfg_region_wp env TermPost tid exits { stack := callers ++ [⟨func, locals, pop, next_bb, 0, ()⟩], state := .Enabled, unwind_payloads := up })) ⊢
      cfg_region_wp env TermPost tid exits { stack := callers ++ [⟨func, locals, pop, bb, 0, ()⟩], state := .Enabled, unwind_payloads := up } := by
  iintro ⟨Hp, HD, Hk⟩
  let fr0 : StackFrame (BasicMem T) := ⟨func, locals, pop, bb, 0, ()⟩
  rcases hstmts with rfl | rfl
  · iapply (live_wp_goto env TermPost tid exits callers fr0 up ⟨[], .Goto next_bb, .Regular⟩ next_bb hblk (by simp [fr0, SpecList.len]) rfl)
    inext; dsimp only [fr0, StackFrame.jumpToBlock]; iapply Hk $$ Hp HD
  · iapply (live_wp_validate_local_ptr hwide env TermPost tid exits callers fr0 up ⟨[.Validate (.Local loc) false], .Goto next_bb, .Regular⟩ loc false ty ptr v D
      hblk (by simp [fr0, SpecList.len]) rfl hfty hloc hwf hd)
    inext; isplitl [Hp]; { iexact Hp }; isplitl [HD]; { iexact HD }
    iintro Hp' HD'
    iapply (live_wp_goto env TermPost tid exits callers { fr0 with next_stmt := fr0.next_stmt + 1 } up ⟨[.Validate (.Local loc) false], .Goto next_bb, .Regular⟩ next_bb
      hblk (by simp [fr0, SpecList.len]) rfl)
    inext; dsimp only [fr0, StackFrame.jumpToBlock] at *; iapply Hk $$ Hp' HD'

end BoxHelpers

/-! ## Section 2: `alloc::alloc::exchange_malloc` (`arc mono #22`, `bbs=29`) -/

section ExchangeMalloc

theorem box_nodup_get_ne {α : Type} : ∀ {l : List α} (_ : l.Nodup)
    (i j : Nat) (_ : i < l.length) (_ : j < l.length) (_ : i ≠ j), l[i] ≠ l[j]
  | _ :: _, _, 0, 0, _, _, hij => absurd rfl hij
  | x :: xs, hn, 0, j + 1, _, hj, _ => fun heq =>
    have hj' : j < xs.length := Nat.lt_of_succ_lt_succ hj
    (List.nodup_cons.mp hn).1 (by rw [show x = xs[j]'hj' from heq]; exact List.getElem_mem hj')
  | x :: xs, hn, i + 1, 0, hi, _, _ => fun heq =>
    have hi' : i < xs.length := Nat.lt_of_succ_lt_succ hi
    (List.nodup_cons.mp hn).1 (by rw [show x = xs[i]'hi' from heq.symm]; exact List.getElem_mem hi')
  | _ :: xs, hn, i + 1, j + 1, hi, hj, hij =>
    box_nodup_get_ne (List.nodup_cons.mp hn).2 i j
      (Nat.lt_of_succ_lt_succ hi) (Nat.lt_of_succ_lt_succ hj) (fun h => hij (congrArg Nat.succ h))

private theorem box_call_2_ptr1 {T : Type} [Target T] {hlc : HasLC} {GF : BundledGFunctors}
    [InvGS_gen hlc GF] [BasicMemGS T GF] [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF]
    (hwide : Target.WidePtrWf T)
    (env : GlobalEnv (BasicMem T)) (TermPost : TerminationInfo → IProp GF) (tid : ThreadId)
    (exits : BbName → Thread (BasicMem T) → IProp GF) (callers : SpecList (StackFrame (BasicMem T)))
    (caller_fr : StackFrame (BasicMem T)) (up : SpecList (ThinPointer (BasicProvenance Unit)))
    (blk : BasicBlock) (fnName : FnName) (fnPtrTy : Ty) (conv : CallingConvention)
    (arg1 arg2 retLoc : LocalName) (nb : BbName) (ub : Option BbName) (callee : Function)
    (fnPtr p1 p2 retPtr : ThinPointer (BasicProvenance Unit)) (ty1 ty2 cal_ty1 cal_ty2 ret_ty : Ty)
    (cal1 cal2 : LocalName) (v1 v2 : MrValue) (D1 : IProp GF)
    (Pre : SpecList (MrValue × Ty) → IProp GF) (Post : MrValue → IProp GF)
    (hbb : caller_fr.func.blocks.get caller_fr.next_block = some blk)
    (hlen : (caller_fr.next_stmt == blk.statements.len) = true)
    (hterm : blk.terminator = .Call (.Constant (.FnPointer fnName) fnPtrTy) conv [.InPlace (.Local arg1), .InPlace (.Local arg2)] (.Local retLoc) (some nb) ub)
    (hfty1 : caller_fr.func.locals.get arg1 = some ty1) (hget1 : caller_fr.locals.get arg1 = some p1)
    (hwf1 : ty1.Wf T env.prog)
    (hd1 : D1 ⊢ WPi embedLangStep tid (ExceptT.run (env.checkValueDerefLang v1 ty1)) @> langH T (threadWP env TermPost) NoErrPost; ⊤{{ _u, D1 }})
    (hfty2 : caller_fr.func.locals.get arg2 = some ty2) (hget2 : caller_fr.locals.get arg2 = some p2)
    (hwf2 : ty2.Wf T env.prog) (hno2 : ty2.hasNoSafePtrs = true)
    (hfty_ret : caller_fr.func.locals.get retLoc = some ret_ty) (hget_ret : caller_fr.locals.get retLoc = some retPtr)
    (hfn_ptr : env.fn_ptrs.get fnName = some fnPtr) (hfn_from : (env.fnFromPtr (.Ptr (fnPtr.widen none))).run = .ret (.ok callee))
    (hwf_fn : Function.Wf T callee env.prog) (hvsz : Function.localsValidSize T callee = true)
    (hconv : conv = callee.calling_convention) (hcal_ret : callee.locals.get callee.ret = some ret_ty)
    (hret_compat : checkAbiCompatibility ret_ty ret_ty = .ret true)
    (hargs : callee.args = [cal1, cal2]) (hcal1 : callee.locals.get cal1 = some cal_ty1) (hcal2 : callee.locals.get cal2 = some cal_ty2)
    (hcompat1 : checkAbiCompatibility ty1 cal_ty1 = .ret true) (hcompat2 : checkAbiCompatibility ty2 cal_ty2 = .ret true) :
    ▷ (live_place_pts_uninit T env { ptr := retPtr.widen none, aligned := true } (.own 1) ret_ty ∗
        live_place_pts T env { ptr := p1.widen none, aligned := true } (.own 1) v1 ty1 ∗ D1 ∗
        live_place_pts T env { ptr := p2.widen none, aligned := true } (.own 1) v2 ty2 ∗
        Pre [(v1, ty1), (v2, ty2)] ∗ live_fn_spec env TermPost callee Pre Post ∗
        (∀ ret_val, Post ret_val -∗ val_valid T env ret_val ret_ty -∗
          live_place_pts T env { ptr := retPtr.widen none, aligned := true } (.own 1) ret_val ret_ty -∗
          live_place_pts_uninit T env { ptr := p1.widen none, aligned := true } (.own 1) ty1 -∗ D1 -∗
          live_place_pts_uninit T env { ptr := p2.widen none, aligned := true } (.own 1) ty2 -∗
          cfg_region_wp env TermPost tid exits
            { stack := callers ++ [caller_fr.jumpToBlock nb], state := .Enabled, unwind_payloads := up })) ⊢
      cfg_region_wp env TermPost tid exits { stack := callers ++ [caller_fr], state := .Enabled, unwind_payloads := up } := by
  iintro ⟨Hret, H1, HD1, H2, Hpre, Hfn, Hk⟩
  let Q : IProp GF := iprop(live_place_pts_uninit T env { ptr := p1.widen none, aligned := true } (.own 1) ty1 ∗
    D1 ∗ live_place_pts_uninit T env { ptr := p2.widen none, aligned := true } (.own 1) ty2)
  iapply (live_wp_call_frame hwide env TermPost tid exits callers caller_fr up blk fnName fnPtrTy conv
    [.InPlace (.Local arg1), .InPlace (.Local arg2)] retLoc nb ub callee fnPtr retPtr ret_ty ret_ty Pre Post
    hbb hlen hterm hfty_ret hget_ret hfn_ptr hfn_from hwf_fn hvsz hconv hcal_ret rfl hret_compat
    iprop(live_place_pts T env { ptr := p1.widen none, aligned := true } (.own 1) v1 ty1 ∗ D1 ∗
      live_place_pts T env { ptr := p2.widen none, aligned := true } (.own 1) v2 ty2 ∗ Pre [(v1, ty1), (v2, ty2)])
    Q [(v1, ty1), (v2, ty2)] ?_ (by rw [hargs]; rfl) ?_)
  · iintro ⟨Ha1, Hd1, Ha2, Hp⟩
    iapply (evalArgsWP_inPlace_local_ptr env TermPost tid arg1 [.InPlace (.Local arg2)] callers caller_fr up ty1 p1 v1 D1 hfty1 hget1 hwf1 hd1)
    isplitl [Ha1]; { iexact Ha1 }; isplitl [Hd1]; { iexact Hd1 }
    iintro Hu1 #Hv1 Hd1'
    iapply (evalArgsWP_inPlace_local_noSafePtrs env TermPost tid arg2 [] callers caller_fr up ty2 p2 v2 hfty2 hget2 hwf2 hno2)
    isplitl [Ha2]; { iexact Ha2 }
    iintro Hu2 #Hv2; dsimp only [evalArgsWP, listSep]
    isplitr; · ipureintro; exact ⟨rfl, rfl⟩
    isplitr; · isplitr; · iexact Hv1
               isplitr; · iexact Hv2
               ipureintro; trivial
    isplitl [Hp]; · iexact Hp
    isplitl [Hu1]; · iexact Hu1
    isplitl [Hd1']; · iexact Hd1'
    iexact Hu2
  · intro loc cval cty hc; rw [hargs] at hc; simp at hc; rcases hc with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
    · exact ⟨cal_ty1, hcal1, hcompat1, hwf1⟩
    · exact ⟨cal_ty2, hcal2, hcompat2, hwf2⟩
  · inext; isplitl [Hret]; { iexact Hret }
    isplitl [H1 HD1 H2 Hpre]; · iframe H1 HD1 H2 Hpre
    isplitl [Hfn]; { iexact Hfn }
    iintro %rv ⟨Hu1, Hd1', Hu2⟩ Hp Hr
    icases live_place_pts_extract_val_valid env _ _ rv ret_ty $$ Hr with ⟨Hr, #Hv⟩
    iapply Hk $$ Hp Hv Hr Hu1 Hd1' Hu2

private theorem std_exchangeMalloc_b23_tail {T : Type} [Target T] (hwide : Target.WidePtrWf T)
    (hptrSize : Target.ptrSize T = Size.fromBytesConst 8) (hptrAlign : Target.ptrAlign T = ⟨3⟩)
    {hlc : HasLC} {GF : BundledGFunctors} [InvGS_gen hlc GF] [BasicMemGS T GF]
    [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF]
    (env : GlobalEnv (BasicMem T)) (TermPost : TerminationInfo → IProp GF)
    (func allocFn asMutPtrFn : Function)
    (allocName asMutPtrName : FnName) (allocPtr asMutPtrPtr : ThinPointer (BasicProvenance Unit))
    (t2 t3 t4 t7 t8 t9 t10 t11 t12 t15 : LocalName)
    (b7 b11 b12 b13 b16 b19 b20 b23 b24 b28 : BbName) (ub ub1 ub2 : Option BbName)
    (nb : BbName) (b23_prefix b24_stmts b28_stmts : List Statement)
    (elemTy : Ty) (sz : Size) (al : Align) (d : Int)
    (tid : ThreadId) (callers : SpecList (StackFrame (BasicMem T))) (caller_fr : StackFrame (BasicMem T))
    (up : SpecList (ThinPointer (BasicProvenance Unit)))
    (caller_ret_ptr ret_ptr p1 pt7 pt8 pt10 pt15 zstPtr : ThinPointer (BasicProvenance Unit))
    (id0 id1 id7 id8 id10 id15 : AllocId)
    (k23 : Nat) (b23_locs : SpecMap LocalName (ThinPointer (BasicProvenance Unit)))
    (hret : func.ret = ln 0) (ht7_ge : compare (ln 2) t7 ≠ .gt) (ht8_ge : compare (ln 2) t8 ≠ .gt)
    (ht9_ge : compare (ln 2) t9 ≠ .gt) (ht11_ge : compare (ln 2) t11 ≠ .gt) (ht12_ge : compare (ln 2) t12 ≠ .gt)
    (ht_nodup : [ln 0, ln 1, t2, t3, t4, t7, t8, t9, t10, t11, t12, t15].Nodup)
    (hf0 : func.locals.get (ln 0) = some stdThinRawTy) (hf1 : func.locals.get (ln 1) = some stdLayoutTy)
    (hft7 : func.locals.get t7 = some stdResultSliceNonNullAllocErrorTy)
    (hft8 : func.locals.get t8 = some stdGlobalRefTy) (hft9 : func.locals.get t9 = some stdLayoutTy)
    (hft10 : func.locals.get t10 = some stdI64Ty) (hft11 : func.locals.get t11 = some stdNonNullSliceTy)
    (hft12 : func.locals.get t12 = some stdNonNullSliceTy) (hft15 : func.locals.get t15 = some stdGlobalRefTy)
    (hwf_fn : func.Wf T env.prog)
    (hbb23 : func.blocks.get b23 = some ⟨
      b23_prefix ++
        [.Assign (.Local t8) (.AddrOf (.Deref (.Load (.Local t15)) unitTy) (.Ref .Immutable unitPointee)),
         .StorageLive t9, .Assign (.Local t9) (.Load (.Local (ln 1)))],
      .Call (.Constant (.FnPointer allocName) stdFnPtrTy) func.calling_convention
        [.InPlace (.Local t8), .InPlace (.Local t9)] (.Local t7) (some b24) ub1, .Regular⟩)
    (hbb24 : func.blocks.get b24 = some ⟨b24_stmts, .Goto b7, .Regular⟩)
    (hb24 : b24_stmts = [] ∨ b24_stmts = [.Validate (.Local t7) false])
    (hbb7 : func.blocks.get b7 = some ⟨
      [.StorageDead t9, .StorageDead t8,
       .Assign (.Local t10) (.UnOp (.Cast (.IntToInt stdI64IntTy)) (.GetDiscriminant (.Local t7)))],
      .Switch (.Load (.Local t10)) ⟨[(0, b12), (1, b13)]⟩ b11, .Regular⟩)
    (hbb12 : func.blocks.get b12 = some ⟨[], .Goto b16, .Regular⟩)
    (hbb16 : func.blocks.get b16 = some ⟨
      [.StorageLive t11,
       .Assign (.Local t11) (.Load (.Field (.Downcast (.Local t7) 0) 0)),
       .StorageLive t12, .Assign (.Local t12) (.Load (.Local t11))],
      .Call (.Constant (.FnPointer asMutPtrName) stdFnPtrTy) func.calling_convention
        [.InPlace (.Local t12)] (.Local (ln 0)) (some b28) ub2, .Regular⟩)
    (hbb28 : func.blocks.get b28 = some ⟨b28_stmts, .Goto b20, .Regular⟩)
    (hb28 : b28_stmts = [] ∨ b28_stmts = [.Validate (.Local (ln 0)) false])
    (hbb20 : func.blocks.get b20 = some ⟨[.StorageDead t12, .StorageDead t11, .StorageDead t7], .Goto b19, .Regular⟩)
    (hbb19 : func.blocks.get b19 = some ⟨[], .Return, .Regular⟩)
    (hal_ptr : env.fn_ptrs.get allocName = some allocPtr)
    (hal_from : (env.fnFromPtr (.Ptr (allocPtr.widen none))).run = .ret (.ok allocFn))
    (hal_wf : Function.Wf T allocFn env.prog) (hal_vsz : allocFn.localsValidSize T = true)
    (hal_conv : func.calling_convention = allocFn.calling_convention)
    (hal_ret : allocFn.locals.get allocFn.ret = some stdResultSliceNonNullAllocErrorTy)
    (hal_args : ∃ a1 a2, allocFn.args = [a1, a2] ∧
      allocFn.locals.get a1 = some stdGlobalRefTy ∧ allocFn.locals.get a2 = some stdLayoutTy)
    (hmp_ptr : env.fn_ptrs.get asMutPtrName = some asMutPtrPtr)
    (hmp_from : (env.fnFromPtr (.Ptr (asMutPtrPtr.widen none))).run = .ret (.ok asMutPtrFn))
    (hmp_wf : Function.Wf T asMutPtrFn env.prog) (hmp_vsz : asMutPtrFn.localsValidSize T = true)
    (hmp_conv : func.calling_convention = asMutPtrFn.calling_convention)
    (hmp_ret : asMutPtrFn.locals.get asMutPtrFn.ret = some stdThinRawTy)
    (hmp_args : ∃ a, asMutPtrFn.args = [a] ∧ asMutPtrFn.locals.get a = some stdNonNullSliceTy)
    (hprov0 : ret_ptr.provenance = some (id0, ())) (hprov1 : p1.provenance = some (id1, ()))
    (hprov7 : pt7.provenance = some (id7, ())) (hprov8 : pt8.provenance = some (id8, ()))
    (hprov10 : pt10.provenance = some (id10, ())) (hprov15 : pt15.provenance = some (id15, ()))
    (hpt7_al : (⟨3⟩ : Align).isAligned pt7.addr = true)
    (hpt7_addr_inb : SpecInt.inBounds pt7.addr .Unsigned (Target.ptrSize T) = true)
    (hpt7_end_inb : SpecInt.inBounds (pt7.addr + 16) .Unsigned (Target.ptrSize T) = true)
    (hk23_len : (k23 == (SpecList.len (b23_prefix ++
      [.Assign (.Local t8) (.AddrOf (.Deref (.Load (.Local t15)) unitTy) (.Ref .Immutable unitPointee)),
       .StorageLive t9, .Assign (.Local t9) (.Load (.Local (ln 1)))]))) = false)
    (hk23_0 : SpecList.indexAtM (b23_prefix ++
      [.Assign (.Local t8) (.AddrOf (.Deref (.Load (.Local t15)) unitTy) (.Ref .Immutable unitPointee)),
       .StorageLive t9, .Assign (.Local t9) (.Load (.Local (ln 1)))]) k23 =
      .ret (.Assign (.Local t8) (.AddrOf (.Deref (.Load (.Local t15)) unitTy) (.Ref .Immutable unitPointee))))
    (hk23_1 : SpecList.indexAtM (b23_prefix ++
      [.Assign (.Local t8) (.AddrOf (.Deref (.Load (.Local t15)) unitTy) (.Ref .Immutable unitPointee)),
       .StorageLive t9, .Assign (.Local t9) (.Load (.Local (ln 1)))]) (k23 + 1) =
      .ret (.StorageLive t9))
    (hk23_2 : SpecList.indexAtM (b23_prefix ++
      [.Assign (.Local t8) (.AddrOf (.Deref (.Load (.Local t15)) unitTy) (.Ref .Immutable unitPointee)),
       .StorageLive t9, .Assign (.Local t9) (.Load (.Local (ln 1)))]) (k23 + 1 + 1) =
      .ret (.Assign (.Local t9) (.Load (.Local (ln 1)))))
    (hk23_end : ((k23 + 1 + 1 + 1) == SpecList.len (b23_prefix ++
      [.Assign (.Local t8) (.AddrOf (.Deref (.Load (.Local t15)) unitTy) (.Ref .Immutable unitPointee)),
       .StorageLive t9, .Assign (.Local t9) (.Load (.Local (ln 1)))])) = true)
    (hlive_b23 : LiveLocals (ln 2) b23_locs [(t8, pt8), (t7, pt7), (t15, pt15), (t10, pt10), (ln 0, ret_ptr), (ln 1, p1)]) :
    ((∀ (p_g : Pointer (BasicProvenance Unit)) (dq_g : DFrac),
        live_fn_spec env TermPost allocFn
          (fun args => iprop(⌜args = [(.Ptr p_g, stdGlobalRefTy), (stdLayoutVal sz.bytes d, stdLayoutTy)] ∧
              p_g.metadata = none⌝ ∗
            live_place_pts T env { ptr := p_g, aligned := true } dq_g (.Tuple []) unitTy ∗
            live_place_inbounds T { ptr := p_g, aligned := true } ⟨0⟩))
          (fun rv => iprop((∃ (aid : AllocId) (ptr : ThinPointer (BasicProvenance Unit)),
              ⌜rv = .Variant 0 (.Tuple [.Ptr (ptr.widen (some (.ElementCount sz.bytes)))]) ∧
                ptr.addr > 0 ∧ al.isAligned ptr.addr = true ∧
                SpecInt.inBounds (ptr.addr + sz.bytes) .Unsigned (Target.ptrSize T) = true ∧
                SpecInt.inBounds ptr.addr .Unsigned (Target.ptrSize T) = true ∧
                ptr.provenance = some (aid, ())⌝ ∗
              stackSlotTok T aid .Heap ptr.addr sz al ∗
              live_place_pts_uninit T env { ptr := ptr.widen none, aligned := true } (.own 1) elemTy) ∗
            live_place_pts T env { ptr := p_g, aligned := true } dq_g (.Tuple []) unitTy ∗
            live_place_inbounds T { ptr := p_g, aligned := true } ⟨0⟩))) ∗
      (∀ (thin_ptr : ThinPointer (BasicProvenance Unit)) (cnt : Int),
        live_fn_spec env TermPost asMutPtrFn
          (fun args => iprop(⌜args = [(.Ptr (thin_ptr.widen (some (.ElementCount cnt))), stdNonNullSliceTy)] ∧
              SpecInt.inBounds thin_ptr.addr .Unsigned (Target.ptrSize T) = true ∧ thin_ptr.addr ≠ 0⌝))
          (fun rv => iprop(⌜rv = .Ptr (thin_ptr.widen none)⌝))) ∗
      live_place_pts T env { ptr := zstPtr.widen none, aligned := true } .discard (.Tuple []) unitTy ∗
      live_place_inbounds T { ptr := zstPtr.widen none, aligned := true } ⟨0⟩ ∗
      live_place_pts T env { ptr := pt15.widen none, aligned := true } (.own 1) (.Ptr (zstPtr.widen none)) stdGlobalRefTy ∗
      live_place_pts_uninit T env { ptr := pt8.widen none, aligned := true } (.own 1) stdGlobalRefTy ∗
      live_place_pts_uninit T env { ptr := pt7.widen none, aligned := true } (.own 1) stdResultSliceNonNullAllocErrorTy ∗
      live_place_pts T env { ptr := p1.widen none, aligned := true } (.own 1) (stdLayoutVal sz.bytes d) stdLayoutTy ∗
      live_place_pts_uninit T env { ptr := pt10.widen none, aligned := true } (.own 1) stdI64Ty ∗
      stackSlotTok T id0 .Stack ret_ptr.addr (Target.ptrSize T) (Target.ptrAlign T) ∗
      live_place_pts_uninit T env { ptr := ret_ptr.widen none, aligned := true } (.own 1) stdThinRawTy ∗
      stackSlotTok T id1 .Stack p1.addr ⟨16⟩ ⟨3⟩ ∗
      stackSlotTok T id10 .Stack pt10.addr ⟨8⟩ (min ⟨3⟩ (Target.intMaxAlign T)) ∗
      stackSlotTok T id15 .Stack pt15.addr (Target.ptrSize T) (Target.ptrAlign T) ∗
      stackSlotTok T id7 .Stack pt7.addr ⟨16⟩ ⟨3⟩ ∗
      stackSlotTok T id8 .Stack pt8.addr (Target.ptrSize T) (Target.ptrAlign T) ∗
      live_place_pts_uninit T env { ptr := caller_ret_ptr.widen none, aligned := true } (.own 1) stdThinRawTy ∗
      (∀ ret_val caller_th',
        ⌜({ stack := callers ++ [caller_fr], state := .Enabled, unwind_payloads := up } : Thread (BasicMem T)).jumpToBlock nb = .ret caller_th'⌝ -∗
        (∃ (aid : AllocId) (ptr : ThinPointer (BasicProvenance Unit)),
          ⌜ret_val = .Ptr (ptr.widen none) ∧ ptr.addr > 0 ∧ al.isAligned ptr.addr = true ∧
            SpecInt.inBounds (ptr.addr + sz.bytes) .Unsigned (Target.ptrSize T) = true ∧
            SpecInt.inBounds ptr.addr .Unsigned (Target.ptrSize T) = true ∧ ptr.provenance = some (aid, ())⌝ ∗
          stackSlotTok T aid .Heap ptr.addr sz al ∗
          live_place_pts_uninit T env { ptr := ptr.widen none, aligned := true } (.own 1) elemTy) -∗
        live_place_pts T env { ptr := caller_ret_ptr.widen none, aligned := true } (.own 1) ret_val stdThinRawTy -∗
        threadWP env TermPost tid caller_th')) ⊢
      cfg_region_wp env TermPost tid (fun _ _ => iprop(False))
        { stack := (callers ++ [caller_fr]) ++
            [(⟨func, b23_locs, .BackToCaller (some nb) ub caller_ret_ptr, b23, k23, ()⟩ : StackFrame (BasicMem T))],
          state := .Enabled, unwind_payloads := up } := by
  have hne01 := box_nodup_get_ne ht_nodup 0 1 (by simp) (by simp) (by decide); have hne0_10 := box_nodup_get_ne ht_nodup 0 8 (by simp) (by simp) (by decide)
  have hne1_10 := box_nodup_get_ne ht_nodup 1 8 (by simp) (by simp) (by decide); have hne0_15 := box_nodup_get_ne ht_nodup 0 11 (by simp) (by simp) (by decide)
  have hne1_15 := box_nodup_get_ne ht_nodup 1 11 (by simp) (by simp) (by decide); have hne10_15 := box_nodup_get_ne ht_nodup 8 11 (by simp) (by simp) (by decide)
  have hne07 := box_nodup_get_ne ht_nodup 0 5 (by simp) (by simp) (by decide); have hne17 := box_nodup_get_ne ht_nodup 1 5 (by simp) (by simp) (by decide)
  have hne10_7 := box_nodup_get_ne ht_nodup 8 5 (by simp) (by simp) (by decide); have hne15_7 := box_nodup_get_ne ht_nodup 11 5 (by simp) (by simp) (by decide)
  have hne08 := box_nodup_get_ne ht_nodup 0 6 (by simp) (by simp) (by decide); have hne18 := box_nodup_get_ne ht_nodup 1 6 (by simp) (by simp) (by decide)
  have hne10_8 := box_nodup_get_ne ht_nodup 8 6 (by simp) (by simp) (by decide); have hne15_8 := box_nodup_get_ne ht_nodup 11 6 (by simp) (by simp) (by decide)
  have hne78 := box_nodup_get_ne ht_nodup 5 6 (by simp) (by simp) (by decide); have hne09 := box_nodup_get_ne ht_nodup 0 7 (by simp) (by simp) (by decide)
  have hne19 := box_nodup_get_ne ht_nodup 1 7 (by simp) (by simp) (by decide); have hne10_9 := box_nodup_get_ne ht_nodup 8 7 (by simp) (by simp) (by decide)
  have hne15_9 := box_nodup_get_ne ht_nodup 11 7 (by simp) (by simp) (by decide); have hne79 := box_nodup_get_ne ht_nodup 5 7 (by simp) (by simp) (by decide)
  have hne89 := box_nodup_get_ne ht_nodup 6 7 (by simp) (by simp) (by decide); have hne0_11 := box_nodup_get_ne ht_nodup 0 9 (by simp) (by simp) (by decide)
  have hne1_11 := box_nodup_get_ne ht_nodup 1 9 (by simp) (by simp) (by decide); have hne10_11 := box_nodup_get_ne ht_nodup 8 9 (by simp) (by simp) (by decide)
  have hne15_11 := box_nodup_get_ne ht_nodup 11 9 (by simp) (by simp) (by decide); have hne7_11 := box_nodup_get_ne ht_nodup 5 9 (by simp) (by simp) (by decide)
  have hne0_12 := box_nodup_get_ne ht_nodup 0 10 (by simp) (by simp) (by decide); have hne1_12 := box_nodup_get_ne ht_nodup 1 10 (by simp) (by simp) (by decide)
  have hne10_12 := box_nodup_get_ne ht_nodup 8 10 (by simp) (by simp) (by decide); have hne15_12 := box_nodup_get_ne ht_nodup 11 10 (by simp) (by simp) (by decide)
  have hne7_12 := box_nodup_get_ne ht_nodup 5 10 (by simp) (by simp) (by decide); have hne11_12 := box_nodup_get_ne ht_nodup 9 10 (by simp) (by simp) (by decide)
  have hwf0 : stdThinRawTy.Wf T env.prog := (Function.wf_locals_get hwf_fn hf0).1; have hwf1 : stdLayoutTy.Wf T env.prog := (Function.wf_locals_get hwf_fn hf1).1
  have hwf7 : stdResultSliceNonNullAllocErrorTy.Wf T env.prog := (Function.wf_locals_get hwf_fn hft7).1; have hwf8 : stdGlobalRefTy.Wf T env.prog := (Function.wf_locals_get hwf_fn hft8).1
  have hwf9 : stdLayoutTy.Wf T env.prog := (Function.wf_locals_get hwf_fn hft9).1; have hwf10 : stdI64Ty.Wf T env.prog := (Function.wf_locals_get hwf_fn hft10).1
  have hwf11 : stdNonNullSliceTy.Wf T env.prog := (Function.wf_locals_get hwf_fn hft11).1; have hwf12 : stdNonNullSliceTy.Wf T env.prog := (Function.wf_locals_get hwf_fn hft12).1
  have hwf15 : stdGlobalRefTy.Wf T env.prog := (Function.wf_locals_get hwf_fn hft15).1; have hno0 : stdThinRawTy.hasNoSafePtrs = true := by simp [Ty.hasNoSafePtrs, PtrType.safePointee]
  have hno_res : stdResultSliceNonNullAllocErrorTy.hasNoSafePtrs = true := stdResultSliceNonNullAllocErrorTy_hasNoSafePtrs
  have hno_nn_sl : stdNonNullSliceTy.hasNoSafePtrs = true := stdNonNullSliceTy_hasNoSafePtrs
  have hlay0 : stdThinRawTy.layout? T = some (.Sized (Target.ptrSize T) (Target.ptrAlign T)) := std_rawPtr_layout?_none T
  have hlay1 : stdLayoutTy.layout? T = some (.Sized ⟨16⟩ ⟨3⟩) := stdLayoutTy_layout? T
  have hlay8 : stdGlobalRefTy.layout? T = some (.Sized (Target.ptrSize T) (Target.ptrAlign T)) := by unfold stdGlobalRefTy shrRefTy; exact box_ptr_layout?_none (.Ref .Immutable unitPointee) rfl
  have hlay10 : stdI64Ty.layout? T = some (.Sized ⟨8⟩ (min ⟨3⟩ (Target.intMaxAlign T))) := rfl
  have hlay11 : stdNonNullSliceTy.layout? T = some (.Sized ((Target.ptrSize T).mulNat 2) (Target.ptrAlign T)) := by unfold stdNonNullSliceTy; exact std_rawPtr_layout?_elem T
  have hsz1 := ty_wf_layout_sized_validSize T env.prog stdLayoutTy _ _ hwf1 hlay1; have hsz11 := ty_wf_layout_sized_validSize T env.prog stdNonNullSliceTy _ _ hwf11 hlay11
  have hrl0 : func.locals.get func.ret = some stdThinRawTy := by rw [hret]; exact hf0
  have hsz_u : env.computeSize unitPointee.layout (zstPtr.widen none).metadata = .ret Size.ZERO := by simp [unitPointee, ThinPointer.widen]; rfl
  have hal_u : env.computeAlign unitPointee.layout (zstPtr.widen none).metadata = .ret Align.ONE := by simp [unitPointee, ThinPointer.widen]; rfl
  obtain ⟨aa1, aa2, hal_args, hal_a1, hal_a2⟩ := hal_args; obtain ⟨amp, hmp_args, hmp_a1⟩ := hmp_args
  iintro ⟨#HalFn, #HmpFn, #Hzst_pts, #Hzst_inb, Hpt15, Hun8, Hun7, Hp1, Hun10, Htok0, Hun0, Htok1, Htok10, Htok15, Htok7, Htok8, Hdst, Hcont⟩
  icases live_place_pts_extract_val_valid env { ptr := pt15.widen none, aligned := true } (.own 1)
    (.Ptr (zstPtr.widen none)) stdGlobalRefTy $$ Hpt15 with ⟨Hpt15, #Hv15⟩
  icases live_ptr_valid_of_val_valid env (.Ptr (zstPtr.widen none)) (.Ref .Immutable unitPointee) $$ Hv15 with
    ⟨%zst_ptr', %heq_z, #Hpv_zst⟩
  cases heq_z
  have hlen23 : SpecList.len (b23_prefix ++
      [.Assign (.Local t8) (.AddrOf (.Deref (.Load (.Local t15)) unitTy) (.Ref .Immutable unitPointee)),
       .StorageLive t9, .Assign (.Local t9) (.Load (.Local (ln 1)))]) = ↑(k23 + 1 + 1 + 1) :=
    (eq_of_beq hk23_end).symm
  have hk23_2_ne : (((↑k23 + 1 + 1 : Int) == SpecList.len (b23_prefix ++
      [.Assign (.Local t8) (.AddrOf (.Deref (.Load (.Local t15)) unitTy) (.Ref .Immutable unitPointee)),
       .StorageLive t9, .Assign (.Local t9) (.Load (.Local (ln 1)))])) = false) := by
    rw [hlen23]; apply beq_false_of_ne; omega
  have hk23_1_ne : (((↑k23 + 1 : Int) == SpecList.len (b23_prefix ++
      [.Assign (.Local t8) (.AddrOf (.Deref (.Load (.Local t15)) unitTy) (.Ref .Immutable unitPointee)),
       .StorageLive t9, .Assign (.Local t9) (.Load (.Local (ln 1)))])) = false) := by
    rw [hlen23]; apply beq_false_of_ne; omega
  have hk23_end' : (((↑k23 + 1 + 1 + 1 : Int) == SpecList.len (b23_prefix ++
      [.Assign (.Local t8) (.AddrOf (.Deref (.Load (.Local t15)) unitTy) (.Ref .Immutable unitPointee)),
       .StorageLive t9, .Assign (.Local t9) (.Load (.Local (ln 1)))])) = true) := by
    rw [hlen23]; simp
  iapply (live_wp_assign_addrOf_deref_local_uninit hwide env TermPost tid (fun _ _ => iprop(False)) (callers ++ [caller_fr]) _ up _
    t8 t15 (.Ref .Immutable unitPointee) (.Ref .Immutable unitPointee) unitPointee unitPointee unitTy
    ⟨0⟩ ⟨0⟩ pt8 pt15 (zstPtr.widen none) (.own 1) .discard (.Tuple []))
  { exact hbb23 }; { exact hk23_len }; { exact hk23_0 }; { exact hft8 }; { exact hlive_b23.get (by live_mem) }; { exact hft15 }; { exact hlive_b23.get (by live_mem) }
  { exact hwf8 }; { exact hwf15 }; { rfl }; { rfl }; { rfl }; { exact hal_u }; { exact hal_u }; { exact hsz_u }; { exact hsz_u }; { exact box_unitTy_layout? T }
  inext; isplitl [Hun8]; { iexact Hun8 }; isplitl [Hpt15]; { iexact Hpt15 }
  isplitl []; { iexact Hzst_pts }; isplitr; { iexact Hzst_inb }; isplitr; { iexact Hpv_zst }; iintro Hpt8 Hpt15 _ _; dsimp only
  iapply (live_wp_storageLive_fresh (loc := t9)); { exact hbb23 }; { exact hk23_1_ne }; { exact hk23_1 }; { exact hft9 }; { exact hlay1 }
  { exact hlive_b23.get_none (by repeat first | exact std_hasLocal_nil _ | apply std_hasLocal_cons_ne (by first | exact hne89 | exact hne79 | exact hne15_9 | exact hne10_9 | exact hne09 | exact hne19)) }
  { exact hsz1 }; inext; iintro %id9 %addr9 %_ Htok9 Hun9; let pt9 : ThinPointer (BasicProvenance Unit) := { addr := addr9, provenance := some (id9, ()) }
  have hlive_b23 := (hlive_b23.insert_fresh (loc := t9) pt9 ht9_ge (by repeat first | exact std_hasLocal_nil _ | apply std_hasLocal_cons_ne (by first | exact hne89 | exact hne79 | exact hne15_9 | exact hne10_9 | exact hne09 | exact hne19))).2; dsimp only
  iapply (live_wp_assign_load_local_uninit hwide env TermPost tid (fun _ _ => iprop(False)) (callers ++ [caller_fr]) _ up _ t9 (ln 1) stdLayoutTy pt9 p1 (.own 1) (stdLayoutVal sz.bytes d))
  { exact hbb23 }; { simpa [Int.add_assoc] using hk23_2_ne }; { exact hk23_2 }; { exact hft9 }; { exact hf1 }; { exact hlive_b23.get (by live_mem) }; { exact hlive_b23.get (by live_mem) }
  { exact hwf1 }; { exact stdLayoutTy_hasNoSafePtrs }; inext; isplitl [Hun9]; { iexact Hun9 }; isplitl [Hp1]; { iexact Hp1 }; iintro Hpt9 Hp1; dsimp only
  let Pre_al : SpecList (MrValue × Ty) → IProp GF := fun args => iprop(
    ⌜args = [(.Ptr (zstPtr.widen none), stdGlobalRefTy), (stdLayoutVal sz.bytes d, stdLayoutTy)] ∧ (zstPtr.widen none).metadata = none⌝ ∗
    live_place_pts T env { ptr := zstPtr.widen none, aligned := true } .discard (.Tuple []) unitTy ∗ live_place_inbounds T { ptr := zstPtr.widen none, aligned := true } ⟨0⟩)
  let Post_al : MrValue → IProp GF := fun rv => iprop(
    (∃ (aid : AllocId) (ptr : ThinPointer (BasicProvenance Unit)),
      ⌜rv = .Variant 0 (.Tuple [.Ptr (ptr.widen (some (.ElementCount sz.bytes)))]) ∧ ptr.addr > 0 ∧ al.isAligned ptr.addr = true ∧
        SpecInt.inBounds (ptr.addr + sz.bytes) .Unsigned (Target.ptrSize T) = true ∧ SpecInt.inBounds ptr.addr .Unsigned (Target.ptrSize T) = true ∧ ptr.provenance = some (aid, ())⌝ ∗
      stackSlotTok T aid .Heap ptr.addr sz al ∗ live_place_pts_uninit T env { ptr := ptr.widen none, aligned := true } (.own 1) elemTy) ∗
    live_place_pts T env { ptr := zstPtr.widen none, aligned := true } .discard (.Tuple []) unitTy ∗ live_place_inbounds T { ptr := zstPtr.widen none, aligned := true } ⟨0⟩)
  let D_al : IProp GF := iprop(live_place_pts T env { ptr := zstPtr.widen none, aligned := true } .discard (.Tuple []) unitTy ∗ live_place_inbounds T { ptr := zstPtr.widen none, aligned := true } ⟨0⟩)
  iapply (box_call_2_ptr1 hwide env TermPost tid (fun _ _ => iprop(False)) (callers ++ [caller_fr]) _ up _
    allocName stdFnPtrTy func.calling_convention t8 t9 t7 b24 ub1 allocFn allocPtr pt8 pt9 pt7
    stdGlobalRefTy stdLayoutTy stdGlobalRefTy stdLayoutTy stdResultSliceNonNullAllocErrorTy aa1 aa2 (.Ptr (zstPtr.widen none)) (stdLayoutVal sz.bytes d) D_al Pre_al Post_al)
  { exact hbb23 }; { simpa [Int.add_assoc] using hk23_end' }; { rfl }; { exact hft8 }; { exact hlive_b23.get (by live_mem) }; { exact hwf8 }
  · iintro ⟨Hz_p, #Hz_i⟩; ihave Hchk := live_checkValueDeref_ptr_sized (threadWP env TermPost) NoErrPost tid env { ptr := zstPtr.widen none, aligned := true } .discard (.Tuple []) unitTy (.Ref .Immutable unitPointee) unitPointee ⟨0⟩ ⟨0⟩ rfl hsz_u rfl $$ [Hz_p Hz_i]; · iframe Hz_p Hz_i
    iexact Hchk
  { exact hft9 }; { exact hlive_b23.get (by live_mem) }; { exact hwf9 }; { exact stdLayoutTy_hasNoSafePtrs }; { exact hft7 }; { exact hlive_b23.get (by live_mem) }
  { exact hal_ptr }; { exact hal_from }; { exact hal_wf }; { exact hal_vsz }; { exact hal_conv }; { exact hal_ret }; { exact std_abi_self_resultSliceNonNullAllocError }
  { exact hal_args }; { exact hal_a1 }; { exact hal_a2 }; { exact std_abi_self_ref_global }; { exact std_abi_self_layout }
  inext; isplitl [Hun7]; { iexact Hun7 }; isplitl [Hpt8]; { iexact Hpt8 }; isplitr; · dsimp only [D_al]; isplitr; { iexact Hzst_pts }; iexact Hzst_inb
  isplitl [Hpt9]; { iexact Hpt9 }; isplitr; · isplitr; { ipureintro; exact ⟨rfl, rfl⟩ }; isplitr; { iexact Hzst_pts }; iexact Hzst_inb
  isplitr; { iapply HalFn }; iintro %rv_al ⟨⟨%aid, %ptr, %⟨hrv_al, hptr_pos, hptr_al, hptr_end, hptr_inb, hptr_prov⟩, Htok_heap, Hun_heap⟩, _, _⟩ _ Hpt7 Hun8' _ Hun9'; subst hrv_al; dsimp only [StackFrame.jumpToBlock]
  std_opt_val_goto hwide hlive_b23 hwf7 Hpt7 hno_res at hbb24, hft7, hb24; std_sd_un_hb hlive_b23 Htok9 Hun9' at t9 with hbb7, hft9; std_sd_un_hb hlive_b23 Htok8 Hun8' at t8 with hbb7, hft8
  have hpt7_inb := stackSlotTok_to_live_place_inbounds (GF := GF) id7 .Stack pt7.addr ⟨16⟩ ⟨3⟩; icases hpt7_inb $$ Htok7 with ⟨Htok7, #Hinb7⟩
  have hpt7_eq : ({ addr := pt7.addr, provenance := some (id7, ()) } : ThinPointer (BasicProvenance Unit)) = pt7 := by cases pt7; simp at hprov7; subst hprov7; rfl
  iapply (std_live_wp_assign_intToInt_getDiscriminant_local_uninit hwide (data := .Tuple [.Ptr (ptr.widen (some (.ElementCount sz.bytes)))]) (size := ⟨16⟩) (align := ⟨3⟩) (d := 0))
  { exact hbb7 }; { rfl }; { rfl }; { exact hft10 }; { exact hlive_b23.get (by live_mem) }; { exact hft7 }; { exact hlive_b23.get (by live_mem) }; { exact hwf10 }; { exact hwf7 }
  { decide }; { rw [hptrSize]; decide }; { exact hpt7_addr_inb }; { exact hpt7_end_inb }
  inext; isplitl [Hun10]; { iexact Hun10 }; isplitl [Hpt7]; { dsimp only [stdResultSliceNonNullAllocErrorTy]; iexact Hpt7 }; isplitr; { rw [← hpt7_eq]; iexact Hinb7 }
  iintro Hpt10 Hpt7 _; dsimp only; rw [show stdI64IntTy.bringInBounds 0 = 0 from by decide]
  iapply (std_live_wp_switch_int env TermPost tid (fun _ _ => iprop(False)) (callers ++ [caller_fr]) _ up _ t10 stdI64IntTy pt10 ⟨[(0, b12), (1, b13)]⟩ b11 b12 (.own 1) 0)
  { exact hbb7 }; { rfl }; { rfl }; { simp [SpecMap.get] }; { exact hft10 }; { exact hlive_b23.get (by live_mem) }; { exact hwf10 }
  inext; isplitl [Hpt10]; { iexact Hpt10 }; iintro Hpt10; dsimp only [StackFrame.jumpToBlock]; std_goto_hb hbb12; std_sl_hl hlive_b23 pt11 id11 hprov11 Htok11 Hun11 at t11 with hbb16, hft11, hsz11
  have hvar0 : (SpecMap.mk ([(0, { ty := .Tuple [(⟨0⟩, stdNonNullSliceTy)] ⟨⟨16⟩, ⟨3⟩, none⟩ none, tagger := SpecMap.mk [] }),
    (1, { ty := .Tuple [(⟨0⟩, .Tuple [] ⟨⟨0⟩, ⟨0⟩, none⟩ none)] ⟨⟨16⟩, ⟨3⟩, none⟩ none, tagger := SpecMap.mk [(⟨0⟩, (stdI64IntTy, 0))] })] : List (Int × Variant))).get 0 =
      some { ty := .Tuple [(⟨0⟩, stdNonNullSliceTy)] ⟨⟨16⟩, ⟨3⟩, none⟩ none, tagger := SpecMap.mk [] } := rfl
  have hfld_al0 : ∀ f ∈ ([(⟨0⟩, stdNonNullSliceTy)] : List (Offset × Ty)), ∀ fsz fal, f.2.layout? T = some (.Sized fsz fal) → fal.isAligned (pt7.addr + f.1.bytes) = true := by
    intro f hf fsz fal hfl; simp only [List.mem_cons, List.not_mem_nil, _root_.or_false] at hf; subst hf; rw [hlay11] at hfl; cases hfl; rw [hptrAlign]; simpa [Size.ZERO, Size.bytes] using hpt7_al
  iapply (std_live_wp_assign_field_load_downcast_local_uninit hwide (dq := .own 1) (vals := [.Ptr (ptr.widen (some (.ElementCount sz.bytes)))]) (v_f := .Ptr (ptr.widen (some (.ElementCount sz.bytes)))))
  { exact hbb16 }; { rfl }; { rfl }; { exact hft11 }; { exact hlive_b23.get (by live_mem) }; { exact hft7 }; { exact hlive_b23.get (by live_mem) }; { exact hwf7 }; { exact hwf11 }; { exact hno_nn_sl }
  { exact hvar0 }; { rfl }; { rfl }; { rfl }; { rfl }; { exact hlay11 }; { decide }; { rw [hptrSize]; decide }; { simpa [Size.ZERO, Size.bytes] using hpt7_addr_inb }; { exact hfld_al0 }
  inext; isplitl [Hun11]; { iexact Hun11 }; isplitl [Hpt7]; { iexact Hpt7 }; isplitr; { rw [← hpt7_eq]; iexact Hinb7 }; iintro Hpt11 Hpt7 _
  std_sl_hl hlive_b23 pt12 id12 hprov12 Htok12 Hun12 at t12 with hbb16, hft12, hsz11; std_load_un_hb hwide hlive_b23 Hun12 Hpt11 Hpt12 with hbb16, hft12, hft11, hwf11, hno_nn_sl
  let Pre_mp : SpecList (MrValue × Ty) → IProp GF := fun args => iprop(⌜args = [(.Ptr (ptr.widen (some (.ElementCount sz.bytes))), stdNonNullSliceTy)] ∧ SpecInt.inBounds ptr.addr .Unsigned (Target.ptrSize T) = true ∧ ptr.addr ≠ 0⌝)
  let Post_mp : MrValue → IProp GF := fun rv => iprop(⌜rv = .Ptr (ptr.widen none)⌝)
  iapply (std_live_wp_call_1 hwide env TermPost tid (fun _ _ => iprop(False)) (callers ++ [caller_fr]) _ up _ asMutPtrName stdFnPtrTy func.calling_convention t12 (ln 0) b28 ub2 asMutPtrFn asMutPtrPtr pt12 ret_ptr stdNonNullSliceTy stdNonNullSliceTy stdThinRawTy amp (.Ptr (ptr.widen (some (.ElementCount sz.bytes)))) Pre_mp Post_mp)
  { exact hbb16 }; { rfl }; { rfl }; { exact hft12 }; { exact hlive_b23.get (by live_mem) }; { exact hwf12 }; { exact hno_nn_sl }; { exact hf0 }; { exact hlive_b23.get (by live_mem) }
  { exact hmp_ptr }; { exact hmp_from }; { exact hmp_wf }; { exact hmp_vsz }; { exact hmp_conv }; { exact hmp_ret }; { exact std_abi_self_rawPtr .None (Or.inl rfl) }; { exact hmp_args }; { exact hmp_a1 }; { exact std_abi_self_nonNull .ElementCount (Or.inr rfl) }
  inext; isplitl [Hun0]; { iexact Hun0 }; isplitl [Hpt12]; { iexact Hpt12 }; isplitr; { ipureintro; exact ⟨rfl, hptr_inb, Int.ne_of_gt hptr_pos⟩ }; isplitr; { iapply HmpFn }
  iintro %rv_mp %hrv_mp _ Hpt0 Hun12'; subst hrv_mp; dsimp only [StackFrame.jumpToBlock]
  std_opt_val_goto hwide hlive_b23 hwf0 Hpt0 hno0 at hbb28, hf0, hb28; std_sd_un_hb hlive_b23 Htok12 Hun12' at t12 with hbb20, hft12; std_sd_hb hlive_b23 Htok11 Hpt11 at t11 with hbb20, hft11
  have hcast_pt7 : live_place_pts T env { ptr := pt7.widen none, aligned := true } (.own 1) (.Variant 0 (.Tuple [.Ptr (ptr.widen (some (.ElementCount sz.bytes)))]))
        (Ty.Enum (SpecMap.mk [(0, { ty := .Tuple [(⟨0⟩, stdNonNullSliceTy)] ⟨⟨16⟩, ⟨3⟩, none⟩ none, tagger := SpecMap.mk [] }),
          (1, { ty := .Tuple [(⟨0⟩, .Tuple [] ⟨⟨0⟩, ⟨0⟩, none⟩ none)] ⟨⟨16⟩, ⟨3⟩, none⟩ none, tagger := SpecMap.mk [(⟨0⟩, (stdI64IntTy, 0))] })])
          stdI64IntTy (.Branch ⟨0⟩ stdI64IntTy (.Known 0) (SpecMap.mk [((0, 1), .Known 1)])) ⟨16⟩ ⟨3⟩) ⊢@{IProp GF}
      live_place_pts T env { ptr := pt7.widen none, aligned := true } (.own 1) (.Variant 0 (.Tuple [.Ptr (ptr.widen (some (.ElementCount sz.bytes)))])) stdResultSliceNonNullAllocErrorTy := by unfold stdResultSliceNonNullAllocErrorTy; exact BI.entails_refl
  ihave Hpt7 := hcast_pt7 $$ Hpt7; std_sd_hb hlive_b23 Htok7 Hpt7 at t7 with hbb20, hft7; std_goto_hb hbb20
  have hloc0_ret := hlive_b23.get (by live_mem : (ln 0, ret_ptr) ∈ [(t15, pt15), (t10, pt10), (ln 0, ret_ptr), (ln 1, p1)]); rw [← hret] at hloc0_ret
  have hne15_0 : t15 ≠ ln 0 := hne0_15.symm; have hne10_0 : t10 ≠ ln 0 := hne0_10.symm
  have hperm_ret := hlive_b23.perm_ret (ret := ln 0) (ptr := ret_ptr) [(t15, pt15), (t10, pt10), (ln 1, p1)] (by live_mem)
    (by rw [std_removeLocal_cons_ne hne15_0, std_removeLocal_cons_ne hne10_0, std_removeLocal_cons_eq, std_removeLocal_cons_ne (by decide : ln 1 ≠ ln 0), std_removeLocal_nil])
  rw [← hret] at hperm_ret
  let Post_em : MrValue → IProp GF := fun rv => iprop(∃ (aid : AllocId) (ptr : ThinPointer (BasicProvenance Unit)),
    ⌜rv = .Ptr (ptr.widen none) ∧ ptr.addr > 0 ∧ al.isAligned ptr.addr = true ∧ SpecInt.inBounds (ptr.addr + sz.bytes) .Unsigned (Target.ptrSize T) = true ∧
      SpecInt.inBounds ptr.addr .Unsigned (Target.ptrSize T) = true ∧ ptr.provenance = some (aid, ())⌝ ∗ stackSlotTok T aid .Heap ptr.addr sz al ∗ live_place_pts_uninit T env { ptr := ptr.widen none, aligned := true } (.own 1) elemTy)
  iapply (live_wp_return_fn_live hwide env TermPost tid (fun _ _ => iprop(False)) caller_fr _ callers up _ nb ub caller_ret_ptr ret_ptr stdThinRawTy (.Ptr (ptr.widen none)) id0 (Target.ptrSize T) (Target.ptrAlign T) [(t15, pt15), (t10, pt10), (ln 1, p1)] Post_em)
  { exact hbb19 }; { rfl }; { rfl }; { rfl }; { exact hrl0 }; { exact hloc0_ret }; { exact hperm_ret }; { exact hprov0 }; { exact hlay0 }; { exact hwf0 }; { exact hno0 }
  isplitl [Htok0]; { iexact Htok0 }; isplitl [Hpt0]; { iexact Hpt0 }; isplitl [Hdst]; { iexact Hdst }; isplitl [Hcont]; { iexact Hcont }
  isplitr [Htok_heap Hun_heap]
  · dsimp only [StackFrame.jumpToBlock, listSep]
    isplitl [Htok15 Hpt15]; · iapply (live_local_slot_res_of_pts env func t15 pt15 id15 (Target.ptrSize T) (Target.ptrAlign T) (.Ptr (zstPtr.widen none)) stdGlobalRefTy hft15 hlay8 hprov15); isplitl [Htok15]; { iexact Htok15 }; iexact Hpt15
    isplitl [Htok10 Hpt10]; · iapply (live_local_slot_res_of_pts env func t10 pt10 id10 ⟨8⟩ (min ⟨3⟩ (Target.intMaxAlign T)) (.Int 0) stdI64Ty hft10 hlay10 hprov10); isplitl [Htok10]; { iexact Htok10 }; iexact Hpt10
    isplitl [Htok1 Hp1]; · iapply (live_local_slot_res_of_pts env func (ln 1) p1 id1 ⟨16⟩ ⟨3⟩ (stdLayoutVal sz.bytes d) stdLayoutTy hf1 hlay1 hprov1); isplitl [Htok1]; { iexact Htok1 }; iexact Hp1
    · iempintro
  · iexists aid, ptr; isplitr; · ipureintro; exact ⟨rfl, hptr_pos, hptr_al, hptr_end, hptr_inb, hptr_prov⟩
    iframe Htok_heap Hun_heap

theorem std_live_fn_spec_exchangeMalloc {T : Type} [Target T] (hwide : Target.WidePtrWf T)
    (hptrSize : Target.ptrSize T = Size.fromBytesConst 8) (hptrAlign : Target.ptrAlign T = ⟨3⟩)
    {hlc : HasLC} {GF : BundledGFunctors} [InvGS_gen hlc GF] [BasicMemGS T GF]
    [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF]
    (env : GlobalEnv (BasicMem T)) (TermPost : TerminationInfo → IProp GF)
    (func sizeFn zstConstFn allocFn asMutPtrFn : Function)
    (sizeName zstConstName allocName asMutPtrName : FnName) (zstGlobName : GlobalName)
    (sizePtr zstConstPtr allocPtr asMutPtrPtr : ThinPointer (BasicProvenance Unit))
    (t2 t3 t4 t7 t8 t9 t10 t11 t12 t15 : LocalName)
    (b0 b1 b3 b4 b5 b7 b11 b12 b13 b16 b19 b20 b22 b23 b24 b28 : BbName)
    (ub0 ub1 ub2 : Option BbName)
    (b23_prefix b24_stmts b28_stmts : List Statement)
    (elemTy : Ty) (sz : Size) (al : Align) (d : Int) (hd : IsValidStdAlign d)
    (hsz_pos : 0 < sz.bytes)
    (hwf_fn : func.Wf T env.prog) (hstart : func.start = b0)
    (hargs : func.args = [ln 1]) (hret : func.ret = ln 0)
    (ht_ge : ∀ t ∈ [t2, t3, t4, t7, t8, t9, t10, t11, t12, t15], compare (ln 2) t ≠ .gt)
    (ht_nodup : [ln 0, ln 1, t2, t3, t4, t7, t8, t9, t10, t11, t12, t15].Nodup)
    (hf0 : func.locals.get (ln 0) = some stdThinRawTy)
    (hf1 : func.locals.get (ln 1) = some stdLayoutTy)
    (hft2 : func.locals.get t2 = some .Bool)
    (hft3 : func.locals.get t3 = some u64Ty)
    (hft4 : func.locals.get t4 = some stdLayoutRefTy)
    (hft7 : func.locals.get t7 = some stdResultSliceNonNullAllocErrorTy)
    (hft8 : func.locals.get t8 = some stdGlobalRefTy)
    (hft9 : func.locals.get t9 = some stdLayoutTy)
    (hft10 : func.locals.get t10 = some stdI64Ty)
    (hft11 : func.locals.get t11 = some stdNonNullSliceTy)
    (hft12 : func.locals.get t12 = some stdNonNullSliceTy)
    (hft15 : func.locals.get t15 = some stdGlobalRefTy)
    (hbb0 : func.blocks.get b0 = some ⟨
      [.Validate (.Local (ln 1)) true, .StorageLive t10, .StorageLive t15, .StorageLive t2,
       .StorageLive t3, .StorageLive t4,
       .Assign (.Local t4) (.AddrOf (.Local (ln 1)) (.Ref .Immutable stdLayoutPointee))],
      .Call (.Constant (.FnPointer sizeName) stdFnPtrTy) func.calling_convention
        [.InPlace (.Local t4)] (.Local t3) (some b22) ub0, .Regular⟩)
    (hbb22 : func.blocks.get b22 = some ⟨[], .Goto b1, .Regular⟩)
    (hbb1 : func.blocks.get b1 = some ⟨[], .Goto b3, .Regular⟩)
    (hbb3 : func.blocks.get b3 = some ⟨
      [.StorageDead t4,
       .Assign (.Local t2) (.BinOp (.Rel .Eq) (.Load (.Local t3)) (.Constant (.Int 0) u64Ty))],
      .Switch (.UnOp (.Cast (.Transmute stdU8Ty)) (.Load (.Local t2))) ⟨[(0, b5)]⟩ b4, .Regular⟩)
    (hbb5 : func.blocks.get b5 = some ⟨
      [.StorageDead t3, .StorageDead t2, .StorageLive t7, .StorageLive t8],
      .Call (.Constant (.FnPointer zstConstName) stdFnPtrTy) func.calling_convention
        [] (.Local t15) (some b23) none, .Regular⟩)
    (hbb23 : func.blocks.get b23 = some ⟨
      b23_prefix ++
        [.Assign (.Local t8) (.AddrOf (.Deref (.Load (.Local t15)) unitTy) (.Ref .Immutable unitPointee)),
         .StorageLive t9, .Assign (.Local t9) (.Load (.Local (ln 1)))],
      .Call (.Constant (.FnPointer allocName) stdFnPtrTy) func.calling_convention
        [.InPlace (.Local t8), .InPlace (.Local t9)] (.Local t7) (some b24) ub1, .Regular⟩)
    (hb23_pre : b23_prefix = [] ∨ b23_prefix = [.Validate (.Local t15) false])
    (hbb24 : func.blocks.get b24 = some ⟨b24_stmts, .Goto b7, .Regular⟩)
    (hb24 : b24_stmts = [] ∨ b24_stmts = [.Validate (.Local t7) false])
    (hbb7 : func.blocks.get b7 = some ⟨
      [.StorageDead t9, .StorageDead t8,
       .Assign (.Local t10) (.UnOp (.Cast (.IntToInt stdI64IntTy)) (.GetDiscriminant (.Local t7)))],
      .Switch (.Load (.Local t10)) ⟨[(0, b12), (1, b13)]⟩ b11, .Regular⟩)
    (hbb12 : func.blocks.get b12 = some ⟨[], .Goto b16, .Regular⟩)
    (hbb16 : func.blocks.get b16 = some ⟨
      [.StorageLive t11,
       .Assign (.Local t11) (.Load (.Field (.Downcast (.Local t7) 0) 0)),
       .StorageLive t12, .Assign (.Local t12) (.Load (.Local t11))],
      .Call (.Constant (.FnPointer asMutPtrName) stdFnPtrTy) func.calling_convention
        [.InPlace (.Local t12)] (.Local (ln 0)) (some b28) ub2, .Regular⟩)
    (hbb28 : func.blocks.get b28 = some ⟨b28_stmts, .Goto b20, .Regular⟩)
    (hb28 : b28_stmts = [] ∨ b28_stmts = [.Validate (.Local (ln 0)) false])
    (hbb20 : func.blocks.get b20 = some ⟨[.StorageDead t12, .StorageDead t11, .StorageDead t7], .Goto b19, .Regular⟩)
    (hbb19 : func.blocks.get b19 = some ⟨[], .Return, .Regular⟩)
    (hsz_ptr : env.fn_ptrs.get sizeName = some sizePtr)
    (hsz_from : (env.fnFromPtr (.Ptr (sizePtr.widen none))).run = .ret (.ok sizeFn))
    (hsz_wf : Function.Wf T sizeFn env.prog) (hsz_vsz : sizeFn.localsValidSize T = true)
    (hsz_conv : func.calling_convention = sizeFn.calling_convention)
    (hsz_ret : sizeFn.locals.get sizeFn.ret = some u64Ty)
    (hsz_args : ∃ a, sizeFn.args = [a] ∧ sizeFn.locals.get a = some stdLayoutRefTy)
    (hzc_ptr : env.fn_ptrs.get zstConstName = some zstConstPtr)
    (hzc_from : (env.fnFromPtr (.Ptr (zstConstPtr.widen none))).run = .ret (.ok zstConstFn))
    (hzc_wf : Function.Wf T zstConstFn env.prog) (hzc_vsz : zstConstFn.localsValidSize T = true)
    (hzc_conv : func.calling_convention = zstConstFn.calling_convention)
    (hzc_ret : zstConstFn.locals.get zstConstFn.ret = some stdGlobalRefTy)
    (hzc_args : zstConstFn.args = [])
    (hal_ptr : env.fn_ptrs.get allocName = some allocPtr)
    (hal_from : (env.fnFromPtr (.Ptr (allocPtr.widen none))).run = .ret (.ok allocFn))
    (hal_wf : Function.Wf T allocFn env.prog) (hal_vsz : allocFn.localsValidSize T = true)
    (hal_conv : func.calling_convention = allocFn.calling_convention)
    (hal_ret : allocFn.locals.get allocFn.ret = some stdResultSliceNonNullAllocErrorTy)
    (hal_args : ∃ a1 a2, allocFn.args = [a1, a2] ∧
      allocFn.locals.get a1 = some stdGlobalRefTy ∧ allocFn.locals.get a2 = some stdLayoutTy)
    (hmp_ptr : env.fn_ptrs.get asMutPtrName = some asMutPtrPtr)
    (hmp_from : (env.fnFromPtr (.Ptr (asMutPtrPtr.widen none))).run = .ret (.ok asMutPtrFn))
    (hmp_wf : Function.Wf T asMutPtrFn env.prog) (hmp_vsz : asMutPtrFn.localsValidSize T = true)
    (hmp_conv : func.calling_convention = asMutPtrFn.calling_convention)
    (hmp_ret : asMutPtrFn.locals.get asMutPtrFn.ret = some stdThinRawTy)
    (hmp_args : ∃ a, asMutPtrFn.args = [a] ∧ asMutPtrFn.locals.get a = some stdNonNullSliceTy) :
    ((∀ (p_ptr : Pointer (BasicProvenance Unit)) (dq : DFrac),
        live_fn_spec env TermPost sizeFn
          (fun args => iprop(⌜args = [(.Ptr p_ptr, stdLayoutRefTy)] ∧ p_ptr.metadata = none ∧
              0 < p_ptr.thin_pointer.addr ∧ (⟨3⟩ : Align).isAligned p_ptr.thin_pointer.addr = true ∧
              SpecInt.inBounds (p_ptr.thin_pointer.addr + 16) .Unsigned (Target.ptrSize T) = true ∧
              IsValidStdAlign d⌝ ∗
            live_place_pts T env { ptr := p_ptr, aligned := true } dq (stdLayoutVal sz.bytes d) stdLayoutTy ∗
            live_place_inbounds T { ptr := p_ptr, aligned := true } ⟨16⟩))
          (fun rv => iprop(⌜rv = .Int sz.bytes⌝ ∗
            live_place_pts T env { ptr := p_ptr, aligned := true } dq (stdLayoutVal sz.bytes d) stdLayoutTy ∗
            live_place_inbounds T { ptr := p_ptr, aligned := true } ⟨16⟩))) ∗
      live_fn_spec env TermPost zstConstFn
        (fun args => iprop(⌜args = []⌝)) (promotedZstConstPred env zstGlobName) ∗
      (∀ (p_g : Pointer (BasicProvenance Unit)) (dq_g : DFrac),
        live_fn_spec env TermPost allocFn
          (fun args => iprop(⌜args = [(.Ptr p_g, stdGlobalRefTy), (stdLayoutVal sz.bytes d, stdLayoutTy)] ∧
              p_g.metadata = none⌝ ∗
            live_place_pts T env { ptr := p_g, aligned := true } dq_g (.Tuple []) unitTy ∗
            live_place_inbounds T { ptr := p_g, aligned := true } ⟨0⟩))
          (fun rv => iprop((∃ (aid : AllocId) (ptr : ThinPointer (BasicProvenance Unit)),
              ⌜rv = .Variant 0 (.Tuple [.Ptr (ptr.widen (some (.ElementCount sz.bytes)))]) ∧
                ptr.addr > 0 ∧ al.isAligned ptr.addr = true ∧
                SpecInt.inBounds (ptr.addr + sz.bytes) .Unsigned (Target.ptrSize T) = true ∧
                SpecInt.inBounds ptr.addr .Unsigned (Target.ptrSize T) = true ∧
                ptr.provenance = some (aid, ())⌝ ∗
              stackSlotTok T aid .Heap ptr.addr sz al ∗
              live_place_pts_uninit T env { ptr := ptr.widen none, aligned := true } (.own 1) elemTy) ∗
            live_place_pts T env { ptr := p_g, aligned := true } dq_g (.Tuple []) unitTy ∗
            live_place_inbounds T { ptr := p_g, aligned := true } ⟨0⟩))) ∗
      (∀ (thin_ptr : ThinPointer (BasicProvenance Unit)) (cnt : Int),
        live_fn_spec env TermPost asMutPtrFn
          (fun args => iprop(⌜args = [(.Ptr (thin_ptr.widen (some (.ElementCount cnt))), stdNonNullSliceTy)] ∧
              SpecInt.inBounds thin_ptr.addr .Unsigned (Target.ptrSize T) = true ∧ thin_ptr.addr ≠ 0⌝))
          (fun rv => iprop(⌜rv = .Ptr (thin_ptr.widen none)⌝)))) ⊢
      live_fn_spec env TermPost func
        (fun args => iprop(⌜args = [(stdLayoutVal sz.bytes d, stdLayoutTy)]⌝))
        (fun rv => iprop(∃ (aid : AllocId) (ptr : ThinPointer (BasicProvenance Unit)),
          ⌜rv = .Ptr (ptr.widen none) ∧ ptr.addr > 0 ∧ al.isAligned ptr.addr = true ∧
            SpecInt.inBounds (ptr.addr + sz.bytes) .Unsigned (Target.ptrSize T) = true ∧
            SpecInt.inBounds ptr.addr .Unsigned (Target.ptrSize T) = true ∧
            ptr.provenance = some (aid, ())⌝ ∗
          stackSlotTok T aid .Heap ptr.addr sz al ∗
          live_place_pts_uninit T env { ptr := ptr.widen none, aligned := true } (.own 1) elemTy)) := by
  have ht2_ge := ht_ge t2 (by simp); have ht3_ge := ht_ge t3 (by simp); have ht4_ge := ht_ge t4 (by simp)
  have ht7_ge := ht_ge t7 (by simp); have ht8_ge := ht_ge t8 (by simp); have ht9_ge := ht_ge t9 (by simp)
  have ht10_ge := ht_ge t10 (by simp); have ht11_ge := ht_ge t11 (by simp); have ht12_ge := ht_ge t12 (by simp); have ht15_ge := ht_ge t15 (by simp)
  have hne01 : ln 0 ≠ ln 1 := by decide
  have hne0_10 := box_nodup_get_ne ht_nodup 0 8 (by simp) (by simp) (by decide); have hne1_10 := box_nodup_get_ne ht_nodup 1 8 (by simp) (by simp) (by decide)
  have hne0_15 := box_nodup_get_ne ht_nodup 0 11 (by simp) (by simp) (by decide); have hne1_15 := box_nodup_get_ne ht_nodup 1 11 (by simp) (by simp) (by decide)
  have hne10_15 := box_nodup_get_ne ht_nodup 8 11 (by simp) (by simp) (by decide); have hne02 := box_nodup_get_ne ht_nodup 0 2 (by simp) (by simp) (by decide)
  have hne12 := box_nodup_get_ne ht_nodup 1 2 (by simp) (by simp) (by decide); have hne10_2 := box_nodup_get_ne ht_nodup 8 2 (by simp) (by simp) (by decide)
  have hne15_2 := box_nodup_get_ne ht_nodup 11 2 (by simp) (by simp) (by decide); have hne03 := box_nodup_get_ne ht_nodup 0 3 (by simp) (by simp) (by decide)
  have hne13 := box_nodup_get_ne ht_nodup 1 3 (by simp) (by simp) (by decide); have hne10_3 := box_nodup_get_ne ht_nodup 8 3 (by simp) (by simp) (by decide)
  have hne15_3 := box_nodup_get_ne ht_nodup 11 3 (by simp) (by simp) (by decide); have hne23 := box_nodup_get_ne ht_nodup 2 3 (by simp) (by simp) (by decide)
  have hne04 := box_nodup_get_ne ht_nodup 0 4 (by simp) (by simp) (by decide); have hne14 := box_nodup_get_ne ht_nodup 1 4 (by simp) (by simp) (by decide)
  have hne10_4 := box_nodup_get_ne ht_nodup 8 4 (by simp) (by simp) (by decide); have hne15_4 := box_nodup_get_ne ht_nodup 11 4 (by simp) (by simp) (by decide)
  have hne24 := box_nodup_get_ne ht_nodup 2 4 (by simp) (by simp) (by decide); have hne34 := box_nodup_get_ne ht_nodup 3 4 (by simp) (by simp) (by decide)
  have hne07 := box_nodup_get_ne ht_nodup 0 5 (by simp) (by simp) (by decide); have hne17 := box_nodup_get_ne ht_nodup 1 5 (by simp) (by simp) (by decide)
  have hne10_7 := box_nodup_get_ne ht_nodup 8 5 (by simp) (by simp) (by decide); have hne15_7 := box_nodup_get_ne ht_nodup 11 5 (by simp) (by simp) (by decide)
  have hne08 := box_nodup_get_ne ht_nodup 0 6 (by simp) (by simp) (by decide); have hne18 := box_nodup_get_ne ht_nodup 1 6 (by simp) (by simp) (by decide)
  have hne10_8 := box_nodup_get_ne ht_nodup 8 6 (by simp) (by simp) (by decide); have hne15_8 := box_nodup_get_ne ht_nodup 11 6 (by simp) (by simp) (by decide)
  have hne78 := box_nodup_get_ne ht_nodup 5 6 (by simp) (by simp) (by decide)
  have hwf0 : stdThinRawTy.Wf T env.prog := (Function.wf_locals_get hwf_fn hf0).1; have hwf1 : stdLayoutTy.Wf T env.prog := (Function.wf_locals_get hwf_fn hf1).1
  have hwf2 : Ty.Bool.Wf T env.prog := (Function.wf_locals_get hwf_fn hft2).1; have hwf3 : u64Ty.Wf T env.prog := (Function.wf_locals_get hwf_fn hft3).1
  have hwf4 : stdLayoutRefTy.Wf T env.prog := (Function.wf_locals_get hwf_fn hft4).1; have hwf7 : stdResultSliceNonNullAllocErrorTy.Wf T env.prog := (Function.wf_locals_get hwf_fn hft7).1
  have hwf8 : stdGlobalRefTy.Wf T env.prog := (Function.wf_locals_get hwf_fn hft8).1; have hwf10 : stdI64Ty.Wf T env.prog := (Function.wf_locals_get hwf_fn hft10).1
  have hwf15 : stdGlobalRefTy.Wf T env.prog := (Function.wf_locals_get hwf_fn hft15).1
  have hlay0 : stdThinRawTy.layout? T = some (.Sized (Target.ptrSize T) (Target.ptrAlign T)) := std_rawPtr_layout?_none T
  have hlay1 : stdLayoutTy.layout? T = some (.Sized ⟨16⟩ ⟨3⟩) := stdLayoutTy_layout? T; have hlay2 : Ty.Bool.layout? T = some (.Sized ⟨1⟩ ⟨0⟩) := rfl
  have hlay3 : u64Ty.layout? T = some (.Sized ⟨8⟩ (min ⟨3⟩ (Target.intMaxAlign T))) := rfl
  have hlay4 : stdLayoutRefTy.layout? T = some (.Sized (Target.ptrSize T) (Target.ptrAlign T)) := by unfold stdLayoutRefTy shrRefTy; exact box_ptr_layout?_none (.Ref .Immutable stdLayoutPointee) rfl
  have hlay7 : stdResultSliceNonNullAllocErrorTy.layout? T = some (.Sized ⟨16⟩ ⟨3⟩) := stdResultSliceNonNullAllocErrorTy_layout? T
  have hlay8 : stdGlobalRefTy.layout? T = some (.Sized (Target.ptrSize T) (Target.ptrAlign T)) := by unfold stdGlobalRefTy shrRefTy; exact box_ptr_layout?_none (.Ref .Immutable unitPointee) rfl
  have hlay10 : stdI64Ty.layout? T = some (.Sized ⟨8⟩ (min ⟨3⟩ (Target.intMaxAlign T))) := rfl
  have hsz2 := ty_wf_layout_sized_validSize T env.prog .Bool _ _ hwf2 hlay2; have hsz3 := ty_wf_layout_sized_validSize T env.prog u64Ty _ _ hwf3 hlay3
  have hsz4 := ty_wf_layout_sized_validSize T env.prog stdLayoutRefTy _ _ hwf4 hlay4; have hsz7 := ty_wf_layout_sized_validSize T env.prog stdResultSliceNonNullAllocErrorTy _ _ hwf7 hlay7
  have hsz8 := ty_wf_layout_sized_validSize T env.prog stdGlobalRefTy _ _ hwf8 hlay8; have hsz10 := ty_wf_layout_sized_validSize T env.prog stdI64Ty _ _ hwf10 hlay10
  obtain ⟨asz, hsz_args, hsz_a1⟩ := hsz_args
  apply std_live_fn_spec_ctx_intro
  refine std_enter_fn_1 env TermPost func (ln 2) (ln 1) stdThinRawTy stdLayoutTy
    (Target.ptrSize T) ⟨16⟩ (Target.ptrAlign T) ⟨3⟩ _ _ hargs (by rw [hret]; exact hf0) hf1
    (by rw [hret]; decide) (by decide) (by rw [hret]; exact hne01) hlay0 hlay1 ?_
  intro tid callers caller_fr nb ub caller_ret_ptr up fr_locals ret_ptr p1 id0 id1 v1 ty1
    fr hlive hprov0 hprov1 hcomp1 hp1_pos hp1_al hp1_inb
  iintro ⟨⟨⟨#HszFn, #HzcFn, #HalFn, #HmpFn⟩, %harg_eq⟩, Htok0, Hun0, Htok1, Hp1, Hdst, Hcont⟩
  injection harg_eq with hv1 _; injection hv1 with hv1_eq hty1_eq
  subst hv1_eq; subst hty1_eq
  dsimp only [fr]; rw [hstart]; rw [hret] at hlive
  have hrl0 : func.locals.get func.ret = some stdThinRawTy := by rw [hret]; exact hf0
  std_val_hb hwide hlive hwf1 Hp1 stdLayoutTy_hasNoSafePtrs at hbb0, hf1
  std_sl_hl hlive pt10 id10 hprov10 Htok10 Hun10 at t10 with hbb0, hft10, hsz10
  std_sl_hl hlive pt15 id15 hprov15 Htok15 Hun15 at t15 with hbb0, hft15, hsz8
  std_sl_hl hlive pt2 id2 hprov2 Htok2 Hun2 at t2 with hbb0, hft2, hsz2
  std_sl_hl hlive pt3 id3 hprov3 Htok3 Hun3 at t3 with hbb0, hft3, hsz3
  std_sl_hl hlive pt4 id4 hprov4 Htok4 Hun4 at t4 with hbb0, hft4, hsz4
  have hp1_inb' : SpecInt.inBounds ((p1.widen none).thin_pointer.addr + 16) .Unsigned (Target.ptrSize T) = true := by
    simpa [Size.bytes, ThinPointer.widen] using hp1_inb
  have hp1_inb_ptr : SpecInt.inBounds p1.addr .Unsigned (Target.ptrSize T) = true := by
    rw [hptrSize]; exact std_inBounds_u64_of_le p1.addr (p1.addr + 16) (Int.le_of_lt hp1_pos) (by omega)
      (by simpa [hptrSize, Size.bytes, Size.fromBytesConst] using hp1_inb)
  have hst_inb1 := stackSlotTok_to_live_place_inbounds (GF := GF) id1 .Stack p1.addr ⟨16⟩ ⟨3⟩
  icases hst_inb1 $$ Htok1 with ⟨Htok1, #Hinb1⟩
  have hp1_eq : ({ addr := p1.addr, provenance := some (id1, ()) } : ThinPointer (BasicProvenance Unit)) = p1 := by
    cases p1; simp at hprov1; subst hprov1; rfl
  have hsz_lay_zero : env.computeSize stdLayoutPointee.layout (p1.widen none).metadata = .ret ⟨16⟩ := rfl
  have hpv1_ref : ⊢@{IProp GF} ptr_valid T env (p1.widen none) (.Ref .Immutable stdLayoutPointee) := by
    unfold ptr_valid
    isplitr; · ipureintro; simpa [ThinPointer.widen] using hp1_inb_ptr
    isplitr; · ipureintro; dsimp only [PtrType.metaKind, stdLayoutPointee, sizedPointee, ThinPointer.widen]; trivial
    dsimp only [PtrType.safePointee, stdLayoutPointee]
    iexists ⟨16⟩, ⟨3⟩
    ipureintro
    exact ⟨by simp [ThinPointer.widen]; rfl,
      by simp [ThinPointer.widen]; rfl,
      by rw [hptrSize]; decide, by simpa [ThinPointer.widen] using Int.ne_of_gt hp1_pos, hp1_al, rfl⟩
  iapply (live_wp_assign_addrOf_local_uninit hwide env TermPost tid (fun _ _ => iprop(False)) (callers ++ [caller_fr]) _ up _ t4 (ln 1)
    (.Ref .Immutable stdLayoutPointee) stdLayoutPointee stdLayoutTy ⟨16⟩ ⟨3⟩ pt4 p1 (.own 1) (stdLayoutVal sz.bytes d))
  { exact hbb0 }; { rfl }; { rfl }; { exact hft4 }; { exact hlive.get (by live_mem) }; { exact hf1 }; { exact hlive.get (by live_mem) }; { exact hwf4 }; { rfl }; { exact hsz_lay_zero }; { exact hlay1 }; { exact hpv1_ref }
  inext; isplitl [Hun4]; { iexact Hun4 }; isplitl [Hp1]; { iexact Hp1 }; isplitr; { rw [← hp1_eq]; iexact Hinb1 }; iintro Hpt4 Hp1 _; dsimp only; rw [show (0 + 1 + 1 + 1 + 1 + 1 + 1 : Int) = 6 from rfl]
  have hp1_split := live_place_pts_split_iff (GF := GF) env { ptr := p1.widen none, aligned := true } (Qp.half 1) (Qp.half 1) (stdLayoutVal sz.bytes d) stdLayoutTy
  rw [show DFrac.own (Qp.half 1 + Qp.half 1) = DFrac.own 1 from congrArg DFrac.own (Qp.half_add_half 1)] at hp1_split; icases hp1_split.mp $$ Hp1 with ⟨Hp1a, Hp1b⟩
  let Pre_sz : SpecList (MrValue × Ty) → IProp GF := fun args => iprop(
    ⌜args = [(.Ptr (p1.widen none), stdLayoutRefTy)] ∧ (p1.widen none).metadata = none ∧
      0 < (p1.widen none).thin_pointer.addr ∧ (⟨3⟩ : Align).isAligned (p1.widen none).thin_pointer.addr = true ∧
      SpecInt.inBounds ((p1.widen none).thin_pointer.addr + 16) .Unsigned (Target.ptrSize T) = true ∧ IsValidStdAlign d⌝ ∗
    live_place_pts T env { ptr := p1.widen none, aligned := true } (.own (Qp.half 1)) (stdLayoutVal sz.bytes d) stdLayoutTy ∗ live_place_inbounds T { ptr := p1.widen none, aligned := true } ⟨16⟩)
  let Post_sz : MrValue → IProp GF := fun rv => iprop(⌜rv = .Int sz.bytes⌝ ∗
    live_place_pts T env { ptr := p1.widen none, aligned := true } (.own (Qp.half 1)) (stdLayoutVal sz.bytes d) stdLayoutTy ∗ live_place_inbounds T { ptr := p1.widen none, aligned := true } ⟨16⟩)
  let D_sz : IProp GF := iprop(live_place_pts T env { ptr := p1.widen none, aligned := true } (.own (Qp.half 1)) (stdLayoutVal sz.bytes d) stdLayoutTy ∗ live_place_inbounds T { ptr := p1.widen none, aligned := true } ⟨16⟩)
  iapply (std_live_wp_call_1_ptr hwide env TermPost tid (fun _ _ => iprop(False)) (callers ++ [caller_fr]) _ up _
    sizeName stdFnPtrTy func.calling_convention t4 t3 b22 ub0 sizeFn sizePtr pt4 pt3 stdLayoutRefTy stdLayoutRefTy u64Ty asz (.Ptr (p1.widen none)) D_sz Pre_sz Post_sz)
  { exact hbb0 }; { rfl }; { rfl }; { exact hft4 }; { exact hlive.get (by live_mem) }; { exact hwf4 }
  · iintro ⟨Hp1_d, #Hinb1_d⟩; ihave Hchk := live_checkValueDeref_ptr_sized (threadWP env TermPost) NoErrPost tid env { ptr := p1.widen none, aligned := true } (.own (Qp.half 1)) (stdLayoutVal sz.bytes d) stdLayoutTy (.Ref .Immutable stdLayoutPointee) stdLayoutPointee ⟨16⟩ ⟨3⟩ rfl hsz_lay_zero rfl $$ [Hp1_d Hinb1_d]; · iframe Hp1_d Hinb1_d
    iexact Hchk
  { exact hft3 }; { exact hlive.get (by live_mem) }; { exact hsz_ptr }; { exact hsz_from }; { exact hsz_wf }; { exact hsz_vsz }
  { exact hsz_conv }; { exact hsz_ret }; { exact std_abi_self_u64 }; { exact hsz_args }; { exact hsz_a1 }; { exact std_abi_self_ref_layout }
  inext; isplitl [Hun3]; { iexact Hun3 }; isplitl [Hpt4]; { iexact Hpt4 }
  isplitl [Hp1a]; · dsimp only [D_sz]; isplitl [Hp1a]; { iexact Hp1a }; rw [← hp1_eq]; iexact Hinb1
  isplitl [Hp1b]; · isplitr; · ipureintro; exact ⟨rfl, rfl, hp1_pos, hp1_al, hp1_inb', hd⟩
                    isplitl [Hp1b]; { iexact Hp1b }; rw [← hp1_eq]; iexact Hinb1
  isplitr; { iapply HszFn }; iintro %rv_sz ⟨%hrv_sz, Hp1b, _⟩ _ Hpt3 Hun4' ⟨Hp1a, _⟩; subst hrv_sz; dsimp only [StackFrame.jumpToBlock]
  ihave Hp1 := hp1_split.mpr $$ [Hp1a Hp1b]; · iframe Hp1a Hp1b
  std_goto_hb hbb22; std_goto_hb hbb1; std_sd_un_hb hlive Htok4 Hun4' at t4 with hbb3, hft4
  have hrel_eq : @GlobalEnv.evalRelOp (BasicProvenance Unit) .Eq (compare sz.bytes 0) = (.Bool false, .Bool) := by simp [GlobalEnv.evalRelOp, Int.compare_eq_gt.mpr hsz_pos]
  iapply (std_live_wp_assign_relop_int_zero_uninit hwide env TermPost tid (fun _ _ => iprop(False)) (callers ++ [caller_fr]) _ up _ t2 t3 .Eq u64IntTy pt2 pt3 (.own 1) sz.bytes)
  { exact hbb3 }; { rfl }; { rfl }; { exact hft2 }; { exact hlive.get (by live_mem) }; { exact hft3 }; { exact hlive.get (by live_mem) }; { exact hwf2 }; { exact hwf3 }; { decide }; { exact hrel_eq }
  inext; isplitl [Hun2]; { iexact Hun2 }; isplitl [Hpt3]; { iexact Hpt3 }; iintro Hpt2 Hpt3; dsimp only
  iapply (std_live_wp_switch_bool_transmute env TermPost tid (fun _ _ => iprop(False)) (callers ++ [caller_fr]) _ up _ t2 pt2 ⟨[(0, b5)]⟩ b4 (.own 1) false emp)
  { exact hbb3 }; { rfl }; { rfl }; { exact hft2 }; { exact hlive.get (by live_mem) }; { exact hwf2 }; inext; isplitl [Hpt2]; { iexact Hpt2 }; isplitr; { iempintro }; iintro Hpt2 _; dsimp only [StackFrame.jumpToBlock]
  rw [show ((⟨[(0, b5)]⟩ : SpecMap Int BbName).get (if false then 1 else 0)).getD b4 = b5 from rfl]; std_sd_hb hlive Htok3 Hpt3 at t3 with hbb5, hft3; std_sd_hb hlive Htok2 Hpt2 at t2 with hbb5, hft2
  iapply (live_wp_storageLive_fresh (loc := t7)); { exact hbb5 }; { rfl }; { rfl }; { exact hft7 }; { exact hlay7 }
  { exact hlive.get_none (by repeat first | exact std_hasLocal_nil _ | apply std_hasLocal_cons_ne (by first | exact hne15_7 | exact hne10_7 | exact hne07 | exact hne17)) }; { exact hsz7 }
  inext; iintro %id7 %addr7 %⟨hpt7_pos, hpt7_al, hpt7_end⟩ Htok7 Hun7; let pt7 : ThinPointer (BasicProvenance Unit) := { addr := addr7, provenance := some (id7, ()) }
  have hprov7 : pt7.provenance = some (id7, ()) := rfl
  have hlive := (hlive.insert_fresh (loc := t7) pt7 ht7_ge (by repeat first | exact std_hasLocal_nil _ | apply std_hasLocal_cons_ne (by first | exact hne15_7 | exact hne10_7 | exact hne07 | exact hne17))).2
  dsimp only; std_sl_hl hlive pt8 id8 hprov8 Htok8 Hun8 at t8 with hbb5, hft8, hsz8
  iapply (std_live_wp_call_0 hwide env TermPost tid (fun _ _ => iprop(False)) (callers ++ [caller_fr]) _ up _ zstConstName stdFnPtrTy func.calling_convention t15 b23 none zstConstFn zstConstPtr pt15 stdGlobalRefTy (fun args => iprop(⌜args = []⌝)) (promotedZstConstPred env zstGlobName))
  { exact hbb5 }; { rfl }; { rfl }; { exact hft15 }; { exact hlive.get (by live_mem) }; { exact hzc_ptr }; { exact hzc_from }; { exact hzc_wf }; { exact hzc_vsz }; { exact hzc_conv }; { exact hzc_ret }; { exact std_abi_self_ref_global }; { exact hzc_args }; { iintro _; ipureintro; rfl }
  inext; isplitl [Hun15]; { iexact Hun15 }; isplitr; { iexact HzcFn }; iintro %rv_zc #Hzc_post _ Hpt15; dsimp only [StackFrame.jumpToBlock]
  iunfold promotedZstConstPred at Hzc_post; icases Hzc_post with ⟨%zstPtr, %⟨hrv_zc, _, hzst_inb, _⟩, #Hzst_pts, #Hzst_inb⟩; subst hrv_zc
  have hsz_u : env.computeSize unitPointee.layout (zstPtr.widen none).metadata = .ret Size.ZERO := by simp [unitPointee, ThinPointer.widen]; rfl
  have hp_zst : (cachePlace zstPtr : MrPlace) = { ptr := zstPtr.widen none, aligned := true } := rfl
  have hpt7_addr_inb : SpecInt.inBounds pt7.addr .Unsigned (Target.ptrSize T) = true := by
    dsimp only [pt7]; rw [hptrSize] at hpt7_end ⊢; exact std_inBounds_u64_of_le addr7 (addr7 + 16) (Int.le_of_lt hpt7_pos) (by omega) (by simpa [Size.bytes, Size.fromBytesConst] using hpt7_end)
  have hpt7_end_inb : SpecInt.inBounds (pt7.addr + 16) .Unsigned (Target.ptrSize T) = true := hpt7_end; have hpt7_al' : (⟨3⟩ : Align).isAligned pt7.addr = true := hpt7_al
  rcases hb23_pre with rfl | rfl
  · iapply (std_exchangeMalloc_b23_tail hwide hptrSize hptrAlign env TermPost func allocFn asMutPtrFn allocName asMutPtrName allocPtr asMutPtrPtr t2 t3 t4 t7 t8 t9 t10 t11 t12 t15 b7 b11 b12 b13 b16 b19 b20 b23 b24 b28 ub ub1 ub2 nb [] b24_stmts b28_stmts elemTy sz al d tid callers caller_fr up caller_ret_ptr ret_ptr p1 pt7 pt8 pt10 pt15 zstPtr id0 id1 id7 id8 id10 id15 0 _ hret ht7_ge ht8_ge ht9_ge ht11_ge ht12_ge ht_nodup hf0 hf1 hft7 hft8 hft9 hft10 hft11 hft12 hft15 hwf_fn hbb23 hbb24 hb24 hbb7 hbb12 hbb16 hbb28 hb28 hbb20 hbb19 hal_ptr hal_from hal_wf hal_vsz hal_conv hal_ret hal_args hmp_ptr hmp_from hmp_wf hmp_vsz hmp_conv hmp_ret hmp_args hprov0 hprov1 hprov7 hprov8 hprov10 hprov15 hpt7_al' hpt7_addr_inb hpt7_end_inb rfl rfl rfl rfl rfl hlive)
    isplitr; { iexact HalFn }; isplitr; { iexact HmpFn }; isplitr; { rw [← hp_zst]; dsimp only [unitValue]; iexact Hzst_pts }; isplitr; { rw [← hp_zst]; dsimp only [Size.ZERO]; iexact Hzst_inb }
    iframe Hpt15 Hun8 Hun7 Hp1 Hun10 Htok0 Hun0 Htok1 Htok10 Htok15 Htok7 Htok8 Hdst Hcont
  · have h_val15_bb : func.blocks.get b23 = some ⟨[.Validate (.Local t15) false, .Assign (.Local t8) (.AddrOf (.Deref (.Load (.Local t15)) unitTy) (.Ref .Immutable unitPointee)), .StorageLive t9, .Assign (.Local t9) (.Load (.Local (ln 1)))], .Call (.Constant (.FnPointer allocName) stdFnPtrTy) func.calling_convention [.InPlace (.Local t8), .InPlace (.Local t9)] (.Local t7) (some b24) ub1, .Regular⟩ := hbb23
    iapply (live_wp_validate_local_ref_sized hwide env TermPost tid (fun _ _ => iprop(False)) (callers ++ [caller_fr]) _ up _ t15 false (.Ref .Immutable unitPointee) unitPointee unitTy Size.ZERO Align.ONE pt15 { ptr := zstPtr.widen none, aligned := true } .discard (.Tuple []))
    { exact h_val15_bb }; { rfl }; { rfl }; { exact hft15 }; { exact hlive.get (by live_mem) }; { exact hwf15 }; { rfl }; { exact hsz_u }; { exact box_unitTy_layout? T }
    inext; isplitl [Hpt15]; { iexact Hpt15 }; isplitr; { rw [← hp_zst]; dsimp only [unitValue]; iexact Hzst_pts }; isplitr; { rw [← hp_zst]; dsimp only [Size.ZERO]; iexact Hzst_inb }; iintro Hpt15 _ _; dsimp only; rw [show (0 + 1 : Int) = ↑(1 : Nat) from rfl]
    iapply (std_exchangeMalloc_b23_tail hwide hptrSize hptrAlign env TermPost func allocFn asMutPtrFn allocName asMutPtrName allocPtr asMutPtrPtr t2 t3 t4 t7 t8 t9 t10 t11 t12 t15 b7 b11 b12 b13 b16 b19 b20 b23 b24 b28 ub ub1 ub2 nb [.Validate (.Local t15) false] b24_stmts b28_stmts elemTy sz al d tid callers caller_fr up caller_ret_ptr ret_ptr p1 pt7 pt8 pt10 pt15 zstPtr id0 id1 id7 id8 id10 id15 1 _ hret ht7_ge ht8_ge ht9_ge ht11_ge ht12_ge ht_nodup hf0 hf1 hft7 hft8 hft9 hft10 hft11 hft12 hft15 hwf_fn hbb23 hbb24 hb24 hbb7 hbb12 hbb16 hbb28 hb28 hbb20 hbb19 hal_ptr hal_from hal_wf hal_vsz hal_conv hal_ret hal_args hmp_ptr hmp_from hmp_wf hmp_vsz hmp_conv hmp_ret hmp_args hprov0 hprov1 hprov7 hprov8 hprov10 hprov15 hpt7_al' hpt7_addr_inb hpt7_end_inb rfl rfl rfl rfl rfl hlive)
    isplitr; { iexact HalFn }; isplitr; { iexact HmpFn }; isplitr; { rw [← hp_zst]; dsimp only [unitValue]; iexact Hzst_pts }; isplitr; { rw [← hp_zst]; dsimp only [Size.ZERO]; iexact Hzst_inb }
    iframe Hpt15 Hun8 Hun7 Hp1 Hun10 Htok0 Hun0 Htok1 Htok10 Htok15 Htok7 Htok8 Hdst Hcont

end ExchangeMalloc

/-! ## Section 3: `ManuallyDrop::new`, `Box::from_raw`, `Box::into_raw`, `Box::new` -/

section BoxCoreAndNew

private theorem box_opt_validate_local_ptr {T : Type} [Target T] {hlc : HasLC} {GF : BundledGFunctors}
    [InvGS_gen hlc GF] [BasicMemGS T GF] [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF]
    (hwide : Target.WidePtrWf T) (env : GlobalEnv (BasicMem T)) (TermPost : TerminationInfo → IProp GF)
    (tid : ThreadId) (exits : BbName → Thread (BasicMem T) → IProp GF)
    (callers : SpecList (StackFrame (BasicMem T))) (fr : StackFrame (BasicMem T))
    (up : SpecList (ThinPointer (BasicProvenance Unit)))
    (retag : Bool) (pre post : SpecList Statement) (term : Terminator) (kind : BbKind)
    (loc : LocalName) (ty : Ty) (p : ThinPointer (BasicProvenance Unit)) (v : MrValue) (D : IProp GF)
    (hblk : fr.func.blocks.get fr.next_block = some ⟨pre ++ (if retag then [.Validate (.Local loc) false] else []) ++ post, term, kind⟩)
    (hn : fr.next_stmt = pre.length) (hfloc : fr.func.locals.get loc = some ty) (hloc : fr.locals.get loc = some p)
    (hwf : ty.Wf T env.prog)
    (hd : D ⊢ WPi embedLangStep tid (ExceptT.run (env.checkValueDerefLang v ty)) @> langH T (threadWP env TermPost) NoErrPost; ⊤{{ _u, D }}) :
    (live_place_pts T env { ptr := p.widen none, aligned := true } (.own 1) v ty ∗ D ∗
      (live_place_pts T env { ptr := p.widen none, aligned := true } (.own 1) v ty -∗ D -∗
        cfg_region_wp env TermPost tid exits { stack := callers ++ [{ fr with next_stmt := pre.length + (if retag then 1 else 0) }], state := .Enabled, unwind_payloads := up })) ⊢
      cfg_region_wp env TermPost tid exits { stack := callers ++ [fr], state := .Enabled, unwind_payloads := up } := by
  iintro ⟨Hp, HD, Hk⟩; cases retag
  · have hfr : ({ fr with next_stmt := pre.length + if false = true then 1 else 0 } : StackFrame (BasicMem T)) = fr := by cases fr; dsimp at hn ⊢; rw [hn]; rfl
    rw [hfr]; iapply Hk $$ Hp HD
  · simp only [ite_true] at hblk ⊢
    have hne : (fr.next_stmt == SpecList.len (pre ++ [Statement.Validate (PlaceExpr.Local loc) false] ++ post)) = false := by rw [hn]; simp [SpecList.len]; omega
    have hidx : SpecList.indexAtM (pre ++ [Statement.Validate (PlaceExpr.Local loc) false] ++ post) fr.next_stmt = ITree.ret (Statement.Validate (PlaceExpr.Local loc) false) := by
      rw [hn, List.append_assoc]; simp [SpecList.indexAtM, assertM, Option.unwrapM]; rfl
    iapply (live_wp_validate_local_ptr hwide env TermPost tid exits callers fr up _ loc false ty p v D hblk hne hidx hfloc hloc hwf hd)
    inext; isplitl [Hp]; { iexact Hp }; isplitl [HD]; { iexact HD }; iintro Hp HD; rw [← hn]; iapply Hk $$ Hp HD

private theorem box_assign_tuple1_ptr_uninit {T : Type} [Target T] {hlc : HasLC} {GF : BundledGFunctors}
    [InvGS_gen hlc GF] [BasicMemGS T GF] [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF]
    (hwide : Target.WidePtrWf T) (env : GlobalEnv (BasicMem T)) (TermPost : TerminationInfo → IProp GF)
    (tid : ThreadId) (exits : BbName → Thread (BasicMem T) → IProp GF)
    (callers : SpecList (StackFrame (BasicMem T))) (fr : StackFrame (BasicMem T))
    (up : SpecList (ThinPointer (BasicProvenance Unit))) (blk : BasicBlock)
    (dst src : LocalName) (innerTy wrapTy : Ty) (headLay : TupleHeadLayout)
    (dst_ptr src_ptr : ThinPointer (BasicProvenance Unit)) (dq : DFrac) (v : MrValue) (D : IProp GF)
    (hwrap : wrapTy = .Tuple [(Size.ZERO, innerTy)] headLay none)
    (hblk : fr.func.blocks.get fr.next_block = some blk) (hne : (fr.next_stmt == blk.statements.len) = false)
    (hstmt : blk.statements.indexAtM fr.next_stmt = .ret (.Assign (.Local dst) (.Tuple [.Load (.Local src)] wrapTy)))
    (hfdst : fr.func.locals.get dst = some wrapTy) (hdst : fr.locals.get dst = some dst_ptr)
    (hfsrc : fr.func.locals.get src = some innerTy) (hsrc : fr.locals.get src = some src_ptr)
    (hwf_dst : wrapTy.Wf T env.prog) (hwf_src : innerTy.Wf T env.prog)
    (hd : D ⊢ WPi embedLangStep tid (ExceptT.run (env.checkValueDerefLang v innerTy)) @> langH T (threadWP env TermPost) NoErrPost; ⊤{{ _u, D }}) :
    ▷ (live_place_pts_uninit T env { ptr := dst_ptr.widen none, aligned := true } (.own 1) wrapTy ∗
        live_place_pts T env { ptr := src_ptr.widen none, aligned := true } dq v innerTy ∗ D ∗
        (live_place_pts T env { ptr := dst_ptr.widen none, aligned := true } (.own 1) (.Tuple [v]) wrapTy -∗
          live_place_pts T env { ptr := src_ptr.widen none, aligned := true } dq v innerTy -∗ D -∗
          cfg_region_wp env TermPost tid exits { stack := callers ++ [{ fr with next_stmt := fr.next_stmt + 1 }], state := .Enabled, unwind_payloads := up })) ⊢
      cfg_region_wp env TermPost tid exits { stack := callers ++ [fr], state := .Enabled, unwind_payloads := up } := by
  subst hwrap; refine live_wp_assign_place_uninit env TermPost tid exits callers fr up blk (.Local dst) (.Tuple [.Load (.Local src)] (.Tuple [(Size.ZERO, innerTy)] headLay none)) _ hblk hne hstmt ?_
  iintro ⟨Hdst, Hsrc, HD, Hk⟩; ihave Hpl := iwp_evalPlace_local (threadWP env TermPost) NoErrPost tid { stack := callers ++ [fr], state := .Enabled, unwind_payloads := up } env dst fr (.Tuple [(Size.ZERO, innerTy)] headLay none) dst_ptr (Thread.curFrame_append_singleton callers fr .Enabled up) hfdst hdst $$ []
  · iempintro
  iapply IrisITree.wpi_wand $$ Hpl; iintro %res %hres; subst hres; dsimp only
  apply (iwp_evalValue_tuple (threadWP env TermPost) NoErrPost tid); apply (iwp_evalValueList_cons (threadWP env TermPost) NoErrPost tid); iintro ⟨⟨⟨Hdst, Hsrc⟩, HD⟩, Hk⟩
  ihave Hld := iwp_evalValue_load_local_live (threadWP env TermPost) NoErrPost tid { stack := callers ++ [fr], state := .Enabled, unwind_payloads := up } env fr src innerTy src_ptr dq v D (Thread.curFrame_append_singleton callers fr .Enabled up) hfsrc hsrc hwf_src hd $$ [Hsrc HD]; · iframe Hsrc HD
  iapply IrisITree.wpi_wand $$ Hld; iintro %r ⟨%hr, Hsrc', HD⟩; subst hr; dsimp only
  ihave Hnil := iwp_evalValueList_nil (threadWP env TermPost) NoErrPost tid (Ms := ⊤) { stack := callers ++ [fr], state := .Enabled, unwind_payloads := up } env $$ []; · itrivial
  iapply IrisITree.wpi_wand $$ Hnil; iintro %r2 %hr2; rcases r2 with ⟨vs, th3⟩; rcases Prod.mk.inj hr2.symm with ⟨hvs, rfl⟩; subst hvs; dsimp only
  icases live_place_pts_extract_val_valid env { ptr := src_ptr.widen none, aligned := true } dq v innerTy $$ Hsrc' with ⟨Hsrc', #Hv⟩
  isplitr; { ipureintro; exact ⟨rfl, hwide, hwf_dst⟩ }; isplitl [Hdst]; { iexact Hdst }
  isplitr; { iunfold val_valid; dsimp only; isplitr; { ipureintro; rfl }; iunfold tuple_fields_valid; isplitr; { iexact Hv }; iunfold tuple_fields_valid; iempintro }
  iintro Hdst'; iexists callers, fr; isplitr; { ipureintro; exact ⟨rfl, rfl⟩ }; iapply Hk $$ Hdst' Hsrc' HD

/-- `ManuallyDrop::new` (`arc mono #23`, `.Validate`-aware on both `tmp` and `ret`). -/
theorem std_live_fn_spec_manuallyDropNew {T : Type} [Target T] (hwide : Target.WidePtrWf T)
    {hlc : HasLC} {GF : BundledGFunctors} [InvGS_gen hlc GF] [BasicMemGS T GF] [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF]
    (env : GlobalEnv (BasicMem T)) (TermPost : TerminationInfo → IProp GF) (func : Function)
    (tmp : LocalName) (b0 : BbName) (innerTy mdTy : Ty) (headLay : TupleHeadLayout) (sz : Size) (al : Align)
    (inVal : MrValue) (D : IProp GF) (retagTmp retagRet : Bool)
    (hmd : mdTy = .Tuple [(Size.ZERO, innerTy)] headLay none)
    (hwf : func.Wf T env.prog) (hargs : func.args = [ln 1]) (hret : func.ret = ln 0) (hstart : func.start = b0)
    (ht_ge : compare (ln 2) tmp ≠ .gt) (ht_nodup : [ln 0, ln 1, tmp].Nodup)
    (hf0 : func.locals.get (ln 0) = some mdTy) (hf1 : func.locals.get (ln 1) = some innerTy) (hftmp : func.locals.get tmp = some innerTy)
    (hlay_in : innerTy.layout? T = some (.Sized sz al)) (hlay_md : mdTy.layout? T = some (.Sized sz al))
    (hbb0 : func.blocks.get b0 = some ⟨
      [.Validate (.Local (ln 1)) true, .StorageLive tmp, .Assign (.Local tmp) (.Load (.Local (ln 1)))] ++
        (if retagTmp then [.Validate (.Local tmp) false] else []) ++
        [.Assign (.Local (ln 0)) (.Tuple [.Load (.Local tmp)] mdTy)] ++
        (if retagRet then [.Validate (.Local (ln 0)) false] else []) ++ [.StorageDead tmp], .Return, .Regular⟩)
    (hd : ∀ tid, D ⊢ WPi embedLangStep tid (ExceptT.run (env.checkValueDerefLang inVal innerTy)) @> langH T (threadWP env TermPost) NoErrPost; ⊤{{ _u, D }}) :
    ⊢ live_fn_spec env TermPost func
        (fun args => iprop(⌜args = [(inVal, innerTy)]⌝ ∗ D))
        (fun ret_val => iprop(⌜ret_val = .Tuple [inVal]⌝ ∗ D)) := by
  have hne01 : ln 0 ≠ ln 1 := by decide
  have hne0t := box_nodup_get_ne ht_nodup 0 2 (by simp) (by simp) (by decide)
  have hne1t := box_nodup_get_ne ht_nodup 1 2 (by simp) (by simp) (by decide)
  have hwf_in := (Function.wf_locals_get hwf hf1).1; have hwf_md := (Function.wf_locals_get hwf hf0).1
  have hsz := ty_wf_layout_sized_validSize T env.prog innerTy sz al hwf_in hlay_in
  have hd_md : ∀ tid, D ⊢ WPi embedLangStep tid (ExceptT.run (env.checkValueDerefLang (.Tuple [inVal]) mdTy)) @> langH T (threadWP env TermPost) NoErrPost; ⊤{{ _u, D }} := by
    intro tid; rw [hmd]; simp [GlobalEnv.checkValueDerefLang, GlobalEnv.checkTupleFieldsDerefLang]; exact hd tid
  apply std_live_fn_spec_ctx_intro
  refine std_enter_fn_1 env TermPost func (ln 2) (ln 1) mdTy innerTy sz sz al al _ _ hargs (by rw [hret]; exact hf0) hf1
    (by rw [hret]; decide) (by decide) (by rw [hret]; exact hne01) hlay_md hlay_in ?_
  intro tid callers caller_fr nb ub caller_ret_ptr up fr_locals ret_ptr p1 id0 id1 v1 ty1 fr hlive hprov0 hprov1 _ _ _ _
  iintro ⟨⟨_, %harg_eq, HD⟩, Htok0, Hun0, Htok1, Hp1, HdstU, Hcont⟩; injection harg_eq with hv1 _; injection hv1 with hv1_eq hty1_eq; subst v1; subst ty1
  dsimp only [fr]; rw [hstart]; rw [hret] at hlive; have hrl0 : func.locals.get func.ret = some mdTy := by rw [hret]; exact hf0
  have hbb0_l : func.blocks.get b0 = some ⟨([.Validate (.Local (ln 1)) true, .StorageLive tmp, .Assign (.Local tmp) (.Load (.Local (ln 1)))] ++
      (if retagTmp then [.Validate (.Local tmp) false] else [])) ++
      [.Assign (.Local (ln 0)) (.Tuple [.Load (.Local tmp)] mdTy)] ++ (if retagRet then [.Validate (.Local (ln 0)) false] else []) ++ [.StorageDead tmp], .Return, .Regular⟩ := by
    simpa [List.append_assoc] using hbb0
  iapply (live_wp_validate_local_ptr hwide env TermPost tid (fun _ _ => iprop(False)) (callers ++ [caller_fr]) _ up _ (ln 1) true innerTy p1 inVal D)
  { exact hbb0_l }; { rfl }; { rfl }; { exact hf1 }; { exact hlive.get (by live_mem) }; { exact hwf_in }; { exact hd tid }
  inext; isplitl [Hp1]; { iexact Hp1 }; isplitl [HD]; { iexact HD }; iintro Hp1 HD
  std_sl_hl hlive ptmp idtmp hprov_tmp Htok_tmp Hun_tmp at tmp with hbb0_l, hftmp, hsz
  iapply (live_wp_assign_load_local_ptr_uninit hwide env TermPost tid (fun _ _ => iprop(False)) (callers ++ [caller_fr]) _ up _ tmp (ln 1) innerTy ptmp p1 (.own 1) inVal D)
  { exact hbb0_l }; { cases retagTmp <;> rfl }; { cases retagTmp <;> rfl }; { exact hftmp }; { exact hlive.get (by live_mem) }; { exact hf1 }; { exact hlive.get (by live_mem) }; { exact hwf_in }; { exact hd tid }
  inext; isplitl [Hun_tmp]; { iexact Hun_tmp }; isplitl [Hp1]; { iexact Hp1 }; isplitl [HD]; { iexact HD }; iintro Hptmp Hp1 HD; dsimp only
  let pre1 : SpecList Statement := [.Validate (.Local (ln 1)) true, .StorageLive tmp, .Assign (.Local tmp) (.Load (.Local (ln 1)))]
  let post1 : SpecList Statement := [.Assign (.Local (ln 0)) (.Tuple [.Load (.Local tmp)] mdTy)] ++ (if retagRet then [.Validate (.Local (ln 0)) false] else []) ++ [.StorageDead tmp]
  iapply (box_opt_validate_local_ptr hwide env TermPost tid (fun _ _ => iprop(False)) (callers ++ [caller_fr]) _ up retagTmp pre1 post1 .Return .Regular tmp innerTy ptmp inVal D)
  { simpa [pre1, post1, List.append_assoc] using hbb0 }; { rfl }; { exact hftmp }; { exact hlive.get (by live_mem) }; { exact hwf_in }; { exact hd tid }
  isplitl [Hptmp]; { iexact Hptmp }; isplitl [HD]; { iexact HD }; iintro Hptmp HD; dsimp only [pre1]
  have hstmt_tup : SpecList.indexAtM (([Statement.Validate (.Local (ln 1)) true, .StorageLive tmp, .Assign (.Local tmp) (.Load (.Local (ln 1)))] ++ (if retagTmp then [.Validate (.Local tmp) false] else []) ++ [.Assign (.Local (ln 0)) (.Tuple [.Load (.Local tmp)] mdTy)] ++ (if retagRet then [.Validate (.Local (ln 0)) false] else []) ++ [.StorageDead tmp]) : SpecList Statement) (↑(3 : Nat) + if retagTmp then (1 : Int) else 0) = .ret (.Assign (.Local (ln 0)) (.Tuple [.Load (.Local tmp)] mdTy)) := by cases retagTmp <;> cases retagRet <;> rfl
  iapply (box_assign_tuple1_ptr_uninit hwide env TermPost tid (fun _ _ => iprop(False)) (callers ++ [caller_fr]) _ up _ (ln 0) tmp innerTy mdTy headLay ret_ptr ptmp (.own 1) inVal D hmd)
  { exact hbb0 }; { cases retagTmp <;> cases retagRet <;> simp [SpecList.len] }; { simpa [List.cons_append, List.nil_append, List.append_assoc] using hstmt_tup }; { exact hf0 }; { exact hlive.get (by live_mem) }; { exact hftmp }; { exact hlive.get (by live_mem) }; { exact hwf_md }; { exact hwf_in }; { exact hd tid }
  inext; isplitl [Hun0]; { iexact Hun0 }; isplitl [Hptmp]; { iexact Hptmp }; isplitl [HD]; { iexact HD }; iintro Hpt0 Hptmp HD; dsimp only
  let pre2 : SpecList Statement := [.Validate (.Local (ln 1)) true, .StorageLive tmp, .Assign (.Local tmp) (.Load (.Local (ln 1)))] ++ (if retagTmp then [.Validate (.Local tmp) false] else []) ++ [.Assign (.Local (ln 0)) (.Tuple [.Load (.Local tmp)] mdTy)]
  have hn2 : (↑(3 : Nat) + (if retagTmp then (1 : Int) else 0) + 1 : Int) = ↑pre2.length := by cases retagTmp <;> rfl
  iapply (box_opt_validate_local_ptr hwide env TermPost tid (fun _ _ => iprop(False)) (callers ++ [caller_fr]) _ up retagRet pre2 [.StorageDead tmp] .Return .Regular (ln 0) mdTy ret_ptr (.Tuple [inVal]) D)
  { simpa [pre2, List.append_assoc] using hbb0 }; { exact hn2 }; { exact hf0 }; { exact hlive.get (by live_mem) }; { exact hwf_md }; { exact hd_md tid }
  isplitl [Hpt0]; { iexact Hpt0 }; isplitl [HD]; { iexact HD }; iintro Hpt0 HD; dsimp only
  let b0_stmts : SpecList Statement := pre2 ++ (if retagRet then [.Validate (.Local (ln 0)) false] else []) ++ [.StorageDead tmp]
  have hsd_ne : ((↑pre2.length + (if retagRet then (1 : Int) else 0)) == SpecList.len b0_stmts) = false := by cases retagTmp <;> cases retagRet <;> simp [b0_stmts, pre2, SpecList.len]
  have hsd_at : SpecList.indexAtM b0_stmts (↑pre2.length + (if retagRet then (1 : Int) else 0)) = .ret (.StorageDead tmp) := by cases retagTmp <;> cases retagRet <;> rfl
  have hne0t' : ln 0 ≠ tmp := hne0t; have hne1t' : ln 1 ≠ tmp := hne1t
  obtain ⟨locals2, hrem_sd, hlive2⟩ := hlive.remove (loc := tmp) ht_ge (by live_mem)
  rw [std_removeLocal_cons_eq, std_removeLocal_cons_ne hne0t', std_removeLocal_cons_ne hne1t', std_removeLocal_nil] at hlive2
  iapply (live_wp_storageDead (loc := tmp) (locals' := locals2))
  { exact hbb0 }; { simpa [b0_stmts, pre2, List.append_assoc] using hsd_ne }; { simpa [b0_stmts, pre2, List.append_assoc] using hsd_at }; { exact hftmp }; { exact hlay_in }; { exact hrem_sd }; { exact hprov_tmp }
  inext; isplitl [Htok_tmp]; { iexact Htok_tmp }; isplitl [Hptmp]; { iexact Hptmp }; dsimp only
  have hlen_end : ((↑pre2.length + (if retagRet then (1 : Int) else 0) + 1 : Int) == SpecList.len b0_stmts) = true := by cases retagTmp <;> cases retagRet <;> simp [b0_stmts, pre2, SpecList.len]
  have hloc0_ret := hlive2.get (by live_mem : (ln 0, ret_ptr) ∈ [(ln 0, ret_ptr), (ln 1, p1)]); rw [← hret] at hloc0_ret
  have hperm_ret := hlive2.perm_ret (ret := ln 0) (ptr := ret_ptr) [(ln 1, p1)] (by live_mem) (by rw [std_removeLocal_cons_eq, std_removeLocal_cons_ne hne01.symm, std_removeLocal_nil])
  rw [← hret] at hperm_ret
  iapply (live_wp_return_fn_ptr_live hwide env TermPost tid (fun _ _ => iprop(False)) caller_fr _ callers up _ nb ub caller_ret_ptr ret_ptr mdTy (.Tuple [inVal]) id0 sz al [(ln 1, p1)] D _)
  { exact hbb0 }; { simpa [b0_stmts, pre2, List.append_assoc] using hlen_end }; { rfl }; { rfl }; { exact hrl0 }; { exact hloc0_ret }; { exact hperm_ret }; { exact hprov0 }; { exact hlay_md }; { exact hwf_md }; { exact hd_md tid }
  isplitl [HD]; { iexact HD }; isplitl [Htok0]; { iexact Htok0 }; isplitl [Hpt0]; { iexact Hpt0 }; isplitl [HdstU]; { iexact HdstU }; isplitl [Hcont]; { iexact Hcont }
  isplitl [Htok1 Hp1]
  · dsimp only [StackFrame.jumpToBlock, listSep]; isplitl [Htok1 Hp1]
    · iapply (live_local_slot_res_of_pts env func (ln 1) p1 id1 sz al inVal innerTy hf1 hlay_in hprov1); isplitl [Htok1]; { iexact Htok1 }; iexact Hp1
    · iempintro
  · iintro HD; isplitr; { ipureintro; rfl }; iexact HD

/-- `Box::from_raw` (`arc mono #19`, `containers mono #22`): builds `Box<T>` from `*mut T`. -/
theorem std_live_fn_spec_boxFromRaw {T : Type} [Target T] {hlc : HasLC} {GF : BundledGFunctors}
    [InvGS_gen hlc GF] [BasicMemGS T GF] [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF]
    (hwide : Target.WidePtrWf T) (env : GlobalEnv (BasicMem T)) (TermPost : TerminationInfo → IProp GF)
    (func fromInFn : Function) (fromInName : FnName) (ret a0 t2 t3 c0 c1 : LocalName)
    (b0 b1 b2 b3 : BbName) (boxTy allocTy : Ty) (allocHead : TupleHeadLayout)
    (pointee : PointeeInfo) (b3_stmts : List Statement) (ptr : Pointer (BasicProvenance Unit)) (D_box : IProp GF)
    (hbox : boxTy = stdBoxTy pointee) (hmk : pointee.layout.metaKind = .None)
    (hal : allocTy = .Tuple [] allocHead none) (hlay_al : allocTy.layout? T = some (.Sized Size.ZERO Align.ONE))
    (hwf : func.Wf T env.prog) (hargs : func.args = [a0]) (hret : func.ret = ret) (hstart : func.start = b0)
    (hdist : t2 ≠ ret ∧ t2 ≠ a0 ∧ t3 ≠ ret ∧ t3 ≠ a0 ∧ t3 ≠ t2)
    (hfret : func.locals.get ret = some boxTy) (hfa0 : func.locals.get a0 = some stdThinRawTy)
    (hft2 : func.locals.get t2 = some stdThinRawTy) (hft3 : func.locals.get t3 = some allocTy)
    (hbb0 : func.blocks.get b0 = some ⟨[.Validate (.Local a0) true, .StorageLive t2, .Assign (.Local t2) (.Load (.Local a0)), .StorageLive t3, .Assign (.Local t3) (.Tuple [] allocTy)],
      .Call (.Constant (.FnPointer fromInName) stdFnPtrTy) func.calling_convention [.InPlace (.Local t2), .InPlace (.Local t3)] (.Local ret) (some b3) (some b2), .Regular⟩)
    (hbb3 : func.blocks.get b3 = some ⟨b3_stmts, .Goto b1, .Regular⟩) (hb3 : b3_stmts = [] ∨ b3_stmts = [.Validate (.Local ret) false])
    (hbb1 : func.blocks.get b1 = some ⟨[.StorageDead t3, .StorageDead t2], .Return, .Regular⟩)
    (fiPtr : ThinPointer (BasicProvenance Unit)) (hPtr : env.fn_ptrs.get fromInName = some fiPtr)
    (hFrom : (env.fnFromPtr (.Ptr (fiPtr.widen none))).run = .ret (.ok fromInFn)) (hCWf : Function.Wf T fromInFn env.prog)
    (hCLoc : fromInFn.localsValidSize T = true) (hCConv : func.calling_convention = fromInFn.calling_convention)
    (hCRet : fromInFn.locals.get fromInFn.ret = some boxTy) (hCArgs : fromInFn.args = [c0, c1])
    (hCA0 : fromInFn.locals.get c0 = some stdThinRawTy) (hCA1 : fromInFn.locals.get c1 = some allocTy)
    (hcompat_al : checkAbiCompatibility allocTy allocTy = .ret true)
    (hd_box : ∀ tid, D_box ⊢ WPi embedLangStep tid (ExceptT.run (env.checkValueDerefLang (.Ptr ptr) boxTy)) @> langH T (threadWP env TermPost) NoErrPost; ⊤{{ _u, D_box }}) :
    live_fn_spec env TermPost fromInFn
        (fun args => iprop(⌜args = [(.Ptr ptr, stdThinRawTy), (.Tuple [], allocTy)] ∧ SpecInt.inBounds ptr.thin_pointer.addr .Unsigned (Target.ptrSize T) = true ∧ ptr.thin_pointer.addr ≠ 0⌝ ∗ D_box))
        (fun rv => iprop(⌜rv = .Ptr ptr⌝ ∗ D_box)) ⊢
      live_fn_spec env TermPost func
        (fun args => iprop(⌜args = [(.Ptr ptr, stdThinRawTy)] ∧ SpecInt.inBounds ptr.thin_pointer.addr .Unsigned (Target.ptrSize T) = true ∧ ptr.thin_pointer.addr ≠ 0⌝ ∗ D_box))
        (fun ret_val => iprop(⌜ret_val = .Ptr ptr⌝ ∗ D_box)) :=
  live_fn_spec_box_from_raw hwide env TermPost func fromInFn fromInName ret a0 t2 t3 c0 c1 b0 b1 b2 b3 boxTy allocTy allocHead pointee b3_stmts ptr D_box hbox hmk hal hlay_al hwf hargs hret hstart hdist hfret hfa0 hft2 hft3 hbb0 hbb3 hb3 hbb1 fiPtr hPtr hFrom hCWf hCLoc hCConv hCRet hCArgs hCA0 hCA1 hcompat_al hd_box

private theorem box_assign_deref_handle_load_uninit_live {T : Type} [Target T] {hlc : HasLC} {GF : BundledGFunctors}
    [InvGS_gen hlc GF] [BasicMemGS T GF] [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF] (hwide : Target.WidePtrWf T)
    (env : GlobalEnv (BasicMem T)) (TermPost : TerminationInfo → IProp GF) (tid : ThreadId) (exits : BbName → Thread (BasicMem T) → IProp GF)
    (callers : SpecList (StackFrame (BasicMem T))) (fr : StackFrame (BasicMem T)) (up : SpecList (ThinPointer (BasicProvenance Unit)))
    (blk : BasicBlock) (dst r : LocalName) (ptr_ty : PtrType) (pointee : PointeeInfo) (pt_ty : Ty) (sz : Size) (al : Align)
    (dst_ptr r_ptr : ThinPointer (BasicProvenance Unit)) (p_ptr : Pointer (BasicProvenance Unit)) (dq_r : DFrac) (v : MrValue)
    (Back : MrValue → IProp GF) (D : IProp GF) (hblk : fr.func.blocks.get fr.next_block = some blk)
    (hne : (fr.next_stmt == blk.statements.len) = false)
    (hstmt : blk.statements.indexAtM fr.next_stmt = .ret (.Assign (.Local dst) (.Load (.Deref (.Load (.Local r)) pt_ty))))
    (hfdst : fr.func.locals.get dst = some pt_ty) (hdst : fr.locals.get dst = some dst_ptr)
    (hfr : fr.func.locals.get r = some (.Ptr ptr_ty)) (hr : fr.locals.get r = some r_ptr)
    (hwf_r : (Ty.Ptr ptr_ty).Wf T env.prog) (hwf_pt : pt_ty.Wf T env.prog) (hsafe : ptr_ty.safePointee = some pointee)
    (hmeta : p_ptr.metadata = none) (hal_pt : env.computeAlign pointee.layout p_ptr.metadata = .ret al)
    (hsz_pt : env.computeSize pointee.layout p_ptr.metadata = .ret sz) (hlay : pt_ty.layout? T = some (.Sized sz al))
    (haligned : al.isAligned p_ptr.thin_pointer.addr = true)
    (hd : D ⊢ WPi embedLangStep tid (ExceptT.run (env.checkValueDerefLang v pt_ty)) @> langH T (threadWP env TermPost) NoErrPost; ⊤{{ _u, D }}) :
    let p : MrPlace := { ptr := p_ptr, aligned := true }
    ▷ (live_place_pts_uninit T env { ptr := dst_ptr.widen none, aligned := true } (.own 1) pt_ty ∗
        live_place_pts T env { ptr := r_ptr.widen none, aligned := true } dq_r (.Ptr p_ptr) (.Ptr ptr_ty) ∗
        liveMutRefD T env pt_ty sz p v Back ∗ D ∗
        (live_place_pts T env { ptr := dst_ptr.widen none, aligned := true } (.own 1) v pt_ty -∗
          live_place_pts T env { ptr := r_ptr.widen none, aligned := true } dq_r (.Ptr p_ptr) (.Ptr ptr_ty) -∗
          liveMutRefD T env pt_ty sz p v Back -∗ D -∗
          cfg_region_wp env TermPost tid exits { stack := callers ++ [{ fr with next_stmt := fr.next_stmt + 1 }], state := .Enabled, unwind_payloads := up })) ⊢
      cfg_region_wp env TermPost tid exits { stack := callers ++ [fr], state := .Enabled, unwind_payloads := up } := by
  intro p; refine live_wp_assign_place_uninit env TermPost tid exits callers fr up blk (.Local dst) (.Load (.Deref (.Load (.Local r)) pt_ty)) _ hblk hne hstmt ?_
  iintro ⟨Hdst, Hr, Hh, HD, Hk⟩; ihave Hpl := iwp_evalPlace_local (threadWP env TermPost) NoErrPost tid { stack := callers ++ [fr], state := .Enabled, unwind_payloads := up } env dst fr pt_ty dst_ptr (Thread.curFrame_append_singleton callers fr .Enabled up) hfdst hdst $$ []
  · iempintro
  iapply IrisITree.wpi_wand $$ Hpl; iintro %res %hres; subst hres; dsimp only; iunfold liveMutRefD at Hh; iunfold mutRefHandle at Hh; icases Hh with ⟨⟨Hp, #Hinb⟩, Hback⟩
  ihave Hld_r := iwp_evalValue_load_local_live (threadWP env TermPost) NoErrPost tid { stack := callers ++ [fr], state := .Enabled, unwind_payloads := up } env fr r (.Ptr ptr_ty) r_ptr dq_r (.Ptr p_ptr) iprop(live_place_pts T env p (.own 1) v pt_ty ∗ live_place_inbounds T p sz) (Thread.curFrame_append_singleton callers fr .Enabled up) hfr hr hwf_r (live_checkValueDeref_ptr_sized (threadWP env TermPost) NoErrPost tid env p (.own 1) v pt_ty ptr_ty pointee sz al hsafe hsz_pt hlay) $$ [Hr Hp]; · iframe Hr Hp Hinb
  iclear Hinb; apply (iwp_evalValue_load_live (threadWP env TermPost) NoErrPost tid); apply (iwp_evalPlace_deref_safe_live (threadWP env TermPost) NoErrPost tid); iintro ⟨⟨⟨⟨Hdst, HD⟩, Hk⟩, Hback⟩, Hld_r⟩; iapply IrisITree.wpi_wand $$ Hld_r; iintro %res_r ⟨%hres_r, Hr', ⟨Hp', #Hinb'⟩⟩; subst hres_r; dsimp only; have hty_lay := Ty.layout_eq_ret_of_layout? T pt_ty (.Sized sz al) hlay; iexists p_ptr, ptr_ty, pointee, al, sz, (.Sized sz al), al, (.own 1), v, pt_ty, al
  isplitr; { ipureintro; refine ⟨rfl, rfl, hsafe, hal_pt, haligned, hsz_pt, hty_lay, ?_, hlay⟩; rw [hmeta]; rfl }; simp only [haligned]; isplitl [Hp']; { iexact Hp' }; isplitr; { iexact Hinb' }; iintro Hp''; icases live_place_pts_extract_val_valid env p (.own 1) v pt_ty $$ Hp'' with ⟨Hp'', #Hv⟩; iexists (.own 1), v, D; isplitr; { ipureintro; exact ⟨hwf_pt, hd⟩ }; isplitl [Hp'']; { iexact Hp'' }; isplitl [HD]; { iexact HD }; iintro ⟨Hp''', HD⟩; isplitr; { ipureintro; exact ⟨trivial, hwide, hwf_pt⟩ }; isplitl [Hdst]; { iexact Hdst }; isplitr; { iexact Hv }
  iintro Hdst'; iexists callers, fr; isplitr; { ipureintro; exact ⟨rfl, trivial⟩ }; iapply Hk $$ Hdst' Hr' [Hp''' Hback] HD; iunfold liveMutRefD; iunfold mutRefHandle; dsimp only [p]; iframe Hp''' Hinb' Hback

private theorem box_assign_transmute_box_to_raw_uninit {T : Type} [Target T] {hlc : HasLC} {GF : BundledGFunctors}
    [InvGS_gen hlc GF] [BasicMemGS T GF] [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF] (hwide : Target.WidePtrWf T)
    (env : GlobalEnv (BasicMem T)) (TermPost : TerminationInfo → IProp GF) (tid : ThreadId) (exits : BbName → Thread (BasicMem T) → IProp GF)
    (callers : SpecList (StackFrame (BasicMem T))) (fr : StackFrame (BasicMem T)) (up : SpecList (ThinPointer (BasicProvenance Unit)))
    (blk : BasicBlock) (dst src : LocalName) (boxTy : Ty) (pointee : PointeeInfo)
    (dst_ptr src_ptr : ThinPointer (BasicProvenance Unit)) (dq_src : DFrac) (ptr : Pointer (BasicProvenance Unit)) (D : IProp GF)
    (hbox : boxTy = stdBoxTy pointee) (hmk : pointee.layout.metaKind = .None)
    (hblk : fr.func.blocks.get fr.next_block = some blk) (hne : (fr.next_stmt == blk.statements.len) = false)
    (hstmt : blk.statements.indexAtM fr.next_stmt = .ret (.Assign (.Local dst) (.UnOp (.Cast (.Transmute stdThinRawTy)) (.Load (.Local src)))))
    (hfdst : fr.func.locals.get dst = some stdThinRawTy) (hdst : fr.locals.get dst = some dst_ptr)
    (hfsrc : fr.func.locals.get src = some boxTy) (hsrc : fr.locals.get src = some src_ptr)
    (hwf_dst : stdThinRawTy.Wf T env.prog) (hwf_src : boxTy.Wf T env.prog)
    (hd_box : D ⊢ WPi embedLangStep tid (ExceptT.run (env.checkValueDerefLang (.Ptr ptr) boxTy)) @> langH T (threadWP env TermPost) NoErrPost; ⊤{{ _u, D }}) :
    ▷ (live_place_pts_uninit T env { ptr := dst_ptr.widen none, aligned := true } (.own 1) stdThinRawTy ∗
        live_place_pts T env { ptr := src_ptr.widen none, aligned := true } dq_src (.Ptr ptr) boxTy ∗ D ∗
        (live_place_pts T env { ptr := dst_ptr.widen none, aligned := true } (.own 1) (.Ptr ptr) stdThinRawTy -∗
          live_place_pts T env { ptr := src_ptr.widen none, aligned := true } dq_src (.Ptr ptr) boxTy -∗ D -∗
          cfg_region_wp env TermPost tid exits { stack := callers ++ [{ fr with next_stmt := fr.next_stmt + 1 }], state := .Enabled, unwind_payloads := up })) ⊢
      cfg_region_wp env TermPost tid exits { stack := callers ++ [fr], state := .Enabled, unwind_payloads := up } := by
  subst hbox; have hno_dst : stdThinRawTy.hasNoSafePtrs = true := by simp [stdThinRawTy, Ty.hasNoSafePtrs, PtrType.safePointee]
  refine live_wp_assign_place_uninit env TermPost tid exits callers fr up blk (.Local dst) (.UnOp (.Cast (.Transmute stdThinRawTy)) (.Load (.Local src))) _ hblk hne hstmt ?_
  iintro ⟨Hdst, Hsrc, HD, Hk⟩; ihave Hpl := iwp_evalPlace_local (threadWP env TermPost) NoErrPost tid { stack := callers ++ [fr], state := .Enabled, unwind_payloads := up } env dst fr stdThinRawTy dst_ptr (Thread.curFrame_append_singleton callers fr .Enabled up) hfdst hdst $$ []
  · iempintro
  iapply IrisITree.wpi_wand $$ Hpl; iintro %res %hres; subst hres; dsimp only
  iapply (iwp_evalValue_unOp_cast_transmute_noSafePtrs (threadWP env TermPost) NoErrPost tid { stack := callers ++ [fr], state := .Enabled, unwind_payloads := up } env stdThinRawTy (.Load (.Local src)) hno_dst _ iprop(live_place_pts_uninit T env { ptr := dst_ptr.widen none, aligned := true } (.own 1) stdThinRawTy ∗ live_place_pts T env { ptr := src_ptr.widen none, aligned := true } dq_src (.Ptr ptr) (stdBoxTy pointee) ∗ D ∗ (live_place_pts T env { ptr := dst_ptr.widen none, aligned := true } (.own 1) (.Ptr ptr) stdThinRawTy -∗ live_place_pts T env { ptr := src_ptr.widen none, aligned := true } dq_src (.Ptr ptr) (stdBoxTy pointee) -∗ D -∗ cfg_region_wp env TermPost tid exits { stack := callers ++ [{ fr with next_stmt := fr.next_stmt + 1 }], state := .Enabled, unwind_payloads := up })))
  · iintro ⟨Hdst, Hsrc, HD, Hk⟩; ihave Hld := iwp_evalValue_load_local_live (threadWP env TermPost) NoErrPost tid { stack := callers ++ [fr], state := .Enabled, unwind_payloads := up } env fr src (stdBoxTy pointee) src_ptr dq_src (.Ptr ptr) D (Thread.curFrame_append_singleton callers fr .Enabled up) hfsrc hsrc hwf_src hd_box $$ [Hsrc HD]; · iframe Hsrc HD
    iapply IrisITree.wpi_wand $$ Hld; iintro %res2 ⟨%hres2, Hsrc', HD⟩; subst hres2; dsimp only; icases live_place_pts_extract_val_valid env { ptr := src_ptr.widen none, aligned := true } dq_src (.Ptr ptr) (stdBoxTy pointee) $$ Hsrc' with ⟨Hsrc', #Hv_box⟩; icases live_ptr_valid_of_val_valid env (.Ptr ptr) (.Box pointee) $$ Hv_box with ⟨%p', %hp', #Hpv_box⟩; cases hp'
    icases (show ptr_valid T env ptr (.Box pointee) ⊢@{IProp GF} ⌜SpecInt.inBounds ptr.thin_pointer.addr .Unsigned (Target.ptrSize T) = true ∧ ptr.metadata = none⌝ from by
      unfold ptr_valid; iintro ⟨%ha, %hm, _⟩; ipureintro; refine ⟨ha, ?_⟩; rw [PtrType.metaKind, hmk] at hm; cases hm_eq : ptr.metadata <;> simp [hm_eq] at hm; rfl) $$ Hpv_box with ⟨%haddr, %hmeta⟩
    have hptr_eq : ptr.thin_pointer.widen none = ptr := by cases ptr; cases hmeta; rfl
    obtain ⟨bs_u8, _, henc_raw, _⟩ := encodePtr_eq_ret T ptr.thin_pointer haddr
    let bs : SpecList (AbstractByte (BasicProvenance Unit)) := SpecList.mapWithIdx bs_u8 fun i b => AbstractByte.Init b (ptr.thin_pointer.provenance.map fun pv => ⟨pv, i⟩)
    have hdec_ptr : OptionT.run (@decodePtr T _ (BasicProvenance Unit) instBEqProd bs) = .ret (some ptr.thin_pointer) := decodePtr_encodePtr_ret T ptr.thin_pointer bs ((runPanic_eq_ok_iff _ _).mpr henc_raw)
    have hdec_raw : OptionT.run (@Ty.decode T _ (Memory.Provenance (BasicMem T)) instBEqOfDecidableEq (.Ptr (.Raw .None)) bs) = .ret (some (.Ptr ptr)) := by
      rw [(std_basicProv_beq_eq (T := T)), ← hptr_eq]; unfold Ty.decode; have hwp0 : (PtrType.Raw .None).asWidePair T = .ret none := rfl; rw [box_opt_bind_some _ none _ (box_opt_lift_ret _ none hwp0)]; dsimp only; rw [OptionT.run_bind, hdec_ptr]; rfl
    have hlay_raw : stdThinRawTy.layout T = .ret (.Sized (Target.ptrSize T) (Target.ptrAlign T)) := rfl
    have hlay_box : (stdBoxTy pointee).layout T = .ret (.Sized (Target.ptrSize T) (Target.ptrAlign T)) := by simp only [stdBoxTy, Ty.layout, Ty.layout?, PtrType.metaKind, hmk]; rfl
    have hwp_box : (PtrType.Box pointee).asWidePair T = .ret none := by simp [PtrType.asWidePair, PtrType.metaKind, hmk]; rfl
    have henc_box : (stdBoxTy pointee).encode T (.Ptr ptr) = .ret bs := by
      rw [← hptr_eq]; unfold stdBoxTy Ty.encode; dsimp only; rw [hwp_box]; simp only [ThinPointer.widen, Option.isNone_none, assertM, ↓reduceIte, pure_bind]; exact henc_raw
    iexists (Target.ptrAlign T), (Target.ptrAlign T), (Target.ptrSize T), bs, (.Ptr ptr); isplitr; { ipureintro; exact ⟨hlay_box, hlay_raw, henc_box, hdec_raw⟩ }
    isplitr; { rw [← hptr_eq]; iapply (box_ptr_val_valid_raw_none env ptr.thin_pointer haddr) }; iintro _; isplitr; { ipureintro; exact ⟨rfl, hwide, hwf_dst⟩ }
    isplitl [Hdst]; { iexact Hdst }; isplitr; { rw [← hptr_eq]; iapply (box_ptr_val_valid_raw_none env ptr.thin_pointer haddr) }; iintro Hdst'; iexists callers, fr; isplitr; { ipureintro; exact ⟨rfl, rfl⟩ }; iapply Hk $$ Hdst' Hsrc' HD
  · iframe Hdst Hsrc HD Hk

private theorem box_assign_addrOf_deref_raw_uninit {T : Type} [Target T] {hlc : HasLC} {GF : BundledGFunctors}
    [InvGS_gen hlc GF] [BasicMemGS T GF] [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF] (hwide : Target.WidePtrWf T)
    (env : GlobalEnv (BasicMem T)) (TermPost : TerminationInfo → IProp GF) (tid : ThreadId) (exits : BbName → Thread (BasicMem T) → IProp GF)
    (callers : SpecList (StackFrame (BasicMem T))) (fr : StackFrame (BasicMem T)) (up : SpecList (ThinPointer (BasicProvenance Unit)))
    (blk : BasicBlock) (dst r : LocalName) (outPointee : PointeeInfo) (pt_ty : Ty) (sz : Size) (al : Align)
    (dst_ptr r_ptr : ThinPointer (BasicProvenance Unit)) (p_ptr : Pointer (BasicProvenance Unit)) (dq_r : DFrac) (v : MrValue)
    (hblk : fr.func.blocks.get fr.next_block = some blk) (hne : (fr.next_stmt == blk.statements.len) = false)
    (hstmt : blk.statements.indexAtM fr.next_stmt = .ret (.Assign (.Local dst) (.AddrOf (.Deref (.Load (.Local r)) pt_ty) (.Ref .Mutable outPointee))))
    (hfdst : fr.func.locals.get dst = some (mutRefTy outPointee)) (hdst : fr.locals.get dst = some dst_ptr)
    (hfr : fr.func.locals.get r = some stdThinRawTy) (hr : fr.locals.get r = some r_ptr)
    (hwf_out : (mutRefTy outPointee).Wf T env.prog) (hwf_in : stdThinRawTy.Wf T env.prog) (hmeta : p_ptr.metadata = none)
    (hsz_out : env.computeSize outPointee.layout p_ptr.metadata = .ret sz) (hlay : pt_ty.layout? T = some (.Sized sz al)) :
    let p : MrPlace := { ptr := p_ptr, aligned := true }
    ▷ (live_place_pts_uninit T env { ptr := dst_ptr.widen none, aligned := true } (.own 1) (mutRefTy outPointee) ∗
        live_place_pts T env { ptr := r_ptr.widen none, aligned := true } dq_r (.Ptr p_ptr) stdThinRawTy ∗
        ptr_valid T env p_ptr (.Ref .Mutable outPointee) ∗
        live_place_pts T env p (.own 1) v pt_ty ∗ live_place_inbounds T p sz ∗
        (live_place_pts T env { ptr := dst_ptr.widen none, aligned := true } (.own 1) (.Ptr p_ptr) (mutRefTy outPointee) -∗
          live_place_pts T env { ptr := r_ptr.widen none, aligned := true } dq_r (.Ptr p_ptr) stdThinRawTy -∗
          live_place_pts T env p (.own 1) v pt_ty -∗ live_place_inbounds T p sz -∗
          cfg_region_wp env TermPost tid exits { stack := callers ++ [{ fr with next_stmt := fr.next_stmt + 1 }], state := .Enabled, unwind_payloads := up })) ⊢
      cfg_region_wp env TermPost tid exits { stack := callers ++ [fr], state := .Enabled, unwind_payloads := up } := by
  intro p; refine live_wp_assign_place_uninit env TermPost tid exits callers fr up blk (.Local dst) (.AddrOf (.Deref (.Load (.Local r)) pt_ty) (.Ref .Mutable outPointee)) _ hblk hne hstmt ?_
  iintro ⟨Hdst, Hr, #Hpv, Hp, #Hinb, Hk⟩; ihave Hpl := iwp_evalPlace_local (threadWP env TermPost) NoErrPost tid { stack := callers ++ [fr], state := .Enabled, unwind_payloads := up } env dst fr (mutRefTy outPointee) dst_ptr (Thread.curFrame_append_singleton callers fr .Enabled up) hfdst hdst $$ []
  · iempintro
  iapply IrisITree.wpi_wand $$ Hpl; iintro %res %hres; subst hres; dsimp only; have hno_r : stdThinRawTy.hasNoSafePtrs = true := by simp [stdThinRawTy, Ty.hasNoSafePtrs, PtrType.safePointee]
  apply (iwp_evalValue_addrOf (threadWP env TermPost) NoErrPost tid); apply (iwp_evalPlace_deref_raw (threadWP env TermPost) NoErrPost tid); apply (iwp_evalValue_load_noSafePtrs_live (threadWP env TermPost) NoErrPost tid)
  iintro ⟨⟨⟨⟨⟨Hdst, Hr⟩, #Hpv⟩, Hp⟩, #Hinb⟩, Hk⟩; ihave Hpl_r := iwp_evalPlace_local (threadWP env TermPost) NoErrPost tid { stack := callers ++ [fr], state := .Enabled, unwind_payloads := up } env r fr stdThinRawTy r_ptr (Thread.curFrame_append_singleton callers fr .Enabled up) hfr hr $$ []
  · iempintro
  iapply IrisITree.wpi_wand $$ Hpl_r; iintro %res_r %hres_r; subst hres_r; dsimp only; iexists dq_r, (.Ptr p_ptr); isplitr; { ipureintro; exact ⟨hwf_in, hno_r⟩ }; isplitl [Hr]; { iexact Hr }; iintro Hr'; have hty_lay := Ty.layout_eq_ret_of_layout? T pt_ty (.Sized sz al) hlay
  have hcomp_al : env.computeAlign (.Sized sz al) p_ptr.metadata = .ret al := by rw [hmeta]; rfl
  iexists p_ptr, (.Raw .None), (.Sized sz al), al; isplitr; { ipureintro; exact ⟨rfl, rfl, rfl, hty_lay, hcomp_al⟩ }; iexists callers, fr, iprop(live_place_pts T env p (.own 1) v pt_ty ∗ live_place_inbounds T p sz); isplitr; { ipureintro; exact ⟨rfl, live_checkPtrDeref_ptr_sized (threadWP env TermPost) NoErrPost tid env p (.own 1) v pt_ty (.Ref .Mutable outPointee) outPointee sz al rfl hsz_out hlay⟩ }; isplitr; { iexact Hpv }; isplitl [Hp]; { iframe Hp Hinb }; iintro ⟨_, ⟨Hp', #Hinb'⟩⟩
  isplitr; { ipureintro; exact ⟨rfl, hwide, hwf_out⟩ }; isplitl [Hdst]; { iexact Hdst }; isplitr; { iapply live_val_valid_ptr $$ Hpv }; iintro Hdst'; iexists callers, fr; isplitr; { ipureintro; exact ⟨rfl, rfl⟩ }; iapply Hk $$ Hdst' Hr' Hp' Hinb'

private theorem box_assign_addrOf_deref_ref_to_raw_uninit {T : Type} [Target T] {hlc : HasLC} {GF : BundledGFunctors}
    [InvGS_gen hlc GF] [BasicMemGS T GF] [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF] (hwide : Target.WidePtrWf T)
    (env : GlobalEnv (BasicMem T)) (TermPost : TerminationInfo → IProp GF) (tid : ThreadId) (exits : BbName → Thread (BasicMem T) → IProp GF)
    (callers : SpecList (StackFrame (BasicMem T))) (fr : StackFrame (BasicMem T)) (up : SpecList (ThinPointer (BasicProvenance Unit)))
    (blk : BasicBlock) (dst r : LocalName) (inPointee : PointeeInfo) (pt_ty : Ty) (sz : Size) (al : Align)
    (dst_ptr r_ptr : ThinPointer (BasicProvenance Unit)) (p_ptr : Pointer (BasicProvenance Unit)) (dq_r : DFrac) (v : MrValue)
    (hblk : fr.func.blocks.get fr.next_block = some blk) (hne : (fr.next_stmt == blk.statements.len) = false)
    (hstmt : blk.statements.indexAtM fr.next_stmt = .ret (.Assign (.Local dst) (.AddrOf (.Deref (.Load (.Local r)) pt_ty) (.Raw .None))))
    (hfdst : fr.func.locals.get dst = some stdThinRawTy) (hdst : fr.locals.get dst = some dst_ptr)
    (hfr : fr.func.locals.get r = some (mutRefTy inPointee)) (hr : fr.locals.get r = some r_ptr)
    (hwf_out : stdThinRawTy.Wf T env.prog) (hwf_in : (mutRefTy inPointee).Wf T env.prog) (hmeta : p_ptr.metadata = none)
    (hal : env.computeAlign inPointee.layout p_ptr.metadata = .ret al) (hsz : env.computeSize inPointee.layout p_ptr.metadata = .ret sz)
    (hlay : pt_ty.layout? T = some (.Sized sz al)) (haligned : al.isAligned p_ptr.thin_pointer.addr = true) :
    let p : MrPlace := { ptr := p_ptr, aligned := true }
    ▷ (live_place_pts_uninit T env { ptr := dst_ptr.widen none, aligned := true } (.own 1) stdThinRawTy ∗
        live_place_pts T env { ptr := r_ptr.widen none, aligned := true } dq_r (.Ptr p_ptr) (mutRefTy inPointee) ∗
        ptr_valid T env p_ptr (.Raw .None) ∗
        live_place_pts T env p (.own 1) v pt_ty ∗ live_place_inbounds T p sz ∗
        (live_place_pts T env { ptr := dst_ptr.widen none, aligned := true } (.own 1) (.Ptr p_ptr) stdThinRawTy -∗
          live_place_pts T env { ptr := r_ptr.widen none, aligned := true } dq_r (.Ptr p_ptr) (mutRefTy inPointee) -∗
          live_place_pts T env p (.own 1) v pt_ty -∗ live_place_inbounds T p sz -∗
          cfg_region_wp env TermPost tid exits { stack := callers ++ [{ fr with next_stmt := fr.next_stmt + 1 }], state := .Enabled, unwind_payloads := up })) ⊢
      cfg_region_wp env TermPost tid exits { stack := callers ++ [fr], state := .Enabled, unwind_payloads := up } := by
  intro p; refine live_wp_assign_place_uninit env TermPost tid exits callers fr up blk (.Local dst) (.AddrOf (.Deref (.Load (.Local r)) pt_ty) (.Raw .None)) _ hblk hne hstmt ?_
  iintro ⟨Hdst, Hr, #Hpv, Hp, #Hinb, Hk⟩; ihave Hpl := iwp_evalPlace_local (threadWP env TermPost) NoErrPost tid { stack := callers ++ [fr], state := .Enabled, unwind_payloads := up } env dst fr stdThinRawTy dst_ptr (Thread.curFrame_append_singleton callers fr .Enabled up) hfdst hdst $$ []
  · iempintro
  iapply IrisITree.wpi_wand $$ Hpl; iintro %res %hres; subst hres; dsimp only; have hty_lay := Ty.layout_eq_ret_of_layout? T pt_ty (.Sized sz al) hlay
  apply (iwp_evalValue_addrOf (threadWP env TermPost) NoErrPost tid); apply (iwp_evalPlace_deref_safe_live (threadWP env TermPost) NoErrPost tid); iintro ⟨⟨⟨⟨⟨Hdst, Hr⟩, #Hpv⟩, Hp⟩, #Hinb⟩, Hk⟩
  ihave Hld_r := iwp_evalValue_load_local_live (threadWP env TermPost) NoErrPost tid { stack := callers ++ [fr], state := .Enabled, unwind_payloads := up } env fr r (mutRefTy inPointee) r_ptr dq_r (.Ptr p_ptr) iprop(live_place_pts T env p (.own 1) v pt_ty ∗ live_place_inbounds T p sz) (Thread.curFrame_append_singleton callers fr .Enabled up) hfr hr hwf_in (live_checkValueDeref_ptr_sized (threadWP env TermPost) NoErrPost tid env p (.own 1) v pt_ty (.Ref .Mutable inPointee) inPointee sz al rfl hsz hlay) $$ [Hr Hp]; · iframe Hr Hp Hinb
  iapply IrisITree.wpi_wand $$ Hld_r; iintro %res_r ⟨%hres_r, Hr', ⟨Hp', #Hinb'⟩⟩; subst hres_r; dsimp only; iexists p_ptr, (.Ref .Mutable inPointee), inPointee, al, sz, (.Sized sz al), al, (.own 1), v, pt_ty, al
  isplitr; { ipureintro; refine ⟨rfl, rfl, rfl, hal, haligned, hsz, hty_lay, ?_, hlay⟩; rw [hmeta]; rfl }; simp only [haligned]; isplitl [Hp']; { iexact Hp' }; isplitr; { iexact Hinb' }; iintro Hp''
  have hchk_raw := iwp_checkPtrDerefLang_nonSafe (threadWP env TermPost) NoErrPost tid (Ms := ⊤) env p_ptr (.Raw .None) rfl
  iexists callers, fr, iprop(emp); isplitr; { ipureintro; exact ⟨rfl, hchk_raw⟩ }; isplitr; { iexact Hpv }; isplitr; { iempintro }; iintro ⟨_, _⟩; isplitr; { apply BI.pure_intro; exact ⟨trivial, hwide, hwf_out⟩ }; isplitl [Hdst]; { iexact Hdst }; isplitr; { iapply live_val_valid_ptr $$ Hpv }; iintro Hdst'; iexists callers, fr; isplitr; { apply BI.pure_intro; exact ⟨rfl, trivial⟩ }; iapply Hk $$ Hdst' Hr' Hp'' Hinb'

theorem box_call_1_ptr_pre {T : Type} [Target T] {hlc : HasLC} {GF : BundledGFunctors}
    [InvGS_gen hlc GF] [BasicMemGS T GF] [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF] (hwide : Target.WidePtrWf T)
    (env : GlobalEnv (BasicMem T)) (TermPost : TerminationInfo → IProp GF) (tid : ThreadId) (exits : BbName → Thread (BasicMem T) → IProp GF)
    (callers : SpecList (StackFrame (BasicMem T))) (caller_fr : StackFrame (BasicMem T)) (up : SpecList (ThinPointer (BasicProvenance Unit)))
    (blk : BasicBlock) (fnName : FnName) (fnPtrTy : Ty) (conv : CallingConvention)
    (argLoc retLoc : LocalName) (nb : BbName) (ub : Option BbName) (callee : Function)
    (fnPtr argPtr retPtr : ThinPointer (BasicProvenance Unit)) (arg_ty cal_arg_ty ret_ty : Ty) (argLocCal : LocalName) (argVal : MrValue)
    (Pre : SpecList (MrValue × Ty) → IProp GF) (Post : MrValue → IProp GF)
    (hbb : caller_fr.func.blocks.get caller_fr.next_block = some blk) (hlen : (caller_fr.next_stmt == blk.statements.len) = true)
    (hterm : blk.terminator = .Call (.Constant (.FnPointer fnName) fnPtrTy) conv [.InPlace (.Local argLoc)] (.Local retLoc) (some nb) ub)
    (hfty_arg : caller_fr.func.locals.get argLoc = some arg_ty) (hget_arg : caller_fr.locals.get argLoc = some argPtr) (hwf_arg : arg_ty.Wf T env.prog)
    (hd : Pre [(argVal, arg_ty)] ⊢ WPi embedLangStep tid (ExceptT.run (env.checkValueDerefLang argVal arg_ty)) @> langH T (threadWP env TermPost) NoErrPost; ⊤{{ _u, Pre [(argVal, arg_ty)] }})
    (hfty_ret : caller_fr.func.locals.get retLoc = some ret_ty) (hget_ret : caller_fr.locals.get retLoc = some retPtr)
    (hfn_ptr : env.fn_ptrs.get fnName = some fnPtr) (hfn_from : (env.fnFromPtr (.Ptr (fnPtr.widen none))).run = .ret (.ok callee))
    (hwf_fn : Function.Wf T callee env.prog) (hvsz : Function.localsValidSize T callee = true) (hconv : conv = callee.calling_convention)
    (hcal_ret : callee.locals.get callee.ret = some ret_ty) (hret_compat : checkAbiCompatibility ret_ty ret_ty = .ret true)
    (hargs : callee.args = [argLocCal]) (hcal_arg : callee.locals.get argLocCal = some cal_arg_ty) (harg_compat : checkAbiCompatibility arg_ty cal_arg_ty = .ret true) :
    ▷ (live_place_pts_uninit T env { ptr := retPtr.widen none, aligned := true } (.own 1) ret_ty ∗
        live_place_pts T env { ptr := argPtr.widen none, aligned := true } (.own 1) argVal arg_ty ∗
        Pre [(argVal, arg_ty)] ∗ live_fn_spec env TermPost callee Pre Post ∗
        (∀ ret_val, Post ret_val -∗ val_valid T env ret_val ret_ty -∗
          live_place_pts T env { ptr := retPtr.widen none, aligned := true } (.own 1) ret_val ret_ty -∗
          live_place_pts_uninit T env { ptr := argPtr.widen none, aligned := true } (.own 1) arg_ty -∗
          cfg_region_wp env TermPost tid exits { stack := callers ++ [caller_fr.jumpToBlock nb], state := .Enabled, unwind_payloads := up })) ⊢
      cfg_region_wp env TermPost tid exits { stack := callers ++ [caller_fr], state := .Enabled, unwind_payloads := up } := by
  iintro ⟨Hret, Harg, Hpre, Hfn, Hk⟩
  let Q : IProp GF := live_place_pts_uninit T env { ptr := argPtr.widen none, aligned := true } (.own 1) arg_ty
  iapply (live_wp_call_frame hwide env TermPost tid exits callers caller_fr up blk fnName fnPtrTy conv [.InPlace (.Local argLoc)] retLoc nb ub callee fnPtr retPtr ret_ty ret_ty Pre Post
    hbb hlen hterm hfty_ret hget_ret hfn_ptr hfn_from hwf_fn hvsz hconv hcal_ret rfl hret_compat iprop(live_place_pts T env { ptr := argPtr.widen none, aligned := true } (.own 1) argVal arg_ty ∗ Pre [(argVal, arg_ty)]) Q [(argVal, arg_ty)] ?_ (by rw [hargs]; rfl) ?_)
  · iintro ⟨Ha, Hp⟩; iapply (evalArgsWP_inPlace_local_ptr env TermPost tid argLoc [] callers caller_fr up arg_ty argPtr argVal (Pre [(argVal, arg_ty)]) hfty_arg hget_arg hwf_arg hd)
    isplitl [Ha]; { iexact Ha }; isplitl [Hp]; { iexact Hp }; iintro Hua #Hva Hp'; dsimp only [evalArgsWP, listSep]
    isplitr; · ipureintro; exact ⟨rfl, rfl⟩
    isplitr; · isplitr; { iexact Hva }; ipureintro; trivial
    isplitl [Hp']; { iexact Hp' }; iexact Hua
  · intro loc cval cty hc; rw [hargs] at hc; simp at hc; rcases hc with ⟨rfl, rfl, rfl⟩; exact ⟨cal_arg_ty, hcal_arg, harg_compat, hwf_arg⟩
  · inext; isplitl [Hret]; { iexact Hret }; isplitl [Harg Hpre]; · isplitl [Harg]; { iexact Harg }; iexact Hpre
    isplitl [Hfn]; { iexact Hfn }; iintro %rv Hq Hp Hr; icases live_place_pts_extract_val_valid env _ _ rv ret_ty $$ Hr with ⟨Hr, #Hv⟩; iapply Hk $$ Hp Hv Hr Hq

private theorem box_intoRaw_b3_tail {T : Type} [Target T] (hwide : Target.WidePtrWf T)
    {hlc : HasLC} {GF : BundledGFunctors} [InvGS_gen hlc GF] [BasicMemGS T GF] [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF]
    (env : GlobalEnv (BasicMem T)) (TermPost : TerminationInfo → IProp GF) (func : Function)
    (t2 t4 t5 t6 t7 t8 t9 : LocalName) (b3 : BbName) (nb : BbName) (ub : Option BbName)
    (boxTy mdTy pt_ty : Ty) (pointee boxPointee mdPointee : PointeeInfo)
    (ptr : Pointer (BasicProvenance Unit)) (ptVal : MrValue) (pt_sz : Size) (pt_al : Align)
    (tid : ThreadId) (callers : SpecList (StackFrame (BasicMem T))) (caller_fr : StackFrame (BasicMem T))
    (up : SpecList (ThinPointer (BasicProvenance Unit)))
    (caller_ret_ptr ret_ptr p1 pt2 pt4 pt5 pt6 pt7 pt8 pt9 : ThinPointer (BasicProvenance Unit))
    (id0 id1 id2 id4 id5 id6 id7 id8 id9 : AllocId) (b3_locs : SpecMap LocalName (ThinPointer (BasicProvenance Unit)))
    (hbox : boxTy = stdBoxTy pointee) (hmk : pointee.layout.metaKind = .None)
    (hbx_lay : boxPointee.layout = .Sized (Target.ptrSize T) (Target.ptrAlign T))
    (hlay_box : boxTy.layout? T = some (.Sized (Target.ptrSize T) (Target.ptrAlign T)))
    (hlay_md : mdTy.layout? T = some (.Sized (Target.ptrSize T) (Target.ptrAlign T)))
    (hlay_ref_pt : (mutRefTy pointee).layout? T = some (.Sized (Target.ptrSize T) (Target.ptrAlign T)))
    (hlay_ref_bx : (mutRefTy boxPointee).layout? T = some (.Sized (Target.ptrSize T) (Target.ptrAlign T)))
    (hlay_ref_md : (mutRefTy mdPointee).layout? T = some (.Sized (Target.ptrSize T) (Target.ptrAlign T)))
    (hmeta : ptr.metadata = none) (hsz_pt : env.computeSize pointee.layout ptr.metadata = .ret pt_sz)
    (hal_pt : env.computeAlign pointee.layout ptr.metadata = .ret pt_al) (hlay_pt : pt_ty.layout? T = some (.Sized pt_sz pt_al))
    (haligned_pt : pt_al.isAligned ptr.thin_pointer.addr = true) (hpt2_al : (Target.ptrAlign T).isAligned pt2.addr = true)
    (hwf : func.Wf T env.prog) (hret : func.ret = ln 0)
    (ht_ge : ∀ t ∈ [t2, t4, t5, t6, t7, t8, t9], compare (ln 2) t ≠ .gt)
    (ht_nodup : [ln 0, ln 1, t2, t4, t5, t6, t7, t8, t9].Nodup)
    (hf0 : func.locals.get (ln 0) = some stdThinRawTy) (hf1 : func.locals.get (ln 1) = some boxTy)
    (hft2 : func.locals.get t2 = some mdTy) (hft4 : func.locals.get t4 = some stdThinRawTy)
    (hft5 : func.locals.get t5 = some (mutRefTy pointee)) (hft6 : func.locals.get t6 = some (mutRefTy boxPointee))
    (hft7 : func.locals.get t7 = some (mutRefTy mdPointee)) (hft8 : func.locals.get t8 = some boxTy) (hft9 : func.locals.get t9 = some stdThinRawTy)
    (hprov0 : ret_ptr.provenance = some (id0, ())) (hprov1 : p1.provenance = some (id1, ())) (hprov2 : pt2.provenance = some (id2, ()))
    (hprov4 : pt4.provenance = some (id4, ())) (hprov5 : pt5.provenance = some (id5, ())) (hprov6 : pt6.provenance = some (id6, ()))
    (hprov7 : pt7.provenance = some (id7, ())) (hprov8 : pt8.provenance = some (id8, ())) (hprov9 : pt9.provenance = some (id9, ()))
    (hbb3 : func.blocks.get b3 = some ⟨[.StorageDead t7, .Assign (.Local t8) (.Load (.Deref (.Load (.Local t6)) boxTy)),
        .Assign (.Local t9) (.UnOp (.Cast (.Transmute stdThinRawTy)) (.Load (.Local t8))),
        .Assign (.Local t5) (.AddrOf (.Deref (.Load (.Local t9)) pt_ty) (.Ref .Mutable pointee)),
        .Assign (.Local t4) (.AddrOf (.Deref (.Load (.Local t5)) pt_ty) (.Raw .None)),
        .Assign (.Local (ln 0)) (.Load (.Local t4)), .StorageDead t6, .StorageDead t5, .StorageDead t4, .StorageDead t2], .Return, .Regular⟩)
    (hlive : LiveLocals (ln 2) b3_locs [(t7, pt7), (t6, pt6), (t5, pt5), (t4, pt4), (t2, pt2), (t9, pt9), (t8, pt8), (ln 0, ret_ptr), (ln 1, p1)]) :
    let ptPlace : MrPlace := { ptr := ptr, aligned := true }; let p_t2 : MrPlace := { ptr := pt2.widen none, aligned := true };
    let Back2 : MrValue → IProp GF := fun w => iprop(live_place_pts T env p_t2 (.own 1) w mdTy ∗ live_place_inbounds T p_t2 (Target.ptrSize T));
    let Back1 : MrValue → IProp GF := fun w => liveMutRefD T env mdTy (Target.ptrSize T) p_t2 (.Tuple [w]) Back2;
    let D_pt : IProp GF := iprop(live_place_pts T env ptPlace (.own 1) ptVal pt_ty ∗ live_place_inbounds T ptPlace pt_sz);
    (ptr_valid T env ptr (.Ref .Mutable pointee) ∗ ptr_valid T env ptr (.Raw .None) ∗
      stackSlotTok T id0 .Stack ret_ptr.addr (Target.ptrSize T) (Target.ptrAlign T) ∗ live_place_pts_uninit T env { ptr := ret_ptr.widen none, aligned := true } (.own 1) stdThinRawTy ∗
      stackSlotTok T id9 .Stack pt9.addr (Target.ptrSize T) (Target.ptrAlign T) ∗ live_place_pts_uninit T env { ptr := pt9.widen none, aligned := true } (.own 1) stdThinRawTy ∗
      stackSlotTok T id8 .Stack pt8.addr (Target.ptrSize T) (Target.ptrAlign T) ∗ live_place_pts_uninit T env { ptr := pt8.widen none, aligned := true } (.own 1) boxTy ∗
      stackSlotTok T id7 .Stack pt7.addr (Target.ptrSize T) (Target.ptrAlign T) ∗ live_place_pts_uninit T env { ptr := pt7.widen none, aligned := true } (.own 1) (mutRefTy mdPointee) ∗
      stackSlotTok T id6 .Stack pt6.addr (Target.ptrSize T) (Target.ptrAlign T) ∗ live_place_pts T env { ptr := pt6.widen none, aligned := true } (.own 1) (.Ptr p_t2.ptr) (mutRefTy boxPointee) ∗
      stackSlotTok T id5 .Stack pt5.addr (Target.ptrSize T) (Target.ptrAlign T) ∗ live_place_pts_uninit T env { ptr := pt5.widen none, aligned := true } (.own 1) (mutRefTy pointee) ∗
      stackSlotTok T id4 .Stack pt4.addr (Target.ptrSize T) (Target.ptrAlign T) ∗ live_place_pts_uninit T env { ptr := pt4.widen none, aligned := true } (.own 1) stdThinRawTy ∗
      stackSlotTok T id2 .Stack pt2.addr (Target.ptrSize T) (Target.ptrAlign T) ∗ liveMutRefD T env boxTy (Target.ptrSize T) p_t2 (.Ptr ptr) Back1 ∗ D_pt ∗
      stackSlotTok T id1 .Stack p1.addr (Target.ptrSize T) (Target.ptrAlign T) ∗ live_place_pts T env { ptr := p1.widen none, aligned := true } (.own 1) (.Ptr ptr) boxTy ∗
      live_place_pts_uninit T env { ptr := caller_ret_ptr.widen none, aligned := true } (.own 1) stdThinRawTy ∗
      (∀ rv caller_th', ⌜({ stack := callers ++ [caller_fr], state := .Enabled, unwind_payloads := up } : Thread (BasicMem T)).jumpToBlock nb = .ret caller_th'⌝ -∗
        iprop(⌜rv = .Ptr ptr⌝ ∗ D_pt) -∗ live_place_pts T env { ptr := caller_ret_ptr.widen none, aligned := true } (.own 1) rv stdThinRawTy -∗ threadWP env TermPost tid caller_th')) ⊢
      cfg_region_wp env TermPost tid (fun _ _ => iprop(False)) { stack := (callers ++ [caller_fr]) ++ [⟨func, b3_locs, .BackToCaller (some nb) ub caller_ret_ptr, b3, 0, ()⟩], state := .Enabled, unwind_payloads := up } := by
  intro ptPlace p_t2 Back2 Back1 D_pt
  have hne01 : ln 0 ≠ ln 1 := by decide
  have hne08 : ln 0 ≠ t8 := box_nodup_get_ne ht_nodup 0 7 (by simp) (by simp) (by decide); have hne09 : ln 0 ≠ t9 := box_nodup_get_ne ht_nodup 0 8 (by simp) (by simp) (by decide)
  have hne02 : ln 0 ≠ t2 := box_nodup_get_ne ht_nodup 0 2 (by simp) (by simp) (by decide); have hne12 : ln 1 ≠ t2 := box_nodup_get_ne ht_nodup 1 2 (by simp) (by simp) (by decide)
  have hne28 : t2 ≠ t8 := box_nodup_get_ne ht_nodup 2 7 (by simp) (by simp) (by decide); have hne29 : t2 ≠ t9 := box_nodup_get_ne ht_nodup 2 8 (by simp) (by simp) (by decide)
  have hne04 : ln 0 ≠ t4 := box_nodup_get_ne ht_nodup 0 3 (by simp) (by simp) (by decide); have hne14 : ln 1 ≠ t4 := box_nodup_get_ne ht_nodup 1 3 (by simp) (by simp) (by decide)
  have hne24 : t2 ≠ t4 := box_nodup_get_ne ht_nodup 2 3 (by simp) (by simp) (by decide); have hne48 : t4 ≠ t8 := box_nodup_get_ne ht_nodup 3 7 (by simp) (by simp) (by decide); have hne49 : t4 ≠ t9 := box_nodup_get_ne ht_nodup 3 8 (by simp) (by simp) (by decide)
  have hne05 : ln 0 ≠ t5 := box_nodup_get_ne ht_nodup 0 4 (by simp) (by simp) (by decide); have hne15 : ln 1 ≠ t5 := box_nodup_get_ne ht_nodup 1 4 (by simp) (by simp) (by decide)
  have hne25 : t2 ≠ t5 := box_nodup_get_ne ht_nodup 2 4 (by simp) (by simp) (by decide); have hne45 : t4 ≠ t5 := box_nodup_get_ne ht_nodup 3 4 (by simp) (by simp) (by decide)
  have hne58 : t5 ≠ t8 := box_nodup_get_ne ht_nodup 4 7 (by simp) (by simp) (by decide); have hne59 : t5 ≠ t9 := box_nodup_get_ne ht_nodup 4 8 (by simp) (by simp) (by decide)
  have hne06 : ln 0 ≠ t6 := box_nodup_get_ne ht_nodup 0 5 (by simp) (by simp) (by decide); have hne16 : ln 1 ≠ t6 := box_nodup_get_ne ht_nodup 1 5 (by simp) (by simp) (by decide)
  have hne26 : t2 ≠ t6 := box_nodup_get_ne ht_nodup 2 5 (by simp) (by simp) (by decide); have hne46 : t4 ≠ t6 := box_nodup_get_ne ht_nodup 3 5 (by simp) (by simp) (by decide)
  have hne56 : t5 ≠ t6 := box_nodup_get_ne ht_nodup 4 5 (by simp) (by simp) (by decide); have hne68 : t6 ≠ t8 := box_nodup_get_ne ht_nodup 5 7 (by simp) (by simp) (by decide); have hne69 : t6 ≠ t9 := box_nodup_get_ne ht_nodup 5 8 (by simp) (by simp) (by decide)
  have hne07 : ln 0 ≠ t7 := box_nodup_get_ne ht_nodup 0 6 (by simp) (by simp) (by decide); have hne17 : ln 1 ≠ t7 := box_nodup_get_ne ht_nodup 1 6 (by simp) (by simp) (by decide)
  have hne27 : t2 ≠ t7 := box_nodup_get_ne ht_nodup 2 6 (by simp) (by simp) (by decide); have hne47 : t4 ≠ t7 := box_nodup_get_ne ht_nodup 3 6 (by simp) (by simp) (by decide)
  have hne57 : t5 ≠ t7 := box_nodup_get_ne ht_nodup 4 6 (by simp) (by simp) (by decide); have hne67 : t6 ≠ t7 := box_nodup_get_ne ht_nodup 5 6 (by simp) (by simp) (by decide)
  have hne78 : t7 ≠ t8 := box_nodup_get_ne ht_nodup 6 7 (by simp) (by simp) (by decide); have hne79 : t7 ≠ t9 := box_nodup_get_ne ht_nodup 6 8 (by simp) (by simp) (by decide)
  have ht2_ge := ht_ge t2 (by simp); have ht4_ge := ht_ge t4 (by simp); have ht5_ge := ht_ge t5 (by simp); have ht6_ge := ht_ge t6 (by simp); have ht7_ge := ht_ge t7 (by simp)
  have hwf0 := (Function.wf_locals_get hwf hf0).1; have hwf1 := (Function.wf_locals_get hwf hf1).1; have hwf5 := (Function.wf_locals_get hwf hft5).1; have hwf6 := (Function.wf_locals_get hwf hft6).1
  have hno0 : stdThinRawTy.hasNoSafePtrs = true := by simp [stdThinRawTy, Ty.hasNoSafePtrs, PtrType.safePointee]
  have hlay0 : stdThinRawTy.layout? T = some (.Sized (Target.ptrSize T) (Target.ptrAlign T)) := std_rawPtr_layout?_none T
  have hrl0 : func.locals.get func.ret = some stdThinRawTy := by rw [hret]; exact hf0
  have hsz_bx : env.computeSize boxPointee.layout p_t2.ptr.metadata = .ret (Target.ptrSize T) := by simp [hbx_lay]; rfl
  have hd_box : D_pt ⊢ WPi embedLangStep tid (ExceptT.run (env.checkValueDerefLang (.Ptr ptr) boxTy)) @> langH T (threadWP env TermPost) NoErrPost; ⊤{{ _u, D_pt }} := by
    rw [hbox]; exact live_checkValueDeref_ptr_sized (threadWP env TermPost) NoErrPost tid env ptPlace (.own 1) ptVal pt_ty (.Box pointee) pointee pt_sz pt_al rfl hsz_pt hlay_pt
  iintro ⟨#Hpv_mut, #Hpv_raw, Htok0, Hun0, Htok9, Hun9, Htok8, Hun8, Htok7, Hun7, Htok6, Hpt6, Htok5, Hun5, Htok4, Hun4, Htok2, Hh_box, Hpt, Htok1, Hp1, HdstU, Hcont⟩
  std_sd_un_hb hlive Htok7 Hun7 at t7 with hbb3, hft7
  iapply (box_assign_deref_handle_load_uninit_live hwide env TermPost tid (fun _ _ => iprop(False)) (callers ++ [caller_fr]) _ up _ t8 t6 (.Ref .Mutable boxPointee) boxPointee boxTy (Target.ptrSize T) (Target.ptrAlign T) pt8 pt6 p_t2.ptr (.own 1) (.Ptr ptr) Back1 D_pt)
  { exact hbb3 }; { rfl }; { rfl }; { exact hft8 }; { exact hlive.get (by live_mem) }; { exact hft6 }; { exact hlive.get (by live_mem) }; { exact hwf6 }; { exact hwf1 }; { rfl }; { rfl }; { simp [hbx_lay]; rfl }; { exact hsz_bx }; { exact hlay_box }; { exact hpt2_al }; { exact hd_box }
  inext; isplitl [Hun8]; { iexact Hun8 }; isplitl [Hpt6]; { iexact Hpt6 }; isplitl [Hh_box]; { iexact Hh_box }; isplitl [Hpt]; { iexact Hpt }; iintro Hpt8 Hpt6 Hh_box Hpt; dsimp only
  iapply (box_assign_transmute_box_to_raw_uninit hwide env TermPost tid (fun _ _ => iprop(False)) (callers ++ [caller_fr]) _ up _ t9 t8 boxTy pointee pt9 pt8 (.own 1) ptr D_pt hbox hmk)
  { exact hbb3 }; { rfl }; { rfl }; { exact hft9 }; { exact hlive.get (by live_mem) }; { exact hft8 }; { exact hlive.get (by live_mem) }; { exact hwf0 }; { exact hwf1 }; { exact hd_box }
  inext; isplitl [Hun9]; { iexact Hun9 }; isplitl [Hpt8]; { iexact Hpt8 }; isplitl [Hpt]; { iexact Hpt }; iintro Hpt9 Hpt8 Hpt; dsimp only
  iunfold D_pt at Hpt; icases Hpt with ⟨Hpt_pts, #Hpt_inb⟩
  iapply (box_assign_addrOf_deref_raw_uninit hwide env TermPost tid (fun _ _ => iprop(False)) (callers ++ [caller_fr]) _ up _ t5 t9 pointee pt_ty pt_sz pt_al pt5 pt9 ptr (.own 1) ptVal)
  { exact hbb3 }; { rfl }; { rfl }; { exact hft5 }; { exact hlive.get (by live_mem) }; { exact hft9 }; { exact hlive.get (by live_mem) }; { exact hwf5 }; { exact hwf0 }; { exact hmeta }; { exact hsz_pt }; { exact hlay_pt }
  inext; isplitl [Hun5]; { iexact Hun5 }; isplitl [Hpt9]; { iexact Hpt9 }; isplitr; { iexact Hpv_mut }; isplitl [Hpt_pts]; { iexact Hpt_pts }; isplitr; { iexact Hpt_inb }; iintro Hpt5 Hpt9 Hpt_pts _; dsimp only
  iapply (box_assign_addrOf_deref_ref_to_raw_uninit hwide env TermPost tid (fun _ _ => iprop(False)) (callers ++ [caller_fr]) _ up _ t4 t5 pointee pt_ty pt_sz pt_al pt4 pt5 ptr (.own 1) ptVal)
  { exact hbb3 }; { rfl }; { rfl }; { exact hft4 }; { exact hlive.get (by live_mem) }; { exact hft5 }; { exact hlive.get (by live_mem) }; { exact hwf0 }; { exact hwf5 }; { exact hmeta }; { exact hal_pt }; { exact hsz_pt }; { exact hlay_pt }; { exact haligned_pt }
  inext; isplitl [Hun4]; { iexact Hun4 }; isplitl [Hpt5]; { iexact Hpt5 }; isplitr; { iexact Hpv_raw }; isplitl [Hpt_pts]; { iexact Hpt_pts }; isplitr; { iexact Hpt_inb }; iintro Hpt4 Hpt5 Hpt_pts _; dsimp only
  iapply (live_wp_assign_load_local_uninit hwide env TermPost tid (fun _ _ => iprop(False)) (callers ++ [caller_fr]) _ up _ (ln 0) t4 stdThinRawTy ret_ptr pt4 (.own 1) (.Ptr ptr))
  { exact hbb3 }; { rfl }; { rfl }; { exact hf0 }; { exact hft4 }; { exact hlive.get (by live_mem) }; { exact hlive.get (by live_mem) }; { exact hwf0 }; { exact hno0 }
  inext; isplitl [Hun0]; { iexact Hun0 }; isplitl [Hpt4]; { iexact Hpt4 }; iintro Hpt0 Hpt4; dsimp only
  std_sd_hb hlive Htok6 Hpt6 at t6 with hbb3, hft6; std_sd_hb hlive Htok5 Hpt5 at t5 with hbb3, hft5; std_sd_hb hlive Htok4 Hpt4 at t4 with hbb3, hft4
  iapply cfg_region_wp_fupd; iunfold liveMutRefD at Hh_box; imod (mutRefHandle_end (fun pl w => iprop(live_place_pts T env pl (.own 1) w boxTy ∗ live_place_inbounds T pl (Target.ptrSize T))) p_t2 (.Ptr ptr) Back1) $$ Hh_box with Hh_md; imodintro
  ieval (dsimp only [Back1]) at Hh_md; iunfold liveMutRefD at Hh_md
  iapply cfg_region_wp_fupd; imod (mutRefHandle_end (fun pl w => iprop(live_place_pts T env pl (.own 1) w mdTy ∗ live_place_inbounds T pl (Target.ptrSize T))) p_t2 (.Tuple [.Ptr ptr]) Back2) $$ Hh_md with Hh_md2; imodintro
  ieval (dsimp only [Back2]) at Hh_md2; icases Hh_md2 with ⟨Hpt2, _⟩; ieval (dsimp only [p_t2]) at Hpt2; std_sd_hb hlive Htok2 Hpt2 at t2 with hbb3, hft2
  have hloc0_ret := hlive.get (by live_mem : (ln 0, ret_ptr) ∈ [(t9, pt9), (t8, pt8), (ln 0, ret_ptr), (ln 1, p1)]); rw [← hret] at hloc0_ret
  have hperm_ret := hlive.perm_ret (ret := ln 0) (ptr := ret_ptr) [(t9, pt9), (t8, pt8), (ln 1, p1)] (by live_mem)
    (by rw [std_removeLocal_cons_ne hne09.symm, std_removeLocal_cons_ne hne08.symm, std_removeLocal_cons_eq, std_removeLocal_cons_ne hne01.symm, std_removeLocal_nil])
  rw [← hret] at hperm_ret
  let Post_ir : MrValue → IProp GF := fun rv => iprop(⌜rv = .Ptr ptr⌝ ∗ live_place_pts T env ptPlace (.own 1) ptVal pt_ty ∗ live_place_inbounds T ptPlace pt_sz)
  iapply (live_wp_return_fn_live hwide env TermPost tid (fun _ _ => iprop(False)) caller_fr _ callers up _ nb ub caller_ret_ptr ret_ptr stdThinRawTy (.Ptr ptr) id0 (Target.ptrSize T) (Target.ptrAlign T) [(t9, pt9), (t8, pt8), (ln 1, p1)] Post_ir)
  { exact hbb3 }; { rfl }; { rfl }; { rfl }; { exact hrl0 }; { exact hloc0_ret }; { exact hperm_ret }; { exact hprov0 }; { exact hlay0 }; { exact hwf0 }; { exact hno0 }
  isplitl [Htok0]; { iexact Htok0 }; isplitl [Hpt0]; { iexact Hpt0 }; isplitl [HdstU]; { iexact HdstU }; isplitl [Hcont]; { iexact Hcont }
  isplitr [Hpt_pts Hpt_inb]
  · dsimp only [StackFrame.jumpToBlock, listSep]
    isplitl [Htok9 Hpt9]; · iapply (live_local_slot_res_of_pts env func t9 pt9 id9 (Target.ptrSize T) (Target.ptrAlign T) (.Ptr ptr) stdThinRawTy hft9 hlay0 hprov9); isplitl [Htok9]; { iexact Htok9 }; iexact Hpt9
    isplitl [Htok8 Hpt8]; · iapply (live_local_slot_res_of_pts env func t8 pt8 id8 (Target.ptrSize T) (Target.ptrAlign T) (.Ptr ptr) boxTy hft8 hlay_box hprov8); isplitl [Htok8]; { iexact Htok8 }; iexact Hpt8
    isplitl [Htok1 Hp1]; · iapply (live_local_slot_res_of_pts env func (ln 1) p1 id1 (Target.ptrSize T) (Target.ptrAlign T) (.Ptr ptr) boxTy hf1 hlay_box hprov1); isplitl [Htok1]; { iexact Htok1 }; iexact Hp1
    · iempintro
  · isplitr; { ipureintro; rfl }; iframe Hpt_pts Hpt_inb

private theorem box_intoRaw_b1_tail {T : Type} [Target T] (hwide : Target.WidePtrWf T)
    (hptrSize : Target.ptrSize T = Size.fromBytesConst 8)
    {hlc : HasLC} {GF : BundledGFunctors} [InvGS_gen hlc GF] [BasicMemGS T GF] [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF]
    (env : GlobalEnv (BasicMem T)) (TermPost : TerminationInfo → IProp GF) (func mdDerefFn : Function)
    (mdDerefName : FnName) (t2 t3 t4 t5 t6 t7 t8 t9 c_dm : LocalName) (b1 b2 b3 b6 : BbName) (nb : BbName) (ub : Option BbName)
    (boxTy mdTy pt_ty : Ty) (pointee boxPointee mdPointee : PointeeInfo) (b6_stmts : List Statement)
    (ptr : Pointer (BasicProvenance Unit)) (ptVal : MrValue) (pt_sz : Size) (pt_al : Align)
    (tid : ThreadId) (callers : SpecList (StackFrame (BasicMem T))) (caller_fr : StackFrame (BasicMem T))
    (up : SpecList (ThinPointer (BasicProvenance Unit)))
    (caller_ret_ptr ret_ptr p1 pt2 pt3 pt8 pt9 : ThinPointer (BasicProvenance Unit))
    (id0 id1 id2 id3 id8 id9 : AllocId) (b1_locs : SpecMap LocalName (ThinPointer (BasicProvenance Unit)))
    (dmPtr : ThinPointer (BasicProvenance Unit))
    (hbox : boxTy = stdBoxTy pointee) (hmk : pointee.layout.metaKind = .None)
    (hbx_lay : boxPointee.layout = .Sized (Target.ptrSize T) (Target.ptrAlign T))
    (hmd_lay : mdPointee.layout = .Sized (Target.ptrSize T) (Target.ptrAlign T)) (hmd_inh : mdPointee.inhabited = true)
    (hlay_box : boxTy.layout? T = some (.Sized (Target.ptrSize T) (Target.ptrAlign T)))
    (hlay_md : mdTy.layout? T = some (.Sized (Target.ptrSize T) (Target.ptrAlign T)))
    (hlay_ref_pt : (mutRefTy pointee).layout? T = some (.Sized (Target.ptrSize T) (Target.ptrAlign T)))
    (hlay_ref_bx : (mutRefTy boxPointee).layout? T = some (.Sized (Target.ptrSize T) (Target.ptrAlign T)))
    (hlay_ref_md : (mutRefTy mdPointee).layout? T = some (.Sized (Target.ptrSize T) (Target.ptrAlign T)))
    (hmeta : ptr.metadata = none) (hsz_pt : env.computeSize pointee.layout ptr.metadata = .ret pt_sz)
    (hal_pt : env.computeAlign pointee.layout ptr.metadata = .ret pt_al) (hlay_pt : pt_ty.layout? T = some (.Sized pt_sz pt_al))
    (haligned_pt : pt_al.isAligned ptr.thin_pointer.addr = true)
    (hpt2_pos : 0 < pt2.addr) (hpt2_al : (Target.ptrAlign T).isAligned pt2.addr = true) (hpt2_end : SpecInt.inBounds (pt2.addr + (Target.ptrSize T).bytes) .Unsigned (Target.ptrSize T) = true)
    (hwf : func.Wf T env.prog) (hret : func.ret = ln 0)
    (ht_ge : ∀ t ∈ [t2, t3, t4, t5, t6, t7, t8, t9], compare (ln 2) t ≠ .gt)
    (ht_nodup : [ln 0, ln 1, t2, t3, t4, t5, t6, t7, t8, t9].Nodup)
    (hf0 : func.locals.get (ln 0) = some stdThinRawTy) (hf1 : func.locals.get (ln 1) = some boxTy)
    (hft2 : func.locals.get t2 = some mdTy) (hft3 : func.locals.get t3 = some boxTy) (hft4 : func.locals.get t4 = some stdThinRawTy)
    (hft5 : func.locals.get t5 = some (mutRefTy pointee)) (hft6 : func.locals.get t6 = some (mutRefTy boxPointee))
    (hft7 : func.locals.get t7 = some (mutRefTy mdPointee)) (hft8 : func.locals.get t8 = some boxTy) (hft9 : func.locals.get t9 = some stdThinRawTy)
    (hprov0 : ret_ptr.provenance = some (id0, ())) (hprov1 : p1.provenance = some (id1, ())) (hprov2 : pt2.provenance = some (id2, ()))
    (hprov3 : pt3.provenance = some (id3, ())) (hprov8 : pt8.provenance = some (id8, ())) (hprov9 : pt9.provenance = some (id9, ()))
    (hbb1 : func.blocks.get b1 = some ⟨[.StorageDead t3, .StorageLive t4, .StorageLive t5, .StorageLive t6, .StorageLive t7,
        .Assign (.Local t7) (.AddrOf (.Local t2) (.Ref .Mutable mdPointee))],
      .Call (.Constant (.FnPointer mdDerefName) stdFnPtrTy) func.calling_convention [.InPlace (.Local t7)] (.Local t6) (some b6) (some b2), .Regular⟩)
    (hbb6 : func.blocks.get b6 = some ⟨b6_stmts, .Goto b3, .Regular⟩) (hb6 : b6_stmts = [] ∨ b6_stmts = [.Validate (.Local t6) false])
    (hbb3 : func.blocks.get b3 = some ⟨[.StorageDead t7, .Assign (.Local t8) (.Load (.Deref (.Load (.Local t6)) boxTy)),
        .Assign (.Local t9) (.UnOp (.Cast (.Transmute stdThinRawTy)) (.Load (.Local t8))),
        .Assign (.Local t5) (.AddrOf (.Deref (.Load (.Local t9)) pt_ty) (.Ref .Mutable pointee)),
        .Assign (.Local t4) (.AddrOf (.Deref (.Load (.Local t5)) pt_ty) (.Raw .None)),
        .Assign (.Local (ln 0)) (.Load (.Local t4)), .StorageDead t6, .StorageDead t5, .StorageDead t4, .StorageDead t2], .Return, .Regular⟩)
    (hDmPtr : env.fn_ptrs.get mdDerefName = some dmPtr) (hDmFrom : (env.fnFromPtr (.Ptr (dmPtr.widen none))).run = .ret (.ok mdDerefFn))
    (hDmWf : Function.Wf T mdDerefFn env.prog) (hDmLoc : mdDerefFn.localsValidSize T = true) (hDmConv : func.calling_convention = mdDerefFn.calling_convention)
    (hDmRet : mdDerefFn.locals.get mdDerefFn.ret = some (mutRefTy boxPointee)) (hDmArgs : mdDerefFn.args = [c_dm]) (hDmA0 : mdDerefFn.locals.get c_dm = some (mutRefTy mdPointee))
    (hlive : LiveLocals (ln 2) b1_locs [(t3, pt3), (t2, pt2), (t9, pt9), (t8, pt8), (ln 0, ret_ptr), (ln 1, p1)]) :
    let ptPlace : MrPlace := { ptr := ptr, aligned := true };
    let D_pt : IProp GF := iprop(live_place_pts T env ptPlace (.own 1) ptVal pt_ty ∗ live_place_inbounds T ptPlace pt_sz);
    ((∀ (rp : MrPlace) (Back : MrValue → IProp GF),
        live_fn_spec env TermPost mdDerefFn
          (fun args => iprop(⌜args = [(.Ptr rp.ptr, mutRefTy mdPointee)]⌝ ∗ liveMutRefD T env mdTy (Target.ptrSize T) rp (.Tuple [.Ptr ptr]) Back))
          (fun rv => iprop(⌜rv = .Ptr rp.ptr⌝ ∗ liveMutRefD T env boxTy (Target.ptrSize T) rp (.Ptr ptr) (fun w => liveMutRefD T env mdTy (Target.ptrSize T) rp (.Tuple [w]) Back)))) ∗
      ptr_valid T env ptr (.Ref .Mutable pointee) ∗ ptr_valid T env ptr (.Raw .None) ∗
      stackSlotTok T id0 .Stack ret_ptr.addr (Target.ptrSize T) (Target.ptrAlign T) ∗ live_place_pts_uninit T env { ptr := ret_ptr.widen none, aligned := true } (.own 1) stdThinRawTy ∗
      stackSlotTok T id9 .Stack pt9.addr (Target.ptrSize T) (Target.ptrAlign T) ∗ live_place_pts_uninit T env { ptr := pt9.widen none, aligned := true } (.own 1) stdThinRawTy ∗
      stackSlotTok T id8 .Stack pt8.addr (Target.ptrSize T) (Target.ptrAlign T) ∗ live_place_pts_uninit T env { ptr := pt8.widen none, aligned := true } (.own 1) boxTy ∗
      stackSlotTok T id3 .Stack pt3.addr (Target.ptrSize T) (Target.ptrAlign T) ∗ live_place_pts_uninit T env { ptr := pt3.widen none, aligned := true } (.own 1) boxTy ∗
      stackSlotTok T id2 .Stack pt2.addr (Target.ptrSize T) (Target.ptrAlign T) ∗ live_place_pts T env { ptr := pt2.widen none, aligned := true } (.own 1) (.Tuple [.Ptr ptr]) mdTy ∗ D_pt ∗
      stackSlotTok T id1 .Stack p1.addr (Target.ptrSize T) (Target.ptrAlign T) ∗ live_place_pts T env { ptr := p1.widen none, aligned := true } (.own 1) (.Ptr ptr) boxTy ∗
      live_place_pts_uninit T env { ptr := caller_ret_ptr.widen none, aligned := true } (.own 1) stdThinRawTy ∗
      (∀ rv caller_th', ⌜({ stack := callers ++ [caller_fr], state := .Enabled, unwind_payloads := up } : Thread (BasicMem T)).jumpToBlock nb = .ret caller_th'⌝ -∗
        iprop(⌜rv = .Ptr ptr⌝ ∗ D_pt) -∗ live_place_pts T env { ptr := caller_ret_ptr.widen none, aligned := true } (.own 1) rv stdThinRawTy -∗ threadWP env TermPost tid caller_th')) ⊢
      cfg_region_wp env TermPost tid (fun _ _ => iprop(False)) { stack := (callers ++ [caller_fr]) ++ [⟨func, b1_locs, .BackToCaller (some nb) ub caller_ret_ptr, b1, 0, ()⟩], state := .Enabled, unwind_payloads := up } := by
  intro ptPlace D_pt
  have hne03 : ln 0 ≠ t3 := box_nodup_get_ne ht_nodup 0 3 (by simp) (by simp) (by decide); have hne13 : ln 1 ≠ t3 := box_nodup_get_ne ht_nodup 1 3 (by simp) (by simp) (by decide)
  have hne23 : t2 ≠ t3 := box_nodup_get_ne ht_nodup 2 3 (by simp) (by simp) (by decide); have hne38 : t3 ≠ t8 := box_nodup_get_ne ht_nodup 3 8 (by simp) (by simp) (by decide); have hne39 : t3 ≠ t9 := box_nodup_get_ne ht_nodup 3 9 (by simp) (by simp) (by decide)
  have hne04 : ln 0 ≠ t4 := box_nodup_get_ne ht_nodup 0 4 (by simp) (by simp) (by decide); have hne14 : ln 1 ≠ t4 := box_nodup_get_ne ht_nodup 1 4 (by simp) (by simp) (by decide)
  have hne24 : t2 ≠ t4 := box_nodup_get_ne ht_nodup 2 4 (by simp) (by simp) (by decide); have hne48 : t4 ≠ t8 := box_nodup_get_ne ht_nodup 4 8 (by simp) (by simp) (by decide); have hne49 : t4 ≠ t9 := box_nodup_get_ne ht_nodup 4 9 (by simp) (by simp) (by decide)
  have hne05 : ln 0 ≠ t5 := box_nodup_get_ne ht_nodup 0 5 (by simp) (by simp) (by decide); have hne15 : ln 1 ≠ t5 := box_nodup_get_ne ht_nodup 1 5 (by simp) (by simp) (by decide)
  have hne25 : t2 ≠ t5 := box_nodup_get_ne ht_nodup 2 5 (by simp) (by simp) (by decide); have hne45 : t4 ≠ t5 := box_nodup_get_ne ht_nodup 4 5 (by simp) (by simp) (by decide)
  have hne58 : t5 ≠ t8 := box_nodup_get_ne ht_nodup 5 8 (by simp) (by simp) (by decide); have hne59 : t5 ≠ t9 := box_nodup_get_ne ht_nodup 5 9 (by simp) (by simp) (by decide)
  have hne06 : ln 0 ≠ t6 := box_nodup_get_ne ht_nodup 0 6 (by simp) (by simp) (by decide); have hne16 : ln 1 ≠ t6 := box_nodup_get_ne ht_nodup 1 6 (by simp) (by simp) (by decide)
  have hne26 : t2 ≠ t6 := box_nodup_get_ne ht_nodup 2 6 (by simp) (by simp) (by decide); have hne46 : t4 ≠ t6 := box_nodup_get_ne ht_nodup 4 6 (by simp) (by simp) (by decide)
  have hne56 : t5 ≠ t6 := box_nodup_get_ne ht_nodup 5 6 (by simp) (by simp) (by decide); have hne68 : t6 ≠ t8 := box_nodup_get_ne ht_nodup 6 8 (by simp) (by simp) (by decide); have hne69 : t6 ≠ t9 := box_nodup_get_ne ht_nodup 6 9 (by simp) (by simp) (by decide)
  have hne07 : ln 0 ≠ t7 := box_nodup_get_ne ht_nodup 0 7 (by simp) (by simp) (by decide); have hne17 : ln 1 ≠ t7 := box_nodup_get_ne ht_nodup 1 7 (by simp) (by simp) (by decide)
  have hne27 : t2 ≠ t7 := box_nodup_get_ne ht_nodup 2 7 (by simp) (by simp) (by decide); have hne47 : t4 ≠ t7 := box_nodup_get_ne ht_nodup 4 7 (by simp) (by simp) (by decide)
  have hne57 : t5 ≠ t7 := box_nodup_get_ne ht_nodup 5 7 (by simp) (by simp) (by decide); have hne67 : t6 ≠ t7 := box_nodup_get_ne ht_nodup 6 7 (by simp) (by simp) (by decide)
  have hne78 : t7 ≠ t8 := box_nodup_get_ne ht_nodup 7 8 (by simp) (by simp) (by decide); have hne79 : t7 ≠ t9 := box_nodup_get_ne ht_nodup 7 9 (by simp) (by simp) (by decide)
  have ht_nodup3 : [ln 0, ln 1, t2, t4, t5, t6, t7, t8, t9].Nodup := by
    have hsub : [ln 0, ln 1, t2, t4, t5, t6, t7, t8, t9].Sublist [ln 0, ln 1, t2, t3, t4, t5, t6, t7, t8, t9] := by
      repeat first | exact List.Sublist.refl _ | apply List.Sublist.cons_cons | apply List.Sublist.cons
    exact ht_nodup.sublist hsub
  have ht2_ge := ht_ge t2 (by simp); have ht3_ge := ht_ge t3 (by simp); have ht4_ge := ht_ge t4 (by simp); have ht5_ge := ht_ge t5 (by simp); have ht6_ge := ht_ge t6 (by simp); have ht7_ge := ht_ge t7 (by simp)
  have hwf6 := (Function.wf_locals_get hwf hft6).1; have hwf7 := (Function.wf_locals_get hwf hft7).1
  have hsz_p := ty_wf_layout_sized_validSize T env.prog stdThinRawTy _ _ (Function.wf_locals_get hwf hf0).1 (std_rawPtr_layout?_none T)
  have hlay_ref_pt' := hlay_ref_pt; have hlay_ref_bx' := hlay_ref_bx; have hlay_ref_md' := hlay_ref_md
  iintro ⟨#Hdm, #Hpv_mut, #Hpv_raw, Htok0, Hun0, Htok9, Hun9, Htok8, Hun8, Htok3, Hun3', Htok2, Hpt2, Hpt, Htok1, Hp1, HdstU, Hcont⟩
  std_sd_un_hb hlive Htok3 Hun3' at t3 with hbb1, hft3
  std_sl_hl hlive pt4 id4 hprov4 Htok4 Hun4 at t4 with hbb1, hft4, hsz_p
  std_sl_hl hlive pt5 id5 hprov5 Htok5 Hun5 at t5 with hbb1, hft5, hsz_p
  std_sl_hl hlive pt6 id6 hprov6 Htok6 Hun6 at t6 with hbb1, hft6, hsz_p
  std_sl_hl hlive pt7 id7 hprov7 Htok7 Hun7 at t7 with hbb1, hft7, hsz_p
  let p_t2 : MrPlace := { ptr := pt2.widen none, aligned := true }
  have hpl_t2 : ({ ptr := ({ addr := pt2.addr, provenance := some (id2, ()) } : ThinPointer (BasicProvenance Unit)).widen none, aligned := true } : MrPlace) = p_t2 := by
    cases pt2 with | mk a p => cases hprov2; rfl
  have hst_inb2 := stackSlotTok_to_live_place_inbounds (GF := GF) id2 .Stack pt2.addr (Target.ptrSize T) (Target.ptrAlign T)
  have hpt2_addr : ({ addr := pt2.addr, provenance := some (id2, ()) } : ThinPointer (BasicProvenance Unit)) = pt2 := by cases pt2; cases hprov2; rfl
  rw [hpt2_addr] at hst_inb2; icases hst_inb2 $$ Htok2 with ⟨Htok2, #Hinb2⟩
  have hm_sz : SpecInt.inBounds (Target.ptrSize T).bytes .Signed (Target.ptrSize T) = true := by rw [hptrSize]; decide
  have hpt2_inb_u : SpecInt.inBounds pt2.addr .Unsigned (Target.ptrSize T) = true := by
    rw [hptrSize] at hpt2_end ⊢; exact std_inBounds_u64_of_le pt2.addr (pt2.addr + 8) (Int.le_of_lt hpt2_pos) (by omega) hpt2_end
  have hpv_t2 : ⊢@{IProp GF} ptr_valid T env (pt2.widen none) (.Ref .Mutable mdPointee) := by
    simp only [ptr_valid, PtrType.metaKind, PtrType.safePointee, hmd_lay, hmd_inh, LayoutStrategy.metaKind, ThinPointer.widen]
    isplitr; { ipureintro; exact hpt2_inb_u }; isplitr; { ipureintro; trivial }
    iexists (Target.ptrSize T), (Target.ptrAlign T); ipureintro; exact ⟨rfl, rfl, hm_sz, Int.ne_of_gt hpt2_pos, hpt2_al, trivial⟩
  have hsz_md : env.computeSize mdPointee.layout (pt2.widen none).metadata = .ret (Target.ptrSize T) := by simp [hmd_lay]; rfl
  have hsz_bx : env.computeSize boxPointee.layout (pt2.widen none).metadata = .ret (Target.ptrSize T) := by simp [hbx_lay]; rfl
  iapply (live_wp_assign_addrOf_mut_local_uninit hwide env TermPost tid (fun _ _ => iprop(False)) (callers ++ [caller_fr]) _ up _ t7 t2 mdPointee mdTy (Target.ptrSize T) (Target.ptrAlign T) pt7 pt2 (.Tuple [.Ptr ptr]))
  { exact hbb1 }; { rfl }; { rfl }; { exact hft7 }; { exact hlive.get (by live_mem) }; { exact hft2 }; { exact hlive.get (by live_mem) }; { exact hwf7 }; { exact hsz_md }; { exact hlay_md }; { exact hpv_t2 }
  inext; isplitl [Hun7]; { iexact Hun7 }; isplitl [Hpt2]; { iexact Hpt2 }; isplitr; { iexact Hinb2 }; iintro Hpt7 Hh_md; dsimp only
  let Back2 : MrValue → IProp GF := fun w => iprop(live_place_pts T env p_t2 (.own 1) w mdTy ∗ live_place_inbounds T p_t2 (Target.ptrSize T))
  let Back1 : MrValue → IProp GF := fun w => liveMutRefD T env mdTy (Target.ptrSize T) p_t2 (.Tuple [w]) Back2
  have hcomp_dm1 : checkAbiCompatibility (mutRefTy boxPointee) (mutRefTy boxPointee) = .ret true := by rw [checkAbiCompatibility.eq_def]; simp [PtrType.metaKind, LayoutStrategy.metaKind, hbx_lay]; rfl
  have hcomp_dm0 : checkAbiCompatibility (mutRefTy mdPointee) (mutRefTy mdPointee) = .ret true := by rw [checkAbiCompatibility.eq_def]; simp [PtrType.metaKind, LayoutStrategy.metaKind, hmd_lay]; rfl
  let Pre_dm : SpecList (MrValue × Ty) → IProp GF := fun args => iprop(⌜args = [(.Ptr p_t2.ptr, mutRefTy mdPointee)]⌝ ∗ liveMutRefD T env mdTy (Target.ptrSize T) p_t2 (.Tuple [.Ptr ptr]) Back2)
  let Post_dm : MrValue → IProp GF := fun rv => iprop(⌜rv = .Ptr p_t2.ptr⌝ ∗ liveMutRefD T env boxTy (Target.ptrSize T) p_t2 (.Ptr ptr) Back1)
  iapply (box_call_1_ptr_pre hwide env TermPost tid (fun _ _ => iprop(False)) (callers ++ [caller_fr]) _ up _ mdDerefName stdFnPtrTy func.calling_convention t7 t6 b6 (some b2) mdDerefFn dmPtr pt7 pt6 (mutRefTy mdPointee) (mutRefTy mdPointee) (mutRefTy boxPointee) c_dm (.Ptr p_t2.ptr) Pre_dm Post_dm)
  { exact hbb1 }; { rfl }; { rfl }; { exact hft7 }; { exact hlive.get (by live_mem) }; { exact hwf7 }
  · iintro ⟨%h0, Hh⟩; ihave Hw := live_checkValueDeref_mutRefHandle (threadWP env TermPost) NoErrPost tid env p_t2 (.Tuple [.Ptr ptr]) mdTy (.Ref .Mutable mdPointee) mdPointee (Target.ptrSize T) (Target.ptrAlign T) Back2 rfl hsz_md hlay_md $$ Hh; iapply IrisITree.wpi_wand $$ Hw; iintro %r Hh'; isplitr; { ipureintro; exact h0 }; iexact Hh'
  { exact hft6 }; { exact hlive.get (by live_mem) }; { exact hDmPtr }; { exact hDmFrom }; { exact hDmWf }; { exact hDmLoc }; { exact hDmConv }; { exact hDmRet }; { exact hcomp_dm1 }; { exact hDmArgs }; { exact hDmA0 }; { exact hcomp_dm0 }
  inext; isplitl [Hun6]; { iexact Hun6 }; isplitl [Hpt7]; { iexact Hpt7 }; isplitl [Hh_md]; { isplitr; { ipureintro; rfl }; iexact Hh_md }
  isplitr; { iapply Hdm $$ %p_t2 %Back2 }; iintro %rv_dm ⟨%hrv_dm, Hh_box⟩ _ Hpt6 Hun7'; subst hrv_dm; dsimp only [StackFrame.jumpToBlock]
  iapply (box_step_opt_validate_box_local hwide env TermPost tid (fun _ _ => iprop(False)) (callers ++ [caller_fr]) func _ _ up b6 b3 b6_stmts t6 (mutRefTy boxPointee) pt6 (.Ptr p_t2.ptr) (liveMutRefD T env boxTy (Target.ptrSize T) p_t2 (.Ptr ptr) Back1) hbb6 hb6 hft6 (hlive.get (by live_mem)) hwf6 (live_checkValueDeref_mutRefHandle (threadWP env TermPost) NoErrPost tid env p_t2 (.Ptr ptr) boxTy (.Ref .Mutable boxPointee) boxPointee (Target.ptrSize T) (Target.ptrAlign T) Back1 rfl hsz_bx hlay_box))
  inext; isplitl [Hpt6]; { iexact Hpt6 }; isplitl [Hh_box]; { iexact Hh_box }; iintro Hpt6 Hh_box
  iapply (box_intoRaw_b3_tail hwide env TermPost func t2 t4 t5 t6 t7 t8 t9 b3 nb ub boxTy mdTy pt_ty pointee boxPointee mdPointee ptr ptVal pt_sz pt_al tid callers caller_fr up caller_ret_ptr ret_ptr p1 pt2 pt4 pt5 pt6 pt7 pt8 pt9 id0 id1 id2 id4 id5 id6 id7 id8 id9 _ hbox hmk hbx_lay hlay_box hlay_md hlay_ref_pt' hlay_ref_bx' hlay_ref_md' hmeta hsz_pt hal_pt hlay_pt haligned_pt hpt2_al hwf hret (by intro t ht; exact ht_ge t (by simp at ht; rcases ht with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp)) ht_nodup3 hf0 hf1 hft2 hft4 hft5 hft6 hft7 hft8 hft9 hprov0 hprov1 hprov2 hprov4 hprov5 hprov6 hprov7 hprov8 hprov9 hbb3 hlive)
  iframe Hpv_mut Hpv_raw Htok0 Hun0 Htok9 Hun9 Htok8 Hun8 Htok7 Hun7' Htok6 Hpt6 Htok5 Hun5 Htok4 Hun4 Htok2 Hh_box Hpt Htok1 Hp1 HdstU Hcont

/-- `Box::into_raw` (`arc mono #15`, `.Validate`-aware on `t3 := Load a0`). -/
theorem std_live_fn_spec_boxIntoRaw {T : Type} [Target T] (hwide : Target.WidePtrWf T)
    (hptrSize : Target.ptrSize T = Size.fromBytesConst 8)
    {hlc : HasLC} {GF : BundledGFunctors} [InvGS_gen hlc GF] [BasicMemGS T GF] [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF]
    (env : GlobalEnv (BasicMem T)) (TermPost : TerminationInfo → IProp GF) (func mdNewFn mdDerefFn : Function)
    (mdNewName mdDerefName : FnName) (t2 t3 t4 t5 t6 t7 t8 t9 c_new c_dm : LocalName) (b0 b1 b2 b3 b4 b5 b6 : BbName)
    (boxTy mdTy pt_ty : Ty) (mdHead : TupleHeadLayout) (pointee boxPointee mdPointee : PointeeInfo)
    (retagArg : Bool) (b5_stmts b6_stmts : List Statement) (ptr : Pointer (BasicProvenance Unit)) (ptVal : MrValue) (pt_sz : Size) (pt_al : Align)
    (hbox : boxTy = stdBoxTy pointee) (hmd : mdTy = .Tuple [(Size.ZERO, boxTy)] mdHead none) (hmk : pointee.layout.metaKind = .None)
    (hbx_lay : boxPointee.layout = .Sized (Target.ptrSize T) (Target.ptrAlign T))
    (hmd_lay : mdPointee.layout = .Sized (Target.ptrSize T) (Target.ptrAlign T)) (hmd_inh : mdPointee.inhabited = true)
    (hmeta : ptr.metadata = none) (hsz_pt : env.computeSize pointee.layout ptr.metadata = .ret pt_sz)
    (hal_pt : env.computeAlign pointee.layout ptr.metadata = .ret pt_al) (hlay_pt : pt_ty.layout? T = some (.Sized pt_sz pt_al))
    (haligned_pt : pt_al.isAligned ptr.thin_pointer.addr = true) (hlay_md : mdTy.layout? T = some (.Sized (Target.ptrSize T) (Target.ptrAlign T)))
    (hwf : func.Wf T env.prog) (hargs : func.args = [ln 1]) (hret : func.ret = ln 0) (hstart : func.start = b0)
    (ht_ge : ∀ t ∈ [t2, t3, t4, t5, t6, t7, t8, t9], compare (ln 2) t ≠ .gt)
    (ht_nodup : [ln 0, ln 1, t2, t3, t4, t5, t6, t7, t8, t9].Nodup)
    (hf0 : func.locals.get (ln 0) = some stdThinRawTy) (hf1 : func.locals.get (ln 1) = some boxTy)
    (hft2 : func.locals.get t2 = some mdTy) (hft3 : func.locals.get t3 = some boxTy)
    (hft4 : func.locals.get t4 = some stdThinRawTy) (hft5 : func.locals.get t5 = some (mutRefTy pointee))
    (hft6 : func.locals.get t6 = some (mutRefTy boxPointee)) (hft7 : func.locals.get t7 = some (mutRefTy mdPointee))
    (hft8 : func.locals.get t8 = some boxTy) (hft9 : func.locals.get t9 = some stdThinRawTy)
    (hbb0 : func.blocks.get b0 = some ⟨
      [.Validate (.Local (ln 1)) true, .StorageLive t8, .StorageLive t9, .StorageLive t2, .StorageLive t3, .Assign (.Local t3) (.Load (.Local (ln 1)))] ++
        (if retagArg then [.Validate (.Local t3) false] else []),
      .Call (.Constant (.FnPointer mdNewName) stdFnPtrTy) func.calling_convention [.InPlace (.Local t3)] (.Local t2) (some b5) (some b4), .Regular⟩)
    (hbb5 : func.blocks.get b5 = some ⟨b5_stmts, .Goto b1, .Regular⟩) (hb5 : b5_stmts = [] ∨ b5_stmts = [.Validate (.Local t2) false])
    (hbb1 : func.blocks.get b1 = some ⟨[.StorageDead t3, .StorageLive t4, .StorageLive t5, .StorageLive t6, .StorageLive t7, .Assign (.Local t7) (.AddrOf (.Local t2) (.Ref .Mutable mdPointee))],
      .Call (.Constant (.FnPointer mdDerefName) stdFnPtrTy) func.calling_convention [.InPlace (.Local t7)] (.Local t6) (some b6) (some b2), .Regular⟩)
    (hbb6 : func.blocks.get b6 = some ⟨b6_stmts, .Goto b3, .Regular⟩) (hb6 : b6_stmts = [] ∨ b6_stmts = [.Validate (.Local t6) false])
    (hbb3 : func.blocks.get b3 = some ⟨[.StorageDead t7, .Assign (.Local t8) (.Load (.Deref (.Load (.Local t6)) boxTy)),
        .Assign (.Local t9) (.UnOp (.Cast (.Transmute stdThinRawTy)) (.Load (.Local t8))),
        .Assign (.Local t5) (.AddrOf (.Deref (.Load (.Local t9)) pt_ty) (.Ref .Mutable pointee)),
        .Assign (.Local t4) (.AddrOf (.Deref (.Load (.Local t5)) pt_ty) (.Raw .None)),
        .Assign (.Local (ln 0)) (.Load (.Local t4)), .StorageDead t6, .StorageDead t5, .StorageDead t4, .StorageDead t2], .Return, .Regular⟩)
    (mnPtr dmPtr : ThinPointer (BasicProvenance Unit))
    (hMnPtr : env.fn_ptrs.get mdNewName = some mnPtr) (hMnFrom : (env.fnFromPtr (.Ptr (mnPtr.widen none))).run = .ret (.ok mdNewFn))
    (hMnWf : Function.Wf T mdNewFn env.prog) (hMnLoc : mdNewFn.localsValidSize T = true) (hMnConv : func.calling_convention = mdNewFn.calling_convention)
    (hMnRet : mdNewFn.locals.get mdNewFn.ret = some mdTy) (hMnArgs : mdNewFn.args = [c_new]) (hMnA0 : mdNewFn.locals.get c_new = some boxTy)
    (hDmPtr : env.fn_ptrs.get mdDerefName = some dmPtr) (hDmFrom : (env.fnFromPtr (.Ptr (dmPtr.widen none))).run = .ret (.ok mdDerefFn))
    (hDmWf : Function.Wf T mdDerefFn env.prog) (hDmLoc : mdDerefFn.localsValidSize T = true) (hDmConv : func.calling_convention = mdDerefFn.calling_convention)
    (hDmRet : mdDerefFn.locals.get mdDerefFn.ret = some (mutRefTy boxPointee)) (hDmArgs : mdDerefFn.args = [c_dm]) (hDmA0 : mdDerefFn.locals.get c_dm = some (mutRefTy mdPointee)) :
    let ptPlace : MrPlace := { ptr := ptr, aligned := true };
    live_fn_spec env TermPost mdNewFn
        (fun args => iprop(⌜args = [(.Ptr ptr, boxTy)]⌝ ∗ live_place_pts T env ptPlace (.own 1) ptVal pt_ty ∗ live_place_inbounds T ptPlace pt_sz))
        (fun rv => iprop(⌜rv = .Tuple [.Ptr ptr]⌝ ∗ live_place_pts T env ptPlace (.own 1) ptVal pt_ty ∗ live_place_inbounds T ptPlace pt_sz)) ∗
      (∀ (rp : MrPlace) (Back : MrValue → IProp GF),
        live_fn_spec env TermPost mdDerefFn
          (fun args => iprop(⌜args = [(.Ptr rp.ptr, mutRefTy mdPointee)]⌝ ∗ liveMutRefD T env mdTy (Target.ptrSize T) rp (.Tuple [.Ptr ptr]) Back))
          (fun rv => iprop(⌜rv = .Ptr rp.ptr⌝ ∗ liveMutRefD T env boxTy (Target.ptrSize T) rp (.Ptr ptr) (fun w => liveMutRefD T env mdTy (Target.ptrSize T) rp (.Tuple [w]) Back)))) ⊢
      live_fn_spec env TermPost func
        (fun args => iprop(⌜args = [(.Ptr ptr, boxTy)]⌝ ∗ live_place_pts T env ptPlace (.own 1) ptVal pt_ty ∗ live_place_inbounds T ptPlace pt_sz))
        (fun ret_val => iprop(⌜ret_val = .Ptr ptr⌝ ∗ live_place_pts T env ptPlace (.own 1) ptVal pt_ty ∗ live_place_inbounds T ptPlace pt_sz)) := by
  intro ptPlace
  have ht2_ge := ht_ge t2 (by simp); have ht3_ge := ht_ge t3 (by simp)
  have ht8_ge := ht_ge t8 (by simp); have ht9_ge := ht_ge t9 (by simp)
  have hne01 : ln 0 ≠ ln 1 := by decide
  have hne08 : ln 0 ≠ t8 := box_nodup_get_ne ht_nodup 0 8 (by simp) (by simp) (by decide); have hne18 : ln 1 ≠ t8 := box_nodup_get_ne ht_nodup 1 8 (by simp) (by simp) (by decide)
  have hne09 : ln 0 ≠ t9 := box_nodup_get_ne ht_nodup 0 9 (by simp) (by simp) (by decide); have hne19 : ln 1 ≠ t9 := box_nodup_get_ne ht_nodup 1 9 (by simp) (by simp) (by decide); have hne89 : t8 ≠ t9 := box_nodup_get_ne ht_nodup 8 9 (by simp) (by simp) (by decide)
  have hne02 : ln 0 ≠ t2 := box_nodup_get_ne ht_nodup 0 2 (by simp) (by simp) (by decide); have hne12 : ln 1 ≠ t2 := box_nodup_get_ne ht_nodup 1 2 (by simp) (by simp) (by decide); have hne82 : t8 ≠ t2 := box_nodup_get_ne ht_nodup 8 2 (by simp) (by simp) (by decide); have hne92 : t9 ≠ t2 := box_nodup_get_ne ht_nodup 9 2 (by simp) (by simp) (by decide)
  have hne03 : ln 0 ≠ t3 := box_nodup_get_ne ht_nodup 0 3 (by simp) (by simp) (by decide); have hne13 : ln 1 ≠ t3 := box_nodup_get_ne ht_nodup 1 3 (by simp) (by simp) (by decide); have hne83 : t8 ≠ t3 := box_nodup_get_ne ht_nodup 8 3 (by simp) (by simp) (by decide); have hne93 : t9 ≠ t3 := box_nodup_get_ne ht_nodup 9 3 (by simp) (by simp) (by decide); have hne23 : t2 ≠ t3 := box_nodup_get_ne ht_nodup 2 3 (by simp) (by simp) (by decide)
  have hwf0 := (Function.wf_locals_get hwf hf0).1; have hwf1 := (Function.wf_locals_get hwf hf1).1; have hwf2 := (Function.wf_locals_get hwf hft2).1
  have hlay0 : stdThinRawTy.layout? T = some (.Sized (Target.ptrSize T) (Target.ptrAlign T)) := std_rawPtr_layout?_none T
  have hlay_box : boxTy.layout? T = some (.Sized (Target.ptrSize T) (Target.ptrAlign T)) := by rw [hbox]; exact box_ptr_layout?_none (.Box pointee) hmk
  have hlay_ref_pt : (mutRefTy pointee).layout? T = some (.Sized (Target.ptrSize T) (Target.ptrAlign T)) := by unfold mutRefTy; exact box_ptr_layout?_none (.Ref .Mutable pointee) hmk
  have hlay_ref_bx : (mutRefTy boxPointee).layout? T = some (.Sized (Target.ptrSize T) (Target.ptrAlign T)) := by unfold mutRefTy Ty.layout?; simp [PtrType.metaKind, LayoutStrategy.metaKind, hbx_lay]; rw [show ((PointerMetaKind.None == PointerMetaKind.None) : Bool) = true from rfl]; simp
  have hlay_ref_md : (mutRefTy mdPointee).layout? T = some (.Sized (Target.ptrSize T) (Target.ptrAlign T)) := by unfold mutRefTy Ty.layout?; simp [PtrType.metaKind, LayoutStrategy.metaKind, hmd_lay]; rw [show ((PointerMetaKind.None == PointerMetaKind.None) : Bool) = true from rfl]; simp
  have hsz_p := ty_wf_layout_sized_validSize T env.prog stdThinRawTy _ _ hwf0 hlay0
  let D_pt : IProp GF := iprop(live_place_pts T env ptPlace (.own 1) ptVal pt_ty ∗ live_place_inbounds T ptPlace pt_sz)
  have hd_box : ∀ tid, D_pt ⊢ WPi embedLangStep tid (ExceptT.run (env.checkValueDerefLang (.Ptr ptr) boxTy)) @> langH T (threadWP env TermPost) NoErrPost; ⊤{{ _u, D_pt }} := by
    intro tid; rw [hbox]; exact live_checkValueDeref_ptr_sized (threadWP env TermPost) NoErrPost tid env ptPlace (.own 1) ptVal pt_ty (.Box pointee) pointee pt_sz pt_al rfl hsz_pt hlay_pt
  have hd_md : ∀ tid, D_pt ⊢ WPi embedLangStep tid (ExceptT.run (env.checkValueDerefLang (.Tuple [.Ptr ptr]) mdTy)) @> langH T (threadWP env TermPost) NoErrPost; ⊤{{ _u, D_pt }} := by
    intro tid; rw [hmd]; simp [GlobalEnv.checkValueDerefLang, GlobalEnv.checkTupleFieldsDerefLang]; exact hd_box tid
  apply std_live_fn_spec_ctx_intro
  refine std_enter_fn_1 env TermPost func (ln 2) (ln 1) stdThinRawTy boxTy (Target.ptrSize T) (Target.ptrSize T) (Target.ptrAlign T) (Target.ptrAlign T) _ _ hargs (by rw [hret]; exact hf0) hf1
    (by rw [hret]; decide) (by decide) (by rw [hret]; exact hne01) hlay0 hlay_box ?_
  intro tid callers caller_fr nb ub caller_ret_ptr up fr_locals ret_ptr p1 id0 id1 v1 ty1 fr hlive hprov0 hprov1 _ _ _ _
  iintro ⟨⟨⟨#Hmn, #Hdm⟩, %harg_eq, Hpt⟩, Htok0, Hun0, Htok1, Hp1, HdstU, Hcont⟩
  injection harg_eq with hv1 _; injection hv1 with hv1_eq hty1_eq; subst v1; subst ty1; dsimp only [fr]; rw [hstart]; rw [hret] at hlive
  icases live_place_pts_extract_val_valid env { ptr := p1.widen none, aligned := true } (.own 1) (.Ptr ptr) boxTy $$ Hp1 with ⟨Hp1, #Hv_box⟩
  ihave #Hpv_box := (show val_valid T env (.Ptr ptr) boxTy ⊢@{IProp GF} ptr_valid T env ptr (.Box pointee) from by rw [hbox]; simp [stdBoxTy, val_valid]) $$ Hv_box
  ihave #Hpv_mut := (show ptr_valid T env ptr (.Box pointee) ⊢@{IProp GF} ptr_valid T env ptr (.Ref .Mutable pointee) from by simp [ptr_valid, PtrType.metaKind, PtrType.safePointee]) $$ Hpv_box
  ihave #Hpv_raw := (show ptr_valid T env ptr (.Box pointee) ⊢@{IProp GF} ptr_valid T env ptr (.Raw .None) from by unfold ptr_valid; simp [PtrType.metaKind, hmk, PtrType.safePointee]; iintro ⟨%h1, %h2, _⟩; ipureintro; exact ⟨h1, h2, trivial⟩) $$ Hpv_box
  have hbb0_l : func.blocks.get b0 = some ⟨([.Validate (.Local (ln 1)) true, .StorageLive t8, .StorageLive t9, .StorageLive t2, .StorageLive t3, .Assign (.Local t3) (.Load (.Local (ln 1)))] ++ (if retagArg then [.Validate (.Local t3) false] else [])) ++ [], .Call (.Constant (.FnPointer mdNewName) stdFnPtrTy) func.calling_convention [.InPlace (.Local t3)] (.Local t2) (some b5) (some b4), .Regular⟩ := by simpa [List.append_nil] using hbb0
  iapply (live_wp_validate_local_ptr hwide env TermPost tid (fun _ _ => iprop(False)) (callers ++ [caller_fr]) _ up _ (ln 1) true boxTy p1 (.Ptr ptr) D_pt)
  { exact hbb0_l }; { rfl }; { rfl }; { exact hf1 }; { exact hlive.get (by live_mem) }; { exact hwf1 }; { exact hd_box tid }
  inext; isplitl [Hp1]; { iexact Hp1 }; isplitl [Hpt]; { iexact Hpt }; iintro Hp1 Hpt
  std_sl_hl hlive pt8 id8 hprov8 Htok8 Hun8 at t8 with hbb0_l, hft8, hsz_p
  std_sl_hl hlive pt9 id9 hprov9 Htok9 Hun9 at t9 with hbb0_l, hft9, hsz_p
  iapply (live_wp_storageLive_fresh (loc := t2)); { exact hbb0_l }; { rfl }; { rfl }; { exact hft2 }; { exact hlay_md }
  { exact hlive.get_none (by repeat first | exact std_hasLocal_nil _ | apply std_hasLocal_cons_ne (by first | exact hne92 | exact hne82 | exact hne02 | exact hne12)) }; { exact hsz_p }
  inext; iintro %id2 %addr2 %⟨hpt2_pos, hpt2_al, hpt2_end⟩ Htok2 Hun2; let pt2 : ThinPointer (BasicProvenance Unit) := { addr := addr2, provenance := some (id2, ()) }
  have hprov2 : pt2.provenance = some (id2, ()) := rfl
  have hlive := (hlive.insert_fresh (loc := t2) pt2 ht2_ge (by repeat first | exact std_hasLocal_nil _ | apply std_hasLocal_cons_ne (by first | exact hne92 | exact hne82 | exact hne02 | exact hne12))).2; dsimp only
  std_sl_hl hlive pt3 id3 hprov3 Htok3 Hun3 at t3 with hbb0_l, hft3, hsz_p
  iapply (live_wp_assign_load_local_ptr_uninit hwide env TermPost tid (fun _ _ => iprop(False)) (callers ++ [caller_fr]) _ up _ t3 (ln 1) boxTy pt3 p1 (.own 1) (.Ptr ptr) D_pt)
  { exact hbb0_l }; { cases retagArg <;> rfl }; { cases retagArg <;> rfl }; { exact hft3 }; { exact hlive.get (by live_mem) }; { exact hf1 }; { exact hlive.get (by live_mem) }; { exact hwf1 }; { exact hd_box tid }
  inext; isplitl [Hun3]; { iexact Hun3 }; isplitl [Hp1]; { iexact Hp1 }; isplitl [Hpt]; { iexact Hpt }; iintro Hpt3 Hp1 Hpt; dsimp only
  let pre0 : SpecList Statement := [.Validate (.Local (ln 1)) true, .StorageLive t8, .StorageLive t9, .StorageLive t2, .StorageLive t3, .Assign (.Local t3) (.Load (.Local (ln 1)))]
  iapply (box_opt_validate_local_ptr hwide env TermPost tid (fun _ _ => iprop(False)) (callers ++ [caller_fr]) _ up retagArg pre0 [] _ .Regular t3 boxTy pt3 (.Ptr ptr) D_pt)
  { simpa [pre0] using hbb0 }; { rfl }; { exact hft3 }; { exact hlive.get (by live_mem) }; { exact hwf1 }; { exact hd_box tid }
  isplitl [Hpt3]; { iexact Hpt3 }; isplitl [Hpt]; { iexact Hpt }; iintro Hpt3 Hpt; dsimp only [pre0]
  have hcomp_mn0 : checkAbiCompatibility boxTy boxTy = .ret true := by rw [hbox, stdBoxTy, checkAbiCompatibility.eq_def]; simp [PtrType.metaKind, hmk]; rfl
  have hcomp_mn1 : checkAbiCompatibility mdTy mdTy = .ret true := by
    rw [hmd]; cases hhd : mdHead.headSizeAndAlign with | mk szh alh =>
    have hs : (szh == szh) = true := by rcases szh with ⟨n⟩; exact beq_self_eq_true n
    have ha : (alh == alh) = true := by rcases alh with ⟨n⟩; exact beq_self_eq_true n
    rw [checkAbiCompatibility.eq_def]; simp only [hhd, Option.isNone_none, assertM, List.length_cons, List.length_nil, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte, Bind.bind, Pure.pure]; rw [checkFieldsAbi.eq_def]; simp only [Bool.false_eq_true, ↓reduceIte, Bind.bind, Specr.ITree.bind, hcomp_mn0, Bool.not_true]; rw [checkFieldsAbi.eq_def]; simp only [Pure.pure, hs, ha]; rfl
  let Pre_mn : SpecList (MrValue × Ty) → IProp GF := fun args => iprop(⌜args = [(.Ptr ptr, boxTy)]⌝ ∗ D_pt)
  let Post_mn : MrValue → IProp GF := fun rv => iprop(⌜rv = .Tuple [.Ptr ptr]⌝ ∗ D_pt)
  iapply (box_call_1_ptr_pre hwide env TermPost tid (fun _ _ => iprop(False)) (callers ++ [caller_fr]) _ up _ mdNewName stdFnPtrTy func.calling_convention t3 t2 b5 (some b4) mdNewFn mnPtr pt3 pt2 boxTy boxTy mdTy c_new (.Ptr ptr) Pre_mn Post_mn)
  { exact hbb0 }; { cases retagArg <;> simp [SpecList.len] }; { rfl }; { exact hft3 }; { exact hlive.get (by live_mem) }; { exact hwf1 }
  · iintro ⟨%h0, Hpt⟩; ihave Hw := hd_box tid $$ Hpt; iapply IrisITree.wpi_wand $$ Hw; iintro %r Hpt'; isplitr; { ipureintro; exact h0 }; iexact Hpt'
  { exact hft2 }; { exact hlive.get (by live_mem) }; { exact hMnPtr }; { exact hMnFrom }; { exact hMnWf }; { exact hMnLoc }; { exact hMnConv }; { exact hMnRet }; { exact hcomp_mn1 }; { exact hMnArgs }; { exact hMnA0 }; { exact hcomp_mn0 }
  inext; isplitl [Hun2]; { iexact Hun2 }; isplitl [Hpt3]; { iexact Hpt3 }; isplitl [Hpt]; { isplitr; { ipureintro; rfl }; iexact Hpt }
  isplitr; { iexact Hmn }; iintro %rv_mn ⟨%hrv_mn, Hpt⟩ _ Hpt2 Hun3'; subst hrv_mn; dsimp only [StackFrame.jumpToBlock]
  iapply (box_step_opt_validate_box_local hwide env TermPost tid (fun _ _ => iprop(False)) (callers ++ [caller_fr]) func _ _ up b5 b1 b5_stmts t2 mdTy pt2 (.Tuple [.Ptr ptr]) D_pt hbb5 hb5 hft2 (hlive.get (by live_mem)) hwf2 (hd_md tid))
  inext; isplitl [Hpt2]; { iexact Hpt2 }; isplitl [Hpt]; { iexact Hpt }; iintro Hpt2 Hpt
  iapply (box_intoRaw_b1_tail hwide hptrSize env TermPost func mdDerefFn mdDerefName t2 t3 t4 t5 t6 t7 t8 t9 c_dm b1 b2 b3 b6 nb ub boxTy mdTy pt_ty pointee boxPointee mdPointee b6_stmts ptr ptVal pt_sz pt_al tid callers caller_fr up caller_ret_ptr ret_ptr p1 pt2 pt3 pt8 pt9 id0 id1 id2 id3 id8 id9 _ dmPtr hbox hmk hbx_lay hmd_lay hmd_inh hlay_box hlay_md hlay_ref_pt hlay_ref_bx hlay_ref_md hmeta hsz_pt hal_pt hlay_pt haligned_pt hpt2_pos hpt2_al hpt2_end hwf hret ht_ge ht_nodup hf0 hf1 hft2 hft3 hft4 hft5 hft6 hft7 hft8 hft9 hprov0 hprov1 hprov2 hprov3 hprov8 hprov9 hbb1 hbb6 hb6 hbb3 hDmPtr hDmFrom hDmWf hDmLoc hDmConv hDmRet hDmArgs hDmA0 hlive)
  iframe Hdm Hpv_mut Hpv_raw Htok0 Hun0 Htok9 Hun9 Htok8 Hun8 Htok3 Hun3' Htok2 Hpt2 Hpt Htok1 Hp1 HdstU Hcont

theorem box_step_opt_validate_noSafe_goto {T : Type} [Target T] {hlc : HasLC} {GF : BundledGFunctors}
    [InvGS_gen hlc GF] [BasicMemGS T GF] [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF]
    (hwide : Target.WidePtrWf T) (env : GlobalEnv (BasicMem T)) (TermPost : TerminationInfo → IProp GF)
    (tid : ThreadId) (exits : BbName → Thread (BasicMem T) → IProp GF)
    (callers : SpecList (StackFrame (BasicMem T))) (func : Function)
    (locals : SpecMap LocalName (ThinPointer (BasicProvenance Unit))) (pop : StackPopAction (Memory.Provenance (BasicMem T)))
    (up : SpecList (ThinPointer (BasicProvenance Unit)))
    (bb next_bb : BbName) (stmts : List Statement) (loc : LocalName)
    (ty : Ty) (ptr : ThinPointer (BasicProvenance Unit)) (v : MrValue)
    (hblk : func.blocks.get bb = some ⟨stmts, .Goto next_bb, .Regular⟩)
    (hstmts : stmts = [] ∨ stmts = [.Validate (.Local loc) false])
    (hfty : func.locals.get loc = some ty) (hloc : locals.get loc = some ptr) (hwf : ty.Wf T env.prog)
    (hno : ty.hasNoSafePtrs = true) :
    ▷ (live_place_pts T env { ptr := ptr.widen none, aligned := true } (.own 1) v ty ∗
        (live_place_pts T env { ptr := ptr.widen none, aligned := true } (.own 1) v ty -∗
          cfg_region_wp env TermPost tid exits { stack := callers ++ [⟨func, locals, pop, next_bb, 0, ()⟩], state := .Enabled, unwind_payloads := up })) ⊢
      cfg_region_wp env TermPost tid exits { stack := callers ++ [⟨func, locals, pop, bb, 0, ()⟩], state := .Enabled, unwind_payloads := up } := by
  iintro ⟨Hp, Hk⟩; let fr0 : StackFrame (BasicMem T) := ⟨func, locals, pop, bb, 0, ()⟩
  rcases hstmts with rfl | rfl
  · iapply (live_wp_goto env TermPost tid exits callers fr0 up ⟨[], .Goto next_bb, .Regular⟩ next_bb hblk (by simp [fr0, SpecList.len]) rfl)
    inext; dsimp only [fr0, StackFrame.jumpToBlock]; iapply Hk $$ Hp
  · iapply (live_wp_validate_local_noSafePtrs hwide env TermPost tid exits callers fr0 up ⟨[.Validate (.Local loc) false], .Goto next_bb, .Regular⟩ loc false ty ptr v
      hblk (by simp [fr0, SpecList.len]) rfl hfty hloc hwf hno)
    inext; isplitl [Hp]; { iexact Hp }; iintro Hp'
    iapply (live_wp_goto env TermPost tid exits callers { fr0 with next_stmt := fr0.next_stmt + 1 } up ⟨[.Validate (.Local loc) false], .Goto next_bb, .Regular⟩ next_bb
      hblk (by simp [fr0, SpecList.len]) rfl)
    inext; dsimp only [fr0, StackFrame.jumpToBlock] at *; iapply Hk $$ Hp'

private theorem box_assign_transmute_raw_to_box_uninit {T : Type} [Target T] {hlc : HasLC} {GF : BundledGFunctors}
    [InvGS_gen hlc GF] [BasicMemGS T GF] [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF] (hwide : Target.WidePtrWf T)
    (env : GlobalEnv (BasicMem T)) (TermPost : TerminationInfo → IProp GF) (tid : ThreadId) (exits : BbName → Thread (BasicMem T) → IProp GF)
    (callers : SpecList (StackFrame (BasicMem T))) (fr : StackFrame (BasicMem T)) (up : SpecList (ThinPointer (BasicProvenance Unit)))
    (blk : BasicBlock) (dst src : LocalName) (boxTy : Ty) (pointee : PointeeInfo)
    (dst_ptr src_ptr thin_ptr : ThinPointer (BasicProvenance Unit)) (dq_src : DFrac)
    (sz : Size) (al : Align) (D : IProp GF)
    (hbox : boxTy = stdBoxTy pointee) (hmk : pointee.layout.metaKind = .None)
    (hlay_pt : pointee.layout = .Sized sz al) (hinh : pointee.inhabited = true)
    (hsz_inb : SpecInt.inBounds sz.bytes .Signed (Target.ptrSize T) = true)
    (haddr : SpecInt.inBounds thin_ptr.addr .Unsigned (Target.ptrSize T) = true)
    (hnz : thin_ptr.addr ≠ 0) (hal : al.isAligned thin_ptr.addr = true)
    (hblk : fr.func.blocks.get fr.next_block = some blk) (hne : (fr.next_stmt == blk.statements.len) = false)
    (hstmt : blk.statements.indexAtM fr.next_stmt = .ret (.Assign (.Local dst) (.UnOp (.Cast (.Transmute boxTy)) (.Load (.Local src)))))
    (hfdst : fr.func.locals.get dst = some boxTy) (hdst : fr.locals.get dst = some dst_ptr)
    (hfsrc : fr.func.locals.get src = some stdThinRawTy) (hsrc : fr.locals.get src = some src_ptr)
    (hwf_dst : boxTy.Wf T env.prog) (hwf_src : stdThinRawTy.Wf T env.prog)
    (hd_box : D ⊢ WPi embedLangStep tid (ExceptT.run (env.checkValueDerefLang (.Ptr (thin_ptr.widen none)) boxTy)) @> langH T (threadWP env TermPost) NoErrPost; ⊤{{ _u, D }}) :
    ▷ (live_place_pts_uninit T env { ptr := dst_ptr.widen none, aligned := true } (.own 1) boxTy ∗
        live_place_pts T env { ptr := src_ptr.widen none, aligned := true } dq_src (.Ptr (thin_ptr.widen none)) stdThinRawTy ∗ D ∗
        (live_place_pts T env { ptr := dst_ptr.widen none, aligned := true } (.own 1) (.Ptr (thin_ptr.widen none)) boxTy -∗
          live_place_pts T env { ptr := src_ptr.widen none, aligned := true } dq_src (.Ptr (thin_ptr.widen none)) stdThinRawTy -∗ D -∗
          cfg_region_wp env TermPost tid exits { stack := callers ++ [{ fr with next_stmt := fr.next_stmt + 1 }], state := .Enabled, unwind_payloads := up })) ⊢
      cfg_region_wp env TermPost tid exits { stack := callers ++ [fr], state := .Enabled, unwind_payloads := up } := by
  subst hbox; have hno_src : stdThinRawTy.hasNoSafePtrs = true := by simp [stdThinRawTy, Ty.hasNoSafePtrs, PtrType.safePointee]
  refine live_wp_assign_place_uninit env TermPost tid exits callers fr up blk (.Local dst) (.UnOp (.Cast (.Transmute (stdBoxTy pointee))) (.Load (.Local src))) _ hblk hne hstmt ?_
  iintro ⟨Hdst, Hsrc, HD, Hk⟩; ihave Hpl := iwp_evalPlace_local (threadWP env TermPost) NoErrPost tid { stack := callers ++ [fr], state := .Enabled, unwind_payloads := up } env dst fr (stdBoxTy pointee) dst_ptr (Thread.curFrame_append_singleton callers fr .Enabled up) hfdst hdst $$ []; · iempintro
  iapply IrisITree.wpi_wand $$ Hpl; iintro %res %hres; subst hres; dsimp only
  iapply (iwp_evalValue_unOp_cast_transmute (threadWP env TermPost) NoErrPost tid { stack := callers ++ [fr], state := .Enabled, unwind_payloads := up } env (stdBoxTy pointee) (.Load (.Local src)) _ iprop(live_place_pts_uninit T env { ptr := dst_ptr.widen none, aligned := true } (.own 1) (stdBoxTy pointee) ∗ live_place_pts T env { ptr := src_ptr.widen none, aligned := true } dq_src (.Ptr (thin_ptr.widen none)) stdThinRawTy ∗ D ∗ (live_place_pts T env { ptr := dst_ptr.widen none, aligned := true } (.own 1) (.Ptr (thin_ptr.widen none)) (stdBoxTy pointee) -∗ live_place_pts T env { ptr := src_ptr.widen none, aligned := true } dq_src (.Ptr (thin_ptr.widen none)) stdThinRawTy -∗ D -∗ cfg_region_wp env TermPost tid exits { stack := callers ++ [{ fr with next_stmt := fr.next_stmt + 1 }], state := .Enabled, unwind_payloads := up })))
  · iintro ⟨Hdst, Hsrc, HD, Hk⟩; ihave Hld := iwp_evalValue_load_local_noSafePtrs_live (threadWP env TermPost) NoErrPost tid { stack := callers ++ [fr], state := .Enabled, unwind_payloads := up } env fr src stdThinRawTy src_ptr dq_src (.Ptr (thin_ptr.widen none)) (Thread.curFrame_append_singleton callers fr .Enabled up) hfsrc hsrc hwf_src hno_src $$ Hsrc
    iapply IrisITree.wpi_wand $$ Hld; iintro %res2 ⟨%hres2, Hsrc'⟩; subst hres2; dsimp only
    obtain ⟨bs_u8, _, henc_raw, _⟩ := encodePtr_eq_ret T thin_ptr haddr
    let bs : SpecList (AbstractByte (BasicProvenance Unit)) := SpecList.mapWithIdx bs_u8 fun i b => AbstractByte.Init b (thin_ptr.provenance.map fun pv => ⟨pv, i⟩)
    have hdec_ptr : OptionT.run (@decodePtr T _ (BasicProvenance Unit) instBEqProd bs) = .ret (some thin_ptr) := decodePtr_encodePtr_ret T thin_ptr bs ((runPanic_eq_ok_iff _ _).mpr henc_raw)
    have hdec_raw : OptionT.run (@Ty.decode T _ (Memory.Provenance (BasicMem T)) instBEqOfDecidableEq (.Ptr (.Raw .None)) bs) = .ret (some (.Ptr (thin_ptr.widen none))) := by
      rw [(std_basicProv_beq_eq (T := T))]; unfold Ty.decode; have hwp0 : (PtrType.Raw .None).asWidePair T = .ret none := rfl; rw [box_opt_bind_some _ none _ (box_opt_lift_ret _ none hwp0)]; dsimp only; rw [OptionT.run_bind, hdec_ptr]; rfl
    have hdec_box : OptionT.run (@Ty.decode T _ (Memory.Provenance (BasicMem T)) instBEqOfDecidableEq (stdBoxTy pointee) bs) = .ret (some (.Ptr (thin_ptr.widen none))) := by
      unfold stdBoxTy; rw [(std_basicProv_beq_eq (T := T)), box_decode_ptr_none (.Box pointee) bs hmk, ← (std_basicProv_beq_eq (T := T))]; exact hdec_raw
    have hlay_raw : stdThinRawTy.layout T = .ret (.Sized (Target.ptrSize T) (Target.ptrAlign T)) := rfl
    have hlay_box : (stdBoxTy pointee).layout T = .ret (.Sized (Target.ptrSize T) (Target.ptrAlign T)) := by simp only [stdBoxTy, Ty.layout, Ty.layout?, PtrType.metaKind, hmk]; rfl
    have henc_raw' : stdThinRawTy.encode T (.Ptr (thin_ptr.widen none)) = .ret bs := by
      unfold stdThinRawTy Ty.encode; have hwp0 : (PtrType.Raw .None).asWidePair T = .ret none := rfl; simp only [ThinPointer.widen, hwp0, Option.isNone_none, assertM, ↓reduceIte, pure_bind]; exact henc_raw
    iexists (Target.ptrAlign T), (Target.ptrAlign T), (Target.ptrSize T), bs, (.Ptr (thin_ptr.widen none)), D
    isplitr; { ipureintro; exact ⟨hlay_raw, hlay_box, henc_raw', hdec_box, hd_box⟩ }
    isplitr; { iapply (box_ptr_val_valid_box_of_alloc env pointee thin_ptr sz al hmk hlay_pt hinh hsz_inb haddr hnz hal) }
    isplitl [HD]; { iexact HD }; iintro ⟨#Hv_out, HD'⟩; isplitr; { ipureintro; exact ⟨rfl, hwide, hwf_dst⟩ }
    isplitl [Hdst]; { iexact Hdst }; isplitr; { iexact Hv_out }; iintro Hdst'; iexists callers, fr; isplitr; { ipureintro; exact ⟨rfl, rfl⟩ }; iapply Hk $$ Hdst' Hsrc' HD'
  · iframe Hdst Hsrc HD Hk

private theorem boxNew_exchangeMalloc_b1_tail {T : Type} [Target T] (hwide : Target.WidePtrWf T)
    {hlc : HasLC} {GF : BundledGFunctors} [InvGS_gen hlc GF] [BasicMemGS T GF] [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF]
    (env : GlobalEnv (BasicMem T)) (TermPost : TerminationInfo → IProp GF) (func : Function)
    (t2 t3 t4 t5 t6 t7 : LocalName) (b1 nb : BbName) (ub : Option BbName)
    (boxTy elemTy : Ty) (pointee : PointeeInfo) (retagDeref retagRet : Bool)
    (sz : Size) (al : Align) (inVal : MrValue)
    (tid : ThreadId) (callers : SpecList (StackFrame (BasicMem T))) (caller_fr : StackFrame (BasicMem T))
    (up : SpecList (ThinPointer (BasicProvenance Unit)))
    (caller_ret_ptr ret_ptr p1 pt2 pt3 pt4 pt7 ptr : ThinPointer (BasicProvenance Unit))
    (id0 id1 id2 id3 id4 id7 aid : AllocId) (b1_locs : SpecMap LocalName (ThinPointer (BasicProvenance Unit)))
    (hbox : boxTy = stdBoxTy pointee) (hmk : pointee.layout.metaKind = .None)
    (hlay_pt : pointee.layout = .Sized sz al) (hinh : pointee.inhabited = true) (hsz_inb : SpecInt.inBounds sz.bytes .Signed (Target.ptrSize T) = true)
    (hlay_el : elemTy.layout? T = some (.Sized sz al)) (hno_el : elemTy.hasNoSafePtrs = true)
    (hwf : func.Wf T env.prog) (hret : func.ret = ln 0)
    (ht_ge : ∀ t ∈ [t2, t3, t4, t5, t6, t7], compare (ln 2) t ≠ .gt)
    (ht_nodup : [ln 0, ln 1, t2, t3, t4, t5, t6].Nodup)
    (hne07 : ln 0 ≠ t7) (_hne17 : ln 1 ≠ t7) (hne27 : t2 ≠ t7) (hne37 : t3 ≠ t7) (hne47 : t4 ≠ t7) (hne57 : t5 ≠ t7) (hne67 : t6 ≠ t7)
    (hf0 : func.locals.get (ln 0) = some boxTy) (hf1 : func.locals.get (ln 1) = some elemTy)
    (hft2 : func.locals.get t2 = some stdThinRawTy) (hft3 : func.locals.get t3 = some stdThinRawTy)
    (hft4 : func.locals.get t4 = some stdThinRawTy) (hft5 : func.locals.get t5 = some stdThinRawTy)
    (hft6 : func.locals.get t6 = some stdThinRawTy) (hft7 : func.locals.get t7 = some .Bool)
    (hprov0 : ret_ptr.provenance = some (id0, ())) (hprov1 : p1.provenance = some (id1, ()))
    (hprov2 : pt2.provenance = some (id2, ())) (hprov3 : pt3.provenance = some (id3, ()))
    (hprov4 : pt4.provenance = some (id4, ())) (hprov7 : pt7.provenance = some (id7, ()))
    (hptr_pos : ptr.addr > 0) (hptr_al : al.isAligned ptr.addr = true)
    (hptr_inb : SpecInt.inBounds ptr.addr .Unsigned (Target.ptrSize T) = true)
    (hptr_end : SpecInt.inBounds (ptr.addr + sz.bytes) .Unsigned (Target.ptrSize T) = true)
    (hptr_prov : ptr.provenance = some (aid, ()))
    (hbb1 : func.blocks.get b1 = some ⟨
      [.Assign (.Local t3) (.UnOp (.Cast (.Transmute stdThinRawTy)) (.Load (.Local t4))),
       .Assign (.Local t2) (.Load (.Local t3)), .StorageDead t4, .StorageDead t3,
       .StorageLive t5, .Assign (.Local t5) (.Load (.Local t2)), .Assign (.Local t7) (.Constant (.Bool false) .Bool),
       .Assign (.Deref (.Load (.Local t5)) elemTy) (.Load (.Local (ln 1)))] ++
        (if retagDeref then [.Validate (.Deref (.Load (.Local t5)) elemTy) false] else []) ++
      [.StorageDead t5, .StorageLive t6, .Assign (.Local t6) (.Load (.Local t2)),
       .Assign (.Local (ln 0)) (.UnOp (.Cast (.Transmute boxTy)) (.Load (.Local t6)))] ++
        (if retagRet then [.Validate (.Local (ln 0)) false] else []) ++ [.StorageDead t6, .StorageDead t2], .Return, .Regular⟩)
    (hlive : LiveLocals (ln 2) b1_locs [(t4, pt4), (t3, pt3), (t2, pt2), (t7, pt7), (ln 0, ret_ptr), (ln 1, p1)]) :
    let Post_bn : MrValue → IProp GF := fun ret_val => iprop(∃ (aid' : AllocId) (ptr' : ThinPointer (BasicProvenance Unit)),
      ⌜ret_val = .Ptr (ptr'.widen none) ∧ ptr'.addr > 0 ∧ al.isAligned ptr'.addr = true ∧
        SpecInt.inBounds (ptr'.addr + sz.bytes) .Unsigned (Target.ptrSize T) = true ∧
        SpecInt.inBounds ptr'.addr .Unsigned (Target.ptrSize T) = true ∧ ptr'.provenance = some (aid', ())⌝ ∗
      stackSlotTok T aid' .Heap ptr'.addr sz al ∗ live_place_pts T env { ptr := ptr'.widen none, aligned := true } (.own 1) inVal elemTy);
    (stackSlotTok T id0 .Stack ret_ptr.addr (Target.ptrSize T) (Target.ptrAlign T) ∗ live_place_pts_uninit T env { ptr := ret_ptr.widen none, aligned := true } (.own 1) boxTy ∗
      stackSlotTok T id1 .Stack p1.addr sz al ∗ live_place_pts T env { ptr := p1.widen none, aligned := true } (.own 1) inVal elemTy ∗
      stackSlotTok T id2 .Stack pt2.addr (Target.ptrSize T) (Target.ptrAlign T) ∗ live_place_pts_uninit T env { ptr := pt2.widen none, aligned := true } (.own 1) stdThinRawTy ∗
      stackSlotTok T id3 .Stack pt3.addr (Target.ptrSize T) (Target.ptrAlign T) ∗ live_place_pts_uninit T env { ptr := pt3.widen none, aligned := true } (.own 1) stdThinRawTy ∗
      stackSlotTok T id4 .Stack pt4.addr (Target.ptrSize T) (Target.ptrAlign T) ∗ live_place_pts T env { ptr := pt4.widen none, aligned := true } (.own 1) (.Ptr (ptr.widen none)) stdThinRawTy ∗
      stackSlotTok T id7 .Stack pt7.addr ⟨1⟩ ⟨0⟩ ∗ live_place_pts T env { ptr := pt7.widen none, aligned := true } (.own 1) (.Bool true) .Bool ∗
      stackSlotTok T aid .Heap ptr.addr sz al ∗ live_place_pts_uninit T env { ptr := ptr.widen none, aligned := true } (.own 1) elemTy ∗
      live_place_pts_uninit T env { ptr := caller_ret_ptr.widen none, aligned := true } (.own 1) boxTy ∗
      (∀ rv caller_th', ⌜({ stack := callers ++ [caller_fr], state := .Enabled, unwind_payloads := up } : Thread (BasicMem T)).jumpToBlock nb = .ret caller_th'⌝ -∗
        Post_bn rv -∗ live_place_pts T env { ptr := caller_ret_ptr.widen none, aligned := true } (.own 1) rv boxTy -∗ threadWP env TermPost tid caller_th')) ⊢
      cfg_region_wp env TermPost tid (fun _ _ => iprop(False)) { stack := (callers ++ [caller_fr]) ++ [⟨func, b1_locs, .BackToCaller (some nb) ub caller_ret_ptr, b1, 0, ()⟩], state := .Enabled, unwind_payloads := up } := by
  intro Post_bn
  have ht2_ge := ht_ge t2 (by simp); have ht3_ge := ht_ge t3 (by simp); have ht4_ge := ht_ge t4 (by simp)
  have ht5_ge := ht_ge t5 (by simp); have ht6_ge := ht_ge t6 (by simp)
  have hne01 : ln 0 ≠ ln 1 := by decide
  have hne02 : ln 0 ≠ t2 := box_nodup_get_ne ht_nodup 0 2 (by simp) (by simp) (by decide); have hne12 : ln 1 ≠ t2 := box_nodup_get_ne ht_nodup 1 2 (by simp) (by simp) (by decide)
  have hne03 : ln 0 ≠ t3 := box_nodup_get_ne ht_nodup 0 3 (by simp) (by simp) (by decide); have hne13 : ln 1 ≠ t3 := box_nodup_get_ne ht_nodup 1 3 (by simp) (by simp) (by decide); have hne23 : t2 ≠ t3 := box_nodup_get_ne ht_nodup 2 3 (by simp) (by simp) (by decide)
  have hne04 : ln 0 ≠ t4 := box_nodup_get_ne ht_nodup 0 4 (by simp) (by simp) (by decide); have hne14 : ln 1 ≠ t4 := box_nodup_get_ne ht_nodup 1 4 (by simp) (by simp) (by decide); have hne24 : t2 ≠ t4 := box_nodup_get_ne ht_nodup 2 4 (by simp) (by simp) (by decide); have hne34 : t3 ≠ t4 := box_nodup_get_ne ht_nodup 3 4 (by simp) (by simp) (by decide)
  have hne05 : ln 0 ≠ t5 := box_nodup_get_ne ht_nodup 0 5 (by simp) (by simp) (by decide); have hne15 : ln 1 ≠ t5 := box_nodup_get_ne ht_nodup 1 5 (by simp) (by simp) (by decide); have hne25 : t2 ≠ t5 := box_nodup_get_ne ht_nodup 2 5 (by simp) (by simp) (by decide)
  have hne06 : ln 0 ≠ t6 := box_nodup_get_ne ht_nodup 0 6 (by simp) (by simp) (by decide); have hne16 : ln 1 ≠ t6 := box_nodup_get_ne ht_nodup 1 6 (by simp) (by simp) (by decide); have hne26 : t2 ≠ t6 := box_nodup_get_ne ht_nodup 2 6 (by simp) (by simp) (by decide)
  have hwf0 := (Function.wf_locals_get hwf hf0).1; have hwf1 := (Function.wf_locals_get hwf hf1).1
  have hwf_raw := (Function.wf_locals_get hwf hft2).1; have hwf_b := (Function.wf_locals_get hwf hft7).1
  have hno_raw : stdThinRawTy.hasNoSafePtrs = true := by simp [stdThinRawTy, Ty.hasNoSafePtrs, PtrType.safePointee]
  have hlay_raw : stdThinRawTy.layout? T = some (.Sized (Target.ptrSize T) (Target.ptrAlign T)) := std_rawPtr_layout?_none T
  have hlay_box : boxTy.layout? T = some (.Sized (Target.ptrSize T) (Target.ptrAlign T)) := by rw [hbox]; exact box_ptr_layout?_none (.Box pointee) hmk
  have hlay_b : Ty.Bool.layout? T = some (.Sized ⟨1⟩ ⟨0⟩) := rfl
  have hsz_p := ty_wf_layout_sized_validSize T env.prog stdThinRawTy _ _ hwf_raw hlay_raw
  have hrl0 : func.locals.get func.ret = some boxTy := by rw [hret]; exact hf0
  have hbb1_0 : func.blocks.get b1 = some ⟨[.Assign (.Local t3) (.UnOp (.Cast (.Transmute stdThinRawTy)) (.Load (.Local t4))), .Assign (.Local t2) (.Load (.Local t3)), .StorageDead t4, .StorageDead t3, .StorageLive t5, .Assign (.Local t5) (.Load (.Local t2)), .Assign (.Local t7) (.Constant (.Bool false) .Bool), .Assign (.Deref (.Load (.Local t5)) elemTy) (.Load (.Local (ln 1)))] ++ ((if retagDeref then [.Validate (.Deref (.Load (.Local t5)) elemTy) false] else []) ++ [.StorageDead t5, .StorageLive t6, .Assign (.Local t6) (.Load (.Local t2)), .Assign (.Local (ln 0)) (.UnOp (.Cast (.Transmute boxTy)) (.Load (.Local t6)))] ++ (if retagRet then [.Validate (.Local (ln 0)) false] else []) ++ [.StorageDead t6, .StorageDead t2]), .Return, .Regular⟩ := by simpa [List.append_assoc] using hbb1
  iintro ⟨Htok0, Hun0, Htok1, Hp1, Htok2, Hun2, Htok3, Hun3, Htok4, Hpt4, Htok7, Hpt7, Htok_heap, Hun_heap, HdstU, Hcont⟩
  have hst_inb := stackSlotTok_to_live_place_inbounds (GF := GF) aid .Heap ptr.addr sz al
  have hpl_heap : ({ ptr := ({ addr := ptr.addr, provenance := some (aid, ()) } : ThinPointer (BasicProvenance Unit)).widen none, aligned := true } : MrPlace) = { ptr := ptr.widen none, aligned := true } := by cases ptr; cases hptr_prov; rfl
  rw [hpl_heap] at hst_inb; icases hst_inb $$ Htok_heap with ⟨Htok_heap, #Hinb_heap⟩
  iapply (std_live_wp_assign_transmute_rawPtr_uninit hwide env TermPost tid (fun _ _ => iprop(False)) (callers ++ [caller_fr]) _ up _ t3 t4 (.Raw .None) (.Raw .None) pt3 pt4 (.own 1) ptr)
  { exact hbb1_0 }; { cases retagDeref <;> cases retagRet <;> simp [SpecList.len] }; { cases retagDeref <;> cases retagRet <;> rfl }; { exact hft3 }; { exact hlive.get (by live_mem) }; { exact hft4 }; { exact hlive.get (by live_mem) }; { exact hwf_raw }; { exact hwf_raw }; { rfl }; { rfl }; { rfl }; { rfl }; { intro _ h; cases h }; { intro h; cases h }; { exact hptr_inb }
  inext; isplitl [Hun3]; { iexact Hun3 }; isplitl [Hpt4]; { iexact Hpt4 }; iintro Hpt3 Hpt4; dsimp only
  iapply (live_wp_assign_load_local_uninit hwide env TermPost tid (fun _ _ => iprop(False)) (callers ++ [caller_fr]) _ up _ t2 t3 stdThinRawTy pt2 pt3 (.own 1) (.Ptr (ptr.widen none)))
  { exact hbb1_0 }; { cases retagDeref <;> cases retagRet <;> simp [SpecList.len] }; { cases retagDeref <;> cases retagRet <;> rfl }; { exact hft2 }; { exact hft3 }; { exact hlive.get (by live_mem) }; { exact hlive.get (by live_mem) }; { exact hwf_raw }; { exact hno_raw }
  inext; isplitl [Hun2]; { iexact Hun2 }; isplitl [Hpt3]; { iexact Hpt3 }; iintro Hpt2 Hpt3; dsimp only
  obtain ⟨locs1, hrem1, hlive1⟩ := hlive.remove (loc := t4) ht4_ge (by live_mem)
  rw [std_removeLocal_cons_eq, std_removeLocal_cons_ne hne34, std_removeLocal_cons_ne hne24, std_removeLocal_cons_ne hne47.symm, std_removeLocal_cons_ne hne04, std_removeLocal_cons_ne hne14, std_removeLocal_nil] at hlive1
  iapply (live_wp_storageDead (loc := t4) (locals' := locs1)); { exact hbb1_0 }; { cases retagDeref <;> cases retagRet <;> simp [SpecList.len] }; { cases retagDeref <;> cases retagRet <;> rfl }; { exact hft4 }; { exact hlay_raw }; { exact hrem1 }; { exact hprov4 }
  inext; isplitl [Htok4]; { iexact Htok4 }; isplitl [Hpt4]; { iexact Hpt4 }; dsimp only
  obtain ⟨locs2, hrem2, hlive2⟩ := hlive1.remove (loc := t3) ht3_ge (by live_mem)
  rw [std_removeLocal_cons_eq, std_removeLocal_cons_ne hne23, std_removeLocal_cons_ne hne37.symm, std_removeLocal_cons_ne hne03, std_removeLocal_cons_ne hne13, std_removeLocal_nil] at hlive2
  iapply (live_wp_storageDead (loc := t3) (locals' := locs2)); { exact hbb1_0 }; { cases retagDeref <;> cases retagRet <;> simp [SpecList.len] }; { cases retagDeref <;> cases retagRet <;> rfl }; { exact hft3 }; { exact hlay_raw }; { exact hrem2 }; { exact hprov3 }
  inext; isplitl [Htok3]; { iexact Htok3 }; isplitl [Hpt3]; { iexact Hpt3 }; dsimp only
  iapply (live_wp_storageLive_fresh (loc := t5)); { exact hbb1_0 }; { cases retagDeref <;> cases retagRet <;> simp [SpecList.len] }; { cases retagDeref <;> cases retagRet <;> rfl }; { exact hft5 }; { exact hlay_raw }
  { exact hlive2.get_none (by repeat first | exact std_hasLocal_nil _ | apply std_hasLocal_cons_ne (by first | exact hne25 | exact hne57.symm | exact hne05 | exact hne15)) }; { exact hsz_p }
  inext; iintro %id5 %addr5 %_ Htok5 Hun5; let pt5 : ThinPointer (BasicProvenance Unit) := { addr := addr5, provenance := some (id5, ()) }
  have hprov5 : pt5.provenance = some (id5, ()) := rfl
  have hlive3 := (hlive2.insert_fresh (loc := t5) pt5 ht5_ge (by repeat first | exact std_hasLocal_nil _ | apply std_hasLocal_cons_ne (by first | exact hne25 | exact hne57.symm | exact hne05 | exact hne15))).2; dsimp only
  iapply (live_wp_assign_load_local_uninit hwide env TermPost tid (fun _ _ => iprop(False)) (callers ++ [caller_fr]) _ up _ t5 t2 stdThinRawTy pt5 pt2 (.own 1) (.Ptr (ptr.widen none)))
  { exact hbb1_0 }; { cases retagDeref <;> cases retagRet <;> simp [SpecList.len] }; { cases retagDeref <;> cases retagRet <;> rfl }; { exact hft5 }; { exact hft2 }; { exact hlive3.get (by live_mem) }; { exact hlive3.get (by live_mem) }; { exact hwf_raw }; { exact hno_raw }
  inext; isplitl [Hun5]; { iexact Hun5 }; isplitl [Hpt2]; { iexact Hpt2 }; iintro Hpt5 Hpt2; dsimp only
  iapply (std_live_wp_assign_const_bool hwide env TermPost tid (fun _ _ => iprop(False)) (callers ++ [caller_fr]) _ up _ t7 false (.Bool true) pt7)
  { exact hbb1_0 }; { cases retagDeref <;> cases retagRet <;> simp [SpecList.len] }; { cases retagDeref <;> cases retagRet <;> rfl }; { exact hft7 }; { exact hlive3.get (by live_mem) }; { exact hwf_b }
  inext; isplitl [Hpt7]; { iexact Hpt7 }; iintro Hpt7; dsimp only
  iapply (live_wp_assign_raw_deref_store_local_uninit hwide env TermPost tid (fun _ _ => iprop(False)) (callers ++ [caller_fr]) _ up _ t5 (ln 1) (.Raw .None) elemTy sz al pt5 p1 (ptr.widen none) (.own 1) (.own 1) inVal)
  { exact hbb1_0 }; { cases retagDeref <;> cases retagRet <;> simp [SpecList.len] }; { cases retagDeref <;> cases retagRet <;> rfl }; { exact hft5 }; { exact hlive3.get (by live_mem) }; { exact hf1 }; { exact hlive3.get (by live_mem) }; { exact hwf_raw }; { exact hwf1 }; { exact hno_el }; { rfl }; { rfl }; { exact hlay_el }; { simpa [ThinPointer.widen] using hptr_al }
  inext; isplitl [Hpt5]; { iexact Hpt5 }; isplitl [Hun_heap]; { iexact Hun_heap }; isplitl [Hp1]; { iexact Hp1 }; iintro Hpt5 Hp_heap Hp1; dsimp only
  have hstep8 :
      live_place_pts T env { ptr := pt5.widen none, aligned := true } (.own 1) (.Ptr (ptr.widen none)) stdThinRawTy -∗
        live_place_pts T env { ptr := ptr.widen none, aligned := true } (.own 1) inVal elemTy -∗
        live_place_inbounds T { ptr := ptr.widen none, aligned := true } sz -∗
        (live_place_pts T env { ptr := pt5.widen none, aligned := true } (.own 1) (.Ptr (ptr.widen none)) stdThinRawTy -∗
          live_place_pts T env { ptr := ptr.widen none, aligned := true } (.own 1) inVal elemTy -∗
          cfg_region_wp env TermPost tid (fun _ _ => iprop(False))
            { stack := (callers ++ [caller_fr]) ++ [⟨func, locs2.insertOnly t5 pt5, .BackToCaller (some nb) ub caller_ret_ptr, b1, (if retagDeref then (9 : Int) else 8), ()⟩], state := .Enabled, unwind_payloads := up }) -∗
        cfg_region_wp env TermPost tid (fun _ _ => iprop(False))
          { stack := (callers ++ [caller_fr]) ++ [⟨func, locs2.insertOnly t5 pt5, .BackToCaller (some nb) ub caller_ret_ptr, b1, 0 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1, ()⟩], state := .Enabled, unwind_payloads := up } := by
    iintro Hpt5 Hp_h #Hinb_h Hk
    rw [show (0 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 : Int) = 8 from rfl]
    cases retagDeref
    · simp only [Bool.false_eq_true, ↓reduceIte]; iapply Hk $$ Hpt5 Hp_h
    · simp only [↓reduceIte]
      iapply (box_step_validate_deref_raw_local_noSafe hwide env TermPost tid (fun _ _ => iprop(False)) (callers ++ [caller_fr]) _ up _ t5 elemTy pt5 (.own 1) (ptr.widen none) inVal sz al)
      { exact hbb1_0 }; { cases retagRet <;> simp [SpecList.len] }; { cases retagRet <;> rfl }; { exact hft5 }; { exact hlive3.get (by live_mem) }; { exact hwf_raw }; { exact hwf1 }; { exact hno_el }; { rfl }; { exact hlay_el }; { simpa [ThinPointer.widen] using hptr_al }
      inext; isplitl [Hpt5]; { iexact Hpt5 }; isplitl [Hp_h]; { iexact Hp_h }; isplitr; { iexact Hinb_h }; iintro Hpt5 Hp_h _; dsimp only; rw [show (8 + 1 : Int) = 9 from rfl]; iapply Hk $$ Hpt5 Hp_h
  iapply hstep8 $$ Hpt5 Hp_heap Hinb_heap; iintro Hpt5 Hp_heap
  obtain ⟨locs4, hrem4, hlive4⟩ := hlive3.remove (loc := t5) ht5_ge (by live_mem)
  rw [std_removeLocal_cons_eq, std_removeLocal_cons_ne hne25, std_removeLocal_cons_ne hne57.symm, std_removeLocal_cons_ne hne05, std_removeLocal_cons_ne hne15, std_removeLocal_nil] at hlive4
  iapply (live_wp_storageDead (loc := t5) (locals' := locs4)); { exact hbb1_0 }; { cases retagDeref <;> cases retagRet <;> simp [SpecList.len] }; { cases retagDeref <;> cases retagRet <;> rfl }; { exact hft5 }; { exact hlay_raw }; { exact hrem4 }; { exact hprov5 }
  inext; isplitl [Htok5]; { iexact Htok5 }; isplitl [Hpt5]; { iexact Hpt5 }; dsimp only
  iapply (live_wp_storageLive_fresh (loc := t6)); { exact hbb1_0 }; { cases retagDeref <;> cases retagRet <;> simp [SpecList.len] }; { cases retagDeref <;> cases retagRet <;> rfl }; { exact hft6 }; { exact hlay_raw }
  { exact hlive4.get_none (by repeat first | exact std_hasLocal_nil _ | apply std_hasLocal_cons_ne (by first | exact hne26 | exact hne67.symm | exact hne06 | exact hne16)) }; { exact hsz_p }
  inext; iintro %id6 %addr6 %_ Htok6 Hun6; let pt6 : ThinPointer (BasicProvenance Unit) := { addr := addr6, provenance := some (id6, ()) }
  have hprov6 : pt6.provenance = some (id6, ()) := rfl
  have hlive5 := (hlive4.insert_fresh (loc := t6) pt6 ht6_ge (by repeat first | exact std_hasLocal_nil _ | apply std_hasLocal_cons_ne (by first | exact hne26 | exact hne67.symm | exact hne06 | exact hne16))).2; dsimp only
  iapply (live_wp_assign_load_local_uninit hwide env TermPost tid (fun _ _ => iprop(False)) (callers ++ [caller_fr]) _ up _ t6 t2 stdThinRawTy pt6 pt2 (.own 1) (.Ptr (ptr.widen none)))
  { exact hbb1_0 }; { cases retagDeref <;> cases retagRet <;> simp [SpecList.len] }; { cases retagDeref <;> cases retagRet <;> rfl }; { exact hft6 }; { exact hft2 }; { exact hlive5.get (by live_mem) }; { exact hlive5.get (by live_mem) }; { exact hwf_raw }; { exact hno_raw }
  inext; isplitl [Hun6]; { iexact Hun6 }; isplitl [Hpt2]; { iexact Hpt2 }; iintro Hpt6 Hpt2; dsimp only
  let D_bx : IProp GF := iprop(live_place_pts T env { ptr := ptr.widen none, aligned := true } (.own 1) inVal elemTy ∗ live_place_inbounds T { ptr := ptr.widen none, aligned := true } sz)
  have hd_bx : D_bx ⊢ WPi embedLangStep tid (ExceptT.run (env.checkValueDerefLang (.Ptr (ptr.widen none)) boxTy)) @> langH T (threadWP env TermPost) NoErrPost; ⊤{{ _u, D_bx }} := by
    rw [hbox]; exact live_checkValueDeref_ptr_sized (threadWP env TermPost) NoErrPost tid env { ptr := ptr.widen none, aligned := true } (.own 1) inVal elemTy (.Box pointee) pointee sz al rfl (by simp [hlay_pt]; rfl) hlay_el
  iapply (box_assign_transmute_raw_to_box_uninit hwide env TermPost tid (fun _ _ => iprop(False)) (callers ++ [caller_fr]) _ up _ (ln 0) t6 boxTy pointee ret_ptr pt6 ptr (.own 1) sz al D_bx hbox hmk hlay_pt hinh hsz_inb hptr_inb (Int.ne_of_gt hptr_pos) hptr_al)
  { exact hbb1_0 }; { cases retagDeref <;> cases retagRet <;> simp [SpecList.len] }; { cases retagDeref <;> cases retagRet <;> rfl }; { exact hf0 }; { exact hlive5.get (by live_mem) }; { exact hft6 }; { exact hlive5.get (by live_mem) }; { exact hwf0 }; { exact hwf_raw }; { exact hd_bx }
  inext; isplitl [Hun0]; { iexact Hun0 }; isplitl [Hpt6]; { iexact Hpt6 }; isplitl [Hp_heap]; { isplitl [Hp_heap]; { iexact Hp_heap }; iexact Hinb_heap }; iintro Hpt0 Hpt6 ⟨Hp_heap, _⟩; dsimp only
  let preRet : SpecList Statement := [.Assign (.Local t3) (.UnOp (.Cast (.Transmute stdThinRawTy)) (.Load (.Local t4))), .Assign (.Local t2) (.Load (.Local t3)), .StorageDead t4, .StorageDead t3, .StorageLive t5, .Assign (.Local t5) (.Load (.Local t2)), .Assign (.Local t7) (.Constant (.Bool false) .Bool), .Assign (.Deref (.Load (.Local t5)) elemTy) (.Load (.Local (ln 1)))] ++ (if retagDeref then [.Validate (.Deref (.Load (.Local t5)) elemTy) false] else []) ++ [.StorageDead t5, .StorageLive t6, .Assign (.Local t6) (.Load (.Local t2)), .Assign (.Local (ln 0)) (.UnOp (.Cast (.Transmute boxTy)) (.Load (.Local t6)))]
  iapply (box_opt_validate_local_ptr hwide env TermPost tid (fun _ _ => iprop(False)) (callers ++ [caller_fr]) _ up retagRet preRet [.StorageDead t6, .StorageDead t2] .Return .Regular (ln 0) boxTy ret_ptr (.Ptr (ptr.widen none)) D_bx)
  { simpa [preRet, List.append_assoc] using hbb1 }; { cases retagDeref <;> rfl }; { exact hf0 }; { exact hlive5.get (by live_mem) }; { exact hwf0 }; { exact hd_bx }
  isplitl [Hpt0]; { iexact Hpt0 }; isplitl [Hp_heap]; { isplitl [Hp_heap]; { iexact Hp_heap }; iexact Hinb_heap }; iintro Hpt0 ⟨Hp_heap, _⟩; dsimp only [preRet]
  obtain ⟨locs6, hrem6, hlive6⟩ := hlive5.remove (loc := t6) ht6_ge (by live_mem)
  rw [std_removeLocal_cons_eq, std_removeLocal_cons_ne hne26, std_removeLocal_cons_ne hne67.symm, std_removeLocal_cons_ne hne06, std_removeLocal_cons_ne hne16, std_removeLocal_nil] at hlive6
  iapply (live_wp_storageDead (loc := t6) (locals' := locs6)); { exact hbb1_0 }; { cases retagDeref <;> cases retagRet <;> simp [SpecList.len] }; { cases retagDeref <;> cases retagRet <;> rfl }; { exact hft6 }; { exact hlay_raw }; { exact hrem6 }; { exact hprov6 }
  inext; isplitl [Htok6]; { iexact Htok6 }; isplitl [Hpt6]; { iexact Hpt6 }; dsimp only
  obtain ⟨locs7, hrem7, hlive7⟩ := hlive6.remove (loc := t2) ht2_ge (by live_mem)
  rw [std_removeLocal_cons_eq, std_removeLocal_cons_ne hne27.symm, std_removeLocal_cons_ne hne02, std_removeLocal_cons_ne hne12, std_removeLocal_nil] at hlive7
  iapply (live_wp_storageDead (loc := t2) (locals' := locs7)); { exact hbb1_0 }; { cases retagDeref <;> cases retagRet <;> simp [SpecList.len] }; { cases retagDeref <;> cases retagRet <;> rfl }; { exact hft2 }; { exact hlay_raw }; { exact hrem7 }; { exact hprov2 }
  inext; isplitl [Htok2]; { iexact Htok2 }; isplitl [Hpt2]; { iexact Hpt2 }; dsimp only
  have hloc0_ret := hlive7.get (by live_mem : (ln 0, ret_ptr) ∈ [(t7, pt7), (ln 0, ret_ptr), (ln 1, p1)]); rw [← hret] at hloc0_ret
  have hperm_ret := hlive7.perm_ret (ret := ln 0) (ptr := ret_ptr) [(t7, pt7), (ln 1, p1)] (by live_mem)
    (by rw [std_removeLocal_cons_ne hne07.symm, std_removeLocal_cons_eq, std_removeLocal_cons_ne hne01.symm, std_removeLocal_nil])
  rw [← hret] at hperm_ret
  iapply (live_wp_return_fn_ptr_live hwide env TermPost tid (fun _ _ => iprop(False)) caller_fr _ callers up _ nb ub caller_ret_ptr ret_ptr boxTy (.Ptr (ptr.widen none)) id0 (Target.ptrSize T) (Target.ptrAlign T) [(t7, pt7), (ln 1, p1)] D_bx Post_bn)
  { exact hbb1_0 }; { cases retagDeref <;> cases retagRet <;> simp [SpecList.len] }; { rfl }; { rfl }; { exact hrl0 }; { exact hloc0_ret }; { exact hperm_ret }; { exact hprov0 }; { exact hlay_box }; { exact hwf0 }; { exact hd_bx }
  isplitl [Hp_heap]; { isplitl [Hp_heap]; { iexact Hp_heap }; iexact Hinb_heap }
  isplitl [Htok0]; { iexact Htok0 }; isplitl [Hpt0]; { iexact Hpt0 }; isplitl [HdstU]; { iexact HdstU }; isplitl [Hcont]; { iexact Hcont }
  isplitr [Htok_heap]
  · dsimp only [StackFrame.jumpToBlock, listSep]
    isplitl [Htok7 Hpt7]; · iapply (live_local_slot_res_of_pts env func t7 pt7 id7 ⟨1⟩ ⟨0⟩ (.Bool false) .Bool hft7 hlay_b hprov7); isplitl [Htok7]; { iexact Htok7 }; iexact Hpt7
    isplitl [Htok1 Hp1]; · iapply (live_local_slot_res_of_pts env func (ln 1) p1 id1 sz al inVal elemTy hf1 hlay_el hprov1); isplitl [Htok1]; { iexact Htok1 }; iexact Hp1
    · iempintro
  · iintro ⟨Hp_heap, _⟩; iexists aid, ptr; isplitr; · ipureintro; exact ⟨rfl, hptr_pos, hptr_al, hptr_end, hptr_inb, hptr_prov⟩
    iframe Htok_heap Hp_heap

/-- `Box::new` via `alloc::alloc::exchange_malloc` (`arc_op FN[18]` = `containers_op FN[17]`, `bbs=11`). -/
theorem std_live_fn_spec_boxNew_exchangeMalloc {T : Type} [Target T] (hwide : Target.WidePtrWf T)
    {hlc : HasLC} {GF : BundledGFunctors} [InvGS_gen hlc GF] [BasicMemGS T GF] [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF]
    (env : GlobalEnv (BasicMem T)) (TermPost : TerminationInfo → IProp GF) (func layoutFn emFn : Function)
    (layoutName emName : FnName) (t2 t3 t4 t5 t6 t7 t8 c_em : LocalName) (b0 b1 b8 b9 : BbName) (layoutUb emUb : Option BbName)
    (b8_stmts b9_stmts : List Statement) (boxTy elemTy : Ty) (pointee : PointeeInfo) (retagDeref retagRet : Bool)
    (sz : Size) (al : Align) (d : Int) (inVal : MrValue)
    (hbox : boxTy = stdBoxTy pointee) (hmk : pointee.layout.metaKind = .None)
    (hlay_pt : pointee.layout = .Sized sz al) (hinh : pointee.inhabited = true) (hsz_inb : SpecInt.inBounds sz.bytes .Signed (Target.ptrSize T) = true)
    (hlay_el : elemTy.layout? T = some (.Sized sz al)) (hno_el : elemTy.hasNoSafePtrs = true)
    (hwf : func.Wf T env.prog) (hargs : func.args = [ln 1]) (hret : func.ret = ln 0) (hstart : func.start = b0)
    (ht_ge : ∀ t ∈ [t2, t3, t4, t5, t6, t7, t8], compare (ln 2) t ≠ .gt)
    (ht_nodup : [ln 0, ln 1, t2, t3, t4, t5, t6, t7, t8].Nodup)
    (hf0 : func.locals.get (ln 0) = some boxTy) (hf1 : func.locals.get (ln 1) = some elemTy)
    (hft2 : func.locals.get t2 = some stdThinRawTy) (hft3 : func.locals.get t3 = some stdThinRawTy)
    (hft4 : func.locals.get t4 = some stdThinRawTy) (hft5 : func.locals.get t5 = some stdThinRawTy)
    (hft6 : func.locals.get t6 = some stdThinRawTy) (hft7 : func.locals.get t7 = some .Bool) (hft8 : func.locals.get t8 = some stdLayoutTy)
    (hbb0 : func.blocks.get b0 = some ⟨
      [.Validate (.Local (ln 1)) true, .StorageLive t7, .Assign (.Local t7) (.Constant (.Bool false) .Bool),
       .Assign (.Local t7) (.Constant (.Bool true) .Bool), .StorageLive t2, .StorageLive t3, .StorageLive t4, .StorageLive t8],
      .Call (.Constant (.FnPointer layoutName) stdFnPtrTy) func.calling_convention [] (.Local t8) (some b8) layoutUb, .Regular⟩)
    (hbb8 : func.blocks.get b8 = some ⟨b8_stmts, .Call (.Constant (.FnPointer emName) stdFnPtrTy) func.calling_convention [.ByValue (.Load (.Local t8))] (.Local t4) (some b9) emUb, .Regular⟩)
    (hb8 : b8_stmts = [] ∨ b8_stmts = [.Validate (.Local t8) false])
    (hbb9 : func.blocks.get b9 = some ⟨b9_stmts, .Goto b1, .Regular⟩)
    (hb9 : b9_stmts = [.StorageDead t8] ∨ b9_stmts = [.Validate (.Local t4) false, .StorageDead t8])
    (hbb1 : func.blocks.get b1 = some ⟨
      [.Assign (.Local t3) (.UnOp (.Cast (.Transmute stdThinRawTy)) (.Load (.Local t4))),
       .Assign (.Local t2) (.Load (.Local t3)), .StorageDead t4, .StorageDead t3,
       .StorageLive t5, .Assign (.Local t5) (.Load (.Local t2)), .Assign (.Local t7) (.Constant (.Bool false) .Bool),
       .Assign (.Deref (.Load (.Local t5)) elemTy) (.Load (.Local (ln 1)))] ++
        (if retagDeref then [.Validate (.Deref (.Load (.Local t5)) elemTy) false] else []) ++
      [.StorageDead t5, .StorageLive t6, .Assign (.Local t6) (.Load (.Local t2)),
       .Assign (.Local (ln 0)) (.UnOp (.Cast (.Transmute boxTy)) (.Load (.Local t6)))] ++
        (if retagRet then [.Validate (.Local (ln 0)) false] else []) ++ [.StorageDead t6, .StorageDead t2], .Return, .Regular⟩)
    (layPtr emPtr : ThinPointer (BasicProvenance Unit))
    (hLayPtr : env.fn_ptrs.get layoutName = some layPtr) (hLayFrom : (env.fnFromPtr (.Ptr (layPtr.widen none))).run = .ret (.ok layoutFn))
    (hLayWf : Function.Wf T layoutFn env.prog) (hLayLoc : layoutFn.localsValidSize T = true) (hLayConv : func.calling_convention = layoutFn.calling_convention)
    (hLayRet : layoutFn.locals.get layoutFn.ret = some stdLayoutTy) (hLayArgs : layoutFn.args = [])
    (hEmPtr : env.fn_ptrs.get emName = some emPtr) (hEmFrom : (env.fnFromPtr (.Ptr (emPtr.widen none))).run = .ret (.ok emFn))
    (hEmWf : Function.Wf T emFn env.prog) (hEmLoc : emFn.localsValidSize T = true) (hEmConv : func.calling_convention = emFn.calling_convention)
    (hEmRet : emFn.locals.get emFn.ret = some stdThinRawTy) (hEmArgs : emFn.args = [c_em]) (hEmA0 : emFn.locals.get c_em = some stdLayoutTy) :
    live_fn_spec env TermPost layoutFn (fun args => iprop(⌜args = []⌝)) (fun rv => iprop(⌜rv = stdLayoutVal sz.bytes d⌝)) ∗
      live_fn_spec env TermPost emFn (fun args => iprop(⌜args = [(stdLayoutVal sz.bytes d, stdLayoutTy)]⌝))
        (fun rv => iprop(∃ (aid : AllocId) (ptr : ThinPointer (BasicProvenance Unit)),
          ⌜rv = .Ptr (ptr.widen none) ∧ ptr.addr > 0 ∧ al.isAligned ptr.addr = true ∧
            SpecInt.inBounds (ptr.addr + sz.bytes) .Unsigned (Target.ptrSize T) = true ∧
            SpecInt.inBounds ptr.addr .Unsigned (Target.ptrSize T) = true ∧ ptr.provenance = some (aid, ())⌝ ∗
          stackSlotTok T aid .Heap ptr.addr sz al ∗ live_place_pts_uninit T env { ptr := ptr.widen none, aligned := true } (.own 1) elemTy)) ⊢
      live_fn_spec env TermPost func
        (fun args => iprop(⌜args = [(inVal, elemTy)]⌝))
        (fun ret_val => iprop(∃ (aid : AllocId) (ptr : ThinPointer (BasicProvenance Unit)),
          ⌜ret_val = .Ptr (ptr.widen none) ∧ ptr.addr > 0 ∧ al.isAligned ptr.addr = true ∧
            SpecInt.inBounds (ptr.addr + sz.bytes) .Unsigned (Target.ptrSize T) = true ∧
            SpecInt.inBounds ptr.addr .Unsigned (Target.ptrSize T) = true ∧ ptr.provenance = some (aid, ())⌝ ∗
          stackSlotTok T aid .Heap ptr.addr sz al ∗ live_place_pts T env { ptr := ptr.widen none, aligned := true } (.own 1) inVal elemTy)) := by
  have ht2_ge := ht_ge t2 (by simp); have ht3_ge := ht_ge t3 (by simp); have ht4_ge := ht_ge t4 (by simp)
  have ht7_ge := ht_ge t7 (by simp); have ht8_ge := ht_ge t8 (by simp)
  have hne01 : ln 0 ≠ ln 1 := by decide
  have hne07 : ln 0 ≠ t7 := box_nodup_get_ne ht_nodup 0 7 (by simp) (by simp) (by decide); have hne17 : ln 1 ≠ t7 := box_nodup_get_ne ht_nodup 1 7 (by simp) (by simp) (by decide)
  have hne02 : ln 0 ≠ t2 := box_nodup_get_ne ht_nodup 0 2 (by simp) (by simp) (by decide); have hne12 : ln 1 ≠ t2 := box_nodup_get_ne ht_nodup 1 2 (by simp) (by simp) (by decide); have hne27 : t2 ≠ t7 := box_nodup_get_ne ht_nodup 2 7 (by simp) (by simp) (by decide)
  have hne03 : ln 0 ≠ t3 := box_nodup_get_ne ht_nodup 0 3 (by simp) (by simp) (by decide); have hne13 : ln 1 ≠ t3 := box_nodup_get_ne ht_nodup 1 3 (by simp) (by simp) (by decide); have hne23 : t2 ≠ t3 := box_nodup_get_ne ht_nodup 2 3 (by simp) (by simp) (by decide); have hne37 : t3 ≠ t7 := box_nodup_get_ne ht_nodup 3 7 (by simp) (by simp) (by decide)
  have hne04 : ln 0 ≠ t4 := box_nodup_get_ne ht_nodup 0 4 (by simp) (by simp) (by decide); have hne14 : ln 1 ≠ t4 := box_nodup_get_ne ht_nodup 1 4 (by simp) (by simp) (by decide); have hne24 : t2 ≠ t4 := box_nodup_get_ne ht_nodup 2 4 (by simp) (by simp) (by decide); have hne34 : t3 ≠ t4 := box_nodup_get_ne ht_nodup 3 4 (by simp) (by simp) (by decide); have hne47 : t4 ≠ t7 := box_nodup_get_ne ht_nodup 4 7 (by simp) (by simp) (by decide)
  have hne08 : ln 0 ≠ t8 := box_nodup_get_ne ht_nodup 0 8 (by simp) (by simp) (by decide); have hne18 : ln 1 ≠ t8 := box_nodup_get_ne ht_nodup 1 8 (by simp) (by simp) (by decide); have hne28 : t2 ≠ t8 := box_nodup_get_ne ht_nodup 2 8 (by simp) (by simp) (by decide); have hne38 : t3 ≠ t8 := box_nodup_get_ne ht_nodup 3 8 (by simp) (by simp) (by decide); have hne48 : t4 ≠ t8 := box_nodup_get_ne ht_nodup 4 8 (by simp) (by simp) (by decide); have hne78 : t7 ≠ t8 := box_nodup_get_ne ht_nodup 7 8 (by simp) (by simp) (by decide)
  have hne57 : t5 ≠ t7 := box_nodup_get_ne ht_nodup 5 7 (by simp) (by simp) (by decide); have hne67 : t6 ≠ t7 := box_nodup_get_ne ht_nodup 6 7 (by simp) (by simp) (by decide)
  have ht_nodup1 : [ln 0, ln 1, t2, t3, t4, t5, t6].Nodup := by
    have hsub : [ln 0, ln 1, t2, t3, t4, t5, t6].Sublist [ln 0, ln 1, t2, t3, t4, t5, t6, t7, t8] := by
      repeat first | exact List.Sublist.refl _ | apply List.Sublist.cons_cons | apply List.Sublist.cons
    exact ht_nodup.sublist hsub
  have hwf0 := (Function.wf_locals_get hwf hf0).1; have hwf1 := (Function.wf_locals_get hwf hf1).1
  have hwf_raw := (Function.wf_locals_get hwf hft2).1; have hwf_b := (Function.wf_locals_get hwf hft7).1; have hwf_lay := (Function.wf_locals_get hwf hft8).1
  have hno_raw : stdThinRawTy.hasNoSafePtrs = true := by simp [stdThinRawTy, Ty.hasNoSafePtrs, PtrType.safePointee]
  have hno_lay : stdLayoutTy.hasNoSafePtrs = true := stdLayoutTy_hasNoSafePtrs
  have hlay_box : boxTy.layout? T = some (.Sized (Target.ptrSize T) (Target.ptrAlign T)) := by rw [hbox]; exact box_ptr_layout?_none (.Box pointee) hmk
  have hlay_raw : stdThinRawTy.layout? T = some (.Sized (Target.ptrSize T) (Target.ptrAlign T)) := std_rawPtr_layout?_none T
  have hlay_b : Ty.Bool.layout? T = some (.Sized ⟨1⟩ ⟨0⟩) := rfl
  have hlay_lay : stdLayoutTy.layout? T = some (.Sized ⟨16⟩ ⟨3⟩) := stdLayoutTy_layout? T
  have hsz_b := ty_wf_layout_sized_validSize T env.prog .Bool _ _ hwf_b hlay_b
  have hsz_raw := ty_wf_layout_sized_validSize T env.prog stdThinRawTy _ _ hwf_raw hlay_raw
  have hsz_lay := ty_wf_layout_sized_validSize T env.prog stdLayoutTy _ _ hwf_lay hlay_lay
  have hcompat_lay : checkAbiCompatibility stdLayoutTy stdLayoutTy = .ret true := std_abi_self_layout
  have hcompat_raw : checkAbiCompatibility stdThinRawTy stdThinRawTy = .ret true := by rw [checkAbiCompatibility.eq_def]; rfl
  apply std_live_fn_spec_ctx_intro
  refine std_enter_fn_1 env TermPost func (ln 2) (ln 1) boxTy elemTy (Target.ptrSize T) sz (Target.ptrAlign T) al _ _ hargs (by rw [hret]; exact hf0) hf1
    (by rw [hret]; decide) (by decide) (by rw [hret]; exact hne01) hlay_box hlay_el ?_
  intro tid callers caller_fr nb ub caller_ret_ptr up fr_locals ret_ptr p1 id0 id1 v1 ty1 fr hlive hprov0 hprov1 _ _ _ _
  iintro ⟨⟨⟨#HlayFn, #HemFn⟩, %harg_eq⟩, Htok0, Hun0, Htok1, Hp1, HdstU, Hcont⟩
  injection harg_eq with hv1 _; injection hv1 with hv1_eq hty1_eq; subst v1; subst ty1; dsimp only [fr]; rw [hstart]; rw [hret] at hlive
  iapply (live_wp_validate_local_noSafePtrs hwide env TermPost tid (fun _ _ => iprop(False)) (callers ++ [caller_fr]) _ up _ (ln 1) true elemTy p1 inVal)
  { exact hbb0 }; { rfl }; { rfl }; { exact hf1 }; { exact hlive.get (by live_mem) }; { exact hwf1 }; { exact hno_el }
  inext; isplitl [Hp1]; { iexact Hp1 }; iintro Hp1
  std_sl_hl hlive pt7 id7 hprov7 Htok7 Hun7 at t7 with hbb0, hft7, hsz_b
  iapply (std_live_wp_assign_const_bool_uninit hwide env TermPost tid (fun _ _ => iprop(False)) (callers ++ [caller_fr]) _ up _ t7 false pt7)
  { exact hbb0 }; { rfl }; { rfl }; { exact hft7 }; { exact hlive.get (by live_mem) }; { exact hwf_b }
  inext; isplitl [Hun7]; { iexact Hun7 }; iintro Hpt7; dsimp only
  iapply (std_live_wp_assign_const_bool hwide env TermPost tid (fun _ _ => iprop(False)) (callers ++ [caller_fr]) _ up _ t7 true (.Bool false) pt7)
  { exact hbb0 }; { rfl }; { rfl }; { exact hft7 }; { exact hlive.get (by live_mem) }; { exact hwf_b }
  inext; isplitl [Hpt7]; { iexact Hpt7 }; iintro Hpt7; dsimp only
  std_sl_hl hlive pt2 id2 hprov2 Htok2 Hun2 at t2 with hbb0, hft2, hsz_raw
  std_sl_hl hlive pt3 id3 hprov3 Htok3 Hun3 at t3 with hbb0, hft3, hsz_raw
  std_sl_hl hlive pt4 id4 hprov4 Htok4 Hun4 at t4 with hbb0, hft4, hsz_raw
  std_sl_hl hlive pt8 id8 hprov8 Htok8 Hun8 at t8 with hbb0, hft8, hsz_lay
  iapply (std_live_wp_call_0 hwide env TermPost tid (fun _ _ => iprop(False)) (callers ++ [caller_fr]) _ up _ layoutName stdFnPtrTy func.calling_convention t8 b8 layoutUb layoutFn layPtr pt8 stdLayoutTy (fun args => iprop(⌜args = []⌝)) (fun rv => iprop(⌜rv = stdLayoutVal sz.bytes d⌝)))
  { exact hbb0 }; { rfl }; { rfl }; { exact hft8 }; { exact hlive.get (by live_mem) }; { exact hLayPtr }; { exact hLayFrom }; { exact hLayWf }; { exact hLayLoc }; { exact hLayConv }; { exact hLayRet }; { exact hcompat_lay }; { exact hLayArgs }; { iintro _; ipureintro; rfl }
  inext; isplitl [Hun8]; { iexact Hun8 }; isplitr; { iexact HlayFn }; iintro %rv_l %hrv_l _ Hpt8; subst hrv_l; dsimp only [StackFrame.jumpToBlock]
  have hb8_step :
      live_place_pts T env { ptr := pt8.widen none, aligned := true } (.own 1) (stdLayoutVal sz.bytes d) stdLayoutTy -∗
        (live_place_pts T env { ptr := pt8.widen none, aligned := true } (.own 1) (stdLayoutVal sz.bytes d) stdLayoutTy -∗
          cfg_region_wp env TermPost tid (fun _ _ => iprop(False))
            { stack := (callers ++ [caller_fr]) ++ [⟨func, (((((fr_locals.insertOnly t7 pt7).insertOnly t2 pt2).insertOnly t3 pt3).insertOnly t4 pt4).insertOnly t8 pt8), .BackToCaller (some nb) ub caller_ret_ptr, b8, (b8_stmts.length : Int), ()⟩], state := .Enabled, unwind_payloads := up }) -∗
        cfg_region_wp env TermPost tid (fun _ _ => iprop(False))
          { stack := (callers ++ [caller_fr]) ++ [⟨func, (((((fr_locals.insertOnly t7 pt7).insertOnly t2 pt2).insertOnly t3 pt3).insertOnly t4 pt4).insertOnly t8 pt8), .BackToCaller (some nb) ub caller_ret_ptr, b8, 0, ()⟩], state := .Enabled, unwind_payloads := up } := by
    iintro Hpt8 Hk; rcases hb8 with rfl | rfl
    · rw [show (0 : Int) = ↑([] : List Statement).length from rfl]; iapply Hk $$ Hpt8
    · iapply (live_wp_validate_local_noSafePtrs hwide env TermPost tid (fun _ _ => iprop(False)) (callers ++ [caller_fr]) _ up _ t8 false stdLayoutTy pt8 (stdLayoutVal sz.bytes d))
      { exact hbb8 }; { rfl }; { rfl }; { exact hft8 }; { exact hlive.get (by live_mem) }; { exact hwf_lay }; { exact hno_lay }
      inext; isplitl [Hpt8]; { iexact Hpt8 }; iintro Hpt8; rw [show (0 + 1 : Int) = ↑([Statement.Validate (.Local t8) false] : List Statement).length from rfl]; iapply Hk $$ Hpt8
  iapply hb8_step $$ Hpt8; iintro Hpt8
  let emPost : MrValue → IProp GF := fun rv => iprop(∃ (aid : AllocId) (ptr : ThinPointer (BasicProvenance Unit)),
    ⌜rv = .Ptr (ptr.widen none) ∧ ptr.addr > 0 ∧ al.isAligned ptr.addr = true ∧
      SpecInt.inBounds (ptr.addr + sz.bytes) .Unsigned (Target.ptrSize T) = true ∧
      SpecInt.inBounds ptr.addr .Unsigned (Target.ptrSize T) = true ∧ ptr.provenance = some (aid, ())⌝ ∗
    stackSlotTok T aid .Heap ptr.addr sz al ∗ live_place_pts_uninit T env { ptr := ptr.widen none, aligned := true } (.own 1) elemTy)
  iapply (box_step_call_1_byValue_local hwide env TermPost tid (fun _ _ => iprop(False)) (callers ++ [caller_fr]) _ up _ emName stdFnPtrTy func.calling_convention t8 t4 b9 emUb emFn emPtr pt8 pt4 stdLayoutTy stdLayoutTy stdThinRawTy c_em (stdLayoutVal sz.bytes d) (fun args => iprop(⌜args = [(stdLayoutVal sz.bytes d, stdLayoutTy)]⌝)) emPost)
  { exact hbb8 }; { rcases hb8 with rfl | rfl <;> rfl }; { rfl }; { exact hft8 }; { exact hlive.get (by live_mem) }; { exact hwf_lay }; { exact hno_lay }; { exact hft4 }; { exact hlive.get (by live_mem) }; { exact hEmPtr }; { exact hEmFrom }; { exact hEmWf }; { exact hEmLoc }; { exact hEmConv }; { exact hEmRet }; { exact hcompat_raw }; { exact hEmArgs }; { exact hEmA0 }; { exact hcompat_lay }
  inext; isplitl [Hun4]; { iexact Hun4 }; isplitl [Hpt8]; { iexact Hpt8 }; isplitr; { ipureintro; rfl }; isplitr; { iexact HemFn }
  iintro %rv_em ⟨%aid, %ptr, %⟨hrv_em, hptr_pos, hptr_al, hptr_end, hptr_inb, hptr_prov⟩, Htok_heap, Hun_heap⟩ _ Hpt4 Hpt8; subst hrv_em; dsimp only [StackFrame.jumpToBlock]
  rcases hb9 with rfl | rfl
  · std_sd_hb hlive Htok8 Hpt8 at t8 with hbb9, hft8
    std_goto_hb hbb9; dsimp only [StackFrame.jumpToBlock]
    iapply (boxNew_exchangeMalloc_b1_tail hwide env TermPost func t2 t3 t4 t5 t6 t7 b1 nb ub boxTy elemTy pointee retagDeref retagRet sz al inVal tid callers caller_fr up caller_ret_ptr ret_ptr p1 pt2 pt3 pt4 pt7 ptr id0 id1 id2 id3 id4 id7 aid _ hbox hmk hlay_pt hinh hsz_inb hlay_el hno_el hwf hret (by intro t ht; simp at ht; rcases ht with rfl | rfl | rfl | rfl | rfl | rfl <;> simp [*]) ht_nodup1 hne07 hne17 hne27 hne37 hne47 hne57 hne67 hf0 hf1 hft2 hft3 hft4 hft5 hft6 hft7 hprov0 hprov1 hprov2 hprov3 hprov4 hprov7 hptr_pos hptr_al hptr_inb hptr_end hptr_prov hbb1 hlive)
    iframe Htok0 Hun0 Htok1 Hp1 Htok2 Hun2 Htok3 Hun3 Htok4 Hpt4 Htok7 Hpt7 Htok_heap Hun_heap HdstU Hcont
  · iapply (live_wp_validate_local_noSafePtrs hwide env TermPost tid (fun _ _ => iprop(False)) (callers ++ [caller_fr]) _ up _ t4 false stdThinRawTy pt4 (.Ptr (ptr.widen none)))
    { exact hbb9 }; { rfl }; { rfl }; { exact hft4 }; { exact hlive.get (by live_mem) }; { exact hwf_raw }; { exact hno_raw }
    inext; isplitl [Hpt4]; { iexact Hpt4 }; iintro Hpt4; dsimp only
    obtain ⟨locs', hrem', hlive'⟩ := hlive.remove (loc := t8) ht8_ge (by live_mem)
    rw [std_removeLocal_cons_eq, std_removeLocal_cons_ne hne48, std_removeLocal_cons_ne hne38, std_removeLocal_cons_ne hne28, std_removeLocal_cons_ne hne78, std_removeLocal_cons_ne hne08, std_removeLocal_cons_ne hne18, std_removeLocal_nil] at hlive'
    iapply (live_wp_storageDead (loc := t8) (locals' := locs')); { exact hbb9 }; { rfl }; { rfl }; { exact hft8 }; { exact hlay_lay }; { exact hrem' }; { exact hprov8 }
    inext; isplitl [Htok8]; { iexact Htok8 }; isplitl [Hpt8]; { iexact Hpt8 }; dsimp only
    std_goto_hb hbb9; dsimp only [StackFrame.jumpToBlock]
    iapply (boxNew_exchangeMalloc_b1_tail hwide env TermPost func t2 t3 t4 t5 t6 t7 b1 nb ub boxTy elemTy pointee retagDeref retagRet sz al inVal tid callers caller_fr up caller_ret_ptr ret_ptr p1 pt2 pt3 pt4 pt7 ptr id0 id1 id2 id3 id4 id7 aid _ hbox hmk hlay_pt hinh hsz_inb hlay_el hno_el hwf hret (by intro t ht; simp at ht; rcases ht with rfl | rfl | rfl | rfl | rfl | rfl <;> simp [*]) ht_nodup1 hne07 hne17 hne27 hne37 hne47 hne57 hne67 hf0 hf1 hft2 hft3 hft4 hft5 hft6 hft7 hprov0 hprov1 hprov2 hprov3 hprov4 hprov7 hptr_pos hptr_al hptr_inb hptr_end hptr_prov hbb1 hlive')
    iframe Htok0 Hun0 Htok1 Hp1 Htok2 Hun2 Htok3 Hun3 Htok4 Hpt4 Htok7 Hpt7 Htok_heap Hun_heap HdstU Hcont

private theorem boxNew_alloc_b8_tail {T : Type} [Target T] (hwide : Target.WidePtrWf T)
    {hlc : HasLC} {GF : BundledGFunctors} [InvGS_gen hlc GF] [BasicMemGS T GF] [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF]
    (env : GlobalEnv (BasicMem T)) (TermPost : TerminationInfo → IProp GF) (func writeFn fromFn : Function)
    (writeName fromName : FnName) (t2 t3 t7 t8 t11 t12 t13 t14 t15 c_w0 c_w1 c_fr : LocalName)
    (b8 b10 b14 b19 b21 nb : BbName) (ub writeUb fromUb : Option BbName) (b19_stmts b21_stmts : List Statement)
    (boxTy elemTy : Ty) (pointee : PointeeInfo) (sz : Size) (al : Align) (d : Int) (inVal : MrValue)
    (tid : ThreadId) (callers : SpecList (StackFrame (BasicMem T))) (caller_fr : StackFrame (BasicMem T))
    (up : SpecList (ThinPointer (BasicProvenance Unit)))
    (caller_ret_ptr ret_ptr p1 pt2 pt3 pt7 pt8 pt15 ptr writePtr fromPtr : ThinPointer (BasicProvenance Unit))
    (id0 id1 id2 id3 id7 id8 id15 aid : AllocId) (b8_locs : SpecMap LocalName (ThinPointer (BasicProvenance Unit)))
    (hbox : boxTy = stdBoxTy pointee) (hmk : pointee.layout.metaKind = .None)
    (hlay_pt : pointee.layout = .Sized sz al) (hlay_el : elemTy.layout? T = some (.Sized sz al))
    (hno_el : elemTy.hasNoSafePtrs = true) (hcompat_el : checkAbiCompatibility elemTy elemTy = .ret true)
    (hwf : func.Wf T env.prog) (hret : func.ret = ln 0)
    (ht_ge : ∀ t ∈ [t2, t3, t7, t8, t11, t12, t13, t14], compare (ln 2) t ≠ .gt)
    (ht_nodup : [ln 0, ln 1, t2, t3, t7, t8, t11, t12, t13, t14].Nodup)
    (hne0_15 : ln 0 ≠ t15) (_hne1_15 : ln 1 ≠ t15) (hne2_15 : t2 ≠ t15) (hne3_15 : t3 ≠ t15)
    (hne7_15 : t7 ≠ t15) (hne8_15 : t8 ≠ t15) (hne11_15 : t11 ≠ t15) (hne12_15 : t12 ≠ t15) (hne13_15 : t13 ≠ t15) (hne14_15 : t14 ≠ t15)
    (hf0 : func.locals.get (ln 0) = some boxTy) (hf1 : func.locals.get (ln 1) = some elemTy)
    (hft2 : func.locals.get t2 = some stdLayoutTy) (hft3 : func.locals.get t3 = some stdThinRawTy)
    (hft7 : func.locals.get t7 = some .Bool) (hft8 : func.locals.get t8 = some stdThinRawTy)
    (hft11 : func.locals.get t11 = some unitTy) (hft12 : func.locals.get t12 = some stdThinRawTy)
    (hft13 : func.locals.get t13 = some elemTy) (hft14 : func.locals.get t14 = some stdThinRawTy) (hft15 : func.locals.get t15 = some .Bool)
    (hprov0 : ret_ptr.provenance = some (id0, ())) (hprov1 : p1.provenance = some (id1, ()))
    (hprov2 : pt2.provenance = some (id2, ())) (hprov3 : pt3.provenance = some (id3, ()))
    (hprov7 : pt7.provenance = some (id7, ())) (hprov8 : pt8.provenance = some (id8, ()))
    (hprov15 : pt15.provenance = some (id15, ()))
    (hptr_pos : ptr.addr > 0) (hptr_al : al.isAligned ptr.addr = true)
    (hptr_inb : SpecInt.inBounds ptr.addr .Unsigned (Target.ptrSize T) = true)
    (hptr_end : SpecInt.inBounds (ptr.addr + sz.bytes) .Unsigned (Target.ptrSize T) = true)
    (hptr_prov : ptr.provenance = some (aid, ()))
    (hbb8 : func.blocks.get b8 = some ⟨
      [.StorageDead t8, .StorageDead t7, .StorageLive t11, .StorageLive t12, .Assign (.Local t12) (.Load (.Local t3)),
       .StorageLive t13, .Assign (.Local t15) (.Constant (.Bool false) .Bool), .Assign (.Local t13) (.Load (.Local (ln 1)))],
      .Call (.Constant (.FnPointer writeName) stdFnPtrTy) func.calling_convention
        [.InPlace (.Local t12), .InPlace (.Local t13)] (.Local t11) (some b19) writeUb, .Regular⟩)
    (hbb19 : func.blocks.get b19 = some ⟨b19_stmts, .Goto b10, .Regular⟩)
    (hb19 : b19_stmts = [] ∨ b19_stmts = [.Validate (.Local t11) false])
    (hbb10 : func.blocks.get b10 = some ⟨
      [.StorageDead t13, .StorageDead t12, .StorageDead t11, .StorageLive t14, .Assign (.Local t14) (.Load (.Local t3))],
      .Call (.Constant (.FnPointer fromName) stdFnPtrTy) func.calling_convention
        [.InPlace (.Local t14)] (.Local (ln 0)) (some b21) fromUb, .Regular⟩)
    (hbb21 : func.blocks.get b21 = some ⟨b21_stmts, .Goto b14, .Regular⟩)
    (hb21 : b21_stmts = [] ∨ b21_stmts = [.Validate (.Local (ln 0)) false])
    (hbb14 : func.blocks.get b14 = some ⟨[.StorageDead t14, .StorageDead t3, .StorageDead t2], .Return, .Regular⟩)
    (hWPtr : env.fn_ptrs.get writeName = some writePtr) (hWFrom : (env.fnFromPtr (.Ptr (writePtr.widen none))).run = .ret (.ok writeFn))
    (hWWf : Function.Wf T writeFn env.prog) (hWLoc : writeFn.localsValidSize T = true) (hWConv : func.calling_convention = writeFn.calling_convention)
    (hWRet : writeFn.locals.get writeFn.ret = some unitTy) (hWArgs : writeFn.args = [c_w0, c_w1])
    (hWA0 : writeFn.locals.get c_w0 = some stdThinRawTy) (hWA1 : writeFn.locals.get c_w1 = some elemTy)
    (hFPtr : env.fn_ptrs.get fromName = some fromPtr) (hFFrom : (env.fnFromPtr (.Ptr (fromPtr.widen none))).run = .ret (.ok fromFn))
    (hFWf : Function.Wf T fromFn env.prog) (hFLoc : fromFn.localsValidSize T = true) (hFConv : func.calling_convention = fromFn.calling_convention)
    (hFRet : fromFn.locals.get fromFn.ret = some boxTy) (hFArgs : fromFn.args = [c_fr]) (hFA0 : fromFn.locals.get c_fr = some stdThinRawTy)
    (hlive : LiveLocals (ln 2) b8_locs [(t8, pt8), (t7, pt7), (t3, pt3), (t2, pt2), (t15, pt15), (ln 0, ret_ptr), (ln 1, p1)]) :
    let Post_bn : MrValue → IProp GF := fun ret_val => iprop(∃ (aid' : AllocId) (ptr' : ThinPointer (BasicProvenance Unit)),
      ⌜ret_val = .Ptr (ptr'.widen none) ∧ ptr'.addr > 0 ∧ al.isAligned ptr'.addr = true ∧
        SpecInt.inBounds (ptr'.addr + sz.bytes) .Unsigned (Target.ptrSize T) = true ∧
        SpecInt.inBounds ptr'.addr .Unsigned (Target.ptrSize T) = true ∧ ptr'.provenance = some (aid', ())⌝ ∗
      stackSlotTok T aid' .Heap ptr'.addr sz al ∗ live_place_pts T env { ptr := ptr'.widen none, aligned := true } (.own 1) inVal elemTy);
    (live_fn_spec env TermPost writeFn
        (fun args => iprop(⌜args = [(.Ptr (ptr.widen none), stdThinRawTy), (inVal, elemTy)] ∧ al.isAligned ptr.addr = true⌝ ∗
          live_place_pts_uninit T env { ptr := ptr.widen none, aligned := true } (.own 1) elemTy))
        (fun rv => iprop(⌜rv = unitValue⌝ ∗ live_place_pts T env { ptr := ptr.widen none, aligned := true } (.own 1) inVal elemTy)) ∗
      live_fn_spec env TermPost fromFn
        (fun args => iprop(⌜args = [(.Ptr (ptr.widen none), stdThinRawTy)] ∧ SpecInt.inBounds ptr.addr .Unsigned (Target.ptrSize T) = true ∧ ptr.addr ≠ 0⌝ ∗
          live_place_pts T env { ptr := ptr.widen none, aligned := true } (.own 1) inVal elemTy ∗ live_place_inbounds T { ptr := ptr.widen none, aligned := true } sz))
        (fun rv => iprop(⌜rv = .Ptr (ptr.widen none)⌝ ∗
          live_place_pts T env { ptr := ptr.widen none, aligned := true } (.own 1) inVal elemTy ∗ live_place_inbounds T { ptr := ptr.widen none, aligned := true } sz)) ∗
      stackSlotTok T id0 .Stack ret_ptr.addr (Target.ptrSize T) (Target.ptrAlign T) ∗ live_place_pts_uninit T env { ptr := ret_ptr.widen none, aligned := true } (.own 1) boxTy ∗
      stackSlotTok T id1 .Stack p1.addr sz al ∗ live_place_pts T env { ptr := p1.widen none, aligned := true } (.own 1) inVal elemTy ∗
      stackSlotTok T id2 .Stack pt2.addr ⟨16⟩ ⟨3⟩ ∗ live_place_pts T env { ptr := pt2.widen none, aligned := true } (.own 1) (stdLayoutVal sz.bytes d) stdLayoutTy ∗
      stackSlotTok T id3 .Stack pt3.addr (Target.ptrSize T) (Target.ptrAlign T) ∗ live_place_pts T env { ptr := pt3.widen none, aligned := true } (.own 1) (.Ptr (ptr.widen none)) stdThinRawTy ∗
      stackSlotTok T id7 .Stack pt7.addr ⟨1⟩ ⟨0⟩ ∗ live_place_pts T env { ptr := pt7.widen none, aligned := true } (.own 1) (.Bool false) .Bool ∗
      stackSlotTok T id8 .Stack pt8.addr (Target.ptrSize T) (Target.ptrAlign T) ∗ live_place_pts_uninit T env { ptr := pt8.widen none, aligned := true } (.own 1) stdThinRawTy ∗
      stackSlotTok T id15 .Stack pt15.addr ⟨1⟩ ⟨0⟩ ∗ live_place_pts T env { ptr := pt15.widen none, aligned := true } (.own 1) (.Bool true) .Bool ∗
      stackSlotTok T aid .Heap ptr.addr sz al ∗ live_place_pts_uninit T env { ptr := ptr.widen none, aligned := true } (.own 1) elemTy ∗
      live_place_pts_uninit T env { ptr := caller_ret_ptr.widen none, aligned := true } (.own 1) boxTy ∗
      (∀ rv caller_th', ⌜({ stack := callers ++ [caller_fr], state := .Enabled, unwind_payloads := up } : Thread (BasicMem T)).jumpToBlock nb = .ret caller_th'⌝ -∗
        Post_bn rv -∗ live_place_pts T env { ptr := caller_ret_ptr.widen none, aligned := true } (.own 1) rv boxTy -∗ threadWP env TermPost tid caller_th')) ⊢
      cfg_region_wp env TermPost tid (fun _ _ => iprop(False)) { stack := (callers ++ [caller_fr]) ++ [⟨func, b8_locs, .BackToCaller (some nb) ub caller_ret_ptr, b8, 0, ()⟩], state := .Enabled, unwind_payloads := up } := by
  intro Post_bn
  have ht2_ge := ht_ge t2 (by simp); have ht3_ge := ht_ge t3 (by simp); have ht7_ge := ht_ge t7 (by simp); have ht8_ge := ht_ge t8 (by simp)
  have ht11_ge := ht_ge t11 (by simp); have ht12_ge := ht_ge t12 (by simp); have ht13_ge := ht_ge t13 (by simp); have ht14_ge := ht_ge t14 (by simp)
  have hne01 : ln 0 ≠ ln 1 := by decide
  have hne02 : ln 0 ≠ t2 := box_nodup_get_ne ht_nodup 0 2 (by simp) (by simp) (by decide); have hne12 : ln 1 ≠ t2 := box_nodup_get_ne ht_nodup 1 2 (by simp) (by simp) (by decide)
  have hne03 : ln 0 ≠ t3 := box_nodup_get_ne ht_nodup 0 3 (by simp) (by simp) (by decide); have hne13 : ln 1 ≠ t3 := box_nodup_get_ne ht_nodup 1 3 (by simp) (by simp) (by decide); have hne23 : t2 ≠ t3 := box_nodup_get_ne ht_nodup 2 3 (by simp) (by simp) (by decide)
  have hne07 : ln 0 ≠ t7 := box_nodup_get_ne ht_nodup 0 4 (by simp) (by simp) (by decide); have hne17 : ln 1 ≠ t7 := box_nodup_get_ne ht_nodup 1 4 (by simp) (by simp) (by decide); have hne27 : t2 ≠ t7 := box_nodup_get_ne ht_nodup 2 4 (by simp) (by simp) (by decide); have hne37 : t3 ≠ t7 := box_nodup_get_ne ht_nodup 3 4 (by simp) (by simp) (by decide)
  have hne08 : ln 0 ≠ t8 := box_nodup_get_ne ht_nodup 0 5 (by simp) (by simp) (by decide); have hne18 : ln 1 ≠ t8 := box_nodup_get_ne ht_nodup 1 5 (by simp) (by simp) (by decide); have hne28 : t2 ≠ t8 := box_nodup_get_ne ht_nodup 2 5 (by simp) (by simp) (by decide); have hne38 : t3 ≠ t8 := box_nodup_get_ne ht_nodup 3 5 (by simp) (by simp) (by decide); have hne78 : t7 ≠ t8 := box_nodup_get_ne ht_nodup 4 5 (by simp) (by simp) (by decide)
  have hne0_11 : ln 0 ≠ t11 := box_nodup_get_ne ht_nodup 0 6 (by simp) (by simp) (by decide); have hne1_11 : ln 1 ≠ t11 := box_nodup_get_ne ht_nodup 1 6 (by simp) (by simp) (by decide); have hne2_11 : t2 ≠ t11 := box_nodup_get_ne ht_nodup 2 6 (by simp) (by simp) (by decide); have hne3_11 : t3 ≠ t11 := box_nodup_get_ne ht_nodup 3 6 (by simp) (by simp) (by decide)
  have hne0_12 : ln 0 ≠ t12 := box_nodup_get_ne ht_nodup 0 7 (by simp) (by simp) (by decide); have hne1_12 : ln 1 ≠ t12 := box_nodup_get_ne ht_nodup 1 7 (by simp) (by simp) (by decide); have hne2_12 : t2 ≠ t12 := box_nodup_get_ne ht_nodup 2 7 (by simp) (by simp) (by decide); have hne3_12 : t3 ≠ t12 := box_nodup_get_ne ht_nodup 3 7 (by simp) (by simp) (by decide); have hne11_12 : t11 ≠ t12 := box_nodup_get_ne ht_nodup 6 7 (by simp) (by simp) (by decide)
  have hne0_13 : ln 0 ≠ t13 := box_nodup_get_ne ht_nodup 0 8 (by simp) (by simp) (by decide); have hne1_13 : ln 1 ≠ t13 := box_nodup_get_ne ht_nodup 1 8 (by simp) (by simp) (by decide); have hne2_13 : t2 ≠ t13 := box_nodup_get_ne ht_nodup 2 8 (by simp) (by simp) (by decide); have hne3_13 : t3 ≠ t13 := box_nodup_get_ne ht_nodup 3 8 (by simp) (by simp) (by decide); have hne11_13 : t11 ≠ t13 := box_nodup_get_ne ht_nodup 6 8 (by simp) (by simp) (by decide); have hne12_13 : t12 ≠ t13 := box_nodup_get_ne ht_nodup 7 8 (by simp) (by simp) (by decide)
  have hne0_14 : ln 0 ≠ t14 := box_nodup_get_ne ht_nodup 0 9 (by simp) (by simp) (by decide); have hne1_14 : ln 1 ≠ t14 := box_nodup_get_ne ht_nodup 1 9 (by simp) (by simp) (by decide); have hne2_14 : t2 ≠ t14 := box_nodup_get_ne ht_nodup 2 9 (by simp) (by simp) (by decide); have hne3_14 : t3 ≠ t14 := box_nodup_get_ne ht_nodup 3 9 (by simp) (by simp) (by decide)
  have hwf0 := (Function.wf_locals_get hwf hf0).1; have hwf1 := (Function.wf_locals_get hwf hf1).1
  have hwf_raw := (Function.wf_locals_get hwf hft3).1; have hwf_b := (Function.wf_locals_get hwf hft7).1; have hwf_u := (Function.wf_locals_get hwf hft11).1
  have hno_raw : stdThinRawTy.hasNoSafePtrs = true := by simp [stdThinRawTy, Ty.hasNoSafePtrs, PtrType.safePointee]
  have hno_u : unitTy.hasNoSafePtrs = true := by simp [unitTy, Ty.hasNoSafePtrs, Ty.hasNoSafePtrsFields.eq_def]
  have hlay_box : boxTy.layout? T = some (.Sized (Target.ptrSize T) (Target.ptrAlign T)) := by rw [hbox]; exact box_ptr_layout?_none (.Box pointee) hmk
  have hlay_raw : stdThinRawTy.layout? T = some (.Sized (Target.ptrSize T) (Target.ptrAlign T)) := std_rawPtr_layout?_none T
  have hlay_lay : stdLayoutTy.layout? T = some (.Sized ⟨16⟩ ⟨3⟩) := stdLayoutTy_layout? T
  have hlay_b : Ty.Bool.layout? T = some (.Sized ⟨1⟩ ⟨0⟩) := rfl
  have hlay_u : unitTy.layout? T = some (.Sized Size.ZERO Align.ONE) := box_unitTy_layout? T
  have hsz_raw := ty_wf_layout_sized_validSize T env.prog stdThinRawTy _ _ hwf_raw hlay_raw
  have hsz_u := ty_wf_layout_sized_validSize T env.prog unitTy _ _ hwf_u hlay_u
  have hsz_el := ty_wf_layout_sized_validSize T env.prog elemTy _ _ hwf1 hlay_el
  have hrl0 : func.locals.get func.ret = some boxTy := by rw [hret]; exact hf0
  have hcompat_raw : checkAbiCompatibility stdThinRawTy stdThinRawTy = .ret true := by rw [checkAbiCompatibility.eq_def]; rfl
  have hcompat_box : checkAbiCompatibility boxTy boxTy = .ret true := by rw [hbox, stdBoxTy, checkAbiCompatibility.eq_def]; simp [PtrType.metaKind, hmk]; rfl
  iintro ⟨#HwFn, #HfFn, Htok0, Hun0, Htok1, Hp1, Htok2, Hpt2, Htok3, Hpt3, Htok7, Hpt7, Htok8, Hun8, Htok15, Hpt15, Htok_heap, Hun_heap, HdstU, Hcont⟩
  have hst_inb := stackSlotTok_to_live_place_inbounds (GF := GF) aid .Heap ptr.addr sz al
  have hpl_heap : ({ ptr := ({ addr := ptr.addr, provenance := some (aid, ()) } : ThinPointer (BasicProvenance Unit)).widen none, aligned := true } : MrPlace) = { ptr := ptr.widen none, aligned := true } := by cases ptr; cases hptr_prov; rfl
  rw [hpl_heap] at hst_inb; icases hst_inb $$ Htok_heap with ⟨Htok_heap, #Hinb_heap⟩
  std_sd_un_hb hlive Htok8 Hun8 at t8 with hbb8, hft8
  std_sd_hb hlive Htok7 Hpt7 at t7 with hbb8, hft7
  std_sl_hl hlive pt11 id11 hprov11 Htok11 Hun11 at t11 with hbb8, hft11, hsz_u
  std_sl_hl hlive pt12 id12 hprov12 Htok12 Hun12 at t12 with hbb8, hft12, hsz_raw
  std_load_un_hb hwide hlive Hun12 Hpt3 Hpt12 with hbb8, hft12, hft3, hwf_raw, hno_raw
  std_sl_hl hlive pt13 id13 hprov13 Htok13 Hun13 at t13 with hbb8, hft13, hsz_el
  iapply (std_live_wp_assign_const_bool hwide env TermPost tid (fun _ _ => iprop(False)) (callers ++ [caller_fr]) _ up _ t15 false (.Bool true) pt15)
  { exact hbb8 }; { rfl }; { rfl }; { exact hft15 }; { exact hlive.get (by live_mem) }; { exact hwf_b }
  inext; isplitl [Hpt15]; { iexact Hpt15 }; iintro Hpt15; dsimp only
  std_load_un_hb hwide hlive Hun13 Hp1 Hpt13 with hbb8, hft13, hf1, hwf1, hno_el
  iapply (std_live_wp_call_2 hwide env TermPost tid (fun _ _ => iprop(False)) (callers ++ [caller_fr]) _ up _ writeName stdFnPtrTy func.calling_convention t12 t13 t11 b19 writeUb writeFn writePtr pt12 pt13 pt11 stdThinRawTy elemTy stdThinRawTy elemTy unitTy c_w0 c_w1 (.Ptr (ptr.widen none)) inVal
    (fun args => iprop(⌜args = [(.Ptr (ptr.widen none), stdThinRawTy), (inVal, elemTy)] ∧ al.isAligned ptr.addr = true⌝ ∗ live_place_pts_uninit T env { ptr := ptr.widen none, aligned := true } (.own 1) elemTy))
    (fun rv => iprop(⌜rv = unitValue⌝ ∗ live_place_pts T env { ptr := ptr.widen none, aligned := true } (.own 1) inVal elemTy)))
  { exact hbb8 }; { rfl }; { rfl }; { exact hft12 }; { exact hlive.get (by live_mem) }; { exact hwf_raw }; { exact hno_raw }; { exact hft13 }; { exact hlive.get (by live_mem) }; { exact hwf1 }; { exact hno_el }; { exact hft11 }; { exact hlive.get (by live_mem) }
  { exact hWPtr }; { exact hWFrom }; { exact hWWf }; { exact hWLoc }; { exact hWConv }; { exact hWRet }; { exact std_abi_self_unit }; { exact hWArgs }; { exact hWA0 }; { exact hWA1 }; { exact hcompat_raw }; { exact hcompat_el }
  inext; isplitl [Hun11]; { iexact Hun11 }; isplitl [Hpt12]; { iexact Hpt12 }; isplitl [Hpt13]; { iexact Hpt13 }; isplitl [Hun_heap]; { isplitr; { ipureintro; exact ⟨rfl, hptr_al⟩ }; iexact Hun_heap }; isplitr; { iexact HwFn }
  iintro %rv_w ⟨%hrv_w, Hp_heap⟩ _ Hpt11 Hun12' Hun13'; subst hrv_w; dsimp only [StackFrame.jumpToBlock]
  iapply (box_step_opt_validate_noSafe_goto hwide env TermPost tid (fun _ _ => iprop(False)) (callers ++ [caller_fr]) func _ _ up b19 b10 b19_stmts t11 unitTy pt11 unitValue hbb19 hb19 hft11 (hlive.get (by live_mem)) hwf_u hno_u)
  inext; isplitl [Hpt11]; { iexact Hpt11 }; iintro Hpt11
  std_sd_un_hb hlive Htok13 Hun13' at t13 with hbb10, hft13
  std_sd_un_hb hlive Htok12 Hun12' at t12 with hbb10, hft12
  std_sd_hb hlive Htok11 Hpt11 at t11 with hbb10, hft11
  std_sl_hl hlive pt14 id14 hprov14 Htok14 Hun14 at t14 with hbb10, hft14, hsz_raw
  std_load_un_hb hwide hlive Hun14 Hpt3 Hpt14 with hbb10, hft14, hft3, hwf_raw, hno_raw
  let D_box : IProp GF := iprop(live_place_pts T env { ptr := ptr.widen none, aligned := true } (.own 1) inVal elemTy ∗ live_place_inbounds T { ptr := ptr.widen none, aligned := true } sz)
  iapply (std_live_wp_call_1 hwide env TermPost tid (fun _ _ => iprop(False)) (callers ++ [caller_fr]) _ up _ fromName stdFnPtrTy func.calling_convention t14 (ln 0) b21 fromUb fromFn fromPtr pt14 ret_ptr stdThinRawTy stdThinRawTy boxTy c_fr (.Ptr (ptr.widen none))
    (fun args => iprop(⌜args = [(.Ptr (ptr.widen none), stdThinRawTy)] ∧ SpecInt.inBounds ptr.addr .Unsigned (Target.ptrSize T) = true ∧ ptr.addr ≠ 0⌝ ∗ D_box))
    (fun rv => iprop(⌜rv = .Ptr (ptr.widen none)⌝ ∗ D_box)))
  { exact hbb10 }; { rfl }; { rfl }; { exact hft14 }; { exact hlive.get (by live_mem) }; { exact hwf_raw }; { exact hno_raw }; { exact hf0 }; { exact hlive.get (by live_mem) }
  { exact hFPtr }; { exact hFFrom }; { exact hFWf }; { exact hFLoc }; { exact hFConv }; { exact hFRet }; { exact hcompat_box }; { exact hFArgs }; { exact hFA0 }; { exact hcompat_raw }
  inext; isplitl [Hun0]; { iexact Hun0 }; isplitl [Hpt14]; { iexact Hpt14 }; isplitl [Hp_heap]; { isplitr; { ipureintro; exact ⟨rfl, hptr_inb, Int.ne_of_gt hptr_pos⟩ }; isplitl [Hp_heap]; { iexact Hp_heap }; iexact Hinb_heap }
  isplitr; { iexact HfFn }; iintro %rv_f ⟨%hrv_f, Hdb⟩ _ Hpt0 Hun14'; subst hrv_f; dsimp only [StackFrame.jumpToBlock]
  have hd_bx : D_box ⊢ WPi embedLangStep tid (ExceptT.run (env.checkValueDerefLang (.Ptr (ptr.widen none)) boxTy)) @> langH T (threadWP env TermPost) NoErrPost; ⊤{{ _u, D_box }} := by
    rw [hbox]; exact live_checkValueDeref_ptr_sized (threadWP env TermPost) NoErrPost tid env { ptr := ptr.widen none, aligned := true } (.own 1) inVal elemTy (.Box pointee) pointee sz al rfl (by simp [hlay_pt]; rfl) hlay_el
  iapply (box_step_opt_validate_box_local hwide env TermPost tid (fun _ _ => iprop(False)) (callers ++ [caller_fr]) func _ _ up b21 b14 b21_stmts (ln 0) boxTy ret_ptr (.Ptr (ptr.widen none)) D_box hbb21 hb21 hf0 (hlive.get (by live_mem)) hwf0 hd_bx)
  inext; isplitl [Hpt0]; { iexact Hpt0 }; isplitl [Hdb]; { iexact Hdb }; iintro Hpt0 ⟨Hp_heap, _⟩
  std_sd_un_hb hlive Htok14 Hun14' at t14 with hbb14, hft14
  std_sd_hb hlive Htok3 Hpt3 at t3 with hbb14, hft3
  std_sd_hb hlive Htok2 Hpt2 at t2 with hbb14, hft2
  have hloc0_ret := hlive.get (by live_mem : (ln 0, ret_ptr) ∈ [(t15, pt15), (ln 0, ret_ptr), (ln 1, p1)]); rw [← hret] at hloc0_ret
  have hperm_ret := hlive.perm_ret (ret := ln 0) (ptr := ret_ptr) [(t15, pt15), (ln 1, p1)] (by live_mem)
    (by rw [std_removeLocal_cons_ne hne0_15.symm, std_removeLocal_cons_eq, std_removeLocal_cons_ne hne01.symm, std_removeLocal_nil])
  rw [← hret] at hperm_ret
  iapply (live_wp_return_fn_ptr_live hwide env TermPost tid (fun _ _ => iprop(False)) caller_fr _ callers up _ nb ub caller_ret_ptr ret_ptr boxTy (.Ptr (ptr.widen none)) id0 (Target.ptrSize T) (Target.ptrAlign T) [(t15, pt15), (ln 1, p1)] D_box Post_bn)
  { exact hbb14 }; { rfl }; { rfl }; { rfl }; { exact hrl0 }; { exact hloc0_ret }; { exact hperm_ret }; { exact hprov0 }; { exact hlay_box }; { exact hwf0 }; { exact hd_bx }
  isplitl [Hp_heap]; { isplitl [Hp_heap]; { iexact Hp_heap }; iexact Hinb_heap }
  isplitl [Htok0]; { iexact Htok0 }; isplitl [Hpt0]; { iexact Hpt0 }; isplitl [HdstU]; { iexact HdstU }; isplitl [Hcont]; { iexact Hcont }
  isplitr [Htok_heap]
  · dsimp only [StackFrame.jumpToBlock, listSep]
    isplitl [Htok15 Hpt15]; · iapply (live_local_slot_res_of_pts env func t15 pt15 id15 ⟨1⟩ ⟨0⟩ (.Bool false) .Bool hft15 hlay_b hprov15); isplitl [Htok15]; { iexact Htok15 }; iexact Hpt15
    isplitl [Htok1 Hp1]; · iapply (live_local_slot_res_of_pts env func (ln 1) p1 id1 sz al inVal elemTy hf1 hlay_el hprov1); isplitl [Htok1]; { iexact Htok1 }; iexact Hp1
    · iempintro
  · iintro ⟨Hp_heap, _⟩; iexists aid, ptr; isplitr; · ipureintro; exact ⟨rfl, hptr_pos, hptr_al, hptr_end, hptr_inb, hptr_prov⟩
    iframe Htok_heap Hp_heap

/-- `Box::new` via `alloc::alloc::alloc` + `mut_ptr::write` + `Box::from_raw` (`containers_slim mono #6`, `bbs=22`). -/
theorem std_live_fn_spec_boxNew_alloc {T : Type} [Target T] (hwide : Target.WidePtrWf T)
    {hlc : HasLC} {GF : BundledGFunctors} [InvGS_gen hlc GF] [BasicMemGS T GF] [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF]
    (env : GlobalEnv (BasicMem T)) (TermPost : TerminationInfo → IProp GF)
    (func layoutFn allocFn isNullFn writeFn fromFn : Function)
    (layoutName allocName isNullName writeName fromName : FnName)
    (t2 t3 t4 t5 t6 t7 t8 t11 t12 t13 t14 t15 c_al c_in c_w0 c_w1 c_fr : LocalName)
    (b0 b1 b3 b5 b7 b8 b10 b14 b16 b17 b18 b19 b21 : BbName) (layoutUb allocUb isNullUb writeUb fromUb : Option BbName)
    (b16_stmts b17_stmts b18_stmts b19_stmts b21_stmts : List Statement)
    (boxTy elemTy : Ty) (pointee : PointeeInfo) (sz : Size) (al : Align) (d : Int) (inVal : MrValue)
    (hbox : boxTy = stdBoxTy pointee) (hmk : pointee.layout.metaKind = .None)
    (hlay_pt : pointee.layout = .Sized sz al) (hlay_el : elemTy.layout? T = some (.Sized sz al))
    (hno_el : elemTy.hasNoSafePtrs = true) (hcompat_el : checkAbiCompatibility elemTy elemTy = .ret true)
    (hwf : func.Wf T env.prog) (hargs : func.args = [ln 1]) (hret : func.ret = ln 0) (hstart : func.start = b0)
    (ht_ge : ∀ t ∈ [t2, t3, t4, t5, t6, t7, t8, t11, t12, t13, t14, t15], compare (ln 2) t ≠ .gt)
    (ht_nodup : [ln 0, ln 1, t2, t3, t4, t5, t6, t7, t8, t11, t12, t13, t14, t15].Nodup)
    (hf0 : func.locals.get (ln 0) = some boxTy) (hf1 : func.locals.get (ln 1) = some elemTy)
    (hft2 : func.locals.get t2 = some stdLayoutTy) (hft3 : func.locals.get t3 = some stdThinRawTy)
    (hft4 : func.locals.get t4 = some stdThinRawTy) (hft5 : func.locals.get t5 = some stdThinRawTy)
    (hft6 : func.locals.get t6 = some stdLayoutTy) (hft7 : func.locals.get t7 = some .Bool) (hft8 : func.locals.get t8 = some stdThinRawTy)
    (hft11 : func.locals.get t11 = some unitTy) (hft12 : func.locals.get t12 = some stdThinRawTy)
    (hft13 : func.locals.get t13 = some elemTy) (hft14 : func.locals.get t14 = some stdThinRawTy) (hft15 : func.locals.get t15 = some .Bool)
    (hbb0 : func.blocks.get b0 = some ⟨
      [.Validate (.Local (ln 1)) true, .StorageLive t15, .Assign (.Local t15) (.Constant (.Bool false) .Bool),
       .Assign (.Local t15) (.Constant (.Bool true) .Bool), .StorageLive t2],
      .Call (.Constant (.FnPointer layoutName) stdFnPtrTy) func.calling_convention [] (.Local t2) (some b16) layoutUb, .Regular⟩)
    (hbb16 : func.blocks.get b16 = some ⟨b16_stmts, .Goto b1, .Regular⟩) (hb16 : b16_stmts = [] ∨ b16_stmts = [.Validate (.Local t2) false])
    (hbb1 : func.blocks.get b1 = some ⟨
      [.StorageLive t3, .StorageLive t4, .StorageLive t5, .StorageLive t6, .Assign (.Local t6) (.Load (.Local t2))],
      .Call (.Constant (.FnPointer allocName) stdFnPtrTy) func.calling_convention [.InPlace (.Local t6)] (.Local t5) (some b17) allocUb, .Regular⟩)
    (hbb17 : func.blocks.get b17 = some ⟨b17_stmts, .Goto b3, .Regular⟩) (hb17 : b17_stmts = [] ∨ b17_stmts = [.Validate (.Local t5) false])
    (hbb3 : func.blocks.get b3 = some ⟨
      [.StorageDead t6, .Assign (.Local t4) (.UnOp (.Cast (.Transmute stdThinRawTy)) (.Load (.Local t5))),
       .Assign (.Local t3) (.Load (.Local t4)), .StorageDead t5, .StorageDead t4, .StorageLive t7, .StorageLive t8,
       .Assign (.Local t8) (.Load (.Local t3))],
      .Call (.Constant (.FnPointer isNullName) stdFnPtrTy) func.calling_convention [.InPlace (.Local t8)] (.Local t7) (some b18) isNullUb, .Regular⟩)
    (hbb18 : func.blocks.get b18 = some ⟨b18_stmts, .Goto b5, .Regular⟩) (hb18 : b18_stmts = [] ∨ b18_stmts = [.Validate (.Local t7) false])
    (hbb5 : func.blocks.get b5 = some ⟨[], .Switch (.UnOp (.Cast (.Transmute stdU8Ty)) (.Load (.Local t7))) ⟨[(0, b8)]⟩ b7, .Regular⟩)
    (hbb8 : func.blocks.get b8 = some ⟨
      [.StorageDead t8, .StorageDead t7, .StorageLive t11, .StorageLive t12, .Assign (.Local t12) (.Load (.Local t3)),
       .StorageLive t13, .Assign (.Local t15) (.Constant (.Bool false) .Bool), .Assign (.Local t13) (.Load (.Local (ln 1)))],
      .Call (.Constant (.FnPointer writeName) stdFnPtrTy) func.calling_convention [.InPlace (.Local t12), .InPlace (.Local t13)] (.Local t11) (some b19) writeUb, .Regular⟩)
    (hbb19 : func.blocks.get b19 = some ⟨b19_stmts, .Goto b10, .Regular⟩) (hb19 : b19_stmts = [] ∨ b19_stmts = [.Validate (.Local t11) false])
    (hbb10 : func.blocks.get b10 = some ⟨
      [.StorageDead t13, .StorageDead t12, .StorageDead t11, .StorageLive t14, .Assign (.Local t14) (.Load (.Local t3))],
      .Call (.Constant (.FnPointer fromName) stdFnPtrTy) func.calling_convention [.InPlace (.Local t14)] (.Local (ln 0)) (some b21) fromUb, .Regular⟩)
    (hbb21 : func.blocks.get b21 = some ⟨b21_stmts, .Goto b14, .Regular⟩) (hb21 : b21_stmts = [] ∨ b21_stmts = [.Validate (.Local (ln 0)) false])
    (hbb14 : func.blocks.get b14 = some ⟨[.StorageDead t14, .StorageDead t3, .StorageDead t2], .Return, .Regular⟩)
    (layPtr alPtr inPtr writePtr fromPtr : ThinPointer (BasicProvenance Unit))
    (hLPtr : env.fn_ptrs.get layoutName = some layPtr) (hLFrom : (env.fnFromPtr (.Ptr (layPtr.widen none))).run = .ret (.ok layoutFn))
    (hLWf : Function.Wf T layoutFn env.prog) (hLLoc : layoutFn.localsValidSize T = true) (hLConv : func.calling_convention = layoutFn.calling_convention)
    (hLRet : layoutFn.locals.get layoutFn.ret = some stdLayoutTy) (hLArgs : layoutFn.args = [])
    (hAPtr : env.fn_ptrs.get allocName = some alPtr) (hAFrom : (env.fnFromPtr (.Ptr (alPtr.widen none))).run = .ret (.ok allocFn))
    (hAWf : Function.Wf T allocFn env.prog) (hALoc : allocFn.localsValidSize T = true) (hAConv : func.calling_convention = allocFn.calling_convention)
    (hARet : allocFn.locals.get allocFn.ret = some stdThinRawTy) (hAArgs : allocFn.args = [c_al]) (hAA0 : allocFn.locals.get c_al = some stdLayoutTy)
    (hIPtr : env.fn_ptrs.get isNullName = some inPtr) (hIFrom : (env.fnFromPtr (.Ptr (inPtr.widen none))).run = .ret (.ok isNullFn))
    (hIWf : Function.Wf T isNullFn env.prog) (hILoc : isNullFn.localsValidSize T = true) (hIConv : func.calling_convention = isNullFn.calling_convention)
    (hIRet : isNullFn.locals.get isNullFn.ret = some .Bool) (hIArgs : isNullFn.args = [c_in]) (hIA0 : isNullFn.locals.get c_in = some stdThinRawTy)
    (hWPtr : env.fn_ptrs.get writeName = some writePtr) (hWFrom : (env.fnFromPtr (.Ptr (writePtr.widen none))).run = .ret (.ok writeFn))
    (hWWf : Function.Wf T writeFn env.prog) (hWLoc : writeFn.localsValidSize T = true) (hWConv : func.calling_convention = writeFn.calling_convention)
    (hWRet : writeFn.locals.get writeFn.ret = some unitTy) (hWArgs : writeFn.args = [c_w0, c_w1]) (hWA0 : writeFn.locals.get c_w0 = some stdThinRawTy) (hWA1 : writeFn.locals.get c_w1 = some elemTy)
    (hFPtr : env.fn_ptrs.get fromName = some fromPtr) (hFFrom : (env.fnFromPtr (.Ptr (fromPtr.widen none))).run = .ret (.ok fromFn))
    (hFWf : Function.Wf T fromFn env.prog) (hFLoc : fromFn.localsValidSize T = true) (hFConv : func.calling_convention = fromFn.calling_convention)
    (hFRet : fromFn.locals.get fromFn.ret = some boxTy) (hFArgs : fromFn.args = [c_fr]) (hFA0 : fromFn.locals.get c_fr = some stdThinRawTy) :
    live_fn_spec env TermPost layoutFn (fun args => iprop(⌜args = []⌝)) (fun rv => iprop(⌜rv = stdLayoutVal sz.bytes d⌝)) ∗
      live_fn_spec env TermPost allocFn (fun args => iprop(⌜args = [(stdLayoutVal sz.bytes d, stdLayoutTy)]⌝))
        (fun rv => iprop(∃ (aid : AllocId) (ptr : ThinPointer (BasicProvenance Unit)),
          ⌜rv = .Ptr (ptr.widen none) ∧ ptr.addr > 0 ∧ al.isAligned ptr.addr = true ∧
            SpecInt.inBounds (ptr.addr + sz.bytes) .Unsigned (Target.ptrSize T) = true ∧
            SpecInt.inBounds ptr.addr .Unsigned (Target.ptrSize T) = true ∧ ptr.provenance = some (aid, ())⌝ ∗
          stackSlotTok T aid .Heap ptr.addr sz al ∗ live_place_pts_uninit T env { ptr := ptr.widen none, aligned := true } (.own 1) elemTy)) ∗
      (∀ (thin_ptr : ThinPointer (BasicProvenance Unit)),
        live_fn_spec env TermPost isNullFn
          (fun args => iprop(⌜args = [(.Ptr (thin_ptr.widen none), stdThinRawTy)] ∧ SpecInt.inBounds thin_ptr.addr .Unsigned (Target.ptrSize T) = true⌝))
          (fun rv => iprop(⌜rv = .Bool (decide (thin_ptr.addr = 0))⌝))) ∗
      (∀ (dst_ptr : ThinPointer (BasicProvenance Unit)),
        live_fn_spec env TermPost writeFn
          (fun args => iprop(⌜args = [(.Ptr (dst_ptr.widen none), stdThinRawTy), (inVal, elemTy)] ∧ al.isAligned dst_ptr.addr = true⌝ ∗
            live_place_pts_uninit T env { ptr := dst_ptr.widen none, aligned := true } (.own 1) elemTy))
          (fun rv => iprop(⌜rv = unitValue⌝ ∗ live_place_pts T env { ptr := dst_ptr.widen none, aligned := true } (.own 1) inVal elemTy))) ∗
      (∀ (ptr : ThinPointer (BasicProvenance Unit)),
        live_fn_spec env TermPost fromFn
          (fun args => iprop(⌜args = [(.Ptr (ptr.widen none), stdThinRawTy)] ∧ SpecInt.inBounds ptr.addr .Unsigned (Target.ptrSize T) = true ∧ ptr.addr ≠ 0⌝ ∗
            live_place_pts T env { ptr := ptr.widen none, aligned := true } (.own 1) inVal elemTy ∗ live_place_inbounds T { ptr := ptr.widen none, aligned := true } sz))
          (fun rv => iprop(⌜rv = .Ptr (ptr.widen none)⌝ ∗
            live_place_pts T env { ptr := ptr.widen none, aligned := true } (.own 1) inVal elemTy ∗ live_place_inbounds T { ptr := ptr.widen none, aligned := true } sz))) ⊢
      live_fn_spec env TermPost func
        (fun args => iprop(⌜args = [(inVal, elemTy)]⌝))
        (fun ret_val => iprop(∃ (aid : AllocId) (ptr : ThinPointer (BasicProvenance Unit)),
          ⌜ret_val = .Ptr (ptr.widen none) ∧ ptr.addr > 0 ∧ al.isAligned ptr.addr = true ∧
            SpecInt.inBounds (ptr.addr + sz.bytes) .Unsigned (Target.ptrSize T) = true ∧
            SpecInt.inBounds ptr.addr .Unsigned (Target.ptrSize T) = true ∧ ptr.provenance = some (aid, ())⌝ ∗
          stackSlotTok T aid .Heap ptr.addr sz al ∗ live_place_pts T env { ptr := ptr.widen none, aligned := true } (.own 1) inVal elemTy)) := by
  have ht2_ge := ht_ge t2 (by simp); have ht3_ge := ht_ge t3 (by simp); have ht4_ge := ht_ge t4 (by simp)
  have ht5_ge := ht_ge t5 (by simp); have ht6_ge := ht_ge t6 (by simp); have ht7_ge := ht_ge t7 (by simp)
  have ht8_ge := ht_ge t8 (by simp); have ht15_ge := ht_ge t15 (by simp)
  have hne01 : ln 0 ≠ ln 1 := by decide
  have hne0_15 : ln 0 ≠ t15 := box_nodup_get_ne ht_nodup 0 13 (by simp) (by simp) (by decide); have hne1_15 : ln 1 ≠ t15 := box_nodup_get_ne ht_nodup 1 13 (by simp) (by simp) (by decide)
  have hne02 : ln 0 ≠ t2 := box_nodup_get_ne ht_nodup 0 2 (by simp) (by simp) (by decide); have hne12 : ln 1 ≠ t2 := box_nodup_get_ne ht_nodup 1 2 (by simp) (by simp) (by decide); have hne2_15 : t2 ≠ t15 := box_nodup_get_ne ht_nodup 2 13 (by simp) (by simp) (by decide)
  have hne03 : ln 0 ≠ t3 := box_nodup_get_ne ht_nodup 0 3 (by simp) (by simp) (by decide); have hne13 : ln 1 ≠ t3 := box_nodup_get_ne ht_nodup 1 3 (by simp) (by simp) (by decide); have hne23 : t2 ≠ t3 := box_nodup_get_ne ht_nodup 2 3 (by simp) (by simp) (by decide); have hne3_15 : t3 ≠ t15 := box_nodup_get_ne ht_nodup 3 13 (by simp) (by simp) (by decide)
  have hne04 : ln 0 ≠ t4 := box_nodup_get_ne ht_nodup 0 4 (by simp) (by simp) (by decide); have hne14 : ln 1 ≠ t4 := box_nodup_get_ne ht_nodup 1 4 (by simp) (by simp) (by decide); have hne24 : t2 ≠ t4 := box_nodup_get_ne ht_nodup 2 4 (by simp) (by simp) (by decide); have hne34 : t3 ≠ t4 := box_nodup_get_ne ht_nodup 3 4 (by simp) (by simp) (by decide); have hne4_15 : t4 ≠ t15 := box_nodup_get_ne ht_nodup 4 13 (by simp) (by simp) (by decide)
  have hne05 : ln 0 ≠ t5 := box_nodup_get_ne ht_nodup 0 5 (by simp) (by simp) (by decide); have hne15 : ln 1 ≠ t5 := box_nodup_get_ne ht_nodup 1 5 (by simp) (by simp) (by decide); have hne25 : t2 ≠ t5 := box_nodup_get_ne ht_nodup 2 5 (by simp) (by simp) (by decide); have hne35 : t3 ≠ t5 := box_nodup_get_ne ht_nodup 3 5 (by simp) (by simp) (by decide); have hne45 : t4 ≠ t5 := box_nodup_get_ne ht_nodup 4 5 (by simp) (by simp) (by decide); have hne5_15 : t5 ≠ t15 := box_nodup_get_ne ht_nodup 5 13 (by simp) (by simp) (by decide)
  have hne06 : ln 0 ≠ t6 := box_nodup_get_ne ht_nodup 0 6 (by simp) (by simp) (by decide); have hne16 : ln 1 ≠ t6 := box_nodup_get_ne ht_nodup 1 6 (by simp) (by simp) (by decide); have hne26 : t2 ≠ t6 := box_nodup_get_ne ht_nodup 2 6 (by simp) (by simp) (by decide); have hne36 : t3 ≠ t6 := box_nodup_get_ne ht_nodup 3 6 (by simp) (by simp) (by decide); have hne46 : t4 ≠ t6 := box_nodup_get_ne ht_nodup 4 6 (by simp) (by simp) (by decide); have hne56 : t5 ≠ t6 := box_nodup_get_ne ht_nodup 5 6 (by simp) (by simp) (by decide); have hne6_15 : t6 ≠ t15 := box_nodup_get_ne ht_nodup 6 13 (by simp) (by simp) (by decide)
  have hne07 : ln 0 ≠ t7 := box_nodup_get_ne ht_nodup 0 7 (by simp) (by simp) (by decide); have hne17 : ln 1 ≠ t7 := box_nodup_get_ne ht_nodup 1 7 (by simp) (by simp) (by decide); have hne27 : t2 ≠ t7 := box_nodup_get_ne ht_nodup 2 7 (by simp) (by simp) (by decide); have hne37 : t3 ≠ t7 := box_nodup_get_ne ht_nodup 3 7 (by simp) (by simp) (by decide); have hne7_15 : t7 ≠ t15 := box_nodup_get_ne ht_nodup 7 13 (by simp) (by simp) (by decide)
  have hne08 : ln 0 ≠ t8 := box_nodup_get_ne ht_nodup 0 8 (by simp) (by simp) (by decide); have hne18 : ln 1 ≠ t8 := box_nodup_get_ne ht_nodup 1 8 (by simp) (by simp) (by decide); have hne28 : t2 ≠ t8 := box_nodup_get_ne ht_nodup 2 8 (by simp) (by simp) (by decide); have hne38 : t3 ≠ t8 := box_nodup_get_ne ht_nodup 3 8 (by simp) (by simp) (by decide); have hne78 : t7 ≠ t8 := box_nodup_get_ne ht_nodup 7 8 (by simp) (by simp) (by decide); have hne8_15 : t8 ≠ t15 := box_nodup_get_ne ht_nodup 8 13 (by simp) (by simp) (by decide)
  have hne11_15 : t11 ≠ t15 := box_nodup_get_ne ht_nodup 9 13 (by simp) (by simp) (by decide); have hne12_15 : t12 ≠ t15 := box_nodup_get_ne ht_nodup 10 13 (by simp) (by simp) (by decide)
  have hne13_15 : t13 ≠ t15 := box_nodup_get_ne ht_nodup 11 13 (by simp) (by simp) (by decide); have hne14_15 : t14 ≠ t15 := box_nodup_get_ne ht_nodup 12 13 (by simp) (by simp) (by decide)
  have ht_nodup8 : [ln 0, ln 1, t2, t3, t7, t8, t11, t12, t13, t14].Nodup := by
    have hsub : [ln 0, ln 1, t2, t3, t7, t8, t11, t12, t13, t14].Sublist [ln 0, ln 1, t2, t3, t4, t5, t6, t7, t8, t11, t12, t13, t14, t15] := by
      repeat first | exact List.Sublist.refl _ | apply List.Sublist.cons_cons | apply List.Sublist.cons
    exact ht_nodup.sublist hsub
  have hwf1 := (Function.wf_locals_get hwf hf1).1; have hwf_lay := (Function.wf_locals_get hwf hft2).1
  have hwf_raw := (Function.wf_locals_get hwf hft3).1; have hwf_b := (Function.wf_locals_get hwf hft7).1
  have hno_lay : stdLayoutTy.hasNoSafePtrs = true := stdLayoutTy_hasNoSafePtrs
  have hno_raw : stdThinRawTy.hasNoSafePtrs = true := by simp [stdThinRawTy, Ty.hasNoSafePtrs, PtrType.safePointee]
  have hno_b : Ty.Bool.hasNoSafePtrs = true := by simp [Ty.hasNoSafePtrs]
  have hlay_box : boxTy.layout? T = some (.Sized (Target.ptrSize T) (Target.ptrAlign T)) := by rw [hbox]; exact box_ptr_layout?_none (.Box pointee) hmk
  have hlay_lay : stdLayoutTy.layout? T = some (.Sized ⟨16⟩ ⟨3⟩) := stdLayoutTy_layout? T
  have hlay_raw : stdThinRawTy.layout? T = some (.Sized (Target.ptrSize T) (Target.ptrAlign T)) := std_rawPtr_layout?_none T
  have hlay_b : Ty.Bool.layout? T = some (.Sized ⟨1⟩ ⟨0⟩) := rfl
  have hsz_lay := ty_wf_layout_sized_validSize T env.prog stdLayoutTy _ _ hwf_lay hlay_lay
  have hsz_raw := ty_wf_layout_sized_validSize T env.prog stdThinRawTy _ _ hwf_raw hlay_raw
  have hsz_b := ty_wf_layout_sized_validSize T env.prog .Bool _ _ hwf_b hlay_b
  have hcompat_raw : checkAbiCompatibility stdThinRawTy stdThinRawTy = .ret true := by rw [checkAbiCompatibility.eq_def]; rfl
  apply std_live_fn_spec_ctx_intro
  refine std_enter_fn_1 env TermPost func (ln 2) (ln 1) boxTy elemTy (Target.ptrSize T) sz (Target.ptrAlign T) al _ _ hargs (by rw [hret]; exact hf0) hf1
    (by rw [hret]; decide) (by decide) (by rw [hret]; exact hne01) hlay_box hlay_el ?_
  intro tid callers caller_fr nb ub caller_ret_ptr up fr_locals ret_ptr p1 id0 id1 v1 ty1 fr hlive hprov0 hprov1 _ _ _ _
  iintro ⟨⟨⟨#HLFn, #HAFn, #HIFn, #HWFn, #HFFn⟩, %harg_eq⟩, Htok0, Hun0, Htok1, Hp1, HdstU, Hcont⟩
  injection harg_eq with hv1 _; injection hv1 with hv1_eq hty1_eq; subst v1; subst ty1; dsimp only [fr]; rw [hstart]; rw [hret] at hlive
  iapply (live_wp_validate_local_noSafePtrs hwide env TermPost tid (fun _ _ => iprop(False)) (callers ++ [caller_fr]) _ up _ (ln 1) true elemTy p1 inVal)
  { exact hbb0 }; { rfl }; { rfl }; { exact hf1 }; { exact hlive.get (by live_mem) }; { exact hwf1 }; { exact hno_el }
  inext; isplitl [Hp1]; { iexact Hp1 }; iintro Hp1
  std_sl_hl hlive pt15 id15 hprov15 Htok15 Hun15 at t15 with hbb0, hft15, hsz_b
  iapply (std_live_wp_assign_const_bool_uninit hwide env TermPost tid (fun _ _ => iprop(False)) (callers ++ [caller_fr]) _ up _ t15 false pt15)
  { exact hbb0 }; { rfl }; { rfl }; { exact hft15 }; { exact hlive.get (by live_mem) }; { exact hwf_b }
  inext; isplitl [Hun15]; { iexact Hun15 }; iintro Hpt15; dsimp only
  iapply (std_live_wp_assign_const_bool hwide env TermPost tid (fun _ _ => iprop(False)) (callers ++ [caller_fr]) _ up _ t15 true (.Bool false) pt15)
  { exact hbb0 }; { rfl }; { rfl }; { exact hft15 }; { exact hlive.get (by live_mem) }; { exact hwf_b }
  inext; isplitl [Hpt15]; { iexact Hpt15 }; iintro Hpt15; dsimp only
  std_sl_hl hlive pt2 id2 hprov2 Htok2 Hun2 at t2 with hbb0, hft2, hsz_lay
  iapply (std_live_wp_call_0 hwide env TermPost tid (fun _ _ => iprop(False)) (callers ++ [caller_fr]) _ up _ layoutName stdFnPtrTy func.calling_convention t2 b16 layoutUb layoutFn layPtr pt2 stdLayoutTy (fun args => iprop(⌜args = []⌝)) (fun rv => iprop(⌜rv = stdLayoutVal sz.bytes d⌝)))
  { exact hbb0 }; { rfl }; { rfl }; { exact hft2 }; { exact hlive.get (by live_mem) }; { exact hLPtr }; { exact hLFrom }; { exact hLWf }; { exact hLLoc }; { exact hLConv }; { exact hLRet }; { exact std_abi_self_layout }; { exact hLArgs }; { iintro _; ipureintro; rfl }
  inext; isplitl [Hun2]; { iexact Hun2 }; isplitr; { iexact HLFn }; iintro %rv_l %hrv_l _ Hpt2; subst hrv_l; dsimp only [StackFrame.jumpToBlock]
  iapply (box_step_opt_validate_noSafe_goto hwide env TermPost tid (fun _ _ => iprop(False)) (callers ++ [caller_fr]) func _ _ up b16 b1 b16_stmts t2 stdLayoutTy pt2 (stdLayoutVal sz.bytes d) hbb16 hb16 hft2 (hlive.get (by live_mem)) hwf_lay hno_lay)
  inext; isplitl [Hpt2]; { iexact Hpt2 }; iintro Hpt2
  std_sl_hl hlive pt3 id3 hprov3 Htok3 Hun3 at t3 with hbb1, hft3, hsz_raw
  std_sl_hl hlive pt4 id4 hprov4 Htok4 Hun4 at t4 with hbb1, hft4, hsz_raw
  std_sl_hl hlive pt5 id5 hprov5 Htok5 Hun5 at t5 with hbb1, hft5, hsz_raw
  std_sl_hl hlive pt6 id6 hprov6 Htok6 Hun6 at t6 with hbb1, hft6, hsz_lay
  std_load_un_hb hwide hlive Hun6 Hpt2 Hpt6 with hbb1, hft6, hft2, hwf_lay, hno_lay
  let alPost : MrValue → IProp GF := fun rv => iprop(∃ (aid : AllocId) (ptr : ThinPointer (BasicProvenance Unit)),
    ⌜rv = .Ptr (ptr.widen none) ∧ ptr.addr > 0 ∧ al.isAligned ptr.addr = true ∧
      SpecInt.inBounds (ptr.addr + sz.bytes) .Unsigned (Target.ptrSize T) = true ∧
      SpecInt.inBounds ptr.addr .Unsigned (Target.ptrSize T) = true ∧ ptr.provenance = some (aid, ())⌝ ∗
    stackSlotTok T aid .Heap ptr.addr sz al ∗ live_place_pts_uninit T env { ptr := ptr.widen none, aligned := true } (.own 1) elemTy)
  iapply (std_live_wp_call_1 hwide env TermPost tid (fun _ _ => iprop(False)) (callers ++ [caller_fr]) _ up _ allocName stdFnPtrTy func.calling_convention t6 t5 b17 allocUb allocFn alPtr pt6 pt5 stdLayoutTy stdLayoutTy stdThinRawTy c_al (stdLayoutVal sz.bytes d) (fun args => iprop(⌜args = [(stdLayoutVal sz.bytes d, stdLayoutTy)]⌝)) alPost)
  { exact hbb1 }; { rfl }; { rfl }; { exact hft6 }; { exact hlive.get (by live_mem) }; { exact hwf_lay }; { exact hno_lay }; { exact hft5 }; { exact hlive.get (by live_mem) }
  { exact hAPtr }; { exact hAFrom }; { exact hAWf }; { exact hALoc }; { exact hAConv }; { exact hARet }; { exact hcompat_raw }; { exact hAArgs }; { exact hAA0 }; { exact std_abi_self_layout }
  inext; isplitl [Hun5]; { iexact Hun5 }; isplitl [Hpt6]; { iexact Hpt6 }; isplitr; { ipureintro; rfl }; isplitr; { iexact HAFn }
  iintro %rv_a ⟨%aid, %ptr, %⟨hrv_a, hptr_pos, hptr_al, hptr_end, hptr_inb, hptr_prov⟩, Htok_heap, Hun_heap⟩ _ Hpt5 Hun6'; subst hrv_a; dsimp only [StackFrame.jumpToBlock]
  iapply (box_step_opt_validate_noSafe_goto hwide env TermPost tid (fun _ _ => iprop(False)) (callers ++ [caller_fr]) func _ _ up b17 b3 b17_stmts t5 stdThinRawTy pt5 (.Ptr (ptr.widen none)) hbb17 hb17 hft5 (hlive.get (by live_mem)) hwf_raw hno_raw)
  inext; isplitl [Hpt5]; { iexact Hpt5 }; iintro Hpt5
  std_sd_un_hb hlive Htok6 Hun6' at t6 with hbb3, hft6
  iapply (std_live_wp_assign_transmute_rawPtr_uninit hwide env TermPost tid (fun _ _ => iprop(False)) (callers ++ [caller_fr]) _ up _ t4 t5 (.Raw .None) (.Raw .None) pt4 pt5 (.own 1) ptr)
  { exact hbb3 }; { rfl }; { rfl }; { exact hft4 }; { exact hlive.get (by live_mem) }; { exact hft5 }; { exact hlive.get (by live_mem) }; { exact hwf_raw }; { exact hwf_raw }; { rfl }; { rfl }; { rfl }; { rfl }; { intro _ h; cases h }; { intro h; cases h }; { exact hptr_inb }
  inext; isplitl [Hun4]; { iexact Hun4 }; isplitl [Hpt5]; { iexact Hpt5 }; iintro Hpt4 Hpt5; dsimp only
  std_load_un_hb hwide hlive Hun3 Hpt4 Hpt3 with hbb3, hft3, hft4, hwf_raw, hno_raw
  std_sd_hb hlive Htok5 Hpt5 at t5 with hbb3, hft5
  std_sd_hb hlive Htok4 Hpt4 at t4 with hbb3, hft4
  std_sl_hl hlive pt7 id7 hprov7 Htok7 Hun7 at t7 with hbb3, hft7, hsz_b
  std_sl_hl hlive pt8 id8 hprov8 Htok8 Hun8 at t8 with hbb3, hft8, hsz_raw
  std_load_un_hb hwide hlive Hun8 Hpt3 Hpt8 with hbb3, hft8, hft3, hwf_raw, hno_raw
  iapply (std_live_wp_call_1 hwide env TermPost tid (fun _ _ => iprop(False)) (callers ++ [caller_fr]) _ up _ isNullName stdFnPtrTy func.calling_convention t8 t7 b18 isNullUb isNullFn inPtr pt8 pt7 stdThinRawTy stdThinRawTy .Bool c_in (.Ptr (ptr.widen none))
    (fun args => iprop(⌜args = [(.Ptr (ptr.widen none), stdThinRawTy)] ∧ SpecInt.inBounds ptr.addr .Unsigned (Target.ptrSize T) = true⌝))
    (fun rv => iprop(⌜rv = .Bool (decide (ptr.addr = 0))⌝)))
  { exact hbb3 }; { rfl }; { rfl }; { exact hft8 }; { exact hlive.get (by live_mem) }; { exact hwf_raw }; { exact hno_raw }; { exact hft7 }; { exact hlive.get (by live_mem) }
  { exact hIPtr }; { exact hIFrom }; { exact hIWf }; { exact hILoc }; { exact hIConv }; { exact hIRet }; { exact std_abi_self_bool }; { exact hIArgs }; { exact hIA0 }; { exact hcompat_raw }
  inext; isplitl [Hun7]; { iexact Hun7 }; isplitl [Hpt8]; { iexact Hpt8 }; isplitr; { ipureintro; exact ⟨rfl, hptr_inb⟩ }; isplitr; { iapply HIFn $$ %ptr }
  iintro %rv_in %hrv_in _ Hpt7 Hun8'; subst hrv_in; dsimp only [StackFrame.jumpToBlock]
  have hnz_b : decide (ptr.addr = 0) = false := decide_eq_false (Int.ne_of_gt hptr_pos)
  rw [hnz_b]
  iapply (box_step_opt_validate_noSafe_goto hwide env TermPost tid (fun _ _ => iprop(False)) (callers ++ [caller_fr]) func _ _ up b18 b5 b18_stmts t7 .Bool pt7 (.Bool false) hbb18 hb18 hft7 (hlive.get (by live_mem)) hwf_b hno_b)
  inext; isplitl [Hpt7]; { iexact Hpt7 }; iintro Hpt7
  iapply (std_live_wp_switch_bool_transmute env TermPost tid (fun _ _ => iprop(False)) (callers ++ [caller_fr]) _ up _ t7 pt7 ⟨[(0, b8)]⟩ b7 (.own 1) false emp)
  { exact hbb5 }; { rfl }; { rfl }; { exact hft7 }; { exact hlive.get (by live_mem) }; { exact hwf_b }
  inext; isplitl [Hpt7]; { iexact Hpt7 }; isplitr; { iempintro }; iintro Hpt7 _; dsimp only [StackFrame.jumpToBlock]
  rw [show ((⟨[(0, b8)]⟩ : SpecMap Int BbName).get (if false then 1 else 0)).getD b7 = b8 from rfl]
  iapply (boxNew_alloc_b8_tail hwide env TermPost func writeFn fromFn writeName fromName t2 t3 t7 t8 t11 t12 t13 t14 t15 c_w0 c_w1 c_fr b8 b10 b14 b19 b21 nb ub writeUb fromUb b19_stmts b21_stmts boxTy elemTy pointee sz al d inVal tid callers caller_fr up caller_ret_ptr ret_ptr p1 pt2 pt3 pt7 pt8 pt15 ptr writePtr fromPtr id0 id1 id2 id3 id7 id8 id15 aid _ hbox hmk hlay_pt hlay_el hno_el hcompat_el hwf hret (by intro t ht; exact ht_ge t (by simp at ht; rcases ht with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp)) ht_nodup8 hne0_15 hne1_15 hne2_15 hne3_15 hne7_15 hne8_15 hne11_15 hne12_15 hne13_15 hne14_15 hf0 hf1 hft2 hft3 hft7 hft8 hft11 hft12 hft13 hft14 hft15 hprov0 hprov1 hprov2 hprov3 hprov7 hprov8 hprov15 hptr_pos hptr_al hptr_inb hptr_end hptr_prov hbb8 hbb19 hb19 hbb10 hbb21 hb21 hbb14 hWPtr hWFrom hWWf hWLoc hWConv hWRet hWArgs hWA0 hWA1 hFPtr hFFrom hFWf hFLoc hFConv hFRet hFArgs hFA0 hlive)
  isplitr; { iapply HWFn $$ %ptr }; isplitr; { iapply HFFn $$ %ptr }
  iframe Htok0 Hun0 Htok1 Hp1 Htok2 Hpt2 Htok3 Hpt3 Htok7 Hpt7 Htok8 Hun8' Htok15 Hpt15 Htok_heap Hun_heap HdstU Hcont

end BoxCoreAndNew

end LLBC.Showcases
