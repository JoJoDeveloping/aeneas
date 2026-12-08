import Proofs.MiniRust.Iris.PlaceAlgebra

/-!
# Array and Slice Place Algebra in Iris (`IProp GF`)

Milestone 3B of the MiniRust Iris program logic: algebraic decomposition, splitting,
and single-element framing accessors for contiguous sequence types:

1. **Array Algebra (`.Array elem count`):**
   - Full-split `⊣⊢` decomposition `place_pts_array_split` into `[∗list] i ↦ v ∈ vals, place_pts ...`
   - Uninitialized full-split `place_pts_uninit_array_split`
   - Single-element index split `place_pts_array_split_at` (prefix + element `i` + suffix)
   - Framing accessors `place_pts_array_elem_acc_read`, `place_pts_array_elem_acc_write`,
     and `place_pts_uninit_array_elem_acc`.
2. **Slice Algebra (`.Slice elem`, wide pointer with `PointerMeta.ElementCount count`):**
   - `slice_meta`, `slice_pts_raw`, `slice_pts_uninit`, and `slice_pts`
   - `slice_pts_split_raw`, `slice_pts_split`, `slice_pts_uninit_split`
   - Subslice / index splitting `slice_pts_split_prefix` and `slice_pts_split_at`
   - Single-element framing accessors `slice_pts_elem_acc_read`, `slice_pts_elem_acc_write`,
     and `slice_pts_uninit_elem_acc`
   - Array-to-slice widening cast `slice_pts_of_array` and `slice_pts_iff_array`.
-/

open _root_.Iris _root_.Iris.Std _root_.Iris.BI _root_.Iris.ProofMode
open _root_.Iris.Algebra
open Specr MiniRust

namespace MiniRust.Iris

section ArrayEncodeAndLayoutHelpers

@[simp] theorem placeOffset_widen_none (p : Place (BasicProvenance Unit)) (off : Offset) :
    placeOffset { ptr := p.ptr.thin_pointer.widen none, aligned := p.aligned } off = placeOffset p off := rfl

@[simp] theorem placeOffset_placeOffset (p : Place (BasicProvenance Unit)) (o1 o2 : Offset) :
    placeOffset (placeOffset p o1) o2 = placeOffset p ⟨o1.raw + o2.raw⟩ := by
  rw [placeOffset_add]
  cases o1; cases o2; rfl

theorem Ty.wf_array_layout (T : Type) [Target T] (prog : Program)
    (elem : Ty) (count : _root_.Int) (elemSz : Size) (elemAl : Align)
    (hwf : (Ty.Array elem count).Wf T prog)
    (helay : elem.layout? T = some (.Sized elemSz elemAl)) :
    0 ≤ count ∧ elem.Wf T prog ∧ elemSz.bytes % elemAl.bytes = 0 ∧
      (Ty.Array elem count).layout? T = some (.Sized ⟨count.toNat * elemSz.raw⟩ elemAl) := by
  obtain ⟨hcnt, hewf, esz, eal, helay'⟩ := Ty.wf_array T prog elem count hwf
  rw [helay] at helay'
  cases helay'
  have hal_dvd : elemSz.bytes % elemAl.bytes = 0 :=
    Ty.wf_layout_sized_aligned T prog elem elemSz elemAl hewf helay
  have hnlt : ¬ (count < 0) := by omega
  have hmul_nn : ¬ (elemSz.bytes * count < 0) := by
    have h1 : (0 : _root_.Int) ≤ elemSz.bytes := Int.natCast_nonneg _
    exact Int.not_lt.mpr (Int.mul_nonneg h1 hcnt)
  have htoNat : (elemSz.bytes * count).toNat = count.toNat * elemSz.raw := by
    have hce : count = Int.ofNat count.toNat := (Int.toNat_of_nonneg hcnt).symm
    conv => lhs; arg 1; arg 2; rw [hce]
    simp only [Size.bytes, Int.ofNat_eq_natCast, ← Int.natCast_mul, Int.toNat_natCast]
    exact Nat.mul_comm _ _
  refine ⟨hcnt, hewf, hal_dvd, ?_⟩
  unfold Ty.layout?
  simp only [hnlt, ↓reduceIte, helay, Size.fromBytes, hmul_nn, htoNat]

theorem array_elem_aligned_step {elemSz : Size} {elemAl : Align} {addr : _root_.Int}
    (hal : elemAl.isAligned addr = true)
    (hdvd : elemSz.bytes % elemAl.bytes = 0)
    (k : Nat) :
    elemAl.isAligned (addr + (⟨k * elemSz.raw⟩ : Offset).bytes) = true := by
  apply Align.isAligned_add_of_dvd hal
  have hdvd1 : elemAl.bytes ∣ elemSz.bytes := Int.dvd_of_emod_eq_zero hdvd
  have hmul : (⟨k * elemSz.raw⟩ : Offset).bytes = (k : _root_.Int) * elemSz.bytes := by
    simp [Size.bytes, Int.natCast_mul]
  rw [hmul]
  exact Int.dvd_mul_of_dvd_right hdvd1

private theorem list_range_succ_zero (n : Nat) :
    List.range (n + 1) = 0 :: (List.range n).map (· + 1) := by
  simpa [Nat.add_comm] using List.range_succ_eq_map

private theorem opt_bind_some' {E : EffectSig} {α β : Type}
    (t : OptionM E α) (a : α) (f : α → OptionM E β)
    (ht : OptionT.run t = ITree.ret (some a)) :
    OptionT.run (t >>= f) = OptionT.run (f a) := by
  simp only [OptionT.run_bind, ht, Option.elimM]; rfl

private theorem opt_lift_ret' {E : EffectSig} {α : Type} (t : ITree E α) (a : α)
    (ht : t = ITree.ret a) :
    OptionT.run (liftM t : OptionM E α) = ITree.ret (some a) := by
  simp [OptionT.run, liftM, monadLift, MonadLift.monadLift, OptionT.lift, OptionT.mk,
    Bind.bind, ITree.bind, ht, Pure.pure, ITree.pure]

private theorem optionT_run_bind_eq_ret {α β : Type}
    (t : OptionM PanicSig α) (f : α → OptionM PanicSig β) (b : β)
    (h : OptionT.run (t >>= f) = ITree.ret (some b)) :
    ∃ a, OptionT.run t = ITree.ret (some a) ∧ OptionT.run (f a) = ITree.ret (some b) := by
  rw [OptionT.run_bind] at h
  obtain ⟨oa, hta, hfa⟩ := panic_bind_eq_ret _ _ _ h
  cases oa with
  | none => simp [Pure.pure, ITree.pure] at hfa
  | some a => exact ⟨a, hta, hfa⟩

private theorem optionT_run_pure_eq {α : Type} (a b : α)
    (h : OptionT.run (Pure.pure a : OptionM PanicSig α) = ITree.ret (some b)) : a = b :=
  Option.some.inj (ITree.ret.inj h)

private theorem optionT_run_pure_self {α : Type} (a : α) :
    OptionT.run (Pure.pure a : OptionM PanicSig α) = ITree.ret (some a) := rfl

private theorem subsliceWithLengthM_append_right' {α : Type} (l1 l2 : List α) (off len : Nat) :
    SpecList.subsliceWithLengthM (l1 ++ l2) (Int.ofNat (l1.length + off)) (Int.ofNat len) =
      SpecList.subsliceWithLengthM l2 (Int.ofNat off) (Int.ofNat len) := by
  unfold SpecList.subsliceWithLengthM assertM
  have h1 : decide (Int.ofNat (l1.length + off) ≥ 0) = true := decide_eq_true (Int.natCast_nonneg _)
  have h2 : decide (Int.ofNat len ≥ 0) = true := decide_eq_true (Int.natCast_nonneg _)
  have h3 : decide (Int.ofNat off ≥ 0) = true := decide_eq_true (Int.natCast_nonneg _)
  have hto1 : (Int.ofNat (l1.length + off)).toNat = l1.length + off := by
    simp only [Int.ofNat_eq_natCast, Int.toNat_natCast]
  have hto2 : (Int.ofNat off).toNat = off := by simp [Int.ofNat_eq_natCast]
  have hto3 : (Int.ofNat len).toNat = len := by simp [Int.ofNat_eq_natCast]
  simp only [h1, h2, h3, Bool.true_and, hto1, hto2, hto3, List.length_append]
  by_cases hfit : off + len ≤ l2.length
  · have hb1 : decide (l1.length + off + len ≤ l1.length + l2.length) = true :=
      decide_eq_true (by omega)
    have hb2 : decide (off + len ≤ l2.length) = true := decide_eq_true hfit
    simp only [hb1, hb2, ↓reduceIte, pure_bind]
    congr 1
    rw [List.drop_append, List.drop_eq_nil_of_le (Nat.le_add_right _ _), List.nil_append]
    simp
  · have hb1 : decide (l1.length + off + len ≤ l1.length + l2.length) = false :=
      decide_eq_false (by omega)
    have hb2 : decide (off + len ≤ l2.length) = false := decide_eq_false hfit
    simp only [hb1, hb2, Bool.false_eq_true, ↓reduceIte, specPanic, bind, ITree.bind]
    congr 1; funext _; congr 1; funext r; exact Empty.elim r

private theorem decodeArrayElems_shift_right (T : Type) [Target T] {Prov : Type} [BEq Prov]
    (bs1 bs2 : SpecList (AbstractByte Prov)) (elem : Ty) (esz : Size) (k : Nat)
    (hlen1 : bs1.length = k * esz.raw) :
    ∀ (idx n : Nat),
      Ty.decodeArrayElems T (bs1 ++ bs2) elem esz (k + idx) n =
        Ty.decodeArrayElems T bs2 elem esz idx n
  | _, 0 => by simp [Ty.decodeArrayElems]
  | idx, n + 1 => by
    unfold Ty.decodeArrayElems
    have hsub : (bs1 ++ bs2).subsliceWithLengthM (Int.ofNat (k + idx) * esz.bytes) esz.bytes =
        bs2.subsliceWithLengthM (Int.ofNat idx * esz.bytes) esz.bytes := by
      have h1 : Int.ofNat (k + idx) * esz.bytes = Int.ofNat (bs1.length + idx * esz.raw) := by
        rw [hlen1, ← Nat.add_mul]
        simp [Size.bytes, Int.ofNat_eq_natCast, Int.natCast_mul]
      have h2 : Int.ofNat idx * esz.bytes = Int.ofNat (idx * esz.raw) := by
        simp [Size.bytes, Int.ofNat_eq_natCast, Int.natCast_mul]
      rw [h1, h2]
      exact subsliceWithLengthM_append_right' bs1 bs2 (idx * esz.raw) esz.raw
    have hih := decodeArrayElems_shift_right T bs1 bs2 elem esz k hlen1 (idx + 1) n
    have hadd : k + idx + 1 = k + (idx + 1) := by omega
    rw [hsub, hadd, hih]

private theorem encodeArrayElems_cons_iff (T : Type) [Target T] {Prov : Type} (prog : Program)
    (elem : Ty) (elemSz : Size) (elemAl : Align)
    (helem_wf : elem.Wf T prog) (helay : elem.layout? T = some (.Sized elemSz elemAl))
    (v : Value Prov) (vs : List (Value Prov)) (bs : SpecList (AbstractByte Prov)) :
    Ty.encodeArrayElems T elem elemSz (v :: vs) = ITree.ret bs ↔
      ∃ bs_v bs_vs,
        elem.encode T v = ITree.ret bs_v ∧
        bs_v.length = elemSz.raw ∧
        Ty.encodeArrayElems T elem elemSz vs = ITree.ret bs_vs ∧
        bs = bs_v ++ bs_vs := by
  constructor
  · intro h
    unfold Ty.encodeArrayElems at h
    obtain ⟨bs_v, henc_v, h1⟩ := panic_bind_eq_ret _ _ _ h
    obtain ⟨_, ha, h2⟩ := panic_bind_eq_ret _ _ _ h1
    obtain ⟨bs_vs, henc_vs, hret⟩ := panic_bind_eq_ret _ _ _ h2
    have hlen_v : bs_v.length = elemSz.raw :=
      Ty.encode_length prog elem v bs_v elemSz elemAl helem_wf helay ((runPanic_eq_ok_iff _ _).mpr henc_v)
    simp only [Pure.pure, ITree.pure, ITree.ret.injEq] at hret
    exact ⟨bs_v, bs_vs, henc_v, hlen_v, henc_vs, hret.symm⟩
  · rintro ⟨bs_v, bs_vs, henc_v, hlen_v, henc_vs, rfl⟩
    unfold Ty.encodeArrayElems
    have hlen_eq : (SpecList.len bs_v == elemSz.bytes) = true := by
      simp [SpecList.len, Size.bytes, hlen_v]
    simp only [henc_v, hlen_eq, assertM, ↓reduceIte, henc_vs, Bind.bind, Pure.pure,
      ITree.bind, ITree.pure]

private theorem decodeArrayElems_cons_iff (T : Type) [Target T] {Prov : Type} [BEq Prov]
    (elem : Ty) (elemSz : Size) (v : Value Prov) (vs : List (Value Prov))
    (bs : SpecList (AbstractByte Prov))
    (hlen : bs.length = (v :: vs).length * elemSz.raw) :
    OptionT.run (Ty.decodeArrayElems T bs elem elemSz 0 (v :: vs).length) = ITree.ret (some (v :: vs)) ↔
      ∃ bs_v bs_vs,
        OptionT.run (elem.decode T bs_v) = ITree.ret (some v) ∧
        bs_v.length = elemSz.raw ∧
        bs_vs.length = vs.length * elemSz.raw ∧
        OptionT.run (Ty.decodeArrayElems T bs_vs elem elemSz 0 vs.length) = ITree.ret (some vs) ∧
        bs = bs_v ++ bs_vs := by
  have hstep : ∀ (bs_v bs_vs : SpecList (AbstractByte Prov)),
      bs_v.length = elemSz.raw →
      _root_.Iff
        (OptionT.run (Ty.decodeArrayElems T (bs_v ++ bs_vs) elem elemSz 0 (vs.length + 1)) =
          ITree.ret (some (v :: vs)))
        (OptionT.run (elem.decode T bs_v) = ITree.ret (some v) ∧
         OptionT.run (Ty.decodeArrayElems T bs_vs elem elemSz 0 vs.length) = ITree.ret (some vs)) := by
    intro bs_v bs_vs hlen_v
    have hsub : (bs_v ++ bs_vs).subsliceWithLengthM (Int.ofNat 0 * elemSz.bytes) elemSz.bytes =
        ITree.ret bs_v := by
      have h0 : Int.ofNat 0 * elemSz.bytes = Int.ofNat 0 := by simp
      have hsz : elemSz.bytes = Int.ofNat elemSz.raw := rfl
      rw [h0, hsz, subsliceWithLengthM_eq_subsliceBytes (bs_v ++ bs_vs) 0 elemSz.raw
        (by simp [List.length_append, hlen_v])]
      simp [subsliceBytes, List.take_append_of_le_length (Nat.le_of_eq hlen_v.symm),
        List.take_of_length_le (Nat.le_of_eq hlen_v)]
    have hshift := decodeArrayElems_shift_right T bs_v bs_vs elem elemSz 1
      (by simpa using hlen_v) 0 vs.length
    simp only [Nat.add_zero] at hshift
    conv => lhs; lhs; arg 1; unfold Ty.decodeArrayElems
    rw [opt_bind_some' _ bs_v _ (opt_lift_ret' _ bs_v hsub)]
    simp only [Nat.zero_add, hshift]
    constructor
    · intro h
      obtain ⟨v', hv', h1⟩ := optionT_run_bind_eq_ret _ _ _ h
      obtain ⟨vs', hvs', hret⟩ := optionT_run_bind_eq_ret _ _ _ h1
      have heq := optionT_run_pure_eq _ _ hret
      simp only [List.cons.injEq] at heq
      rcases heq with ⟨rfl, rfl⟩
      exact ⟨hv', hvs'⟩
    · rintro ⟨hv, hvs⟩
      rw [opt_bind_some' _ v _ hv, opt_bind_some' _ vs _ hvs]
      exact optionT_run_pure_self (v :: vs)
  constructor
  · intro h
    let bs_v := bs.take elemSz.raw
    let bs_vs := bs.drop elemSz.raw
    have hle : elemSz.raw ≤ bs.length := by
      rw [hlen, List.length_cons, Nat.succ_mul]; omega
    have hlen_v : bs_v.length = elemSz.raw := List.length_take_of_le hle
    have hlen_vs : bs_vs.length = vs.length * elemSz.raw := by
      simp only [bs_vs, List.length_drop, hlen, List.length_cons, Nat.succ_mul]; omega
    have happ : bs = bs_v ++ bs_vs := (List.take_append_drop elemSz.raw bs).symm
    have h' : OptionT.run (Ty.decodeArrayElems T (bs_v ++ bs_vs) elem elemSz 0 (vs.length + 1)) =
        ITree.ret (some (v :: vs)) := by
      rw [← happ]; exact h
    obtain ⟨hdec_v, hdec_vs⟩ := (hstep bs_v bs_vs hlen_v).mp h'
    exact ⟨bs_v, bs_vs, hdec_v, hlen_v, hlen_vs, hdec_vs, happ⟩
  · rintro ⟨bs_v, bs_vs, hdec_v, hlen_v, _, hdec_vs, rfl⟩
    exact (hstep bs_v bs_vs hlen_v).mpr ⟨hdec_v, hdec_vs⟩

private theorem decodeArrayElems_of_encodeArrayElems (T : Type) [Target T]
    (prog : Program) (elem : Ty) (elemSz : Size) (elemAl : Align)
    (helem_wf : elem.Wf T prog) (helay : elem.layout? T = some (.Sized elemSz elemAl)) :
    ∀ (vals : List (Value (BasicProvenance Unit))) (bs : SpecList (AbstractByte (BasicProvenance Unit))),
      ArrayElemsValid T prog elem vals →
      Ty.encodeArrayElems T elem elemSz vals = ITree.ret bs →
      bs.length = vals.length * elemSz.raw ∧
      OptionT.run (Ty.decodeArrayElems T bs elem elemSz 0 vals.length) = ITree.ret (some vals)
  | [], bs, _, henc => by
    unfold Ty.encodeArrayElems at henc
    simp only [Pure.pure, ITree.pure, ITree.ret.injEq] at henc
    subst henc
    exact ⟨by simp, by simp [Ty.decodeArrayElems]; rfl⟩
  | v :: vs, bs, hval, henc => by
    obtain ⟨bs_v, bs_vs, henc_v, hlen_v, henc_vs, rfl⟩ :=
      (encodeArrayElems_cons_iff T prog elem elemSz elemAl helem_wf helay v vs bs).mp henc
    unfold ArrayElemsValid at hval
    obtain ⟨hv_val, hvs_val⟩ := hval
    have hdec_v := _root_.MiniRust.Ty.decode_encode_roundtrip_ret (T := T) (Prov := BasicProvenance Unit)
      prog elem v bs_v helem_wf hv_val (by rw [henc_v]; rfl)
    obtain ⟨hlen_vs, hdec_vs⟩ :=
      decodeArrayElems_of_encodeArrayElems T prog elem elemSz elemAl helem_wf helay vs bs_vs hvs_val henc_vs
    have hlen_all : (bs_v ++ bs_vs).length = (v :: vs).length * elemSz.raw := by
      simp only [List.length_append, hlen_v, hlen_vs, List.length_cons, Nat.succ_mul]; omega
    exact ⟨hlen_all, (decodeArrayElems_cons_iff T elem elemSz v vs (bs_v ++ bs_vs) hlen_all).mpr
      ⟨bs_v, bs_vs, hdec_v, hlen_v, hlen_vs, hdec_vs, rfl⟩⟩

private theorem decode_array_iff (T : Type) [Target T] {Prov : Type} [BEq Prov]
    (elem : Ty) (count : _root_.Int) (esz : Size) (eal : Align)
    (bs : SpecList (AbstractByte Prov)) (v : Value Prov)
    (hcnt : 0 ≤ count)
    (helay : elem.layout? T = some (.Sized esz eal)) :
    OptionT.run ((Ty.Array elem count).decode T bs) = ITree.ret (some v) ↔
      bs.length = count.toNat * esz.raw ∧
      ∃ vals, v = .Tuple vals ∧
        OptionT.run (Ty.decodeArrayElems T bs elem esz 0 count.toNat) = ITree.ret (some vals) := by
  have hlay_ret := Ty.layout_eq_ret_of_layout? T elem (.Sized esz eal) helay
  have hnn : ¬ (esz.bytes * count < 0) := Int.not_lt.mpr (Int.mul_nonneg (Int.natCast_nonneg _) hcnt)
  let fsz : Size := ⟨(esz.bytes * count).toNat⟩
  have hsb : Size.fromBytes (esz.bytes * count) = some fsz := by simp [Size.fromBytes, hnn, fsz]
  have hmul : esz.mulM count = ITree.ret fsz := by simp [Size.mulM, hsb, Option.unwrapM, Pure.pure, ITree.pure]
  have hsz_eq : fsz.raw = count.toNat * esz.raw := by
    simp only [fsz, Size.bytes]
    have hce : count = Int.ofNat count.toNat := (Int.toNat_of_nonneg hcnt).symm
    conv => lhs; arg 1; arg 2; rw [hce]
    simp only [Int.ofNat_eq_natCast, ← Int.natCast_mul, Int.toNat_natCast]; exact Nat.mul_comm _ _
  constructor
  · intro hdec
    unfold Ty.decode at hdec
    rw [opt_bind_some' _ (LayoutStrategy.Sized esz eal) _ (opt_lift_ret' _ _ hlay_ret),
        opt_bind_some' _ esz _ (opt_lift_ret' _ _ (by simp [LayoutStrategy.expectSize, Pure.pure, ITree.pure])),
        opt_bind_some' _ fsz _ (opt_lift_ret' _ _ hmul)] at hdec
    by_cases hlen : (SpecList.len bs != fsz.bytes) = true
    · simp only [hlen, ↓reduceIte, specPanic, bind] at hdec
      cases hdec
    · simp only [hlen, Bool.false_eq_true, ↓reduceIte] at hdec
      have hblen : bs.length = count.toNat * esz.raw := by
        have hbeq : (SpecList.len bs == fsz.bytes) = true := by
          cases h : (SpecList.len bs == fsz.bytes) <;> simp_all [bne]
        have := Int.ofNat.inj (by simpa [SpecList.len, Size.bytes] using beq_iff_eq.mp hbeq)
        omega
      obtain ⟨vals, hdec_arr, hret⟩ := optionT_run_bind_eq_ret _ _ _ hdec
      exact ⟨hblen, vals, (optionT_run_pure_eq _ _ hret).symm, hdec_arr⟩
  · rintro ⟨hlen, vals, rfl, hdec_arr⟩
    unfold Ty.decode
    rw [opt_bind_some' _ (LayoutStrategy.Sized esz eal) _ (opt_lift_ret' _ _ hlay_ret),
        opt_bind_some' _ esz _ (opt_lift_ret' _ _ (by simp [LayoutStrategy.expectSize, Pure.pure, ITree.pure])),
        opt_bind_some' _ fsz _ (opt_lift_ret' _ _ hmul)]
    have hb : (SpecList.len bs != fsz.bytes) = false := by simp [SpecList.len, Size.bytes, hlen, hsz_eq]
    simp only [hb, Bool.false_eq_true, ↓reduceIte]
    rw [opt_bind_some' _ vals _ hdec_arr]
    exact optionT_run_pure_self (Value.Tuple vals)

private theorem decodeArrayElems_to_bigSepL (T : Type) [Target T] {GF : BundledGFunctors} [G : BasicMemGS T GF]
    (env : GlobalEnv (BasicMem T)) (p : Place (BasicProvenance Unit)) (dq : DFrac)
    (id : AllocId) (off : Offset)
    (elem : Ty) (elemSz : Size) (elemAl : Align)
    (helem_wf : elem.Wf T env.prog) (helay : elem.layout? T = some (.Sized elemSz elemAl)) :
    ∀ (vals : List (Value (BasicProvenance Unit))) (startIdx : Nat),
      ⊢@{IProp GF} place_meta T (placeOffset p Size.ZERO) elem id off -∗
        (∃ bs : List ByteVal,
          ⌜bs.length = vals.length * elemSz.raw ∧
            OptionT.run (Ty.decodeArrayElems T bs elem elemSz 0 vals.length) = ITree.ret (some vals)⌝ ∗
            alloc_slice_pts (T := T) id ⟨off.bytesNat + startIdx * elemSz.raw⟩ dq bs ∗
            array_elems_valid T env elem vals) -∗
          ([∗list] i ↦ v ∈ vals,
            place_pts T env (placeOffset p ⟨(startIdx + i) * elemSz.raw⟩) dq v elem)
  | [], _ => by
    iintro _ _
    iapply (BigSepL.bigSepL_nil (PROP := IProp GF)).mpr
    itrivial
  | v :: vs, startIdx => by
    have ih := decodeArrayElems_to_bigSepL (GF := GF) T env p dq id off elem elemSz elemAl helem_wf helay vs (startIdx + 1)
    iintro #Hm0 ⟨%bs, ⟨%hlen_bs, %hdec⟩, Hsl, Hval⟩
    ihave #Hm_elem := (place_meta_layout_size T (placeOffset p Size.ZERO) elem id off) $$ Hm0
    icases Hm_elem with ⟨⟨%sz', %al', %hlay', %hal0⟩, _⟩
    rw [helay] at hlay'; cases hlay'
    simp only [placeOffset_addr, Size.ZERO, Size.bytes] at hal0
    have hal_base : elemAl.isAligned p.ptr.thin_pointer.addr = true := by
      simpa using hal0
    have hdvd : elemSz.bytes % elemAl.bytes = 0 :=
      Ty.wf_layout_sized_aligned T env.prog elem elemSz elemAl helem_wf helay
    have hal_start : elemAl.isAligned (p.ptr.thin_pointer.addr + (⟨startIdx * elemSz.raw⟩ : Offset).bytes) = true :=
      array_elem_aligned_step hal_base hdvd startIdx
    have hm_shift : place_meta T (placeOffset p Size.ZERO) elem id off ⊢@{IProp GF}
        place_meta T (placeOffset p ⟨startIdx * elemSz.raw⟩) elem id ⟨off.bytesNat + startIdx * elemSz.raw⟩ := by
      have hs := place_meta_shift (GF := GF) T (placeOffset p Size.ZERO) elem elem id off
        ⟨startIdx * elemSz.raw⟩ elemSz elemAl helay
        (by simpa [placeOffset_addr, Size.ZERO, Size.bytes] using hal_start)
      simpa [placeOffset_placeOffset, Size.ZERO, Size.bytesNat] using hs
    ihave #Hm_start := hm_shift $$ Hm0
    obtain ⟨bs_v, bs_vs, hdec_v, hlen_v, hlen_vs, hdec_vs, rfl⟩ :=
      (decodeArrayElems_cons_iff T elem elemSz v vs bs hlen_bs).mp hdec
    have hsp := alloc_slice_pts_append (T := T) (GF := GF) id ⟨off.bytesNat + startIdx * elemSz.raw⟩ dq bs_v bs_vs
    have hoff_eq : (⟨({ raw := off.bytesNat + startIdx * elemSz.raw } : Offset).bytesNat + bs_v.length⟩ : Offset) =
        ⟨off.bytesNat + (startIdx + 1) * elemSz.raw⟩ := by
      simp only [Size.bytesNat, hlen_v]; congr 1; simp [Nat.add_mul]; omega
    rw [hoff_eq] at hsp
    icases hsp.mp $$ Hsl with ⟨Hsl_v, Hsl_vs⟩
    icases (show array_elems_valid T env elem (v :: vs) ⊢@{IProp GF}
        val_valid T env v elem ∗ array_elems_valid T env elem vs from by
      conv => lhs; unfold array_elems_valid) $$ Hval with ⟨Hv, Hvs⟩
    iapply (BigSepL.bigSepL_cons (PROP := IProp GF)).mpr
    isplitl [Hsl_v Hv]
    · unfold place_pts
      iexists bs_v
      isplitr; · ipureintro; exact hdec_v
      isplitl [Hsl_v]
      · iapply (place_pts_raw_iff_meta T env (placeOffset p ⟨startIdx * elemSz.raw⟩) dq bs_v elem).mpr
        iexists id, ⟨off.bytesNat + startIdx * elemSz.raw⟩, elemSz, elemAl
        isplitr; · ipureintro; exact ⟨helay, hlen_v⟩
        isplitr; · iexact Hm_start
        iexact Hsl_v
      · iexact Hv
    · have heq_tail : (([∗list] i ↦ w ∈ vs,
            place_pts T env (placeOffset p ⟨(startIdx + (i + 1)) * elemSz.raw⟩) dq w elem) : IProp GF) =
          ([∗list] i ↦ w ∈ vs,
            place_pts T env (placeOffset p ⟨(startIdx + 1 + i) * elemSz.raw⟩) dq w elem) := by
        apply BigSepL.bigSepL_eq; intro k w _
        have hadd : startIdx + (k + 1) = startIdx + 1 + k := by omega
        rw [hadd]
      rw [heq_tail]
      iapply ih $$ Hm0
      iexists bs_vs
      isplitr; · ipureintro; exact ⟨hlen_vs, hdec_vs⟩
      isplitl [Hsl_vs]; · iexact Hsl_vs
      iexact Hvs

private theorem bigSepL_to_decodeArrayElems (T : Type) [Target T] {GF : BundledGFunctors} [G : BasicMemGS T GF]
    (env : GlobalEnv (BasicMem T)) (p : Place (BasicProvenance Unit)) (dq : DFrac)
    (id : AllocId) (off : Offset)
    (elem : Ty) (elemSz : Size) (elemAl : Align)
    (helem_wf : elem.Wf T env.prog) (helay : elem.layout? T = some (.Sized elemSz elemAl)) :
    ∀ (vals : List (Value (BasicProvenance Unit))) (startIdx : Nat),
      ⊢@{IProp GF} place_meta T (placeOffset p Size.ZERO) elem id off -∗
        ([∗list] i ↦ v ∈ vals,
          place_pts T env (placeOffset p ⟨(startIdx + i) * elemSz.raw⟩) dq v elem) -∗
        (∃ bs : List ByteVal,
          ⌜bs.length = vals.length * elemSz.raw ∧
            OptionT.run (Ty.decodeArrayElems T bs elem elemSz 0 vals.length) = ITree.ret (some vals)⌝ ∗
          alloc_slice_pts (T := T) id ⟨off.bytesNat + startIdx * elemSz.raw⟩ dq bs ∗
          array_elems_valid T env elem vals)
  | [], _ => by
    iintro _ _
    iexists []
    isplitr; · ipureintro; exact ⟨by simp, by simp [Ty.decodeArrayElems]; rfl⟩
    isplitr
    · unfold alloc_slice_pts; itrivial
    · unfold array_elems_valid; itrivial
  | v :: vs, startIdx => by
    have ih := bigSepL_to_decodeArrayElems (GF := GF) T env p dq id off elem elemSz elemAl helem_wf helay vs (startIdx + 1)
    iintro #Hm0 Hlist
    ihave #Hm_elem := (place_meta_layout_size T (placeOffset p Size.ZERO) elem id off) $$ Hm0
    icases Hm_elem with ⟨⟨%sz', %al', %hlay', %hal0⟩, _⟩
    rw [helay] at hlay'; cases hlay'
    simp only [placeOffset_addr, Size.ZERO, Size.bytes] at hal0
    have hal_base : elemAl.isAligned p.ptr.thin_pointer.addr = true := by
      simpa using hal0
    have hdvd : elemSz.bytes % elemAl.bytes = 0 :=
      Ty.wf_layout_sized_aligned T env.prog elem elemSz elemAl helem_wf helay
    have hal_start : elemAl.isAligned (p.ptr.thin_pointer.addr + (⟨startIdx * elemSz.raw⟩ : Offset).bytes) = true :=
      array_elem_aligned_step hal_base hdvd startIdx
    have hm_shift : place_meta T (placeOffset p Size.ZERO) elem id off ⊢@{IProp GF}
        place_meta T (placeOffset p ⟨startIdx * elemSz.raw⟩) elem id ⟨off.bytesNat + startIdx * elemSz.raw⟩ := by
      have hs := place_meta_shift (GF := GF) T (placeOffset p Size.ZERO) elem elem id off
        ⟨startIdx * elemSz.raw⟩ elemSz elemAl helay
        (by simpa [placeOffset_addr, Size.ZERO, Size.bytes] using hal_start)
      simpa [placeOffset_placeOffset, Size.ZERO, Size.bytesNat] using hs
    ihave #Hm_start := hm_shift $$ Hm0
    icases (BigSepL.bigSepL_cons (PROP := IProp GF)).mp $$ Hlist with ⟨Hv_pts, Hrest_pts⟩
    have heq_tail : (([∗list] i ↦ w ∈ vs,
          place_pts T env (placeOffset p ⟨(startIdx + (i + 1)) * elemSz.raw⟩) dq w elem) : IProp GF) =
        ([∗list] i ↦ w ∈ vs,
          place_pts T env (placeOffset p ⟨(startIdx + 1 + i) * elemSz.raw⟩) dq w elem) := by
      apply BigSepL.bigSepL_eq; intro k w _
      have hadd : startIdx + (k + 1) = startIdx + 1 + k := by omega
      rw [hadd]
    icases (show ([∗list] i ↦ w ∈ vs,
          place_pts T env (placeOffset p ⟨(startIdx + (i + 1)) * elemSz.raw⟩) dq w elem) ⊢@{IProp GF}
        ([∗list] i ↦ w ∈ vs,
          place_pts T env (placeOffset p ⟨(startIdx + 1 + i) * elemSz.raw⟩) dq w elem) from
      by rw [heq_tail]) $$ Hrest_pts with Hrest_pts'
    icases ih $$ Hm0 Hrest_pts' with ⟨%bs_vs, ⟨%hlen_vs, %hdec_vs⟩, Hsl_vs, Hvs⟩
    unfold place_pts
    icases Hv_pts with ⟨%bs_v, %hdec_v, Hraw_v, Hv⟩
    icases (place_pts_raw_iff_meta T env (placeOffset p ⟨startIdx * elemSz.raw⟩) dq bs_v elem).mp $$ Hraw_v with
      ⟨%id_v, %off_v, %sz_v, %al_v, ⟨%hlay_v, %hlen_v⟩, #Hm_v, Hsl_v⟩
    rw [helay] at hlay_v; cases hlay_v
    ihave %heq_meta := place_meta_agree T (placeOffset p ⟨startIdx * elemSz.raw⟩) elem
      id_v id off_v ⟨off.bytesNat + startIdx * elemSz.raw⟩ $$ Hm_v Hm_start
    obtain ⟨hid_eq, hoff_eq⟩ := heq_meta
    subst hid_eq; subst hoff_eq
    have hlen_v' : bs_v.length = elemSz.raw := hlen_v
    have hlen_all : (bs_v ++ bs_vs).length = (v :: vs).length * elemSz.raw := by
      simp only [List.length_append, hlen_v', hlen_vs, List.length_cons, Nat.succ_mul]; omega
    have hdec_all := (decodeArrayElems_cons_iff T elem elemSz v vs (bs_v ++ bs_vs) hlen_all).mpr
      ⟨bs_v, bs_vs, hdec_v, hlen_v', hlen_vs, hdec_vs, rfl⟩
    iexists (bs_v ++ bs_vs)
    isplitr; · ipureintro; exact ⟨hlen_all, hdec_all⟩
    isplitl [Hsl_v Hsl_vs]
    · have hsp := alloc_slice_pts_append (T := T) (GF := GF) id_v ⟨off.bytesNat + startIdx * elemSz.raw⟩ dq bs_v bs_vs
      have hoff_eq : (⟨({ raw := off.bytesNat + startIdx * elemSz.raw } : Offset).bytesNat + bs_v.length⟩ : Offset) =
          ⟨off.bytesNat + (startIdx + 1) * elemSz.raw⟩ := by
        simp only [Size.bytesNat, hlen_v']; congr 1; simp [Nat.add_mul]; omega
      rw [hoff_eq] at hsp
      iapply hsp.mpr
      isplitl [Hsl_v]; · iexact Hsl_v
      iexact Hsl_vs
    · iapply (show val_valid T env v elem ∗ array_elems_valid T env elem vs ⊢@{IProp GF}
          array_elems_valid T env elem (v :: vs) from by
        conv => rhs; unfold array_elems_valid)
      isplitl [Hv]; · iexact Hv
      iexact Hvs

private theorem uninit_array_to_bigSepL (T : Type) [Target T] {GF : BundledGFunctors} [G : BasicMemGS T GF]
    (env : GlobalEnv (BasicMem T)) (p : Place (BasicProvenance Unit)) (dq : DFrac)
    (id : AllocId) (off : Offset)
    (elem : Ty) (elemSz : Size) (elemAl : Align)
    (helem_wf : elem.Wf T env.prog) (helay : elem.layout? T = some (.Sized elemSz elemAl)) :
    ∀ (n startIdx : Nat),
      ⊢@{IProp GF} place_meta T (placeOffset p Size.ZERO) elem id off -∗
        (∃ bs : List ByteVal, ⌜bs.length = n * elemSz.raw⌝ ∗
            alloc_slice_pts (T := T) id ⟨off.bytesNat + startIdx * elemSz.raw⟩ dq bs) -∗
          ([∗list] i ∈ List.range n,
            place_pts_uninit T env (placeOffset p ⟨(startIdx + i) * elemSz.raw⟩) dq elem)
  | 0, _ => by
    iintro _ _
    simp only [List.range_zero]
    iapply (BigSepL.bigSepL_nil (PROP := IProp GF)).mpr
    itrivial
  | n + 1, startIdx => by
    have ih := uninit_array_to_bigSepL (GF := GF) T env p dq id off elem elemSz elemAl helem_wf helay n (startIdx + 1)
    iintro #Hm0 ⟨%bs, %hlen, Hsl⟩
    ihave #Hm_elem := (place_meta_layout_size T (placeOffset p Size.ZERO) elem id off) $$ Hm0
    icases Hm_elem with ⟨⟨%sz', %al', %hlay', %hal0⟩, _⟩
    rw [helay] at hlay'; cases hlay'
    simp only [placeOffset_addr, Size.ZERO, Size.bytes] at hal0
    have hal_base : elemAl.isAligned p.ptr.thin_pointer.addr = true := by
      simpa using hal0
    have hdvd : elemSz.bytes % elemAl.bytes = 0 :=
      Ty.wf_layout_sized_aligned T env.prog elem elemSz elemAl helem_wf helay
    have hal_start : elemAl.isAligned (p.ptr.thin_pointer.addr + (⟨startIdx * elemSz.raw⟩ : Offset).bytes) = true :=
      array_elem_aligned_step hal_base hdvd startIdx
    have hm_shift : place_meta T (placeOffset p Size.ZERO) elem id off ⊢@{IProp GF}
        place_meta T (placeOffset p ⟨startIdx * elemSz.raw⟩) elem id ⟨off.bytesNat + startIdx * elemSz.raw⟩ := by
      have hs := place_meta_shift (GF := GF) T (placeOffset p Size.ZERO) elem elem id off
        ⟨startIdx * elemSz.raw⟩ elemSz elemAl helay
        (by simpa [placeOffset_addr, Size.ZERO, Size.bytes] using hal_start)
      simpa [placeOffset_placeOffset, Size.ZERO, Size.bytesNat] using hs
    ihave #Hm_start := hm_shift $$ Hm0
    rw [list_range_succ_zero]
    have hmap_eq : (([∗list] i ∈ (List.range n).map (· + 1),
          place_pts_uninit T env (placeOffset p ⟨(startIdx + i) * elemSz.raw⟩) dq elem) : IProp GF) =
        ([∗list] i ∈ List.range n,
          place_pts_uninit T env (placeOffset p ⟨(startIdx + 1 + i) * elemSz.raw⟩) dq elem) := by
      rw [BigSepL.bigSepL_map]
      apply BigSepL.bigSepL_eq; intro k j _
      have hadd : startIdx + (j + 1) = startIdx + 1 + j := by omega
      rw [hadd]
    have hlen_ge : elemSz.raw ≤ bs.length := by
      rw [hlen, Nat.succ_mul]; omega
    have hsp := alloc_slice_pts_split_at (T := T) (GF := GF) id ⟨off.bytesNat + startIdx * elemSz.raw⟩ dq bs elemSz.raw hlen_ge
    have hoff_eq : (⟨({ raw := off.bytesNat + startIdx * elemSz.raw } : Offset).bytesNat + elemSz.raw⟩ : Offset) =
        ⟨off.bytesNat + (startIdx + 1) * elemSz.raw⟩ := by
      simp only [Size.bytesNat]; congr 1; simp [Nat.add_mul]; omega
    rw [hoff_eq] at hsp
    icases hsp.mp $$ Hsl with ⟨Hsl0, Hsl_rest⟩
    iapply (BigSepL.bigSepL_cons (PROP := IProp GF)).mpr
    isplitl [Hsl0]
    · unfold place_pts_uninit
      iexists (bs.take elemSz.raw)
      iapply (place_pts_raw_iff_meta T env (placeOffset p ⟨startIdx * elemSz.raw⟩) dq _ elem).mpr
      iexists id, ⟨off.bytesNat + startIdx * elemSz.raw⟩, elemSz, elemAl
      isplitr; · ipureintro; exact ⟨helay, by simp [Size.bytesNat, List.length_take_of_le hlen_ge]⟩
      isplitr; · iexact Hm_start
      iexact Hsl0
    · rw [hmap_eq]
      iapply ih $$ Hm0
      iexists (bs.drop elemSz.raw)
      isplitr; · ipureintro; simp only [List.length_drop, hlen, Nat.succ_mul]; omega
      iexact Hsl_rest

private theorem bigSepL_to_uninit_array (T : Type) [Target T] {GF : BundledGFunctors} [G : BasicMemGS T GF]
    (env : GlobalEnv (BasicMem T)) (p : Place (BasicProvenance Unit)) (dq : DFrac)
    (id : AllocId) (off : Offset)
    (elem : Ty) (elemSz : Size) (elemAl : Align)
    (helem_wf : elem.Wf T env.prog) (helay : elem.layout? T = some (.Sized elemSz elemAl)) :
    ∀ (n startIdx : Nat),
      ⊢@{IProp GF} place_meta T (placeOffset p Size.ZERO) elem id off -∗
        ([∗list] i ∈ List.range n,
          place_pts_uninit T env (placeOffset p ⟨(startIdx + i) * elemSz.raw⟩) dq elem) -∗
        (∃ bs : List ByteVal, ⌜bs.length = n * elemSz.raw⌝ ∗
          alloc_slice_pts (T := T) id ⟨off.bytesNat + startIdx * elemSz.raw⟩ dq bs)
  | 0, _ => by
    iintro _ _
    iexists []
    isplitr; · ipureintro; simp
    unfold alloc_slice_pts; itrivial
  | n + 1, startIdx => by
    have ih := bigSepL_to_uninit_array (GF := GF) T env p dq id off elem elemSz elemAl helem_wf helay n (startIdx + 1)
    iintro #Hm0 Hlist
    ihave #Hm_elem := (place_meta_layout_size T (placeOffset p Size.ZERO) elem id off) $$ Hm0
    icases Hm_elem with ⟨⟨%sz', %al', %hlay', %hal0⟩, _⟩
    rw [helay] at hlay'; cases hlay'
    simp only [placeOffset_addr, Size.ZERO, Size.bytes] at hal0
    have hal_base : elemAl.isAligned p.ptr.thin_pointer.addr = true := by
      simpa using hal0
    have hdvd : elemSz.bytes % elemAl.bytes = 0 :=
      Ty.wf_layout_sized_aligned T env.prog elem elemSz elemAl helem_wf helay
    have hal_start : elemAl.isAligned (p.ptr.thin_pointer.addr + (⟨startIdx * elemSz.raw⟩ : Offset).bytes) = true :=
      array_elem_aligned_step hal_base hdvd startIdx
    have hm_shift : place_meta T (placeOffset p Size.ZERO) elem id off ⊢@{IProp GF}
        place_meta T (placeOffset p ⟨startIdx * elemSz.raw⟩) elem id ⟨off.bytesNat + startIdx * elemSz.raw⟩ := by
      have hs := place_meta_shift (GF := GF) T (placeOffset p Size.ZERO) elem elem id off
        ⟨startIdx * elemSz.raw⟩ elemSz elemAl helay
        (by simpa [placeOffset_addr, Size.ZERO, Size.bytes] using hal_start)
      simpa [placeOffset_placeOffset, Size.ZERO, Size.bytesNat] using hs
    ihave #Hm_start := hm_shift $$ Hm0
    icases (show ([∗list] i ∈ List.range (n + 1),
          place_pts_uninit T env (placeOffset p ⟨(startIdx + i) * elemSz.raw⟩) dq elem) ⊢@{IProp GF}
        ([∗list] i ∈ 0 :: (List.range n).map (· + 1),
          place_pts_uninit T env (placeOffset p ⟨(startIdx + i) * elemSz.raw⟩) dq elem) from
      by rw [list_range_succ_zero]) $$ Hlist with Hlist'
    have hmap_eq : (([∗list] i ∈ (List.range n).map (· + 1),
          place_pts_uninit T env (placeOffset p ⟨(startIdx + i) * elemSz.raw⟩) dq elem) : IProp GF) =
        ([∗list] i ∈ List.range n,
          place_pts_uninit T env (placeOffset p ⟨(startIdx + 1 + i) * elemSz.raw⟩) dq elem) := by
      rw [BigSepL.bigSepL_map]
      apply BigSepL.bigSepL_eq; intro k j _
      have hadd : startIdx + (j + 1) = startIdx + 1 + j := by omega
      rw [hadd]
    icases (BigSepL.bigSepL_cons (PROP := IProp GF)).mp $$ Hlist' with ⟨H0, Hrest⟩
    icases (show ([∗list] i ∈ (List.range n).map (· + 1),
          place_pts_uninit T env (placeOffset p ⟨(startIdx + i) * elemSz.raw⟩) dq elem) ⊢@{IProp GF}
        ([∗list] i ∈ List.range n,
          place_pts_uninit T env (placeOffset p ⟨(startIdx + 1 + i) * elemSz.raw⟩) dq elem) from
      by rw [hmap_eq]) $$ Hrest with Hrest'
    icases ih $$ Hm0 Hrest' with ⟨%bs_rest, %hlen_rest, Hsl_rest⟩
    icases (show place_pts_uninit T env (placeOffset p ⟨(startIdx + 0) * elemSz.raw⟩) dq elem ⊢@{IProp GF}
        ∃ bs0, place_pts_raw T env (placeOffset p ⟨startIdx * elemSz.raw⟩) dq bs0 elem from by
      unfold place_pts_uninit; simp only [Nat.add_zero]; exact .rfl) $$ H0 with ⟨%bs0, Hraw0⟩
    icases (place_pts_raw_iff_meta T env (placeOffset p ⟨startIdx * elemSz.raw⟩) dq bs0 elem).mp $$ Hraw0 with
      ⟨%id0, %off0, %sz0, %al0, ⟨%hlay0, %hlen0⟩, #Hm0', Hsl0⟩
    rw [helay] at hlay0; cases hlay0
    ihave %heq_meta := place_meta_agree T (placeOffset p ⟨startIdx * elemSz.raw⟩) elem
      id0 id off0 ⟨off.bytesNat + startIdx * elemSz.raw⟩ $$ Hm0' Hm_start
    obtain ⟨hid_eq, hoff_eq⟩ := heq_meta
    subst hid_eq; subst hoff_eq
    have hlen0' : bs0.length = elemSz.raw := hlen0
    iexists (bs0 ++ bs_rest)
    isplitr
    · ipureintro
      simp only [List.length_append, hlen0', hlen_rest, Nat.succ_mul]; omega
    · have hsp := alloc_slice_pts_append (T := T) (GF := GF) id0 ⟨off.bytesNat + startIdx * elemSz.raw⟩ dq bs0 bs_rest
      have hoff_eq : (⟨({ raw := off.bytesNat + startIdx * elemSz.raw } : Offset).bytesNat + bs0.length⟩ : Offset) =
          ⟨off.bytesNat + (startIdx + 1) * elemSz.raw⟩ := by
        simp only [Size.bytesNat, hlen0']; congr 1; simp [Nat.add_mul]; omega
      rw [hoff_eq] at hsp
      iapply hsp.mpr
      isplitl [Hsl0]; · iexact Hsl0
      iexact Hsl_rest

end ArrayEncodeAndLayoutHelpers

section ArrayAlgebra

/-- Full-split `⊣⊢` decomposition of `place_pts` for an array `.Array elem count`
into `place_meta`, element count equality `vals.length = count.toNat`, and
a `BigSepL` of per-element `place_pts`. -/
theorem place_pts_array_split (T : Type) [Target T] {GF : BundledGFunctors} [G : BasicMemGS T GF]
    (env : GlobalEnv (BasicMem T)) (p : Place (BasicProvenance Unit)) (dq : DFrac)
    (vals : List (Value (BasicProvenance Unit)))
    (elem : Ty) (count : _root_.Int) (elemSz : Size) (elemAl : Align)
    (hwf : (Ty.Array elem count).Wf T env.prog)
    (helay : elem.layout? T = some (.Sized elemSz elemAl)) :
    place_pts T env p dq (.Tuple vals) (.Array elem count) ⊣⊢@{IProp GF}
      ∃ id, ∃ off, place_meta T p (.Array elem count) id off ∗
        ⌜vals.length = count.toNat⌝ ∗
        ([∗list] i ↦ v ∈ vals, place_pts T env (placeOffset p ⟨i * elemSz.raw⟩) dq v elem) := by
  obtain ⟨hcnt, helem_wf, hdvd, hlay_arr⟩ :=
    Ty.wf_array_layout T env.prog elem count elemSz elemAl hwf helay
  let arrTy := Ty.Array elem count
  let totalSz : Size := ⟨count.toNat * elemSz.raw⟩
  isplit
  · iintro Hpts
    icases place_pts_decode T env p dq (.Tuple vals) arrTy $$ Hpts with ⟨%bs, %hdec, Hraw, Hval⟩
    icases (place_pts_raw_iff_meta T env p dq bs arrTy).mp $$ Hraw with
      ⟨%id, %off, %sz', %al', ⟨%hlay', %hlen_bs⟩, #Hm, Hsl⟩
    rw [hlay_arr] at hlay'; cases hlay'
    icases (show val_valid T env (.Tuple vals) arrTy ⊢@{IProp GF}
        ⌜SpecList.len vals = count⌝ ∗ array_elems_valid T env elem vals from by
      unfold val_valid; exact .rfl) $$ Hval with ⟨%hlen_vals, Hfv⟩
    have hlen_vals' : vals.length = count.toNat := by
      have hce : count = Int.ofNat count.toNat := (Int.toNat_of_nonneg hcnt).symm
      simp only [SpecList.len] at hlen_vals
      rw [hce] at hlen_vals
      exact Int.ofNat.inj hlen_vals
    obtain ⟨hlen_bs', vals', heq_vals, hdec_elems⟩ :=
      (decode_array_iff T elem count elemSz elemAl bs (.Tuple vals) hcnt helay).mp hdec
    cases heq_vals
    rw [← hlen_vals'] at hlen_bs' hdec_elems
    ihave #Hm_arr := (place_meta_layout_size T p arrTy id off) $$ Hm
    icases Hm_arr with ⟨⟨%sz'', %al'', %hlay'', %hal''⟩, _⟩
    rw [hlay_arr] at hlay''; cases hlay''
    have hoff0 : (⟨off.bytesNat + Size.ZERO.bytesNat⟩ : Offset) = off := by
      cases off; simp [Size.ZERO, Size.bytesNat]
    have hm_shift0 := place_meta_shift (GF := GF) T p arrTy elem id off Size.ZERO elemSz elemAl helay
      (by simpa [Size.ZERO, Size.bytes] using hal'')
    rw [hoff0] at hm_shift0
    ihave #Hm0 := hm_shift0 $$ Hm
    iexists id, off
    isplitr; · iexact Hm
    isplitr; · ipureintro; exact hlen_vals'
    have heq0 : (([∗list] i ↦ v ∈ vals,
          place_pts T env (placeOffset p ⟨(0 + i) * elemSz.raw⟩) dq v elem) : IProp GF) =
        ([∗list] i ↦ v ∈ vals,
          place_pts T env (placeOffset p ⟨i * elemSz.raw⟩) dq v elem) := by
      apply BigSepL.bigSepL_eq; intro k w _; simp
    rw [← heq0]
    iapply (decodeArrayElems_to_bigSepL T env p dq id off elem elemSz elemAl helem_wf helay vals 0) $$ Hm0
    iexists bs
    isplitr; · ipureintro; exact ⟨hlen_bs', hdec_elems⟩
    have hoff_sl : (⟨off.bytesNat + 0 * elemSz.raw⟩ : Offset) = off := by
      cases off; simp [Size.bytesNat]
    rw [hoff_sl]
    isplitl [Hsl]; · iexact Hsl
    iexact Hfv
  · iintro ⟨%id, %off, #Hm, %hlen_vals, Helems⟩
    ihave #Hm_arr := (place_meta_layout_size T p arrTy id off) $$ Hm
    icases Hm_arr with ⟨⟨%sz'', %al'', %hlay'', %hal''⟩, _⟩
    rw [hlay_arr] at hlay''; cases hlay''
    have hoff0 : (⟨off.bytesNat + Size.ZERO.bytesNat⟩ : Offset) = off := by
      cases off; simp [Size.ZERO, Size.bytesNat]
    have hm_shift0 := place_meta_shift (GF := GF) T p arrTy elem id off Size.ZERO elemSz elemAl helay
      (by simpa [Size.ZERO, Size.bytes] using hal'')
    rw [hoff0] at hm_shift0
    ihave #Hm0 := hm_shift0 $$ Hm
    have heq0 : (([∗list] i ↦ v ∈ vals,
          place_pts T env (placeOffset p ⟨(0 + i) * elemSz.raw⟩) dq v elem) : IProp GF) =
        ([∗list] i ↦ v ∈ vals,
          place_pts T env (placeOffset p ⟨i * elemSz.raw⟩) dq v elem) := by
      apply BigSepL.bigSepL_eq; intro k w _; simp
    icases (show ([∗list] i ↦ v ∈ vals, place_pts T env (placeOffset p ⟨i * elemSz.raw⟩) dq v elem) ⊢@{IProp GF}
        ([∗list] i ↦ v ∈ vals, place_pts T env (placeOffset p ⟨(0 + i) * elemSz.raw⟩) dq v elem) from
      by rw [heq0]) $$ Helems with Helems'
    icases (bigSepL_to_decodeArrayElems T env p dq id off elem elemSz elemAl helem_wf helay vals 0) $$ Hm0 Helems' with
      ⟨%bs, ⟨%hlen_bs_vals, %hdec_elems⟩, Hsl, Hfv⟩
    have hoff_sl : (⟨off.bytesNat + 0 * elemSz.raw⟩ : Offset) = off := by
      cases off; simp [Size.bytesNat]
    have hlen_bs : bs.length = totalSz.bytesNat := by
      simp only [totalSz, Size.bytesNat, hlen_vals, hlen_bs_vals]
    have hdec_arr : OptionT.run (arrTy.decode T bs) = ITree.ret (some (.Tuple vals)) :=
      (decode_array_iff T elem count elemSz elemAl bs (.Tuple vals) hcnt helay).mpr
        ⟨by rw [← hlen_vals]; exact hlen_bs_vals, vals, rfl, by rw [← hlen_vals]; exact hdec_elems⟩
    unfold place_pts
    iexists bs
    isplitr; · ipureintro; exact hdec_arr
    isplitl [Hsl]
    · iapply (place_pts_raw_iff_meta T env p dq bs arrTy).mpr
      iexists id, off, totalSz, elemAl
      isplitr; · ipureintro; exact ⟨hlay_arr, hlen_bs⟩
      isplitr; · iexact Hm
      rw [hoff_sl]
      iexact Hsl
    · unfold val_valid
      isplitr
      · ipureintro
        have hce' : count = Int.ofNat count.toNat := (Int.toNat_of_nonneg hcnt).symm
        simp only [SpecList.len, hlen_vals, ← hce']
      · iexact Hfv

/-- Uninitialized full-split `⊣⊢` decomposition of `place_pts_uninit` for an array `.Array elem count`
into `place_meta` and `count.toNat` element `place_pts_uninit`s. -/
theorem place_pts_uninit_array_split (T : Type) [Target T] {GF : BundledGFunctors} [G : BasicMemGS T GF]
    (env : GlobalEnv (BasicMem T)) (p : Place (BasicProvenance Unit)) (dq : DFrac)
    (elem : Ty) (count : _root_.Int) (elemSz : Size) (elemAl : Align)
    (hwf : (Ty.Array elem count).Wf T env.prog)
    (helay : elem.layout? T = some (.Sized elemSz elemAl)) :
    place_pts_uninit T env p dq (.Array elem count) ⊣⊢@{IProp GF}
      ∃ id, ∃ off, place_meta T p (.Array elem count) id off ∗
        ([∗list] i ∈ List.range count.toNat,
          place_pts_uninit T env (placeOffset p ⟨i * elemSz.raw⟩) dq elem) := by
  obtain ⟨_, helem_wf, _, hlay_arr⟩ :=
    Ty.wf_array_layout T env.prog elem count elemSz elemAl hwf helay
  let arrTy := Ty.Array elem count
  let totalSz : Size := ⟨count.toNat * elemSz.raw⟩
  isplit
  · iintro Hun
    icases (show place_pts_uninit T env p dq arrTy ⊢@{IProp GF}
        ∃ bs, place_pts_raw T env p dq bs arrTy from by
      unfold place_pts_uninit; exact .rfl) $$ Hun with ⟨%bs, Hraw⟩
    icases (place_pts_raw_iff_meta T env p dq bs arrTy).mp $$ Hraw with
      ⟨%id, %off, %sz', %al', ⟨%hlay', %hlen_bs⟩, #Hm, Hsl⟩
    rw [hlay_arr] at hlay'; cases hlay'
    ihave #Hm_arr := (place_meta_layout_size T p arrTy id off) $$ Hm
    icases Hm_arr with ⟨⟨%sz'', %al'', %hlay'', %hal''⟩, _⟩
    rw [hlay_arr] at hlay''; cases hlay''
    have hoff0 : (⟨off.bytesNat + Size.ZERO.bytesNat⟩ : Offset) = off := by
      cases off; simp [Size.ZERO, Size.bytesNat]
    have hm_shift0 := place_meta_shift (GF := GF) T p arrTy elem id off Size.ZERO elemSz elemAl helay
      (by simpa [Size.ZERO, Size.bytes] using hal'')
    rw [hoff0] at hm_shift0
    ihave #Hm0 := hm_shift0 $$ Hm
    iexists id, off
    isplitr; · iexact Hm
    have heq0 : (([∗list] i ∈ List.range count.toNat,
          place_pts_uninit T env (placeOffset p ⟨(0 + i) * elemSz.raw⟩) dq elem) : IProp GF) =
        ([∗list] i ∈ List.range count.toNat,
          place_pts_uninit T env (placeOffset p ⟨i * elemSz.raw⟩) dq elem) := by
      apply BigSepL.bigSepL_eq; intro k j _; simp
    rw [← heq0]
    iapply (uninit_array_to_bigSepL T env p dq id off elem elemSz elemAl helem_wf helay count.toNat 0) $$ Hm0
    iexists bs
    isplitr; · ipureintro; exact hlen_bs
    have hoff_sl : (⟨off.bytesNat + 0 * elemSz.raw⟩ : Offset) = off := by
      cases off; simp [Size.bytesNat]
    rw [hoff_sl]
    iexact Hsl
  · iintro ⟨%id, %off, #Hm, Hlist⟩
    ihave #Hm_arr := (place_meta_layout_size T p arrTy id off) $$ Hm
    icases Hm_arr with ⟨⟨%sz'', %al'', %hlay'', %hal''⟩, _⟩
    rw [hlay_arr] at hlay''; cases hlay''
    have hoff0 : (⟨off.bytesNat + Size.ZERO.bytesNat⟩ : Offset) = off := by
      cases off; simp [Size.ZERO, Size.bytesNat]
    have hm_shift0 := place_meta_shift (GF := GF) T p arrTy elem id off Size.ZERO elemSz elemAl helay
      (by simpa [Size.ZERO, Size.bytes] using hal'')
    rw [hoff0] at hm_shift0
    ihave #Hm0 := hm_shift0 $$ Hm
    have heq0 : (([∗list] i ∈ List.range count.toNat,
          place_pts_uninit T env (placeOffset p ⟨(0 + i) * elemSz.raw⟩) dq elem) : IProp GF) =
        ([∗list] i ∈ List.range count.toNat,
          place_pts_uninit T env (placeOffset p ⟨i * elemSz.raw⟩) dq elem) := by
      apply BigSepL.bigSepL_eq; intro k j _; simp
    icases (show ([∗list] i ∈ List.range count.toNat,
          place_pts_uninit T env (placeOffset p ⟨i * elemSz.raw⟩) dq elem) ⊢@{IProp GF}
        ([∗list] i ∈ List.range count.toNat,
          place_pts_uninit T env (placeOffset p ⟨(0 + i) * elemSz.raw⟩) dq elem) from
      by rw [heq0]) $$ Hlist with Hlist'
    icases (bigSepL_to_uninit_array T env p dq id off elem elemSz elemAl helem_wf helay count.toNat 0) $$ Hm0 Hlist' with
      ⟨%bs, %hlen_bs, Hsl⟩
    have hoff_sl : (⟨off.bytesNat + 0 * elemSz.raw⟩ : Offset) = off := by
      cases off; simp [Size.bytesNat]
    iapply (place_pts_raw_to_uninit T env p dq bs arrTy)
    iapply (place_pts_raw_iff_meta T env p dq bs arrTy).mpr
    iexists id, off, totalSz, elemAl
    isplitr; · ipureintro; exact ⟨hlay_arr, hlen_bs⟩
    isplitr; · iexact Hm
    rw [hoff_sl]
    iexact Hsl

/-- Single-element index split of `place_pts` for an array `.Array elem count` at index `i`
with `vals[i]? = some v_i`, decomposing into prefix `[0..i)`, element `i`, and suffix `(i..count)`. -/
theorem place_pts_array_split_at (T : Type) [Target T] {GF : BundledGFunctors} [G : BasicMemGS T GF]
    (env : GlobalEnv (BasicMem T)) (p : Place (BasicProvenance Unit)) (dq : DFrac)
    (vals : List (Value (BasicProvenance Unit)))
    (elem : Ty) (count : _root_.Int) (elemSz : Size) (elemAl : Align)
    (i : Nat) (v_i : Value (BasicProvenance Unit))
    (hwf : (Ty.Array elem count).Wf T env.prog)
    (helay : elem.layout? T = some (.Sized elemSz elemAl))
    (hget : vals[i]? = some v_i) :
    place_pts T env p dq (.Tuple vals) (.Array elem count) ⊣⊢@{IProp GF}
      ∃ id, ∃ off, place_meta T p (.Array elem count) id off ∗
        ⌜vals.length = count.toNat⌝ ∗
        ([∗list] j ↦ v ∈ vals.take i, place_pts T env (placeOffset p ⟨j * elemSz.raw⟩) dq v elem) ∗
        place_pts T env (placeOffset p ⟨i * elemSz.raw⟩) dq v_i elem ∗
        ([∗list] j ↦ v ∈ vals.drop (i + 1),
          place_pts T env (placeOffset p ⟨(i + 1 + j) * elemSz.raw⟩) dq v elem) := by
  have hsplit := place_pts_array_split (GF := GF) T env p dq vals elem count elemSz elemAl hwf helay
  obtain ⟨hi_lt, hget_val⟩ := List.getElem?_eq_some_iff.mp hget
  have hvals_eq : vals.take i ++ v_i :: vals.drop (i + 1) = vals := by
    have h := List.take_append_drop (i + 1) vals
    rw [List.take_succ_eq_append_getElem hi_lt, hget_val, List.append_assoc] at h
    exact h
  have htake_len : (vals.take i).length = i := List.length_take_of_le (Nat.le_of_lt hi_lt)
  have hbig_eqv : ([∗list] j ↦ v ∈ vals, place_pts T env (placeOffset p ⟨j * elemSz.raw⟩) dq v elem) ⊣⊢@{IProp GF}
      ([∗list] j ↦ v ∈ vals.take i, place_pts T env (placeOffset p ⟨j * elemSz.raw⟩) dq v elem) ∗
      place_pts T env (placeOffset p ⟨i * elemSz.raw⟩) dq v_i elem ∗
      ([∗list] j ↦ v ∈ vals.drop (i + 1),
        place_pts T env (placeOffset p ⟨(i + 1 + j) * elemSz.raw⟩) dq v elem) := by
    conv => lhs; rw [← hvals_eq]
    rw [(BigSepL.bigSepL_append (PROP := IProp GF)).to_eq]
    rw [(BigSepL.bigSepL_cons (PROP := IProp GF)).to_eq]
    simp only [htake_len, Nat.zero_add]
    have heq_suf : (([∗list] j ↦ v ∈ vals.drop (i + 1),
          place_pts T env (placeOffset p ⟨(j + 1 + i) * elemSz.raw⟩) dq v elem) : IProp GF) =
        ([∗list] j ↦ v ∈ vals.drop (i + 1),
          place_pts T env (placeOffset p ⟨(i + 1 + j) * elemSz.raw⟩) dq v elem) := by
      apply BigSepL.bigSepL_eq
      intro k w _
      have hadd : k + 1 + i = i + 1 + k := by omega
      rw [hadd]
    rw [heq_suf]
    exact .rfl
  isplit
  · iintro Hpts
    icases hsplit.mp $$ Hpts with ⟨%id, %off, #Hm, %hlen, Helems⟩
    icases hbig_eqv.mp $$ Helems with ⟨Hpre, Hi, Hsuf⟩
    iexists id, off
    isplitr; · iexact Hm
    isplitr; · ipureintro; exact hlen
    isplitl [Hpre]; · iexact Hpre
    isplitl [Hi]; · iexact Hi
    iexact Hsuf
  · iintro ⟨%id, %off, #Hm, %hlen, Hpre, Hi, Hsuf⟩
    iapply hsplit.mpr
    iexists id, off
    isplitr; · iexact Hm
    isplitr; · ipureintro; exact hlen
    iapply hbig_eqv.mpr
    isplitl [Hpre]; · iexact Hpre
    isplitl [Hi]; · iexact Hi
    iexact Hsuf

/-- Single-element read accessor for an array `.Array elem count` (arbitrary `dq`),
framing away all other elements inside the returned wand. -/
theorem place_pts_array_elem_acc_read (T : Type) [Target T] {GF : BundledGFunctors} [G : BasicMemGS T GF]
    (env : GlobalEnv (BasicMem T)) (p : Place (BasicProvenance Unit)) (dq : DFrac)
    (vals : List (Value (BasicProvenance Unit)))
    (elem : Ty) (count : _root_.Int) (elemSz : Size) (elemAl : Align)
    (i : Nat) (v_i : Value (BasicProvenance Unit))
    (hwf : (Ty.Array elem count).Wf T env.prog)
    (helay : elem.layout? T = some (.Sized elemSz elemAl))
    (hget : vals[i]? = some v_i) :
    place_pts T env p dq (.Tuple vals) (.Array elem count) ⊢@{IProp GF}
      place_pts T env (placeOffset p ⟨i * elemSz.raw⟩) dq v_i elem ∗
      (place_pts T env (placeOffset p ⟨i * elemSz.raw⟩) dq v_i elem -∗
        place_pts T env p dq (.Tuple vals) (.Array elem count)) := by
  obtain ⟨hi_lt, hget_val⟩ := List.getElem?_eq_some_iff.mp hget
  iintro Hpts
  icases (place_pts_array_split T env p dq vals elem count elemSz elemAl hwf helay).mp $$ Hpts with
    ⟨%id, %off, #Hm, %hlen, Helems⟩
  icases (BigSepL.bigSepL_lookup_acc (PROP := IProp GF) hget).mp $$ Helems with ⟨Hi, Hclose⟩
  isplitl [Hi]; · iexact Hi
  iintro Hi'
  ihave Helems' := Hclose $$ %v_i Hi'
  have hset_eq : vals.set i v_i = vals := by
    rw [← hget_val]; exact List.set_getElem_self hi_lt
  iapply (place_pts_array_split T env p dq vals elem count elemSz elemAl hwf helay).mpr
  iexists id, off
  isplitr; · iexact Hm
  isplitr; · ipureintro; exact hlen
  iapply (show ([∗list] k ↦ v ∈ vals.set i v_i,
        place_pts T env (placeOffset p ⟨k * elemSz.raw⟩) dq v elem) ⊢@{IProp GF}
      ([∗list] k ↦ v ∈ vals,
        place_pts T env (placeOffset p ⟨k * elemSz.raw⟩) dq v elem) from by rw [hset_eq])
  iexact Helems'

/-- Single-element write accessor for an array `.Array elem count` (`dq = .own 1`),
allowing element `i` to be updated to any value `v_i'` while framing away all other elements. -/
theorem place_pts_array_elem_acc_write (T : Type) [Target T] {GF : BundledGFunctors} [G : BasicMemGS T GF]
    (env : GlobalEnv (BasicMem T)) (p : Place (BasicProvenance Unit))
    (vals : List (Value (BasicProvenance Unit)))
    (elem : Ty) (count : _root_.Int) (elemSz : Size) (elemAl : Align)
    (i : Nat) (v_i : Value (BasicProvenance Unit))
    (hwf : (Ty.Array elem count).Wf T env.prog)
    (helay : elem.layout? T = some (.Sized elemSz elemAl))
    (hget : vals[i]? = some v_i) :
    place_pts T env p (.own 1) (.Tuple vals) (.Array elem count) ⊢@{IProp GF}
      place_pts T env (placeOffset p ⟨i * elemSz.raw⟩) (.own 1) v_i elem ∗
      (∀ v_i' : Value (BasicProvenance Unit),
        place_pts T env (placeOffset p ⟨i * elemSz.raw⟩) (.own 1) v_i' elem -∗
        place_pts T env p (.own 1) (.Tuple (vals.set i v_i')) (.Array elem count)) := by
  iintro Hpts
  icases (place_pts_array_split T env p (.own 1) vals elem count elemSz elemAl hwf helay).mp $$ Hpts with
    ⟨%id, %off, #Hm, %hlen, Helems⟩
  icases (BigSepL.bigSepL_insert_acc hget) $$ Helems with ⟨Hi, Hclose⟩
  isplitl [Hi]; · iexact Hi
  iintro %v_i' Hi'
  ihave Helems' := Hclose $$ %v_i' Hi'
  iapply (place_pts_array_split T env p (.own 1) (vals.set i v_i') elem count elemSz elemAl hwf helay).mpr
  iexists id, off
  isplitr; · iexact Hm
  isplitr; · ipureintro; simp [hlen]
  iexact Helems'

/-- Single-element accessor for `place_pts_uninit` of an array `.Array elem count`,
framing away all other uninitialized element slots. -/
theorem place_pts_uninit_array_elem_acc (T : Type) [Target T] {GF : BundledGFunctors} [G : BasicMemGS T GF]
    (env : GlobalEnv (BasicMem T)) (p : Place (BasicProvenance Unit)) (dq : DFrac)
    (elem : Ty) (count : _root_.Int) (elemSz : Size) (elemAl : Align)
    (i : Nat) (hi : i < count.toNat)
    (hwf : (Ty.Array elem count).Wf T env.prog)
    (helay : elem.layout? T = some (.Sized elemSz elemAl)) :
    place_pts_uninit T env p dq (.Array elem count) ⊢@{IProp GF}
      place_pts_uninit T env (placeOffset p ⟨i * elemSz.raw⟩) dq elem ∗
      (place_pts_uninit T env (placeOffset p ⟨i * elemSz.raw⟩) dq elem -∗
        place_pts_uninit T env p dq (.Array elem count)) := by
  have hget : (List.range count.toNat)[i]? = some i := by
    rw [List.getElem?_eq_some_iff]
    exact ⟨by simp [hi], by simp⟩
  iintro Hun
  icases (place_pts_uninit_array_split T env p dq elem count elemSz elemAl hwf helay).mp $$ Hun with
    ⟨%id, %off, #Hm, Helems⟩
  icases (BigSepL.bigSepL_lookup_acc (PROP := IProp GF) hget).mp $$ Helems with ⟨Hi, Hclose⟩
  isplitl [Hi]; · iexact Hi
  iintro Hi'
  ihave Helems' := Hclose $$ %i Hi'
  have hset_eq : (List.range count.toNat).set i i = List.range count.toNat := by
    have hi_len : i < (List.range count.toNat).length := by simp [hi]
    have hval : (List.range count.toNat)[i]'hi_len = i := by simp
    conv => lhs; arg 3; rw [← hval]
    exact List.set_getElem_self hi_len
  iapply (place_pts_uninit_array_split T env p dq elem count elemSz elemAl hwf helay).mpr
  iexists id, off
  isplitr; · iexact Hm
  iapply (show ([∗list] k ∈ (List.range count.toNat).set i i,
        place_pts_uninit T env (placeOffset p ⟨k * elemSz.raw⟩) dq elem) ⊢@{IProp GF}
      ([∗list] k ∈ List.range count.toNat,
        place_pts_uninit T env (placeOffset p ⟨k * elemSz.raw⟩) dq elem) from by rw [hset_eq])
  iexact Helems'

end ArrayAlgebra

section SliceAlgebra

/-- Shift a slice `Place` by a byte offset and set its `ElementCount` metadata. -/
def sliceOffset (p : Place (BasicProvenance Unit)) (off : Offset) (newCount : _root_.Int) :
    Place (BasicProvenance Unit) :=
  { p with
    ptr := ({ addr := p.ptr.thin_pointer.addr + off.bytes,
              provenance := p.ptr.thin_pointer.provenance } :
      ThinPointer (BasicProvenance Unit)).widen (some (.ElementCount newCount)) }

@[simp] theorem sliceOffset_aligned (p : Place (BasicProvenance Unit)) (off : Offset) (n : _root_.Int) :
    (sliceOffset p off n).aligned = p.aligned := rfl

@[simp] theorem sliceOffset_addr (p : Place (BasicProvenance Unit)) (off : Offset) (n : _root_.Int) :
    (sliceOffset p off n).ptr.thin_pointer.addr = p.ptr.thin_pointer.addr + off.bytes := rfl

@[simp] theorem sliceOffset_provenance (p : Place (BasicProvenance Unit)) (off : Offset) (n : _root_.Int) :
    (sliceOffset p off n).ptr.thin_pointer.provenance = p.ptr.thin_pointer.provenance := rfl

@[simp] theorem sliceOffset_metadata (p : Place (BasicProvenance Unit)) (off : Offset) (n : _root_.Int) :
    (sliceOffset p off n).ptr.metadata = some (.ElementCount n) := rfl

@[simp] theorem sliceOffset_zero_thin (p : Place (BasicProvenance Unit)) (n : _root_.Int) :
    sliceOffset p Size.ZERO n = { p with ptr := p.ptr.thin_pointer.widen (some (.ElementCount n)) } := by
  rcases p with ⟨⟨⟨a, pr⟩, pm⟩, al⟩
  simp [sliceOffset, ThinPointer.widen, Size.ZERO, Size.bytes]

@[simp] theorem placeOffset_sliceOffset (p : Place (BasicProvenance Unit)) (o1 o2 : Offset) (n : _root_.Int) :
    placeOffset (sliceOffset p o1 n) o2 = placeOffset p ⟨o1.raw + o2.raw⟩ := by
  cases o1 with | mk r1 => cases o2 with | mk r2 =>
  simp only [placeOffset, sliceOffset, ThinPointer.widen, Size.bytes]
  congr 2
  simp [Int.natCast_add, Int.add_assoc]

/-- Persistent metadata & alignment witness shared by `slice_pts_raw`, `slice_pts_uninit`, and `slice_pts`. -/
def slice_meta (T : Type) [Target T] {GF : BundledGFunctors} [G : BasicMemGS T GF]
    (p : Place (BasicProvenance Unit)) (elem : Ty) (count : _root_.Int)
    (aid : AllocId) (off : Offset) : IProp GF :=
  iprop(∃ kind, ∃ base_addr, ∃ alloc_sz, ∃ alloc_al, ∃ elemSz, ∃ elemAl,
    ⌜p.aligned = true ∧
      p.ptr.metadata = some (.ElementCount count) ∧
      0 ≤ count ∧
      p.ptr.thin_pointer.provenance = some (aid, ()) ∧
      off.bytes = p.ptr.thin_pointer.addr - base_addr ∧
      elem.layout? T = some (.Sized elemSz elemAl) ∧
      elem.layout T = .ret (.Sized elemSz elemAl) ∧
      elemAl.isAligned p.ptr.thin_pointer.addr = true⌝ ∗
    alloc_info (T := T) aid kind base_addr alloc_sz alloc_al)

instance slice_meta_persistent (T : Type) [Target T] {GF : BundledGFunctors} [G : BasicMemGS T GF]
    (p : Place (BasicProvenance Unit)) (elem : Ty) (count : _root_.Int)
    (aid : AllocId) (off : Offset) :
    Persistent (PROP := IProp GF) (slice_meta T p elem count aid off) := by
  unfold slice_meta; infer_instance

instance slice_meta_timeless (T : Type) [Target T] {GF : BundledGFunctors} [G : BasicMemGS T GF]
    (p : Place (BasicProvenance Unit)) (elem : Ty) (count : _root_.Int)
    (aid : AllocId) (off : Offset) :
    Timeless (PROP := IProp GF) (slice_meta T p elem count aid off) := by
  unfold slice_meta; infer_instance

theorem slice_meta_agree (T : Type) [Target T] {GF : BundledGFunctors} [G : BasicMemGS T GF]
    (p : Place (BasicProvenance Unit)) (elem : Ty) (count1 count2 : _root_.Int)
    (aid1 aid2 : AllocId) (off1 off2 : Offset) :
    ⊢@{IProp GF} slice_meta T p elem count1 aid1 off1 -∗ slice_meta T p elem count2 aid2 off2 -∗
      ⌜count1 = count2 ∧ aid1 = aid2 ∧ off1 = off2⌝ := by
  unfold slice_meta
  iintro ⟨%k1, %ba1, %asz1, %aal1, %sz1, %al1, %hp1, #Hi1⟩
    ⟨%k2, %ba2, %asz2, %aal2, %sz2, %al2, %hp2, #Hi2⟩
  have hcnt : count1 = count2 := by
    have h1 := hp1.2.1; have h2 := hp2.2.1; rw [h1] at h2; cases h2; rfl
  have hid : aid1 = aid2 := by
    have h1 := hp1.2.2.2.1; have h2 := hp2.2.2.2.1; rw [h1] at h2; cases h2; rfl
  subst hid
  ihave %hieq := alloc_info_agree (T := T) aid1 k1 k2 ba1 ba2 asz1 asz2 aal1 aal2 $$ Hi1 Hi2
  obtain ⟨_, hba, _, _⟩ := hieq
  subst hba
  have hoff : off1 = off2 := by
    have h1 : off1.bytes = p.ptr.thin_pointer.addr - ba1 := hp1.2.2.2.2.1
    have h2 : off2.bytes = p.ptr.thin_pointer.addr - ba1 := hp2.2.2.2.2.1
    cases off1 with | mk r1 => cases off2 with | mk r2 =>
    change (r1 : _root_.Int) = p.ptr.thin_pointer.addr - ba1 at h1
    change (r2 : _root_.Int) = p.ptr.thin_pointer.addr - ba1 at h2
    congr; omega
  ipureintro; exact ⟨hcnt, rfl, hoff⟩

theorem slice_meta_to_place_meta (T : Type) [Target T] {GF : BundledGFunctors} [G : BasicMemGS T GF]
    (p : Place (BasicProvenance Unit)) (elem : Ty) (count : _root_.Int)
    (aid : AllocId) (off : Offset) :
    slice_meta T p elem count aid off ⊢@{IProp GF}
      place_meta T (placeOffset p Size.ZERO) elem aid off := by
  unfold slice_meta place_meta
  iintro ⟨%kind, %ba, %asz, %aal, %elemSz, %elemAl, %hp, #Hi⟩
  iexists kind, ba, asz, aal, elemSz, elemAl
  isplitr
  · ipureintro
    refine ⟨hp.1, hp.2.2.2.1, ?_, hp.2.2.2.2.2.1, hp.2.2.2.2.2.2.1, ?_⟩
    · simpa [placeOffset_addr, Size.ZERO, Size.bytes] using hp.2.2.2.2.1
    · simpa [placeOffset_addr, Size.ZERO, Size.bytes] using hp.2.2.2.2.2.2.2
  · iexact Hi

theorem slice_meta_shift (T : Type) [Target T] {GF : BundledGFunctors} [G : BasicMemGS T GF]
    (p : Place (BasicProvenance Unit)) (elem : Ty) (count newCount : _root_.Int)
    (aid : AllocId) (off delta : Offset) (elemSz : Size) (elemAl : Align)
    (hnn : 0 ≤ newCount)
    (helay : elem.layout? T = some (.Sized elemSz elemAl))
    (hal : elemAl.isAligned (p.ptr.thin_pointer.addr + delta.bytes) = true) :
    slice_meta T p elem count aid off ⊢@{IProp GF}
      slice_meta T (sliceOffset p delta newCount) elem newCount aid ⟨off.bytesNat + delta.bytesNat⟩ := by
  unfold slice_meta
  iintro ⟨%kind, %ba, %asz, %aal, %sz1, %al1, %hp, #Hi⟩
  iexists kind, ba, asz, aal, elemSz, elemAl
  isplitr
  · ipureintro
    refine ⟨hp.1, rfl, hnn, hp.2.2.2.1, ?_, helay,
      Ty.layout_eq_ret_of_layout? T elem (.Sized elemSz elemAl) helay, ?_⟩
    · simp only [sliceOffset_addr, Size.bytes, Size.bytesNat]
      have h1 : off.bytes = p.ptr.thin_pointer.addr - ba := hp.2.2.2.2.1
      change (off.raw : _root_.Int) = p.ptr.thin_pointer.addr - ba at h1
      change ((off.raw + delta.raw : Nat) : _root_.Int) =
        p.ptr.thin_pointer.addr + (delta.raw : _root_.Int) - ba
      omega
    · simpa [sliceOffset_addr] using hal
  · iexact Hi

theorem slice_meta_of_place_meta_array (T : Type) [Target T] {GF : BundledGFunctors} [G : BasicMemGS T GF]
    (p : Place (BasicProvenance Unit)) (elem : Ty) (count : _root_.Int)
    (aid : AllocId) (off : Offset) (elemSz : Size) (elemAl : Align)
    (hcnt : 0 ≤ count)
    (helay : elem.layout? T = some (.Sized elemSz elemAl))
    (hlay_arr : (Ty.Array elem count).layout? T = some (.Sized ⟨count.toNat * elemSz.raw⟩ elemAl)) :
    place_meta T p (.Array elem count) aid off ⊢@{IProp GF}
      slice_meta T { p with ptr := p.ptr.thin_pointer.widen (some (.ElementCount count)) } elem count aid off := by
  unfold place_meta slice_meta
  iintro ⟨%kind, %ba, %asz, %aal, %sz', %al', %hp, #Hi⟩
  have h1 := hp.2.2.2.1
  rw [hlay_arr] at h1; cases h1
  iexists kind, ba, asz, aal, elemSz, elemAl
  isplitr
  · ipureintro
    refine ⟨hp.1, ?_, hcnt, ?_, ?_, helay,
      Ty.layout_eq_ret_of_layout? T elem (.Sized elemSz elemAl) helay, ?_⟩
    · simp [ThinPointer.widen]
    · simpa [ThinPointer.widen] using hp.2.1
    · simpa [ThinPointer.widen] using hp.2.2.1
    · simpa [ThinPointer.widen] using hp.2.2.2.2.2
  · iexact Hi

theorem place_meta_array_of_slice_meta (T : Type) [Target T] {GF : BundledGFunctors} [G : BasicMemGS T GF]
    (p : Place (BasicProvenance Unit)) (elem : Ty) (count : _root_.Int)
    (aid : AllocId) (off : Offset) (elemSz : Size) (elemAl : Align)
    (helay : elem.layout? T = some (.Sized elemSz elemAl))
    (hlay_arr : (Ty.Array elem count).layout? T = some (.Sized ⟨count.toNat * elemSz.raw⟩ elemAl)) :
    slice_meta T { p with ptr := p.ptr.thin_pointer.widen (some (.ElementCount count)) } elem count aid off ⊢@{IProp GF}
      place_meta T p (.Array elem count) aid off := by
  unfold slice_meta place_meta
  iintro ⟨%kind, %ba, %asz, %aal, %sz', %al', %hp, #Hi⟩
  have h1 := hp.2.2.2.2.2.1
  rw [helay] at h1; cases h1
  iexists kind, ba, asz, aal, ⟨count.toNat * elemSz.raw⟩, elemAl
  isplitr
  · ipureintro
    refine ⟨hp.1, ?_, ?_, hlay_arr,
      Ty.layout_eq_ret_of_layout? T (.Array elem count) (.Sized ⟨count.toNat * elemSz.raw⟩ elemAl) hlay_arr, ?_⟩
    · simpa [ThinPointer.widen] using hp.2.2.2.1
    · simpa [ThinPointer.widen] using hp.2.2.2.2.1
    · simpa [ThinPointer.widen] using hp.2.2.2.2.2.2.2
  · iexact Hi

/-- Raw byte-slice ownership of a slice place `.Slice elem` with metadata `ElementCount count`. -/
def slice_pts_raw (T : Type) [Target T] {GF : BundledGFunctors} [G : BasicMemGS T GF]
    (_env : GlobalEnv (BasicMem T)) (p : Place (BasicProvenance Unit)) (dq : DFrac)
    (bs : SpecList (AbstractByte (BasicProvenance Unit))) (elem : Ty) : IProp GF :=
  iprop(∃ aid, ∃ off, ∃ count, ∃ elemSz, ∃ elemAl,
    ⌜elem.layout? T = some (.Sized elemSz elemAl) ∧
      bs.length = count.toNat * elemSz.raw⌝ ∗
    slice_meta T p elem count aid off ∗
    alloc_slice_pts (T := T) aid off dq bs)

/-- Uninitialized ownership of a slice place `.Slice elem` with metadata `ElementCount count`. -/
def slice_pts_uninit (T : Type) [Target T] {GF : BundledGFunctors} [G : BasicMemGS T GF]
    (env : GlobalEnv (BasicMem T)) (p : Place (BasicProvenance Unit)) (dq : DFrac)
    (elem : Ty) : IProp GF :=
  iprop(∃ bs, slice_pts_raw T env p dq bs elem)

/-- Ownership of a slice place `.Slice elem` holding logical element values `vals`. -/
def slice_pts (T : Type) [Target T] {GF : BundledGFunctors} [G : BasicMemGS T GF]
    (env : GlobalEnv (BasicMem T)) (p : Place (BasicProvenance Unit)) (dq : DFrac)
    (vals : List (Value (BasicProvenance Unit))) (elem : Ty) : IProp GF :=
  iprop(∃ bs, ∃ elemSz, ∃ elemAl,
    ⌜p.ptr.metadata = some (.ElementCount (Int.ofNat vals.length)) ∧
      elem.layout? T = some (.Sized elemSz elemAl) ∧
      OptionT.run (Ty.decodeArrayElems T bs elem elemSz 0 vals.length) = ITree.ret (some vals)⌝ ∗
    slice_pts_raw T env p dq bs elem ∗
    array_elems_valid T env elem vals)

instance slice_pts_raw_timeless (T : Type) [Target T] {GF : BundledGFunctors} [G : BasicMemGS T GF]
    (env : GlobalEnv (BasicMem T)) (p : Place (BasicProvenance Unit)) (dq : DFrac)
    (bs : SpecList (AbstractByte (BasicProvenance Unit))) (elem : Ty) :
    Timeless (PROP := IProp GF) (slice_pts_raw T env p dq bs elem) := by
  unfold slice_pts_raw; infer_instance

instance slice_pts_raw_persistent (T : Type) [Target T] {GF : BundledGFunctors} [G : BasicMemGS T GF]
    (env : GlobalEnv (BasicMem T)) (p : Place (BasicProvenance Unit))
    (bs : SpecList (AbstractByte (BasicProvenance Unit))) (elem : Ty) :
    Persistent (PROP := IProp GF) (slice_pts_raw T env p .discard bs elem) := by
  unfold slice_pts_raw; infer_instance

instance slice_pts_uninit_timeless (T : Type) [Target T] {GF : BundledGFunctors} [G : BasicMemGS T GF]
    (env : GlobalEnv (BasicMem T)) (p : Place (BasicProvenance Unit)) (dq : DFrac) (elem : Ty) :
    Timeless (PROP := IProp GF) (slice_pts_uninit T env p dq elem) := by
  unfold slice_pts_uninit; infer_instance

instance slice_pts_uninit_persistent (T : Type) [Target T] {GF : BundledGFunctors} [G : BasicMemGS T GF]
    (env : GlobalEnv (BasicMem T)) (p : Place (BasicProvenance Unit)) (elem : Ty) :
    Persistent (PROP := IProp GF) (slice_pts_uninit T env p .discard elem) := by
  unfold slice_pts_uninit; infer_instance

instance slice_pts_timeless (T : Type) [Target T] {GF : BundledGFunctors} [G : BasicMemGS T GF]
    (env : GlobalEnv (BasicMem T)) (p : Place (BasicProvenance Unit)) (dq : DFrac)
    (vals : List (Value (BasicProvenance Unit))) (elem : Ty) :
    Timeless (PROP := IProp GF) (slice_pts T env p dq vals elem) := by
  unfold slice_pts; infer_instance

instance slice_pts_persistent (T : Type) [Target T] {GF : BundledGFunctors} [G : BasicMemGS T GF]
    (env : GlobalEnv (BasicMem T)) (p : Place (BasicProvenance Unit))
    (vals : List (Value (BasicProvenance Unit))) (elem : Ty) :
    Persistent (PROP := IProp GF) (slice_pts T env p .discard vals elem) := by
  unfold slice_pts; infer_instance

theorem slice_pts_to_uninit (T : Type) [Target T] {GF : BundledGFunctors} [G : BasicMemGS T GF]
    (env : GlobalEnv (BasicMem T)) (p : Place (BasicProvenance Unit)) (dq : DFrac)
    (vals : List (Value (BasicProvenance Unit))) (elem : Ty) :
    slice_pts T env p dq vals elem ⊢@{IProp GF} slice_pts_uninit T env p dq elem := by
  unfold slice_pts slice_pts_uninit
  iintro ⟨%bs, %_, %_, _, Hraw, _⟩
  iexists bs; iexact Hraw

theorem slice_pts_raw_combine (T : Type) [Target T] {GF : BundledGFunctors} [G : BasicMemGS T GF]
    (env : GlobalEnv (BasicMem T)) (p : Place (BasicProvenance Unit)) (dq1 dq2 : DFrac)
    (bs1 bs2 : SpecList (AbstractByte (BasicProvenance Unit))) (elem : Ty) :
    ⊢@{IProp GF} slice_pts_raw T env p dq1 bs1 elem -∗ slice_pts_raw T env p dq2 bs2 elem -∗
      slice_pts_raw T env p (dq1 • dq2) bs1 elem ∗ ⌜bs1 = bs2⌝ := by
  unfold slice_pts_raw
  iintro ⟨%aid1, %off1, %cnt1, %sz1, %al1, ⟨%hlay1, %hlen1⟩, #Hm1, Hsl1⟩
    ⟨%aid2, %off2, %cnt2, %sz2, %al2, ⟨%hlay2, %hlen2⟩, #Hm2, Hsl2⟩
  ihave %heq := slice_meta_agree T p elem cnt1 cnt2 aid1 aid2 off1 off2 $$ Hm1 Hm2
  obtain ⟨rfl, rfl, rfl⟩ := heq
  rw [hlay1] at hlay2; cases hlay2
  have hlen : bs1.length = bs2.length := hlen1.trans hlen2.symm
  ihave ⟨Hsl, %hbs⟩ := alloc_slice_pts_combine (T := T) aid1 off1 dq1 dq2 bs1 bs2 hlen $$ Hsl1 Hsl2
  isplitl [Hsl]
  · iexists aid1, off1, cnt1, sz1, al1
    isplitr; · ipureintro; exact ⟨hlay1, hlen1⟩
    isplitr; · iexact Hm1
    iexact Hsl
  · ipureintro; exact hbs

theorem slice_pts_raw_agree (T : Type) [Target T] {GF : BundledGFunctors} [G : BasicMemGS T GF]
    (env : GlobalEnv (BasicMem T)) (p : Place (BasicProvenance Unit)) (dq1 dq2 : DFrac)
    (bs1 bs2 : SpecList (AbstractByte (BasicProvenance Unit))) (elem : Ty) :
    ⊢@{IProp GF} slice_pts_raw T env p dq1 bs1 elem -∗ slice_pts_raw T env p dq2 bs2 elem -∗
      ⌜bs1 = bs2⌝ := by
  iintro H1 H2
  ihave ⟨_, %hbs⟩ := slice_pts_raw_combine T env p dq1 dq2 bs1 bs2 elem $$ H1 H2
  ipureintro; exact hbs

theorem slice_pts_raw_split (T : Type) [Target T] {GF : BundledGFunctors} [G : BasicMemGS T GF]
    (env : GlobalEnv (BasicMem T)) (p : Place (BasicProvenance Unit)) (q1 q2 : Qp)
    (bs : SpecList (AbstractByte (BasicProvenance Unit))) (elem : Ty) :
    slice_pts_raw T env p (.own (q1 + q2)) bs elem ⊣⊢@{IProp GF}
      slice_pts_raw T env p (.own q1) bs elem ∗ slice_pts_raw T env p (.own q2) bs elem := by
  unfold slice_pts_raw
  isplit
  · iintro ⟨%aid, %off, %cnt, %sz, %al, %hp, #Hm, Hsl⟩
    ihave ⟨H1, H2⟩ := (alloc_slice_pts_split (T := T) aid off q1 q2 bs).mp $$ Hsl
    isplitl [H1]
    · iexists aid, off, cnt, sz, al; isplitr; · ipureintro; exact hp
      isplitr; · iexact Hm
      iexact H1
    · iexists aid, off, cnt, sz, al; isplitr; · ipureintro; exact hp
      isplitr; · iexact Hm
      iexact H2
  · iintro ⟨⟨%aid1, %off1, %cnt1, %sz1, %al1, ⟨%hlay1, %hlen1⟩, #Hm1, Hsl1⟩,
      ⟨%aid2, %off2, %cnt2, %sz2, %al2, ⟨%hlay2, %hlen2⟩, #Hm2, Hsl2⟩⟩
    ihave %heq := slice_meta_agree T p elem cnt1 cnt2 aid1 aid2 off1 off2 $$ Hm1 Hm2
    obtain ⟨rfl, rfl, rfl⟩ := heq
    rw [hlay1] at hlay2; cases hlay2
    iexists aid1, off1, cnt1, sz1, al1
    isplitr; · ipureintro; exact ⟨hlay1, hlen1⟩
    isplitr; · iexact Hm1
    iapply (alloc_slice_pts_split (T := T) aid1 off1 q1 q2 bs).mpr
    isplitl [Hsl1]; · iexact Hsl1
    iexact Hsl2

theorem slice_pts_combine_same (T : Type) [Target T] {GF : BundledGFunctors} [G : BasicMemGS T GF]
    (env : GlobalEnv (BasicMem T)) (p : Place (BasicProvenance Unit)) (dq1 dq2 : DFrac)
    (vals : List (Value (BasicProvenance Unit))) (elem : Ty) :
    ⊢@{IProp GF} slice_pts T env p dq1 vals elem -∗ slice_pts T env p dq2 vals elem -∗
      slice_pts T env p (dq1 • dq2) vals elem := by
  unfold slice_pts
  iintro ⟨%bs1, %sz1, %al1, %hp1, H1, Hv1⟩ ⟨%bs2, %sz2, %al2, %hp2, H2, _⟩
  ihave ⟨H, _⟩ := slice_pts_raw_combine T env p dq1 dq2 bs1 bs2 elem $$ H1 H2
  iexists bs1, sz1, al1
  isplitr; · ipureintro; exact hp1
  isplitl [H]; · iexact H
  iexact Hv1

theorem slice_pts_combine (T : Type) [Target T] {GF : BundledGFunctors} [G : BasicMemGS T GF]
    (env : GlobalEnv (BasicMem T)) (p : Place (BasicProvenance Unit)) (dq1 dq2 : DFrac)
    (vals1 vals2 : List (Value (BasicProvenance Unit))) (elem : Ty) :
    ⊢@{IProp GF} slice_pts T env p dq1 vals1 elem -∗ slice_pts T env p dq2 vals2 elem -∗
      slice_pts T env p (dq1 • dq2) vals1 elem ∗ ⌜vals1 = vals2⌝ := by
  unfold slice_pts
  iintro ⟨%bs1, %sz1, %al1, ⟨%hm1, %hlay1, %hdec1⟩, H1, Hv1⟩
    ⟨%bs2, %sz2, %al2, ⟨%hm2, %hlay2, %hdec2⟩, H2, _⟩
  ihave ⟨H, %hbs⟩ := slice_pts_raw_combine T env p dq1 dq2 bs1 bs2 elem $$ H1 H2
  have hlen : vals1.length = vals2.length := by
    rw [hm1] at hm2
    injection hm2 with h1
    injection h1 with h2
    exact Int.ofNat.inj h2
  rw [hlay1] at hlay2; cases hlay2
  have hvals : vals1 = vals2 := by
    subst hbs
    rw [← hlen, hdec1] at hdec2
    exact Option.some.inj (ITree.ret.inj hdec2)
  isplitl [H Hv1]
  · iexists bs1, sz1, al1
    isplitr; · ipureintro; exact ⟨hm1, hlay1, hdec1⟩
    isplitl [H]; · iexact H
    iexact Hv1
  · ipureintro; exact hvals

theorem slice_pts_agree (T : Type) [Target T] {GF : BundledGFunctors} [G : BasicMemGS T GF]
    (env : GlobalEnv (BasicMem T)) (p : Place (BasicProvenance Unit)) (dq1 dq2 : DFrac)
    (vals1 vals2 : List (Value (BasicProvenance Unit))) (elem : Ty) :
    ⊢@{IProp GF} slice_pts T env p dq1 vals1 elem -∗ slice_pts T env p dq2 vals2 elem -∗
      ⌜vals1 = vals2⌝ := by
  iintro H1 H2
  ihave ⟨_, %hv⟩ := slice_pts_combine T env p dq1 dq2 vals1 vals2 elem $$ H1 H2
  ipureintro; exact hv

theorem slice_pts_split_iff (T : Type) [Target T] {GF : BundledGFunctors} [G : BasicMemGS T GF]
    (env : GlobalEnv (BasicMem T)) (p : Place (BasicProvenance Unit)) (q1 q2 : Qp)
    (vals : List (Value (BasicProvenance Unit))) (elem : Ty) :
    slice_pts T env p (.own (q1 + q2)) vals elem ⊣⊢@{IProp GF}
      slice_pts T env p (.own q1) vals elem ∗ slice_pts T env p (.own q2) vals elem := by
  isplit
  · unfold slice_pts
    iintro ⟨%bs, %sz, %al, %hp, Hraw, Hv⟩
    ihave ⟨H1, H2⟩ := (slice_pts_raw_split T env p q1 q2 bs elem).mp $$ Hraw
    ihave ⟨Hv1, Hv2⟩ := array_elems_valid_dup T env elem vals $$ Hv
    isplitl [H1 Hv1]
    · iexists bs, sz, al; isplitr; · ipureintro; exact hp
      isplitl [H1]; · iexact H1
      iexact Hv1
    · iexists bs, sz, al; isplitr; · ipureintro; exact hp
      isplitl [H2]; · iexact H2
      iexact Hv2
  · iintro ⟨H1, H2⟩
    have hdq : DFrac.own q1 • DFrac.own q2 = DFrac.own (q1 + q2) := rfl
    rw [← hdq]
    iapply slice_pts_combine_same $$ H1 H2

theorem slice_pts_of_encode (T : Type) [Target T] {GF : BundledGFunctors} [G : BasicMemGS T GF]
    (env : GlobalEnv (BasicMem T)) (p : Place (BasicProvenance Unit)) (dq : DFrac)
    (vals : List (Value (BasicProvenance Unit))) (bs : SpecList (AbstractByte (BasicProvenance Unit)))
    (elem : Ty) (elemSz : Size) (elemAl : Align)
    (helem_wf : elem.Wf T env.prog)
    (helay : elem.layout? T = some (.Sized elemSz elemAl))
    (hmeta : p.ptr.metadata = some (.ElementCount (Int.ofNat vals.length)))
    (henc : Ty.encodeArrayElems T elem elemSz vals = ITree.ret bs) :
    ⊢@{IProp GF} slice_pts_raw T env p dq bs elem -∗ array_elems_valid T env elem vals -∗
      slice_pts T env p dq vals elem := by
  iintro Hraw Hv
  ihave ⟨Hv1, Hv2⟩ := array_elems_valid_dup T env elem vals $$ Hv
  ihave %hval := array_elems_valid_ValueValid T env elem vals $$ Hv1
  have ⟨_, hdec⟩ := decodeArrayElems_of_encodeArrayElems T env.prog elem elemSz elemAl helem_wf helay
    vals bs hval henc
  unfold slice_pts
  iexists bs, elemSz, elemAl
  isplitr; · ipureintro; exact ⟨hmeta, helay, hdec⟩
  isplitl [Hraw]; · iexact Hraw
  iexact Hv2

/-- Equivalence relating `slice_pts` to contiguous `alloc_slice_pts` of the decoded element bytes. -/
theorem slice_pts_split_raw (T : Type) [Target T] {GF : BundledGFunctors} [G : BasicMemGS T GF]
    (env : GlobalEnv (BasicMem T)) (p : Place (BasicProvenance Unit)) (dq : DFrac)
    (vals : List (Value (BasicProvenance Unit))) (elem : Ty)
    (elemSz : Size) (elemAl : Align)
    (helay : elem.layout? T = some (.Sized elemSz elemAl)) :
    slice_pts T env p dq vals elem ⊣⊢@{IProp GF}
      ∃ aid, ∃ off, ∃ bs,
        ⌜p.ptr.metadata = some (.ElementCount (Int.ofNat vals.length)) ∧
          OptionT.run (Ty.decodeArrayElems T bs elem elemSz 0 vals.length) = ITree.ret (some vals) ∧
          bs.length = vals.length * elemSz.raw⌝ ∗
        slice_meta T p elem (Int.ofNat vals.length) aid off ∗
        alloc_slice_pts (T := T) aid off dq bs ∗
        array_elems_valid T env elem vals := by
  unfold slice_pts slice_pts_raw
  isplit
  · iintro ⟨%bs, %esz', %eal', ⟨%hmeta, %helay', %hdec⟩, ⟨%aid, %off, %cnt, %esz'', %eal'', ⟨%helay'', %hlen⟩, #Hm, Hsl⟩, Hval⟩
    rw [helay] at helay' helay''
    cases helay'; cases helay''
    ihave #Hm_meta := (show slice_meta T p elem cnt aid off ⊢@{IProp GF}
        ⌜p.ptr.metadata = some (.ElementCount cnt)⌝ ∗ slice_meta T p elem cnt aid off from by
      unfold slice_meta
      iintro ⟨%k, %ba, %asz, %aal, %s, %a, %hp, #Hi⟩
      isplitr; · ipureintro; exact hp.2.1
      iexists k, ba, asz, aal, s, a; isplitr; · ipureintro; exact hp
      iexact Hi) $$ Hm
    icases Hm_meta with ⟨%hmeta_cnt, _⟩
    rw [hmeta] at hmeta_cnt
    injection hmeta_cnt with hcnt_eq
    injection hcnt_eq with hcnt_eq'
    subst hcnt_eq'
    have hlen' : bs.length = vals.length * elemSz.raw := by
      simpa [Int.toNat_natCast] using hlen
    iexists aid, off, bs
    isplitr; · ipureintro; exact ⟨hmeta, hdec, hlen'⟩
    isplitr; · iexact Hm
    isplitl [Hsl]; · iexact Hsl
    iexact Hval
  · iintro ⟨%aid, %off, %bs, ⟨%hmeta, %hdec, %hlen⟩, #Hm, Hsl, Hval⟩
    iexists bs, elemSz, elemAl
    isplitr; · ipureintro; exact ⟨hmeta, helay, hdec⟩
    isplitl [Hsl]
    · iexists aid, off, (Int.ofNat vals.length), elemSz, elemAl
      isplitr; · ipureintro; exact ⟨helay, by simpa [Int.toNat_natCast] using hlen⟩
      isplitr; · iexact Hm
      iexact Hsl
    · iexact Hval

/-- Full-split `⊣⊢` decomposition of `slice_pts` into `slice_meta` and per-element `place_pts`. -/
theorem slice_pts_split (T : Type) [Target T] {GF : BundledGFunctors} [G : BasicMemGS T GF]
    (env : GlobalEnv (BasicMem T)) (p : Place (BasicProvenance Unit)) (dq : DFrac)
    (vals : List (Value (BasicProvenance Unit))) (elem : Ty)
    (elemSz : Size) (elemAl : Align)
    (hwf : elem.Wf T env.prog)
    (helay : elem.layout? T = some (.Sized elemSz elemAl)) :
    slice_pts T env p dq vals elem ⊣⊢@{IProp GF}
      ∃ aid, ∃ off,
        slice_meta T p elem (Int.ofNat vals.length) aid off ∗
        ([∗list] i ↦ v ∈ vals, place_pts T env (placeOffset p ⟨i * elemSz.raw⟩) dq v elem) := by
  have hraw := slice_pts_split_raw (GF := GF) T env p dq vals elem elemSz elemAl helay
  isplit
  · iintro Hs
    icases hraw.mp $$ Hs with ⟨%aid, %off, %bs, ⟨%_, %hdec, %hlen_bs⟩, #Hm, Hsl, Hval⟩
    ihave #Hm0 := (slice_meta_to_place_meta T p elem (Int.ofNat vals.length) aid off) $$ Hm
    iexists aid, off
    isplitr; · iexact Hm
    have heq0 : (([∗list] i ↦ v ∈ vals,
          place_pts T env (placeOffset p ⟨(0 + i) * elemSz.raw⟩) dq v elem) : IProp GF) =
        ([∗list] i ↦ v ∈ vals,
          place_pts T env (placeOffset p ⟨i * elemSz.raw⟩) dq v elem) := by
      apply BigSepL.bigSepL_eq; intro k w _; simp
    rw [← heq0]
    iapply (decodeArrayElems_to_bigSepL T env p dq aid off elem elemSz elemAl hwf helay vals 0) $$ Hm0
    iexists bs
    isplitr; · ipureintro; exact ⟨hlen_bs, hdec⟩
    have hoff_sl : (⟨off.bytesNat + 0 * elemSz.raw⟩ : Offset) = off := by
      cases off; simp [Size.bytesNat]
    rw [hoff_sl]
    isplitl [Hsl]; · iexact Hsl
    iexact Hval
  · iintro ⟨%aid, %off, #Hm, Helems⟩
    ihave #Hm0 := (slice_meta_to_place_meta T p elem (Int.ofNat vals.length) aid off) $$ Hm
    have heq0 : (([∗list] i ↦ v ∈ vals,
          place_pts T env (placeOffset p ⟨(0 + i) * elemSz.raw⟩) dq v elem) : IProp GF) =
        ([∗list] i ↦ v ∈ vals,
          place_pts T env (placeOffset p ⟨i * elemSz.raw⟩) dq v elem) := by
      apply BigSepL.bigSepL_eq; intro k w _; simp
    icases (show ([∗list] i ↦ v ∈ vals, place_pts T env (placeOffset p ⟨i * elemSz.raw⟩) dq v elem) ⊢@{IProp GF}
        ([∗list] i ↦ v ∈ vals, place_pts T env (placeOffset p ⟨(0 + i) * elemSz.raw⟩) dq v elem) from
      by rw [heq0]) $$ Helems with Helems'
    icases (bigSepL_to_decodeArrayElems T env p dq aid off elem elemSz elemAl hwf helay vals 0) $$ Hm0 Helems' with
      ⟨%bs, ⟨%hlen_bs, %hdec⟩, Hsl, Hval⟩
    have hoff_sl : (⟨off.bytesNat + 0 * elemSz.raw⟩ : Offset) = off := by
      cases off; simp [Size.bytesNat]
    ihave %hmeta_p := (show slice_meta T p elem (Int.ofNat vals.length) aid off ⊢@{IProp GF}
        ⌜p.ptr.metadata = some (.ElementCount (Int.ofNat vals.length))⌝ from by
      unfold slice_meta
      iintro ⟨%k, %ba, %asz, %aal, %s, %a, %hp, _⟩
      ipureintro; exact hp.2.1) $$ Hm
    iapply hraw.mpr
    iexists aid, off, bs
    isplitr; · ipureintro; exact ⟨hmeta_p, hdec, hlen_bs⟩
    isplitr; · iexact Hm
    isplitl [Hsl]
    · rw [hoff_sl]; iexact Hsl
    · iexact Hval

/-- Uninitialized full-split `⊣⊢` decomposition of `slice_pts_uninit` into `slice_meta` and
`count.toNat` element `place_pts_uninit`s. -/
theorem slice_pts_uninit_split (T : Type) [Target T] {GF : BundledGFunctors} [G : BasicMemGS T GF]
    (env : GlobalEnv (BasicMem T)) (p : Place (BasicProvenance Unit)) (dq : DFrac)
    (elem : Ty) (count : _root_.Int) (elemSz : Size) (elemAl : Align)
    (hwf : elem.Wf T env.prog)
    (helay : elem.layout? T = some (.Sized elemSz elemAl))
    (hmeta : p.ptr.metadata = some (.ElementCount count)) :
    slice_pts_uninit T env p dq elem ⊣⊢@{IProp GF}
      ∃ aid, ∃ off, slice_meta T p elem count aid off ∗
        ([∗list] i ∈ List.range count.toNat,
          place_pts_uninit T env (placeOffset p ⟨i * elemSz.raw⟩) dq elem) := by
  isplit
  · iintro Hun
    icases (show slice_pts_uninit T env p dq elem ⊢@{IProp GF}
        ∃ bs aid off count elemSz elemAl,
          ⌜elem.layout? T = some (.Sized elemSz elemAl) ∧
            bs.length = count.toNat * elemSz.raw⌝ ∗
          slice_meta T p elem count aid off ∗
          alloc_slice_pts (T := T) aid off dq bs from by
      unfold slice_pts_uninit slice_pts_raw; exact .rfl) $$ Hun with
      ⟨%bs, %aid, %off, %cnt, %esz', %eal', ⟨%helay', %hlen⟩, #Hm, Hsl⟩
    rw [helay] at helay'; cases helay'
    ihave %hcnt_eq := (show slice_meta T p elem cnt aid off ⊢@{IProp GF}
        ⌜p.ptr.metadata = some (.ElementCount cnt)⌝ from by
      unfold slice_meta; iintro ⟨%k, %ba, %asz, %aal, %s, %a, %hp, _⟩; ipureintro; exact hp.2.1) $$ Hm
    rw [hmeta] at hcnt_eq
    injection hcnt_eq with hc1
    injection hc1 with hc2
    subst hc2
    ihave #Hm0 := (slice_meta_to_place_meta T p elem count aid off) $$ Hm
    iexists aid, off
    isplitr; · iexact Hm
    have heq0 : (([∗list] i ∈ List.range count.toNat,
          place_pts_uninit T env (placeOffset p ⟨(0 + i) * elemSz.raw⟩) dq elem) : IProp GF) =
        ([∗list] i ∈ List.range count.toNat,
          place_pts_uninit T env (placeOffset p ⟨i * elemSz.raw⟩) dq elem) := by
      apply BigSepL.bigSepL_eq; intro k j _; simp
    rw [← heq0]
    iapply (uninit_array_to_bigSepL T env p dq aid off elem elemSz elemAl hwf helay count.toNat 0) $$ Hm0
    iexists bs
    isplitr; · ipureintro; exact hlen
    have hoff_sl : (⟨off.bytesNat + 0 * elemSz.raw⟩ : Offset) = off := by
      cases off; simp [Size.bytesNat]
    rw [hoff_sl]; iexact Hsl
  · iintro ⟨%aid, %off, #Hm, Hlist⟩
    ihave #Hm0 := (slice_meta_to_place_meta T p elem count aid off) $$ Hm
    have heq0 : (([∗list] i ∈ List.range count.toNat,
          place_pts_uninit T env (placeOffset p ⟨(0 + i) * elemSz.raw⟩) dq elem) : IProp GF) =
        ([∗list] i ∈ List.range count.toNat,
          place_pts_uninit T env (placeOffset p ⟨i * elemSz.raw⟩) dq elem) := by
      apply BigSepL.bigSepL_eq; intro k j _; simp
    icases (show ([∗list] i ∈ List.range count.toNat,
          place_pts_uninit T env (placeOffset p ⟨i * elemSz.raw⟩) dq elem) ⊢@{IProp GF}
        ([∗list] i ∈ List.range count.toNat,
          place_pts_uninit T env (placeOffset p ⟨(0 + i) * elemSz.raw⟩) dq elem) from
      by rw [heq0]) $$ Hlist with Hlist'
    icases (bigSepL_to_uninit_array T env p dq aid off elem elemSz elemAl hwf helay count.toNat 0) $$ Hm0 Hlist' with
      ⟨%bs, %hlen, Hsl⟩
    have hoff_sl : (⟨off.bytesNat + 0 * elemSz.raw⟩ : Offset) = off := by
      cases off; simp [Size.bytesNat]
    unfold slice_pts_uninit slice_pts_raw
    iexists bs, aid, off, count, elemSz, elemAl
    isplitr; · ipureintro; exact ⟨helay, hlen⟩
    isplitr; · iexact Hm
    rw [hoff_sl]; iexact Hsl

/-- Split a `slice_pts` at boundary index `k ≤ vals.length` into prefix and suffix slices. -/
theorem slice_pts_split_prefix (T : Type) [Target T] {GF : BundledGFunctors} [G : BasicMemGS T GF]
    (env : GlobalEnv (BasicMem T)) (p : Place (BasicProvenance Unit)) (dq : DFrac)
    (vals : List (Value (BasicProvenance Unit))) (elem : Ty)
    (elemSz : Size) (elemAl : Align) (k : Nat)
    (hwf : elem.Wf T env.prog)
    (helay : elem.layout? T = some (.Sized elemSz elemAl))
    (hk : k ≤ vals.length) :
    slice_pts T env p dq vals elem ⊣⊢@{IProp GF}
      ∃ aid, ∃ off, slice_meta T p elem (Int.ofNat vals.length) aid off ∗
        slice_pts T env (sliceOffset p Size.ZERO (Int.ofNat k)) dq (vals.take k) elem ∗
        slice_pts T env (sliceOffset p ⟨k * elemSz.raw⟩ (Int.ofNat (vals.length - k))) dq (vals.drop k) elem := by
  let p_pre := sliceOffset p Size.ZERO (Int.ofNat k)
  let p_suf := sliceOffset p ⟨k * elemSz.raw⟩ (Int.ofNat (vals.length - k))
  have hsplit := slice_pts_split (GF := GF) T env p dq vals elem elemSz elemAl hwf helay
  have hsplit_pre := slice_pts_split (GF := GF) T env p_pre dq (vals.take k) elem elemSz elemAl hwf helay
  have hsplit_suf := slice_pts_split (GF := GF) T env p_suf dq (vals.drop k) elem elemSz elemAl hwf helay
  have htake_len : (vals.take k).length = k := List.length_take_of_le hk
  have hdrop_len : (vals.drop k).length = vals.length - k := List.length_drop
  have hpre_off : ∀ j : Nat, placeOffset p_pre ⟨j * elemSz.raw⟩ = placeOffset p ⟨j * elemSz.raw⟩ := by
    intro j; simp [p_pre, placeOffset, ThinPointer.widen, Size.bytes]
  have hpre_eq : (([∗list] i ↦ v ∈ vals.take k, place_pts T env (placeOffset p_pre ⟨i * elemSz.raw⟩) dq v elem) : IProp GF) =
      ([∗list] i ↦ v ∈ vals.take k, place_pts T env (placeOffset p ⟨i * elemSz.raw⟩) dq v elem) := by
    apply BigSepL.bigSepL_eq; intro j w _; rw [hpre_off j]
  have hsuf_eq : (([∗list] i ↦ v ∈ vals.drop k, place_pts T env (placeOffset p_suf ⟨i * elemSz.raw⟩) dq v elem) : IProp GF) =
      ([∗list] i ↦ v ∈ vals.drop k, place_pts T env (placeOffset p ⟨(k + i) * elemSz.raw⟩) dq v elem) := by
    apply BigSepL.bigSepL_eq; intro j w _
    simp only [p_suf, placeOffset_sliceOffset]
    have hadd : k * elemSz.raw + j * elemSz.raw = (k + j) * elemSz.raw := (Nat.add_mul k j elemSz.raw).symm
    rw [hadd]
  have hbig_app : ([∗list] i ↦ v ∈ vals, place_pts T env (placeOffset p ⟨i * elemSz.raw⟩) dq v elem) ⊣⊢@{IProp GF}
      ([∗list] i ↦ v ∈ vals.take k, place_pts T env (placeOffset p ⟨i * elemSz.raw⟩) dq v elem) ∗
      ([∗list] i ↦ v ∈ vals.drop k, place_pts T env (placeOffset p ⟨(k + i) * elemSz.raw⟩) dq v elem) := by
    conv => lhs; rw [← List.take_append_drop k vals]
    rw [(BigSepL.bigSepL_append (PROP := IProp GF)).to_eq, htake_len]
    have hcomm : (([∗list] j ↦ v ∈ vals.drop k, place_pts T env (placeOffset p ⟨(j + k) * elemSz.raw⟩) dq v elem) : IProp GF) =
        ([∗list] j ↦ v ∈ vals.drop k, place_pts T env (placeOffset p ⟨(k + j) * elemSz.raw⟩) dq v elem) := by
      apply BigSepL.bigSepL_eq; intro j w _; rw [Nat.add_comm]
    rw [hcomm]
    exact .rfl
  have hdvd : elemSz.bytes % elemAl.bytes = 0 :=
    Ty.wf_layout_sized_aligned T env.prog elem elemSz elemAl hwf helay
  isplit
  · iintro Hs
    icases hsplit.mp $$ Hs with ⟨%aid, %off, #Hm, Helems⟩
    icases hbig_app.mp $$ Helems with ⟨Hpre, Hsuf⟩
    ihave %hal_p := (show slice_meta T p elem (Int.ofNat vals.length) aid off ⊢@{IProp GF}
        ⌜elemAl.isAligned p.ptr.thin_pointer.addr = true⌝ from by
      unfold slice_meta; iintro ⟨%k0, %ba, %asz, %aal, %sz', %al', %hp, _⟩
      have he := hp.2.2.2.2.2.1; rw [helay] at he; cases he
      ipureintro; exact hp.2.2.2.2.2.2.2) $$ Hm
    have hal_pre : elemAl.isAligned (p.ptr.thin_pointer.addr + Size.ZERO.bytes) = true := by
      simpa [Size.ZERO, Size.bytes] using hal_p
    have hal_suf : elemAl.isAligned (p.ptr.thin_pointer.addr + (⟨k * elemSz.raw⟩ : Offset).bytes) = true :=
      array_elem_aligned_step hal_p hdvd k
    have hm_pre_shift := slice_meta_shift (GF := GF) T p elem (Int.ofNat vals.length) (Int.ofNat (vals.take k).length)
      aid off Size.ZERO elemSz elemAl (Int.natCast_nonneg _) helay hal_pre
    have hm_suf_shift := slice_meta_shift (GF := GF) T p elem (Int.ofNat vals.length) (Int.ofNat (vals.drop k).length)
      aid off ⟨k * elemSz.raw⟩ elemSz elemAl (Int.natCast_nonneg _) helay hal_suf
    rw [htake_len] at hm_pre_shift
    rw [hdrop_len] at hm_suf_shift
    ihave #Hm_pre := hm_pre_shift $$ Hm
    ihave #Hm_suf := hm_suf_shift $$ Hm
    iexists aid, off
    isplitr; · iexact Hm
    isplitl [Hpre]
    · iapply hsplit_pre.mpr
      iexists aid, ⟨off.bytesNat + Size.ZERO.bytesNat⟩
      isplitr; · rw [htake_len]; iexact Hm_pre
      rw [hpre_eq]; iexact Hpre
    · iapply hsplit_suf.mpr
      iexists aid, ⟨off.bytesNat + (⟨k * elemSz.raw⟩ : Offset).bytesNat⟩
      isplitr; · rw [hdrop_len]; iexact Hm_suf
      rw [hsuf_eq]; iexact Hsuf
  · iintro ⟨%aid, %off, #Hm, Hpre, Hsuf⟩
    icases hsplit_pre.mp $$ Hpre with ⟨%aid1, %off1, _, Hpre_elems⟩
    icases hsplit_suf.mp $$ Hsuf with ⟨%aid2, %off2, _, Hsuf_elems⟩
    iapply hsplit.mpr
    iexists aid, off
    isplitr; · iexact Hm
    iapply hbig_app.mpr
    isplitl [Hpre_elems]
    · rw [← hpre_eq]; iexact Hpre_elems
    · rw [← hsuf_eq]; iexact Hsuf_elems

/-- Single-element index split of `slice_pts` at index `k` with `vals[k]? = some v_k`,
decomposing into prefix slice `[0..k)`, element `k` `place_pts`, and suffix slice `(k..vals.length)`. -/
theorem slice_pts_split_at (T : Type) [Target T] {GF : BundledGFunctors} [G : BasicMemGS T GF]
    (env : GlobalEnv (BasicMem T)) (p : Place (BasicProvenance Unit)) (dq : DFrac)
    (vals : List (Value (BasicProvenance Unit))) (elem : Ty)
    (elemSz : Size) (elemAl : Align) (k : Nat) (v_k : Value (BasicProvenance Unit))
    (hwf : elem.Wf T env.prog)
    (helay : elem.layout? T = some (.Sized elemSz elemAl))
    (hk : vals[k]? = some v_k) :
    slice_pts T env p dq vals elem ⊣⊢@{IProp GF}
      ∃ aid, ∃ off, slice_meta T p elem (Int.ofNat vals.length) aid off ∗
        slice_pts T env (sliceOffset p Size.ZERO (Int.ofNat k)) dq (vals.take k) elem ∗
        place_pts T env (placeOffset p ⟨k * elemSz.raw⟩) dq v_k elem ∗
        slice_pts T env (sliceOffset p ⟨(k + 1) * elemSz.raw⟩ (Int.ofNat (vals.length - (k + 1))))
          dq (vals.drop (k + 1)) elem := by
  obtain ⟨hk_lt, hget⟩ := List.getElem?_eq_some_iff.mp hk
  let p_pre := sliceOffset p Size.ZERO (Int.ofNat k)
  let p_suf := sliceOffset p ⟨(k + 1) * elemSz.raw⟩ (Int.ofNat (vals.length - (k + 1)))
  have hsplit := slice_pts_split (GF := GF) T env p dq vals elem elemSz elemAl hwf helay
  have hsplit_pre := slice_pts_split (GF := GF) T env p_pre dq (vals.take k) elem elemSz elemAl hwf helay
  have hsplit_suf := slice_pts_split (GF := GF) T env p_suf dq (vals.drop (k + 1)) elem elemSz elemAl hwf helay
  have htake_len : (vals.take k).length = k := List.length_take_of_le (Nat.le_of_lt hk_lt)
  have hdrop_len : (vals.drop (k + 1)).length = vals.length - (k + 1) := List.length_drop
  have hvals_eq : vals.take k ++ v_k :: vals.drop (k + 1) = vals := by
    have h := List.take_append_drop (k + 1) vals
    rw [List.take_succ_eq_append_getElem hk_lt, hget, List.append_assoc] at h
    exact h
  have hpre_off : ∀ j : Nat, placeOffset p_pre ⟨j * elemSz.raw⟩ = placeOffset p ⟨j * elemSz.raw⟩ := by
    intro j; simp [p_pre, placeOffset, ThinPointer.widen, Size.bytes]
  have hpre_eq : (([∗list] i ↦ v ∈ vals.take k, place_pts T env (placeOffset p_pre ⟨i * elemSz.raw⟩) dq v elem) : IProp GF) =
      ([∗list] i ↦ v ∈ vals.take k, place_pts T env (placeOffset p ⟨i * elemSz.raw⟩) dq v elem) := by
    apply BigSepL.bigSepL_eq; intro j w _; rw [hpre_off j]
  have hsuf_eq : (([∗list] i ↦ v ∈ vals.drop (k + 1), place_pts T env (placeOffset p_suf ⟨i * elemSz.raw⟩) dq v elem) : IProp GF) =
      ([∗list] i ↦ v ∈ vals.drop (k + 1), place_pts T env (placeOffset p ⟨(k + 1 + i) * elemSz.raw⟩) dq v elem) := by
    apply BigSepL.bigSepL_eq; intro j w _
    simp only [p_suf, placeOffset_sliceOffset]
    have hadd : (k + 1) * elemSz.raw + j * elemSz.raw = (k + 1 + j) * elemSz.raw :=
      (Nat.add_mul (k + 1) j elemSz.raw).symm
    rw [hadd]
  have hbig_eqv : ([∗list] i ↦ v ∈ vals, place_pts T env (placeOffset p ⟨i * elemSz.raw⟩) dq v elem) ⊣⊢@{IProp GF}
      ([∗list] i ↦ v ∈ vals.take k, place_pts T env (placeOffset p ⟨i * elemSz.raw⟩) dq v elem) ∗
      place_pts T env (placeOffset p ⟨k * elemSz.raw⟩) dq v_k elem ∗
      ([∗list] j ↦ v ∈ vals.drop (k + 1),
        place_pts T env (placeOffset p ⟨(k + 1 + j) * elemSz.raw⟩) dq v elem) := by
    conv => lhs; rw [← hvals_eq]
    rw [(BigSepL.bigSepL_append (PROP := IProp GF)).to_eq,
      (BigSepL.bigSepL_cons (PROP := IProp GF)).to_eq, htake_len, Nat.zero_add]
    have hcomm : (([∗list] j ↦ v ∈ vals.drop (k + 1),
          place_pts T env (placeOffset p ⟨(j + 1 + k) * elemSz.raw⟩) dq v elem) : IProp GF) =
        ([∗list] j ↦ v ∈ vals.drop (k + 1),
          place_pts T env (placeOffset p ⟨(k + 1 + j) * elemSz.raw⟩) dq v elem) := by
      apply BigSepL.bigSepL_eq; intro j w _
      have hadd : j + 1 + k = k + 1 + j := by omega
      rw [hadd]
    rw [hcomm]
    exact .rfl
  have hdvd : elemSz.bytes % elemAl.bytes = 0 :=
    Ty.wf_layout_sized_aligned T env.prog elem elemSz elemAl hwf helay
  isplit
  · iintro Hs
    icases hsplit.mp $$ Hs with ⟨%aid, %off, #Hm, Helems⟩
    icases hbig_eqv.mp $$ Helems with ⟨Hpre, Hk, Hsuf⟩
    ihave %hal_p := (show slice_meta T p elem (Int.ofNat vals.length) aid off ⊢@{IProp GF}
        ⌜elemAl.isAligned p.ptr.thin_pointer.addr = true⌝ from by
      unfold slice_meta; iintro ⟨%k0, %ba, %asz, %aal, %sz', %al', %hp, _⟩
      have he := hp.2.2.2.2.2.1; rw [helay] at he; cases he
      ipureintro; exact hp.2.2.2.2.2.2.2) $$ Hm
    have hal_pre : elemAl.isAligned (p.ptr.thin_pointer.addr + Size.ZERO.bytes) = true := by
      simpa [Size.ZERO, Size.bytes] using hal_p
    have hal_suf : elemAl.isAligned (p.ptr.thin_pointer.addr + (⟨(k + 1) * elemSz.raw⟩ : Offset).bytes) = true :=
      array_elem_aligned_step hal_p hdvd (k + 1)
    have hm_pre_shift := slice_meta_shift (GF := GF) T p elem (Int.ofNat vals.length) (Int.ofNat (vals.take k).length)
      aid off Size.ZERO elemSz elemAl (Int.natCast_nonneg _) helay hal_pre
    have hm_suf_shift := slice_meta_shift (GF := GF) T p elem (Int.ofNat vals.length) (Int.ofNat (vals.drop (k + 1)).length)
      aid off ⟨(k + 1) * elemSz.raw⟩ elemSz elemAl (Int.natCast_nonneg _) helay hal_suf
    rw [htake_len] at hm_pre_shift
    rw [hdrop_len] at hm_suf_shift
    ihave #Hm_pre := hm_pre_shift $$ Hm
    ihave #Hm_suf := hm_suf_shift $$ Hm
    iexists aid, off
    isplitr; · iexact Hm
    isplitl [Hpre]
    · iapply hsplit_pre.mpr
      iexists aid, ⟨off.bytesNat + Size.ZERO.bytesNat⟩
      isplitr; · rw [htake_len]; iexact Hm_pre
      rw [hpre_eq]; iexact Hpre
    isplitl [Hk]; · iexact Hk
    · iapply hsplit_suf.mpr
      iexists aid, ⟨off.bytesNat + (⟨(k + 1) * elemSz.raw⟩ : Offset).bytesNat⟩
      isplitr; · rw [hdrop_len]; iexact Hm_suf
      rw [hsuf_eq]; iexact Hsuf
  · iintro ⟨%aid, %off, #Hm, Hpre, Hk, Hsuf⟩
    icases hsplit_pre.mp $$ Hpre with ⟨%aid1, %off1, _, Hpre_elems⟩
    icases hsplit_suf.mp $$ Hsuf with ⟨%aid2, %off2, _, Hsuf_elems⟩
    iapply hsplit.mpr
    iexists aid, off
    isplitr; · iexact Hm
    iapply hbig_eqv.mpr
    isplitl [Hpre_elems]
    · rw [← hpre_eq]; iexact Hpre_elems
    isplitl [Hk]; · iexact Hk
    · rw [← hsuf_eq]; iexact Hsuf_elems

/-- Single-element read accessor for a slice `.Slice elem` (arbitrary `dq`),
framing away all other elements inside the returned wand. -/
theorem slice_pts_elem_acc_read (T : Type) [Target T] {GF : BundledGFunctors} [G : BasicMemGS T GF]
    (env : GlobalEnv (BasicMem T)) (p : Place (BasicProvenance Unit)) (dq : DFrac)
    (vals : List (Value (BasicProvenance Unit))) (elem : Ty)
    (elemSz : Size) (elemAl : Align) (k : Nat) (v_k : Value (BasicProvenance Unit))
    (hwf : elem.Wf T env.prog)
    (helay : elem.layout? T = some (.Sized elemSz elemAl))
    (hk : vals[k]? = some v_k) :
    slice_pts T env p dq vals elem ⊢@{IProp GF}
      place_pts T env (placeOffset p ⟨k * elemSz.raw⟩) dq v_k elem ∗
      (place_pts T env (placeOffset p ⟨k * elemSz.raw⟩) dq v_k elem -∗
        slice_pts T env p dq vals elem) := by
  obtain ⟨hk_lt, hget⟩ := List.getElem?_eq_some_iff.mp hk
  iintro Hs
  icases (slice_pts_split T env p dq vals elem elemSz elemAl hwf helay).mp $$ Hs with
    ⟨%aid, %off, #Hm, Helems⟩
  icases (BigSepL.bigSepL_lookup_acc (PROP := IProp GF) hk).mp $$ Helems with ⟨Hk, Hclose⟩
  isplitl [Hk]; · iexact Hk
  iintro Hk'
  ihave Helems' := Hclose $$ %v_k Hk'
  have hset_eq : vals.set k v_k = vals := by
    rw [← hget]; exact List.set_getElem_self hk_lt
  iapply (slice_pts_split T env p dq vals elem elemSz elemAl hwf helay).mpr
  iexists aid, off
  isplitr; · iexact Hm
  iapply (show ([∗list] i ↦ v ∈ vals.set k v_k,
        place_pts T env (placeOffset p ⟨i * elemSz.raw⟩) dq v elem) ⊢@{IProp GF}
      ([∗list] i ↦ v ∈ vals,
        place_pts T env (placeOffset p ⟨i * elemSz.raw⟩) dq v elem) from by rw [hset_eq])
  iexact Helems'

/-- Single-element write accessor for a slice `.Slice elem` (`dq = .own 1`),
allowing element `k` to be updated to `v_k'` while framing away all other elements. -/
theorem slice_pts_elem_acc_write (T : Type) [Target T] {GF : BundledGFunctors} [G : BasicMemGS T GF]
    (env : GlobalEnv (BasicMem T)) (p : Place (BasicProvenance Unit))
    (vals : List (Value (BasicProvenance Unit))) (elem : Ty)
    (elemSz : Size) (elemAl : Align) (k : Nat) (v_k : Value (BasicProvenance Unit))
    (hwf : elem.Wf T env.prog)
    (helay : elem.layout? T = some (.Sized elemSz elemAl))
    (hk : vals[k]? = some v_k) :
    slice_pts T env p (.own 1) vals elem ⊢@{IProp GF}
      place_pts T env (placeOffset p ⟨k * elemSz.raw⟩) (.own 1) v_k elem ∗
      (∀ v_k' : Value (BasicProvenance Unit),
        place_pts T env (placeOffset p ⟨k * elemSz.raw⟩) (.own 1) v_k' elem -∗
        slice_pts T env p (.own 1) (vals.set k v_k') elem) := by
  iintro Hs
  icases (slice_pts_split T env p (.own 1) vals elem elemSz elemAl hwf helay).mp $$ Hs with
    ⟨%aid, %off, #Hm, Helems⟩
  icases (BigSepL.bigSepL_insert_acc hk) $$ Helems with ⟨Hk, Hclose⟩
  isplitl [Hk]; · iexact Hk
  iintro %v_k' Hk'
  ihave Helems' := Hclose $$ %v_k' Hk'
  iapply (slice_pts_split T env p (.own 1) (vals.set k v_k') elem elemSz elemAl hwf helay).mpr
  iexists aid, off
  isplitr
  · simp only [List.length_set]; iexact Hm
  · iexact Helems'

/-- Single-element accessor for `slice_pts_uninit`, framing away all other uninitialized slots. -/
theorem slice_pts_uninit_elem_acc (T : Type) [Target T] {GF : BundledGFunctors} [G : BasicMemGS T GF]
    (env : GlobalEnv (BasicMem T)) (p : Place (BasicProvenance Unit)) (dq : DFrac)
    (elem : Ty) (count : _root_.Int) (elemSz : Size) (elemAl : Align)
    (k : Nat) (hk : k < count.toNat)
    (hwf : elem.Wf T env.prog)
    (helay : elem.layout? T = some (.Sized elemSz elemAl))
    (hmeta : p.ptr.metadata = some (.ElementCount count)) :
    slice_pts_uninit T env p dq elem ⊢@{IProp GF}
      place_pts_uninit T env (placeOffset p ⟨k * elemSz.raw⟩) dq elem ∗
      (place_pts_uninit T env (placeOffset p ⟨k * elemSz.raw⟩) dq elem -∗
        slice_pts_uninit T env p dq elem) := by
  have hget : (List.range count.toNat)[k]? = some k := by
    rw [List.getElem?_eq_some_iff]
    exact ⟨by simp [hk], by simp⟩
  iintro Hun
  icases (slice_pts_uninit_split T env p dq elem count elemSz elemAl hwf helay hmeta).mp $$ Hun with
    ⟨%aid, %off, #Hm, Helems⟩
  icases (BigSepL.bigSepL_lookup_acc (PROP := IProp GF) hget).mp $$ Helems with ⟨Hk, Hclose⟩
  isplitl [Hk]; · iexact Hk
  iintro Hk'
  ihave Helems' := Hclose $$ %k Hk'
  have hset_eq : (List.range count.toNat).set k k = List.range count.toNat := by
    have hk_len : k < (List.range count.toNat).length := by simp [hk]
    have hval : (List.range count.toNat)[k]'hk_len = k := by simp
    conv => lhs; arg 3; rw [← hval]
    exact List.set_getElem_self hk_len
  iapply (slice_pts_uninit_split T env p dq elem count elemSz elemAl hwf helay hmeta).mpr
  iexists aid, off
  isplitr; · iexact Hm
  iapply (show ([∗list] i ∈ (List.range count.toNat).set k k,
        place_pts_uninit T env (placeOffset p ⟨i * elemSz.raw⟩) dq elem) ⊢@{IProp GF}
      ([∗list] i ∈ List.range count.toNat,
        place_pts_uninit T env (placeOffset p ⟨i * elemSz.raw⟩) dq elem) from by rw [hset_eq])
  iexact Helems'

/-- Bi-entailment casting between an array `place_pts` and a wide slice `slice_pts`
with metadata `ElementCount count`. -/
theorem slice_pts_iff_array (T : Type) [Target T] {GF : BundledGFunctors} [G : BasicMemGS T GF]
    (env : GlobalEnv (BasicMem T)) (p : Place (BasicProvenance Unit)) (dq : DFrac)
    (vals : List (Value (BasicProvenance Unit)))
    (elem : Ty) (count : _root_.Int)
    (hwf : (Ty.Array elem count).Wf T env.prog) :
    place_pts T env p dq (.Tuple vals) (.Array elem count) ⊣⊢@{IProp GF}
      slice_pts T env { p with ptr := p.ptr.thin_pointer.widen (some (.ElementCount count)) } dq vals elem := by
  obtain ⟨hcnt, helem_wf, elemSz, elemAl, helay⟩ := Ty.wf_array T env.prog elem count hwf
  obtain ⟨_, _, _, hlay_arr⟩ := Ty.wf_array_layout T env.prog elem count elemSz elemAl hwf helay
  let p_wide : Place (BasicProvenance Unit) := { p with ptr := p.ptr.thin_pointer.widen (some (.ElementCount count)) }
  have hplace_eq : ∀ i : Nat, placeOffset p_wide ⟨i * elemSz.raw⟩ = placeOffset p ⟨i * elemSz.raw⟩ := by
    intro i; simp [p_wide, placeOffset, ThinPointer.widen]
  have hbig_eq : (([∗list] i ↦ v ∈ vals, place_pts T env (placeOffset p_wide ⟨i * elemSz.raw⟩) dq v elem) : IProp GF) =
      ([∗list] i ↦ v ∈ vals, place_pts T env (placeOffset p ⟨i * elemSz.raw⟩) dq v elem) := by
    apply BigSepL.bigSepL_eq; intro i w _; rw [hplace_eq i]
  have harr_split := place_pts_array_split (GF := GF) T env p dq vals elem count elemSz elemAl hwf helay
  have hsl_split := slice_pts_split (GF := GF) T env p_wide dq vals elem elemSz elemAl helem_wf helay
  isplit
  · iintro Hpts
    icases harr_split.mp $$ Hpts with ⟨%aid, %off, #Hm, %hlen, Helems⟩
    have hcnt_eq : Int.ofNat vals.length = count := by
      rw [hlen]; exact Int.toNat_of_nonneg hcnt
    iapply hsl_split.mpr
    iexists aid, off
    isplitr
    · rw [hcnt_eq]
      iapply (slice_meta_of_place_meta_array T p elem count aid off elemSz elemAl hcnt helay hlay_arr) $$ Hm
    · rw [hbig_eq]; iexact Helems
  · iintro Hs
    icases hsl_split.mp $$ Hs with ⟨%aid, %off, #Hm, Helems⟩
    ihave %hcnt_eq := (show slice_meta T p_wide elem (Int.ofNat vals.length) aid off ⊢@{IProp GF}
        ⌜vals.length = count.toNat⌝ from by
      unfold slice_meta
      iintro ⟨%k, %ba, %asz, %aal, %s, %a, %hp, _⟩
      have h1 := hp.2.1
      simp only [p_wide, ThinPointer.widen, Option.some.injEq, PointerMeta.ElementCount.injEq] at h1
      ipureintro
      rw [h1]; rfl) $$ Hm
    have hcnt_int : Int.ofNat vals.length = count := by
      rw [hcnt_eq]; exact Int.toNat_of_nonneg hcnt
    iapply harr_split.mpr
    iexists aid, off
    isplitr
    · iapply (place_meta_array_of_slice_meta T p elem count aid off elemSz elemAl helay hlay_arr)
      iapply (show slice_meta T p_wide elem (Int.ofNat vals.length) aid off ⊢@{IProp GF}
          slice_meta T { p with ptr := p.ptr.thin_pointer.widen (some (.ElementCount count)) } elem count aid off from by
        dsimp only [p_wide]; rw [hcnt_int])
      iexact Hm
    isplitr; · ipureintro; exact hcnt_eq
    rw [← hbig_eq]; iexact Helems

/-- Cast an array `place_pts` into a wide slice `slice_pts` with `ElementCount count`. -/
theorem slice_pts_of_array (T : Type) [Target T] {GF : BundledGFunctors} [G : BasicMemGS T GF]
    (env : GlobalEnv (BasicMem T)) (p : Place (BasicProvenance Unit)) (dq : DFrac)
    (vals : List (Value (BasicProvenance Unit)))
    (elem : Ty) (count : _root_.Int)
    (hwf : (Ty.Array elem count).Wf T env.prog) :
    place_pts T env p dq (.Tuple vals) (.Array elem count) ⊢@{IProp GF}
      slice_pts T env { p with ptr := p.ptr.thin_pointer.widen (some (.ElementCount count)) } dq vals elem :=
  (slice_pts_iff_array T env p dq vals elem count hwf).1

/-- Bi-entailment casting between uninitialized array `place_pts_uninit` and `slice_pts_uninit`. -/
theorem slice_pts_uninit_iff_array (T : Type) [Target T] {GF : BundledGFunctors} [G : BasicMemGS T GF]
    (env : GlobalEnv (BasicMem T)) (p : Place (BasicProvenance Unit)) (dq : DFrac)
    (elem : Ty) (count : _root_.Int)
    (hwf : (Ty.Array elem count).Wf T env.prog) :
    place_pts_uninit T env p dq (.Array elem count) ⊣⊢@{IProp GF}
      slice_pts_uninit T env { p with ptr := p.ptr.thin_pointer.widen (some (.ElementCount count)) } dq elem := by
  obtain ⟨hcnt, helem_wf, elemSz, elemAl, helay⟩ := Ty.wf_array T env.prog elem count hwf
  obtain ⟨_, _, _, hlay_arr⟩ := Ty.wf_array_layout T env.prog elem count elemSz elemAl hwf helay
  let p_wide : Place (BasicProvenance Unit) := { p with ptr := p.ptr.thin_pointer.widen (some (.ElementCount count)) }
  have hmeta_w : p_wide.ptr.metadata = some (.ElementCount count) := rfl
  have hplace_eq : ∀ i : Nat, placeOffset p_wide ⟨i * elemSz.raw⟩ = placeOffset p ⟨i * elemSz.raw⟩ := by
    intro i; simp [p_wide, placeOffset, ThinPointer.widen]
  have hbig_eq : (([∗list] i ∈ List.range count.toNat,
        place_pts_uninit T env (placeOffset p_wide ⟨i * elemSz.raw⟩) dq elem) : IProp GF) =
      ([∗list] i ∈ List.range count.toNat,
        place_pts_uninit T env (placeOffset p ⟨i * elemSz.raw⟩) dq elem) := by
    apply BigSepL.bigSepL_eq; intro i j _; rw [hplace_eq j]
  have harr_split := place_pts_uninit_array_split (GF := GF) T env p dq elem count elemSz elemAl hwf helay
  have hsl_split := slice_pts_uninit_split (GF := GF) T env p_wide dq elem count elemSz elemAl helem_wf helay hmeta_w
  isplit
  · iintro Hun
    icases harr_split.mp $$ Hun with ⟨%aid, %off, #Hm, Helems⟩
    iapply hsl_split.mpr
    iexists aid, off
    isplitr
    · iapply (slice_meta_of_place_meta_array T p elem count aid off elemSz elemAl hcnt helay hlay_arr) $$ Hm
    · rw [hbig_eq]; iexact Helems
  · iintro Hs
    icases hsl_split.mp $$ Hs with ⟨%aid, %off, #Hm, Helems⟩
    iapply harr_split.mpr
    iexists aid, off
    isplitr
    · iapply (place_meta_array_of_slice_meta T p elem count aid off elemSz elemAl helay hlay_arr) $$ Hm
    · rw [← hbig_eq]; iexact Helems

/-- Cast an uninitialized array `place_pts_uninit` into a wide `slice_pts_uninit`. -/
theorem slice_pts_uninit_of_array (T : Type) [Target T] {GF : BundledGFunctors} [G : BasicMemGS T GF]
    (env : GlobalEnv (BasicMem T)) (p : Place (BasicProvenance Unit)) (dq : DFrac)
    (elem : Ty) (count : _root_.Int)
    (hwf : (Ty.Array elem count).Wf T env.prog) :
    place_pts_uninit T env p dq (.Array elem count) ⊢@{IProp GF}
      slice_pts_uninit T env { p with ptr := p.ptr.thin_pointer.widen (some (.ElementCount count)) } dq elem :=
  (slice_pts_uninit_iff_array T env p dq elem count hwf).1

end SliceAlgebra

end MiniRust.Iris
