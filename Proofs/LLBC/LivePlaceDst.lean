/-
  Live DST Points-To Algebra (`LLBC/LivePlaceDst.lean`).

  Extends `LLBC.LivePlaceAlgebra` and `LLBC.IrisExt.VTableWP` with proportional-`alloc_alive`
  (`live_*`) points-to predicates and algebra for dynamically sized types (DSTs):

  - Section 1: `Fractional` instances and element-focusing / split / `alloc_alive` helpers for
    `live_place_pts` and `live_typed_slice_pts` (including `.Slice` / `str`).
  - Section 2: `live_trait_object_pts` — proportional-`alloc_alive` wrapper over
    `LLBC.IrisExt.trait_object_pts` for `dyn Trait`.
  - Section 3: `live_dst_place_pts_raw`, `live_dst_tuple_pts_raw`, and `live_dst_tuple_pts` —
    proportional-`alloc_alive` wrappers over `LLBC.IrisExt.dst_place_pts_raw`,
    `dst_tuple_pts_raw`, and `dst_tuple_pts` for unsized-tail structs (with slice, trait-object,
    and nested DST tuple tail splits & recombinations).
  - Section 4: `live_dst_place_pts_uninit`, `live_trait_object_pts_to_uninit`, and
    `live_dst_tuple_pts_to_uninit` — uninitialized/deinit conversion helpers for DST places.
-/
import Proofs.LLBC.LivePlaceAlgebra
import Proofs.LLBC.IrisExt.VTableWP

local stepindex Nat

namespace LLBC

open _root_.Iris _root_.Iris.Std _root_.Iris.BI _root_.Iris.ProofMode
open _root_.Iris.Algebra
open _root_.IrisITree
open _root_.Specr _root_.MiniRust _root_.MiniRust.Iris
open LLBC.IrisExt

/-! ## Section 1: `Fractional` Instances & `live_typed_slice_pts` Helpers -/

section LiveSliceExtras

variable {T : Type} [Target T] {GF : BundledGFunctors} [G : BasicMemGS T GF]

instance live_place_pts_fractional (env : GlobalEnv (BasicMem T)) (p : MrPlace)
    (v : MrValue) (ty : Ty) :
    Fractional (PROP := IProp GF) (fun q => live_place_pts T env p (.own q) v ty) where
  fractional q1 q2 := live_place_pts_split_iff env p q1 q2 v ty

instance live_place_pts_as_fractional {ioΦ ioq} (env : GlobalEnv (BasicMem T)) (p : MrPlace)
    (q : Qp) (v : MrValue) (ty : Ty) :
    AsFractional (PROP := IProp GF) (live_place_pts T env p (.own q) v ty) ioΦ
      (fun r => live_place_pts T env p (.own r) v ty) ioq q where
  as_fractional := .rfl
  as_fractional_fractional := live_place_pts_fractional env p v ty

instance live_typed_slice_pts_raw_fractional (env : GlobalEnv (BasicMem T)) (p : MrPlace)
    (bs : SpecList ByteVal) (elem : Ty) :
    Fractional (PROP := IProp GF) (fun q => live_typed_slice_pts_raw T env p (.own q) bs elem) where
  fractional q1 q2 := live_typed_slice_pts_raw_split env p q1 q2 bs elem

instance live_typed_slice_pts_raw_as_fractional {ioΦ ioq} (env : GlobalEnv (BasicMem T))
    (p : MrPlace) (q : Qp) (bs : SpecList ByteVal) (elem : Ty) :
    AsFractional (PROP := IProp GF) (live_typed_slice_pts_raw T env p (.own q) bs elem) ioΦ
      (fun r => live_typed_slice_pts_raw T env p (.own r) bs elem) ioq q where
  as_fractional := .rfl
  as_fractional_fractional := live_typed_slice_pts_raw_fractional env p bs elem

theorem live_typed_slice_pts_raw_agree (env : GlobalEnv (BasicMem T)) (p : MrPlace)
    (dq1 dq2 : DFrac) (bs1 bs2 : SpecList ByteVal) (elem : Ty) :
    ⊢@{IProp GF} live_typed_slice_pts_raw T env p dq1 bs1 elem -∗
      live_typed_slice_pts_raw T env p dq2 bs2 elem -∗ ⌜bs1 = bs2⌝ := by
  iintro H1 H2
  icases live_typed_slice_pts_raw_combine env p dq1 dq2 bs1 bs2 elem $$ H1 H2 with ⟨_, $⟩

theorem live_typed_slice_pts_raw_split_dfrac (env : GlobalEnv (BasicMem T)) (p : MrPlace)
    (dq1 dq2 : DFrac) (bs : SpecList ByteVal) (elem : Ty) :
    live_typed_slice_pts_raw T env p (dq1 • dq2) bs elem ⊣⊢@{IProp GF}
      live_typed_slice_pts_raw T env p dq1 bs elem ∗
      live_typed_slice_pts_raw T env p dq2 bs elem := by
  isplit
  · unfold live_typed_slice_pts_raw
    iintro ⟨%aid, %off, %cnt, %sz, %al, %hp, #Hm, Hsl⟩
    ihave ⟨H1, H2⟩ := (live_slice_pts_split_dfrac aid off dq1 dq2 bs).mp $$ Hsl
    isplitl [H1]
    · iexists aid, off, cnt, sz, al; isplitr; · ipureintro; exact hp
      isplitr; · iexact Hm
      iexact H1
    · iexists aid, off, cnt, sz, al; isplitr; · ipureintro; exact hp
      isplitr; · iexact Hm
      iexact H2
  · iintro ⟨H1, H2⟩
    icases live_typed_slice_pts_raw_combine env p dq1 dq2 bs bs elem $$ H1 H2 with ⟨H, _⟩
    iexact H

theorem live_typed_slice_pts_uninit_combine (env : GlobalEnv (BasicMem T)) (p : MrPlace)
    (dq1 dq2 : DFrac) (elem : Ty) :
    ⊢@{IProp GF} live_typed_slice_pts_uninit T env p dq1 elem -∗
      live_typed_slice_pts_uninit T env p dq2 elem -∗
      live_typed_slice_pts_uninit T env p (dq1 • dq2) elem := by
  unfold live_typed_slice_pts_uninit
  iintro ⟨%bs1, H1⟩ ⟨%bs2, H2⟩
  ihave ⟨H, _⟩ := live_typed_slice_pts_raw_combine env p dq1 dq2 bs1 bs2 elem $$ H1 H2
  iexists bs1; iexact H

theorem live_typed_slice_pts_uninit_split_dfrac (env : GlobalEnv (BasicMem T)) (p : MrPlace)
    (dq1 dq2 : DFrac) (elem : Ty) :
    live_typed_slice_pts_uninit T env p (dq1 • dq2) elem ⊣⊢@{IProp GF}
      live_typed_slice_pts_uninit T env p dq1 elem ∗
      live_typed_slice_pts_uninit T env p dq2 elem := by
  isplit
  · unfold live_typed_slice_pts_uninit
    iintro ⟨%bs, Hraw⟩
    ihave ⟨H1, H2⟩ := (live_typed_slice_pts_raw_split_dfrac env p dq1 dq2 bs elem).mp $$ Hraw
    isplitl [H1]
    · iexists bs; iexact H1
    · iexists bs; iexact H2
  · iintro ⟨H1, H2⟩
    iapply live_typed_slice_pts_uninit_combine env p dq1 dq2 elem $$ H1 H2

theorem live_typed_slice_pts_uninit_split_qp (env : GlobalEnv (BasicMem T)) (p : MrPlace)
    (q1 q2 : Qp) (elem : Ty) :
    live_typed_slice_pts_uninit T env p (.own (q1 + q2)) elem ⊣⊢@{IProp GF}
      live_typed_slice_pts_uninit T env p (.own q1) elem ∗
      live_typed_slice_pts_uninit T env p (.own q2) elem :=
  live_typed_slice_pts_uninit_split_dfrac env p (.own q1) (.own q2) elem

instance live_typed_slice_pts_uninit_fractional (env : GlobalEnv (BasicMem T)) (p : MrPlace)
    (elem : Ty) :
    Fractional (PROP := IProp GF) (fun q => live_typed_slice_pts_uninit T env p (.own q) elem) where
  fractional q1 q2 := live_typed_slice_pts_uninit_split_qp env p q1 q2 elem

instance live_typed_slice_pts_uninit_as_fractional {ioΦ ioq} (env : GlobalEnv (BasicMem T))
    (p : MrPlace) (q : Qp) (elem : Ty) :
    AsFractional (PROP := IProp GF) (live_typed_slice_pts_uninit T env p (.own q) elem) ioΦ
      (fun r => live_typed_slice_pts_uninit T env p (.own r) elem) ioq q where
  as_fractional := .rfl
  as_fractional_fractional := live_typed_slice_pts_uninit_fractional env p elem

theorem live_typed_slice_pts_uninit_persist (env : GlobalEnv (BasicMem T)) (p : MrPlace)
    (dq : DFrac) (elem : Ty) :
    ⊢@{IProp GF} live_typed_slice_pts_uninit T env p dq elem ==∗
      live_typed_slice_pts_uninit T env p .discard elem := by
  unfold live_typed_slice_pts_uninit
  iintro ⟨%bs, Hraw⟩
  imod live_typed_slice_pts_raw_persist env p dq bs elem $$ Hraw with Hraw'
  imodintro
  iexists bs; iexact Hraw'

theorem live_typed_slice_pts_uninit_dup_dfrac (env : GlobalEnv (BasicMem T)) (p : MrPlace)
    (elem : Ty) :
    live_typed_slice_pts_uninit T env p .discard elem ⊢@{IProp GF}
      live_typed_slice_pts_uninit T env p .discard elem ∗
      live_typed_slice_pts_uninit T env p .discard elem := by
  iintro #H; isplitr <;> iexact H

instance live_typed_slice_pts_fractional (env : GlobalEnv (BasicMem T)) (p : MrPlace)
    (vals : List MrValue) (elem : Ty) :
    Fractional (PROP := IProp GF) (fun q => live_typed_slice_pts T env p (.own q) vals elem) where
  fractional q1 q2 := live_typed_slice_pts_split_iff env p q1 q2 vals elem

instance live_typed_slice_pts_as_fractional {ioΦ ioq} (env : GlobalEnv (BasicMem T))
    (p : MrPlace) (q : Qp) (vals : List MrValue) (elem : Ty) :
    AsFractional (PROP := IProp GF) (live_typed_slice_pts T env p (.own q) vals elem) ioΦ
      (fun r => live_typed_slice_pts T env p (.own r) vals elem) ioq q where
  as_fractional := .rfl
  as_fractional_fractional := live_typed_slice_pts_fractional env p vals elem

theorem live_typed_slice_pts_dup_dfrac (env : GlobalEnv (BasicMem T)) (p : MrPlace)
    (vals : List MrValue) (elem : Ty) :
    live_typed_slice_pts T env p .discard vals elem ⊢@{IProp GF}
      live_typed_slice_pts T env p .discard vals elem ∗
      live_typed_slice_pts T env p .discard vals elem := by
  iintro #H; isplitr <;> iexact H

/-- Extract persistent `slice_meta` and element layout from `live_typed_slice_pts` without consuming it. -/
theorem live_typed_slice_pts_meta (env : GlobalEnv (BasicMem T)) (p : MrPlace) (dq : DFrac)
    (vals : List MrValue) (elem : Ty) :
    live_typed_slice_pts T env p dq vals elem ⊢@{IProp GF}
      (∃ aid off elemSz elemAl,
        ⌜elem.layout? T = some (.Sized elemSz elemAl) ∧
          p.ptr.metadata = some (.ElementCount (Int.ofNat vals.length))⌝ ∗
        slice_meta T p elem (Int.ofNat vals.length) aid off) ∗
      live_typed_slice_pts T env p dq vals elem := by
  unfold live_typed_slice_pts
  iintro ⟨%bs, %sz, %al, ⟨%hm, %hl, %hdec⟩, Hraw, Hv⟩
  icases (show live_typed_slice_pts_raw T env p dq bs elem ⊢@{IProp GF}
        ∃ aid off cnt sz' al',
          ⌜elem.layout? T = some (.Sized sz' al') ∧ bs.length = cnt.toNat * sz'.raw⌝ ∗
          slice_meta T p elem cnt aid off ∗
          live_slice_pts (T := T) aid off dq bs from by
      unfold live_typed_slice_pts_raw; exact .rfl) $$ Hraw with
    ⟨%aid, %off, %cnt, %sz', %al', %hp_raw, #Hm, Hsl⟩
  ihave %hcnt_eq := (show slice_meta T p elem cnt aid off ⊢@{IProp GF}
      ⌜p.ptr.metadata = some (.ElementCount cnt)⌝ from by
    unfold slice_meta; iintro ⟨%k, %ba, %asz, %aal, %s, %a, %hp, _⟩; ipureintro; exact hp.2.1) $$ Hm
  rw [hm] at hcnt_eq; injection hcnt_eq with h1; injection h1 with h2; subst h2
  isplitr
  · iexists aid, off, sz, al
    isplitr; · ipureintro; exact ⟨hl, hm⟩
    iexact Hm
  · iexists bs, sz, al
    isplitr; · ipureintro; exact ⟨hm, hl, hdec⟩
    isplitl [Hsl]
    · unfold live_typed_slice_pts_raw
      iexists aid, off, (Int.ofNat vals.length), sz', al'
      isplitr; · ipureintro; exact hp_raw
      isplitr; · iexact Hm
      iexact Hsl
    · iexact Hv

/-- Extract `array_elems_valid` from `live_typed_slice_pts` without consuming it. -/
theorem live_typed_slice_pts_array_elems_valid (env : GlobalEnv (BasicMem T)) (p : MrPlace)
    (dq : DFrac) (vals : List MrValue) (elem : Ty) :
    live_typed_slice_pts T env p dq vals elem ⊢@{IProp GF}
      array_elems_valid T env elem vals ∗
      live_typed_slice_pts T env p dq vals elem := by
  unfold live_typed_slice_pts
  iintro ⟨%bs, %sz, %al, %hp, Hraw, Hv⟩
  ihave ⟨Hv1, Hv2⟩ := array_elems_valid_dup T env elem vals $$ Hv
  isplitl [Hv1]; · iexact Hv1
  iexists bs, sz, al
  isplitr; · ipureintro; exact hp
  iframe Hraw Hv2

/-- Single-element read accessor for `live_typed_slice_pts` (alias of
    `live_typed_slice_pts_index_acc_read`). -/
theorem live_typed_slice_pts_elem_acc (env : GlobalEnv (BasicMem T)) (p : MrPlace) (dq : DFrac)
    (vals : List MrValue) (elem : Ty) (elemSz : Size) (elemAl : Align) (k : Nat) (v_k : MrValue)
    (hwf : elem.Wf T env.prog) (helay : elem.layout? T = some (.Sized elemSz elemAl))
    (hk : vals[k]? = some v_k) :
    live_typed_slice_pts T env p dq vals elem ⊢@{IProp GF}
      live_place_pts T env (placeOffset p ⟨k * elemSz.raw⟩) dq v_k elem ∗
      (live_place_pts T env (placeOffset p ⟨k * elemSz.raw⟩) dq v_k elem -∗
        live_typed_slice_pts T env p dq vals elem) :=
  live_typed_slice_pts_index_acc_read env p dq vals elem elemSz elemAl k v_k hwf helay hk

/-- Single-element write accessor for `live_typed_slice_pts` at `.own 1` (alias of
    `live_typed_slice_pts_index_acc_write`). -/
theorem live_typed_slice_pts_elem_acc_write (env : GlobalEnv (BasicMem T)) (p : MrPlace)
    (vals : List MrValue) (elem : Ty) (elemSz : Size) (elemAl : Align) (k : Nat) (v_k : MrValue)
    (hwf : elem.Wf T env.prog) (helay : elem.layout? T = some (.Sized elemSz elemAl))
    (hk : vals[k]? = some v_k) :
    live_typed_slice_pts T env p (.own 1) vals elem ⊢@{IProp GF}
      live_place_pts T env (placeOffset p ⟨k * elemSz.raw⟩) (.own 1) v_k elem ∗
      (∀ v_k' : MrValue,
        live_place_pts T env (placeOffset p ⟨k * elemSz.raw⟩) (.own 1) v_k' elem -∗
        live_typed_slice_pts T env p (.own 1) (vals.set k v_k') elem) :=
  live_typed_slice_pts_index_acc_write env p vals elem elemSz elemAl k v_k hwf helay hk

/-- Single-element split-and-update wand for `live_typed_slice_pts` at `.own 1`, isolating prefix
    slice, element `k` `live_place_pts`, and suffix slice, with a wand recombining an updated
    element `v_k'` back into `vals.set k v_k'`. -/
theorem live_typed_slice_pts_split_at_write (env : GlobalEnv (BasicMem T)) (p : MrPlace)
    (vals : List MrValue) (elem : Ty) (elemSz : Size) (elemAl : Align) (k : Nat) (v_k : MrValue)
    (hwf : elem.Wf T env.prog) (helay : elem.layout? T = some (.Sized elemSz elemAl))
    (hk : vals[k]? = some v_k) :
    live_typed_slice_pts T env p (.own 1) vals elem ⊢@{IProp GF}
      live_typed_slice_pts T env (sliceOffset p Size.ZERO (Int.ofNat k)) (.own 1) (vals.take k) elem ∗
      live_place_pts T env (placeOffset p ⟨k * elemSz.raw⟩) (.own 1) v_k elem ∗
      live_typed_slice_pts T env
        (sliceOffset p ⟨(k + 1) * elemSz.raw⟩ (Int.ofNat (vals.length - (k + 1))))
        (.own 1) (vals.drop (k + 1)) elem ∗
      (∀ v_k' : MrValue,
        live_typed_slice_pts T env (sliceOffset p Size.ZERO (Int.ofNat k)) (.own 1) (vals.take k) elem -∗
        live_place_pts T env (placeOffset p ⟨k * elemSz.raw⟩) (.own 1) v_k' elem -∗
        live_typed_slice_pts T env
          (sliceOffset p ⟨(k + 1) * elemSz.raw⟩ (Int.ofNat (vals.length - (k + 1))))
          (.own 1) (vals.drop (k + 1)) elem -∗
        live_typed_slice_pts T env p (.own 1) (vals.set k v_k') elem) := by
  obtain ⟨hk_lt, _⟩ := List.getElem?_eq_some_iff.mp hk
  have hsplit := live_typed_slice_pts_split_at (GF := GF) env p (.own 1) vals elem elemSz elemAl k v_k hwf helay hk
  iintro Hs
  icases hsplit.mp $$ Hs with ⟨%aid, %off, #Hm, Hpre, Hk, Hsuf⟩
  isplitl [Hpre]; · iexact Hpre
  isplitl [Hk]; · iexact Hk
  isplitl [Hsuf]; · iexact Hsuf
  iintro %v_k' Hpre' Hk' Hsuf'
  have hset_get : (vals.set k v_k')[k]? = some v_k' := by
    rw [List.getElem?_set_self hk_lt]
  have hset_take : (vals.set k v_k').take k = vals.take k := by
    apply List.ext_getElem
    · simp [List.length_take]
    · intro i hi1 hi2
      simp only [List.getElem_take, List.getElem_set]
      have hne : k ≠ i := by simp only [List.length_take, List.length_set] at hi1; omega
      simp [hne]
  have hset_drop : (vals.set k v_k').drop (k + 1) = vals.drop (k + 1) := by
    apply List.ext_getElem
    · simp [List.length_drop]
    · intro i hi1 hi2
      simp only [List.getElem_drop, List.getElem_set]
      have hne : k ≠ k + 1 + i := by omega
      simp [hne]
  have hsplit' := live_typed_slice_pts_split_at (GF := GF) env p (.own 1) (vals.set k v_k')
    elem elemSz elemAl k v_k' hwf helay hset_get
  iapply hsplit'.mpr
  iexists aid, off
  isplitr; · rw [List.length_set]; iexact Hm
  isplitl [Hpre']; · rw [hset_take]; iexact Hpre'
  isplitl [Hk']; · iexact Hk'
  rw [List.length_set, hset_drop]; iexact Hsuf'

/-- Single-element uninitialized accessor for `live_typed_slice_pts_uninit`. -/
theorem live_typed_slice_pts_uninit_elem_acc (env : GlobalEnv (BasicMem T)) (p : MrPlace)
    (dq : DFrac) (elem : Ty) (count : Int) (elemSz : Size) (elemAl : Align) (k : Nat)
    (hwf : elem.Wf T env.prog) (helay : elem.layout? T = some (.Sized elemSz elemAl))
    (hmeta : p.ptr.metadata = some (.ElementCount count))
    (hk : k < count.toNat) :
    live_typed_slice_pts_uninit T env p dq elem ⊢@{IProp GF}
      live_place_pts_uninit T env (placeOffset p ⟨k * elemSz.raw⟩) dq elem ∗
      (live_place_pts_uninit T env (placeOffset p ⟨k * elemSz.raw⟩) dq elem -∗
        live_typed_slice_pts_uninit T env p dq elem) := by
  have hmem : (List.range count.toNat)[k]? = some k := by rw [List.getElem?_range hk]
  have hsplit := live_typed_slice_pts_uninit_split (GF := GF) env p dq elem count elemSz elemAl hwf helay hmeta
  iintro Hun
  icases hsplit.mp $$ Hun with ⟨%aid, %off, #Hm, Helems⟩
  icases (BigSepL.bigSepL_lookup_acc (PROP := IProp GF) hmem).mp $$ Helems with ⟨Hk, Hclose⟩
  isplitl [Hk]; · iexact Hk
  iintro Hk'
  ihave Helems' := Hclose $$ %k Hk'
  have hset_eq : (List.range count.toNat).set k k = List.range count.toNat := by
    have hlt : k < (List.range count.toNat).length := by simp [hk]
    have hget : (List.range count.toNat)[k]'(by simp [hk]) = k := List.getElem_range (by simpa using hk)
    simpa [hget] using List.set_getElem_self hlt
  iapply hsplit.mpr
  iexists aid, off; isplitr; · iexact Hm
  iapply (show ([∗list] i ∈ (List.range count.toNat).set k k,
        live_place_pts_uninit T env (placeOffset p ⟨i * elemSz.raw⟩) dq elem) ⊢@{IProp GF}
      ([∗list] i ∈ List.range count.toNat,
        live_place_pts_uninit T env (placeOffset p ⟨i * elemSz.raw⟩) dq elem) from by rw [hset_eq])
  iexact Helems'

/-- Split/recombine non-empty non-ZST `live_typed_slice_pts` into raw `slice_pts` and proportional
    `alloc_alive`. -/
theorem live_typed_slice_pts_to_raw_and_alive (env : GlobalEnv (BasicMem T)) (p : MrPlace)
    (dq : DFrac) (vals : List MrValue) (elem : Ty) (elemSz : Size) (elemAl : Align)
    (helay : elem.layout? T = some (.Sized elemSz elemAl))
    (hpos : vals.length * elemSz.bytesNat > 0) :
    live_typed_slice_pts T env p dq vals elem ⊣⊢@{IProp GF}
      ∃ id kind base_addr alloc_sz alloc_al,
        ⌜p.ptr.thin_pointer.provenance = some (id, ()) ∧ alloc_sz.bytesNat > 0⌝ ∗
        alloc_info (T := T) id kind base_addr alloc_sz alloc_al ∗
        slice_pts T env p dq vals elem ∗
        alloc_alive (T := T) id kind alloc_sz
          (scaleDFrac dq (qpMulNat (vals.length * elemSz.bytesNat) hpos
            (qp_nat_inv_default alloc_sz.bytesNat))) := by
  isplit
  · unfold live_typed_slice_pts live_typed_slice_pts_raw
    iintro ⟨%bs, %sz', %al', ⟨%hm, %hl', %hdec⟩,
      ⟨%aid, %off, %cnt, %sz'', %al'', ⟨%hl'', %hlen_bs⟩, #Hm, Hsl⟩, Hfv⟩
    ihave %hcnt_eq := (show slice_meta T p elem cnt aid off ⊢@{IProp GF}
        ⌜p.ptr.metadata = some (.ElementCount cnt)⌝ from by
      unfold slice_meta; iintro ⟨%k, %ba, %asz, %aal, %s, %a, %hp, _⟩; ipureintro; exact hp.2.1) $$ Hm
    rw [hm] at hcnt_eq; injection hcnt_eq with h1; injection h1 with h2; subst h2
    rw [helay] at hl' hl''; cases hl'; cases hl''
    have hlen_eq : bs.length = vals.length * elemSz.bytesNat := by
      simpa [Int.toNat_natCast, Size.bytesNat] using hlen_bs
    have hbs_pos : bs.length > 0 := hlen_eq ▸ hpos
    icases (live_slice_pts_to_raw_and_alive aid off dq bs hbs_pos).mp $$ Hsl with
      ⟨%kind, %ba, %asz, %aal, %hasz, #Hi, Hsl_raw, Hal⟩
    ihave %hprov := (show slice_meta T p elem (Int.ofNat vals.length) aid off ⊢@{IProp GF}
        ⌜p.ptr.thin_pointer.provenance = some (aid, ())⌝ from by
      unfold slice_meta; iintro ⟨%k, %ba', %asz', %aal', %s, %a, %hp, _⟩
      ipureintro; exact hp.2.2.2.1) $$ Hm
    have hq_eq : qpMulNat bs.length hbs_pos (qp_nat_inv_default asz.bytesNat) =
        qpMulNat (vals.length * elemSz.bytesNat) hpos (qp_nat_inv_default asz.bytesNat) := by
      ext; simp [qpMulNat_val, hlen_eq]
    iexists aid, kind, ba, asz, aal
    isplitr; · ipureintro; exact ⟨hprov, hasz⟩
    isplitr; · iexact Hi
    isplitl [Hsl_raw Hfv]
    · unfold slice_pts slice_pts_raw
      iexists bs, elemSz, elemAl
      isplitr; · ipureintro; exact ⟨hm, helay, hdec⟩
      isplitl [Hsl_raw]
      · iexists aid, off, (Int.ofNat vals.length), elemSz, elemAl
        isplitr; · ipureintro; exact ⟨helay, hlen_bs⟩
        isplitr; · iexact Hm
        iexact Hsl_raw
      · iexact Hfv
    · rw [← hq_eq]; iexact Hal
  · iintro ⟨%id, %kind, %ba, %asz, %aal, ⟨%hprov, %hasz⟩, #Hi, Hpts, Hal⟩
    unfold slice_pts slice_pts_raw
    icases Hpts with ⟨%bs, %sz', %al', ⟨%hm, %hl', %hdec⟩,
      ⟨%aid, %off, %cnt, %sz'', %al'', ⟨%hl'', %hlen_bs⟩, #Hm, Hsl_raw⟩, Hfv⟩
    ihave %hcnt_eq := (show slice_meta T p elem cnt aid off ⊢@{IProp GF}
        ⌜p.ptr.metadata = some (.ElementCount cnt) ∧
          p.ptr.thin_pointer.provenance = some (aid, ())⌝ from by
      unfold slice_meta; iintro ⟨%k, %ba', %asz', %aal', %s, %a, %hp, _⟩
      ipureintro; exact ⟨hp.2.1, hp.2.2.2.1⟩) $$ Hm
    have hid : id = aid := by rw [hprov] at hcnt_eq; cases hcnt_eq.2; rfl
    subst hid
    have hcnt : cnt = Int.ofNat vals.length := by
      have h0 := hcnt_eq.1; rw [hm] at h0; injection h0 with h1; injection h1 with h2; exact h2.symm
    subst hcnt
    rw [helay] at hl' hl''; cases hl'; cases hl''
    have hlen_eq : bs.length = vals.length * elemSz.bytesNat := by
      simpa [Int.toNat_natCast, Size.bytesNat] using hlen_bs
    have hbs_pos : bs.length > 0 := hlen_eq ▸ hpos
    have hq_eq : qpMulNat (vals.length * elemSz.bytesNat) hpos (qp_nat_inv_default asz.bytesNat) =
        qpMulNat bs.length hbs_pos (qp_nat_inv_default asz.bytesNat) := by
      ext; simp [qpMulNat_val, hlen_eq]
    unfold live_typed_slice_pts live_typed_slice_pts_raw
    iexists bs, elemSz, elemAl
    isplitr; · ipureintro; exact ⟨hm, helay, hdec⟩
    isplitl [Hsl_raw Hal]
    · iexists id, off, (Int.ofNat vals.length), elemSz, elemAl
      isplitr; · ipureintro; exact ⟨helay, hlen_bs⟩
      isplitr; · iexact Hm
      iapply (live_slice_pts_to_raw_and_alive id off dq bs hbs_pos).mpr
      iexists kind, ba, asz, aal
      isplitr; · ipureintro; exact hasz
      isplitr; · iexact Hi
      isplitl [Hsl_raw]; · iexact Hsl_raw
      rw [← hq_eq]; iexact Hal
    · iexact Hfv

/-- Frame-preserving accessor splitting non-empty non-ZST `live_typed_slice_pts` into `slice_pts`
    and proportional `alloc_alive`, returning a closing wand back to `live_typed_slice_pts`. -/
theorem live_typed_slice_pts_with_alive_acc (env : GlobalEnv (BasicMem T)) (p : MrPlace)
    (dq : DFrac) (vals : List MrValue) (elem : Ty) (elemSz : Size) (elemAl : Align)
    (helay : elem.layout? T = some (.Sized elemSz elemAl))
    (hpos : vals.length * elemSz.bytesNat > 0) :
    live_typed_slice_pts T env p dq vals elem ⊢@{IProp GF}
      ∃ id kind base_addr alloc_sz alloc_al,
        ⌜p.ptr.thin_pointer.provenance = some (id, ()) ∧ alloc_sz.bytesNat > 0⌝ ∗
        alloc_info (T := T) id kind base_addr alloc_sz alloc_al ∗
        slice_pts T env p dq vals elem ∗
        alloc_alive (T := T) id kind alloc_sz
          (scaleDFrac dq (qpMulNat (vals.length * elemSz.bytesNat) hpos
            (qp_nat_inv_default alloc_sz.bytesNat))) ∗
        (slice_pts T env p dq vals elem -∗
          alloc_alive (T := T) id kind alloc_sz
            (scaleDFrac dq (qpMulNat (vals.length * elemSz.bytesNat) hpos
              (qp_nat_inv_default alloc_sz.bytesNat))) -∗
          live_typed_slice_pts T env p dq vals elem) := by
  iintro Hs
  icases (live_typed_slice_pts_to_raw_and_alive env p dq vals elem elemSz elemAl helay hpos).mp $$ Hs with
    ⟨%id, %kind, %ba, %asz, %aal, %hpa, #Hi, Hpts, Hal⟩
  iexists id, kind, ba, asz, aal
  isplitr; · ipureintro; exact hpa
  isplitr; · iexact Hi
  isplitl [Hpts]; · iexact Hpts
  isplitl [Hal]; · iexact Hal
  iintro Hpts' Hal'
  iapply (live_typed_slice_pts_to_raw_and_alive env p dq vals elem elemSz elemAl helay hpos).mpr
  iexists id, kind, ba, asz, aal
  isplitr; · ipureintro; exact hpa
  iframe Hi Hpts' Hal'

/-- For zero-byte raw slice ownership (`bs.length = 0`), `live_typed_slice_pts_raw` equals
    `slice_pts_raw`. -/
theorem live_typed_slice_pts_raw_zst (env : GlobalEnv (BasicMem T)) (p : MrPlace)
    (dq : DFrac) (bs : SpecList ByteVal) (elem : Ty) (hz : bs.length = 0) :
    live_typed_slice_pts_raw T env p dq bs elem ⊣⊢@{IProp GF}
      slice_pts_raw T env p dq bs elem := by
  have hbs : bs = [] := List.eq_nil_of_length_eq_zero hz
  subst hbs
  unfold live_typed_slice_pts_raw slice_pts_raw
  isplit <;> iintro ⟨%aid, %off, %cnt, %sz, %al, %hp, #Hm, Hsl⟩
  · iexists aid, off, cnt, sz, al
    isplitr; · ipureintro; exact hp
    isplitr; · iexact Hm
    unfold alloc_slice_pts; itrivial
  · iexists aid, off, cnt, sz, al
    isplitr; · ipureintro; exact hp
    isplitr; · iexact Hm
    iapply (live_slice_pts_nil aid off dq).mpr; itrivial

/-- For ZST elements or empty slices (`vals.length * elemSz.bytesNat = 0`),
    `live_typed_slice_pts` equals `slice_pts`. -/
theorem live_typed_slice_pts_zst (env : GlobalEnv (BasicMem T)) (p : MrPlace)
    (dq : DFrac) (vals : List MrValue) (elem : Ty) (elemSz : Size) (elemAl : Align)
    (helay : elem.layout? T = some (.Sized elemSz elemAl))
    (hz : vals.length * elemSz.bytesNat = 0) :
    live_typed_slice_pts T env p dq vals elem ⊣⊢@{IProp GF}
      slice_pts T env p dq vals elem := by
  unfold live_typed_slice_pts slice_pts
  isplit <;> iintro ⟨%bs, %sz', %al', ⟨%hm, %hl', %hdec⟩, Hraw, Hfv⟩
  · iunfold live_typed_slice_pts_raw at Hraw
    icases Hraw with ⟨%aid, %off, %cnt, %sz'', %al'', ⟨%hl'', %hlen_bs⟩, #Hm, Hsl⟩
    ihave %hcnt_eq := (show slice_meta T p elem cnt aid off ⊢@{IProp GF}
        ⌜p.ptr.metadata = some (.ElementCount cnt)⌝ from by
      unfold slice_meta; iintro ⟨%k, %ba, %asz, %aal, %s, %a, %hp, _⟩; ipureintro; exact hp.2.1) $$ Hm
    rw [hm] at hcnt_eq; injection hcnt_eq with h1; injection h1 with h2; subst h2
    rw [helay] at hl''; cases hl''
    have hbs0 : bs.length = 0 := by
      rw [← hz]; simpa [Int.toNat_natCast, Size.bytesNat] using hlen_bs
    iexists bs, sz', al'
    isplitr; · ipureintro; exact ⟨hm, hl', hdec⟩
    isplitl [Hsl]
    · iapply (live_typed_slice_pts_raw_zst env p dq bs elem hbs0).mp
      unfold live_typed_slice_pts_raw
      iexists aid, off, (Int.ofNat vals.length), elemSz, elemAl
      isplitr; · ipureintro; exact ⟨helay, hlen_bs⟩
      isplitr; · iexact Hm
      iexact Hsl
    · iexact Hfv
  · iunfold slice_pts_raw at Hraw
    icases Hraw with ⟨%aid, %off, %cnt, %sz'', %al'', ⟨%hl'', %hlen_bs⟩, #Hm, Hsl⟩
    ihave %hcnt_eq := (show slice_meta T p elem cnt aid off ⊢@{IProp GF}
        ⌜p.ptr.metadata = some (.ElementCount cnt)⌝ from by
      unfold slice_meta; iintro ⟨%k, %ba, %asz, %aal, %s, %a, %hp, _⟩; ipureintro; exact hp.2.1) $$ Hm
    rw [hm] at hcnt_eq; injection hcnt_eq with h1; injection h1 with h2; subst h2
    rw [helay] at hl''; cases hl''
    have hbs0 : bs.length = 0 := by
      rw [← hz]; simpa [Int.toNat_natCast, Size.bytesNat] using hlen_bs
    iexists bs, sz', al'
    isplitr; · ipureintro; exact ⟨hm, hl', hdec⟩
    isplitl [Hsl]
    · iapply (live_typed_slice_pts_raw_zst env p dq bs elem hbs0).mpr
      unfold slice_pts_raw
      iexists aid, off, (Int.ofNat vals.length), elemSz, elemAl
      isplitr; · ipureintro; exact ⟨helay, hlen_bs⟩
      isplitr; · iexact Hm
      iexact Hsl
    · iexact Hfv

end LiveSliceExtras

/-! ## Section 2: `live_trait_object_pts` (`dyn Trait`) -/

section LiveTraitObjectPts

variable {T : Type} [Target T] {GF : BundledGFunctors} [G : BasicMemGS T GF]

/-- Live proportional-`alloc_alive` points-to assertion for an unsized `dyn Trait` place `p`
    backed by concrete type `concreteTy` and vtable `vtName`, carrying value `v` at `concreteTy`. -/
def live_trait_object_pts (T : Type) [Target T] {GF : BundledGFunctors} [G : BasicMemGS T GF]
    (env : GlobalEnv (BasicMem T)) (p : MrPlace) (dq : DFrac)
    (vtName : VTableName) (concreteTy : Ty) (v : MrValue) : IProp GF :=
  iprop(∃ vtPtr vtable sz al,
    ⌜p.ptr.metadata = some (.VTablePointer vtPtr) ∧
      env.vtable_ptrs.get vtName = some vtPtr ∧
      env.prog.vtables.get vtName = some vtable ∧
      (env.vtableFromPtr vtPtr).run = .ret (.ok vtable) ∧
      concreteTy.layout? T = some (.Sized sz al) ∧
      vtable.size = sz ∧
      vtable.align = al⌝ ∗
    live_place_pts T env { ptr := p.ptr.thin_pointer.widen none, aligned := p.aligned } dq v concreteTy)

instance live_trait_object_pts_timeless (env : GlobalEnv (BasicMem T)) (p : MrPlace) (dq : DFrac)
    (vtName : VTableName) (concreteTy : Ty) (v : MrValue) :
    Timeless (PROP := IProp GF) (live_trait_object_pts T env p dq vtName concreteTy v) := by
  unfold live_trait_object_pts; infer_instance

instance live_trait_object_pts_persistent (env : GlobalEnv (BasicMem T)) (p : MrPlace)
    (vtName : VTableName) (concreteTy : Ty) (v : MrValue) :
    Persistent (PROP := IProp GF) (live_trait_object_pts T env p .discard vtName concreteTy v) := by
  unfold live_trait_object_pts; infer_instance

theorem live_trait_object_pts_split (env : GlobalEnv (BasicMem T)) (p : MrPlace) (q1 q2 : Qp)
    (vtName : VTableName) (concreteTy : Ty) (v : MrValue) :
    live_trait_object_pts T env p (.own (q1 + q2)) vtName concreteTy v ⊣⊢@{IProp GF}
      live_trait_object_pts T env p (.own q1) vtName concreteTy v ∗
      live_trait_object_pts T env p (.own q2) vtName concreteTy v := by
  unfold live_trait_object_pts
  isplit
  · iintro ⟨%vtPtr, %vt, %sz, %al, %hp, Hpts⟩
    ihave ⟨H1, H2⟩ := (live_place_pts_split_iff env
      { ptr := p.ptr.thin_pointer.widen none, aligned := p.aligned } q1 q2 v concreteTy).mp $$ Hpts
    isplitl [H1]
    · iexists vtPtr, vt, sz, al; isplitr [H1]; · ipureintro; exact hp
      iexact H1
    · iexists vtPtr, vt, sz, al; isplitr [H2]; · ipureintro; exact hp
      iexact H2
  · iintro ⟨⟨%vtPtr1, %vt1, %sz1, %al1, %hp1, H1⟩, ⟨%vtPtr2, %vt2, %sz2, %al2, %hp2, H2⟩⟩
    iexists vtPtr1, vt1, sz1, al1
    isplitr [H1 H2]; · ipureintro; exact hp1
    iapply (live_place_pts_split_iff env
      { ptr := p.ptr.thin_pointer.widen none, aligned := p.aligned } q1 q2 v concreteTy).mpr
    iframe H1 H2

instance live_trait_object_pts_fractional (env : GlobalEnv (BasicMem T)) (p : MrPlace)
    (vtName : VTableName) (concreteTy : Ty) (v : MrValue) :
    Fractional (PROP := IProp GF)
      (fun q => live_trait_object_pts T env p (.own q) vtName concreteTy v) where
  fractional q1 q2 := live_trait_object_pts_split env p q1 q2 vtName concreteTy v

instance live_trait_object_pts_as_fractional {ioΦ ioq} (env : GlobalEnv (BasicMem T))
    (p : MrPlace) (q : Qp) (vtName : VTableName) (concreteTy : Ty) (v : MrValue) :
    AsFractional (PROP := IProp GF) (live_trait_object_pts T env p (.own q) vtName concreteTy v) ioΦ
      (fun r => live_trait_object_pts T env p (.own r) vtName concreteTy v) ioq q where
  as_fractional := .rfl
  as_fractional_fractional := live_trait_object_pts_fractional env p vtName concreteTy v

theorem live_trait_object_pts_combine (env : GlobalEnv (BasicMem T)) (p : MrPlace)
    (dq1 dq2 : DFrac) (vtName : VTableName) (concreteTy : Ty) (v1 v2 : MrValue) :
    ⊢@{IProp GF}
      live_trait_object_pts T env p dq1 vtName concreteTy v1 -∗
      live_trait_object_pts T env p dq2 vtName concreteTy v2 -∗
      live_trait_object_pts T env p (dq1 • dq2) vtName concreteTy v1 ∗ ⌜v1 = v2⌝ := by
  unfold live_trait_object_pts
  iintro ⟨%vtPtr1, %vt1, %sz1, %al1, %hp1, H1⟩ ⟨%vtPtr2, %vt2, %sz2, %al2, %hp2, H2⟩
  ihave ⟨Hc, %heq⟩ := live_place_pts_combine env
    { ptr := p.ptr.thin_pointer.widen none, aligned := p.aligned } dq1 dq2 v1 v2 concreteTy $$ H1 H2
  isplitl [Hc]
  · iexists vtPtr1, vt1, sz1, al1
    isplitr [Hc]; · ipureintro; exact hp1
    iexact Hc
  · ipureintro; exact heq

theorem live_trait_object_pts_agree (env : GlobalEnv (BasicMem T)) (p : MrPlace)
    (dq1 dq2 : DFrac) (vtName : VTableName) (concreteTy : Ty) (v1 v2 : MrValue) :
    ⊢@{IProp GF}
      live_trait_object_pts T env p dq1 vtName concreteTy v1 -∗
      live_trait_object_pts T env p dq2 vtName concreteTy v2 -∗
      ⌜v1 = v2⌝ := by
  unfold live_trait_object_pts
  iintro ⟨%_, %_, %_, %_, _, H1⟩ ⟨%_, %_, %_, %_, _, H2⟩
  iapply live_place_pts_agree $$ H1 H2

theorem live_trait_object_pts_persist (env : GlobalEnv (BasicMem T)) (p : MrPlace) (dq : DFrac)
    (vtName : VTableName) (concreteTy : Ty) (v : MrValue) :
    ⊢@{IProp GF}
      live_trait_object_pts T env p dq vtName concreteTy v ==∗
      live_trait_object_pts T env p .discard vtName concreteTy v := by
  unfold live_trait_object_pts
  iintro ⟨%vtPtr, %vt, %sz, %al, %hp, Hpts⟩
  imod live_place_pts_persist env
    { ptr := p.ptr.thin_pointer.widen none, aligned := p.aligned } dq v concreteTy $$ Hpts with Hpts'
  imodintro
  iexists vtPtr, vt, sz, al
  isplitr [Hpts']; · ipureintro; exact hp
  iexact Hpts'

theorem live_trait_object_pts_dup_dfrac (env : GlobalEnv (BasicMem T)) (p : MrPlace)
    (vtName : VTableName) (concreteTy : Ty) (v : MrValue) :
    live_trait_object_pts T env p .discard vtName concreteTy v ⊢@{IProp GF}
      live_trait_object_pts T env p .discard vtName concreteTy v ∗
      live_trait_object_pts T env p .discard vtName concreteTy v := by
  iintro #H; isplitr <;> iexact H

/-- Forget proportional `alloc_alive` from `live_trait_object_pts`, leaving raw `trait_object_pts`. -/
theorem live_trait_object_pts_to_raw (env : GlobalEnv (BasicMem T)) (p : MrPlace) (dq : DFrac)
    (vtName : VTableName) (concreteTy : Ty) (v : MrValue) :
    live_trait_object_pts T env p dq vtName concreteTy v ⊢@{IProp GF}
      trait_object_pts T env p dq vtName concreteTy v := by
  unfold live_trait_object_pts trait_object_pts
  iintro ⟨%vtPtr, %vt, %sz, %al, %hp, Hpts⟩
  iexists vtPtr, vt, sz, al
  isplitr; · ipureintro; exact hp
  iapply live_place_pts_to_place_pts; iexact Hpts

/-- Alias for `live_trait_object_pts_to_raw`. -/
theorem live_trait_object_pts_to_trait_object_pts (env : GlobalEnv (BasicMem T)) (p : MrPlace)
    (dq : DFrac) (vtName : VTableName) (concreteTy : Ty) (v : MrValue) :
    live_trait_object_pts T env p dq vtName concreteTy v ⊢@{IProp GF}
      trait_object_pts T env p dq vtName concreteTy v :=
  live_trait_object_pts_to_raw env p dq vtName concreteTy v

/-- Unpack `live_trait_object_pts` into vtable metadata witnesses and concrete sized `live_place_pts`. -/
theorem live_trait_object_pts_to_live_place_pts (env : GlobalEnv (BasicMem T)) (p : MrPlace)
    (dq : DFrac) (vtName : VTableName) (concreteTy : Ty) (v : MrValue) :
    live_trait_object_pts T env p dq vtName concreteTy v ⊢@{IProp GF}
      (∃ vtPtr vtable sz al,
        ⌜p.ptr.metadata = some (.VTablePointer vtPtr) ∧
          env.vtable_ptrs.get vtName = some vtPtr ∧
          env.prog.vtables.get vtName = some vtable ∧
          (env.vtableFromPtr vtPtr).run = .ret (.ok vtable) ∧
          concreteTy.layout? T = some (.Sized sz al) ∧
          vtable.size = sz ∧
          vtable.align = al⌝) ∗
      live_place_pts T env { ptr := p.ptr.thin_pointer.widen none, aligned := p.aligned } dq v concreteTy := by
  unfold live_trait_object_pts
  iintro ⟨%vtPtr, %vt, %sz, %al, %hp, Hpts⟩
  isplitr [Hpts]
  · iexists vtPtr, vt, sz, al; ipureintro; exact hp
  · iexact Hpts

/-- Coerce a concrete sized `live_place_pts` (with valid vtable metadata on `p`) into
    `live_trait_object_pts`. -/
theorem live_trait_object_pts_of_live_place_pts (env : GlobalEnv (BasicMem T)) (p : MrPlace)
    (dq : DFrac) (vtName : VTableName) (concreteTy : Ty) (v : MrValue)
    (vtPtr : ThinPointer (BasicProvenance Unit)) (vtable : VTable) (sz : Size) (al : Align)
    (hmeta : p.ptr.metadata = some (.VTablePointer vtPtr))
    (hvt_ptr : env.vtable_ptrs.get vtName = some vtPtr)
    (hvt : env.prog.vtables.get vtName = some vtable)
    (hfrom : (env.vtableFromPtr vtPtr).run = .ret (.ok vtable))
    (hlay : concreteTy.layout? T = some (.Sized sz al))
    (hsz : vtable.size = sz)
    (hal : vtable.align = al) :
    live_place_pts T env { ptr := p.ptr.thin_pointer.widen none, aligned := p.aligned } dq v concreteTy ⊢@{IProp GF}
      live_trait_object_pts T env p dq vtName concreteTy v := by
  unfold live_trait_object_pts
  iintro Hpts
  iexists vtPtr, vtable, sz, al
  isplitr [Hpts]
  · ipureintro; exact ⟨hmeta, hvt_ptr, hvt, hfrom, hlay, hsz, hal⟩
  · iexact Hpts

/-- Unsize coercion from a thin sized `live_place_pts` (`p.ptr.metadata = none`) to a wide
    `live_trait_object_pts` with metadata `some (.VTablePointer vtPtr)`. -/
theorem live_place_pts_to_trait_object_pts_widen (env : GlobalEnv (BasicMem T)) (p : MrPlace)
    (dq : DFrac) (vtName : VTableName) (concreteTy : Ty) (v : MrValue)
    (vtPtr : ThinPointer (BasicProvenance Unit)) (vtable : VTable) (sz : Size) (al : Align)
    (hmeta : p.ptr.metadata = none)
    (hvt_ptr : env.vtable_ptrs.get vtName = some vtPtr)
    (hvt : env.prog.vtables.get vtName = some vtable)
    (hfrom : (env.vtableFromPtr vtPtr).run = .ret (.ok vtable))
    (hlay : concreteTy.layout? T = some (.Sized sz al))
    (hsz : vtable.size = sz)
    (hal : vtable.align = al) :
    live_place_pts T env p dq v concreteTy ⊢@{IProp GF}
      live_trait_object_pts T env
        { p with ptr := p.ptr.thin_pointer.widen (some (.VTablePointer vtPtr)) }
        dq vtName concreteTy v := by
  let p_wide : MrPlace := { p with ptr := p.ptr.thin_pointer.widen (some (.VTablePointer vtPtr)) }
  have hp_eq : ({ ptr := p_wide.ptr.thin_pointer.widen none, aligned := p_wide.aligned } : MrPlace) = p := by
    rcases p with ⟨⟨tp, m⟩, aligned⟩
    dsimp only at hmeta
    subst hmeta
    rfl
  iintro Hpts
  iapply (live_trait_object_pts_of_live_place_pts env p_wide dq vtName concreteTy v
    vtPtr vtable sz al rfl hvt_ptr hvt hfrom hlay hsz hal)
  rw [hp_eq]; iexact Hpts

/-- Non-destructively extract vtable/metadata validity witnesses from `live_trait_object_pts`. -/
theorem live_trait_object_pts_extract_vtable (env : GlobalEnv (BasicMem T)) (p : MrPlace)
    (dq : DFrac) (vtName : VTableName) (concreteTy : Ty) (v : MrValue) :
    live_trait_object_pts T env p dq vtName concreteTy v ⊢@{IProp GF}
      (∃ vtPtr vtable sz al,
        ⌜p.ptr.metadata = some (.VTablePointer vtPtr) ∧
          env.vtable_ptrs.get vtName = some vtPtr ∧
          env.prog.vtables.get vtName = some vtable ∧
          (env.vtableFromPtr vtPtr).run = .ret (.ok vtable) ∧
          concreteTy.layout? T = some (.Sized sz al) ∧
          vtable.size = sz ∧
          vtable.align = al⌝) ∗
      live_trait_object_pts T env p dq vtName concreteTy v := by
  unfold live_trait_object_pts
  iintro ⟨%vtPtr, %vt, %sz, %al, %hp, Hpts⟩
  isplitr [Hpts]
  · iexists vtPtr, vt, sz, al; ipureintro; exact hp
  · iexists vtPtr, vt, sz, al; isplitr; · ipureintro; exact hp
    iexact Hpts

/-- Extract `val_valid` for the vtable metadata pointer from `live_trait_object_pts`, given
    `VTablePtrDomValid` (or address bounds and trait-name match) for `vtName`. -/
theorem live_trait_object_pts_vtable_valid (env : GlobalEnv (BasicMem T)) (p : MrPlace)
    (dq : DFrac) (traitName : TraitName) (vtName : VTableName) (concreteTy : Ty) (v : MrValue)
    (htrait : ∀ vt, env.prog.vtables.get vtName = some vt → vt.trait_name = traitName)
    (hinb : ∀ vtPtr, env.vtable_ptrs.get vtName = some vtPtr →
      SpecInt.inBounds vtPtr.addr .Unsigned (Target.ptrSize T) = true) :
    live_trait_object_pts T env p dq vtName concreteTy v ⊢@{IProp GF}
      (∃ vtPtr, ⌜p.ptr.metadata = some (.VTablePointer vtPtr)⌝ ∗
        val_valid T env (.Ptr (vtPtr.widen none)) (.Ptr (.VTablePtr traitName))) ∗
      live_trait_object_pts T env p dq vtName concreteTy v := by
  iintro Hto
  icases live_trait_object_pts_extract_vtable env p dq vtName concreteTy v $$ Hto with
    ⟨⟨%vtPtr, %vt, %sz, %al, ⟨%hmeta, %hvt_ptr, %hvt, %hfrom, _⟩⟩, Hto'⟩
  isplitr [Hto']
  · iexists vtPtr
    isplitr; · ipureintro; exact hmeta
    iapply (val_valid_vtablePtr env vtPtr traitName vt (hinb vtPtr hvt_ptr) hfrom (htrait vt hvt))
    itrivial
  · iexact Hto'

/-- Non-destructively extract concrete `val_valid T env v concreteTy` from `live_trait_object_pts`. -/
theorem live_trait_object_pts_val_valid (env : GlobalEnv (BasicMem T)) (p : MrPlace) (dq : DFrac)
    (vtName : VTableName) (concreteTy : Ty) (v : MrValue) :
    live_trait_object_pts T env p dq vtName concreteTy v ⊢@{IProp GF}
      val_valid T env v concreteTy ∗
      live_trait_object_pts T env p dq vtName concreteTy v := by
  unfold live_trait_object_pts
  iintro ⟨%vtPtr, %vt, %sz, %al, %hp, Hpts⟩
  icases live_place_pts_decode env _ dq v concreteTy $$ Hpts with ⟨%bs, %hdec, Hraw, Hv⟩
  ihave ⟨Hv1, Hv2⟩ := val_valid_dup T env v concreteTy $$ Hv
  isplitl [Hv1]; · iexact Hv1
  iexists vtPtr, vt, sz, al
  isplitr; · ipureintro; exact hp
  iapply live_place_pts_of_decode env _ dq v bs concreteTy hdec $$ Hraw Hv2

/-- Frame-preserving accessor opening `live_trait_object_pts` to concrete `live_place_pts`,
    allowing mutation to any `v'` of type `concreteTy`. -/
theorem live_trait_object_pts_to_place_pts_acc (env : GlobalEnv (BasicMem T)) (p : MrPlace)
    (dq : DFrac) (vtName : VTableName) (concreteTy : Ty) (v : MrValue) :
    live_trait_object_pts T env p dq vtName concreteTy v ⊢@{IProp GF}
      live_place_pts T env { ptr := p.ptr.thin_pointer.widen none, aligned := p.aligned } dq v concreteTy ∗
      (∀ v' : MrValue,
        live_place_pts T env { ptr := p.ptr.thin_pointer.widen none, aligned := p.aligned } dq v' concreteTy -∗
        live_trait_object_pts T env p dq vtName concreteTy v') := by
  unfold live_trait_object_pts
  iintro ⟨%vtPtr, %vt, %sz, %al, %hp, Hpts⟩
  isplitl [Hpts]; · iexact Hpts
  iintro %v' Hpts'
  iexists vtPtr, vt, sz, al
  isplitr; · ipureintro; exact hp
  iexact Hpts'

/-- For ZST concrete types (`sz.bytesNat = 0`), `live_trait_object_pts` equals `trait_object_pts`. -/
theorem live_trait_object_pts_zst (env : GlobalEnv (BasicMem T)) (p : MrPlace) (dq : DFrac)
    (vtName : VTableName) (concreteTy : Ty) (v : MrValue) (sz : Size) (al : Align)
    (hlay : concreteTy.layout? T = some (.Sized sz al)) (hz : sz.bytesNat = 0) :
    live_trait_object_pts T env p dq vtName concreteTy v ⊣⊢@{IProp GF}
      trait_object_pts T env p dq vtName concreteTy v := by
  unfold live_trait_object_pts trait_object_pts
  have hiff := live_place_pts_zst (GF := GF) env
    { ptr := p.ptr.thin_pointer.widen none, aligned := p.aligned } dq v concreteTy sz al hlay hz
  isplit <;> iintro ⟨%vtPtr, %vt, %sz', %al', %hp, Hpts⟩
  · iexists vtPtr, vt, sz', al'; isplitr; · ipureintro; exact hp
    iapply hiff.mp; iexact Hpts
  · iexists vtPtr, vt, sz', al'; isplitr; · ipureintro; exact hp
    iapply hiff.mpr; iexact Hpts

/-- Split/recombine non-ZST `live_trait_object_pts` into `trait_object_pts` and proportional
    `alloc_alive`. -/
theorem live_trait_object_pts_to_raw_and_alive (env : GlobalEnv (BasicMem T)) (p : MrPlace)
    (dq : DFrac) (vtName : VTableName) (concreteTy : Ty) (v : MrValue)
    (sz : Size) (al : Align)
    (hlay : concreteTy.layout? T = some (.Sized sz al)) (hpos : sz.bytesNat > 0) :
    live_trait_object_pts T env p dq vtName concreteTy v ⊣⊢@{IProp GF}
      ∃ id kind base_addr alloc_sz alloc_al,
        ⌜p.ptr.thin_pointer.provenance = some (id, ()) ∧ alloc_sz.bytesNat > 0⌝ ∗
        alloc_info (T := T) id kind base_addr alloc_sz alloc_al ∗
        trait_object_pts T env p dq vtName concreteTy v ∗
        alloc_alive (T := T) id kind alloc_sz
          (scaleDFrac dq (qpMulNat sz.bytesNat hpos (qp_nat_inv_default alloc_sz.bytesNat))) := by
  have hiff := live_place_pts_to_raw_and_alive (GF := GF) env
    { ptr := p.ptr.thin_pointer.widen none, aligned := p.aligned } dq v concreteTy sz al hlay hpos
  unfold live_trait_object_pts trait_object_pts
  isplit
  · iintro ⟨%vtPtr, %vt, %sz', %al', %hp, Hpts⟩
    icases hiff.mp $$ Hpts with ⟨%id, %kind, %ba, %asz, %aal, %hpa, #Hi, Hraw, Hal⟩
    iexists id, kind, ba, asz, aal
    isplitr; · ipureintro; exact hpa
    isplitr; · iexact Hi
    isplitl [Hraw]
    · iexists vtPtr, vt, sz', al'; isplitr; · ipureintro; exact hp
      iexact Hraw
    · iexact Hal
  · iintro ⟨%id, %kind, %ba, %asz, %aal, %hpa, #Hi, ⟨%vtPtr, %vt, %sz', %al', %hp, Hraw⟩, Hal⟩
    iexists vtPtr, vt, sz', al'
    isplitr; · ipureintro; exact hp
    iapply hiff.mpr
    iexists id, kind, ba, asz, aal
    isplitr; · ipureintro; exact hpa
    iframe Hi Hraw Hal

/-- Frame-preserving accessor splitting non-ZST `live_trait_object_pts` into `trait_object_pts`
    and proportional `alloc_alive`, returning a closing wand back to `live_trait_object_pts`. -/
theorem live_trait_object_pts_with_alive_acc (env : GlobalEnv (BasicMem T)) (p : MrPlace)
    (dq : DFrac) (vtName : VTableName) (concreteTy : Ty) (v : MrValue)
    (sz : Size) (al : Align)
    (hlay : concreteTy.layout? T = some (.Sized sz al)) (hpos : sz.bytesNat > 0) :
    live_trait_object_pts T env p dq vtName concreteTy v ⊢@{IProp GF}
      ∃ id kind base_addr alloc_sz alloc_al,
        ⌜p.ptr.thin_pointer.provenance = some (id, ()) ∧ alloc_sz.bytesNat > 0⌝ ∗
        alloc_info (T := T) id kind base_addr alloc_sz alloc_al ∗
        trait_object_pts T env p dq vtName concreteTy v ∗
        alloc_alive (T := T) id kind alloc_sz
          (scaleDFrac dq (qpMulNat sz.bytesNat hpos (qp_nat_inv_default alloc_sz.bytesNat))) ∗
        (trait_object_pts T env p dq vtName concreteTy v -∗
          alloc_alive (T := T) id kind alloc_sz
            (scaleDFrac dq (qpMulNat sz.bytesNat hpos (qp_nat_inv_default alloc_sz.bytesNat))) -∗
          live_trait_object_pts T env p dq vtName concreteTy v) := by
  iintro Hto
  icases (live_trait_object_pts_to_raw_and_alive env p dq vtName concreteTy v sz al hlay hpos).mp $$ Hto with
    ⟨%id, %kind, %ba, %asz, %aal, %hpa, #Hi, Hraw, Hal⟩
  iexists id, kind, ba, asz, aal
  isplitr; · ipureintro; exact hpa
  isplitr; · iexact Hi
  isplitl [Hraw]; · iexact Hraw
  isplitl [Hal]; · iexact Hal
  iintro Hraw' Hal'
  iapply (live_trait_object_pts_to_raw_and_alive env p dq vtName concreteTy v sz al hlay hpos).mpr
  iexists id, kind, ba, asz, aal
  isplitr; · ipureintro; exact hpa
  iframe Hi Hraw' Hal'

end LiveTraitObjectPts

/-! ## Section 3: `live_dst_place_pts_raw`, `live_dst_tuple_pts_raw`, and `live_dst_tuple_pts` -/

section LiveDstTuplePts

variable {T : Type} [Target T] {GF : BundledGFunctors} [G : BasicMemGS T GF]

private theorem dst_place_meta_unpack_info (env : GlobalEnv (BasicMem T)) (p : MrPlace)
    (ty : Ty) (id : AllocId) (off : Offset) :
    dst_place_meta T env p ty id off ⊢@{IProp GF}
      (∃ kind ba asz aal, ⌜p.ptr.thin_pointer.provenance = some (id, ())⌝ ∗
        alloc_info (T := T) id kind ba asz aal) ∗
      dst_place_meta T env p ty id off := by
  unfold dst_place_meta
  iintro ⟨%kind, %ba, %asz, %aal, %lay, %sz, %al, %hp, #Hi⟩
  isplitr
  · iexists kind, ba, asz, aal
    isplitr; · ipureintro; exact hp.2.1
    iexact Hi
  · iexists kind, ba, asz, aal, lay, sz, al
    isplitr; · ipureintro; exact hp
    iexact Hi

/-- Live raw byte points-to for any potentially-unsized type `ty`. -/
def live_dst_place_pts_raw (T : Type) [Target T] {GF : BundledGFunctors} [G : BasicMemGS T GF]
    (env : GlobalEnv (BasicMem T)) (p : MrPlace) (dq : DFrac)
    (bs : SpecList ByteVal) (ty : Ty) : IProp GF :=
  iprop(∃ id off lay size align,
    ⌜ty.layout? T = some lay ∧
      env.computeSize lay p.ptr.metadata = .ret size ∧
      env.computeAlign lay p.ptr.metadata = .ret align ∧
      bs.length = size.bytesNat⌝ ∗
    dst_place_meta T env p ty id off ∗
    live_slice_pts (T := T) id off dq bs)

instance live_dst_place_pts_raw_timeless (env : GlobalEnv (BasicMem T)) (p : MrPlace) (dq : DFrac)
    (bs : SpecList ByteVal) (ty : Ty) :
    Timeless (PROP := IProp GF) (live_dst_place_pts_raw T env p dq bs ty) := by
  unfold live_dst_place_pts_raw; infer_instance

instance live_dst_place_pts_raw_persistent (env : GlobalEnv (BasicMem T)) (p : MrPlace)
    (bs : SpecList ByteVal) (ty : Ty) :
    Persistent (PROP := IProp GF) (live_dst_place_pts_raw T env p .discard bs ty) := by
  unfold live_dst_place_pts_raw; infer_instance

theorem live_dst_place_pts_raw_split_dfrac (env : GlobalEnv (BasicMem T)) (p : MrPlace)
    (dq1 dq2 : DFrac) (bs : SpecList ByteVal) (ty : Ty) :
    live_dst_place_pts_raw T env p (dq1 • dq2) bs ty ⊣⊢@{IProp GF}
      live_dst_place_pts_raw T env p dq1 bs ty ∗
      live_dst_place_pts_raw T env p dq2 bs ty := by
  unfold live_dst_place_pts_raw
  isplit
  · iintro ⟨%id, %off, %lay, %sz, %al, %hp, #Hm, Hsl⟩
    ihave ⟨H1, H2⟩ := (live_slice_pts_split_dfrac id off dq1 dq2 bs).mp $$ Hsl
    isplitl [H1]
    · iexists id, off, lay, sz, al; isplitr; · ipureintro; exact hp
      isplitr; · iexact Hm
      iexact H1
    · iexists id, off, lay, sz, al; isplitr; · ipureintro; exact hp
      isplitr; · iexact Hm
      iexact H2
  · iintro ⟨⟨%id1, %off1, %lay1, %sz1, %al1, %hp1, #Hm1, H1⟩,
      ⟨%id2, %off2, %lay2, %sz2, %al2, %hp2, #Hm2, H2⟩⟩
    ihave %heq := dst_place_meta_agree T env p ty id1 id2 off1 off2 $$ Hm1 Hm2
    obtain ⟨rfl, rfl⟩ := heq
    iexists id1, off1, lay1, sz1, al1
    isplitr; · ipureintro; exact hp1
    isplitr; · iexact Hm1
    iapply (live_slice_pts_split_dfrac id1 off1 dq1 dq2 bs).mpr
    iframe H1 H2

theorem live_dst_place_pts_raw_split (env : GlobalEnv (BasicMem T)) (p : MrPlace) (q1 q2 : Qp)
    (bs : SpecList ByteVal) (ty : Ty) :
    live_dst_place_pts_raw T env p (.own (q1 + q2)) bs ty ⊣⊢@{IProp GF}
      live_dst_place_pts_raw T env p (.own q1) bs ty ∗
      live_dst_place_pts_raw T env p (.own q2) bs ty :=
  live_dst_place_pts_raw_split_dfrac env p (.own q1) (.own q2) bs ty

instance live_dst_place_pts_raw_fractional (env : GlobalEnv (BasicMem T)) (p : MrPlace)
    (bs : SpecList ByteVal) (ty : Ty) :
    Fractional (PROP := IProp GF) (fun q => live_dst_place_pts_raw T env p (.own q) bs ty) where
  fractional q1 q2 := live_dst_place_pts_raw_split env p q1 q2 bs ty

instance live_dst_place_pts_raw_as_fractional {ioΦ ioq} (env : GlobalEnv (BasicMem T))
    (p : MrPlace) (q : Qp) (bs : SpecList ByteVal) (ty : Ty) :
    AsFractional (PROP := IProp GF) (live_dst_place_pts_raw T env p (.own q) bs ty) ioΦ
      (fun r => live_dst_place_pts_raw T env p (.own r) bs ty) ioq q where
  as_fractional := .rfl
  as_fractional_fractional := live_dst_place_pts_raw_fractional env p bs ty

theorem live_dst_place_pts_raw_combine (env : GlobalEnv (BasicMem T)) (p : MrPlace)
    (dq1 dq2 : DFrac) (bs1 bs2 : SpecList ByteVal) (ty : Ty) :
    ⊢@{IProp GF} live_dst_place_pts_raw T env p dq1 bs1 ty -∗
      live_dst_place_pts_raw T env p dq2 bs2 ty -∗
      live_dst_place_pts_raw T env p (dq1 • dq2) bs1 ty ∗ ⌜bs1 = bs2⌝ := by
  unfold live_dst_place_pts_raw
  iintro ⟨%id1, %off1, %lay1, %sz1, %al1, %hp1, #Hm1, H1⟩
    ⟨%id2, %off2, %lay2, %sz2, %al2, %hp2, #Hm2, H2⟩
  ihave %heq := dst_place_meta_agree T env p ty id1 id2 off1 off2 $$ Hm1 Hm2
  obtain ⟨rfl, rfl⟩ := heq
  have hlay : lay1 = lay2 := by
    have h1 := hp1.1; have h2 := hp2.1; rw [h1] at h2; exact Option.some.inj h2
  subst hlay
  have hsz : sz1 = sz2 := by
    have h1 := hp1.2.1; have h2 := hp2.2.1; rw [h1] at h2; cases h2; rfl
  subst hsz
  have hlen : bs1.length = bs2.length := hp1.2.2.2.trans hp2.2.2.2.symm
  ihave ⟨Hsl, %hbs⟩ := live_slice_pts_combine id1 off1 dq1 dq2 bs1 bs2 hlen $$ H1 H2
  isplitl [Hsl]
  · iexists id1, off1, lay1, sz1, al1
    isplitr; · ipureintro; exact hp1
    isplitr; · iexact Hm1
    iexact Hsl
  · ipureintro; exact hbs

theorem live_dst_place_pts_raw_agree (env : GlobalEnv (BasicMem T)) (p : MrPlace)
    (dq1 dq2 : DFrac) (bs1 bs2 : SpecList ByteVal) (ty : Ty) :
    ⊢@{IProp GF} live_dst_place_pts_raw T env p dq1 bs1 ty -∗
      live_dst_place_pts_raw T env p dq2 bs2 ty -∗ ⌜bs1 = bs2⌝ := by
  iintro H1 H2
  ihave ⟨_, %hbs⟩ := live_dst_place_pts_raw_combine env p dq1 dq2 bs1 bs2 ty $$ H1 H2
  ipureintro; exact hbs

theorem live_dst_place_pts_raw_persist (env : GlobalEnv (BasicMem T)) (p : MrPlace) (dq : DFrac)
    (bs : SpecList ByteVal) (ty : Ty) :
    ⊢@{IProp GF} live_dst_place_pts_raw T env p dq bs ty ==∗
      live_dst_place_pts_raw T env p .discard bs ty := by
  unfold live_dst_place_pts_raw
  iintro ⟨%id, %off, %lay, %sz, %al, %hp, #Hm, Hsl⟩
  imod live_slice_pts_persist id off dq bs $$ Hsl with Hsl'
  imodintro
  iexists id, off, lay, sz, al
  isplitr; · ipureintro; exact hp
  isplitr; · iexact Hm
  iexact Hsl'

theorem live_dst_place_pts_raw_to_raw (env : GlobalEnv (BasicMem T)) (p : MrPlace) (dq : DFrac)
    (bs : SpecList ByteVal) (ty : Ty) :
    live_dst_place_pts_raw T env p dq bs ty ⊢@{IProp GF} dst_place_pts_raw T env p dq bs ty := by
  unfold live_dst_place_pts_raw dst_place_pts_raw
  iintro ⟨%id, %off, %lay, %sz, %al, %hp, #Hm, Hsl⟩
  iexists id, off, lay, sz, al
  isplitr; · ipureintro; exact hp
  isplitr; · iexact Hm
  iapply live_slice_pts_to_raw; iexact Hsl

theorem live_dst_place_pts_raw_iff_live_place_pts_raw (env : GlobalEnv (BasicMem T)) (p : MrPlace)
    (dq : DFrac) (bs : SpecList ByteVal) (ty : Ty) (sz : Size) (al : Align)
    (hmeta : p.ptr.metadata = none) (hlay : ty.layout? T = some (.Sized sz al)) :
    live_dst_place_pts_raw T env p dq bs ty ⊣⊢@{IProp GF} live_place_pts_raw T env p dq bs ty := by
  isplit
  · unfold live_dst_place_pts_raw
    iintro ⟨%id, %off, %lay, %sz', %al', %hp, #Hm, Hsl⟩
    have h1 := hp.1; rw [hlay] at h1
    have hlay_eq : lay = .Sized sz al := (Option.some.inj h1).symm
    subst hlay_eq
    have h2 := hp.2.1; rw [hmeta] at h2
    have hsz_eq : sz' = sz := (Specr.ITree.ret.inj h2).symm
    subst sz'
    icases dst_place_meta_to_sized T env p ty id off sz al hlay $$ Hm with Hm_s
    iunfold place_meta at Hm_s
    icases Hm_s with ⟨%kind, %ba, %asz, %aal, %sz'', %al'', %hp_s, #Hi⟩
    unfold live_place_pts_raw
    iexists id, kind, ba, asz, aal, off, sz'', al''
    isplitr
    · ipureintro
      have hsz'' : sz'' = sz := by
        have h3 := hp_s.2.2.2.1; rw [hlay] at h3; cases h3; rfl
      refine ⟨hp_s.1, hp_s.2.1, hp_s.2.2.1, hp_s.2.2.2.1, hp_s.2.2.2.2.1, hp_s.2.2.2.2.2, ?_⟩
      rw [hsz'']; exact hp.2.2.2
    · iframe Hi Hsl
  · unfold live_place_pts_raw live_dst_place_pts_raw
    iintro ⟨%id, %kind, %ba, %asz, %aal, %off, %sz', %al', %hp, #Hi, Hsl⟩
    have hlay_eq : LayoutStrategy.Sized sz' al' = LayoutStrategy.Sized sz al :=
      Option.some.inj (hp.2.2.2.1.symm.trans hlay)
    have hsz_eq : sz' = sz := (LayoutStrategy.Sized.inj hlay_eq).1
    iexists id, off, (.Sized sz al), sz, al
    isplitr
    · ipureintro
      refine ⟨hlay, by rw [hmeta]; rfl, by rw [hmeta]; rfl, by rw [← hsz_eq]; exact hp.2.2.2.2.2.2⟩
    isplitr
    · iapply (sized_place_meta_to_dst T env p ty id off hmeta)
      unfold place_meta
      iexists kind, ba, asz, aal, sz', al'
      isplitr; · ipureintro; exact ⟨hp.1, hp.2.1, hp.2.2.1, hp.2.2.2.1, hp.2.2.2.2.1, hp.2.2.2.2.2.1⟩
      iexact Hi
    · iexact Hsl

theorem live_dst_place_pts_raw_zst_bytes (env : GlobalEnv (BasicMem T)) (p : MrPlace)
    (dq : DFrac) (bs : SpecList ByteVal) (ty : Ty) :
    bs.length = 0 →
    live_dst_place_pts_raw T env p dq bs ty ⊣⊢@{IProp GF} dst_place_pts_raw T env p dq bs ty := by
  intro hz
  have hbs : bs = [] := List.eq_nil_of_length_eq_zero hz
  subst hbs
  unfold live_dst_place_pts_raw dst_place_pts_raw
  isplit <;> iintro ⟨%id, %off, %lay, %sz, %al, %hp, #Hm, Hsl⟩
  · iexists id, off, lay, sz, al
    isplitr; · ipureintro; exact hp
    isplitr; · iexact Hm
    unfold alloc_slice_pts; itrivial
  · iexists id, off, lay, sz, al
    isplitr; · ipureintro; exact hp
    isplitr; · iexact Hm
    iapply (live_slice_pts_nil id off dq).mpr; itrivial

theorem live_dst_place_pts_raw_iff_raw_and_alive_nat (env : GlobalEnv (BasicMem T))
    (p : MrPlace) (dq : DFrac) (bs : SpecList ByteVal) (ty : Ty)
    (id : AllocId) (kind : AllocationKind) (ba : Address) (asz : Size) (aal : Align)
    (hasz : asz.bytesNat > 0) (sz : Size) (al : Align) (lay : LayoutStrategy)
    (hlay : ty.layout? T = some lay)
    (hcsz : env.computeSize lay p.ptr.metadata = .ret sz)
    (_hcal : env.computeAlign lay p.ptr.metadata = .ret al)
    (hlen : bs.length = sz.bytesNat)
    (hprov : p.ptr.thin_pointer.provenance = some (id, ())) :
    alloc_info (T := T) id kind ba asz aal ∗ live_dst_place_pts_raw T env p dq bs ty ⊣⊢@{IProp GF}
      alloc_info (T := T) id kind ba asz aal ∗
        dst_place_pts_raw T env p dq bs ty ∗
        alloc_alive_nat T id kind asz dq (qp_nat_inv asz.bytesNat hasz) sz.bytesNat := by
  by_cases hz : sz.bytesNat = 0
  · have hbs0 : bs.length = 0 := hlen.trans hz
    have h0 : alloc_alive_nat T id kind asz dq (qp_nat_inv asz.bytesNat hasz) sz.bytesNat ⊣⊢@{IProp GF} emp := by
      rw [hz]; exact alloc_alive_nat_zero (GF := GF) id kind asz dq _
    rw [h0.to_eq]
    have hlz := live_dst_place_pts_raw_zst_bytes (GF := GF) env p dq bs ty hbs0
    isplit
    · iintro ⟨#Hi, Hlive⟩
      isplitr; · iexact Hi
      isplitl [Hlive]; · iapply hlz.mp; iexact Hlive
      · itrivial
    · iintro ⟨#Hi, Hraw, _⟩
      isplitr; · iexact Hi
      iapply hlz.mpr; iexact Hraw
  · have hpos : sz.bytesNat > 0 := Nat.pos_of_ne_zero hz
    have hbs_pos : bs.length > 0 := hlen ▸ hpos
    isplit
    · unfold live_dst_place_pts_raw dst_place_pts_raw
      iintro ⟨#Hi, %id', %off, %lay', %sz', %al', %hp, #Hm, Hsl⟩
      icases dst_place_meta_unpack_info env p ty id' off $$ Hm with ⟨⟨%k', %ba', %asz', %aal', %hprov', #Hi'⟩, _⟩
      have hid : id = id' := by rw [hprov] at hprov'; cases hprov'; rfl
      subst hid
      ihave %heq := alloc_info_agree (T := T) id kind k' ba ba' asz asz' aal aal' $$ Hi Hi'
      obtain ⟨rfl, rfl, rfl, rfl⟩ := heq
      icases (live_slice_pts_iff_raw_and_alive_nat id off dq kind ba asz aal hasz bs).mp $$ [Hsl] with
        ⟨_, Hsl_raw, Hal⟩
      · isplitr; · iexact Hi
        iexact Hsl
      isplitr; · iexact Hi
      isplitl [Hsl_raw]
      · iexists id, off, lay', sz', al'
        isplitr; · ipureintro; exact hp
        isplitr; · iexact Hm
        iexact Hsl_raw
      · rw [← hlen]; iexact Hal
    · unfold live_dst_place_pts_raw dst_place_pts_raw
      iintro ⟨#Hi, ⟨%id', %off, %lay', %sz', %al', %hp, #Hm, Hsl_raw⟩, Hal⟩
      icases dst_place_meta_unpack_info env p ty id' off $$ Hm with ⟨⟨%k', %ba', %asz', %aal', %hprov', #Hi'⟩, _⟩
      have hid : id = id' := by rw [hprov] at hprov'; cases hprov'; rfl
      subst hid
      ihave %heq := alloc_info_agree (T := T) id kind k' ba ba' asz asz' aal aal' $$ Hi Hi'
      obtain ⟨rfl, rfl, rfl, rfl⟩ := heq
      have hsz_eq : sz' = sz := by
        have h1 := hp.1; rw [hlay] at h1; cases h1
        have h2 := hp.2.1; rw [hcsz] at h2; cases h2; rfl
      have hlen' : bs.length = sz.bytesNat := by rw [← hsz_eq]; exact hp.2.2.2
      icases (live_slice_pts_iff_raw_and_alive_nat id off dq kind ba asz aal hasz bs).mpr $$
          [Hsl_raw Hal] with ⟨_, Hsl⟩
      · isplitr; · iexact Hi
        rw [hlen']; iframe Hsl_raw Hal
      isplitr; · iexact Hi
      iexists id, off, lay', sz', al'
      isplitr; · ipureintro; exact hp
      isplitr; · iexact Hm
      iexact Hsl

/-- Convert `live_dst_place_pts_raw` on `.TraitObject traitName` (with concrete decode + validity +
    vtable witnesses) into `live_trait_object_pts`. -/
theorem live_dst_place_pts_raw_to_trait_object_pts (env : GlobalEnv (BasicMem T)) (p : MrPlace)
    (dq : DFrac) (bs : SpecList ByteVal) (traitName : TraitName) (vtName : VTableName)
    (vtPtr : ThinPointer (BasicProvenance Unit)) (vtable : VTable) (concreteTy : Ty)
    (sz : Size) (al : Align) (v : MrValue)
    (hmeta : p.ptr.metadata = some (.VTablePointer vtPtr))
    (hvt_ptr : env.vtable_ptrs.get vtName = some vtPtr)
    (hvt : env.prog.vtables.get vtName = some vtable)
    (hfrom : (env.vtableFromPtr vtPtr).run = .ret (.ok vtable))
    (hlay : concreteTy.layout? T = some (.Sized sz al))
    (hsz : vtable.size = sz) (hal : vtable.align = al)
    (hdec : OptionT.run (concreteTy.decode T bs) = ITree.ret (some v)) :
    ⊢@{IProp GF}
      live_dst_place_pts_raw T env p dq bs (.TraitObject traitName) -∗
      val_valid T env v concreteTy -∗
      live_trait_object_pts T env p dq vtName concreteTy v := by
  unfold live_dst_place_pts_raw
  iintro ⟨%id, %off, %lay, %sz', %al', ⟨%hlay_to, %hcsz, %hcal, %hlen⟩, #Hm, Hsl⟩ Hv
  have hlay_eq : lay = .TraitObject traitName := by cases hlay_to; rfl
  subst hlay_eq
  have hvtl : env.vtableLookup vtPtr = .ret vtable := vtableLookup_of_vtableFromPtr env vtPtr vtable hfrom
  have hsz_eq : sz' = vtable.size := by
    rw [hmeta] at hcsz; unfold GlobalEnv.computeSize LayoutStrategy.computeSizeAndAlign at hcsz
    rw [hvtl] at hcsz; cases hcsz; rfl
  have hal_eq : al' = vtable.align := by
    rw [hmeta] at hcal; unfold GlobalEnv.computeAlign LayoutStrategy.computeSizeAndAlign at hcal
    rw [hvtl] at hcal; cases hcal; rfl
  subst hsz_eq hal_eq
  rw [hsz] at hlen
  let p_thin : MrPlace := { ptr := p.ptr.thin_pointer.widen none, aligned := p.aligned }
  iapply (live_trait_object_pts_of_live_place_pts env p dq vtName concreteTy v
    vtPtr vtable sz al hmeta hvt_ptr hvt hfrom hlay hsz hal)
  iapply (live_place_pts_of_decode env p_thin dq v bs concreteTy hdec) $$ [Hsl] Hv
  iunfold dst_place_meta at Hm
  icases Hm with ⟨%kind, %ba, %asz, %aal, %lay0, %sz0, %al0, %hp0, #Hi⟩
  have h0 := hp0.2.2.2.1; cases h0
  have h0sz := hp0.2.2.2.2.2.1
  rw [hmeta] at h0sz; unfold GlobalEnv.computeSize LayoutStrategy.computeSizeAndAlign at h0sz
  rw [hvtl] at h0sz; cases h0sz
  have h0al := hp0.2.2.2.2.2.2.1
  rw [hmeta] at h0al; unfold GlobalEnv.computeAlign LayoutStrategy.computeSizeAndAlign at h0al
  rw [hvtl] at h0al; cases h0al
  rw [hsz, hal] at hp0
  unfold live_place_pts_raw
  iexists id, kind, ba, asz, aal, off, sz, al
  isplitr
  · ipureintro
    refine ⟨hp0.1, hp0.2.1, hp0.2.2.1, hlay,
      Ty.layout_eq_ret_of_layout? T concreteTy (.Sized sz al) hlay, hp0.2.2.2.2.2.2.2, hlen⟩
  · iframe Hi Hsl

/-- Convert `live_dst_place_pts_raw` on `.Slice elem` (with decoded element values & validity)
    into `live_typed_slice_pts`. -/
theorem live_dst_place_pts_raw_to_typed_slice_pts (env : GlobalEnv (BasicMem T)) (p : MrPlace)
    (dq : DFrac) (bs : SpecList ByteVal) (elem : Ty) (vals : List MrValue)
    (elemSz : Size) (elemAl : Align)
    (hmeta : p.ptr.metadata = some (.ElementCount (Int.ofNat vals.length)))
    (helay : elem.layout? T = some (.Sized elemSz elemAl))
    (hdec : OptionT.run (Ty.decodeArrayElems T bs elem elemSz 0 vals.length) = ITree.ret (some vals)) :
    ⊢@{IProp GF}
      live_dst_place_pts_raw T env p dq bs (.Slice elem) -∗
      array_elems_valid T env elem vals -∗
      live_typed_slice_pts T env p dq vals elem := by
  unfold live_dst_place_pts_raw
  iintro ⟨%id, %off, %lay, %sz', %al', ⟨%hlay_sl, %hcsz, %hcal, %hlen⟩, #Hm, Hsl⟩ Hfv
  have hlay_eq : lay = .Slice elemSz elemAl := by
    unfold Ty.layout? at hlay_sl
    rw [helay] at hlay_sl
    exact (Option.some.inj hlay_sl).symm
  subst hlay_eq
  have hmul : elemSz.mulM (Int.ofNat vals.length) = .ret ⟨elemSz.bytesNat * vals.length⟩ := by
    unfold Size.mulM Size.fromBytes
    have hnn : ¬ (elemSz.bytes * Int.ofNat vals.length < 0) :=
      Int.not_lt.mpr (Int.mul_nonneg (Int.natCast_nonneg _) (Int.natCast_nonneg _))
    simp only [hnn, ↓reduceIte, Option.unwrapM, Pure.pure]
    change ITree.ret ({ raw := (elemSz.bytes * Int.ofNat vals.length).toNat } : Size) = _
    congr 1
  have hsz_eq : sz' = ⟨elemSz.bytesNat * vals.length⟩ := by
    rw [hmeta] at hcsz; unfold GlobalEnv.computeSize LayoutStrategy.computeSizeAndAlign at hcsz
    dsimp only at hcsz; rw [hmul] at hcsz
    exact (Specr.ITree.ret.inj hcsz).symm
  subst hsz_eq
  have hlen' : bs.length = (Int.ofNat vals.length).toNat * elemSz.raw := by
    rw [hlen]; simp only [Size.bytesNat, Nat.mul_comm]; rfl
  unfold live_typed_slice_pts live_typed_slice_pts_raw
  iexists bs, elemSz, elemAl
  isplitr; · ipureintro; exact ⟨hmeta, helay, hdec⟩
  isplitl [Hsl]
  · iexists id, off, (Int.ofNat vals.length), elemSz, elemAl
    isplitr; · ipureintro; exact ⟨helay, hlen'⟩
    isplitr
    · iunfold dst_place_meta at Hm
      icases Hm with ⟨%kind, %ba, %asz, %aal, %lay0, %sz0, %al0, %hp0, #Hi⟩
      have h0 := hp0.2.2.2.1; unfold Ty.layout? at h0; rw [helay] at h0
      have h0_eq : lay0 = .Slice elemSz elemAl := (Option.some.inj h0).symm
      subst lay0
      have h0al := hp0.2.2.2.2.2.2.1
      rw [hmeta] at h0al; unfold GlobalEnv.computeAlign LayoutStrategy.computeSizeAndAlign at h0al
      dsimp only at h0al; rw [hmul] at h0al
      have hal_eq : al0 = elemAl := (Specr.ITree.ret.inj h0al).symm
      subst al0
      unfold slice_meta
      iexists kind, ba, asz, aal, elemSz, elemAl
      isplitr
      · ipureintro
        refine ⟨hp0.1, hmeta, Int.natCast_nonneg _, hp0.2.1, hp0.2.2.1, helay,
          Ty.layout_eq_ret_of_layout? T elem (.Sized elemSz elemAl) helay, hp0.2.2.2.2.2.2.2⟩
      · iexact Hi
    · iexact Hsl
  · iexact Hfv

/-- Live raw points-to predicate for an unsized tuple place `.Tuple sized_fields head (some unsizedTy)`. -/
def live_dst_tuple_pts_raw (T : Type) [Target T] {GF : BundledGFunctors} [G : BasicMemGS T GF]
    (env : GlobalEnv (BasicMem T)) (p : MrPlace) (dq : DFrac) (bs : SpecList ByteVal)
    (sized_fields : List (Offset × Ty)) (head : TupleHeadLayout) (unsizedTy : Ty) : IProp GF :=
  live_dst_place_pts_raw T env p dq bs (.Tuple sized_fields head (some unsizedTy))

instance live_dst_tuple_pts_raw_timeless (env : GlobalEnv (BasicMem T)) (p : MrPlace) (dq : DFrac)
    (bs : SpecList ByteVal) (sized_fields : List (Offset × Ty)) (head : TupleHeadLayout)
    (unsizedTy : Ty) :
    Timeless (PROP := IProp GF) (live_dst_tuple_pts_raw T env p dq bs sized_fields head unsizedTy) := by
  unfold live_dst_tuple_pts_raw; infer_instance

instance live_dst_tuple_pts_raw_persistent (env : GlobalEnv (BasicMem T)) (p : MrPlace)
    (bs : SpecList ByteVal) (sized_fields : List (Offset × Ty)) (head : TupleHeadLayout)
    (unsizedTy : Ty) :
    Persistent (PROP := IProp GF)
      (live_dst_tuple_pts_raw T env p .discard bs sized_fields head unsizedTy) := by
  unfold live_dst_tuple_pts_raw; infer_instance

theorem live_dst_tuple_pts_raw_split_qp (env : GlobalEnv (BasicMem T)) (p : MrPlace) (q1 q2 : Qp)
    (bs : SpecList ByteVal) (sized_fields : List (Offset × Ty)) (head : TupleHeadLayout)
    (unsizedTy : Ty) :
    live_dst_tuple_pts_raw T env p (.own (q1 + q2)) bs sized_fields head unsizedTy ⊣⊢@{IProp GF}
      live_dst_tuple_pts_raw T env p (.own q1) bs sized_fields head unsizedTy ∗
      live_dst_tuple_pts_raw T env p (.own q2) bs sized_fields head unsizedTy :=
  live_dst_place_pts_raw_split env p q1 q2 bs (.Tuple sized_fields head (some unsizedTy))

instance live_dst_tuple_pts_raw_fractional (env : GlobalEnv (BasicMem T)) (p : MrPlace)
    (bs : SpecList ByteVal) (sized_fields : List (Offset × Ty)) (head : TupleHeadLayout)
    (unsizedTy : Ty) :
    Fractional (PROP := IProp GF)
      (fun q => live_dst_tuple_pts_raw T env p (.own q) bs sized_fields head unsizedTy) where
  fractional q1 q2 := live_dst_tuple_pts_raw_split_qp env p q1 q2 bs sized_fields head unsizedTy

instance live_dst_tuple_pts_raw_as_fractional {ioΦ ioq} (env : GlobalEnv (BasicMem T))
    (p : MrPlace) (q : Qp) (bs : SpecList ByteVal) (sized_fields : List (Offset × Ty))
    (head : TupleHeadLayout) (unsizedTy : Ty) :
    AsFractional (PROP := IProp GF)
      (live_dst_tuple_pts_raw T env p (.own q) bs sized_fields head unsizedTy) ioΦ
      (fun r => live_dst_tuple_pts_raw T env p (.own r) bs sized_fields head unsizedTy) ioq q where
  as_fractional := .rfl
  as_fractional_fractional := live_dst_tuple_pts_raw_fractional env p bs sized_fields head unsizedTy

theorem live_dst_tuple_pts_raw_to_raw (env : GlobalEnv (BasicMem T)) (p : MrPlace) (dq : DFrac)
    (bs : SpecList ByteVal) (sized_fields : List (Offset × Ty)) (head : TupleHeadLayout)
    (unsizedTy : Ty) :
    live_dst_tuple_pts_raw T env p dq bs sized_fields head unsizedTy ⊢@{IProp GF}
      dst_tuple_pts_raw T env p dq bs sized_fields head unsizedTy :=
  live_dst_place_pts_raw_to_raw env p dq bs (.Tuple sized_fields head (some unsizedTy))

private theorem dst_tuple_field_intervals_to_live_place_pts_raw
    (env : GlobalEnv (BasicMem T)) (p : MrPlace) (dq : DFrac)
    (id : AllocId) (off : Offset) (baseTy : Ty) (bs : List ByteVal)
    (l1 : List (Offset × Ty))
    (hflay : ∀ f ∈ l1, ∃ sz al, f.2.layout? T = some (.Sized sz al) ∧ f.1.raw + sz.raw ≤ bs.length)
    (hal : ∀ f ∈ l1, ∀ fsz fal, f.2.layout? T = some (.Sized fsz fal) →
      fal.isAligned (p.ptr.thin_pointer.addr + f.1.bytes) = true) :
    ⊢@{IProp GF} dst_place_meta T env p baseTy id off -∗
      ([∗list] iv ∈ tupleFieldIntervals T l1,
        live_slice_pts (T := T) id ⟨off.bytesNat + iv.1.bytesNat⟩ dq
          (subsliceBytes bs iv.1.bytesNat iv.2.bytesNat)) -∗
      ([∗list] f ∈ l1,
        ∃ fsz fal, ⌜f.2.layout? T = some (.Sized fsz fal)⌝ ∗
          live_place_pts_raw T env (placeOffset p f.1) dq
            (subsliceBytes bs f.1.bytesNat fsz.bytesNat) f.2) := by
  induction l1 with
  | nil =>
    iintro _ _
    unfold tupleFieldIntervals
    iapply (BigSepL.bigSepL_nil (PROP := IProp GF)).mpr; itrivial
  | cons f fs ih =>
    rcases f with ⟨foff, fty⟩
    obtain ⟨fsz, fal, hfl, hbd⟩ := hflay (foff, fty) (by simp)
    have hal_f := hal (foff, fty) (by simp) fsz fal hfl
    have hlen_f : (subsliceBytes bs foff.bytesNat fsz.bytesNat).length = fsz.bytesNat :=
      subsliceBytes_length bs foff.bytesNat fsz.bytesNat (by simpa [Size.bytesNat] using hbd)
    have hih := ih (fun g hg => hflay g (List.mem_cons_of_mem _ hg))
      (fun g hg => hal g (List.mem_cons_of_mem _ hg))
    have hmap : tupleFieldIntervals T ((foff, fty) :: fs) =
        (foff, fsz) :: tupleFieldIntervals T fs := by
      simp only [tupleFieldIntervals, List.map_cons, hfl]
    rw [hmap]
    iintro #Hm Hlist
    icases (BigSepL.bigSepL_cons (PROP := IProp GF)).mp $$ Hlist with ⟨H0, Hrest⟩
    iapply (BigSepL.bigSepL_cons (PROP := IProp GF)).mpr
    isplitl [H0]
    · iexists fsz, fal
      isplitr; · ipureintro; exact hfl
      ihave Hm_f := (dst_place_meta_shift_sized T env p baseTy fty id off foff fsz fal hfl
        (by simpa [placeOffset_addr] using hal_f)) $$ Hm
      iunfold place_meta at Hm_f
      icases Hm_f with ⟨%kind, %ba, %asz, %aal, %sz', %al', %hp_f, #Hi⟩
      have hsz' : sz' = fsz := by have h1 := hp_f.2.2.2.1; rw [hfl] at h1; cases h1; rfl
      unfold live_place_pts_raw
      iexists id, kind, ba, asz, aal, ⟨off.bytesNat + foff.bytesNat⟩, sz', al'
      isplitr
      · ipureintro
        refine ⟨hp_f.1, hp_f.2.1, hp_f.2.2.1, hp_f.2.2.2.1, hp_f.2.2.2.2.1, hp_f.2.2.2.2.2, ?_⟩
        rw [hsz']; exact hlen_f
      · iframe Hi H0
    · iapply hih $$ Hm Hrest

private theorem dst_tuple_live_place_pts_raw_to_intervals
    (env : GlobalEnv (BasicMem T)) (p : MrPlace) (dq : DFrac)
    (id : AllocId) (off : Offset) (baseTy : Ty) (bs : List ByteVal)
    (l1 : List (Offset × Ty))
    (hflay : ∀ f ∈ l1, ∃ sz al, f.2.layout? T = some (.Sized sz al) ∧ f.1.raw + sz.raw ≤ bs.length)
    (hal : ∀ f ∈ l1, ∀ fsz fal, f.2.layout? T = some (.Sized fsz fal) →
      fal.isAligned (p.ptr.thin_pointer.addr + f.1.bytes) = true) :
    ⊢@{IProp GF} dst_place_meta T env p baseTy id off -∗
      ([∗list] f ∈ l1,
        ∃ fsz fal, ⌜f.2.layout? T = some (.Sized fsz fal)⌝ ∗
          live_place_pts_raw T env (placeOffset p f.1) dq
            (subsliceBytes bs f.1.bytesNat fsz.bytesNat) f.2) -∗
      ([∗list] iv ∈ tupleFieldIntervals T l1,
        live_slice_pts (T := T) id ⟨off.bytesNat + iv.1.bytesNat⟩ dq
          (subsliceBytes bs iv.1.bytesNat iv.2.bytesNat)) := by
  induction l1 with
  | nil =>
    iintro _ _
    simp only [tupleFieldIntervals, List.map_nil]
    iapply (BigSepL.bigSepL_nil (PROP := IProp GF)).mpr; itrivial
  | cons f fs ih =>
    rcases f with ⟨foff, fty⟩
    obtain ⟨fsz, fal, hfl, _⟩ := hflay (foff, fty) (by simp)
    have hal_f := hal (foff, fty) (by simp) fsz fal hfl
    have hih := ih (fun g hg => hflay g (List.mem_cons_of_mem _ hg))
      (fun g hg => hal g (List.mem_cons_of_mem _ hg))
    have hmap : tupleFieldIntervals T ((foff, fty) :: fs) =
        (foff, fsz) :: tupleFieldIntervals T fs := by
      simp only [tupleFieldIntervals, List.map_cons, hfl]
    rw [hmap]
    iintro #Hm Hlist
    icases (BigSepL.bigSepL_cons (PROP := IProp GF)).mp $$ Hlist with ⟨⟨%fsz', %fal', %hfl', H0⟩, Hrest⟩
    rw [hfl] at hfl'; cases hfl'
    iunfold live_place_pts_raw at H0
    icases H0 with ⟨%id_f, %k_f, %ba_f, %asz_f, %aal_f, %off_f, %sz_f, %al_f, %hp_f, #Hi_f, Hsl_f⟩
    ihave #Hm_shift := (dst_place_meta_shift_sized T env p baseTy fty id off foff fsz fal hfl
      (by simpa [placeOffset_addr] using hal_f)) $$ Hm
    ihave Hm_f : place_meta T (placeOffset p foff) fty id_f off_f $$ [Hi_f]
    · unfold place_meta
      iexists k_f, ba_f, asz_f, aal_f, sz_f, al_f
      isplitr; · ipureintro; exact ⟨hp_f.1, hp_f.2.1, hp_f.2.2.1, hp_f.2.2.2.1, hp_f.2.2.2.2.1, hp_f.2.2.2.2.2.1⟩
      iexact Hi_f
    ihave %heq := place_meta_agree T (placeOffset p foff) fty id_f id off_f ⟨off.bytesNat + foff.bytesNat⟩ $$ Hm_f Hm_shift
    obtain ⟨rfl, rfl⟩ := heq
    iapply (BigSepL.bigSepL_cons (PROP := IProp GF)).mpr
    isplitl [Hsl_f]; · iexact Hsl_f
    iapply hih $$ Hm Hrest

private theorem dst_tuple_field_slices_iff_raw_and_alive_nat
    (id : AllocId) (off : Offset) (dq : DFrac)
    (kind : AllocationKind) (ba : Address) (asz : Size) (aal : Align)
    (hasz : asz.bytesNat > 0) (bs : List ByteVal) :
    ∀ (ivs : List (Offset × Size)),
      (∀ iv ∈ ivs, iv.1.raw + iv.2.raw ≤ bs.length) →
      alloc_info (T := T) id kind ba asz aal ∗
        ([∗list] iv ∈ ivs,
          live_slice_pts (T := T) id ⟨off.bytesNat + iv.1.bytesNat⟩ dq
            (subsliceBytes bs iv.1.bytesNat iv.2.bytesNat)) ⊣⊢@{IProp GF}
      alloc_info (T := T) id kind ba asz aal ∗
        ([∗list] iv ∈ ivs,
          alloc_slice_pts (T := T) id ⟨off.bytesNat + iv.1.bytesNat⟩ dq
            (subsliceBytes bs iv.1.bytesNat iv.2.bytesNat)) ∗
        ([∗list] iv ∈ ivs, alloc_alive_nat T id kind asz dq (qp_nat_inv asz.bytesNat hasz) iv.2.bytesNat)
  | [], _ => by
    isplit <;> iintro ⟨#Hi, _⟩
    · isplitr; · iexact Hi
      isplitr <;> (iapply (BigSepL.bigSepL_nil (PROP := IProp GF)).mpr; itrivial)
    · isplitr; · iexact Hi
      iapply (BigSepL.bigSepL_nil (PROP := IProp GF)).mpr; itrivial
  | iv :: ivs, hivs => by
    have hbd := hivs iv (by simp)
    have hlen : (subsliceBytes bs iv.1.bytesNat iv.2.bytesNat).length = iv.2.bytesNat :=
      subsliceBytes_length bs iv.1.bytesNat iv.2.bytesNat (by simpa [Size.bytesNat] using hbd)
    have ih := dst_tuple_field_slices_iff_raw_and_alive_nat id off dq kind ba asz aal hasz bs ivs
      (fun x hx => hivs x (List.mem_cons_of_mem _ hx))
    isplit
    · iintro ⟨#Hi, Hlist⟩
      icases (BigSepL.bigSepL_cons (PROP := IProp GF)).mp $$ Hlist with ⟨H0, Hrest⟩
      icases (live_slice_pts_iff_raw_and_alive_nat id ⟨off.bytesNat + iv.1.bytesNat⟩ dq
          kind ba asz aal hasz (subsliceBytes bs iv.1.bytesNat iv.2.bytesNat)).mp $$ [H0] with
        ⟨_, H0_raw, Hal0⟩
      · isplitr; · iexact Hi
        iexact H0
      icases ih.mp $$ [Hrest] with ⟨_, Hrest_raw, Hal_rest⟩
      · isplitr; · iexact Hi
        iexact Hrest
      isplitr; · iexact Hi
      isplitl [H0_raw Hrest_raw]
      · iapply (BigSepL.bigSepL_cons (PROP := IProp GF)).mpr; iframe H0_raw Hrest_raw
      · iapply (BigSepL.bigSepL_cons (PROP := IProp GF)).mpr
        rw [hlen]; iframe Hal0 Hal_rest
    · iintro ⟨#Hi, Hlist, Hal⟩
      icases (BigSepL.bigSepL_cons (PROP := IProp GF)).mp $$ Hlist with ⟨H0_raw, Hrest_raw⟩
      icases (BigSepL.bigSepL_cons (PROP := IProp GF)).mp $$ Hal with ⟨Hal0, Hal_rest⟩
      icases (live_slice_pts_iff_raw_and_alive_nat id ⟨off.bytesNat + iv.1.bytesNat⟩ dq
          kind ba asz aal hasz (subsliceBytes bs iv.1.bytesNat iv.2.bytesNat)).mpr $$
          [H0_raw Hal0] with ⟨_, H0⟩
      · isplitr; · iexact Hi
        rw [hlen]; iframe H0_raw Hal0
      icases ih.mpr $$ [Hrest_raw Hal_rest] with ⟨_, Hrest⟩
      · isplitr; · iexact Hi
        iframe Hrest_raw Hal_rest
      isplitr; · iexact Hi
      iapply (BigSepL.bigSepL_cons (PROP := IProp GF)).mpr; iframe H0 Hrest

omit [Target T] in
private theorem dst_tuple_zero_slices_iff
    (id : AllocId) (off : Offset) (dq : DFrac) (bs : List ByteVal) :
    ∀ (ivs : List (Offset × Size)),
      (∀ iv ∈ ivs, iv.2.bytesNat = 0 ∧ iv.1.raw + iv.2.raw ≤ bs.length) →
      ([∗list] iv ∈ ivs,
        live_slice_pts (T := T) id ⟨off.bytesNat + iv.1.bytesNat⟩ dq
          (subsliceBytes bs iv.1.bytesNat iv.2.bytesNat)) ⊣⊢@{IProp GF}
      ([∗list] iv ∈ ivs,
        alloc_slice_pts (T := T) id ⟨off.bytesNat + iv.1.bytesNat⟩ dq
          (subsliceBytes bs iv.1.bytesNat iv.2.bytesNat))
  | [], _ =>
    (BigSepL.bigSepL_nil (PROP := IProp GF)).trans (BigSepL.bigSepL_nil (PROP := IProp GF)).symm
  | iv :: ivs, hivs => by
    obtain ⟨hz0, hbd⟩ := hivs iv (by simp)
    have hlen0 : (subsliceBytes bs iv.1.bytesNat iv.2.bytesNat).length = 0 := by
      have h := subsliceBytes_length bs iv.1.bytesNat iv.2.bytesNat (by simpa [Size.bytesNat] using hbd)
      simpa [Size.bytesNat] using h.trans hz0
    have hnil : subsliceBytes bs iv.1.bytesNat iv.2.bytesNat = [] := List.eq_nil_of_length_eq_zero hlen0
    have ih := dst_tuple_zero_slices_iff id off dq bs ivs (fun x hx => hivs x (List.mem_cons_of_mem _ hx))
    isplit <;> iintro H <;> icases (BigSepL.bigSepL_cons (PROP := IProp GF)).mp $$ H with ⟨H0, Hrest⟩ <;>
      iapply (BigSepL.bigSepL_cons (PROP := IProp GF)).mpr
    · isplitl [H0]
      · rw [hnil]; unfold alloc_slice_pts; itrivial
      · iapply ih.mp; iexact Hrest
    · isplitl [H0]
      · rw [hnil]; iapply (live_slice_pts_nil id ⟨off.bytesNat + iv.1.bytesNat⟩ dq).mpr; itrivial
      · iapply ih.mpr; iexact Hrest

omit [Target T] in
private theorem dst_tuple_live_slices_extract_hasz
    (id : AllocId) (off : Offset) (dq : DFrac)
    (kind : AllocationKind) (ba : Address) (asz : Size) (aal : Align)
    (bs : List ByteVal) :
    ∀ (ivs : List (Offset × Size)),
      (∀ iv ∈ ivs, iv.1.raw + iv.2.raw ≤ bs.length) →
      0 < (ivs.map (fun iv => iv.2.bytesNat)).sum →
      alloc_info (T := T) id kind ba asz aal ∗
        ([∗list] iv ∈ ivs,
          live_slice_pts (T := T) id ⟨off.bytesNat + iv.1.bytesNat⟩ dq
            (subsliceBytes bs iv.1.bytesNat iv.2.bytesNat)) ⊢@{IProp GF}
      ⌜asz.bytesNat > 0⌝ ∗
        ([∗list] iv ∈ ivs,
          live_slice_pts (T := T) id ⟨off.bytesNat + iv.1.bytesNat⟩ dq
            (subsliceBytes bs iv.1.bytesNat iv.2.bytesNat))
  | [], _, hsum => by simp at hsum
  | iv :: ivs, hivs, hsum => by
    have hbd := hivs iv (by simp)
    by_cases hiv0 : iv.2.bytesNat > 0
    · have hlen : (subsliceBytes bs iv.1.bytesNat iv.2.bytesNat).length > 0 := by
        have h := subsliceBytes_length bs iv.1.bytesNat iv.2.bytesNat (by simpa [Size.bytesNat] using hbd)
        rw [h]; exact hiv0
      iintro ⟨#Hi, Hlist⟩
      icases (BigSepL.bigSepL_cons (PROP := IProp GF)).mp $$ Hlist with ⟨H0, Hrest⟩
      icases (live_slice_pts_to_raw_and_alive id ⟨off.bytesNat + iv.1.bytesNat⟩ dq _ hlen).mp $$ H0 with
        ⟨%k', %ba', %asz', %aal', %hasz', #Hi', Hsl, Hal⟩
      ihave %heq := alloc_info_agree (T := T) id kind k' ba ba' asz asz' aal aal' $$ Hi Hi'
      obtain ⟨rfl, rfl, rfl, rfl⟩ := heq
      isplitr; · ipureintro; exact hasz'
      iapply (BigSepL.bigSepL_cons (PROP := IProp GF)).mpr
      isplitl [Hsl Hal]
      · iapply (live_slice_pts_to_raw_and_alive id ⟨off.bytesNat + iv.1.bytesNat⟩ dq _ hlen).mpr
        iexists kind, ba, asz, aal
        isplitr; · ipureintro; exact hasz'
        iframe Hi Hsl Hal
      · iexact Hrest
    · have hiv0' : iv.2.bytesNat = 0 := by omega
      have hsum' : 0 < (ivs.map (fun x => x.2.bytesNat)).sum := by
        simp only [List.map_cons, List.sum_cons, hiv0'] at hsum; omega
      have ih := dst_tuple_live_slices_extract_hasz id off dq kind ba asz aal bs ivs
        (fun x hx => hivs x (List.mem_cons_of_mem _ hx)) hsum'
      iintro ⟨#Hi, Hlist⟩
      icases (BigSepL.bigSepL_cons (PROP := IProp GF)).mp $$ Hlist with ⟨H0, Hrest⟩
      icases ih $$ [Hrest] with ⟨%hasz', Hrest'⟩
      · isplitr; · iexact Hi
        iexact Hrest
      isplitr; · ipureintro; exact hasz'
      iapply (BigSepL.bigSepL_cons (PROP := IProp GF)).mpr; iframe H0 Hrest'

private theorem live_dst_place_pts_raw_extract_hasz
    (env : GlobalEnv (BasicMem T)) (p : MrPlace) (dq : DFrac) (bs : SpecList ByteVal) (ty : Ty)
    (id : AllocId) (kind : AllocationKind) (ba : Address) (asz : Size) (aal : Align)
    (hprov : p.ptr.thin_pointer.provenance = some (id, ()))
    (hpos : bs.length > 0) :
    alloc_info (T := T) id kind ba asz aal ∗ live_dst_place_pts_raw T env p dq bs ty ⊢@{IProp GF}
      ⌜asz.bytesNat > 0⌝ ∗ live_dst_place_pts_raw T env p dq bs ty := by
  unfold live_dst_place_pts_raw
  iintro ⟨#Hi, %id', %off, %lay, %sz, %al, %hp, #Hm, Hsl⟩
  icases dst_place_meta_unpack_info env p ty id' off $$ Hm with ⟨⟨%k', %ba', %asz', %aal', %hprov', #Hi'⟩, _⟩
  have hid : id = id' := by rw [hprov] at hprov'; cases hprov'; rfl
  subst hid
  ihave %heq := alloc_info_agree (T := T) id kind k' ba ba' asz asz' aal aal' $$ Hi Hi'
  obtain ⟨rfl, rfl, rfl, rfl⟩ := heq
  icases (live_slice_pts_to_raw_and_alive id off dq bs hpos).mp $$ Hsl with
    ⟨%k'', %ba'', %asz'', %aal'', %hasz, #Hi'', Hsl_raw, Hal⟩
  ihave %heq2 := alloc_info_agree (T := T) id kind k'' ba ba'' asz asz'' aal aal'' $$ Hi Hi''
  obtain ⟨rfl, rfl, rfl, rfl⟩ := heq2
  isplitr; · ipureintro; exact hasz
  iexists id, off, lay, sz, al
  isplitr; · ipureintro; exact hp
  isplitr; · iexact Hm
  iapply (live_slice_pts_to_raw_and_alive id off dq bs hpos).mpr
  iexists kind, ba, asz, aal
  isplitr; · ipureintro; exact hasz
  iframe Hi Hsl_raw Hal

private theorem dstTupleIntervals_wf_props_live (prog : Program)
    (sized_fields : List (Offset × Ty)) (head : TupleHeadLayout) (unsizedTy : Ty)
    (tailSize : Size) (tailAlign : Align)
    (hwf : (Ty.Tuple sized_fields head (some unsizedTy)).Wf T prog) :
    (∀ iv ∈ dstTupleIntervals T head tailSize tailAlign sized_fields,
      iv.1.raw + iv.2.raw ≤ (head.fullSizeAndAlign tailSize tailAlign).1.raw) ∧
    (dstTupleIntervals T head tailSize tailAlign sized_fields).Pairwise
      (fun a b => a.1.raw + a.2.raw ≤ b.1.raw ∨ b.1.raw + b.2.raw ≤ a.1.raw) := by
  obtain ⟨hf_wf, hpw, _, _⟩ := Ty.wf_tuple_some T prog sized_fields head unsizedTy hwf
  have hle_end : head.«end».raw ≤ (head.tailOffset tailAlign).raw :=
    TupleHeadLayout.head_end_le_tailOffset head tailAlign
  have hle_tot : (head.tailOffset tailAlign).raw + tailSize.raw ≤
      (head.fullSizeAndAlign tailSize tailAlign).1.raw :=
    TupleHeadLayout.tailOffset_le_fullSize head tailSize tailAlign
  refine ⟨?_, ?_⟩
  · intro iv hiv
    unfold dstTupleIntervals at hiv
    simp only [List.mem_append, List.mem_singleton] at hiv
    rcases hiv with hiv_f | rfl
    · simp only [tupleFieldIntervals, List.mem_map] at hiv_f
      rcases hiv_f with ⟨⟨o, fty⟩, hf_mem, rfl⟩
      obtain ⟨_, sz, al, hlay, hbound⟩ := hf_wf (o, fty) hf_mem
      rw [hlay]; dsimp only at hbound ⊢; omega
    · exact hle_tot
  · unfold dstTupleIntervals
    rw [List.pairwise_append]
    refine ⟨?_, List.pairwise_singleton _ _, ?_⟩
    · unfold tupleFieldIntervals
      rw [List.pairwise_map]
      refine hpw.imp ?_
      intro ⟨o1, t1⟩ ⟨o2, t2⟩ ⟨sza, ala, szb, alb, h1, h2, hor⟩
      dsimp only at h1 h2 hor ⊢
      rw [h1, h2]; exact hor
    · intro a ha b hb
      simp only [List.mem_singleton] at hb
      subst hb
      simp only [tupleFieldIntervals, List.mem_map] at ha
      rcases ha with ⟨⟨o, fty⟩, hf_mem, rfl⟩
      obtain ⟨_, sz, al, hlay, hbound⟩ := hf_wf (o, fty) hf_mem
      rw [hlay]; dsimp only at hbound ⊢
      exact Or.inl (by omega)

private theorem live_dst_tuple_tail_csa_of_tuple
    (env : GlobalEnv (BasicMem T)) (head : TupleHeadLayout) (u_lay : LayoutStrategy)
    (metaOpt : Option (PointerMeta (BasicProvenance Unit))) (totSz : Size)
    (hcsz : env.computeSize (.Tuple head u_lay) metaOpt = .ret totSz) :
    ∃ metaVal tailSize tailAlign,
      metaOpt = some metaVal ∧
      u_lay.computeSizeAndAlign (some metaVal) env.vtableLookup = .ret (tailSize, tailAlign) ∧
      totSz = (head.fullSizeAndAlign tailSize tailAlign).1 := by
  cases metaOpt with
  | none =>
    unfold GlobalEnv.computeSize LayoutStrategy.computeSizeAndAlign specPanic at hcsz
    cases hcsz
  | some metaVal =>
    unfold GlobalEnv.computeSize LayoutStrategy.computeSizeAndAlign at hcsz
    dsimp only at hcsz
    cases hc : u_lay.computeSizeAndAlign (some metaVal) env.vtableLookup with
    | ret p =>
      rw [hc] at hcsz
      have h1 : (head.fullSizeAndAlign p.1 p.2).1 = totSz := Specr.ITree.ret.inj hcsz
      exact ⟨metaVal, p.1, p.2, rfl, hc, h1.symm⟩
    | vis q k =>
      rw [hc] at hcsz
      simp only [Bind.bind, Specr.ITree.bind] at hcsz
      cases hcsz

private theorem dst_tuple_computeSize_from_tail_live
    (env : GlobalEnv (BasicMem T)) (head : TupleHeadLayout) (tailLay : LayoutStrategy)
    (metaOpt : Option (PointerMeta (BasicProvenance Unit)))
    (tailSize : Size) (tailAlign : Align)
    (hmeta : ∃ metaVal, metaOpt = some metaVal)
    (hts : env.computeSize tailLay metaOpt = .ret tailSize)
    (hta : env.computeAlign tailLay metaOpt = .ret tailAlign) :
    env.computeSize (.Tuple head tailLay) metaOpt = .ret (head.fullSizeAndAlign tailSize tailAlign).1 ∧
    env.computeAlign (.Tuple head tailLay) metaOpt = .ret (head.fullSizeAndAlign tailSize tailAlign).2 := by
  rcases hmeta with ⟨metaVal, rfl⟩
  unfold GlobalEnv.computeSize at hts
  unfold GlobalEnv.computeAlign at hta
  cases hc : tailLay.computeSizeAndAlign (some metaVal) env.vtableLookup with
  | ret p =>
    rw [hc] at hts hta
    have h1 : p.1 = tailSize := Specr.ITree.ret.inj hts
    have h2 : p.2 = tailAlign := Specr.ITree.ret.inj hta
    rcases p with ⟨s, a⟩; dsimp only at h1 h2; subst h1 h2
    constructor <;>
      (first | unfold GlobalEnv.computeSize | unfold GlobalEnv.computeAlign) <;>
      (unfold LayoutStrategy.computeSizeAndAlign; rw [hc]; rfl)
  | vis q k =>
    rw [hc] at hts
    simp only [Bind.bind, Specr.ITree.bind] at hts
    cases hts

private theorem dst_tuple_field_intervals_to_place_pts_raw
    (env : GlobalEnv (BasicMem T)) (p : MrPlace) (dq : DFrac)
    (id : AllocId) (off : Offset) (baseTy : Ty) (bs : List ByteVal)
    (l1 : List (Offset × Ty))
    (hflay : ∀ f ∈ l1, ∃ sz al, f.2.layout? T = some (.Sized sz al) ∧ f.1.raw + sz.raw ≤ bs.length)
    (hal : ∀ f ∈ l1, ∀ fsz fal, f.2.layout? T = some (.Sized fsz fal) →
      fal.isAligned (p.ptr.thin_pointer.addr + f.1.bytes) = true) :
    ⊢@{IProp GF} dst_place_meta T env p baseTy id off -∗
      ([∗list] iv ∈ tupleFieldIntervals T l1,
        alloc_slice_pts (T := T) id ⟨off.bytesNat + iv.1.bytesNat⟩ dq
          (subsliceBytes bs iv.1.bytesNat iv.2.bytesNat)) -∗
      ([∗list] f ∈ l1,
        ∃ fsz fal, ⌜f.2.layout? T = some (.Sized fsz fal)⌝ ∗
          place_pts_raw T env (placeOffset p f.1) dq
            (subsliceBytes bs f.1.bytesNat fsz.bytesNat) f.2) := by
  induction l1 with
  | nil =>
    iintro _ _; unfold tupleFieldIntervals
    iapply (BigSepL.bigSepL_nil (PROP := IProp GF)).mpr; itrivial
  | cons f fs ih =>
    rcases f with ⟨foff, fty⟩
    obtain ⟨fsz, fal, hfl, hbd⟩ := hflay (foff, fty) (by simp)
    have hal_f := hal (foff, fty) (by simp) fsz fal hfl
    have hlen_f : (subsliceBytes bs foff.bytesNat fsz.bytesNat).length = fsz.bytesNat :=
      subsliceBytes_length bs foff.bytesNat fsz.bytesNat (by simpa [Size.bytesNat] using hbd)
    have hih := ih (fun g hg => hflay g (List.mem_cons_of_mem _ hg))
      (fun g hg => hal g (List.mem_cons_of_mem _ hg))
    have hmap : tupleFieldIntervals T ((foff, fty) :: fs) =
        (foff, fsz) :: tupleFieldIntervals T fs := by
      simp only [tupleFieldIntervals, List.map_cons, hfl]
    rw [hmap]
    iintro #Hm Hlist
    icases (BigSepL.bigSepL_cons (PROP := IProp GF)).mp $$ Hlist with ⟨H0, Hrest⟩
    iapply (BigSepL.bigSepL_cons (PROP := IProp GF)).mpr
    isplitl [H0]
    · iexists fsz, fal
      isplitr; · ipureintro; exact hfl
      iapply (place_pts_raw_iff_meta T env (placeOffset p foff) dq _ fty).mpr
      iexists id, ⟨off.bytesNat + foff.bytesNat⟩, fsz, fal
      isplitr; · ipureintro; exact ⟨hfl, hlen_f⟩
      isplitr
      · iapply (dst_place_meta_shift_sized T env p baseTy fty id off foff fsz fal hfl
          (by simpa [placeOffset_addr] using hal_f))
        iexact Hm
      · iexact H0
    · iapply hih $$ Hm Hrest

private theorem dst_tuple_place_pts_raw_subslice_to_intervals
    (env : GlobalEnv (BasicMem T)) (p : MrPlace) (dq : DFrac)
    (id : AllocId) (off : Offset) (baseTy : Ty) (bs : List ByteVal)
    (l1 : List (Offset × Ty))
    (hflay : ∀ f ∈ l1, ∃ sz al, f.2.layout? T = some (.Sized sz al) ∧ f.1.raw + sz.raw ≤ bs.length)
    (hal : ∀ f ∈ l1, ∀ fsz fal, f.2.layout? T = some (.Sized fsz fal) →
      fal.isAligned (p.ptr.thin_pointer.addr + f.1.bytes) = true) :
    ⊢@{IProp GF} dst_place_meta T env p baseTy id off -∗
      ([∗list] f ∈ l1,
        ∃ fsz fal, ⌜f.2.layout? T = some (.Sized fsz fal)⌝ ∗
          place_pts_raw T env (placeOffset p f.1) dq
            (subsliceBytes bs f.1.bytesNat fsz.bytesNat) f.2) -∗
      ([∗list] iv ∈ tupleFieldIntervals T l1,
        alloc_slice_pts (T := T) id ⟨off.bytesNat + iv.1.bytesNat⟩ dq
          (subsliceBytes bs iv.1.bytesNat iv.2.bytesNat)) := by
  induction l1 with
  | nil =>
    iintro _ _; simp only [tupleFieldIntervals, List.map_nil]
    iapply (BigSepL.bigSepL_nil (PROP := IProp GF)).mpr; itrivial
  | cons f fs ih =>
    rcases f with ⟨foff, fty⟩
    obtain ⟨fsz, fal, hfl, _⟩ := hflay (foff, fty) (by simp)
    have hal_f := hal (foff, fty) (by simp) fsz fal hfl
    have hih := ih (fun g hg => hflay g (List.mem_cons_of_mem _ hg))
      (fun g hg => hal g (List.mem_cons_of_mem _ hg))
    have hmap : tupleFieldIntervals T ((foff, fty) :: fs) =
        (foff, fsz) :: tupleFieldIntervals T fs := by
      simp only [tupleFieldIntervals, List.map_cons, hfl]
    rw [hmap]
    iintro #Hm Hlist
    icases (BigSepL.bigSepL_cons (PROP := IProp GF)).mp $$ Hlist with ⟨⟨%fsz', %fal', %hfl', H0⟩, Hrest⟩
    rw [hfl] at hfl'; cases hfl'
    icases (place_pts_raw_iff_meta T env (placeOffset p foff) dq _ fty).mp $$ H0 with
      ⟨%id_f, %off_f, %fsz'', %fal'', ⟨%hlay_f, _⟩, #Hm_f, Hsl_f⟩
    rw [hfl] at hlay_f; cases hlay_f
    ihave #Hm_shift := (dst_place_meta_shift_sized T env p baseTy fty id off foff fsz fal hfl
      (by simpa [placeOffset_addr] using hal_f)) $$ Hm
    ihave %heq := place_meta_agree T (placeOffset p foff) fty id_f id off_f ⟨off.bytesNat + foff.bytesNat⟩ $$ Hm_f Hm_shift
    obtain ⟨rfl, rfl⟩ := heq
    iapply (BigSepL.bigSepL_cons (PROP := IProp GF)).mpr
    isplitl [Hsl_f]; · iexact Hsl_f
    iapply hih $$ Hm Hrest

/-- Full-split decomposition of `live_dst_tuple_pts_raw` into `dst_place_meta`, sized head field
    `live_place_pts_raw`, padding gap `live_slice_pts`, and unsized tail `live_dst_place_pts_raw`. -/
theorem live_dst_tuple_pts_raw_split (env : GlobalEnv (BasicMem T)) (p : MrPlace) (dq : DFrac)
    (bs : SpecList ByteVal) (sized_fields : List (Offset × Ty)) (head : TupleHeadLayout)
    (unsizedTy : Ty)
    (hwf : (Ty.Tuple sized_fields head (some unsizedTy)).Wf T env.prog)
    (haligned : ∀ f ∈ sized_fields, ∀ fsz fal, f.2.layout? T = some (.Sized fsz fal) →
      fal.isAligned (p.ptr.thin_pointer.addr + f.1.bytes) = true)
    (htail_aligned : ∀ tailLay tailSize tailAlign,
      unsizedTy.layout? T = some tailLay →
      env.computeSize tailLay p.ptr.metadata = .ret tailSize →
      env.computeAlign tailLay p.ptr.metadata = .ret tailAlign →
      tailAlign.isAligned (p.ptr.thin_pointer.addr + (head.tailOffset tailAlign).bytes) = true) :
    live_dst_tuple_pts_raw T env p dq bs sized_fields head unsizedTy ⊣⊢@{IProp GF}
      ∃ id off tailLay tailSize tailAlign,
        ⌜unsizedTy.layout? T = some tailLay ∧
          env.computeSize tailLay p.ptr.metadata = .ret tailSize ∧
          env.computeAlign tailLay p.ptr.metadata = .ret tailAlign ∧
          bs.length = (head.fullSizeAndAlign tailSize tailAlign).1.bytesNat⌝ ∗
        dst_place_meta T env p (.Tuple sized_fields head (some unsizedTy)) id off ∗
        ([∗list] f ∈ sized_fields,
          ∃ fsz fal, ⌜f.2.layout? T = some (.Sized fsz fal)⌝ ∗
            live_place_pts_raw T env (placeOffset p f.1) dq
              (subsliceBytes bs f.1.bytesNat fsz.bytesNat) f.2) ∗
        ([∗list] g ∈ dstTuplePaddingGaps T head tailSize tailAlign sized_fields,
          live_slice_pts (T := T) id ⟨off.bytesNat + g.1.bytesNat⟩ dq
            (subsliceBytes bs g.1.bytesNat g.2.bytesNat)) ∗
        live_dst_place_pts_raw T env (dstTailPlace p (head.tailOffset tailAlign)) dq
          (subsliceBytes bs (head.tailOffset tailAlign).bytesNat tailSize.bytesNat) unsizedTy := by
  let tupTy := Ty.Tuple sized_fields head (some unsizedTy)
  obtain ⟨hf_wf, _, _, ⟨u_lay, hu_lay_opt, hu_unsized⟩⟩ :=
    Ty.wf_tuple_some T env.prog sized_fields head unsizedTy hwf
  have hlay_tup : tupTy.layout? T = some (.Tuple head u_lay) := by
    unfold tupTy Ty.layout?; rw [hu_lay_opt]
  have hbase := dst_tuple_pts_raw_split (GF := GF) T env p dq bs sized_fields head unsizedTy
    hwf haligned htail_aligned
  isplit
  · iintro Hraw
    icases (show live_dst_tuple_pts_raw T env p dq bs sized_fields head unsizedTy ⊢@{IProp GF}
        ∃ id off lay size align,
          ⌜tupTy.layout? T = some lay ∧
            env.computeSize lay p.ptr.metadata = .ret size ∧
            env.computeAlign lay p.ptr.metadata = .ret align ∧
            bs.length = size.bytesNat⌝ ∗
          dst_place_meta T env p tupTy id off ∗
          live_slice_pts (T := T) id off dq bs from by
        unfold live_dst_tuple_pts_raw live_dst_place_pts_raw; exact .rfl) $$ Hraw with
      ⟨%id, %off, %lay, %totSz, %totAl, ⟨%hlay', %hcsz, %hcal, %hlen_bs⟩, #Hm, Hsl⟩
    rw [hlay_tup] at hlay'; cases hlay'
    obtain ⟨metaVal, tailSize, tailAlign, hmeta_eq, hcsa, htot_eq⟩ :=
      live_dst_tuple_tail_csa_of_tuple env head u_lay p.ptr.metadata totSz hcsz
    subst htot_eq
    let totSz' := (head.fullSizeAndAlign tailSize tailAlign).1
    have hts_eq : env.computeSize u_lay p.ptr.metadata = .ret tailSize := by
      unfold GlobalEnv.computeSize; rw [hmeta_eq, hcsa]; rfl
    have hta_eq : env.computeAlign u_lay p.ptr.metadata = .ret tailAlign := by
      unfold GlobalEnv.computeAlign; rw [hmeta_eq, hcsa]; rfl
    have hal_tail := htail_aligned u_lay tailSize tailAlign hu_lay_opt hts_eq hta_eq
    obtain ⟨hiv_b, hiv_pw⟩ := dstTupleIntervals_wf_props_live env.prog sized_fields head unsizedTy
      tailSize tailAlign hwf
    have hflay_bound : ∀ f ∈ sized_fields, ∃ sz al, f.2.layout? T = some (.Sized sz al) ∧
        f.1.raw + sz.raw ≤ bs.length := by
      intro f hf
      obtain ⟨_, sz, al, hfl, _⟩ := hf_wf f hf
      have h1 := TupleHeadLayout.head_end_le_tailOffset head tailAlign
      have h2 := TupleHeadLayout.tailOffset_le_fullSize head tailSize tailAlign
      exact ⟨sz, al, hfl, by rw [hlen_bs]; simp only [Size.bytesNat]; omega⟩
    let toff := head.tailOffset tailAlign
    have htail_bd : toff.bytesNat + tailSize.bytesNat ≤ bs.length := by
      rw [hlen_bs]
      have hle := TupleHeadLayout.tailOffset_le_fullSize head tailSize tailAlign
      simpa [Size.bytesNat] using hle
    have htail_len : (subsliceBytes bs toff.bytesNat tailSize.bytesNat).length = tailSize.bytesNat :=
      subsliceBytes_length bs toff.bytesNat tailSize.bytesNat htail_bd
    have hiv_bs : ∀ iv ∈ dstTupleIntervals T head tailSize tailAlign sized_fields,
        iv.1.raw + iv.2.raw ≤ bs.length := by
      intro iv hiv; rw [hlen_bs]; exact hiv_b iv hiv
    have hg_bs : ∀ g ∈ dstTuplePaddingGaps T head tailSize tailAlign sized_fields,
        g.1.raw + g.2.raw ≤ bs.length := by
      intro g hg
      have hb := (complementGaps_mem_bounded (head.fullSizeAndAlign tailSize tailAlign).1
        (dstTupleIntervals T head tailSize tailAlign sized_fields) hiv_b hiv_pw g hg).1
      rw [hlen_bs]; exact hb
    have hfield_ivs_bs : ∀ iv ∈ tupleFieldIntervals T sized_fields,
        iv.1.raw + iv.2.raw ≤ bs.length := by
      intro iv hiv; apply hiv_bs; unfold dstTupleIntervals; simp [hiv]
    by_cases hz : totSz'.bytesNat = 0
    · have hbs0 : bs.length = 0 := hlen_bs.trans hz
      ihave Hraw_pts := (live_dst_place_pts_raw_zst_bytes (GF := GF) env p dq bs tupTy hbs0).mp $$
        [Hsl]
      · unfold live_dst_place_pts_raw; iexists id, off, (.Tuple head u_lay), totSz', totAl
        isplitr; · ipureintro; exact ⟨hlay_tup, hcsz, hcal, hlen_bs⟩
        iframe Hm Hsl
      icases hbase.mp $$ [Hraw_pts] with
        ⟨%id', %off', %tl', %tsz', %tal', ⟨%htl', %hts', %hta', %hlen'⟩, #Hm', Hfields_r, Hgaps_r, Htail_r⟩
      · unfold dst_tuple_pts_raw; iexact Hraw_pts
      ihave %heq := dst_place_meta_agree T env p tupTy id id' off off' $$ Hm Hm'
      obtain ⟨rfl, rfl⟩ := heq
      have htl_eq : u_lay = tl' := Option.some.inj (hu_lay_opt.symm.trans htl')
      subst htl_eq
      have hts_eq' : tailSize = tsz' := Specr.ITree.ret.inj (hts_eq.symm.trans hts')
      subst hts_eq'
      have hta_eq' : tailAlign = tal' := Specr.ITree.ret.inj (hta_eq.symm.trans hta')
      subst hta_eq'
      have hiv0 : ∀ iv ∈ tupleFieldIntervals T sized_fields,
          iv.2.bytesNat = 0 ∧ iv.1.raw + iv.2.raw ≤ bs.length := by
        intro iv hiv
        have hb := hfield_ivs_bs iv hiv
        simp only [totSz', Size.bytesNat] at hz ⊢; exact ⟨by omega, hb⟩
      have hg0 : ∀ g ∈ dstTuplePaddingGaps T head tailSize tailAlign sized_fields,
          g.2.bytesNat = 0 ∧ g.1.raw + g.2.raw ≤ bs.length := by
        intro g hg
        have hb := hg_bs g hg
        simp only [totSz', Size.bytesNat] at hz ⊢; exact ⟨by omega, hb⟩
      have htail0 : (subsliceBytes bs toff.bytesNat tailSize.bytesNat).length = 0 := by
        have htb := htail_bd
        rw [htail_len]
        simp only [totSz', Size.bytesNat] at hz htb ⊢; omega
      ihave Hsl_f := dst_tuple_place_pts_raw_subslice_to_intervals env p dq id off tupTy bs
        sized_fields hflay_bound haligned $$ Hm Hfields_r
      ihave Hsl_f_live := (dst_tuple_zero_slices_iff id off dq bs (tupleFieldIntervals T sized_fields) hiv0).mpr $$ Hsl_f
      ihave Hfields_live := dst_tuple_field_intervals_to_live_place_pts_raw env p dq id off tupTy bs
        sized_fields hflay_bound haligned $$ Hm Hsl_f_live
      ihave Hgaps_live := (dst_tuple_zero_slices_iff id off dq bs
        (dstTuplePaddingGaps T head tailSize tailAlign sized_fields) hg0).mpr $$ Hgaps_r
      ihave Htail_live := (live_dst_place_pts_raw_zst_bytes (GF := GF) env (dstTailPlace p toff) dq
        (subsliceBytes bs toff.bytesNat tailSize.bytesNat) unsizedTy htail0).mpr $$ Htail_r
      iexists id, off, u_lay, tailSize, tailAlign
      isplitr; · ipureintro; exact ⟨hu_lay_opt, hts_eq, hta_eq, hlen_bs⟩
      isplitr; · iexact Hm
      isplitl [Hfields_live]; · iexact Hfields_live
      isplitl [Hgaps_live]; · iexact Hgaps_live
      iexact Htail_live
    · have hpos : totSz'.bytesNat > 0 := Nat.pos_of_ne_zero hz
      have hbs_pos : bs.length > 0 := hlen_bs ▸ hpos
      icases (live_slice_pts_to_raw_and_alive id off dq bs hbs_pos).mp $$ Hsl with
        ⟨%kind, %ba, %asz, %aal, %hasz, #Hi, Hsl_raw, Hal⟩
      icases dst_place_meta_unpack_info env p tupTy id off $$ Hm with
        ⟨⟨%k', %ba', %asz', %aal', %hprov, #Hi'⟩, _⟩
      ihave %heq := alloc_info_agree (T := T) id kind k' ba ba' asz asz' aal aal' $$ Hi Hi'
      obtain ⟨rfl, rfl, rfl, rfl⟩ := heq
      have hsum_all : ((dstTupleIntervals T head tailSize tailAlign sized_fields).map (fun iv => iv.2.bytesNat)).sum +
          ((dstTuplePaddingGaps T head tailSize tailAlign sized_fields).map (fun g => g.2.bytesNat)).sum =
          totSz'.bytesNat := by
        exact complementGaps_sum totSz' (dstTupleIntervals T head tailSize tailAlign sized_fields) hiv_b hiv_pw
      have hsum_ivs : ((dstTupleIntervals T head tailSize tailAlign sized_fields).map (fun iv => iv.2.bytesNat)).sum =
          ((tupleFieldIntervals T sized_fields).map (fun iv => iv.2.bytesNat)).sum + tailSize.bytesNat := by
        unfold dstTupleIntervals
        simp [List.map_append, List.sum_append, Size.bytesNat]
      have htot_eq_sum : ((tupleFieldIntervals T sized_fields).map (fun iv => iv.2.bytesNat)).sum +
          ((dstTuplePaddingGaps T head tailSize tailAlign sized_fields).map (fun g => g.2.bytesNat)).sum +
          tailSize.bytesNat = totSz'.bytesNat := by
        omega
      have hq_eq : qpMulNat bs.length hbs_pos (qp_nat_inv_default asz.bytesNat) =
          qpMulNat totSz'.bytesNat hpos (qp_nat_inv asz.bytesNat hasz) := by
        rw [qp_nat_inv_default_pos asz.bytesNat hasz]; ext; simp [totSz', qpMulNat_val, hlen_bs]
      have hal_fwd : alloc_alive (T := T) id kind asz
          (scaleDFrac dq (qpMulNat bs.length hbs_pos (qp_nat_inv_default asz.bytesNat))) ⊢@{IProp GF}
          alloc_alive_nat T id kind asz dq (qp_nat_inv asz.bytesNat hasz)
            (((tupleFieldIntervals T sized_fields).map (fun iv => iv.2.bytesNat)).sum +
             ((dstTuplePaddingGaps T head tailSize tailAlign sized_fields).map (fun g => g.2.bytesNat)).sum +
             tailSize.bytesNat) := by
        rw [htot_eq_sum, hq_eq, (alloc_alive_nat_pos (GF := GF) id kind asz dq _ totSz'.bytesNat hpos).to_eq]
      ihave Hal_nat := hal_fwd $$ Hal
      icases (alloc_alive_nat_add id kind asz dq (qp_nat_inv asz.bytesNat hasz) _ tailSize.bytesNat).mp $$
          Hal_nat with ⟨Hal_fg, Hal_t⟩
      icases (alloc_alive_nat_add id kind asz dq (qp_nat_inv asz.bytesNat hasz) _ _).mp $$
          Hal_fg with ⟨Hal_f_sum, Hal_g_sum⟩
      ihave Hal_f_list := (alloc_alive_nat_mul_sum id kind asz dq (qp_nat_inv asz.bytesNat hasz)
        (tupleFieldIntervals T sized_fields) (fun iv => iv.2.bytesNat)).mp $$ Hal_f_sum
      ihave Hal_g_list := (alloc_alive_nat_mul_sum id kind asz dq (qp_nat_inv asz.bytesNat hasz)
        (dstTuplePaddingGaps T head tailSize tailAlign sized_fields) (fun g => g.2.bytesNat)).mp $$ Hal_g_sum
      ihave Hraw_pts : dst_tuple_pts_raw T env p dq bs sized_fields head unsizedTy $$ [Hsl_raw]
      · unfold dst_tuple_pts_raw dst_place_pts_raw
        iexists id, off, (.Tuple head u_lay), totSz', totAl
        isplitr; · ipureintro; exact ⟨hlay_tup, hcsz, hcal, hlen_bs⟩
        isplitr; · iexact Hm
        iexact Hsl_raw
      icases hbase.mp $$ [Hraw_pts] with
        ⟨%id', %off', %tl', %tsz', %tal', ⟨%htl', %hts', %hta', %hlen'⟩, #Hm', Hfields_r, Hgaps_r, Htail_r⟩
      · unfold dst_tuple_pts_raw; iexact Hraw_pts
      ihave %heq' := dst_place_meta_agree T env p tupTy id id' off off' $$ Hm Hm'
      obtain ⟨rfl, rfl⟩ := heq'
      have htl_eq : u_lay = tl' := Option.some.inj (hu_lay_opt.symm.trans htl')
      subst htl_eq
      have hts_eq' : tailSize = tsz' := Specr.ITree.ret.inj (hts_eq.symm.trans hts')
      subst hts_eq'
      have hta_eq' : tailAlign = tal' := Specr.ITree.ret.inj (hta_eq.symm.trans hta')
      subst hta_eq'
      ihave Hsl_f := dst_tuple_place_pts_raw_subslice_to_intervals env p dq id off tupTy bs
        sized_fields hflay_bound haligned $$ Hm Hfields_r
      icases (dst_tuple_field_slices_iff_raw_and_alive_nat id off dq kind ba asz aal hasz bs
          (tupleFieldIntervals T sized_fields) hfield_ivs_bs).mpr $$ [Hsl_f Hal_f_list] with
        ⟨_, Hsl_f_live⟩
      · isplitr; · iexact Hi
        iframe Hsl_f Hal_f_list
      ihave Hfields_live := dst_tuple_field_intervals_to_live_place_pts_raw env p dq id off tupTy bs
        sized_fields hflay_bound haligned $$ Hm Hsl_f_live
      icases (dst_tuple_field_slices_iff_raw_and_alive_nat id off dq kind ba asz aal hasz bs
          (dstTuplePaddingGaps T head tailSize tailAlign sized_fields) hg_bs).mpr $$
          [Hgaps_r Hal_g_list] with ⟨_, Hgaps_live⟩
      · isplitr; · iexact Hi
        iframe Hgaps_r Hal_g_list
      icases (live_dst_place_pts_raw_iff_raw_and_alive_nat env (dstTailPlace p toff) dq
          (subsliceBytes bs toff.bytesNat tailSize.bytesNat) unsizedTy
          id kind ba asz aal hasz tailSize tailAlign u_lay hu_lay_opt
          (by simpa [dstTailPlace_metadata] using hts_eq)
          (by simpa [dstTailPlace_metadata] using hta_eq)
          htail_len (by simpa [dstTailPlace_provenance] using hprov)).mpr $$
          [Htail_r Hal_t] with ⟨_, Htail_live⟩
      · isplitr; · iexact Hi
        iframe Htail_r Hal_t
      iexists id, off, u_lay, tailSize, tailAlign
      isplitr; · ipureintro; exact ⟨hu_lay_opt, hts_eq, hta_eq, hlen_bs⟩
      isplitr; · iexact Hm
      isplitl [Hfields_live]; · iexact Hfields_live
      isplitl [Hgaps_live]; · iexact Hgaps_live
      iexact Htail_live
  · iintro ⟨%id, %off, %tailLay, %tailSize, %tailAlign,
      ⟨%htlay, %hts, %hta, %hlen_bs⟩, #Hm, Hfields_live, Hgaps_live, Htail_live⟩
    have hflay_bound : ∀ f ∈ sized_fields, ∃ sz al, f.2.layout? T = some (.Sized sz al) ∧
        f.1.raw + sz.raw ≤ bs.length := by
      intro f hf
      obtain ⟨_, sz, al, hfl, _⟩ := hf_wf f hf
      have h1 := TupleHeadLayout.head_end_le_tailOffset head tailAlign
      have h2 := TupleHeadLayout.tailOffset_le_fullSize head tailSize tailAlign
      exact ⟨sz, al, hfl, by rw [hlen_bs]; simp only [Size.bytesNat]; omega⟩
    let toff := head.tailOffset tailAlign
    let totSz := (head.fullSizeAndAlign tailSize tailAlign).1
    let totAl := (head.fullSizeAndAlign tailSize tailAlign).2
    obtain ⟨hiv_b, hiv_pw⟩ := dstTupleIntervals_wf_props_live env.prog sized_fields head unsizedTy
      tailSize tailAlign hwf
    have hiv_bs : ∀ iv ∈ dstTupleIntervals T head tailSize tailAlign sized_fields,
        iv.1.raw + iv.2.raw ≤ bs.length := by
      intro iv hiv; rw [hlen_bs]; exact hiv_b iv hiv
    have hg_bs : ∀ g ∈ dstTuplePaddingGaps T head tailSize tailAlign sized_fields,
        g.1.raw + g.2.raw ≤ bs.length := by
      intro g hg
      have hb := (complementGaps_mem_bounded totSz
        (dstTupleIntervals T head tailSize tailAlign sized_fields) hiv_b hiv_pw g hg).1
      rw [hlen_bs]; exact hb
    have hfield_ivs_bs : ∀ iv ∈ tupleFieldIntervals T sized_fields,
        iv.1.raw + iv.2.raw ≤ bs.length := by
      intro iv hiv; apply hiv_bs; unfold dstTupleIntervals; simp [hiv]
    have htail_bd : toff.bytesNat + tailSize.bytesNat ≤ bs.length := by
      rw [hlen_bs]
      have hle := TupleHeadLayout.tailOffset_le_fullSize head tailSize tailAlign
      simpa [Size.bytesNat] using hle
    have htail_len : (subsliceBytes bs toff.bytesNat tailSize.bytesNat).length = tailSize.bytesNat :=
      subsliceBytes_length bs toff.bytesNat tailSize.bytesNat htail_bd
    have htl_eq : tailLay = u_lay := Option.some.inj (htlay.symm.trans hu_lay_opt)
    subst htl_eq
    have hmeta_ex : ∃ metaVal, p.ptr.metadata = some metaVal := by
      cases hm : p.ptr.metadata with
      | none =>
        rw [hm] at hts
        unfold GlobalEnv.computeSize LayoutStrategy.computeSizeAndAlign specPanic at hts
        cases tailLay <;> simp only [LayoutStrategy.isSized, Bind.bind, Specr.ITree.bind] at hu_unsized hts <;>
          first | exact absurd hu_unsized (by decide) | cases hts
      | some m => exact ⟨m, rfl⟩
    obtain ⟨hcsz_tup, hcal_tup⟩ := dst_tuple_computeSize_from_tail_live env head tailLay p.ptr.metadata
      tailSize tailAlign hmeta_ex hts hta
    by_cases hz : totSz.bytesNat = 0
    · have hbs0 : bs.length = 0 := hlen_bs.trans hz
      have hiv0 : ∀ iv ∈ tupleFieldIntervals T sized_fields,
          iv.2.bytesNat = 0 ∧ iv.1.raw + iv.2.raw ≤ bs.length := by
        intro iv hiv
        have hb := hfield_ivs_bs iv hiv
        simp only [Size.bytesNat] at hz ⊢; exact ⟨by omega, hb⟩
      have hg0 : ∀ g ∈ dstTuplePaddingGaps T head tailSize tailAlign sized_fields,
          g.2.bytesNat = 0 ∧ g.1.raw + g.2.raw ≤ bs.length := by
        intro g hg
        have hb := hg_bs g hg
        simp only [Size.bytesNat] at hz ⊢; exact ⟨by omega, hb⟩
      have htail0 : (subsliceBytes bs toff.bytesNat tailSize.bytesNat).length = 0 := by
        have htb := htail_bd
        rw [htail_len]
        simp only [Size.bytesNat] at hz htb ⊢; omega
      ihave Hsl_f_live := dst_tuple_live_place_pts_raw_to_intervals env p dq id off tupTy bs
        sized_fields hflay_bound haligned $$ Hm Hfields_live
      ihave Hsl_f := (dst_tuple_zero_slices_iff id off dq bs (tupleFieldIntervals T sized_fields) hiv0).mp $$ Hsl_f_live
      ihave Hfields_r := dst_tuple_field_intervals_to_place_pts_raw env p dq id off tupTy bs
        sized_fields hflay_bound haligned $$ Hm Hsl_f
      ihave Hgaps_r := (dst_tuple_zero_slices_iff id off dq bs
        (dstTuplePaddingGaps T head tailSize tailAlign sized_fields) hg0).mp $$ Hgaps_live
      ihave Htail_r := (live_dst_place_pts_raw_zst_bytes env (dstTailPlace p toff) dq
        (subsliceBytes bs toff.bytesNat tailSize.bytesNat) unsizedTy htail0).mp $$ Htail_live
      ihave Hraw_pts := hbase.mpr $$ [Hfields_r Hgaps_r Htail_r]
      · iexists id, off, tailLay, tailSize, tailAlign
        isplitr; · ipureintro; exact ⟨htlay, hts, hta, hlen_bs⟩
        isplitr; · iexact Hm
        iframe Hfields_r Hgaps_r Htail_r
      unfold live_dst_tuple_pts_raw
      iapply (live_dst_place_pts_raw_zst_bytes (GF := GF) env p dq bs tupTy hbs0).mpr
      unfold dst_tuple_pts_raw at *
      iexact Hraw_pts
    · have hpos : totSz.bytesNat > 0 := Nat.pos_of_ne_zero hz
      have hbs_pos : bs.length > 0 := hlen_bs ▸ hpos
      icases dst_place_meta_unpack_info env p tupTy id off $$ Hm with
        ⟨⟨%kind, %ba, %asz, %aal, %hprov, #Hi⟩, _⟩
      ihave Hsl_f_live := dst_tuple_live_place_pts_raw_to_intervals env p dq id off tupTy bs
        sized_fields hflay_bound haligned $$ Hm Hfields_live
      have hsum_all : ((dstTupleIntervals T head tailSize tailAlign sized_fields).map (fun iv => iv.2.bytesNat)).sum +
          ((dstTuplePaddingGaps T head tailSize tailAlign sized_fields).map (fun g => g.2.bytesNat)).sum =
          totSz.bytesNat :=
        complementGaps_sum totSz (dstTupleIntervals T head tailSize tailAlign sized_fields) hiv_b hiv_pw
      have hsum_ivs : ((dstTupleIntervals T head tailSize tailAlign sized_fields).map (fun iv => iv.2.bytesNat)).sum =
          ((tupleFieldIntervals T sized_fields).map (fun iv => iv.2.bytesNat)).sum + tailSize.bytesNat := by
        unfold dstTupleIntervals; simp [List.map_append, List.sum_append, Size.bytesNat]
      have htot_eq_sum : ((tupleFieldIntervals T sized_fields).map (fun iv => iv.2.bytesNat)).sum +
          ((dstTuplePaddingGaps T head tailSize tailAlign sized_fields).map (fun g => g.2.bytesNat)).sum +
          tailSize.bytesNat = totSz.bytesNat := by
        omega
      have hor_pos : 0 < ((tupleFieldIntervals T sized_fields).map (fun iv => iv.2.bytesNat)).sum ∨
          0 < ((dstTuplePaddingGaps T head tailSize tailAlign sized_fields).map (fun g => g.2.bytesNat)).sum ∨
          0 < tailSize.bytesNat := by omega
      icases (show alloc_info (T := T) id kind ba asz aal ∗
          ([∗list] iv ∈ tupleFieldIntervals T sized_fields,
            live_slice_pts (T := T) id ⟨off.bytesNat + iv.1.bytesNat⟩ dq
              (subsliceBytes bs iv.1.bytesNat iv.2.bytesNat)) ∗
          ([∗list] g ∈ dstTuplePaddingGaps T head tailSize tailAlign sized_fields,
            live_slice_pts (T := T) id ⟨off.bytesNat + g.1.bytesNat⟩ dq
              (subsliceBytes bs g.1.bytesNat g.2.bytesNat)) ∗
          live_dst_place_pts_raw T env (dstTailPlace p toff) dq
            (subsliceBytes bs toff.bytesNat tailSize.bytesNat) unsizedTy ⊢@{IProp GF}
          ⌜asz.bytesNat > 0⌝ ∗
          ([∗list] iv ∈ tupleFieldIntervals T sized_fields,
            live_slice_pts (T := T) id ⟨off.bytesNat + iv.1.bytesNat⟩ dq
              (subsliceBytes bs iv.1.bytesNat iv.2.bytesNat)) ∗
          ([∗list] g ∈ dstTuplePaddingGaps T head tailSize tailAlign sized_fields,
            live_slice_pts (T := T) id ⟨off.bytesNat + g.1.bytesNat⟩ dq
              (subsliceBytes bs g.1.bytesNat g.2.bytesNat)) ∗
          live_dst_place_pts_raw T env (dstTailPlace p toff) dq
            (subsliceBytes bs toff.bytesNat tailSize.bytesNat) unsizedTy from by
        rcases hor_pos with h1 | h2 | h3
        · iintro ⟨#Hi0, Hf, Hg, Ht⟩
          icases dst_tuple_live_slices_extract_hasz id off dq kind ba asz aal bs
              (tupleFieldIntervals T sized_fields) hfield_ivs_bs h1 $$ [Hf] with ⟨%hasz, Hf'⟩
          · isplitr; · iexact Hi0
            iexact Hf
          isplitr; · ipureintro; exact hasz
          iframe Hf' Hg Ht
        · iintro ⟨#Hi0, Hf, Hg, Ht⟩
          icases dst_tuple_live_slices_extract_hasz id off dq kind ba asz aal bs
              (dstTuplePaddingGaps T head tailSize tailAlign sized_fields) hg_bs h2 $$ [Hg] with ⟨%hasz, Hg'⟩
          · isplitr; · iexact Hi0
            iexact Hg
          isplitr; · ipureintro; exact hasz
          iframe Hf Hg' Ht
        · iintro ⟨#Hi0, Hf, Hg, Ht⟩
          have ht_pos : (subsliceBytes bs toff.bytesNat tailSize.bytesNat).length > 0 := by
            rw [htail_len]; simpa [Size.bytesNat] using h3
          icases live_dst_place_pts_raw_extract_hasz env (dstTailPlace p toff) dq
              (subsliceBytes bs toff.bytesNat tailSize.bytesNat) unsizedTy
              id kind ba asz aal (by simpa [dstTailPlace_provenance] using hprov) ht_pos $$ [Ht] with
            ⟨%hasz, Ht'⟩
          · isplitr; · iexact Hi0
            iexact Ht
          isplitr; · ipureintro; exact hasz
          iframe Hf Hg Ht') $$ [Hsl_f_live Hgaps_live Htail_live] with
        ⟨%hasz, Hsl_f_live', Hgaps_live', Htail_live'⟩
      · isplitr; · iexact Hi
        iframe Hsl_f_live Hgaps_live Htail_live
      icases (dst_tuple_field_slices_iff_raw_and_alive_nat id off dq kind ba asz aal hasz bs
          (tupleFieldIntervals T sized_fields) hfield_ivs_bs).mp $$ [Hsl_f_live'] with
        ⟨_, Hsl_f, Hal_f_list⟩
      · isplitr; · iexact Hi
        iexact Hsl_f_live'
      ihave Hfields_r := dst_tuple_field_intervals_to_place_pts_raw env p dq id off tupTy bs
        sized_fields hflay_bound haligned $$ Hm Hsl_f
      icases (dst_tuple_field_slices_iff_raw_and_alive_nat id off dq kind ba asz aal hasz bs
          (dstTuplePaddingGaps T head tailSize tailAlign sized_fields) hg_bs).mp $$ [Hgaps_live'] with
        ⟨_, Hgaps_r, Hal_g_list⟩
      · isplitr; · iexact Hi
        iexact Hgaps_live'
      icases (live_dst_place_pts_raw_iff_raw_and_alive_nat env (dstTailPlace p toff) dq
          (subsliceBytes bs toff.bytesNat tailSize.bytesNat) unsizedTy
          id kind ba asz aal hasz tailSize tailAlign tailLay htlay
          (by simpa [dstTailPlace_metadata] using hts)
          (by simpa [dstTailPlace_metadata] using hta)
          htail_len (by simpa [dstTailPlace_provenance] using hprov)).mp $$ [Htail_live'] with
        ⟨_, Htail_r, Hal_t⟩
      · isplitr; · iexact Hi
        iexact Htail_live'
      ihave Hraw_pts := hbase.mpr $$ [Hfields_r Hgaps_r Htail_r]
      · iexists id, off, tailLay, tailSize, tailAlign
        isplitr; · ipureintro; exact ⟨htlay, hts, hta, hlen_bs⟩
        isplitr; · iexact Hm
        iframe Hfields_r Hgaps_r Htail_r
      icases (show dst_tuple_pts_raw T env p dq bs sized_fields head unsizedTy ⊢@{IProp GF}
          ∃ id' off' lay' sz' al',
            ⌜tupTy.layout? T = some lay' ∧
              env.computeSize lay' p.ptr.metadata = .ret sz' ∧
              env.computeAlign lay' p.ptr.metadata = .ret al' ∧
              bs.length = sz'.bytesNat⌝ ∗
            dst_place_meta T env p tupTy id' off' ∗
            alloc_slice_pts (T := T) id' off' dq bs from by
          unfold dst_tuple_pts_raw dst_place_pts_raw; exact .rfl) $$ Hraw_pts with
        ⟨%id', %off', %lay', %sz', %al', %hp', #Hm', Hsl_raw⟩
      ihave %heq' := dst_place_meta_agree T env p tupTy id id' off off' $$ Hm Hm'
      obtain ⟨rfl, rfl⟩ := heq'
      ihave Hal_f_sum := (alloc_alive_nat_mul_sum id kind asz dq (qp_nat_inv asz.bytesNat hasz)
        (tupleFieldIntervals T sized_fields) (fun iv => iv.2.bytesNat)).mpr $$ Hal_f_list
      ihave Hal_g_sum := (alloc_alive_nat_mul_sum id kind asz dq (qp_nat_inv asz.bytesNat hasz)
        (dstTuplePaddingGaps T head tailSize tailAlign sized_fields) (fun g => g.2.bytesNat)).mpr $$ Hal_g_list
      ihave Hal_fg := (alloc_alive_nat_add id kind asz dq (qp_nat_inv asz.bytesNat hasz) _ _).mpr $$
        [Hal_f_sum Hal_g_sum]
      · iframe Hal_f_sum Hal_g_sum
      ihave Hal_nat := (alloc_alive_nat_add id kind asz dq (qp_nat_inv asz.bytesNat hasz) _ tailSize.bytesNat).mpr $$
        [Hal_fg Hal_t]
      · iframe Hal_fg Hal_t
      have hq_eq : qpMulNat totSz.bytesNat hpos (qp_nat_inv asz.bytesNat hasz) =
          qpMulNat bs.length hbs_pos (qp_nat_inv_default asz.bytesNat) := by
        rw [qp_nat_inv_default_pos asz.bytesNat hasz]; ext; simp [totSz, qpMulNat_val, hlen_bs]
      have hal_bwd : alloc_alive_nat T id kind asz dq (qp_nat_inv asz.bytesNat hasz)
            (((tupleFieldIntervals T sized_fields).map (fun iv => iv.2.bytesNat)).sum +
             ((dstTuplePaddingGaps T head tailSize tailAlign sized_fields).map (fun g => g.2.bytesNat)).sum +
             tailSize.bytesNat) ⊢@{IProp GF}
          alloc_alive (T := T) id kind asz
            (scaleDFrac dq (qpMulNat bs.length hbs_pos (qp_nat_inv_default asz.bytesNat))) := by
        rw [htot_eq_sum, (alloc_alive_nat_pos (GF := GF) id kind asz dq _ totSz.bytesNat hpos).to_eq, hq_eq]
      ihave Hal := hal_bwd $$ Hal_nat
      unfold live_dst_tuple_pts_raw live_dst_place_pts_raw
      iexists id, off, lay', sz', al'
      isplitr; · ipureintro; exact hp'
      isplitr; · iexact Hm
      iapply (live_slice_pts_to_raw_and_alive id off dq bs hbs_pos).mpr
      iexists kind, ba, asz, aal
      isplitr; · ipureintro; exact hasz
      iframe Hi Hsl_raw Hal

/-- Live high-level points-to predicate for an unsized tuple place `.Tuple sized_fields head (some unsizedTy)`,
    combining sized head field `live_place_pts`, padding gap `live_slice_pts`, and an arbitrary
    tail predicate `TailPred` evaluated at the aligned tail place `dstTailPlace p (head.tailOffset tailAlign)`. -/
def live_dst_tuple_pts (T : Type) [Target T] {GF : BundledGFunctors} [G : BasicMemGS T GF]
    (env : GlobalEnv (BasicMem T)) (p : MrPlace) (dq : DFrac)
    (sized_fields : List (Offset × Ty)) (head : TupleHeadLayout) (unsizedTy : Ty)
    (headVals : List MrValue)
    (TailPred : MrPlace → DFrac → IProp GF) : IProp GF :=
  iprop(∃ id off tailLay tailSize tailAlign,
    ⌜unsizedTy.layout? T = some tailLay ∧
      env.computeSize tailLay p.ptr.metadata = .ret tailSize ∧
      env.computeAlign tailLay p.ptr.metadata = .ret tailAlign ∧
      headVals.length = sized_fields.length⌝ ∗
    dst_place_meta T env p (.Tuple sized_fields head (some unsizedTy)) id off ∗
    ([∗list] f; v ∈ sized_fields; headVals, live_place_pts T env (placeOffset p f.1) dq v f.2) ∗
    ([∗list] g ∈ dstTuplePaddingGaps T head tailSize tailAlign sized_fields,
      ∃ pad_bs : List ByteVal, ⌜pad_bs.length = g.2.bytesNat⌝ ∗
        live_slice_pts (T := T) id ⟨off.bytesNat + g.1.bytesNat⟩ dq pad_bs) ∗
    TailPred (dstTailPlace p (head.tailOffset tailAlign)) dq)

instance live_dst_tuple_pts_timeless (env : GlobalEnv (BasicMem T)) (p : MrPlace) (dq : DFrac)
    (sized_fields : List (Offset × Ty)) (head : TupleHeadLayout) (unsizedTy : Ty)
    (headVals : List MrValue) (TailPred : MrPlace → DFrac → IProp GF)
    [∀ tp, Timeless (PROP := IProp GF) (TailPred tp dq)] :
    Timeless (PROP := IProp GF)
      (live_dst_tuple_pts T env p dq sized_fields head unsizedTy headVals TailPred) := by
  unfold live_dst_tuple_pts; infer_instance

instance live_dst_tuple_pts_persistent (env : GlobalEnv (BasicMem T)) (p : MrPlace)
    (sized_fields : List (Offset × Ty)) (head : TupleHeadLayout) (unsizedTy : Ty)
    (headVals : List MrValue) (TailPred : MrPlace → DFrac → IProp GF)
    [∀ tp, Persistent (PROP := IProp GF) (TailPred tp .discard)] :
    Persistent (PROP := IProp GF)
      (live_dst_tuple_pts T env p .discard sized_fields head unsizedTy headVals TailPred) := by
  unfold live_dst_tuple_pts; infer_instance

private theorem bigSepL2_live_place_pts_split (env : GlobalEnv (BasicMem T)) (p : MrPlace) (q1 q2 : Qp)
    (fields : List (Offset × Ty)) (vals : List MrValue) :
    ([∗list] f; v ∈ fields; vals, live_place_pts T env (placeOffset p f.1) (.own (q1 + q2)) v f.2) ⊣⊢@{IProp GF}
      ([∗list] f; v ∈ fields; vals, live_place_pts T env (placeOffset p f.1) (.own q1) v f.2) ∗
      ([∗list] f; v ∈ fields; vals, live_place_pts T env (placeOffset p f.1) (.own q2) v f.2) := by
  induction fields generalizing vals with
  | nil =>
    cases vals with
    | nil =>
      isplit
      · iintro _
        isplitr <;> (iapply (BigSepL2.bigSepL2_nil (PROP := IProp GF)).mpr; itrivial)
      · iintro ⟨_, _⟩; iapply (BigSepL2.bigSepL2_nil (PROP := IProp GF)).mpr; itrivial
    | cons _ _ =>
      isplit
      · iintro H; icases BigSepL2.bigSepL2_nil_inv_left $$ H with %hf; cases hf
      · iintro ⟨H, _⟩; icases BigSepL2.bigSepL2_nil_inv_left $$ H with %hf; cases hf
  | cons f fs ih =>
    cases vals with
    | nil =>
      isplit
      · iintro H; icases BigSepL2.bigSepL2_nil_inv_right $$ H with %hf; cases hf
      · iintro ⟨H, _⟩; icases BigSepL2.bigSepL2_nil_inv_right $$ H with %hf; cases hf
    | cons v vs =>
      isplit
      · iintro H
        icases BigSepL2.bigSepL2_cons.mp $$ H with ⟨H0, Hr⟩
        ihave ⟨H01, H02⟩ := (live_place_pts_split_iff (GF := GF) env (placeOffset p f.1) q1 q2 v f.2).mp $$ H0
        ihave ⟨Hr1, Hr2⟩ := (ih vs).mp $$ Hr
        isplitl [H01 Hr1]
        · iapply BigSepL2.bigSepL2_cons.mpr; iframe H01 Hr1
        · iapply BigSepL2.bigSepL2_cons.mpr; iframe H02 Hr2
      · iintro ⟨H1, H2⟩
        icases BigSepL2.bigSepL2_cons.mp $$ H1 with ⟨H01, Hr1⟩
        icases BigSepL2.bigSepL2_cons.mp $$ H2 with ⟨H02, Hr2⟩
        ihave H0 := (live_place_pts_split_iff (GF := GF) env (placeOffset p f.1) q1 q2 v f.2).mpr $$ [H01 H02]
        · iframe H01 H02
        ihave Hr := (ih vs).mpr $$ [Hr1 Hr2]
        · iframe Hr1 Hr2
        iapply BigSepL2.bigSepL2_cons.mpr; iframe H0 Hr

omit [Target T] in
private theorem bigSepL_live_pad_split
    (id : AllocId) (off : Offset) (q1 q2 : Qp) (gs : List (Offset × Size)) :
    ([∗list] g ∈ gs, ∃ pad_bs : List ByteVal, ⌜pad_bs.length = g.2.bytesNat⌝ ∗
        live_slice_pts (T := T) id ⟨off.bytesNat + g.1.bytesNat⟩ (.own (q1 + q2)) pad_bs) ⊣⊢@{IProp GF}
      ([∗list] g ∈ gs, ∃ pad_bs : List ByteVal, ⌜pad_bs.length = g.2.bytesNat⌝ ∗
        live_slice_pts (T := T) id ⟨off.bytesNat + g.1.bytesNat⟩ (.own q1) pad_bs) ∗
      ([∗list] g ∈ gs, ∃ pad_bs : List ByteVal, ⌜pad_bs.length = g.2.bytesNat⌝ ∗
        live_slice_pts (T := T) id ⟨off.bytesNat + g.1.bytesNat⟩ (.own q2) pad_bs) := by
  induction gs with
  | nil =>
    isplit
    · iintro _; isplitr <;> (iapply (BigSepL.bigSepL_nil (PROP := IProp GF)).mpr; itrivial)
    · iintro _; iapply (BigSepL.bigSepL_nil (PROP := IProp GF)).mpr; itrivial
  | cons g rest ih =>
    isplit
    · iintro H
      icases (BigSepL.bigSepL_cons (PROP := IProp GF)).mp $$ H with ⟨⟨%pbs, %hlen, Hsl⟩, Hr⟩
      ihave ⟨H1, H2⟩ := (live_slice_pts_split (T := T) (GF := GF) id ⟨off.bytesNat + g.1.bytesNat⟩ q1 q2 pbs).mp $$ Hsl
      ihave ⟨Hr1, Hr2⟩ := ih.mp $$ Hr
      isplitl [H1 Hr1]
      · iapply (BigSepL.bigSepL_cons (PROP := IProp GF)).mpr
        isplitl [H1]
        · iexists pbs; isplitr; · ipureintro; exact hlen
          iexact H1
        · iexact Hr1
      · iapply (BigSepL.bigSepL_cons (PROP := IProp GF)).mpr
        isplitl [H2]
        · iexists pbs; isplitr; · ipureintro; exact hlen
          iexact H2
        · iexact Hr2
    · iintro ⟨H1, H2⟩
      icases (BigSepL.bigSepL_cons (PROP := IProp GF)).mp $$ H1 with ⟨⟨%pbs1, %hlen1, Hsl1⟩, Hr1⟩
      icases (BigSepL.bigSepL_cons (PROP := IProp GF)).mp $$ H2 with ⟨⟨%pbs2, %hlen2, Hsl2⟩, Hr2⟩
      ihave ⟨Hsl, _⟩ := live_slice_pts_combine (T := T) (GF := GF) id ⟨off.bytesNat + g.1.bytesNat⟩
        (.own q1) (.own q2) pbs1 pbs2 (hlen1.trans hlen2.symm) $$ Hsl1 Hsl2
      ihave Hr := ih.mpr $$ [Hr1 Hr2]
      · iframe Hr1 Hr2
      iapply (BigSepL.bigSepL_cons (PROP := IProp GF)).mpr
      isplitl [Hsl]
      · iexists pbs1; isplitr; · ipureintro; exact hlen1
        have hdq : DFrac.own q1 • DFrac.own q2 = DFrac.own (q1 + q2) := rfl
        rw [← hdq]
        iexact Hsl
      · iexact Hr

/-- Split and recombine `live_dst_tuple_pts` across fractional ownership `q1 + q2`, provided
    `TailPred` splits and recombines on `q1 + q2`. -/
theorem live_dst_tuple_pts_split (env : GlobalEnv (BasicMem T)) (p : MrPlace) (q1 q2 : Qp)
    (sized_fields : List (Offset × Ty)) (head : TupleHeadLayout) (unsizedTy : Ty)
    (headVals : List MrValue)
    (TailPred : MrPlace → DFrac → IProp GF)
    (htail_split : ∀ tp, TailPred tp (.own (q1 + q2)) ⊣⊢@{IProp GF}
      TailPred tp (.own q1) ∗ TailPred tp (.own q2)) :
    live_dst_tuple_pts T env p (.own (q1 + q2)) sized_fields head unsizedTy headVals TailPred ⊣⊢@{IProp GF}
      live_dst_tuple_pts T env p (.own q1) sized_fields head unsizedTy headVals TailPred ∗
      live_dst_tuple_pts T env p (.own q2) sized_fields head unsizedTy headVals TailPred := by
  unfold live_dst_tuple_pts
  isplit
  · iintro ⟨%id, %off, %tl, %tsz, %tal, %hp, #Hm, Hfields, Hgaps, Htail⟩
    ihave ⟨Hf1, Hf2⟩ := (bigSepL2_live_place_pts_split (GF := GF) env p q1 q2 sized_fields headVals).mp $$ Hfields
    ihave ⟨Hg1, Hg2⟩ := (bigSepL_live_pad_split (T := T) (GF := GF) id off q1 q2
      (dstTuplePaddingGaps T head tsz tal sized_fields)).mp $$ Hgaps
    ihave ⟨Ht1, Ht2⟩ := (htail_split (dstTailPlace p (head.tailOffset tal))).mp $$ Htail
    isplitl [Hf1 Hg1 Ht1]
    · iexists id, off, tl, tsz, tal
      isplitr; · ipureintro; exact hp
      isplitr; · iexact Hm
      isplitl [Hf1]; · iexact Hf1
      isplitl [Hg1]; · iexact Hg1
      iexact Ht1
    · iexists id, off, tl, tsz, tal
      isplitr; · ipureintro; exact hp
      isplitr; · iexact Hm
      isplitl [Hf2]; · iexact Hf2
      isplitl [Hg2]; · iexact Hg2
      iexact Ht2
  · iintro ⟨⟨%id1, %off1, %tl1, %tsz1, %tal1, %hp1, #Hm1, Hf1, Hg1, Ht1⟩,
      ⟨%id2, %off2, %tl2, %tsz2, %tal2, %hp2, #Hm2, Hf2, Hg2, Ht2⟩⟩
    ihave %heq := dst_place_meta_agree T env p (.Tuple sized_fields head (some unsizedTy))
      id1 id2 off1 off2 $$ Hm1 Hm2
    obtain ⟨rfl, rfl⟩ := heq
    have htl : tl1 = tl2 := by
      have h1 := hp1.1; have h2 := hp2.1; rw [h1] at h2; exact Option.some.inj h2
    subst htl
    have htsz : tsz1 = tsz2 := by
      have h1 := hp1.2.1; have h2 := hp2.2.1; rw [h1] at h2; exact Specr.ITree.ret.inj h2
    subst htsz
    have htal : tal1 = tal2 := by
      have h1 := hp1.2.2.1; have h2 := hp2.2.2.1; rw [h1] at h2; exact Specr.ITree.ret.inj h2
    subst htal
    ihave Hf := (bigSepL2_live_place_pts_split (GF := GF) env p q1 q2 sized_fields headVals).mpr $$ [Hf1 Hf2]
    · iframe Hf1 Hf2
    ihave Hg := (bigSepL_live_pad_split (T := T) (GF := GF) id1 off1 q1 q2
      (dstTuplePaddingGaps T head tsz1 tal1 sized_fields)).mpr $$ [Hg1 Hg2]
    · iframe Hg1 Hg2
    ihave Ht := (htail_split (dstTailPlace p (head.tailOffset tal1))).mpr $$ [Ht1 Ht2]
    · iframe Ht1 Ht2
    iexists id1, off1, tl1, tsz1, tal1
    isplitr; · ipureintro; exact hp1
    isplitr; · iexact Hm1
    isplitl [Hf]; · iexact Hf
    isplitl [Hg]; · iexact Hg
    iexact Ht

instance live_dst_tuple_pts_fractional (env : GlobalEnv (BasicMem T)) (p : MrPlace)
    (sized_fields : List (Offset × Ty)) (head : TupleHeadLayout) (unsizedTy : Ty)
    (headVals : List MrValue) (TailPred : MrPlace → DFrac → IProp GF)
    [htail : ∀ tp, Fractional (PROP := IProp GF) (fun q => TailPred tp (.own q))] :
    Fractional (PROP := IProp GF)
      (fun q => live_dst_tuple_pts T env p (.own q) sized_fields head unsizedTy headVals TailPred) where
  fractional q1 q2 :=
    live_dst_tuple_pts_split env p q1 q2 sized_fields head unsizedTy headVals TailPred
      (fun tp => (htail tp).fractional q1 q2)

instance live_dst_tuple_pts_as_fractional {ioΦ ioq} (env : GlobalEnv (BasicMem T)) (p : MrPlace)
    (q : Qp) (sized_fields : List (Offset × Ty)) (head : TupleHeadLayout) (unsizedTy : Ty)
    (headVals : List MrValue) (TailPred : MrPlace → DFrac → IProp GF)
    [htail : ∀ tp, Fractional (PROP := IProp GF) (fun r => TailPred tp (.own r))] :
    AsFractional (PROP := IProp GF)
      (live_dst_tuple_pts T env p (.own q) sized_fields head unsizedTy headVals TailPred) ioΦ
      (fun r => live_dst_tuple_pts T env p (.own r) sized_fields head unsizedTy headVals TailPred) ioq q where
  as_fractional := .rfl
  as_fractional_fractional := live_dst_tuple_pts_fractional env p sized_fields head unsizedTy headVals TailPred

private theorem bigSepL2_live_place_pts_persist (env : GlobalEnv (BasicMem T)) (p : MrPlace) (dq : DFrac) :
    ∀ (fields : List (Offset × Ty)) (vals : List MrValue),
      ⊢@{IProp GF}
        ([∗list] f; v ∈ fields; vals, live_place_pts T env (placeOffset p f.1) dq v f.2) ==∗
        ([∗list] f; v ∈ fields; vals, live_place_pts T env (placeOffset p f.1) .discard v f.2)
  | [], [] => by iintro _; imodintro; iapply (BigSepL2.bigSepL2_nil (PROP := IProp GF)).mpr; itrivial
  | [], _ :: _ => by iintro H; icases BigSepL2.bigSepL2_nil_inv_left $$ H with %hf; cases hf
  | _ :: _, [] => by iintro H; icases BigSepL2.bigSepL2_nil_inv_right $$ H with %hf; cases hf
  | f :: fs, v :: vs => by
    iintro H
    icases BigSepL2.bigSepL2_cons.mp $$ H with ⟨H0, Hr⟩
    imod live_place_pts_persist env (placeOffset p f.1) dq v f.2 $$ H0 with H0'
    imod bigSepL2_live_place_pts_persist env p dq fs vs $$ Hr with Hr'
    imodintro
    iapply BigSepL2.bigSepL2_cons.mpr; iframe H0' Hr'

omit [Target T] in
private theorem bigSepL_live_pad_persist (id : AllocId) (off : Offset) (dq : DFrac) :
    ∀ (gs : List (Offset × Size)),
      ⊢@{IProp GF}
        ([∗list] g ∈ gs, ∃ pad_bs : List ByteVal, ⌜pad_bs.length = g.2.bytesNat⌝ ∗
          live_slice_pts (T := T) id ⟨off.bytesNat + g.1.bytesNat⟩ dq pad_bs) ==∗
        ([∗list] g ∈ gs, ∃ pad_bs : List ByteVal, ⌜pad_bs.length = g.2.bytesNat⌝ ∗
          live_slice_pts (T := T) id ⟨off.bytesNat + g.1.bytesNat⟩ .discard pad_bs)
  | [] => by iintro _; imodintro; iapply (BigSepL.bigSepL_nil (PROP := IProp GF)).mpr; itrivial
  | g :: gs => by
    iintro H
    icases (BigSepL.bigSepL_cons (PROP := IProp GF)).mp $$ H with ⟨⟨%pbs, %hlen, Hsl⟩, Hr⟩
    imod live_slice_pts_persist id ⟨off.bytesNat + g.1.bytesNat⟩ dq pbs $$ Hsl with Hsl'
    imod bigSepL_live_pad_persist id off dq gs $$ Hr with Hr'
    imodintro
    iapply (BigSepL.bigSepL_cons (PROP := IProp GF)).mpr
    isplitl [Hsl']
    · iexists pbs; isplitr; · ipureintro; exact hlen
      iexact Hsl'
    · iexact Hr'

theorem live_dst_tuple_pts_persist (env : GlobalEnv (BasicMem T)) (p : MrPlace) (dq : DFrac)
    (sized_fields : List (Offset × Ty)) (head : TupleHeadLayout) (unsizedTy : Ty)
    (headVals : List MrValue) (TailPred : MrPlace → DFrac → IProp GF)
    (htail_persist : ∀ tp, ⊢@{IProp GF} TailPred tp dq ==∗ TailPred tp .discard) :
    ⊢@{IProp GF}
      live_dst_tuple_pts T env p dq sized_fields head unsizedTy headVals TailPred ==∗
      live_dst_tuple_pts T env p .discard sized_fields head unsizedTy headVals TailPred := by
  unfold live_dst_tuple_pts
  iintro ⟨%id, %off, %tl, %tsz, %tal, %hp, #Hm, Hf, Hg, Ht⟩
  imod bigSepL2_live_place_pts_persist env p dq sized_fields headVals $$ Hf with Hf'
  imod bigSepL_live_pad_persist id off dq (dstTuplePaddingGaps T head tsz tal sized_fields) $$ Hg with Hg'
  imod htail_persist (dstTailPlace p (head.tailOffset tal)) $$ Ht with Ht'
  imodintro
  iexists id, off, tl, tsz, tal
  isplitr; · ipureintro; exact hp
  isplitr; · iexact Hm
  iframe Hf' Hg' Ht'

theorem live_dst_tuple_pts_dup_dfrac (env : GlobalEnv (BasicMem T)) (p : MrPlace)
    (sized_fields : List (Offset × Ty)) (head : TupleHeadLayout) (unsizedTy : Ty)
    (headVals : List MrValue) (TailPred : MrPlace → DFrac → IProp GF)
    [∀ tp, Persistent (PROP := IProp GF) (TailPred tp .discard)] :
    live_dst_tuple_pts T env p .discard sized_fields head unsizedTy headVals TailPred ⊢@{IProp GF}
      live_dst_tuple_pts T env p .discard sized_fields head unsizedTy headVals TailPred ∗
      live_dst_tuple_pts T env p .discard sized_fields head unsizedTy headVals TailPred := by
  iintro #H; isplitr <;> iexact H

private theorem bigSepL2_live_place_pts_agree (env : GlobalEnv (BasicMem T)) (p : MrPlace)
    (dq1 dq2 : DFrac) :
    ∀ (fields : List (Offset × Ty)) (vals1 vals2 : List MrValue),
      ⊢@{IProp GF}
        ([∗list] f; v ∈ fields; vals1, live_place_pts T env (placeOffset p f.1) dq1 v f.2) -∗
        ([∗list] f; v ∈ fields; vals2, live_place_pts T env (placeOffset p f.1) dq2 v f.2) -∗
        ⌜vals1 = vals2⌝
  | [], [], [] => by iintro _ _; ipureintro; rfl
  | [], _ :: _, _ => by iintro H _; icases BigSepL2.bigSepL2_nil_inv_left $$ H with %hf; cases hf
  | [], _, _ :: _ => by iintro _ H; icases BigSepL2.bigSepL2_nil_inv_left $$ H with %hf; cases hf
  | _ :: _, [], _ => by iintro H _; icases BigSepL2.bigSepL2_nil_inv_right $$ H with %hf; cases hf
  | _ :: _, _, [] => by iintro _ H; icases BigSepL2.bigSepL2_nil_inv_right $$ H with %hf; cases hf
  | f :: fs, v1 :: vs1, v2 :: vs2 => by
    iintro H1 H2
    icases BigSepL2.bigSepL2_cons.mp $$ H1 with ⟨H01, Hr1⟩
    icases BigSepL2.bigSepL2_cons.mp $$ H2 with ⟨H02, Hr2⟩
    ihave %hv := live_place_pts_agree env (placeOffset p f.1) dq1 dq2 v1 v2 f.2 $$ H01 H02
    ihave %hvs := bigSepL2_live_place_pts_agree env p dq1 dq2 fs vs1 vs2 $$ Hr1 Hr2
    ipureintro; subst hv hvs; rfl

theorem live_dst_tuple_pts_agree_head (env : GlobalEnv (BasicMem T)) (p : MrPlace)
    (dq1 dq2 : DFrac) (sized_fields : List (Offset × Ty)) (head : TupleHeadLayout) (unsizedTy : Ty)
    (headVals1 headVals2 : List MrValue)
    (TailPred1 TailPred2 : MrPlace → DFrac → IProp GF) :
    ⊢@{IProp GF}
      live_dst_tuple_pts T env p dq1 sized_fields head unsizedTy headVals1 TailPred1 -∗
      live_dst_tuple_pts T env p dq2 sized_fields head unsizedTy headVals2 TailPred2 -∗
      ⌜headVals1 = headVals2⌝ := by
  unfold live_dst_tuple_pts
  iintro ⟨%_, %_, %_, %_, %_, _, _, Hf1, _, _⟩ ⟨%_, %_, %_, %_, %_, _, _, Hf2, _, _⟩
  iapply (bigSepL2_live_place_pts_agree (GF := GF) env p dq1 dq2 sized_fields headVals1 headVals2) $$ Hf1 Hf2

private theorem bigSepL2_live_place_pts_to_place_pts (env : GlobalEnv (BasicMem T)) (p : MrPlace)
    (dq : DFrac) :
    ∀ (fields : List (Offset × Ty)) (vals : List MrValue),
      ([∗list] f; v ∈ fields; vals, live_place_pts T env (placeOffset p f.1) dq v f.2) ⊢@{IProp GF}
      ([∗list] f; v ∈ fields; vals, place_pts T env (placeOffset p f.1) dq v f.2)
  | [], [] => by iintro _; iapply (BigSepL2.bigSepL2_nil (PROP := IProp GF)).mpr; itrivial
  | [], _ :: _ => by iintro H; icases BigSepL2.bigSepL2_nil_inv_left $$ H with %hf; cases hf
  | _ :: _, [] => by iintro H; icases BigSepL2.bigSepL2_nil_inv_right $$ H with %hf; cases hf
  | f :: fs, v :: vs => by
    iintro H
    icases BigSepL2.bigSepL2_cons.mp $$ H with ⟨H0, Hr⟩
    iapply BigSepL2.bigSepL2_cons.mpr
    isplitl [H0]; · iapply live_place_pts_to_place_pts; iexact H0
    iapply (bigSepL2_live_place_pts_to_place_pts env p dq fs vs); iexact Hr

omit [Target T] in
private theorem bigSepL_live_pad_to_raw (id : AllocId) (off : Offset) (dq : DFrac) :
    ∀ (gs : List (Offset × Size)),
      ([∗list] g ∈ gs, ∃ pad_bs : List ByteVal, ⌜pad_bs.length = g.2.bytesNat⌝ ∗
        live_slice_pts (T := T) id ⟨off.bytesNat + g.1.bytesNat⟩ dq pad_bs) ⊢@{IProp GF}
      ([∗list] g ∈ gs, ∃ pad_bs : List ByteVal, ⌜pad_bs.length = g.2.bytesNat⌝ ∗
        alloc_slice_pts (T := T) id ⟨off.bytesNat + g.1.bytesNat⟩ dq pad_bs)
  | [] => by iintro _; iapply (BigSepL.bigSepL_nil (PROP := IProp GF)).mpr; itrivial
  | g :: gs => by
    iintro H
    icases (BigSepL.bigSepL_cons (PROP := IProp GF)).mp $$ H with ⟨⟨%pbs, %hlen, Hsl⟩, Hr⟩
    iapply (BigSepL.bigSepL_cons (PROP := IProp GF)).mpr
    isplitl [Hsl]
    · iexists pbs; isplitr; · ipureintro; exact hlen
      iapply live_slice_pts_to_raw; iexact Hsl
    · iapply (bigSepL_live_pad_to_raw id off dq gs); iexact Hr

/-- Transform the tail predicate inside `live_dst_tuple_pts`. -/
theorem live_dst_tuple_pts_mono_tail (env : GlobalEnv (BasicMem T)) (p : MrPlace) (dq : DFrac)
    (sized_fields : List (Offset × Ty)) (head : TupleHeadLayout) (unsizedTy : Ty)
    (headVals : List MrValue) (TailPred1 TailPred2 : MrPlace → DFrac → IProp GF)
    (htail : ∀ tp, TailPred1 tp dq ⊢@{IProp GF} TailPred2 tp dq) :
    live_dst_tuple_pts T env p dq sized_fields head unsizedTy headVals TailPred1 ⊢@{IProp GF}
      live_dst_tuple_pts T env p dq sized_fields head unsizedTy headVals TailPred2 := by
  unfold live_dst_tuple_pts
  iintro ⟨%id, %off, %tl, %tsz, %tal, %hp, #Hm, Hf, Hg, Ht⟩
  iexists id, off, tl, tsz, tal
  isplitr; · ipureintro; exact hp
  isplitr; · iexact Hm
  isplitl [Hf]; · iexact Hf
  isplitl [Hg]; · iexact Hg
  iapply htail; iexact Ht

/-- Forget proportional `alloc_alive` from `live_dst_tuple_pts`, yielding `LLBC.IrisExt.dst_tuple_pts`
    (with optional tail weakening). -/
theorem live_dst_tuple_pts_to_dst_tuple_pts (env : GlobalEnv (BasicMem T)) (p : MrPlace) (dq : DFrac)
    (sized_fields : List (Offset × Ty)) (head : TupleHeadLayout) (unsizedTy : Ty)
    (headVals : List MrValue) (TailPred1 TailPred2 : MrPlace → DFrac → IProp GF)
    (htail : ∀ tp, TailPred1 tp dq ⊢@{IProp GF} TailPred2 tp dq) :
    live_dst_tuple_pts T env p dq sized_fields head unsizedTy headVals TailPred1 ⊢@{IProp GF}
      dst_tuple_pts T env p dq sized_fields head unsizedTy headVals TailPred2 := by
  unfold live_dst_tuple_pts dst_tuple_pts
  iintro ⟨%id, %off, %tl, %tsz, %tal, %hp, #Hm, Hf, Hg, Ht⟩
  iexists id, off, tl, tsz, tal
  isplitr; · ipureintro; exact hp
  isplitr; · iexact Hm
  isplitl [Hf]; · iapply (bigSepL2_live_place_pts_to_place_pts env p dq sized_fields headVals); iexact Hf
  isplitl [Hg]; · iapply (bigSepL_live_pad_to_raw id off dq); iexact Hg
  iapply htail; iexact Ht

/-- Forget proportional `alloc_alive` from `live_dst_tuple_pts`, keeping the same `TailPred`. -/
theorem live_dst_tuple_pts_to_raw (env : GlobalEnv (BasicMem T)) (p : MrPlace) (dq : DFrac)
    (sized_fields : List (Offset × Ty)) (head : TupleHeadLayout) (unsizedTy : Ty)
    (headVals : List MrValue) (TailPred : MrPlace → DFrac → IProp GF) :
    live_dst_tuple_pts T env p dq sized_fields head unsizedTy headVals TailPred ⊢@{IProp GF}
      dst_tuple_pts T env p dq sized_fields head unsizedTy headVals TailPred :=
  live_dst_tuple_pts_to_dst_tuple_pts env p dq sized_fields head unsizedTy headVals TailPred TailPred
    (fun _ => .rfl)

/-- Upgrade `live_dst_tuple_pts_raw` into `live_dst_tuple_pts` given decoded & valid head field values
    and a tail conversion from `live_dst_place_pts_raw` to `TailPred`. -/
theorem live_dst_tuple_pts_of_raw (env : GlobalEnv (BasicMem T)) (p : MrPlace) (dq : DFrac)
    (bs : SpecList ByteVal) (sized_fields : List (Offset × Ty)) (head : TupleHeadLayout)
    (unsizedTy : Ty) (headVals : List MrValue) (TailPred : MrPlace → DFrac → IProp GF)
    (hwf : (Ty.Tuple sized_fields head (some unsizedTy)).Wf T env.prog)
    (haligned : ∀ f ∈ sized_fields, ∀ fsz fal, f.2.layout? T = some (.Sized fsz fal) →
      fal.isAligned (p.ptr.thin_pointer.addr + f.1.bytes) = true)
    (htail_aligned : ∀ tailLay tailSize tailAlign,
      unsizedTy.layout? T = some tailLay →
      env.computeSize tailLay p.ptr.metadata = .ret tailSize →
      env.computeAlign tailLay p.ptr.metadata = .ret tailAlign →
      tailAlign.isAligned (p.ptr.thin_pointer.addr + (head.tailOffset tailAlign).bytes) = true)
    (hlen : headVals.length = sized_fields.length)
    (hdec_fields : ∀ (k : Nat) (f : Offset × Ty) (v : MrValue) (fsz : Size) (fal : Align),
      sized_fields[k]? = some f → headVals[k]? = some v → f.2.layout? T = some (.Sized fsz fal) →
      OptionT.run (f.2.decode T (subsliceBytes bs f.1.bytesNat fsz.bytesNat)) = ITree.ret (some v))
    (htail_conv : ∀ (tailLay : LayoutStrategy) (tailSize : Size) (tailAlign : Align),
      unsizedTy.layout? T = some tailLay →
      env.computeSize tailLay p.ptr.metadata = .ret tailSize →
      env.computeAlign tailLay p.ptr.metadata = .ret tailAlign →
      live_dst_place_pts_raw T env (dstTailPlace p (head.tailOffset tailAlign)) dq
        (subsliceBytes bs (head.tailOffset tailAlign).bytesNat tailSize.bytesNat) unsizedTy ⊢@{IProp GF}
      TailPred (dstTailPlace p (head.tailOffset tailAlign)) dq) :
    ⊢@{IProp GF}
      live_dst_tuple_pts_raw T env p dq bs sized_fields head unsizedTy -∗
      ([∗list] f; v ∈ sized_fields; headVals, val_valid T env v f.2) -∗
      live_dst_tuple_pts T env p dq sized_fields head unsizedTy headVals TailPred := by
  iintro Hraw Hvalids
  icases (live_dst_tuple_pts_raw_split env p dq bs sized_fields head unsizedTy hwf haligned htail_aligned).mp $$ Hraw with
    ⟨%id, %off, %tailLay, %tailSize, %tailAlign, ⟨%htl, %hts, %hta, %hlen_bs⟩, #Hm, Hfields, Hgaps, Htail⟩
  have hfields_pts : ∀ (l1 : List (Offset × Ty)) (l2 : List MrValue),
      l2.length = l1.length →
      (∀ (k : Nat) (f : Offset × Ty) (v : MrValue) (fsz : Size) (fal : Align),
        l1[k]? = some f → l2[k]? = some v → f.2.layout? T = some (.Sized fsz fal) →
        OptionT.run (f.2.decode T (subsliceBytes bs f.1.bytesNat fsz.bytesNat)) = ITree.ret (some v)) →
      ⊢@{IProp GF}
        ([∗list] f ∈ l1, ∃ fsz fal, ⌜f.2.layout? T = some (.Sized fsz fal)⌝ ∗
          live_place_pts_raw T env (placeOffset p f.1) dq
            (subsliceBytes bs f.1.bytesNat fsz.bytesNat) f.2) -∗
        ([∗list] f; v ∈ l1; l2, val_valid T env v f.2) -∗
        ([∗list] f; v ∈ l1; l2, live_place_pts T env (placeOffset p f.1) dq v f.2) := by
    intro l1 l2 hl hdec
    induction l1 generalizing l2 with
    | nil =>
      cases l2 with
      | nil => iintro _ _; iapply (BigSepL2.bigSepL2_nil).mpr; itrivial
      | cons _ _ => simp at hl
    | cons f fs ih =>
      cases l2 with
      | nil => simp at hl
      | cons v vs =>
        have hih := ih vs (by simpa using hl)
          (fun k g w gsz gal h1 h2 h3 => hdec (k + 1) g w gsz gal h1 h2 h3)
        iintro Hfr Hvr
        icases (BigSepL.bigSepL_cons (PROP := IProp GF)).mp $$ Hfr with ⟨⟨%fsz, %fal, %hfl, Hf0⟩, Hfrest⟩
        icases (BigSepL2.bigSepL2_cons).mp $$ Hvr with ⟨Hv0, Hvrest⟩
        have hdec0 := hdec 0 f v fsz fal rfl rfl hfl
        ihave Hpts0 := live_place_pts_of_decode (GF := GF) env (placeOffset p f.1) dq v
          (subsliceBytes bs f.1.bytesNat fsz.bytesNat) f.2 hdec0 $$ Hf0 Hv0
        iapply (BigSepL2.bigSepL2_cons).mpr
        isplitl [Hpts0]; · iexact Hpts0
        iapply hih $$ Hfrest Hvrest
  have hgaps_ex : ∀ (gs : List (Offset × Size)),
      (∀ g ∈ gs, g.1.raw + g.2.raw ≤ bs.length) →
      ([∗list] g ∈ gs, live_slice_pts (T := T) id ⟨off.bytesNat + g.1.bytesNat⟩ dq
          (subsliceBytes bs g.1.bytesNat g.2.bytesNat)) ⊢@{IProp GF}
        ([∗list] g ∈ gs, ∃ pad_bs : List ByteVal, ⌜pad_bs.length = g.2.bytesNat⌝ ∗
          live_slice_pts (T := T) id ⟨off.bytesNat + g.1.bytesNat⟩ dq pad_bs) := by
    intro gs hgs
    induction gs with
    | nil => iintro _; iapply (BigSepL.bigSepL_nil (PROP := IProp GF)).mpr; itrivial
    | cons g rest ihg =>
      have hgb := hgs g (by simp)
      have hlen_g : (subsliceBytes bs g.1.bytesNat g.2.bytesNat).length = g.2.bytesNat :=
        subsliceBytes_length bs g.1.bytesNat g.2.bytesNat (by simpa [Size.bytesNat] using hgb)
      iintro H
      icases (BigSepL.bigSepL_cons (PROP := IProp GF)).mp $$ H with ⟨H0, Hr⟩
      iapply (BigSepL.bigSepL_cons (PROP := IProp GF)).mpr
      isplitl [H0]
      · iexists (subsliceBytes bs g.1.bytesNat g.2.bytesNat)
        isplitr; · ipureintro; exact hlen_g
        iexact H0
      · iapply (ihg fun x hx => hgs x (List.mem_cons_of_mem _ hx)) $$ Hr
  obtain ⟨hiv_b, hiv_pw⟩ := dstTupleIntervals_wf_props_live env.prog sized_fields head unsizedTy
    tailSize tailAlign hwf
  have hg_b : ∀ g ∈ dstTuplePaddingGaps T head tailSize tailAlign sized_fields,
      g.1.raw + g.2.raw ≤ bs.length := by
    intro g hg
    have hb := (complementGaps_mem_bounded (head.fullSizeAndAlign tailSize tailAlign).1
      (dstTupleIntervals T head tailSize tailAlign sized_fields) hiv_b hiv_pw g hg).1
    rw [hlen_bs]; exact hb
  ihave Hfields_pts := hfields_pts sized_fields headVals hlen hdec_fields $$ Hfields Hvalids
  ihave Hgaps_ex := hgaps_ex (dstTuplePaddingGaps T head tailSize tailAlign sized_fields) hg_b $$ Hgaps
  ihave Htail' := htail_conv tailLay tailSize tailAlign htl hts hta $$ Htail
  unfold live_dst_tuple_pts
  iexists id, off, tailLay, tailSize, tailAlign
  isplitr; · ipureintro; exact ⟨htl, hts, hta, hlen⟩
  isplitr; · iexact Hm
  isplitl [Hfields_pts]; · iexact Hfields_pts
  isplitl [Hgaps_ex]; · iexact Hgaps_ex
  iexact Htail'

/-- Bi-entailment splitting/recombining `live_dst_tuple_pts` into its components:
    `dst_place_meta`, sized head field `live_place_pts`, padding `live_slice_pts`, and `TailPred`. -/
theorem live_dst_tuple_pts_split_components (env : GlobalEnv (BasicMem T)) (p : MrPlace) (dq : DFrac)
    (sized_fields : List (Offset × Ty)) (head : TupleHeadLayout) (unsizedTy : Ty)
    (headVals : List MrValue) (TailPred : MrPlace → DFrac → IProp GF) :
    live_dst_tuple_pts T env p dq sized_fields head unsizedTy headVals TailPred ⊣⊢@{IProp GF}
      ∃ id off tailLay tailSize tailAlign,
        ⌜unsizedTy.layout? T = some tailLay ∧
          env.computeSize tailLay p.ptr.metadata = .ret tailSize ∧
          env.computeAlign tailLay p.ptr.metadata = .ret tailAlign ∧
          headVals.length = sized_fields.length⌝ ∗
        dst_place_meta T env p (.Tuple sized_fields head (some unsizedTy)) id off ∗
        ([∗list] f; v ∈ sized_fields; headVals, live_place_pts T env (placeOffset p f.1) dq v f.2) ∗
        ([∗list] g ∈ dstTuplePaddingGaps T head tailSize tailAlign sized_fields,
          ∃ pad_bs : List ByteVal, ⌜pad_bs.length = g.2.bytesNat⌝ ∗
            live_slice_pts (T := T) id ⟨off.bytesNat + g.1.bytesNat⟩ dq pad_bs) ∗
        TailPred (dstTailPlace p (head.tailOffset tailAlign)) dq := by
  unfold live_dst_tuple_pts; exact .rfl

/-- Single sized head-field read accessor for `live_dst_tuple_pts`, focusing on field `k`
    (`sized_fields[k]? = some f`, `headVals[k]? = some v_k`) and recombining. -/
theorem live_dst_tuple_pts_head_field_acc_read (env : GlobalEnv (BasicMem T)) (p : MrPlace) (dq : DFrac)
    (sized_fields : List (Offset × Ty)) (head : TupleHeadLayout) (unsizedTy : Ty)
    (headVals : List MrValue) (TailPred : MrPlace → DFrac → IProp GF)
    (k : Nat) (f : Offset × Ty) (v_k : MrValue)
    (hf : sized_fields[k]? = some f) (hv : headVals[k]? = some v_k) :
    live_dst_tuple_pts T env p dq sized_fields head unsizedTy headVals TailPred ⊢@{IProp GF}
      live_place_pts T env (placeOffset p f.1) dq v_k f.2 ∗
      (live_place_pts T env (placeOffset p f.1) dq v_k f.2 -∗
        live_dst_tuple_pts T env p dq sized_fields head unsizedTy headVals TailPred) := by
  iintro Htup
  unfold live_dst_tuple_pts
  icases Htup with ⟨%id, %off, %tl, %tsz, %tal, %hp, #Hm, Hfields, Hgaps, Htail⟩
  icases BigSepL2.bigSepL2_lookup_acc hf hv $$ Hfields with ⟨Hf_k, Hclose⟩
  isplitl [Hf_k]; · iexact Hf_k
  iintro Hf_k'
  ihave Hfields' := Hclose $$ Hf_k'
  iexists id, off, tl, tsz, tal
  isplitr; · ipureintro; exact hp
  isplitr; · iexact Hm
  iframe Hfields' Hgaps Htail

/-- Single sized head-field write accessor for `live_dst_tuple_pts`, focusing on field `k`
    and allowing replacement with any `v_k'` (updating `headVals.set k v_k'`). -/
theorem live_dst_tuple_pts_head_field_acc_write (env : GlobalEnv (BasicMem T)) (p : MrPlace) (dq : DFrac)
    (sized_fields : List (Offset × Ty)) (head : TupleHeadLayout) (unsizedTy : Ty)
    (headVals : List MrValue) (TailPred : MrPlace → DFrac → IProp GF)
    (k : Nat) (f : Offset × Ty) (v_k : MrValue)
    (hf : sized_fields[k]? = some f) (hv : headVals[k]? = some v_k) :
    live_dst_tuple_pts T env p dq sized_fields head unsizedTy headVals TailPred ⊢@{IProp GF}
      live_place_pts T env (placeOffset p f.1) dq v_k f.2 ∗
      (∀ v_k' : MrValue,
        live_place_pts T env (placeOffset p f.1) dq v_k' f.2 -∗
        live_dst_tuple_pts T env p dq sized_fields head unsizedTy (headVals.set k v_k') TailPred) := by
  obtain ⟨hk_f, hget_f⟩ := List.getElem?_eq_some_iff.mp hf
  have hset_f : sized_fields.set k f = sized_fields := by
    rw [← hget_f]; exact List.set_getElem_self hk_f
  iintro Htup
  unfold live_dst_tuple_pts
  icases Htup with ⟨%id, %off, %tl, %tsz, %tal, %hp, #Hm, Hfields, Hgaps, Htail⟩
  icases BigSepL2.bigSepL2_insert_acc hf hv $$ Hfields with ⟨Hf_k, Hclose⟩
  isplitl [Hf_k]; · iexact Hf_k
  iintro %v_k' Hf_k'
  ihave Hfields' := Hclose $$ %f %v_k' Hf_k'
  iexists id, off, tl, tsz, tal
  isplitr; · ipureintro; exact ⟨hp.1, hp.2.1, hp.2.2.1, by rw [List.length_set]; exact hp.2.2.2⟩
  isplitr; · iexact Hm
  isplitl [Hfields']
  · iapply (show ([∗list] f_1; v ∈ sized_fields.set k f; headVals.set k v_k',
        live_place_pts T env (placeOffset p f_1.1) dq v f_1.2) ⊢@{IProp GF}
      ([∗list] f_1; v ∈ sized_fields; headVals.set k v_k',
        live_place_pts T env (placeOffset p f_1.1) dq v f_1.2) from by rw [hset_f])
    iexact Hfields'
  · iframe Hgaps Htail

/-- Unsized tail accessor for `live_dst_tuple_pts`, focusing on `TailPred` at
    `dstTailPlace p (head.tailOffset tailAlign)` and recombining with any updated tail predicate
    `TailPred'`. -/
theorem live_dst_tuple_pts_tail_acc (env : GlobalEnv (BasicMem T)) (p : MrPlace) (dq : DFrac)
    (sized_fields : List (Offset × Ty)) (head : TupleHeadLayout) (unsizedTy : Ty)
    (headVals : List MrValue) (TailPred : MrPlace → DFrac → IProp GF) :
    live_dst_tuple_pts T env p dq sized_fields head unsizedTy headVals TailPred ⊢@{IProp GF}
      ∃ tailAlign : Align,
        TailPred (dstTailPlace p (head.tailOffset tailAlign)) dq ∗
        (∀ TailPred' : MrPlace → DFrac → IProp GF,
          TailPred' (dstTailPlace p (head.tailOffset tailAlign)) dq -∗
          live_dst_tuple_pts T env p dq sized_fields head unsizedTy headVals TailPred') := by
  unfold live_dst_tuple_pts
  iintro ⟨%id, %off, %tl, %tsz, %tal, %hp, #Hm, Hf, Hg, Ht⟩
  iexists tal
  isplitl [Ht]; · iexact Ht
  iintro %TailPred' Ht'
  iexists id, off, tl, tsz, tal
  isplitr; · ipureintro; exact hp
  isplitr; · iexact Hm
  iframe Hf Hg Ht'

/-- Unsized tail accessor for `live_dst_tuple_pts` exporting `tailLay`, `tailSize`, and
    `tailAlign`, focusing on `TailPred` at `dstTailPlace p (head.tailOffset tailAlign)` and
    recombining with any updated tail predicate `TailPred'`. -/
theorem live_dst_tuple_pts_tail_acc_eq (env : GlobalEnv (BasicMem T)) (p : MrPlace) (dq : DFrac)
    (sized_fields : List (Offset × Ty)) (head : TupleHeadLayout) (unsizedTy : Ty)
    (headVals : List MrValue) (TailPred : MrPlace → DFrac → IProp GF) :
    live_dst_tuple_pts T env p dq sized_fields head unsizedTy headVals TailPred ⊢@{IProp GF}
      ∃ (tailLay : LayoutStrategy) (tailSize : Size) (tailAlign : Align),
        ⌜unsizedTy.layout? T = some tailLay ∧
          env.computeSize tailLay p.ptr.metadata = .ret tailSize ∧
          env.computeAlign tailLay p.ptr.metadata = .ret tailAlign⌝ ∗
        TailPred (dstTailPlace p (head.tailOffset tailAlign)) dq ∗
        (∀ TailPred' : MrPlace → DFrac → IProp GF,
          TailPred' (dstTailPlace p (head.tailOffset tailAlign)) dq -∗
          live_dst_tuple_pts T env p dq sized_fields head unsizedTy headVals TailPred') := by
  unfold live_dst_tuple_pts
  iintro ⟨%id, %off, %tl, %tsz, %tal, %hp, #Hm, Hf, Hg, Ht⟩
  iexists tl, tsz, tal
  isplitr; · ipureintro; exact ⟨hp.1, hp.2.1, hp.2.2.1⟩
  isplitl [Ht]; · iexact Ht
  iintro %TailPred' Ht'
  iexists id, off, tl, tsz, tal
  isplitr; · ipureintro; exact hp
  isplitr; · iexact Hm
  iframe Hf Hg Ht'

/-- Specialized split & recombine bi-entailment for a slice-tailed DST tuple
    `.Tuple sized_fields head (some (.Slice elem))` into `dst_place_meta`, sized head field
    `live_place_pts`, padding `live_slice_pts`, and tail `live_typed_slice_pts`. -/
theorem live_dst_tuple_pts_slice_split (env : GlobalEnv (BasicMem T)) (p : MrPlace) (dq : DFrac)
    (sized_fields : List (Offset × Ty)) (head : TupleHeadLayout) (elem : Ty)
    (headVals : List MrValue) (tailVals : List MrValue) (elemSz : Size) (elemAl : Align)
    (helay : elem.layout? T = some (.Sized elemSz elemAl))
    (hmeta : p.ptr.metadata = some (.ElementCount (Int.ofNat tailVals.length))) :
    live_dst_tuple_pts T env p dq sized_fields head (.Slice elem) headVals
        (fun tp dq' => live_typed_slice_pts T env tp dq' tailVals elem) ⊣⊢@{IProp GF}
      ∃ id off,
        ⌜headVals.length = sized_fields.length⌝ ∗
        dst_place_meta T env p (.Tuple sized_fields head (some (.Slice elem))) id off ∗
        ([∗list] f; v ∈ sized_fields; headVals, live_place_pts T env (placeOffset p f.1) dq v f.2) ∗
        ([∗list] g ∈ dstTuplePaddingGaps T head ⟨elemSz.bytesNat * tailVals.length⟩ elemAl sized_fields,
          ∃ pad_bs : List ByteVal, ⌜pad_bs.length = g.2.bytesNat⌝ ∗
            live_slice_pts (T := T) id ⟨off.bytesNat + g.1.bytesNat⟩ dq pad_bs) ∗
        live_typed_slice_pts T env (dstTailPlace p (head.tailOffset elemAl)) dq tailVals elem := by
  have htlay : (Ty.Slice elem).layout? T = some (.Slice elemSz elemAl) := by
    unfold Ty.layout?; rw [helay]
  have hmul : elemSz.mulM (Int.ofNat tailVals.length) = .ret ⟨elemSz.bytesNat * tailVals.length⟩ := by
    unfold Size.mulM Size.fromBytes
    have hnn : ¬ (elemSz.bytes * Int.ofNat tailVals.length < 0) :=
      Int.not_lt.mpr (Int.mul_nonneg (Int.natCast_nonneg _) (Int.natCast_nonneg _))
    simp only [hnn, ↓reduceIte, Option.unwrapM, Pure.pure]
    change ITree.ret ({ raw := (elemSz.bytes * Int.ofNat tailVals.length).toNat } : Size) = _
    congr 1
  have hcsz : env.computeSize (.Slice elemSz elemAl) p.ptr.metadata =
      .ret ⟨elemSz.bytesNat * tailVals.length⟩ := by
    rw [hmeta]; unfold GlobalEnv.computeSize LayoutStrategy.computeSizeAndAlign
    dsimp only; rw [hmul]; rfl
  have hcal : env.computeAlign (.Slice elemSz elemAl) p.ptr.metadata = .ret elemAl := by
    rw [hmeta]; unfold GlobalEnv.computeAlign LayoutStrategy.computeSizeAndAlign
    dsimp only; rw [hmul]; rfl
  unfold live_dst_tuple_pts
  isplit
  · iintro ⟨%id, %off, %tl, %tsz, %tal, ⟨%htl, %hts, %hta, %hlen⟩, #Hm, Hf, Hg, Ht⟩
    have htl_eq : tl = .Slice elemSz elemAl := Option.some.inj (htl.symm.trans htlay)
    subst htl_eq
    have hts_eq : tsz = ⟨elemSz.bytesNat * tailVals.length⟩ := Specr.ITree.ret.inj (hts.symm.trans hcsz)
    subst hts_eq
    have hta_eq : tal = elemAl := Specr.ITree.ret.inj (hta.symm.trans hcal)
    subst hta_eq
    iexists id, off
    isplitr; · ipureintro; exact hlen
    isplitr; · iexact Hm
    iframe Hf Hg Ht
  · iintro ⟨%id, %off, %hlen, #Hm, Hf, Hg, Ht⟩
    iexists id, off, (.Slice elemSz elemAl), ⟨elemSz.bytesNat * tailVals.length⟩, elemAl
    isplitr; · ipureintro; exact ⟨htlay, hcsz, hcal, hlen⟩
    isplitr; · iexact Hm
    iframe Hf Hg Ht

/-- Specialized split & recombine bi-entailment for a `dyn Trait`-tailed DST tuple
    `.Tuple sized_fields head (some (.TraitObject traitName))` into `dst_place_meta`, sized head
    field `live_place_pts`, padding `live_slice_pts`, and tail `live_trait_object_pts`. -/
theorem live_dst_tuple_pts_trait_object_split (env : GlobalEnv (BasicMem T)) (p : MrPlace)
    (dq : DFrac) (sized_fields : List (Offset × Ty)) (head : TupleHeadLayout)
    (traitName : TraitName) (vtName : VTableName) (vtPtr : ThinPointer (BasicProvenance Unit))
    (vtable : VTable) (concreteTy : Ty) (headVals : List MrValue) (tailVal : MrValue)
    (hmeta : p.ptr.metadata = some (.VTablePointer vtPtr))
    (hfrom : (env.vtableFromPtr vtPtr).run = .ret (.ok vtable)) :
    live_dst_tuple_pts T env p dq sized_fields head (.TraitObject traitName) headVals
        (fun tp dq' => live_trait_object_pts T env tp dq' vtName concreteTy tailVal) ⊣⊢@{IProp GF}
      ∃ id off,
        ⌜headVals.length = sized_fields.length⌝ ∗
        dst_place_meta T env p (.Tuple sized_fields head (some (.TraitObject traitName))) id off ∗
        ([∗list] f; v ∈ sized_fields; headVals, live_place_pts T env (placeOffset p f.1) dq v f.2) ∗
        ([∗list] g ∈ dstTuplePaddingGaps T head vtable.size vtable.align sized_fields,
          ∃ pad_bs : List ByteVal, ⌜pad_bs.length = g.2.bytesNat⌝ ∗
            live_slice_pts (T := T) id ⟨off.bytesNat + g.1.bytesNat⟩ dq pad_bs) ∗
        live_trait_object_pts T env (dstTailPlace p (head.tailOffset vtable.align)) dq
          vtName concreteTy tailVal := by
  have hvtl : env.vtableLookup vtPtr = .ret vtable := vtableLookup_of_vtableFromPtr env vtPtr vtable hfrom
  have htlay : (Ty.TraitObject traitName).layout? T = some (.TraitObject traitName) := rfl
  have hcsz : env.computeSize (.TraitObject traitName) p.ptr.metadata = .ret vtable.size := by
    rw [hmeta]; unfold GlobalEnv.computeSize LayoutStrategy.computeSizeAndAlign
    dsimp only; rw [hvtl]; rfl
  have hcal : env.computeAlign (.TraitObject traitName) p.ptr.metadata = .ret vtable.align := by
    rw [hmeta]; unfold GlobalEnv.computeAlign LayoutStrategy.computeSizeAndAlign
    dsimp only; rw [hvtl]; rfl
  unfold live_dst_tuple_pts
  isplit
  · iintro ⟨%id, %off, %tl, %tsz, %tal, ⟨%htl, %hts, %hta, %hlen⟩, #Hm, Hf, Hg, Ht⟩
    have htl_eq : tl = .TraitObject traitName := Option.some.inj (htl.symm.trans htlay)
    subst htl_eq
    have hts_eq : tsz = vtable.size := Specr.ITree.ret.inj (hts.symm.trans hcsz)
    subst hts_eq
    have hta_eq : tal = vtable.align := Specr.ITree.ret.inj (hta.symm.trans hcal)
    subst hta_eq
    iexists id, off
    isplitr; · ipureintro; exact hlen
    isplitr; · iexact Hm
    iframe Hf Hg Ht
  · iintro ⟨%id, %off, %hlen, #Hm, Hf, Hg, Ht⟩
    iexists id, off, (.TraitObject traitName), vtable.size, vtable.align
    isplitr; · ipureintro; exact ⟨htlay, hcsz, hcal, hlen⟩
    isplitr; · iexact Hm
    iframe Hf Hg Ht

/-- Specialized split & recombine bi-entailment for a nested DST tuple
    `.Tuple sized_fields head (some (.Tuple tailFields tailHead (some tailUnsized)))` into
    `dst_place_meta`, outer sized head fields `live_place_pts`, outer padding `live_slice_pts`,
    and inner `live_dst_tuple_pts`. -/
theorem live_dst_tuple_pts_nested_split (env : GlobalEnv (BasicMem T)) (p : MrPlace) (dq : DFrac)
    (sized_fields : List (Offset × Ty)) (head : TupleHeadLayout)
    (tailFields : List (Offset × Ty)) (tailHead : TupleHeadLayout) (tailUnsized : Ty)
    (headVals tailHeadVals : List MrValue) (NestedTailPred : MrPlace → DFrac → IProp GF)
    (uLay : LayoutStrategy) (uSize : Size) (uAlign : Align)
    (hmeta_some : ∃ metaVal, p.ptr.metadata = some metaVal)
    (hulay : tailUnsized.layout? T = some uLay)
    (husz : env.computeSize uLay p.ptr.metadata = .ret uSize)
    (hual : env.computeAlign uLay p.ptr.metadata = .ret uAlign) :
    let innerSize := (tailHead.fullSizeAndAlign uSize uAlign).1
    let innerAlign := (tailHead.fullSizeAndAlign uSize uAlign).2
    live_dst_tuple_pts T env p dq sized_fields head (.Tuple tailFields tailHead (some tailUnsized)) headVals
        (fun tp dq' => live_dst_tuple_pts T env tp dq' tailFields tailHead tailUnsized tailHeadVals NestedTailPred) ⊣⊢@{IProp GF}
      ∃ id off,
        ⌜headVals.length = sized_fields.length⌝ ∗
        dst_place_meta T env p (.Tuple sized_fields head (some (.Tuple tailFields tailHead (some tailUnsized)))) id off ∗
        ([∗list] f; v ∈ sized_fields; headVals, live_place_pts T env (placeOffset p f.1) dq v f.2) ∗
        ([∗list] g ∈ dstTuplePaddingGaps T head innerSize innerAlign sized_fields,
          ∃ pad_bs : List ByteVal, ⌜pad_bs.length = g.2.bytesNat⌝ ∗
            live_slice_pts (T := T) id ⟨off.bytesNat + g.1.bytesNat⟩ dq pad_bs) ∗
        live_dst_tuple_pts T env (dstTailPlace p (head.tailOffset innerAlign)) dq
          tailFields tailHead tailUnsized tailHeadVals NestedTailPred := by
  intro innerSize innerAlign
  have htlay : (Ty.Tuple tailFields tailHead (some tailUnsized)).layout? T =
      some (.Tuple tailHead uLay) := by
    unfold Ty.layout?; rw [hulay]
  rcases hmeta_some with ⟨metaVal, hmeta⟩
  have hcsa_pair :
      env.computeSize (.Tuple tailHead uLay) p.ptr.metadata = .ret innerSize ∧
      env.computeAlign (.Tuple tailHead uLay) p.ptr.metadata = .ret innerAlign := by
    unfold GlobalEnv.computeSize at husz
    unfold GlobalEnv.computeAlign at hual
    rw [hmeta] at husz hual
    cases hc : uLay.computeSizeAndAlign (some metaVal) env.vtableLookup with
    | ret res =>
      rw [hc] at husz hual
      have h1 : res.1 = uSize := Specr.ITree.ret.inj husz
      have h2 : res.2 = uAlign := Specr.ITree.ret.inj hual
      rcases res with ⟨s, a⟩; dsimp only at h1 h2; subst h1 h2
      constructor <;>
        (first | unfold GlobalEnv.computeSize | unfold GlobalEnv.computeAlign) <;>
        (rw [hmeta]; unfold LayoutStrategy.computeSizeAndAlign; rw [hc]; rfl)
    | vis q k =>
      rw [hc] at husz
      simp only [Bind.bind, Specr.ITree.bind] at husz
      cases husz
  obtain ⟨hcsz, hcal⟩ := hcsa_pair
  unfold live_dst_tuple_pts
  isplit
  · iintro ⟨%id, %off, %tl, %tsz, %tal, ⟨%htl, %hts, %hta, %hlen⟩, #Hm, Hf, Hg, Ht⟩
    have htl_eq : tl = .Tuple tailHead uLay := Option.some.inj (htl.symm.trans htlay)
    subst htl_eq
    have hts_eq : tsz = innerSize := Specr.ITree.ret.inj (hts.symm.trans hcsz)
    subst hts_eq
    have hta_eq : tal = innerAlign := Specr.ITree.ret.inj (hta.symm.trans hcal)
    subst hta_eq
    iexists id, off
    isplitr; · ipureintro; exact hlen
    isplitr; · iexact Hm
    iframe Hf Hg Ht
  · iintro ⟨%id, %off, %hlen, #Hm, Hf, Hg, Ht⟩
    iexists id, off, (.Tuple tailHead uLay), innerSize, innerAlign
    isplitr; · ipureintro; exact ⟨htlay, hcsz, hcal, hlen⟩
    isplitr; · iexact Hm
    iframe Hf Hg Ht

end LiveDstTuplePts

/-! ## Section 4: `live_dst_place_pts_uninit` & DST Drop/Deinit Helpers -/

section LiveDstUninit

variable {T : Type} [Target T] {GF : BundledGFunctors} [G : BasicMemGS T GF]

/-- Live uninitialized/raw byte ownership for any potentially-unsized type `ty`
    (`.Slice`, `.TraitObject`, `.Tuple _ _ (some _)`, or sized types). -/
def live_dst_place_pts_uninit (T : Type) [Target T] {GF : BundledGFunctors} [G : BasicMemGS T GF]
    (env : GlobalEnv (BasicMem T)) (p : MrPlace) (dq : DFrac) (ty : Ty) : IProp GF :=
  iprop(∃ bs, live_dst_place_pts_raw T env p dq bs ty)

instance live_dst_place_pts_uninit_timeless (env : GlobalEnv (BasicMem T)) (p : MrPlace)
    (dq : DFrac) (ty : Ty) :
    Timeless (PROP := IProp GF) (live_dst_place_pts_uninit T env p dq ty) := by
  unfold live_dst_place_pts_uninit; infer_instance

instance live_dst_place_pts_uninit_persistent (env : GlobalEnv (BasicMem T)) (p : MrPlace)
    (ty : Ty) :
    Persistent (PROP := IProp GF) (live_dst_place_pts_uninit T env p .discard ty) := by
  unfold live_dst_place_pts_uninit; infer_instance

theorem live_dst_place_pts_raw_to_uninit (env : GlobalEnv (BasicMem T)) (p : MrPlace) (dq : DFrac)
    (bs : SpecList ByteVal) (ty : Ty) :
    live_dst_place_pts_raw T env p dq bs ty ⊢@{IProp GF}
      live_dst_place_pts_uninit T env p dq ty := by
  unfold live_dst_place_pts_uninit
  iintro Hraw
  iexists bs; iexact Hraw

theorem live_dst_place_pts_uninit_split_dfrac (env : GlobalEnv (BasicMem T)) (p : MrPlace)
    (dq1 dq2 : DFrac) (ty : Ty) :
    live_dst_place_pts_uninit T env p (dq1 • dq2) ty ⊣⊢@{IProp GF}
      live_dst_place_pts_uninit T env p dq1 ty ∗
      live_dst_place_pts_uninit T env p dq2 ty := by
  unfold live_dst_place_pts_uninit
  isplit
  · iintro ⟨%bs, Hraw⟩
    ihave ⟨H1, H2⟩ := (live_dst_place_pts_raw_split_dfrac env p dq1 dq2 bs ty).mp $$ Hraw
    isplitl [H1]; · iexists bs; iexact H1
    · iexists bs; iexact H2
  · iintro ⟨⟨%bs1, H1⟩, ⟨%bs2, H2⟩⟩
    ihave ⟨Hc, _⟩ := live_dst_place_pts_raw_combine env p dq1 dq2 bs1 bs2 ty $$ H1 H2
    iexists bs1; iexact Hc

theorem live_dst_place_pts_uninit_split (env : GlobalEnv (BasicMem T)) (p : MrPlace)
    (q1 q2 : Qp) (ty : Ty) :
    live_dst_place_pts_uninit T env p (.own (q1 + q2)) ty ⊣⊢@{IProp GF}
      live_dst_place_pts_uninit T env p (.own q1) ty ∗
      live_dst_place_pts_uninit T env p (.own q2) ty :=
  live_dst_place_pts_uninit_split_dfrac env p (.own q1) (.own q2) ty

theorem live_dst_place_pts_uninit_combine (env : GlobalEnv (BasicMem T)) (p : MrPlace)
    (dq1 dq2 : DFrac) (ty : Ty) :
    ⊢@{IProp GF} live_dst_place_pts_uninit T env p dq1 ty -∗
      live_dst_place_pts_uninit T env p dq2 ty -∗
      live_dst_place_pts_uninit T env p (dq1 • dq2) ty := by
  unfold live_dst_place_pts_uninit
  iintro ⟨%bs1, H1⟩ ⟨%bs2, H2⟩
  ihave ⟨Hc, _⟩ := live_dst_place_pts_raw_combine env p dq1 dq2 bs1 bs2 ty $$ H1 H2
  iexists bs1; iexact Hc

theorem live_dst_place_pts_uninit_split_qp (env : GlobalEnv (BasicMem T)) (p : MrPlace)
    (q1 q2 : Qp) (ty : Ty) :
    live_dst_place_pts_uninit T env p (.own (q1 + q2)) ty ⊣⊢@{IProp GF}
      live_dst_place_pts_uninit T env p (.own q1) ty ∗
      live_dst_place_pts_uninit T env p (.own q2) ty :=
  live_dst_place_pts_uninit_split_dfrac env p (.own q1) (.own q2) ty

instance live_dst_place_pts_uninit_fractional (env : GlobalEnv (BasicMem T)) (p : MrPlace)
    (ty : Ty) :
    Fractional (PROP := IProp GF) (fun q => live_dst_place_pts_uninit T env p (.own q) ty) where
  fractional q1 q2 := live_dst_place_pts_uninit_split_qp env p q1 q2 ty

instance live_dst_place_pts_uninit_as_fractional {ioΦ ioq} (env : GlobalEnv (BasicMem T))
    (p : MrPlace) (q : Qp) (ty : Ty) :
    AsFractional (PROP := IProp GF) (live_dst_place_pts_uninit T env p (.own q) ty) ioΦ
      (fun r => live_dst_place_pts_uninit T env p (.own r) ty) ioq q where
  as_fractional := .rfl
  as_fractional_fractional := live_dst_place_pts_uninit_fractional env p ty

theorem live_dst_place_pts_uninit_persist (env : GlobalEnv (BasicMem T)) (p : MrPlace)
    (dq : DFrac) (ty : Ty) :
    ⊢@{IProp GF} live_dst_place_pts_uninit T env p dq ty ==∗
      live_dst_place_pts_uninit T env p .discard ty := by
  unfold live_dst_place_pts_uninit
  iintro ⟨%bs, Hraw⟩
  imod live_dst_place_pts_raw_persist env p dq bs ty $$ Hraw with Hraw'
  imodintro
  iexists bs; iexact Hraw'

theorem live_dst_place_pts_uninit_dup_dfrac (env : GlobalEnv (BasicMem T)) (p : MrPlace)
    (ty : Ty) :
    live_dst_place_pts_uninit T env p .discard ty ⊢@{IProp GF}
      live_dst_place_pts_uninit T env p .discard ty ∗
      live_dst_place_pts_uninit T env p .discard ty := by
  iintro #H; isplitr <;> iexact H

theorem live_dst_place_pts_uninit_iff_live_place_pts_uninit (env : GlobalEnv (BasicMem T))
    (p : MrPlace) (dq : DFrac) (ty : Ty) (sz : Size) (al : Align)
    (hmeta : p.ptr.metadata = none) (hlay : ty.layout? T = some (.Sized sz al)) :
    live_dst_place_pts_uninit T env p dq ty ⊣⊢@{IProp GF}
      live_place_pts_uninit T env p dq ty := by
  unfold live_dst_place_pts_uninit live_place_pts_uninit
  have hiff := live_dst_place_pts_raw_iff_live_place_pts_raw (GF := GF) env p dq
  isplit <;> iintro ⟨%bs, H⟩ <;> iexists bs
  · iapply (hiff bs ty sz al hmeta hlay).mp; iexact H
  · iapply (hiff bs ty sz al hmeta hlay).mpr; iexact H

/-- Convert `live_typed_slice_pts_raw` into `live_dst_place_pts_raw` on `.Slice elem`. -/
theorem live_typed_slice_pts_raw_to_dst_raw (env : GlobalEnv (BasicMem T)) (p : MrPlace)
    (dq : DFrac) (bs : SpecList ByteVal) (elem : Ty) :
    live_typed_slice_pts_raw T env p dq bs elem ⊢@{IProp GF}
      live_dst_place_pts_raw T env p dq bs (.Slice elem) := by
  unfold live_typed_slice_pts_raw live_dst_place_pts_raw
  iintro ⟨%aid, %off, %count, %elemSz, %elemAl, ⟨%helay, %hlen⟩, #Hm, Hsl⟩
  iunfold slice_meta at Hm
  icases Hm with ⟨%kind, %ba, %asz, %aal, %eSz', %eAl', %hp_m, #Hi⟩
  have he_eq : LayoutStrategy.Sized eSz' eAl' = LayoutStrategy.Sized elemSz elemAl :=
    Option.some.inj (hp_m.2.2.2.2.2.1.symm.trans helay)
  have hesz_eq : elemSz = eSz' := (LayoutStrategy.Sized.inj he_eq).1.symm
  have heal_eq : elemAl = eAl' := (LayoutStrategy.Sized.inj he_eq).2.symm
  rcases hesz_eq with rfl
  rcases heal_eq with rfl
  have hmeta : p.ptr.metadata = some (.ElementCount count) := hp_m.2.1
  have hnn : 0 ≤ count := hp_m.2.2.1
  have hmul : elemSz.mulM count = .ret ⟨count.toNat * elemSz.raw⟩ := by
    unfold Size.mulM Size.fromBytes
    have hnot : ¬ (elemSz.bytes * count < 0) :=
      Int.not_lt.mpr (Int.mul_nonneg (Int.natCast_nonneg _) hnn)
    simp only [hnot, ↓reduceIte, Option.unwrapM, Pure.pure]
    change ITree.ret ({ raw := (elemSz.bytes * count).toNat } : Size) = _
    congr 1
    have hmul_nat : (elemSz.bytes * count).toNat = elemSz.raw * count.toNat := by
      have hc : count = Int.ofNat count.toNat := (Int.toNat_of_nonneg hnn).symm
      rw [hc]; rfl
    rw [hmul_nat, Nat.mul_comm]
  have htlay : (Ty.Slice elem).layout? T = some (.Slice elemSz elemAl) := by
    unfold Ty.layout?; rw [helay]
  have hcsz : env.computeSize (.Slice elemSz elemAl) p.ptr.metadata =
      .ret ⟨count.toNat * elemSz.raw⟩ := by
    rw [hmeta]; unfold GlobalEnv.computeSize LayoutStrategy.computeSizeAndAlign
    dsimp only; rw [hmul]; rfl
  have hcal : env.computeAlign (.Slice elemSz elemAl) p.ptr.metadata = .ret elemAl := by
    rw [hmeta]; unfold GlobalEnv.computeAlign LayoutStrategy.computeSizeAndAlign
    dsimp only; rw [hmul]; rfl
  iexists aid, off, (.Slice elemSz elemAl), ⟨count.toNat * elemSz.raw⟩, elemAl
  isplitr
  · ipureintro; exact ⟨htlay, hcsz, hcal, hlen⟩
  isplitr
  · unfold dst_place_meta
    iexists kind, ba, asz, aal, (.Slice elemSz elemAl), ⟨count.toNat * elemSz.raw⟩, elemAl
    isplitr
    · ipureintro
      refine ⟨hp_m.1, hp_m.2.2.2.1, hp_m.2.2.2.2.1, htlay,
        Ty.layout_eq_ret_of_layout? T (.Slice elem) (.Slice elemSz elemAl) htlay,
        hcsz, hcal, hp_m.2.2.2.2.2.2.2⟩
    · iexact Hi
  · iexact Hsl

/-- Convert `live_typed_slice_pts_uninit` into `live_dst_place_pts_uninit` on `.Slice elem`. -/
theorem live_typed_slice_pts_uninit_to_dst_uninit (env : GlobalEnv (BasicMem T)) (p : MrPlace)
    (dq : DFrac) (elem : Ty) :
    live_typed_slice_pts_uninit T env p dq elem ⊢@{IProp GF}
      live_dst_place_pts_uninit T env p dq (.Slice elem) := by
  unfold live_typed_slice_pts_uninit live_dst_place_pts_uninit
  iintro ⟨%bs, Hraw⟩
  iexists bs
  iapply live_typed_slice_pts_raw_to_dst_raw; iexact Hraw

/-- Convert `live_typed_slice_pts` into `live_dst_place_pts_uninit` on `.Slice elem`. -/
theorem live_typed_slice_pts_to_dst_uninit (env : GlobalEnv (BasicMem T)) (p : MrPlace)
    (dq : DFrac) (vals : List MrValue) (elem : Ty) :
    live_typed_slice_pts T env p dq vals elem ⊢@{IProp GF}
      live_dst_place_pts_uninit T env p dq (.Slice elem) := by
  iintro Hsl
  ihave Hun := live_typed_slice_pts_to_uninit env p dq vals elem $$ Hsl
  iapply live_typed_slice_pts_uninit_to_dst_uninit; iexact Hun

/-- Convert `live_dst_place_pts_raw` on `.Slice elem` (with `ElementCount count`, `0 ≤ count`,
    and element layout) into `live_typed_slice_pts_raw`. -/
theorem live_dst_place_pts_raw_to_typed_slice_raw (env : GlobalEnv (BasicMem T)) (p : MrPlace)
    (dq : DFrac) (bs : SpecList ByteVal) (elem : Ty) (count : Int)
    (elemSz : Size) (elemAl : Align)
    (hmeta : p.ptr.metadata = some (.ElementCount count))
    (hnn : 0 ≤ count)
    (helay : elem.layout? T = some (.Sized elemSz elemAl)) :
    live_dst_place_pts_raw T env p dq bs (.Slice elem) ⊢@{IProp GF}
      live_typed_slice_pts_raw T env p dq bs elem := by
  unfold live_dst_place_pts_raw live_typed_slice_pts_raw
  iintro ⟨%id, %off, %lay, %sz', %al', ⟨%hlay_sl, %hcsz, %hcal, %hlen⟩, #Hm, Hsl⟩
  have hlay_eq : lay = .Slice elemSz elemAl := by
    unfold Ty.layout? at hlay_sl
    rw [helay] at hlay_sl
    exact (Option.some.inj hlay_sl).symm
  subst hlay_eq
  have hmul : elemSz.mulM count = .ret ⟨count.toNat * elemSz.raw⟩ := by
    unfold Size.mulM Size.fromBytes
    have hnot : ¬ (elemSz.bytes * count < 0) :=
      Int.not_lt.mpr (Int.mul_nonneg (Int.natCast_nonneg _) hnn)
    simp only [hnot, ↓reduceIte, Option.unwrapM, Pure.pure]
    change ITree.ret ({ raw := (elemSz.bytes * count).toNat } : Size) = _
    congr 1
    have hmul_nat : (elemSz.bytes * count).toNat = elemSz.raw * count.toNat := by
      have hc : count = Int.ofNat count.toNat := (Int.toNat_of_nonneg hnn).symm
      rw [hc]; rfl
    rw [hmul_nat, Nat.mul_comm]
  have hsz_eq : sz' = ⟨count.toNat * elemSz.raw⟩ := by
    rw [hmeta] at hcsz; unfold GlobalEnv.computeSize LayoutStrategy.computeSizeAndAlign at hcsz
    dsimp only at hcsz; rw [hmul] at hcsz
    exact (Specr.ITree.ret.inj hcsz).symm
  subst hsz_eq
  have hlen' : bs.length = count.toNat * elemSz.raw := by
    simpa [Size.bytesNat] using hlen
  iexists id, off, count, elemSz, elemAl
  isplitr; · ipureintro; exact ⟨helay, hlen'⟩
  isplitr
  · iunfold dst_place_meta at Hm
    icases Hm with ⟨%kind, %ba, %asz, %aal, %lay0, %sz0, %al0, %hp0, #Hi⟩
    have h0 := hp0.2.2.2.1; unfold Ty.layout? at h0; rw [helay] at h0
    have h0_eq : lay0 = .Slice elemSz elemAl := (Option.some.inj h0).symm
    subst lay0
    have h0al := hp0.2.2.2.2.2.2.1
    rw [hmeta] at h0al; unfold GlobalEnv.computeAlign LayoutStrategy.computeSizeAndAlign at h0al
    dsimp only at h0al; rw [hmul] at h0al
    have hal_eq : al0 = elemAl := (Specr.ITree.ret.inj h0al).symm
    subst al0
    unfold slice_meta
    iexists kind, ba, asz, aal, elemSz, elemAl
    isplitr
    · ipureintro
      refine ⟨hp0.1, hmeta, hnn, hp0.2.1, hp0.2.2.1, helay,
        Ty.layout_eq_ret_of_layout? T elem (.Sized elemSz elemAl) helay, hp0.2.2.2.2.2.2.2⟩
    · iexact Hi
  · iexact Hsl

/-- Convert `live_dst_place_pts_uninit` on `.Slice elem` (with `ElementCount count`, `0 ≤ count`,
    and element layout) into `live_typed_slice_pts_uninit`. -/
theorem live_dst_place_pts_uninit_to_typed_slice_uninit (env : GlobalEnv (BasicMem T))
    (p : MrPlace) (dq : DFrac) (elem : Ty) (count : Int)
    (elemSz : Size) (elemAl : Align)
    (hmeta : p.ptr.metadata = some (.ElementCount count))
    (hnn : 0 ≤ count)
    (helay : elem.layout? T = some (.Sized elemSz elemAl)) :
    live_dst_place_pts_uninit T env p dq (.Slice elem) ⊢@{IProp GF}
      live_typed_slice_pts_uninit T env p dq elem := by
  unfold live_dst_place_pts_uninit live_typed_slice_pts_uninit
  iintro ⟨%bs, Hraw⟩
  iexists bs
  iapply live_dst_place_pts_raw_to_typed_slice_raw env p dq bs elem count elemSz elemAl hmeta hnn helay
  iexact Hraw

/-- Convert `live_trait_object_pts` into concrete sized `live_place_pts_uninit`. -/
theorem live_trait_object_pts_to_live_place_pts_uninit (env : GlobalEnv (BasicMem T)) (p : MrPlace)
    (dq : DFrac) (vtName : VTableName) (concreteTy : Ty) (v : MrValue) :
    live_trait_object_pts T env p dq vtName concreteTy v ⊢@{IProp GF}
      live_place_pts_uninit T env
        { ptr := p.ptr.thin_pointer.widen none, aligned := p.aligned } dq concreteTy := by
  iintro Hto
  icases live_trait_object_pts_to_live_place_pts env p dq vtName concreteTy v $$ Hto with ⟨_, Hpts⟩
  iapply live_place_pts_to_uninit; iexact Hpts

/-- Convert `live_trait_object_pts` into `live_dst_place_pts_uninit` on `.TraitObject traitName`. -/
theorem live_trait_object_pts_to_uninit (env : GlobalEnv (BasicMem T)) (p : MrPlace)
    (dq : DFrac) (traitName : TraitName) (vtName : VTableName) (concreteTy : Ty) (v : MrValue) :
    live_trait_object_pts T env p dq vtName concreteTy v ⊢@{IProp GF}
      live_dst_place_pts_uninit T env p dq (.TraitObject traitName) := by
  unfold live_trait_object_pts live_dst_place_pts_uninit live_dst_place_pts_raw
  iintro ⟨%vtPtr, %vtable, %sz, %al,
    ⟨%hmeta, %_, %_, %hfrom, %hlay, %hsz, %hal⟩, Hpts⟩
  ihave Hun := live_place_pts_to_uninit env
    { ptr := p.ptr.thin_pointer.widen none, aligned := p.aligned } dq v concreteTy $$ Hpts
  iunfold live_place_pts_uninit at Hun
  icases Hun with ⟨%bs, Hraw⟩
  iunfold live_place_pts_raw at Hraw
  icases Hraw with ⟨%id, %kind, %ba, %asz, %aal, %off, %sz', %al', %hp, #Hi, Hsl⟩
  have hlay_eq : LayoutStrategy.Sized sz' al' = LayoutStrategy.Sized sz al :=
    Option.some.inj (hp.2.2.2.1.symm.trans hlay)
  have hsz_eq : sz' = sz := (LayoutStrategy.Sized.inj hlay_eq).1
  have hal_eq : al' = al := (LayoutStrategy.Sized.inj hlay_eq).2
  rcases hsz_eq with rfl
  rcases hal_eq with rfl
  have hvtl : env.vtableLookup vtPtr = .ret vtable := vtableLookup_of_vtableFromPtr env vtPtr vtable hfrom
  have htlay : (Ty.TraitObject traitName).layout? T = some (.TraitObject traitName) := rfl
  have hcsz : env.computeSize (.TraitObject traitName) p.ptr.metadata = .ret vtable.size := by
    rw [hmeta]; unfold GlobalEnv.computeSize LayoutStrategy.computeSizeAndAlign
    dsimp only; rw [hvtl]; rfl
  have hcal : env.computeAlign (.TraitObject traitName) p.ptr.metadata = .ret vtable.align := by
    rw [hmeta]; unfold GlobalEnv.computeAlign LayoutStrategy.computeSizeAndAlign
    dsimp only; rw [hvtl]; rfl
  have hlen : bs.length = vtable.size.bytesNat := by rw [hsz]; exact hp.2.2.2.2.2.2
  have halign_p : vtable.align.isAligned p.ptr.thin_pointer.addr = true := by
    rw [hal]; exact hp.2.2.2.2.2.1
  iexists bs, id, off, (.TraitObject traitName), vtable.size, vtable.align
  isplitr; · ipureintro; exact ⟨htlay, hcsz, hcal, hlen⟩
  isplitr
  · unfold dst_place_meta
    iexists kind, ba, asz, aal, (.TraitObject traitName), vtable.size, vtable.align
    isplitr
    · ipureintro
      refine ⟨hp.1, hp.2.1, hp.2.2.1, htlay, rfl, hcsz, hcal, halign_p⟩
    · iexact Hi
  · iexact Hsl

private theorem bigSepL2_live_place_pts_to_uninit (env : GlobalEnv (BasicMem T)) (p : MrPlace)
    (dq : DFrac) :
    ∀ (fields : List (Offset × Ty)) (vals : List MrValue),
      ([∗list] f; v ∈ fields; vals, live_place_pts T env (placeOffset p f.1) dq v f.2) ⊢@{IProp GF}
      ([∗list] f ∈ fields, live_place_pts_uninit T env (placeOffset p f.1) dq f.2)
  | [], [] => by
    iintro _
    iapply (BigSepL.bigSepL_nil (PROP := IProp GF)).mpr; itrivial
  | [], _ :: _ => by
    iintro H; icases BigSepL2.bigSepL2_nil_inv_left $$ H with %hf; cases hf
  | _ :: _, [] => by
    iintro H; icases BigSepL2.bigSepL2_nil_inv_right $$ H with %hf; cases hf
  | f :: fs, v :: vs => by
    iintro H
    icases BigSepL2.bigSepL2_cons.mp $$ H with ⟨H0, Hr⟩
    iapply (BigSepL.bigSepL_cons (PROP := IProp GF)).mpr
    isplitl [H0]; · iapply live_place_pts_to_uninit; iexact H0
    iapply (bigSepL2_live_place_pts_to_uninit env p dq fs vs); iexact Hr

private theorem dst_tuple_field_uninit_to_exists_live_slices
    (env : GlobalEnv (BasicMem T)) (p : MrPlace) (dq : DFrac)
    (id : AllocId) (off : Offset) (baseTy : Ty) :
    ∀ (l1 : List (Offset × Ty)),
      (∀ f ∈ l1, ∃ sz al, f.2.layout? T = some (.Sized sz al)) →
      (∀ f ∈ l1, ∀ fsz fal, f.2.layout? T = some (.Sized fsz fal) →
        fal.isAligned (p.ptr.thin_pointer.addr + f.1.bytes) = true) →
      dst_place_meta T env p baseTy id off ∗
        ([∗list] f ∈ l1, live_place_pts_uninit T env (placeOffset p f.1) dq f.2) ⊢@{IProp GF}
      ([∗list] iv ∈ tupleFieldIntervals T l1,
        ∃ f_bs : List ByteVal, ⌜f_bs.length = iv.2.bytesNat⌝ ∗
          live_slice_pts (T := T) id ⟨off.bytesNat + iv.1.bytesNat⟩ dq f_bs)
  | [], _, _ => by
    iintro ⟨_, _⟩
    simp only [tupleFieldIntervals, List.map_nil]
    iapply (BigSepL.bigSepL_nil (PROP := IProp GF)).mpr; itrivial
  | (foff, fty) :: fs, hflay, hal => by
    obtain ⟨fsz, fal, hfl⟩ := hflay (foff, fty) (by simp)
    have hal_f := hal (foff, fty) (by simp) fsz fal hfl
    have ih := dst_tuple_field_uninit_to_exists_live_slices env p dq id off baseTy fs
      (fun g hg => hflay g (List.mem_cons_of_mem _ hg))
      (fun g hg => hal g (List.mem_cons_of_mem _ hg))
    have hmap : tupleFieldIntervals T ((foff, fty) :: fs) =
        (foff, fsz) :: tupleFieldIntervals T fs := by
      simp only [tupleFieldIntervals, List.map_cons, hfl]
    rw [hmap]
    iintro ⟨#Hm, Hlist⟩
    icases (BigSepL.bigSepL_cons (PROP := IProp GF)).mp $$ Hlist with ⟨Hun0, Hrest⟩
    iunfold live_place_pts_uninit at Hun0
    icases Hun0 with ⟨%f_bs, Hraw0⟩
    iunfold live_place_pts_raw at Hraw0
    icases Hraw0 with ⟨%id_f, %k_f, %ba_f, %asz_f, %aal_f, %off_f, %sz_f, %al_f, %hp_f, #Hi_f, Hsl_f⟩
    have hsz_f : fsz = sz_f := by
      have h1 := hp_f.2.2.2.1; rw [hfl] at h1; cases h1; rfl
    rcases hsz_f with rfl
    ihave #Hm_shift := (dst_place_meta_shift_sized T env p baseTy fty id off foff fsz fal hfl
      (by simpa [placeOffset_addr] using hal_f)) $$ Hm
    ihave Hm_f : place_meta T (placeOffset p foff) fty id_f off_f $$ [Hi_f]
    · unfold place_meta
      iexists k_f, ba_f, asz_f, aal_f, fsz, al_f
      isplitr; · ipureintro; exact ⟨hp_f.1, hp_f.2.1, hp_f.2.2.1, hp_f.2.2.2.1, hp_f.2.2.2.2.1, hp_f.2.2.2.2.2.1⟩
      iexact Hi_f
    ihave %heq := place_meta_agree T (placeOffset p foff) fty id_f id off_f ⟨off.bytesNat + foff.bytesNat⟩ $$ Hm_f Hm_shift
    obtain ⟨rfl, rfl⟩ := heq
    iapply (BigSepL.bigSepL_cons (PROP := IProp GF)).mpr
    isplitl [Hsl_f]
    · iexists f_bs
      isplitr; · ipureintro; exact hp_f.2.2.2.2.2.2
      iexact Hsl_f
    · iapply ih $$ [Hrest]
      isplitr; · iexact Hm
      iexact Hrest

omit [Target T] in
private theorem dst_tuple_exists_live_slices_extract_hasz
    (id : AllocId) (off : Offset) (dq : DFrac)
    (kind : AllocationKind) (ba : Address) (asz : Size) (aal : Align) :
    ∀ (ivs : List (Offset × Size)),
      0 < (ivs.map (fun iv => iv.2.bytesNat)).sum →
      alloc_info (T := T) id kind ba asz aal ∗
        ([∗list] iv ∈ ivs, ∃ bs : List ByteVal, ⌜bs.length = iv.2.bytesNat⌝ ∗
          live_slice_pts (T := T) id ⟨off.bytesNat + iv.1.bytesNat⟩ dq bs) ⊢@{IProp GF}
      ⌜asz.bytesNat > 0⌝ ∗
        ([∗list] iv ∈ ivs, ∃ bs : List ByteVal, ⌜bs.length = iv.2.bytesNat⌝ ∗
          live_slice_pts (T := T) id ⟨off.bytesNat + iv.1.bytesNat⟩ dq bs)
  | [], hsum => by simp at hsum
  | iv :: ivs, hsum => by
    by_cases hiv0 : iv.2.bytesNat > 0
    · iintro ⟨#Hi, Hlist⟩
      icases (BigSepL.bigSepL_cons (PROP := IProp GF)).mp $$ Hlist with ⟨⟨%bs0, %hlen0, H0⟩, Hrest⟩
      have hlen_pos : bs0.length > 0 := hlen0 ▸ hiv0
      icases (live_slice_pts_to_raw_and_alive id ⟨off.bytesNat + iv.1.bytesNat⟩ dq bs0 hlen_pos).mp $$ H0 with
        ⟨%k', %ba', %asz', %aal', %hasz', #Hi', Hsl, Hal⟩
      ihave %heq := alloc_info_agree (T := T) id kind k' ba ba' asz asz' aal aal' $$ Hi Hi'
      obtain ⟨rfl, rfl, rfl, rfl⟩ := heq
      isplitr; · ipureintro; exact hasz'
      iapply (BigSepL.bigSepL_cons (PROP := IProp GF)).mpr
      isplitl [Hsl Hal]
      · iexists bs0
        isplitr; · ipureintro; exact hlen0
        iapply (live_slice_pts_to_raw_and_alive id ⟨off.bytesNat + iv.1.bytesNat⟩ dq bs0 hlen_pos).mpr
        iexists kind, ba, asz, aal
        isplitr; · ipureintro; exact hasz'
        iframe Hi Hsl Hal
      · iexact Hrest
    · have hiv0' : iv.2.bytesNat = 0 := by omega
      have hsum' : 0 < (ivs.map (fun x => x.2.bytesNat)).sum := by
        simp only [List.map_cons, List.sum_cons, hiv0'] at hsum; omega
      have ih := dst_tuple_exists_live_slices_extract_hasz id off dq kind ba asz aal ivs hsum'
      iintro ⟨#Hi, Hlist⟩
      icases (BigSepL.bigSepL_cons (PROP := IProp GF)).mp $$ Hlist with ⟨H0, Hrest⟩
      icases ih $$ [Hrest] with ⟨%hasz', Hrest'⟩
      · isplitr; · iexact Hi
        iexact Hrest
      isplitr; · ipureintro; exact hasz'
      iapply (BigSepL.bigSepL_cons (PROP := IProp GF)).mpr; iframe H0 Hrest'

omit [Target T] in
private theorem dst_tuple_exists_slice_extract
    (id : AllocId) (off : Offset) (dq : DFrac) :
    ∀ (ivs : List (Offset × Size)),
      ivs.Pairwise (fun a b => a.1.raw + a.2.raw ≤ b.1.raw ∨ b.1.raw + b.2.raw ≤ a.1.raw) →
      ([∗list] iv ∈ ivs, ∃ bs : List ByteVal, ⌜bs.length = iv.2.bytesNat⌝ ∗
        alloc_slice_pts (T := T) id ⟨off.bytesNat + iv.1.bytesNat⟩ dq bs) ⊢@{IProp GF}
      ∃ fn : Offset × Size → List ByteVal,
        ⌜∀ iv ∈ ivs, (fn iv).length = iv.2.raw⌝ ∗
        ([∗list] iv ∈ ivs, alloc_slice_pts (T := T) id ⟨off.bytesNat + iv.1.bytesNat⟩ dq (fn iv))
  | [], _ => by
    iintro _
    iexists (fun _ => [])
    isplitr; · ipureintro; intro _ h; cases h
    iapply (BigSepL.bigSepL_nil (PROP := IProp GF)).mpr; itrivial
  | iv :: rest, hpw => by
    have hpw_c := List.pairwise_cons.mp hpw
    have ih := dst_tuple_exists_slice_extract id off dq rest hpw_c.2
    iintro H
    icases (BigSepL.bigSepL_cons (PROP := IProp GF)).mp $$ H with ⟨⟨%bs0, %hlen0, H0⟩, Hrest⟩
    icases ih $$ Hrest with ⟨%f_rest, %hf_len, Hrest_sl⟩
    let fn : Offset × Size → List ByteVal := fun x =>
      if x.2.raw == 0 then []
      else if x.1.raw == iv.1.raw && x.2.raw == iv.2.raw then bs0
      else f_rest x
    iexists fn
    isplitr
    · ipureintro
      intro x hx
      rcases List.mem_cons.mp hx with rfl | hx'
      · by_cases hz : x.2.raw = 0
        · simp [fn, hz]
        · dsimp only [fn]
          simp only [beq_false_of_ne hz, Bool.false_eq_true, ↓reduceIte, beq_self_eq_true, Bool.and_self]
          simpa [Size.bytesNat] using hlen0
      · by_cases hz : x.2.raw = 0
        · simp [fn, hz]
        · have hdisj := hpw_c.1 x hx'
          have hne : x.1.raw ≠ iv.1.raw ∨ x.2.raw ≠ iv.2.raw := by
            by_cases hivz : iv.2.raw = 0
            · exact Or.inr (fun h => hz (h.trans hivz))
            · exact Or.inl (by omega)
          have hcond : (x.1.raw == iv.1.raw && x.2.raw == iv.2.raw) = false := by
            rcases hne with h1 | h2 <;> simp [beq_false_of_ne ‹_›]
          dsimp only [fn]
          simp only [beq_false_of_ne hz, Bool.false_eq_true, ↓reduceIte, hcond]
          exact hf_len x hx'
    · iapply (BigSepL.bigSepL_cons (PROP := IProp GF)).mpr
      isplitl [H0]
      · by_cases hz : iv.2.raw = 0
        · have hbs0_nil : bs0 = [] := List.eq_nil_of_length_eq_zero (by simpa [Size.bytesNat] using hlen0.trans hz)
          have hfn_nil : fn iv = [] := by simp [fn, hz]
          rw [hfn_nil]
          subst hbs0_nil
          iexact H0
        · have hfn_eq : fn iv = bs0 := by
            dsimp only [fn]
            simp only [beq_false_of_ne hz, Bool.false_eq_true, ↓reduceIte, beq_self_eq_true, Bool.and_self]
          rw [hfn_eq]; iexact H0
      · iapply (BigSepL.bigSepL_mono (PROP := IProp GF)
          (Φ := fun _ x => alloc_slice_pts (T := T) id ⟨off.bytesNat + x.1.bytesNat⟩ dq (f_rest x))
          (Ψ := fun _ x => alloc_slice_pts (T := T) id ⟨off.bytesNat + x.1.bytesNat⟩ dq (fn x))
          (l := rest) fun {_ x} hx_get => by
          have hx := List.mem_of_getElem? hx_get
          by_cases hz : x.2.raw = 0
          · have hfx_nil : f_rest x = [] := List.eq_nil_of_length_eq_zero ((hf_len x hx).trans hz)
            have hfn_nil : fn x = [] := by simp [fn, hz]
            rw [hfx_nil, hfn_nil]
          · have hdisj := hpw_c.1 x hx
            have hne : x.1.raw ≠ iv.1.raw ∨ x.2.raw ≠ iv.2.raw := by
              by_cases hivz : iv.2.raw = 0
              · exact Or.inr (fun h => hz (h.trans hivz))
              · exact Or.inl (by omega)
            have hcond : (x.1.raw == iv.1.raw && x.2.raw == iv.2.raw) = false := by
              rcases hne with h1 | h2 <;> simp [beq_false_of_ne ‹_›]
            have hfn_eq : fn x = f_rest x := by
              dsimp only [fn]
              simp only [beq_false_of_ne hz, Bool.false_eq_true, ↓reduceIte, hcond]
            rw [hfn_eq]) $$ Hrest_sl

/-- Convert `live_dst_tuple_pts` into `live_dst_place_pts_uninit` on `.Tuple sized_fields head (some unsizedTy)`,
    given a tail conversion `htail` from `TailPred` to `live_dst_place_pts_uninit`. -/
theorem live_dst_tuple_pts_to_uninit (env : GlobalEnv (BasicMem T)) (p : MrPlace) (dq : DFrac)
    (sized_fields : List (Offset × Ty)) (head : TupleHeadLayout) (unsizedTy : Ty)
    (headVals : List MrValue) (TailPred : MrPlace → DFrac → IProp GF)
    (hwf : (Ty.Tuple sized_fields head (some unsizedTy)).Wf T env.prog)
    (haligned : ∀ f ∈ sized_fields, ∀ fsz fal, f.2.layout? T = some (.Sized fsz fal) →
      fal.isAligned (p.ptr.thin_pointer.addr + f.1.bytes) = true)
    (htail_aligned : ∀ tailLay tailSize tailAlign,
      unsizedTy.layout? T = some tailLay →
      env.computeSize tailLay p.ptr.metadata = .ret tailSize →
      env.computeAlign tailLay p.ptr.metadata = .ret tailAlign →
      tailAlign.isAligned (p.ptr.thin_pointer.addr + (head.tailOffset tailAlign).bytes) = true)
    (htail : ∀ tp, TailPred tp dq ⊢@{IProp GF} live_dst_place_pts_uninit T env tp dq unsizedTy) :
    live_dst_tuple_pts T env p dq sized_fields head unsizedTy headVals TailPred ⊢@{IProp GF}
      live_dst_place_pts_uninit T env p dq (.Tuple sized_fields head (some unsizedTy)) := by
  let tupTy := Ty.Tuple sized_fields head (some unsizedTy)
  obtain ⟨hf_wf, _, _, ⟨u_lay, hu_lay_opt, hu_unsized⟩⟩ :=
    Ty.wf_tuple_some T env.prog sized_fields head unsizedTy hwf
  have hflay : ∀ f ∈ sized_fields, ∃ sz al, f.2.layout? T = some (.Sized sz al) := by
    intro f hf; obtain ⟨_, sz, al, hfl, _⟩ := hf_wf f hf; exact ⟨sz, al, hfl⟩
  have hlay_tup : tupTy.layout? T = some (.Tuple head u_lay) := by
    unfold tupTy Ty.layout?; rw [hu_lay_opt]
  unfold live_dst_tuple_pts live_dst_place_pts_uninit
  iintro ⟨%id, %off, %tailLay, %tailSize, %tailAlign, ⟨%htl, %hts, %hta, %hlen_v⟩, #Hm, Hfields, Hgaps, Htail⟩
  have htl_eq : u_lay = tailLay := Option.some.inj (hu_lay_opt.symm.trans htl)
  rcases htl_eq with rfl
  have hmeta_ex : ∃ metaVal, p.ptr.metadata = some metaVal := by
    cases hm : p.ptr.metadata with
    | none =>
      rw [hm] at hts
      unfold GlobalEnv.computeSize LayoutStrategy.computeSizeAndAlign specPanic at hts
      cases u_lay <;> simp only [LayoutStrategy.isSized, Bind.bind, Specr.ITree.bind] at hu_unsized hts <;>
        first | exact absurd hu_unsized (by decide) | cases hts
    | some m => exact ⟨m, rfl⟩
  obtain ⟨hcsz_tup, hcal_tup⟩ := dst_tuple_computeSize_from_tail_live env head u_lay p.ptr.metadata
    tailSize tailAlign hmeta_ex hts hta
  let toff := head.tailOffset tailAlign
  let totSz := (head.fullSizeAndAlign tailSize tailAlign).1
  let totAl := (head.fullSizeAndAlign tailSize tailAlign).2
  have htail_al := htail_aligned u_lay tailSize tailAlign hu_lay_opt hts hta
  by_cases hz : totSz.bytesNat = 0
  · iexists []
    unfold live_dst_place_pts_raw
    iexists id, off, (.Tuple head u_lay), totSz, totAl
    isplitr; · ipureintro; exact ⟨hlay_tup, hcsz_tup, hcal_tup, hz.symm⟩
    isplitr; · iexact Hm
    iapply (live_slice_pts_nil id off dq).mpr; itrivial
  · have hpos : totSz.bytesNat > 0 := Nat.pos_of_ne_zero hz
    ihave Hfields_un := bigSepL2_live_place_pts_to_uninit env p dq sized_fields headVals $$ Hfields
    ihave Hfields_sl := dst_tuple_field_uninit_to_exists_live_slices env p dq id off tupTy
      sized_fields hflay haligned $$ [Hfields_un]
    · isplitr; · iexact Hm
      iexact Hfields_un
    ihave Htail_un := htail (dstTailPlace p toff) $$ Htail
    iunfold live_dst_place_pts_uninit at Htail_un
    icases Htail_un with ⟨%tail_bs, Htail_raw⟩
    iunfold live_dst_place_pts_raw at Htail_raw
    icases Htail_raw with ⟨%id_t, %off_t, %tl_t, %tsz_t, %tal_t,
      ⟨%htl_t, %hts_t, %hta_t, %hlen_t⟩, #Hm_t, Hsl_t⟩
    have htl_t_eq : u_lay = tl_t := Option.some.inj (hu_lay_opt.symm.trans htl_t)
    rcases htl_t_eq with rfl
    have hts_t_eq : tailSize = tsz_t := by
      have hts' : env.computeSize u_lay (dstTailPlace p toff).ptr.metadata = .ret tailSize := by
        simpa [dstTailPlace_metadata] using hts
      exact Specr.ITree.ret.inj (hts'.symm.trans hts_t)
    rcases hts_t_eq with rfl
    ihave #Hm_t_shift := (dst_place_meta_shift_tail T env p sized_fields head unsizedTy
      id off u_lay tailSize tailAlign hu_lay_opt hts hta htail_al) $$ Hm
    ihave %heq_t := dst_place_meta_agree T env (dstTailPlace p toff) unsizedTy
      id_t id off_t ⟨off.bytesNat + toff.bytesNat⟩ $$ Hm_t Hm_t_shift
    rcases heq_t with ⟨hid_t, hoff_t⟩
    ihave Hsl_t' : live_slice_pts (T := T) id ⟨off.bytesNat + toff.bytesNat⟩ dq tail_bs $$ [Hsl_t]
    · rw [← hid_t, ← hoff_t]; iexact Hsl_t
    ihave Hivs_sl : ([∗list] iv ∈ dstTupleIntervals T head tailSize tailAlign sized_fields,
        ∃ bs : List ByteVal, ⌜bs.length = iv.2.bytesNat⌝ ∗
          live_slice_pts (T := T) id ⟨off.bytesNat + iv.1.bytesNat⟩ dq bs) $$ [Hfields_sl Hsl_t']
    · unfold dstTupleIntervals
      iapply (BigSepL.bigSepL_append (PROP := IProp GF)).mpr
      isplitl [Hfields_sl]; · iexact Hfields_sl
      iapply (BigSepL.bigSepL_singleton (PROP := IProp GF)).mpr
      iexists tail_bs
      isplitr; · ipureintro; exact hlen_t
      iexact Hsl_t'
    obtain ⟨hiv_b, hiv_pw⟩ := dstTupleIntervals_wf_props_live env.prog sized_fields head unsizedTy
      tailSize tailAlign hwf
    have hsum_all : ((dstTupleIntervals T head tailSize tailAlign sized_fields).map (fun iv => iv.2.bytesNat)).sum +
        ((dstTuplePaddingGaps T head tailSize tailAlign sized_fields).map (fun g => g.2.bytesNat)).sum =
        totSz.bytesNat :=
      complementGaps_sum totSz (dstTupleIntervals T head tailSize tailAlign sized_fields) hiv_b hiv_pw
    have hor_sum : 0 < ((dstTupleIntervals T head tailSize tailAlign sized_fields).map (fun iv => iv.2.bytesNat)).sum ∨
        0 < ((dstTuplePaddingGaps T head tailSize tailAlign sized_fields).map (fun g => g.2.bytesNat)).sum := by
      omega
    icases dst_place_meta_unpack_info env p tupTy id off $$ Hm with
      ⟨⟨%kind, %ba, %asz, %aal, %_, #Hi⟩, _⟩
    icases (show alloc_info (T := T) id kind ba asz aal ∗
        ([∗list] iv ∈ dstTupleIntervals T head tailSize tailAlign sized_fields,
          ∃ bs : List ByteVal, ⌜bs.length = iv.2.bytesNat⌝ ∗
            live_slice_pts (T := T) id ⟨off.bytesNat + iv.1.bytesNat⟩ dq bs) ∗
        ([∗list] g ∈ dstTuplePaddingGaps T head tailSize tailAlign sized_fields,
          ∃ pad_bs : List ByteVal, ⌜pad_bs.length = g.2.bytesNat⌝ ∗
            live_slice_pts (T := T) id ⟨off.bytesNat + g.1.bytesNat⟩ dq pad_bs) ⊢@{IProp GF}
        ⌜asz.bytesNat > 0⌝ ∗
        ([∗list] iv ∈ dstTupleIntervals T head tailSize tailAlign sized_fields,
          ∃ bs : List ByteVal, ⌜bs.length = iv.2.bytesNat⌝ ∗
            live_slice_pts (T := T) id ⟨off.bytesNat + iv.1.bytesNat⟩ dq bs) ∗
        ([∗list] g ∈ dstTuplePaddingGaps T head tailSize tailAlign sized_fields,
          ∃ pad_bs : List ByteVal, ⌜pad_bs.length = g.2.bytesNat⌝ ∗
            live_slice_pts (T := T) id ⟨off.bytesNat + g.1.bytesNat⟩ dq pad_bs) from by
      rcases hor_sum with h1 | h2
      · iintro ⟨#Hi_in, H1, H2⟩
        icases dst_tuple_exists_live_slices_extract_hasz id off dq kind ba asz aal
            (dstTupleIntervals T head tailSize tailAlign sized_fields) h1 $$ [H1] with ⟨%hasz, H1'⟩
        · isplitr; · iexact Hi_in
          iexact H1
        isplitr; · ipureintro; exact hasz
        iframe H1' H2
      · iintro ⟨#Hi_in, H1, H2⟩
        icases dst_tuple_exists_live_slices_extract_hasz id off dq kind ba asz aal
            (dstTuplePaddingGaps T head tailSize tailAlign sized_fields) h2 $$ [H2] with ⟨%hasz, H2'⟩
        · isplitr; · iexact Hi_in
          iexact H2
        isplitr; · ipureintro; exact hasz
        iframe H1 H2') $$ [Hivs_sl Hgaps] with ⟨%hasz, Hivs_sl', Hgaps'⟩
    · isplitr; · iexact Hi
      iframe Hivs_sl Hgaps
    icases (bigSepL_live_gap_slices_iff (GF := GF) id off dq kind ba asz aal hasz
        (dstTupleIntervals T head tailSize tailAlign sized_fields)).mp $$ [Hivs_sl'] with
      ⟨_, Hivs_ex_raw, Hal_ivs_list⟩
    · isplitr; · iexact Hi
      iexact Hivs_sl'
    icases (bigSepL_live_gap_slices_iff (GF := GF) id off dq kind ba asz aal hasz
        (dstTuplePaddingGaps T head tailSize tailAlign sized_fields)).mp $$ [Hgaps'] with
      ⟨_, Hgaps_ex_raw, Hal_gaps_list⟩
    · isplitr; · iexact Hi
      iexact Hgaps'
    icases dst_tuple_exists_slice_extract id off dq
        (dstTupleIntervals T head tailSize tailAlign sized_fields) hiv_pw $$ Hivs_ex_raw with
      ⟨%f_iv, %hfiv_len, Hivs_raw⟩
    have hpw_gaps := complementGaps_pairwise totSz
      (dstTupleIntervals T head tailSize tailAlign sized_fields) hiv_b hiv_pw
    icases dst_tuple_exists_slice_extract id off dq
        (dstTuplePaddingGaps T head tailSize tailAlign sized_fields)
        (hpw_gaps.imp fun {a b} h => Or.inl h) $$ Hgaps_ex_raw with
      ⟨%g_fn, %hgap_len, Hgaps_raw⟩
    icases (alloc_slice_pts_recombine_intervals (T := T) id off dq totSz
        (dstTupleIntervals T head tailSize tailAlign sized_fields) f_iv g_fn
        hiv_b hiv_pw hfiv_len hgap_len) $$ [Hivs_raw Hgaps_raw] with
      ⟨%full_bs, ⟨%hfull_len, _, _⟩, Hfull_sl_raw⟩
    · isplitl [Hivs_raw]; · iexact Hivs_raw
      unfold dstTuplePaddingGaps; iexact Hgaps_raw
    ihave Hal_ivs_sum := (alloc_alive_nat_mul_sum id kind asz dq (qp_nat_inv asz.bytesNat hasz)
      (dstTupleIntervals T head tailSize tailAlign sized_fields) (fun iv => iv.2.bytesNat)).mpr $$ Hal_ivs_list
    ihave Hal_gaps_sum := (alloc_alive_nat_mul_sum id kind asz dq (qp_nat_inv asz.bytesNat hasz)
      (dstTuplePaddingGaps T head tailSize tailAlign sized_fields) (fun g => g.2.bytesNat)).mpr $$ Hal_gaps_list
    ihave Hal_nat := (alloc_alive_nat_add id kind asz dq (qp_nat_inv asz.bytesNat hasz) _ _).mpr $$
      [Hal_ivs_sum Hal_gaps_sum]
    · iframe Hal_ivs_sum Hal_gaps_sum
    have hal_bwd : alloc_alive_nat T id kind asz dq (qp_nat_inv asz.bytesNat hasz)
          (((dstTupleIntervals T head tailSize tailAlign sized_fields).map (fun iv => iv.2.bytesNat)).sum +
           ((dstTuplePaddingGaps T head tailSize tailAlign sized_fields).map (fun g => g.2.bytesNat)).sum) ⊢@{IProp GF}
        alloc_alive (T := T) id kind asz
          (scaleDFrac dq (qpMulNat totSz.bytesNat hpos (qp_nat_inv asz.bytesNat hasz))) := by
      rw [hsum_all, (alloc_alive_nat_pos (GF := GF) id kind asz dq _ totSz.bytesNat hpos).to_eq]
    ihave Hal := hal_bwd $$ Hal_nat
    have hfull_pos : full_bs.length > 0 := hfull_len ▸ hpos
    have hq_eq : qpMulNat totSz.bytesNat hpos (qp_nat_inv asz.bytesNat hasz) =
        qpMulNat full_bs.length hfull_pos (qp_nat_inv_default asz.bytesNat) := by
      rw [qp_nat_inv_default_pos asz.bytesNat hasz]; ext; simp [totSz, qpMulNat_val, hfull_len]; rfl
    ihave Hfull_sl := (live_slice_pts_to_raw_and_alive id off dq full_bs hfull_pos).mpr $$ [Hfull_sl_raw Hal]
    · iexists kind, ba, asz, aal
      isplitr; · ipureintro; exact hasz
      isplitr; · iexact Hi
      isplitl [Hfull_sl_raw]; · iexact Hfull_sl_raw
      rw [← hq_eq]; iexact Hal
    iexists full_bs
    unfold live_dst_place_pts_raw
    iexists id, off, (.Tuple head u_lay), totSz, totAl
    isplitr; · ipureintro; exact ⟨hlay_tup, hcsz_tup, hcal_tup, hfull_len⟩
    isplitr; · iexact Hm
    iexact Hfull_sl

/-- Specialized `live_dst_tuple_pts_to_uninit` for a slice-tailed DST tuple. -/
theorem live_dst_tuple_pts_slice_to_uninit (env : GlobalEnv (BasicMem T)) (p : MrPlace)
    (dq : DFrac) (sized_fields : List (Offset × Ty)) (head : TupleHeadLayout) (elem : Ty)
    (headVals : List MrValue) (tailVals : List MrValue)
    (hwf : (Ty.Tuple sized_fields head (some (.Slice elem))).Wf T env.prog)
    (haligned : ∀ f ∈ sized_fields, ∀ fsz fal, f.2.layout? T = some (.Sized fsz fal) →
      fal.isAligned (p.ptr.thin_pointer.addr + f.1.bytes) = true)
    (htail_aligned : ∀ tailLay tailSize tailAlign,
      (Ty.Slice elem).layout? T = some tailLay →
      env.computeSize tailLay p.ptr.metadata = .ret tailSize →
      env.computeAlign tailLay p.ptr.metadata = .ret tailAlign →
      tailAlign.isAligned (p.ptr.thin_pointer.addr + (head.tailOffset tailAlign).bytes) = true) :
    live_dst_tuple_pts T env p dq sized_fields head (.Slice elem) headVals
        (fun tp dq' => live_typed_slice_pts T env tp dq' tailVals elem) ⊢@{IProp GF}
      live_dst_place_pts_uninit T env p dq (.Tuple sized_fields head (some (.Slice elem))) :=
  live_dst_tuple_pts_to_uninit env p dq sized_fields head (.Slice elem) headVals
    (fun tp dq' => live_typed_slice_pts T env tp dq' tailVals elem)
    hwf haligned htail_aligned
    (fun tp => live_typed_slice_pts_to_dst_uninit env tp dq tailVals elem)

/-- Specialized `live_dst_tuple_pts_to_uninit` for a `dyn Trait`-tailed DST tuple. -/
theorem live_dst_tuple_pts_trait_object_to_uninit (env : GlobalEnv (BasicMem T)) (p : MrPlace)
    (dq : DFrac) (sized_fields : List (Offset × Ty)) (head : TupleHeadLayout)
    (traitName : TraitName) (vtName : VTableName) (concreteTy : Ty)
    (headVals : List MrValue) (tailVal : MrValue)
    (hwf : (Ty.Tuple sized_fields head (some (.TraitObject traitName))).Wf T env.prog)
    (haligned : ∀ f ∈ sized_fields, ∀ fsz fal, f.2.layout? T = some (.Sized fsz fal) →
      fal.isAligned (p.ptr.thin_pointer.addr + f.1.bytes) = true)
    (htail_aligned : ∀ tailLay tailSize tailAlign,
      (Ty.TraitObject traitName).layout? T = some tailLay →
      env.computeSize tailLay p.ptr.metadata = .ret tailSize →
      env.computeAlign tailLay p.ptr.metadata = .ret tailAlign →
      tailAlign.isAligned (p.ptr.thin_pointer.addr + (head.tailOffset tailAlign).bytes) = true) :
    live_dst_tuple_pts T env p dq sized_fields head (.TraitObject traitName) headVals
        (fun tp dq' => live_trait_object_pts T env tp dq' vtName concreteTy tailVal) ⊢@{IProp GF}
      live_dst_place_pts_uninit T env p dq (.Tuple sized_fields head (some (.TraitObject traitName))) :=
  live_dst_tuple_pts_to_uninit env p dq sized_fields head (.TraitObject traitName) headVals
    (fun tp dq' => live_trait_object_pts T env tp dq' vtName concreteTy tailVal)
    hwf haligned htail_aligned
    (fun tp => live_trait_object_pts_to_uninit env tp dq traitName vtName concreteTy tailVal)

end LiveDstUninit

end LLBC
