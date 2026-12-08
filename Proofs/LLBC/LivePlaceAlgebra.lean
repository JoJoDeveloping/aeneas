/-
  Live Place Points-To Algebra (`LLBC/LivePlaceAlgebra.lean`).

  Lifts `MiniRust.Iris.PlaceAlgebra`, `PlaceAlgebraSeq`, `PlaceAlgebraSum`, and
  `LangWPBase` (`ptr_inbounds_alive`) to `LLBC.GhostState`'s proportional-`alloc_alive`
  points-to predicates (`live_place_pts_raw`, `live_place_pts_uninit`, `live_place_pts`):

  - Section 1: `live_place_pts_uninit` properties, `stackSlotTok` (uniform ZST + non-ZST),
    whole-allocation conversion pair, `alloc_alive` extractors/accessors, and `live_place_inbounds`.
  - Section 2: `live_place_pts` Tuple / Struct Algebra (arbitrary `#[repr(Rust)]` offsets & padding).
  - Section 3: `live_place_pts` Array & `live_typed_slice_pts` Algebra.
  - Section 4: `live_place_pts` Enum & Union Algebra.
-/
import Proofs.LLBC.GhostState
import Proofs.MiniRust.Iris.PlaceAlgebra
import Proofs.MiniRust.Iris.PlaceAlgebraSeq
import Proofs.MiniRust.Iris.PlaceAlgebraSum
import Proofs.MiniRust.Iris.LangWPBase

local stepindex Nat

namespace LLBC

open _root_.Iris _root_.Iris.Std _root_.Iris.BI _root_.Iris.ProofMode
open _root_.Iris.Algebra
open _root_.IrisITree
open _root_.Specr _root_.MiniRust _root_.MiniRust.Iris

/-! ## Section 1: `live_place_pts_uninit`, `stackSlotTok`, and Proportional `alloc_alive` Accessors -/

section UninitAndStackSlot

variable {T : Type} [Target T] {GF : BundledGFunctors} [G : BasicMemGS T GF]

/-- Non-empty `alloc_alive_nat` helper: carries `n` shares of `1 / alloc_sz` of `alloc_alive`
    when `n > 0`, and `emp` when `n = 0`. -/
def alloc_alive_nat (T : Type) [Target T] {GF : BundledGFunctors} [BasicMemGS T GF]
    (id : AllocId) (kind : AllocationKind) (sz : Size) (dq : DFrac) (k : Qp) (n : Nat) : IProp GF :=
  if h : n > 0 then alloc_alive (T := T) id kind sz (scaleDFrac dq (qpMulNat n h k)) else emp

theorem alloc_alive_nat_zero (id : AllocId) (kind : AllocationKind) (sz : Size) (dq : DFrac) (k : Qp) :
    alloc_alive_nat T id kind sz dq k 0 ⊣⊢@{IProp GF} emp := by
  unfold alloc_alive_nat
  simp only [Nat.lt_irrefl, ↓reduceDIte]
  exact .rfl

theorem alloc_alive_nat_pos (id : AllocId) (kind : AllocationKind) (sz : Size) (dq : DFrac) (k : Qp)
    (n : Nat) (hn : n > 0) :
    alloc_alive_nat T id kind sz dq k n ⊣⊢@{IProp GF}
      alloc_alive (T := T) id kind sz (scaleDFrac dq (qpMulNat n hn k)) := by
  unfold alloc_alive_nat
  rw [dite_eq_left_of_eq_true (eq_true hn)]
  exact .rfl

theorem alloc_alive_nat_add (id : AllocId) (kind : AllocationKind) (sz : Size) (dq : DFrac) (k : Qp)
    (n m : Nat) :
    alloc_alive_nat T id kind sz dq k (n + m) ⊣⊢@{IProp GF}
      alloc_alive_nat T id kind sz dq k n ∗ alloc_alive_nat T id kind sz dq k m := by
  by_cases hn : n > 0 <;> by_cases hm : m > 0
  · have hnm : n + m > 0 := Nat.add_pos_left hn m
    rw [(alloc_alive_nat_pos id kind sz dq k (n + m) hnm).to_eq,
      (alloc_alive_nat_pos id kind sz dq k n hn).to_eq,
      (alloc_alive_nat_pos id kind sz dq k m hm).to_eq]
    have hq : qpMulNat (n + m) hnm k = qpMulNat n hn k + qpMulNat m hm k := by
      ext
      simp only [qpMulNat_val, Qp.val_add]
      rw [Rat.natCast_add, Rat.add_mul]
    rw [hq, scaleDFrac_add_right]
    exact alloc_alive_op_iff id kind sz _ _
  · have hm0 : m = 0 := by omega
    subst hm0
    simp only [Nat.add_zero]
    rw [(alloc_alive_nat_zero id kind sz dq k).to_eq]
    exact BI.sep_emp.symm
  · have hn0 : n = 0 := by omega
    subst hn0
    simp only [Nat.zero_add]
    rw [(alloc_alive_nat_zero id kind sz dq k).to_eq]
    exact BI.emp_sep.symm
  · have hn0 : n = 0 := by omega
    have hm0 : m = 0 := by omega
    subst hn0; subst hm0
    simp only [Nat.add_zero]
    rw [(alloc_alive_nat_zero id kind sz dq k).to_eq]
    exact BI.emp_sep.symm

theorem alloc_alive_nat_sum (id : AllocId) (kind : AllocationKind) (sz : Size) (dq : DFrac) (k : Qp) :
    ∀ (ns : List Nat),
      alloc_alive_nat T id kind sz dq k ns.sum ⊣⊢@{IProp GF}
        [∗list] n ∈ ns, alloc_alive_nat T id kind sz dq k n
  | [] => by
    simp only [List.sum_nil]
    refine (alloc_alive_nat_zero id kind sz dq k).trans ?_
    exact (BigSepL.bigSepL_nil (PROP := IProp GF)).symm
  | n :: ns => by
    simp only [List.sum_cons]
    refine (alloc_alive_nat_add id kind sz dq k n ns.sum).trans ?_
    refine .trans ?_ (BigSepL.bigSepL_cons (PROP := IProp GF)).symm
    have ih := alloc_alive_nat_sum id kind sz dq k ns
    isplit
    · iintro ⟨H1, H2⟩; isplitl [H1]; · iexact H1
      iapply ih.mp; iexact H2
    · iintro ⟨H1, H2⟩; isplitl [H1]; · iexact H1
      iapply ih.mpr; iexact H2

theorem alloc_alive_nat_mul_sum {α : Type} (id : AllocId) (kind : AllocationKind) (sz : Size)
    (dq : DFrac) (k : Qp) (xs : List α) (f : α → Nat) :
    alloc_alive_nat T id kind sz dq k (xs.map f).sum ⊣⊢@{IProp GF}
      [∗list] x ∈ xs, alloc_alive_nat T id kind sz dq k (f x) := by
  refine (alloc_alive_nat_sum id kind sz dq k (xs.map f)).trans ?_
  induction xs with
  | nil =>
    simp only [List.map_nil]
    exact .rfl
  | cons x xs ih =>
    simp only [List.map_cons]
    refine (BigSepL.bigSepL_cons (PROP := IProp GF)).trans ?_
    refine .trans ?_ (BigSepL.bigSepL_cons (PROP := IProp GF)).symm
    isplit
    · iintro ⟨H1, H2⟩; isplitl [H1]; · iexact H1
      iapply ih.mp; iexact H2
    · iintro ⟨H1, H2⟩; isplitl [H1]; · iexact H1
      iapply ih.mpr; iexact H2

theorem live_slice_pts_iff_raw_and_alive_nat (id : AllocId) (off : Offset) (dq : DFrac)
    (kind : AllocationKind) (ba : Address) (asz : Size) (aal : Align) (hasz : asz.bytesNat > 0)
    (bs : List ByteVal) :
    alloc_info (T := T) id kind ba asz aal ∗ live_slice_pts (T := T) id off dq bs ⊣⊢@{IProp GF}
      alloc_info (T := T) id kind ba asz aal ∗
        alloc_slice_pts (T := T) id off dq bs ∗
        alloc_alive_nat T id kind asz dq (qp_nat_inv asz.bytesNat hasz) bs.length := by
  cases bs with
  | nil =>
    simp only [List.length_nil]
    rw [(live_slice_pts_nil id off dq).to_eq, (alloc_alive_nat_zero id kind asz dq _).to_eq]
    unfold alloc_slice_pts
    isplit <;> iintro ⟨#Hi, _⟩
    · isplitr; · iexact Hi
      isplitr <;> itrivial
    · isplitr; · iexact Hi
      itrivial
  | cons b rest =>
    have hpos : (b :: rest).length > 0 := by simp
    rw [(alloc_alive_nat_pos id kind asz dq _ (b :: rest).length hpos).to_eq]
    isplit
    · iintro ⟨#Hinfo, Hlive⟩
      icases (live_slice_pts_to_raw_and_alive id off dq (b :: rest) hpos).mp $$ Hlive with
        ⟨%k', %ba', %sz', %al', %hsz', #Hi', Hsl, Hal⟩
      ihave %heq := alloc_info_agree (T := T) id kind k' ba ba' asz sz' aal al' $$ Hinfo Hi'
      obtain ⟨rfl, rfl, rfl, rfl⟩ := heq
      isplitr; · iexact Hinfo
      isplitl [Hsl]; · iexact Hsl
      rw [qp_nat_inv_default_pos asz.bytesNat hasz]
      iexact Hal
    · iintro ⟨#Hinfo, Hsl, Hal⟩
      isplitr; · iexact Hinfo
      iapply (live_slice_pts_to_raw_and_alive id off dq (b :: rest) hpos).mpr
      iexists kind, ba, asz, aal
      isplitr; · ipureintro; exact hasz
      isplitr; · iexact Hinfo
      isplitl [Hsl]; · iexact Hsl
      rw [qp_nat_inv_default_pos asz.bytesNat hasz]
      iexact Hal

private theorem place_pts_raw_zst_iff_nil {env : GlobalEnv (BasicMem T)} {p : MrPlace} {dq : DFrac}
    {bs : SpecList ByteVal} {ty : Ty} {sz : Size} {al : Align}
    (hlay : ty.layout? T = some (.Sized sz al)) (hz : sz.bytesNat = 0) :
    place_pts_raw T env p dq bs ty ⊢@{IProp GF} ⌜bs = []⌝ ∗ place_pts_raw T env p dq bs ty := by
  unfold place_pts_raw
  iintro ⟨%id, %kind, %ba, %asz, %aal, %off, %sz', %al', %hp, #Hi, Hsl⟩
  have hlen0 : bs.length = 0 := by
    have h1 := hp.2.2.2.1; rw [hlay] at h1; cases h1
    rw [hp.2.2.2.2.2.2, hz]
  have hbs : bs = [] := List.length_eq_zero_iff.mp hlen0
  isplitr; · ipureintro; exact hbs
  iexists id, kind, ba, asz, aal, off, sz', al'
  isplitr; · ipureintro; exact hp
  iframe Hi Hsl

theorem live_place_pts_raw_to_uninit (env : GlobalEnv (BasicMem T)) (p : MrPlace) (dq : DFrac)
    (bs : SpecList ByteVal) (ty : Ty) :
    live_place_pts_raw T env p dq bs ty ⊢@{IProp GF} live_place_pts_uninit T env p dq ty := by
  unfold live_place_pts_uninit
  iintro H; iexists bs; iexact H

theorem live_place_pts_uninit_zst (env : GlobalEnv (BasicMem T)) (p : MrPlace) (dq : DFrac)
    (ty : Ty) (sz : Size) (al : Align)
    (hlay : ty.layout? T = some (.Sized sz al)) (hz : sz.bytesNat = 0) :
    live_place_pts_uninit T env p dq ty ⊣⊢@{IProp GF} place_pts_uninit T env p dq ty := by
  unfold live_place_pts_uninit place_pts_uninit
  isplit
  · iintro ⟨%bs, Hraw⟩
    iexists bs
    iapply (live_place_pts_raw_zst env p dq bs ty sz al hlay hz).mp
    iexact Hraw
  · iintro ⟨%bs, Hraw⟩
    iexists bs
    iapply (live_place_pts_raw_zst env p dq bs ty sz al hlay hz).mpr
    iexact Hraw

theorem live_place_pts_uninit_to_raw_and_alive (env : GlobalEnv (BasicMem T))
    (p : MrPlace) (dq : DFrac) (ty : Ty)
    (sz : Size) (al : Align) (hlay : ty.layout? T = some (.Sized sz al))
    (hpos : sz.bytesNat > 0) :
    live_place_pts_uninit T env p dq ty ⊣⊢@{IProp GF}
      ∃ id, ∃ kind, ∃ base_addr, ∃ alloc_sz, ∃ alloc_al,
        ⌜p.ptr.thin_pointer.provenance = some (id, ()) ∧ alloc_sz.bytesNat > 0⌝ ∗
        alloc_info (T := T) id kind base_addr alloc_sz alloc_al ∗
        place_pts_uninit T env p dq ty ∗
        alloc_alive (T := T) id kind alloc_sz
          (scaleDFrac dq (qpMulNat sz.bytesNat hpos (qp_nat_inv_default alloc_sz.bytesNat))) := by
  unfold live_place_pts_uninit place_pts_uninit
  isplit
  · iintro ⟨%bs, Hraw⟩
    icases (live_place_pts_raw_to_raw_and_alive env p dq bs ty sz al hlay hpos).mp $$ Hraw with
      ⟨%id, %kind, %ba, %asz, %aal, %hpa, #Hi, Hraw', Hal⟩
    iexists id, kind, ba, asz, aal
    isplitr; · ipureintro; exact hpa
    isplitr; · iexact Hi
    isplitl [Hraw']
    · iexists bs; iexact Hraw'
    · iexact Hal
  · iintro ⟨%id, %kind, %ba, %asz, %aal, %hpa, #Hi, ⟨%bs, Hraw'⟩, Hal⟩
    iexists bs
    iapply (live_place_pts_raw_to_raw_and_alive env p dq bs ty sz al hlay hpos).mpr
    iexists id, kind, ba, asz, aal
    isplitr; · ipureintro; exact hpa
    iframe Hi Hraw' Hal

theorem live_place_pts_uninit_to_place_pts_uninit (env : GlobalEnv (BasicMem T))
    (p : MrPlace) (dq : DFrac) (ty : Ty) :
    live_place_pts_uninit T env p dq ty ⊢@{IProp GF} place_pts_uninit T env p dq ty := by
  unfold live_place_pts_uninit place_pts_uninit
  iintro ⟨%bs, Hraw⟩
  iexists bs
  iapply live_place_pts_raw_to_place_pts_raw
  iexact Hraw

theorem live_place_pts_uninit_combine (env : GlobalEnv (BasicMem T)) (p : MrPlace)
    (dq1 dq2 : DFrac) (ty : Ty) :
    ⊢@{IProp GF} live_place_pts_uninit T env p dq1 ty -∗
      live_place_pts_uninit T env p dq2 ty -∗
      live_place_pts_uninit T env p (dq1 • dq2) ty := by
  unfold live_place_pts_uninit
  iintro ⟨%bs1, H1⟩ ⟨%bs2, H2⟩
  ihave ⟨H, _⟩ := live_place_pts_raw_combine env p dq1 dq2 bs1 bs2 ty $$ H1 H2
  iexists bs1; iexact H

theorem live_place_pts_uninit_split_dfrac (env : GlobalEnv (BasicMem T)) (p : MrPlace)
    (dq1 dq2 : DFrac) (ty : Ty) :
    live_place_pts_uninit T env p (dq1 • dq2) ty ⊣⊢@{IProp GF}
      live_place_pts_uninit T env p dq1 ty ∗ live_place_pts_uninit T env p dq2 ty := by
  isplit
  · unfold live_place_pts_uninit
    iintro ⟨%bs, Hraw⟩
    ihave ⟨H1, H2⟩ := (live_place_pts_raw_split_dfrac env p dq1 dq2 bs ty).mp $$ Hraw
    isplitl [H1]
    · iexists bs; iexact H1
    · iexists bs; iexact H2
  · iintro ⟨H1, H2⟩
    iapply live_place_pts_uninit_combine env p dq1 dq2 ty $$ H1 H2

theorem live_place_pts_uninit_split (env : GlobalEnv (BasicMem T)) (p : MrPlace)
    (q1 q2 : Qp) (ty : Ty) :
    live_place_pts_uninit T env p (.own (q1 + q2)) ty ⊣⊢@{IProp GF}
      live_place_pts_uninit T env p (.own q1) ty ∗
      live_place_pts_uninit T env p (.own q2) ty :=
  live_place_pts_uninit_split_dfrac env p (.own q1) (.own q2) ty

theorem live_place_pts_uninit_persist (env : GlobalEnv (BasicMem T)) (p : MrPlace)
    (dq : DFrac) (ty : Ty) :
    ⊢@{IProp GF} live_place_pts_uninit T env p dq ty ==∗
      live_place_pts_uninit T env p .discard ty := by
  unfold live_place_pts_uninit
  iintro ⟨%bs, Hraw⟩
  imod live_place_pts_raw_persist env p dq bs ty $$ Hraw with Hraw'
  imodintro
  iexists bs; iexact Hraw'

theorem live_place_pts_uninit_dup_dfrac (env : GlobalEnv (BasicMem T)) (p : MrPlace)
    (ty : Ty) :
    live_place_pts_uninit T env p .discard ty ⊢@{IProp GF}
      live_place_pts_uninit T env p .discard ty ∗
      live_place_pts_uninit T env p .discard ty := by
  iintro #H
  isplitr <;> iexact H

theorem live_place_pts_dup_dfrac (env : GlobalEnv (BasicMem T)) (p : MrPlace)
    (v : MrValue) (ty : Ty) :
    live_place_pts T env p .discard v ty ⊢@{IProp GF}
      live_place_pts T env p .discard v ty ∗ live_place_pts T env p .discard v ty := by
  iintro #H
  isplitr <;> iexact H

theorem live_place_pts_uninit_zst_change_dfrac (env : GlobalEnv (BasicMem T)) (p : MrPlace)
    (dq1 dq2 : DFrac) (ty : Ty) (al : Align)
    (hlay : ty.layout? T = some (.Sized Size.ZERO al)) :
    live_place_pts_uninit T env p dq1 ty ⊣⊢@{IProp GF}
      live_place_pts_uninit T env p dq2 ty := by
  have hz : Size.ZERO.bytesNat = 0 := rfl
  refine ⟨?_, ?_⟩
  · exact (live_place_pts_uninit_zst env p dq1 ty Size.ZERO al hlay hz).1.trans
      ((place_pts_uninit_zst_change_dfrac (GF := GF) T env p dq1 dq2 ty al hlay).trans
        (live_place_pts_uninit_zst env p dq2 ty Size.ZERO al hlay hz).2)
  · exact (live_place_pts_uninit_zst env p dq2 ty Size.ZERO al hlay hz).1.trans
      ((place_pts_uninit_zst_change_dfrac (GF := GF) T env p dq2 dq1 ty al hlay).trans
        (live_place_pts_uninit_zst env p dq1 ty Size.ZERO al hlay hz).2)

theorem live_place_pts_zst_change_dfrac (env : GlobalEnv (BasicMem T)) (p : MrPlace)
    (dq1 dq2 : DFrac) (v : MrValue) (ty : Ty) (al : Align)
    (hlay : ty.layout? T = some (.Sized Size.ZERO al)) :
    live_place_pts T env p dq1 v ty ⊣⊢@{IProp GF}
      live_place_pts T env p dq2 v ty := by
  have hz : Size.ZERO.bytesNat = 0 := rfl
  refine ⟨?_, ?_⟩
  · exact (live_place_pts_zst env p dq1 v ty Size.ZERO al hlay hz).1.trans
      ((place_pts_zst_change_dfrac (GF := GF) T env p dq1 dq2 v ty al hlay).trans
        (live_place_pts_zst env p dq2 v ty Size.ZERO al hlay hz).2)
  · exact (live_place_pts_zst env p dq2 v ty Size.ZERO al hlay hz).1.trans
      ((place_pts_zst_change_dfrac (GF := GF) T env p dq2 dq1 v ty al hlay).trans
        (live_place_pts_zst env p dq1 v ty Size.ZERO al hlay hz).2)

/-- Ownership token for a live stack slot (uniform for both ZST `size = 0` and non-ZST `size > 0`).
    For non-ZST slots, 100% of `alloc_alive` lives inside the bytes via `live_slice_pts` / `live_place_pts`;
    for ZST slots (`size = 0`, 0 bytes), `stackSlotTok` carries the full `alloc_alive id kind 0 (.own 1)`. -/
def stackSlotTok (T : Type) [Target T]
    {GF : BundledGFunctors} [BasicMemGS T GF]
    (id : AllocId) (kind : AllocationKind) (baseAddr : Address) (sz : Size) (al : Align) : IProp GF :=
  iprop(alloc_info (T := T) id kind baseAddr sz al ∗
    if sz.bytesNat = 0 then alloc_alive (T := T) id kind sz (.own 1) else emp)

instance instTimelessStackSlotTok (id : AllocId) (kind : AllocationKind) (baseAddr : Address)
    (sz : Size) (al : Align) :
    Timeless (PROP := IProp GF) (stackSlotTok T id kind baseAddr sz al) := by
  unfold stackSlotTok
  split <;> infer_instance

/-- Whole-allocation raw conversion into `stackSlotTok ∗ live_place_pts_raw`. -/
theorem live_place_pts_raw_of_whole_alloc (env : GlobalEnv (BasicMem T))
    (id : AllocId) (kind : AllocationKind) (ba : Address) (sz : Size) (al : Align)
    (bs : SpecList ByteVal) (ty : Ty)
    (hlay : ty.layout? T = some (.Sized sz al))
    (hlen : bs.length = sz.bytesNat)
    (hal : al.isAligned ba = true) :
    let p : MrPlace := ⟨⟨⟨ba, some (id, ())⟩, .none⟩, true⟩
    alloc_info (T := T) id kind ba sz al ∗
      alloc_alive (T := T) id kind sz (.own 1) ∗
      alloc_slice_pts (T := T) id Size.ZERO (.own 1) bs ⊢@{IProp GF}
      stackSlotTok T id kind ba sz al ∗
        live_place_pts_raw T env p (.own 1) bs ty := by
  intro p
  have hlay_ret : ty.layout T = .ret (.Sized sz al) :=
    Ty.layout_eq_ret_of_layout? T ty (.Sized sz al) hlay
  have hp : p.aligned = true ∧
      p.ptr.thin_pointer.provenance = some (id, ()) ∧
      Size.ZERO.bytes = p.ptr.thin_pointer.addr - ba ∧
      ty.layout? T = some (.Sized sz al) ∧
      ty.layout T = .ret (.Sized sz al) ∧
      al.isAligned p.ptr.thin_pointer.addr = true ∧
      bs.length = sz.bytesNat :=
    ⟨rfl, rfl, by simp [p, Size.ZERO, Size.bytes], hlay, hlay_ret, by simpa [p] using hal, hlen⟩
  by_cases hz : sz.bytesNat = 0
  · have hbs : bs = [] := List.length_eq_zero_iff.mp (hlen.trans hz)
    subst hbs
    iintro ⟨#Hinfo, Hal, _⟩
    isplitl [Hal]
    · unfold stackSlotTok
      simp only [hz, ↓reduceIte]
      iframe Hinfo Hal
    · unfold live_place_pts_raw
      iexists id, kind, ba, sz, al, Size.ZERO, sz, al
      isplitr; · ipureintro; exact hp
      isplitr; · iexact Hinfo
      iapply (live_slice_pts_nil id Size.ZERO (.own 1)).mpr
      itrivial
  · have hpos : sz.bytesNat > 0 := Nat.pos_of_ne_zero hz
    iintro ⟨#Hinfo, Hal, Hsl⟩
    ihave ⟨_, Hlive⟩ := (live_slice_pts_of_whole_alloc id kind ba sz al (.own 1) bs hlen hpos).mp $$ [Hal Hsl]
    · isplitr; · iexact Hinfo
      iframe Hal Hsl
    isplitr [Hlive]
    · unfold stackSlotTok
      simp only [hz, ↓reduceIte]
      isplitr; · iexact Hinfo
      itrivial
    · unfold live_place_pts_raw
      iexists id, kind, ba, sz, al, Size.ZERO, sz, al
      isplitr; · ipureintro; exact hp
      iframe Hinfo Hlive

/-- Exact whole-allocation conversion from `alloc_info ∗ alloc_alive ∗ alloc_slice_pts` to
    `stackSlotTok ∗ live_place_pts_uninit`, uniform for both ZST (`sz = 0`) and non-ZST (`sz > 0`). -/
theorem live_place_pts_uninit_of_whole_alloc (env : GlobalEnv (BasicMem T))
    (id : AllocId) (kind : AllocationKind) (ba : Address) (sz : Size) (al : Align)
    (bs : SpecList ByteVal) (ty : Ty)
    (hlay : ty.layout? T = some (.Sized sz al))
    (hlen : bs.length = sz.bytesNat)
    (hal : al.isAligned ba = true) :
    let p : MrPlace := ⟨⟨⟨ba, some (id, ())⟩, .none⟩, true⟩
    alloc_info (T := T) id kind ba sz al ∗
      alloc_alive (T := T) id kind sz (.own 1) ∗
      alloc_slice_pts (T := T) id Size.ZERO (.own 1) bs ⊢@{IProp GF}
      stackSlotTok T id kind ba sz al ∗
        live_place_pts_uninit T env p (.own 1) ty := by
  intro p
  iintro H
  icases live_place_pts_raw_of_whole_alloc env id kind ba sz al bs ty hlay hlen hal $$ H with ⟨Htok, Hraw⟩
  isplitl [Htok]; · iexact Htok
  iapply live_place_pts_raw_to_uninit; iexact Hraw

/-- Exact converse whole-allocation conversion from `stackSlotTok ∗ live_place_pts_uninit` back to
    `alloc_info ∗ alloc_alive ∗ alloc_slice_pts`, uniform for both ZST (`sz = 0`) and non-ZST (`sz > 0`). -/
theorem live_place_pts_uninit_to_whole_alloc (env : GlobalEnv (BasicMem T))
    (id : AllocId) (kind : AllocationKind) (ba : Address) (sz : Size) (al : Align)
    (ty : Ty) (hlay : ty.layout? T = some (.Sized sz al)) :
    let p : MrPlace := ⟨⟨⟨ba, some (id, ())⟩, .none⟩, true⟩
    stackSlotTok T id kind ba sz al ∗
      live_place_pts_uninit T env p (.own 1) ty ⊢@{IProp GF}
      ∃ bs : SpecList ByteVal,
        ⌜bs.length = sz.bytesNat⌝ ∗
        alloc_info (T := T) id kind ba sz al ∗
        alloc_alive (T := T) id kind sz (.own 1) ∗
        alloc_slice_pts (T := T) id Size.ZERO (.own 1) bs := by
  intro p
  unfold stackSlotTok live_place_pts_uninit live_place_pts_raw
  iintro ⟨⟨#Hinfo, Htok_al⟩, ⟨%bs, %id', %k', %ba', %asz', %aal', %off', %sz', %al', %hp, #Hinfo', Hsl⟩⟩
  have hid : id = id' := by
    have h1 : p.ptr.thin_pointer.provenance = some (id', ()) := hp.2.1
    simp only [p] at h1
    cases h1; rfl
  rcases hid with rfl
  ihave %heq := alloc_info_agree (T := T) id kind k' ba ba' sz asz' al aal' $$ Hinfo Hinfo'
  obtain ⟨hk, hba, hsz, hal⟩ := heq
  subst k'; subst ba'; subst asz'; subst aal'
  have hsz_eq : sz = sz' := by
    have h1 := hp.2.2.2.1; rw [hlay] at h1; cases h1; rfl
  subst sz'
  have hoff0 : off' = Size.ZERO := by
    cases off' with | mk r =>
    have h1 : (r : Int) = ba - ba := by simpa [p, Size.bytes] using hp.2.2.1
    congr 1; omega
  subst hoff0
  have hlen : bs.length = sz.bytesNat := hp.2.2.2.2.2.2
  by_cases hz : sz.bytesNat = 0
  · have hbs : bs = [] := List.length_eq_zero_iff.mp (hlen.trans hz)
    subst hbs
    ihave Htok_al' := (show (if sz.bytesNat = 0 then alloc_alive (T := T) (GF := GF) id kind sz (.own 1) else emp) ⊢@{IProp GF}
        alloc_alive (T := T) id kind sz (.own 1) from by
      simp only [hz, ↓reduceIte]; exact .rfl) $$ Htok_al
    iexists []
    isplitr; · ipureintro; exact hlen
    isplitr; · iexact Hinfo
    isplitl [Htok_al']; · iexact Htok_al'
    unfold alloc_slice_pts; itrivial
  · have hpos : sz.bytesNat > 0 := Nat.pos_of_ne_zero hz
    ihave ⟨_, Hal, Hraw_sl⟩ := (live_slice_pts_of_whole_alloc id kind ba sz al (.own 1) bs hlen hpos).mpr $$ [Hsl]
    · isplitr; · iexact Hinfo
      iexact Hsl
    iexists bs
    isplitr; · ipureintro; exact hlen
    isplitr; · iexact Hinfo
    iframe Hal Hraw_sl

/-- Whole-allocation conversion from `stackSlotTok ∗ live_place_pts` back to raw allocation ownership. -/
theorem live_place_pts_to_whole_alloc (env : GlobalEnv (BasicMem T))
    (id : AllocId) (kind : AllocationKind) (ba : Address) (sz : Size) (al : Align)
    (v : MrValue) (ty : Ty) (hlay : ty.layout? T = some (.Sized sz al)) :
    let p : MrPlace := ⟨⟨⟨ba, some (id, ())⟩, .none⟩, true⟩
    stackSlotTok T id kind ba sz al ∗
      live_place_pts T env p (.own 1) v ty ⊢@{IProp GF}
      ∃ bs : SpecList ByteVal,
        ⌜bs.length = sz.bytesNat⌝ ∗
        alloc_info (T := T) id kind ba sz al ∗
        alloc_alive (T := T) id kind sz (.own 1) ∗
        alloc_slice_pts (T := T) id Size.ZERO (.own 1) bs := by
  intro p
  iintro ⟨Htok, Hpts⟩
  ihave Hun := live_place_pts_to_uninit env p (.own 1) v ty $$ Hpts
  iapply live_place_pts_uninit_to_whole_alloc env id kind ba sz al ty hlay
  iframe Htok Hun

/-- Extract proportional `alloc_alive` from non-ZST `live_place_pts` with `.own q`, returning a closing wand. -/
theorem live_place_pts_extract_alive (env : GlobalEnv (BasicMem T))
    (p : MrPlace) (q : Qp) (v : MrValue) (ty : Ty)
    (sz : Size) (al : Align) (hlay : ty.layout? T = some (.Sized sz al))
    (hpos : sz.bytesNat > 0) :
    live_place_pts T env p (.own q) v ty ⊢@{IProp GF}
      ∃ id kind base_addr alloc_sz alloc_al,
        ⌜p.ptr.thin_pointer.provenance = some (id, ()) ∧ alloc_sz.bytesNat > 0⌝ ∗
        alloc_info (T := T) id kind base_addr alloc_sz alloc_al ∗
        alloc_alive (T := T) id kind alloc_sz
          (.own (q * qpMulNat sz.bytesNat hpos (qp_nat_inv_default alloc_sz.bytesNat))) ∗
        (alloc_alive (T := T) id kind alloc_sz
          (.own (q * qpMulNat sz.bytesNat hpos (qp_nat_inv_default alloc_sz.bytesNat))) -∗
          live_place_pts T env p (.own q) v ty) := by
  iintro Hpts
  icases (live_place_pts_to_raw_and_alive env p (.own q) v ty sz al hlay hpos).mp $$ Hpts with
    ⟨%id, %kind, %ba, %asz, %aal, %hpa, #Hi, Hraw, Hal⟩
  iexists id, kind, ba, asz, aal
  isplitr; · ipureintro; exact hpa
  isplitr; · iexact Hi
  isplitl [Hal]; · rw [← scaleDFrac_own]; iexact Hal
  iintro Hal'
  iapply (live_place_pts_to_raw_and_alive env p (.own q) v ty sz al hlay hpos).mpr
  iexists id, kind, ba, asz, aal
  isplitr; · ipureintro; exact hpa
  isplitr; · iexact Hi
  isplitl [Hraw]; · iexact Hraw
  rw [scaleDFrac_own]; iexact Hal'

/-- Extract proportional `alloc_alive` from non-ZST `live_place_pts_uninit` with `.own q`, returning a closing wand. -/
theorem live_place_pts_uninit_extract_alive (env : GlobalEnv (BasicMem T))
    (p : MrPlace) (q : Qp) (ty : Ty)
    (sz : Size) (al : Align) (hlay : ty.layout? T = some (.Sized sz al))
    (hpos : sz.bytesNat > 0) :
    live_place_pts_uninit T env p (.own q) ty ⊢@{IProp GF}
      ∃ id kind base_addr alloc_sz alloc_al,
        ⌜p.ptr.thin_pointer.provenance = some (id, ()) ∧ alloc_sz.bytesNat > 0⌝ ∗
        alloc_info (T := T) id kind base_addr alloc_sz alloc_al ∗
        alloc_alive (T := T) id kind alloc_sz
          (.own (q * qpMulNat sz.bytesNat hpos (qp_nat_inv_default alloc_sz.bytesNat))) ∗
        (alloc_alive (T := T) id kind alloc_sz
          (.own (q * qpMulNat sz.bytesNat hpos (qp_nat_inv_default alloc_sz.bytesNat))) -∗
          live_place_pts_uninit T env p (.own q) ty) := by
  iintro Hun
  icases (live_place_pts_uninit_to_raw_and_alive env p (.own q) ty sz al hlay hpos).mp $$ Hun with
    ⟨%id, %kind, %ba, %asz, %aal, %hpa, #Hi, Hraw, Hal⟩
  iexists id, kind, ba, asz, aal
  isplitr; · ipureintro; exact hpa
  isplitr; · iexact Hi
  isplitl [Hal]; · rw [← scaleDFrac_own]; iexact Hal
  iintro Hal'
  iapply (live_place_pts_uninit_to_raw_and_alive env p (.own q) ty sz al hlay hpos).mpr
  iexists id, kind, ba, asz, aal
  isplitr; · ipureintro; exact hpa
  isplitr; · iexact Hi
  isplitl [Hraw]; · iexact Hraw
  rw [scaleDFrac_own]; iexact Hal'

/-- Frame-preserving accessor splitting non-ZST `live_place_pts` into `place_pts` + `alloc_alive`,
    with a closing wand back to `live_place_pts`. -/
theorem live_place_pts_with_alive_acc (env : GlobalEnv (BasicMem T))
    (p : MrPlace) (dq : DFrac) (v : MrValue) (ty : Ty)
    (sz : Size) (al : Align) (hlay : ty.layout? T = some (.Sized sz al))
    (hpos : sz.bytesNat > 0) :
    live_place_pts T env p dq v ty ⊢@{IProp GF}
      ∃ id kind base_addr alloc_sz alloc_al,
        ⌜p.ptr.thin_pointer.provenance = some (id, ()) ∧ alloc_sz.bytesNat > 0⌝ ∗
        alloc_info (T := T) id kind base_addr alloc_sz alloc_al ∗
        place_pts T env p dq v ty ∗
        alloc_alive (T := T) id kind alloc_sz
          (scaleDFrac dq (qpMulNat sz.bytesNat hpos (qp_nat_inv_default alloc_sz.bytesNat))) ∗
        (place_pts T env p dq v ty -∗
          alloc_alive (T := T) id kind alloc_sz
            (scaleDFrac dq (qpMulNat sz.bytesNat hpos (qp_nat_inv_default alloc_sz.bytesNat))) -∗
          live_place_pts T env p dq v ty) := by
  iintro Hpts
  icases (live_place_pts_to_raw_and_alive env p dq v ty sz al hlay hpos).mp $$ Hpts with
    ⟨%id, %kind, %ba, %asz, %aal, %hpa, #Hi, Hraw, Hal⟩
  iexists id, kind, ba, asz, aal
  isplitr; · ipureintro; exact hpa
  isplitr; · iexact Hi
  isplitl [Hraw]; · iexact Hraw
  isplitl [Hal]; · iexact Hal
  iintro Hraw' Hal'
  iapply (live_place_pts_to_raw_and_alive env p dq v ty sz al hlay hpos).mpr
  iexists id, kind, ba, asz, aal
  isplitr; · ipureintro; exact hpa
  iframe Hi Hraw' Hal'

/-- Frame-preserving write accessor splitting non-ZST `live_place_pts` into `place_pts` + `alloc_alive`,
    allowing mutation to any value `v'` (or deinit to `live_place_pts_uninit`) upon closing. -/
theorem live_place_pts_with_alive_acc_write (env : GlobalEnv (BasicMem T))
    (p : MrPlace) (dq : DFrac) (v : MrValue) (ty : Ty)
    (sz : Size) (al : Align) (hlay : ty.layout? T = some (.Sized sz al))
    (hpos : sz.bytesNat > 0) :
    live_place_pts T env p dq v ty ⊢@{IProp GF}
      ∃ id kind base_addr alloc_sz alloc_al,
        ⌜p.ptr.thin_pointer.provenance = some (id, ()) ∧ alloc_sz.bytesNat > 0⌝ ∗
        alloc_info (T := T) id kind base_addr alloc_sz alloc_al ∗
        place_pts T env p dq v ty ∗
        alloc_alive (T := T) id kind alloc_sz
          (scaleDFrac dq (qpMulNat sz.bytesNat hpos (qp_nat_inv_default alloc_sz.bytesNat))) ∗
        ((∀ v', place_pts T env p dq v' ty -∗
          alloc_alive (T := T) id kind alloc_sz
            (scaleDFrac dq (qpMulNat sz.bytesNat hpos (qp_nat_inv_default alloc_sz.bytesNat))) -∗
          live_place_pts T env p dq v' ty) ∧
         (place_pts_uninit T env p dq ty -∗
          alloc_alive (T := T) id kind alloc_sz
            (scaleDFrac dq (qpMulNat sz.bytesNat hpos (qp_nat_inv_default alloc_sz.bytesNat))) -∗
          live_place_pts_uninit T env p dq ty)) := by
  iintro Hpts
  icases (live_place_pts_to_raw_and_alive env p dq v ty sz al hlay hpos).mp $$ Hpts with
    ⟨%id, %kind, %ba, %asz, %aal, %hpa, #Hi, Hraw, Hal⟩
  iexists id, kind, ba, asz, aal
  isplitr; · ipureintro; exact hpa
  isplitr; · iexact Hi
  isplitl [Hraw]; · iexact Hraw
  isplitl [Hal]; · iexact Hal
  isplit
  · iintro %v' Hraw' Hal'
    iapply (live_place_pts_to_raw_and_alive env p dq v' ty sz al hlay hpos).mpr
    iexists id, kind, ba, asz, aal
    isplitr; · ipureintro; exact hpa
    iframe Hi Hraw' Hal'
  · iintro Hun' Hal'
    iapply (live_place_pts_uninit_to_raw_and_alive env p dq ty sz al hlay hpos).mpr
    iexists id, kind, ba, asz, aal
    isplitr; · ipureintro; exact hpa
    iframe Hi Hun' Hal'

/-- Frame-preserving accessor splitting non-ZST `live_place_pts_uninit` into `place_pts_uninit` + `alloc_alive`,
    allowing initialization to any `live_place_pts ... v' ty` or remaining `live_place_pts_uninit`. -/
theorem live_place_pts_uninit_with_alive_acc (env : GlobalEnv (BasicMem T))
    (p : MrPlace) (dq : DFrac) (ty : Ty)
    (sz : Size) (al : Align) (hlay : ty.layout? T = some (.Sized sz al))
    (hpos : sz.bytesNat > 0) :
    live_place_pts_uninit T env p dq ty ⊢@{IProp GF}
      ∃ id kind base_addr alloc_sz alloc_al,
        ⌜p.ptr.thin_pointer.provenance = some (id, ()) ∧ alloc_sz.bytesNat > 0⌝ ∗
        alloc_info (T := T) id kind base_addr alloc_sz alloc_al ∗
        place_pts_uninit T env p dq ty ∗
        alloc_alive (T := T) id kind alloc_sz
          (scaleDFrac dq (qpMulNat sz.bytesNat hpos (qp_nat_inv_default alloc_sz.bytesNat))) ∗
        ((∀ v', place_pts T env p dq v' ty -∗
          alloc_alive (T := T) id kind alloc_sz
            (scaleDFrac dq (qpMulNat sz.bytesNat hpos (qp_nat_inv_default alloc_sz.bytesNat))) -∗
          live_place_pts T env p dq v' ty) ∧
         (place_pts_uninit T env p dq ty -∗
          alloc_alive (T := T) id kind alloc_sz
            (scaleDFrac dq (qpMulNat sz.bytesNat hpos (qp_nat_inv_default alloc_sz.bytesNat))) -∗
          live_place_pts_uninit T env p dq ty)) := by
  iintro Hun
  icases (live_place_pts_uninit_to_raw_and_alive env p dq ty sz al hlay hpos).mp $$ Hun with
    ⟨%id, %kind, %ba, %asz, %aal, %hpa, #Hi, Hraw, Hal⟩
  iexists id, kind, ba, asz, aal
  isplitr; · ipureintro; exact hpa
  isplitr; · iexact Hi
  isplitl [Hraw]; · iexact Hraw
  isplitl [Hal]; · iexact Hal
  isplit
  · iintro %v' Hraw' Hal'
    iapply (live_place_pts_to_raw_and_alive env p dq v' ty sz al hlay hpos).mpr
    iexists id, kind, ba, asz, aal
    isplitr; · ipureintro; exact hpa
    iframe Hi Hraw' Hal'
  · iintro Hun' Hal'
    iapply (live_place_pts_uninit_to_raw_and_alive env p dq ty sz al hlay hpos).mpr
    iexists id, kind, ba, asz, aal
    isplitr; · ipureintro; exact hpa
    iframe Hi Hun' Hal'

/-- Persistent allocation-bounds witness for `p` of size `sz`: states that for non-ZST `sz`,
    `[p.addr - base_addr, p.addr - base_addr + sz.bytes)` fits inside `[0, alloc_sz.bytes)`.
    Combined with `live_place_pts` (which owns `alloc_alive`), this builds `ptr_inbounds_alive`
    without extra `alloc_alive` resources. -/
def live_place_inbounds (T : Type) [Target T] {GF : BundledGFunctors} [BasicMemGS T GF]
    (p : MrPlace) (sz : Size) : IProp GF :=
  if sz.bytesNat = 0 then emp
  else iprop(∃ id kind ba asz aal,
    ⌜p.ptr.thin_pointer.provenance = some (id, ()) ∧
      0 ≤ p.ptr.thin_pointer.addr - ba ∧
      (p.ptr.thin_pointer.addr - ba) + sz.bytes ≤ asz.bytes⌝ ∗
    alloc_info (T := T) id kind ba asz aal)

instance instPersistentLivePlaceInbounds (p : MrPlace) (sz : Size) :
    Persistent (PROP := IProp GF) (live_place_inbounds T p sz) := by
  unfold live_place_inbounds
  split <;> infer_instance

instance instTimelessLivePlaceInbounds (p : MrPlace) (sz : Size) :
    Timeless (PROP := IProp GF) (live_place_inbounds T p sz) := by
  unfold live_place_inbounds
  split <;> infer_instance

theorem live_place_inbounds_of_whole_alloc (id : AllocId) (kind : AllocationKind)
    (ba : Address) (sz : Size) (al : Align) :
    let p : MrPlace := ⟨⟨⟨ba, some (id, ())⟩, .none⟩, true⟩
    alloc_info (T := T) id kind ba sz al ⊢@{IProp GF} live_place_inbounds T p sz := by
  intro p
  iintro #Hinfo
  unfold live_place_inbounds
  split
  · itrivial
  · iexists id, kind, ba, sz, al
    isplitr; · ipureintro; refine ⟨rfl, ?_, ?_⟩ <;> simp [p]
    iexact Hinfo

theorem live_place_inbounds_offset (p : MrPlace) (parentSz : Size)
    (off : Offset) (childSz : Size) (hfit : off.raw + childSz.raw ≤ parentSz.raw) :
    live_place_inbounds T p parentSz ⊢@{IProp GF}
      live_place_inbounds T (placeOffset p off) childSz := by
  by_cases hz : childSz.bytesNat = 0
  · iintro _; unfold live_place_inbounds; simp only [hz, ↓reduceIte]; itrivial
  · have hpos_p : parentSz.bytesNat ≠ 0 := by simp only [Size.bytesNat] at hz ⊢; omega
    unfold live_place_inbounds
    simp only [hpos_p, hz, ↓reduceIte]
    iintro ⟨%id, %kind, %ba, %asz, %aal, ⟨%hprov, %hge, %hle⟩, #Hinfo⟩
    iexists id, kind, ba, asz, aal
    isplitr
    · ipureintro
      simp only [Size.bytes, Int.ofNat_eq_natCast] at hge hle
      refine ⟨hprov, ?_, ?_⟩
      · simp only [placeOffset_addr, Size.bytes, Int.ofNat_eq_natCast]
        rw [Int.sub_eq_add_neg, Int.add_right_comm, ← Int.sub_eq_add_neg]
        exact Int.add_nonneg hge (Int.natCast_nonneg _)
      · simp only [placeOffset_addr, Size.bytes, Int.ofNat_eq_natCast]
        conv => lhs; lhs; rw [Int.sub_eq_add_neg, Int.add_right_comm, ← Int.sub_eq_add_neg]
        rw [Int.add_assoc]
        have hle_nat : (off.raw : Int) + (childSz.raw : Int) ≤ (parentSz.raw : Int) := by
          exact_mod_cast hfit
        exact Int.le_trans (Int.add_le_add_left hle_nat _) hle
    · iexact Hinfo

/-- Combine `live_place_pts` + `live_place_inbounds` to obtain `place_pts ∗ ptr_inbounds_alive`
    and a closing wand back to `live_place_pts`. -/
theorem live_place_pts_to_ptr_inbounds_acc (env : GlobalEnv (BasicMem T))
    (p : MrPlace) (dq : DFrac) (v : MrValue) (ty : Ty)
    (sz : Size) (al : Align) (hlay : ty.layout? T = some (.Sized sz al)) :
    live_place_pts T env p dq v ty ∗ live_place_inbounds T p sz ⊢@{IProp GF}
      ∃ dq_alive,
        place_pts T env p dq v ty ∗
        ptr_inbounds_alive T p.ptr.thin_pointer sz.bytes dq_alive ∗
        (place_pts T env p dq v ty -∗
          ptr_inbounds_alive T p.ptr.thin_pointer sz.bytes dq_alive -∗
          live_place_pts T env p dq v ty) := by
  by_cases hz : sz.bytesNat = 0
  · have hz_b : sz.bytes = 0 := by simp [Size.bytes]; exact hz
    iintro ⟨Hpts, _⟩
    iexists .discard
    isplitl [Hpts]
    · iapply (live_place_pts_zst env p dq v ty sz al hlay hz).mp; iexact Hpts
    isplitr
    · unfold ptr_inbounds_alive; simp only [hz_b, ↓reduceIte]; itrivial
    · iintro Hpts' _
      iapply (live_place_pts_zst env p dq v ty sz al hlay hz).mpr; iexact Hpts'
  · have hpos : sz.bytesNat > 0 := Nat.pos_of_ne_zero hz
    have hne : sz.bytes ≠ 0 := by simp [Size.bytes]; exact hz
    have hgt0 : sz.bytes > 0 := by
      change (sz.raw : Int) > 0; simp [Size.bytesNat] at hpos; omega
    have hinb_eq : live_place_inbounds (T := T) (GF := GF) p sz =
        iprop(∃ id kind ba asz aal,
          ⌜p.ptr.thin_pointer.provenance = some (id, ()) ∧
            0 ≤ p.ptr.thin_pointer.addr - ba ∧
            (p.ptr.thin_pointer.addr - ba) + sz.bytes ≤ asz.bytes⌝ ∗
          alloc_info (T := T) id kind ba asz aal) := by
      unfold live_place_inbounds; simp only [hz, ↓reduceIte]
    have hpi_eq : ∀ dq', (ptr_inbounds_alive (T := T) (GF := GF) p.ptr.thin_pointer sz.bytes dq' : IProp GF) =
        iprop(∃ id kind base_addr alloc_sz alloc_al,
          ⌜p.ptr.thin_pointer.provenance = some (id, ()) ∧
            0 ≤ p.ptr.thin_pointer.addr - base_addr ∧
            (p.ptr.thin_pointer.addr - base_addr) + (sz.bytes.natAbs : Int) ≤ alloc_sz.bytes⌝ ∗
          alloc_info (T := T) id kind base_addr alloc_sz alloc_al ∗
          alloc_alive (T := T) id kind alloc_sz dq') := by
      intro dq'; unfold ptr_inbounds_alive; simp only [hne, hgt0, ↓reduceIte]
    rw [hinb_eq]
    iintro ⟨Hpts, ⟨%id0, %kind0, %ba0, %asz0, %aal0, ⟨%hprov0, %hge0, %hle0⟩, #Hinfo0⟩⟩
    icases live_place_pts_with_alive_acc env p dq v ty sz al hlay hpos $$ Hpts with
      ⟨%id, %kind, %ba, %asz, %aal, ⟨%hprov, %hasz⟩, #Hinfo, Hraw, Hal, Hclose⟩
    have hid : id = id0 := by rw [hprov0] at hprov; cases hprov; rfl
    rcases hid with rfl
    ihave %heq := alloc_info_agree (T := T) id kind kind0 ba ba0 asz asz0 aal aal0 $$ Hinfo Hinfo0
    obtain ⟨hk0, hba0, hsz0, hal0⟩ := heq
    subst kind0; subst ba0; subst asz0; subst aal0
    let dq_al := scaleDFrac dq (qpMulNat sz.bytesNat hpos (qp_nat_inv_default asz.bytesNat))
    iexists dq_al
    isplitl [Hraw]; · iexact Hraw
    isplitl [Hal]
    · rw [hpi_eq dq_al]
      have hlen_nat : (sz.bytes.natAbs : Int) = sz.bytes := by
        simp [Size.bytes]
      iexists id, kind, ba, asz, aal
      isplitr
      · ipureintro
        refine ⟨hprov0, hge0, ?_⟩
        rw [hlen_nat]; exact hle0
      · iframe Hinfo0 Hal
    · rw [hpi_eq dq_al]
      iintro Hraw' ⟨%id', %k', %ba', %asz', %aal', ⟨%hprov', _, _⟩, #Hi', Hal'⟩
      have hid' : id = id' := by rw [hprov'] at hprov; cases hprov; rfl
      rcases hid' with rfl
      ihave %heq' := alloc_info_agree (T := T) id kind k' ba ba' asz asz' aal aal' $$ Hinfo0 Hi'
      obtain ⟨hk', hba', hsz', hal'⟩ := heq'
      subst k'; subst ba'; subst asz'; subst aal'
      iapply Hclose $$ Hraw' Hal'

end UninitAndStackSlot

/-! ## Section 2: `live_place_pts` Tuple / Struct Algebra (Arbitrary `#[repr(Rust)]` Offsets & Padding) -/

section LiveTupleAlgebra

variable {T : Type} [Target T] {GF : BundledGFunctors} [G : BasicMemGS T GF]

theorem complementGapsSorted_sum (cursor : Nat) (totalSize : Size) :
    ∀ (ivs : List (Offset × Size)),
      cursor ≤ totalSize.raw →
      (∀ iv ∈ ivs, cursor ≤ iv.1.raw) →
      (∀ iv ∈ ivs, iv.1.raw + iv.2.raw ≤ totalSize.raw) →
      ivs.Pairwise (fun a b => a.1.raw + a.2.raw ≤ b.1.raw) →
      (ivs.map (fun iv => iv.2.bytesNat)).sum +
        ((complementGapsSorted cursor totalSize ivs).map (fun g => g.2.bytesNat)).sum =
        totalSize.raw - cursor
  | [], hcur, _, _, _ => by
    simp only [complementGapsSorted, List.map_nil, List.map_cons, List.sum_nil, List.sum_cons,
      Nat.zero_add, Nat.add_zero, Size.bytesNat]
  | (o, sz) :: rest, hcur, hstart, hb, hpw => by
    have ho_cur : cursor ≤ o.raw := hstart (o, sz) (by simp)
    have ho_end : o.raw + sz.raw ≤ totalSize.raw := hb (o, sz) (by simp)
    have hpw_c := List.pairwise_cons.mp hpw
    have ih := complementGapsSorted_sum (o.raw + sz.raw) totalSize rest ho_end
      (fun iv hiv => hpw_c.1 iv hiv)
      (fun iv hiv => hb iv (List.mem_cons_of_mem _ hiv))
      hpw_c.2
    simp only [complementGapsSorted, List.map_cons, List.sum_cons, Size.bytesNat] at ih ⊢
    omega

private theorem list_perm_sum_eq_nat {l1 l2 : List Nat} (hp : l1.Perm l2) : l1.sum = l2.sum := by
  induction hp with
  | nil => rfl
  | cons _ _ ih => simp only [List.sum_cons, ih]
  | swap _ _ _ => simp only [List.sum_cons]; omega
  | trans _ _ ih1 ih2 => exact ih1.trans ih2

theorem complementGaps_sum (totalSize : Size) (ivs : List (Offset × Size))
    (hb : ∀ iv ∈ ivs, iv.1.raw + iv.2.raw ≤ totalSize.raw)
    (hpw : ivs.Pairwise (fun a b => a.1.raw + a.2.raw ≤ b.1.raw ∨ b.1.raw + b.2.raw ≤ a.1.raw)) :
    (ivs.map (fun iv => iv.2.bytesNat)).sum +
      ((complementGaps totalSize ivs).map (fun g => g.2.bytesNat)).sum = totalSize.bytesNat := by
  have hperm := sortIntervals_perm ivs
  have hsum_perm : (ivs.map (fun iv => iv.2.bytesNat)).sum =
      ((sortIntervals ivs).map (fun iv => iv.2.bytesNat)).sum :=
    (list_perm_sum_eq_nat (hperm.map _)).symm
  rw [hsum_perm]
  unfold complementGaps
  have h := complementGapsSorted_sum 0 totalSize (sortIntervals ivs) (Nat.zero_le _)
    (fun _ _ => Nat.zero_le _) (fun iv hiv => hb iv (hperm.mem_iff.mp hiv))
    (sortIntervals_pairwise ivs hpw)
  simpa [Size.bytesNat] using h

/-- Uniform `live_place_pts_raw` ↔ `place_pts_raw ∗ alloc_alive_nat` given `alloc_info` and provenance `id`. -/
theorem live_place_pts_raw_iff_place_pts_raw_and_alive_nat
    (env : GlobalEnv (BasicMem T)) (p : MrPlace) (dq : DFrac)
    (bs : SpecList ByteVal) (ty : Ty) (sz : Size) (al : Align)
    (id : AllocId) (kind : AllocationKind) (ba : Address) (asz : Size) (aal : Align)
    (hasz : asz.bytesNat > 0)
    (hlay : ty.layout? T = some (.Sized sz al))
    (hprov : p.ptr.thin_pointer.provenance = some (id, ())) :
    alloc_info (T := T) id kind ba asz aal ∗ live_place_pts_raw T env p dq bs ty ⊣⊢@{IProp GF}
      alloc_info (T := T) id kind ba asz aal ∗
        place_pts_raw T env p dq bs ty ∗
        alloc_alive_nat T id kind asz dq (qp_nat_inv asz.bytesNat hasz) sz.bytesNat := by
  by_cases hz : sz.bytesNat = 0
  · have h0 : alloc_alive_nat T id kind asz dq (qp_nat_inv asz.bytesNat hasz) sz.bytesNat ⊣⊢@{IProp GF} emp := by
      rw [hz]; exact alloc_alive_nat_zero (GF := GF) id kind asz dq _
    rw [h0.to_eq]
    have hlz := live_place_pts_raw_zst (GF := GF) env p dq bs ty sz al hlay hz
    isplit
    · iintro ⟨#Hi, Hlive⟩
      isplitr; · iexact Hi
      isplitl [Hlive]
      · iapply hlz.mp; iexact Hlive
      · itrivial
    · iintro ⟨#Hi, Hraw, _⟩
      isplitr; · iexact Hi
      iapply hlz.mpr; iexact Hraw
  · have hpos : sz.bytesNat > 0 := Nat.pos_of_ne_zero hz
    rw [(alloc_alive_nat_pos (GF := GF) id kind asz dq _ sz.bytesNat hpos).to_eq]
    isplit
    · iintro ⟨#Hi, Hlive⟩
      icases (live_place_pts_raw_to_raw_and_alive env p dq bs ty sz al hlay hpos).mp $$ Hlive with
        ⟨%id', %k', %ba', %asz', %aal', ⟨%hprov', %hasz'⟩, #Hi', Hraw, Hal⟩
      have hid : id = id' := by rw [hprov] at hprov'; cases hprov'; rfl
      rcases hid with rfl
      ihave %heq := alloc_info_agree (T := T) id kind k' ba ba' asz asz' aal aal' $$ Hi Hi'
      obtain ⟨hk, hba, hsz, hal⟩ := heq
      subst k'; subst ba'; subst asz'; subst aal'
      isplitr; · iexact Hi
      isplitl [Hraw]; · iexact Hraw
      rw [qp_nat_inv_default_pos asz.bytesNat hasz]
      iexact Hal
    · iintro ⟨#Hi, Hraw, Hal⟩
      isplitr; · iexact Hi
      iapply (live_place_pts_raw_to_raw_and_alive env p dq bs ty sz al hlay hpos).mpr
      iexists id, kind, ba, asz, aal
      isplitr; · ipureintro; exact ⟨hprov, hasz⟩
      isplitr; · iexact Hi
      isplitl [Hraw]; · iexact Hraw
      rw [qp_nat_inv_default_pos asz.bytesNat hasz]
      iexact Hal

/-- Uniform `live_place_pts` ↔ `place_pts ∗ alloc_alive_nat` given `alloc_info` and provenance `id`. -/
theorem live_place_pts_iff_place_pts_and_alive_nat
    (env : GlobalEnv (BasicMem T)) (p : MrPlace) (dq : DFrac)
    (v : MrValue) (ty : Ty) (sz : Size) (al : Align)
    (id : AllocId) (kind : AllocationKind) (ba : Address) (asz : Size) (aal : Align)
    (hasz : asz.bytesNat > 0)
    (hlay : ty.layout? T = some (.Sized sz al))
    (hprov : p.ptr.thin_pointer.provenance = some (id, ())) :
    alloc_info (T := T) id kind ba asz aal ∗ live_place_pts T env p dq v ty ⊣⊢@{IProp GF}
      alloc_info (T := T) id kind ba asz aal ∗
        place_pts T env p dq v ty ∗
        alloc_alive_nat T id kind asz dq (qp_nat_inv asz.bytesNat hasz) sz.bytesNat := by
  by_cases hz : sz.bytesNat = 0
  · have h0 : alloc_alive_nat T id kind asz dq (qp_nat_inv asz.bytesNat hasz) sz.bytesNat ⊣⊢@{IProp GF} emp := by
      rw [hz]; exact alloc_alive_nat_zero (GF := GF) id kind asz dq _
    rw [h0.to_eq]
    have hlz := live_place_pts_zst (GF := GF) env p dq v ty sz al hlay hz
    isplit
    · iintro ⟨#Hi, Hlive⟩
      isplitr; · iexact Hi
      isplitl [Hlive]
      · iapply hlz.mp; iexact Hlive
      · itrivial
    · iintro ⟨#Hi, Hpts, _⟩
      isplitr; · iexact Hi
      iapply hlz.mpr; iexact Hpts
  · have hpos : sz.bytesNat > 0 := Nat.pos_of_ne_zero hz
    rw [(alloc_alive_nat_pos (GF := GF) id kind asz dq _ sz.bytesNat hpos).to_eq]
    isplit
    · iintro ⟨#Hi, Hlive⟩
      icases (live_place_pts_to_raw_and_alive env p dq v ty sz al hlay hpos).mp $$ Hlive with
        ⟨%id', %k', %ba', %asz', %aal', ⟨%hprov', %hasz'⟩, #Hi', Hpts, Hal⟩
      have hid : id = id' := by rw [hprov] at hprov'; cases hprov'; rfl
      rcases hid with rfl
      ihave %heq := alloc_info_agree (T := T) id kind k' ba ba' asz asz' aal aal' $$ Hi Hi'
      obtain ⟨hk, hba, hsz, hal⟩ := heq
      subst k'; subst ba'; subst asz'; subst aal'
      isplitr; · iexact Hi
      isplitl [Hpts]; · iexact Hpts
      rw [qp_nat_inv_default_pos asz.bytesNat hasz]
      iexact Hal
    · iintro ⟨#Hi, Hpts, Hal⟩
      isplitr; · iexact Hi
      iapply (live_place_pts_to_raw_and_alive env p dq v ty sz al hlay hpos).mpr
      iexists id, kind, ba, asz, aal
      isplitr; · ipureintro; exact ⟨hprov, hasz⟩
      isplitr; · iexact Hi
      isplitl [Hpts]; · iexact Hpts
      rw [qp_nat_inv_default_pos asz.bytesNat hasz]
      iexact Hal

/-- Uniform `live_place_pts_uninit` ↔ `place_pts_uninit ∗ alloc_alive_nat` given `alloc_info` and provenance `id`. -/
theorem live_place_pts_uninit_iff_place_pts_uninit_and_alive_nat
    (env : GlobalEnv (BasicMem T)) (p : MrPlace) (dq : DFrac)
    (ty : Ty) (sz : Size) (al : Align)
    (id : AllocId) (kind : AllocationKind) (ba : Address) (asz : Size) (aal : Align)
    (hasz : asz.bytesNat > 0)
    (hlay : ty.layout? T = some (.Sized sz al))
    (hprov : p.ptr.thin_pointer.provenance = some (id, ())) :
    alloc_info (T := T) id kind ba asz aal ∗ live_place_pts_uninit T env p dq ty ⊣⊢@{IProp GF}
      alloc_info (T := T) id kind ba asz aal ∗
        place_pts_uninit T env p dq ty ∗
        alloc_alive_nat T id kind asz dq (qp_nat_inv asz.bytesNat hasz) sz.bytesNat := by
  by_cases hz : sz.bytesNat = 0
  · have h0 : alloc_alive_nat T id kind asz dq (qp_nat_inv asz.bytesNat hasz) sz.bytesNat ⊣⊢@{IProp GF} emp := by
      rw [hz]; exact alloc_alive_nat_zero (GF := GF) id kind asz dq _
    rw [h0.to_eq]
    have hlz := live_place_pts_uninit_zst (GF := GF) env p dq ty sz al hlay hz
    isplit
    · iintro ⟨#Hi, Hlive⟩
      isplitr; · iexact Hi
      isplitl [Hlive]
      · iapply hlz.mp; iexact Hlive
      · itrivial
    · iintro ⟨#Hi, Hpts, _⟩
      isplitr; · iexact Hi
      iapply hlz.mpr; iexact Hpts
  · have hpos : sz.bytesNat > 0 := Nat.pos_of_ne_zero hz
    rw [(alloc_alive_nat_pos (GF := GF) id kind asz dq _ sz.bytesNat hpos).to_eq]
    isplit
    · iintro ⟨#Hi, Hlive⟩
      icases (live_place_pts_uninit_to_raw_and_alive env p dq ty sz al hlay hpos).mp $$ Hlive with
        ⟨%id', %k', %ba', %asz', %aal', ⟨%hprov', %hasz'⟩, #Hi', Hpts, Hal⟩
      have hid : id = id' := by rw [hprov] at hprov'; cases hprov'; rfl
      rcases hid with rfl
      ihave %heq := alloc_info_agree (T := T) id kind k' ba ba' asz asz' aal aal' $$ Hi Hi'
      obtain ⟨hk, hba, hsz, hal⟩ := heq
      subst k'; subst ba'; subst asz'; subst aal'
      isplitr; · iexact Hi
      isplitl [Hpts]; · iexact Hpts
      rw [qp_nat_inv_default_pos asz.bytesNat hasz]
      iexact Hal
    · iintro ⟨#Hi, Hpts, Hal⟩
      isplitr; · iexact Hi
      iapply (live_place_pts_uninit_to_raw_and_alive env p dq ty sz al hlay hpos).mpr
      iexists id, kind, ba, asz, aal
      isplitr; · ipureintro; exact ⟨hprov, hasz⟩
      isplitr; · iexact Hi
      isplitl [Hpts]; · iexact Hpts
      rw [qp_nat_inv_default_pos asz.bytesNat hasz]
      iexact Hal

private def tySizeNat (T : Type) [Target T] (ty : Ty) : Nat :=
  match ty.layout? T with | some (.Sized sz _) => sz.bytesNat | _ => 0

private theorem tupleFieldIntervals_map_size (T : Type) [Target T] (fields : List (Offset × Ty)) :
    (tupleFieldIntervals T fields).map (fun iv => iv.2.bytesNat) =
      fields.map (fun f => tySizeNat T f.2) := by
  induction fields with
  | nil => rfl
  | cons f fs ih =>
    rcases f with ⟨o, ty⟩
    change (match ty.layout? T with | some (.Sized sz _) => (o, sz) | _ => (o, Size.ZERO)).2.bytesNat ::
        ((tupleFieldIntervals T fs).map (fun iv => iv.2.bytesNat)) =
      tySizeNat T ty :: (fs.map (fun f => tySizeNat T f.2))
    rw [ih]
    congr 1
    unfold tySizeNat
    cases ty.layout? T with
    | none => simp [Size.ZERO, Size.bytesNat]
    | some lay => cases lay <;> simp [Size.ZERO, Size.bytesNat]

private theorem bigSepL2_live_tuple_fields_iff
    (env : GlobalEnv (BasicMem T)) (p : MrPlace) (dq : DFrac)
    (id : AllocId) (kind : AllocationKind) (ba : Address) (asz : Size) (aal : Align)
    (hasz : asz.bytesNat > 0) (hprov : p.ptr.thin_pointer.provenance = some (id, ())) :
    ∀ (fields : List (Offset × Ty)) (vals : List MrValue),
      (∀ f ∈ fields, ∃ sz al, f.2.layout? T = some (.Sized sz al)) →
      alloc_info (T := T) id kind ba asz aal ∗
        ([∗list] f; v ∈ fields; vals, live_place_pts T env (placeOffset p f.1) dq v f.2) ⊣⊢@{IProp GF}
      alloc_info (T := T) id kind ba asz aal ∗
        ([∗list] f; v ∈ fields; vals, place_pts T env (placeOffset p f.1) dq v f.2) ∗
        ([∗list] f ∈ fields, alloc_alive_nat T id kind asz dq (qp_nat_inv asz.bytesNat hasz) (tySizeNat T f.2))
  | [], [], _ => by
    isplit <;> iintro ⟨#Hi, _⟩
    · isplitr; · iexact Hi
      isplitr
      · iapply (BigSepL2.bigSepL2_nil (PROP := IProp GF)).mpr; itrivial
      · iapply (BigSepL.bigSepL_nil (PROP := IProp GF)).mpr; itrivial
    · isplitr; · iexact Hi
      iapply (BigSepL2.bigSepL2_nil (PROP := IProp GF)).mpr; itrivial
  | [], _ :: _, _ => by
    isplit
    · iintro ⟨_, H⟩; icases BigSepL2.bigSepL2_nil_inv_left $$ H with %h; cases h
    · iintro ⟨_, H1, _⟩; icases BigSepL2.bigSepL2_nil_inv_left $$ H1 with %h; cases h
  | _ :: _, [], _ => by
    isplit
    · iintro ⟨_, H⟩; icases BigSepL2.bigSepL2_nil_inv_right $$ H with %h; cases h
    · iintro ⟨_, H1, _⟩; icases BigSepL2.bigSepL2_nil_inv_right $$ H1 with %h; cases h
  | f :: fs, v :: vs, hflay => by
    obtain ⟨fsz, fal, hfl⟩ := hflay f (by simp)
    have hts : tySizeNat T f.2 = fsz.bytesNat := by simp [tySizeNat, hfl]
    have hiff := live_place_pts_iff_place_pts_and_alive_nat (GF := GF) env (placeOffset p f.1) dq v f.2 fsz fal
      id kind ba asz aal hasz hfl (by simpa [placeOffset_provenance] using hprov)
    have ih := bigSepL2_live_tuple_fields_iff env p dq id kind ba asz aal hasz hprov fs vs
      (fun g hg => hflay g (List.mem_cons_of_mem _ hg))
    isplit
    · iintro ⟨#Hi, Hlist⟩
      icases BigSepL2.bigSepL2_cons.mp $$ Hlist with ⟨Hf, Hrest⟩
      icases hiff.mp $$ [Hf] with ⟨_, Hf_p, Hal_f⟩
      · isplitr; · iexact Hi
        iexact Hf
      icases ih.mp $$ [Hrest] with ⟨_, Hrest_p, Hal_rest⟩
      · isplitr; · iexact Hi
        iexact Hrest
      isplitr; · iexact Hi
      isplitl [Hf_p Hrest_p]
      · iapply BigSepL2.bigSepL2_cons.mpr; iframe Hf_p Hrest_p
      · iapply BigSepL.bigSepL_cons.mpr
        rw [hts]; iframe Hal_f Hal_rest
    · iintro ⟨#Hi, Hlist, Hal⟩
      icases BigSepL2.bigSepL2_cons.mp $$ Hlist with ⟨Hf_p, Hrest_p⟩
      icases BigSepL.bigSepL_cons.mp $$ Hal with ⟨Hal_f, Hal_rest⟩
      icases hiff.mpr $$ [Hf_p Hal_f] with ⟨_, Hf⟩
      · isplitr; · iexact Hi
        rw [← hts]; iframe Hf_p Hal_f
      icases ih.mpr $$ [Hrest_p Hal_rest] with ⟨_, Hrest⟩
      · isplitr; · iexact Hi
        iframe Hrest_p Hal_rest
      isplitr; · iexact Hi
      iapply BigSepL2.bigSepL2_cons.mpr; iframe Hf Hrest

private theorem bigSepL_live_tuple_uninit_iff
    (env : GlobalEnv (BasicMem T)) (p : MrPlace) (dq : DFrac)
    (id : AllocId) (kind : AllocationKind) (ba : Address) (asz : Size) (aal : Align)
    (hasz : asz.bytesNat > 0) (hprov : p.ptr.thin_pointer.provenance = some (id, ())) :
    ∀ (fields : List (Offset × Ty)),
      (∀ f ∈ fields, ∃ sz al, f.2.layout? T = some (.Sized sz al)) →
      alloc_info (T := T) id kind ba asz aal ∗
        ([∗list] f ∈ fields, live_place_pts_uninit T env (placeOffset p f.1) dq f.2) ⊣⊢@{IProp GF}
      alloc_info (T := T) id kind ba asz aal ∗
        ([∗list] f ∈ fields, place_pts_uninit T env (placeOffset p f.1) dq f.2) ∗
        ([∗list] f ∈ fields, alloc_alive_nat T id kind asz dq (qp_nat_inv asz.bytesNat hasz) (tySizeNat T f.2))
  | [], _ => by
    isplit <;> iintro ⟨#Hi, _⟩
    · isplitr; · iexact Hi
      isplitr <;> (iapply (BigSepL.bigSepL_nil (PROP := IProp GF)).mpr; itrivial)
    · isplitr; · iexact Hi
      iapply (BigSepL.bigSepL_nil (PROP := IProp GF)).mpr; itrivial
  | f :: fs, hflay => by
    obtain ⟨fsz, fal, hfl⟩ := hflay f (by simp)
    have hts : tySizeNat T f.2 = fsz.bytesNat := by simp [tySizeNat, hfl]
    have hiff := live_place_pts_uninit_iff_place_pts_uninit_and_alive_nat (GF := GF) env (placeOffset p f.1) dq f.2 fsz fal
      id kind ba asz aal hasz hfl (by simpa [placeOffset_provenance] using hprov)
    have ih := bigSepL_live_tuple_uninit_iff env p dq id kind ba asz aal hasz hprov fs
      (fun g hg => hflay g (List.mem_cons_of_mem _ hg))
    isplit
    · iintro ⟨#Hi, Hlist⟩
      icases BigSepL.bigSepL_cons.mp $$ Hlist with ⟨Hf, Hrest⟩
      icases hiff.mp $$ [Hf] with ⟨_, Hf_p, Hal_f⟩
      · isplitr; · iexact Hi
        iexact Hf
      icases ih.mp $$ [Hrest] with ⟨_, Hrest_p, Hal_rest⟩
      · isplitr; · iexact Hi
        iexact Hrest
      isplitr; · iexact Hi
      isplitl [Hf_p Hrest_p]
      · iapply BigSepL.bigSepL_cons.mpr; iframe Hf_p Hrest_p
      · iapply BigSepL.bigSepL_cons.mpr
        rw [hts]; iframe Hal_f Hal_rest
    · iintro ⟨#Hi, Hlist, Hal⟩
      icases BigSepL.bigSepL_cons.mp $$ Hlist with ⟨Hf_p, Hrest_p⟩
      icases BigSepL.bigSepL_cons.mp $$ Hal with ⟨Hal_f, Hal_rest⟩
      icases hiff.mpr $$ [Hf_p Hal_f] with ⟨_, Hf⟩
      · isplitr; · iexact Hi
        rw [← hts]; iframe Hf_p Hal_f
      icases ih.mpr $$ [Hrest_p Hal_rest] with ⟨_, Hrest⟩
      · isplitr; · iexact Hi
        iframe Hrest_p Hal_rest
      isplitr; · iexact Hi
      iapply BigSepL.bigSepL_cons.mpr; iframe Hf Hrest

theorem bigSepL_live_gap_slices_iff
    (id : AllocId) (off : Offset) (dq : DFrac)
    (kind : AllocationKind) (ba : Address) (asz : Size) (aal : Align)
    (hasz : asz.bytesNat > 0) :
    ∀ (gs : List (Offset × Size)),
      alloc_info (T := T) id kind ba asz aal ∗
        ([∗list] g ∈ gs, ∃ pad_bs : List ByteVal, ⌜pad_bs.length = g.2.bytesNat⌝ ∗
          live_slice_pts (T := T) id ⟨off.bytesNat + g.1.bytesNat⟩ dq pad_bs) ⊣⊢@{IProp GF}
      alloc_info (T := T) id kind ba asz aal ∗
        ([∗list] g ∈ gs, ∃ pad_bs : List ByteVal, ⌜pad_bs.length = g.2.bytesNat⌝ ∗
          alloc_slice_pts (T := T) id ⟨off.bytesNat + g.1.bytesNat⟩ dq pad_bs) ∗
        ([∗list] g ∈ gs, alloc_alive_nat T id kind asz dq (qp_nat_inv asz.bytesNat hasz) g.2.bytesNat)
  | [] => by
    isplit <;> iintro ⟨#Hi, _⟩
    · isplitr; · iexact Hi
      isplitr <;> (iapply (BigSepL.bigSepL_nil (PROP := IProp GF)).mpr; itrivial)
    · isplitr; · iexact Hi
      iapply (BigSepL.bigSepL_nil (PROP := IProp GF)).mpr; itrivial
  | g :: gs => by
    have ih := bigSepL_live_gap_slices_iff id off dq kind ba asz aal hasz gs
    isplit
    · iintro ⟨#Hi, Hlist⟩
      icases BigSepL.bigSepL_cons.mp $$ Hlist with ⟨⟨%pad_bs, %hlen, Hg⟩, Hrest⟩
      icases (live_slice_pts_iff_raw_and_alive_nat id ⟨off.bytesNat + g.1.bytesNat⟩ dq
          kind ba asz aal hasz pad_bs).mp $$ [Hg] with ⟨_, Hg_raw, Hal_g⟩
      · isplitr; · iexact Hi
        iexact Hg
      icases ih.mp $$ [Hrest] with ⟨_, Hrest_raw, Hal_rest⟩
      · isplitr; · iexact Hi
        iexact Hrest
      isplitr; · iexact Hi
      isplitl [Hg_raw Hrest_raw]
      · iapply BigSepL.bigSepL_cons.mpr
        isplitl [Hg_raw]
        · iexists pad_bs; isplitr; · ipureintro; exact hlen
          iexact Hg_raw
        · iexact Hrest_raw
      · iapply BigSepL.bigSepL_cons.mpr
        rw [hlen]; iframe Hal_g Hal_rest
    · iintro ⟨#Hi, Hlist, Hal⟩
      icases BigSepL.bigSepL_cons.mp $$ Hlist with ⟨⟨%pad_bs, %hlen, Hg_raw⟩, Hrest_raw⟩
      icases BigSepL.bigSepL_cons.mp $$ Hal with ⟨Hal_g, Hal_rest⟩
      icases (live_slice_pts_iff_raw_and_alive_nat id ⟨off.bytesNat + g.1.bytesNat⟩ dq
          kind ba asz aal hasz pad_bs).mpr $$ [Hg_raw Hal_g] with ⟨_, Hg⟩
      · isplitr; · iexact Hi
        rw [hlen]; iframe Hg_raw Hal_g
      icases ih.mpr $$ [Hrest_raw Hal_rest] with ⟨_, Hrest⟩
      · isplitr; · iexact Hi
        iframe Hrest_raw Hal_rest
      isplitr; · iexact Hi
      iapply BigSepL.bigSepL_cons.mpr
      isplitl [Hg]
      · iexists pad_bs; isplitr; · ipureintro; exact hlen
        iexact Hg
      · iexact Hrest

private theorem bigSepL_live_zero_fields_iff
    (env : GlobalEnv (BasicMem T)) (p : MrPlace) (dq : DFrac) :
    ∀ (fields : List (Offset × Ty)) (vals : List MrValue),
      (∀ f ∈ fields, ∃ al, f.2.layout? T = some (.Sized Size.ZERO al)) →
      ([∗list] f; v ∈ fields; vals, live_place_pts T env (placeOffset p f.1) dq v f.2) ⊣⊢@{IProp GF}
      ([∗list] f; v ∈ fields; vals, place_pts T env (placeOffset p f.1) dq v f.2)
  | [], [], _ =>
    (BigSepL2.bigSepL2_nil (PROP := IProp GF)).trans (BigSepL2.bigSepL2_nil (PROP := IProp GF)).symm
  | [], _ :: _, _ => by
    isplit <;> iintro H <;> (icases BigSepL2.bigSepL2_nil_inv_left $$ H with %h; cases h)
  | _ :: _, [], _ => by
    isplit <;> iintro H <;> (icases BigSepL2.bigSepL2_nil_inv_right $$ H with %h; cases h)
  | f :: fs, v :: vs, hflay => by
    obtain ⟨fal, hfl⟩ := hflay f (by simp)
    have hiff := live_place_pts_zst (GF := GF) env (placeOffset p f.1) dq v f.2 Size.ZERO fal hfl rfl
    have ih := bigSepL_live_zero_fields_iff env p dq fs vs (fun g hg => hflay g (List.mem_cons_of_mem _ hg))
    isplit
    · iintro H
      icases BigSepL2.bigSepL2_cons.mp $$ H with ⟨Hf, Hrest⟩
      iapply BigSepL2.bigSepL2_cons.mpr
      isplitl [Hf]; · iapply hiff.mp; iexact Hf
      iapply ih.mp; iexact Hrest
    · iintro H
      icases BigSepL2.bigSepL2_cons.mp $$ H with ⟨Hf, Hrest⟩
      iapply BigSepL2.bigSepL2_cons.mpr
      isplitl [Hf]; · iapply hiff.mpr; iexact Hf
      iapply ih.mpr; iexact Hrest

private theorem bigSepL_live_zero_uninit_iff
    (env : GlobalEnv (BasicMem T)) (p : MrPlace) (dq : DFrac) :
    ∀ (fields : List (Offset × Ty)),
      (∀ f ∈ fields, ∃ al, f.2.layout? T = some (.Sized Size.ZERO al)) →
      ([∗list] f ∈ fields, live_place_pts_uninit T env (placeOffset p f.1) dq f.2) ⊣⊢@{IProp GF}
      ([∗list] f ∈ fields, place_pts_uninit T env (placeOffset p f.1) dq f.2)
  | [], _ =>
    (BigSepL.bigSepL_nil (PROP := IProp GF)).trans (BigSepL.bigSepL_nil (PROP := IProp GF)).symm
  | f :: fs, hflay => by
    obtain ⟨fal, hfl⟩ := hflay f (by simp)
    have hiff := live_place_pts_uninit_zst (GF := GF) env (placeOffset p f.1) dq f.2 Size.ZERO fal hfl rfl
    have ih := bigSepL_live_zero_uninit_iff env p dq fs (fun g hg => hflay g (List.mem_cons_of_mem _ hg))
    isplit
    · iintro H
      icases BigSepL.bigSepL_cons.mp $$ H with ⟨Hf, Hrest⟩
      iapply BigSepL.bigSepL_cons.mpr
      isplitl [Hf]; · iapply hiff.mp; iexact Hf
      iapply ih.mp; iexact Hrest
    · iintro H
      icases BigSepL.bigSepL_cons.mp $$ H with ⟨Hf, Hrest⟩
      iapply BigSepL.bigSepL_cons.mpr
      isplitl [Hf]; · iapply hiff.mpr; iexact Hf
      iapply ih.mpr; iexact Hrest

omit [Target T] in
theorem bigSepL_live_zero_gap_slices_iff
    (id : AllocId) (off : Offset) (dq : DFrac) :
    ∀ (gs : List (Offset × Size)),
      (∀ g ∈ gs, g.2.bytesNat = 0) →
      ([∗list] g ∈ gs, ∃ pad_bs : List ByteVal, ⌜pad_bs.length = g.2.bytesNat⌝ ∗
        live_slice_pts (T := T) id ⟨off.bytesNat + g.1.bytesNat⟩ dq pad_bs) ⊣⊢@{IProp GF}
      ([∗list] g ∈ gs, ∃ pad_bs : List ByteVal, ⌜pad_bs.length = g.2.bytesNat⌝ ∗
        alloc_slice_pts (T := T) id ⟨off.bytesNat + g.1.bytesNat⟩ dq pad_bs)
  | [], _ =>
    (BigSepL.bigSepL_nil (PROP := IProp GF)).trans (BigSepL.bigSepL_nil (PROP := IProp GF)).symm
  | g :: gs, hgs => by
    have hg0 : g.2.bytesNat = 0 := hgs g (by simp)
    have ih := bigSepL_live_zero_gap_slices_iff id off dq gs (fun x hx => hgs x (List.mem_cons_of_mem _ hx))
    isplit
    · iintro H
      icases BigSepL.bigSepL_cons.mp $$ H with ⟨⟨%pad_bs, %hlen, Hg⟩, Hrest⟩
      have hnil : pad_bs = [] := List.length_eq_zero_iff.mp (hlen.trans hg0)
      subst hnil
      iapply BigSepL.bigSepL_cons.mpr
      isplitr
      · iexists []; isplitr; · ipureintro; exact hlen
        unfold alloc_slice_pts; itrivial
      · iapply ih.mp; iexact Hrest
    · iintro H
      icases BigSepL.bigSepL_cons.mp $$ H with ⟨⟨%pad_bs, %hlen, Hg⟩, Hrest⟩
      have hnil : pad_bs = [] := List.length_eq_zero_iff.mp (hlen.trans hg0)
      subst hnil
      iapply BigSepL.bigSepL_cons.mpr
      isplitr
      · iexists []; isplitr; · ipureintro; exact hlen
        iapply (live_slice_pts_nil id ⟨off.bytesNat + g.1.bytesNat⟩ dq).mpr; itrivial
      · iapply ih.mpr; iexact Hrest

private theorem live_tuple_fields_extract_hasz
    (env : GlobalEnv (BasicMem T)) (p : MrPlace) (dq : DFrac)
    (id : AllocId) (kind : AllocationKind) (ba : Address) (asz : Size) (aal : Align)
    (hprov : p.ptr.thin_pointer.provenance = some (id, ())) :
    ∀ (fields : List (Offset × Ty)) (vals : List MrValue),
      (∀ f ∈ fields, ∃ sz al, f.2.layout? T = some (.Sized sz al)) →
      0 < (fields.map (fun f => tySizeNat T f.2)).sum →
      alloc_info (T := T) id kind ba asz aal ∗
        ([∗list] f; v ∈ fields; vals, live_place_pts T env (placeOffset p f.1) dq v f.2) ⊢@{IProp GF}
      ⌜asz.bytesNat > 0⌝ ∗
        ([∗list] f; v ∈ fields; vals, live_place_pts T env (placeOffset p f.1) dq v f.2)
  | [], [], _, hsum => by simp at hsum
  | [], _ :: _, _, hsum => by simp at hsum
  | _ :: _, [], _, _ => by
    iintro ⟨_, H⟩
    icases BigSepL2.bigSepL2_nil_inv_right $$ H with %h; cases h
  | f :: fs, v :: vs, hflay, hsum => by
    obtain ⟨fsz, fal, hfl⟩ := hflay f (by simp)
    have hts : tySizeNat T f.2 = fsz.bytesNat := by simp [tySizeNat, hfl]
    by_cases hf0 : fsz.bytesNat > 0
    · iintro ⟨#Hi, Hlist⟩
      icases BigSepL2.bigSepL2_cons.mp $$ Hlist with ⟨Hf, Hrest⟩
      icases (live_place_pts_to_raw_and_alive env (placeOffset p f.1) dq v f.2 fsz fal hfl hf0).mp $$ Hf with
        ⟨%id', %k', %ba', %asz', %aal', ⟨%hprov', %hasz'⟩, #Hi', Hpts, Hal⟩
      have hid : id = id' := by
        have hp' : (placeOffset p f.1).ptr.thin_pointer.provenance = some (id, ()) := by
          simpa [placeOffset_provenance] using hprov
        rw [hp'] at hprov'; cases hprov'; rfl
      rcases hid with rfl
      ihave %heq := alloc_info_agree (T := T) id kind k' ba ba' asz asz' aal aal' $$ Hi Hi'
      obtain ⟨hk, hba, hsz, hal⟩ := heq
      subst k'; subst ba'; subst asz'; subst aal'
      isplitr; · ipureintro; exact hasz'
      iapply BigSepL2.bigSepL2_cons.mpr
      isplitr [Hrest]
      · iapply (live_place_pts_to_raw_and_alive env (placeOffset p f.1) dq v f.2 fsz fal hfl hf0).mpr
        iexists id, kind, ba, asz, aal
        isplitr; · ipureintro; exact ⟨hprov', hasz'⟩
        iframe Hi Hpts Hal
      · iexact Hrest
    · have hf0' : tySizeNat T f.2 = 0 := by rw [hts]; omega
      have hsum' : 0 < (fs.map (fun g => tySizeNat T g.2)).sum := by
        simp only [List.map_cons, List.sum_cons, hf0'] at hsum; omega
      have ih := live_tuple_fields_extract_hasz env p dq id kind ba asz aal hprov fs vs
        (fun g hg => hflay g (List.mem_cons_of_mem _ hg)) hsum'
      iintro ⟨#Hi, Hlist⟩
      icases BigSepL2.bigSepL2_cons.mp $$ Hlist with ⟨Hf, Hrest⟩
      icases ih $$ [Hrest] with ⟨%hasz', Hrest'⟩
      · isplitr; · iexact Hi
        iexact Hrest
      isplitr; · ipureintro; exact hasz'
      iapply BigSepL2.bigSepL2_cons.mpr; iframe Hf Hrest'

private theorem live_tuple_uninit_extract_hasz
    (env : GlobalEnv (BasicMem T)) (p : MrPlace) (dq : DFrac)
    (id : AllocId) (kind : AllocationKind) (ba : Address) (asz : Size) (aal : Align)
    (hprov : p.ptr.thin_pointer.provenance = some (id, ())) :
    ∀ (fields : List (Offset × Ty)),
      (∀ f ∈ fields, ∃ sz al, f.2.layout? T = some (.Sized sz al)) →
      0 < (fields.map (fun f => tySizeNat T f.2)).sum →
      alloc_info (T := T) id kind ba asz aal ∗
        ([∗list] f ∈ fields, live_place_pts_uninit T env (placeOffset p f.1) dq f.2) ⊢@{IProp GF}
      ⌜asz.bytesNat > 0⌝ ∗
        ([∗list] f ∈ fields, live_place_pts_uninit T env (placeOffset p f.1) dq f.2)
  | [], _, hsum => by simp at hsum
  | f :: fs, hflay, hsum => by
    obtain ⟨fsz, fal, hfl⟩ := hflay f (by simp)
    have hts : tySizeNat T f.2 = fsz.bytesNat := by simp [tySizeNat, hfl]
    by_cases hf0 : fsz.bytesNat > 0
    · iintro ⟨#Hi, Hlist⟩
      icases BigSepL.bigSepL_cons.mp $$ Hlist with ⟨Hf, Hrest⟩
      icases (live_place_pts_uninit_to_raw_and_alive env (placeOffset p f.1) dq f.2 fsz fal hfl hf0).mp $$ Hf with
        ⟨%id', %k', %ba', %asz', %aal', ⟨%hprov', %hasz'⟩, #Hi', Hpts, Hal⟩
      have hid : id = id' := by
        have hp' : (placeOffset p f.1).ptr.thin_pointer.provenance = some (id, ()) := by
          simpa [placeOffset_provenance] using hprov
        rw [hp'] at hprov'; cases hprov'; rfl
      rcases hid with rfl
      ihave %heq := alloc_info_agree (T := T) id kind k' ba ba' asz asz' aal aal' $$ Hi Hi'
      obtain ⟨hk, hba, hsz, hal⟩ := heq
      subst k'; subst ba'; subst asz'; subst aal'
      isplitr; · ipureintro; exact hasz'
      iapply BigSepL.bigSepL_cons.mpr
      isplitr [Hrest]
      · iapply (live_place_pts_uninit_to_raw_and_alive env (placeOffset p f.1) dq f.2 fsz fal hfl hf0).mpr
        iexists id, kind, ba, asz, aal
        isplitr; · ipureintro; exact ⟨hprov', hasz'⟩
        iframe Hi Hpts Hal
      · iexact Hrest
    · have hf0' : tySizeNat T f.2 = 0 := by rw [hts]; omega
      have hsum' : 0 < (fs.map (fun g => tySizeNat T g.2)).sum := by
        simp only [List.map_cons, List.sum_cons, hf0'] at hsum; omega
      have ih := live_tuple_uninit_extract_hasz env p dq id kind ba asz aal hprov fs
        (fun g hg => hflay g (List.mem_cons_of_mem _ hg)) hsum'
      iintro ⟨#Hi, Hlist⟩
      icases BigSepL.bigSepL_cons.mp $$ Hlist with ⟨Hf, Hrest⟩
      icases ih $$ [Hrest] with ⟨%hasz', Hrest'⟩
      · isplitr; · iexact Hi
        iexact Hrest
      isplitr; · ipureintro; exact hasz'
      iapply BigSepL.bigSepL_cons.mpr; iframe Hf Hrest'

omit [Target T] in
theorem live_gap_slices_extract_hasz
    (id : AllocId) (off : Offset) (dq : DFrac)
    (kind : AllocationKind) (ba : Address) (asz : Size) (aal : Align) :
    ∀ (gs : List (Offset × Size)),
      0 < (gs.map (fun g => g.2.bytesNat)).sum →
      alloc_info (T := T) id kind ba asz aal ∗
        ([∗list] g ∈ gs, ∃ pad_bs : List ByteVal, ⌜pad_bs.length = g.2.bytesNat⌝ ∗
          live_slice_pts (T := T) id ⟨off.bytesNat + g.1.bytesNat⟩ dq pad_bs) ⊢@{IProp GF}
      ⌜asz.bytesNat > 0⌝ ∗
        ([∗list] g ∈ gs, ∃ pad_bs : List ByteVal, ⌜pad_bs.length = g.2.bytesNat⌝ ∗
          live_slice_pts (T := T) id ⟨off.bytesNat + g.1.bytesNat⟩ dq pad_bs)
  | [], hsum => by simp at hsum
  | g :: gs, hsum => by
    by_cases hg0 : g.2.bytesNat > 0
    · iintro ⟨#Hi, Hlist⟩
      icases BigSepL.bigSepL_cons.mp $$ Hlist with ⟨⟨%pad_bs, %hlen, Hg⟩, Hrest⟩
      have hpos_bs : pad_bs.length > 0 := hlen ▸ hg0
      icases (live_slice_pts_to_raw_and_alive id ⟨off.bytesNat + g.1.bytesNat⟩ dq pad_bs hpos_bs).mp $$ Hg with
        ⟨%k', %ba', %asz', %aal', %hasz', #Hi', Hsl, Hal⟩
      ihave %heq := alloc_info_agree (T := T) id kind k' ba ba' asz asz' aal aal' $$ Hi Hi'
      obtain ⟨hk, hba, hsz, hal⟩ := heq
      subst k'; subst ba'; subst asz'; subst aal'
      isplitr; · ipureintro; exact hasz'
      iapply BigSepL.bigSepL_cons.mpr
      isplitr [Hrest]
      · iexists pad_bs; isplitr; · ipureintro; exact hlen
        iapply (live_slice_pts_to_raw_and_alive id ⟨off.bytesNat + g.1.bytesNat⟩ dq pad_bs hpos_bs).mpr
        iexists kind, ba, asz, aal
        isplitr; · ipureintro; exact hasz'
        iframe Hi Hsl Hal
      · iexact Hrest
    · have hg0' : g.2.bytesNat = 0 := by omega
      have hsum' : 0 < (gs.map (fun x => x.2.bytesNat)).sum := by
        simp only [List.map_cons, List.sum_cons, hg0'] at hsum; omega
      have ih := live_gap_slices_extract_hasz id off dq kind ba asz aal gs hsum'
      iintro ⟨#Hi, Hlist⟩
      icases BigSepL.bigSepL_cons.mp $$ Hlist with ⟨Hg, Hrest⟩
      icases ih $$ [Hrest] with ⟨%hasz', Hrest'⟩
      · isplitr; · iexact Hi
        iexact Hrest
      isplitr; · ipureintro; exact hasz'
      iapply BigSepL.bigSepL_cons.mpr; iframe Hg Hrest'

private theorem place_meta_unpack_info (p : MrPlace) (ty : Ty) (id : AllocId) (off : Offset) :
    place_meta T p ty id off ⊢@{IProp GF}
      (∃ kind ba asz aal, ⌜p.ptr.thin_pointer.provenance = some (id, ())⌝ ∗
        alloc_info (T := T) id kind ba asz aal) ∗ place_meta T p ty id off := by
  unfold place_meta
  iintro ⟨%kind, %ba, %asz, %aal, %sz, %al, %hp, #Hi⟩
  isplitr
  · iexists kind, ba, asz, aal
    isplitr; · ipureintro; exact hp.2.1
    iexact Hi
  · iexists kind, ba, asz, aal, sz, al
    isplitr; · ipureintro; exact hp
    iexact Hi

/-- Full-split `⊣⊢` decomposition of `live_place_pts` for a sized tuple `.Tuple sized_fields headLay none`
    into `place_meta`, per-field `live_place_pts`, and padding `live_slice_pts`. -/
theorem live_place_pts_tuple_split (env : GlobalEnv (BasicMem T)) (p : MrPlace) (dq : DFrac)
    (vals : List MrValue) (sized_fields : List (Offset × Ty)) (headLay : TupleHeadLayout)
    (hwf : (Ty.Tuple sized_fields headLay none).Wf T env.prog)
    (haligned : ∀ f ∈ sized_fields, ∀ fsz fal, f.2.layout? T = some (.Sized fsz fal) →
      fal.isAligned (p.ptr.thin_pointer.addr + f.1.bytes) = true) :
    live_place_pts T env p dq (.Tuple vals) (.Tuple sized_fields headLay none) ⊣⊢@{IProp GF}
      ∃ id, ∃ off, place_meta T p (.Tuple sized_fields headLay none) id off ∗
        ⌜vals.length = sized_fields.length⌝ ∗
        ([∗list] f; v ∈ sized_fields; vals, live_place_pts T env (placeOffset p f.1) dq v f.2) ∗
        ([∗list] g ∈ tuplePaddingGaps T headLay sized_fields,
          ∃ pad_bs : List ByteVal, ⌜pad_bs.length = g.2.bytesNat⌝ ∗
            live_slice_pts (T := T) id ⟨off.bytesNat + g.1.bytesNat⟩ dq pad_bs) := by
  let tupleTy := Ty.Tuple sized_fields headLay none
  let totalSize := headLay.headSizeAndAlign.1
  let totalAlign := headLay.headSizeAndAlign.2
  have hlay_tup : tupleTy.layout? T = some (.Sized totalSize totalAlign) := rfl
  obtain ⟨hf_wf, hpw⟩ := Ty.wf_tuple_none T env.prog sized_fields headLay hwf
  have hle_end : headLay.«end».raw ≤ totalSize.raw := Size.le_alignTo headLay.«end» headLay.align
  have hiv_b : ∀ iv ∈ tupleFieldIntervals T sized_fields, iv.1.raw + iv.2.raw ≤ totalSize.raw := by
    intro iv hiv
    simp only [tupleFieldIntervals, List.mem_map] at hiv
    rcases hiv with ⟨⟨o, fty⟩, hf_mem, rfl⟩
    obtain ⟨_, sz, al, hlay, hbound⟩ := hf_wf (o, fty) hf_mem
    rw [hlay]; dsimp only at hbound ⊢; omega
  have hiv_pw : (tupleFieldIntervals T sized_fields).Pairwise
      (fun a b => a.1.raw + a.2.raw ≤ b.1.raw ∨ b.1.raw + b.2.raw ≤ a.1.raw) := by
    unfold tupleFieldIntervals; rw [List.pairwise_map]
    refine hpw.imp ?_
    intro ⟨o1, t1⟩ ⟨o2, t2⟩ ⟨sza, ala, szb, alb, h1, h2, hor⟩
    dsimp only at h1 h2 hor ⊢; rw [h1, h2]; exact hor
  have hbase := place_pts_tuple_split (GF := GF) T env p dq vals sized_fields headLay hwf haligned
  by_cases hz : totalSize.bytesNat = 0
  · have hsz0 : ∀ f ∈ sized_fields, ∃ al, f.2.layout? T = some (.Sized Size.ZERO al) := by
      intro f hf
      obtain ⟨_, fsz, fal, hfl, hfb⟩ := hf_wf f hf
      have hz' : totalSize.raw = 0 := hz
      have h0 : fsz.raw = 0 := by omega
      have hfsz : fsz = Size.ZERO := by cases fsz; simp_all [Size.ZERO]
      subst hfsz; exact ⟨fal, hfl⟩
    have hg0 : ∀ g ∈ tuplePaddingGaps T headLay sized_fields, g.2.bytesNat = 0 := by
      intro g hg
      have hg_b := complementGaps_mem_bounded totalSize (tupleFieldIntervals T sized_fields) hiv_b hiv_pw g hg
      simp only [Size.bytesNat] at hz ⊢; omega
    have hfields_eq := bigSepL_live_zero_fields_iff (GF := GF) env p dq sized_fields vals hsz0
    isplit
    · iintro Hlive
      ihave Hpts := (live_place_pts_zst env p dq (.Tuple vals) tupleTy totalSize totalAlign hlay_tup hz).mp $$ Hlive
      icases hbase.mp $$ Hpts with ⟨%id, %off, #Hm, %hlen, Hfields, Hgaps⟩
      iexists id, off
      isplitr; · iexact Hm
      isplitr; · ipureintro; exact hlen
      isplitl [Hfields]; · iapply hfields_eq.mpr; iexact Hfields
      iapply (bigSepL_live_zero_gap_slices_iff id off dq (tuplePaddingGaps T headLay sized_fields) hg0).mpr
      iexact Hgaps
    · iintro ⟨%id, %off, #Hm, %hlen, Hfields, Hgaps⟩
      iapply (live_place_pts_zst env p dq (.Tuple vals) tupleTy totalSize totalAlign hlay_tup hz).mpr
      iapply hbase.mpr
      iexists id, off
      isplitr; · iexact Hm
      isplitr; · ipureintro; exact hlen
      isplitl [Hfields]; · iapply hfields_eq.mp; iexact Hfields
      iapply (bigSepL_live_zero_gap_slices_iff id off dq (tuplePaddingGaps T headLay sized_fields) hg0).mp
      iexact Hgaps
  · have hpos : totalSize.bytesNat > 0 := Nat.pos_of_ne_zero hz
    have hsum_all : (sized_fields.map (fun f => tySizeNat T f.2)).sum +
        ((tuplePaddingGaps T headLay sized_fields).map (fun g => g.2.bytesNat)).sum = totalSize.bytesNat := by
      rw [← tupleFieldIntervals_map_size]
      exact complementGaps_sum totalSize (tupleFieldIntervals T sized_fields) hiv_b hiv_pw
    have hflay : ∀ f ∈ sized_fields, ∃ sz al, f.2.layout? T = some (.Sized sz al) := by
      intro f hf; obtain ⟨_, sz, al, hl, _⟩ := hf_wf f hf; exact ⟨sz, al, hl⟩
    isplit
    · iintro Hlive
      icases (live_place_pts_to_raw_and_alive env p dq (.Tuple vals) tupleTy totalSize totalAlign hlay_tup hpos).mp $$ Hlive with
        ⟨%id, %kind, %ba, %asz, %aal, ⟨%hprov, %hasz⟩, #Hi, Hpts, Hal⟩
      icases hbase.mp $$ Hpts with ⟨%id', %off, #Hm, %hlen, Hfields, Hgaps⟩
      icases place_meta_unpack_info p tupleTy id' off $$ Hm with ⟨⟨%k', %ba', %asz', %aal', %hprov', #Hi'⟩, _⟩
      have hid : id = id' := by rw [hprov] at hprov'; cases hprov'; rfl
      rcases hid with rfl
      ihave %heq := alloc_info_agree (T := T) id kind k' ba ba' asz asz' aal aal' $$ Hi Hi'
      obtain ⟨hk, hba, hsz, hal⟩ := heq
      subst k'; subst ba'; subst asz'; subst aal'
      have hal_fwd : alloc_alive (T := T) id kind asz
          (scaleDFrac dq (qpMulNat totalSize.bytesNat hpos (qp_nat_inv_default asz.bytesNat))) ⊢@{IProp GF}
          alloc_alive_nat T id kind asz dq (qp_nat_inv asz.bytesNat hasz)
            ((sized_fields.map (fun f => tySizeNat T f.2)).sum +
             ((tuplePaddingGaps T headLay sized_fields).map (fun g => g.2.bytesNat)).sum) := by
        rw [hsum_all, (alloc_alive_nat_pos (GF := GF) id kind asz dq _ totalSize.bytesNat hpos).to_eq,
            qp_nat_inv_default_pos asz.bytesNat hasz]
      ihave Hal_nat := hal_fwd $$ Hal
      icases (alloc_alive_nat_add id kind asz dq (qp_nat_inv asz.bytesNat hasz) _ _).mp $$ Hal_nat with
        ⟨Hal_f_sum, Hal_g_sum⟩
      ihave Hal_f := (alloc_alive_nat_mul_sum id kind asz dq _ sized_fields (fun f => tySizeNat T f.2)).mp $$ Hal_f_sum
      ihave Hal_g := (alloc_alive_nat_mul_sum id kind asz dq _ (tuplePaddingGaps T headLay sized_fields)
        (fun g => g.2.bytesNat)).mp $$ Hal_g_sum
      icases (bigSepL2_live_tuple_fields_iff env p dq id kind ba asz aal hasz hprov sized_fields vals hflay).mpr $$
          [Hfields Hal_f] with ⟨_, Hfields_live⟩
      · isplitr; · iexact Hi
        iframe Hfields Hal_f
      icases (bigSepL_live_gap_slices_iff id off dq kind ba asz aal hasz (tuplePaddingGaps T headLay sized_fields)).mpr $$
          [Hgaps Hal_g] with ⟨_, Hgaps_live⟩
      · isplitr; · iexact Hi
        iframe Hgaps Hal_g
      iexists id, off
      isplitr; · iexact Hm
      isplitr; · ipureintro; exact hlen
      iframe Hfields_live Hgaps_live
    · iintro ⟨%id, %off, #Hm, %hlen, Hfields_live, Hgaps_live⟩
      icases place_meta_unpack_info p tupleTy id off $$ Hm with ⟨⟨%kind, %ba, %asz, %aal, %hprov, #Hi⟩, _⟩
      have hor_sum : 0 < (sized_fields.map (fun f => tySizeNat T f.2)).sum ∨
          0 < ((tuplePaddingGaps T headLay sized_fields).map (fun g => g.2.bytesNat)).sum := by
        omega
      icases (show alloc_info (T := T) id kind ba asz aal ∗
          ([∗list] f; v ∈ sized_fields; vals, live_place_pts T env (placeOffset p f.1) dq v f.2) ∗
          ([∗list] g ∈ tuplePaddingGaps T headLay sized_fields,
            ∃ pad_bs : List ByteVal, ⌜pad_bs.length = g.2.bytesNat⌝ ∗
              live_slice_pts (T := T) id ⟨off.bytesNat + g.1.bytesNat⟩ dq pad_bs) ⊢@{IProp GF}
          ⌜asz.bytesNat > 0⌝ ∗
          ([∗list] f; v ∈ sized_fields; vals, live_place_pts T env (placeOffset p f.1) dq v f.2) ∗
          ([∗list] g ∈ tuplePaddingGaps T headLay sized_fields,
            ∃ pad_bs : List ByteVal, ⌜pad_bs.length = g.2.bytesNat⌝ ∗
              live_slice_pts (T := T) id ⟨off.bytesNat + g.1.bytesNat⟩ dq pad_bs) from by
        rcases hor_sum with h1 | h2
        · iintro ⟨#Hi_in, Hf, Hg⟩
          icases live_tuple_fields_extract_hasz env p dq id kind ba asz aal hprov sized_fields vals hflay h1 $$ [Hf] with ⟨%hasz, Hf'⟩
          · isplitr; · iexact Hi_in
            iexact Hf
          isplitr; · ipureintro; exact hasz
          iframe Hf' Hg
        · iintro ⟨#Hi_in, Hf, Hg⟩
          icases live_gap_slices_extract_hasz id off dq kind ba asz aal (tuplePaddingGaps T headLay sized_fields) h2 $$ [Hg] with ⟨%hasz, Hg'⟩
          · isplitr; · iexact Hi_in
            iexact Hg
          isplitr; · ipureintro; exact hasz
          iframe Hf Hg') $$ [Hfields_live Hgaps_live] with ⟨%hasz, Hfields_live', Hgaps_live'⟩
      · isplitr; · iexact Hi
        iframe Hfields_live Hgaps_live
      icases (bigSepL2_live_tuple_fields_iff env p dq id kind ba asz aal hasz hprov sized_fields vals hflay).mp $$
          [Hfields_live'] with ⟨_, Hfields, Hal_f⟩
      · isplitr; · iexact Hi
        iexact Hfields_live'
      icases (bigSepL_live_gap_slices_iff id off dq kind ba asz aal hasz (tuplePaddingGaps T headLay sized_fields)).mp $$
          [Hgaps_live'] with ⟨_, Hgaps, Hal_g⟩
      · isplitr; · iexact Hi
        iexact Hgaps_live'
      ihave Hal_f_sum := (alloc_alive_nat_mul_sum id kind asz dq _ sized_fields (fun f => tySizeNat T f.2)).mpr $$ Hal_f
      ihave Hal_g_sum := (alloc_alive_nat_mul_sum id kind asz dq _ (tuplePaddingGaps T headLay sized_fields)
        (fun g => g.2.bytesNat)).mpr $$ Hal_g
      ihave Hal_nat := (alloc_alive_nat_add id kind asz dq (qp_nat_inv asz.bytesNat hasz) _ _).mpr $$ [Hal_f_sum Hal_g_sum]
      · iframe Hal_f_sum Hal_g_sum
      have hal_bwd : alloc_alive_nat T id kind asz dq (qp_nat_inv asz.bytesNat hasz)
          ((sized_fields.map (fun f => tySizeNat T f.2)).sum +
           ((tuplePaddingGaps T headLay sized_fields).map (fun g => g.2.bytesNat)).sum) ⊢@{IProp GF}
          alloc_alive (T := T) id kind asz
            (scaleDFrac dq (qpMulNat totalSize.bytesNat hpos (qp_nat_inv asz.bytesNat hasz))) := by
        rw [hsum_all, (alloc_alive_nat_pos (GF := GF) id kind asz dq _ totalSize.bytesNat hpos).to_eq]
      ihave Hal := hal_bwd $$ Hal_nat
      ihave Hpts := hbase.mpr $$ [Hfields Hgaps]
      · iexists id, off; isplitr; · iexact Hm
        isplitr; · ipureintro; exact hlen
        iframe Hfields Hgaps
      iapply (live_place_pts_to_raw_and_alive env p dq (.Tuple vals) tupleTy totalSize totalAlign hlay_tup hpos).mpr
      iexists id, kind, ba, asz, aal
      isplitr; · ipureintro; exact ⟨hprov, hasz⟩
      isplitr; · iexact Hi
      isplitl [Hpts]; · iexact Hpts
      rw [qp_nat_inv_default_pos asz.bytesNat hasz]
      iexact Hal

/-- Full-split decomposition of `live_place_pts_uninit` for a sized tuple `.Tuple sized_fields headLay none`
    into `place_meta`, per-field `live_place_pts_uninit`, and padding `live_slice_pts`. -/
theorem live_place_pts_uninit_tuple_split (env : GlobalEnv (BasicMem T)) (p : MrPlace) (dq : DFrac)
    (sized_fields : List (Offset × Ty)) (headLay : TupleHeadLayout)
    (hwf : (Ty.Tuple sized_fields headLay none).Wf T env.prog)
    (haligned : ∀ f ∈ sized_fields, ∀ fsz fal, f.2.layout? T = some (.Sized fsz fal) →
      fal.isAligned (p.ptr.thin_pointer.addr + f.1.bytes) = true) :
    live_place_pts_uninit T env p dq (.Tuple sized_fields headLay none) ⊣⊢@{IProp GF}
      ∃ id, ∃ off, place_meta T p (.Tuple sized_fields headLay none) id off ∗
        ([∗list] f ∈ sized_fields, live_place_pts_uninit T env (placeOffset p f.1) dq f.2) ∗
        ([∗list] g ∈ tuplePaddingGaps T headLay sized_fields,
          ∃ pad_bs : List ByteVal, ⌜pad_bs.length = g.2.bytesNat⌝ ∗
            live_slice_pts (T := T) id ⟨off.bytesNat + g.1.bytesNat⟩ dq pad_bs) := by
  let tupleTy := Ty.Tuple sized_fields headLay none
  let totalSize := headLay.headSizeAndAlign.1
  let totalAlign := headLay.headSizeAndAlign.2
  have hlay_tup : tupleTy.layout? T = some (.Sized totalSize totalAlign) := rfl
  obtain ⟨hf_wf, hpw⟩ := Ty.wf_tuple_none T env.prog sized_fields headLay hwf
  have hle_end : headLay.«end».raw ≤ totalSize.raw := Size.le_alignTo headLay.«end» headLay.align
  have hiv_b : ∀ iv ∈ tupleFieldIntervals T sized_fields, iv.1.raw + iv.2.raw ≤ totalSize.raw := by
    intro iv hiv
    simp only [tupleFieldIntervals, List.mem_map] at hiv
    rcases hiv with ⟨⟨o, fty⟩, hf_mem, rfl⟩
    obtain ⟨_, sz, al, hlay, hbound⟩ := hf_wf (o, fty) hf_mem
    rw [hlay]; dsimp only at hbound ⊢; omega
  have hiv_pw : (tupleFieldIntervals T sized_fields).Pairwise
      (fun a b => a.1.raw + a.2.raw ≤ b.1.raw ∨ b.1.raw + b.2.raw ≤ a.1.raw) := by
    unfold tupleFieldIntervals; rw [List.pairwise_map]
    refine hpw.imp ?_
    intro ⟨o1, t1⟩ ⟨o2, t2⟩ ⟨sza, ala, szb, alb, h1, h2, hor⟩
    dsimp only at h1 h2 hor ⊢; rw [h1, h2]; exact hor
  have hbase := place_pts_uninit_tuple_split (GF := GF) T env p dq sized_fields headLay hwf haligned
  by_cases hz : totalSize.bytesNat = 0
  · have hsz0 : ∀ f ∈ sized_fields, ∃ al, f.2.layout? T = some (.Sized Size.ZERO al) := by
      intro f hf
      obtain ⟨_, fsz, fal, hfl, hfb⟩ := hf_wf f hf
      have hz' : totalSize.raw = 0 := hz
      have h0 : fsz.raw = 0 := by omega
      have hfsz : fsz = Size.ZERO := by cases fsz; simp_all [Size.ZERO]
      subst hfsz; exact ⟨fal, hfl⟩
    have hg0 : ∀ g ∈ tuplePaddingGaps T headLay sized_fields, g.2.bytesNat = 0 := by
      intro g hg
      have hg_b := complementGaps_mem_bounded totalSize (tupleFieldIntervals T sized_fields) hiv_b hiv_pw g hg
      simp only [Size.bytesNat] at hz ⊢; omega
    have hfields_eq := bigSepL_live_zero_uninit_iff (GF := GF) env p dq sized_fields hsz0
    isplit
    · iintro Hlive
      ihave Hpts := (live_place_pts_uninit_zst env p dq tupleTy totalSize totalAlign hlay_tup hz).mp $$ Hlive
      icases hbase.mp $$ Hpts with ⟨%id, %off, #Hm, Hfields, Hgaps⟩
      iexists id, off
      isplitr; · iexact Hm
      isplitl [Hfields]; · iapply hfields_eq.mpr; iexact Hfields
      iapply (bigSepL_live_zero_gap_slices_iff id off dq (tuplePaddingGaps T headLay sized_fields) hg0).mpr
      iexact Hgaps
    · iintro ⟨%id, %off, #Hm, Hfields, Hgaps⟩
      iapply (live_place_pts_uninit_zst env p dq tupleTy totalSize totalAlign hlay_tup hz).mpr
      iapply hbase.mpr
      iexists id, off
      isplitr; · iexact Hm
      isplitl [Hfields]; · iapply hfields_eq.mp; iexact Hfields
      iapply (bigSepL_live_zero_gap_slices_iff id off dq (tuplePaddingGaps T headLay sized_fields) hg0).mp
      iexact Hgaps
  · have hpos : totalSize.bytesNat > 0 := Nat.pos_of_ne_zero hz
    have hsum_all : (sized_fields.map (fun f => tySizeNat T f.2)).sum +
        ((tuplePaddingGaps T headLay sized_fields).map (fun g => g.2.bytesNat)).sum = totalSize.bytesNat := by
      rw [← tupleFieldIntervals_map_size]
      exact complementGaps_sum totalSize (tupleFieldIntervals T sized_fields) hiv_b hiv_pw
    have hflay : ∀ f ∈ sized_fields, ∃ sz al, f.2.layout? T = some (.Sized sz al) := by
      intro f hf; obtain ⟨_, sz, al, hl, _⟩ := hf_wf f hf; exact ⟨sz, al, hl⟩
    isplit
    · iintro Hlive
      icases (live_place_pts_uninit_to_raw_and_alive env p dq tupleTy totalSize totalAlign hlay_tup hpos).mp $$ Hlive with
        ⟨%id, %kind, %ba, %asz, %aal, ⟨%hprov, %hasz⟩, #Hi, Hpts, Hal⟩
      icases hbase.mp $$ Hpts with ⟨%id', %off, #Hm, Hfields, Hgaps⟩
      icases place_meta_unpack_info p tupleTy id' off $$ Hm with ⟨⟨%k', %ba', %asz', %aal', %hprov', #Hi'⟩, _⟩
      have hid : id = id' := by rw [hprov] at hprov'; cases hprov'; rfl
      rcases hid with rfl
      ihave %heq := alloc_info_agree (T := T) id kind k' ba ba' asz asz' aal aal' $$ Hi Hi'
      obtain ⟨hk, hba, hsz, hal⟩ := heq
      subst k'; subst ba'; subst asz'; subst aal'
      have hal_fwd : alloc_alive (T := T) id kind asz
          (scaleDFrac dq (qpMulNat totalSize.bytesNat hpos (qp_nat_inv_default asz.bytesNat))) ⊢@{IProp GF}
          alloc_alive_nat T id kind asz dq (qp_nat_inv asz.bytesNat hasz)
            ((sized_fields.map (fun f => tySizeNat T f.2)).sum +
             ((tuplePaddingGaps T headLay sized_fields).map (fun g => g.2.bytesNat)).sum) := by
        rw [hsum_all, (alloc_alive_nat_pos (GF := GF) id kind asz dq _ totalSize.bytesNat hpos).to_eq,
            qp_nat_inv_default_pos asz.bytesNat hasz]
      ihave Hal_nat := hal_fwd $$ Hal
      icases (alloc_alive_nat_add id kind asz dq (qp_nat_inv asz.bytesNat hasz) _ _).mp $$ Hal_nat with
        ⟨Hal_f_sum, Hal_g_sum⟩
      ihave Hal_f := (alloc_alive_nat_mul_sum id kind asz dq _ sized_fields (fun f => tySizeNat T f.2)).mp $$ Hal_f_sum
      ihave Hal_g := (alloc_alive_nat_mul_sum id kind asz dq _ (tuplePaddingGaps T headLay sized_fields)
        (fun g => g.2.bytesNat)).mp $$ Hal_g_sum
      icases (bigSepL_live_tuple_uninit_iff env p dq id kind ba asz aal hasz hprov sized_fields hflay).mpr $$
          [Hfields Hal_f] with ⟨_, Hfields_live⟩
      · isplitr; · iexact Hi
        iframe Hfields Hal_f
      icases (bigSepL_live_gap_slices_iff id off dq kind ba asz aal hasz (tuplePaddingGaps T headLay sized_fields)).mpr $$
          [Hgaps Hal_g] with ⟨_, Hgaps_live⟩
      · isplitr; · iexact Hi
        iframe Hgaps Hal_g
      iexists id, off
      isplitr; · iexact Hm
      iframe Hfields_live Hgaps_live
    · iintro ⟨%id, %off, #Hm, Hfields_live, Hgaps_live⟩
      icases place_meta_unpack_info p tupleTy id off $$ Hm with ⟨⟨%kind, %ba, %asz, %aal, %hprov, #Hi⟩, _⟩
      have hor_sum : 0 < (sized_fields.map (fun f => tySizeNat T f.2)).sum ∨
          0 < ((tuplePaddingGaps T headLay sized_fields).map (fun g => g.2.bytesNat)).sum := by
        omega
      icases (show alloc_info (T := T) id kind ba asz aal ∗
          ([∗list] f ∈ sized_fields, live_place_pts_uninit T env (placeOffset p f.1) dq f.2) ∗
          ([∗list] g ∈ tuplePaddingGaps T headLay sized_fields,
            ∃ pad_bs : List ByteVal, ⌜pad_bs.length = g.2.bytesNat⌝ ∗
              live_slice_pts (T := T) id ⟨off.bytesNat + g.1.bytesNat⟩ dq pad_bs) ⊢@{IProp GF}
          ⌜asz.bytesNat > 0⌝ ∗
          ([∗list] f ∈ sized_fields, live_place_pts_uninit T env (placeOffset p f.1) dq f.2) ∗
          ([∗list] g ∈ tuplePaddingGaps T headLay sized_fields,
            ∃ pad_bs : List ByteVal, ⌜pad_bs.length = g.2.bytesNat⌝ ∗
              live_slice_pts (T := T) id ⟨off.bytesNat + g.1.bytesNat⟩ dq pad_bs) from by
        rcases hor_sum with h1 | h2
        · iintro ⟨#Hi_in, Hf, Hg⟩
          icases live_tuple_uninit_extract_hasz env p dq id kind ba asz aal hprov sized_fields hflay h1 $$ [Hf] with ⟨%hasz, Hf'⟩
          · isplitr; · iexact Hi_in
            iexact Hf
          isplitr; · ipureintro; exact hasz
          iframe Hf' Hg
        · iintro ⟨#Hi_in, Hf, Hg⟩
          icases live_gap_slices_extract_hasz id off dq kind ba asz aal (tuplePaddingGaps T headLay sized_fields) h2 $$ [Hg] with ⟨%hasz, Hg'⟩
          · isplitr; · iexact Hi_in
            iexact Hg
          isplitr; · ipureintro; exact hasz
          iframe Hf Hg') $$ [Hfields_live Hgaps_live] with ⟨%hasz, Hfields_live', Hgaps_live'⟩
      · isplitr; · iexact Hi
        iframe Hfields_live Hgaps_live
      icases (bigSepL_live_tuple_uninit_iff env p dq id kind ba asz aal hasz hprov sized_fields hflay).mp $$
          [Hfields_live'] with ⟨_, Hfields, Hal_f⟩
      · isplitr; · iexact Hi
        iexact Hfields_live'
      icases (bigSepL_live_gap_slices_iff id off dq kind ba asz aal hasz (tuplePaddingGaps T headLay sized_fields)).mp $$
          [Hgaps_live'] with ⟨_, Hgaps, Hal_g⟩
      · isplitr; · iexact Hi
        iexact Hgaps_live'
      ihave Hal_f_sum := (alloc_alive_nat_mul_sum id kind asz dq _ sized_fields (fun f => tySizeNat T f.2)).mpr $$ Hal_f
      ihave Hal_g_sum := (alloc_alive_nat_mul_sum id kind asz dq _ (tuplePaddingGaps T headLay sized_fields)
        (fun g => g.2.bytesNat)).mpr $$ Hal_g
      ihave Hal_nat := (alloc_alive_nat_add id kind asz dq (qp_nat_inv asz.bytesNat hasz) _ _).mpr $$ [Hal_f_sum Hal_g_sum]
      · iframe Hal_f_sum Hal_g_sum
      have hal_bwd : alloc_alive_nat T id kind asz dq (qp_nat_inv asz.bytesNat hasz)
          ((sized_fields.map (fun f => tySizeNat T f.2)).sum +
           ((tuplePaddingGaps T headLay sized_fields).map (fun g => g.2.bytesNat)).sum) ⊢@{IProp GF}
          alloc_alive (T := T) id kind asz
            (scaleDFrac dq (qpMulNat totalSize.bytesNat hpos (qp_nat_inv asz.bytesNat hasz))) := by
        rw [hsum_all, (alloc_alive_nat_pos (GF := GF) id kind asz dq _ totalSize.bytesNat hpos).to_eq]
      ihave Hal := hal_bwd $$ Hal_nat
      ihave Hpts := hbase.mpr $$ [Hfields Hgaps]
      · iexists id, off; isplitr; · iexact Hm
        iframe Hfields Hgaps
      iapply (live_place_pts_uninit_to_raw_and_alive env p dq tupleTy totalSize totalAlign hlay_tup hpos).mpr
      iexists id, kind, ba, asz, aal
      isplitr; · ipureintro; exact ⟨hprov, hasz⟩
      isplitr; · iexact Hi
      isplitl [Hpts]; · iexact Hpts
      rw [qp_nat_inv_default_pos asz.bytesNat hasz]
      iexact Hal

/-- Single-field read accessor for a sized tuple `.Tuple sized_fields headLay none` (arbitrary `dq`),
    framing away all other fields and hiding padding `live_slice_pts` inside the returned wand. -/
theorem live_place_pts_tuple_field_acc_read (env : GlobalEnv (BasicMem T)) (p : MrPlace) (dq : DFrac)
    (vals : List MrValue) (sized_fields : List (Offset × Ty)) (headLay : TupleHeadLayout)
    (i : Nat) (foff : Offset) (fty : Ty)
    (hwf : (Ty.Tuple sized_fields headLay none).Wf T env.prog)
    (haligned : ∀ f ∈ sized_fields, ∀ fsz fal, f.2.layout? T = some (.Sized fsz fal) →
      fal.isAligned (p.ptr.thin_pointer.addr + f.1.bytes) = true)
    (hfield : sized_fields[i]? = some (foff, fty)) :
    live_place_pts T env p dq (.Tuple vals) (.Tuple sized_fields headLay none) ⊢@{IProp GF}
      ∃ v_i : MrValue,
        ⌜vals[i]? = some v_i⌝ ∗
        live_place_pts T env (placeOffset p foff) dq v_i fty ∗
        (live_place_pts T env (placeOffset p foff) dq v_i fty -∗
          live_place_pts T env p dq (.Tuple vals) (.Tuple sized_fields headLay none)) := by
  have hi_sf := (List.getElem?_eq_some_iff.mp hfield).1
  iintro Hpts
  icases (live_place_pts_tuple_split env p dq vals sized_fields headLay hwf haligned).mp $$ Hpts with
    ⟨%id, %off, #Hm, %hlen, Hfields, Hgaps⟩
  have hi_v : i < vals.length := by omega
  let v_i := vals[i]'hi_v
  have hv_i : vals[i]? = some v_i := List.getElem?_eq_some_iff.mpr ⟨hi_v, rfl⟩
  icases (BigSepL2.bigSepL2_lookup_acc hfield hv_i) $$ Hfields with ⟨Hf, Hclose⟩
  iexists v_i
  isplitr; · ipureintro; exact hv_i
  isplitl [Hf]; · iexact Hf
  iintro Hf'
  ihave Hfields' := Hclose $$ Hf'
  iapply (live_place_pts_tuple_split env p dq vals sized_fields headLay hwf haligned).mpr
  iexists id, off
  isplitr; · iexact Hm
  isplitr; · ipureintro; exact hlen
  isplitl [Hfields']; · iexact Hfields'
  iexact Hgaps

/-- Single-field write accessor for a sized tuple `.Tuple sized_fields headLay none` (`dq = .own 1`),
    allowing field `i` to be updated to any value `v_i'` while hiding all other fields and padding bytes. -/
theorem live_place_pts_tuple_field_acc_write (env : GlobalEnv (BasicMem T)) (p : MrPlace)
    (vals : List MrValue) (sized_fields : List (Offset × Ty)) (headLay : TupleHeadLayout)
    (i : Nat) (foff : Offset) (fty : Ty)
    (hwf : (Ty.Tuple sized_fields headLay none).Wf T env.prog)
    (haligned : ∀ f ∈ sized_fields, ∀ fsz fal, f.2.layout? T = some (.Sized fsz fal) →
      fal.isAligned (p.ptr.thin_pointer.addr + f.1.bytes) = true)
    (hfield : sized_fields[i]? = some (foff, fty)) :
    live_place_pts T env p (.own 1) (.Tuple vals) (.Tuple sized_fields headLay none) ⊢@{IProp GF}
      ∃ v_i : MrValue,
        ⌜vals[i]? = some v_i⌝ ∗
        live_place_pts T env (placeOffset p foff) (.own 1) v_i fty ∗
        (∀ v_i' : MrValue,
          live_place_pts T env (placeOffset p foff) (.own 1) v_i' fty -∗
          live_place_pts T env p (.own 1) (.Tuple (vals.set i v_i')) (.Tuple sized_fields headLay none)) := by
  obtain ⟨hi_sf, hget_sf⟩ := List.getElem?_eq_some_iff.mp hfield
  iintro Hpts
  icases (live_place_pts_tuple_split env p (.own 1) vals sized_fields headLay hwf haligned).mp $$ Hpts with
    ⟨%id, %off, #Hm, %hlen, Hfields, Hgaps⟩
  have hi_v : i < vals.length := by omega
  let v_i := vals[i]'hi_v
  have hv_i : vals[i]? = some v_i := List.getElem?_eq_some_iff.mpr ⟨hi_v, rfl⟩
  icases (BigSepL2.bigSepL2_insert_acc hfield hv_i) $$ Hfields with ⟨Hf, Hclose⟩
  iexists v_i
  isplitr; · ipureintro; exact hv_i
  isplitl [Hf]; · iexact Hf
  iintro %v_i' Hf'
  ihave Hfields' := Hclose $$ %(foff, fty) %v_i' Hf'
  have hset_sf : sized_fields.set i (foff, fty) = sized_fields := by
    rw [← hget_sf]; exact List.set_getElem_self hi_sf
  iapply (live_place_pts_tuple_split env p (.own 1) (vals.set i v_i') sized_fields headLay hwf haligned).mpr
  iexists id, off
  isplitr; · iexact Hm
  isplitr; · ipureintro; simp [hlen]
  isplitl [Hfields']
  · iapply (show ([∗list] f; v ∈ sized_fields.set i (foff, fty); vals.set i v_i',
        live_place_pts T env (placeOffset p f.1) (.own 1) v f.2) ⊢@{IProp GF}
      ([∗list] f; v ∈ sized_fields; vals.set i v_i',
        live_place_pts T env (placeOffset p f.1) (.own 1) v f.2) from by rw [hset_sf])
    iexact Hfields'
  · iexact Hgaps

/-- Single-field accessor for `live_place_pts_uninit` of a sized tuple, framing away all other fields and padding bytes. -/
theorem live_place_pts_uninit_tuple_field_acc (env : GlobalEnv (BasicMem T)) (p : MrPlace) (dq : DFrac)
    (sized_fields : List (Offset × Ty)) (headLay : TupleHeadLayout)
    (i : Nat) (foff : Offset) (fty : Ty)
    (hwf : (Ty.Tuple sized_fields headLay none).Wf T env.prog)
    (haligned : ∀ f ∈ sized_fields, ∀ fsz fal, f.2.layout? T = some (.Sized fsz fal) →
      fal.isAligned (p.ptr.thin_pointer.addr + f.1.bytes) = true)
    (hfield : sized_fields[i]? = some (foff, fty)) :
    live_place_pts_uninit T env p dq (.Tuple sized_fields headLay none) ⊢@{IProp GF}
      live_place_pts_uninit T env (placeOffset p foff) dq fty ∗
      (live_place_pts_uninit T env (placeOffset p foff) dq fty -∗
        live_place_pts_uninit T env p dq (.Tuple sized_fields headLay none)) := by
  obtain ⟨hi_sf, hget_sf⟩ := List.getElem?_eq_some_iff.mp hfield
  iintro Hun
  icases (live_place_pts_uninit_tuple_split env p dq sized_fields headLay hwf haligned).mp $$ Hun with
    ⟨%id, %off, #Hm, Hfields, Hgaps⟩
  icases (BigSepL.bigSepL_lookup_acc hfield) $$ Hfields with ⟨Hf, Hclose⟩
  isplitl [Hf]; · iexact Hf
  iintro Hf'
  ihave Hfields' := Hclose $$ %(foff, fty) Hf'
  have hset_sf : sized_fields.set i (foff, fty) = sized_fields := by
    rw [← hget_sf]; exact List.set_getElem_self hi_sf
  iapply (live_place_pts_uninit_tuple_split env p dq sized_fields headLay hwf haligned).mpr
  iexists id, off
  isplitr; · iexact Hm
  isplitl [Hfields']
  · iapply (show ([∗list] f ∈ sized_fields.set i (foff, fty),
        live_place_pts_uninit T env (placeOffset p f.1) dq f.2) ⊢@{IProp GF}
      ([∗list] f ∈ sized_fields,
        live_place_pts_uninit T env (placeOffset p f.1) dq f.2) from by rw [hset_sf])
    iexact Hfields'
  · iexact Hgaps

end LiveTupleAlgebra

/-! ## Section 3: `live_place_pts` Array & Typed Slice Algebra -/

section LiveArraySliceAlgebra

variable {T : Type} [Target T] {GF : BundledGFunctors} [G : BasicMemGS T GF]

/-- Live raw byte-slice ownership of a slice place `.Slice elem` with metadata `ElementCount count`. -/
def live_typed_slice_pts_raw (T : Type) [Target T] {GF : BundledGFunctors} [G : BasicMemGS T GF]
    (_env : GlobalEnv (BasicMem T)) (p : MrPlace) (dq : DFrac)
    (bs : SpecList ByteVal) (elem : Ty) : IProp GF :=
  iprop(∃ aid, ∃ off, ∃ count, ∃ elemSz, ∃ elemAl,
    ⌜elem.layout? T = some (.Sized elemSz elemAl) ∧
      bs.length = count.toNat * elemSz.raw⌝ ∗
    slice_meta T p elem count aid off ∗
    live_slice_pts (T := T) aid off dq bs)

/-- Live uninitialized ownership of a slice place `.Slice elem`. -/
def live_typed_slice_pts_uninit (T : Type) [Target T] {GF : BundledGFunctors} [G : BasicMemGS T GF]
    (env : GlobalEnv (BasicMem T)) (p : MrPlace) (dq : DFrac) (elem : Ty) : IProp GF :=
  iprop(∃ bs, live_typed_slice_pts_raw T env p dq bs elem)

/-- Live ownership of a slice place `.Slice elem` holding logical element values `vals`. -/
def live_typed_slice_pts (T : Type) [Target T] {GF : BundledGFunctors} [G : BasicMemGS T GF]
    (env : GlobalEnv (BasicMem T)) (p : MrPlace) (dq : DFrac)
    (vals : List MrValue) (elem : Ty) : IProp GF :=
  iprop(∃ bs, ∃ elemSz, ∃ elemAl,
    ⌜p.ptr.metadata = some (.ElementCount (Int.ofNat vals.length)) ∧
      elem.layout? T = some (.Sized elemSz elemAl) ∧
      OptionT.run (Ty.decodeArrayElems T bs elem elemSz 0 vals.length) = ITree.ret (some vals)⌝ ∗
    live_typed_slice_pts_raw T env p dq bs elem ∗
    array_elems_valid T env elem vals)

instance live_typed_slice_pts_raw_timeless (env : GlobalEnv (BasicMem T)) (p : MrPlace) (dq : DFrac)
    (bs : SpecList ByteVal) (elem : Ty) :
    Timeless (PROP := IProp GF) (live_typed_slice_pts_raw T env p dq bs elem) := by
  unfold live_typed_slice_pts_raw; infer_instance

instance live_typed_slice_pts_raw_persistent (env : GlobalEnv (BasicMem T)) (p : MrPlace)
    (bs : SpecList ByteVal) (elem : Ty) :
    Persistent (PROP := IProp GF) (live_typed_slice_pts_raw T env p .discard bs elem) := by
  unfold live_typed_slice_pts_raw; infer_instance

instance live_typed_slice_pts_uninit_timeless (env : GlobalEnv (BasicMem T)) (p : MrPlace)
    (dq : DFrac) (elem : Ty) :
    Timeless (PROP := IProp GF) (live_typed_slice_pts_uninit T env p dq elem) := by
  unfold live_typed_slice_pts_uninit; infer_instance

instance live_typed_slice_pts_uninit_persistent (env : GlobalEnv (BasicMem T)) (p : MrPlace)
    (elem : Ty) :
    Persistent (PROP := IProp GF) (live_typed_slice_pts_uninit T env p .discard elem) := by
  unfold live_typed_slice_pts_uninit; infer_instance

instance live_typed_slice_pts_timeless (env : GlobalEnv (BasicMem T)) (p : MrPlace) (dq : DFrac)
    (vals : List MrValue) (elem : Ty) :
    Timeless (PROP := IProp GF) (live_typed_slice_pts T env p dq vals elem) := by
  unfold live_typed_slice_pts; infer_instance

instance live_typed_slice_pts_persistent (env : GlobalEnv (BasicMem T)) (p : MrPlace)
    (vals : List MrValue) (elem : Ty) :
    Persistent (PROP := IProp GF) (live_typed_slice_pts T env p .discard vals elem) := by
  unfold live_typed_slice_pts; infer_instance

theorem live_typed_slice_pts_to_uninit (env : GlobalEnv (BasicMem T)) (p : MrPlace) (dq : DFrac)
    (vals : List MrValue) (elem : Ty) :
    live_typed_slice_pts T env p dq vals elem ⊢@{IProp GF} live_typed_slice_pts_uninit T env p dq elem := by
  unfold live_typed_slice_pts live_typed_slice_pts_uninit
  iintro ⟨%bs, %sz, %al, _, Hraw, _⟩
  iexists bs; iexact Hraw

theorem live_typed_slice_pts_raw_to_slice_pts_raw (env : GlobalEnv (BasicMem T)) (p : MrPlace) (dq : DFrac)
    (bs : SpecList ByteVal) (elem : Ty) :
    live_typed_slice_pts_raw T env p dq bs elem ⊢@{IProp GF} slice_pts_raw T env p dq bs elem := by
  unfold live_typed_slice_pts_raw slice_pts_raw
  iintro ⟨%aid, %off, %cnt, %sz, %al, %hp, #Hm, Hlive⟩
  iexists aid, off, cnt, sz, al
  isplitr; · ipureintro; exact hp
  isplitr; · iexact Hm
  iapply live_slice_pts_to_raw; iexact Hlive

theorem live_typed_slice_pts_uninit_to_slice_pts_uninit (env : GlobalEnv (BasicMem T)) (p : MrPlace)
    (dq : DFrac) (elem : Ty) :
    live_typed_slice_pts_uninit T env p dq elem ⊢@{IProp GF} slice_pts_uninit T env p dq elem := by
  unfold live_typed_slice_pts_uninit slice_pts_uninit
  iintro ⟨%bs, H⟩; iexists bs
  iapply live_typed_slice_pts_raw_to_slice_pts_raw; iexact H

theorem live_typed_slice_pts_to_slice_pts (env : GlobalEnv (BasicMem T)) (p : MrPlace) (dq : DFrac)
    (vals : List MrValue) (elem : Ty) :
    live_typed_slice_pts T env p dq vals elem ⊢@{IProp GF} slice_pts T env p dq vals elem := by
  unfold live_typed_slice_pts slice_pts
  iintro ⟨%bs, %sz, %al, %hp, Hraw, Hv⟩
  iexists bs, sz, al
  isplitr; · ipureintro; exact hp
  isplitl [Hraw]
  · iapply live_typed_slice_pts_raw_to_slice_pts_raw; iexact Hraw
  · iexact Hv

theorem live_typed_slice_pts_raw_split (env : GlobalEnv (BasicMem T)) (p : MrPlace) (q1 q2 : Qp)
    (bs : SpecList ByteVal) (elem : Ty) :
    live_typed_slice_pts_raw T env p (.own (q1 + q2)) bs elem ⊣⊢@{IProp GF}
      live_typed_slice_pts_raw T env p (.own q1) bs elem ∗
      live_typed_slice_pts_raw T env p (.own q2) bs elem := by
  unfold live_typed_slice_pts_raw
  isplit
  · iintro ⟨%aid, %off, %cnt, %sz, %al, %hp, #Hm, Hsl⟩
    icases (live_slice_pts_split aid off q1 q2 bs).mp $$ Hsl with ⟨H1, H2⟩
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
    iapply (live_slice_pts_split aid1 off1 q1 q2 bs).mpr
    iframe Hsl1 Hsl2

theorem live_typed_slice_pts_raw_combine (env : GlobalEnv (BasicMem T)) (p : MrPlace)
    (dq1 dq2 : DFrac) (bs1 bs2 : SpecList ByteVal) (elem : Ty) :
    ⊢@{IProp GF} live_typed_slice_pts_raw T env p dq1 bs1 elem -∗
      live_typed_slice_pts_raw T env p dq2 bs2 elem -∗
      live_typed_slice_pts_raw T env p (dq1 • dq2) bs1 elem ∗ ⌜bs1 = bs2⌝ := by
  unfold live_typed_slice_pts_raw
  iintro ⟨%aid1, %off1, %cnt1, %sz1, %al1, ⟨%hlay1, %hlen1⟩, #Hm1, H1⟩
    ⟨%aid2, %off2, %cnt2, %sz2, %al2, ⟨%hlay2, %hlen2⟩, #Hm2, H2⟩
  ihave %heq := slice_meta_agree T p elem cnt1 cnt2 aid1 aid2 off1 off2 $$ Hm1 Hm2
  obtain ⟨rfl, rfl, rfl⟩ := heq
  rw [hlay1] at hlay2; cases hlay2
  have hlen : bs1.length = bs2.length := hlen1.trans hlen2.symm
  ihave ⟨H, %hbs⟩ := live_slice_pts_combine aid1 off1 dq1 dq2 bs1 bs2 hlen $$ H1 H2
  isplitl [H]
  · iexists aid1, off1, cnt1, sz1, al1
    isplitr; · ipureintro; exact ⟨hlay1, hlen1⟩
    isplitr; · iexact Hm1
    iexact H
  · ipureintro; exact hbs

theorem live_typed_slice_pts_raw_persist (env : GlobalEnv (BasicMem T)) (p : MrPlace) (dq : DFrac)
    (bs : SpecList ByteVal) (elem : Ty) :
    ⊢@{IProp GF} live_typed_slice_pts_raw T env p dq bs elem ==∗
      live_typed_slice_pts_raw T env p .discard bs elem := by
  unfold live_typed_slice_pts_raw
  iintro ⟨%aid, %off, %cnt, %sz, %al, %hp, #Hm, H⟩
  imod live_slice_pts_persist aid off dq bs $$ H with H'
  imodintro
  iexists aid, off, cnt, sz, al
  isplitr; · ipureintro; exact hp
  isplitr; · iexact Hm
  iexact H'

theorem live_typed_slice_pts_combine_same (env : GlobalEnv (BasicMem T)) (p : MrPlace)
    (dq1 dq2 : DFrac) (vals : List MrValue) (elem : Ty) :
    ⊢@{IProp GF} live_typed_slice_pts T env p dq1 vals elem -∗
      live_typed_slice_pts T env p dq2 vals elem -∗
      live_typed_slice_pts T env p (dq1 • dq2) vals elem := by
  unfold live_typed_slice_pts
  iintro ⟨%bs1, %sz1, %al1, %hp1, H1, Hv1⟩ ⟨%bs2, %sz2, %al2, %hp2, H2, _⟩
  ihave ⟨H, _⟩ := live_typed_slice_pts_raw_combine env p dq1 dq2 bs1 bs2 elem $$ H1 H2
  iexists bs1, sz1, al1
  isplitr; · ipureintro; exact hp1
  iframe H Hv1

theorem live_typed_slice_pts_combine (env : GlobalEnv (BasicMem T)) (p : MrPlace)
    (dq1 dq2 : DFrac) (vals1 vals2 : List MrValue) (elem : Ty) :
    ⊢@{IProp GF} live_typed_slice_pts T env p dq1 vals1 elem -∗
      live_typed_slice_pts T env p dq2 vals2 elem -∗
      live_typed_slice_pts T env p (dq1 • dq2) vals1 elem ∗ ⌜vals1 = vals2⌝ := by
  unfold live_typed_slice_pts
  iintro ⟨%bs1, %sz1, %al1, ⟨%hm1, %hlay1, %hdec1⟩, H1, Hv1⟩
    ⟨%bs2, %sz2, %al2, ⟨%hm2, %hlay2, %hdec2⟩, H2, _⟩
  ihave ⟨H, %hbs⟩ := live_typed_slice_pts_raw_combine env p dq1 dq2 bs1 bs2 elem $$ H1 H2
  have hlen : vals1.length = vals2.length := by
    rw [hm1] at hm2; injection hm2 with h1; injection h1 with h2; exact Int.ofNat.inj h2
  rw [hlay1] at hlay2; cases hlay2
  have hvals : vals1 = vals2 := by
    subst hbs; rw [← hlen, hdec1] at hdec2; exact Option.some.inj (ITree.ret.inj hdec2)
  isplitl [H Hv1]
  · iexists bs1, sz1, al1
    isplitr; · ipureintro; exact ⟨hm1, hlay1, hdec1⟩
    iframe H Hv1
  · ipureintro; exact hvals

theorem live_typed_slice_pts_agree (env : GlobalEnv (BasicMem T)) (p : MrPlace)
    (dq1 dq2 : DFrac) (vals1 vals2 : List MrValue) (elem : Ty) :
    ⊢@{IProp GF} live_typed_slice_pts T env p dq1 vals1 elem -∗
      live_typed_slice_pts T env p dq2 vals2 elem -∗ ⌜vals1 = vals2⌝ := by
  iintro H1 H2
  icases live_typed_slice_pts_combine env p dq1 dq2 vals1 vals2 elem $$ H1 H2 with ⟨_, $⟩

theorem live_typed_slice_pts_split_iff (env : GlobalEnv (BasicMem T)) (p : MrPlace) (q1 q2 : Qp)
    (vals : List MrValue) (elem : Ty) :
    live_typed_slice_pts T env p (.own (q1 + q2)) vals elem ⊣⊢@{IProp GF}
      live_typed_slice_pts T env p (.own q1) vals elem ∗
      live_typed_slice_pts T env p (.own q2) vals elem := by
  isplit
  · unfold live_typed_slice_pts
    iintro ⟨%bs, %sz, %al, %hp, Hraw, Hv⟩
    ihave ⟨H1, H2⟩ := (live_typed_slice_pts_raw_split env p q1 q2 bs elem).mp $$ Hraw
    ihave ⟨Hv1, Hv2⟩ := array_elems_valid_dup T env elem vals $$ Hv
    isplitl [H1 Hv1]
    · iexists bs, sz, al; isplitr; · ipureintro; exact hp
      iframe H1 Hv1
    · iexists bs, sz, al; isplitr; · ipureintro; exact hp
      iframe H2 Hv2
  · iintro ⟨H1, H2⟩
    have hdq : DFrac.own q1 • DFrac.own q2 = DFrac.own (q1 + q2) := rfl
    rw [← hdq]
    iapply live_typed_slice_pts_combine_same $$ H1 H2

theorem live_typed_slice_pts_persist (env : GlobalEnv (BasicMem T)) (p : MrPlace) (dq : DFrac)
    (vals : List MrValue) (elem : Ty) :
    ⊢@{IProp GF} live_typed_slice_pts T env p dq vals elem ==∗
      live_typed_slice_pts T env p .discard vals elem := by
  unfold live_typed_slice_pts
  iintro ⟨%bs, %sz, %al, %hp, Hraw, Hv⟩
  imod live_typed_slice_pts_raw_persist env p dq bs elem $$ Hraw with Hraw'
  imodintro
  iexists bs, sz, al; isplitr; · ipureintro; exact hp
  iframe Hraw' Hv

private theorem slice_meta_unpack_info (p : MrPlace) (elem : Ty) (count : Int)
    (aid : AllocId) (off : Offset) :
    slice_meta T p elem count aid off ⊢@{IProp GF}
      ∃ kind, ∃ ba, ∃ asz, ∃ aal,
        ⌜p.ptr.thin_pointer.provenance = some (aid, ())⌝ ∗
        alloc_info (T := T) aid kind ba asz aal := by
  unfold slice_meta
  iintro ⟨%kind, %ba, %asz, %aal, %sz', %al', %hp, #Hi⟩
  iexists kind, ba, asz, aal
  isplitr; · ipureintro; exact hp.2.2.2.1
  iexact Hi

/-- Zero-size `live_typed_slice_pts` equivalence (either `elem` is ZST or `vals = []`). -/
theorem live_typed_slice_pts_zero_bytes (env : GlobalEnv (BasicMem T)) (p : MrPlace) (dq : DFrac)
    (vals : List MrValue) (elem : Ty) (elemSz : Size) (elemAl : Align)
    (helay : elem.layout? T = some (.Sized elemSz elemAl))
    (hz : vals.length * elemSz.bytesNat = 0) :
    live_typed_slice_pts T env p dq vals elem ⊣⊢@{IProp GF} slice_pts T env p dq vals elem := by
  have hraw0 : ∀ bs, p.ptr.metadata = some (.ElementCount (Int.ofNat vals.length)) →
      live_typed_slice_pts_raw T env p dq bs elem ⊣⊢@{IProp GF} slice_pts_raw T env p dq bs elem := by
    intro bs hmeta
    unfold live_typed_slice_pts_raw slice_pts_raw
    isplit <;> iintro ⟨%aid, %off, %cnt, %sz', %al', ⟨%hl', %hlen⟩, #Hm, Hsl⟩
    · ihave %hcnt_eq := (show slice_meta T p elem cnt aid off ⊢@{IProp GF}
          ⌜p.ptr.metadata = some (.ElementCount cnt)⌝ from by
        unfold slice_meta; iintro ⟨%k, %ba, %asz, %aal, %s, %a, %hp, _⟩; ipureintro; exact hp.2.1) $$ Hm
      rw [hmeta] at hcnt_eq; injection hcnt_eq with h1; injection h1 with h2; subst h2
      rw [helay] at hl'; cases hl'
      have hlen0 : bs.length = 0 := by simpa [Int.toNat_natCast, Size.bytesNat] using hlen.trans hz
      have hbs0 : bs = [] := List.eq_nil_of_length_eq_zero hlen0
      subst hbs0
      iexists aid, off, (Int.ofNat vals.length), elemSz, elemAl
      isplitr; · ipureintro; exact ⟨helay, hlen⟩
      isplitr; · iexact Hm
      ihave _ := (live_slice_pts_nil aid off dq).mp $$ Hsl
      unfold alloc_slice_pts; itrivial
    · ihave %hcnt_eq := (show slice_meta T p elem cnt aid off ⊢@{IProp GF}
          ⌜p.ptr.metadata = some (.ElementCount cnt)⌝ from by
        unfold slice_meta; iintro ⟨%k, %ba, %asz, %aal, %s, %a, %hp, _⟩; ipureintro; exact hp.2.1) $$ Hm
      rw [hmeta] at hcnt_eq; injection hcnt_eq with h1; injection h1 with h2; subst h2
      rw [helay] at hl'; cases hl'
      have hlen0 : bs.length = 0 := by simpa [Int.toNat_natCast, Size.bytesNat] using hlen.trans hz
      have hbs0 : bs = [] := List.eq_nil_of_length_eq_zero hlen0
      subst hbs0
      iexists aid, off, (Int.ofNat vals.length), elemSz, elemAl
      isplitr; · ipureintro; exact ⟨helay, hlen⟩
      isplitr; · iexact Hm
      iapply (live_slice_pts_nil aid off dq).mpr; itrivial
  unfold live_typed_slice_pts slice_pts
  isplit
  · iintro ⟨%bs, %sz', %al', ⟨%hm, %hl', %hdec⟩, Hraw, Hv⟩
    iexists bs, sz', al'; isplitr; · ipureintro; exact ⟨hm, hl', hdec⟩
    isplitl [Hraw]; · iapply (hraw0 bs hm).mp; iexact Hraw
    iexact Hv
  · iintro ⟨%bs, %sz', %al', ⟨%hm, %hl', %hdec⟩, Hraw, Hv⟩
    iexists bs, sz', al'; isplitr; · ipureintro; exact ⟨hm, hl', hdec⟩
    isplitl [Hraw]; · iapply (hraw0 bs hm).mpr; iexact Hraw
    iexact Hv

/-- Zero-size uninitialized slice equivalence (`count.toNat * elemSz.bytesNat = 0`). -/
theorem live_typed_slice_pts_uninit_zero_bytes (env : GlobalEnv (BasicMem T)) (p : MrPlace) (dq : DFrac)
    (elem : Ty) (count : Int) (elemSz : Size) (elemAl : Align)
    (helay : elem.layout? T = some (.Sized elemSz elemAl))
    (hmeta : p.ptr.metadata = some (.ElementCount count))
    (hz : count.toNat * elemSz.bytesNat = 0) :
    live_typed_slice_pts_uninit T env p dq elem ⊣⊢@{IProp GF} slice_pts_uninit T env p dq elem := by
  have hraw0 : ∀ bs,
      live_typed_slice_pts_raw T env p dq bs elem ⊣⊢@{IProp GF} slice_pts_raw T env p dq bs elem := by
    intro bs
    unfold live_typed_slice_pts_raw slice_pts_raw
    isplit <;> iintro ⟨%aid, %off, %cnt, %sz', %al', ⟨%hl', %hlen⟩, #Hm, Hsl⟩
    · ihave %hcnt_eq := (show slice_meta T p elem cnt aid off ⊢@{IProp GF}
          ⌜p.ptr.metadata = some (.ElementCount cnt)⌝ from by
        unfold slice_meta; iintro ⟨%k, %ba, %asz, %aal, %s, %a, %hp, _⟩; ipureintro; exact hp.2.1) $$ Hm
      rw [hmeta] at hcnt_eq; injection hcnt_eq with h1; injection h1 with h2; subst h2
      rw [helay] at hl'; cases hl'
      have hlen0 : bs.length = 0 := by simpa [Size.bytesNat] using hlen.trans hz
      have hbs0 : bs = [] := List.eq_nil_of_length_eq_zero hlen0
      subst hbs0
      iexists aid, off, count, elemSz, elemAl
      isplitr; · ipureintro; exact ⟨helay, hlen⟩
      isplitr; · iexact Hm
      ihave _ := (live_slice_pts_nil aid off dq).mp $$ Hsl
      unfold alloc_slice_pts; itrivial
    · ihave %hcnt_eq := (show slice_meta T p elem cnt aid off ⊢@{IProp GF}
          ⌜p.ptr.metadata = some (.ElementCount cnt)⌝ from by
        unfold slice_meta; iintro ⟨%k, %ba, %asz, %aal, %s, %a, %hp, _⟩; ipureintro; exact hp.2.1) $$ Hm
      rw [hmeta] at hcnt_eq; injection hcnt_eq with h1; injection h1 with h2; subst h2
      rw [helay] at hl'; cases hl'
      have hlen0 : bs.length = 0 := by simpa [Size.bytesNat] using hlen.trans hz
      have hbs0 : bs = [] := List.eq_nil_of_length_eq_zero hlen0
      subst hbs0
      iexists aid, off, count, elemSz, elemAl
      isplitr; · ipureintro; exact ⟨helay, hlen⟩
      isplitr; · iexact Hm
      iapply (live_slice_pts_nil aid off dq).mpr; itrivial
  unfold live_typed_slice_pts_uninit slice_pts_uninit
  isplit
  · iintro ⟨%bs, Hraw⟩; iexists bs; iapply (hraw0 bs).mp; iexact Hraw
  · iintro ⟨%bs, Hraw⟩; iexists bs; iapply (hraw0 bs).mpr; iexact Hraw

private theorem bigSepL_live_array_elems_iff
    (env : GlobalEnv (BasicMem T)) (p : MrPlace) (dq : DFrac)
    (elem : Ty) (elemSz : Size) (elemAl : Align)
    (id : AllocId) (kind : AllocationKind) (ba : Address) (asz : Size) (aal : Align)
    (hasz : asz.bytesNat > 0) (helay : elem.layout? T = some (.Sized elemSz elemAl))
    (hprov : p.ptr.thin_pointer.provenance = some (id, ())) :
    ∀ (k : Nat) (vals : List MrValue),
      alloc_info (T := T) id kind ba asz aal ∗
        ([∗list] i ↦ v ∈ vals,
          live_place_pts T env (placeOffset p ⟨(k + i) * elemSz.raw⟩) dq v elem) ⊣⊢@{IProp GF}
      alloc_info (T := T) id kind ba asz aal ∗
        ([∗list] i ↦ v ∈ vals,
          place_pts T env (placeOffset p ⟨(k + i) * elemSz.raw⟩) dq v elem) ∗
        alloc_alive_nat T id kind asz dq (qp_nat_inv asz.bytesNat hasz) (vals.length * elemSz.bytesNat)
  | k, [] => by
    have h0 : alloc_alive_nat T id kind asz dq (qp_nat_inv asz.bytesNat hasz) (0 * elemSz.bytesNat) ⊣⊢@{IProp GF} emp := by
      simpa using alloc_alive_nat_zero (GF := GF) id kind asz dq (qp_nat_inv asz.bytesNat hasz)
    isplit <;> iintro ⟨#Hi, H1⟩
    · isplitr; · iexact Hi
      isplitr
      · iapply (BigSepL.bigSepL_nil (PROP := IProp GF)).mpr; itrivial
      · rw [List.length_nil]; iapply h0.mpr; itrivial
    · isplitr; · iexact Hi
      iapply (BigSepL.bigSepL_nil (PROP := IProp GF)).mpr; itrivial
  | k, v :: vs => by
    have hiff := live_place_pts_iff_place_pts_and_alive_nat (GF := GF) env
      (placeOffset p ⟨(k + 0) * elemSz.raw⟩) dq v elem elemSz elemAl
      id kind ba asz aal hasz helay (by simpa [placeOffset_provenance] using hprov)
    have ih := bigSepL_live_array_elems_iff env p dq elem elemSz elemAl id kind ba asz aal
      hasz helay hprov (k + 1) vs
    have hshift_live : (([∗list] i ↦ w ∈ vs,
          live_place_pts T env (placeOffset p ⟨(k + (i + 1)) * elemSz.raw⟩) dq w elem) : IProp GF) =
        ([∗list] i ↦ w ∈ vs,
          live_place_pts T env (placeOffset p ⟨((k + 1) + i) * elemSz.raw⟩) dq w elem) := by
      apply BigSepL.bigSepL_eq; intro i w _; congr 3; exact congrArg (· * elemSz.raw) (by omega)
    have hshift_pts : (([∗list] i ↦ w ∈ vs,
          place_pts T env (placeOffset p ⟨(k + (i + 1)) * elemSz.raw⟩) dq w elem) : IProp GF) =
        ([∗list] i ↦ w ∈ vs,
          place_pts T env (placeOffset p ⟨((k + 1) + i) * elemSz.raw⟩) dq w elem) := by
      apply BigSepL.bigSepL_eq; intro i w _; congr 3; exact congrArg (· * elemSz.raw) (by omega)
    have hmul : (v :: vs).length * elemSz.bytesNat = elemSz.bytesNat + vs.length * elemSz.bytesNat := by
      simp [List.length_cons, Nat.succ_mul, Nat.add_comm]
    isplit
    · iintro ⟨#Hi, Hlist⟩
      icases BigSepL.bigSepL_cons.mp $$ Hlist with ⟨Hv, Hrest⟩
      icases hiff.mp $$ [Hv] with ⟨_, Hv_p, Hal_v⟩
      · isplitr; · iexact Hi
        iexact Hv
      icases ih.mp $$ [Hrest] with ⟨_, Hrest_p, Hal_rest⟩
      · isplitr; · iexact Hi
        rw [← hshift_live]; iexact Hrest
      isplitr; · iexact Hi
      isplitl [Hv_p Hrest_p]
      · iapply BigSepL.bigSepL_cons.mpr; rw [hshift_pts]; iframe Hv_p Hrest_p
      · rw [hmul]
        iapply (alloc_alive_nat_add id kind asz dq (qp_nat_inv asz.bytesNat hasz) _ _).mpr
        iframe Hal_v Hal_rest
    · iintro ⟨#Hi, Hlist, Hal⟩
      icases BigSepL.bigSepL_cons.mp $$ Hlist with ⟨Hv_p, Hrest_p⟩
      have hal_add := alloc_alive_nat_add (GF := GF) id kind asz dq (qp_nat_inv asz.bytesNat hasz)
        elemSz.bytesNat (vs.length * elemSz.bytesNat)
      rw [← hmul] at hal_add
      icases hal_add.mp $$ Hal with ⟨Hal_v, Hal_rest⟩
      icases hiff.mpr $$ [Hv_p Hal_v] with ⟨_, Hv⟩
      · isplitr; · iexact Hi
        iframe Hv_p Hal_v
      icases ih.mpr $$ [Hrest_p Hal_rest] with ⟨_, Hrest⟩
      · isplitr; · iexact Hi
        isplitl [Hrest_p]; · rw [← hshift_pts]; iexact Hrest_p
        · iexact Hal_rest
      isplitr; · iexact Hi
      iapply BigSepL.bigSepL_cons.mpr; rw [hshift_live]; iframe Hv Hrest

private theorem bigSepL_live_array_uninit_iff
    (env : GlobalEnv (BasicMem T)) (p : MrPlace) (dq : DFrac)
    (elem : Ty) (elemSz : Size) (elemAl : Align)
    (id : AllocId) (kind : AllocationKind) (ba : Address) (asz : Size) (aal : Align)
    (hasz : asz.bytesNat > 0) (helay : elem.layout? T = some (.Sized elemSz elemAl))
    (hprov : p.ptr.thin_pointer.provenance = some (id, ())) :
    ∀ (idxs : List Nat),
      alloc_info (T := T) id kind ba asz aal ∗
        ([∗list] i ∈ idxs,
          live_place_pts_uninit T env (placeOffset p ⟨i * elemSz.raw⟩) dq elem) ⊣⊢@{IProp GF}
      alloc_info (T := T) id kind ba asz aal ∗
        ([∗list] i ∈ idxs,
          place_pts_uninit T env (placeOffset p ⟨i * elemSz.raw⟩) dq elem) ∗
        alloc_alive_nat T id kind asz dq (qp_nat_inv asz.bytesNat hasz) (idxs.length * elemSz.bytesNat)
  | [] => by
    have h0 : alloc_alive_nat T id kind asz dq (qp_nat_inv asz.bytesNat hasz) (0 * elemSz.bytesNat) ⊣⊢@{IProp GF} emp := by
      simpa using alloc_alive_nat_zero (GF := GF) id kind asz dq (qp_nat_inv asz.bytesNat hasz)
    isplit <;> iintro ⟨#Hi, _⟩
    · isplitr; · iexact Hi
      isplitr
      · iapply (BigSepL.bigSepL_nil (PROP := IProp GF)).mpr; itrivial
      · rw [List.length_nil]; iapply h0.mpr; itrivial
    · isplitr; · iexact Hi
      iapply (BigSepL.bigSepL_nil (PROP := IProp GF)).mpr; itrivial
  | i :: is => by
    have hiff := live_place_pts_uninit_iff_place_pts_uninit_and_alive_nat (GF := GF) env
      (placeOffset p ⟨i * elemSz.raw⟩) dq elem elemSz elemAl
      id kind ba asz aal hasz helay (by simpa [placeOffset_provenance] using hprov)
    have ih := bigSepL_live_array_uninit_iff env p dq elem elemSz elemAl id kind ba asz aal
      hasz helay hprov is
    have hmul : (i :: is).length * elemSz.bytesNat = elemSz.bytesNat + is.length * elemSz.bytesNat := by
      simp [List.length_cons, Nat.succ_mul, Nat.add_comm]
    isplit
    · iintro ⟨#Hi, Hlist⟩
      icases BigSepL.bigSepL_cons.mp $$ Hlist with ⟨Hi0, Hrest⟩
      icases hiff.mp $$ [Hi0] with ⟨_, Hi0_p, Hal0⟩
      · isplitr; · iexact Hi
        iexact Hi0
      icases ih.mp $$ [Hrest] with ⟨_, Hrest_p, Hal_rest⟩
      · isplitr; · iexact Hi
        iexact Hrest
      isplitr; · iexact Hi
      isplitl [Hi0_p Hrest_p]
      · iapply BigSepL.bigSepL_cons.mpr; iframe Hi0_p Hrest_p
      · rw [hmul]
        iapply (alloc_alive_nat_add id kind asz dq (qp_nat_inv asz.bytesNat hasz) _ _).mpr
        iframe Hal0 Hal_rest
    · iintro ⟨#Hi, Hlist, Hal⟩
      icases BigSepL.bigSepL_cons.mp $$ Hlist with ⟨Hi0_p, Hrest_p⟩
      have hal_add := alloc_alive_nat_add (GF := GF) id kind asz dq (qp_nat_inv asz.bytesNat hasz)
        elemSz.bytesNat (is.length * elemSz.bytesNat)
      rw [← hmul] at hal_add
      icases hal_add.mp $$ Hal with ⟨Hal0, Hal_rest⟩
      icases hiff.mpr $$ [Hi0_p Hal0] with ⟨_, Hi0⟩
      · isplitr; · iexact Hi
        iframe Hi0_p Hal0
      icases ih.mpr $$ [Hrest_p Hal_rest] with ⟨_, Hrest⟩
      · isplitr; · iexact Hi
        iframe Hrest_p Hal_rest
      isplitr; · iexact Hi
      iapply BigSepL.bigSepL_cons.mpr; iframe Hi0 Hrest

private theorem bigSepL_live_zero_array_elems_iff
    (env : GlobalEnv (BasicMem T)) (p : MrPlace) (dq : DFrac)
    (elem : Ty) (elemSz : Size) (elemAl : Align)
    (helay : elem.layout? T = some (.Sized elemSz elemAl))
    (hz : elemSz.bytesNat = 0) :
    ∀ (k : Nat) (vals : List MrValue),
      ([∗list] i ↦ v ∈ vals,
        live_place_pts T env (placeOffset p ⟨(k + i) * elemSz.raw⟩) dq v elem) ⊣⊢@{IProp GF}
      ([∗list] i ↦ v ∈ vals,
        place_pts T env (placeOffset p ⟨(k + i) * elemSz.raw⟩) dq v elem)
  | k, [] => (BigSepL.bigSepL_nil (PROP := IProp GF)).trans (BigSepL.bigSepL_nil (PROP := IProp GF)).symm
  | k, v :: vs => by
    have h0 := live_place_pts_zst (GF := GF) env (placeOffset p ⟨(k + 0) * elemSz.raw⟩) dq v elem elemSz elemAl helay hz
    have ih := bigSepL_live_zero_array_elems_iff env p dq elem elemSz elemAl helay hz (k + 1) vs
    have hshift_live : (([∗list] i ↦ w ∈ vs,
          live_place_pts T env (placeOffset p ⟨(k + (i + 1)) * elemSz.raw⟩) dq w elem) : IProp GF) =
        ([∗list] i ↦ w ∈ vs,
          live_place_pts T env (placeOffset p ⟨((k + 1) + i) * elemSz.raw⟩) dq w elem) := by
      apply BigSepL.bigSepL_eq; intro i w _; congr 3; exact congrArg (· * elemSz.raw) (by omega)
    have hshift_pts : (([∗list] i ↦ w ∈ vs,
          place_pts T env (placeOffset p ⟨(k + (i + 1)) * elemSz.raw⟩) dq w elem) : IProp GF) =
        ([∗list] i ↦ w ∈ vs,
          place_pts T env (placeOffset p ⟨((k + 1) + i) * elemSz.raw⟩) dq w elem) := by
      apply BigSepL.bigSepL_eq; intro i w _; congr 3; exact congrArg (· * elemSz.raw) (by omega)
    isplit <;> iintro H
    · icases BigSepL.bigSepL_cons.mp $$ H with ⟨Hv, Hrest⟩
      iapply BigSepL.bigSepL_cons.mpr; rw [hshift_pts]
      isplitl [Hv]; · iapply h0.mp; iexact Hv
      · iapply ih.mp; rw [← hshift_live]; iexact Hrest
    · icases BigSepL.bigSepL_cons.mp $$ H with ⟨Hv, Hrest⟩
      iapply BigSepL.bigSepL_cons.mpr; rw [hshift_live]
      isplitl [Hv]; · iapply h0.mpr; iexact Hv
      · iapply ih.mpr; rw [← hshift_pts]; iexact Hrest

private theorem bigSepL_live_zero_array_uninit_iff
    (env : GlobalEnv (BasicMem T)) (p : MrPlace) (dq : DFrac)
    (elem : Ty) (elemSz : Size) (elemAl : Align)
    (helay : elem.layout? T = some (.Sized elemSz elemAl))
    (hz : elemSz.bytesNat = 0) :
    ∀ (idxs : List Nat),
      ([∗list] i ∈ idxs,
        live_place_pts_uninit T env (placeOffset p ⟨i * elemSz.raw⟩) dq elem) ⊣⊢@{IProp GF}
      ([∗list] i ∈ idxs,
        place_pts_uninit T env (placeOffset p ⟨i * elemSz.raw⟩) dq elem)
  | [] => (BigSepL.bigSepL_nil (PROP := IProp GF)).trans (BigSepL.bigSepL_nil (PROP := IProp GF)).symm
  | i :: is => by
    have h0 := live_place_pts_uninit_zst (GF := GF) env (placeOffset p ⟨i * elemSz.raw⟩) dq elem elemSz elemAl helay hz
    have ih := bigSepL_live_zero_array_uninit_iff env p dq elem elemSz elemAl helay hz is
    isplit <;> iintro H <;> icases BigSepL.bigSepL_cons.mp $$ H with ⟨Hi0, Hrest⟩ <;>
      iapply BigSepL.bigSepL_cons.mpr
    · isplitl [Hi0]; · iapply h0.mp; iexact Hi0
      · iapply ih.mp; iexact Hrest
    · isplitl [Hi0]; · iapply h0.mpr; iexact Hi0
      · iapply ih.mpr; iexact Hrest

private theorem live_place_pts_extract_hasz
    (env : GlobalEnv (BasicMem T)) (p : MrPlace) (dq : DFrac)
    (v : MrValue) (ty : Ty) (sz : Size) (al : Align)
    (id : AllocId) (kind : AllocationKind) (ba : Address) (asz : Size) (aal : Align)
    (hlay : ty.layout? T = some (.Sized sz al)) (hpos : sz.bytesNat > 0)
    (hprov : p.ptr.thin_pointer.provenance = some (id, ())) :
    alloc_info (T := T) id kind ba asz aal ∗ live_place_pts T env p dq v ty ⊢@{IProp GF}
      ⌜asz.bytesNat > 0⌝ ∗ live_place_pts T env p dq v ty := by
  iintro ⟨#Hi, H⟩
  icases (live_place_pts_to_raw_and_alive env p dq v ty sz al hlay hpos).mp $$ H with
    ⟨%id', %k', %ba', %asz', %aal', ⟨%hprov', %hasz'⟩, #Hi', Hpts, Hal⟩
  have hid : id = id' := by rw [hprov] at hprov'; cases hprov'; rfl
  subst hid
  ihave %heq := alloc_info_agree (T := T) id kind k' ba ba' asz asz' aal aal' $$ Hi Hi'
  obtain ⟨rfl, rfl, rfl, rfl⟩ := heq
  isplitr; · ipureintro; exact hasz'
  iapply (live_place_pts_to_raw_and_alive env p dq v ty sz al hlay hpos).mpr
  iexists id, kind, ba, asz, aal
  isplitr; · ipureintro; exact ⟨hprov, hasz'⟩
  iframe Hi Hpts Hal

private theorem live_place_pts_uninit_extract_hasz
    (env : GlobalEnv (BasicMem T)) (p : MrPlace) (dq : DFrac)
    (ty : Ty) (sz : Size) (al : Align)
    (id : AllocId) (kind : AllocationKind) (ba : Address) (asz : Size) (aal : Align)
    (hlay : ty.layout? T = some (.Sized sz al)) (hpos : sz.bytesNat > 0)
    (hprov : p.ptr.thin_pointer.provenance = some (id, ())) :
    alloc_info (T := T) id kind ba asz aal ∗ live_place_pts_uninit T env p dq ty ⊢@{IProp GF}
      ⌜asz.bytesNat > 0⌝ ∗ live_place_pts_uninit T env p dq ty := by
  iintro ⟨#Hi, H⟩
  icases (live_place_pts_uninit_to_raw_and_alive env p dq ty sz al hlay hpos).mp $$ H with
    ⟨%id', %k', %ba', %asz', %aal', ⟨%hprov', %hasz'⟩, #Hi', Hpts, Hal⟩
  have hid : id = id' := by rw [hprov] at hprov'; cases hprov'; rfl
  subst hid
  ihave %heq := alloc_info_agree (T := T) id kind k' ba ba' asz asz' aal aal' $$ Hi Hi'
  obtain ⟨rfl, rfl, rfl, rfl⟩ := heq
  isplitr; · ipureintro; exact hasz'
  iapply (live_place_pts_uninit_to_raw_and_alive env p dq ty sz al hlay hpos).mpr
  iexists id, kind, ba, asz, aal
  isplitr; · ipureintro; exact ⟨hprov, hasz'⟩
  iframe Hi Hpts Hal

private theorem live_array_elems_extract_hasz
    (env : GlobalEnv (BasicMem T)) (p : MrPlace) (dq : DFrac)
    (id : AllocId) (kind : AllocationKind) (ba : Address) (asz : Size) (aal : Align)
    (hprov : p.ptr.thin_pointer.provenance = some (id, ()))
    (elem : Ty) (elemSz : Size) (elemAl : Align)
    (helay : elem.layout? T = some (.Sized elemSz elemAl))
    (vals : List MrValue) (hpos : 0 < vals.length * elemSz.bytesNat) :
    alloc_info (T := T) id kind ba asz aal ∗
      ([∗list] i ↦ v ∈ vals, live_place_pts T env (placeOffset p ⟨i * elemSz.raw⟩) dq v elem) ⊢@{IProp GF}
    ⌜asz.bytesNat > 0⌝ ∗
      ([∗list] i ↦ v ∈ vals, live_place_pts T env (placeOffset p ⟨i * elemSz.raw⟩) dq v elem) := by
  cases vals with
  | nil => simp at hpos
  | cons v vs =>
    have helem_pos : elemSz.bytesNat > 0 := Nat.pos_of_ne_zero (fun h0 => by simp [h0] at hpos)
    iintro ⟨#Hi, Hlist⟩
    icases BigSepL.bigSepL_cons.mp $$ Hlist with ⟨Hv, Hrest⟩
    icases live_place_pts_extract_hasz env (placeOffset p ⟨0 * elemSz.raw⟩) dq v elem elemSz elemAl
      id kind ba asz aal helay helem_pos (by simpa [placeOffset_provenance] using hprov) $$
      [Hv] with ⟨%hasz, Hv'⟩
    · isplitr; · iexact Hi
      iexact Hv
    isplitr; · ipureintro; exact hasz
    iapply BigSepL.bigSepL_cons.mpr; iframe Hv' Hrest

private theorem live_array_uninit_extract_hasz
    (env : GlobalEnv (BasicMem T)) (p : MrPlace) (dq : DFrac)
    (id : AllocId) (kind : AllocationKind) (ba : Address) (asz : Size) (aal : Align)
    (hprov : p.ptr.thin_pointer.provenance = some (id, ()))
    (elem : Ty) (elemSz : Size) (elemAl : Align)
    (helay : elem.layout? T = some (.Sized elemSz elemAl))
    (n : Nat) (hpos : 0 < n * elemSz.bytesNat) :
    alloc_info (T := T) id kind ba asz aal ∗
      ([∗list] i ∈ List.range n, live_place_pts_uninit T env (placeOffset p ⟨i * elemSz.raw⟩) dq elem) ⊢@{IProp GF}
    ⌜asz.bytesNat > 0⌝ ∗
      ([∗list] i ∈ List.range n, live_place_pts_uninit T env (placeOffset p ⟨i * elemSz.raw⟩) dq elem) := by
  cases n with
  | zero => simp at hpos
  | succ m =>
    have helem_pos : elemSz.bytesNat > 0 := Nat.pos_of_ne_zero (fun h0 => by simp [h0] at hpos)
    have hrange : List.range (m + 1) = 0 :: List.map Nat.succ (List.range m) := List.range_succ_eq_map
    iintro ⟨#Hi, Hlist⟩
    have hlist_eq : (([∗list] i ∈ List.range (m + 1),
          live_place_pts_uninit T env (placeOffset p ⟨i * elemSz.raw⟩) dq elem) : IProp GF) =
        ([∗list] i ∈ 0 :: List.map Nat.succ (List.range m),
          live_place_pts_uninit T env (placeOffset p ⟨i * elemSz.raw⟩) dq elem) := by
      rw [hrange]
    icases (show ([∗list] i ∈ List.range (m + 1),
          live_place_pts_uninit T env (placeOffset p ⟨i * elemSz.raw⟩) dq elem) ⊢@{IProp GF}
        live_place_pts_uninit T env (placeOffset p ⟨0 * elemSz.raw⟩) dq elem ∗
        ([∗list] i ∈ List.map Nat.succ (List.range m),
          live_place_pts_uninit T env (placeOffset p ⟨i * elemSz.raw⟩) dq elem) from by
      rw [hlist_eq, (BigSepL.bigSepL_cons (PROP := IProp GF)).to_eq]) $$ Hlist with ⟨H0, Hrest⟩
    icases live_place_pts_uninit_extract_hasz env (placeOffset p ⟨0 * elemSz.raw⟩) dq elem elemSz elemAl
      id kind ba asz aal helay helem_pos (by simpa [placeOffset_provenance] using hprov) $$
      [H0] with ⟨%hasz, H0'⟩
    · isplitr; · iexact Hi
      iexact H0
    isplitr; · ipureintro; exact hasz
    rw [hlist_eq]
    iapply BigSepL.bigSepL_cons.mpr; iframe H0' Hrest

/-- Full-split `⊣⊢` decomposition of `live_place_pts` for an array `.Array elem count`
    into `place_meta` and per-element `live_place_pts`. -/
theorem live_place_pts_array_split (env : GlobalEnv (BasicMem T)) (p : MrPlace) (dq : DFrac)
    (vals : List MrValue) (elem : Ty) (count : Int) (elemSz : Size) (elemAl : Align)
    (hwf : (Ty.Array elem count).Wf T env.prog)
    (helay : elem.layout? T = some (.Sized elemSz elemAl)) :
    live_place_pts T env p dq (.Tuple vals) (.Array elem count) ⊣⊢@{IProp GF}
      ∃ id, ∃ off, place_meta T p (.Array elem count) id off ∗
        ⌜vals.length = count.toNat⌝ ∗
        ([∗list] i ↦ v ∈ vals, live_place_pts T env (placeOffset p ⟨i * elemSz.raw⟩) dq v elem) := by
  obtain ⟨hcnt, helem_wf, hdvd, hlay_arr⟩ :=
    Ty.wf_array_layout T env.prog elem count elemSz elemAl hwf helay
  let arrTy := Ty.Array elem count
  let totalSz : Size := ⟨count.toNat * elemSz.raw⟩
  have hbase := place_pts_array_split (GF := GF) T env p dq vals elem count elemSz elemAl hwf helay
  have hk0_live : ∀ xs : List MrValue,
      (([∗list] i ↦ v ∈ xs, live_place_pts T env (placeOffset p ⟨(0 + i) * elemSz.raw⟩) dq v elem) : IProp GF) =
      ([∗list] i ↦ v ∈ xs, live_place_pts T env (placeOffset p ⟨i * elemSz.raw⟩) dq v elem) := by
    intro xs; apply BigSepL.bigSepL_eq; intro j w _; simp
  have hk0_pts : ∀ xs : List MrValue,
      (([∗list] i ↦ v ∈ xs, place_pts T env (placeOffset p ⟨(0 + i) * elemSz.raw⟩) dq v elem) : IProp GF) =
      ([∗list] i ↦ v ∈ xs, place_pts T env (placeOffset p ⟨i * elemSz.raw⟩) dq v elem) := by
    intro xs; apply BigSepL.bigSepL_eq; intro j w _; simp
  by_cases hz : totalSz.bytesNat = 0
  · have hpts_z := live_place_pts_zst (GF := GF) env p dq (.Tuple vals) arrTy totalSz elemAl hlay_arr hz
    isplit
    · iintro Hlive
      ihave Hpts := hpts_z.mp $$ Hlive
      icases hbase.mp $$ Hpts with ⟨%id, %off, #Hm, %hlen, Helems⟩
      iexists id, off
      isplitr; · iexact Hm
      isplitr; · ipureintro; exact hlen
      have hor : vals = [] ∨ elemSz.bytesNat = 0 := by
        have hmul : count.toNat * elemSz.bytesNat = 0 := hz
        rw [← hlen] at hmul; exact (Nat.mul_eq_zero.mp hmul).imp List.eq_nil_of_length_eq_zero (fun h => h)
      rcases hor with rfl | hez
      · iapply (BigSepL.bigSepL_nil (PROP := IProp GF)).mpr; itrivial
      · rw [← hk0_live vals]
        iapply (bigSepL_live_zero_array_elems_iff (GF := GF) env p dq elem elemSz elemAl helay hez 0 vals).mpr
        rw [hk0_pts vals]; iexact Helems
    · iintro ⟨%id, %off, #Hm, %hlen, Helems⟩
      iapply hpts_z.mpr
      iapply hbase.mpr
      iexists id, off
      isplitr; · iexact Hm
      isplitr; · ipureintro; exact hlen
      have hor : vals = [] ∨ elemSz.bytesNat = 0 := by
        have hmul : count.toNat * elemSz.bytesNat = 0 := hz
        rw [← hlen] at hmul; exact (Nat.mul_eq_zero.mp hmul).imp List.eq_nil_of_length_eq_zero (fun h => h)
      rcases hor with rfl | hez
      · iapply (BigSepL.bigSepL_nil (PROP := IProp GF)).mpr; itrivial
      · rw [← hk0_pts vals]
        iapply (bigSepL_live_zero_array_elems_iff (GF := GF) env p dq elem elemSz elemAl helay hez 0 vals).mp
        rw [hk0_live vals]; iexact Helems
  · have hpos : totalSz.bytesNat > 0 := Nat.pos_of_ne_zero hz
    isplit
    · iintro Hlive
      icases (live_place_pts_to_raw_and_alive env p dq (.Tuple vals) arrTy totalSz elemAl hlay_arr hpos).mp $$
          Hlive with ⟨%id, %kind, %ba, %asz, %aal, ⟨%hprov, %hasz⟩, #Hi, Hpts, Hal⟩
      icases hbase.mp $$ Hpts with ⟨%id', %off, #Hm, %hlen, Helems⟩
      icases place_meta_unpack_info p arrTy id' off $$ Hm with ⟨⟨%k', %ba', %asz', %aal', %hprov', #Hi'⟩, _⟩
      have hid : id = id' := by rw [hprov] at hprov'; cases hprov'; rfl
      rcases hid with rfl
      ihave %heq := alloc_info_agree (T := T) id kind k' ba ba' asz asz' aal aal' $$ Hi Hi'
      obtain ⟨hk, hba, hsz, hal⟩ := heq; subst k'; subst ba'; subst asz'; subst aal'
      have hmul_eq : vals.length * elemSz.bytesNat = totalSz.bytesNat := by
        simp only [totalSz, Size.bytesNat, hlen]
      have hal_fwd : alloc_alive (T := T) id kind asz
          (scaleDFrac dq (qpMulNat totalSz.bytesNat hpos (qp_nat_inv_default asz.bytesNat))) ⊢@{IProp GF}
          alloc_alive_nat T id kind asz dq (qp_nat_inv asz.bytesNat hasz) (vals.length * elemSz.bytesNat) := by
        rw [hmul_eq, (alloc_alive_nat_pos (GF := GF) id kind asz dq _ totalSz.bytesNat hpos).to_eq,
            qp_nat_inv_default_pos asz.bytesNat hasz]
      ihave Hal_nat := hal_fwd $$ Hal
      icases (bigSepL_live_array_elems_iff env p dq elem elemSz elemAl id kind ba asz aal hasz helay hprov 0 vals).mpr $$
          [Helems Hal_nat] with ⟨_, Helems_live⟩
      · isplitr; · iexact Hi
        rw [hk0_pts vals]; iframe Helems Hal_nat
      iexists id, off
      isplitr; · iexact Hm
      isplitr; · ipureintro; exact hlen
      rw [← hk0_live vals]; iexact Helems_live
    · iintro ⟨%id, %off, #Hm, %hlen, Helems_live⟩
      icases place_meta_unpack_info p arrTy id off $$ Hm with ⟨⟨%kind, %ba, %asz, %aal, %hprov, #Hi⟩, _⟩
      have hmul_eq : vals.length * elemSz.bytesNat = totalSz.bytesNat := by
        simp only [totalSz, Size.bytesNat, hlen]
      have hmul_pos : 0 < vals.length * elemSz.bytesNat := hmul_eq ▸ hpos
      icases live_array_elems_extract_hasz env p dq id kind ba asz aal hprov elem elemSz elemAl helay vals hmul_pos $$
          [Helems_live] with ⟨%hasz, Helems_live'⟩
      · isplitr; · iexact Hi
        iexact Helems_live
      icases (bigSepL_live_array_elems_iff env p dq elem elemSz elemAl id kind ba asz aal hasz helay hprov 0 vals).mp $$
          [Helems_live'] with ⟨_, Helems, Hal_nat⟩
      · isplitr; · iexact Hi
        rw [hk0_live vals]; iexact Helems_live'
      have hal_bwd : alloc_alive_nat T id kind asz dq (qp_nat_inv asz.bytesNat hasz) (vals.length * elemSz.bytesNat) ⊢@{IProp GF}
          alloc_alive (T := T) id kind asz
            (scaleDFrac dq (qpMulNat totalSz.bytesNat hpos (qp_nat_inv asz.bytesNat hasz))) := by
        rw [hmul_eq, (alloc_alive_nat_pos (GF := GF) id kind asz dq _ totalSz.bytesNat hpos).to_eq]
      ihave Hal := hal_bwd $$ Hal_nat
      ihave Hpts := hbase.mpr $$ [Helems]
      · iexists id, off; isplitr; · iexact Hm
        isplitr; · ipureintro; exact hlen
        rw [← hk0_pts vals]; iexact Helems
      iapply (live_place_pts_to_raw_and_alive env p dq (.Tuple vals) arrTy totalSz elemAl hlay_arr hpos).mpr
      iexists id, kind, ba, asz, aal
      isplitr; · ipureintro; exact ⟨hprov, hasz⟩
      isplitr; · iexact Hi
      isplitl [Hpts]; · iexact Hpts
      rw [qp_nat_inv_default_pos asz.bytesNat hasz]; iexact Hal

/-- Full-split `⊣⊢` decomposition of `live_place_pts_uninit` for an array `.Array elem count`
    into `place_meta` and per-element `live_place_pts_uninit`. -/
theorem live_place_pts_uninit_array_split (env : GlobalEnv (BasicMem T)) (p : MrPlace) (dq : DFrac)
    (elem : Ty) (count : Int) (elemSz : Size) (elemAl : Align)
    (hwf : (Ty.Array elem count).Wf T env.prog)
    (helay : elem.layout? T = some (.Sized elemSz elemAl)) :
    live_place_pts_uninit T env p dq (.Array elem count) ⊣⊢@{IProp GF}
      ∃ id, ∃ off, place_meta T p (.Array elem count) id off ∗
        ([∗list] i ∈ List.range count.toNat,
          live_place_pts_uninit T env (placeOffset p ⟨i * elemSz.raw⟩) dq elem) := by
  obtain ⟨hcnt, helem_wf, hdvd, hlay_arr⟩ :=
    Ty.wf_array_layout T env.prog elem count elemSz elemAl hwf helay
  let arrTy := Ty.Array elem count
  let totalSz : Size := ⟨count.toNat * elemSz.raw⟩
  have hbase := place_pts_uninit_array_split (GF := GF) T env p dq elem count elemSz elemAl hwf helay
  by_cases hz : totalSz.bytesNat = 0
  · have hpts_z := live_place_pts_uninit_zst (GF := GF) env p dq arrTy totalSz elemAl hlay_arr hz
    isplit
    · iintro Hlive
      ihave Hpts := hpts_z.mp $$ Hlive
      icases hbase.mp $$ Hpts with ⟨%id, %off, #Hm, Helems⟩
      iexists id, off; isplitr; · iexact Hm
      have hor : count.toNat = 0 ∨ elemSz.bytesNat = 0 := Nat.mul_eq_zero.mp hz
      rcases hor with hc0 | hez
      · rw [hc0, List.range_zero]; iapply (BigSepL.bigSepL_nil (PROP := IProp GF)).mpr; itrivial
      · iapply (bigSepL_live_zero_array_uninit_iff (GF := GF) env p dq elem elemSz elemAl helay hez (List.range count.toNat)).mpr
        iexact Helems
    · iintro ⟨%id, %off, #Hm, Helems⟩
      iapply hpts_z.mpr; iapply hbase.mpr
      iexists id, off; isplitr; · iexact Hm
      have hor : count.toNat = 0 ∨ elemSz.bytesNat = 0 := Nat.mul_eq_zero.mp hz
      rcases hor with hc0 | hez
      · rw [hc0, List.range_zero]; iapply (BigSepL.bigSepL_nil (PROP := IProp GF)).mpr; itrivial
      · iapply (bigSepL_live_zero_array_uninit_iff (GF := GF) env p dq elem elemSz elemAl helay hez (List.range count.toNat)).mp
        iexact Helems
  · have hpos : totalSz.bytesNat > 0 := Nat.pos_of_ne_zero hz
    isplit
    · iintro Hlive
      icases (live_place_pts_uninit_to_raw_and_alive env p dq arrTy totalSz elemAl hlay_arr hpos).mp $$
          Hlive with ⟨%id, %kind, %ba, %asz, %aal, ⟨%hprov, %hasz⟩, #Hi, Hpts, Hal⟩
      icases hbase.mp $$ Hpts with ⟨%id', %off, #Hm, Helems⟩
      icases place_meta_unpack_info p arrTy id' off $$ Hm with ⟨⟨%k', %ba', %asz', %aal', %hprov', #Hi'⟩, _⟩
      have hid : id = id' := by rw [hprov] at hprov'; cases hprov'; rfl
      rcases hid with rfl
      ihave %heq := alloc_info_agree (T := T) id kind k' ba ba' asz asz' aal aal' $$ Hi Hi'
      obtain ⟨hk, hba, hsz, hal⟩ := heq; subst k'; subst ba'; subst asz'; subst aal'
      have hmul_eq : (List.range count.toNat).length * elemSz.bytesNat = totalSz.bytesNat := by
        simp [totalSz, Size.bytesNat]
      have hal_fwd : alloc_alive (T := T) id kind asz
          (scaleDFrac dq (qpMulNat totalSz.bytesNat hpos (qp_nat_inv_default asz.bytesNat))) ⊢@{IProp GF}
          alloc_alive_nat T id kind asz dq (qp_nat_inv asz.bytesNat hasz)
            ((List.range count.toNat).length * elemSz.bytesNat) := by
        rw [hmul_eq, (alloc_alive_nat_pos (GF := GF) id kind asz dq _ totalSz.bytesNat hpos).to_eq,
            qp_nat_inv_default_pos asz.bytesNat hasz]
      ihave Hal_nat := hal_fwd $$ Hal
      icases (bigSepL_live_array_uninit_iff env p dq elem elemSz elemAl id kind ba asz aal hasz helay hprov
          (List.range count.toNat)).mpr $$ [Helems Hal_nat] with ⟨_, Helems_live⟩
      · isplitr; · iexact Hi
        iframe Helems Hal_nat
      iexists id, off; isplitr; · iexact Hm
      iexact Helems_live
    · iintro ⟨%id, %off, #Hm, Helems_live⟩
      icases place_meta_unpack_info p arrTy id off $$ Hm with ⟨⟨%kind, %ba, %asz, %aal, %hprov, #Hi⟩, _⟩
      have hmul_pos : 0 < count.toNat * elemSz.bytesNat := hpos
      icases live_array_uninit_extract_hasz env p dq id kind ba asz aal hprov elem elemSz elemAl helay count.toNat hmul_pos $$
          [Helems_live] with ⟨%hasz, Helems_live'⟩
      · isplitr; · iexact Hi
        iexact Helems_live
      icases (bigSepL_live_array_uninit_iff env p dq elem elemSz elemAl id kind ba asz aal hasz helay hprov
          (List.range count.toNat)).mp $$ [Helems_live'] with ⟨_, Helems, Hal_nat⟩
      · isplitr; · iexact Hi
        iexact Helems_live'
      have hmul_eq : (List.range count.toNat).length * elemSz.bytesNat = totalSz.bytesNat := by
        simp [totalSz, Size.bytesNat]
      have hal_bwd : alloc_alive_nat T id kind asz dq (qp_nat_inv asz.bytesNat hasz)
          ((List.range count.toNat).length * elemSz.bytesNat) ⊢@{IProp GF}
          alloc_alive (T := T) id kind asz
            (scaleDFrac dq (qpMulNat totalSz.bytesNat hpos (qp_nat_inv asz.bytesNat hasz))) := by
        rw [hmul_eq, (alloc_alive_nat_pos (GF := GF) id kind asz dq _ totalSz.bytesNat hpos).to_eq]
      ihave Hal := hal_bwd $$ Hal_nat
      ihave Hpts := hbase.mpr $$ [Helems]
      · iexists id, off; isplitr; · iexact Hm
        iexact Helems
      iapply (live_place_pts_uninit_to_raw_and_alive env p dq arrTy totalSz elemAl hlay_arr hpos).mpr
      iexists id, kind, ba, asz, aal
      isplitr; · ipureintro; exact ⟨hprov, hasz⟩
      isplitr; · iexact Hi
      isplitl [Hpts]; · iexact Hpts
      rw [qp_nat_inv_default_pos asz.bytesNat hasz]; iexact Hal

/-- Full-split `⊣⊢` decomposition of `live_typed_slice_pts` into `slice_meta` and per-element `live_place_pts`. -/
theorem live_typed_slice_pts_split (env : GlobalEnv (BasicMem T)) (p : MrPlace) (dq : DFrac)
    (vals : List MrValue) (elem : Ty) (elemSz : Size) (elemAl : Align)
    (hwf : elem.Wf T env.prog)
    (helay : elem.layout? T = some (.Sized elemSz elemAl)) :
    live_typed_slice_pts T env p dq vals elem ⊣⊢@{IProp GF}
      ∃ aid, ∃ off, slice_meta T p elem (Int.ofNat vals.length) aid off ∗
        ([∗list] i ↦ v ∈ vals, live_place_pts T env (placeOffset p ⟨i * elemSz.raw⟩) dq v elem) := by
  have hbase := slice_pts_split (GF := GF) T env p dq vals elem elemSz elemAl hwf helay
  have hk0_live : (([∗list] i ↦ v ∈ vals, live_place_pts T env (placeOffset p ⟨(0 + i) * elemSz.raw⟩) dq v elem) : IProp GF) =
      ([∗list] i ↦ v ∈ vals, live_place_pts T env (placeOffset p ⟨i * elemSz.raw⟩) dq v elem) := by
    apply BigSepL.bigSepL_eq; intro j w _; simp
  have hk0_pts : (([∗list] i ↦ v ∈ vals, place_pts T env (placeOffset p ⟨(0 + i) * elemSz.raw⟩) dq v elem) : IProp GF) =
      ([∗list] i ↦ v ∈ vals, place_pts T env (placeOffset p ⟨i * elemSz.raw⟩) dq v elem) := by
    apply BigSepL.bigSepL_eq; intro j w _; simp
  by_cases hz : vals.length * elemSz.bytesNat = 0
  · have hpts_z := live_typed_slice_pts_zero_bytes (GF := GF) env p dq vals elem elemSz elemAl helay hz
    isplit
    · iintro Hlive
      ihave Hpts := hpts_z.mp $$ Hlive
      icases hbase.mp $$ Hpts with ⟨%aid, %off, #Hm, Helems⟩
      iexists aid, off; isplitr; · iexact Hm
      rcases Nat.mul_eq_zero.mp hz with h0 | hez
      · have hnil : vals = [] := List.eq_nil_of_length_eq_zero h0
        subst hnil; iapply (BigSepL.bigSepL_nil (PROP := IProp GF)).mpr; itrivial
      · rw [← hk0_live]
        iapply (bigSepL_live_zero_array_elems_iff (GF := GF) env p dq elem elemSz elemAl helay hez 0 vals).mpr
        rw [hk0_pts]; iexact Helems
    · iintro ⟨%aid, %off, #Hm, Helems⟩
      iapply hpts_z.mpr; iapply hbase.mpr
      iexists aid, off; isplitr; · iexact Hm
      rcases Nat.mul_eq_zero.mp hz with h0 | hez
      · have hnil : vals = [] := List.eq_nil_of_length_eq_zero h0
        subst hnil; iapply (BigSepL.bigSepL_nil (PROP := IProp GF)).mpr; itrivial
      · rw [← hk0_pts]
        iapply (bigSepL_live_zero_array_elems_iff (GF := GF) env p dq elem elemSz elemAl helay hez 0 vals).mp
        rw [hk0_live]; iexact Helems
  · have hpos : vals.length * elemSz.bytesNat > 0 := Nat.pos_of_ne_zero hz
    isplit
    · unfold live_typed_slice_pts live_typed_slice_pts_raw
      iintro ⟨%bs, %sz', %al', ⟨%hmeta, %hl', %hdec⟩,
        ⟨%aid, %off, %cnt, %sz'', %al'', ⟨%hl'', %hlen_bs⟩, #Hm, Hsl⟩, Hfv⟩
      ihave %hcnt_eq := (show slice_meta T p elem cnt aid off ⊢@{IProp GF}
          ⌜p.ptr.metadata = some (.ElementCount cnt)⌝ from by
        unfold slice_meta; iintro ⟨%k, %ba, %asz, %aal, %s, %a, %hp, _⟩; ipureintro; exact hp.2.1) $$ Hm
      rw [hmeta] at hcnt_eq; injection hcnt_eq with h1; injection h1 with h2; subst h2
      rw [helay] at hl' hl''; cases hl'; cases hl''
      have hlen_eq : bs.length = vals.length * elemSz.bytesNat := by simpa [Int.toNat_natCast, Size.bytesNat] using hlen_bs
      have hbs_pos : bs.length > 0 := hlen_eq ▸ hpos
      icases (live_slice_pts_to_raw_and_alive aid off dq bs hbs_pos).mp $$ Hsl with
        ⟨%kind, %ba, %asz, %aal, %hasz, #Hi, Hsl_raw, Hal⟩
      icases slice_meta_unpack_info p elem (Int.ofNat vals.length) aid off $$ Hm with
        ⟨%k', %ba', %asz', %aal', %hprov, #Hi'⟩
      ihave %heq := alloc_info_agree (T := T) aid kind k' ba ba' asz asz' aal aal' $$ Hi Hi'
      obtain ⟨rfl, rfl, rfl, rfl⟩ := heq
      have hq_eq : qpMulNat bs.length hbs_pos (qp_nat_inv_default asz.bytesNat) =
          qpMulNat (vals.length * elemSz.bytesNat) hpos (qp_nat_inv asz.bytesNat hasz) := by
        rw [qp_nat_inv_default_pos asz.bytesNat hasz]; ext; simp [qpMulNat_val, hlen_eq]
      have hal_fwd : alloc_alive (T := T) aid kind asz
          (scaleDFrac dq (qpMulNat bs.length hbs_pos (qp_nat_inv_default asz.bytesNat))) ⊢@{IProp GF}
          alloc_alive_nat T aid kind asz dq (qp_nat_inv asz.bytesNat hasz) (vals.length * elemSz.bytesNat) := by
        rw [hq_eq, (alloc_alive_nat_pos (GF := GF) aid kind asz dq _ (vals.length * elemSz.bytesNat) hpos).to_eq]
      ihave Hal_nat := hal_fwd $$ Hal
      ihave Hpts : slice_pts T env p dq vals elem $$ [Hsl_raw Hfv]
      · unfold slice_pts slice_pts_raw
        iexists bs, elemSz, elemAl
        isplitr; · ipureintro; exact ⟨hmeta, helay, hdec⟩
        isplitl [Hsl_raw]
        · iexists aid, off, (Int.ofNat vals.length), elemSz, elemAl
          isplitr; · ipureintro; exact ⟨helay, hlen_bs⟩
          isplitr; · iexact Hm
          iexact Hsl_raw
        · iexact Hfv
      icases hbase.mp $$ Hpts with ⟨%aid', %off', #Hm', Helems⟩
      ihave %heq' := slice_meta_agree T p elem (Int.ofNat vals.length) (Int.ofNat vals.length) aid aid' off off' $$ Hm Hm'
      obtain ⟨_, rfl, rfl⟩ := heq'
      icases (bigSepL_live_array_elems_iff env p dq elem elemSz elemAl aid kind ba asz aal hasz helay hprov 0 vals).mpr $$
          [Helems Hal_nat] with ⟨_, Helems_live⟩
      · isplitr; · iexact Hi
        rw [hk0_pts]; iframe Helems Hal_nat
      iexists aid, off; isplitr; · iexact Hm
      rw [← hk0_live]; iexact Helems_live
    · iintro ⟨%aid, %off, #Hm, Helems_live⟩
      icases slice_meta_unpack_info p elem (Int.ofNat vals.length) aid off $$ Hm with
        ⟨%kind, %ba, %asz, %aal, %hprov, #Hi⟩
      icases live_array_elems_extract_hasz env p dq aid kind ba asz aal hprov elem elemSz elemAl helay vals hpos $$
          [Helems_live] with ⟨%hasz, Helems_live'⟩
      · isplitr; · iexact Hi
        iexact Helems_live
      icases (bigSepL_live_array_elems_iff env p dq elem elemSz elemAl aid kind ba asz aal hasz helay hprov 0 vals).mp $$
          [Helems_live'] with ⟨_, Helems, Hal_nat⟩
      · isplitr; · iexact Hi
        rw [hk0_live]; iexact Helems_live'
      ihave Hpts := hbase.mpr $$ [Helems]
      · iexists aid, off; isplitr; · iexact Hm
        rw [← hk0_pts]; iexact Helems
      unfold slice_pts slice_pts_raw
      icases Hpts with ⟨%bs, %sz', %al', ⟨%hmeta, %hl', %hdec⟩,
        ⟨%aid', %off', %cnt', %sz'', %al'', ⟨%hl'', %hlen_bs⟩, #Hm', Hsl_raw⟩, Hfv⟩
      ihave %heq' := slice_meta_agree T p elem (Int.ofNat vals.length) cnt' aid aid' off off' $$ Hm Hm'
      obtain ⟨rfl, rfl, rfl⟩ := heq'
      rw [helay] at hl' hl''; cases hl'; cases hl''
      have hlen_eq : bs.length = vals.length * elemSz.bytesNat := by simpa [Int.toNat_natCast, Size.bytesNat] using hlen_bs
      have hbs_pos : bs.length > 0 := hlen_eq ▸ hpos
      have hq_eq : qpMulNat bs.length hbs_pos (qp_nat_inv asz.bytesNat hasz) =
          qpMulNat (vals.length * elemSz.bytesNat) hpos (qp_nat_inv asz.bytesNat hasz) := by
        ext; simp [qpMulNat_val, hlen_eq]
      have hal_bwd : alloc_alive_nat T aid kind asz dq (qp_nat_inv asz.bytesNat hasz) (vals.length * elemSz.bytesNat) ⊢@{IProp GF}
          alloc_alive (T := T) aid kind asz
            (scaleDFrac dq (qpMulNat bs.length hbs_pos (qp_nat_inv asz.bytesNat hasz))) := by
        rw [hq_eq, (alloc_alive_nat_pos (GF := GF) aid kind asz dq _ (vals.length * elemSz.bytesNat) hpos).to_eq]
      ihave Hal := hal_bwd $$ Hal_nat
      ihave Hsl_live : live_slice_pts (T := T) aid off dq bs $$ [Hsl_raw Hal]
      · iapply (live_slice_pts_to_raw_and_alive aid off dq bs hbs_pos).mpr
        iexists kind, ba, asz, aal
        isplitr; · ipureintro; exact hasz
        isplitr; · iexact Hi
        isplitl [Hsl_raw]; · iexact Hsl_raw
        rw [qp_nat_inv_default_pos asz.bytesNat hasz]; iexact Hal
      unfold live_typed_slice_pts live_typed_slice_pts_raw
      iexists bs, elemSz, elemAl
      isplitr; · ipureintro; exact ⟨hmeta, helay, hdec⟩
      isplitl [Hsl_live]
      · iexists aid, off, (Int.ofNat vals.length), elemSz, elemAl
        isplitr; · ipureintro; exact ⟨helay, hlen_bs⟩
        isplitr; · iexact Hm
        iexact Hsl_live
      · iexact Hfv

/-- Full-split `⊣⊢` decomposition of `live_typed_slice_pts_uninit` into `slice_meta` and per-element `live_place_pts_uninit`. -/
theorem live_typed_slice_pts_uninit_split (env : GlobalEnv (BasicMem T)) (p : MrPlace) (dq : DFrac)
    (elem : Ty) (count : Int) (elemSz : Size) (elemAl : Align)
    (hwf : elem.Wf T env.prog)
    (helay : elem.layout? T = some (.Sized elemSz elemAl))
    (hmeta : p.ptr.metadata = some (.ElementCount count)) :
    live_typed_slice_pts_uninit T env p dq elem ⊣⊢@{IProp GF}
      ∃ aid, ∃ off, slice_meta T p elem count aid off ∗
        ([∗list] i ∈ List.range count.toNat,
          live_place_pts_uninit T env (placeOffset p ⟨i * elemSz.raw⟩) dq elem) := by
  have hbase := slice_pts_uninit_split (GF := GF) T env p dq elem count elemSz elemAl hwf helay hmeta
  by_cases hz : count.toNat * elemSz.bytesNat = 0
  · have hpts_z := live_typed_slice_pts_uninit_zero_bytes (GF := GF) env p dq elem count elemSz elemAl helay hmeta hz
    isplit
    · iintro Hlive
      ihave Hpts := hpts_z.mp $$ Hlive
      icases hbase.mp $$ Hpts with ⟨%aid, %off, #Hm, Helems⟩
      iexists aid, off; isplitr; · iexact Hm
      rcases Nat.mul_eq_zero.mp hz with hc0 | hez
      · rw [hc0, List.range_zero]; iapply (BigSepL.bigSepL_nil (PROP := IProp GF)).mpr; itrivial
      · iapply (bigSepL_live_zero_array_uninit_iff (GF := GF) env p dq elem elemSz elemAl helay hez (List.range count.toNat)).mpr
        iexact Helems
    · iintro ⟨%aid, %off, #Hm, Helems⟩
      iapply hpts_z.mpr; iapply hbase.mpr
      iexists aid, off; isplitr; · iexact Hm
      rcases Nat.mul_eq_zero.mp hz with hc0 | hez
      · rw [hc0, List.range_zero]; iapply (BigSepL.bigSepL_nil (PROP := IProp GF)).mpr; itrivial
      · iapply (bigSepL_live_zero_array_uninit_iff (GF := GF) env p dq elem elemSz elemAl helay hez (List.range count.toNat)).mp
        iexact Helems
  · have hpos : count.toNat * elemSz.bytesNat > 0 := Nat.pos_of_ne_zero hz
    isplit
    · unfold live_typed_slice_pts_uninit live_typed_slice_pts_raw
      iintro ⟨%bs, %aid, %off, %cnt', %sz', %al', ⟨%hl', %hlen_bs⟩, #Hm, Hsl⟩
      ihave %hcnt_eq := (show slice_meta T p elem cnt' aid off ⊢@{IProp GF}
          ⌜p.ptr.metadata = some (.ElementCount cnt')⌝ from by
        unfold slice_meta; iintro ⟨%k, %ba, %asz, %aal, %s, %a, %hp, _⟩; ipureintro; exact hp.2.1) $$ Hm
      rw [hmeta] at hcnt_eq; injection hcnt_eq with h1; injection h1 with h2; subst h2
      rw [helay] at hl'; cases hl'
      have hlen_eq : bs.length = count.toNat * elemSz.bytesNat := by simpa [Size.bytesNat] using hlen_bs
      have hbs_pos : bs.length > 0 := hlen_eq ▸ hpos
      icases (live_slice_pts_to_raw_and_alive aid off dq bs hbs_pos).mp $$ Hsl with
        ⟨%kind, %ba, %asz, %aal, %hasz, #Hi, Hsl_raw, Hal⟩
      icases slice_meta_unpack_info p elem count aid off $$ Hm with
        ⟨%k', %ba', %asz', %aal', %hprov, #Hi'⟩
      ihave %heq := alloc_info_agree (T := T) aid kind k' ba ba' asz asz' aal aal' $$ Hi Hi'
      obtain ⟨rfl, rfl, rfl, rfl⟩ := heq
      have hmul_eq : (List.range count.toNat).length * elemSz.bytesNat = count.toNat * elemSz.bytesNat := by simp
      have hal_fwd : alloc_alive (T := T) aid kind asz
          (scaleDFrac dq (qpMulNat bs.length hbs_pos (qp_nat_inv_default asz.bytesNat))) ⊢@{IProp GF}
          alloc_alive_nat T aid kind asz dq (qp_nat_inv asz.bytesNat hasz)
            ((List.range count.toNat).length * elemSz.bytesNat) := by
        rw [hmul_eq, ← hlen_eq, (alloc_alive_nat_pos (GF := GF) aid kind asz dq _ bs.length hbs_pos).to_eq,
            qp_nat_inv_default_pos asz.bytesNat hasz]
      ihave Hal_nat := hal_fwd $$ Hal
      ihave Hpts : slice_pts_uninit T env p dq elem $$ [Hsl_raw]
      · unfold slice_pts_uninit slice_pts_raw
        iexists bs, aid, off, count, elemSz, elemAl
        isplitr; · ipureintro; exact ⟨helay, hlen_bs⟩
        isplitr; · iexact Hm
        iexact Hsl_raw
      icases hbase.mp $$ Hpts with ⟨%aid', %off', #Hm', Helems⟩
      ihave %heq' := slice_meta_agree T p elem count count aid aid' off off' $$ Hm Hm'
      obtain ⟨_, rfl, rfl⟩ := heq'
      icases (bigSepL_live_array_uninit_iff env p dq elem elemSz elemAl aid kind ba asz aal hasz helay hprov
          (List.range count.toNat)).mpr $$ [Helems Hal_nat] with ⟨_, Helems_live⟩
      · isplitr; · iexact Hi
        iframe Helems Hal_nat
      iexists aid, off; isplitr; · iexact Hm
      iexact Helems_live
    · iintro ⟨%aid, %off, #Hm, Helems_live⟩
      icases slice_meta_unpack_info p elem count aid off $$ Hm with
        ⟨%kind, %ba, %asz, %aal, %hprov, #Hi⟩
      icases live_array_uninit_extract_hasz env p dq aid kind ba asz aal hprov elem elemSz elemAl helay count.toNat hpos $$
          [Helems_live] with ⟨%hasz, Helems_live'⟩
      · isplitr; · iexact Hi
        iexact Helems_live
      icases (bigSepL_live_array_uninit_iff env p dq elem elemSz elemAl aid kind ba asz aal hasz helay hprov
          (List.range count.toNat)).mp $$ [Helems_live'] with ⟨_, Helems, Hal_nat⟩
      · isplitr; · iexact Hi
        iexact Helems_live'
      ihave Hpts := hbase.mpr $$ [Helems]
      · iexists aid, off; isplitr; · iexact Hm
        iexact Helems
      unfold slice_pts_uninit slice_pts_raw
      icases Hpts with ⟨%bs, %aid', %off', %cnt', %sz', %al', ⟨%hl', %hlen_bs⟩, #Hm', Hsl_raw⟩
      ihave %heq' := slice_meta_agree T p elem count cnt' aid aid' off off' $$ Hm Hm'
      obtain ⟨rfl, rfl, rfl⟩ := heq'
      rw [helay] at hl'; cases hl'
      have hlen_eq : bs.length = count.toNat * elemSz.bytesNat := by simpa [Size.bytesNat] using hlen_bs
      have hbs_pos : bs.length > 0 := hlen_eq ▸ hpos
      have hmul_eq : (List.range count.toNat).length * elemSz.bytesNat = count.toNat * elemSz.bytesNat := by simp
      have hml_pos : (List.range count.toNat).length * elemSz.bytesNat > 0 := by simpa using hpos
      have hq_eq : qpMulNat bs.length hbs_pos (qp_nat_inv asz.bytesNat hasz) =
          qpMulNat ((List.range count.toNat).length * elemSz.bytesNat) hml_pos (qp_nat_inv asz.bytesNat hasz) := by
        ext; simp [qpMulNat_val, hlen_eq]
      have hal_bwd : alloc_alive_nat T aid kind asz dq (qp_nat_inv asz.bytesNat hasz)
          ((List.range count.toNat).length * elemSz.bytesNat) ⊢@{IProp GF}
          alloc_alive (T := T) aid kind asz
            (scaleDFrac dq (qpMulNat bs.length hbs_pos (qp_nat_inv asz.bytesNat hasz))) := by
        rw [hq_eq, (alloc_alive_nat_pos (GF := GF) aid kind asz dq _ _ hml_pos).to_eq]
      ihave Hal := hal_bwd $$ Hal_nat
      unfold live_typed_slice_pts_uninit live_typed_slice_pts_raw
      iexists bs, aid, off, count, elemSz, elemAl
      isplitr; · ipureintro; exact ⟨helay, hlen_bs⟩
      isplitr; · iexact Hm
      iapply (live_slice_pts_to_raw_and_alive aid off dq bs hbs_pos).mpr
      iexists kind, ba, asz, aal
      isplitr; · ipureintro; exact hasz
      isplitr; · iexact Hi
      isplitl [Hsl_raw]; · iexact Hsl_raw
      rw [qp_nat_inv_default_pos asz.bytesNat hasz]; iexact Hal

/-- Bi-entailment casting between array `live_place_pts` and wide `live_typed_slice_pts`. -/
theorem live_typed_slice_pts_iff_array (env : GlobalEnv (BasicMem T)) (p : MrPlace) (dq : DFrac)
    (vals : List MrValue) (elem : Ty) (count : Int)
    (hwf : (Ty.Array elem count).Wf T env.prog) :
    live_place_pts T env p dq (.Tuple vals) (.Array elem count) ⊣⊢@{IProp GF}
      live_typed_slice_pts T env { p with ptr := p.ptr.thin_pointer.widen (some (.ElementCount count)) } dq vals elem := by
  obtain ⟨hcnt, helem_wf, elemSz, elemAl, helay⟩ := Ty.wf_array T env.prog elem count hwf
  obtain ⟨_, _, _, hlay_arr⟩ := Ty.wf_array_layout T env.prog elem count elemSz elemAl hwf helay
  let p_wide : MrPlace := { p with ptr := p.ptr.thin_pointer.widen (some (.ElementCount count)) }
  have hplace_eq : ∀ i : Nat, placeOffset p_wide ⟨i * elemSz.raw⟩ = placeOffset p ⟨i * elemSz.raw⟩ := by
    intro i; simp [p_wide, placeOffset, ThinPointer.widen]
  have hbig_eq : (([∗list] i ↦ v ∈ vals,
        live_place_pts T env (placeOffset p_wide ⟨i * elemSz.raw⟩) dq v elem) : IProp GF) =
      ([∗list] i ↦ v ∈ vals,
        live_place_pts T env (placeOffset p ⟨i * elemSz.raw⟩) dq v elem) := by
    apply BigSepL.bigSepL_eq; intro i v _; rw [hplace_eq i]
  have harr_split := live_place_pts_array_split (GF := GF) env p dq vals elem count elemSz elemAl hwf helay
  have hsl_split := live_typed_slice_pts_split (GF := GF) env p_wide dq vals elem elemSz elemAl helem_wf helay
  isplit
  · iintro Hpts
    icases harr_split.mp $$ Hpts with ⟨%aid, %off, #Hm, %hlen, Helems⟩
    have hce : count = Int.ofNat vals.length := by rw [hlen]; exact (Int.toNat_of_nonneg hcnt).symm
    iapply hsl_split.mpr
    iexists aid, off
    isplitr
    · rw [← hce]
      iapply (slice_meta_of_place_meta_array T p elem count aid off elemSz elemAl hcnt helay hlay_arr) $$ Hm
    · rw [hbig_eq]; iexact Helems
  · iintro Hs
    icases hsl_split.mp $$ Hs with ⟨%aid, %off, #Hm, Helems⟩
    ihave %hcnt_eq := (show slice_meta T p_wide elem (Int.ofNat vals.length) aid off ⊢@{IProp GF}
        ⌜p_wide.ptr.metadata = some (.ElementCount (Int.ofNat vals.length))⌝ from by
      unfold slice_meta; iintro ⟨%k, %ba, %asz, %aal, %s, %a, %hp, _⟩; ipureintro; exact hp.2.1) $$ Hm
    have hce : count = Int.ofNat vals.length := by
      injection hcnt_eq with h1; injection h1 with h2
    have hlen : vals.length = count.toNat := by rw [hce]; exact (Int.toNat_natCast _).symm
    iapply harr_split.mpr
    iexists aid, off
    isplitr
    · iapply (place_meta_array_of_slice_meta T p elem count aid off elemSz elemAl helay hlay_arr)
      dsimp only [p_wide]; rw [hce]; iexact Hm
    · isplitr; · ipureintro; exact hlen
      rw [← hbig_eq]; iexact Helems

/-- Cast an array `live_place_pts` into a wide `live_typed_slice_pts`. -/
theorem live_place_pts_array_to_slice (env : GlobalEnv (BasicMem T)) (p : MrPlace) (dq : DFrac)
    (vals : List MrValue) (elem : Ty) (count : Int)
    (hwf : (Ty.Array elem count).Wf T env.prog) :
    live_place_pts T env p dq (.Tuple vals) (.Array elem count) ⊢@{IProp GF}
      live_typed_slice_pts T env { p with ptr := p.ptr.thin_pointer.widen (some (.ElementCount count)) } dq vals elem :=
  (live_typed_slice_pts_iff_array env p dq vals elem count hwf).1

/-- Split a `live_typed_slice_pts` at boundary `k ≤ vals.length` into prefix and suffix slices. -/
theorem live_typed_slice_pts_split_prefix (env : GlobalEnv (BasicMem T)) (p : MrPlace) (dq : DFrac)
    (vals : List MrValue) (elem : Ty) (elemSz : Size) (elemAl : Align) (k : Nat)
    (hwf : elem.Wf T env.prog) (helay : elem.layout? T = some (.Sized elemSz elemAl))
    (hk : k ≤ vals.length) :
    live_typed_slice_pts T env p dq vals elem ⊣⊢@{IProp GF}
      ∃ aid, ∃ off, slice_meta T p elem (Int.ofNat vals.length) aid off ∗
        live_typed_slice_pts T env (sliceOffset p Size.ZERO (Int.ofNat k)) dq (vals.take k) elem ∗
        live_typed_slice_pts T env (sliceOffset p ⟨k * elemSz.raw⟩ (Int.ofNat (vals.length - k))) dq (vals.drop k) elem := by
  let p_pre := sliceOffset p Size.ZERO (Int.ofNat k)
  let p_suf := sliceOffset p ⟨k * elemSz.raw⟩ (Int.ofNat (vals.length - k))
  have hsplit := live_typed_slice_pts_split (GF := GF) env p dq vals elem elemSz elemAl hwf helay
  have hsplit_pre := live_typed_slice_pts_split (GF := GF) env p_pre dq (vals.take k) elem elemSz elemAl hwf helay
  have hsplit_suf := live_typed_slice_pts_split (GF := GF) env p_suf dq (vals.drop k) elem elemSz elemAl hwf helay
  have htake_len : (vals.take k).length = k := List.length_take_of_le hk
  have hdrop_len : (vals.drop k).length = vals.length - k := List.length_drop
  have hpre_off : ∀ j : Nat, placeOffset p_pre ⟨j * elemSz.raw⟩ = placeOffset p ⟨j * elemSz.raw⟩ := by
    intro j; simp [p_pre, placeOffset, ThinPointer.widen, Size.bytes]
  have hpre_eq : (([∗list] i ↦ v ∈ vals.take k, live_place_pts T env (placeOffset p_pre ⟨i * elemSz.raw⟩) dq v elem) : IProp GF) =
      ([∗list] i ↦ v ∈ vals.take k, live_place_pts T env (placeOffset p ⟨i * elemSz.raw⟩) dq v elem) := by
    apply BigSepL.bigSepL_eq; intro j w _; rw [hpre_off j]
  have hsuf_eq : (([∗list] i ↦ v ∈ vals.drop k, live_place_pts T env (placeOffset p_suf ⟨i * elemSz.raw⟩) dq v elem) : IProp GF) =
      ([∗list] i ↦ v ∈ vals.drop k, live_place_pts T env (placeOffset p ⟨(k + i) * elemSz.raw⟩) dq v elem) := by
    apply BigSepL.bigSepL_eq; intro j w _
    simp only [p_suf, placeOffset_sliceOffset]
    have hadd : k * elemSz.raw + j * elemSz.raw = (k + j) * elemSz.raw := (Nat.add_mul k j elemSz.raw).symm
    rw [hadd]
  have hbig_app : ([∗list] i ↦ v ∈ vals, live_place_pts T env (placeOffset p ⟨i * elemSz.raw⟩) dq v elem) ⊣⊢@{IProp GF}
      ([∗list] i ↦ v ∈ vals.take k, live_place_pts T env (placeOffset p ⟨i * elemSz.raw⟩) dq v elem) ∗
      ([∗list] i ↦ v ∈ vals.drop k, live_place_pts T env (placeOffset p ⟨(k + i) * elemSz.raw⟩) dq v elem) := by
    conv => lhs; rw [← List.take_append_drop k vals]
    rw [(BigSepL.bigSepL_append (PROP := IProp GF)).to_eq, htake_len]
    have hcomm : (([∗list] j ↦ v ∈ vals.drop k, live_place_pts T env (placeOffset p ⟨(j + k) * elemSz.raw⟩) dq v elem) : IProp GF) =
        ([∗list] j ↦ v ∈ vals.drop k, live_place_pts T env (placeOffset p ⟨(k + j) * elemSz.raw⟩) dq v elem) := by
      apply BigSepL.bigSepL_eq; intro j w _; rw [Nat.add_comm]
    rw [hcomm]; exact .rfl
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
    rw [htake_len] at hm_pre_shift; rw [hdrop_len] at hm_suf_shift
    ihave #Hm_pre := hm_pre_shift $$ Hm
    ihave #Hm_suf := hm_suf_shift $$ Hm
    iexists aid, off; isplitr; · iexact Hm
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
    iexists aid, off; isplitr; · iexact Hm
    iapply hbig_app.mpr
    isplitl [Hpre_elems]
    · rw [← hpre_eq]; iexact Hpre_elems
    · rw [← hsuf_eq]; iexact Hsuf_elems

/-- Single-element index split of `live_typed_slice_pts` at index `k` with `vals[k]? = some v_k`,
    decomposing into prefix slice, element `k` `live_place_pts`, and suffix slice. -/
theorem live_typed_slice_pts_split_at (env : GlobalEnv (BasicMem T)) (p : MrPlace) (dq : DFrac)
    (vals : List MrValue) (elem : Ty) (elemSz : Size) (elemAl : Align) (k : Nat) (v_k : MrValue)
    (hwf : elem.Wf T env.prog) (helay : elem.layout? T = some (.Sized elemSz elemAl))
    (hk : vals[k]? = some v_k) :
    live_typed_slice_pts T env p dq vals elem ⊣⊢@{IProp GF}
      ∃ aid, ∃ off, slice_meta T p elem (Int.ofNat vals.length) aid off ∗
        live_typed_slice_pts T env (sliceOffset p Size.ZERO (Int.ofNat k)) dq (vals.take k) elem ∗
        live_place_pts T env (placeOffset p ⟨k * elemSz.raw⟩) dq v_k elem ∗
        live_typed_slice_pts T env (sliceOffset p ⟨(k + 1) * elemSz.raw⟩ (Int.ofNat (vals.length - (k + 1)))) dq (vals.drop (k + 1)) elem := by
  obtain ⟨hk_lt, hget⟩ := List.getElem?_eq_some_iff.mp hk
  have hk_le : k ≤ vals.length := Nat.le_of_lt hk_lt
  have h1 := live_typed_slice_pts_split_prefix (GF := GF) env p dq vals elem elemSz elemAl k hwf helay hk_le
  let p_suf := sliceOffset p ⟨k * elemSz.raw⟩ (Int.ofNat (vals.length - k))
  have hdrop_ne : vals.drop k = v_k :: vals.drop (k + 1) := by
    rw [List.drop_eq_getElem_cons hk_lt, hget]
  have hdrop1_len : (vals.drop (k + 1)).length = vals.length - (k + 1) := List.length_drop
  have hsplit_suf := live_typed_slice_pts_split (GF := GF) env p_suf dq (vals.drop k) elem elemSz elemAl hwf helay
  have hsuf2 := live_typed_slice_pts_split (GF := GF) env
    (sliceOffset p ⟨(k + 1) * elemSz.raw⟩ (Int.ofNat (vals.length - (k + 1)))) dq (vals.drop (k + 1)) elem elemSz elemAl hwf helay
  have hdrop_len : (vals.drop k).length = vals.length - k := List.length_drop
  have hp_elem : placeOffset p_suf ⟨0 * elemSz.raw⟩ = placeOffset p ⟨k * elemSz.raw⟩ := by
    simp [p_suf, placeOffset_sliceOffset]
  have hsuf_eq : (([∗list] i ↦ w ∈ vals.drop (k + 1),
        live_place_pts T env (placeOffset p_suf ⟨(i + 1) * elemSz.raw⟩) dq w elem) : IProp GF) =
      ([∗list] i ↦ w ∈ vals.drop (k + 1),
        live_place_pts T env (placeOffset (sliceOffset p ⟨(k + 1) * elemSz.raw⟩ (Int.ofNat (vals.length - (k + 1))))
          ⟨i * elemSz.raw⟩) dq w elem) := by
    apply BigSepL.bigSepL_eq; intro i w _
    simp only [p_suf, placeOffset_sliceOffset]
    have hadd : k * elemSz.raw + (i + 1) * elemSz.raw = (k + 1) * elemSz.raw + i * elemSz.raw := by
      simp only [Nat.add_mul, Nat.one_mul]; omega
    rw [hadd]
  have hdvd : elemSz.bytes % elemAl.bytes = 0 :=
    Ty.wf_layout_sized_aligned T env.prog elem elemSz elemAl hwf helay
  isplit
  · iintro Hs
    icases h1.mp $$ Hs with ⟨%aid, %off, #Hm, Hpre, Hsuf⟩
    icases hsplit_suf.mp $$ Hsuf with ⟨%aid_s, %off_s, _, Helems_s⟩
    icases (show ([∗list] i ↦ v ∈ vals.drop k,
          live_place_pts T env (placeOffset p_suf ⟨i * elemSz.raw⟩) dq v elem) ⊢@{IProp GF}
        ([∗list] i ↦ v ∈ (v_k :: vals.drop (k + 1)),
          live_place_pts T env (placeOffset p_suf ⟨i * elemSz.raw⟩) dq v elem) from by
      rw [hdrop_ne]) $$ Helems_s with Helems_s'
    icases BigSepL.bigSepL_cons.mp $$ Helems_s' with ⟨Hk, Htail⟩
    ihave %hal_p := (show slice_meta T p elem (Int.ofNat vals.length) aid off ⊢@{IProp GF}
        ⌜elemAl.isAligned p.ptr.thin_pointer.addr = true⌝ from by
      unfold slice_meta; iintro ⟨%k0, %ba, %asz, %aal, %sz', %al', %hp, _⟩
      have he := hp.2.2.2.2.2.1; rw [helay] at he; cases he; ipureintro; exact hp.2.2.2.2.2.2.2) $$ Hm
    have hal_suf2 : elemAl.isAligned (p.ptr.thin_pointer.addr + (⟨(k + 1) * elemSz.raw⟩ : Offset).bytes) = true :=
      array_elem_aligned_step hal_p hdvd (k + 1)
    have hm_suf2 := slice_meta_shift (GF := GF) T p elem (Int.ofNat vals.length) (Int.ofNat (vals.drop (k + 1)).length)
      aid off ⟨(k + 1) * elemSz.raw⟩ elemSz elemAl (Int.natCast_nonneg _) helay hal_suf2
    rw [hdrop1_len] at hm_suf2
    ihave #Hm_suf2 := hm_suf2 $$ Hm
    iexists aid, off; isplitr; · iexact Hm
    isplitl [Hpre]; · iexact Hpre
    isplitl [Hk]; · rw [← hp_elem]; iexact Hk
    iapply hsuf2.mpr
    iexists aid, ⟨off.bytesNat + (⟨(k + 1) * elemSz.raw⟩ : Offset).bytesNat⟩
    isplitr; · rw [hdrop1_len]; iexact Hm_suf2
    rw [← hsuf_eq]; iexact Htail
  · iintro ⟨%aid, %off, #Hm, Hpre, Hk, Htail⟩
    icases hsuf2.mp $$ Htail with ⟨%aid2, %off2, _, Htail_elems⟩
    iapply h1.mpr
    iexists aid, off; isplitr; · iexact Hm
    isplitl [Hpre]; · iexact Hpre
    ihave %hal_p := (show slice_meta T p elem (Int.ofNat vals.length) aid off ⊢@{IProp GF}
        ⌜elemAl.isAligned p.ptr.thin_pointer.addr = true⌝ from by
      unfold slice_meta; iintro ⟨%k0, %ba, %asz, %aal, %sz', %al', %hp, _⟩
      have he := hp.2.2.2.2.2.1; rw [helay] at he; cases he; ipureintro; exact hp.2.2.2.2.2.2.2) $$ Hm
    have hal_suf : elemAl.isAligned (p.ptr.thin_pointer.addr + (⟨k * elemSz.raw⟩ : Offset).bytes) = true :=
      array_elem_aligned_step hal_p hdvd k
    have hm_suf := slice_meta_shift (GF := GF) T p elem (Int.ofNat vals.length) (Int.ofNat (vals.drop k).length)
      aid off ⟨k * elemSz.raw⟩ elemSz elemAl (Int.natCast_nonneg _) helay hal_suf
    rw [hdrop_len] at hm_suf
    ihave #Hm_suf := hm_suf $$ Hm
    iapply hsplit_suf.mpr
    iexists aid, ⟨off.bytesNat + (⟨k * elemSz.raw⟩ : Offset).bytesNat⟩
    isplitr; · rw [hdrop_len]; iexact Hm_suf
    iapply (show ([∗list] i ↦ v ∈ (v_k :: vals.drop (k + 1)),
          live_place_pts T env (placeOffset p_suf ⟨i * elemSz.raw⟩) dq v elem) ⊢@{IProp GF}
        ([∗list] i ↦ v ∈ vals.drop k,
          live_place_pts T env (placeOffset p_suf ⟨i * elemSz.raw⟩) dq v elem) from by
      rw [hdrop_ne])
    iapply BigSepL.bigSepL_cons.mpr
    rw [hp_elem, hsuf_eq]
    iframe Hk Htail_elems

/-- Single-element read accessor for a slice `live_typed_slice_pts`. -/
theorem live_typed_slice_pts_index_acc_read (env : GlobalEnv (BasicMem T)) (p : MrPlace) (dq : DFrac)
    (vals : List MrValue) (elem : Ty) (elemSz : Size) (elemAl : Align) (k : Nat) (v_k : MrValue)
    (hwf : elem.Wf T env.prog) (helay : elem.layout? T = some (.Sized elemSz elemAl))
    (hk : vals[k]? = some v_k) :
    live_typed_slice_pts T env p dq vals elem ⊢@{IProp GF}
      live_place_pts T env (placeOffset p ⟨k * elemSz.raw⟩) dq v_k elem ∗
      (live_place_pts T env (placeOffset p ⟨k * elemSz.raw⟩) dq v_k elem -∗
        live_typed_slice_pts T env p dq vals elem) := by
  obtain ⟨hk_lt, hget⟩ := List.getElem?_eq_some_iff.mp hk
  iintro Hs
  icases (live_typed_slice_pts_split env p dq vals elem elemSz elemAl hwf helay).mp $$ Hs with
    ⟨%aid, %off, #Hm, Helems⟩
  icases (BigSepL.bigSepL_lookup_acc (PROP := IProp GF) hk).mp $$ Helems with ⟨Hk, Hclose⟩
  isplitl [Hk]; · iexact Hk
  iintro Hk'
  ihave Helems' := Hclose $$ %v_k Hk'
  have hset_eq : vals.set k v_k = vals := by rw [← hget]; exact List.set_getElem_self hk_lt
  iapply (live_typed_slice_pts_split env p dq vals elem elemSz elemAl hwf helay).mpr
  iexists aid, off; isplitr; · iexact Hm
  iapply (show ([∗list] i ↦ v ∈ vals.set k v_k,
        live_place_pts T env (placeOffset p ⟨i * elemSz.raw⟩) dq v elem) ⊢@{IProp GF}
      ([∗list] i ↦ v ∈ vals,
        live_place_pts T env (placeOffset p ⟨i * elemSz.raw⟩) dq v elem) from by rw [hset_eq])
  iexact Helems'

/-- Single-element write accessor for a slice `live_typed_slice_pts` (`dq = .own 1`). -/
theorem live_typed_slice_pts_index_acc_write (env : GlobalEnv (BasicMem T)) (p : MrPlace)
    (vals : List MrValue) (elem : Ty) (elemSz : Size) (elemAl : Align) (k : Nat) (v_k : MrValue)
    (hwf : elem.Wf T env.prog) (helay : elem.layout? T = some (.Sized elemSz elemAl))
    (hk : vals[k]? = some v_k) :
    live_typed_slice_pts T env p (.own 1) vals elem ⊢@{IProp GF}
      live_place_pts T env (placeOffset p ⟨k * elemSz.raw⟩) (.own 1) v_k elem ∗
      (∀ v_k' : MrValue,
        live_place_pts T env (placeOffset p ⟨k * elemSz.raw⟩) (.own 1) v_k' elem -∗
        live_typed_slice_pts T env p (.own 1) (vals.set k v_k') elem) := by
  iintro Hs
  icases (live_typed_slice_pts_split env p (.own 1) vals elem elemSz elemAl hwf helay).mp $$ Hs with
    ⟨%aid, %off, #Hm, Helems⟩
  icases (BigSepL.bigSepL_lookup_acc (PROP := IProp GF) hk).mp $$ Helems with ⟨Hk, Hclose⟩
  isplitl [Hk]; · iexact Hk
  iintro %v_k' Hk'
  ihave Helems' := Hclose $$ %v_k' Hk'
  iapply (live_typed_slice_pts_split env p (.own 1) (vals.set k v_k') elem elemSz elemAl hwf helay).mpr
  iexists aid, off; isplitr
  · rw [List.length_set]; iexact Hm
  · iexact Helems'

/-- Single-element read accessor for an array `live_place_pts`. -/
theorem live_place_pts_array_elem_acc_read (env : GlobalEnv (BasicMem T)) (p : MrPlace) (dq : DFrac)
    (vals : List MrValue) (elem : Ty) (count : Int) (elemSz : Size) (elemAl : Align)
    (k : Nat) (v_k : MrValue)
    (hwf : (Ty.Array elem count).Wf T env.prog) (helay : elem.layout? T = some (.Sized elemSz elemAl))
    (hk : vals[k]? = some v_k) :
    live_place_pts T env p dq (.Tuple vals) (.Array elem count) ⊢@{IProp GF}
      live_place_pts T env (placeOffset p ⟨k * elemSz.raw⟩) dq v_k elem ∗
      (live_place_pts T env (placeOffset p ⟨k * elemSz.raw⟩) dq v_k elem -∗
        live_place_pts T env p dq (.Tuple vals) (.Array elem count)) := by
  obtain ⟨hk_lt, hget⟩ := List.getElem?_eq_some_iff.mp hk
  iintro Hpts
  icases (live_place_pts_array_split env p dq vals elem count elemSz elemAl hwf helay).mp $$ Hpts with
    ⟨%id, %off, #Hm, %hlen, Helems⟩
  icases (BigSepL.bigSepL_lookup_acc (PROP := IProp GF) hk).mp $$ Helems with ⟨Hk, Hclose⟩
  isplitl [Hk]; · iexact Hk
  iintro Hk'
  ihave Helems' := Hclose $$ %v_k Hk'
  have hset_eq : vals.set k v_k = vals := by rw [← hget]; exact List.set_getElem_self hk_lt
  iapply (live_place_pts_array_split env p dq vals elem count elemSz elemAl hwf helay).mpr
  iexists id, off; isplitr; · iexact Hm
  isplitr; · ipureintro; exact hlen
  iapply (show ([∗list] i ↦ v ∈ vals.set k v_k,
        live_place_pts T env (placeOffset p ⟨i * elemSz.raw⟩) dq v elem) ⊢@{IProp GF}
      ([∗list] i ↦ v ∈ vals,
        live_place_pts T env (placeOffset p ⟨i * elemSz.raw⟩) dq v elem) from by rw [hset_eq])
  iexact Helems'

/-- Single-element write accessor for an array `live_place_pts` (`dq = .own 1`). -/
theorem live_place_pts_array_elem_acc_write (env : GlobalEnv (BasicMem T)) (p : MrPlace)
    (vals : List MrValue) (elem : Ty) (count : Int) (elemSz : Size) (elemAl : Align)
    (k : Nat) (v_k : MrValue)
    (hwf : (Ty.Array elem count).Wf T env.prog) (helay : elem.layout? T = some (.Sized elemSz elemAl))
    (hk : vals[k]? = some v_k) :
    live_place_pts T env p (.own 1) (.Tuple vals) (.Array elem count) ⊢@{IProp GF}
      live_place_pts T env (placeOffset p ⟨k * elemSz.raw⟩) (.own 1) v_k elem ∗
      (∀ v_k' : MrValue,
        live_place_pts T env (placeOffset p ⟨k * elemSz.raw⟩) (.own 1) v_k' elem -∗
        live_place_pts T env p (.own 1) (.Tuple (vals.set k v_k')) (.Array elem count)) := by
  iintro Hpts
  icases (live_place_pts_array_split env p (.own 1) vals elem count elemSz elemAl hwf helay).mp $$ Hpts with
    ⟨%id, %off, #Hm, %hlen, Helems⟩
  icases (BigSepL.bigSepL_lookup_acc (PROP := IProp GF) hk).mp $$ Helems with ⟨Hk, Hclose⟩
  isplitl [Hk]; · iexact Hk
  iintro %v_k' Hk'
  ihave Helems' := Hclose $$ %v_k' Hk'
  iapply (live_place_pts_array_split env p (.own 1) (vals.set k v_k') elem count elemSz elemAl hwf helay).mpr
  iexists id, off; isplitr; · iexact Hm
  isplitr; · ipureintro; rw [List.length_set]; exact hlen
  iexact Helems'

/-- Single-element uninitialized accessor for an array `live_place_pts_uninit`. -/
theorem live_place_pts_uninit_array_elem_acc (env : GlobalEnv (BasicMem T)) (p : MrPlace) (dq : DFrac)
    (elem : Ty) (count : Int) (elemSz : Size) (elemAl : Align) (k : Nat)
    (hwf : (Ty.Array elem count).Wf T env.prog) (helay : elem.layout? T = some (.Sized elemSz elemAl))
    (hk : k < count.toNat) :
    live_place_pts_uninit T env p dq (.Array elem count) ⊢@{IProp GF}
      live_place_pts_uninit T env (placeOffset p ⟨k * elemSz.raw⟩) dq elem ∗
      (live_place_pts_uninit T env (placeOffset p ⟨k * elemSz.raw⟩) dq elem -∗
        live_place_pts_uninit T env p dq (.Array elem count)) := by
  have hmem : (List.range count.toNat)[k]? = some k := by
    rw [List.getElem?_range hk]
  iintro Hun
  icases (live_place_pts_uninit_array_split env p dq elem count elemSz elemAl hwf helay).mp $$ Hun with
    ⟨%id, %off, #Hm, Helems⟩
  icases (BigSepL.bigSepL_lookup_acc (PROP := IProp GF) hmem).mp $$ Helems with ⟨Hk, Hclose⟩
  isplitl [Hk]; · iexact Hk
  iintro Hk'
  ihave Helems' := Hclose $$ %k Hk'
  have hset_eq : (List.range count.toNat).set k k = List.range count.toNat := by
    have hlt : k < (List.range count.toNat).length := by simp [hk]
    have hget : (List.range count.toNat)[k]'(by simp [hk]) = k := List.getElem_range (by simpa using hk)
    simpa [hget] using List.set_getElem_self hlt
  iapply (live_place_pts_uninit_array_split env p dq elem count elemSz elemAl hwf helay).mpr
  iexists id, off; isplitr; · iexact Hm
  iapply (show ([∗list] i ∈ (List.range count.toNat).set k k,
        live_place_pts_uninit T env (placeOffset p ⟨i * elemSz.raw⟩) dq elem) ⊢@{IProp GF}
      ([∗list] i ∈ List.range count.toNat,
        live_place_pts_uninit T env (placeOffset p ⟨i * elemSz.raw⟩) dq elem) from by rw [hset_eq])
  iexact Helems'

/-- Empty slice `live_typed_slice_pts` equivalence. -/
theorem live_typed_slice_pts_nil (env : GlobalEnv (BasicMem T)) (p : MrPlace) (dq : DFrac)
    (elem : Ty) (elemSz : Size) (elemAl : Align)
    (hwf : elem.Wf T env.prog) (helay : elem.layout? T = some (.Sized elemSz elemAl)) :
    live_typed_slice_pts T env p dq [] elem ⊣⊢@{IProp GF}
      ∃ aid, ∃ off, slice_meta T p elem 0 aid off := by
  have hs := live_typed_slice_pts_split (GF := GF) env p dq [] elem elemSz elemAl hwf helay
  isplit
  · iintro H
    icases hs.mp $$ H with ⟨%aid, %off, #Hm, _⟩
    iexists aid, off; iexact Hm
  · iintro ⟨%aid, %off, #Hm⟩
    iapply hs.mpr
    iexists aid, off; isplitr; · iexact Hm
    iapply (BigSepL.bigSepL_nil (PROP := IProp GF)).mpr; itrivial

/-- Cons decomposition of `live_typed_slice_pts` into head element + tail slice. -/
theorem live_typed_slice_pts_cons (env : GlobalEnv (BasicMem T)) (p : MrPlace) (dq : DFrac)
    (v : MrValue) (vs : List MrValue) (elem : Ty) (elemSz : Size) (elemAl : Align)
    (hwf : elem.Wf T env.prog) (helay : elem.layout? T = some (.Sized elemSz elemAl)) :
    live_typed_slice_pts T env p dq (v :: vs) elem ⊣⊢@{IProp GF}
      ∃ aid, ∃ off, slice_meta T p elem (Int.ofNat (v :: vs).length) aid off ∗
        live_place_pts T env (placeOffset p Size.ZERO) dq v elem ∗
        live_typed_slice_pts T env (sliceOffset p ⟨elemSz.raw⟩ (Int.ofNat vs.length)) dq vs elem := by
  have hs := live_typed_slice_pts_split_at (GF := GF) env p dq (v :: vs) elem elemSz elemAl 0 v hwf helay rfl
  have hnil := live_typed_slice_pts_split (GF := GF) env (sliceOffset p Size.ZERO (Int.ofNat 0)) dq [] elem elemSz elemAl hwf helay
  have hdvd : elemSz.bytes % elemAl.bytes = 0 :=
    Ty.wf_layout_sized_aligned T env.prog elem elemSz elemAl hwf helay
  have hoff0 : (⟨0 * elemSz.raw⟩ : Offset) = Size.ZERO := by cases elemSz; simp [Size.ZERO]
  have hoff1 : (⟨(0 + 1) * elemSz.raw⟩ : Offset) = ⟨elemSz.raw⟩ := by simp
  have hlen1 : (v :: vs).length - (0 + 1) = vs.length := by simp
  isplit
  · iintro H
    icases hs.mp $$ H with ⟨%aid, %off, #Hm, _, Hhead, Htail⟩
    iexists aid, off; isplitr; · iexact Hm
    isplitl [Hhead]; · rw [← hoff0]; iexact Hhead
    · simp only [Nat.zero_add, List.drop_succ_cons, List.drop_zero]
      rw [← hoff1, ← hlen1]; iexact Htail
  · iintro ⟨%aid, %off, #Hm, Hhead, Htail⟩
    ihave %hal_p := (show slice_meta T p elem (Int.ofNat (v :: vs).length) aid off ⊢@{IProp GF}
        ⌜elemAl.isAligned p.ptr.thin_pointer.addr = true⌝ from by
      unfold slice_meta; iintro ⟨%k0, %ba, %asz, %aal, %sz', %al', %hp, _⟩
      have he := hp.2.2.2.2.2.1; rw [helay] at he; cases he; ipureintro; exact hp.2.2.2.2.2.2.2) $$ Hm
    have hal0 : elemAl.isAligned (p.ptr.thin_pointer.addr + Size.ZERO.bytes) = true := by
      simpa [Size.ZERO, Size.bytes] using hal_p
    have hm0 := slice_meta_shift (GF := GF) T p elem (Int.ofNat (v :: vs).length) 0 aid off Size.ZERO elemSz elemAl
      (Int.le_refl 0) helay hal0
    ihave #Hm0 := hm0 $$ Hm
    iapply hs.mpr
    iexists aid, off; isplitr; · iexact Hm
    isplitl []
    · simp only [List.take_zero]
      iapply hnil.mpr
      iexists aid, ⟨off.bytesNat + Size.ZERO.bytesNat⟩
      isplitr; · iexact Hm0
      iapply (BigSepL.bigSepL_nil (PROP := IProp GF)).mpr; itrivial
    · simp only [List.drop_succ_cons, List.drop_zero]
      rw [hoff0, hoff1, hlen1]; iframe Hhead Htail

/-- Singleton slice `live_typed_slice_pts` equivalence. -/
theorem live_typed_slice_pts_singleton (env : GlobalEnv (BasicMem T)) (p : MrPlace) (dq : DFrac)
    (v : MrValue) (elem : Ty) (elemSz : Size) (elemAl : Align)
    (hwf : elem.Wf T env.prog) (helay : elem.layout? T = some (.Sized elemSz elemAl)) :
    live_typed_slice_pts T env p dq [v] elem ⊣⊢@{IProp GF}
      ∃ aid, ∃ off, slice_meta T p elem 1 aid off ∗
        live_place_pts T env (placeOffset p Size.ZERO) dq v elem := by
  have hc := live_typed_slice_pts_cons (GF := GF) env p dq v [] elem elemSz elemAl hwf helay
  have hnil := live_typed_slice_pts_nil (GF := GF) env (sliceOffset p ⟨elemSz.raw⟩ 0) dq elem elemSz elemAl hwf helay
  have hdvd : elemSz.bytes % elemAl.bytes = 0 :=
    Ty.wf_layout_sized_aligned T env.prog elem elemSz elemAl hwf helay
  isplit
  · iintro H
    icases hc.mp $$ H with ⟨%aid, %off, #Hm, Hv, _⟩
    iexists aid, off; isplitr; · iexact Hm
    iexact Hv
  · iintro ⟨%aid, %off, #Hm, Hv⟩
    ihave %hal_p := (show slice_meta T p elem 1 aid off ⊢@{IProp GF}
        ⌜elemAl.isAligned p.ptr.thin_pointer.addr = true⌝ from by
      unfold slice_meta; iintro ⟨%k0, %ba, %asz, %aal, %sz', %al', %hp, _⟩
      have he := hp.2.2.2.2.2.1; rw [helay] at he; cases he; ipureintro; exact hp.2.2.2.2.2.2.2) $$ Hm
    have hal1 : elemAl.isAligned (p.ptr.thin_pointer.addr + (⟨elemSz.raw⟩ : Offset).bytes) = true := by
      simpa using array_elem_aligned_step hal_p hdvd 1
    have hm1 := slice_meta_shift (GF := GF) T p elem 1 0 aid off ⟨elemSz.raw⟩ elemSz elemAl
      (Int.le_refl 0) helay hal1
    ihave #Hm1 := hm1 $$ Hm
    iapply hc.mpr
    iexists aid, off; isplitr; · iexact Hm
    isplitl [Hv]; · iexact Hv
    iapply hnil.mpr
    iexists aid, ⟨off.bytesNat + (⟨elemSz.raw⟩ : Offset).bytesNat⟩
    iexact Hm1

end LiveArraySliceAlgebra

/-! ## Section 4: `live_place_pts` Enum & Union Algebra -/

section LiveUnionEnumAlgebra

variable {T : Type} [Target T] {GF : BundledGFunctors} [G : BasicMemGS T GF]

private theorem encodeIntBytes_ret_length (it : IntType) (v : Int) (tb : List ByteVal)
    (henc : encodeIntBytes T it (Prov := BasicProvenance Unit) v = ITree.ret tb) :
    tb.length = it.size.bytesNat := by
  have h := encodeIntBytes_length T it v tb ((runPanic_eq_ok_iff _ _).mpr henc)
  simpa [Size.bytesNat] using h

/-! ### Part 4A: Union Algebra -/

private theorem bigSepL2_live_chunk_slices_iff
    (id : AllocId) (off : Offset) (dq : DFrac)
    (kind : AllocationKind) (ba : Address) (asz : Size) (aal : Align)
    (hasz : asz.bytesNat > 0) :
    ∀ (cs : List (Offset × Size)) (ds : List (List ByteVal)),
      (∀ q ∈ cs.zip ds, q.2.length = q.1.2.bytesNat) →
      alloc_info (T := T) id kind ba asz aal ∗
        ([∗list] c; d ∈ cs; ds, live_slice_pts (T := T) id ⟨off.bytesNat + c.1.bytesNat⟩ dq d) ⊣⊢@{IProp GF}
      alloc_info (T := T) id kind ba asz aal ∗
        ([∗list] c; d ∈ cs; ds, alloc_slice_pts (T := T) id ⟨off.bytesNat + c.1.bytesNat⟩ dq d) ∗
        ([∗list] c ∈ cs.take ds.length, alloc_alive_nat T id kind asz dq (qp_nat_inv asz.bytesNat hasz) c.2.bytesNat)
  | [], [], _ => by
    isplit <;> iintro ⟨#Hi, _⟩
    · isplitr; · iexact Hi
      isplitr
      · iapply (BigSepL2.bigSepL2_nil (PROP := IProp GF)).mpr; itrivial
      · simp only [List.length_nil, List.take_nil]
        iapply (BigSepL.bigSepL_nil (PROP := IProp GF)).mpr; itrivial
    · isplitr; · iexact Hi
      iapply (BigSepL2.bigSepL2_nil (PROP := IProp GF)).mpr; itrivial
  | [], _ :: _, _ => by
    isplit <;> iintro ⟨#Hi, H⟩
    · icases BigSepL2.bigSepL2_nil_inv_left $$ H with %h; cases h
    · icases H with ⟨H, _⟩; icases BigSepL2.bigSepL2_nil_inv_left $$ H with %h; cases h
  | _ :: _, [], _ => by
    isplit <;> iintro ⟨#Hi, H⟩
    · icases BigSepL2.bigSepL2_nil_inv_right $$ H with %h; cases h
    · icases H with ⟨H, _⟩; icases BigSepL2.bigSepL2_nil_inv_right $$ H with %h; cases h
  | c :: cs, d :: ds, hdlen => by
    have hdl : d.length = c.2.bytesNat := hdlen (c, d) (by simp)
    have hiff := live_slice_pts_iff_raw_and_alive_nat (GF := GF) id ⟨off.bytesNat + c.1.bytesNat⟩ dq
      kind ba asz aal hasz d
    have ih := bigSepL2_live_chunk_slices_iff id off dq kind ba asz aal hasz cs ds
      (fun q hq => hdlen q (List.mem_cons_of_mem _ hq))
    isplit
    · iintro ⟨#Hi, Hlist⟩
      icases BigSepL2.bigSepL2_cons.mp $$ Hlist with ⟨Hc, Hrest⟩
      icases hiff.mp $$ [Hc] with ⟨_, Hc_raw, Hal_c⟩
      · isplitr; · iexact Hi
        iexact Hc
      icases ih.mp $$ [Hrest] with ⟨_, Hrest_raw, Hal_rest⟩
      · isplitr; · iexact Hi
        iexact Hrest
      isplitr; · iexact Hi
      isplitl [Hc_raw Hrest_raw]
      · iapply BigSepL2.bigSepL2_cons.mpr; iframe Hc_raw Hrest_raw
      · simp only [List.length_cons, List.take_succ_cons]
        iapply BigSepL.bigSepL_cons.mpr
        isplitl [Hal_c]; · rw [hdl]; iexact Hal_c
        · iexact Hal_rest
    · iintro ⟨#Hi, Hlist, Hal⟩
      icases BigSepL2.bigSepL2_cons.mp $$ Hlist with ⟨Hc_raw, Hrest_raw⟩
      have htake1 : (c :: cs).take (d :: ds).length = c :: cs.take ds.length := by simp
      icases (show ([∗list] x ∈ (c :: cs).take (d :: ds).length,
            alloc_alive_nat T id kind asz dq (qp_nat_inv asz.bytesNat hasz) x.2.bytesNat) ⊢@{IProp GF}
          alloc_alive_nat T id kind asz dq (qp_nat_inv asz.bytesNat hasz) c.2.bytesNat ∗
          ([∗list] x ∈ cs.take ds.length,
            alloc_alive_nat T id kind asz dq (qp_nat_inv asz.bytesNat hasz) x.2.bytesNat) from by
        rw [htake1, (BigSepL.bigSepL_cons (PROP := IProp GF)).to_eq]) $$ Hal with ⟨Hal_c, Hal_rest⟩
      icases hiff.mpr $$ [Hc_raw Hal_c] with ⟨_, Hc⟩
      · isplitr; · iexact Hi
        isplitl [Hc_raw]; · iexact Hc_raw
        · rw [hdl]; iexact Hal_c
      icases ih.mpr $$ [Hrest_raw Hal_rest] with ⟨_, Hrest⟩
      · isplitr; · iexact Hi
        iframe Hrest_raw Hal_rest
      isplitr; · iexact Hi
      iapply BigSepL2.bigSepL2_cons.mpr; iframe Hc Hrest

omit [Target T] in
private theorem bigSepL2_live_zero_chunk_slices_iff
    (id : AllocId) (off : Offset) (dq : DFrac) :
    ∀ (cs : List (Offset × Size)) (ds : List (List ByteVal)),
      (∀ c ∈ cs, c.2.bytesNat = 0) →
      (∀ q ∈ cs.zip ds, q.2.length = q.1.2.bytesNat) →
      ([∗list] c; d ∈ cs; ds, live_slice_pts (T := T) id ⟨off.bytesNat + c.1.bytesNat⟩ dq d) ⊣⊢@{IProp GF}
      ([∗list] c; d ∈ cs; ds, alloc_slice_pts (T := T) id ⟨off.bytesNat + c.1.bytesNat⟩ dq d)
  | [], [], _, _ => (BigSepL2.bigSepL2_nil (PROP := IProp GF)).trans (BigSepL2.bigSepL2_nil (PROP := IProp GF)).symm
  | [], _ :: _, _, _ => by isplit <;> iintro H <;> icases BigSepL2.bigSepL2_nil_inv_left $$ H with %h <;> cases h
  | _ :: _, [], _, _ => by isplit <;> iintro H <;> icases BigSepL2.bigSepL2_nil_inv_right $$ H with %h <;> cases h
  | c :: cs, d :: ds, hcs, hds => by
    have hnil : d = [] := List.length_eq_zero_iff.mp ((hds (c, d) (by simp)).trans (hcs c (by simp)))
    subst hnil
    have ih := bigSepL2_live_zero_chunk_slices_iff id off dq cs ds
      (fun x hx => hcs x (List.mem_cons_of_mem _ hx)) (fun q hq => hds q (List.mem_cons_of_mem _ hq))
    isplit <;> iintro H <;> icases BigSepL2.bigSepL2_cons.mp $$ H with ⟨H0, Hrest⟩ <;>
      iapply BigSepL2.bigSepL2_cons.mpr
    · isplitl [H0]
      · ihave _ := (live_slice_pts_nil id ⟨off.bytesNat + c.1.bytesNat⟩ dq).mp $$ H0
        unfold alloc_slice_pts; itrivial
      · iapply ih.mp; iexact Hrest
    · isplitl [H0]
      · iapply (live_slice_pts_nil id ⟨off.bytesNat + c.1.bytesNat⟩ dq).mpr; itrivial
      · iapply ih.mpr; iexact Hrest

omit [Target T] in
private theorem live_chunk_slices_extract_hasz
    (id : AllocId) (off : Offset) (dq : DFrac)
    (kind : AllocationKind) (ba : Address) (asz : Size) (aal : Align) :
    ∀ (cs : List (Offset × Size)) (ds : List (List ByteVal)),
      cs.length = ds.length →
      (∀ q ∈ cs.zip ds, q.2.length = q.1.2.bytesNat) →
      0 < (cs.map (fun c => c.2.bytesNat)).sum →
      alloc_info (T := T) id kind ba asz aal ∗
        ([∗list] c; d ∈ cs; ds, live_slice_pts (T := T) id ⟨off.bytesNat + c.1.bytesNat⟩ dq d) ⊢@{IProp GF}
      ⌜asz.bytesNat > 0⌝ ∗
        ([∗list] c; d ∈ cs; ds, live_slice_pts (T := T) id ⟨off.bytesNat + c.1.bytesNat⟩ dq d)
  | [], [], _, _, hsum => by simp at hsum
  | [], _ :: _, hlen, _, _ => by simp at hlen
  | _ :: _, [], hlen, _, _ => by simp at hlen
  | c :: cs, d :: ds, hlen, hdlen, hsum => by
    have hdl : d.length = c.2.bytesNat := hdlen (c, d) (by simp)
    by_cases hc0 : c.2.bytesNat > 0
    · have hdpos : d.length > 0 := hdl ▸ hc0
      iintro ⟨#Hi, Hlist⟩
      icases BigSepL2.bigSepL2_cons.mp $$ Hlist with ⟨Hc, Hrest⟩
      icases (live_slice_pts_to_raw_and_alive id ⟨off.bytesNat + c.1.bytesNat⟩ dq d hdpos).mp $$ Hc with
        ⟨%k', %ba', %asz', %aal', %hasz', #Hi', Hraw, Hal⟩
      ihave %heq := alloc_info_agree (T := T) id kind k' ba ba' asz asz' aal aal' $$ Hi Hi'
      obtain ⟨rfl, rfl, rfl, rfl⟩ := heq
      isplitr; · ipureintro; exact hasz'
      iapply BigSepL2.bigSepL2_cons.mpr
      isplitr [Hrest]
      · iapply (live_slice_pts_to_raw_and_alive id ⟨off.bytesNat + c.1.bytesNat⟩ dq d hdpos).mpr
        iexists kind, ba, asz, aal
        isplitr; · ipureintro; exact hasz'
        iframe Hi Hraw Hal
      · iexact Hrest
    · have hc0' : c.2.bytesNat = 0 := by omega
      have hsum' : 0 < (cs.map (fun x => x.2.bytesNat)).sum := by
        simp only [List.map_cons, List.sum_cons, hc0'] at hsum; omega
      have ih := live_chunk_slices_extract_hasz id off dq kind ba asz aal cs ds
        (Nat.succ.inj hlen) (fun q hq => hdlen q (List.mem_cons_of_mem _ hq)) hsum'
      iintro ⟨#Hi, Hlist⟩
      icases BigSepL2.bigSepL2_cons.mp $$ Hlist with ⟨Hc, Hrest⟩
      icases ih $$ [Hrest] with ⟨%hasz', Hrest'⟩
      · isplitr; · iexact Hi
        iexact Hrest
      isplitr; · ipureintro; exact hasz'
      iapply BigSepL2.bigSepL2_cons.mpr; iframe Hc Hrest'

/-- Full-split chunk decomposition of `live_place_pts` for `.Union fields chunks size align`
    into `place_meta`, per-chunk `live_slice_pts`, and per-gap `live_slice_pts`. -/
theorem live_place_pts_union_split_chunks (env : GlobalEnv (BasicMem T)) (p : MrPlace) (dq : DFrac)
    (chunkData : List (List ByteVal))
    (fields : List (Offset × Ty)) (chunks : List (Offset × Size)) (size : Size) (align : Align)
    (hwf : (Ty.Union fields chunks size align).Wf T env.prog) :
    live_place_pts T env p dq (.Union chunkData) (.Union fields chunks size align) ⊣⊢@{IProp GF}
      ∃ id, ∃ off, place_meta T p (.Union fields chunks size align) id off ∗
        ⌜chunkData.length = chunks.length ∧
          ∀ q ∈ chunks.zip chunkData, q.2.length = q.1.2.bytesNat⌝ ∗
        ([∗list] c; d ∈ chunks; chunkData,
          live_slice_pts (T := T) id ⟨off.bytesNat + c.1.bytesNat⟩ dq d) ∗
        ([∗list] g ∈ unionChunkGaps size chunks,
          ∃ pad_bs : List ByteVal, ⌜pad_bs.length = g.2.bytesNat⌝ ∗
            live_slice_pts (T := T) id ⟨off.bytesNat + g.1.bytesNat⟩ dq pad_bs) := by
  let unionTy := Ty.Union fields chunks size align
  have hlay_u : unionTy.layout? T = some (.Sized size align) := rfl
  obtain ⟨hbounds, hpw⟩ := Ty.wf_union T env.prog fields chunks size align hwf
  have hpw_sym : chunks.Pairwise (fun a b => a.1.raw + a.2.raw ≤ b.1.raw ∨ b.1.raw + b.2.raw ≤ a.1.raw) :=
    hpw.imp fun h => Or.inl h
  have hbase := place_pts_union_split_chunks (GF := GF) T env p dq chunkData fields chunks size align hwf
  by_cases hz : size.bytesNat = 0
  · have hc0 : ∀ c ∈ chunks, c.2.bytesNat = 0 := by
      intro c hc; have hb := hbounds c hc; simp only [Size.bytesNat] at hz ⊢; omega
    have hg0 : ∀ g ∈ unionChunkGaps size chunks, g.2.bytesNat = 0 := by
      intro g hg
      have hgb := complementGaps_mem_bounded size chunks hbounds hpw_sym g hg
      simp only [Size.bytesNat] at hz ⊢; omega
    have hpts_z := live_place_pts_zst (GF := GF) env p dq (.Union chunkData) unionTy size align hlay_u hz
    isplit
    · iintro Hlive
      ihave Hpts := hpts_z.mp $$ Hlive
      icases hbase.mp $$ Hpts with ⟨%id, %off, #Hm, %hcd, Hchunks, Hgaps⟩
      iexists id, off; isplitr; · iexact Hm
      isplitr; · ipureintro; exact hcd
      isplitl [Hchunks]
      · iapply (bigSepL2_live_zero_chunk_slices_iff id off dq chunks chunkData hc0 hcd.2).mpr
        iexact Hchunks
      · iapply (bigSepL_live_zero_gap_slices_iff id off dq (unionChunkGaps size chunks) hg0).mpr
        iexact Hgaps
    · iintro ⟨%id, %off, #Hm, %hcd, Hchunks, Hgaps⟩
      iapply hpts_z.mpr; iapply hbase.mpr
      iexists id, off; isplitr; · iexact Hm
      isplitr; · ipureintro; exact hcd
      isplitl [Hchunks]
      · iapply (bigSepL2_live_zero_chunk_slices_iff id off dq chunks chunkData hc0 hcd.2).mp
        iexact Hchunks
      · iapply (bigSepL_live_zero_gap_slices_iff id off dq (unionChunkGaps size chunks) hg0).mp
        iexact Hgaps
  · have hpos : size.bytesNat > 0 := Nat.pos_of_ne_zero hz
    have hsum_all : (chunks.map (fun c => c.2.bytesNat)).sum +
        ((unionChunkGaps size chunks).map (fun g => g.2.bytesNat)).sum = size.bytesNat :=
      complementGaps_sum size chunks hbounds hpw_sym
    isplit
    · iintro Hlive
      icases (live_place_pts_to_raw_and_alive env p dq (.Union chunkData) unionTy size align hlay_u hpos).mp $$
          Hlive with ⟨%id, %kind, %ba, %asz, %aal, ⟨%hprov, %hasz⟩, #Hi, Hpts, Hal⟩
      icases hbase.mp $$ Hpts with ⟨%id', %off, #Hm, %hcd, Hchunks, Hgaps⟩
      icases place_meta_unpack_info p unionTy id' off $$ Hm with ⟨⟨%k', %ba', %asz', %aal', %hprov', #Hi'⟩, _⟩
      have hid : id = id' := by rw [hprov] at hprov'; cases hprov'; rfl
      rcases hid with rfl
      ihave %heq := alloc_info_agree (T := T) id kind k' ba ba' asz asz' aal aal' $$ Hi Hi'
      obtain ⟨hk, hba, hsz, hal⟩ := heq; subst k'; subst ba'; subst asz'; subst aal'
      have htake : chunks.take chunkData.length = chunks := List.take_of_length_le (by omega)
      have hal_fwd : alloc_alive (T := T) id kind asz
          (scaleDFrac dq (qpMulNat size.bytesNat hpos (qp_nat_inv_default asz.bytesNat))) ⊢@{IProp GF}
          alloc_alive_nat T id kind asz dq (qp_nat_inv asz.bytesNat hasz)
            ((chunks.map (fun c => c.2.bytesNat)).sum +
             ((unionChunkGaps size chunks).map (fun g => g.2.bytesNat)).sum) := by
        rw [hsum_all, (alloc_alive_nat_pos (GF := GF) id kind asz dq _ size.bytesNat hpos).to_eq,
            qp_nat_inv_default_pos asz.bytesNat hasz]
      ihave Hal_nat := hal_fwd $$ Hal
      icases (alloc_alive_nat_add id kind asz dq (qp_nat_inv asz.bytesNat hasz) _ _).mp $$ Hal_nat with
        ⟨Hal_c_sum, Hal_g_sum⟩
      have hal_c_take := alloc_alive_nat_mul_sum (GF := GF) id kind asz dq (qp_nat_inv asz.bytesNat hasz)
        (chunks.take chunkData.length) (fun c => c.2.bytesNat)
      rw [htake] at hal_c_take
      ihave Hal_c := hal_c_take.mp $$ Hal_c_sum
      ihave Hal_g := (alloc_alive_nat_mul_sum id kind asz dq _ (unionChunkGaps size chunks)
        (fun g => g.2.bytesNat)).mp $$ Hal_g_sum
      icases (bigSepL2_live_chunk_slices_iff id off dq kind ba asz aal hasz chunks chunkData hcd.2).mpr $$
          [Hchunks Hal_c] with ⟨_, Hchunks_live⟩
      · isplitr; · iexact Hi
        isplitl [Hchunks]; · iexact Hchunks
        · rw [htake]; iexact Hal_c
      icases (bigSepL_live_gap_slices_iff id off dq kind ba asz aal hasz (unionChunkGaps size chunks)).mpr $$
          [Hgaps Hal_g] with ⟨_, Hgaps_live⟩
      · isplitr; · iexact Hi
        iframe Hgaps Hal_g
      iexists id, off; isplitr; · iexact Hm
      isplitr; · ipureintro; exact hcd
      iframe Hchunks_live Hgaps_live
    · iintro ⟨%id, %off, #Hm, %hcd, Hchunks_live, Hgaps_live⟩
      icases place_meta_unpack_info p unionTy id off $$ Hm with ⟨⟨%kind, %ba, %asz, %aal, %hprov, #Hi⟩, _⟩
      have htake : chunks.take chunkData.length = chunks := List.take_of_length_le (by omega)
      have hor_sum : 0 < (chunks.map (fun c => c.2.bytesNat)).sum ∨
          0 < ((unionChunkGaps size chunks).map (fun g => g.2.bytesNat)).sum := by omega
      icases (show alloc_info (T := T) id kind ba asz aal ∗
          ([∗list] c; d ∈ chunks; chunkData, live_slice_pts (T := T) id ⟨off.bytesNat + c.1.bytesNat⟩ dq d) ∗
          ([∗list] g ∈ unionChunkGaps size chunks,
            ∃ pad_bs : List ByteVal, ⌜pad_bs.length = g.2.bytesNat⌝ ∗
              live_slice_pts (T := T) id ⟨off.bytesNat + g.1.bytesNat⟩ dq pad_bs) ⊢@{IProp GF}
          ⌜asz.bytesNat > 0⌝ ∗
          ([∗list] c; d ∈ chunks; chunkData, live_slice_pts (T := T) id ⟨off.bytesNat + c.1.bytesNat⟩ dq d) ∗
          ([∗list] g ∈ unionChunkGaps size chunks,
            ∃ pad_bs : List ByteVal, ⌜pad_bs.length = g.2.bytesNat⌝ ∗
              live_slice_pts (T := T) id ⟨off.bytesNat + g.1.bytesNat⟩ dq pad_bs) from by
        rcases hor_sum with h1 | h2
        · iintro ⟨#Hi_in, Hc, Hg⟩
          icases live_chunk_slices_extract_hasz id off dq kind ba asz aal chunks chunkData hcd.1.symm hcd.2 h1 $$
              [Hc] with ⟨%hasz, Hc'⟩
          · isplitr; · iexact Hi_in
            iexact Hc
          isplitr; · ipureintro; exact hasz
          iframe Hc' Hg
        · iintro ⟨#Hi_in, Hc, Hg⟩
          icases live_gap_slices_extract_hasz id off dq kind ba asz aal (unionChunkGaps size chunks) h2 $$
              [Hg] with ⟨%hasz, Hg'⟩
          · isplitr; · iexact Hi_in
            iexact Hg
          isplitr; · ipureintro; exact hasz
          iframe Hc Hg') $$ [Hchunks_live Hgaps_live] with ⟨%hasz, Hchunks_live', Hgaps_live'⟩
      · isplitr; · iexact Hi
        iframe Hchunks_live Hgaps_live
      icases (bigSepL2_live_chunk_slices_iff (GF := GF) id off dq kind ba asz aal hasz chunks chunkData hcd.2).mp $$
          [Hchunks_live'] with ⟨_, Hchunks, Hal_c⟩
      · isplitr; · iexact Hi
        iexact Hchunks_live'
      icases (bigSepL_live_gap_slices_iff id off dq kind ba asz aal hasz (unionChunkGaps size chunks)).mp $$
          [Hgaps_live'] with ⟨_, Hgaps, Hal_g⟩
      · isplitr; · iexact Hi
        iexact Hgaps_live'
      ihave Hal_c_sum := (alloc_alive_nat_mul_sum id kind asz dq _ (chunks.take chunkData.length)
        (fun c => c.2.bytesNat)).mpr $$ Hal_c
      ihave Hal_g_sum := (alloc_alive_nat_mul_sum id kind asz dq _ (unionChunkGaps size chunks)
        (fun g => g.2.bytesNat)).mpr $$ Hal_g
      ihave Hal_nat := (alloc_alive_nat_add id kind asz dq (qp_nat_inv asz.bytesNat hasz) _ _).mpr $$
        [Hal_c_sum Hal_g_sum]
      · isplitl [Hal_c_sum]; · rw [htake]; iexact Hal_c_sum
        · iexact Hal_g_sum
      have hal_bwd : alloc_alive_nat T id kind asz dq (qp_nat_inv asz.bytesNat hasz)
          ((chunks.map (fun c => c.2.bytesNat)).sum +
           ((unionChunkGaps size chunks).map (fun g => g.2.bytesNat)).sum) ⊢@{IProp GF}
          alloc_alive (T := T) id kind asz
            (scaleDFrac dq (qpMulNat size.bytesNat hpos (qp_nat_inv asz.bytesNat hasz))) := by
        rw [hsum_all, (alloc_alive_nat_pos (GF := GF) id kind asz dq _ size.bytesNat hpos).to_eq]
      ihave Hal := hal_bwd $$ Hal_nat
      ihave Hpts := hbase.mpr $$ [Hchunks Hgaps]
      · iexists id, off; isplitr; · iexact Hm
        isplitr; · ipureintro; exact hcd
        iframe Hchunks Hgaps
      iapply (live_place_pts_to_raw_and_alive env p dq (.Union chunkData) unionTy size align hlay_u hpos).mpr
      iexists id, kind, ba, asz, aal
      isplitr; · ipureintro; exact ⟨hprov, hasz⟩
      isplitr; · iexact Hi
      isplitl [Hpts]; · iexact Hpts
      rw [qp_nat_inv_default_pos asz.bytesNat hasz]; iexact Hal

/-- Full-split chunk decomposition of `live_place_pts_uninit` for `.Union fields chunks size align`. -/
theorem live_place_pts_uninit_union_split_chunks (env : GlobalEnv (BasicMem T)) (p : MrPlace) (dq : DFrac)
    (fields : List (Offset × Ty)) (chunks : List (Offset × Size)) (size : Size) (align : Align)
    (hwf : (Ty.Union fields chunks size align).Wf T env.prog) :
    live_place_pts_uninit T env p dq (.Union fields chunks size align) ⊣⊢@{IProp GF}
      ∃ id, ∃ off, place_meta T p (.Union fields chunks size align) id off ∗
        ([∗list] c ∈ chunks, ∃ c_bs : List ByteVal, ⌜c_bs.length = c.2.bytesNat⌝ ∗
          live_slice_pts (T := T) id ⟨off.bytesNat + c.1.bytesNat⟩ dq c_bs) ∗
        ([∗list] g ∈ unionChunkGaps size chunks, ∃ g_bs : List ByteVal, ⌜g_bs.length = g.2.bytesNat⌝ ∗
          live_slice_pts (T := T) id ⟨off.bytesNat + g.1.bytesNat⟩ dq g_bs) := by
  let unionTy := Ty.Union fields chunks size align
  have hlay_u : unionTy.layout? T = some (.Sized size align) := rfl
  obtain ⟨hbounds, hpw⟩ := Ty.wf_union T env.prog fields chunks size align hwf
  have hpw_sym : chunks.Pairwise (fun a b => a.1.raw + a.2.raw ≤ b.1.raw ∨ b.1.raw + b.2.raw ≤ a.1.raw) :=
    hpw.imp fun h => Or.inl h
  have hbase := place_pts_uninit_union_split_chunks (GF := GF) T env p dq fields chunks size align hwf
  by_cases hz : size.bytesNat = 0
  · have hc0 : ∀ c ∈ chunks, c.2.bytesNat = 0 := by
      intro c hc; have hb := hbounds c hc; simp only [Size.bytesNat] at hz ⊢; omega
    have hg0 : ∀ g ∈ unionChunkGaps size chunks, g.2.bytesNat = 0 := by
      intro g hg
      have hgb := complementGaps_mem_bounded size chunks hbounds hpw_sym g hg
      simp only [Size.bytesNat] at hz ⊢; omega
    have hpts_z := live_place_pts_uninit_zst (GF := GF) env p dq unionTy size align hlay_u hz
    isplit
    · iintro Hlive
      ihave Hpts := hpts_z.mp $$ Hlive
      icases hbase.mp $$ Hpts with ⟨%id, %off, #Hm, Hchunks, Hgaps⟩
      iexists id, off; isplitr; · iexact Hm
      isplitl [Hchunks]
      · iapply (bigSepL_live_zero_gap_slices_iff id off dq chunks hc0).mpr; iexact Hchunks
      · iapply (bigSepL_live_zero_gap_slices_iff id off dq (unionChunkGaps size chunks) hg0).mpr; iexact Hgaps
    · iintro ⟨%id, %off, #Hm, Hchunks, Hgaps⟩
      iapply hpts_z.mpr; iapply hbase.mpr
      iexists id, off; isplitr; · iexact Hm
      isplitl [Hchunks]
      · iapply (bigSepL_live_zero_gap_slices_iff id off dq chunks hc0).mp; iexact Hchunks
      · iapply (bigSepL_live_zero_gap_slices_iff id off dq (unionChunkGaps size chunks) hg0).mp; iexact Hgaps
  · have hpos : size.bytesNat > 0 := Nat.pos_of_ne_zero hz
    have hsum_all : (chunks.map (fun c => c.2.bytesNat)).sum +
        ((unionChunkGaps size chunks).map (fun g => g.2.bytesNat)).sum = size.bytesNat :=
      complementGaps_sum size chunks hbounds hpw_sym
    isplit
    · iintro Hlive
      icases (live_place_pts_uninit_to_raw_and_alive env p dq unionTy size align hlay_u hpos).mp $$
          Hlive with ⟨%id, %kind, %ba, %asz, %aal, ⟨%hprov, %hasz⟩, #Hi, Hpts, Hal⟩
      icases hbase.mp $$ Hpts with ⟨%id', %off, #Hm, Hchunks, Hgaps⟩
      icases place_meta_unpack_info p unionTy id' off $$ Hm with ⟨⟨%k', %ba', %asz', %aal', %hprov', #Hi'⟩, _⟩
      have hid : id = id' := by rw [hprov] at hprov'; cases hprov'; rfl
      rcases hid with rfl
      ihave %heq := alloc_info_agree (T := T) id kind k' ba ba' asz asz' aal aal' $$ Hi Hi'
      obtain ⟨hk, hba, hsz, hal⟩ := heq; subst k'; subst ba'; subst asz'; subst aal'
      have hal_fwd : alloc_alive (T := T) id kind asz
          (scaleDFrac dq (qpMulNat size.bytesNat hpos (qp_nat_inv_default asz.bytesNat))) ⊢@{IProp GF}
          alloc_alive_nat T id kind asz dq (qp_nat_inv asz.bytesNat hasz)
            ((chunks.map (fun c => c.2.bytesNat)).sum +
             ((unionChunkGaps size chunks).map (fun g => g.2.bytesNat)).sum) := by
        rw [hsum_all, (alloc_alive_nat_pos (GF := GF) id kind asz dq _ size.bytesNat hpos).to_eq,
            qp_nat_inv_default_pos asz.bytesNat hasz]
      ihave Hal_nat := hal_fwd $$ Hal
      icases (alloc_alive_nat_add id kind asz dq (qp_nat_inv asz.bytesNat hasz) _ _).mp $$ Hal_nat with
        ⟨Hal_c_sum, Hal_g_sum⟩
      ihave Hal_c := (alloc_alive_nat_mul_sum id kind asz dq _ chunks (fun c => c.2.bytesNat)).mp $$ Hal_c_sum
      ihave Hal_g := (alloc_alive_nat_mul_sum id kind asz dq _ (unionChunkGaps size chunks)
        (fun g => g.2.bytesNat)).mp $$ Hal_g_sum
      icases (bigSepL_live_gap_slices_iff id off dq kind ba asz aal hasz chunks).mpr $$
          [Hchunks Hal_c] with ⟨_, Hchunks_live⟩
      · isplitr; · iexact Hi
        iframe Hchunks Hal_c
      icases (bigSepL_live_gap_slices_iff id off dq kind ba asz aal hasz (unionChunkGaps size chunks)).mpr $$
          [Hgaps Hal_g] with ⟨_, Hgaps_live⟩
      · isplitr; · iexact Hi
        iframe Hgaps Hal_g
      iexists id, off; isplitr; · iexact Hm
      iframe Hchunks_live Hgaps_live
    · iintro ⟨%id, %off, #Hm, Hchunks_live, Hgaps_live⟩
      icases place_meta_unpack_info p unionTy id off $$ Hm with ⟨⟨%kind, %ba, %asz, %aal, %hprov, #Hi⟩, _⟩
      have hor_sum : 0 < (chunks.map (fun c => c.2.bytesNat)).sum ∨
          0 < ((unionChunkGaps size chunks).map (fun g => g.2.bytesNat)).sum := by omega
      icases (show alloc_info (T := T) id kind ba asz aal ∗
          ([∗list] c ∈ chunks, ∃ c_bs : List ByteVal, ⌜c_bs.length = c.2.bytesNat⌝ ∗
            live_slice_pts (T := T) id ⟨off.bytesNat + c.1.bytesNat⟩ dq c_bs) ∗
          ([∗list] g ∈ unionChunkGaps size chunks, ∃ g_bs : List ByteVal, ⌜g_bs.length = g.2.bytesNat⌝ ∗
            live_slice_pts (T := T) id ⟨off.bytesNat + g.1.bytesNat⟩ dq g_bs) ⊢@{IProp GF}
          ⌜asz.bytesNat > 0⌝ ∗
          ([∗list] c ∈ chunks, ∃ c_bs : List ByteVal, ⌜c_bs.length = c.2.bytesNat⌝ ∗
            live_slice_pts (T := T) id ⟨off.bytesNat + c.1.bytesNat⟩ dq c_bs) ∗
          ([∗list] g ∈ unionChunkGaps size chunks, ∃ g_bs : List ByteVal, ⌜g_bs.length = g.2.bytesNat⌝ ∗
            live_slice_pts (T := T) id ⟨off.bytesNat + g.1.bytesNat⟩ dq g_bs) from by
        rcases hor_sum with h1 | h2
        · iintro ⟨#Hi_in, Hc, Hg⟩
          icases live_gap_slices_extract_hasz id off dq kind ba asz aal chunks h1 $$ [Hc] with ⟨%hasz, Hc'⟩
          · isplitr; · iexact Hi_in
            iexact Hc
          isplitr; · ipureintro; exact hasz
          iframe Hc' Hg
        · iintro ⟨#Hi_in, Hc, Hg⟩
          icases live_gap_slices_extract_hasz id off dq kind ba asz aal (unionChunkGaps size chunks) h2 $$
              [Hg] with ⟨%hasz, Hg'⟩
          · isplitr; · iexact Hi_in
            iexact Hg
          isplitr; · ipureintro; exact hasz
          iframe Hc Hg') $$ [Hchunks_live Hgaps_live] with ⟨%hasz, Hchunks_live', Hgaps_live'⟩
      · isplitr; · iexact Hi
        iframe Hchunks_live Hgaps_live
      icases (bigSepL_live_gap_slices_iff id off dq kind ba asz aal hasz chunks).mp $$
          [Hchunks_live'] with ⟨_, Hchunks, Hal_c⟩
      · isplitr; · iexact Hi
        iexact Hchunks_live'
      icases (bigSepL_live_gap_slices_iff id off dq kind ba asz aal hasz (unionChunkGaps size chunks)).mp $$
          [Hgaps_live'] with ⟨_, Hgaps, Hal_g⟩
      · isplitr; · iexact Hi
        iexact Hgaps_live'
      ihave Hal_c_sum := (alloc_alive_nat_mul_sum id kind asz dq _ chunks (fun c => c.2.bytesNat)).mpr $$ Hal_c
      ihave Hal_g_sum := (alloc_alive_nat_mul_sum id kind asz dq _ (unionChunkGaps size chunks)
        (fun g => g.2.bytesNat)).mpr $$ Hal_g
      ihave Hal_nat := (alloc_alive_nat_add id kind asz dq (qp_nat_inv asz.bytesNat hasz) _ _).mpr $$
        [Hal_c_sum Hal_g_sum]
      · iframe Hal_c_sum Hal_g_sum
      have hal_bwd : alloc_alive_nat T id kind asz dq (qp_nat_inv asz.bytesNat hasz)
          ((chunks.map (fun c => c.2.bytesNat)).sum +
           ((unionChunkGaps size chunks).map (fun g => g.2.bytesNat)).sum) ⊢@{IProp GF}
          alloc_alive (T := T) id kind asz
            (scaleDFrac dq (qpMulNat size.bytesNat hpos (qp_nat_inv asz.bytesNat hasz))) := by
        rw [hsum_all, (alloc_alive_nat_pos (GF := GF) id kind asz dq _ size.bytesNat hpos).to_eq]
      ihave Hal := hal_bwd $$ Hal_nat
      ihave Hpts := hbase.mpr $$ [Hchunks Hgaps]
      · iexists id, off; isplitr; · iexact Hm
        iframe Hchunks Hgaps
      iapply (live_place_pts_uninit_to_raw_and_alive env p dq unionTy size align hlay_u hpos).mpr
      iexists id, kind, ba, asz, aal
      isplitr; · ipureintro; exact ⟨hprov, hasz⟩
      isplitr; · iexact Hi
      isplitl [Hpts]; · iexact Hpts
      rw [qp_nat_inv_default_pos asz.bytesNat hasz]; iexact Hal

/-- Reassemble `live_place_pts_raw` of a union into `live_place_pts` `.Union ...`. -/
theorem live_place_pts_union_of_raw (env : GlobalEnv (BasicMem T)) (p : MrPlace) (dq : DFrac)
    (bs : List ByteVal)
    (fields : List (Offset × Ty)) (chunks : List (Offset × Size)) (size : Size) (align : Align)
    (hwf : (Ty.Union fields chunks size align).Wf T env.prog) :
    live_place_pts_raw T env p dq bs (.Union fields chunks size align) ⊢@{IProp GF}
      live_place_pts T env p dq
        (.Union (chunks.map fun c => subsliceBytes bs c.1.bytesNat c.2.bytesNat))
        (.Union fields chunks size align) := by
  let unionTy := Ty.Union fields chunks size align
  have hlay_u : unionTy.layout? T = some (.Sized size align) := rfl
  by_cases hz : size.bytesNat = 0
  · iintro Hraw
    iapply (live_place_pts_zst (GF := GF) env p dq _ unionTy size align hlay_u hz).mpr
    iapply (place_pts_union_of_raw T env p dq bs fields chunks size align hwf)
    iapply (live_place_pts_raw_zst (GF := GF) env p dq bs unionTy size align hlay_u hz).mp
    iexact Hraw
  · have hpos : size.bytesNat > 0 := Nat.pos_of_ne_zero hz
    iintro Hraw
    icases (live_place_pts_raw_to_raw_and_alive env p dq bs unionTy size align hlay_u hpos).mp $$
        Hraw with ⟨%id, %kind, %ba, %asz, %aal, %hpa, #Hi, Hraw_p, Hal⟩
    iapply (live_place_pts_to_raw_and_alive env p dq _ unionTy size align hlay_u hpos).mpr
    iexists id, kind, ba, asz, aal
    isplitr; · ipureintro; exact hpa
    isplitr; · iexact Hi
    isplitl [Hraw_p]
    · iapply (place_pts_union_of_raw T env p dq bs fields chunks size align hwf)
      iexact Hraw_p
    · iexact Hal

/-- Raw union field accessor for `live_place_pts_raw`: focuses the subslice `[foff, foff + fsz)`
    as `live_place_pts_raw` of `fty`, returning a wand supporting arbitrary `new_sub` writes. -/
theorem live_place_pts_raw_union_field_acc (env : GlobalEnv (BasicMem T)) (p : MrPlace) (dq : DFrac)
    (bs : List ByteVal)
    (fields : List (Offset × Ty)) (chunks : List (Offset × Size)) (size : Size) (align : Align)
    (i : Nat) (foff : Offset) (fty : Ty) (fsz : Size) (fal : Align)
    (hwf : (Ty.Union fields chunks size align).Wf T env.prog)
    (hfield : fields[i]? = some (foff, fty))
    (hflay : fty.layout? T = some (.Sized fsz fal))
    (haligned : fal.isAligned (p.ptr.thin_pointer.addr + foff.bytes) = true) :
    live_place_pts_raw T env p dq bs (.Union fields chunks size align) ⊢@{IProp GF}
      live_place_pts_raw T env (placeOffset p foff) dq (subsliceBytes bs foff.bytesNat fsz.bytesNat) fty ∗
      (∀ new_sub : List ByteVal, ⌜new_sub.length = fsz.bytesNat⌝ -∗
        live_place_pts_raw T env (placeOffset p foff) dq new_sub fty -∗
        live_place_pts_raw T env p dq (bs.take foff.bytesNat ++ new_sub ++ bs.drop (foff.bytesNat + fsz.bytesNat))
          (.Union fields chunks size align)) := by
  let unionTy := Ty.Union fields chunks size align
  have hlay_u : unionTy.layout? T = some (.Sized size align) := rfl
  obtain ⟨_, fsz', fal', hfl', hfb⟩ := wf_union_field T env.prog fields chunks size align hwf i foff fty hfield
  rw [hflay] at hfl'; cases hfl'
  have hle_sz : fsz.bytesNat ≤ size.bytesNat := by simp only [Size.bytesNat] at *; omega
  have hbase := place_pts_raw_union_field_acc (GF := GF) T env p dq bs fields chunks size align
    i foff fty fsz fal hwf hfield hflay haligned
  by_cases hz : size.bytesNat = 0
  · have hfz : fsz.bytesNat = 0 := by omega
    iintro Hraw
    ihave Hraw_p := (live_place_pts_raw_zst (GF := GF) env p dq bs unionTy size align hlay_u hz).mp $$ Hraw
    icases hbase $$ Hraw_p with ⟨Hf, Hwand⟩
    isplitl [Hf]
    · iapply (live_place_pts_raw_zst (GF := GF) env (placeOffset p foff) dq _ fty fsz fal hflay hfz).mpr
      iexact Hf
    · iintro %new_sub %hlen Hf'
      iapply (live_place_pts_raw_zst (GF := GF) env p dq _ unionTy size align hlay_u hz).mpr
      iapply Hwand $$ %new_sub %hlen
      · iapply (live_place_pts_raw_zst (GF := GF) env (placeOffset p foff) dq new_sub fty fsz fal hflay hfz).mp
        iexact Hf'
  · have hpos : size.bytesNat > 0 := Nat.pos_of_ne_zero hz
    iintro Hraw
    icases (live_place_pts_raw_to_raw_and_alive env p dq bs unionTy size align hlay_u hpos).mp $$
        Hraw with ⟨%id, %kind, %ba, %asz, %aal, ⟨%hprov, %hasz⟩, #Hi, Hraw_p, Hal⟩
    have hprov_f : (placeOffset p foff).ptr.thin_pointer.provenance = some (id, ()) := by
      simpa [placeOffset_provenance] using hprov
    have hsum : fsz.bytesNat + (size.bytesNat - fsz.bytesNat) = size.bytesNat := Nat.add_sub_cancel' hle_sz
    have hal_fwd : alloc_alive (T := T) id kind asz
        (scaleDFrac dq (qpMulNat size.bytesNat hpos (qp_nat_inv_default asz.bytesNat))) ⊢@{IProp GF}
        alloc_alive_nat T id kind asz dq (qp_nat_inv asz.bytesNat hasz)
          (fsz.bytesNat + (size.bytesNat - fsz.bytesNat)) := by
      rw [hsum, (alloc_alive_nat_pos (GF := GF) id kind asz dq _ size.bytesNat hpos).to_eq,
          qp_nat_inv_default_pos asz.bytesNat hasz]
    ihave Hal_nat := hal_fwd $$ Hal
    icases (alloc_alive_nat_add id kind asz dq (qp_nat_inv asz.bytesNat hasz) fsz.bytesNat
        (size.bytesNat - fsz.bytesNat)).mp $$ Hal_nat with ⟨Hal_f, Hal_rem⟩
    icases hbase $$ Hraw_p with ⟨Hf_p, Hwand⟩
    isplitl [Hf_p Hal_f]
    · icases (live_place_pts_raw_iff_place_pts_raw_and_alive_nat env (placeOffset p foff) dq
          (subsliceBytes bs foff.bytesNat fsz.bytesNat) fty fsz fal
          id kind ba asz aal hasz hflay hprov_f).mpr $$ [Hf_p Hal_f] with ⟨_, Hf_live⟩
      · isplitr; · iexact Hi
        iframe Hf_p Hal_f
      iexact Hf_live
    · iintro %new_sub %hlen Hf'
      icases (live_place_pts_raw_iff_place_pts_raw_and_alive_nat env (placeOffset p foff) dq new_sub fty fsz fal
          id kind ba asz aal hasz hflay hprov_f).mp $$ [Hf'] with ⟨_, Hf_p', Hal_f'⟩
      · isplitr; · iexact Hi
        iexact Hf'
      ihave Hal_nat' := (alloc_alive_nat_add id kind asz dq (qp_nat_inv asz.bytesNat hasz)
          fsz.bytesNat (size.bytesNat - fsz.bytesNat)).mpr $$ [Hal_f' Hal_rem]
      · iframe Hal_f' Hal_rem
      have hal_bwd : alloc_alive_nat T id kind asz dq (qp_nat_inv asz.bytesNat hasz)
          (fsz.bytesNat + (size.bytesNat - fsz.bytesNat)) ⊢@{IProp GF}
          alloc_alive (T := T) id kind asz
            (scaleDFrac dq (qpMulNat size.bytesNat hpos (qp_nat_inv_default asz.bytesNat))) := by
        rw [hsum, (alloc_alive_nat_pos (GF := GF) id kind asz dq _ size.bytesNat hpos).to_eq,
            qp_nat_inv_default_pos asz.bytesNat hasz]
      iapply (live_place_pts_raw_to_raw_and_alive env p dq _ unionTy size align hlay_u hpos).mpr
      iexists id, kind, ba, asz, aal
      isplitr; · ipureintro; exact ⟨hprov, hasz⟩
      isplitr; · iexact Hi
      isplitl [Hf_p' Hwand]
      · iapply Hwand $$ %new_sub %hlen Hf_p'
      · iapply hal_bwd; iexact Hal_nat'

/-- Uninitialized union field accessor for `live_place_pts_uninit`. -/
theorem live_place_pts_uninit_union_field_acc (env : GlobalEnv (BasicMem T)) (p : MrPlace) (dq : DFrac)
    (fields : List (Offset × Ty)) (chunks : List (Offset × Size)) (size : Size) (align : Align)
    (i : Nat) (foff : Offset) (fty : Ty) (fsz : Size) (fal : Align)
    (hwf : (Ty.Union fields chunks size align).Wf T env.prog)
    (hfield : fields[i]? = some (foff, fty))
    (hflay : fty.layout? T = some (.Sized fsz fal))
    (haligned : fal.isAligned (p.ptr.thin_pointer.addr + foff.bytes) = true) :
    live_place_pts_uninit T env p dq (.Union fields chunks size align) ⊢@{IProp GF}
      live_place_pts_uninit T env (placeOffset p foff) dq fty ∗
      (live_place_pts_uninit T env (placeOffset p foff) dq fty -∗
        live_place_pts_uninit T env p dq (.Union fields chunks size align)) := by
  unfold live_place_pts_uninit
  iintro ⟨%bs, Hraw⟩
  icases (live_place_pts_raw_union_field_acc env p dq bs fields chunks size align i foff fty fsz fal
      hwf hfield hflay haligned) $$ Hraw with ⟨Hf_raw, Hwand⟩
  isplitl [Hf_raw]
  · iexists _; iexact Hf_raw
  · iintro ⟨%new_sub, Hf_raw'⟩
    ihave %hlen := (show live_place_pts_raw T env (placeOffset p foff) dq new_sub fty ⊢@{IProp GF}
        ⌜new_sub.length = fsz.bytesNat⌝ from by
      unfold live_place_pts_raw
      iintro ⟨%id', %k', %ba', %asz', %aal', %off', %sz', %al', %hp, _⟩
      have hl' := hp.2.2.2.1; rw [hflay] at hl'; cases hl'
      ipureintro; exact hp.2.2.2.2.2.2) $$ Hf_raw'
    iexists _
    iapply Hwand $$ %new_sub %hlen Hf_raw'

/-- Union-to-raw-field accessor for initialized `live_place_pts` of `.Union chunkData`. -/
theorem live_place_pts_union_field_acc_raw (env : GlobalEnv (BasicMem T)) (p : MrPlace) (dq : DFrac)
    (chunkData : List (List ByteVal))
    (fields : List (Offset × Ty)) (chunks : List (Offset × Size)) (size : Size) (align : Align)
    (i : Nat) (foff : Offset) (fty : Ty) (fsz : Size) (fal : Align)
    (hwf : (Ty.Union fields chunks size align).Wf T env.prog)
    (hfield : fields[i]? = some (foff, fty))
    (hflay : fty.layout? T = some (.Sized fsz fal))
    (haligned : fal.isAligned (p.ptr.thin_pointer.addr + foff.bytes) = true) :
    live_place_pts T env p dq (.Union chunkData) (.Union fields chunks size align) ⊢@{IProp GF}
      ∃ bs : List ByteVal, ⌜bs.length = size.bytesNat⌝ ∗
        live_place_pts_raw T env (placeOffset p foff) dq (subsliceBytes bs foff.bytesNat fsz.bytesNat) fty ∗
        (∀ new_sub : List ByteVal, ⌜new_sub.length = fsz.bytesNat⌝ -∗
          live_place_pts_raw T env (placeOffset p foff) dq new_sub fty -∗
          live_place_pts_raw T env p dq (bs.take foff.bytesNat ++ new_sub ++ bs.drop (foff.bytesNat + fsz.bytesNat))
            (.Union fields chunks size align)) := by
  let unionTy := Ty.Union fields chunks size align
  have hlay_u : unionTy.layout? T = some (.Sized size align) := rfl
  iintro Hpts
  unfold live_place_pts
  icases Hpts with ⟨%bs, _, Hraw, _⟩
  ihave %hlen := (show live_place_pts_raw T env p dq bs unionTy ⊢@{IProp GF}
      ⌜bs.length = size.bytesNat⌝ from by
    unfold live_place_pts_raw
    iintro ⟨%id', %k', %ba', %asz', %aal', %off', %sz', %al', %hp, _⟩
    have hl' := hp.2.2.2.1; rw [hlay_u] at hl'; cases hl'
    ipureintro; exact hp.2.2.2.2.2.2) $$ Hraw
  icases (live_place_pts_raw_union_field_acc env p dq bs fields chunks size align i foff fty fsz fal
      hwf hfield hflay haligned) $$ Hraw with ⟨Hf, Hwand⟩
  iexists bs; isplitr; · ipureintro; exact hlen
  iframe Hf Hwand

/-- Read-accessor projecting field `i` (`(foff, fty)`) from `live_place_pts` of a union as
    `live_place_pts_raw` at `placeOffset p foff`, restoring `live_place_pts` of `.Union chunkData`. -/
theorem live_place_pts_union_field_acc_read (env : GlobalEnv (BasicMem T)) (p : MrPlace) (dq : DFrac)
    (chunkData : List (List ByteVal))
    (fields : List (Offset × Ty)) (chunks : List (Offset × Size)) (size : Size) (align : Align)
    (i : Nat) (foff : Offset) (fty : Ty) (fsz : Size) (fal : Align)
    (hwf : (Ty.Union fields chunks size align).Wf T env.prog)
    (hfield : fields[i]? = some (foff, fty))
    (hflay : fty.layout? T = some (.Sized fsz fal))
    (haligned : fal.isAligned (p.ptr.thin_pointer.addr + foff.bytes) = true) :
    live_place_pts T env p dq (.Union chunkData) (.Union fields chunks size align) ⊢@{IProp GF}
      ∃ bs : List ByteVal,
        ⌜OptionT.run ((Ty.Union fields chunks size align).decode T bs) = ITree.ret (some (.Union chunkData)) ∧
          bs.length = size.bytesNat⌝ ∗
        live_place_pts_raw T env (placeOffset p foff) dq (subsliceBytes bs foff.bytesNat fsz.bytesNat) fty ∗
        (live_place_pts_raw T env (placeOffset p foff) dq (subsliceBytes bs foff.bytesNat fsz.bytesNat) fty -∗
          live_place_pts T env p dq (.Union chunkData) (.Union fields chunks size align)) := by
  let unionTy := Ty.Union fields chunks size align
  have hlay_u : unionTy.layout? T = some (.Sized size align) := rfl
  obtain ⟨_, fsz', fal', hfl', hfit⟩ := wf_union_field T env.prog fields chunks size align hwf i foff fty hfield
  rw [hflay] at hfl'; cases hfl'
  have hle_sz : fsz.bytesNat ≤ size.bytesNat := by simp only [Size.bytesNat] at *; omega
  have hbase := place_pts_union_field_acc_read (GF := GF) T env p dq chunkData fields chunks size align
    i foff fty fsz fal hwf hfield hflay haligned
  by_cases hz : size.bytesNat = 0
  · have hfz : fsz.bytesNat = 0 := by omega
    iintro Hlive
    ihave Hpts := (live_place_pts_zst (GF := GF) env p dq _ unionTy size align hlay_u hz).mp $$ Hlive
    icases hbase $$ Hpts with ⟨%bs, %hp, Hf_raw, Hwand⟩
    iexists bs; isplitr; · ipureintro; exact hp
    isplitl [Hf_raw]
    · iapply (live_place_pts_raw_zst (GF := GF) env (placeOffset p foff) dq _ fty fsz fal hflay hfz).mpr
      iexact Hf_raw
    · iintro Hf'
      iapply (live_place_pts_zst (GF := GF) env p dq _ unionTy size align hlay_u hz).mpr
      iapply Hwand
      iapply (live_place_pts_raw_zst (GF := GF) env (placeOffset p foff) dq _ fty fsz fal hflay hfz).mp
      iexact Hf'
  · have hpos : size.bytesNat > 0 := Nat.pos_of_ne_zero hz
    iintro Hlive
    icases (live_place_pts_to_raw_and_alive env p dq _ unionTy size align hlay_u hpos).mp $$
        Hlive with ⟨%id, %kind, %ba, %asz, %aal, ⟨%hprov, %hasz⟩, #Hi, Hpts, Hal⟩
    have hprov_f : (placeOffset p foff).ptr.thin_pointer.provenance = some (id, ()) := by
      simpa [placeOffset_provenance] using hprov
    have hsum : fsz.bytesNat + (size.bytesNat - fsz.bytesNat) = size.bytesNat := Nat.add_sub_cancel' hle_sz
    have hal_fwd : alloc_alive (T := T) id kind asz
        (scaleDFrac dq (qpMulNat size.bytesNat hpos (qp_nat_inv_default asz.bytesNat))) ⊢@{IProp GF}
        alloc_alive_nat T id kind asz dq (qp_nat_inv asz.bytesNat hasz)
          (fsz.bytesNat + (size.bytesNat - fsz.bytesNat)) := by
      rw [hsum, (alloc_alive_nat_pos (GF := GF) id kind asz dq _ size.bytesNat hpos).to_eq,
          qp_nat_inv_default_pos asz.bytesNat hasz]
    ihave Hal_nat := hal_fwd $$ Hal
    icases (alloc_alive_nat_add id kind asz dq (qp_nat_inv asz.bytesNat hasz) fsz.bytesNat
        (size.bytesNat - fsz.bytesNat)).mp $$ Hal_nat with ⟨Hal_f, Hal_rem⟩
    icases hbase $$ Hpts with ⟨%bs, %hp, Hf_p, Hwand⟩
    iexists bs; isplitr; · ipureintro; exact hp
    isplitl [Hf_p Hal_f]
    · icases (live_place_pts_raw_iff_place_pts_raw_and_alive_nat env (placeOffset p foff) dq
          (subsliceBytes bs foff.bytesNat fsz.bytesNat) fty fsz fal
          id kind ba asz aal hasz hflay hprov_f).mpr $$ [Hf_p Hal_f] with ⟨_, Hf_live⟩
      · isplitr; · iexact Hi
        iframe Hf_p Hal_f
      iexact Hf_live
    · iintro Hf'
      icases (live_place_pts_raw_iff_place_pts_raw_and_alive_nat env (placeOffset p foff) dq
          (subsliceBytes bs foff.bytesNat fsz.bytesNat) fty fsz fal
          id kind ba asz aal hasz hflay hprov_f).mp $$ [Hf'] with ⟨_, Hf_p', Hal_f'⟩
      · isplitr; · iexact Hi
        iexact Hf'
      ihave Hal_nat' := (alloc_alive_nat_add id kind asz dq (qp_nat_inv asz.bytesNat hasz)
          fsz.bytesNat (size.bytesNat - fsz.bytesNat)).mpr $$ [Hal_f' Hal_rem]
      · iframe Hal_f' Hal_rem
      have hal_bwd : alloc_alive_nat T id kind asz dq (qp_nat_inv asz.bytesNat hasz)
          (fsz.bytesNat + (size.bytesNat - fsz.bytesNat)) ⊢@{IProp GF}
          alloc_alive (T := T) id kind asz
            (scaleDFrac dq (qpMulNat size.bytesNat hpos (qp_nat_inv_default asz.bytesNat))) := by
        rw [hsum, (alloc_alive_nat_pos (GF := GF) id kind asz dq _ size.bytesNat hpos).to_eq,
            qp_nat_inv_default_pos asz.bytesNat hasz]
      iapply (live_place_pts_to_raw_and_alive env p dq _ unionTy size align hlay_u hpos).mpr
      iexists id, kind, ba, asz, aal
      isplitr; · ipureintro; exact ⟨hprov, hasz⟩
      isplitr; · iexact Hi
      isplitl [Hf_p' Hwand]; · iapply Hwand; iexact Hf_p'
      · iapply hal_bwd; iexact Hal_nat'

/-- Write-accessor for a union field `i` (`(foff, fty)`): updates field `i` to `v'` and
    recombines into `live_place_pts`. -/
theorem live_place_pts_union_field_acc_write (env : GlobalEnv (BasicMem T)) (p : MrPlace)
    (chunkData : List (List ByteVal))
    (fields : List (Offset × Ty)) (chunks : List (Offset × Size)) (size : Size) (align : Align)
    (i : Nat) (foff : Offset) (fty : Ty) (fsz : Size) (fal : Align)
    (hwf : (Ty.Union fields chunks size align).Wf T env.prog)
    (hfield : fields[i]? = some (foff, fty))
    (hflay : fty.layout? T = some (.Sized fsz fal))
    (haligned : fal.isAligned (p.ptr.thin_pointer.addr + foff.bytes) = true) :
    live_place_pts T env p (.own 1) (.Union chunkData) (.Union fields chunks size align) ⊢@{IProp GF}
      live_place_pts_uninit T env (placeOffset p foff) (.own 1) fty ∗
      (∀ v' : MrValue,
        live_place_pts T env (placeOffset p foff) (.own 1) v' fty -∗
        ∃ chunkData' : List (List ByteVal),
          live_place_pts T env p (.own 1) (.Union chunkData') (.Union fields chunks size align)) := by
  let unionTy := Ty.Union fields chunks size align
  have hlay_u : unionTy.layout? T = some (.Sized size align) := rfl
  obtain ⟨_, fsz', fal', hfl', _⟩ := wf_union_field T env.prog fields chunks size align hwf i foff fty hfield
  rw [hflay] at hfl'; cases hfl'
  have hle_sz : fsz.bytesNat ≤ size.bytesNat := by simp only [Size.bytesNat] at *; omega
  have hbase := place_pts_union_field_acc_write (GF := GF) T env p chunkData fields chunks size align
    i foff fty fsz fal hwf hfield hflay haligned
  by_cases hz : size.bytesNat = 0
  · have hfz : fsz.bytesNat = 0 := by omega
    iintro Hlive
    ihave Hpts := (live_place_pts_zst (GF := GF) env p (.own 1) _ unionTy size align hlay_u hz).mp $$ Hlive
    icases hbase $$ Hpts with ⟨Hf, Hwand⟩
    isplitl [Hf]
    · iapply (live_place_pts_uninit_zst (GF := GF) env (placeOffset p foff) (.own 1) fty fsz fal hflay hfz).mpr
      iexact Hf
    · iintro %v' Hf'
      ihave Hf_p' := (live_place_pts_zst (GF := GF) env (placeOffset p foff) (.own 1) v' fty fsz fal hflay hfz).mp $$ Hf'
      icases Hwand $$ %v' Hf_p' with ⟨%cd', Hpts'⟩
      iexists cd'
      iapply (live_place_pts_zst (GF := GF) env p (.own 1) _ unionTy size align hlay_u hz).mpr
      iexact Hpts'
  · have hpos : size.bytesNat > 0 := Nat.pos_of_ne_zero hz
    iintro Hlive
    icases (live_place_pts_to_raw_and_alive env p (.own 1) _ unionTy size align hlay_u hpos).mp $$
        Hlive with ⟨%id, %kind, %ba, %asz, %aal, ⟨%hprov, %hasz⟩, #Hi, Hpts, Hal⟩
    have hprov_f : (placeOffset p foff).ptr.thin_pointer.provenance = some (id, ()) := by
      simpa [placeOffset_provenance] using hprov
    have hsum : fsz.bytesNat + (size.bytesNat - fsz.bytesNat) = size.bytesNat := Nat.add_sub_cancel' hle_sz
    have hal_fwd : alloc_alive (T := T) id kind asz
        (scaleDFrac (.own 1) (qpMulNat size.bytesNat hpos (qp_nat_inv_default asz.bytesNat))) ⊢@{IProp GF}
        alloc_alive_nat T id kind asz (.own 1) (qp_nat_inv asz.bytesNat hasz)
          (fsz.bytesNat + (size.bytesNat - fsz.bytesNat)) := by
      rw [hsum, (alloc_alive_nat_pos (GF := GF) id kind asz (.own 1) _ size.bytesNat hpos).to_eq,
          qp_nat_inv_default_pos asz.bytesNat hasz]
    ihave Hal_nat := hal_fwd $$ Hal
    icases (alloc_alive_nat_add id kind asz (.own 1) (qp_nat_inv asz.bytesNat hasz) fsz.bytesNat
        (size.bytesNat - fsz.bytesNat)).mp $$ Hal_nat with ⟨Hal_f, Hal_rem⟩
    icases hbase $$ Hpts with ⟨Hf_p, Hwand⟩
    isplitl [Hf_p Hal_f]
    · icases (live_place_pts_uninit_iff_place_pts_uninit_and_alive_nat env (placeOffset p foff) (.own 1) fty fsz fal
          id kind ba asz aal hasz hflay hprov_f).mpr $$ [Hf_p Hal_f] with ⟨_, Hf_live⟩
      · isplitr; · iexact Hi
        iframe Hf_p Hal_f
      iexact Hf_live
    · iintro %v' Hf'
      icases (live_place_pts_iff_place_pts_and_alive_nat env (placeOffset p foff) (.own 1) v' fty fsz fal
          id kind ba asz aal hasz hflay hprov_f).mp $$ [Hf'] with ⟨_, Hf_p', Hal_f'⟩
      · isplitr; · iexact Hi
        iexact Hf'
      ihave Hal_nat' := (alloc_alive_nat_add id kind asz (.own 1) (qp_nat_inv asz.bytesNat hasz)
          fsz.bytesNat (size.bytesNat - fsz.bytesNat)).mpr $$ [Hal_f' Hal_rem]
      · iframe Hal_f' Hal_rem
      have hal_bwd : alloc_alive_nat T id kind asz (.own 1) (qp_nat_inv asz.bytesNat hasz)
          (fsz.bytesNat + (size.bytesNat - fsz.bytesNat)) ⊢@{IProp GF}
          alloc_alive (T := T) id kind asz
            (scaleDFrac (.own 1) (qpMulNat size.bytesNat hpos (qp_nat_inv_default asz.bytesNat))) := by
        rw [hsum, (alloc_alive_nat_pos (GF := GF) id kind asz (.own 1) _ size.bytesNat hpos).to_eq,
            qp_nat_inv_default_pos asz.bytesNat hasz]
      icases Hwand $$ %v' Hf_p' with ⟨%cd', Hpts'⟩
      iexists cd'
      iapply (live_place_pts_to_raw_and_alive env p (.own 1) (.Union cd') unionTy size align hlay_u hpos).mpr
      iexists id, kind, ba, asz, aal
      isplitr; · ipureintro; exact ⟨hprov, hasz⟩
      isplitr; · iexact Hi
      isplitl [Hpts']; · iexact Hpts'
      · iapply hal_bwd; iexact Hal_nat'

/-- Full-coverage single-chunk union (`MaybeUninit<T>`) `live_place_pts` ↔ `live_place_pts_raw`. -/
theorem live_place_pts_union_single_chunk_iff_raw (env : GlobalEnv (BasicMem T)) (p : MrPlace) (dq : DFrac)
    (bs : List ByteVal) (fields : List (Offset × Ty)) (size : Size) (align : Align)
    (hwf : (Ty.Union fields [(Size.ZERO, size)] size align).Wf T env.prog) :
    live_place_pts T env p dq (.Union [bs]) (.Union fields [(Size.ZERO, size)] size align) ⊣⊢@{IProp GF}
      live_place_pts_raw T env p dq bs (.Union fields [(Size.ZERO, size)] size align) := by
  let muTy := Ty.Union fields [(Size.ZERO, size)] size align
  have hlay_u : muTy.layout? T = some (.Sized size align) := rfl
  have hbase := place_pts_union_single_chunk_iff_raw (GF := GF) T env p dq bs fields size align hwf
  by_cases hz : size.bytesNat = 0
  · refine (live_place_pts_zst (GF := GF) env p dq _ muTy size align hlay_u hz).trans ?_
    exact hbase.trans (live_place_pts_raw_zst (GF := GF) env p dq bs muTy size align hlay_u hz).symm
  · have hpos : size.bytesNat > 0 := Nat.pos_of_ne_zero hz
    isplit
    · iintro Hlive
      icases (live_place_pts_to_raw_and_alive env p dq _ muTy size align hlay_u hpos).mp $$ Hlive with
        ⟨%id, %kind, %ba, %asz, %aal, %hpa, #Hi, Hpts, Hal⟩
      iapply (live_place_pts_raw_to_raw_and_alive env p dq bs muTy size align hlay_u hpos).mpr
      iexists id, kind, ba, asz, aal
      isplitr; · ipureintro; exact hpa
      isplitr; · iexact Hi
      isplitl [Hpts]; · iapply hbase.mp; iexact Hpts
      · iexact Hal
    · iintro Hraw
      icases (live_place_pts_raw_to_raw_and_alive env p dq bs muTy size align hlay_u hpos).mp $$ Hraw with
        ⟨%id, %kind, %ba, %asz, %aal, %hpa, #Hi, Hraw_p, Hal⟩
      iapply (live_place_pts_to_raw_and_alive env p dq _ muTy size align hlay_u hpos).mpr
      iexists id, kind, ba, asz, aal
      isplitr; · ipureintro; exact hpa
      isplitr; · iexact Hi
      isplitl [Hraw_p]; · iapply hbase.mpr; iexact Hraw_p
      · iexact Hal

/-- `live_place_pts_uninit` of `MaybeUninit<T>` ↔ `∃ bs, live_place_pts (.Union [bs])`. -/
theorem live_place_pts_uninit_union_single_chunk_iff (env : GlobalEnv (BasicMem T)) (p : MrPlace) (dq : DFrac)
    (fields : List (Offset × Ty)) (size : Size) (align : Align)
    (hwf : (Ty.Union fields [(Size.ZERO, size)] size align).Wf T env.prog) :
    live_place_pts_uninit T env p dq (.Union fields [(Size.ZERO, size)] size align) ⊣⊢@{IProp GF}
      ∃ bs : List ByteVal,
        live_place_pts T env p dq (.Union [bs]) (.Union fields [(Size.ZERO, size)] size align) := by
  unfold live_place_pts_uninit
  isplit <;> iintro ⟨%bs, H⟩ <;> iexists bs
  · iapply (live_place_pts_union_single_chunk_iff_raw env p dq bs fields size align hwf).mpr; iexact H
  · iapply (live_place_pts_union_single_chunk_iff_raw env p dq bs fields size align hwf).mp; iexact H

/-- Cast `live_place_pts_raw` between two types with the same size and aligned destination. -/
theorem live_place_pts_raw_cast_ty (env : GlobalEnv (BasicMem T)) (p : MrPlace) (dq : DFrac)
    (bs : List ByteVal) (ty1 ty2 : Ty) (sz : Size) (al1 al2 : Align)
    (hlay1 : ty1.layout? T = some (.Sized sz al1))
    (hlay2 : ty2.layout? T = some (.Sized sz al2))
    (hal2 : al2.isAligned p.ptr.thin_pointer.addr = true) :
    live_place_pts_raw T env p dq bs ty1 ⊢@{IProp GF} live_place_pts_raw T env p dq bs ty2 := by
  unfold live_place_pts_raw
  iintro ⟨%id, %kind, %ba, %asz, %aal, %off, %sz1, %al1', %hp, #Hi, Hsl⟩
  have hl1 := hp.2.2.2.1; rw [hlay1] at hl1; cases hl1
  iexists id, kind, ba, asz, aal, off, sz, al2
  isplitr
  · ipureintro
    exact ⟨hp.1, hp.2.1, hp.2.2.1, hlay2, Ty.layout_eq_ret_of_layout? T ty2 (.Sized sz al2) hlay2, hal2, hp.2.2.2.2.2.2⟩
  isplitr; · iexact Hi
  iexact Hsl

/-- Cast `live_place_pts_uninit` between two types with the same size and aligned destination. -/
theorem live_place_pts_uninit_cast_ty (env : GlobalEnv (BasicMem T)) (p : MrPlace) (dq : DFrac)
    (ty1 ty2 : Ty) (sz : Size) (al1 al2 : Align)
    (hlay1 : ty1.layout? T = some (.Sized sz al1))
    (hlay2 : ty2.layout? T = some (.Sized sz al2))
    (hal2 : al2.isAligned p.ptr.thin_pointer.addr = true) :
    live_place_pts_uninit T env p dq ty1 ⊢@{IProp GF} live_place_pts_uninit T env p dq ty2 := by
  unfold live_place_pts_uninit
  iintro ⟨%bs, Hraw⟩
  iexists bs
  iapply (live_place_pts_raw_cast_ty env p dq bs ty1 ty2 sz al1 al2 hlay1 hlay2 hal2)
  iexact Hraw

/-- Cast `live_place_pts_uninit` between two types with identical `layout?` and `layout`. -/
theorem live_place_pts_uninit_cast_layout (env : GlobalEnv (BasicMem T)) (p : MrPlace) (dq : DFrac)
    (ty1 ty2 : Ty)
    (hlay? : ty1.layout? T = ty2.layout? T)
    (hlay : ty1.layout T = ty2.layout T) :
    live_place_pts_uninit T env p dq ty1 ⊢@{IProp GF} live_place_pts_uninit T env p dq ty2 := by
  unfold live_place_pts_uninit live_place_pts_raw
  iintro ⟨%bs, %id, %kind, %ba, %asz, %aal, %off, %sz, %al,
    ⟨%h1, %h2, %h3, %h4, %h5, %h6, %h7⟩, Hinfo, Hsl⟩
  iexists bs, id, kind, ba, asz, aal, off, sz, al
  isplitr [Hinfo Hsl]
  · ipureintro; exact ⟨h1, h2, h3, hlay?.symm.trans h4, hlay.symm.trans h5, h6, h7⟩
  · iframe Hinfo Hsl

/-- Convert `live_place_pts` of payload `v : fty` into `live_place_pts` of `MaybeUninit<fty>`,
    also preserving `val_valid T env v fty`. -/
theorem live_place_pts_maybeUninit_of_field_valid (env : GlobalEnv (BasicMem T)) (p : MrPlace) (dq : DFrac)
    (v : MrValue) (fty : Ty) (fal : Align) (fields : List (Offset × Ty)) (size : Size) (align : Align)
    (hwf : (Ty.Union fields [(Size.ZERO, size)] size align).Wf T env.prog)
    (hflay : fty.layout? T = some (.Sized size fal))
    (hal : align.isAligned p.ptr.thin_pointer.addr = true) :
    live_place_pts T env p dq v fty ⊢@{IProp GF}
      ∃ bs : List ByteVal, ⌜OptionT.run (fty.decode T bs) = ITree.ret (some v)⌝ ∗
        live_place_pts T env p dq (.Union [bs]) (.Union fields [(Size.ZERO, size)] size align) ∗
        val_valid T env v fty := by
  iintro Hpts
  iunfold live_place_pts at Hpts
  icases Hpts with ⟨%bs, %hdec, Hraw, Hv⟩
  iexists bs; isplitr; · ipureintro; exact hdec
  isplitl [Hraw]
  · iapply (live_place_pts_union_single_chunk_iff_raw env p dq bs fields size align hwf).mpr
    iapply (live_place_pts_raw_cast_ty env p dq bs fty (.Union fields [(Size.ZERO, size)] size align)
      size fal align hflay rfl hal)
    iexact Hraw
  · iexact Hv

/-- Convert `live_place_pts` of payload `v : fty` into `live_place_pts` of `MaybeUninit<fty>`. -/
theorem live_place_pts_maybeUninit_of_field (env : GlobalEnv (BasicMem T)) (p : MrPlace) (dq : DFrac)
    (v : MrValue) (fty : Ty) (fal : Align) (fields : List (Offset × Ty)) (size : Size) (align : Align)
    (hwf : (Ty.Union fields [(Size.ZERO, size)] size align).Wf T env.prog)
    (hflay : fty.layout? T = some (.Sized size fal))
    (hal : align.isAligned p.ptr.thin_pointer.addr = true) :
    live_place_pts T env p dq v fty ⊢@{IProp GF}
      ∃ bs : List ByteVal, ⌜OptionT.run (fty.decode T bs) = ITree.ret (some v)⌝ ∗
        live_place_pts T env p dq (.Union [bs]) (.Union fields [(Size.ZERO, size)] size align) := by
  iintro Hpts
  icases (live_place_pts_maybeUninit_of_field_valid env p dq v fty fal fields size align hwf hflay hal) $$
      Hpts with ⟨%bs, %hdec, Hmu, _⟩
  iexists bs; isplitr; · ipureintro; exact hdec
  iexact Hmu

/-- Convert `live_place_pts` of `MaybeUninit` back into `live_place_pts` of `fty`. -/
theorem live_place_pts_maybeUninit_to_field (env : GlobalEnv (BasicMem T)) (p : MrPlace) (dq : DFrac)
    (bs : List ByteVal) (v : MrValue) (fty : Ty) (fal : Align)
    (fields : List (Offset × Ty)) (size : Size) (align : Align)
    (hwf : (Ty.Union fields [(Size.ZERO, size)] size align).Wf T env.prog)
    (hflay : fty.layout? T = some (.Sized size fal))
    (hfal : fal.isAligned p.ptr.thin_pointer.addr = true)
    (hdec : OptionT.run (fty.decode T bs) = ITree.ret (some v)) :
    live_place_pts T env p dq (.Union [bs]) (.Union fields [(Size.ZERO, size)] size align) ∗
      val_valid T env v fty ⊢@{IProp GF}
      live_place_pts T env p dq v fty := by
  iintro ⟨Hpts, Hv⟩
  ihave Hraw := (live_place_pts_union_single_chunk_iff_raw env p dq bs fields size align hwf).mp $$ Hpts
  unfold live_place_pts
  iexists bs; isplitr; · ipureintro; exact hdec
  isplitl [Hraw]
  · iapply (live_place_pts_raw_cast_ty env p dq bs (.Union fields [(Size.ZERO, size)] size align) fty
      size align fal rfl hflay hfal)
    iexact Hraw
  · iexact Hv

/-- Convert `live_place_pts_uninit` of `MaybeUninit` into `live_place_pts_uninit` of `fty`. -/
theorem live_place_pts_maybeUninit_to_uninit_field (env : GlobalEnv (BasicMem T)) (p : MrPlace) (dq : DFrac)
    (fty : Ty) (fal : Align) (fields : List (Offset × Ty)) (size : Size) (align : Align)
    (hflay : fty.layout? T = some (.Sized size fal))
    (hfal : fal.isAligned p.ptr.thin_pointer.addr = true) :
    live_place_pts_uninit T env p dq (.Union fields [(Size.ZERO, size)] size align) ⊢@{IProp GF}
      live_place_pts_uninit T env p dq fty := by
  unfold live_place_pts_uninit
  iintro ⟨%bs, Hraw⟩
  iexists bs
  iapply (live_place_pts_raw_cast_ty env p dq bs (.Union fields [(Size.ZERO, size)] size align) fty
    size align fal rfl hflay hfal)
  iexact Hraw

/-! ### Part 4B: Enum Algebra -/

/-- Live tagger byte-slice ownership: identical to `tagger_slices` but using `live_slice_pts`. -/
def live_tagger_slices (T : Type) [Target T] {GF : BundledGFunctors} [G : BasicMemGS T GF]
    (id : AllocId) (off : Offset) (dq : DFrac)
    (tagger : SpecMap Offset (IntType × Int)) : IProp GF :=
  [∗list] e ∈ tagger.entries,
    iprop(∃ tb : List ByteVal,
      ⌜encodeIntBytes T e.2.1 (Prov := BasicProvenance Unit) e.2.2 = ITree.ret tb⌝ ∗
      live_slice_pts (T := T) id ⟨off.bytesNat + e.1.bytesNat⟩ dq tb)

instance instTimelessLiveTaggerSlices (id : AllocId) (off : Offset) (dq : DFrac)
    (tagger : SpecMap Offset (IntType × Int)) :
    Timeless (PROP := IProp GF) (live_tagger_slices T id off dq tagger) := by
  unfold live_tagger_slices; infer_instance

instance instPersistentLiveTaggerSlices (id : AllocId) (off : Offset)
    (tagger : SpecMap Offset (IntType × Int)) :
    Persistent (PROP := IProp GF) (live_tagger_slices T id off .discard tagger) := by
  unfold live_tagger_slices; infer_instance

private theorem bigSepL_live_subslice_iff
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
  | iv :: ivs, hfit => by
    have hsub_len : (subsliceBytes bs iv.1.bytesNat iv.2.bytesNat).length = iv.2.bytesNat :=
      subsliceBytes_length bs iv.1.bytesNat iv.2.bytesNat (hfit iv (by simp))
    have hiff := live_slice_pts_iff_raw_and_alive_nat (GF := GF) id ⟨off.bytesNat + iv.1.bytesNat⟩ dq
      kind ba asz aal hasz (subsliceBytes bs iv.1.bytesNat iv.2.bytesNat)
    have ih := bigSepL_live_subslice_iff id off dq kind ba asz aal hasz bs ivs
      (fun x hx => hfit x (List.mem_cons_of_mem _ hx))
    isplit
    · iintro ⟨#Hi, Hlist⟩
      icases BigSepL.bigSepL_cons.mp $$ Hlist with ⟨H0, Hrest⟩
      icases hiff.mp $$ [H0] with ⟨_, H0_raw, Hal0⟩
      · isplitr; · iexact Hi
        iexact H0
      icases ih.mp $$ [Hrest] with ⟨_, Hrest_raw, Hal_rest⟩
      · isplitr; · iexact Hi
        iexact Hrest
      isplitr; · iexact Hi
      isplitl [H0_raw Hrest_raw]
      · iapply BigSepL.bigSepL_cons.mpr; iframe H0_raw Hrest_raw
      · iapply BigSepL.bigSepL_cons.mpr
        isplitl [Hal0]; · rw [hsub_len]; iexact Hal0
        · iexact Hal_rest
    · iintro ⟨#Hi, Hlist, Hal⟩
      icases BigSepL.bigSepL_cons.mp $$ Hlist with ⟨H0_raw, Hrest_raw⟩
      icases BigSepL.bigSepL_cons.mp $$ Hal with ⟨Hal0, Hal_rest⟩
      icases hiff.mpr $$ [H0_raw Hal0] with ⟨_, H0⟩
      · isplitr; · iexact Hi
        isplitl [H0_raw]; · iexact H0_raw
        · rw [hsub_len]; iexact Hal0
      icases ih.mpr $$ [Hrest_raw Hal_rest] with ⟨_, Hrest⟩
      · isplitr; · iexact Hi
        iframe Hrest_raw Hal_rest
      isplitr; · iexact Hi
      iapply BigSepL.bigSepL_cons.mpr; iframe H0 Hrest

private theorem bigSepL_live_tagger_subslice_iff
    (id : AllocId) (off : Offset) (dq : DFrac)
    (kind : AllocationKind) (ba : Address) (asz : Size) (aal : Align)
    (hasz : asz.bytesNat > 0) (bs : List ByteVal) :
    ∀ (es : List (Offset × (IntType × Int))),
      (∀ e ∈ es, e.1.raw + e.2.1.size.raw ≤ bs.length) →
      alloc_info (T := T) id kind ba asz aal ∗
        ([∗list] e ∈ es,
          live_slice_pts (T := T) id ⟨off.bytesNat + e.1.bytesNat⟩ dq
            (subsliceBytes bs e.1.bytesNat e.2.1.size.bytesNat)) ⊣⊢@{IProp GF}
      alloc_info (T := T) id kind ba asz aal ∗
        ([∗list] e ∈ es,
          alloc_slice_pts (T := T) id ⟨off.bytesNat + e.1.bytesNat⟩ dq
            (subsliceBytes bs e.1.bytesNat e.2.1.size.bytesNat)) ∗
        ([∗list] e ∈ es, alloc_alive_nat T id kind asz dq (qp_nat_inv asz.bytesNat hasz) e.2.1.size.bytesNat)
  | [], _ => by
    isplit <;> iintro ⟨#Hi, _⟩
    · isplitr; · iexact Hi
      isplitr <;> (iapply (BigSepL.bigSepL_nil (PROP := IProp GF)).mpr; itrivial)
    · isplitr; · iexact Hi
      iapply (BigSepL.bigSepL_nil (PROP := IProp GF)).mpr; itrivial
  | e :: es, hfit => by
    have hsub_len : (subsliceBytes bs e.1.bytesNat e.2.1.size.bytesNat).length = e.2.1.size.bytesNat :=
      subsliceBytes_length bs e.1.bytesNat e.2.1.size.bytesNat (hfit e (by simp))
    have hiff := live_slice_pts_iff_raw_and_alive_nat (GF := GF) id ⟨off.bytesNat + e.1.bytesNat⟩ dq
      kind ba asz aal hasz (subsliceBytes bs e.1.bytesNat e.2.1.size.bytesNat)
    have ih := bigSepL_live_tagger_subslice_iff id off dq kind ba asz aal hasz bs es
      (fun x hx => hfit x (List.mem_cons_of_mem _ hx))
    isplit
    · iintro ⟨#Hi, Hlist⟩
      icases BigSepL.bigSepL_cons.mp $$ Hlist with ⟨H0, Hrest⟩
      icases hiff.mp $$ [H0] with ⟨_, H0_raw, Hal0⟩
      · isplitr; · iexact Hi
        iexact H0
      icases ih.mp $$ [Hrest] with ⟨_, Hrest_raw, Hal_rest⟩
      · isplitr; · iexact Hi
        iexact Hrest
      isplitr; · iexact Hi
      isplitl [H0_raw Hrest_raw]
      · iapply BigSepL.bigSepL_cons.mpr; iframe H0_raw Hrest_raw
      · iapply BigSepL.bigSepL_cons.mpr
        isplitl [Hal0]; · rw [hsub_len]; iexact Hal0
        · iexact Hal_rest
    · iintro ⟨#Hi, Hlist, Hal⟩
      icases BigSepL.bigSepL_cons.mp $$ Hlist with ⟨H0_raw, Hrest_raw⟩
      icases BigSepL.bigSepL_cons.mp $$ Hal with ⟨Hal0, Hal_rest⟩
      icases hiff.mpr $$ [H0_raw Hal0] with ⟨_, H0⟩
      · isplitr; · iexact Hi
        isplitl [H0_raw]; · iexact H0_raw
        · rw [hsub_len]; iexact Hal0
      icases ih.mpr $$ [Hrest_raw Hal_rest] with ⟨_, Hrest⟩
      · isplitr; · iexact Hi
        iframe Hrest_raw Hal_rest
      isplitr; · iexact Hi
      iapply BigSepL.bigSepL_cons.mpr; iframe H0 Hrest

private theorem bigSepL_live_tagger_slices_iff
    (id : AllocId) (off : Offset) (dq : DFrac)
    (kind : AllocationKind) (ba : Address) (asz : Size) (aal : Align)
    (hasz : asz.bytesNat > 0) :
    ∀ (es : List (Offset × (IntType × Int))),
      alloc_info (T := T) id kind ba asz aal ∗
        live_tagger_slices T id off dq ⟨es⟩ ⊣⊢@{IProp GF}
      alloc_info (T := T) id kind ba asz aal ∗
        tagger_slices T id off dq ⟨es⟩ ∗
        ([∗list] e ∈ es, alloc_alive_nat T id kind asz dq (qp_nat_inv asz.bytesNat hasz) e.2.1.size.bytesNat)
  | [] => by
    unfold live_tagger_slices tagger_slices
    isplit <;> iintro ⟨#Hi, _⟩
    · isplitr; · iexact Hi
      isplitr <;> (iapply (BigSepL.bigSepL_nil (PROP := IProp GF)).mpr; itrivial)
    · isplitr; · iexact Hi
      iapply (BigSepL.bigSepL_nil (PROP := IProp GF)).mpr; itrivial
  | e :: es => by
    have ih := bigSepL_live_tagger_slices_iff id off dq kind ba asz aal hasz es
    isplit
    · iintro ⟨#Hi, Hlist⟩
      iunfold live_tagger_slices at Hlist
      icases BigSepL.bigSepL_cons.mp $$ Hlist with ⟨⟨%tb, %henc, Hsl⟩, Hrest⟩
      have hlen := encodeIntBytes_ret_length (T := T) e.2.1 e.2.2 tb henc
      icases (live_slice_pts_iff_raw_and_alive_nat id ⟨off.bytesNat + e.1.bytesNat⟩ dq
          kind ba asz aal hasz tb).mp $$ [Hsl] with ⟨_, Hsl_raw, Hal0⟩
      · isplitr; · iexact Hi
        iexact Hsl
      icases ih.mp $$ [Hrest] with ⟨_, Hrest_raw, Hal_rest⟩
      · isplitr; · iexact Hi
        iunfold live_tagger_slices; iexact Hrest
      isplitr; · iexact Hi
      isplitl [Hsl_raw Hrest_raw]
      · iunfold tagger_slices; iapply BigSepL.bigSepL_cons.mpr
        isplitl [Hsl_raw]
        · iexists tb; isplitr; · ipureintro; exact henc
          iexact Hsl_raw
        · iunfold tagger_slices at Hrest_raw; iexact Hrest_raw
      · iapply BigSepL.bigSepL_cons.mpr
        isplitl [Hal0]; · rw [hlen]; iexact Hal0
        · iexact Hal_rest
    · iintro ⟨#Hi, Hlist, Hal⟩
      iunfold tagger_slices at Hlist
      icases BigSepL.bigSepL_cons.mp $$ Hlist with ⟨⟨%tb, %henc, Hsl_raw⟩, Hrest_raw⟩
      icases BigSepL.bigSepL_cons.mp $$ Hal with ⟨Hal0, Hal_rest⟩
      have hlen := encodeIntBytes_ret_length (T := T) e.2.1 e.2.2 tb henc
      icases (live_slice_pts_iff_raw_and_alive_nat id ⟨off.bytesNat + e.1.bytesNat⟩ dq
          kind ba asz aal hasz tb).mpr $$ [Hsl_raw Hal0] with ⟨_, Hsl⟩
      · isplitr; · iexact Hi
        isplitl [Hsl_raw]; · iexact Hsl_raw
        · rw [hlen]; iexact Hal0
      icases ih.mpr $$ [Hrest_raw Hal_rest] with ⟨_, Hrest⟩
      · isplitr; · iexact Hi
        isplitl [Hrest_raw]; · iunfold tagger_slices; iexact Hrest_raw
        · iexact Hal_rest
      isplitr; · iexact Hi
      iunfold live_tagger_slices; iapply BigSepL.bigSepL_cons.mpr
      isplitl [Hsl]
      · iexists tb; isplitr; · ipureintro; exact henc
        iexact Hsl
      · iunfold live_tagger_slices at Hrest; iexact Hrest

private theorem live_tagger_entries_extract_hasz
    (id : AllocId) (off : Offset) (dq : DFrac)
    (kind : AllocationKind) (ba : Address) (asz : Size) (aal : Align) :
    ∀ (es : List (Offset × (IntType × Int))),
      0 < (es.map (fun e => e.2.1.size.bytesNat)).sum →
      alloc_info (T := T) id kind ba asz aal ∗ live_tagger_slices T id off dq ⟨es⟩ ⊢@{IProp GF}
        ⌜asz.bytesNat > 0⌝ ∗ live_tagger_slices T id off dq ⟨es⟩
  | [], hsum => by simp at hsum
  | e :: es, hsum => by
    by_cases he0 : e.2.1.size.bytesNat > 0
    · iintro ⟨#Hi, Hlist⟩
      iunfold live_tagger_slices at Hlist
      icases BigSepL.bigSepL_cons.mp $$ Hlist with ⟨⟨%tb, %henc, Hsl⟩, Hrest⟩
      have hlen : tb.length > 0 := (encodeIntBytes_ret_length (T := T) e.2.1 e.2.2 tb henc).symm ▸ he0
      icases (live_slice_pts_to_raw_and_alive id ⟨off.bytesNat + e.1.bytesNat⟩ dq tb hlen).mp $$ Hsl with
        ⟨%k', %ba', %asz', %aal', %hasz', #Hi', Hraw, Hal⟩
      ihave %heq := alloc_info_agree (T := T) id kind k' ba ba' asz asz' aal aal' $$ Hi Hi'
      obtain ⟨rfl, rfl, rfl, rfl⟩ := heq
      isplitr; · ipureintro; exact hasz'
      iunfold live_tagger_slices; iapply BigSepL.bigSepL_cons.mpr
      isplitr [Hrest]
      · iexists tb; isplitr; · ipureintro; exact henc
        iapply (live_slice_pts_to_raw_and_alive id ⟨off.bytesNat + e.1.bytesNat⟩ dq tb hlen).mpr
        iexists kind, ba, asz, aal; isplitr; · ipureintro; exact hasz'
        iframe Hi Hraw Hal
      · iexact Hrest
    · have he0' : e.2.1.size.bytesNat = 0 := by omega
      have hsum' : 0 < (es.map (fun x => x.2.1.size.bytesNat)).sum := by
        simp only [List.map_cons, List.sum_cons, he0'] at hsum; omega
      have ih := live_tagger_entries_extract_hasz id off dq kind ba asz aal es hsum'
      iintro ⟨#Hi, Hlist⟩
      iunfold live_tagger_slices at Hlist
      icases BigSepL.bigSepL_cons.mp $$ Hlist with ⟨H0, Hrest⟩
      icases ih $$ [Hrest] with ⟨%hasz', Hrest'⟩
      · isplitr; · iexact Hi
        iunfold live_tagger_slices; iexact Hrest
      isplitr; · ipureintro; exact hasz'
      iunfold live_tagger_slices; iapply BigSepL.bigSepL_cons.mpr
      isplitl [H0]; · iexact H0
      · iunfold live_tagger_slices at Hrest'; iexact Hrest'

omit [Target T] in
private theorem live_subslice_gaps_extract_hasz
    (id : AllocId) (off : Offset) (dq : DFrac)
    (kind : AllocationKind) (ba : Address) (asz : Size) (aal : Align)
    (bs : List ByteVal) :
    ∀ (gs : List (Offset × Size)),
      (∀ g ∈ gs, g.1.raw + g.2.raw ≤ bs.length) →
      0 < (gs.map (fun g => g.2.bytesNat)).sum →
      alloc_info (T := T) id kind ba asz aal ∗
        ([∗list] g ∈ gs, live_slice_pts (T := T) id ⟨off.bytesNat + g.1.bytesNat⟩ dq
          (subsliceBytes bs g.1.bytesNat g.2.bytesNat)) ⊢@{IProp GF}
      ⌜asz.bytesNat > 0⌝ ∗
        ([∗list] g ∈ gs, live_slice_pts (T := T) id ⟨off.bytesNat + g.1.bytesNat⟩ dq
          (subsliceBytes bs g.1.bytesNat g.2.bytesNat))
  | [], _, hsum => by simp at hsum
  | g :: gs, hfit, hsum => by
    have hsub_len : (subsliceBytes bs g.1.bytesNat g.2.bytesNat).length = g.2.bytesNat :=
      subsliceBytes_length bs g.1.bytesNat g.2.bytesNat (hfit g (by simp))
    by_cases hg0 : g.2.bytesNat > 0
    · have hpos : (subsliceBytes bs g.1.bytesNat g.2.bytesNat).length > 0 := by rw [hsub_len]; exact hg0
      iintro ⟨#Hi, Hlist⟩
      icases BigSepL.bigSepL_cons.mp $$ Hlist with ⟨Hg, Hrest⟩
      icases (live_slice_pts_to_raw_and_alive id ⟨off.bytesNat + g.1.bytesNat⟩ dq _ hpos).mp $$ Hg with
        ⟨%k', %ba', %asz', %aal', %hasz', #Hi', Hraw, Hal⟩
      ihave %heq := alloc_info_agree (T := T) id kind k' ba ba' asz asz' aal aal' $$ Hi Hi'
      obtain ⟨rfl, rfl, rfl, rfl⟩ := heq
      isplitr; · ipureintro; exact hasz'
      iapply BigSepL.bigSepL_cons.mpr
      isplitr [Hrest]
      · iapply (live_slice_pts_to_raw_and_alive id ⟨off.bytesNat + g.1.bytesNat⟩ dq _ hpos).mpr
        iexists kind, ba, asz, aal; isplitr; · ipureintro; exact hasz'
        iframe Hi Hraw Hal
      · iexact Hrest
    · have hg0' : g.2.bytesNat = 0 := by omega
      have hsum' : 0 < (gs.map (fun x => x.2.bytesNat)).sum := by
        simp only [List.map_cons, List.sum_cons, hg0'] at hsum; omega
      have ih := live_subslice_gaps_extract_hasz id off dq kind ba asz aal bs gs
        (fun x hx => hfit x (List.mem_cons_of_mem _ hx)) hsum'
      iintro ⟨#Hi, Hlist⟩
      icases BigSepL.bigSepL_cons.mp $$ Hlist with ⟨Hg, Hrest⟩
      icases ih $$ [Hrest] with ⟨%hasz', Hrest'⟩
      · isplitr; · iexact Hi
        iexact Hrest
      isplitr; · ipureintro; exact hasz'
      iapply BigSepL.bigSepL_cons.mpr; iframe Hg Hrest'

/-- Galois-connection splitting of `live_place_pts` of an enum variant into tagger `live_slice_pts`
    plus payload `complementGaps` `live_slice_pts`, with a wand allowing payload mutation while
    preserving the discriminant. -/
theorem live_place_pts_enum_to_raw_tagger (env : GlobalEnv (BasicMem T)) (p : MrPlace) (dq : DFrac)
    (d : Int) (data : MrValue)
    (variants : SpecMap Int Variant) (dt : IntType) (disc : Discriminator)
    (size : Size) (align : Align) (var : Variant)
    (hwf : (Ty.Enum variants dt disc size align).Wf T env.prog)
    (hget : variants.get d = some var) :
    live_place_pts T env p dq (.Variant d data) (.Enum variants dt disc size align) ⊢@{IProp GF}
      ∃ id off bs var_al,
        ⌜var.ty.layout? T = some (.Sized size var_al) ∧
          var_al ≤ align ∧
          bs.length = size.bytesNat ∧
          decodeDiscriminant T (fun offset sz => SpecList.subsliceWithLengthM bs offset.bytes sz.bytes) disc =
            ITree.ret (some d) ∧
          OptionT.run (var.ty.decode T bs) = ITree.ret (some data) ∧
          (∀ e ∈ var.tagger.entries, 0 < e.2.1.size.raw →
            BytesSatisfyKey T bs (e.1, e.2.1.size) (toUnsignedIvs e.2.1 [(e.2.2, e.2.2 + 1)]))⌝ ∗
        place_meta T p (.Enum variants dt disc size align) id off ∗
        val_valid T env data var.ty ∗
        ([∗list] e ∈ var.tagger.entries,
          live_slice_pts (T := T) id ⟨off.bytesNat + e.1.bytesNat⟩ dq
            (subsliceBytes bs e.1.bytesNat e.2.1.size.bytesNat)) ∗
        ([∗list] g ∈ complementGaps size (taggerIntervals var.tagger),
          live_slice_pts (T := T) id ⟨off.bytesNat + g.1.bytesNat⟩ dq
            (subsliceBytes bs g.1.bytesNat g.2.bytesNat)) ∗
        (∀ data' bs',
          ⌜bs'.length = size.bytesNat ∧
            OptionT.run (var.ty.decode T bs') = ITree.ret (some data')⌝ -∗
          val_valid T env data' var.ty -∗
          ([∗list] e ∈ var.tagger.entries,
            live_slice_pts (T := T) id ⟨off.bytesNat + e.1.bytesNat⟩ dq
              (subsliceBytes bs e.1.bytesNat e.2.1.size.bytesNat)) -∗
          ([∗list] g ∈ complementGaps size (taggerIntervals var.tagger),
            live_slice_pts (T := T) id ⟨off.bytesNat + g.1.bytesNat⟩ dq
              (subsliceBytes bs' g.1.bytesNat g.2.bytesNat)) -∗
          live_place_pts T env p dq (.Variant d data') (.Enum variants dt disc size align)) := by
  let enumTy := Ty.Enum variants dt disc size align
  have hlay_e : enumTy.layout? T = some (.Sized size align) := rfl
  obtain ⟨_, _, _, _, htag, hbounds, hpw_sym⟩ :=
    enum_variant_wf_props T env.prog variants dt disc size align hwf d var hget
  have hbase := place_pts_enum_to_raw_tagger (GF := GF) T env p dq d data variants dt disc size align var hwf hget
  have ht_iv_map : (var.tagger.entries.map (fun e => e.2.1.size.bytesNat)).sum =
      ((taggerIntervals var.tagger).map (fun iv => iv.2.bytesNat)).sum := by
    simp only [taggerIntervals, List.map_map]; rfl
  by_cases hz : size.bytesNat = 0
  · have htag_nil : var.tagger.entries = [] := by
      cases he : var.tagger.entries with
      | nil => rfl
      | cons e _ =>
        have ht := htag e (by rw [he]; simp)
        have : size.raw = 0 := hz; omega
    have hg0 : ∀ g ∈ complementGaps size (taggerIntervals var.tagger), g.2.bytesNat = 0 := by
      intro g hg
      have hgb := complementGaps_mem_bounded size (taggerIntervals var.tagger) hbounds hpw_sym g hg
      simp only [Size.bytesNat] at hz ⊢; omega
    iintro Hlive
    ihave Hpts := (live_place_pts_zst (GF := GF) env p dq _ enumTy size align hlay_e hz).mp $$ Hlive
    icases hbase $$ Hpts with ⟨%id, %off, %bs, %var_al, %hp, #Hm, #Hval, Htags, Hgaps, Hwand⟩
    iexists id, off, bs, var_al
    isplitr; · ipureintro; exact hp
    isplitr; · iexact Hm
    isplitr; · iexact Hval
    have hg_zero : ∀ b' : List ByteVal,
        ([∗list] g ∈ complementGaps size (taggerIntervals var.tagger),
          alloc_slice_pts (T := T) id ⟨off.bytesNat + g.1.bytesNat⟩ dq
            (subsliceBytes b' g.1.bytesNat g.2.bytesNat)) ⊣⊢@{IProp GF}
        ([∗list] g ∈ complementGaps size (taggerIntervals var.tagger),
          live_slice_pts (T := T) id ⟨off.bytesNat + g.1.bytesNat⟩ dq
            (subsliceBytes b' g.1.bytesNat g.2.bytesNat)) := by
      intro b'
      have hgz : ∀ gs : List (Offset × Size), (∀ g ∈ gs, g.2.bytesNat = 0) →
          ([∗list] g ∈ gs, alloc_slice_pts (T := T) id ⟨off.bytesNat + g.1.bytesNat⟩ dq
            (subsliceBytes b' g.1.bytesNat g.2.bytesNat)) ⊣⊢@{IProp GF}
          ([∗list] g ∈ gs, live_slice_pts (T := T) id ⟨off.bytesNat + g.1.bytesNat⟩ dq
            (subsliceBytes b' g.1.bytesNat g.2.bytesNat)) := by
        intro gs hgs; induction gs with
        | nil => exact (BigSepL.bigSepL_nil (PROP := IProp GF)).trans (BigSepL.bigSepL_nil (PROP := IProp GF)).symm
        | cons g gs ih =>
          have h0 := hgs g (by simp)
          have hnil : subsliceBytes b' g.1.bytesNat g.2.bytesNat = [] := by
            simp only [subsliceBytes, h0, List.take_zero]
          isplit <;> iintro H <;> icases BigSepL.bigSepL_cons.mp $$ H with ⟨H0, Hrest⟩ <;>
            iapply BigSepL.bigSepL_cons.mpr
          · isplitl [H0]
            · rw [hnil]; iapply (live_slice_pts_nil id ⟨off.bytesNat + g.1.bytesNat⟩ dq).mpr; itrivial
            · iapply (ih (fun x hx => hgs x (List.mem_cons_of_mem _ hx))).mp; iexact Hrest
          · isplitl [H0]
            · have hnil_iff := live_slice_pts_nil (GF := GF) id ⟨off.bytesNat + g.1.bytesNat⟩ dq
              rw [← hnil] at hnil_iff
              ihave _ := hnil_iff.mp $$ H0
              rw [hnil]; unfold alloc_slice_pts; itrivial
            · iapply (ih (fun x hx => hgs x (List.mem_cons_of_mem _ hx))).mpr; iexact Hrest
      exact hgz (complementGaps size (taggerIntervals var.tagger)) hg0
    isplitl [Htags]
    · rw [htag_nil]; iapply (BigSepL.bigSepL_nil (PROP := IProp GF)).mpr; itrivial
    isplitl [Hgaps]
    · iapply (hg_zero bs).mp; iexact Hgaps
    · iintro %data' %bs' %hp' Hval' Htags' Hgaps'
      iapply (live_place_pts_zst (GF := GF) env p dq _ enumTy size align hlay_e hz).mpr
      iapply Hwand $$ %data' %bs' %hp' Hval'
      · rw [htag_nil]; iapply (BigSepL.bigSepL_nil (PROP := IProp GF)).mpr; itrivial
      · iapply (hg_zero bs').mpr; iexact Hgaps'
  · have hpos : size.bytesNat > 0 := Nat.pos_of_ne_zero hz
    have hsum_all : (var.tagger.entries.map (fun e => e.2.1.size.bytesNat)).sum +
        ((complementGaps size (taggerIntervals var.tagger)).map (fun g => g.2.bytesNat)).sum = size.bytesNat := by
      rw [ht_iv_map]; exact complementGaps_sum size (taggerIntervals var.tagger) hbounds hpw_sym
    iintro Hlive
    icases (live_place_pts_to_raw_and_alive env p dq (.Variant d data) enumTy size align hlay_e hpos).mp $$
        Hlive with ⟨%id, %kind, %ba, %asz, %aal, ⟨%hprov, %hasz⟩, #Hi, Hpts, Hal⟩
    icases hbase $$ Hpts with ⟨%id', %off, %bs, %var_al, %hp, #Hm, #Hval, Htags, Hgaps, Hwand⟩
    icases place_meta_unpack_info p enumTy id' off $$ Hm with ⟨⟨%k', %ba', %asz', %aal', %hprov', #Hi'⟩, _⟩
    have hid : id = id' := by rw [hprov] at hprov'; cases hprov'; rfl
    subst hid
    ihave %heq := alloc_info_agree (T := T) id kind k' ba ba' asz asz' aal aal' $$ Hi Hi'
    obtain ⟨hk, hba, hsz, hal⟩ := heq; subst k'; subst ba'; subst asz'; subst aal'
    have hfit_tag : ∀ e ∈ var.tagger.entries, e.1.raw + e.2.1.size.raw ≤ bs.length := by
      intro e he; rw [hp.2.2.1]; exact (htag e he).2.2
    have hfit_gap : ∀ b' : List ByteVal, b'.length = size.bytesNat →
        ∀ g ∈ complementGaps size (taggerIntervals var.tagger), g.1.raw + g.2.raw ≤ b'.length := by
      intro b' hb' g hg
      have hgb := complementGaps_mem_bounded size (taggerIntervals var.tagger) hbounds hpw_sym g hg
      rw [hb']; exact hgb.1
    have hal_fwd : alloc_alive (T := T) id kind asz
        (scaleDFrac dq (qpMulNat size.bytesNat hpos (qp_nat_inv_default asz.bytesNat))) ⊢@{IProp GF}
        alloc_alive_nat T id kind asz dq (qp_nat_inv asz.bytesNat hasz)
          ((var.tagger.entries.map (fun e => e.2.1.size.bytesNat)).sum +
           ((complementGaps size (taggerIntervals var.tagger)).map (fun g => g.2.bytesNat)).sum) := by
      rw [hsum_all, (alloc_alive_nat_pos (GF := GF) id kind asz dq _ size.bytesNat hpos).to_eq,
          qp_nat_inv_default_pos asz.bytesNat hasz]
    ihave Hal_nat := hal_fwd $$ Hal
    icases (alloc_alive_nat_add id kind asz dq (qp_nat_inv asz.bytesNat hasz) _ _).mp $$ Hal_nat with
      ⟨Hal_t_sum, Hal_g_sum⟩
    ihave Hal_t := (alloc_alive_nat_mul_sum id kind asz dq _ var.tagger.entries
      (fun e => e.2.1.size.bytesNat)).mp $$ Hal_t_sum
    ihave Hal_g := (alloc_alive_nat_mul_sum id kind asz dq _ (complementGaps size (taggerIntervals var.tagger))
      (fun g => g.2.bytesNat)).mp $$ Hal_g_sum
    icases (bigSepL_live_tagger_subslice_iff id off dq kind ba asz aal hasz bs var.tagger.entries hfit_tag).mpr $$
        [Htags Hal_t] with ⟨_, Htags_live⟩
    · isplitr; · iexact Hi
      iframe Htags Hal_t
    icases (bigSepL_live_subslice_iff id off dq kind ba asz aal hasz bs
        (complementGaps size (taggerIntervals var.tagger)) (hfit_gap bs hp.2.2.1)).mpr $$
        [Hgaps Hal_g] with ⟨_, Hgaps_live⟩
    · isplitr; · iexact Hi
      iframe Hgaps Hal_g
    iexists id, off, bs, var_al
    isplitr; · ipureintro; exact hp
    isplitr; · iexact Hm
    isplitr; · iexact Hval
    isplitl [Htags_live]; · iexact Htags_live
    isplitl [Hgaps_live]; · iexact Hgaps_live
    iintro %data' %bs' %hp' Hval' Htags' Hgaps'
    icases (bigSepL_live_tagger_subslice_iff id off dq kind ba asz aal hasz bs var.tagger.entries hfit_tag).mp $$
        [Htags'] with ⟨_, Htags_p, Hal_t'⟩
    · isplitr; · iexact Hi
      iexact Htags'
    icases (bigSepL_live_subslice_iff id off dq kind ba asz aal hasz bs'
        (complementGaps size (taggerIntervals var.tagger)) (hfit_gap bs' hp'.1)).mp $$
        [Hgaps'] with ⟨_, Hgaps_p, Hal_g'⟩
    · isplitr; · iexact Hi
      iexact Hgaps'
    ihave Hal_t_sum' := (alloc_alive_nat_mul_sum id kind asz dq _ var.tagger.entries
      (fun e => e.2.1.size.bytesNat)).mpr $$ Hal_t'
    ihave Hal_g_sum' := (alloc_alive_nat_mul_sum id kind asz dq _ (complementGaps size (taggerIntervals var.tagger))
      (fun g => g.2.bytesNat)).mpr $$ Hal_g'
    ihave Hal_nat' := (alloc_alive_nat_add id kind asz dq (qp_nat_inv asz.bytesNat hasz) _ _).mpr $$
      [Hal_t_sum' Hal_g_sum']
    · iframe Hal_t_sum' Hal_g_sum'
    have hal_bwd : alloc_alive_nat T id kind asz dq (qp_nat_inv asz.bytesNat hasz)
        ((var.tagger.entries.map (fun e => e.2.1.size.bytesNat)).sum +
         ((complementGaps size (taggerIntervals var.tagger)).map (fun g => g.2.bytesNat)).sum) ⊢@{IProp GF}
        alloc_alive (T := T) id kind asz
          (scaleDFrac dq (qpMulNat size.bytesNat hpos (qp_nat_inv_default asz.bytesNat))) := by
      rw [hsum_all, (alloc_alive_nat_pos (GF := GF) id kind asz dq _ size.bytesNat hpos).to_eq,
          qp_nat_inv_default_pos asz.bytesNat hasz]
    ihave Hal' := hal_bwd $$ Hal_nat'
    ihave Hpts' := Hwand $$ %data' %bs' %hp' Hval' Htags_p Hgaps_p
    iapply (live_place_pts_to_raw_and_alive env p dq (.Variant d data') enumTy size align hlay_e hpos).mpr
    iexists id, kind, ba, asz, aal
    isplitr; · ipureintro; exact ⟨hprov, hasz⟩
    iframe Hi Hpts' Hal'

/-- Read-only downcast projecting `live_place_pts` of an enum variant to `live_place_pts_raw`
    of `var.ty`, restoring `live_place_pts` of `.Enum`. -/
theorem live_place_pts_enum_downcast_read (env : GlobalEnv (BasicMem T)) (p : MrPlace) (dq : DFrac)
    (d : Int) (data : MrValue)
    (variants : SpecMap Int Variant) (dt : IntType) (disc : Discriminator)
    (size : Size) (align : Align) (var : Variant)
    (hwf : (Ty.Enum variants dt disc size align).Wf T env.prog)
    (hget : variants.get d = some var) :
    live_place_pts T env p dq (.Variant d data) (.Enum variants dt disc size align) ⊢@{IProp GF}
      ∃ bs : List ByteVal,
        ⌜bs.length = size.bytesNat ∧
          decodeDiscriminant T (fun offset sz => SpecList.subsliceWithLengthM bs offset.bytes sz.bytes) disc =
            ITree.ret (some d) ∧
          OptionT.run (var.ty.decode T bs) = ITree.ret (some data)⌝ ∗
        live_place_pts_raw T env p dq bs var.ty ∗
        val_valid T env data var.ty ∗
        (live_place_pts_raw T env p dq bs var.ty -∗
          live_place_pts T env p dq (.Variant d data) (.Enum variants dt disc size align)) := by
  let enumTy := Ty.Enum variants dt disc size align
  have hlay_e : enumTy.layout? T = some (.Sized size align) := rfl
  obtain ⟨_, ⟨var_al, hvlay, _⟩, _, _, _, _, _⟩ :=
    enum_variant_wf_props T env.prog variants dt disc size align hwf d var hget
  have hbase := place_pts_enum_downcast_read (GF := GF) T env p dq d data variants dt disc size align var hwf hget
  by_cases hz : size.bytesNat = 0
  · iintro Hlive
    ihave Hpts := (live_place_pts_zst (GF := GF) env p dq _ enumTy size align hlay_e hz).mp $$ Hlive
    icases hbase $$ Hpts with ⟨%bs, %hp, Hraw, Hval, Hwand⟩
    iexists bs; isplitr; · ipureintro; exact hp
    isplitl [Hraw]
    · iapply (live_place_pts_raw_zst (GF := GF) env p dq bs var.ty size var_al hvlay hz).mpr; iexact Hraw
    isplitl [Hval]; · iexact Hval
    iintro Hraw'
    iapply (live_place_pts_zst (GF := GF) env p dq _ enumTy size align hlay_e hz).mpr
    iapply Hwand
    iapply (live_place_pts_raw_zst (GF := GF) env p dq bs var.ty size var_al hvlay hz).mp; iexact Hraw'
  · have hpos : size.bytesNat > 0 := Nat.pos_of_ne_zero hz
    iintro Hlive
    icases (live_place_pts_to_raw_and_alive env p dq _ enumTy size align hlay_e hpos).mp $$ Hlive with
      ⟨%id, %kind, %ba, %asz, %aal, %hpa, #Hi, Hpts, Hal⟩
    icases hbase $$ Hpts with ⟨%bs, %hp, Hraw, Hval, Hwand⟩
    iexists bs; isplitr; · ipureintro; exact hp
    isplitl [Hraw Hal]
    · iapply (live_place_pts_raw_to_raw_and_alive env p dq bs var.ty size var_al hvlay hpos).mpr
      iexists id, kind, ba, asz, aal; isplitr; · ipureintro; exact hpa
      iframe Hi Hraw Hal
    isplitl [Hval]; · iexact Hval
    iintro Hraw'
    icases (live_place_pts_raw_to_raw_and_alive env p dq bs var.ty size var_al hvlay hpos).mp $$ Hraw' with
      ⟨%id', %k', %ba', %asz', %aal', ⟨%hprov', %hasz'⟩, #Hi', Hraw_p', Hal'⟩
    have hid : id = id' := by rw [hpa.1] at hprov'; cases hprov'; rfl
    subst hid
    ihave %heq := alloc_info_agree (T := T) id kind k' ba ba' asz asz' aal aal' $$ Hi Hi'
    obtain ⟨rfl, rfl, rfl, rfl⟩ := heq
    iapply (live_place_pts_to_raw_and_alive env p dq _ enumTy size align hlay_e hpos).mpr
    iexists id, kind, ba, asz, aal; isplitr; · ipureintro; exact hpa
    isplitr; · iexact Hi
    isplitl [Hraw_p' Hwand]; · iapply Hwand; iexact Hraw_p'
    · iexact Hal'

/-- Exact `live_place_pts` downcast read-accessor when `var.tagger.entries = []`. -/
theorem live_place_pts_enum_downcast_read_no_tagger (env : GlobalEnv (BasicMem T)) (p : MrPlace) (dq : DFrac)
    (d : Int) (data : MrValue)
    (variants : SpecMap Int Variant) (dt : IntType) (disc : Discriminator)
    (size : Size) (align : Align) (var : Variant)
    (hwf : (Ty.Enum variants dt disc size align).Wf T env.prog)
    (hget : variants.get d = some var)
    (hempty : var.tagger.entries = []) :
    live_place_pts T env p dq (.Variant d data) (.Enum variants dt disc size align) ⊢@{IProp GF}
      live_place_pts T env p dq data var.ty ∗
      (live_place_pts T env p dq data var.ty -∗
        live_place_pts T env p dq (.Variant d data) (.Enum variants dt disc size align)) := by
  let enumTy := Ty.Enum variants dt disc size align
  have hlay_e : enumTy.layout? T = some (.Sized size align) := rfl
  obtain ⟨_, ⟨var_al, hvlay, _⟩, _, _, _, _, _⟩ :=
    enum_variant_wf_props T env.prog variants dt disc size align hwf d var hget
  have hbase := place_pts_enum_downcast_read_no_tagger (GF := GF) T env p dq d data
    variants dt disc size align var hwf hget hempty
  by_cases hz : size.bytesNat = 0
  · iintro Hlive
    ihave Hpts := (live_place_pts_zst (GF := GF) env p dq _ enumTy size align hlay_e hz).mp $$ Hlive
    icases hbase $$ Hpts with ⟨Hv, Hwand⟩
    isplitl [Hv]
    · iapply (live_place_pts_zst (GF := GF) env p dq data var.ty size var_al hvlay hz).mpr; iexact Hv
    · iintro Hv'
      iapply (live_place_pts_zst (GF := GF) env p dq _ enumTy size align hlay_e hz).mpr
      iapply Hwand
      iapply (live_place_pts_zst (GF := GF) env p dq data var.ty size var_al hvlay hz).mp; iexact Hv'
  · have hpos : size.bytesNat > 0 := Nat.pos_of_ne_zero hz
    iintro Hlive
    icases (live_place_pts_to_raw_and_alive env p dq _ enumTy size align hlay_e hpos).mp $$ Hlive with
      ⟨%id, %kind, %ba, %asz, %aal, %hpa, #Hi, Hpts, Hal⟩
    icases hbase $$ Hpts with ⟨Hv, Hwand⟩
    isplitl [Hv Hal]
    · iapply (live_place_pts_to_raw_and_alive env p dq data var.ty size var_al hvlay hpos).mpr
      iexists id, kind, ba, asz, aal; isplitr; · ipureintro; exact hpa
      iframe Hi Hv Hal
    · iintro Hv'
      icases (live_place_pts_to_raw_and_alive env p dq data var.ty size var_al hvlay hpos).mp $$ Hv' with
        ⟨%id', %k', %ba', %asz', %aal', ⟨%hprov', %hasz'⟩, #Hi', Hv_p', Hal'⟩
      have hid : id = id' := by rw [hpa.1] at hprov'; cases hprov'; rfl
      subst hid
      ihave %heq := alloc_info_agree (T := T) id kind k' ba ba' asz asz' aal aal' $$ Hi Hi'
      obtain ⟨rfl, rfl, rfl, rfl⟩ := heq
      iapply (live_place_pts_to_raw_and_alive env p dq _ enumTy size align hlay_e hpos).mpr
      iexists id, kind, ba, asz, aal; isplitr; · ipureintro; exact hpa
      isplitr; · iexact Hi
      isplitl [Hv_p' Hwand]; · iapply Hwand; iexact Hv_p'
      · iexact Hal'

/-- Single-variant framing accessor updating payload `data ↦ data'` in place while preserving discriminant `d`. -/
theorem live_place_pts_enum_variant_acc_write (env : GlobalEnv (BasicMem T)) (p : MrPlace)
    (d : Int) (data : MrValue)
    (variants : SpecMap Int Variant) (dt : IntType) (disc : Discriminator)
    (size : Size) (align : Align) (var : Variant)
    (hwf : (Ty.Enum variants dt disc size align).Wf T env.prog)
    (hget : variants.get d = some var) :
    live_place_pts T env p (.own 1) (.Variant d data) (.Enum variants dt disc size align) ⊢@{IProp GF}
      ∃ id off bs,
        ⌜OptionT.run (var.ty.decode T bs) = ITree.ret (some data) ∧ bs.length = size.bytesNat⌝ ∗
        place_meta T p (.Enum variants dt disc size align) id off ∗
        val_valid T env data var.ty ∗
        ([∗list] g ∈ complementGaps size (taggerIntervals var.tagger),
          live_slice_pts (T := T) id ⟨off.bytesNat + g.1.bytesNat⟩ (.own 1)
            (subsliceBytes bs g.1.bytesNat g.2.bytesNat)) ∗
        (∀ data' bs',
          ⌜OptionT.run (var.ty.decode T bs') = ITree.ret (some data') ∧ bs'.length = size.bytesNat⌝ -∗
          val_valid T env data' var.ty -∗
          ([∗list] g ∈ complementGaps size (taggerIntervals var.tagger),
            live_slice_pts (T := T) id ⟨off.bytesNat + g.1.bytesNat⟩ (.own 1)
              (subsliceBytes bs' g.1.bytesNat g.2.bytesNat)) -∗
          live_place_pts T env p (.own 1) (.Variant d data') (.Enum variants dt disc size align)) := by
  iintro Hpts
  icases (live_place_pts_enum_to_raw_tagger env p (.own 1) d data variants dt disc size align var hwf hget) $$
      Hpts with ⟨%id, %off, %bs, %var_al, %hp, #Hm, Hval, Htags, Hgaps, Hwand⟩
  iexists id, off, bs
  isplitr; · ipureintro; exact ⟨hp.2.2.2.2.1, hp.2.2.1⟩
  isplitr; · iexact Hm
  isplitl [Hval]; · iexact Hval
  isplitl [Hgaps]; · iexact Hgaps
  iintro %data' %bs' ⟨%hdec', %hlen'⟩ Hval' Hgaps'
  have hp' : bs'.length = size.bytesNat ∧ OptionT.run (var.ty.decode T bs') = ITree.ret (some data') := ⟨hlen', hdec'⟩
  iapply Hwand $$ %data' %bs' %hp' Hval' Htags Hgaps'

/-- Exact `live_place_pts` variant write-accessor when `var.tagger.entries = []`. -/
theorem live_place_pts_enum_variant_acc_write_no_tagger (env : GlobalEnv (BasicMem T)) (p : MrPlace)
    (d : Int) (data : MrValue)
    (variants : SpecMap Int Variant) (dt : IntType) (disc : Discriminator)
    (size : Size) (align : Align) (var : Variant)
    (hwf : (Ty.Enum variants dt disc size align).Wf T env.prog)
    (hget : variants.get d = some var)
    (hempty : var.tagger.entries = []) :
    live_place_pts T env p (.own 1) (.Variant d data) (.Enum variants dt disc size align) ⊢@{IProp GF}
      live_place_pts T env p (.own 1) data var.ty ∗
      (∀ data' : MrValue,
        live_place_pts T env p (.own 1) data' var.ty -∗
        live_place_pts T env p (.own 1) (.Variant d data') (.Enum variants dt disc size align)) := by
  let enumTy := Ty.Enum variants dt disc size align
  have hlay_e : enumTy.layout? T = some (.Sized size align) := rfl
  obtain ⟨_, ⟨var_al, hvlay, _⟩, _, _, _, _, _⟩ :=
    enum_variant_wf_props T env.prog variants dt disc size align hwf d var hget
  have hbase := place_pts_enum_variant_acc_write_no_tagger (GF := GF) T env p d data
    variants dt disc size align var hwf hget hempty
  by_cases hz : size.bytesNat = 0
  · iintro Hlive
    ihave Hpts := (live_place_pts_zst (GF := GF) env p (.own 1) _ enumTy size align hlay_e hz).mp $$ Hlive
    icases hbase $$ Hpts with ⟨Hv, Hwand⟩
    isplitl [Hv]
    · iapply (live_place_pts_zst (GF := GF) env p (.own 1) data var.ty size var_al hvlay hz).mpr; iexact Hv
    · iintro %data' Hv'
      iapply (live_place_pts_zst (GF := GF) env p (.own 1) _ enumTy size align hlay_e hz).mpr
      iapply Hwand $$ %data'
      iapply (live_place_pts_zst (GF := GF) env p (.own 1) data' var.ty size var_al hvlay hz).mp; iexact Hv'
  · have hpos : size.bytesNat > 0 := Nat.pos_of_ne_zero hz
    iintro Hlive
    icases (live_place_pts_to_raw_and_alive env p (.own 1) _ enumTy size align hlay_e hpos).mp $$ Hlive with
      ⟨%id, %kind, %ba, %asz, %aal, %hpa, #Hi, Hpts, Hal⟩
    icases hbase $$ Hpts with ⟨Hv, Hwand⟩
    isplitl [Hv Hal]
    · iapply (live_place_pts_to_raw_and_alive env p (.own 1) data var.ty size var_al hvlay hpos).mpr
      iexists id, kind, ba, asz, aal; isplitr; · ipureintro; exact hpa
      iframe Hi Hv Hal
    · iintro %data' Hv'
      icases (live_place_pts_to_raw_and_alive env p (.own 1) data' var.ty size var_al hvlay hpos).mp $$ Hv' with
        ⟨%id', %k', %ba', %asz', %aal', ⟨%hprov', %hasz'⟩, #Hi', Hv_p', Hal'⟩
      have hid : id = id' := by rw [hpa.1] at hprov'; cases hprov'; rfl
      subst hid
      ihave %heq := alloc_info_agree (T := T) id kind k' ba ba' asz asz' aal aal' $$ Hi Hi'
      obtain ⟨rfl, rfl, rfl, rfl⟩ := heq
      iapply (live_place_pts_to_raw_and_alive env p (.own 1) _ enumTy size align hlay_e hpos).mpr
      iexists id, kind, ba, asz, aal; isplitr; · ipureintro; exact hpa
      isplitr; · iexact Hi
      isplitl [Hv_p' Hwand]; · iapply Hwand $$ %data'; iexact Hv_p'
      · iexact Hal'

/-- Recombine payload non-tagger `live_slice_pts` and written `live_tagger_slices` into
    `live_place_pts T env p dq (.Variant d data) enumTy` (from `var.ty.encode T data = .ret bytes0`). -/
theorem live_place_pts_enum_setDiscriminant_recombine (env : GlobalEnv (BasicMem T)) (p : MrPlace) (dq : DFrac)
    (id : AllocId) (off : Offset)
    (d : Int) (data : MrValue)
    (variants : SpecMap Int Variant) (dt : IntType) (disc : Discriminator)
    (size : Size) (align : Align) (var : Variant)
    (bytes0 : List ByteVal)
    (hwf : (Ty.Enum variants dt disc size align).Wf T env.prog)
    (hget : variants.get d = some var)
    (henc0 : var.ty.encode T data = ITree.ret bytes0) :
    ⊢@{IProp GF} place_meta T p (.Enum variants dt disc size align) id off -∗
    val_valid T env data var.ty -∗
    ([∗list] g ∈ complementGaps size (taggerIntervals var.tagger),
      live_slice_pts (T := T) id ⟨off.bytesNat + g.1.bytesNat⟩ dq
        (subsliceBytes bytes0 g.1.bytesNat g.2.bytesNat)) -∗
    live_tagger_slices T id off dq var.tagger -∗
    live_place_pts T env p dq (.Variant d data) (.Enum variants dt disc size align) := by
  let enumTy := Ty.Enum variants dt disc size align
  have hlay_e : enumTy.layout? T = some (.Sized size align) := rfl
  obtain ⟨hvwf, ⟨var_al, hvlay, _⟩, _, _, htag, hbounds, hpw_sym⟩ :=
    enum_variant_wf_props T env.prog variants dt disc size align hwf d var hget
  have hlen0 : bytes0.length = size.bytesNat :=
    Ty.encode_length env.prog var.ty data bytes0 size var_al hvwf hvlay ((runPanic_eq_ok_iff _ _).mpr henc0)
  have hbase := place_pts_enum_setDiscriminant_recombine (GF := GF) T env p dq id off d data
    variants dt disc size align var bytes0 hwf hget henc0
  have ht_iv_map : (var.tagger.entries.map (fun e => e.2.1.size.bytesNat)).sum =
      ((taggerIntervals var.tagger).map (fun iv => iv.2.bytesNat)).sum := by
    simp only [taggerIntervals, List.map_map]; rfl
  by_cases hz : size.bytesNat = 0
  · have htag_nil : var.tagger.entries = [] := by
      cases he : var.tagger.entries with
      | nil => rfl
      | cons e _ =>
        have ht := htag e (by rw [he]; simp)
        have : size.raw = 0 := hz; omega
    have hg0 : ∀ g ∈ complementGaps size (taggerIntervals var.tagger), g.2.bytesNat = 0 := by
      intro g hg
      have hgb := complementGaps_mem_bounded size (taggerIntervals var.tagger) hbounds hpw_sym g hg
      simp only [Size.bytesNat] at hz ⊢; omega
    iintro #Hm Hval Hgaps Htags
    have hgs : ∀ gs : List (Offset × Size), (∀ g ∈ gs, g.2.bytesNat = 0) →
        ([∗list] g ∈ gs, live_slice_pts (T := T) id ⟨off.bytesNat + g.1.bytesNat⟩ dq
          (subsliceBytes bytes0 g.1.bytesNat g.2.bytesNat)) ⊢@{IProp GF}
        ([∗list] g ∈ gs, alloc_slice_pts (T := T) id ⟨off.bytesNat + g.1.bytesNat⟩ dq
          (subsliceBytes bytes0 g.1.bytesNat g.2.bytesNat)) := by
      intro gs hgs; induction gs with
      | nil => exact .rfl
      | cons g gs ih =>
        have h0 := hgs g (by simp)
        have hnil : subsliceBytes bytes0 g.1.bytesNat g.2.bytesNat = [] := by
          simp only [subsliceBytes, h0, List.take_zero]
        iintro H; icases BigSepL.bigSepL_cons.mp $$ H with ⟨H0, Hrest⟩
        iapply BigSepL.bigSepL_cons.mpr
        isplitl [H0]
        · have hnil_iff := live_slice_pts_nil (GF := GF) id ⟨off.bytesNat + g.1.bytesNat⟩ dq
          rw [← hnil] at hnil_iff
          ihave _ := hnil_iff.mp $$ H0
          rw [hnil]; unfold alloc_slice_pts; itrivial
        · iapply (ih (fun x hx => hgs x (List.mem_cons_of_mem _ hx))); iexact Hrest
    ihave Hgaps_raw := (hgs _ hg0) $$ Hgaps
    ihave Htags_raw : tagger_slices T id off dq var.tagger $$ []
    · unfold tagger_slices; rw [htag_nil]; iapply (BigSepL.bigSepL_nil (PROP := IProp GF)).mpr; itrivial
    iapply (live_place_pts_zst (GF := GF) env p dq _ enumTy size align hlay_e hz).mpr
    iapply hbase $$ Hm Hval Hgaps_raw Htags_raw
  · have hpos : size.bytesNat > 0 := Nat.pos_of_ne_zero hz
    have hsum_all : (var.tagger.entries.map (fun e => e.2.1.size.bytesNat)).sum +
        ((complementGaps size (taggerIntervals var.tagger)).map (fun g => g.2.bytesNat)).sum = size.bytesNat := by
      rw [ht_iv_map]; exact complementGaps_sum size (taggerIntervals var.tagger) hbounds hpw_sym
    have hfit_gap : ∀ g ∈ complementGaps size (taggerIntervals var.tagger), g.1.raw + g.2.raw ≤ bytes0.length := by
      intro g hg
      have hgb := complementGaps_mem_bounded size (taggerIntervals var.tagger) hbounds hpw_sym g hg
      rw [hlen0]; exact hgb.1
    iintro #Hm Hval Hgaps Htags
    icases place_meta_unpack_info p enumTy id off $$ Hm with ⟨⟨%kind, %ba, %asz, %aal, %hprov, #Hi⟩, _⟩
    have hor_sum : 0 < (var.tagger.entries.map (fun e => e.2.1.size.bytesNat)).sum ∨
        0 < ((complementGaps size (taggerIntervals var.tagger)).map (fun g => g.2.bytesNat)).sum := by omega
    icases (show alloc_info (T := T) id kind ba asz aal ∗
        live_tagger_slices T id off dq var.tagger ∗
        ([∗list] g ∈ complementGaps size (taggerIntervals var.tagger),
          live_slice_pts (T := T) id ⟨off.bytesNat + g.1.bytesNat⟩ dq
            (subsliceBytes bytes0 g.1.bytesNat g.2.bytesNat)) ⊢@{IProp GF}
        ⌜asz.bytesNat > 0⌝ ∗
        live_tagger_slices T id off dq var.tagger ∗
        ([∗list] g ∈ complementGaps size (taggerIntervals var.tagger),
          live_slice_pts (T := T) id ⟨off.bytesNat + g.1.bytesNat⟩ dq
            (subsliceBytes bytes0 g.1.bytesNat g.2.bytesNat)) from by
      rcases hor_sum with h1 | h2
      · iintro ⟨#Hi_in, Ht, Hg⟩
        rcases h_t : var.tagger with ⟨es⟩
        have h1' : 0 < (es.map (fun e => e.2.1.size.bytesNat)).sum := by rw [h_t] at h1; exact h1
        icases live_tagger_entries_extract_hasz id off dq kind ba asz aal es h1' $$ [Ht] with ⟨%hasz, Ht'⟩
        · isplitr; · iexact Hi_in
          iexact Ht
        isplitr; · ipureintro; exact hasz
        iframe Ht' Hg
      · iintro ⟨#Hi_in, Ht, Hg⟩
        icases live_subslice_gaps_extract_hasz id off dq kind ba asz aal bytes0
            (complementGaps size (taggerIntervals var.tagger)) hfit_gap h2 $$ [Hg] with ⟨%hasz, Hg'⟩
        · isplitr; · iexact Hi_in
          iexact Hg
        isplitr; · ipureintro; exact hasz
        iframe Ht Hg') $$ [Htags Hgaps] with ⟨%hasz, Htags', Hgaps'⟩
    · isplitr; · iexact Hi
      iframe Htags Hgaps
    rcases var with ⟨vty, ⟨es⟩⟩
    icases (bigSepL_live_tagger_slices_iff id off dq kind ba asz aal hasz es).mp $$ [Htags'] with
        ⟨_, Htags_raw, Hal_t⟩
    · isplitr; · iexact Hi
      iexact Htags'
    icases (bigSepL_live_subslice_iff id off dq kind ba asz aal hasz bytes0
        (complementGaps size (taggerIntervals ⟨es⟩)) hfit_gap).mp $$ [Hgaps'] with ⟨_, Hgaps_raw, Hal_g⟩
    · isplitr; · iexact Hi
      iexact Hgaps'
    ihave Hal_t_sum := (alloc_alive_nat_mul_sum id kind asz dq _ es (fun e => e.2.1.size.bytesNat)).mpr $$ Hal_t
    ihave Hal_g_sum := (alloc_alive_nat_mul_sum id kind asz dq _
      (complementGaps size (taggerIntervals ⟨es⟩)) (fun g => g.2.bytesNat)).mpr $$ Hal_g
    ihave Hal_nat := (alloc_alive_nat_add id kind asz dq (qp_nat_inv asz.bytesNat hasz) _ _).mpr $$
      [Hal_t_sum Hal_g_sum]
    · iframe Hal_t_sum Hal_g_sum
    have hal_bwd : alloc_alive_nat T id kind asz dq (qp_nat_inv asz.bytesNat hasz)
        ((es.map (fun e => e.2.1.size.bytesNat)).sum +
         ((complementGaps size (taggerIntervals ⟨es⟩)).map (fun g => g.2.bytesNat)).sum) ⊢@{IProp GF}
        alloc_alive (T := T) id kind asz
          (scaleDFrac dq (qpMulNat size.bytesNat hpos (qp_nat_inv_default asz.bytesNat))) := by
      rw [hsum_all, (alloc_alive_nat_pos (GF := GF) id kind asz dq _ size.bytesNat hpos).to_eq,
          qp_nat_inv_default_pos asz.bytesNat hasz]
    ihave Hal := hal_bwd $$ Hal_nat
    ihave Hpts := hbase $$ Hm Hval Hgaps_raw Htags_raw
    iapply (live_place_pts_to_raw_and_alive env p dq _ enumTy size align hlay_e hpos).mpr
    iexists id, kind, ba, asz, aal
    isplitr; · ipureintro; exact ⟨hprov, hasz⟩
    iframe Hi Hpts Hal

/-- Accessor preparing `live_place_pts T env p (.own 1) data var.ty` for `SetDiscriminant`:
    splits out old tagger byte slices (`live_slice_pts`) and returns a wand recombining written
    `live_tagger_slices` into `live_place_pts T env p (.own 1) (.Variant d data) enumTy`. -/
theorem live_place_pts_enum_setDiscriminant_acc (env : GlobalEnv (BasicMem T)) (p : MrPlace)
    (d : Int) (data : MrValue)
    (variants : SpecMap Int Variant) (dt : IntType) (disc : Discriminator)
    (size : Size) (align : Align) (var : Variant)
    (hwf : (Ty.Enum variants dt disc size align).Wf T env.prog)
    (hget : variants.get d = some var)
    (hal : align.isAligned p.ptr.thin_pointer.addr = true) :
    live_place_pts T env p (.own 1) data var.ty ⊢@{IProp GF}
      ∃ id off,
        place_meta T p (.Enum variants dt disc size align) id off ∗
        ([∗list] e ∈ var.tagger.entries, iprop(∃ old_tb : List ByteVal,
          ⌜old_tb.length = e.2.1.size.bytesNat⌝ ∗
          live_slice_pts (T := T) id ⟨off.bytesNat + e.1.bytesNat⟩ (.own 1) old_tb)) ∗
        (live_tagger_slices T id off (.own 1) var.tagger -∗
          live_place_pts T env p (.own 1) (.Variant d data) (.Enum variants dt disc size align)) := by
  let enumTy := Ty.Enum variants dt disc size align
  have hlay_e : enumTy.layout? T = some (.Sized size align) := rfl
  obtain ⟨_, ⟨var_al, hvlay, _⟩, _, _, htag, hbounds, hpw_sym⟩ :=
    enum_variant_wf_props T env.prog variants dt disc size align hwf d var hget
  have hbase := place_pts_enum_setDiscriminant_acc (GF := GF) T env p d data
    variants dt disc size align var hwf hget hal
  have ht_iv_map : (var.tagger.entries.map (fun e => e.2.1.size.bytesNat)).sum =
      ((taggerIntervals var.tagger).map (fun iv => iv.2.bytesNat)).sum := by
    simp only [taggerIntervals, List.map_map]; rfl
  by_cases hz : size.bytesNat = 0
  · have htag_nil : var.tagger.entries = [] := by
      cases he : var.tagger.entries with
      | nil => rfl
      | cons e _ =>
        have ht := htag e (by rw [he]; simp)
        have : size.raw = 0 := hz; omega
    iintro Hlive
    ihave Hpts := (live_place_pts_zst (GF := GF) env p (.own 1) data var.ty size var_al hvlay hz).mp $$ Hlive
    icases hbase $$ Hpts with ⟨%id, %off, #Hm, Htags0, Hwand⟩
    iexists id, off; isplitr; · iexact Hm
    isplitl [Htags0]
    · rw [htag_nil]; iapply (BigSepL.bigSepL_nil (PROP := IProp GF)).mpr; itrivial
    · iintro Htags'
      iapply (live_place_pts_zst (GF := GF) env p (.own 1) _ enumTy size align hlay_e hz).mpr
      iapply Hwand
      unfold tagger_slices; rw [htag_nil]; iapply (BigSepL.bigSepL_nil (PROP := IProp GF)).mpr; itrivial
  · have hpos : size.bytesNat > 0 := Nat.pos_of_ne_zero hz
    have hsum_all : (var.tagger.entries.map (fun e => e.2.1.size.bytesNat)).sum +
        ((complementGaps size (taggerIntervals var.tagger)).map (fun g => g.2.bytesNat)).sum = size.bytesNat := by
      rw [ht_iv_map]; exact complementGaps_sum size (taggerIntervals var.tagger) hbounds hpw_sym
    iintro Hlive
    icases (live_place_pts_to_raw_and_alive env p (.own 1) data var.ty size var_al hvlay hpos).mp $$
        Hlive with ⟨%id, %kind, %ba, %asz, %aal, ⟨%hprov, %hasz⟩, #Hi, Hpts, Hal⟩
    icases hbase $$ Hpts with ⟨%id', %off, #Hm, Htags0, Hwand⟩
    icases place_meta_unpack_info p enumTy id' off $$ Hm with ⟨⟨%k', %ba', %asz', %aal', %hprov', #Hi'⟩, _⟩
    have hid : id = id' := by rw [hprov] at hprov'; cases hprov'; rfl
    subst hid
    ihave %heq := alloc_info_agree (T := T) id kind k' ba ba' asz asz' aal aal' $$ Hi Hi'
    obtain ⟨rfl, rfl, rfl, rfl⟩ := heq
    have hal_fwd : alloc_alive (T := T) id kind asz
        (scaleDFrac (.own 1) (qpMulNat size.bytesNat hpos (qp_nat_inv_default asz.bytesNat))) ⊢@{IProp GF}
        alloc_alive_nat T id kind asz (.own 1) (qp_nat_inv asz.bytesNat hasz)
          ((var.tagger.entries.map (fun e => e.2.1.size.bytesNat)).sum +
           ((complementGaps size (taggerIntervals var.tagger)).map (fun g => g.2.bytesNat)).sum) := by
      rw [hsum_all, (alloc_alive_nat_pos (GF := GF) id kind asz (.own 1) _ size.bytesNat hpos).to_eq,
          qp_nat_inv_default_pos asz.bytesNat hasz]
    ihave Hal_nat := hal_fwd $$ Hal
    icases (alloc_alive_nat_add id kind asz (.own 1) (qp_nat_inv asz.bytesNat hasz) _ _).mp $$ Hal_nat with
      ⟨Hal_t_sum, Hal_g_sum⟩
    ihave Hal_t := (alloc_alive_nat_mul_sum id kind asz (.own 1) _ var.tagger.entries
      (fun e => e.2.1.size.bytesNat)).mp $$ Hal_t_sum
    have htag_live_iff : ∀ es : List (Offset × (IntType × Int)),
        alloc_info (T := T) id kind ba asz aal ∗
          ([∗list] e ∈ es, iprop(∃ old_tb : List ByteVal, ⌜old_tb.length = e.2.1.size.bytesNat⌝ ∗
            live_slice_pts (T := T) id ⟨off.bytesNat + e.1.bytesNat⟩ (.own 1) old_tb)) ⊣⊢@{IProp GF}
        alloc_info (T := T) id kind ba asz aal ∗
          ([∗list] e ∈ es, iprop(∃ old_tb : List ByteVal, ⌜old_tb.length = e.2.1.size.bytesNat⌝ ∗
            alloc_slice_pts (T := T) id ⟨off.bytesNat + e.1.bytesNat⟩ (.own 1) old_tb)) ∗
          ([∗list] e ∈ es, alloc_alive_nat T id kind asz (.own 1) (qp_nat_inv asz.bytesNat hasz) e.2.1.size.bytesNat) := by
      intro es
      have h := bigSepL_live_gap_slices_iff (T := T) (GF := GF) id off (.own 1) kind ba asz aal hasz
        (es.map (fun e => (e.1, e.2.1.size)))
      simpa [BigSepL.bigSepL_map] using h
    icases (htag_live_iff var.tagger.entries).mpr $$ [Htags0 Hal_t] with ⟨_, Htags0_live⟩
    · isplitr; · iexact Hi
      iframe Htags0 Hal_t
    iexists id, off; isplitr; · iexact Hm
    isplitl [Htags0_live]; · iexact Htags0_live
    iintro Htags'
    rcases var with ⟨vty, ⟨es⟩⟩
    icases (bigSepL_live_tagger_slices_iff id off (.own 1) kind ba asz aal hasz es).mp $$ [Htags'] with
        ⟨_, Htags_raw, Hal_t'⟩
    · isplitr; · iexact Hi
      iexact Htags'
    ihave Hal_t_sum' := (alloc_alive_nat_mul_sum id kind asz (.own 1) _ es (fun e => e.2.1.size.bytesNat)).mpr $$ Hal_t'
    ihave Hal_nat' := (alloc_alive_nat_add id kind asz (.own 1) (qp_nat_inv asz.bytesNat hasz) _ _).mpr $$
      [Hal_t_sum' Hal_g_sum]
    · iframe Hal_t_sum' Hal_g_sum
    have hal_bwd : alloc_alive_nat T id kind asz (.own 1) (qp_nat_inv asz.bytesNat hasz)
        ((es.map (fun e => e.2.1.size.bytesNat)).sum +
         ((complementGaps size (taggerIntervals ⟨es⟩)).map (fun g => g.2.bytesNat)).sum) ⊢@{IProp GF}
        alloc_alive (T := T) id kind asz
          (scaleDFrac (.own 1) (qpMulNat size.bytesNat hpos (qp_nat_inv_default asz.bytesNat))) := by
      rw [hsum_all, (alloc_alive_nat_pos (GF := GF) id kind asz (.own 1) _ size.bytesNat hpos).to_eq,
          qp_nat_inv_default_pos asz.bytesNat hasz]
    ihave Hal' := hal_bwd $$ Hal_nat'
    ihave Hpts' := Hwand $$ Htags_raw
    iapply (live_place_pts_to_raw_and_alive env p (.own 1) _ enumTy size align hlay_e hpos).mpr
    iexists id, kind, ba, asz, aal
    isplitr; · ipureintro; exact ⟨hprov, hasz⟩
    iframe Hi Hpts' Hal'

/-- Update bytes/tagger of a live variant payload `live_place_pts` directly to encoded enum `live_place_pts`
    by supplying `live_tagger_slices` for the new discriminant `d`. -/
theorem live_place_pts_enum_setDiscriminant_bytes (env : GlobalEnv (BasicMem T)) (p : MrPlace)
    (d : Int) (data : MrValue)
    (variants : SpecMap Int Variant) (dt : IntType) (disc : Discriminator)
    (size : Size) (align : Align) (var : Variant)
    (hwf : (Ty.Enum variants dt disc size align).Wf T env.prog)
    (hget : variants.get d = some var)
    (hal : align.isAligned p.ptr.thin_pointer.addr = true) :
    live_place_pts T env p (.own 1) data var.ty ⊢@{IProp GF}
      ∃ id off,
        place_meta T p (.Enum variants dt disc size align) id off ∗
        ([∗list] e ∈ var.tagger.entries,
          ∃ old_tb : List ByteVal, ⌜old_tb.length = e.2.1.size.bytesNat⌝ ∗
            live_slice_pts (T := T) id ⟨off.bytesNat + e.1.bytesNat⟩ (.own 1) old_tb) ∗
        (live_tagger_slices T id off (.own 1) var.tagger -∗
          live_place_pts T env p (.own 1) (.Variant d data) (.Enum variants dt disc size align)) :=
  live_place_pts_enum_setDiscriminant_acc env p d data variants dt disc size align var hwf hget hal

end LiveUnionEnumAlgebra

end LLBC


