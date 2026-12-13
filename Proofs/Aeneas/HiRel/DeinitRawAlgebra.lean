/-
  Raw-Byte Place Algebra & Polymorphic Field Resolution Helpers (`Aeneas.HiRel.DeinitRawAlgebra`).

  Companion module to `Aeneas.HiRel.DeinitRaw`:
  - Section 1: `live_place_pts_raw` interval, array, tuple, and enum splitting & recombination
      (plus `live_place_pts_uninit_enum_recombine`).
  - Section 2: Polymorphic ADT/variant field resolution helpers under `InstCtx`.
-/
import Proofs.Aeneas.HiRel.HiTyRelDefs
import Proofs.LLBC.ValShareNonPacked
import Proofs.LLBC.ValShare
import Proofs.LLBC.ValOwnPlaceIff
import Proofs.LLBC.Reorg

set_option autoImplicit false
set_option relaxedAutoImplicit false

local stepindex Nat

namespace Aeneas.HiRel

open _root_.Iris _root_.Iris.Std _root_.Iris.Algebra _root_.Iris.BI _root_.Iris.ProofMode
open _root_.IrisITree
open _root_.Specr _root_.MiniRust _root_.MiniRust.Poly _root_.MiniRust.Iris _root_.LLBC _root_.LLBC.Poly

local notation "ByteVal" => _root_.LLBC.ByteVal

/-! ## Section 1: `live_place_pts_raw` Interval, Array, Tuple, & Enum Algebra -/

section RawAlgebra

variable {T : Type} [Target T] {GF : BundledGFunctors} {hlc : HasLC}
  [InvGS_gen hlc GF] [BasicMemGS T GF] [LLBCBaseGS GF]

/-- Byte size of a sized MiniRust type `ty`, or `0` when unsized / ill-typed. -/
def tyBytesSize (T : Type) [Target T] (ty : Ty) : Nat :=
  match ty.layout? T with
  | some (.Sized sz _) => sz.bytesNat
  | _ => 0

private theorem tupleFieldIntervals_map_size' (T : Type) [Target T] (fields : List (Offset × Ty)) :
    (tupleFieldIntervals T fields).map (fun iv => iv.2.bytesNat) =
      fields.map (fun f => tyBytesSize T f.2) := by
  induction fields with
  | nil => rfl
  | cons f fs ih =>
    rcases f with ⟨o, ty⟩
    change (match ty.layout? T with | some (.Sized sz _) => (o, sz) | _ => (o, Size.ZERO)).2.bytesNat ::
        ((tupleFieldIntervals T fs).map (fun iv => iv.2.bytesNat)) =
      tyBytesSize T ty :: (fs.map (fun f => tyBytesSize T f.2))
    rw [ih]; congr 1; unfold tyBytesSize
    cases ty.layout? T with
    | none => simp [Size.ZERO, Size.bytesNat]
    | some lay => cases lay <;> simp [Size.ZERO, Size.bytesNat]

omit [InvGS_gen hlc GF] [LLBCBaseGS GF] in
/-- Extract alignment, placed-ness, and exact byte length from `live_place_pts_raw`. -/
theorem live_place_pts_raw_aligned (env : GlobalEnv (BasicMem T)) (p : MrPlace) (dq : DFrac)
    (bs : List ByteVal) (ty : Ty) (sz : Size) (al : Align)
    (hlay : ty.layout? T = some (.Sized sz al)) :
    live_place_pts_raw T env p dq bs ty ⊢@{IProp GF}
      ⌜p.aligned = true ∧ al.isAligned p.ptr.thin_pointer.addr = true ∧ bs.length = sz.bytesNat⌝ ∗
      live_place_pts_raw T env p dq bs ty := by
  unfold live_place_pts_raw
  iintro ⟨%id, %kind, %ba, %asz, %aal, %off, %sz', %al', %hp, #Hi, Hsl⟩
  have hl : sz' = sz ∧ al' = al := by
    have h1 := hp.2.2.2.1; rw [hlay] at h1; cases h1; exact ⟨rfl, rfl⟩
  rcases hl with ⟨rfl, rfl⟩
  isplitr
  · ipureintro; exact ⟨hp.1, hp.2.2.2.2.2.1, hp.2.2.2.2.2.2⟩
  · iexists id, kind, ba, asz, aal, off, sz', al'
    isplitr; · ipureintro; exact hp
    iframe Hi Hsl

omit [InvGS_gen hlc GF] [LLBCBaseGS GF] in
/-- Unpack `live_place_pts_raw` into `place_meta`, exact byte length, and `live_slice_pts`. -/
theorem live_place_pts_raw_iff_slice
    (env : GlobalEnv (BasicMem T)) (p : MrPlace) (dq : DFrac)
    (bs : List ByteVal) (ty : Ty) (sz : Size) (al : Align)
    (hlay : ty.layout? T = some (.Sized sz al)) :
    live_place_pts_raw T env p dq bs ty ⊣⊢@{IProp GF}
      iprop(∃ id off, place_meta T p ty id off ∗
        ⌜bs.length = sz.bytesNat⌝ ∗
        live_slice_pts (T := T) id off dq bs) := by
  unfold live_place_pts_raw live_slice_pts place_meta
  rw [hlay]
  isplit
  · iintro ⟨%id, %kind, %ba, %asz, %aal, %off, %sz', %al', %hp, #Hi, Hs⟩
    have hsz : sz' = sz := by cases hp.2.2.2.1; rfl
    have hal : al' = al := by cases hp.2.2.2.1; rfl
    subst hsz hal
    iexists id, off
    isplitr
    · iexists kind, ba, asz, aal, sz', al'
      isplitr; · { ipureintro; exact ⟨hp.1, hp.2.1, hp.2.2.1, hp.2.2.2.1, hp.2.2.2.2.1, hp.2.2.2.2.2.1⟩ }
      iexact Hi
    · isplitr; · { ipureintro; exact hp.2.2.2.2.2.2 }
      iexact Hs
  · iintro ⟨%id, %off, ⟨%kind, %ba, %asz, %aal, %sz', %al', %hp, #Hi⟩, %hlen, Hs⟩
    iexists id, kind, ba, asz, aal, off, sz', al'
    have hsz : sz' = sz := by cases hp.2.2.2.1; rfl
    isplitr
    · ipureintro
      exact ⟨hp.1, hp.2.1, hp.2.2.1, hp.2.2.2.1, hp.2.2.2.2.1, hp.2.2.2.2.2, hsz ▸ hlen⟩
    iframe Hi Hs

omit [InvGS_gen hlc GF] [LLBCBaseGS GF] in
private theorem place_meta_unpack_info' (p : MrPlace) (ty : Ty) (id : AllocId) (off : Offset) :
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

omit [Target T] [InvGS_gen hlc GF] [LLBCBaseGS GF] in
private theorem live_slice_pts_extract_hasz'
    (id : AllocId) (off : Offset) (dq : DFrac)
    (kind : AllocationKind) (ba : Address) (asz : Size) (aal : Align)
    {bs : List ByteVal} (hne : bs.length > 0) :
    alloc_info (T := T) id kind ba asz aal ∗ live_slice_pts (T := T) id off dq bs ⊢@{IProp GF}
      ⌜asz.bytesNat > 0⌝ := by
  cases bs with
  | nil => simp at hne
  | cons b bs' =>
    unfold live_slice_pts live_byte_pts
    rw [BigSepL.bigSepL_cons.to_eq]
    iintro ⟨#Hi, ⟨%kind', %ba', %asz', %aal', %hpos, #Hi', _, _⟩, _⟩
    ihave %heq := alloc_info_agree id kind kind' ba ba' asz asz' aal aal' $$ Hi Hi'
    obtain ⟨rfl, rfl, rfl, rfl⟩ := heq
    ipureintro; exact hpos

omit [Target T] [InvGS_gen hlc GF] [LLBCBaseGS GF] in
private theorem bigSepL_live_slice_pts_extract_hasz'
    {α : Type _} (xs : List α) (f_off : α → Offset) (f_bs : α → List ByteVal)
    (id : AllocId) (dq : DFrac)
    (kind : AllocationKind) (ba : Address) (asz : Size) (aal : Align)
    (hsum : (xs.map (fun x => (f_bs x).length)).sum > 0) :
    alloc_info (T := T) id kind ba asz aal ∗
      ([∗list] x ∈ xs, live_slice_pts (T := T) id (f_off x) dq (f_bs x)) ⊢@{IProp GF}
      ⌜asz.bytesNat > 0⌝ := by
  induction xs with
  | nil => simp at hsum
  | cons x xs' ih =>
    rw [BigSepL.bigSepL_cons.to_eq]
    simp only [List.map_cons, List.sum_cons] at hsum
    by_cases hx : (f_bs x).length > 0
    · iintro ⟨#Hi, Hx, _⟩
      iapply (live_slice_pts_extract_hasz' id (f_off x) dq kind ba asz aal hx)
      iframe Hi Hx
    · have hxs : (xs'.map (fun x => (f_bs x).length)).sum > 0 := by omega
      iintro ⟨#Hi, _, Hxs⟩
      iapply (ih hxs)
      iframe Hi Hxs

omit [Target T] [InvGS_gen hlc GF] [LLBCBaseGS GF] in
private theorem bigSepL_live_slice_pts_nil'
    {α : Type _} (xs : List α) (f_off : α → Offset) (f_bs : α → List ByteVal)
    (id : AllocId) (dq : DFrac)
    (hnil : ∀ x ∈ xs, f_bs x = []) :
    ([∗list] x ∈ xs, live_slice_pts (T := T) id (f_off x) dq (f_bs x)) ⊣⊢@{IProp GF} iprop(emp) := by
  induction xs with
  | nil => rw [BigSepL.bigSepL_nil.to_eq]; exact BIBase.BiEntails.rfl
  | cons x xs' ih =>
    rw [BigSepL.bigSepL_cons.to_eq, hnil x (by simp),
      (live_slice_pts_nil (T := T) (GF := GF) id (f_off x) dq).to_eq]
    have hih := ih (fun y hy => hnil y (by simp [hy]))
    rw [hih.to_eq]
    isplit
    · iintro ⟨_, _⟩; itrivial
    · iintro _; isplitr <;> itrivial

omit [InvGS_gen hlc GF] [LLBCBaseGS GF] in
private theorem bigSepL_live_slice_pts_iff_raw_and_alive'
    {α : Type _} (xs : List α) (f_off : α → Offset) (f_bs : α → List ByteVal)
    (id : AllocId) (dq : DFrac)
    (kind : AllocationKind) (ba : Address) (asz : Size) (aal : Align)
    (hasz : asz.bytesNat > 0) :
    alloc_info (T := T) id kind ba asz aal ∗
      ([∗list] x ∈ xs, live_slice_pts (T := T) id (f_off x) dq (f_bs x)) ⊣⊢@{IProp GF}
      alloc_info (T := T) id kind ba asz aal ∗
        ([∗list] x ∈ xs, alloc_slice_pts id (f_off x) dq (f_bs x)) ∗
        alloc_alive_nat T id kind asz dq (qp_nat_inv asz.bytesNat hasz)
          ((xs.map (fun x => (f_bs x).length)).sum) := by
  induction xs with
  | nil =>
    rw [BigSepL.bigSepL_nil.to_eq, BigSepL.bigSepL_nil.to_eq]
    simp only [List.map_nil, List.sum_nil]
    rw [(alloc_alive_nat_zero (T := T) (GF := GF) id kind asz dq (qp_nat_inv asz.bytesNat hasz)).to_eq]
    isplit
    · iintro ⟨#Hi, _⟩; isplitr; · iexact Hi
      isplitr <;> itrivial
    · iintro ⟨#Hi, _, _⟩; isplitr; · iexact Hi
      itrivial
  | cons x xs' ih =>
    rw [BigSepL.bigSepL_cons.to_eq, BigSepL.bigSepL_cons.to_eq]
    simp only [List.map_cons, List.sum_cons]
    have hadd : (alloc_alive_nat (GF := GF) T id kind asz dq (qp_nat_inv asz.bytesNat hasz)
        ((f_bs x).length + (xs'.map (fun x => (f_bs x).length)).sum)) ⊣⊢
        (alloc_alive_nat T id kind asz dq (qp_nat_inv asz.bytesNat hasz) (f_bs x).length ∗
         alloc_alive_nat T id kind asz dq (qp_nat_inv asz.bytesNat hasz)
           (xs'.map (fun x => (f_bs x).length)).sum) :=
      alloc_alive_nat_add id kind asz dq (qp_nat_inv asz.bytesNat hasz) _ _
    have hx := live_slice_pts_iff_raw_and_alive_nat (T := T) (GF := GF) id (f_off x) dq kind ba asz aal hasz (f_bs x)
    isplit
    · iintro ⟨#Hi, Hx, Hxs⟩
      ihave H1 := hx.mp $$ [Hi Hx]; · iframe Hi Hx
      icases H1 with ⟨_, Hrx, Hax⟩
      ihave H2 := ih.mp $$ [Hi Hxs]; · iframe Hi Hxs
      icases H2 with ⟨_, Hrxs, Haxs⟩
      isplitr; · iexact Hi
      iframe Hrx Hrxs
      iapply hadd.mpr; iframe Hax Haxs
    · iintro ⟨#Hi, ⟨Hrx, Hrxs⟩, Ha⟩
      ihave Ha2 := hadd.mp $$ Ha
      icases Ha2 with ⟨Hax, Haxs⟩
      ihave H1 := hx.mpr $$ [Hi Hrx Hax]; · iframe Hi Hrx Hax
      icases H1 with ⟨_, Hx⟩
      ihave H2 := ih.mpr $$ [Hi Hrxs Haxs]; · iframe Hi Hrxs Haxs
      icases H2 with ⟨_, Hxs⟩
      iframe Hi Hx Hxs

omit [InvGS_gen hlc GF] [LLBCBaseGS GF] in
/-- Split a live byte slice across arbitrary pairwise-disjoint intervals and complement gaps. -/
theorem live_slice_pts_split_intervals
    (id : AllocId) (off : Offset) (dq : DFrac) (totalSize : Size)
    (ivs : List (Offset × Size)) (bs : List ByteVal)
    (kind : AllocationKind) (ba : Address) (asz : Size) (aal : Align)
    (hb : ∀ iv ∈ ivs, iv.1.raw + iv.2.raw ≤ totalSize.raw)
    (hpw : List.Pairwise (fun a b => a.1.raw + a.2.raw ≤ b.1.raw ∨ b.1.raw + b.2.raw ≤ a.1.raw) ivs)
    (hlen : bs.length = totalSize.raw) :
    alloc_info (T := T) id kind ba asz aal ∗ live_slice_pts (T := T) id off dq bs ⊣⊢@{IProp GF}
      alloc_info (T := T) id kind ba asz aal ∗
        ([∗list] iv ∈ ivs,
          live_slice_pts (T := T) id ⟨off.bytesNat + iv.1.bytesNat⟩ dq
            (subsliceBytes bs iv.1.bytesNat iv.2.bytesNat)) ∗
        ([∗list] g ∈ complementGaps totalSize ivs,
          live_slice_pts (T := T) id ⟨off.bytesNat + g.1.bytesNat⟩ dq
            (subsliceBytes bs g.1.bytesNat g.2.bytesNat)) := by
  have hsplit := alloc_slice_pts_split_intervals (T := T) (GF := GF) id off dq totalSize ivs bs hb hpw hlen
  have hiv_len : (ivs.map (fun iv => (subsliceBytes bs iv.1.bytesNat iv.2.bytesNat).length)).sum =
      (ivs.map (fun iv => iv.2.bytesNat)).sum := by
    congr 1; apply List.map_congr_left
    intro iv hiv; exact subsliceBytes_length bs iv.1.bytesNat iv.2.bytesNat (hlen ▸ hb iv hiv)
  have hg_len : ((complementGaps totalSize ivs).map (fun g => (subsliceBytes bs g.1.bytesNat g.2.bytesNat).length)).sum =
      ((complementGaps totalSize ivs).map (fun g => g.2.bytesNat)).sum := by
    congr 1; apply List.map_congr_left
    intro g hg
    have hgb := (complementGaps_mem_bounded totalSize ivs hb hpw g hg).1
    exact subsliceBytes_length bs g.1.bytesNat g.2.bytesNat (hlen ▸ hgb)
  have hsum := complementGaps_sum totalSize ivs hb hpw
  by_cases hzero : totalSize.bytesNat = 0
  · have hlen0 : bs.length = 0 := by simpa [Size.bytesNat] using hlen.trans hzero
    have hbs0 : bs = [] := List.eq_nil_of_length_eq_zero hlen0
    have hiv0 : ∀ iv ∈ ivs, subsliceBytes ([] : List ByteVal) iv.1.bytesNat iv.2.bytesNat = [] := by
      intro iv hiv
      apply List.eq_nil_of_length_eq_zero
      have h1 := subsliceBytes_length ([] : List ByteVal) iv.1.bytesNat iv.2.bytesNat (by
        have := hb iv hiv; simp only [Size.bytesNat] at hzero ⊢; simp; omega)
      have h2 := hb iv hiv
      simp only [Size.bytesNat] at hzero h1 ⊢; omega
    have hg0 : ∀ g ∈ complementGaps totalSize ivs, subsliceBytes ([] : List ByteVal) g.1.bytesNat g.2.bytesNat = [] := by
      intro g hg
      apply List.eq_nil_of_length_eq_zero
      have hgb := (complementGaps_mem_bounded totalSize ivs hb hpw g hg).1
      have h1 := subsliceBytes_length ([] : List ByteVal) g.1.bytesNat g.2.bytesNat (by
        simp only [Size.bytesNat] at hzero ⊢; simp; omega)
      simp only [Size.bytesNat] at hzero h1 ⊢; omega
    subst hbs0
    rw [(live_slice_pts_nil (T := T) (GF := GF) id off dq).to_eq]
    rw [(bigSepL_live_slice_pts_nil' ivs (fun iv => ⟨off.bytesNat + iv.1.bytesNat⟩)
      (fun iv => subsliceBytes ([] : List ByteVal) iv.1.bytesNat iv.2.bytesNat) id dq hiv0).to_eq]
    rw [(bigSepL_live_slice_pts_nil' (complementGaps totalSize ivs) (fun g => ⟨off.bytesNat + g.1.bytesNat⟩)
      (fun g => subsliceBytes ([] : List ByteVal) g.1.bytesNat g.2.bytesNat) id dq hg0).to_eq]
    isplit
    · iintro ⟨#Hi, _⟩; isplitr; · iexact Hi
      isplitr <;> itrivial
    · iintro ⟨#Hi, _, _⟩; isplitr; · iexact Hi
      itrivial
  · have hpos : totalSize.bytesNat > 0 := by omega
    by_cases hasz : asz.bytesNat > 0
    · have hall := live_slice_pts_iff_raw_and_alive_nat (T := T) (GF := GF) id off dq kind ba asz aal hasz bs
      have hivs := bigSepL_live_slice_pts_iff_raw_and_alive' (GF := GF) ivs
        (fun iv => ⟨off.bytesNat + iv.1.bytesNat⟩)
        (fun iv => subsliceBytes bs iv.1.bytesNat iv.2.bytesNat) id dq kind ba asz aal hasz
      have hgs := bigSepL_live_slice_pts_iff_raw_and_alive' (GF := GF) (complementGaps totalSize ivs)
        (fun g => ⟨off.bytesNat + g.1.bytesNat⟩)
        (fun g => subsliceBytes bs g.1.bytesNat g.2.bytesNat) id dq kind ba asz aal hasz
      have hadd : alloc_alive_nat (GF := GF) T id kind asz dq (qp_nat_inv asz.bytesNat hasz) bs.length ⊣⊢
          alloc_alive_nat T id kind asz dq (qp_nat_inv asz.bytesNat hasz)
            (ivs.map (fun iv => (subsliceBytes bs iv.1.bytesNat iv.2.bytesNat).length)).sum ∗
          alloc_alive_nat T id kind asz dq (qp_nat_inv asz.bytesNat hasz)
            ((complementGaps totalSize ivs).map (fun g => (subsliceBytes bs g.1.bytesNat g.2.bytesNat).length)).sum := by
        rw [hiv_len, hg_len, hlen]
        change alloc_alive_nat (GF := GF) T id kind asz dq (qp_nat_inv asz.bytesNat hasz) totalSize.bytesNat ⊣⊢ _
        rw [← hsum]
        exact alloc_alive_nat_add id kind asz dq (qp_nat_inv asz.bytesNat hasz) _ _
      isplit
      · iintro ⟨#Hi, Hs⟩
        ihave H1 := hall.mp $$ [Hi Hs]; · iframe Hi Hs
        icases H1 with ⟨_, Hr, Ha⟩
        ihave H2 := hsplit.mp $$ Hr; icases H2 with ⟨Hrivs, Hrgs⟩
        ihave H3 := hadd.mp $$ Ha; icases H3 with ⟨Haivs, Hags⟩
        ihave Hivs := hivs.mpr $$ [Hi Hrivs Haivs]; · iframe Hi Hrivs Haivs
        icases Hivs with ⟨_, Hivs'⟩
        ihave Hgs := hgs.mpr $$ [Hi Hrgs Hags]; · iframe Hi Hrgs Hags
        icases Hgs with ⟨_, Hgs'⟩
        iframe Hi Hivs' Hgs'
      · iintro ⟨#Hi, Hivs, Hgs⟩
        ihave H1 := hivs.mp $$ [Hi Hivs]; · iframe Hi Hivs
        icases H1 with ⟨_, Hrivs, Haivs⟩
        ihave H2 := hgs.mp $$ [Hi Hgs]; · iframe Hi Hgs
        icases H2 with ⟨_, Hrgs, Hags⟩
        ihave H3 := hall.mpr $$ [Hi Hrivs Hrgs Haivs Hags]
        · iframe Hi
          isplitl [Hrivs Hrgs]
          · iapply hsplit.mpr; iframe Hrivs Hrgs
          · iapply hadd.mpr; iframe Haivs Hags
        icases H3 with ⟨_, Hs⟩
        iframe Hi Hs
    · isplit
      · iintro ⟨#Hi, Hs⟩
        ihave %hcontra := (live_slice_pts_extract_hasz' id off dq kind ba asz aal (by
          rw [hlen]; simpa [Size.bytesNat] using hpos)) $$ [Hi Hs]
        · iframe Hi Hs
        exact False.elim (hasz hcontra)
      · iintro ⟨#Hi, Hivs, Hgs⟩
        by_cases h1 : (ivs.map (fun iv => (subsliceBytes bs iv.1.bytesNat iv.2.bytesNat).length)).sum > 0
        · ihave %hcontra := (bigSepL_live_slice_pts_extract_hasz' ivs
            (fun iv => ⟨off.bytesNat + iv.1.bytesNat⟩)
            (fun iv => subsliceBytes bs iv.1.bytesNat iv.2.bytesNat) id dq kind ba asz aal h1) $$ [Hi Hivs]
          · iframe Hi Hivs
          exact False.elim (hasz hcontra)
        · have h2 : ((complementGaps totalSize ivs).map
              (fun g => (subsliceBytes bs g.1.bytesNat g.2.bytesNat).length)).sum > 0 := by
            rw [hg_len]; rw [hiv_len] at h1; omega
          ihave %hcontra := (bigSepL_live_slice_pts_extract_hasz' (complementGaps totalSize ivs)
            (fun g => ⟨off.bytesNat + g.1.bytesNat⟩)
            (fun g => subsliceBytes bs g.1.bytesNat g.2.bytesNat) id dq kind ba asz aal h2) $$ [Hi Hgs]
          · iframe Hi Hgs
          exact False.elim (hasz hcontra)

omit [InvGS_gen hlc GF] [LLBCBaseGS GF] in
/-- Recombine interval and complement-gap `live_slice_pts` into a single `live_slice_pts`. -/
theorem live_slice_pts_recombine_intervals
    (id : AllocId) (off : Offset) (dq : DFrac) (totalSize : Size)
    (ivs : List (Offset × Size)) (f_iv f_g : Offset × Size → List ByteVal)
    (kind : AllocationKind) (ba : Address) (asz : Size) (aal : Align)
    (hb : ∀ iv ∈ ivs, iv.1.raw + iv.2.raw ≤ totalSize.raw)
    (hpw : List.Pairwise (fun a b => a.1.raw + a.2.raw ≤ b.1.raw ∨ b.1.raw + b.2.raw ≤ a.1.raw) ivs)
    (hl_iv : ∀ iv ∈ ivs, (f_iv iv).length = iv.2.raw)
    (hl_g : ∀ g ∈ complementGaps totalSize ivs, (f_g g).length = g.2.raw) :
    alloc_info (T := T) id kind ba asz aal ∗
      ([∗list] iv ∈ ivs, live_slice_pts (T := T) id ⟨off.bytesNat + iv.1.bytesNat⟩ dq (f_iv iv)) ∗
      ([∗list] g ∈ complementGaps totalSize ivs, live_slice_pts (T := T) id ⟨off.bytesNat + g.1.bytesNat⟩ dq (f_g g)) ⊢@{IProp GF}
      ∃ bs : List ByteVal,
        ⌜bs.length = totalSize.raw ∧
          (∀ iv ∈ ivs, subsliceBytes bs iv.1.bytesNat iv.2.bytesNat = f_iv iv) ∧
          (∀ g ∈ complementGaps totalSize ivs, subsliceBytes bs g.1.bytesNat g.2.bytesNat = f_g g)⌝ ∗
        live_slice_pts (T := T) id off dq bs := by
  have hrec := alloc_slice_pts_recombine_intervals (T := T) (GF := GF) id off dq totalSize ivs f_iv f_g hb hpw hl_iv hl_g
  have hiv_len : (ivs.map (fun iv => (f_iv iv).length)).sum = (ivs.map (fun iv => iv.2.bytesNat)).sum := by
    congr 1; apply List.map_congr_left; intro iv hiv; exact hl_iv iv hiv
  have hg_len : ((complementGaps totalSize ivs).map (fun g => (f_g g).length)).sum =
      ((complementGaps totalSize ivs).map (fun g => g.2.bytesNat)).sum := by
    congr 1; apply List.map_congr_left; intro g hg; exact hl_g g hg
  have hsum := complementGaps_sum totalSize ivs hb hpw
  by_cases hzero : totalSize.bytesNat = 0
  · iintro ⟨#Hi, _, _⟩
    iexists []
    isplitr
    · ipureintro
      have hlen0 : ([] : List ByteVal).length = totalSize.raw := by simpa [Size.bytesNat] using hzero.symm
      refine ⟨hlen0, ?_, ?_⟩
      · intro iv hiv
        have hlen1 : (f_iv iv).length = 0 := by have hA := hl_iv iv hiv; have hB := hb iv hiv; simp only [Size.bytesNat] at hzero hA ⊢; omega
        have h1 : iv.2.bytesNat = 0 := by have hB := hb iv hiv; simp only [Size.bytesNat] at hzero ⊢; omega
        rw [List.eq_nil_of_length_eq_zero hlen1, h1]; simp [subsliceBytes]
      · intro g hg
        have hgb := (complementGaps_mem_bounded totalSize ivs hb hpw g hg).1
        have hlen1 : (f_g g).length = 0 := by have hA := hl_g g hg; simp only [Size.bytesNat] at hzero hA ⊢; omega
        have h1 : g.2.bytesNat = 0 := by simp only [Size.bytesNat] at hzero ⊢; omega
        rw [List.eq_nil_of_length_eq_zero hlen1, h1]; simp [subsliceBytes]
    · rw [(live_slice_pts_nil (T := T) (GF := GF) id off dq).to_eq]; itrivial
  · have hpos : totalSize.bytesNat > 0 := by omega
    by_cases hasz : asz.bytesNat > 0
    · have hivs := bigSepL_live_slice_pts_iff_raw_and_alive' (GF := GF) ivs
        (fun iv => ⟨off.bytesNat + iv.1.bytesNat⟩) f_iv id dq kind ba asz aal hasz
      have hgs := bigSepL_live_slice_pts_iff_raw_and_alive' (GF := GF) (complementGaps totalSize ivs)
        (fun g => ⟨off.bytesNat + g.1.bytesNat⟩) f_g id dq kind ba asz aal hasz
      iintro ⟨#Hi, Hivs, Hgs⟩
      ihave H1 := hivs.mp $$ [Hi Hivs]; · iframe Hi Hivs
      icases H1 with ⟨_, Hrivs, Haivs⟩
      ihave H2 := hgs.mp $$ [Hi Hgs]; · iframe Hi Hgs
      icases H2 with ⟨_, Hrgs, Hags⟩
      ihave Hbs := hrec $$ [Hrivs Hrgs]; · iframe Hrivs Hrgs
      icases Hbs with ⟨%bs, %hbs, Hraw⟩
      iexists bs
      isplitr; · { ipureintro; exact hbs }
      have hall := live_slice_pts_iff_raw_and_alive_nat (T := T) (GF := GF) id off dq kind ba asz aal hasz bs
      have hadd : alloc_alive_nat (GF := GF) T id kind asz dq (qp_nat_inv asz.bytesNat hasz)
          (ivs.map (fun iv => (f_iv iv).length)).sum ∗
          alloc_alive_nat T id kind asz dq (qp_nat_inv asz.bytesNat hasz)
          ((complementGaps totalSize ivs).map (fun g => (f_g g).length)).sum ⊢
          alloc_alive_nat T id kind asz dq (qp_nat_inv asz.bytesNat hasz) bs.length := by
        rw [hiv_len, hg_len, hbs.1]
        change _ ⊢ alloc_alive_nat (GF := GF) T id kind asz dq (qp_nat_inv asz.bytesNat hasz) totalSize.bytesNat
        rw [← hsum]
        exact (alloc_alive_nat_add id kind asz dq (qp_nat_inv asz.bytesNat hasz) _ _).2
      ihave Hfin := hall.mpr $$ [Hi Hraw Haivs Hags]
      · iframe Hi Hraw; iapply hadd; iframe Haivs Hags
      icases Hfin with ⟨_, Hs⟩
      iexact Hs
    · iintro ⟨#Hi, Hivs, Hgs⟩
      by_cases h1 : (ivs.map (fun iv => (f_iv iv).length)).sum > 0
      · ihave %hcontra := (bigSepL_live_slice_pts_extract_hasz' ivs
          (fun iv => ⟨off.bytesNat + iv.1.bytesNat⟩) f_iv id dq kind ba asz aal h1) $$ [Hi Hivs]
        · iframe Hi Hivs
        exact False.elim (hasz hcontra)
      · have h2 : ((complementGaps totalSize ivs).map (fun g => (f_g g).length)).sum > 0 := by
          rw [hg_len]; rw [hiv_len] at h1; omega
        ihave %hcontra := (bigSepL_live_slice_pts_extract_hasz' (complementGaps totalSize ivs)
          (fun g => ⟨off.bytesNat + g.1.bytesNat⟩) f_g id dq kind ba asz aal h2) $$ [Hi Hgs]
        · iframe Hi Hgs
        exact False.elim (hasz hcontra)

/-! ### Part 1A: Array Raw Splitting & Recombination -/

omit [InvGS_gen hlc GF] [LLBCBaseGS GF] [Target T] in
private theorem alloc_slice_pts_array_split
    (id : AllocId) (off : Offset) (dq : DFrac) (elemSz : Size) (bs : List ByteVal) :
    ∀ (k m : Nat),
      bs.length = (k + m) * elemSz.bytesNat →
      (alloc_slice_pts (T := T) id ⟨off.bytesNat + k * elemSz.bytesNat⟩ dq
          (bs.drop (k * elemSz.bytesNat)) : IProp GF) ⊣⊢
        ([∗list] i ∈ List.range' k m,
          alloc_slice_pts (T := T) id ⟨off.bytesNat + i * elemSz.bytesNat⟩ dq
            (subsliceBytes bs (i * elemSz.bytesNat) elemSz.bytesNat))
  | k, 0, hlen => by
    have hnil : bs.drop (k * elemSz.bytesNat) = [] := by
      apply List.eq_nil_of_length_eq_zero
      simp [List.length_drop, hlen]
    rw [hnil, List.range'_zero, BigSepL.bigSepL_nil.to_eq]
    unfold alloc_slice_pts; exact BIBase.BiEntails.rfl
  | k, m + 1, hlen => by
    have hdrop_len : elemSz.bytesNat ≤ (bs.drop (k * elemSz.bytesNat)).length := by
      simp only [List.length_drop, hlen]
      have : (k + (m + 1)) * elemSz.bytesNat = k * elemSz.bytesNat + elemSz.bytesNat + m * elemSz.bytesNat := by
        simp only [Nat.add_mul, Nat.one_mul]; omega
      omega
    have hsplit := alloc_slice_pts_split_at (T := T) (GF := GF) id
      ⟨off.bytesNat + k * elemSz.bytesNat⟩ dq (bs.drop (k * elemSz.bytesNat)) elemSz.bytesNat hdrop_len
    have htake : (bs.drop (k * elemSz.bytesNat)).take elemSz.bytesNat =
        subsliceBytes bs (k * elemSz.bytesNat) elemSz.bytesNat := rfl
    have hdrop2 : (bs.drop (k * elemSz.bytesNat)).drop elemSz.bytesNat =
        bs.drop ((k + 1) * elemSz.bytesNat) := by
      rw [List.drop_drop, Nat.add_comm k 1, Nat.add_mul, Nat.one_mul, Nat.add_comm elemSz.bytesNat]
    have hoff2 : ({ raw := ({ raw := off.bytesNat + k * elemSz.bytesNat } : Offset).bytesNat +
        elemSz.bytesNat } : Offset) = ⟨off.bytesNat + (k + 1) * elemSz.bytesNat⟩ := by
      simp only [Size.bytesNat]; congr 1; rw [Nat.add_mul, Nat.one_mul, Nat.add_assoc]
    rw [htake, hdrop2, hoff2] at hsplit
    have ih := alloc_slice_pts_array_split id off dq elemSz bs (k + 1) m (by rw [hlen]; congr 1; omega)
    rw [List.range'_succ, BigSepL.bigSepL_cons.to_eq]
    exact hsplit.trans (BI.sep_congr .rfl ih)

omit [InvGS_gen hlc GF] [LLBCBaseGS GF] in
private theorem bigSepL_range_array_raw_iff_slice
    (env : GlobalEnv (BasicMem T)) (p : MrPlace) (dq : DFrac)
    (id : AllocId) (off : Offset) (baseTy elem : Ty) (elemSz : Size) (elemAl : Align)
    (bs : List ByteVal)
    (helay : elem.layout? T = some (.Sized elemSz elemAl))
    (hdvd : elemSz.bytes % elemAl.bytes = 0)
    (hal_p : elemAl.isAligned p.ptr.thin_pointer.addr = true) :
    ∀ (idxs : List Nat),
      (∀ i ∈ idxs, i * elemSz.bytesNat + elemSz.bytesNat ≤ bs.length) →
      place_meta T p baseTy id off ∗
        ([∗list] i ∈ idxs,
          live_slice_pts (T := T) id ⟨off.bytesNat + i * elemSz.bytesNat⟩ dq
            (subsliceBytes bs (i * elemSz.bytesNat) elemSz.bytesNat)) ⊣⊢@{IProp GF}
      place_meta T p baseTy id off ∗
        ([∗list] i ∈ idxs,
          live_place_pts_raw T env (placeOffset p ⟨i * elemSz.raw⟩) dq
            (subsliceBytes bs (i * elemSz.bytesNat) elemSz.bytesNat) elem)
  | [], _ => by
    rw [BigSepL.bigSepL_nil.to_eq, BigSepL.bigSepL_nil.to_eq]; exact BIBase.BiEntails.rfl
  | i :: is, hfit => by
    have ih := bigSepL_range_array_raw_iff_slice env p dq id off baseTy elem elemSz elemAl bs helay hdvd hal_p is
      (fun j hj => hfit j (List.mem_cons_of_mem _ hj))
    have hsub_len : (subsliceBytes bs (i * elemSz.bytesNat) elemSz.bytesNat).length = elemSz.bytesNat :=
      subsliceBytes_length bs (i * elemSz.bytesNat) elemSz.bytesNat (hfit i (by simp))
    have hal_i : elemAl.isAligned (p.ptr.thin_pointer.addr + (⟨i * elemSz.raw⟩ : Offset).bytes) = true :=
      array_elem_aligned_step hal_p hdvd i
    have hshift := place_meta_shift (GF := GF) T p baseTy elem id off ⟨i * elemSz.raw⟩ elemSz elemAl helay hal_i
    have hshift' : place_meta (GF := GF) T p baseTy id off ⊢
        place_meta T (placeOffset p ⟨i * elemSz.raw⟩) elem id ⟨off.bytesNat + i * elemSz.bytesNat⟩ := by
      simpa [Size.bytesNat] using hshift
    have hraw := live_place_pts_raw_iff_slice (GF := GF) env (placeOffset p ⟨i * elemSz.raw⟩) dq
      (subsliceBytes bs (i * elemSz.bytesNat) elemSz.bytesNat) elem elemSz elemAl helay
    rw [BigSepL.bigSepL_cons.to_eq, BigSepL.bigSepL_cons.to_eq]
    isplit
    · iintro ⟨#Hm, H0, Hrest⟩
      ihave ⟨_, Hrest'⟩ := ih.mp $$ [Hrest]; · iframe Hm Hrest
      isplitr; · iexact Hm
      isplitl [H0]
      · iapply hraw.mpr
        iexists id, ⟨off.bytesNat + i * elemSz.bytesNat⟩
        isplitr; · iapply hshift'; iexact Hm
        isplitr; · ipureintro; exact hsub_len
        iexact H0
      · iexact Hrest'
    · iintro ⟨#Hm, H0, Hrest⟩
      ihave ⟨_, Hrest'⟩ := ih.mpr $$ [Hrest]; · iframe Hm Hrest
      icases hraw.mp $$ H0 with ⟨%id', %off', #Hm', _, Hsl⟩
      ihave Hm_sh := hshift' $$ Hm
      icases place_meta_agree T (placeOffset p ⟨i * elemSz.raw⟩) elem id id'
          ⟨off.bytesNat + i * elemSz.bytesNat⟩ off' $$ Hm_sh Hm' with ⟨%hid, %hoff⟩
      subst hid hoff
      iframe Hm Hsl Hrest'

omit [InvGS_gen hlc GF] [LLBCBaseGS GF] in
/-- Split `live_place_pts_raw` for an array `.Array elem count` into `place_meta` and per-element
    `live_place_pts_raw` slices of `bs`. -/
theorem live_place_pts_raw_array_split (env : GlobalEnv (BasicMem T)) (p : MrPlace) (dq : DFrac)
    (bs : List ByteVal) (elem : Ty) (count : Int) (elemSz : Size) (elemAl : Align)
    (hwf : (Ty.Array elem count).Wf T env.prog)
    (helay : elem.layout? T = some (.Sized elemSz elemAl)) :
    live_place_pts_raw T env p dq bs (.Array elem count) ⊢@{IProp GF}
      ∃ id off, place_meta T p (.Array elem count) id off ∗
        ⌜bs.length = count.toNat * elemSz.bytesNat⌝ ∗
        ([∗list] i ∈ List.range count.toNat,
          live_place_pts_raw T env (placeOffset p ⟨i * elemSz.raw⟩) dq
            (subsliceBytes bs (i * elemSz.bytesNat) elemSz.bytesNat) elem) := by
  obtain ⟨_, _, hdvd, hlay_arr⟩ := Ty.wf_array_layout T env.prog elem count elemSz elemAl hwf helay
  let totalSz : Size := ⟨count.toNat * elemSz.raw⟩
  iintro Hraw
  icases (live_place_pts_raw_iff_slice env p dq bs (.Array elem count) totalSz elemAl hlay_arr).mp $$ Hraw with
    ⟨%id, %off, #Hm, %hlen, Hsl⟩
  have hfit : ∀ i ∈ List.range count.toNat, i * elemSz.bytesNat + elemSz.bytesNat ≤ bs.length := by
    intro i hi
    have hi_lt : i < count.toNat := List.mem_range.mp hi
    have hmul : (i + 1) * elemSz.bytesNat ≤ count.toNat * elemSz.bytesNat :=
      Nat.mul_le_mul_right _ hi_lt
    simpa [hlen, totalSz, Size.bytesNat, Nat.add_mul, Nat.one_mul] using hmul
  icases place_meta_layout_size T p (.Array elem count) id off $$ Hm with
    ⟨⟨%sz', %al', %hl', %hal_p⟩, _⟩
  rw [hlay_arr] at hl'; cases hl'
  have hconv := bigSepL_range_array_raw_iff_slice (GF := GF) env p dq id off (.Array elem count)
    elem elemSz elemAl bs helay hdvd hal_p (List.range count.toNat) hfit
  by_cases hzero : count.toNat * elemSz.bytesNat = 0
  · have hnil : ∀ i ∈ List.range count.toNat, subsliceBytes bs (i * elemSz.bytesNat) elemSz.bytesNat = [] := by
      intro i hi
      rcases Nat.mul_eq_zero.mp hzero with hc0 | he0
      · simp [hc0] at hi
      · simp [subsliceBytes, he0]
    ihave Hsl_nil : ([∗list] i ∈ List.range count.toNat,
        live_slice_pts (T := T) id ⟨off.bytesNat + i * elemSz.bytesNat⟩ dq
          (subsliceBytes bs (i * elemSz.bytesNat) elemSz.bytesNat)) $$ []
    · iapply (bigSepL_live_slice_pts_nil' (List.range count.toNat) _ _ id dq hnil).mpr; itrivial
    ihave ⟨_, Helems⟩ := hconv.mp $$ [Hm Hsl_nil]; · iframe Hm Hsl_nil
    iexists id, off; isplitr; · iexact Hm
    isplitr; · ipureintro; exact hlen
    iexact Helems
  · have hpos : bs.length > 0 := by simpa [hlen, totalSz, Size.bytesNat] using Nat.pos_of_ne_zero hzero
    icases place_meta_unpack_info' (GF := GF) p (.Array elem count) id off $$ Hm with
      ⟨⟨%kind, %ba, %asz, %aal, _, #Hi⟩, _⟩
    icases (live_slice_pts_extract_hasz' (GF := GF) id off dq kind ba asz aal hpos) $$ [Hi Hsl] with %hasz
    · iframe Hi Hsl
    icases (live_slice_pts_iff_raw_and_alive_nat (GF := GF) id off dq kind ba asz aal hasz bs).mp $$ [Hi Hsl] with
      ⟨_, Hraw_sl, Hal⟩
    · iframe Hi Hsl
    have hdrop0 : bs.drop (0 * elemSz.bytesNat) = bs := by simp
    have hmap_len : ((List.range count.toNat).map (fun i =>
        (subsliceBytes bs (i * elemSz.bytesNat) elemSz.bytesNat).length)).sum = bs.length := by
      have hmap : ((List.range count.toNat).map (fun i =>
          (subsliceBytes bs (i * elemSz.bytesNat) elemSz.bytesNat).length)) =
          List.replicate count.toNat elemSz.bytesNat := by
        apply List.ext_getElem <;> simp
        intro i hi
        exact subsliceBytes_length bs (i * elemSz.bytesNat) elemSz.bytesNat
          (hfit i (List.mem_range.mpr (by simpa using hi)))
      rw [hmap]
      have hrep : ∀ n a : Nat, (List.replicate n a).sum = n * a := fun n a => by
        induction n with | zero => simp | succ n ih => simp [List.replicate_succ, ih, Nat.succ_mul, Nat.add_comm]
      rw [hrep]; simpa [totalSz, Size.bytesNat] using hlen.symm
    have hhal_rw : alloc_alive_nat (GF := GF) T id kind asz dq (qp_nat_inv asz.bytesNat hasz) bs.length ⊢
        alloc_alive_nat T id kind asz dq (qp_nat_inv asz.bytesNat hasz)
          ((List.range count.toNat).map (fun i => (subsliceBytes bs (i * elemSz.bytesNat) elemSz.bytesNat).length)).sum := by
      rw [hmap_len]
    ihave Hal' := hhal_rw $$ Hal
    have has := (alloc_slice_pts_array_split (T := T) (GF := GF) id off dq elemSz bs 0 count.toNat
      (by simpa [totalSz, Size.bytesNat] using hlen)).mp
    have hoff0 : (⟨off.bytesNat + 0 * elemSz.bytesNat⟩ : Offset) = off := by cases off; simp [Size.bytesNat]
    rw [hoff0, hdrop0, ← List.range_eq_range'] at has
    ihave Hraw_elems := has $$ Hraw_sl
    ihave ⟨_, Hlive_elems⟩ := (bigSepL_live_slice_pts_iff_raw_and_alive' (GF := GF) (List.range count.toNat)
      (fun i => ⟨off.bytesNat + i * elemSz.bytesNat⟩)
      (fun i => subsliceBytes bs (i * elemSz.bytesNat) elemSz.bytesNat)
      id dq kind ba asz aal hasz).mpr $$ [Hi Hraw_elems Hal']
    · iframe Hi Hraw_elems Hal'
    ihave ⟨_, Helems⟩ := hconv.mp $$ [Hm Hlive_elems]; · iframe Hm Hlive_elems
    iexists id, off; isplitr; · iexact Hm
    isplitr; · ipureintro; exact hlen
    iexact Helems

omit [InvGS_gen hlc GF] [LLBCBaseGS GF] [Target T] in
theorem bss_flatten_subslice (elemSz : Nat) :
    ∀ (bss : List (List ByteVal)),
      (∀ b ∈ bss, b.length = elemSz) →
      bss.flatten.length = bss.length * elemSz ∧
      ∀ (i : Nat) (hi : i < bss.length),
        subsliceBytes bss.flatten (i * elemSz) elemSz = bss[i]'hi
  | [], _ => ⟨by simp, fun _ hi => absurd hi (Nat.not_lt_zero _)⟩
  | b :: bss', hlen => by
    have hb : b.length = elemSz := hlen b (by simp)
    have ih := bss_flatten_subslice elemSz bss' (fun x hx => hlen x (List.mem_cons_of_mem _ hx))
    refine ⟨by simp [hb, ih.1, Nat.succ_mul, Nat.add_comm], fun i hi => ?_⟩
    cases i with
    | zero =>
      simp only [List.flatten_cons, List.getElem_cons_zero, Nat.zero_mul, subsliceBytes, List.drop_zero]
      rw [List.take_append_of_le_length (by omega), List.take_of_length_le (by omega)]
    | succ j =>
      have hj : j < bss'.length := Nat.lt_of_succ_lt_succ hi
      simp only [List.flatten_cons, List.getElem_cons_succ, subsliceBytes]
      have hdrop : (b ++ bss'.flatten).drop ((j + 1) * elemSz) = bss'.flatten.drop (j * elemSz) := by
        rw [List.drop_append, List.drop_eq_nil_of_le (by rw [hb, Nat.add_mul, Nat.one_mul]; omega),
          List.nil_append, hb]
        congr 1; rw [Nat.add_mul, Nat.one_mul]; omega
      rw [hdrop]
      exact ih.2 j hj

omit [InvGS_gen hlc GF] [LLBCBaseGS GF] in
/-- Recombine a list of element-wise `live_place_pts_raw` into an array `live_place_pts_raw`
    over `bss.flatten`. -/
theorem live_place_pts_raw_array_recombine_bss (env : GlobalEnv (BasicMem T)) (p : MrPlace) (dq : DFrac)
    (elem : Ty) (count : Int) (elemSz : Size) (elemAl : Align)
    (id : AllocId) (off : Offset)
    (hwf : (Ty.Array elem count).Wf T env.prog)
    (helay : elem.layout? T = some (.Sized elemSz elemAl))
    (bss : List (List ByteVal))
    (hbss_len : bss.length = count.toNat)
    (hbss_sz : ∀ b ∈ bss, b.length = elemSz.bytesNat) :
    place_meta T p (.Array elem count) id off ∗
      ([∗list] i ↦ b ∈ bss,
        live_place_pts_raw T env (placeOffset p ⟨i * elemSz.raw⟩) dq b elem) ⊢@{IProp GF}
      live_place_pts_raw T env p dq bss.flatten (.Array elem count) := by
  obtain ⟨_, _, hdvd, hlay_arr⟩ := Ty.wf_array_layout T env.prog elem count elemSz elemAl hwf helay
  let totalSz : Size := ⟨count.toNat * elemSz.raw⟩
  obtain ⟨hflat_len, hflat_sub⟩ := bss_flatten_subslice elemSz.bytesNat bss hbss_sz
  have hfit : ∀ i ∈ List.range count.toNat, i * elemSz.bytesNat + elemSz.bytesNat ≤ bss.flatten.length := by
    intro i hi
    have hi_lt : i < count.toNat := List.mem_range.mp hi
    have hmul : (i + 1) * elemSz.bytesNat ≤ count.toNat * elemSz.bytesNat :=
      Nat.mul_le_mul_right _ hi_lt
    rw [hflat_len, hbss_len]; simpa [Nat.add_mul, Nat.one_mul] using hmul
  have hlist_conv : ∀ (k : Nat) (xs : List (List ByteVal)),
      (∀ b ∈ xs, b.length = elemSz.bytesNat) →
      (∀ (j : Nat) (hj : j < xs.length),
        subsliceBytes bss.flatten ((k + j) * elemSz.bytesNat) elemSz.bytesNat = xs[j]'hj) →
      ([∗list] j ↦ b ∈ xs,
        live_place_pts_raw T env (placeOffset p ⟨(k + j) * elemSz.raw⟩) dq b elem) ⊢@{IProp GF}
      ([∗list] i ∈ List.range' k xs.length,
        live_place_pts_raw T env (placeOffset p ⟨i * elemSz.raw⟩) dq
          (subsliceBytes bss.flatten (i * elemSz.bytesNat) elemSz.bytesNat) elem) := by
    intro k xs
    induction xs generalizing k with
    | nil =>
      intro _ _
      rw [BigSepL.bigSepL_nil.to_eq, List.length_nil, List.range'_zero, BigSepL.bigSepL_nil.to_eq]
    | cons x xs' ih =>
      intro hxs hsub
      rw [BigSepL.bigSepL_cons.to_eq, List.length_cons, List.range'_succ, BigSepL.bigSepL_cons.to_eq]
      have h0 := hsub 0 (by simp)
      simp only [Nat.add_zero, List.getElem_cons_zero] at h0
      have ih' := ih (k + 1) (fun y hy => hxs y (List.mem_cons_of_mem _ hy)) (fun j hj => by
        have hs := hsub (j + 1) (Nat.succ_lt_succ hj)
        simpa [Nat.add_assoc, Nat.add_comm 1 j] using hs)
      iintro ⟨H0, Hrest⟩
      isplitl [H0]
      · rw [h0]; iexact H0
      · have hcomm : (([∗list] j ↦ b ∈ xs',
            live_place_pts_raw T env (placeOffset p ⟨(k + (j + 1)) * elemSz.raw⟩) dq b elem) : IProp GF) =
            ([∗list] j ↦ b ∈ xs',
            live_place_pts_raw T env (placeOffset p ⟨(k + 1 + j) * elemSz.raw⟩) dq b elem) := by
          apply BigSepL.bigSepL_eq; intro j b _
          congr 3; exact congrArg (· * elemSz.raw) (by omega)
        iapply ih'
        have hcomm2 : (([∗list] j ↦ b ∈ xs',
            live_place_pts_raw T env (placeOffset p ⟨(k + (j + 1)) * elemSz.raw⟩) dq b elem) : IProp GF) ⊢
            ([∗list] j ↦ b ∈ xs',
            live_place_pts_raw T env (placeOffset p ⟨(k + 1 + j) * elemSz.raw⟩) dq b elem) := by
          rw [hcomm]
        iapply hcomm2; iexact Hrest
  iintro ⟨#Hm, Helems⟩
  icases place_meta_layout_size T p (.Array elem count) id off $$ Hm with
    ⟨⟨%sz', %al', %hl', %hal_p⟩, _⟩
  rw [hlay_arr] at hl'; cases hl'
  have hlen_tot : bss.flatten.length = totalSz.bytesNat := by rw [hflat_len, hbss_len]; rfl
  have hconv := bigSepL_range_array_raw_iff_slice (GF := GF) env p dq id off (.Array elem count)
    elem elemSz elemAl bss.flatten helay hdvd hal_p (List.range count.toNat) hfit
  have hlist_0 := hlist_conv 0 bss hbss_sz (fun j hj => by simpa using hflat_sub j hj)
  have hcomm0 : (([∗list] j ↦ b ∈ bss,
        live_place_pts_raw T env (placeOffset p ⟨(0 + j) * elemSz.raw⟩) dq b elem) : IProp GF) =
      ([∗list] j ↦ b ∈ bss,
        live_place_pts_raw T env (placeOffset p ⟨j * elemSz.raw⟩) dq b elem) := by
    apply BigSepL.bigSepL_eq; intro j b _; simp
  rw [hcomm0, hbss_len, ← List.range_eq_range'] at hlist_0
  ihave Helems_r := hlist_0 $$ Helems
  ihave ⟨_, Hsl_elems⟩ := hconv.mpr $$ [Hm Helems_r]; · iframe Hm Helems_r
  iapply (live_place_pts_raw_iff_slice env p dq bss.flatten (.Array elem count) totalSz elemAl hlay_arr).mpr
  iexists id, off; isplitr; · iexact Hm
  isplitr; · ipureintro; exact hlen_tot
  by_cases hzero : count.toNat * elemSz.bytesNat = 0
  · have hnil : bss.flatten = [] := List.eq_nil_of_length_eq_zero (by simpa [totalSz, Size.bytesNat] using hlen_tot.trans hzero)
    rw [hnil]; iapply (live_slice_pts_nil id off dq).mpr; itrivial
  · have hpos : count.toNat * elemSz.bytesNat > 0 := Nat.pos_of_ne_zero hzero
    icases place_meta_unpack_info' (GF := GF) p (.Array elem count) id off $$ Hm with
      ⟨⟨%kind, %ba, %asz, %aal, _, #Hi⟩, _⟩
    have hal_mul : ((List.range count.toNat).map (fun i =>
        (subsliceBytes bss.flatten (i * elemSz.bytesNat) elemSz.bytesNat).length)).sum =
        bss.flatten.length := by
      have hmap : ((List.range count.toNat).map (fun i => (subsliceBytes bss.flatten (i * elemSz.bytesNat) elemSz.bytesNat).length)) =
          List.replicate count.toNat elemSz.bytesNat := by
        apply List.ext_getElem <;> simp
        intro i hi
        exact subsliceBytes_length bss.flatten (i * elemSz.bytesNat) elemSz.bytesNat
          (hfit i (List.mem_range.mpr (by simpa using hi)))
      have hrep : ∀ n a : Nat, (List.replicate n a).sum = n * a := fun n a => by
        induction n with | zero => simp | succ n ih => simp [List.replicate_succ, ih, Nat.succ_mul, Nat.add_comm]
      rw [hmap, hrep, ← hbss_len, hflat_len]
    have hsum_pos : ((List.range count.toNat).map (fun i =>
        (subsliceBytes bss.flatten (i * elemSz.bytesNat) elemSz.bytesNat).length)).sum > 0 := by
      rw [hal_mul, hflat_len, hbss_len]; exact hpos
    icases (bigSepL_live_slice_pts_extract_hasz' (List.range count.toNat)
        (fun i => ⟨off.bytesNat + i * elemSz.bytesNat⟩)
        (fun i => subsliceBytes bss.flatten (i * elemSz.bytesNat) elemSz.bytesNat)
        id dq kind ba asz aal hsum_pos) $$ [Hi Hsl_elems] with %hasz
    · iframe Hi Hsl_elems
    icases (bigSepL_live_slice_pts_iff_raw_and_alive' (GF := GF) (List.range count.toNat)
        (fun i => ⟨off.bytesNat + i * elemSz.bytesNat⟩)
        (fun i => subsliceBytes bss.flatten (i * elemSz.bytesNat) elemSz.bytesNat)
        id dq kind ba asz aal hasz).mp $$ [Hi Hsl_elems] with ⟨_, Hraw_sl, Hal⟩
    · iframe Hi Hsl_elems
    have hhal_rw : alloc_alive_nat (GF := GF) T id kind asz dq (qp_nat_inv asz.bytesNat hasz)
        ((List.range count.toNat).map (fun i =>
          (subsliceBytes bss.flatten (i * elemSz.bytesNat) elemSz.bytesNat).length)).sum ⊢
        alloc_alive_nat T id kind asz dq (qp_nat_inv asz.bytesNat hasz) bss.flatten.length := by
      rw [hal_mul]
    ihave Hal' := hhal_rw $$ Hal
    have has := (alloc_slice_pts_array_split (T := T) (GF := GF) id off dq elemSz bss.flatten 0 count.toNat
      (by simpa [totalSz, Size.bytesNat] using hlen_tot)).mpr
    have hoff0 : (⟨off.bytesNat + 0 * elemSz.bytesNat⟩ : Offset) = off := by cases off; simp [Size.bytesNat]
    have hdrop0 : bss.flatten.drop (0 * elemSz.bytesNat) = bss.flatten := by simp
    rw [hoff0, hdrop0, ← List.range_eq_range'] at has
    ihave Hraw_full := has $$ Hraw_sl
    icases (live_slice_pts_iff_raw_and_alive_nat (GF := GF) id off dq kind ba asz aal hasz bss.flatten).mpr $$
      [Hraw_full Hal'] with ⟨_, Hres⟩
    · iframe Hi Hraw_full Hal'
    iexact Hres

/-! ### Part 1B: Tuple Raw Splitting & Recombination -/

omit [InvGS_gen hlc GF] [LLBCBaseGS GF] in
private theorem bigSepL_tuple_raw_iff_slices
    (env : GlobalEnv (BasicMem T)) (p : MrPlace) (dq : DFrac)
    (id : AllocId) (off : Offset) (baseTy : Ty) (bs : List ByteVal) :
    ∀ (fields : List (Offset × Ty)),
      (∀ f ∈ fields, ∀ fsz fal, f.2.layout? T = some (.Sized fsz fal) →
        fal.isAligned (p.ptr.thin_pointer.addr + f.1.bytes) = true) →
      (∀ f ∈ fields, ∃ fsz fal, f.2.layout? T = some (.Sized fsz fal) ∧ f.1.raw + fsz.raw ≤ bs.length) →
      place_meta T p baseTy id off ∗
        ([∗list] iv ∈ tupleFieldIntervals T fields,
          live_slice_pts (T := T) id ⟨off.bytesNat + iv.1.bytesNat⟩ dq
            (subsliceBytes bs iv.1.bytesNat iv.2.bytesNat)) ⊣⊢@{IProp GF}
      place_meta T p baseTy id off ∗
        ([∗list] f ∈ fields,
          live_place_pts_raw T env (placeOffset p f.1) dq
            (subsliceBytes bs f.1.bytesNat (tyBytesSize T f.2)) f.2)
  | [], _, _ => by
    simp only [tupleFieldIntervals, List.map_nil]
    rw [BigSepL.bigSepL_nil.to_eq, BigSepL.bigSepL_nil.to_eq]; exact BIBase.BiEntails.rfl
  | f :: fs, haligned, hfit => by
    rcases f with ⟨foff, fty⟩
    obtain ⟨fsz, fal, hlayf, hbound⟩ := hfit (foff, fty) (by simp)
    have hts : tyBytesSize T fty = fsz.bytesNat := by simp [tyBytesSize, hlayf]
    have htf : tupleFieldIntervals T ((foff, fty) :: fs) = (foff, fsz) :: tupleFieldIntervals T fs := by
      simp [tupleFieldIntervals, hlayf]
    have hal_f := haligned (foff, fty) (by simp) fsz fal hlayf
    have hshift := place_meta_shift (GF := GF) T p baseTy fty id off foff fsz fal hlayf hal_f
    have hraw := live_place_pts_raw_iff_slice (GF := GF) env (placeOffset p foff) dq
      (subsliceBytes bs foff.bytesNat fsz.bytesNat) fty fsz fal hlayf
    have hsub_len : (subsliceBytes bs foff.bytesNat fsz.bytesNat).length = fsz.bytesNat :=
      subsliceBytes_length bs foff.bytesNat fsz.bytesNat hbound
    have ih := bigSepL_tuple_raw_iff_slices env p dq id off baseTy bs fs
      (fun g hg => haligned g (List.mem_cons_of_mem _ hg))
      (fun g hg => hfit g (List.mem_cons_of_mem _ hg))
    rw [htf, BigSepL.bigSepL_cons.to_eq, BigSepL.bigSepL_cons.to_eq, hts]
    isplit
    · iintro ⟨#Hm, H0, Hrest⟩
      ihave ⟨_, Hrest'⟩ := ih.mp $$ [Hrest]; · iframe Hm Hrest
      isplitr; · iexact Hm
      isplitl [H0]
      · iapply hraw.mpr
        iexists id, ⟨off.bytesNat + foff.bytesNat⟩
        isplitr; · iapply hshift; iexact Hm
        isplitr; · ipureintro; exact hsub_len
        iexact H0
      · iexact Hrest'
    · iintro ⟨#Hm, H0, Hrest⟩
      ihave ⟨_, Hrest'⟩ := ih.mpr $$ [Hrest]; · iframe Hm Hrest
      icases hraw.mp $$ H0 with ⟨%id', %off', #Hm', _, Hsl⟩
      ihave Hm_sh := hshift $$ Hm
      icases place_meta_agree T (placeOffset p foff) fty id id'
          ⟨off.bytesNat + foff.bytesNat⟩ off' $$ Hm_sh Hm' with ⟨%hid, %hoff⟩
      subst hid hoff
      iframe Hm Hsl Hrest'

omit [InvGS_gen hlc GF] [LLBCBaseGS GF] [Target T] in
private theorem bigSepL_subslice_to_exists_slice
    (id : AllocId) (off : Offset) (dq : DFrac) (bs : List ByteVal) :
    ∀ (gs : List (Offset × Size)),
      (∀ g ∈ gs, g.1.raw + g.2.raw ≤ bs.length) →
      ([∗list] g ∈ gs,
        live_slice_pts (T := T) id ⟨off.bytesNat + g.1.bytesNat⟩ dq
          (subsliceBytes bs g.1.bytesNat g.2.bytesNat)) ⊢@{IProp GF}
      ([∗list] g ∈ gs,
        ∃ padBs : List ByteVal, ⌜padBs.length = g.2.bytesNat⌝ ∗
          live_slice_pts (T := T) id ⟨off.bytesNat + g.1.bytesNat⟩ dq padBs)
  | [], _ => by rw [BigSepL.bigSepL_nil.to_eq, BigSepL.bigSepL_nil.to_eq]
  | g :: gs, hb => by
    have hlen : (subsliceBytes bs g.1.bytesNat g.2.bytesNat).length = g.2.bytesNat :=
      subsliceBytes_length bs g.1.bytesNat g.2.bytesNat (hb g (by simp))
    have ih := bigSepL_subslice_to_exists_slice id off dq bs gs (fun x hx => hb x (List.mem_cons_of_mem _ hx))
    rw [BigSepL.bigSepL_cons.to_eq, BigSepL.bigSepL_cons.to_eq]
    iintro ⟨H0, Hrest⟩
    isplitl [H0]
    · iexists (subsliceBytes bs g.1.bytesNat g.2.bytesNat)
      isplitr; · ipureintro; exact hlen
      iexact H0
    · iapply ih; iexact Hrest

omit [InvGS_gen hlc GF] [LLBCBaseGS GF] in
/-- Split `live_place_pts_raw` for a sized tuple `.Tuple sizedFields head none` into `place_meta`,
    per-field `live_place_pts_raw` subslices of `bs`, and padding `live_slice_pts`. -/
theorem live_place_pts_raw_tuple_split (env : GlobalEnv (BasicMem T)) (p : MrPlace) (dq : DFrac)
    (bs : List ByteVal) (sizedFields : List (Offset × Ty)) (head : TupleHeadLayout)
    (hwf : (Ty.Tuple sizedFields head none).Wf T env.prog)
    (haligned : tupleFieldsAligned T p sizedFields = true) :
    live_place_pts_raw T env p dq bs (.Tuple sizedFields head none) ⊢@{IProp GF}
      ∃ id off, place_meta T p (.Tuple sizedFields head none) id off ∗
        ⌜bs.length = head.headSizeAndAlign.1.bytesNat⌝ ∗
        ([∗list] f ∈ sizedFields,
          live_place_pts_raw T env (placeOffset p f.1) dq
            (subsliceBytes bs f.1.bytesNat (tyBytesSize T f.2)) f.2) ∗
        ([∗list] g ∈ tuplePaddingGaps T head sizedFields,
          ∃ padBs : List ByteVal, ⌜padBs.length = g.2.bytesNat⌝ ∗
            live_slice_pts (T := T) id ⟨off.bytesNat + g.1.bytesNat⟩ dq padBs) := by
  let totalSize := head.headSizeAndAlign.1
  let totalAlign := head.headSizeAndAlign.2
  have hlay : (Ty.Tuple sizedFields head none).layout? T = some (.Sized totalSize totalAlign) := rfl
  obtain ⟨hf_wf, hpw⟩ := Ty.wf_tuple_none T env.prog sizedFields head hwf
  have hle_end : head.«end».raw ≤ totalSize.raw := Size.le_alignTo head.«end» head.align
  have hiv_b : ∀ iv ∈ tupleFieldIntervals T sizedFields, iv.1.raw + iv.2.raw ≤ totalSize.raw := by
    intro iv hiv
    simp only [tupleFieldIntervals, List.mem_map] at hiv
    rcases hiv with ⟨⟨o, fty⟩, hf_mem, rfl⟩
    obtain ⟨_, sz, al, hlayf, hbound⟩ := hf_wf (o, fty) hf_mem
    rw [hlayf]; dsimp only at hbound ⊢; omega
  have hiv_pw : (tupleFieldIntervals T sizedFields).Pairwise
      (fun a b => a.1.raw + a.2.raw ≤ b.1.raw ∨ b.1.raw + b.2.raw ≤ a.1.raw) := by
    unfold tupleFieldIntervals; rw [List.pairwise_map]
    refine hpw.imp ?_
    intro ⟨o1, t1⟩ ⟨o2, t2⟩ ⟨sza, ala, szb, alb, h1, h2, hor⟩
    dsimp only at h1 h2 hor ⊢; rw [h1, h2]; exact hor
  iintro Hraw
  icases (live_place_pts_raw_iff_slice env p dq bs (.Tuple sizedFields head none) totalSize totalAlign hlay).mp $$ Hraw with
    ⟨%id, %off, #Hm, %hlen, Hsl⟩
  icases place_meta_unpack_info' (GF := GF) p (.Tuple sizedFields head none) id off $$ Hm with
    ⟨⟨%kind, %ba, %asz, %aal, _, #Hi⟩, _⟩
  icases (live_slice_pts_split_intervals (GF := GF) id off dq totalSize (tupleFieldIntervals T sizedFields)
      bs kind ba asz aal hiv_b hiv_pw hlen).mp $$ [Hi Hsl] with ⟨_, Hivs, Hgaps⟩
  · iframe Hi Hsl
  have hconv := bigSepL_tuple_raw_iff_slices (GF := GF) env p dq id off (.Tuple sizedFields head none) bs
    sizedFields (tupleFieldsAligned_implies p sizedFields haligned) (fun f hf => by
      obtain ⟨_, fsz, fal, hlayf, hbound⟩ := hf_wf f hf
      exact ⟨fsz, fal, hlayf, by rw [hlen]; simp only [Size.bytesNat] at hbound ⊢; omega⟩)
  ihave ⟨_, Hfields⟩ := hconv.mp $$ [Hm Hivs]; · iframe Hm Hivs
  iexists id, off
  isplitr; · iexact Hm
  isplitr; · ipureintro; exact hlen
  isplitl [Hfields]; · iexact Hfields
  unfold tuplePaddingGaps
  iapply (bigSepL_subslice_to_exists_slice id off dq bs (complementGaps totalSize (tupleFieldIntervals T sizedFields)) (fun g hg => by
    have hg_b := complementGaps_mem_bounded totalSize (tupleFieldIntervals T sizedFields) hiv_b hiv_pw g hg
    rw [hlen]; exact hg_b.1))
  iexact Hgaps

omit [InvGS_gen hlc GF] [LLBCBaseGS GF] in
private theorem bigSepL2_tuple_raw_to_intervals
    (env : GlobalEnv (BasicMem T)) (p : MrPlace) (dq : DFrac)
    (id : AllocId) (off : Offset) (baseTy : Ty) :
    ∀ (fields : List (Offset × Ty)) (bss : List (List ByteVal)),
      (∀ f ∈ fields, ∃ fsz fal, f.2.layout? T = some (.Sized fsz fal)) →
      (∀ f ∈ fields, ∀ fsz fal, f.2.layout? T = some (.Sized fsz fal) →
        fal.isAligned (p.ptr.thin_pointer.addr + f.1.bytes) = true) →
      (tupleFieldIntervals T fields).Pairwise
        (fun a b => a.1.raw + a.2.raw ≤ b.1.raw ∨ b.1.raw + b.2.raw ≤ a.1.raw) →
      bss.length = fields.length →
      (∀ i (hi1 : i < fields.length) (hi2 : i < bss.length),
        (bss[i]'hi2).length = tyBytesSize T (fields[i]'hi1).2) →
      place_meta T p baseTy id off ∗
        ([∗list] f; b ∈ fields; bss,
          live_place_pts_raw T env (placeOffset p f.1) dq b f.2) ⊢@{IProp GF}
      ∃ f_iv : Offset × Size → List ByteVal,
        ⌜(∀ i (hi1 : i < fields.length) (hi2 : i < bss.length),
            ∀ fsz fal, (fields[i]'hi1).2.layout? T = some (.Sized fsz fal) →
              f_iv ((fields[i]'hi1).1, fsz) = bss[i]'hi2) ∧
          (∀ iv ∈ tupleFieldIntervals T fields, (f_iv iv).length = iv.2.raw)⌝ ∗
        ([∗list] iv ∈ tupleFieldIntervals T fields,
          live_slice_pts (T := T) id ⟨off.bytesNat + iv.1.bytesNat⟩ dq (f_iv iv))
  | [], [], _, _, _, _, _ => by
    simp only [tupleFieldIntervals, List.map_nil]
    iintro _
    iexists (fun _ => [])
    isplitr; · ipureintro; exact ⟨fun _ h => by simp at h, fun _ h => by cases h⟩
    rw [BigSepL.bigSepL_nil.to_eq]; itrivial
  | [], _ :: _, _, _, _, hlen, _ => by simp at hlen
  | _ :: _, [], _, _, _, hlen, _ => by simp at hlen
  | f :: fs, b :: bss', hflay, haligned, hpw, hlen, hb_len => by
    classical
    rcases f with ⟨foff, fty⟩
    obtain ⟨fsz, fal, hlayf⟩ := hflay (foff, fty) (by simp)
    have hb0_len : b.length = fsz.bytesNat := by
      have h := hb_len 0 (by simp) (by simp)
      simpa [tyBytesSize, hlayf] using h
    have hal_f := haligned (foff, fty) (by simp) fsz fal hlayf
    have hshift := place_meta_shift (GF := GF) T p baseTy fty id off foff fsz fal hlayf hal_f
    have htf : tupleFieldIntervals T ((foff, fty) :: fs) = (foff, fsz) :: tupleFieldIntervals T fs := by
      simp [tupleFieldIntervals, hlayf]
    rw [htf] at hpw ⊢
    simp only [List.pairwise_cons] at hpw
    have ih := bigSepL2_tuple_raw_to_intervals env p dq id off baseTy fs bss'
      (fun g hg => hflay g (List.mem_cons_of_mem _ hg))
      (fun g hg => haligned g (List.mem_cons_of_mem _ hg))
      hpw.2 (by simpa using hlen) (fun i h1 h2 => hb_len (i + 1) (by simp [h1]) (by simp [h2]))
    iintro ⟨#Hm, Hlist⟩
    icases BigSepL2.bigSepL2_cons.mp $$ Hlist with ⟨H0, Hrest⟩
    icases (live_place_pts_raw_iff_slice env (placeOffset p foff) dq b fty fsz fal hlayf).mp $$ H0 with
      ⟨%id0, %off0, #Hm0, _, Hs0⟩
    ihave Hm_sh := hshift $$ Hm
    icases place_meta_agree T (placeOffset p foff) fty id id0 ⟨off.bytesNat + foff.bytesNat⟩ off0 $$ Hm_sh Hm0 with
      ⟨%hid, %hoff⟩
    subst hid hoff
    icases ih $$ [Hrest] with ⟨%f', %hf', Hlist'⟩
    · iframe Hm Hrest
    let f_new : Offset × Size → List ByteVal := fun z =>
      if z.2.raw = 0 then []
      else if z = (foff, fsz) then b else f' z
    have hagree : ∀ y ∈ tupleFieldIntervals T fs, f_new y = f' y := by
      intro y hy
      dsimp only [f_new]
      by_cases hy0 : y.2.raw = 0
      · simp only [hy0, ↓reduceIte]
        exact (List.eq_nil_of_length_eq_zero ((hf'.2 y hy).trans hy0)).symm
      · simp only [hy0, ↓reduceIte]
        split
        · rename_i heq
          have hdisj := hpw.1 y hy
          rcases Prod.ext_iff.mp heq with ⟨he1, he2⟩
          have he1' : y.1.raw = foff.raw := congrArg Size.raw he1
          have he2' : y.2.raw = fsz.raw := congrArg Size.raw he2
          omega
        · rfl
    iexists f_new
    isplitr
    · ipureintro
      refine ⟨?_, ?_⟩
      · intro i hi1 hi2 fsz' fal' hlay'
        cases i with
        | zero =>
          simp only [List.getElem_cons_zero] at hlay' ⊢
          rw [hlayf] at hlay'; cases hlay'
          dsimp only [f_new]
          by_cases hfz : fsz.raw = 0
          · simp only [hfz, ↓reduceIte]
            exact (List.eq_nil_of_length_eq_zero (by simpa [Size.bytesNat, hfz] using hb0_len)).symm
          · simp [hfz]
        | succ j =>
          simp only [List.getElem_cons_succ] at hlay' ⊢
          have hj1 : j < fs.length := Nat.lt_of_succ_lt_succ hi1
          have hj2 : j < bss'.length := Nat.lt_of_succ_lt_succ hi2
          have hm : ((fs[j]'hj1).1, fsz') ∈ tupleFieldIntervals T fs := by
            unfold tupleFieldIntervals; rw [List.mem_map]
            exact ⟨fs[j]'hj1, List.getElem_mem hj1, by simp [hlay']⟩
          rw [hagree _ hm]
          exact hf'.1 j hj1 hj2 fsz' fal' hlay'
      · intro iv hiv
        cases hiv with
        | head _ =>
          dsimp only [f_new]
          by_cases hfz : fsz.raw = 0
          · simp [hfz]
          · simp only [hfz, ↓reduceIte]; exact hb0_len
        | tail _ hmem =>
          have hmem' : iv ∈ tupleFieldIntervals T fs := hmem
          rw [hagree iv hmem']; exact hf'.2 iv hmem'
    · rw [BigSepL.bigSepL_cons.to_eq]
      isplitl [Hs0]
      · dsimp only [f_new]
        by_cases hfz : fsz.raw = 0
        · have hb0_nil : b = [] := List.eq_nil_of_length_eq_zero (by simpa [Size.bytesNat, hfz] using hb0_len)
          simp only [hfz, ↓reduceIte]; rw [← hb0_nil]; iexact Hs0
        · simp only [hfz, ↓reduceIte]; iexact Hs0
      · have heqList : (([∗list] iv ∈ tupleFieldIntervals T fs,
            live_slice_pts (T := T) (GF := GF) id ⟨off.bytesNat + iv.1.bytesNat⟩ dq (f' iv)) : IProp GF) =
            ([∗list] iv ∈ tupleFieldIntervals T fs,
            live_slice_pts (T := T) (GF := GF) id ⟨off.bytesNat + iv.1.bytesNat⟩ dq (f_new iv)) := by
          apply BigSepL.bigSepL_eq; intro k iv hk
          rw [hagree iv (List.mem_of_getElem? hk)]
        rw [← heqList]; iexact Hlist'

omit [InvGS_gen hlc GF] [LLBCBaseGS GF] [Target T] in
private theorem bigSepL_exists_live_slice_extract
    (id : AllocId) (off : Offset) (dq : DFrac) (gs : List (Offset × Size))
    (hpw : gs.Pairwise (fun a b => a.1.raw + a.2.raw ≤ b.1.raw)) :
    ([∗list] g ∈ gs, ∃ g_bs : List ByteVal, ⌜g_bs.length = g.2.bytesNat⌝ ∗
        live_slice_pts (T := T) id ⟨off.bytesNat + g.1.bytesNat⟩ dq g_bs) ⊢@{IProp GF}
      ∃ g_fn : Offset × Size → List ByteVal,
        ⌜∀ g ∈ gs, (g_fn g).length = g.2.raw⌝ ∗
        ([∗list] g ∈ gs, live_slice_pts (T := T) id ⟨off.bytesNat + g.1.bytesNat⟩ dq (g_fn g)) := by
  induction gs with
  | nil =>
    iintro _
    iexists (fun _ => [])
    isplitr; · ipureintro; intro _ h; cases h
    iapply (BigSepL.bigSepL_nil (PROP := IProp GF)).mpr; itrivial
  | cons g rest ih =>
    have hpw_c := List.pairwise_cons.mp hpw
    iintro H
    icases (BigSepL.bigSepL_cons (PROP := IProp GF)).mp $$ H with ⟨⟨%g_bs, %hlen, Hg⟩, Hrest⟩
    icases (ih hpw_c.2) $$ Hrest with ⟨%f_rest, %hf_len, Hrest_sl⟩
    let fn : Offset × Size → List ByteVal := fun x =>
      if x.2.raw == 0 then []
      else if x.1.raw == g.1.raw && x.2.raw == g.2.raw then g_bs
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
          simpa [Size.bytesNat] using hlen
      · by_cases hz : x.2.raw = 0
        · simp [fn, hz]
        · have hdisj := hpw_c.1 x hx'
          have hne : x.1.raw ≠ g.1.raw ∨ x.2.raw ≠ g.2.raw := by
            by_cases hgz : g.2.raw = 0
            · exact Or.inr (fun h => hz (h.trans hgz))
            · exact Or.inl (by omega)
          have hcond : (x.1.raw == g.1.raw && x.2.raw == g.2.raw) = false := by
            rcases hne with h1 | h2 <;> simp [beq_false_of_ne ‹_›]
          dsimp only [fn]
          simp only [beq_false_of_ne hz, Bool.false_eq_true, ↓reduceIte, hcond]
          exact hf_len x hx'
    · iapply (BigSepL.bigSepL_cons (PROP := IProp GF)).mpr
      isplitl [Hg]
      · by_cases hz : g.2.raw = 0
        · have hg0 : g_bs = [] := List.length_eq_zero_iff.mp (by simpa [Size.bytesNat, hz] using hlen)
          simp only [fn, beq_iff_eq.mpr hz, ↓reduceIte]; rw [← hg0]; iexact Hg
        · simp only [fn, beq_false_of_ne hz, Bool.false_eq_true, ↓reduceIte, beq_self_eq_true, Bool.and_self]
          iexact Hg
      · have heq_rest : (([∗list] x ∈ rest, live_slice_pts (T := T) id ⟨off.bytesNat + x.1.bytesNat⟩ dq (f_rest x)) : IProp GF) =
            ([∗list] x ∈ rest, live_slice_pts (T := T) id ⟨off.bytesNat + x.1.bytesNat⟩ dq (fn x)) := by
          apply BigSepL.bigSepL_eq
          intro k x hx
          have hx_mem := List.mem_of_getElem? hx
          by_cases hz : x.2.raw = 0
          · have hfx : f_rest x = [] := List.length_eq_zero_iff.mp ((hf_len x hx_mem).trans hz)
            simp only [fn, beq_iff_eq.mpr hz, ↓reduceIte, hfx]
          · have hdisj := hpw_c.1 x hx_mem
            have hne : x.1.raw ≠ g.1.raw ∨ x.2.raw ≠ g.2.raw := by
              by_cases hgz : g.2.raw = 0
              · exact Or.inr (fun h => hz (h.trans hgz))
              · exact Or.inl (by omega)
            have hcond : (x.1.raw == g.1.raw && x.2.raw == g.2.raw) = false := by
              rcases hne with h1 | h2 <;> simp [beq_false_of_ne ‹_›]
            simp only [fn, beq_false_of_ne hz, Bool.false_eq_true, ↓reduceIte, hcond]
        rw [← heq_rest]; iexact Hrest_sl

omit [InvGS_gen hlc GF] [LLBCBaseGS GF] in
/-- Recombine per-field `live_place_pts_raw`s and padding slices into tuple `live_place_pts_raw`. -/
theorem live_place_pts_raw_tuple_recombine_bss (env : GlobalEnv (BasicMem T)) (p : MrPlace) (dq : DFrac)
    (id : AllocId) (off : Offset)
    (sizedFields : List (Offset × Ty)) (head : TupleHeadLayout)
    (hwf : (Ty.Tuple sizedFields head none).Wf T env.prog)
    (haligned : tupleFieldsAligned T p sizedFields = true)
    (bss : List (List ByteVal))
    (hbss_len : bss.length = sizedFields.length)
    (hbss_sz : ∀ i (hi1 : i < sizedFields.length) (hi2 : i < bss.length),
      (bss[i]'hi2).length = tyBytesSize T (sizedFields[i]'hi1).2) :
    place_meta T p (.Tuple sizedFields head none) id off ∗
      ([∗list] f; b ∈ sizedFields; bss,
        live_place_pts_raw T env (placeOffset p f.1) dq b f.2) ∗
      ([∗list] g ∈ tuplePaddingGaps T head sizedFields,
        ∃ padBs : List ByteVal, ⌜padBs.length = g.2.bytesNat⌝ ∗
          live_slice_pts (T := T) id ⟨off.bytesNat + g.1.bytesNat⟩ dq padBs) ⊢@{IProp GF}
      ∃ bs : List ByteVal,
        ⌜bs.length = head.headSizeAndAlign.1.bytesNat ∧
          ∀ i (hi1 : i < sizedFields.length) (hi2 : i < bss.length),
            subsliceBytes bs (sizedFields[i]'hi1).1.bytesNat (tyBytesSize T (sizedFields[i]'hi1).2) = bss[i]'hi2⌝ ∗
        live_place_pts_raw T env p dq bs (.Tuple sizedFields head none) := by
  let totalSize := head.headSizeAndAlign.1
  let totalAlign := head.headSizeAndAlign.2
  have hlay : (Ty.Tuple sizedFields head none).layout? T = some (.Sized totalSize totalAlign) := rfl
  obtain ⟨hf_wf, hpw⟩ := Ty.wf_tuple_none T env.prog sizedFields head hwf
  have hle_end : head.«end».raw ≤ totalSize.raw := Size.le_alignTo head.«end» head.align
  have hiv_b : ∀ iv ∈ tupleFieldIntervals T sizedFields, iv.1.raw + iv.2.raw ≤ totalSize.raw := by
    intro iv hiv
    simp only [tupleFieldIntervals, List.mem_map] at hiv
    rcases hiv with ⟨⟨o, fty⟩, hf_mem, rfl⟩
    obtain ⟨_, sz, al, hlayf, hbound⟩ := hf_wf (o, fty) hf_mem
    rw [hlayf]; dsimp only at hbound ⊢; omega
  have hiv_pw : (tupleFieldIntervals T sizedFields).Pairwise
      (fun a b => a.1.raw + a.2.raw ≤ b.1.raw ∨ b.1.raw + b.2.raw ≤ a.1.raw) := by
    unfold tupleFieldIntervals; rw [List.pairwise_map]
    refine hpw.imp ?_
    intro ⟨o1, t1⟩ ⟨o2, t2⟩ ⟨sza, ala, szb, alb, h1, h2, hor⟩
    dsimp only at h1 h2 hor ⊢; rw [h1, h2]; exact hor
  have hflay : ∀ f ∈ sizedFields, ∃ fsz fal, f.2.layout? T = some (.Sized fsz fal) := fun f hf =>
    let ⟨_, fsz, fal, hlf, _⟩ := hf_wf f hf; ⟨fsz, fal, hlf⟩
  have hpw_gaps := complementGaps_pairwise totalSize (tupleFieldIntervals T sizedFields) hiv_b hiv_pw
  iintro ⟨#Hm, Hfields, Hgaps⟩
  icases place_meta_unpack_info' (GF := GF) p (.Tuple sizedFields head none) id off $$ Hm with
    ⟨⟨%kind, %ba, %asz, %aal, _, #Hi⟩, _⟩
  icases (bigSepL2_tuple_raw_to_intervals env p dq id off (.Tuple sizedFields head none) sizedFields bss
      hflay (tupleFieldsAligned_implies p sizedFields haligned) hiv_pw hbss_len hbss_sz) $$ [Hfields] with
    ⟨%f_iv, %hf_iv, Hivs⟩
  · iframe Hm Hfields
  icases (bigSepL_exists_live_slice_extract id off dq (tuplePaddingGaps T head sizedFields) hpw_gaps) $$ Hgaps with
    ⟨%f_gap, %hf_gap, Hgaps_sl⟩
  icases (live_slice_pts_recombine_intervals (GF := GF) id off dq totalSize
      (tupleFieldIntervals T sizedFields) f_iv f_gap kind ba asz aal
      hiv_b hiv_pw hf_iv.2 hf_gap) $$ [Hivs Hgaps_sl] with ⟨%bs, %hbs, Hbs⟩
  · isplitr; · iexact Hi
    isplitl [Hivs]; · iexact Hivs
    unfold tuplePaddingGaps; iexact Hgaps_sl
  iexists bs
  isplitr
  · ipureintro
    refine ⟨hbs.1, fun i hi1 hi2 => ?_⟩
    obtain ⟨fsz, fal, hlayf⟩ := hflay _ (List.getElem_mem hi1)
    have hts : tyBytesSize T (sizedFields[i]'hi1).2 = fsz.bytesNat := by simp [tyBytesSize, hlayf]
    have hm : ((sizedFields[i]'hi1).1, fsz) ∈ tupleFieldIntervals T sizedFields := by
      unfold tupleFieldIntervals; rw [List.mem_map]
      exact ⟨sizedFields[i]'hi1, List.getElem_mem hi1, by simp [hlayf]⟩
    rw [hts, hbs.2.1 _ hm, hf_iv.1 i hi1 hi2 fsz fal hlayf]
  · iapply (live_place_pts_raw_iff_slice env p dq bs (.Tuple sizedFields head none) totalSize totalAlign hlay).mpr
    iexists id, off; isplitr; · iexact Hm
    isplitr; · ipureintro; exact hbs.1
    iexact Hbs

/-! ### Part 1C: Enum Raw Splitting, Recombination & Uninit Recombination -/

omit [InvGS_gen hlc GF] [LLBCBaseGS GF] in
private theorem bigSepL_append_iff {α : Type _} (xs ys : List α) (F : α → IProp GF) :
    ([∗list] x ∈ xs ++ ys, F x) ⊣⊢@{IProp GF} ([∗list] x ∈ xs, F x) ∗ [∗list] x ∈ ys, F x := by
  induction xs with
  | nil =>
    simp only [List.nil_append]; rw [BigSepL.bigSepL_nil.to_eq]
    isplit
    · iintro H
      isplitr
      · itrivial
      · iexact H
    · iintro ⟨_, H⟩; iexact H
  | cons x xs' ih =>
    simp only [List.cons_append]; rw [BigSepL.bigSepL_cons.to_eq, BigSepL.bigSepL_cons.to_eq]
    isplit
    · iintro ⟨H0, Hrest⟩
      icases ih.mp $$ Hrest with ⟨H1, H2⟩
      isplitl [H0 H1]; · iframe H0 H1
      · iexact H2
    · iintro ⟨⟨H0, H1⟩, H2⟩
      isplitl [H0]; · iexact H0
      · iapply ih.mpr; iframe H1 H2

omit [InvGS_gen hlc GF] [LLBCBaseGS GF] [Target T] in
private theorem pairwise_append_of_disjoint' {α : Type _} {R : α → α → Prop}
    {xs ys : List α} (hxs : List.Pairwise R xs) (hys : List.Pairwise R ys)
    (hcross : ∀ a ∈ xs, ∀ b ∈ ys, R a b) :
    List.Pairwise R (xs ++ ys) := by
  induction xs with
  | nil => simpa using hys
  | cons x xs' ih =>
    simp only [List.cons_append, List.pairwise_cons] at hxs ⊢
    refine ⟨fun z hz => ?_, ih hxs.2 (fun a ha b hb => hcross a (by simp [ha]) b hb)⟩
    rcases List.mem_append.mp hz with hz | hz
    · exact hxs.1 z hz
    · exact hcross x (by simp) z hz

omit [InvGS_gen hlc GF] [LLBCBaseGS GF] in
private theorem enum_tagger_bigSepL_to_fun
    (entries : List (Offset × IntType × Int)) (id : AllocId) (off : Offset)
    (hpw : List.Pairwise (fun a b => rangeDisjoint a.1 a.2.1.size b.1 b.2.1.size = true) entries)
    (hpos : ∀ e ∈ entries, 0 < e.2.1.size.raw) :
    ([∗list] e ∈ entries,
      ∃ tagBs : List ByteVal, ⌜tagBytesCheck T e tagBs⌝ ∗
        live_slice_pts (T := T) id ⟨off.bytesNat + e.1.bytesNat⟩ (.own 1) tagBs) ⊢@{IProp GF}
      ∃ f_tag : Offset × Size → List ByteVal,
        ⌜(∀ e ∈ entries, tagBytesCheck T e (f_tag (e.1, e.2.1.size))) ∧
          (∀ iv ∈ entries.map (fun e => (e.1, e.2.1.size)), (f_tag iv).length = iv.2.raw)⌝ ∗
        ([∗list] iv ∈ entries.map (fun e => (e.1, e.2.1.size)),
          live_slice_pts (T := T) id ⟨off.bytesNat + iv.1.bytesNat⟩ (.own 1) (f_tag iv)) := by
  classical
  induction entries with
  | nil =>
    rw [BigSepL.bigSepL_nil.to_eq, List.map_nil]
    iintro _
    iexists (fun _ => [])
    isplitr; · { ipureintro; constructor <;> intro _ h <;> cases h }
    rw [BigSepL.bigSepL_nil.to_eq]; itrivial
  | cons e es ih =>
    rw [BigSepL.bigSepL_cons.to_eq, List.map_cons]
    simp only [List.pairwise_cons] at hpw
    iintro ⟨⟨%bs0, %ht0, Hs0⟩, Hrest⟩
    ihave Hih := (ih hpw.2 (fun y hy => hpos y (by simp [hy]))) $$ Hrest
    icases Hih with ⟨%f', %hf', Hlist'⟩
    let f_new : Offset × Size → List ByteVal := fun z => if z = (e.1, e.2.1.size) then bs0 else f' z
    have hdisj : ∀ y ∈ es, (y.1, y.2.1.size) ≠ (e.1, e.2.1.size) := by
      intro y hy heq
      have hrd := hpw.1 y hy
      have he1 : y.1 = e.1 := (Prod.ext_iff.mp heq).1
      have he2 : y.2.1.size = e.2.1.size := (Prod.ext_iff.mp heq).2
      have hpe := hpos e (by simp)
      unfold rangeDisjoint at hrd; rw [he1, he2] at hrd
      simp only [Bool.or_eq_true, decide_eq_true_eq] at hrd; omega
    have hagree : ∀ y ∈ es, f_new (y.1, y.2.1.size) = f' (y.1, y.2.1.size) := by
      intro y hy; dsimp only [f_new]; simp [hdisj y hy]
    have hagree_iv : ∀ iv ∈ es.map (fun e => (e.1, e.2.1.size)), f_new iv = f' iv := by
      intro iv hiv; rw [List.mem_map] at hiv; rcases hiv with ⟨y, hy, rfl⟩; exact hagree y hy
    iexists f_new
    isplitr
    · ipureintro; refine ⟨?_, ?_⟩
      · intro y hy
        cases hy with
        | head _ => dsimp only [f_new]; simp [ht0]
        | tail _ hmem => rw [hagree y hmem]; exact hf'.1 y hmem
      · intro iv hiv
        cases hiv with
        | head _ => dsimp only [f_new]; simp only [↓reduceIte]; simpa [Size.bytesNat] using ht0.1
        | tail _ hmem => have hiv' : iv ∈ es.map (fun e => (e.1, e.2.1.size)) := hmem; rw [hagree_iv iv hiv']; exact hf'.2 iv hiv'
    · rw [BigSepL.bigSepL_cons.to_eq]
      isplitl [Hs0]
      · dsimp only [f_new]; simp only [↓reduceIte]; iexact Hs0
      · have heqList : (([∗list] iv ∈ es.map (fun e => (e.1, e.2.1.size)),
            live_slice_pts (T := T) (GF := GF) id ⟨off.bytesNat + iv.1.bytesNat⟩ (.own 1) (f_new iv)) : IProp GF) =
            ([∗list] iv ∈ es.map (fun e => (e.1, e.2.1.size)),
            live_slice_pts (T := T) (GF := GF) id ⟨off.bytesNat + iv.1.bytesNat⟩ (.own 1) (f' iv)) := by
          apply BigSepL.bigSepL_eq; intro k iv hk
          exact congrArg _ (hagree_iv iv (List.mem_of_getElem? hk))
        rw [heqList]; iexact Hlist'

omit [InvGS_gen hlc GF] [LLBCBaseGS GF] [Target T] in
private theorem bigSepL_map_eq' {α β : Type _} (xs : List α) (f : α → β) (F : β → IProp GF) :
    ([∗list] y ∈ xs.map f, F y) = ([∗list] x ∈ xs, F (f x)) := by
  induction xs with
  | nil => simp only [List.map_nil]; rfl
  | cons x xs' ih => simp only [List.map_cons]; rw [BigSepL.bigSepL_cons.to_eq, BigSepL.bigSepL_cons.to_eq, ih]

omit [InvGS_gen hlc GF] [LLBCBaseGS GF] in
/-- Split `live_place_pts_raw` for an enum `.Enum vmap dt disc size align` across variant fields,
    tagger slices, and complement padding slices. -/
theorem live_place_pts_raw_enum_split (env : GlobalEnv (BasicMem T)) (p : MrPlace)
    (bs : List ByteVal) (d : Int)
    (vmap : SpecMap Int Variant) (dt : IntType) (disc : Discriminator)
    (size : Size) (align : Align) (var : Variant)
    (vSized : List (Offset × Ty)) (vHead : TupleHeadLayout)
    (hwf : (Ty.Enum vmap dt disc size align).Wf T env.prog)
    (hget : vmap.get d = some var)
    (hvar : var.ty = .Tuple vSized vHead none)
    (hdisj : intervalsDisjoint (tupleFieldIntervals T vSized) (taggerIntervals var.tagger) = true)
    (halign : tupleFieldsAligned T p vSized = true) :
    live_place_pts_raw T env p (.own 1) bs (.Enum vmap dt disc size align) ⊢@{IProp GF}
      ∃ id off, place_meta T p (.Enum vmap dt disc size align) id off ∗
        ⌜bs.length = size.bytesNat⌝ ∗
        ([∗list] f ∈ vSized,
          live_place_pts_raw T env (placeOffset p f.1) (.own 1)
            (subsliceBytes bs f.1.bytesNat (tyBytesSize T f.2)) f.2) ∗
        ([∗list] e ∈ var.tagger.entries,
          live_slice_pts (T := T) id ⟨off.bytesNat + e.1.bytesNat⟩ (.own 1)
            (subsliceBytes bs e.1.bytesNat e.2.1.size.bytesNat)) ∗
        ([∗list] g ∈ complementGaps size (tupleFieldIntervals T vSized ++ taggerIntervals var.tagger),
          ∃ padBs : List ByteVal, ⌜padBs.length = g.2.bytesNat⌝ ∗
            live_slice_pts (T := T) id ⟨off.bytesNat + g.1.bytesNat⟩ (.own 1) padBs) := by
  have hlay : (Ty.Enum vmap dt disc size align).layout? T = some (.Sized size align) := rfl
  obtain ⟨hvar_wf, ⟨var_al, hvar_lay, _⟩, _, _, htag_props, htag_iv_bounds, htag_iv_pw⟩ :=
    enum_variant_wf_props T env.prog vmap dt disc size align hwf d var hget
  rw [hvar] at hvar_wf hvar_lay
  obtain ⟨hf_wf, hpw_raw⟩ := Ty.wf_tuple_none T env.prog vSized vHead hvar_wf
  have hhead_sz : vHead.headSizeAndAlign.1 = size := by
    unfold Ty.layout? at hvar_lay
    cases h : vHead.headSizeAndAlign with
    | mk hsz hal => simp only [h] at hvar_lay; cases hvar_lay; rfl
  have hle_end : vHead.«end».raw ≤ size.raw := by
    rw [← hhead_sz]; unfold TupleHeadLayout.headSizeAndAlign; exact Size.le_alignTo vHead.«end» vHead.align
  have hfields_bounds : ∀ iv ∈ tupleFieldIntervals T vSized, iv.1.raw + iv.2.raw ≤ size.raw := by
    intro iv hiv; unfold tupleFieldIntervals at hiv; rw [List.mem_map] at hiv
    rcases hiv with ⟨⟨o, fty⟩, hf, rfl⟩
    obtain ⟨_, sz, _, hlf, hb⟩ := hf_wf (o, fty) hf
    dsimp only at hlf hb ⊢; rw [hlf]; dsimp only; omega
  have hfields_pw : (tupleFieldIntervals T vSized).Pairwise
      (fun a b => a.1.raw + a.2.raw ≤ b.1.raw ∨ b.1.raw + b.2.raw ≤ a.1.raw) := by
    unfold tupleFieldIntervals; rw [List.pairwise_map]
    refine hpw_raw.imp ?_; intro ⟨_, _⟩ ⟨_, _⟩ ⟨_, _, _, _, h1, h2, hor⟩; simp only [h1, h2]; exact hor
  have hdisj_all := intervalsDisjoint_to_forall (tupleFieldIntervals T vSized) (taggerIntervals var.tagger) hdisj
  let ivs := tupleFieldIntervals T vSized ++ taggerIntervals var.tagger
  have hivs_bound : ∀ iv ∈ ivs, iv.1.raw + iv.2.raw ≤ size.raw := by
    intro iv hiv; rcases List.mem_append.mp hiv with h1 | h2
    · exact hfields_bounds iv h1
    · exact htag_iv_bounds iv h2
  have hivs_pw := pairwise_append_of_disjoint' hfields_pw htag_iv_pw hdisj_all
  iintro Hraw
  icases (live_place_pts_raw_iff_slice env p (.own 1) bs (.Enum vmap dt disc size align) size align hlay).mp $$ Hraw with
    ⟨%id, %off, #Hm, %hlen, Hsl⟩
  icases place_meta_unpack_info' (GF := GF) p (.Enum vmap dt disc size align) id off $$ Hm with
    ⟨⟨%kind, %ba, %asz, %aal, _, #Hi⟩, _⟩
  icases (live_slice_pts_split_intervals (GF := GF) id off (.own 1) size ivs
      bs kind ba asz aal hivs_bound hivs_pw hlen).mp $$ [Hi Hsl] with ⟨_, Hivs, Hgaps⟩
  · iframe Hi Hsl
  icases (bigSepL_append_iff (tupleFieldIntervals T vSized) (taggerIntervals var.tagger)
      (fun iv => live_slice_pts (T := T) id ⟨off.bytesNat + iv.1.bytesNat⟩ (.own 1)
        (subsliceBytes bs iv.1.bytesNat iv.2.bytesNat))).mp $$ Hivs with ⟨Hfs_sl, Htags_sl⟩
  have hconv := bigSepL_tuple_raw_iff_slices (GF := GF) env p (.own 1) id off
    (.Enum vmap dt disc size align) bs vSized (tupleFieldsAligned_implies p vSized halign) (fun f hf => by
      obtain ⟨_, fsz, fal, hlayf, hb⟩ := hf_wf f hf
      exact ⟨fsz, fal, hlayf, by rw [hlen]; simp only [Size.bytesNat] at hb ⊢; omega⟩)
  ihave ⟨_, Hfields⟩ := hconv.mp $$ [Hfs_sl]; · iframe Hm Hfs_sl
  iexists id, off
  isplitr; · iexact Hm
  isplitr; · ipureintro; exact hlen
  isplitl [Hfields]; · iexact Hfields
  isplitl [Htags_sl]
  · have htag_eq : (([∗list] iv ∈ taggerIntervals var.tagger,
        live_slice_pts (T := T) (GF := GF) id ⟨off.bytesNat + iv.1.bytesNat⟩ (.own 1)
          (subsliceBytes bs iv.1.bytesNat iv.2.bytesNat)) : IProp GF) =
        ([∗list] e ∈ var.tagger.entries,
        live_slice_pts (T := T) (GF := GF) id ⟨off.bytesNat + e.1.bytesNat⟩ (.own 1)
          (subsliceBytes bs e.1.bytesNat e.2.1.size.bytesNat)) := by
      unfold taggerIntervals; exact bigSepL_map_eq' var.tagger.entries (fun e => (e.1, e.2.1.size)) _
    rw [← htag_eq]; iexact Htags_sl
  · iapply (bigSepL_subslice_to_exists_slice id off (.own 1) bs
      (complementGaps size (tupleFieldIntervals T vSized ++ taggerIntervals var.tagger)) (fun g hg => by
        have hg_b := complementGaps_mem_bounded size ivs hivs_bound hivs_pw g hg
        rw [hlen]; exact hg_b.1))
    iexact Hgaps

omit [InvGS_gen hlc GF] [LLBCBaseGS GF] in
/-- Recombine variant fields (`live_place_pts_raw`), tagger slices, and complement padding slices
    into enum `live_place_pts_raw`. -/
theorem live_place_pts_raw_enum_recombine_bss (env : GlobalEnv (BasicMem T)) (p : MrPlace)
    (id : AllocId) (off : Offset) (d : Int)
    (vmap : SpecMap Int Variant) (dt : IntType) (disc : Discriminator)
    (size : Size) (align : Align) (var : Variant)
    (vSized : List (Offset × Ty)) (vHead : TupleHeadLayout)
    (hwf : (Ty.Enum vmap dt disc size align).Wf T env.prog)
    (hget : vmap.get d = some var)
    (hvar : var.ty = .Tuple vSized vHead none)
    (hdisj : intervalsDisjoint (tupleFieldIntervals T vSized) (taggerIntervals var.tagger) = true)
    (halign : tupleFieldsAligned T p vSized = true)
    (bss : List (List ByteVal))
    (hbss_len : bss.length = vSized.length)
    (hbss_sz : ∀ i (hi1 : i < vSized.length) (hi2 : i < bss.length),
      (bss[i]'hi2).length = tyBytesSize T (vSized[i]'hi1).2) :
    place_meta T p (.Enum vmap dt disc size align) id off ∗
      ([∗list] f; b ∈ vSized; bss,
        live_place_pts_raw T env (placeOffset p f.1) (.own 1) b f.2) ∗
      ([∗list] e ∈ var.tagger.entries,
        ∃ tagBs : List ByteVal, ⌜tagBytesCheck T e tagBs⌝ ∗
          live_slice_pts (T := T) id ⟨off.bytesNat + e.1.bytesNat⟩ (.own 1) tagBs) ∗
      ([∗list] g ∈ complementGaps size (tupleFieldIntervals T vSized ++ taggerIntervals var.tagger),
        ∃ padBs : List ByteVal, ⌜padBs.length = g.2.bytesNat⌝ ∗
          live_slice_pts (T := T) id ⟨off.bytesNat + g.1.bytesNat⟩ (.own 1) padBs) ⊢@{IProp GF}
      ∃ bs : List ByteVal,
        ⌜bs.length = size.bytesNat ∧
          (∀ i (hi1 : i < vSized.length) (hi2 : i < bss.length),
            subsliceBytes bs (vSized[i]'hi1).1.bytesNat (tyBytesSize T (vSized[i]'hi1).2) = bss[i]'hi2) ∧
          (∀ e ∈ var.tagger.entries,
            tagBytesCheck T e (subsliceBytes bs e.1.bytesNat e.2.1.size.bytesNat))⌝ ∗
        live_place_pts_raw T env p (.own 1) bs (.Enum vmap dt disc size align) := by
  have hlay : (Ty.Enum vmap dt disc size align).layout? T = some (.Sized size align) := rfl
  obtain ⟨hvar_wf, ⟨var_al, hvar_lay, _⟩, _, htag_pw_rd, htag_props, htag_iv_bounds, htag_iv_pw⟩ :=
    enum_variant_wf_props T env.prog vmap dt disc size align hwf d var hget
  rw [hvar] at hvar_wf hvar_lay
  obtain ⟨hf_wf, hpw_raw⟩ := Ty.wf_tuple_none T env.prog vSized vHead hvar_wf
  have hhead_sz : vHead.headSizeAndAlign.1 = size := by
    unfold Ty.layout? at hvar_lay
    cases h : vHead.headSizeAndAlign with
    | mk hsz hal => simp only [h] at hvar_lay; cases hvar_lay; rfl
  have hle_end : vHead.«end».raw ≤ size.raw := by
    rw [← hhead_sz]; unfold TupleHeadLayout.headSizeAndAlign; exact Size.le_alignTo vHead.«end» vHead.align
  have hflay : ∀ f ∈ vSized, ∃ fsz fal, f.2.layout? T = some (.Sized fsz fal) := fun f hf =>
    let ⟨_, fsz, fal, hlf, _⟩ := hf_wf f hf; ⟨fsz, fal, hlf⟩
  have hfields_bounds : ∀ iv ∈ tupleFieldIntervals T vSized, iv.1.raw + iv.2.raw ≤ size.raw := by
    intro iv hiv; unfold tupleFieldIntervals at hiv; rw [List.mem_map] at hiv
    rcases hiv with ⟨⟨o, fty⟩, hf, rfl⟩
    obtain ⟨_, sz, _, hlf, hb⟩ := hf_wf (o, fty) hf
    dsimp only at hlf hb ⊢; rw [hlf]; dsimp only; omega
  have hfields_pw : (tupleFieldIntervals T vSized).Pairwise
      (fun a b => a.1.raw + a.2.raw ≤ b.1.raw ∨ b.1.raw + b.2.raw ≤ a.1.raw) := by
    unfold tupleFieldIntervals; rw [List.pairwise_map]
    refine hpw_raw.imp ?_; intro ⟨_, _⟩ ⟨_, _⟩ ⟨_, _, _, _, h1, h2, hor⟩; simp only [h1, h2]; exact hor
  have hdisj_all := intervalsDisjoint_to_forall (tupleFieldIntervals T vSized) (taggerIntervals var.tagger) hdisj
  let ivs := tupleFieldIntervals T vSized ++ taggerIntervals var.tagger
  have hivs_bound : ∀ iv ∈ ivs, iv.1.raw + iv.2.raw ≤ size.raw := by
    intro iv hiv; rcases List.mem_append.mp hiv with h1 | h2
    · exact hfields_bounds iv h1
    · exact htag_iv_bounds iv h2
  have hivs_pw := pairwise_append_of_disjoint' hfields_pw htag_iv_pw hdisj_all
  have hpw_gaps := complementGaps_pairwise size ivs hivs_bound hivs_pw
  iintro ⟨#Hm, Hfields, Htags, Hgaps⟩
  icases place_meta_unpack_info' (GF := GF) p (.Enum vmap dt disc size align) id off $$ Hm with
    ⟨⟨%kind, %ba, %asz, %aal, _, #Hi⟩, _⟩
  icases (bigSepL2_tuple_raw_to_intervals env p (.own 1) id off (.Enum vmap dt disc size align) vSized bss
      hflay (tupleFieldsAligned_implies p vSized halign) hfields_pw hbss_len hbss_sz) $$ [Hfields] with
    ⟨%f_fields, %hf_fields, Hfields_sl⟩
  · iframe Hm Hfields
  icases (enum_tagger_bigSepL_to_fun var.tagger.entries id off htag_pw_rd (fun e he => (htag_props e he).1)) $$ Htags with
    ⟨%f_tag, %hf_tag, Htags_sl⟩
  icases (bigSepL_exists_live_slice_extract id off (.own 1) (complementGaps size ivs) hpw_gaps) $$ Hgaps with
    ⟨%f_gap, %hf_gap, Hgaps_sl⟩
  classical
  let f_iv : Offset × Size → List ByteVal := fun iv =>
    if iv.2.raw = 0 then []
    else if iv ∈ tupleFieldIntervals T vSized then f_fields iv else f_tag iv
  have hf_iv_fields : ∀ iv ∈ tupleFieldIntervals T vSized, f_iv iv = f_fields iv := by
    intro iv hiv; dsimp only [f_iv]
    by_cases h0 : iv.2.raw = 0
    · simp only [h0, ↓reduceIte]; exact (List.eq_nil_of_length_eq_zero ((hf_fields.2 iv hiv).trans h0)).symm
    · simp [h0, hiv]
  have hf_iv_tag : ∀ iv ∈ taggerIntervals var.tagger, f_iv iv = f_tag iv := by
    intro iv hiv; dsimp only [f_iv]
    by_cases h0 : iv.2.raw = 0
    · simp only [h0, ↓reduceIte]; exact (List.eq_nil_of_length_eq_zero ((hf_tag.2 iv hiv).trans h0)).symm
    · simp only [h0, ↓reduceIte]
      split
      · rename_i hmem
        have hd := hdisj_all iv hmem iv hiv
        omega
      · rfl
  have hlen_iv : ∀ iv ∈ ivs, (f_iv iv).length = iv.2.raw := by
    intro iv hiv; rcases List.mem_append.mp hiv with h1 | h2
    · rw [hf_iv_fields iv h1]; exact hf_fields.2 iv h1
    · rw [hf_iv_tag iv h2]; exact hf_tag.2 iv h2
  have heq_f : (([∗list] iv ∈ tupleFieldIntervals T vSized,
      live_slice_pts (T := T) (GF := GF) id ⟨off.bytesNat + iv.1.bytesNat⟩ (.own 1) (f_fields iv)) : IProp GF) =
      ([∗list] iv ∈ tupleFieldIntervals T vSized,
      live_slice_pts (T := T) (GF := GF) id ⟨off.bytesNat + iv.1.bytesNat⟩ (.own 1) (f_iv iv)) := by
    apply BigSepL.bigSepL_eq; intro k iv hk; exact congrArg _ (hf_iv_fields iv (List.mem_of_getElem? hk)).symm
  have heq_t : (([∗list] iv ∈ taggerIntervals var.tagger,
      live_slice_pts (T := T) (GF := GF) id ⟨off.bytesNat + iv.1.bytesNat⟩ (.own 1) (f_tag iv)) : IProp GF) =
      ([∗list] iv ∈ taggerIntervals var.tagger,
      live_slice_pts (T := T) (GF := GF) id ⟨off.bytesNat + iv.1.bytesNat⟩ (.own 1) (f_iv iv)) := by
    apply BigSepL.bigSepL_eq; intro k iv hk; exact congrArg _ (hf_iv_tag iv (List.mem_of_getElem? hk)).symm
  have hrec := live_slice_pts_recombine_intervals (GF := GF) id off (.own 1) size ivs f_iv f_gap
    kind ba asz aal hivs_bound hivs_pw hlen_iv hf_gap
  icases hrec $$ [Hfields_sl Htags_sl Hgaps_sl] with ⟨%bs, %hbs, Hbs⟩
  · isplitr; · iexact Hi
    isplitr [Hgaps_sl]
    · iapply (bigSepL_append_iff (tupleFieldIntervals T vSized) (taggerIntervals var.tagger)
          (fun iv => live_slice_pts (T := T) id ⟨off.bytesNat + iv.1.bytesNat⟩ (.own 1) (f_iv iv))).mpr
      isplitl [Hfields_sl]; · rw [← heq_f]; iexact Hfields_sl
      · rw [← heq_t]; unfold taggerIntervals; iexact Htags_sl
    · iexact Hgaps_sl
  iexists bs
  isplitr
  · ipureintro; refine ⟨hbs.1, fun i hi1 hi2 => ?_, fun e he => ?_⟩
    · obtain ⟨fsz, fal, hlayf⟩ := hflay _ (List.getElem_mem hi1)
      have hts : tyBytesSize T (vSized[i]'hi1).2 = fsz.bytesNat := by simp [tyBytesSize, hlayf]
      have hm : ((vSized[i]'hi1).1, fsz) ∈ tupleFieldIntervals T vSized := by
        unfold tupleFieldIntervals; rw [List.mem_map]
        exact ⟨vSized[i]'hi1, List.getElem_mem hi1, by simp [hlayf]⟩
      rw [hts, hbs.2.1 _ (List.mem_append_left _ hm), hf_iv_fields _ hm, hf_fields.1 i hi1 hi2 fsz fal hlayf]
    · have hm : (e.1, e.2.1.size) ∈ taggerIntervals var.tagger := by
        unfold taggerIntervals; rw [List.mem_map]; exact ⟨e, he, rfl⟩
      rw [hbs.2.1 _ (List.mem_append_right _ hm), hf_iv_tag _ hm]
      exact hf_tag.1 e he
  · iapply (live_place_pts_raw_iff_slice env p (.own 1) bs (.Enum vmap dt disc size align) size align hlay).mpr
    iexists id, off; isplitr; · iexact Hm
    isplitr; · ipureintro; exact hbs.1
    iexact Hbs

omit [InvGS_gen hlc GF] [LLBCBaseGS GF] in
private theorem bigSepL_uninit_to_raw_bss
    (env : GlobalEnv (BasicMem T)) (p : MrPlace) (dq : DFrac) :
    ∀ (fields : List (Offset × Ty)),
      (∀ f ∈ fields, ∃ fsz fal, f.2.layout? T = some (.Sized fsz fal)) →
      ([∗list] f ∈ fields, live_place_pts_uninit T env (placeOffset p f.1) dq f.2) ⊢@{IProp GF}
      ∃ bss : List (List ByteVal),
        ⌜bss.length = fields.length ∧
          ∀ i (hi1 : i < fields.length) (hi2 : i < bss.length),
            (bss[i]'hi2).length = tyBytesSize T (fields[i]'hi1).2⌝ ∗
        ([∗list] f; b ∈ fields; bss,
          live_place_pts_raw T env (placeOffset p f.1) dq b f.2)
  | [], _ => by
    rw [BigSepL.bigSepL_nil.to_eq]
    iintro _
    iexists []
    isplitr; · ipureintro; exact ⟨rfl, fun _ h => by simp at h⟩
    rw [BigSepL2.bigSepL2_nil.to_eq]; itrivial
  | f :: fs, hflay => by
    obtain ⟨fsz, fal, hlayf⟩ := hflay f (by simp)
    have hts : tyBytesSize T f.2 = fsz.bytesNat := by simp [tyBytesSize, hlayf]
    have ih := bigSepL_uninit_to_raw_bss env p dq fs (fun g hg => hflay g (List.mem_cons_of_mem _ hg))
    rw [BigSepL.bigSepL_cons.to_eq]
    iintro ⟨Hun0, Hrest⟩
    iunfold live_place_pts_uninit at Hun0
    icases Hun0 with ⟨%b0, Hraw0⟩
    icases (live_place_pts_raw_aligned env (placeOffset p f.1) dq b0 f.2 fsz fal hlayf) $$ Hraw0 with
      ⟨⟨_, _, %hb0_len⟩, Hraw0'⟩
    icases ih $$ Hrest with ⟨%bss, ⟨%hlen, %hbss_len⟩, Hraws⟩
    iexists b0 :: bss
    isplitr
    · ipureintro; refine ⟨by simp [hlen], fun i hi1 hi2 => ?_⟩
      cases i with
      | zero => simp only [List.getElem_cons_zero] at *; rw [hts]; exact hb0_len
      | succ j => exact hbss_len j (Nat.lt_of_succ_lt_succ hi1) (Nat.lt_of_succ_lt_succ hi2)
    · rw [BigSepL2.bigSepL2_cons.to_eq]; iframe Hraw0' Hraws

omit [InvGS_gen hlc GF] [LLBCBaseGS GF] in
/-- Recombine per-field `live_place_pts_uninit` plus tagger & gap slices into enum
    `live_place_pts_uninit`. -/
theorem live_place_pts_uninit_enum_recombine (env : GlobalEnv (BasicMem T)) (p : MrPlace)
    (id : AllocId) (off : Offset) (d : Int)
    (vmap : SpecMap Int Variant) (dt : IntType) (disc : Discriminator)
    (size : Size) (align : Align) (var : Variant)
    (vSized : List (Offset × Ty)) (vHead : TupleHeadLayout)
    (hwf : (Ty.Enum vmap dt disc size align).Wf T env.prog)
    (hget : vmap.get d = some var)
    (hvar : var.ty = .Tuple vSized vHead none)
    (hdisj : intervalsDisjoint (tupleFieldIntervals T vSized) (taggerIntervals var.tagger) = true)
    (halign : tupleFieldsAligned T p vSized = true) :
    place_meta T p (.Enum vmap dt disc size align) id off ∗
      ([∗list] f ∈ vSized, live_place_pts_uninit T env (placeOffset p f.1) (.own 1) f.2) ∗
      ([∗list] e ∈ var.tagger.entries,
        ∃ tagBs : List ByteVal, ⌜tagBytesCheck T e tagBs⌝ ∗
          live_slice_pts (T := T) id ⟨off.bytesNat + e.1.bytesNat⟩ (.own 1) tagBs) ∗
      ([∗list] g ∈ complementGaps size (tupleFieldIntervals T vSized ++ taggerIntervals var.tagger),
        ∃ padBs : List ByteVal, ⌜padBs.length = g.2.bytesNat⌝ ∗
          live_slice_pts (T := T) id ⟨off.bytesNat + g.1.bytesNat⟩ (.own 1) padBs) ⊢@{IProp GF}
      live_place_pts_uninit T env p (.own 1) (.Enum vmap dt disc size align) := by
  obtain ⟨hvar_wf, _, _, _, _, _, _⟩ :=
    enum_variant_wf_props T env.prog vmap dt disc size align hwf d var hget
  rw [hvar] at hvar_wf
  obtain ⟨hf_wf, _⟩ := Ty.wf_tuple_none T env.prog vSized vHead hvar_wf
  have hflay : ∀ f ∈ vSized, ∃ fsz fal, f.2.layout? T = some (.Sized fsz fal) := fun f hf =>
    let ⟨_, fsz, fal, hlf, _⟩ := hf_wf f hf; ⟨fsz, fal, hlf⟩
  iintro ⟨#Hm, Hfields, Htags, Hgaps⟩
  icases (bigSepL_uninit_to_raw_bss env p (.own 1) vSized hflay) $$ Hfields with
    ⟨%bss, ⟨%hlen, %hbss_sz⟩, Hraws⟩
  icases (live_place_pts_raw_enum_recombine_bss env p id off d vmap dt disc size align var
      vSized vHead hwf hget hvar hdisj halign bss hlen hbss_sz) $$ [Hraws Htags Hgaps] with
    ⟨%bs, _, Hraw⟩
  · iframe Hm Hraws Htags Hgaps
  iapply live_place_pts_raw_to_uninit; iexact Hraw

end RawAlgebra

/-! ## Section 2: Polymorphic Struct & Enum Resolution Helpers -/

section PolyResolveHelpers

variable {T : Type} [Target T] {GF : BundledGFunctors} {hlc : HasLC}
  [InvGS_gen hlc GF] [BasicMemGS T GF] [LLBCBaseGS GF]
  {pc : ProgCtx T} {sem : SemCtx T GF pc}

omit [InvGS_gen hlc GF] [BasicMemGS T GF] [LLBCBaseGS GF] [Target T] in
theorem except_bind_ok_dr {ε α β : Type _} {x : Except ε α} {f : α → Except ε β} {b : β}
    (h : (x >>= f) = .ok b) : ∃ a, x = .ok a ∧ f a = .ok b := by
  cases hx : x with
  | error _ => simp [hx, bind, Except.bind] at h
  | ok a => simp [hx, bind, Except.bind] at h; exact ⟨a, rfl, h⟩

omit [InvGS_gen hlc GF] [BasicMemGS T GF] [LLBCBaseGS GF] [Target T] in
theorem except_ite_throw_ok_dr {α : Type _} {c : Bool} {msg : String}
    {k : Except String α} {v : α}
    (h : (if c = true then do let _ ← (throw msg : Except String Unit); k else k) = .ok v) :
    k = .ok v := by
  cases c <;> simp_all [bind, Except.bind, throw, throwThe, MonadExceptOf.throw]

omit [InvGS_gen hlc GF] [BasicMemGS T GF] [LLBCBaseGS GF] in
theorem forIn_zipIdx_resolvePoly_strip_err_dr
    {env : MonoEnv} (adt : PolyAdtDecl) (allowPo needSelfTrees needNiche : Bool)
    (errHandler : String → List ResolvedTy → Except String (ForInStep (List ResolvedTy)))
    (herr : ∀ e acc, ∃ e', errHandler e acc = .error e') :
    ∀ (xs : List (PolyTyId × Nat)) (acc res : List ResolvedTy),
      (forIn xs acc fun (t, idx) acc =>
        match MiniRust.Poly.resolvePoly? T pc.bundle env t
            (allowPo || !adtUsesTypeVarByValue pc.bundle adt idx) 63
            (needSelfTrees && pc.bundle.hasPointeeOnly &&
              adtUsesTypeVarByValue pc.bundle adt idx (includeZeroArray := true)) needNiche with
        | .ok r => (Pure.pure r : Except String ResolvedTy) >>= fun v =>
            Pure.pure (ForInStep.yield (acc ++ [v]))
        | .error err => errHandler err acc) = Except.ok res →
      (forIn xs acc fun (t, idx) acc => do
        let rArg ← MiniRust.Poly.resolvePoly? T pc.bundle env t
          (allowPo || !adtUsesTypeVarByValue pc.bundle adt idx) 63
          (needSelfTrees && pc.bundle.hasPointeeOnly &&
            adtUsesTypeVarByValue pc.bundle adt idx (includeZeroArray := true)) needNiche
        return ForInStep.yield (acc ++ [rArg])) = Except.ok res
  | [], _, _, hfor => by
    simp only [List.forIn_nil, Pure.pure, Except.pure, Except.ok.injEq] at hfor ⊢; exact hfor
  | (t, idx) :: xs, acc, res, hfor => by
    simp only [List.forIn_cons, bind, Except.bind, Pure.pure, Except.pure] at hfor ⊢
    cases hr : MiniRust.Poly.resolvePoly? T pc.bundle env t
        (allowPo || !adtUsesTypeVarByValue pc.bundle adt idx) 63
        (needSelfTrees && pc.bundle.hasPointeeOnly &&
          adtUsesTypeVarByValue pc.bundle adt idx (includeZeroArray := true)) needNiche with
    | error err =>
      simp only [hr] at hfor
      obtain ⟨e', he'⟩ := herr err acc; simp only [he'] at hfor; cases hfor
    | ok r1 =>
      simp only [hr] at hfor ⊢
      exact forIn_zipIdx_resolvePoly_strip_err_dr adt allowPo needSelfTrees needNiche errHandler herr xs (acc ++ [r1]) res hfor

theorem forIn_zipIdx_to_resolveList_dr
    (hFuel : BundleFuelStable T pc.bundle)
    (κ : InstCtx T GF pc sem)
    {tyApps : List TyApp} {cArgs : List Int} {trArgs : List (TraitArg TyApp)}
    {rTys : List ResolvedTy} {rTrs : List ResolvedTraitRef}
    (hlist : TyApp.resolveList? T pc κ tyApps true 64 = .ok rTys)
    (htrs : TyApp.resolveTraitArgs? T pc κ trArgs = .ok rTrs)
    (adt : PolyAdtDecl) (needSelfTrees : Bool) :
    ∀ (xs : List PolyTyId) (off : Nat) (acc res : List ResolvedTy),
      (forIn (xs.zipIdx off) acc fun (t, idx) acc => do
        let rArg ← MiniRust.Poly.resolvePoly? T pc.bundle
          { tyArgs := rTys, constArgs := cArgs, traitArgs := rTrs } t
          (false || !adtUsesTypeVarByValue pc.bundle adt idx) 63
          (needSelfTrees && pc.bundle.hasPointeeOnly &&
            adtUsesTypeVarByValue pc.bundle adt idx (includeZeroArray := true)) true
        return ForInStep.yield (acc ++ [rArg])) = Except.ok res →
      ∃ ys, res = acc ++ ys ∧
        TyApp.resolveList? T pc κ ((xs.zipIdx off).map (fun (tid, idx) =>
          let nst := needSelfTrees && pc.bundle.hasPointeeOnly &&
            adtUsesTypeVarByValue pc.bundle adt idx (includeZeroArray := true)
          TyApp.polyWith nst tid tyApps cArgs trArgs)) true 64 = .ok ys
  | [], _off, acc, res, hfor => by
    simp only [List.zipIdx] at hfor
    have : acc = res := by simpa [Pure.pure, Except.pure] using hfor
    exact ⟨[], by simp [this], rfl⟩
  | t :: xs, off, acc, res, hfor => by
    simp only [List.zipIdx_cons, List.forIn_cons, bind, Except.bind, Pure.pure, Except.pure] at hfor
    cases hr1 : MiniRust.Poly.resolvePoly? T pc.bundle
        { tyArgs := rTys, constArgs := cArgs, traitArgs := rTrs } t
        (false || !adtUsesTypeVarByValue pc.bundle adt off) 63
        (needSelfTrees && pc.bundle.hasPointeeOnly &&
          adtUsesTypeVarByValue pc.bundle adt off (includeZeroArray := true)) true with
    | error _ => simp only [hr1] at hfor; cases hfor
    | ok r1 =>
      simp only [hr1] at hfor
      have hr1_po := resolvePoly?_allowPo_mono_gen 63
        { tyArgs := rTys, constArgs := cArgs, traitArgs := rTrs } t
        (false || !adtUsesTypeVarByValue pc.bundle adt off)
        (needSelfTrees && pc.bundle.hasPointeeOnly &&
          adtUsesTypeVarByValue pc.bundle adt off (includeZeroArray := true)) true r1 hr1
      have hr1_64 := hFuel.up63 hr1_po
      have hhead : TyApp.resolve? T pc κ
          (TyApp.polyWith (needSelfTrees && pc.bundle.hasPointeeOnly &&
            adtUsesTypeVarByValue pc.bundle adt off (includeZeroArray := true))
            t tyApps cArgs trArgs) true 64 = .ok r1 := by
        rw [TyApp.resolve?_polyWith pc κ _ t tyApps cArgs trArgs true 64, hlist]
        dsimp only [bind, Except.bind]; rw [htrs]; exact hr1_64
      obtain ⟨ys, hres, htail⟩ :=
        forIn_zipIdx_to_resolveList_dr hFuel κ hlist htrs adt needSelfTrees xs (off + 1) (acc ++ [r1]) res hfor
      refine ⟨r1 :: ys, ?_, ?_⟩
      · simp [hres, List.append_assoc]
      · simp only [List.zipIdx_cons, List.map_cons, TyApp.resolveList?, bind, Except.bind, Pure.pure, Except.pure]
        rw [hhead, htail]

omit [Target T] [InvGS_gen hlc GF] [BasicMemGS T GF] [LLBCBaseGS GF] in
private theorem ite_true_eq_dr {α : Type _} {c : Prop} [Decidable c] (h : c) (a b : α) :
    (if c then a else b) = a := by simp only [h, ↓reduceIte]

omit [Target T] [InvGS_gen hlc GF] [BasicMemGS T GF] [LLBCBaseGS GF] in
private theorem ite_false_eq_dr {α : Type _} {c : Prop} [Decidable c] (h : ¬ c) (a b : α) :
    (if c then a else b) = b := by simp only [h, ↓reduceIte]

omit [InvGS_gen hlc GF] [BasicMemGS T GF] [LLBCBaseGS GF] in
private theorem resolveConstsAndTraitsLocal_length_dr
    {env : MonoEnv} {cArgs : List PolyConst} {trArgs : List TraitRefId}
    {mConsts : List Int} {rTraits : List ResolvedTraitRef}
    (h : resolveConstsAndTraitsLocal T pc.bundle env cArgs trArgs 63 = .ok (mConsts, rTraits)) :
    rTraits.length = trArgs.length :=
  (resolveConstsAndTraits_traitRefs_inv h).1

omit [InvGS_gen hlc GF] [BasicMemGS T GF] [LLBCBaseGS GF] in
theorem resolvePoly?_adt_entry_direct_dr
    {env : MonoEnv} (henv_nc : LLBC.Poly.MonoEnvAll (fun r => r.isCycleStub = false) env)
    {id : PolyTyId} {declId : Nat} {tArgs : List PolyTyId}
    {cArgs' : List PolyConst} {trArgs' : List TraitRefId} {adt : PolyAdtDecl} {rty : ResolvedTy}
    (needSelfTrees : Bool)
    (hget : getPolyTy? pc.bundle id = .ok (.Adt declId tArgs cArgs' trArgs'))
    (hadt : findAdt? pc.bundle declId = .ok adt)
    (hnotAlias : ∀ inner, adt.kind ≠ .Alias inner)
    (hpoly : MiniRust.Poly.resolvePoly? T pc.bundle env id false 64 needSelfTrees true = .ok rty) :
    ∃ (rTys63 : List ResolvedTy) (mConsts63 : List Int) (rTraits63 : List ResolvedTraitRef)
      (entry : OracleEntry) (spec : AdtReprSpec),
      (forIn tArgs.zipIdx ([] : List ResolvedTy) fun (t, idx) acc => do
        let rArg ← MiniRust.Poly.resolvePoly? T pc.bundle env t
          (false || !adtUsesTypeVarByValue pc.bundle adt idx) 63
          (needSelfTrees && pc.bundle.hasPointeeOnly &&
            adtUsesTypeVarByValue pc.bundle adt idx (includeZeroArray := true)) true
        return ForInStep.yield (acc ++ [rArg])) = Except.ok rTys63 ∧
      (∀ r ∈ rTys63, r.isCycleStub = false) ∧
      resolveConstsAndTraitsLocal T pc.bundle env cArgs' trArgs' 63 = .ok (mConsts63, rTraits63) ∧
      entry ∈ pc.bundle.oracle.entries ∧
      entry.matchesKeyDestructCompat declId (rTys63.map (·.ty)) mConsts63 (rTys63.map (·.pointee))
        rTraits63 (rTys63.map (·.isPointeeOnly))
        (normNicheTrees (rTys63.map (·.nicheTree)))
        (normDynAssocs (rTys63.map (·.dynAssocs)))
        (normDynAssocArgKeysList (rTys63.map (·.dynAssocArgKeys)))
        (rTys63.map (·.dynAssocValKeys)) (rTys63.map (·.nominalKey))
        (normRawMarkers (rTys63.map ResolvedTy.rawMarkersOpt)) = true ∧
      entry.declId = declId ∧
      entry.pointeeOnly = false ∧
      entry.pointeeInfo = some rty.pointee ∧
      entry.monoTy = rty.ty ∧
      buildEntrySpec? T pc.bundle entry = .ok (spec,
        { ty := rty.ty, pointee := rty.pointee,
          rawUnpin? := entry.rawUnpin?, rawUnsafeUnpin? := entry.rawUnsafeUnpin? }) ∧
      AdtHasRepr T pc.env.prog spec
        { ty := rty.ty, pointee := rty.pointee,
          rawUnpin? := entry.rawUnpin?, rawUnsafeUnpin? := entry.rawUnsafeUnpin? }
        pc.bundle.cEnumMinBytes := by
  unfold MiniRust.Poly.resolvePoly? at hpoly
  rw [hget] at hpoly; dsimp only [bind, Except.bind] at hpoly
  obtain ⟨adt', hadt', hrest1⟩ := except_bind_ok_dr hpoly
  have hadtEq : adt' = adt := by rw [hadt] at hadt'; exact (Except.ok.inj hadt').symm
  cases hadtEq
  obtain ⟨rTys63, hforT, hrest2⟩ := except_bind_ok_dr hrest1
  obtain ⟨mConsts63, hmC, hrest3⟩ := except_bind_ok_dr hrest2
  obtain ⟨⟨rTraits63, _⟩, hforTr, hrest4⟩ := except_bind_ok_dr hrest3
  have hforT' : (forIn tArgs.zipIdx ([] : List ResolvedTy) fun (t, idx) acc => do
      let rArg ← MiniRust.Poly.resolvePoly? T pc.bundle env t
        (false || !adtUsesTypeVarByValue pc.bundle adt idx) 63
        (needSelfTrees && pc.bundle.hasPointeeOnly &&
          adtUsesTypeVarByValue pc.bundle adt idx (includeZeroArray := true)) true
      return ForInStep.yield (acc ++ [rArg])) = Except.ok rTys63 := by
    refine forIn_zipIdx_resolvePoly_strip_err_dr adt false needSelfTrees true _ ?_ tArgs.zipIdx [] rTys63 hforT
    intro e _acc
    by_cases hst : (e.startsWith "LayoutOracle missing entry" || e.startsWith "LayoutOracle entry for Adt ") = true
    · simp only [hst, ↓reduceIte]; split <;> exact ⟨_, rfl⟩
    · simp only [hst, Bool.false_eq_true, ↓reduceIte]; exact ⟨e, rfl⟩
  have hrTys_nc : ∀ r ∈ rTys63, r.isCycleStub = false := by
    have hgen : ∀ (xs : List (PolyTyId × Nat)) (acc res : List ResolvedTy),
        (∀ r ∈ acc, r.isCycleStub = false) →
        (forIn xs acc fun (t, idx) acc => do
          let rArg ← MiniRust.Poly.resolvePoly? T pc.bundle env t
            (false || !adtUsesTypeVarByValue pc.bundle adt idx) 63
            (needSelfTrees && pc.bundle.hasPointeeOnly &&
              adtUsesTypeVarByValue pc.bundle adt idx (includeZeroArray := true)) true
          return ForInStep.yield (acc ++ [rArg])) = Except.ok res →
        ∀ r ∈ res, r.isCycleStub = false := by
      intro xs; induction xs with
      | nil => intro acc res hacc hf; simp only [List.forIn_nil, Pure.pure, Except.pure, Except.ok.injEq] at hf; subst hf; exact hacc
      | cons p xs ih =>
        rcases p with ⟨t, idx⟩; intro acc res hacc hf
        simp only [List.forIn_cons, bind, Except.bind, Pure.pure, Except.pure] at hf
        cases hr1 : MiniRust.Poly.resolvePoly? T pc.bundle env t
            (false || !adtUsesTypeVarByValue pc.bundle adt idx) 63
            (needSelfTrees && pc.bundle.hasPointeeOnly &&
              adtUsesTypeVarByValue pc.bundle adt idx (includeZeroArray := true)) true with
        | error _ => simp only [hr1] at hf; cases hf
        | ok r1 =>
          simp only [hr1] at hf
          refine ih (acc ++ [r1]) res (fun x hx => ?_) hf
          rcases List.mem_append.mp hx with hx | hx
          · exact hacc x hx
          · simp only [List.mem_singleton] at hx; subst hx
            exact LLBC.Poly.resolvePoly?_isCycleStub_false pc.noCycleStubs henv_nc hr1
    exact hgen tArgs.zipIdx [] rTys63 (fun _ h => by cases h) hforT'
  have hct : resolveConstsAndTraitsLocal T pc.bundle env cArgs' trArgs' 63 = .ok (mConsts63, rTraits63) := by
    unfold resolveConstsAndTraitsLocal resolveConstsAndTraits
    simp only [bind, Except.bind, Pure.pure, Except.pure] at hmC hforTr ⊢; rw [hmC]; dsimp only; rw [hforTr]
  have hOracleOk : ∃ entry,
      pc.bundle.oracle.lookup? declId (rTys63.map (·.ty)) mConsts63
          (rTys63.map (·.pointee)) rTraits63 (rTys63.map (·.isPointeeOnly))
          (normNicheTrees (rTys63.map (·.nicheTree)))
          (normDynAssocs (rTys63.map (·.dynAssocs)))
          (normDynAssocArgKeysList (rTys63.map (·.dynAssocArgKeys)))
          (rTys63.map (·.dynAssocValKeys)) (rTys63.map (·.nominalKey))
          (normRawMarkers (rTys63.map ResolvedTy.rawMarkersOpt)) = some entry ∧
        entry.pointeeOnly = false ∧ entry.pointeeInfo = some rty.pointee ∧ entry.monoTy = rty.ty := by
    cases hk : adt.kind with
    | Alias inner => exact absurd hk (hnotAlias inner)
    | Struct _ | Union _ | Enum _ =>
      rw [hk] at hrest4; dsimp only at hrest4
      by_cases hunp : (((!adt.isPhantomPinned) && (!adt.isUnsafePinned)) &&
          (((adt.unpinRule == .Unknown) || (adt.unsafeUnpinRule == .Unknown)) ||
            ((!false) && (adt.freezeRule == .Unknown)))) = true
      · rw [ite_true_eq_dr hunp] at hrest4; cases hrest4
      · rw [ite_false_eq_dr hunp] at hrest4
        cases hlook : pc.bundle.oracle.lookup? declId (rTys63.map (·.ty)) mConsts63
            (rTys63.map (·.pointee)) rTraits63 (rTys63.map (·.isPointeeOnly))
            (normNicheTrees (rTys63.map (·.nicheTree)))
            (normDynAssocs (rTys63.map (·.dynAssocs)))
            (normDynAssocArgKeysList (rTys63.map (·.dynAssocArgKeys)))
            (rTys63.map (·.dynAssocValKeys)) (rTys63.map (·.nominalKey))
            (normRawMarkers (rTys63.map ResolvedTy.rawMarkersOpt)) with
        | none =>
          rw [hlook] at hrest4; dsimp only at hrest4; rw [ite_false_eq_dr hunp] at hrest4
          obtain ⟨_, _, hrest5⟩ := except_bind_ok_dr hrest4
          rw [ite_true_eq_dr (c := ((63 : Nat) ≥ 61)) (by decide)] at hrest5
          obtain ⟨_, _, hrest6⟩ := except_bind_ok_dr hrest5
          split at hrest6 <;> cases hrest6
        | some entry =>
          rw [hlook] at hrest4; dsimp only at hrest4
          cases hpo : entry.pointeeOnly with
          | true => rw [hpo] at hrest4; cases hrest4
          | false =>
            rw [hpo] at hrest4
            rw [ite_false_eq_dr (c := (false && !false) = true) Bool.noConfusion] at hrest4
            cases hpi : entry.pointeeInfo with
            | none => rw [hpi] at hrest4; cases hrest4
            | some pi =>
              rw [hpi] at hrest4; dsimp only [Pure.pure, Except.pure] at hrest4
              split at hrest4
              · simp only [Except.ok.injEq] at hrest4; exact ⟨entry, rfl, hpo, by rw [← hrest4]; exact hpi, by rw [← hrest4]⟩
              · split at hrest4
                · rename_i hfalse; cases hfalse
                · split at hrest4
                  · split at hrest4
                    · cases h5 : rTys63.head? <;> rw [h5] at hrest4 <;> simp only [Except.ok.injEq] at hrest4 <;>
                        exact ⟨entry, rfl, hpo, by rw [← hrest4]; exact hpi, by rw [← hrest4]⟩
                    · obtain ⟨_, _, h5⟩ := except_bind_ok_dr hrest4
                      simp only [Except.ok.injEq] at h5; exact ⟨entry, rfl, hpo, by rw [← h5]; exact hpi, by rw [← h5]⟩
                  · simp only [Except.ok.injEq] at hrest4; exact ⟨entry, rfl, hpo, by rw [← hrest4]; exact hpi, by rw [← hrest4]⟩
    | Opaque =>
      rw [hk] at hrest4; dsimp only at hrest4
      by_cases hunp : (((!adt.isPhantomPinned) && (!adt.isUnsafePinned)) &&
          (((adt.unpinRule == .Unknown) || (adt.unsafeUnpinRule == .Unknown)) ||
            ((!true) && (adt.freezeRule == .Unknown)))) = true
      · rw [ite_true_eq_dr hunp] at hrest4; cases hrest4
      · rw [ite_false_eq_dr hunp] at hrest4
        cases hlook : pc.bundle.oracle.lookup? declId (rTys63.map (·.ty)) mConsts63
            (rTys63.map (·.pointee)) rTraits63 (rTys63.map (·.isPointeeOnly))
            (normNicheTrees (rTys63.map (·.nicheTree)))
            (normDynAssocs (rTys63.map (·.dynAssocs)))
            (normDynAssocArgKeysList (rTys63.map (·.dynAssocArgKeys)))
            (rTys63.map (·.dynAssocValKeys)) (rTys63.map (·.nominalKey))
            (normRawMarkers (rTys63.map ResolvedTy.rawMarkersOpt)) with
        | none =>
          rw [hlook] at hrest4; dsimp only at hrest4; rw [ite_false_eq_dr hunp] at hrest4
          obtain ⟨_, _, hrest5⟩ := except_bind_ok_dr hrest4
          rw [ite_true_eq_dr (c := ((63 : Nat) ≥ 61)) (by decide)] at hrest5
          rw [List.forIn_nil] at hrest5; dsimp only [Pure.pure, Except.pure] at hrest5
          split at hrest5 <;> cases hrest5
        | some entry =>
          rw [hlook] at hrest4; dsimp only at hrest4
          cases hpo : entry.pointeeOnly with
          | true => rw [hpo] at hrest4; cases hrest4
          | false =>
            rw [hpo] at hrest4
            rw [ite_false_eq_dr (c := (false && !false) = true) Bool.noConfusion] at hrest4
            cases hpi : entry.pointeeInfo with
            | none => rw [hpi] at hrest4; cases hrest4
            | some pi =>
              rw [hpi] at hrest4; dsimp only [Pure.pure, Except.pure] at hrest4
              split at hrest4
              · simp only [Except.ok.injEq] at hrest4; exact ⟨entry, rfl, hpo, by rw [← hrest4]; exact hpi, by rw [← hrest4]⟩
              · split at hrest4
                · rename_i hfalse; cases hfalse
                · split at hrest4
                  · split at hrest4
                    · cases h5 : rTys63.head? <;> rw [h5] at hrest4 <;> simp only [Except.ok.injEq] at hrest4 <;>
                        exact ⟨entry, rfl, hpo, by rw [← hrest4]; exact hpi, by rw [← hrest4]⟩
                    · simp only [Except.ok.injEq] at hrest4; exact ⟨entry, rfl, hpo, by rw [← hrest4]; exact hpi, by rw [← hrest4]⟩
                  · simp only [Except.ok.injEq] at hrest4; exact ⟨entry, rfl, hpo, by rw [← hrest4]; exact hpi, by rw [← hrest4]⟩
  rcases hOracleOk with ⟨entry, hlook, hpo, hpiEq, htyEq⟩
  obtain ⟨hmem, hcompat⟩ := LLBC.Poly.oracle_lookup?_mem hlook
  obtain ⟨spec, r0, hspec, hrepr⟩ := pc.oracleValid.2 entry hmem
  have hr0 := buildEntrySpec?_r_eq_nonpo hpo hspec hpiEq
  subst hr0
  have hdeclId : entry.declId = declId := by
    unfold OracleEntry.matchesKeyDestructCompat at hcompat
    simp only [Bool.and_eq_true, beq_iff_eq] at hcompat; exact hcompat.1.1.1.1.1.1.1.1.1.1.1
  refine ⟨rTys63, mConsts63, rTraits63, entry, spec, hforT', hrTys_nc, hct, hmem, hcompat,
    hdeclId, hpo, hpiEq, htyEq, by simpa [htyEq] using hspec, by simpa [htyEq] using hrepr⟩

omit [InvGS_gen hlc GF] [BasicMemGS T GF] [LLBCBaseGS GF] in
theorem resolvePoly?_struct_fields_direct_dr
    {env : MonoEnv} (henv_nc : LLBC.Poly.MonoEnvAll (fun r => r.isCycleStub = false) env)
    {id : PolyTyId} {declId : Nat} {tArgs : List PolyTyId}
    {cArgs' : List PolyConst} {trArgs' : List TraitRefId} {adt : PolyAdtDecl}
    {fields : List PolyTyId} {rty : ResolvedTy}
    (needSelfTrees : Bool)
    (hget : getPolyTy? pc.bundle id = .ok (.Adt declId tArgs cArgs' trArgs'))
    (hadt : findAdt? pc.bundle declId = .ok adt)
    (hnotBox : adt.isBox = false)
    (hkind : adt.kind = .Struct fields)
    (hpoly : MiniRust.Poly.resolvePoly? T pc.bundle env id false 64 needSelfTrees true = .ok rty) :
    ∃ (rTys63 entryTys : List ResolvedTy) (mConsts63 : List Int) (rTraits63 entryTraits : List ResolvedTraitRef)
      (rFields : List ResolvedTy) (sizedFields : List (Offset × Ty))
      (head : TupleHeadLayout) (unsizedField : Option Ty),
      (forIn tArgs.zipIdx ([] : List ResolvedTy) fun (t, idx) acc => do
        let rArg ← MiniRust.Poly.resolvePoly? T pc.bundle env t
          (false || !adtUsesTypeVarByValue pc.bundle adt idx) 63
          (needSelfTrees && pc.bundle.hasPointeeOnly &&
            adtUsesTypeVarByValue pc.bundle adt idx (includeZeroArray := true)) true
        return ForInStep.yield (acc ++ [rArg])) = Except.ok rTys63 ∧
      resolveConstsAndTraitsLocal T pc.bundle env cArgs' trArgs' 63 = .ok (mConsts63, rTraits63) ∧
      fields.mapM (MiniRust.Poly.resolvePoly? T pc.bundle.withFreshClosures
        { tyArgs := entryTys, constArgs := mConsts63, traitArgs := entryTraits }) = .ok rFields ∧
      (∀ fid ∈ fields, ∀ r₁ r₂,
        MiniRust.Poly.resolvePoly? T pc.bundle.withFreshClosures
          { tyArgs := entryTys, constArgs := mConsts63, traitArgs := entryTraits } fid false 64 = .ok r₁ →
        MiniRust.Poly.resolvePoly? T pc.bundle
          { tyArgs := rTys63, constArgs := mConsts63, traitArgs := rTraits63 } fid false 64 = .ok r₂ →
        r₁.ty = r₂.ty ∧ r₁.pointee = r₂.pointee) ∧
      rty.ty = .Tuple sizedFields head unsizedField ∧
      (unsizedField = none →
        sizedFields.length = rFields.length ∧
        ∀ i (hi : i < rFields.length) (hs : i < sizedFields.length),
          (sizedFields[i]'hs).2 = (rFields[i]'hi).ty) := by
  have hnotAlias : ∀ inner, adt.kind ≠ .Alias inner := fun _ hk => by rw [hkind] at hk; cases hk
  obtain ⟨rTys63, mConsts63, rTraits63, entry, spec, hforT, hrTys_nc, hct, hmem, hcompat,
    hdeclId, hpo, hpiEq, _, hspec, hrepr⟩ :=
    resolvePoly?_adt_entry_direct_dr henv_nc needSelfTrees hget hadt hnotAlias hpoly
  have hadtEntry : findAdt? pc.bundle entry.declId = .ok adt := by rw [hdeclId]; exact hadt
  obtain ⟨entryEnv, rFields, hbuild, hmap, hspecEq⟩ :=
    buildEntrySpec?_struct_eq_laws hadtEntry hnotBox hpo hkind hspec hpiEq
  obtain ⟨htrArgsLen, hEntries⟩ := pc.oracleExact declId adt hadt
  have htrArgsLen' : trArgs'.length = adt.numTraitClauses :=
    htrArgsLen tArgs cArgs' trArgs' (LLBC.Poly.getPolyTy?_mem_polyTypes hget)
  have hrTraitsLen : rTraits63.length = adt.numTraitClauses := by
    rw [resolveConstsAndTraitsLocal_length_dr hct, htrArgsLen']
  obtain ⟨hptsLen, hpoLen, _, htrNL, _, _, hcongr⟩ := hEntries entry hmem hdeclId
  have htrNL_weak : !entry.resolvedTraitArgs.isEmpty = true ∨ entry.traitRefs = [] :=
    ((Bool.or_eq_true _ _).mp htrNL.1).imp_right List.isEmpty_iff.mp
  obtain ⟨rWs, _, henvEq⟩ := LLBC.Poly.buildEntryEnv?_of_matchesKeyDestructCompat hcompat hptsLen hpoLen htrNL_weak hbuild
  rw [LLBC.Poly.mapM_except_congr (fun fid hfid =>
    htrNL.2 entryEnv hbuild fid (by rw [hkind]; exact hfid))] at hmap
  subst entryEnv
  rw [hspecEq] at hrepr
  obtain ⟨sizedFields, head, unsizedField, hinv⟩ := LLBC.Poly.AdtHasRepr.inv_struct hrepr
  refine ⟨rTys63, _, mConsts63, rTraits63, entry.resolvedTraitArgs, rFields, sizedFields, head, unsizedField,
    hforT, hct, hmap, ?_, hinv.1, fun hu => ⟨(hinv.2.2.2.2.1 hu).1, (hinv.2.2.2.2.1 hu).2⟩⟩
  intro fid hfid r₁ r₂ hr₁ hr₂
  exact hcongr rTys63 mConsts63 rTraits63 hrTraitsLen hrTys_nc hcompat fid r₁ r₂
    (by rw [hkind]; exact hfid) hr₁ hr₂

omit [InvGS_gen hlc GF] [BasicMemGS T GF] [LLBCBaseGS GF] in
theorem resolvePoly?_enum_fields_direct_dr
    {env : MonoEnv} (henv_nc : LLBC.Poly.MonoEnvAll (fun r => r.isCycleStub = false) env)
    {id : PolyTyId} {declId : Nat} {tArgs : List PolyTyId}
    {cArgs' : List PolyConst} {trArgs' : List TraitRefId} {adt : PolyAdtDecl}
    {variants : List (String × Int × List PolyTyId)} {rty : ResolvedTy}
    (needSelfTrees : Bool)
    (hget : getPolyTy? pc.bundle id = .ok (.Adt declId tArgs cArgs' trArgs'))
    (hadt : findAdt? pc.bundle declId = .ok adt)
    (hnotBox : adt.isBox = false)
    (hkind : adt.kind = .Enum variants)
    (hpoly : MiniRust.Poly.resolvePoly? T pc.bundle env id false 64 needSelfTrees true = .ok rty) :
    ∃ (rTys63 entryTys : List ResolvedTy) (mConsts63 : List Int) (rTraits63 entryTraits : List ResolvedTraitRef)
      (rVariants : List (Int × List ResolvedTy)) (vmap : SpecMap Int Variant)
      (discTy : IntType) (disc : Discriminator) (size : Size) (align : Align),
      (forIn tArgs.zipIdx ([] : List ResolvedTy) fun (t, idx) acc => do
        let rArg ← MiniRust.Poly.resolvePoly? T pc.bundle env t
          (false || !adtUsesTypeVarByValue pc.bundle adt idx) 63
          (needSelfTrees && pc.bundle.hasPointeeOnly &&
            adtUsesTypeVarByValue pc.bundle adt idx (includeZeroArray := true)) true
        return ForInStep.yield (acc ++ [rArg])) = Except.ok rTys63 ∧
      resolveConstsAndTraitsLocal T pc.bundle env cArgs' trArgs' 63 = .ok (mConsts63, rTraits63) ∧
      variants.mapM (fun (_, disc, fs) => do
        let rFs ← fs.mapM (MiniRust.Poly.resolvePoly? T pc.bundle.withFreshClosures
          { tyArgs := entryTys, constArgs := mConsts63, traitArgs := entryTraits })
        pure (disc, rFs)) = .ok rVariants ∧
      (∀ vn vd fs, (vn, vd, fs) ∈ variants → ∀ fid ∈ fs, ∀ r₁ r₂,
        MiniRust.Poly.resolvePoly? T pc.bundle.withFreshClosures
          { tyArgs := entryTys, constArgs := mConsts63, traitArgs := entryTraits } fid false 64 = .ok r₁ →
        MiniRust.Poly.resolvePoly? T pc.bundle
          { tyArgs := rTys63, constArgs := mConsts63, traitArgs := rTraits63 } fid false 64 = .ok r₂ →
        r₁.ty = r₂.ty ∧ r₁.pointee = r₂.pointee) ∧
      rty.ty = .Enum vmap discTy disc size align ∧
      (∀ d rFs, (d, rFs) ∈ rVariants →
        ∃ var vSized vHead,
          vmap.get d = some var ∧
          var.ty = .Tuple vSized vHead none ∧
          vSized.length = rFs.length ∧
          ∀ i (hi : i < rFs.length) (hs : i < vSized.length), (vSized[i]'hs).2 = (rFs[i]'hi).ty) := by
  have hnotAlias : ∀ inner, adt.kind ≠ .Alias inner := fun _ hk => by rw [hkind] at hk; cases hk
  obtain ⟨rTys63, mConsts63, rTraits63, entry, spec, hforT, hrTys_nc, hct, hmem, hcompat,
    hdeclId, hpo, hpiEq, _, hspec, hrepr⟩ :=
    resolvePoly?_adt_entry_direct_dr henv_nc needSelfTrees hget hadt hnotAlias hpoly
  have hadtEntry : findAdt? pc.bundle entry.declId = .ok adt := by rw [hdeclId]; exact hadt
  obtain ⟨entryEnv, rVariants, hbuild, hmap, hspecEq⟩ :=
    buildEntrySpec?_enum_eq_laws hadtEntry hnotBox hpo hkind hspec hpiEq
  obtain ⟨htrArgsLen, hEntries⟩ := pc.oracleExact declId adt hadt
  have htrArgsLen' : trArgs'.length = adt.numTraitClauses :=
    htrArgsLen tArgs cArgs' trArgs' (LLBC.Poly.getPolyTy?_mem_polyTypes hget)
  have hrTraitsLen : rTraits63.length = adt.numTraitClauses := by
    rw [resolveConstsAndTraitsLocal_length_dr hct, htrArgsLen']
  obtain ⟨hptsLen, hpoLen, _, htrNL, _, _, hcongr⟩ := hEntries entry hmem hdeclId
  have htrNL_weak : !entry.resolvedTraitArgs.isEmpty = true ∨ entry.traitRefs = [] :=
    ((Bool.or_eq_true _ _).mp htrNL.1).imp_right List.isEmpty_iff.mp
  obtain ⟨rWs, _, henvEq⟩ := LLBC.Poly.buildEntryEnv?_of_matchesKeyDestructCompat hcompat hptsLen hpoLen htrNL_weak hbuild
  rw [LLBC.Poly.enum_variants_mapM_except_congr (fun vn vd fs hv fid hfid =>
    htrNL.2 entryEnv hbuild fid (by rw [hkind]; exact ⟨vn, vd, fs, hv, hfid⟩))] at hmap
  subst entryEnv
  rw [hspecEq] at hrepr
  obtain ⟨vmap, discTy, disc, size, align, hinv⟩ := LLBC.Poly.AdtHasRepr.inv_enum hrepr
  refine ⟨rTys63, _, mConsts63, rTraits63, entry.resolvedTraitArgs, rVariants, vmap, discTy, disc, size, align,
    hforT, hct, hmap, ?_, hinv.1, fun d rFs hd => ?_⟩
  · intro vn vd fs hmem_v fid hfid r₁ r₂ hr₁ hr₂
    exact hcongr rTys63 mConsts63 rTraits63 hrTraitsLen hrTys_nc hcompat fid r₁ r₂
      (by rw [hkind]; exact ⟨vn, vd, fs, hmem_v, hfid⟩) hr₁ hr₂
  · rcases hinv.2.2.2.2.2.2.1 d rFs hd with ⟨var, vSized, vHead, h1, h2, _, _, h5, h6, _⟩
    exact ⟨var, vSized, vHead, h1, h2, h5, h6⟩

omit [InvGS_gen hlc GF] [BasicMemGS T GF] [LLBCBaseGS GF] [Target T] in
theorem mapM_rel_of_pointwise_dr {α β ε : Type _} {R : β → β → Prop}
    {f g : α → Except ε β} :
    ∀ {xs : List α} {rs₁ rs₂ : List β},
      xs.mapM f = .ok rs₁ →
      xs.mapM g = .ok rs₂ →
      (∀ x ∈ xs, ∀ a b, f x = .ok a → g x = .ok b → R a b) →
      rs₁.length = rs₂.length ∧ ∀ (i : Nat) (h1 : i < rs₁.length) (h2 : i < rs₂.length),
        R (rs₁[i]'h1) (rs₂[i]'h2)
  | [], rs₁, rs₂, h1, h2, _ => by
    simp only [List.mapM_nil, Pure.pure, Except.pure, Except.ok.injEq] at h1 h2
    subst h1; subst h2; exact ⟨rfl, fun i hi => False.elim (Nat.not_lt_zero i hi)⟩
  | x :: xs, rs₁, rs₂, h1, h2, hagree => by
    simp only [List.mapM_cons, bind, Except.bind, Pure.pure, Except.pure] at h1 h2
    obtain ⟨a, ha, hrest1⟩ := except_bind_ok_dr h1
    obtain ⟨b, hb, hrest2⟩ := except_bind_ok_dr h2
    obtain ⟨rs1', has, hret1⟩ := except_bind_ok_dr hrest1
    obtain ⟨rs2', hbs, hret2⟩ := except_bind_ok_dr hrest2
    simp only [Except.ok.injEq] at hret1 hret2; subst hret1; subst hret2
    have hrest := mapM_rel_of_pointwise_dr (R := R) has hbs (fun y hy => hagree y (by simp [hy]))
    refine ⟨by simp [hrest.1], fun i h1' h2' => ?_⟩
    cases i with
    | zero => exact hagree x (by simp) a b ha hb
    | succ j => exact hrest.2 j (Nat.lt_of_succ_lt_succ h1') (Nat.lt_of_succ_lt_succ h2')

omit [InvGS_gen hlc GF] [BasicMemGS T GF] [LLBCBaseGS GF] [Target T] in
theorem exists_getElem_error_of_mapM_error_dr {α β ε : Type _}
    {g : α → Except ε β} :
    ∀ {xs : List α} {e : ε},
      xs.mapM g = .error e →
      ∃ (i : Nat) (hi : i < xs.length) (e' : ε), g (xs[i]'hi) = .error e'
  | [], _, h => by simp [List.mapM_nil, Pure.pure, Except.pure] at h
  | x :: xs, _, h => by
    simp only [List.mapM_cons, bind, Except.bind, Pure.pure, Except.pure] at h
    cases hx : g x with
    | error e' => exact ⟨0, by simp, e', by simpa using hx⟩
    | ok _ =>
      simp only [hx] at h
      cases hxs : xs.mapM g with
      | ok _ => simp [hxs] at h
      | error _ =>
        obtain ⟨j, hj, e'', hgj⟩ := exists_getElem_error_of_mapM_error_dr hxs
        exact ⟨j + 1, Nat.succ_lt_succ hj, e'', by simpa using hgj⟩

omit [InvGS_gen hlc GF] [BasicMemGS T GF] [LLBCBaseGS GF] in
theorem mapM_resolvePoly_getElem_dr
    {bundle : PolyBundle} (env : MonoEnv) :
    ∀ (fids : List PolyTyId) (rs : List ResolvedTy),
      fids.mapM (MiniRust.Poly.resolvePoly? T bundle env) = .ok rs →
      rs.length = fids.length ∧
      ∀ (i : Nat) (hi1 : i < fids.length) (hi2 : i < rs.length),
        MiniRust.Poly.resolvePoly? T bundle env (fids[i]'hi1) false 64 = .ok (rs[i]'hi2)
  | [], rs, h => by
    simp only [List.mapM_nil, Pure.pure, Except.pure, Except.ok.injEq] at h
    subst h; exact ⟨rfl, fun i hi => False.elim (Nat.not_lt_zero i hi)⟩
  | fid :: fids', rs, h => by
    simp only [List.mapM_cons, bind, Except.bind, Pure.pure, Except.pure] at h
    cases hr0 : MiniRust.Poly.resolvePoly? T bundle env fid false 64 with
    | error _ => simp [hr0] at h
    | ok r0 =>
      simp only [hr0] at h
      cases hrs : fids'.mapM (MiniRust.Poly.resolvePoly? T bundle env) with
      | error _ => simp [hrs] at h
      | ok rs' =>
        simp only [hrs, Except.ok.injEq] at h; subst h
        have ih := mapM_resolvePoly_getElem_dr env fids' rs' hrs
        refine ⟨by simp [ih.1], fun i hi1 hi2 => ?_⟩
        cases i with
        | zero => exact hr0
        | succ j => exact ih.2 j (Nat.lt_of_succ_lt_succ hi1) (Nat.lt_of_succ_lt_succ hi2)

omit [InvGS_gen hlc GF] [BasicMemGS T GF] [LLBCBaseGS GF] in
theorem enum_variants_find_mapM_dr
    {bundle : PolyBundle} (env : MonoEnv) (d : Int) (vn : String) (vd : Int) (vFields : List PolyTyId) :
    ∀ (variants : List (String × Int × List PolyTyId)) (rVariants : List (Int × List ResolvedTy)),
      variants.find? (fun (_, d', _) => d' == d) = some (vn, vd, vFields) →
      variants.mapM (fun (_, disc, fs) => do
        let rFs ← fs.mapM (MiniRust.Poly.resolvePoly? T bundle env)
        Pure.pure (disc, rFs)) = .ok rVariants →
      ∃ rFs, (d, rFs) ∈ rVariants ∧ vFields.mapM (MiniRust.Poly.resolvePoly? T bundle env) = .ok rFs
  | [], _, hf, _ => by simp at hf
  | (_, disc, fs) :: vs, rVariants, hf, hm => by
    simp only [List.mapM_cons, bind, Except.bind, Pure.pure, Except.pure] at hm
    cases hfs : fs.mapM (MiniRust.Poly.resolvePoly? T bundle env) with
    | error _ => simp [hfs] at hm
    | ok rFs =>
      simp only [hfs] at hm; split at hm
      · cases hm
      · rename_i rRest hrest; simp only [Except.ok.injEq] at hm; subst hm
        dsimp only [List.find?] at hf
        cases heq : (disc == d) with
        | true =>
          simp only [heq] at hf; cases hf; have hd : vd = d := beq_iff_eq.mp heq; subst hd
          exact ⟨rFs, by simp, hfs⟩
        | false =>
          simp only [heq] at hf
          have hrest' : vs.mapM (fun (_, disc, fs) => do
              let rFs ← fs.mapM (MiniRust.Poly.resolvePoly? T bundle env)
              Pure.pure (disc, rFs)) = .ok rRest := by
            simpa only [bind, Except.bind, Pure.pure, Except.pure] using hrest
          obtain ⟨rFs', hmem, hmap'⟩ := enum_variants_find_mapM_dr env d vn vd vFields vs rRest hf hrest'
          exact ⟨rFs', by simp [hmem], hmap'⟩

theorem resolveList?_zip_mem_resolve?_dr
    (κ : InstCtx T GF pc sem) :
    ∀ (ts : List TyApp) (rs : List ResolvedTy),
      TyApp.resolveList? T pc κ ts true 64 = .ok rs →
      ∀ a r, (a, r) ∈ ts.zip rs → TyApp.resolve? T pc κ a true 64 = .ok r
  | [], _, _, _, _, hm => by simp at hm
  | t :: ts', rs, h, a, r, hm => by
    simp only [TyApp.resolveList?, bind, Except.bind, Pure.pure, Except.pure] at h
    cases ht : TyApp.resolve? T pc κ t true 64 with
    | error _ => simp [ht] at h
    | ok r0 =>
      simp only [ht] at h
      cases hts : TyApp.resolveList? T pc κ ts' true 64 with
      | error _ => simp [hts] at h
      | ok rs' =>
        simp only [hts, Except.ok.injEq] at h; subst h
        simp only [List.zip_cons_cons, List.mem_cons] at hm
        rcases hm with ⟨rfl, rfl⟩ | hm'
        · exact ht
        · exact resolveList?_zip_mem_resolve?_dr κ ts' rs' hts a r hm'

theorem evalOwnPlace_poly_error_dr
    (κ : InstCtx T GF pc sem) (Φ : TyApp → SemTyPreds GF)
    {id : PolyTyId} {tyApps : List TyApp} {cArgs : List Int} {trArgs : List (TraitArg TyApp)}
    (γt : LLBCThreadId) (p : MrPlace) (v : LLBCVal) (aliasFuel : Nat) {e : String}
    (herr : TyApp.resolve? T pc κ (.poly id tyApps cArgs trArgs) false 64 = .error e) :
    evalOwnPlace κ Φ (.poly id tyApps cArgs trArgs) γt p v aliasFuel ⊢@{IProp GF} iprop(⌜False⌝) := by
  rw [evalOwnPlace_poly κ Φ id tyApps cArgs trArgs γt p v aliasFuel]; unfold evalOwnPlacePoly
  simp only [TyApp.polyWith_true, herr]; iintro %h; cases h

theorem evalOwnPlaceFieldList_poly_error_dr
    (κ : InstCtx T GF pc sem) (Φ : TyApp → SemTyPreds GF) (aliasFuel : Nat) :
    ∀ (fieldApps : List TyApp) (p : MrPlace) (sizedFields : List (Offset × Ty))
      (γt : LLBCThreadId) (vs : List LLBCVal) (i : Nat)
      (hi_fa : i < fieldApps.length) (_hi_sf : i < sizedFields.length) (_hi_vs : i < vs.length)
      {fid : PolyTyId} {subApps : List TyApp} {mConsts : List Int} {subTrArgs : List (TraitArg TyApp)}
      {e : String},
      fieldApps[i]'hi_fa = .poly fid subApps mConsts subTrArgs →
      TyApp.resolve? T pc κ (.poly fid subApps mConsts subTrArgs) false 64 = .error e →
      evalOwnPlaceFieldList κ Φ fieldApps p sizedFields γt vs aliasFuel ⊢@{IProp GF} iprop(⌜False⌝)
  | [], _, _, _, _, _, hi_fa, _, _, _, _, _, _, _, _, _ => absurd hi_fa (Nat.not_lt_zero _)
  | _ :: _, _, [], _, _, _, _, hi_sf, _, _, _, _, _, _, _, _ => absurd hi_sf (Nat.not_lt_zero _)
  | _ :: _, _, _ :: _, _, [], _, _, _, hi_vs, _, _, _, _, _, _, _ => absurd hi_vs (Nat.not_lt_zero _)
  | _ :: ts, p, f :: fs, γt, v :: vs, 0, _, _, _, _, _, _, _, _, hfa, herr => by
    simp only [List.getElem_cons_zero] at hfa
    rw [evalOwnPlaceFieldList.eq_2, hfa]
    iintro ⟨H0, _⟩
    iapply (evalOwnPlace_poly_error_dr κ Φ γt (placeOffset p f.1) v aliasFuel herr)
    iexact H0
  | _ :: ts, p, _ :: fs, γt, _ :: vs, j + 1, hi_fa, hi_sf, hi_vs, _, _, _, _, _, hfa, herr => by
    simp only [List.getElem_cons_succ] at hfa
    rw [evalOwnPlaceFieldList.eq_2]
    iintro ⟨_, Hrest⟩
    iapply (evalOwnPlaceFieldList_poly_error_dr κ Φ aliasFuel ts p fs γt vs j
      (Nat.lt_of_succ_lt_succ hi_fa) (Nat.lt_of_succ_lt_succ hi_sf) (Nat.lt_of_succ_lt_succ hi_vs)
      hfa herr)
    iexact Hrest

end PolyResolveHelpers

end Aeneas.HiRel
