import Proofs.MiniRust.Iris.PlaceAlgebra
import Proofs.MiniRust.Meta.EnumWf
import Proofs.MiniRust.Meta.DecodeLemmas

/-!
# Sum, Union, & PatternedPrim Place Algebra in Iris (`IProp GF`)

Milestone 3C of the MiniRust Iris program logic: algebraic decomposition and framing
lemmas for `place_pts`, `place_pts_raw`, and `place_pts_uninit` on:

1. **`PatternedPrim` (`.PatternedPrim innerTy pat`):** Lifting/unlifting `place_pts`
   and `place_pts_uninit` between `.PatternedPrim innerTy pat` and `innerTy` + pattern validity.
2. **Union Chunk Algebra (`.Union fields chunks size align`):** Full-split `⊣⊢`
   chunk decomposition (`place_pts_union_split_chunks`, `place_pts_uninit_union_split_chunks`),
   raw field projection/recombination (`place_pts_union_field_acc_raw`,
   `place_pts_union_of_raw`), and `MaybeUninit<T>` helpers.
3. **Enum Algebra (`.Enum variants discr_ty discr size align`):** Tagger/payload
   extraction (`place_pts_enum_to_raw_tagger`), `Downcast`/`GetDiscriminant` read accessors
   (`place_pts_enum_downcast_read`), `SetDiscriminant` tagger recombination
   (`place_pts_enum_setDiscriminant_recombine`), and single-variant in-place payload
   write framing (`place_pts_enum_variant_acc_write`).
-/

open _root_.Iris _root_.Iris.Std _root_.Iris.BI _root_.Iris.ProofMode
open _root_.Iris.Algebra
open Specr MiniRust

namespace MiniRust.Iris

section SharedIntervalHelpers

private theorem complementGapsSorted_ge_cursor (cursor : Nat) (totalSize : Size) (ivs : List (Offset × Size))
    (hcur : cursor ≤ totalSize.raw) (hstart : ∀ iv ∈ ivs, cursor ≤ iv.1.raw)
    (hb : ∀ iv ∈ ivs, iv.1.raw + iv.2.raw ≤ totalSize.raw)
    (hpw : ivs.Pairwise (fun a b => a.1.raw + a.2.raw ≤ b.1.raw)) :
    ∀ g ∈ complementGapsSorted cursor totalSize ivs, cursor ≤ g.1.raw := by
  induction ivs generalizing cursor with
  | nil =>
    intro g hg; unfold complementGapsSorted at hg; simp at hg; subst hg; exact Nat.le_refl _
  | cons iv rest ih =>
    intro g hg; unfold complementGapsSorted at hg; simp only [List.mem_cons] at hg
    rcases hg with rfl | hg'
    · exact Nat.le_refl _
    · have hpw_c := List.pairwise_cons.mp hpw
      have h1 := hstart iv (by simp)
      have h2 := hb iv (by simp)
      have hle := ih (iv.1.raw + iv.2.raw) h2 (fun x hx => hpw_c.1 x hx)
        (fun x hx => hb x (List.mem_cons_of_mem _ hx)) hpw_c.2 g hg'
      omega

private theorem complementGapsSorted_pairwise (cursor : Nat) (totalSize : Size) (ivs : List (Offset × Size))
    (hcur : cursor ≤ totalSize.raw) (hstart : ∀ iv ∈ ivs, cursor ≤ iv.1.raw)
    (hb : ∀ iv ∈ ivs, iv.1.raw + iv.2.raw ≤ totalSize.raw)
    (hpw : ivs.Pairwise (fun a b => a.1.raw + a.2.raw ≤ b.1.raw)) :
    (complementGapsSorted cursor totalSize ivs).Pairwise (fun a b => a.1.raw + a.2.raw ≤ b.1.raw) := by
  induction ivs generalizing cursor with
  | nil => unfold complementGapsSorted; exact List.pairwise_singleton _ _
  | cons iv rest ih =>
    have hpw_c := List.pairwise_cons.mp hpw
    have h1 := hstart iv (by simp)
    have h2 := hb iv (by simp)
    unfold complementGapsSorted
    refine List.pairwise_cons.mpr ⟨?_, ih (iv.1.raw + iv.2.raw) h2
      (fun x hx => hpw_c.1 x hx) (fun x hx => hb x (List.mem_cons_of_mem _ hx)) hpw_c.2⟩
    intro g hg
    have hge := complementGapsSorted_ge_cursor (iv.1.raw + iv.2.raw) totalSize rest h2
      (fun x hx => hpw_c.1 x hx) (fun x hx => hb x (List.mem_cons_of_mem _ hx)) hpw_c.2 g hg
    dsimp only; omega

theorem complementGaps_pairwise (totalSize : Size) (ivs : List (Offset × Size))
    (hb : ∀ iv ∈ ivs, iv.1.raw + iv.2.raw ≤ totalSize.raw)
    (hpw : ivs.Pairwise (fun a b => a.1.raw + a.2.raw ≤ b.1.raw ∨ b.1.raw + b.2.raw ≤ a.1.raw)) :
    (complementGaps totalSize ivs).Pairwise (fun a b => a.1.raw + a.2.raw ≤ b.1.raw) := by
  unfold complementGaps
  have hperm := sortIntervals_perm ivs
  exact complementGapsSorted_pairwise 0 totalSize (sortIntervals ivs) (Nat.zero_le _)
    (fun _ _ => Nat.zero_le _) (fun x hx => hb x (hperm.mem_iff.mp hx))
    (sortIntervals_pairwise ivs hpw)

theorem bigSepL_slice_to_exists_slice {T : Type} {GF : BundledGFunctors} [G : BasicMemGS T GF]
    (id : AllocId) (off : Offset) (dq : DFrac) (bs : List ByteVal) (gs : List (Offset × Size))
    (hb : ∀ g ∈ gs, g.1.raw + g.2.raw ≤ bs.length) :
    ([∗list] g ∈ gs, alloc_slice_pts (T := T) id ⟨off.bytesNat + g.1.bytesNat⟩ dq
        (subsliceBytes bs g.1.bytesNat g.2.bytesNat)) ⊢@{IProp GF}
      ([∗list] g ∈ gs, ∃ g_bs : List ByteVal, ⌜g_bs.length = g.2.bytesNat⌝ ∗
        alloc_slice_pts (T := T) id ⟨off.bytesNat + g.1.bytesNat⟩ dq g_bs) := by
  induction gs with
  | nil =>
    iintro _; iapply (BigSepL.bigSepL_nil (PROP := IProp GF)).mpr; itrivial
  | cons g rest ih =>
    have hg_b := hb g (by simp)
    have hsub_len : (subsliceBytes bs g.1.bytesNat g.2.bytesNat).length = g.2.bytesNat :=
      subsliceBytes_length bs g.1.bytesNat g.2.bytesNat (by simp [Size.bytesNat]; exact hg_b)
    iintro H
    icases (BigSepL.bigSepL_cons (PROP := IProp GF)).mp $$ H with ⟨H0, Hrest⟩
    iapply (BigSepL.bigSepL_cons (PROP := IProp GF)).mpr
    isplitl [H0]
    · iexists (subsliceBytes bs g.1.bytesNat g.2.bytesNat)
      isplitr; · ipureintro; exact hsub_len
      iexact H0
    · iapply (ih (fun x hx => hb x (List.mem_cons_of_mem _ hx))) $$ Hrest

theorem bigSepL_exists_slice_extract {T : Type} {GF : BundledGFunctors} [G : BasicMemGS T GF]
    (id : AllocId) (off : Offset) (dq : DFrac) (gs : List (Offset × Size))
    (hpw : gs.Pairwise (fun a b => a.1.raw + a.2.raw ≤ b.1.raw)) :
    ([∗list] g ∈ gs, ∃ g_bs : List ByteVal, ⌜g_bs.length = g.2.bytesNat⌝ ∗
        alloc_slice_pts (T := T) id ⟨off.bytesNat + g.1.bytesNat⟩ dq g_bs) ⊢@{IProp GF}
      ∃ g_fn : Offset × Size → List ByteVal,
        ⌜∀ g ∈ gs, (g_fn g).length = g.2.raw⌝ ∗
        ([∗list] g ∈ gs, alloc_slice_pts (T := T) id ⟨off.bytesNat + g.1.bytesNat⟩ dq (g_fn g)) := by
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
      · have heq_rest : (([∗list] x ∈ rest, alloc_slice_pts (T := T) id ⟨off.bytesNat + x.1.bytesNat⟩ dq (f_rest x)) : IProp GF) =
            ([∗list] x ∈ rest, alloc_slice_pts (T := T) id ⟨off.bytesNat + x.1.bytesNat⟩ dq (fn x)) := by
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

end SharedIntervalHelpers

section PatternedPrimAlgebra

theorem place_meta_patternedPrim_iff (T : Type) [Target T] {GF : BundledGFunctors} [G : BasicMemGS T GF]
    (p : Place (BasicProvenance Unit)) (innerTy : Ty) (pat : PrimPattern) (id : AllocId) (off : Offset) :
    place_meta T p (.PatternedPrim innerTy pat) id off ⊣⊢@{IProp GF}
      place_meta T p innerTy id off := .rfl

theorem place_pts_raw_patternedPrim_iff (T : Type) [Target T] {GF : BundledGFunctors} [G : BasicMemGS T GF]
    (env : GlobalEnv (BasicMem T)) (p : Place (BasicProvenance Unit)) (dq : DFrac)
    (bs : SpecList (AbstractByte (BasicProvenance Unit))) (innerTy : Ty) (pat : PrimPattern) :
    place_pts_raw T env p dq bs (.PatternedPrim innerTy pat) ⊣⊢@{IProp GF}
      place_pts_raw T env p dq bs innerTy := .rfl

/-- `place_pts_uninit` for `.PatternedPrim innerTy pat` is equivalent to `place_pts_uninit`
for `innerTy`, since `.PatternedPrim` shares the layout of `innerTy`. -/
theorem place_pts_uninit_patternedPrim_iff (T : Type) [Target T] {GF : BundledGFunctors} [G : BasicMemGS T GF]
    (env : GlobalEnv (BasicMem T)) (p : Place (BasicProvenance Unit)) (dq : DFrac)
    (innerTy : Ty) (pat : PrimPattern) :
    place_pts_uninit T env p dq (.PatternedPrim innerTy pat) ⊣⊢@{IProp GF}
      place_pts_uninit T env p dq innerTy := .rfl

theorem val_valid_patternedPrim_iff (T : Type) [Target T] {GF : BundledGFunctors} [G : BasicMemGS T GF]
    (env : GlobalEnv (BasicMem T)) (v : Value (BasicProvenance Unit))
    (innerTy : Ty) (pat : PrimPattern) :
    val_valid T env v (.PatternedPrim innerTy pat) ⊣⊢@{IProp GF}
      val_valid T env v innerTy ∗
        ⌜match v, pat with
          | .Int i, .PatternedInt niches => niches.any (fun (s, e) => s ≤ i && i < e) = false
          | .Ptr ptr, .PatternedPtrNonNull => ptr.thin_pointer.addr ≠ 0
          | _, _ => False⌝ := by
  conv => lhs; unfold val_valid
  exact .rfl

/-- Lifting/unlifting equivalence for `place_pts` at `.PatternedPrim innerTy pat`:
equivalent to `place_pts` at `innerTy` together with pattern validity (non-niche integer
or non-null pointer). -/
theorem place_pts_patternedPrim_iff (T : Type) [Target T] {GF : BundledGFunctors} [G : BasicMemGS T GF]
    (env : GlobalEnv (BasicMem T)) (p : Place (BasicProvenance Unit)) (dq : DFrac)
    (v : Value (BasicProvenance Unit)) (innerTy : Ty) (pat : PrimPattern) :
    place_pts T env p dq v (.PatternedPrim innerTy pat) ⊣⊢@{IProp GF}
      place_pts T env p dq v innerTy ∗
        ⌜match v, pat with
          | .Int i, .PatternedInt niches => niches.any (fun (s, e) => s ≤ i && i < e) = false
          | .Ptr ptr, .PatternedPtrNonNull => ptr.thin_pointer.addr ≠ 0
          | _, _ => False⌝ := by
  unfold place_pts
  isplit
  · iintro ⟨%bs, %hdec, Hraw, Hv⟩
    icases (val_valid_patternedPrim_iff T env v innerTy pat).mp $$ Hv with ⟨Hv', %hpat⟩
    have hdec' : OptionT.run (innerTy.decode T bs) = ITree.ret (some v) := by
      unfold Ty.decode at hdec
      rw [OptionT.run_bind] at hdec
      obtain ⟨oa, hta, hfa⟩ := panic_bind_eq_ret _ _ _ hdec
      cases oa with
      | none => simp [Pure.pure, ITree.pure] at hfa
      | some v' =>
        have hv_eq : v' = v := by
          cases v' <;> cases pat <;> dsimp only [Option.elimM, Option.elim] at hfa <;>
            try (simp only [OptionT.run, liftM, monadLift, MonadLift.monadLift, OptionT.lift, OptionT.mk,
              specPanic, bind, ITree.bind] at hfa; cases hfa)
          · rename_i i niches
            split at hfa
            · simp [OptionT.fail, OptionT.run_mk, Pure.pure, ITree.pure] at hfa
            · exact Option.some.inj (ITree.ret.inj hfa)
          · rename_i ptr
            split at hfa
            · simp [OptionT.fail, OptionT.run_mk, Pure.pure, ITree.pure] at hfa
            · exact Option.some.inj (ITree.ret.inj hfa)
        subst hv_eq
        exact hta
    isplitl [Hraw Hv']
    · iexists bs
      isplitr; · ipureintro; exact hdec'
      isplitl [Hraw]
      · iapply (place_pts_raw_patternedPrim_iff T env p dq bs innerTy pat).mp; iexact Hraw
      · iexact Hv'
    · ipureintro; exact hpat
  · iintro ⟨⟨%bs, %hdec, Hraw, Hv⟩, %hpat⟩
    have hdec' : OptionT.run ((Ty.PatternedPrim innerTy pat).decode T bs) = ITree.ret (some v) := by
      unfold Ty.decode
      rw [OptionT.run_bind, hdec]
      cases v <;> cases pat <;> dsimp only [Option.elimM, Bind.bind, ITree.bind, Option.elim] at hpat ⊢ <;>
        try exact False.elim hpat
      · simp only [hpat, Bool.false_eq_true, ↓reduceIte]; rfl
      · rename_i ptr
        have hzero : (ptr.thin_pointer.addr == 0) = false := beq_false_of_ne hpat
        simp only [hzero, Bool.false_eq_true, ↓reduceIte]; rfl
    iexists bs
    isplitr; · ipureintro; exact hdec'
    isplitl [Hraw]
    · iapply (place_pts_raw_patternedPrim_iff T env p dq bs innerTy pat).mpr; iexact Hraw
    · iapply (val_valid_patternedPrim_iff T env v innerTy pat).mpr
      isplitl [Hv]; · iexact Hv
      ipureintro; exact hpat

theorem place_pts_patternedInt_iff (T : Type) [Target T] {GF : BundledGFunctors} [G : BasicMemGS T GF]
    (env : GlobalEnv (BasicMem T)) (p : Place (BasicProvenance Unit)) (dq : DFrac)
    (i : Int) (innerTy : Ty) (niches : List (Int × Int)) :
    place_pts T env p dq (.Int i) (.PatternedPrim innerTy (.PatternedInt niches)) ⊣⊢@{IProp GF}
      place_pts T env p dq (.Int i) innerTy ∗
        ⌜niches.any (fun (s, e) => s ≤ i && i < e) = false⌝ :=
  place_pts_patternedPrim_iff T env p dq (.Int i) innerTy (.PatternedInt niches)

theorem place_pts_patternedPtrNonNull_iff (T : Type) [Target T] {GF : BundledGFunctors} [G : BasicMemGS T GF]
    (env : GlobalEnv (BasicMem T)) (p : Place (BasicProvenance Unit)) (dq : DFrac)
    (ptr : Pointer (BasicProvenance Unit)) (innerTy : Ty) :
    place_pts T env p dq (.Ptr ptr) (.PatternedPrim innerTy .PatternedPtrNonNull) ⊣⊢@{IProp GF}
      place_pts T env p dq (.Ptr ptr) innerTy ∗ ⌜ptr.thin_pointer.addr ≠ 0⌝ :=
  place_pts_patternedPrim_iff T env p dq (.Ptr ptr) innerTy .PatternedPtrNonNull

theorem place_pts_patternedPrim_unlift (T : Type) [Target T] {GF : BundledGFunctors} [G : BasicMemGS T GF]
    (env : GlobalEnv (BasicMem T)) (p : Place (BasicProvenance Unit)) (dq : DFrac)
    (v : Value (BasicProvenance Unit)) (innerTy : Ty) (pat : PrimPattern) :
    place_pts T env p dq v (.PatternedPrim innerTy pat) ⊢@{IProp GF}
      place_pts T env p dq v innerTy := by
  iintro H
  icases (place_pts_patternedPrim_iff T env p dq v innerTy pat).mp $$ H with ⟨H', _⟩
  iexact H'

theorem place_pts_patternedPrim_lift (T : Type) [Target T] {GF : BundledGFunctors} [G : BasicMemGS T GF]
    (env : GlobalEnv (BasicMem T)) (p : Place (BasicProvenance Unit)) (dq : DFrac)
    (v : Value (BasicProvenance Unit)) (innerTy : Ty) (pat : PrimPattern) :
    ⌜match v, pat with
      | .Int i, .PatternedInt niches => niches.any (fun (s, e) => s ≤ i && i < e) = false
      | .Ptr ptr, .PatternedPtrNonNull => ptr.thin_pointer.addr ≠ 0
      | _, _ => False⌝ ∗ place_pts T env p dq v innerTy ⊢@{IProp GF}
      place_pts T env p dq v (.PatternedPrim innerTy pat) := by
  iintro ⟨%hp, H⟩
  iapply (place_pts_patternedPrim_iff T env p dq v innerTy pat).mpr
  isplitl [H]; · iexact H
  ipureintro; exact hp

end PatternedPrimAlgebra

section UnionAlgebra

/-- Complement gap intervals of a union `.Union fields chunks size align` inside `[0, size)`. -/
def unionChunkGaps (size : Size) (chunks : List (Offset × Size)) : List (Offset × Size) :=
  complementGaps size chunks

private theorem decode_union_spec (T : Type) [Target T] {Prov : Type} [BEq Prov] (prog : Program)
    (fields : List (Offset × Ty)) (chunks : List (Offset × Size)) (size : Size) (align : Align)
    (chunkData : List (SpecList (AbstractByte Prov))) (bs : SpecList (AbstractByte Prov))
    (hwf : (Ty.Union fields chunks size align).Wf T prog)
    (hdec : OptionT.run ((Ty.Union fields chunks size align).decode T bs) = ITree.ret (some (.Union chunkData))) :
    chunkData.length = chunks.length ∧
    bs.length = size.bytesNat ∧
    (∀ (k : Nat) (c : Offset × Size) (d : SpecList (AbstractByte Prov)),
      chunks[k]? = some c → chunkData[k]? = some d →
      d.length = c.2.bytesNat ∧ subsliceBytes bs c.1.bytesNat c.2.bytesNat = d) := by
  obtain ⟨hbounds, _⟩ := Ty.wf_union T prog fields chunks size align hwf
  obtain ⟨hbs_len, chunkData', hval_eq, hclen, hchunks⟩ :=
    (Ty.decode_union_iff fields chunks size align bs (.Union chunkData)).mp hdec
  cases hval_eq
  refine ⟨hclen, hbs_len, fun k c d hck hdk => ?_⟩
  have hk : k < chunks.length := (List.getElem?_eq_some_iff.mp hck).1
  have hc_eq : chunks[k]'hk = c := (List.getElem?_eq_some_iff.mp hck).2
  have hd_eq : chunkData[k]'(hclen ▸ hk) = d := by
    have := List.getElem?_eq_some_iff.mp hdk
    exact this.2
  have hsub_i := hchunks k hk
  rw [hc_eq, hd_eq] at hsub_i
  have hfit : c.1.bytesNat + c.2.bytesNat ≤ bs.length := by
    rw [hbs_len]; exact hbounds c (List.mem_of_getElem? hck)
  have hsub_eq := subsliceWithLengthM_eq_subsliceBytes bs c.1.bytesNat c.2.bytesNat hfit
  change bs.subsliceWithLengthM c.1.bytes c.2.bytes = ITree.ret (subsliceBytes bs c.1.bytesNat c.2.bytesNat) at hsub_eq
  rw [hsub_i] at hsub_eq
  have hsd : subsliceBytes bs c.1.bytesNat c.2.bytesNat = d := (ITree.ret.inj hsub_eq).symm
  refine ⟨?_, hsd⟩
  rw [← hsd]
  exact subsliceBytes_length bs c.1.bytesNat c.2.bytesNat hfit

private theorem decode_union_of_subslices (T : Type) [Target T] {Prov : Type} [BEq Prov] (prog : Program)
    (fields : List (Offset × Ty)) (chunks : List (Offset × Size)) (size : Size) (align : Align)
    (chunkData : List (SpecList (AbstractByte Prov))) (bs : SpecList (AbstractByte Prov))
    (hwf : (Ty.Union fields chunks size align).Wf T prog)
    (hclen : chunkData.length = chunks.length)
    (hbs_len : bs.length = size.bytesNat)
    (hchunks : ∀ (k : Nat) (c : Offset × Size) (d : SpecList (AbstractByte Prov)),
      chunks[k]? = some c → chunkData[k]? = some d →
      subsliceBytes bs c.1.bytesNat c.2.bytesNat = d) :
    OptionT.run ((Ty.Union fields chunks size align).decode T bs) = ITree.ret (some (.Union chunkData)) := by
  obtain ⟨hbounds, _⟩ := Ty.wf_union T prog fields chunks size align hwf
  refine (Ty.decode_union_iff fields chunks size align bs (.Union chunkData)).mpr
    ⟨hbs_len, chunkData, rfl, hclen, fun i hi => ?_⟩
  have hci : chunks[i]? = some (chunks[i]'hi) := List.getElem?_eq_some_iff.mpr ⟨hi, rfl⟩
  have hdi : chunkData[i]? = some (chunkData[i]'(hclen ▸ hi)) := List.getElem?_eq_some_iff.mpr ⟨hclen ▸ hi, rfl⟩
  have hsub := hchunks i (chunks[i]'hi) (chunkData[i]'(hclen ▸ hi)) hci hdi
  have hfit : (chunks[i]'hi).1.bytesNat + (chunks[i]'hi).2.bytesNat ≤ bs.length := by
    rw [hbs_len]; exact hbounds (chunks[i]'hi) (List.getElem_mem hi)
  have hsub_eq := subsliceWithLengthM_eq_subsliceBytes bs (chunks[i]'hi).1.bytesNat (chunks[i]'hi).2.bytesNat hfit
  rw [hsub] at hsub_eq
  exact hsub_eq

private theorem union_intervals_to_bigSepL2 {T : Type} {GF : BundledGFunctors} [G : BasicMemGS T GF]
    (id : AllocId) (off : Offset) (dq : DFrac) (bs : List ByteVal)
    (chunks : List (Offset × Size)) (chunkData : List (List ByteVal))
    (hlen : chunkData.length = chunks.length)
    (hmatch : ∀ (k : Nat) (c : Offset × Size) (d : List ByteVal),
      chunks[k]? = some c → chunkData[k]? = some d → subsliceBytes bs c.1.bytesNat c.2.bytesNat = d) :
    ([∗list] c ∈ chunks, alloc_slice_pts (T := T) id ⟨off.bytesNat + c.1.bytesNat⟩ dq
        (subsliceBytes bs c.1.bytesNat c.2.bytesNat)) ⊢@{IProp GF}
      ([∗list] c; d ∈ chunks; chunkData,
        alloc_slice_pts (T := T) id ⟨off.bytesNat + c.1.bytesNat⟩ dq d) := by
  induction chunks generalizing chunkData with
  | nil =>
    cases chunkData with
    | nil =>
      iintro _
      iapply (BigSepL2.bigSepL2_nil).mpr; itrivial
    | cons _ _ => simp at hlen
  | cons c cs ih =>
    cases chunkData with
    | nil => simp at hlen
    | cons d ds =>
      have h0 := hmatch 0 c d rfl rfl
      have hih := ih ds (by simpa using hlen) (fun k c' d' h1 h2 => hmatch (k + 1) c' d' h1 h2)
      iintro H
      icases (BigSepL.bigSepL_cons (PROP := IProp GF)).mp $$ H with ⟨H0, Hrest⟩
      iapply (BigSepL2.bigSepL2_cons).mpr
      isplitl [H0]
      · rw [← h0]; iexact H0
      · iapply hih $$ Hrest

private theorem union_chunks_bs_to_intervals {T : Type} {GF : BundledGFunctors} [G : BasicMemGS T GF]
    (id : AllocId) (off : Offset) (dq : DFrac)
    (chunks : List (Offset × Size)) (chunkData : List (List ByteVal))
    (hpw : chunks.Pairwise (fun a b => a.1.raw + a.2.raw ≤ b.1.raw))
    (hlen : chunkData.length = chunks.length)
    (hdlen : ∀ q ∈ chunks.zip chunkData, q.2.length = q.1.2.bytesNat) :
    ∃ f_iv : Offset × Size → List ByteVal,
      (∀ iv ∈ chunks, (f_iv iv).length = iv.2.raw) ∧
      (∀ (k : Nat) (c : Offset × Size) (d : List ByteVal),
        chunks[k]? = some c → chunkData[k]? = some d → f_iv c = d) ∧
      (([∗list] c; d ∈ chunks; chunkData,
          alloc_slice_pts (T := T) id ⟨off.bytesNat + c.1.bytesNat⟩ dq d) ⊢@{IProp GF}
        ([∗list] iv ∈ chunks,
          alloc_slice_pts (T := T) id ⟨off.bytesNat + iv.1.bytesNat⟩ dq (f_iv iv))) := by
  let pairs := chunks.zip chunkData
  let f_iv : Offset × Size → List ByteVal := fun iv =>
    if iv.2.raw == 0 then []
    else match pairs.find? (fun p => p.1.1.raw == iv.1.raw && p.1.2.raw == iv.2.raw) with
      | some p => p.2
      | none => List.replicate iv.2.raw .Uninit
  have hf_match : ∀ (k : Nat) (c : Offset × Size) (d : List ByteVal),
      chunks[k]? = some c → chunkData[k]? = some d → f_iv c = d := by
    intro k c d hck hdk
    dsimp only [f_iv]
    by_cases hz : c.2.raw = 0
    · have hbeq : (c.2.raw == 0) = true := beq_iff_eq.mpr hz
      simp only [hbeq, ↓reduceIte]
      have hmem : (c, d) ∈ pairs := List.mem_of_getElem? (List.getElem?_zip_eq_some.mpr ⟨hck, hdk⟩)
      have hd0 := hdlen (c, d) hmem
      simp only [Size.bytesNat, hz] at hd0
      exact (List.length_eq_zero_iff.mp hd0).symm
    · have hbeq : (c.2.raw == 0) = false := beq_false_of_ne hz
      simp only [hbeq, Bool.false_eq_true, ↓reduceIte]
      have hmem : (c, d) ∈ pairs := List.mem_of_getElem? (List.getElem?_zip_eq_some.mpr ⟨hck, hdk⟩)
      have hpred : (c.1.raw == c.1.raw && c.2.raw == c.2.raw) = true := by simp
      cases hfind : pairs.find? (fun p => p.1.1.raw == c.1.raw && p.1.2.raw == c.2.raw) with
      | none => exact absurd hpred (List.find?_eq_none.mp hfind (c, d) hmem)
      | some q =>
        rcases q with ⟨g, d_g⟩
        have hq_mem := List.mem_of_find?_eq_some hfind
        have hq_pred := List.find?_some hfind
        simp only [Bool.and_eq_true, beq_iff_eq] at hq_pred
        obtain ⟨k', hk'1, hget_zip⟩ := List.mem_iff_getElem.mp hq_mem
        have hzip_k' : pairs[k']? = some (g, d_g) := List.getElem?_eq_some_iff.mpr ⟨hk'1, hget_zip⟩
        have hg_k' : chunks[k']? = some g := (List.getElem?_zip_eq_some.mp hzip_k').1
        have hd_k' : chunkData[k']? = some d_g := (List.getElem?_zip_eq_some.mp hzip_k').2
        have hk_eq : k' = k := by
          apply Classical.byContradiction
          intro hne
          have hk'_c : k' < chunks.length := (List.getElem?_eq_some_iff.mp hg_k').1
          have hk_c : k < chunks.length := (List.getElem?_eq_some_iff.mp hck).1
          have hgk_val : chunks[k']'hk'_c = g := (List.getElem?_eq_some_iff.mp hg_k').2
          have hck_val : chunks[k]'hk_c = c := (List.getElem?_eq_some_iff.mp hck).2
          rcases Nat.lt_trichotomy k' k with hlt | h_eq | hgt
          · have hrel := List.pairwise_iff_getElem.mp hpw k' k hk'_c hk_c hlt
            rw [hgk_val, hck_val] at hrel; omega
          · exact hne h_eq
          · have hrel := List.pairwise_iff_getElem.mp hpw k k' hk_c hk'_c hgt
            rw [hck_val, hgk_val] at hrel; omega
        subst hk_eq
        rcases Option.some.inj (hg_k'.symm.trans hck) with rfl
        rcases Option.some.inj (hd_k'.symm.trans hdk) with rfl
        rfl
  refine ⟨f_iv, ?_, hf_match, ?_⟩
  · intro iv hiv
    obtain ⟨k, hk, hget_c⟩ := List.mem_iff_getElem.mp hiv
    have hck : chunks[k]? = some iv := List.getElem?_eq_some_iff.mpr ⟨hk, hget_c⟩
    have hk_d : k < chunkData.length := by omega
    have hdk : chunkData[k]? = some (chunkData[k]'hk_d) := List.getElem?_eq_some_iff.mpr ⟨hk_d, rfl⟩
    rw [hf_match k iv (chunkData[k]'hk_d) hck hdk]
    have hmem : (iv, chunkData[k]'hk_d) ∈ pairs :=
      List.mem_of_getElem? (List.getElem?_zip_eq_some.mpr ⟨hck, hdk⟩)
    exact hdlen _ hmem
  · have hstep : ∀ (l1 : List (Offset × Size)) (l2 : List (List ByteVal)),
        l2.length = l1.length →
        (∀ (k : Nat) (c : Offset × Size) (d : List ByteVal),
          l1[k]? = some c → l2[k]? = some d → f_iv c = d) →
        (([∗list] c; d ∈ l1; l2,
            alloc_slice_pts (T := T) id ⟨off.bytesNat + c.1.bytesNat⟩ dq d) ⊢@{IProp GF}
          ([∗list] iv ∈ l1,
            alloc_slice_pts (T := T) id ⟨off.bytesNat + iv.1.bytesNat⟩ dq (f_iv iv))) := by
      intro l1 l2 hl hmatch_l
      induction l1 generalizing l2 with
      | nil =>
        cases l2 with
        | nil =>
          iintro _
          iapply (BigSepL.bigSepL_nil (PROP := IProp GF)).mpr; itrivial
        | cons _ _ => simp at hl
      | cons g gs ihg =>
        cases l2 with
        | nil => simp at hl
        | cons d ds =>
          have h0 := hmatch_l 0 g d rfl rfl
          have hih := ihg ds (by simpa using hl) (fun k c d' h1 h2 => hmatch_l (k + 1) c d' h1 h2)
          iintro H
          icases (BigSepL2.bigSepL2_cons).mp $$ H with ⟨H0, Hrest⟩
          iapply (BigSepL.bigSepL_cons (PROP := IProp GF)).mpr
          isplitl [H0]
          · rw [h0]; iexact H0
          · iapply hih $$ Hrest
    exact hstep chunks chunkData hlen hf_match

/-- Full-split chunk decomposition of `place_pts` for `.Union fields chunks size align`
into per-chunk byte slices plus arbitrary padding gap slices. -/
theorem place_pts_union_split_chunks (T : Type) [Target T] {GF : BundledGFunctors} [G : BasicMemGS T GF]
    (env : GlobalEnv (BasicMem T)) (p : Place (BasicProvenance Unit)) (dq : DFrac)
    (chunkData : List (List ByteVal))
    (fields : List (Offset × Ty)) (chunks : List (Offset × Size)) (size : Size) (align : Align)
    (hwf : (Ty.Union fields chunks size align).Wf T env.prog) :
    place_pts T env p dq (.Union chunkData) (.Union fields chunks size align) ⊣⊢@{IProp GF}
      ∃ id, ∃ off, place_meta T p (.Union fields chunks size align) id off ∗
        ⌜chunkData.length = chunks.length ∧
          ∀ q ∈ chunks.zip chunkData, q.2.length = q.1.2.bytesNat⌝ ∗
        ([∗list] c; bs ∈ chunks; chunkData,
          alloc_slice_pts (T := T) id ⟨off.bytesNat + c.1.bytesNat⟩ dq bs) ∗
        ([∗list] g ∈ unionChunkGaps size chunks,
          ∃ pad_bs : List ByteVal, ⌜pad_bs.length = g.2.bytesNat⌝ ∗
            alloc_slice_pts (T := T) id ⟨off.bytesNat + g.1.bytesNat⟩ dq pad_bs) := by
  let unionTy := Ty.Union fields chunks size align
  have hlay_u : unionTy.layout? T = some (.Sized size align) := rfl
  obtain ⟨hbounds, hpw⟩ := Ty.wf_union T env.prog fields chunks size align hwf
  have hpw_sym : chunks.Pairwise (fun a b => a.1.raw + a.2.raw ≤ b.1.raw ∨ b.1.raw + b.2.raw ≤ a.1.raw) :=
    hpw.imp fun h => Or.inl h
  isplit
  · iintro Hpts
    icases place_pts_decode T env p dq (.Union chunkData) unionTy $$ Hpts with ⟨%bs, %hdec, Hraw, _⟩
    icases (place_pts_raw_iff_meta T env p dq bs unionTy).mp $$ Hraw with
      ⟨%id, %off, %sz, %al, ⟨%hlay', %hlen_bs⟩, #Hm, Hsl⟩
    rw [hlay_u] at hlay'; cases hlay'
    obtain ⟨hclen, hbs_len, hsub_chunks⟩ :=
      decode_union_spec T env.prog fields chunks size align chunkData bs hwf hdec
    have hdlen : ∀ q ∈ chunks.zip chunkData, q.2.length = q.1.2.bytesNat := by
      intro ⟨c, d⟩ hmem
      obtain ⟨k, hk, hget⟩ := List.mem_iff_getElem.mp hmem
      have hzip : (chunks.zip chunkData)[k]? = some (c, d) := List.getElem?_eq_some_iff.mpr ⟨hk, hget⟩
      have hck := (List.getElem?_zip_eq_some.mp hzip).1
      have hdk := (List.getElem?_zip_eq_some.mp hzip).2
      exact (hsub_chunks k c d hck hdk).1
    icases (alloc_slice_pts_split_intervals (T := T) id off dq size chunks bs hbounds hpw_sym hlen_bs).mp $$ Hsl with
      ⟨Hivs, Hgaps⟩
    iexists id, off
    isplitr; · iexact Hm
    isplitr; · ipureintro; exact ⟨hclen, hdlen⟩
    isplitl [Hivs]
    · iapply (union_intervals_to_bigSepL2 (GF := GF) id off dq bs chunks chunkData hclen
        (fun k c d h1 h2 => (hsub_chunks k c d h1 h2).2)) $$ Hivs
    · unfold unionChunkGaps
      iapply (bigSepL_slice_to_exists_slice (GF := GF) id off dq bs (complementGaps size chunks)
        (fun g hg => by
          have hg_b := complementGaps_mem_bounded size chunks hbounds hpw_sym g hg
          rw [hlen_bs]; exact hg_b.1)) $$ Hgaps
  · iintro ⟨%id, %off, #Hm, ⟨%hclen, %hdlen⟩, Hchunks, Hgaps⟩
    obtain ⟨f_iv, hfiv_len, hfiv_eq, hconv⟩ :=
      union_chunks_bs_to_intervals (GF := GF) id off dq chunks chunkData hpw hclen hdlen
    ihave Hivs := hconv $$ Hchunks
    have hpw_gaps := complementGaps_pairwise size chunks hbounds hpw_sym
    icases (bigSepL_exists_slice_extract (GF := GF) id off dq (unionChunkGaps size chunks) hpw_gaps) $$ Hgaps with
      ⟨%g_fn, %hg_len, Hgaps_sl⟩
    have hg_len' : ∀ g ∈ complementGaps size chunks, (g_fn g).length = g.2.raw := hg_len
    icases (alloc_slice_pts_recombine_intervals (T := T) id off dq size chunks f_iv g_fn
        hbounds hpw_sym hfiv_len hg_len') $$ [Hivs Hgaps_sl] with
      ⟨%full_bs, ⟨%hfull_len, %hsub_ivs, _⟩, Hfull_sl⟩
    · isplitl [Hivs]; · iexact Hivs
      icases (show ([∗list] g ∈ unionChunkGaps size chunks,
          alloc_slice_pts (T := T) id ⟨off.bytesNat + g.1.bytesNat⟩ dq (g_fn g)) ⊢@{IProp GF}
          ([∗list] g ∈ complementGaps size chunks,
          alloc_slice_pts (T := T) id ⟨off.bytesNat + g.1.bytesNat⟩ dq (g_fn g)) from .rfl) $$ Hgaps_sl with Hgaps'
      iexact Hgaps'
    have hdec : OptionT.run (unionTy.decode T full_bs) = ITree.ret (some (.Union chunkData)) :=
      decode_union_of_subslices T env.prog fields chunks size align chunkData full_bs hwf
        hclen hfull_len (fun k c d h1 h2 => by
          rw [hsub_ivs c (List.mem_of_getElem? h1), hfiv_eq k c d h1 h2])
    unfold place_pts
    iexists full_bs
    isplitr; · ipureintro; exact hdec
    isplitl [Hfull_sl]
    · iapply (place_pts_raw_iff_meta T env p dq full_bs unionTy).mpr
      iexists id, off, size, align
      isplitr; · ipureintro; exact ⟨hlay_u, hfull_len⟩
      isplitr; · iexact Hm
      iexact Hfull_sl
    · unfold val_valid
      ipureintro
      refine ⟨hclen, fun ⟨d, c⟩ hmem => ?_⟩
      obtain ⟨k, hk, hget⟩ := List.mem_iff_getElem.mp hmem
      have hzip : (chunkData.zip chunks)[k]? = some (d, c) := List.getElem?_eq_some_iff.mpr ⟨hk, hget⟩
      have hdk := (List.getElem?_zip_eq_some.mp hzip).1
      have hck := (List.getElem?_zip_eq_some.mp hzip).2
      have hmem2 : (c, d) ∈ chunks.zip chunkData :=
        List.mem_of_getElem? (List.getElem?_zip_eq_some.mpr ⟨hck, hdk⟩)
      have hl := hdlen (c, d) hmem2
      simp only [SpecList.len, Size.bytes, Size.bytesNat] at hl ⊢
      congr 1

/-- Full-split chunk decomposition of `place_pts_uninit` for `.Union fields chunks size align`
into per-chunk and per-gap raw byte slices. -/
theorem place_pts_uninit_union_split_chunks (T : Type) [Target T] {GF : BundledGFunctors} [G : BasicMemGS T GF]
    (env : GlobalEnv (BasicMem T)) (p : Place (BasicProvenance Unit)) (dq : DFrac)
    (fields : List (Offset × Ty)) (chunks : List (Offset × Size)) (size : Size) (align : Align)
    (hwf : (Ty.Union fields chunks size align).Wf T env.prog) :
    place_pts_uninit T env p dq (.Union fields chunks size align) ⊣⊢@{IProp GF}
      ∃ id, ∃ off, place_meta T p (.Union fields chunks size align) id off ∗
        ([∗list] c ∈ chunks, ∃ c_bs : List ByteVal, ⌜c_bs.length = c.2.bytesNat⌝ ∗
          alloc_slice_pts (T := T) id ⟨off.bytesNat + c.1.bytesNat⟩ dq c_bs) ∗
        ([∗list] g ∈ unionChunkGaps size chunks, ∃ g_bs : List ByteVal, ⌜g_bs.length = g.2.bytesNat⌝ ∗
          alloc_slice_pts (T := T) id ⟨off.bytesNat + g.1.bytesNat⟩ dq g_bs) := by
  let unionTy := Ty.Union fields chunks size align
  have hlay_u : unionTy.layout? T = some (.Sized size align) := rfl
  obtain ⟨hbounds, hpw⟩ := Ty.wf_union T env.prog fields chunks size align hwf
  have hpw_sym : chunks.Pairwise (fun a b => a.1.raw + a.2.raw ≤ b.1.raw ∨ b.1.raw + b.2.raw ≤ a.1.raw) :=
    hpw.imp fun h => Or.inl h
  isplit
  · iintro Hun
    icases (show place_pts_uninit T env p dq unionTy ⊢@{IProp GF}
        ∃ bs, place_pts_raw T env p dq bs unionTy from by
      unfold place_pts_uninit; exact .rfl) $$ Hun with ⟨%bs, Hraw⟩
    icases (place_pts_raw_iff_meta T env p dq bs unionTy).mp $$ Hraw with
      ⟨%id, %off, %sz, %al, ⟨%hlay', %hlen_bs⟩, #Hm, Hsl⟩
    rw [hlay_u] at hlay'; cases hlay'
    icases (alloc_slice_pts_split_intervals (T := T) id off dq size chunks bs hbounds hpw_sym hlen_bs).mp $$ Hsl with
      ⟨Hivs, Hgaps⟩
    iexists id, off
    isplitr; · iexact Hm
    isplitl [Hivs]
    · iapply (bigSepL_slice_to_exists_slice (GF := GF) id off dq bs chunks
        (fun c hc => by rw [hlen_bs]; exact hbounds c hc)) $$ Hivs
    · unfold unionChunkGaps
      iapply (bigSepL_slice_to_exists_slice (GF := GF) id off dq bs (complementGaps size chunks)
        (fun g hg => by
          have hg_b := complementGaps_mem_bounded size chunks hbounds hpw_sym g hg
          rw [hlen_bs]; exact hg_b.1)) $$ Hgaps
  · iintro ⟨%id, %off, #Hm, Hchunks, Hgaps⟩
    icases (bigSepL_exists_slice_extract (GF := GF) id off dq chunks hpw) $$ Hchunks with
      ⟨%c_fn, %hc_len, Hchunks_sl⟩
    have hpw_gaps := complementGaps_pairwise size chunks hbounds hpw_sym
    icases (bigSepL_exists_slice_extract (GF := GF) id off dq (unionChunkGaps size chunks) hpw_gaps) $$ Hgaps with
      ⟨%g_fn, %hg_len, Hgaps_sl⟩
    have hg_len' : ∀ g ∈ complementGaps size chunks, (g_fn g).length = g.2.raw := hg_len
    icases (alloc_slice_pts_recombine_intervals (T := T) id off dq size chunks c_fn g_fn
        hbounds hpw_sym hc_len hg_len') $$ [Hchunks_sl Hgaps_sl] with
      ⟨%full_bs, ⟨%hfull_len, _, _⟩, Hfull_sl⟩
    · isplitl [Hchunks_sl]; · iexact Hchunks_sl
      icases (show ([∗list] g ∈ unionChunkGaps size chunks,
          alloc_slice_pts (T := T) id ⟨off.bytesNat + g.1.bytesNat⟩ dq (g_fn g)) ⊢@{IProp GF}
          ([∗list] g ∈ complementGaps size chunks,
          alloc_slice_pts (T := T) id ⟨off.bytesNat + g.1.bytesNat⟩ dq (g_fn g)) from .rfl) $$ Hgaps_sl with Hgaps'
      iexact Hgaps'
    iapply (place_pts_raw_to_uninit T env p dq full_bs unionTy)
    iapply (place_pts_raw_iff_meta T env p dq full_bs unionTy).mpr
    iexists id, off, size, align
    isplitr; · ipureintro; exact ⟨hlay_u, hfull_len⟩
    isplitr; · iexact Hm
    iexact Hfull_sl

private theorem place_pts_union_of_raw_any (T : Type) [Target T] {GF : BundledGFunctors} [G : BasicMemGS T GF]
    (env : GlobalEnv (BasicMem T)) (p : Place (BasicProvenance Unit)) (dq : DFrac)
    (bs : List ByteVal)
    (fields : List (Offset × Ty)) (chunks : List (Offset × Size)) (size : Size) (align : Align)
    (hwf : (Ty.Union fields chunks size align).Wf T env.prog) :
    place_pts_raw T env p dq bs (.Union fields chunks size align) ⊢@{IProp GF}
      place_pts T env p dq (.Union (chunks.map fun c => subsliceBytes bs c.1.bytesNat c.2.bytesNat))
        (.Union fields chunks size align) := by
  let unionTy := Ty.Union fields chunks size align
  let chunkData := chunks.map fun c => subsliceBytes bs c.1.bytesNat c.2.bytesNat
  have hlay_u : unionTy.layout? T = some (.Sized size align) := rfl
  obtain ⟨hbounds, _⟩ := Ty.wf_union T env.prog fields chunks size align hwf
  iintro Hraw
  icases (place_pts_raw_iff_meta T env p dq bs unionTy).mp $$ Hraw with
    ⟨%id, %off, %sz, %al, ⟨%hlay', %hlen_bs⟩, #Hm, Hsl⟩
  rw [hlay_u] at hlay'; cases hlay'
  have hclen : chunkData.length = chunks.length := by simp [chunkData]
  have hdlen : ∀ q ∈ chunks.zip chunkData, q.2.length = q.1.2.bytesNat := by
    intro ⟨c, d⟩ hmem
    obtain ⟨k, hk, hget⟩ := List.mem_iff_getElem.mp hmem
    have hzip : (chunks.zip chunkData)[k]? = some (c, d) := List.getElem?_eq_some_iff.mpr ⟨hk, hget⟩
    have hck := (List.getElem?_zip_eq_some.mp hzip).1
    have hdk := (List.getElem?_zip_eq_some.mp hzip).2
    simp only [chunkData, List.getElem?_map, hck, Option.map_some, Option.some.injEq] at hdk
    subst hdk
    exact subsliceBytes_length bs c.1.bytesNat c.2.bytesNat (by
      rw [hlen_bs]; exact hbounds c (List.mem_of_getElem? hck))
  have hdec : OptionT.run (unionTy.decode T bs) = ITree.ret (some (.Union chunkData)) :=
    decode_union_of_subslices T env.prog fields chunks size align chunkData bs hwf
      hclen hlen_bs
      (fun k c d hck hdk => by
        simp only [chunkData, List.getElem?_map, hck, Option.map_some, Option.some.injEq] at hdk
        exact hdk)
  unfold place_pts
  iexists bs
  isplitr; · ipureintro; exact hdec
  isplitl [Hsl]
  · iapply (place_pts_raw_iff_meta T env p dq bs unionTy).mpr
    iexists id, off, size, align
    isplitr; · ipureintro; exact ⟨hlay_u, hlen_bs⟩
    isplitr; · iexact Hm
    iexact Hsl
  · unfold val_valid
    ipureintro
    refine ⟨hclen, fun ⟨d, c⟩ hmem => ?_⟩
    obtain ⟨k, hk, hget⟩ := List.mem_iff_getElem.mp hmem
    have hzip : (chunkData.zip chunks)[k]? = some (d, c) := List.getElem?_eq_some_iff.mpr ⟨hk, hget⟩
    have hdk := (List.getElem?_zip_eq_some.mp hzip).1
    have hck := (List.getElem?_zip_eq_some.mp hzip).2
    have hmem2 : (c, d) ∈ chunks.zip chunkData :=
      List.mem_of_getElem? (List.getElem?_zip_eq_some.mpr ⟨hck, hdk⟩)
    have hl := hdlen (c, d) hmem2
    simp only [SpecList.len, Size.bytes, Size.bytesNat] at hl ⊢
    congr 1

/-- Recombine raw union bytes into `place_pts`. -/
theorem place_pts_union_of_raw (T : Type) [Target T] {GF : BundledGFunctors} [G : BasicMemGS T GF]
    (env : GlobalEnv (BasicMem T)) (p : Place (BasicProvenance Unit)) (dq : DFrac)
    (bs : List ByteVal)
    (fields : List (Offset × Ty)) (chunks : List (Offset × Size)) (size : Size) (align : Align)
    (hwf : (Ty.Union fields chunks size align).Wf T env.prog) :
    place_pts_raw T env p dq bs (.Union fields chunks size align) ⊢@{IProp GF}
      place_pts T env p dq (.Union (chunks.map fun c => subsliceBytes bs c.1.bytesNat c.2.bytesNat))
        (.Union fields chunks size align) :=
  place_pts_union_of_raw_any T env p dq bs fields chunks size align hwf

theorem wf_union_field (T : Type) [Target T] (prog : Program)
    (fields : List (Offset × Ty)) (chunks : List (Offset × Size)) (size : Size) (align : Align)
    (hwf : (Ty.Union fields chunks size align).Wf T prog)
    (i : Nat) (foff : Offset) (fty : Ty) (hfield : fields[i]? = some (foff, fty)) :
    fty.Wf T prog ∧ ∃ fsz fal, fty.layout? T = some (.Sized fsz fal) ∧ foff.raw + fsz.raw ≤ size.raw := by
  have hwf' : Ty.checkWf T prog (.Union fields chunks size align) = Except.ok () := by
    unfold Ty.Wf at hwf
    cases hc : Ty.checkWf T prog (.Union fields chunks size align) with
    | error _ => rw [hc] at hwf; simp [Except.isOk, Except.toBool] at hwf
    | ok _ => rfl
  unfold Ty.checkWf at hwf'
  obtain ⟨_, huf, _⟩ := wf_bind_ok _ _ _ hwf'
  have hfmem : (foff, fty) ∈ fields := List.mem_of_getElem? hfield
  have aux : ∀ l : List (Offset × Ty), Ty.checkUnionFieldsWf T prog l size = .ok () →
      ∀ f ∈ l, f.2.Wf T prog ∧ ∃ fsz fal, f.2.layout? T = some (.Sized fsz fal) ∧ f.1.raw + fsz.raw ≤ size.raw := by
    intro l hl f hf
    induction l with
    | nil => cases hf
    | cons x xs ih =>
      rcases x with ⟨xo, xt⟩
      unfold Ty.checkUnionFieldsWf at hl
      obtain ⟨_, hxw, hl1⟩ := wf_bind_ok _ _ _ hl
      cases hlay : xt.layout? T with
      | none => rw [hlay] at hl1; cases hl1
      | some lay =>
        rw [hlay] at hl1
        cases lay with
        | Sized xsz xal =>
          obtain ⟨_, hfit, hrest⟩ := wf_bind_ok _ _ _ hl1
          rcases List.mem_cons.mp hf with rfl | hf'
          · have hle : xo.raw + xsz.raw ≤ size.raw := of_decide_eq_true (ensureWfPure_ok _ _ hfit)
            exact ⟨by simp [Ty.Wf, hxw, Except.isOk, Except.toBool], xsz, xal, hlay, hle⟩
          · exact ih hrest hf'
        | _ => cases hl1
  exact aux fields huf (foff, fty) hfmem

/-- Project field `i` (`(foff, fty)`) from `place_pts_raw` of a union, returning both the
projected `place_pts_raw` at `placeOffset p foff` and a generic update wand back into the union's `place_pts_raw`. -/
theorem place_pts_raw_union_field_acc (T : Type) [Target T] {GF : BundledGFunctors} [G : BasicMemGS T GF]
    (env : GlobalEnv (BasicMem T)) (p : Place (BasicProvenance Unit)) (dq : DFrac)
    (bs : List ByteVal)
    (fields : List (Offset × Ty)) (chunks : List (Offset × Size)) (size : Size) (align : Align)
    (i : Nat) (foff : Offset) (fty : Ty) (fsz : Size) (fal : Align)
    (hwf : (Ty.Union fields chunks size align).Wf T env.prog)
    (hfield : fields[i]? = some (foff, fty))
    (hflay : fty.layout? T = some (.Sized fsz fal))
    (haligned : fal.isAligned (p.ptr.thin_pointer.addr + foff.bytes) = true) :
    place_pts_raw T env p dq bs (.Union fields chunks size align) ⊢@{IProp GF}
      place_pts_raw T env (placeOffset p foff) dq (subsliceBytes bs foff.bytesNat fsz.bytesNat) fty ∗
      (∀ new_sub : List ByteVal, ⌜new_sub.length = fsz.bytesNat⌝ -∗
        place_pts_raw T env (placeOffset p foff) dq new_sub fty -∗
        place_pts_raw T env p dq (bs.take foff.bytesNat ++ new_sub ++ bs.drop (foff.bytesNat + fsz.bytesNat))
          (.Union fields chunks size align)) := by
  let unionTy := Ty.Union fields chunks size align
  have hlay_u : unionTy.layout? T = some (.Sized size align) := rfl
  obtain ⟨_, fsz', fal', hfl', hfit⟩ := wf_union_field T env.prog fields chunks size align hwf i foff fty hfield
  rw [hflay] at hfl'; cases hfl'
  iintro Hraw
  icases (place_pts_raw_iff_meta T env p dq bs unionTy).mp $$ Hraw with
    ⟨%alloc_id, %off, %sz, %al, ⟨%hlay', %hlen_bs⟩, #Hm, Hsl⟩
  rw [hlay_u] at hlay'; cases hlay'
  have hle : foff.bytesNat + fsz.bytesNat ≤ bs.length := by
    rw [hlen_bs]; simp [Size.bytesNat]; exact hfit
  icases (alloc_slice_pts_update_subslice (T := T) alloc_id off dq bs foff.bytesNat fsz.bytesNat hle) $$ Hsl with
    ⟨Hsub, Hclose⟩
  have hsub_len : (subsliceBytes bs foff.bytesNat fsz.bytesNat).length = fsz.bytesNat :=
    subsliceBytes_length bs foff.bytesNat fsz.bytesNat hle
  have hm_shift := place_meta_shift (GF := GF) T p unionTy fty alloc_id off foff fsz fal hflay
    (by simpa [placeOffset_addr] using haligned)
  ihave #Hm_f := hm_shift $$ Hm
  isplitl [Hsub]
  · iapply (place_pts_raw_iff_meta T env (placeOffset p foff) dq _ fty).mpr
    iexists alloc_id, ⟨off.bytesNat + foff.bytesNat⟩, fsz, fal
    isplitr; · ipureintro; exact ⟨hflay, hsub_len⟩
    isplitr; · iexact Hm_f
    iexact Hsub
  · iintro %new_sub %hnew_len Hnew
    icases (place_pts_raw_iff_meta T env (placeOffset p foff) dq new_sub fty).mp $$ Hnew with
      ⟨%id', %off', %fsz', %fal', ⟨%hfl'', %hlen''⟩, #Hm', Hsl'⟩
    rw [hflay] at hfl''; cases hfl''
    ihave %heq := place_meta_agree T (placeOffset p foff) fty id' alloc_id off' ⟨off.bytesNat + foff.bytesNat⟩ $$ Hm' Hm_f
    obtain ⟨rfl, rfl⟩ := heq
    ihave Hfull := Hclose $$ %new_sub %hnew_len Hsl'
    have hfull_len : (bs.take foff.bytesNat ++ new_sub ++ bs.drop (foff.bytesNat + fsz.bytesNat)).length = size.bytesNat := by
      simp only [List.length_append, List.length_take, List.length_drop, hnew_len, hlen_bs]
      have hfit' : foff.bytesNat + fsz.bytesNat ≤ size.bytesNat := by simp [Size.bytesNat]; exact hfit
      omega
    iapply (place_pts_raw_iff_meta T env p dq _ unionTy).mpr
    iexists id', off, size, align
    isplitr; · ipureintro; exact ⟨hlay_u, hfull_len⟩
    isplitr; · iexact Hm
    iexact Hfull

/-- Project field `i` (`(foff, fty)`) from `place_pts_uninit` of a union as `place_pts_uninit`
at `placeOffset p foff` with a framing wand back to `place_pts_uninit` of the union. -/
theorem place_pts_uninit_union_field_acc (T : Type) [Target T] {GF : BundledGFunctors} [G : BasicMemGS T GF]
    (env : GlobalEnv (BasicMem T)) (p : Place (BasicProvenance Unit)) (dq : DFrac)
    (fields : List (Offset × Ty)) (chunks : List (Offset × Size)) (size : Size) (align : Align)
    (i : Nat) (foff : Offset) (fty : Ty) (fsz : Size) (fal : Align)
    (hwf : (Ty.Union fields chunks size align).Wf T env.prog)
    (hfield : fields[i]? = some (foff, fty))
    (hflay : fty.layout? T = some (.Sized fsz fal))
    (haligned : fal.isAligned (p.ptr.thin_pointer.addr + foff.bytes) = true) :
    place_pts_uninit T env p dq (.Union fields chunks size align) ⊢@{IProp GF}
      place_pts_uninit T env (placeOffset p foff) dq fty ∗
      (place_pts_uninit T env (placeOffset p foff) dq fty -∗
        place_pts_uninit T env p dq (.Union fields chunks size align)) := by
  iintro Hun
  icases (show place_pts_uninit T env p dq (.Union fields chunks size align) ⊢@{IProp GF}
      ∃ bs, place_pts_raw T env p dq bs (.Union fields chunks size align) from by
    unfold place_pts_uninit; exact .rfl) $$ Hun with ⟨%bs, Hraw⟩
  icases (place_pts_raw_union_field_acc T env p dq bs fields chunks size align i foff fty fsz fal
      hwf hfield hflay haligned) $$ Hraw with ⟨Hf_raw, Hclose⟩
  isplitl [Hf_raw]
  · iapply place_pts_raw_to_uninit; iexact Hf_raw
  · iintro Hf_un
    icases (show place_pts_uninit T env (placeOffset p foff) dq fty ⊢@{IProp GF}
        ∃ new_sub, place_pts_raw T env (placeOffset p foff) dq new_sub fty from by
      unfold place_pts_uninit; exact .rfl) $$ Hf_un with ⟨%new_sub, Hf_raw'⟩
    icases (place_pts_raw_iff_meta T env (placeOffset p foff) dq new_sub fty).mp $$ Hf_raw' with
      ⟨%id', %off', %fsz', %fal', ⟨%hfl', %hlen'⟩, #Hm', Hsl'⟩
    rw [hflay] at hfl'; cases hfl'
    have hmk : (place_meta T (placeOffset p foff) fty id' off' ∗
        alloc_slice_pts (T := T) id' off' dq new_sub ⊢@{IProp GF}
        place_pts_raw T env (placeOffset p foff) dq new_sub fty) := by
      iintro ⟨#Hm_in, Hsl_in⟩
      iapply (place_pts_raw_iff_meta T env (placeOffset p foff) dq new_sub fty).mpr
      iexists id', off', fsz, fal
      isplitr; · ipureintro; exact ⟨hflay, hlen'⟩
      isplitr; · iexact Hm_in
      iexact Hsl_in
    ihave Hf_raw'' := hmk $$ [Hsl']
    · isplitr; · iexact Hm'
      iexact Hsl'
    ihave Hraw_new := Hclose $$ %new_sub %hlen' Hf_raw''
    iapply place_pts_raw_to_uninit; iexact Hraw_new

/-- Raw field accessor for `place_pts` of a union: exposes `place_pts_raw` of field `i` (`(foff, fty)`)
along with a universal update wand to `place_pts_raw` of the union (instantiating `new_sub` with
the original subslice and applying `place_pts_union_of_raw` recovers `place_pts` of `.Union chunkData`). -/
theorem place_pts_union_field_acc_raw (T : Type) [Target T] {GF : BundledGFunctors} [G : BasicMemGS T GF]
    (env : GlobalEnv (BasicMem T)) (p : Place (BasicProvenance Unit)) (dq : DFrac)
    (chunkData : List (List ByteVal))
    (fields : List (Offset × Ty)) (chunks : List (Offset × Size)) (size : Size) (align : Align)
    (i : Nat) (foff : Offset) (fty : Ty) (fsz : Size) (fal : Align)
    (hwf : (Ty.Union fields chunks size align).Wf T env.prog)
    (hfield : fields[i]? = some (foff, fty))
    (hflay : fty.layout? T = some (.Sized fsz fal))
    (haligned : fal.isAligned (p.ptr.thin_pointer.addr + foff.bytes) = true) :
    place_pts T env p dq (.Union chunkData) (.Union fields chunks size align) ⊢@{IProp GF}
      ∃ bs : List ByteVal,
        ⌜OptionT.run ((Ty.Union fields chunks size align).decode T bs) = ITree.ret (some (.Union chunkData)) ∧
          bs.length = size.bytesNat⌝ ∗
        place_pts_raw T env (placeOffset p foff) dq (subsliceBytes bs foff.bytesNat fsz.bytesNat) fty ∗
        (∀ new_sub : List ByteVal, ⌜new_sub.length = fsz.bytesNat⌝ -∗
          place_pts_raw T env (placeOffset p foff) dq new_sub fty -∗
          place_pts_raw T env p dq (bs.take foff.bytesNat ++ new_sub ++ bs.drop (foff.bytesNat + fsz.bytesNat))
            (.Union fields chunks size align)) := by
  let unionTy := Ty.Union fields chunks size align
  iintro Hpts
  icases place_pts_decode T env p dq (.Union chunkData) unionTy $$ Hpts with ⟨%bs, %hdec, Hraw, _⟩
  obtain ⟨_, hbs_len, _⟩ :=
    decode_union_spec T env.prog fields chunks size align chunkData bs hwf hdec
  icases (place_pts_raw_union_field_acc T env p dq bs fields chunks size align i foff fty fsz fal
      hwf hfield hflay haligned) $$ Hraw with ⟨Hf_raw, Hupd⟩
  iexists bs
  isplitr; · ipureintro; exact ⟨hdec, hbs_len⟩
  isplitl [Hf_raw]; · iexact Hf_raw
  iexact Hupd

/-- Read-accessor projecting field `i` (`(foff, fty)`) from `place_pts` of a union as `place_pts_raw`
at `placeOffset p foff`, framing away the rest of the union so it restores `place_pts` of `.Union chunkData`. -/
theorem place_pts_union_field_acc_read (T : Type) [Target T] {GF : BundledGFunctors} [G : BasicMemGS T GF]
    (env : GlobalEnv (BasicMem T)) (p : Place (BasicProvenance Unit)) (dq : DFrac)
    (chunkData : List (List ByteVal))
    (fields : List (Offset × Ty)) (chunks : List (Offset × Size)) (size : Size) (align : Align)
    (i : Nat) (foff : Offset) (fty : Ty) (fsz : Size) (fal : Align)
    (hwf : (Ty.Union fields chunks size align).Wf T env.prog)
    (hfield : fields[i]? = some (foff, fty))
    (hflay : fty.layout? T = some (.Sized fsz fal))
    (haligned : fal.isAligned (p.ptr.thin_pointer.addr + foff.bytes) = true) :
    place_pts T env p dq (.Union chunkData) (.Union fields chunks size align) ⊢@{IProp GF}
      ∃ bs : List ByteVal,
        ⌜OptionT.run ((Ty.Union fields chunks size align).decode T bs) = ITree.ret (some (.Union chunkData)) ∧
          bs.length = size.bytesNat⌝ ∗
        place_pts_raw T env (placeOffset p foff) dq (subsliceBytes bs foff.bytesNat fsz.bytesNat) fty ∗
        (place_pts_raw T env (placeOffset p foff) dq (subsliceBytes bs foff.bytesNat fsz.bytesNat) fty -∗
          place_pts T env p dq (.Union chunkData) (.Union fields chunks size align)) := by
  let unionTy := Ty.Union fields chunks size align
  obtain ⟨_, fsz', fal', hfl', hfit⟩ := wf_union_field T env.prog fields chunks size align hwf i foff fty hfield
  rw [hflay] at hfl'; cases hfl'
  iintro Hpts
  icases place_pts_decode T env p dq (.Union chunkData) unionTy $$ Hpts with ⟨%bs, %hdec, Hraw, Hval⟩
  obtain ⟨_, hbs_len, _⟩ :=
    decode_union_spec T env.prog fields chunks size align chunkData bs hwf hdec
  icases (place_pts_raw_union_field_acc T env p dq bs fields chunks size align i foff fty fsz fal
      hwf hfield hflay haligned) $$ Hraw with ⟨Hf_raw, Hupd⟩
  have hle : foff.bytesNat + fsz.bytesNat ≤ bs.length := by
    rw [hbs_len]; simp [Size.bytesNat]; exact hfit
  have hsub_len : (subsliceBytes bs foff.bytesNat fsz.bytesNat).length = fsz.bytesNat :=
    subsliceBytes_length bs foff.bytesNat fsz.bytesNat hle
  have hrestore_bs : bs.take foff.bytesNat ++ subsliceBytes bs foff.bytesNat fsz.bytesNat ++
      bs.drop (foff.bytesNat + fsz.bytesNat) = bs := by
    simp only [subsliceBytes, List.append_assoc]
    have hdrop : bs.drop (foff.bytesNat + fsz.bytesNat) = (bs.drop foff.bytesNat).drop fsz.bytesNat := by
      rw [List.drop_drop, Nat.add_comm]
    rw [hdrop, List.take_append_drop, List.take_append_drop]
  iexists bs
  isplitr; · ipureintro; exact ⟨hdec, hbs_len⟩
  isplitl [Hf_raw]; · iexact Hf_raw
  iintro Hf_raw'
  ihave Hraw' := Hupd $$ %(subsliceBytes bs foff.bytesNat fsz.bytesNat) %hsub_len Hf_raw'
  rw [hrestore_bs]
  iapply (place_pts_of_decode T env p dq (.Union chunkData) bs unionTy hdec) $$ Hraw' Hval

/-- Write-accessor for a union field `i` (`(foff, fty)`): updates field `i` to any value `v'` and
recombines back into `place_pts` of `.Union`. -/
theorem place_pts_union_field_acc_write (T : Type) [Target T] {GF : BundledGFunctors} [G : BasicMemGS T GF]
    (env : GlobalEnv (BasicMem T)) (p : Place (BasicProvenance Unit))
    (chunkData : List (List ByteVal))
    (fields : List (Offset × Ty)) (chunks : List (Offset × Size)) (size : Size) (align : Align)
    (i : Nat) (foff : Offset) (fty : Ty) (fsz : Size) (fal : Align)
    (hwf : (Ty.Union fields chunks size align).Wf T env.prog)
    (hfield : fields[i]? = some (foff, fty))
    (hflay : fty.layout? T = some (.Sized fsz fal))
    (haligned : fal.isAligned (p.ptr.thin_pointer.addr + foff.bytes) = true) :
    place_pts T env p (.own 1) (.Union chunkData) (.Union fields chunks size align) ⊢@{IProp GF}
      place_pts_uninit T env (placeOffset p foff) (.own 1) fty ∗
      (∀ v' : Value (BasicProvenance Unit),
        place_pts T env (placeOffset p foff) (.own 1) v' fty -∗
        ∃ chunkData' : List (List ByteVal),
          place_pts T env p (.own 1) (.Union chunkData') (.Union fields chunks size align)) := by
  obtain ⟨_, fsz', fal', hfl', _⟩ := wf_union_field T env.prog fields chunks size align hwf i foff fty hfield
  rw [hflay] at hfl'; cases hfl'
  iintro Hpts
  icases (place_pts_union_field_acc_raw T env p (.own 1) chunkData fields chunks size align i foff fty fsz fal
      hwf hfield hflay haligned) $$ Hpts with ⟨%bs, _, Hf_raw, Hupd⟩
  isplitl [Hf_raw]
  · iapply place_pts_raw_to_uninit; iexact Hf_raw
  · iintro %v' Hf'
    icases place_pts_decode T env (placeOffset p foff) (.own 1) v' fty $$ Hf' with
      ⟨%new_sub, _, Hf_raw', _⟩
    icases (place_pts_raw_iff_meta T env (placeOffset p foff) (.own 1) new_sub fty).mp $$ Hf_raw' with
      ⟨%id', %off', %fsz', %fal', ⟨%hfl'', %hnew_len⟩, #Hm', Hsl'⟩
    rw [hflay] at hfl''; cases hfl''
    have hmk : (place_meta T (placeOffset p foff) fty id' off' ∗
        alloc_slice_pts (T := T) id' off' (.own 1) new_sub ⊢@{IProp GF}
        place_pts_raw T env (placeOffset p foff) (.own 1) new_sub fty) := by
      iintro ⟨#Hm_in, Hsl_in⟩
      iapply (place_pts_raw_iff_meta T env (placeOffset p foff) (.own 1) new_sub fty).mpr
      iexists id', off', fsz, fal
      isplitr; · ipureintro; exact ⟨hflay, hnew_len⟩
      isplitr; · iexact Hm_in
      iexact Hsl_in
    ihave Hf_raw'' := hmk $$ [Hsl']
    · isplitr; · iexact Hm'
      iexact Hsl'
    ihave Hraw_full := Hupd $$ %new_sub %hnew_len Hf_raw''
    let full_bs := bs.take foff.bytesNat ++ new_sub ++ bs.drop (foff.bytesNat + fsz.bytesNat)
    iexists (chunks.map fun c => subsliceBytes full_bs c.1.bytesNat c.2.bytesNat)
    iapply (place_pts_union_of_raw_any T env p (.own 1) full_bs fields chunks size align hwf)
    iexact Hraw_full

/-! ### `MaybeUninit<T>` Specialization (`chunks = [(Size.ZERO, size)]`) -/

theorem unionChunkGaps_single_full (size : Size) :
    ∀ g ∈ unionChunkGaps size [(Size.ZERO, size)], g.2.raw = 0 := by
  intro g hg
  have hs : sortIntervals [(Size.ZERO, size)] = [(Size.ZERO, size)] := rfl
  unfold unionChunkGaps complementGaps at hg
  rw [hs] at hg
  simp only [complementGapsSorted, List.mem_cons, List.mem_nil_iff, or_false] at hg
  rcases hg with rfl | rfl <;> simp [Size.ZERO]

/-- For a full-coverage single-chunk union (such as `MaybeUninit<T>`), `place_pts` of `.Union [bs]`
is equivalent to `place_pts_raw` of `bs`. -/
theorem place_pts_union_single_chunk_iff_raw (T : Type) [Target T] {GF : BundledGFunctors} [G : BasicMemGS T GF]
    (env : GlobalEnv (BasicMem T)) (p : Place (BasicProvenance Unit)) (dq : DFrac)
    (bs : List ByteVal)
    (fields : List (Offset × Ty)) (size : Size) (align : Align)
    (hwf : (Ty.Union fields [(Size.ZERO, size)] size align).Wf T env.prog) :
    place_pts T env p dq (.Union [bs]) (.Union fields [(Size.ZERO, size)] size align) ⊣⊢@{IProp GF}
      place_pts_raw T env p dq bs (.Union fields [(Size.ZERO, size)] size align) := by
  let muTy := Ty.Union fields [(Size.ZERO, size)] size align
  have hlay_u : muTy.layout? T = some (.Sized size align) := rfl
  isplit
  · iintro Hpts
    icases place_pts_decode T env p dq (.Union [bs]) muTy $$ Hpts with ⟨%bs', %hdec, Hraw, _⟩
    obtain ⟨_, hbs'_len, hchunks⟩ :=
      decode_union_spec T env.prog fields [(Size.ZERO, size)] size align [bs] bs' hwf hdec
    have hsub := hchunks 0 (Size.ZERO, size) bs rfl rfl
    have hbs_eq : bs' = bs := by
      rw [← hsub.2]
      simpa [Size.ZERO, Size.bytesNat, hbs'_len] using (subsliceBytes_zero_full bs').symm
    subst hbs_eq; iexact Hraw
  · iintro Hraw
    icases (place_pts_raw_iff_meta T env p dq bs muTy).mp $$ Hraw with
      ⟨%alloc_id, %off, %sz, %al, ⟨%hlay', %hlen_bs⟩, #Hm, Hsl⟩
    rw [hlay_u] at hlay'; cases hlay'
    have hmk : (place_meta T p muTy alloc_id off ∗ alloc_slice_pts (T := T) alloc_id off dq bs ⊢@{IProp GF}
        place_pts_raw T env p dq bs muTy) := by
      iintro ⟨#Hm_in, Hsl_in⟩
      iapply (place_pts_raw_iff_meta T env p dq bs muTy).mpr
      iexists alloc_id, off, size, align
      isplitr; · ipureintro; exact ⟨hlay_u, hlen_bs⟩
      isplitr; · iexact Hm_in
      iexact Hsl_in
    ihave Hraw' := hmk $$ [Hsl]
    · isplitr; · iexact Hm
      iexact Hsl
    ihave Hpts := (place_pts_union_of_raw_any T env p dq bs fields [(Size.ZERO, size)] size align hwf) $$ Hraw'
    have hs : size.raw = bs.length := by simpa [Size.bytesNat] using hlen_bs.symm
    have hmap : [(Size.ZERO, size)].map (fun c => subsliceBytes bs c.1.bytesNat c.2.bytesNat) = [bs] := by
      simp [Size.ZERO, Size.bytesNat, hs, subsliceBytes_zero_full]
    rw [← hmap]
    iexact Hpts

/-- `place_pts_uninit` for a full-coverage single-chunk union (such as `MaybeUninit<T>`)
is equivalent to `∃ bs, place_pts T env p dq (.Union [bs]) muTy`. -/
theorem place_pts_uninit_union_single_chunk_iff (T : Type) [Target T] {GF : BundledGFunctors} [G : BasicMemGS T GF]
    (env : GlobalEnv (BasicMem T)) (p : Place (BasicProvenance Unit)) (dq : DFrac)
    (fields : List (Offset × Ty)) (size : Size) (align : Align)
    (hwf : (Ty.Union fields [(Size.ZERO, size)] size align).Wf T env.prog) :
    place_pts_uninit T env p dq (.Union fields [(Size.ZERO, size)] size align) ⊣⊢@{IProp GF}
      ∃ bs : List ByteVal,
        place_pts T env p dq (.Union [bs]) (.Union fields [(Size.ZERO, size)] size align) := by
  let muTy := Ty.Union fields [(Size.ZERO, size)] size align
  unfold place_pts_uninit
  isplit
  · iintro ⟨%bs, Hraw⟩
    iexists bs
    iapply (place_pts_union_single_chunk_iff_raw T env p dq bs fields size align hwf).mpr
    iexact Hraw
  · iintro ⟨%bs, Hpts⟩
    iexists bs
    iapply (place_pts_union_single_chunk_iff_raw T env p dq bs fields size align hwf).mp
    iexact Hpts

private theorem place_pts_raw_cast_ty (T : Type) [Target T] {GF : BundledGFunctors} [G : BasicMemGS T GF]
    (env : GlobalEnv (BasicMem T)) (p : Place (BasicProvenance Unit)) (dq : DFrac)
    (bs : List ByteVal) (ty1 ty2 : Ty) (sz : Size) (al1 al2 : Align)
    (hlay1 : ty1.layout? T = some (.Sized sz al1))
    (hlay2 : ty2.layout? T = some (.Sized sz al2))
    (hal2 : al2.isAligned p.ptr.thin_pointer.addr = true) :
    place_pts_raw T env p dq bs ty1 ⊢@{IProp GF} place_pts_raw T env p dq bs ty2 := by
  iintro Hraw
  icases (place_pts_raw_iff_meta T env p dq bs ty1).mp $$ Hraw with
    ⟨%alloc_id, %off, %sz1, %al1', ⟨%hl1, %hlen⟩, #Hm, Hsl⟩
  rw [hlay1] at hl1; cases hl1
  iapply (place_pts_raw_iff_meta T env p dq bs ty2).mpr
  iexists alloc_id, off, sz, al2
  isplitr; · ipureintro; exact ⟨hlay2, hlen⟩
  isplitr
  · unfold place_meta
    icases Hm with ⟨%kind, %ba, %asz, %aal, %sz', %al', %hp, #Hi⟩
    iexists kind, ba, asz, aal, sz, al2
    isplitr
    · ipureintro
      exact ⟨hp.1, hp.2.1, hp.2.2.1, hlay2, Ty.layout_eq_ret_of_layout? T ty2 (.Sized sz al2) hlay2, hal2⟩
    · iexact Hi
  · iexact Hsl

/-- Convert `place_pts` of an initialized payload `v : fty` into `place_pts` of `MaybeUninit`
(`.Union fields [(Size.ZERO, size)] size align`). -/
theorem place_pts_maybeUninit_of_field (T : Type) [Target T] {GF : BundledGFunctors} [G : BasicMemGS T GF]
    (env : GlobalEnv (BasicMem T)) (p : Place (BasicProvenance Unit)) (dq : DFrac)
    (v : Value (BasicProvenance Unit)) (fty : Ty) (fal : Align)
    (fields : List (Offset × Ty)) (size : Size) (align : Align)
    (hwf : (Ty.Union fields [(Size.ZERO, size)] size align).Wf T env.prog)
    (hflay : fty.layout? T = some (.Sized size fal))
    (hal : align.isAligned p.ptr.thin_pointer.addr = true) :
    place_pts T env p dq v fty ⊢@{IProp GF}
      ∃ bs : List ByteVal, ⌜OptionT.run (fty.decode T bs) = ITree.ret (some v)⌝ ∗
        place_pts T env p dq (.Union [bs]) (.Union fields [(Size.ZERO, size)] size align) := by
  iintro Hpts
  icases place_pts_decode T env p dq v fty $$ Hpts with ⟨%bs, %hdec, Hraw, _⟩
  iexists bs
  isplitr; · ipureintro; exact hdec
  iapply (place_pts_union_single_chunk_iff_raw T env p dq bs fields size align hwf).mpr
  iapply (place_pts_raw_cast_ty T env p dq bs fty (.Union fields [(Size.ZERO, size)] size align)
    size fal align hflay rfl hal)
  iexact Hraw

/-- Convert `place_pts` of `MaybeUninit` (`.Union [bs]`) back into `place_pts` of `fty`
given `OptionT.run (fty.decode T bs) = ITree.ret (some v)` and `val_valid T env v fty`. -/
theorem place_pts_maybeUninit_to_field (T : Type) [Target T] {GF : BundledGFunctors} [G : BasicMemGS T GF]
    (env : GlobalEnv (BasicMem T)) (p : Place (BasicProvenance Unit)) (dq : DFrac)
    (bs : List ByteVal) (v : Value (BasicProvenance Unit)) (fty : Ty) (fal : Align)
    (fields : List (Offset × Ty)) (size : Size) (align : Align)
    (hwf : (Ty.Union fields [(Size.ZERO, size)] size align).Wf T env.prog)
    (hflay : fty.layout? T = some (.Sized size fal))
    (hfal : fal.isAligned p.ptr.thin_pointer.addr = true)
    (hdec : OptionT.run (fty.decode T bs) = ITree.ret (some v)) :
    place_pts T env p dq (.Union [bs]) (.Union fields [(Size.ZERO, size)] size align) ∗
      val_valid T env v fty ⊢@{IProp GF}
      place_pts T env p dq v fty := by
  iintro ⟨Hpts, Hv⟩
  ihave Hraw := (place_pts_union_single_chunk_iff_raw T env p dq bs fields size align hwf).mp $$ Hpts
  unfold place_pts
  iexists bs
  isplitr; · ipureintro; exact hdec
  isplitl [Hraw]
  · iapply (place_pts_raw_cast_ty T env p dq bs (.Union fields [(Size.ZERO, size)] size align) fty
      size align fal rfl hflay hfal)
    iexact Hraw
  · iexact Hv

theorem place_pts_maybeUninit_to_uninit_field (T : Type) [Target T] {GF : BundledGFunctors} [G : BasicMemGS T GF]
    (env : GlobalEnv (BasicMem T)) (p : Place (BasicProvenance Unit)) (dq : DFrac)
    (fty : Ty) (fal : Align)
    (fields : List (Offset × Ty)) (size : Size) (align : Align)
    (hflay : fty.layout? T = some (.Sized size fal))
    (hfal : fal.isAligned p.ptr.thin_pointer.addr = true) :
    place_pts_uninit T env p dq (.Union fields [(Size.ZERO, size)] size align) ⊢@{IProp GF}
      place_pts_uninit T env p dq fty := by
  unfold place_pts_uninit
  iintro ⟨%bs, Hraw⟩
  iexists bs
  iapply (place_pts_raw_cast_ty T env p dq bs (.Union fields [(Size.ZERO, size)] size align) fty
    size align fal rfl hflay hfal)
  iexact Hraw

theorem place_pts_maybeUninit_uninit_of_field (T : Type) [Target T] {GF : BundledGFunctors} [G : BasicMemGS T GF]
    (env : GlobalEnv (BasicMem T)) (p : Place (BasicProvenance Unit)) (dq : DFrac)
    (fty : Ty) (fal : Align)
    (fields : List (Offset × Ty)) (size : Size) (align : Align)
    (hflay : fty.layout? T = some (.Sized size fal))
    (hal : align.isAligned p.ptr.thin_pointer.addr = true) :
    place_pts_uninit T env p dq fty ⊢@{IProp GF}
      place_pts_uninit T env p dq (.Union fields [(Size.ZERO, size)] size align) := by
  unfold place_pts_uninit
  iintro ⟨%bs, Hraw⟩
  iexists bs
  iapply (place_pts_raw_cast_ty T env p dq bs fty (.Union fields [(Size.ZERO, size)] size align)
    size fal align hflay rfl hal)
  iexact Hraw

end UnionAlgebra

section EnumAlgebra

/-- `(offset, size)` byte intervals written by an enum variant's tagger. -/
def taggerIntervals (tagger : SpecMap Offset (IntType × Int)) : List (Offset × Size) :=
  tagger.entries.map (fun e => (e.1, e.2.1.size))

/-- Separating conjunction of encoded tagger byte slices at their offsets in `tagger`. -/
def tagger_slices (T : Type) [Target T] {GF : BundledGFunctors} [G : BasicMemGS T GF]
    (id : AllocId) (off : Offset) (dq : DFrac)
    (tagger : SpecMap Offset (IntType × Int)) : IProp GF :=
  [∗list] e ∈ tagger.entries,
    iprop(∃ tb : List ByteVal,
      ⌜encodeIntBytes T e.2.1 (Prov := BasicProvenance Unit) e.2.2 = ITree.ret tb⌝ ∗
      alloc_slice_pts (T := T) id ⟨off.bytesNat + e.1.bytesNat⟩ dq tb)

private theorem checkEnumVariantsWf_var_align (T : Type) [Target T] (prog : Program)
    (entries : List (Int × Variant)) (dt : IntType) (size : Size) (align : Align)
    (h : Ty.checkEnumVariantsWf T prog entries dt size align = Except.ok ()) :
    ∀ d var, (d, var) ∈ entries → ∃ var_al, var.ty.layout? T = some (.Sized size var_al) ∧ var_al ≤ align := by
  induction entries with
  | nil => intro _ _ hm; cases hm
  | cons entry rest ih =>
    intro d var hm
    rcases entry with ⟨d0, ⟨vty0, vtag0⟩⟩
    unfold Ty.checkEnumVariantsWf at h
    obtain ⟨_, _, h1⟩ := wf_bind_ok _ _ _ h
    obtain ⟨_, hv0, h2⟩ := wf_bind_ok _ _ _ h1
    simp only [List.mem_cons] at hm
    rcases hm with heq | hmem
    · cases heq
      unfold Ty.checkVariantWf at hv0
      obtain ⟨_, _, hv1⟩ := wf_bind_ok _ _ _ hv0
      cases hlay : vty0.layout? T with
      | none => rw [hlay] at hv1; cases hv1
      | some lay =>
        rw [hlay] at hv1
        cases lay with
        | Sized vsz val =>
          obtain ⟨_, hsz, hv2⟩ := wf_bind_ok _ _ _ hv1
          obtain ⟨_, hal, _⟩ := wf_bind_ok _ _ _ hv2
          have hsz_raw : vsz.raw = size.raw := beq_iff_eq.mp (ensureWfPure_ok _ _ hsz)
          have hsz' : vsz = size := by cases vsz; cases size; congr
          subst hsz'
          have hle : val ≤ align := of_decide_eq_true (ensureWfPure_ok _ _ hal)
          exact ⟨val, rfl, hle⟩
        | _ => cases hv1
    · exact ih h2 d var hmem

private theorem enum_specMap_get_mem {d : Int} {var : Variant} :
    ∀ (entries : List (Int × Variant)), (SpecMap.mk entries).get d = some var →
      (d, var) ∈ entries := by
  intro entries hget
  unfold SpecMap.get at hget
  cases hf : entries.find? (fun (ek, _) => compare ek d == .eq) with
  | none => rw [hf] at hget; cases hget
  | some p =>
    rcases p with ⟨ek, var'⟩
    rw [hf] at hget; cases hget
    have hc : (compare ek d == .eq) = true :=
      List.find?_some (p := fun (x : Int × Variant) => match x with | (ek, _) => compare ek d == .eq) hf
    have hc' := beq_iff_eq.mp hc
    have heq : ek = d := by
      simp only [compare, compareOfLessAndEq] at hc'
      split at hc'
      · cases hc'
      · split at hc'
        · assumption
        · cases hc'
    subst heq
    exact List.mem_of_find?_eq_some hf

theorem enum_variant_wf_props (T : Type) [Target T] (prog : Program)
    (variants : SpecMap Int Variant) (dt : IntType) (disc : Discriminator)
    (size : Size) (align : Align)
    (hwf : (Ty.Enum variants dt disc size align).Wf T prog)
    (d : Int) (var : Variant) (hget : variants.get d = some var) :
    var.ty.Wf T prog ∧
    (∃ var_al, var.ty.layout? T = some (.Sized size var_al) ∧ var_al ≤ align) ∧
    checkTaggerDisjointAux var.tagger.entries (var.ty.usedBytes T) = .ok () ∧
    var.tagger.entries.Pairwise (fun a b => rangeDisjoint a.1 a.2.1.size b.1 b.2.1.size = true) ∧
    (∀ e ∈ var.tagger.entries, 0 < e.2.1.size.raw ∧ e.2.1.canRepresent e.2.2 = true ∧
      e.1.raw + e.2.1.size.raw ≤ size.raw) ∧
    (∀ iv ∈ taggerIntervals var.tagger, iv.1.raw + iv.2.raw ≤ size.raw) ∧
    (taggerIntervals var.tagger).Pairwise
      (fun a b => a.1.raw + a.2.raw ≤ b.1.raw ∨ b.1.raw + b.2.raw ≤ a.1.raw) := by
  rcases variants with ⟨entries⟩
  have hmem := enum_specMap_get_mem entries hget
  have hwf' : Ty.checkWf T prog (.Enum ⟨entries⟩ dt disc size align) = Except.ok () := by
    unfold Ty.Wf at hwf
    cases hc : Ty.checkWf T prog (.Enum ⟨entries⟩ dt disc size align) with
    | error _ => rw [hc] at hwf; simp [Except.isOk, Except.toBool] at hwf
    | ok _ => rfl
  have hvwf := (Ty.wf_enum T prog ⟨entries⟩ dt disc size align hwf d var hget).1
  have hal : ∃ var_al, var.ty.layout? T = some (.Sized size var_al) ∧ var_al ≤ align := by
    unfold Ty.checkWf at hwf'
    obtain ⟨_, _, h1⟩ := wf_bind_ok _ _ _ hwf'
    obtain ⟨_, hen, _⟩ := wf_bind_ok _ _ _ h1
    exact checkEnumVariantsWf_var_align T prog entries dt size align hen d var hmem
  have hgal := Ty.wf_implies_checkEnumGaloisWf prog (.Enum ⟨entries⟩ dt disc size align) hwf
  unfold checkEnumGaloisWf at hgal
  obtain ⟨_, hvars, _⟩ := wf_bind_ok _ _ _ hgal
  rcases var with ⟨vty, vtag⟩
  have hdisj := (checkEnumGaloisWf_enum_mem disc entries hvars d vty vtag hmem).2.1
  obtain ⟨hpw, _⟩ := checkTaggerDisjointAux_spec vtag.entries (vty.usedBytes T) hdisj
  have htag := wf_enum_tagger prog entries dt disc size align hwf d ⟨vty, vtag⟩ hget
  refine ⟨hvwf, hal, hdisj, hpw, htag, ?_, ?_⟩
  · intro iv hiv
    simp only [taggerIntervals, List.mem_map] at hiv
    rcases hiv with ⟨e, he, rfl⟩
    exact (htag e he).2.2
  · unfold taggerIntervals
    rw [List.pairwise_map]
    refine hpw.imp ?_
    intro a b hab
    unfold rangeDisjoint at hab
    rcases Bool.or_eq_true _ _ |>.mp hab with h1 | h2
    · exact Or.inl (of_decide_eq_true h1)
    · exact Or.inr (of_decide_eq_true h2)

private theorem forIn_encodeDisc_subslice_spec (T : Type) [Target T] {Prov : Type} :
    ∀ (entries : List (Offset × (IntType × Int)))
      (bytes0 bytes1 : SpecList (AbstractByte Prov)),
      (forIn entries PUnit.unit
        (fun x (__s : PUnit) =>
          (liftM (encodeIntBytes T x.2.1 (Prov := Prov) x.2.2) : StateT _ PanicM _).bind fun value_bytes =>
            ((get : StateT (SpecList (AbstractByte Prov)) PanicM _).bind fun cur =>
              (liftM (SpecList.writeSubsliceAtIndexM cur x.1.bytes value_bytes) : StateT _ PanicM _).bind fun next =>
                set next).bind fun _ => StateT.pure (ForInStep.yield PUnit.unit))
        bytes0) = ITree.ret (PUnit.unit, bytes1) →
      entries.Pairwise (fun a b => rangeDisjoint a.1 a.2.1.size b.1 b.2.1.size = true) →
      (∀ e ∈ entries, e.2.1.canRepresent e.2.2 = true ∧
        0 < e.2.1.size.raw ∧ e.1.raw + e.2.1.size.raw ≤ bytes0.length) →
      bytes1.length = bytes0.length ∧
      (∀ o s, o.raw + s.raw ≤ bytes0.length →
        (∀ e ∈ entries, rangeDisjoint o s e.1 e.2.1.size = true) →
        subsliceBytes bytes1 o.bytesNat s.bytesNat =
          subsliceBytes bytes0 o.bytesNat s.bytesNat) ∧
      (∀ e ∈ entries, ∃ tb : List (AbstractByte Prov),
        encodeIntBytes T e.2.1 (Prov := Prov) e.2.2 = ITree.ret tb ∧
        tb.length = e.2.1.size.bytesNat ∧
        subsliceBytes bytes1 e.1.bytesNat e.2.1.size.bytesNat = tb)
  | [], bytes0, bytes1, hrun, _, _ => by
    simp only [List.forIn_nil, Pure.pure, StateT.pure, ITree.pure, ITree.ret.injEq, Prod.mk.injEq] at hrun
    rcases hrun with ⟨_, rfl⟩
    exact ⟨rfl, fun _ _ _ _ => rfl, fun _ hm => by cases hm⟩
  | (ot, (it, val)) :: rest, bytes0, bytes1, hrun, hpw, hfit => by
    obtain ⟨hrep, hpos, hbound⟩ := hfit (ot, (it, val)) (by simp)
    simp only [List.forIn_cons, StateT.bind, bind] at hrun
    obtain ⟨⟨step, next_s⟩, hs, hrest⟩ := panic_bind_eq_ret _ _ _ hrun
    simp only [liftM, monadLift, MonadLiftT.monadLift, MonadLift.monadLift,
      StateT.lift, StateT.get, get, getThe, MonadStateOf.get, StateT.set, set, MonadStateOf.set,
      StateT.pure, Pure.pure, ITree.pure] at hs
    obtain ⟨vbytes_p, hv1, h1⟩ := panic_bind_eq_ret _ _ _ hs
    obtain ⟨value_bytes, henc, hv2⟩ := panic_bind_eq_ret _ _ _ hv1
    cases hv2
    obtain ⟨cur_p, hc1, h1'⟩ := panic_bind_eq_ret _ _ _ h1
    obtain ⟨cur_p2, hget, hw_bind⟩ := panic_bind_eq_ret _ _ _ hc1
    cases hget
    obtain ⟨bytes2_p, hw1, h2⟩ := panic_bind_eq_ret _ _ _ hw_bind
    obtain ⟨next, hw, hw2⟩ := panic_bind_eq_ret _ _ _ hw1
    cases hw2; cases h2; cases h1'
    have hlen_vb := encodeIntBytes_length T it val value_bytes ((runPanic_eq_ok_iff _ _).mpr henc)
    have hvb_len : value_bytes.length = it.size.raw := by simpa [Size.bytesNat] using hlen_vb
    have hnext_len := (_root_.MiniRust.writeSubsliceAtIndexM_spec bytes0 value_bytes next ot.bytes hw).2.2.2
    obtain ⟨ih_len, ih_sub, ih_tags⟩ := forIn_encodeDisc_subslice_spec T rest next bytes1 hrest
      (List.Pairwise.tail hpw) (fun e he => by
        have h := hfit e (List.mem_cons_of_mem _ he); rw [hnext_len]; exact h)
    refine ⟨ih_len.trans hnext_len, fun o s hos hdisj => ?_, fun e he => ?_⟩
    · have ho_rest := ih_sub o s (by rw [hnext_len]; exact hos)
        (fun e he => hdisj e (List.mem_cons_of_mem _ he))
      have hdisj0 := hdisj (ot, (it, val)) (by simp)
      unfold rangeDisjoint at hdisj0
      have hdisj_nat : o.raw + s.raw ≤ ot.raw ∨ ot.raw + value_bytes.length ≤ o.raw := by
        rw [hvb_len]
        rcases Bool.or_eq_true _ _ |>.mp hdisj0 with h | h
        · exact Or.inl (of_decide_eq_true h)
        · exact Or.inr (of_decide_eq_true h)
      have hsub0 := _root_.MiniRust.subsliceWithLengthM_writeSubsliceAtIndexM_disjoint bytes0 value_bytes next
        ot.bytes o.bytes s.bytes hw (Int.natCast_nonneg _) (Int.natCast_nonneg _)
        (by simpa [Size.bytes] using hos) (by simpa [Size.bytes] using hdisj_nat)
      have hs1 := subsliceWithLengthM_eq_subsliceBytes next o.bytesNat s.bytesNat (by rw [hnext_len]; exact hos)
      have hs2 := subsliceWithLengthM_eq_subsliceBytes bytes0 o.bytesNat s.bytesNat hos
      change SpecList.subsliceWithLengthM next (Int.ofNat o.bytesNat) (Int.ofNat s.bytesNat) =
        SpecList.subsliceWithLengthM bytes0 (Int.ofNat o.bytesNat) (Int.ofNat s.bytesNat) at hsub0
      rw [hs1, hs2] at hsub0
      exact ho_rest.trans (ITree.ret.inj hsub0)
    · simp only [List.mem_cons] at he
      rcases he with rfl | hmem_rest
      · have hdisj_rest : ∀ e' ∈ rest, rangeDisjoint ot it.size e'.1 e'.2.1.size = true :=
          fun e' he' => List.rel_of_pairwise_cons hpw he'
        have hsub_keep := ih_sub ot it.size (by rw [hnext_len]; exact hbound) hdisj_rest
        have hsame := _root_.MiniRust.subsliceWithLengthM_writeSubsliceAtIndexM_same bytes0 value_bytes next ot.bytes hw
        have hs1 := subsliceWithLengthM_eq_subsliceBytes next ot.bytesNat value_bytes.length
          (by rw [hnext_len, hvb_len]; exact hbound)
        change next.subsliceWithLengthM (Int.ofNat ot.bytesNat) (Int.ofNat value_bytes.length) =
          ITree.ret value_bytes at hsame
        rw [hs1] at hsame
        have hsame' : subsliceBytes next ot.bytesNat it.size.bytesNat = value_bytes := by
          simpa [Size.bytesNat, hvb_len] using ITree.ret.inj hsame
        exact ⟨value_bytes, henc, hlen_vb, hsub_keep.trans hsame'⟩
      · exact ih_tags e hmem_rest

private theorem forIn_encodeDisc_exists (T : Type) [Target T] {Prov : Type}
    (entries : List (Offset × (IntType × Int)))
    (bytes : SpecList (AbstractByte Prov))
    (hfit : ∀ e ∈ entries, e.2.1.canRepresent e.2.2 = true ∧ e.1.raw + e.2.1.size.raw ≤ bytes.length) :
    ∃ res, (forIn entries PUnit.unit
        (fun x (__s : PUnit) =>
          (liftM (encodeIntBytes T x.2.1 (Prov := Prov) x.2.2) : StateT _ PanicM _).bind fun value_bytes =>
            ((get : StateT (SpecList (AbstractByte Prov)) PanicM _).bind fun cur =>
              (liftM (SpecList.writeSubsliceAtIndexM cur x.1.bytes value_bytes) : StateT _ PanicM _).bind fun next =>
                set next).bind fun _ => StateT.pure (ForInStep.yield PUnit.unit))
        bytes) = ITree.ret (PUnit.unit, res) := by
  induction entries generalizing bytes with
  | nil => exact ⟨bytes, rfl⟩
  | cons e es ih =>
    rcases e with ⟨off, ⟨ity, val⟩⟩
    obtain ⟨hrep, hbound⟩ := hfit (off, (ity, val)) (by simp)
    obtain ⟨bs_u8, _, henc, hbslen⟩ := encodeIntBytes_eq_ret T ity val (Prov := Prov) hrep
    let vbytes := bs_u8.map (fun b => (AbstractByte.Init b none : AbstractByte Prov))
    have hvlen : vbytes.length = ity.size.raw := by simp [vbytes, hbslen, Size.bytesNat]
    have hw := _root_.MiniRust.writeSubsliceAtIndexM_eq_ret bytes vbytes off.bytes
      (Int.natCast_nonneg _) (by simpa [hvlen, Size.bytes] using hbound)
    have hlen1 := (_root_.MiniRust.writeSubsliceAtIndexM_spec bytes vbytes _ off.bytes hw).2.2.2
    obtain ⟨res, hres⟩ := ih _ (fun q hq => by
      have hq' := hfit q (List.mem_cons_of_mem _ hq)
      rw [hlen1]; exact hq')
    refine ⟨res, ?_⟩
    simp only [List.forIn_cons, StateT.bind, bind, liftM, monadLift, MonadLiftT.monadLift,
      MonadLift.monadLift, StateT.lift, StateT.get, get, getThe, MonadStateOf.get,
      StateT.set, set, MonadStateOf.set, StateT.pure, Pure.pure, ITree.pure]
    rw [henc]
    simp only [ITree.bind]
    rw [hw]
    simp only [ITree.bind]
    exact hres

private instance : LawfulBEq AllocId where
  eq_of_beq {a b} h := by
    cases a with | mk x => cases b with | mk y =>
    change (x == y) = true at h
    simp only [beq_iff_eq] at h; subst h; rfl
  rfl {a} := by cases a with | mk x => change (x == x) = true; simp

private theorem enum_wf_discr_and_tags {T : Type} [Target T] {prog : Program}
    (variants : SpecMap Int Variant) (dt : IntType) (disc : Discriminator)
    (size : Size) (align : Align)
    (hwf : (Ty.Enum variants dt disc size align).Wf T prog) :
    Discriminator.checkWf size variants disc = .ok () ∧
    checkDiscrTagsLeDefined variants [] disc = .ok () := by
  have hwf' : Ty.checkWf T prog (.Enum variants dt disc size align) = .ok () := by
    unfold Ty.Wf at hwf
    cases hc : Ty.checkWf T prog (.Enum variants dt disc size align) with
    | error _ => rw [hc] at hwf; simp [Except.isOk, Except.toBool] at hwf
    | ok _ => rfl
  unfold Ty.checkWf at hwf'
  obtain ⟨_, _, h1⟩ := wf_bind_ok _ _ _ hwf'
  obtain ⟨_, _, h2⟩ := wf_bind_ok _ _ _ h1
  obtain ⟨_, hdwf, h3⟩ := wf_bind_ok _ _ _ h2
  obtain ⟨_, _, h4⟩ := wf_bind_ok _ _ _ h3
  obtain ⟨_, htags, _⟩ := wf_bind_ok _ _ _ h4
  exact ⟨hdwf, htags⟩

private theorem tagger_intervals_iff_entries_aux (T : Type) [Target T] {GF : BundledGFunctors} [G : BasicMemGS T GF]
    (id : AllocId) (off : Offset) (dq : DFrac) (bs : List ByteVal)
    (entries : List (Offset × (IntType × Int))) :
    ([∗list] iv ∈ entries.map (fun (e : Offset × (IntType × Int)) => (e.1, e.2.1.size)),
        alloc_slice_pts (T := T) id ⟨off.bytesNat + iv.1.bytesNat⟩ dq
          (subsliceBytes bs iv.1.bytesNat iv.2.bytesNat)) ⊣⊢@{IProp GF}
      ([∗list] e ∈ entries,
        alloc_slice_pts (T := T) id ⟨off.bytesNat + e.1.bytesNat⟩ dq
          (subsliceBytes bs e.1.bytesNat e.2.1.size.bytesNat)) := by
  induction entries with
  | nil =>
    simp only [List.map_nil]
    isplit <;> (iintro _; iapply (BigSepL.bigSepL_nil (PROP := IProp GF)).mpr; itrivial)
  | cons e es ih =>
    simp only [List.map_cons]
    isplit <;> iintro H <;> icases (BigSepL.bigSepL_cons (PROP := IProp GF)).mp $$ H with ⟨H0, Hrest⟩ <;>
      iapply (BigSepL.bigSepL_cons (PROP := IProp GF)).mpr
    · isplitl [H0]; · iexact H0
      iapply ih.mp $$ Hrest
    · isplitl [H0]; · iexact H0
      iapply ih.mpr $$ Hrest

private theorem tagger_intervals_iff_entries (T : Type) [Target T] {GF : BundledGFunctors} [G : BasicMemGS T GF]
    (id : AllocId) (off : Offset) (dq : DFrac) (bs : List ByteVal)
    (tagger : SpecMap Offset (IntType × Int)) :
    ([∗list] iv ∈ taggerIntervals tagger,
        alloc_slice_pts (T := T) id ⟨off.bytesNat + iv.1.bytesNat⟩ dq
          (subsliceBytes bs iv.1.bytesNat iv.2.bytesNat)) ⊣⊢@{IProp GF}
      ([∗list] e ∈ tagger.entries,
        alloc_slice_pts (T := T) id ⟨off.bytesNat + e.1.bytesNat⟩ dq
          (subsliceBytes bs e.1.bytesNat e.2.1.size.bytesNat)) :=
  tagger_intervals_iff_entries_aux T id off dq bs tagger.entries

private theorem agreesOn_of_complementGaps (T : Type) [Target T]
    (vty : Ty) (vtag : SpecMap Offset (IntType × Int)) (size : Size)
    (bs1 bs0 : SpecList ByteVal)
    (hlen1 : bs1.length = size.raw) (hlen0 : bs0.length = size.raw)
    (hbounds : ∀ iv ∈ taggerIntervals vtag, iv.1.raw + iv.2.raw ≤ size.raw)
    (hpw_sym : (taggerIntervals vtag).Pairwise
      (fun a b => a.1.raw + a.2.raw ≤ b.1.raw ∨ b.1.raw + b.2.raw ≤ a.1.raw))
    (hdisj : checkTaggerDisjointAux vtag.entries (vty.usedBytes T) = .ok ())
    (hgaps : ∀ g ∈ complementGaps size (taggerIntervals vtag),
      subsliceBytes bs1 g.1.bytesNat g.2.bytesNat = subsliceBytes bs0 g.1.bytesNat g.2.bytesNat) :
    AgreesOn bs1 bs0 (vty.usedBytes T) := by
  intro u hu hpos hfit
  have hfit0 : u.1.bytesNat + u.2.bytesNat ≤ bs0.length := by simpa [Size.bytesNat] using hfit
  have hfit1 : u.1.bytesNat + u.2.bytesNat ≤ bs1.length := by rw [hlen1, ← hlen0]; exact hfit0
  have hs1 := subsliceWithLengthM_eq_subsliceBytes bs1 u.1.bytesNat u.2.bytesNat hfit1
  have hs0 := subsliceWithLengthM_eq_subsliceBytes bs0 u.1.bytesNat u.2.bytesNat hfit0
  change SpecList.subsliceWithLengthM bs1 u.1.bytes u.2.bytes = _ at hs1
  change SpecList.subsliceWithLengthM bs0 u.1.bytes u.2.bytes = _ at hs0
  rw [hs1, hs0]
  congr 1
  apply List.ext_getElem
  · rw [subsliceBytes_length bs1 _ _ hfit1, subsliceBytes_length bs0 _ _ hfit0]
  · intro j hj1 hj2
    rw [subsliceBytes_getElem bs1 _ _ j hj1, subsliceBytes_getElem bs0 _ _ j hj2]
    have hj_lt : j < u.2.bytesNat := by simpa [subsliceBytes_length bs1 _ _ hfit1] using hj1
    let idx := u.1.bytesNat + j
    have hidx_lt : idx < size.raw := by
      have : u.1.raw + u.2.raw ≤ size.raw := by rw [← hlen0]; exact hfit
      simp only [idx, Size.bytesNat] at hj_lt ⊢; omega
    rcases complementGaps_cover size (taggerIntervals vtag) hbounds hpw_sym idx hidx_lt with
      ⟨iv, hiv, hlo, hhi⟩ | ⟨g, hg, hlo, hhi⟩
    · exfalso
      simp only [taggerIntervals, List.mem_map] at hiv
      rcases hiv with ⟨e, he, rfl⟩
      have hd := (checkTaggerDisjointAux_spec vtag.entries (vty.usedBytes T) hdisj).2 e he u hu
      unfold rangeDisjoint at hd
      simp only [Bool.or_eq_true, decide_eq_true_eq] at hd
      dsimp only at hlo hhi
      simp only [idx, Size.bytesNat] at hj_lt hlo hhi
      omega
    · have hg_b := complementGaps_mem_bounded size (taggerIntervals vtag) hbounds hpw_sym g hg
      have hge := hgaps g hg
      have hjg1 : idx - g.1.raw < (subsliceBytes bs1 g.1.bytesNat g.2.bytesNat).length := by
        rw [subsliceBytes_length bs1 _ _ (by rw [hlen1]; exact hg_b.1)]; simp [Size.bytesNat]; omega
      have hjg0 : idx - g.1.raw < (subsliceBytes bs0 g.1.bytesNat g.2.bytesNat).length := by
        rw [subsliceBytes_length bs0 _ _ (by rw [hlen0]; exact hg_b.1)]; simp [Size.bytesNat]; omega
      have g1 := subsliceBytes_getElem bs1 g.1.bytesNat g.2.bytesNat (idx - g.1.raw) hjg1
      have g0 := subsliceBytes_getElem bs0 g.1.bytesNat g.2.bytesNat (idx - g.1.raw) hjg0
      have hadd : g.1.bytesNat + (idx - g.1.raw) = idx := by simp [Size.bytesNat]; omega
      simp only [hadd] at g1 g0
      have g1' : (subsliceBytes bs1 g.1.bytesNat g.2.bytesNat)[idx - g.1.raw]? = some bs1[idx] :=
        List.getElem?_eq_some_iff.mpr ⟨hjg1, g1⟩
      have g0' : (subsliceBytes bs0 g.1.bytesNat g.2.bytesNat)[idx - g.1.raw]? = some bs0[idx] :=
        List.getElem?_eq_some_iff.mpr ⟨hjg0, g0⟩
      rw [hge] at g1'
      exact Option.some.inj (g1'.symm.trans g0')

private theorem tagger_slices_to_intervals_aux (T : Type) [Target T] {GF : BundledGFunctors} [G : BasicMemGS T GF]
    (id : AllocId) (off : Offset) (dq : DFrac) (bs : List ByteVal)
    (entries : List (Offset × (IntType × Int)))
    (htags : ∀ e ∈ entries, ∃ tb : List ByteVal,
      encodeIntBytes T e.2.1 (Prov := BasicProvenance Unit) e.2.2 = ITree.ret tb ∧
      subsliceBytes bs e.1.bytesNat e.2.1.size.bytesNat = tb) :
    ([∗list] e ∈ entries, iprop(∃ tb : List ByteVal,
        ⌜encodeIntBytes T e.2.1 (Prov := BasicProvenance Unit) e.2.2 = ITree.ret tb⌝ ∗
        alloc_slice_pts (T := T) id ⟨off.bytesNat + e.1.bytesNat⟩ dq tb)) ⊢@{IProp GF}
      ([∗list] iv ∈ entries.map (fun (e : Offset × (IntType × Int)) => (e.1, e.2.1.size)),
        alloc_slice_pts (T := T) id ⟨off.bytesNat + iv.1.bytesNat⟩ dq
          (subsliceBytes bs iv.1.bytesNat iv.2.bytesNat)) := by
  induction entries with
  | nil =>
    simp only [List.map_nil]
    iintro _
    iapply (BigSepL.bigSepL_nil (PROP := IProp GF)).mpr; itrivial
  | cons e es ih =>
    obtain ⟨tb_exp, henc_exp, hsub⟩ := htags e (by simp)
    have hih := ih (fun e' he' => htags e' (List.mem_cons_of_mem _ he'))
    simp only [List.map_cons]
    iintro H
    icases (BigSepL.bigSepL_cons (PROP := IProp GF)).mp $$ H with ⟨⟨%tb, %henc, H0⟩, Hrest⟩
    have htb_eq : tb = tb_exp := by rw [henc] at henc_exp; exact ITree.ret.inj henc_exp
    subst htb_eq
    iapply (BigSepL.bigSepL_cons (PROP := IProp GF)).mpr
    isplitl [H0]
    · rw [hsub]; iexact H0
    · iapply hih $$ Hrest

private theorem tagger_slices_to_intervals (T : Type) [Target T] {GF : BundledGFunctors} [G : BasicMemGS T GF]
    (id : AllocId) (off : Offset) (dq : DFrac) (bs : List ByteVal)
    (tagger : SpecMap Offset (IntType × Int))
    (htags : ∀ e ∈ tagger.entries, ∃ tb : List ByteVal,
      encodeIntBytes T e.2.1 (Prov := BasicProvenance Unit) e.2.2 = ITree.ret tb ∧
      subsliceBytes bs e.1.bytesNat e.2.1.size.bytesNat = tb) :
    tagger_slices T id off dq tagger ⊢@{IProp GF}
      ([∗list] iv ∈ taggerIntervals tagger,
        alloc_slice_pts (T := T) id ⟨off.bytesNat + iv.1.bytesNat⟩ dq
          (subsliceBytes bs iv.1.bytesNat iv.2.bytesNat)) :=
  tagger_slices_to_intervals_aux T id off dq bs tagger.entries htags

/-- Full enum decomposition: given `place_pts T env p dq (.Variant d data) enumTy`, exposes the
byte buffer `bs`, discriminant decoding (`decodeDiscriminant = some d`), variant payload
decoding (`var.ty.decode bs = some data`), tagger scalar satisfaction (`BytesSatisfyKey`),
tagger byte slices, complement payload slices, and the recombination wand back into `place_pts`
(allowing payload updates via any `bs'` decoding to `data'` at `var.ty`). -/
theorem place_pts_enum_to_raw_tagger (T : Type) [Target T] {GF : BundledGFunctors} [G : BasicMemGS T GF]
    (env : GlobalEnv (BasicMem T)) (p : Place (BasicProvenance Unit)) (dq : DFrac)
    (d : Int) (data : Value (BasicProvenance Unit))
    (variants : SpecMap Int Variant) (dt : IntType) (disc : Discriminator)
    (size : Size) (align : Align) (var : Variant)
    (hwf : (Ty.Enum variants dt disc size align).Wf T env.prog)
    (hget : variants.get d = some var) :
    place_pts T env p dq (.Variant d data) (.Enum variants dt disc size align) ⊢@{IProp GF}
      ∃ id off bs var_al,
        ⌜var.ty.layout? T = some (.Sized size var_al) ∧ var_al ≤ align ∧
          bs.length = size.bytesNat ∧
          decodeDiscriminant T (fun offset sz => SpecList.subsliceWithLengthM bs offset.bytes sz.bytes) disc =
            ITree.ret (some d) ∧
          OptionT.run (var.ty.decode T bs) = ITree.ret (some data) ∧
          (∀ e ∈ var.tagger.entries, 0 < e.2.1.size.raw →
            BytesSatisfyKey T bs (e.1, e.2.1.size) (toUnsignedIvs e.2.1 [(e.2.2, e.2.2 + 1)]))⌝ ∗
        place_meta T p (.Enum variants dt disc size align) id off ∗
        val_valid T env data var.ty ∗
        ([∗list] e ∈ var.tagger.entries,
          alloc_slice_pts (T := T) id ⟨off.bytesNat + e.1.bytesNat⟩ dq
            (subsliceBytes bs e.1.bytesNat e.2.1.size.bytesNat)) ∗
        ([∗list] g ∈ complementGaps size (taggerIntervals var.tagger),
          alloc_slice_pts (T := T) id ⟨off.bytesNat + g.1.bytesNat⟩ dq
            (subsliceBytes bs g.1.bytesNat g.2.bytesNat)) ∗
        (∀ data' bs',
          ⌜bs'.length = size.bytesNat ∧
            OptionT.run (var.ty.decode T bs') = ITree.ret (some data')⌝ -∗
          val_valid T env data' var.ty -∗
          ([∗list] e ∈ var.tagger.entries,
            alloc_slice_pts (T := T) id ⟨off.bytesNat + e.1.bytesNat⟩ dq
              (subsliceBytes bs e.1.bytesNat e.2.1.size.bytesNat)) -∗
          ([∗list] g ∈ complementGaps size (taggerIntervals var.tagger),
            alloc_slice_pts (T := T) id ⟨off.bytesNat + g.1.bytesNat⟩ dq
              (subsliceBytes bs' g.1.bytesNat g.2.bytesNat)) -∗
          place_pts T env p dq (.Variant d data') (.Enum variants dt disc size align)) := by
  let enumTy := Ty.Enum variants dt disc size align
  have hlay_e : enumTy.layout? T = some (.Sized size align) := rfl
  obtain ⟨hvwf, ⟨var_al, hvlay, hle_al⟩, hdisj, _, htag, hbounds, hpw_sym⟩ :=
    enum_variant_wf_props T env.prog variants dt disc size align hwf d var hget
  iintro Hpts
  icases place_pts_decode T env p dq (.Variant d data) enumTy $$ Hpts with ⟨%bs, %hdec, Hraw, #Hval⟩
  have hval_var : (val_valid T env (.Variant d data) enumTy ⊢@{IProp GF} val_valid T env data var.ty) := by
    rcases var with ⟨vty, vtag⟩
    conv => lhs; unfold val_valid
    dsimp only; rw [hget]
  ihave #Hval_v := hval_var $$ Hval
  obtain ⟨d', data', var', heq_val, hblen, hdisc_dec, hvget', hvar_dec⟩ :=
    Ty.decode_enum_inv variants dt disc size align bs (.Variant d data) hdec
  injection heq_val with hd_eq hdata_eq
  subst hd_eq; subst hdata_eq
  rw [hget] at hvget'; cases hvget'
  obtain ⟨hdwf, htags_ok⟩ := enum_wf_discr_and_tags variants dt disc size align hwf
  obtain ⟨var'', hvget'', htag_sat⟩ := checkDiscrTagsLeDefined_sound T size variants bs d hblen disc []
    hdwf htags_ok (fun _ hm => by cases hm) hdisc_dec
  rw [hget] at hvget''; cases hvget''
  icases (place_pts_raw_iff_meta T env p dq bs enumTy).mp $$ Hraw with
    ⟨%alloc_id, %off, %sz, %al, ⟨%hlay', %hlen_bs⟩, #Hm, Hsl⟩
  rw [hlay_e] at hlay'; cases hlay'
  icases (alloc_slice_pts_split_intervals (T := T) alloc_id off dq size
      (taggerIntervals var.tagger) bs hbounds hpw_sym hlen_bs).mp $$ Hsl with ⟨Htags, Hgaps⟩
  iexists alloc_id, off, bs, var_al
  isplitr
  · ipureintro
    exact ⟨hvlay, hle_al, hlen_bs, hdisc_dec, hvar_dec, htag_sat⟩
  isplitr; · iexact Hm
  isplitr; · iexact Hval_v
  isplitl [Htags]
  · iapply (tagger_intervals_iff_entries T alloc_id off dq bs var.tagger).mp $$ Htags
  isplitl [Hgaps]; · iexact Hgaps
  iintro %data' %bs' ⟨%hbs'_len, %hvar_dec'⟩ #Hval' Htags' Hgaps'
  icases val_valid_imp_ValueValid T env data' var.ty $$ Hval' with ⟨%hvv', _⟩
  ihave Htags_iv := (tagger_intervals_iff_entries T alloc_id off dq bs var.tagger).mpr $$ Htags'
  let f_iv : Offset × Size → List ByteVal := fun iv => subsliceBytes bs iv.1.bytesNat iv.2.bytesNat
  let f_g : Offset × Size → List ByteVal := fun g => subsliceBytes bs' g.1.bytesNat g.2.bytesNat
  have hfiv_len : ∀ iv ∈ taggerIntervals var.tagger, (f_iv iv).length = iv.2.raw := by
    intro iv hiv
    exact subsliceBytes_length bs iv.1.bytesNat iv.2.bytesNat (by rw [hlen_bs]; exact hbounds iv hiv)
  have hfg_len : ∀ g ∈ complementGaps size (taggerIntervals var.tagger), (f_g g).length = g.2.raw := by
    intro g hg
    have hg_b := complementGaps_mem_bounded size (taggerIntervals var.tagger) hbounds hpw_sym g hg
    exact subsliceBytes_length bs' g.1.bytesNat g.2.bytesNat (by rw [hbs'_len]; exact hg_b.1)
  icases (alloc_slice_pts_recombine_intervals (T := T) alloc_id off dq size (taggerIntervals var.tagger)
      f_iv f_g hbounds hpw_sym hfiv_len hfg_len) $$ [Htags_iv Hgaps'] with
    ⟨%bs_comb, ⟨%hcomb_len, %hsub_ivs, %hsub_gaps⟩, Hsl_comb⟩
  · isplitl [Htags_iv]; · iexact Htags_iv
    iexact Hgaps'
  have hcomb_agrees : AgreesOn bs_comb bs' (var.ty.usedBytes T) :=
    agreesOn_of_complementGaps T var.ty var.tagger size bs_comb bs'
      hcomb_len hbs'_len hbounds hpw_sym hdisj hsub_gaps
  have hvar_comb : OptionT.run (var.ty.decode T bs_comb) = ITree.ret (some data') :=
    (Ty.decode_validScalars_and_agrees env.prog var.ty data' size var_al bs'
      hvwf hvlay hvv' hbs'_len hvar_dec').2 bs_comb hcomb_len hcomb_agrees
  have htag_agrees : ∀ e ∈ var.tagger.entries, 0 < e.2.1.size.raw → e.1.raw + e.2.1.size.raw ≤ size.raw →
      SpecList.subsliceWithLengthM bs_comb e.1.bytes e.2.1.size.bytes =
        SpecList.subsliceWithLengthM bs e.1.bytes e.2.1.size.bytes := by
    intro e he _ hfit
    have hiv : (e.1, e.2.1.size) ∈ taggerIntervals var.tagger := by
      simp only [taggerIntervals, List.mem_map]; exact ⟨e, he, rfl⟩
    have hsub_eq := hsub_ivs (e.1, e.2.1.size) hiv
    have hs1 := subsliceWithLengthM_eq_subsliceBytes bs_comb e.1.bytesNat e.2.1.size.bytesNat
      (by rw [hcomb_len]; exact hfit)
    have hs0 := subsliceWithLengthM_eq_subsliceBytes bs e.1.bytesNat e.2.1.size.bytesNat
      (by rw [hblen]; exact hfit)
    change SpecList.subsliceWithLengthM bs_comb e.1.bytes e.2.1.size.bytes = _ at hs1
    change SpecList.subsliceWithLengthM bs e.1.bytes e.2.1.size.bytes = _ at hs0
    rw [hs1, hs0, hsub_eq]
  have hdec_comb : OptionT.run (enumTy.decode T bs_comb) = ITree.ret (some (.Variant d data')) :=
    Ty.decode_enum_replace_variant_bytes env.prog variants dt disc size align d var data data'
      bs bs_comb hwf hget hvv' hblen hdec hcomb_len hvar_comb htag_agrees
  unfold place_pts
  iexists bs_comb
  isplitr; · ipureintro; exact hdec_comb
  isplitl [Hsl_comb]
  · iapply (place_pts_raw_iff_meta T env p dq bs_comb enumTy).mpr
    iexists alloc_id, off, size, align
    isplitr; · ipureintro; exact ⟨hlay_e, hcomb_len⟩
    isplitr; · iexact Hm
    iexact Hsl_comb
  · rcases var with ⟨vty, vtag⟩
    conv => rhs; unfold val_valid
    dsimp only; rw [hget]; iexact Hval'

/-- Read-only accessor for `Downcast` / `GetDiscriminant`: extracts `place_pts_raw` of `var.ty`
(with `val_valid`, `var.ty.decode = some data`, and `decodeDiscriminant = some d`) and a close wand
back to `place_pts` of `.Enum`. -/
theorem place_pts_enum_downcast_read (T : Type) [Target T] {GF : BundledGFunctors} [G : BasicMemGS T GF]
    (env : GlobalEnv (BasicMem T)) (p : Place (BasicProvenance Unit)) (dq : DFrac)
    (d : Int) (data : Value (BasicProvenance Unit))
    (variants : SpecMap Int Variant) (dt : IntType) (disc : Discriminator)
    (size : Size) (align : Align) (var : Variant)
    (hwf : (Ty.Enum variants dt disc size align).Wf T env.prog)
    (hget : variants.get d = some var) :
    place_pts T env p dq (.Variant d data) (.Enum variants dt disc size align) ⊢@{IProp GF}
      ∃ bs : List ByteVal,
        ⌜bs.length = size.bytesNat ∧
          decodeDiscriminant T (fun offset sz => SpecList.subsliceWithLengthM bs offset.bytes sz.bytes) disc =
            ITree.ret (some d) ∧
          OptionT.run (var.ty.decode T bs) = ITree.ret (some data)⌝ ∗
        place_pts_raw T env p dq bs var.ty ∗
        val_valid T env data var.ty ∗
        (place_pts_raw T env p dq bs var.ty -∗
          place_pts T env p dq (.Variant d data) (.Enum variants dt disc size align)) := by
  let enumTy := Ty.Enum variants dt disc size align
  have hlay_e : enumTy.layout? T = some (.Sized size align) := rfl
  obtain ⟨_, ⟨var_al, hvlay, hle_al⟩, _, _, _, _, _⟩ :=
    enum_variant_wf_props T env.prog variants dt disc size align hwf d var hget
  iintro Hpts
  icases place_pts_decode T env p dq (.Variant d data) enumTy $$ Hpts with ⟨%bs, %hdec, Hraw, #Hval⟩
  have hval_var : (val_valid T env (.Variant d data) enumTy ⊢@{IProp GF} val_valid T env data var.ty) := by
    rcases var with ⟨vty, vtag⟩
    conv => lhs; unfold val_valid
    dsimp only; rw [hget]
  ihave #Hval_v := hval_var $$ Hval
  obtain ⟨d', data', var', heq_val, _, hdisc_dec, hvget', hvar_dec⟩ :=
    Ty.decode_enum_inv variants dt disc size align bs (.Variant d data) hdec
  injection heq_val with hd_eq hdata_eq
  subst hd_eq; subst hdata_eq
  rw [hget] at hvget'; cases hvget'
  icases (place_pts_raw_iff_meta T env p dq bs enumTy).mp $$ Hraw with
    ⟨%alloc_id, %off, %sz, %al, ⟨%hlay', %hlen_bs⟩, #Hm, Hsl⟩
  rw [hlay_e] at hlay'; cases hlay'
  icases place_meta_layout_size T p enumTy alloc_id off $$ Hm with
    ⟨⟨%sz', %al', %hl', %hal_e⟩, _⟩
  rw [hlay_e] at hl'; cases hl'
  have hal_v : var_al.isAligned p.ptr.thin_pointer.addr = true :=
    Align.isAligned_of_le hle_al hal_e
  have hraw_e_mk : (place_meta T p enumTy alloc_id off ∗ alloc_slice_pts (T := T) alloc_id off dq bs ⊢@{IProp GF}
      place_pts_raw T env p dq bs enumTy) := by
    iintro ⟨#Hm_in, Hsl_in⟩
    iapply (place_pts_raw_iff_meta T env p dq bs enumTy).mpr
    iexists alloc_id, off, size, align
    isplitr; · ipureintro; exact ⟨hlay_e, hlen_bs⟩
    isplitr; · iexact Hm_in
    iexact Hsl_in
  ihave Hraw_e := hraw_e_mk $$ [Hsl]
  · isplitr; · iexact Hm
    iexact Hsl
  ihave Hraw_v := (place_pts_raw_cast_ty T env p dq bs enumTy var.ty size align var_al hlay_e hvlay hal_v) $$ Hraw_e
  iexists bs
  isplitr; · ipureintro; exact ⟨hlen_bs, hdisc_dec, hvar_dec⟩
  isplitl [Hraw_v]; · iexact Hraw_v
  isplitr; · iexact Hval_v
  iintro Hraw_v'
  ihave Hraw_e' := (place_pts_raw_cast_ty T env p dq bs var.ty enumTy size var_al align hvlay hlay_e hal_e) $$ Hraw_v'
  unfold place_pts
  iexists bs
  isplitr; · ipureintro; exact hdec
  isplitl [Hraw_e']; · iexact Hraw_e'
  iexact Hval

/-- Exact `place_pts` downcast read-accessor when the variant has no tagger entries (`var.tagger.entries = []`). -/
theorem place_pts_enum_downcast_read_no_tagger (T : Type) [Target T] {GF : BundledGFunctors} [G : BasicMemGS T GF]
    (env : GlobalEnv (BasicMem T)) (p : Place (BasicProvenance Unit)) (dq : DFrac)
    (d : Int) (data : Value (BasicProvenance Unit))
    (variants : SpecMap Int Variant) (dt : IntType) (disc : Discriminator)
    (size : Size) (align : Align) (var : Variant)
    (hwf : (Ty.Enum variants dt disc size align).Wf T env.prog)
    (hget : variants.get d = some var)
    (hempty : var.tagger.entries = []) :
    place_pts T env p dq (.Variant d data) (.Enum variants dt disc size align) ⊢@{IProp GF}
      place_pts T env p dq data var.ty ∗
      (place_pts T env p dq data var.ty -∗
        place_pts T env p dq (.Variant d data) (.Enum variants dt disc size align)) := by
  let enumTy := Ty.Enum variants dt disc size align
  have hlay_e : enumTy.layout? T = some (.Sized size align) := rfl
  rcases var with ⟨vty, vtag⟩
  obtain ⟨_, ⟨var_al, hvlay, hle_al⟩, _, _, _, _, _⟩ :=
    enum_variant_wf_props T env.prog variants dt disc size align hwf d ⟨vty, vtag⟩ hget
  iintro Hpts
  icases place_pts_decode T env p dq (.Variant d data) enumTy $$ Hpts with ⟨%bs, %hdec, Hraw, #Hval⟩
  obtain ⟨d', data', var', heq_val, _, _, hvget', hvar_dec⟩ :=
    Ty.decode_enum_inv variants dt disc size align bs (.Variant d data) hdec
  injection heq_val with hd_eq hdata_eq
  subst hd_eq; subst hdata_eq
  rw [hget] at hvget'; cases hvget'
  have hval_var : (val_valid T env (.Variant d data) enumTy ⊢@{IProp GF} val_valid T env data vty) := by
    conv => lhs; unfold val_valid
    dsimp only; rw [hget]
  ihave #Hval_v := hval_var $$ Hval
  icases (place_pts_raw_iff_meta T env p dq bs enumTy).mp $$ Hraw with
    ⟨%alloc_id, %off, %sz, %al, ⟨%hlay', %hlen_bs⟩, #Hm, Hsl⟩
  rw [hlay_e] at hlay'; cases hlay'
  icases place_meta_layout_size T p enumTy alloc_id off $$ Hm with
    ⟨⟨%sz', %al', %hl', %hal_e⟩, _⟩
  rw [hlay_e] at hl'; cases hl'
  have hal_v : var_al.isAligned p.ptr.thin_pointer.addr = true :=
    Align.isAligned_of_le hle_al hal_e
  have hraw_e_mk : (place_meta T p enumTy alloc_id off ∗ alloc_slice_pts (T := T) alloc_id off dq bs ⊢@{IProp GF}
      place_pts_raw T env p dq bs enumTy) := by
    iintro ⟨#Hm_in, Hsl_in⟩
    iapply (place_pts_raw_iff_meta T env p dq bs enumTy).mpr
    iexists alloc_id, off, size, align
    isplitr; · ipureintro; exact ⟨hlay_e, hlen_bs⟩
    isplitr; · iexact Hm_in
    iexact Hsl_in
  ihave Hraw_e := hraw_e_mk $$ [Hsl]
  · isplitr; · iexact Hm
    iexact Hsl
  ihave Hraw_v := (place_pts_raw_cast_ty T env p dq bs enumTy vty size align var_al hlay_e hvlay hal_v) $$ Hraw_e
  isplitl [Hraw_v]
  · unfold place_pts; iexists bs
    isplitr; · ipureintro; exact hvar_dec
    isplitl [Hraw_v]; · iexact Hraw_v
    iexact Hval_v
  · iintro Hdata
    icases place_pts_decode T env p dq data vty $$ Hdata with ⟨%bs', %hdec', Hraw_v', Hval_v'⟩
    icases val_valid_imp_ValueValid T env data vty $$ Hval_v' with ⟨%hvv', _⟩
    icases (place_pts_raw_iff_meta T env p dq bs' vty).mp $$ Hraw_v' with
      ⟨%id', %off', %sz'', %al'', ⟨%hl_v', %hlen_bs'⟩, #Hm', Hsl'⟩
    rw [hvlay] at hl_v'; cases hl_v'
    have hdec_e' : OptionT.run (enumTy.decode T bs') = ITree.ret (some (.Variant d data)) :=
      Ty.decode_enum_of_no_tagger env.prog variants dt disc size align d ⟨vty, vtag⟩ data bs'
        hwf hget hvv' hlen_bs' hdec' hempty
    have hraw_v_mk : (place_meta T p vty id' off' ∗ alloc_slice_pts (T := T) id' off' dq bs' ⊢@{IProp GF}
        place_pts_raw T env p dq bs' vty) := by
      iintro ⟨#Hm_in, Hsl_in⟩
      iapply (place_pts_raw_iff_meta T env p dq bs' vty).mpr
      iexists id', off', size, var_al
      isplitr; · ipureintro; exact ⟨hvlay, hlen_bs'⟩
      isplitr; · iexact Hm_in
      iexact Hsl_in
    ihave Hraw_v'' := hraw_v_mk $$ [Hsl']
    · isplitr; · iexact Hm'
      iexact Hsl'
    unfold place_pts; iexists bs'
    isplitr; · ipureintro; exact hdec_e'
    isplitl [Hraw_v'']
    · iapply (place_pts_raw_cast_ty T env p dq bs' vty enumTy size var_al align hvlay hlay_e hal_e)
      iexact Hraw_v''
    · iexact Hval

private theorem place_pts_enum_setDiscriminant_recombine_of_decode (T : Type) [Target T]
    {GF : BundledGFunctors} [G : BasicMemGS T GF]
    (env : GlobalEnv (BasicMem T)) (p : Place (BasicProvenance Unit)) (dq : DFrac)
    (id : AllocId) (off : Offset)
    (d : Int) (data : Value (BasicProvenance Unit))
    (variants : SpecMap Int Variant) (dt : IntType) (disc : Discriminator)
    (size : Size) (align : Align) (var : Variant)
    (bytes0 : List ByteVal)
    (hwf : (Ty.Enum variants dt disc size align).Wf T env.prog)
    (hget : variants.get d = some var)
    (hlen0 : bytes0.length = size.bytesNat)
    (hdec0 : OptionT.run (var.ty.decode T bytes0) = ITree.ret (some data)) :
    ⊢@{IProp GF} place_meta T p (.Enum variants dt disc size align) id off -∗
    val_valid T env data var.ty -∗
    ([∗list] g ∈ complementGaps size (taggerIntervals var.tagger),
      alloc_slice_pts (T := T) id ⟨off.bytesNat + g.1.bytesNat⟩ dq
        (subsliceBytes bytes0 g.1.bytesNat g.2.bytesNat)) -∗
    tagger_slices T id off dq var.tagger -∗
    place_pts T env p dq (.Variant d data) (.Enum variants dt disc size align) := by
  let enumTy := Ty.Enum variants dt disc size align
  have hlay_e : enumTy.layout? T = some (.Sized size align) := rfl
  rcases var with ⟨vty, vtag⟩
  obtain ⟨_, ⟨_, _, _⟩, _, hpw, htag, hbounds, hpw_sym⟩ :=
    enum_variant_wf_props T env.prog variants dt disc size align hwf d ⟨vty, vtag⟩ hget
  obtain ⟨enc_bs, henc_for⟩ := forIn_encodeDisc_exists T vtag.entries bytes0
    (fun e he => by
      have ht := htag e he
      exact ⟨ht.2.1, by rw [hlen0]; exact ht.2.2⟩)
  have hdisc_run : StateT.run (encodeDiscriminant T (fun offset value_bytes =>
      ((get : StateT (SpecList (AbstractByte (BasicProvenance Unit))) PanicM _).bind fun cur =>
        (liftM (SpecList.writeSubsliceAtIndexM cur offset.bytes value_bytes) : StateT _ PanicM _).bind
          fun next => set next)) vtag) bytes0 = ITree.ret (PUnit.unit, enc_bs) := by
    unfold encodeDiscriminant
    simp only [StateT.run, StateT.bind, bind, Pure.pure, StateT.pure, ITree.pure]
    have henc_for' : (forIn vtag.entries PUnit.unit (fun x __s =>
        (liftM (encodeIntBytes T x.snd.fst x.snd.snd) : StateT _ PanicM _).bind fun value_bytes =>
          ((get : StateT (SpecList (AbstractByte (BasicProvenance Unit))) PanicM _).bind fun cur =>
            (liftM (SpecList.writeSubsliceAtIndexM cur (Size.bytes x.fst) value_bytes) : StateT _ PanicM _).bind
              fun next => set next).bind fun __r => StateT.pure (ForInStep.yield PUnit.unit))
        bytes0) = ITree.ret (PUnit.unit, enc_bs) := henc_for
    rw [henc_for']; rfl
  obtain ⟨henc_len, henc_gaps, henc_tags⟩ := forIn_encodeDisc_subslice_spec T vtag.entries bytes0 enc_bs
    henc_for hpw (fun e he => by
      have ht := htag e he
      exact ⟨ht.2.1, ht.1, by rw [hlen0]; exact ht.2.2⟩)
  have henc_len' : enc_bs.length = size.bytesNat := henc_len.trans hlen0
  iintro #Hm Hval Hgaps Htags
  icases val_valid_imp_ValueValid T env data vty $$ Hval with ⟨%hvv, #Hval'⟩
  obtain ⟨_, hdec_enum⟩ := Ty.decode_enum_setDiscriminant env.prog variants dt disc size align
    d ⟨vty, vtag⟩ data bytes0 enc_bs hwf hget hvv hlen0 hdec0 hdisc_run
  ihave Htags_iv := (tagger_slices_to_intervals T id off dq enc_bs ⟨vtag.entries⟩
    (fun e he => let ⟨tb, h1, _, h3⟩ := henc_tags e he; ⟨tb, h1, h3⟩)) $$ Htags
  have hgaps_eq : (([∗list] g ∈ complementGaps size (taggerIntervals ⟨vtag.entries⟩),
        alloc_slice_pts (T := T) id ⟨off.bytesNat + g.1.bytesNat⟩ dq
          (subsliceBytes bytes0 g.1.bytesNat g.2.bytesNat)) : IProp GF) =
      ([∗list] g ∈ complementGaps size (taggerIntervals ⟨vtag.entries⟩),
        alloc_slice_pts (T := T) id ⟨off.bytesNat + g.1.bytesNat⟩ dq
          (subsliceBytes enc_bs g.1.bytesNat g.2.bytesNat)) := by
    apply BigSepL.bigSepL_eq
    intro k g hg
    have hg_b := complementGaps_mem_bounded size (taggerIntervals ⟨vtag.entries⟩) hbounds hpw_sym g
      (List.mem_of_getElem? hg)
    have hdisj : ∀ e ∈ vtag.entries, rangeDisjoint g.1 g.2 e.1 e.2.1.size = true := by
      intro e he
      have hiv : (e.1, e.2.1.size) ∈ taggerIntervals ⟨vtag.entries⟩ := by
        simp only [taggerIntervals, List.mem_map]; exact ⟨e, he, rfl⟩
      unfold rangeDisjoint
      rcases hg_b.2 (e.1, e.2.1.size) hiv with h1 | h2
      · exact Bool.or_eq_true _ _ |>.mpr (Or.inl (decide_eq_true h1))
      · exact Bool.or_eq_true _ _ |>.mpr (Or.inr (decide_eq_true h2))
    congr 1
    exact (henc_gaps g.1 g.2 (by rw [hlen0]; exact hg_b.1) hdisj).symm
  have hmk_gaps : (([∗list] g ∈ complementGaps size (taggerIntervals ⟨vtag.entries⟩),
        alloc_slice_pts (T := T) id ⟨off.bytesNat + g.1.bytesNat⟩ dq
          (subsliceBytes bytes0 g.1.bytesNat g.2.bytesNat)) ⊢@{IProp GF}
      ([∗list] g ∈ complementGaps size (taggerIntervals ⟨vtag.entries⟩),
        alloc_slice_pts (T := T) id ⟨off.bytesNat + g.1.bytesNat⟩ dq
          (subsliceBytes enc_bs g.1.bytesNat g.2.bytesNat))) := by rw [hgaps_eq]
  ihave Hgaps' := hmk_gaps $$ Hgaps
  ihave Hsl := (alloc_slice_pts_split_intervals (T := T) id off dq size
    (taggerIntervals ⟨vtag.entries⟩) enc_bs hbounds hpw_sym henc_len').mpr $$ [Htags_iv Hgaps']
  · isplitl [Htags_iv]; · iexact Htags_iv
    iexact Hgaps'
  unfold place_pts
  iexists enc_bs
  isplitr; · ipureintro; exact hdec_enum
  isplitl [Hsl]
  · iapply (place_pts_raw_iff_meta T env p dq enc_bs enumTy).mpr
    iexists id, off, size, align
    isplitr; · ipureintro; exact ⟨hlay_e, henc_len'⟩
    isplitr; · iexact Hm
    iexact Hsl
  · conv => rhs; unfold val_valid
    dsimp only; rw [hget]; iexact Hval'

/-- Recombine payload non-tagger slices (encoded from `var.ty.encode T data = .ret bytes0`) and
written `tagger_slices` into `place_pts T env p dq (.Variant d data) enumTy`. -/
theorem place_pts_enum_setDiscriminant_recombine (T : Type) [Target T] {GF : BundledGFunctors} [G : BasicMemGS T GF]
    (env : GlobalEnv (BasicMem T)) (p : Place (BasicProvenance Unit)) (dq : DFrac)
    (id : AllocId) (off : Offset)
    (d : Int) (data : Value (BasicProvenance Unit))
    (variants : SpecMap Int Variant) (dt : IntType) (disc : Discriminator)
    (size : Size) (align : Align) (var : Variant)
    (bytes0 : List ByteVal)
    (hwf : (Ty.Enum variants dt disc size align).Wf T env.prog)
    (hget : variants.get d = some var)
    (henc0 : var.ty.encode T data = ITree.ret bytes0) :
    ⊢@{IProp GF} place_meta T p (.Enum variants dt disc size align) id off -∗
    val_valid T env data var.ty -∗
    ([∗list] g ∈ complementGaps size (taggerIntervals var.tagger),
      alloc_slice_pts (T := T) id ⟨off.bytesNat + g.1.bytesNat⟩ dq
        (subsliceBytes bytes0 g.1.bytesNat g.2.bytesNat)) -∗
    tagger_slices T id off dq var.tagger -∗
    place_pts T env p dq (.Variant d data) (.Enum variants dt disc size align) := by
  obtain ⟨hvwf, ⟨var_al, hvlay, _⟩, _, _, _, _, _⟩ :=
    enum_variant_wf_props T env.prog variants dt disc size align hwf d var hget
  have hlen0 : bytes0.length = size.bytesNat :=
    Ty.encode_length env.prog var.ty data bytes0 size var_al hvwf hvlay ((runPanic_eq_ok_iff _ _).mpr henc0)
  iintro #Hm Hval Hgaps Htags
  icases val_valid_imp_ValueValid T env data var.ty $$ Hval with ⟨%hvv, Hval'⟩
  have hdec0 := _root_.MiniRust.Ty.decode_encode_roundtrip_ret (T := T) (Prov := BasicProvenance Unit)
    env.prog var.ty data bytes0 hvwf hvv (by rw [henc0]; rfl)
  iapply (place_pts_enum_setDiscriminant_recombine_of_decode T env p dq id off d data
    variants dt disc size align var bytes0 hwf hget hlen0 hdec0) $$ Hm Hval' Hgaps Htags

/-- Accessor preparing `place_pts T env p (.own 1) data var.ty` for `Statement.SetDiscriminant`:
splits out the tagger byte slices (to be overwritten by `encodeDiscriminant`) and returns a wand
recombining the written `tagger_slices` into `place_pts T env p (.own 1) (.Variant d data) enumTy`. -/
theorem place_pts_enum_setDiscriminant_acc (T : Type) [Target T] {GF : BundledGFunctors} [G : BasicMemGS T GF]
    (env : GlobalEnv (BasicMem T)) (p : Place (BasicProvenance Unit))
    (d : Int) (data : Value (BasicProvenance Unit))
    (variants : SpecMap Int Variant) (dt : IntType) (disc : Discriminator)
    (size : Size) (align : Align) (var : Variant)
    (hwf : (Ty.Enum variants dt disc size align).Wf T env.prog)
    (hget : variants.get d = some var)
    (hal : align.isAligned p.ptr.thin_pointer.addr = true) :
    place_pts T env p (.own 1) data var.ty ⊢@{IProp GF}
      ∃ id off,
        place_meta T p (.Enum variants dt disc size align) id off ∗
        ([∗list] e ∈ var.tagger.entries, iprop(∃ old_tb : List ByteVal,
          ⌜old_tb.length = e.2.1.size.bytesNat⌝ ∗
          alloc_slice_pts (T := T) id ⟨off.bytesNat + e.1.bytesNat⟩ (.own 1) old_tb)) ∗
        (tagger_slices T id off (.own 1) var.tagger -∗
          place_pts T env p (.own 1) (.Variant d data) (.Enum variants dt disc size align)) := by
  let enumTy := Ty.Enum variants dt disc size align
  have hlay_e : enumTy.layout? T = some (.Sized size align) := rfl
  obtain ⟨_, ⟨var_al, hvlay, _⟩, _, _, _, hbounds, hpw_sym⟩ :=
    enum_variant_wf_props T env.prog variants dt disc size align hwf d var hget
  iintro Hdata
  icases place_pts_decode T env p (.own 1) data var.ty $$ Hdata with ⟨%bytes0, %hdec0, Hraw0, Hval⟩
  icases (place_pts_raw_iff_meta T env p (.own 1) bytes0 var.ty).mp $$ Hraw0 with
    ⟨%alloc_id, %off, %sz, %al, ⟨%hl_v, %hlen0⟩, #Hm_v, Hsl0⟩
  rw [hvlay] at hl_v; cases hl_v
  have hm_e : (place_meta T p var.ty alloc_id off ⊢@{IProp GF} place_meta T p enumTy alloc_id off) := by
    unfold place_meta
    iintro ⟨%kind, %ba, %asz, %aal, %sz', %al', %hp, #Hi⟩
    iexists kind, ba, asz, aal, size, align
    isplitr; · ipureintro; exact ⟨hp.1, hp.2.1, hp.2.2.1, hlay_e, rfl, hal⟩
    iexact Hi
  ihave #Hm_e := hm_e $$ Hm_v
  icases (alloc_slice_pts_split_intervals (T := T) alloc_id off (.own 1) size
      (taggerIntervals var.tagger) bytes0 hbounds hpw_sym hlen0).mp $$ Hsl0 with ⟨Htags0, Hgaps0⟩
  iexists alloc_id, off
  isplitr; · iexact Hm_e
  isplitl [Htags0]
  · have conv : ∀ l : List (Offset × (IntType × Int)),
        (∀ e ∈ l, e.1.raw + e.2.1.size.raw ≤ size.raw) →
        ([∗list] iv ∈ l.map (fun (e : Offset × (IntType × Int)) => (e.1, e.2.1.size)),
          alloc_slice_pts (T := T) alloc_id ⟨off.bytesNat + iv.1.bytesNat⟩ (.own 1)
            (subsliceBytes bytes0 iv.1.bytesNat iv.2.bytesNat)) ⊢@{IProp GF}
        ([∗list] e ∈ l, iprop(∃ old_tb : List ByteVal, ⌜old_tb.length = e.2.1.size.bytesNat⌝ ∗
          alloc_slice_pts (T := T) alloc_id ⟨off.bytesNat + e.1.bytesNat⟩ (.own 1) old_tb)) := by
      intro l hl
      induction l with
      | nil => simp only [List.map_nil]; iintro _; iapply (BigSepL.bigSepL_nil (PROP := IProp GF)).mpr; itrivial
      | cons e es ih =>
        have hb0 := hl e (by simp)
        have hsub_len : (subsliceBytes bytes0 e.1.bytesNat e.2.1.size.bytesNat).length = e.2.1.size.bytesNat :=
          subsliceBytes_length bytes0 e.1.bytesNat e.2.1.size.bytesNat (by rw [hlen0]; simp [Size.bytesNat]; exact hb0)
        simp only [List.map_cons]
        iintro H
        icases (BigSepL.bigSepL_cons (PROP := IProp GF)).mp $$ H with ⟨H0, Hrest⟩
        iapply (BigSepL.bigSepL_cons (PROP := IProp GF)).mpr
        isplitl [H0]
        · iexists (subsliceBytes bytes0 e.1.bytesNat e.2.1.size.bytesNat)
          isplitr; · ipureintro; exact hsub_len
          iexact H0
        · iapply (ih (fun x hx => hl x (List.mem_cons_of_mem _ hx))) $$ Hrest
    iapply (conv var.tagger.entries (fun e he => hbounds (e.1, e.2.1.size)
      (by simp only [taggerIntervals, List.mem_map]; exact ⟨e, he, rfl⟩)))
    unfold taggerIntervals; iexact Htags0
  · iintro Htags'
    iapply (place_pts_enum_setDiscriminant_recombine_of_decode T env p (.own 1) alloc_id off d data
      variants dt disc size align var bytes0 hwf hget hlen0 hdec0) $$ Hm_e Hval Hgaps0 Htags'

/-- Single-variant framing accessor updating payload `data ↦ data'` in place while preserving
discriminant `d` (framing away the tagger slices inside the wand). -/
theorem place_pts_enum_variant_acc_write (T : Type) [Target T] {GF : BundledGFunctors} [G : BasicMemGS T GF]
    (env : GlobalEnv (BasicMem T)) (p : Place (BasicProvenance Unit))
    (d : Int) (data : Value (BasicProvenance Unit))
    (variants : SpecMap Int Variant) (dt : IntType) (disc : Discriminator)
    (size : Size) (align : Align) (var : Variant)
    (hwf : (Ty.Enum variants dt disc size align).Wf T env.prog)
    (hget : variants.get d = some var) :
    place_pts T env p (.own 1) (.Variant d data) (.Enum variants dt disc size align) ⊢@{IProp GF}
      ∃ id off bs,
        ⌜OptionT.run (var.ty.decode T bs) = ITree.ret (some data) ∧ bs.length = size.bytesNat⌝ ∗
        place_meta T p (.Enum variants dt disc size align) id off ∗
        val_valid T env data var.ty ∗
        ([∗list] g ∈ complementGaps size (taggerIntervals var.tagger),
          alloc_slice_pts (T := T) id ⟨off.bytesNat + g.1.bytesNat⟩ (.own 1)
            (subsliceBytes bs g.1.bytesNat g.2.bytesNat)) ∗
        (∀ data' bs',
          ⌜OptionT.run (var.ty.decode T bs') = ITree.ret (some data') ∧ bs'.length = size.bytesNat⌝ -∗
          val_valid T env data' var.ty -∗
          ([∗list] g ∈ complementGaps size (taggerIntervals var.tagger),
            alloc_slice_pts (T := T) id ⟨off.bytesNat + g.1.bytesNat⟩ (.own 1)
              (subsliceBytes bs' g.1.bytesNat g.2.bytesNat)) -∗
          place_pts T env p (.own 1) (.Variant d data') (.Enum variants dt disc size align)) := by
  iintro Hpts
  icases (place_pts_enum_to_raw_tagger T env p (.own 1) d data variants dt disc size align var hwf hget) $$ Hpts with
    ⟨%alloc_id, %off, %bs, %var_al, ⟨_, _, %hlen0, _, %hvar_dec, _⟩, #Hm, Hval, Htags, Hgaps, Hrecomb⟩
  iexists alloc_id, off, bs
  isplitr; · ipureintro; exact ⟨hvar_dec, hlen0⟩
  isplitr; · iexact Hm
  isplitl [Hval]; · iexact Hval
  isplitl [Hgaps]; · iexact Hgaps
  iintro %data' %bs' ⟨%hvar_dec', %hlen'⟩ Hval' Hgaps'
  have hcond : bs'.length = size.bytesNat ∧ OptionT.run (var.ty.decode T bs') = ITree.ret (some data') :=
    ⟨hlen', hvar_dec'⟩
  iapply Hrecomb $$ %data' %bs' %hcond Hval' Htags Hgaps'

/-- Single-variant write accessor when the variant has no tagger entries (`var.tagger.entries = []`). -/
theorem place_pts_enum_variant_acc_write_no_tagger (T : Type) [Target T] {GF : BundledGFunctors} [G : BasicMemGS T GF]
    (env : GlobalEnv (BasicMem T)) (p : Place (BasicProvenance Unit))
    (d : Int) (data : Value (BasicProvenance Unit))
    (variants : SpecMap Int Variant) (dt : IntType) (disc : Discriminator)
    (size : Size) (align : Align) (var : Variant)
    (hwf : (Ty.Enum variants dt disc size align).Wf T env.prog)
    (hget : variants.get d = some var)
    (hempty : var.tagger.entries = []) :
    place_pts T env p (.own 1) (.Variant d data) (.Enum variants dt disc size align) ⊢@{IProp GF}
      place_pts T env p (.own 1) data var.ty ∗
      (∀ data' : Value (BasicProvenance Unit),
        place_pts T env p (.own 1) data' var.ty -∗
        place_pts T env p (.own 1) (.Variant d data') (.Enum variants dt disc size align)) := by
  let enumTy := Ty.Enum variants dt disc size align
  have hlay_e : enumTy.layout? T = some (.Sized size align) := rfl
  rcases var with ⟨vty, vtag⟩
  obtain ⟨_, ⟨var_al, hvlay, _⟩, _, _, _, _, _⟩ :=
    enum_variant_wf_props T env.prog variants dt disc size align hwf d ⟨vty, vtag⟩ hget
  iintro Hpts
  icases place_pts_decode T env p (.own 1) (.Variant d data) enumTy $$ Hpts with
    ⟨%bs, %hdec, Hraw_e, #Hval⟩
  icases (place_pts_raw_iff_meta T env p (.own 1) bs enumTy).mp $$ Hraw_e with
    ⟨%alloc_id, %off, %sz, %al, ⟨%hl_e, %hlen_bs⟩, #Hm_e, Hsl⟩
  rw [hlay_e] at hl_e; cases hl_e
  icases place_meta_layout_size T p enumTy alloc_id off $$ Hm_e with
    ⟨⟨%sz', %al', %hl', %hal_e⟩, _⟩
  rw [hlay_e] at hl'; cases hl'
  have hraw_e_mk : (place_meta T p enumTy alloc_id off ∗ alloc_slice_pts (T := T) alloc_id off (.own 1) bs ⊢@{IProp GF}
      place_pts_raw T env p (.own 1) bs enumTy) := by
    iintro ⟨#Hm_in, Hsl_in⟩
    iapply (place_pts_raw_iff_meta T env p (.own 1) bs enumTy).mpr
    iexists alloc_id, off, size, align
    isplitr; · ipureintro; exact ⟨hlay_e, hlen_bs⟩
    isplitr; · iexact Hm_in
    iexact Hsl_in
  ihave Hraw_e' := hraw_e_mk $$ [Hsl]
  · isplitr; · iexact Hm_e
    iexact Hsl
  have hpts_re : (place_pts_raw T env p (.own 1) bs enumTy ∗ val_valid T env (.Variant d data) enumTy ⊢@{IProp GF}
      place_pts T env p (.own 1) (.Variant d data) enumTy) := by
    iintro ⟨Hr, Hv⟩
    unfold place_pts; iexists bs
    isplitr; · ipureintro; exact hdec
    isplitl [Hr]; · iexact Hr
    iexact Hv
  ihave Hpts' := hpts_re $$ [Hraw_e']
  · isplitl [Hraw_e']; · iexact Hraw_e'
    iexact Hval
  icases (place_pts_enum_downcast_read_no_tagger T env p (.own 1) d data variants dt disc size align ⟨vty, vtag⟩ hwf hget hempty) $$ Hpts' with
    ⟨Hdata, _⟩
  isplitl [Hdata]; · iexact Hdata
  iintro %data' Hdata'
  icases place_pts_decode T env p (.own 1) data' vty $$ Hdata' with ⟨%bs', %hdec', Hraw_v', Hval_v'⟩
  icases val_valid_imp_ValueValid T env data' vty $$ Hval_v' with ⟨%hvv', #Hval_v''⟩
  icases (place_pts_raw_iff_meta T env p (.own 1) bs' vty).mp $$ Hraw_v' with
    ⟨%id', %off', %sz'', %al'', ⟨%hl_v', %hlen_bs'⟩, #Hm', Hsl'⟩
  rw [hvlay] at hl_v'; cases hl_v'
  have hdec_e' : OptionT.run (enumTy.decode T bs') = ITree.ret (some (.Variant d data')) :=
    Ty.decode_enum_of_no_tagger env.prog variants dt disc size align d ⟨vty, vtag⟩ data' bs'
      hwf hget hvv' hlen_bs' hdec' hempty
  have hraw_v_mk : (place_meta T p vty id' off' ∗ alloc_slice_pts (T := T) id' off' (.own 1) bs' ⊢@{IProp GF}
      place_pts_raw T env p (.own 1) bs' vty) := by
    iintro ⟨#Hm_in, Hsl_in⟩
    iapply (place_pts_raw_iff_meta T env p (.own 1) bs' vty).mpr
    iexists id', off', size, var_al
    isplitr; · ipureintro; exact ⟨hvlay, hlen_bs'⟩
    isplitr; · iexact Hm_in
    iexact Hsl_in
  ihave Hraw_v'' := hraw_v_mk $$ [Hsl']
  · isplitr; · iexact Hm'
    iexact Hsl'
  unfold place_pts
  iexists bs'
  isplitr; · ipureintro; exact hdec_e'
  isplitl [Hraw_v'']
  · iapply (place_pts_raw_cast_ty T env p (.own 1) bs' vty enumTy size var_al align hvlay hlay_e hal_e)
    iexact Hraw_v''
  · conv => rhs; unfold val_valid
    dsimp only; rw [hget]; iexact Hval_v''

end EnumAlgebra

end MiniRust.Iris
