import MiniRust.Iris.BasicMemHeap

/-!
# Place Algebra in Iris (`IProp GF`)

Milestone 3 of the MiniRust Iris program logic: algebraic decomposition and framing
lemmas for `place_pts`, `place_pts_raw`, and `place_pts_uninit` across MiniRust types:

1. **ZST & Fractional `DFrac` Helpers:** Zero-sized type rules (`place_pts_zst`,
   `place_pts_uninit_zst`) and `DFrac` splitting/combining/persistence lemmas.
2. **Interval & Subslice Partition Engine:** Reusable `alloc_slice_pts` splitting/recombination
   over arbitrary pairwise-disjoint intervals + complement gaps.
3. **Sized Tuple Algebra (`.Tuple sized_fields headLay none`):** Full-split `⊣⊢`
   decomposition into field `place_pts` + `.Uninit` padding slices, plus single-field
   framing accessors that hide padding bytes.
4. **Array & Slice Algebra (`.Array elem count`, `.Slice elem`):** Full `bigSepL`
   decomposition, single-element index split/recombine, and read/write accessors.
5. **Enum Algebra (`.Enum variants discr_ty discr size align`):** Tagger/payload
   decomposition using `Ty.wf_implies_checkEnumGaloisWf`, `discr_complete_sound`, and
   `Ty.decode_encode_roundtrip`, supporting `Downcast` and `SetDiscriminant`.
6. **Union Chunk Algebra & `PatternedPrim` Helpers:** Chunk-level decomposition,
   `MaybeUninit`-style active-field reinterpretation, and `PatternedPrim` niche/non-null
   lifting/unlifting.
-/

open _root_.Iris _root_.Iris.Std _root_.Iris.BI _root_.Iris.ProofMode
open _root_.Iris.Algebra
open Specr MiniRust

namespace MiniRust.Iris

section PlaceHelpers

/-- Shift a `Place` by a byte offset, widening with `none` (used for sized projections
such as tuple fields, union fields, and array/slice elements). -/
def placeOffset (p : Place (BasicProvenance Unit)) (off : Offset) : Place (BasicProvenance Unit) :=
  { p with
    ptr := ({ addr := p.ptr.thin_pointer.addr + off.bytes, provenance := p.ptr.thin_pointer.provenance } :
      ThinPointer (BasicProvenance Unit)).widen none }

@[simp] theorem placeOffset_aligned (p : Place (BasicProvenance Unit)) (off : Offset) :
    (placeOffset p off).aligned = p.aligned := rfl

@[simp] theorem placeOffset_addr (p : Place (BasicProvenance Unit)) (off : Offset) :
    (placeOffset p off).ptr.thin_pointer.addr = p.ptr.thin_pointer.addr + off.bytes := rfl

@[simp] theorem placeOffset_provenance (p : Place (BasicProvenance Unit)) (off : Offset) :
    (placeOffset p off).ptr.thin_pointer.provenance = p.ptr.thin_pointer.provenance := rfl

@[simp] theorem placeOffset_zero (p : Place (BasicProvenance Unit)) (hmeta : p.ptr.metadata = none) :
    placeOffset p Size.ZERO = p := by
  rcases p with ⟨⟨⟨addr, prov⟩, pmeta⟩, al⟩
  cases hmeta
  simp [placeOffset, ThinPointer.widen, Size.ZERO, Size.bytes]

theorem placeOffset_add (p : Place (BasicProvenance Unit)) (o1 o2 : Offset) :
    placeOffset (placeOffset p o1) o2 = placeOffset p (o1 + o2) := by
  cases o1 with | mk r1 => cases o2 with | mk r2 =>
  simp only [placeOffset, ThinPointer.widen, Size.bytes]
  congr 2
  have hadd : ({ raw := r1 } + { raw := r2 } : Size).raw = r1 + r2 := rfl
  rw [hadd]
  simp only [Int.ofNat_eq_natCast, Int.natCast_add, Int.add_assoc]

theorem Align.isAligned_of_le {a1 a2 : Align} {addr : Int}
    (hle : a1 ≤ a2) (ha2 : a2.isAligned addr = true) : a1.isAligned addr = true := by
  simp only [Align.isAligned, Align.bytes, Align.bytesNat, beq_iff_eq] at ha2 ⊢
  have hlog : a1.log2 ≤ a2.log2 := hle
  have hdvd : (2 ^ a1.log2 : Int) ∣ (2 ^ a2.log2 : Int) := by
    exact_mod_cast Nat.pow_dvd_pow 2 hlog
  exact Int.emod_eq_zero_of_dvd (Int.dvd_trans hdvd (Int.dvd_of_emod_eq_zero ha2))

theorem Align.isAligned_add_of_dvd {a : Align} {addr off : Int}
    (ha : a.isAligned addr = true) (hdvd : a.bytes ∣ off) :
    a.isAligned (addr + off) = true := by
  simp only [Align.isAligned, beq_iff_eq] at ha ⊢
  change (addr + off) % a.bytes = 0
  change addr % a.bytes = 0 at ha
  rw [Int.add_emod, ha, Int.emod_eq_zero_of_dvd hdvd, Int.add_zero, Int.zero_emod]

theorem Align.isAligned_add_of_le_of_dvd {a1 a2 : Align} {addr : Int} {off : Offset}
    (hle : a1 ≤ a2) (ha2 : a2.isAligned addr = true) (hdvd : a1.bytes ∣ off.bytes) :
    a1.isAligned (addr + off.bytes) = true :=
  Align.isAligned_add_of_dvd (Align.isAligned_of_le hle ha2) hdvd

private theorem checkTyLayoutWf_sized_aligned (T : Type) [Target T] (prog : Program)
    (ty : Ty) (sz : Size) (al : Align) (hl : ty.layout? T = some (.Sized sz al))
    (h : (do
      let some layout := ty.layout? T | throwWf "Type: invalid layout"
      layout.checkWf T prog
      layout.checkAligned
      ensureWfPure (layout.metaKind == ty.metaKind)
        "Type::meta_kind() must match the Type::layout()'s kind") = Except.ok ()) :
    sz.bytes % al.bytes = 0 := by
  rw [hl] at h
  dsimp only at h
  obtain ⟨_, _, h1⟩ := wf_bind_ok _ _ _ h
  obtain ⟨_, hca, _⟩ := wf_bind_ok _ _ _ h1
  unfold LayoutStrategy.checkAligned at hca
  exact beq_iff_eq.mp (ensureWfPure_ok _ _ hca)

theorem Ty.wf_layout_sized_aligned (T : Type) [Target T] (prog : Program) (ty : Ty)
    (sz : Size) (al : Align) (hwf : ty.Wf T prog) (hlay : ty.layout? T = some (.Sized sz al)) :
    sz.bytes % al.bytes = 0 := by
  unfold Ty.Wf at hwf
  have hwf' : ty.checkWf T prog = .ok () := by
    cases hc : ty.checkWf T prog with
    | ok _ => rfl
    | error _ => simp [hc, Except.isOk, Except.toBool] at hwf
  cases ty with
  | Int it =>
    unfold Ty.checkWf at hwf'; obtain ⟨_, _, h2⟩ := wf_bind_ok _ _ _ hwf'
    exact checkTyLayoutWf_sized_aligned T prog (.Int it) sz al hlay h2
  | Bool =>
    unfold Ty.checkWf at hwf'
    exact checkTyLayoutWf_sized_aligned T prog .Bool sz al hlay hwf'
  | Ptr p =>
    unfold Ty.checkWf at hwf'; obtain ⟨_, _, h2⟩ := wf_bind_ok _ _ _ hwf'
    exact checkTyLayoutWf_sized_aligned T prog (.Ptr p) sz al hlay h2
  | PatternedPrim inner pat =>
    unfold Ty.checkWf at hwf'
    obtain ⟨_, _, h2⟩ := wf_bind_ok _ _ _ hwf'
    cases inner with
    | Int _ =>
      cases pat with
      | PatternedInt _ =>
        obtain ⟨_, _, h3⟩ := wf_bind_ok _ _ _ h2
        exact checkTyLayoutWf_sized_aligned T prog _ sz al hlay h3
      | PatternedPtrNonNull =>
        obtain ⟨_, hbot, _⟩ := wf_bind_ok _ _ _ h2; cases hbot
    | Ptr pt =>
      cases pt with
      | Raw _ =>
        cases pat with
        | PatternedPtrNonNull =>
          obtain ⟨_, _, h3⟩ := wf_bind_ok _ _ _ h2
          exact checkTyLayoutWf_sized_aligned T prog _ sz al hlay h3
        | PatternedInt _ =>
          obtain ⟨_, hbot, _⟩ := wf_bind_ok _ _ _ h2; cases hbot
      | _ => obtain ⟨_, hbot, _⟩ := wf_bind_ok _ _ _ h2; cases hbot
    | _ => obtain ⟨_, hbot, _⟩ := wf_bind_ok _ _ _ h2; cases hbot
  | Tuple sized_fields head unsized =>
    unfold Ty.checkWf at hwf'
    obtain ⟨_, _, h1⟩ := wf_bind_ok _ _ _ hwf'
    obtain ⟨_, _, h2⟩ := wf_bind_ok _ _ _ h1
    obtain ⟨_, _, h3⟩ := wf_bind_ok _ _ _ h2
    obtain ⟨_, _, h4⟩ := wf_bind_ok _ _ _ h3
    dsimp only at h4
    split at h4
    · obtain ⟨_, _, h5⟩ := wf_bind_ok _ _ _ h4
      exact checkTyLayoutWf_sized_aligned T prog _ sz al hlay h5
    · exact checkTyLayoutWf_sized_aligned T prog _ sz al hlay h4
  | Array elem count =>
    unfold Ty.checkWf at hwf'
    obtain ⟨_, _, h1⟩ := wf_bind_ok _ _ _ hwf'
    obtain ⟨_, _, h2⟩ := wf_bind_ok _ _ _ h1
    dsimp only at h2
    cases hel : elem.layout? T with
    | none => rw [hel] at h2; cases h2
    | some lay =>
      rw [hel] at h2
      cases lay with
      | Sized _ _ =>
        obtain ⟨_, _, h3⟩ := wf_bind_ok _ _ _ h2
        exact checkTyLayoutWf_sized_aligned T prog _ sz al hlay h3
      | _ => obtain ⟨_, hbot, _⟩ := wf_bind_ok _ _ _ h2; cases hbot
  | Slice _ =>
    unfold Ty.layout? at hlay
    cases hs : Ty.layout? T _ <;> rw [hs] at hlay
    · cases hlay
    · rename_i l; cases l <;> cases hlay
  | Union _ _ _ _ =>
    unfold Ty.checkWf at hwf'
    obtain ⟨_, _, h1⟩ := wf_bind_ok _ _ _ hwf'
    obtain ⟨_, _, h2⟩ := wf_bind_ok _ _ _ h1
    obtain ⟨_, _, h3⟩ := wf_bind_ok _ _ _ h2
    exact checkTyLayoutWf_sized_aligned T prog _ sz al hlay h3
  | Enum _ _ _ _ _ =>
    unfold Ty.checkWf at hwf'
    obtain ⟨_, _, h1⟩ := wf_bind_ok _ _ _ hwf'
    obtain ⟨_, _, h2⟩ := wf_bind_ok _ _ _ h1
    obtain ⟨_, _, h3⟩ := wf_bind_ok _ _ _ h2
    obtain ⟨_, _, h4⟩ := wf_bind_ok _ _ _ h3
    obtain ⟨_, _, h5⟩ := wf_bind_ok _ _ _ h4
    exact checkTyLayoutWf_sized_aligned T prog _ sz al hlay h5
  | TraitObject _ => unfold Ty.layout? at hlay; cases hlay

end PlaceHelpers

section MetaAndDFrac

/-- Persistent metadata & alignment witness shared by `place_pts_raw`, `place_pts_uninit`, and `place_pts`. -/
def place_meta (T : Type) [Target T] {GF : BundledGFunctors} [G : BasicMemGS T GF]
    (p : Place (BasicProvenance Unit)) (ty : Ty) (id : AllocId) (off : Offset) : IProp GF :=
  iprop(∃ kind, ∃ base_addr, ∃ alloc_sz, ∃ alloc_al, ∃ size, ∃ align,
    ⌜p.aligned = true ∧
      p.ptr.thin_pointer.provenance = some (id, ()) ∧
      off.bytes = p.ptr.thin_pointer.addr - base_addr ∧
      ty.layout? T = some (.Sized size align) ∧
      ty.layout T = .ret (.Sized size align) ∧
      align.isAligned p.ptr.thin_pointer.addr = true⌝ ∗
    alloc_info (T := T) id kind base_addr alloc_sz alloc_al)

instance place_meta_persistent (T : Type) [Target T] {GF : BundledGFunctors} [G : BasicMemGS T GF]
    (p : Place (BasicProvenance Unit)) (ty : Ty) (id : AllocId) (off : Offset) :
    Persistent (PROP := IProp GF) (place_meta T p ty id off) := by
  unfold place_meta; infer_instance

instance place_meta_timeless (T : Type) [Target T] {GF : BundledGFunctors} [G : BasicMemGS T GF]
    (p : Place (BasicProvenance Unit)) (ty : Ty) (id : AllocId) (off : Offset) :
    Timeless (PROP := IProp GF) (place_meta T p ty id off) := by
  unfold place_meta; infer_instance

theorem place_meta_agree (T : Type) [Target T] {GF : BundledGFunctors} [G : BasicMemGS T GF]
    (p : Place (BasicProvenance Unit)) (ty : Ty) (id1 id2 : AllocId) (off1 off2 : Offset) :
    ⊢@{IProp GF} place_meta T p ty id1 off1 -∗ place_meta T p ty id2 off2 -∗
      ⌜id1 = id2 ∧ off1 = off2⌝ := by
  unfold place_meta
  iintro ⟨%k1, %ba1, %asz1, %aal1, %sz1, %al1, %hp1, #Hi1⟩
    ⟨%k2, %ba2, %asz2, %aal2, %sz2, %al2, %hp2, #Hi2⟩
  have hid : id1 = id2 := by
    have h1 := hp1.2.1; have h2 := hp2.2.1; rw [h1] at h2; cases h2; rfl
  subst hid
  ihave %hieq := alloc_info_agree (T := T) id1 k1 k2 ba1 ba2 asz1 asz2 aal1 aal2 $$ Hi1 Hi2
  obtain ⟨_, hba, _, _⟩ := hieq
  subst hba
  have hoff : off1 = off2 := by
    have h1 : off1.bytes = p.ptr.thin_pointer.addr - ba1 := hp1.2.2.1
    have h2 : off2.bytes = p.ptr.thin_pointer.addr - ba1 := hp2.2.2.1
    cases off1 with | mk r1 => cases off2 with | mk r2 =>
    change (r1 : Int) = p.ptr.thin_pointer.addr - ba1 at h1
    change (r2 : Int) = p.ptr.thin_pointer.addr - ba1 at h2
    congr; omega
  ipureintro; exact ⟨rfl, hoff⟩

theorem place_meta_shift (T : Type) [Target T] {GF : BundledGFunctors} [G : BasicMemGS T GF]
    (p : Place (BasicProvenance Unit)) (ty1 ty2 : Ty) (id : AllocId) (off delta : Offset)
    (sz2 : Size) (al2 : Align)
    (hlay2 : ty2.layout? T = some (.Sized sz2 al2))
    (hal2 : al2.isAligned (p.ptr.thin_pointer.addr + delta.bytes) = true) :
    place_meta T p ty1 id off ⊢@{IProp GF}
      place_meta T (placeOffset p delta) ty2 id ⟨off.bytesNat + delta.bytesNat⟩ := by
  unfold place_meta
  iintro ⟨%kind, %ba, %asz, %aal, %sz1, %al1, %hp, #Hi⟩
  iexists kind, ba, asz, aal, sz2, al2
  isplitr
  · ipureintro
    refine ⟨hp.1, hp.2.1, ?_, hlay2, Ty.layout_eq_ret_of_layout? T ty2 (.Sized sz2 al2) hlay2, hal2⟩
    simp only [placeOffset_addr, Size.bytes, Size.bytesNat]
    have h1 : off.bytes = p.ptr.thin_pointer.addr - ba := hp.2.2.1
    change (off.raw : Int) = p.ptr.thin_pointer.addr - ba at h1
    change ((off.raw + delta.raw : Nat) : Int) = p.ptr.thin_pointer.addr + (delta.raw : Int) - ba
    omega
  · iexact Hi

theorem place_meta_layout_size (T : Type) [Target T] {GF : BundledGFunctors} [G : BasicMemGS T GF]
    (p : Place (BasicProvenance Unit)) (ty : Ty) (id : AllocId) (off : Offset) :
    place_meta T p ty id off ⊢@{IProp GF}
      (∃ sz al, ⌜ty.layout? T = some (.Sized sz al) ∧ al.isAligned p.ptr.thin_pointer.addr = true⌝) ∗
      place_meta T p ty id off := by
  unfold place_meta
  iintro ⟨%kind, %ba, %asz, %aal, %sz, %al, %hp, #Hi⟩
  isplitr
  · iexists sz, al; ipureintro; exact ⟨hp.2.2.2.1, hp.2.2.2.2.2⟩
  · iexists kind, ba, asz, aal, sz, al
    isplitr; · ipureintro; exact hp
    iexact Hi

theorem place_pts_raw_iff_meta (T : Type) [Target T] {GF : BundledGFunctors} [G : BasicMemGS T GF]
    (env : GlobalEnv (BasicMem T)) (p : Place (BasicProvenance Unit)) (dq : DFrac)
    (bs : SpecList (AbstractByte (BasicProvenance Unit))) (ty : Ty) :
    place_pts_raw T env p dq bs ty ⊣⊢@{IProp GF}
      ∃ id, ∃ off, ∃ sz, ∃ al,
        ⌜ty.layout? T = some (.Sized sz al) ∧ bs.length = sz.bytesNat⌝ ∗
        place_meta T p ty id off ∗ alloc_slice_pts (T := T) id off dq bs := by
  unfold place_pts_raw place_meta
  isplit
  · iintro ⟨%id, %kind, %ba, %asz, %aal, %off, %sz, %al, %hp, #Hi, Hsl⟩
    iexists id, off, sz, al
    isplitr; · ipureintro; exact ⟨hp.2.2.2.1, hp.2.2.2.2.2.2⟩
    isplitr
    · iexists kind, ba, asz, aal, sz, al
      isplitr; · ipureintro; exact ⟨hp.1, hp.2.1, hp.2.2.1, hp.2.2.2.1, hp.2.2.2.2.1, hp.2.2.2.2.2.1⟩
      iexact Hi
    · iexact Hsl
  · iintro ⟨%id, %off, %sz, %al, ⟨%hlay, %hlen⟩, ⟨%kind, %ba, %asz, %aal, %sz', %al', %hp, #Hi⟩, Hsl⟩
    rw [hlay] at hp
    have heq := hp.2.2.2.1
    cases heq
    iexists id, kind, ba, asz, aal, off, sz, al
    isplitr; · ipureintro; exact ⟨hp.1, hp.2.1, hp.2.2.1, hlay, hp.2.2.2.2.1, hp.2.2.2.2.2, hlen⟩
    isplitr; · iexact Hi
    iexact Hsl

instance place_pts_raw_timeless (T : Type) [Target T] {GF : BundledGFunctors} [G : BasicMemGS T GF]
    (env : GlobalEnv (BasicMem T)) (p : Place (BasicProvenance Unit)) (dq : DFrac)
    (bs : SpecList (AbstractByte (BasicProvenance Unit))) (ty : Ty) :
    Timeless (PROP := IProp GF) (place_pts_raw T env p dq bs ty) := by
  unfold place_pts_raw; infer_instance

instance place_pts_raw_persistent (T : Type) [Target T] {GF : BundledGFunctors} [G : BasicMemGS T GF]
    (env : GlobalEnv (BasicMem T)) (p : Place (BasicProvenance Unit))
    (bs : SpecList (AbstractByte (BasicProvenance Unit))) (ty : Ty) :
    Persistent (PROP := IProp GF) (place_pts_raw T env p .discard bs ty) := by
  unfold place_pts_raw; infer_instance

instance place_pts_uninit_timeless (T : Type) [Target T] {GF : BundledGFunctors} [G : BasicMemGS T GF]
    (env : GlobalEnv (BasicMem T)) (p : Place (BasicProvenance Unit)) (dq : DFrac) (ty : Ty) :
    Timeless (PROP := IProp GF) (place_pts_uninit T env p dq ty) := by
  unfold place_pts_uninit; infer_instance

instance place_pts_uninit_persistent (T : Type) [Target T] {GF : BundledGFunctors} [G : BasicMemGS T GF]
    (env : GlobalEnv (BasicMem T)) (p : Place (BasicProvenance Unit)) (ty : Ty) :
    Persistent (PROP := IProp GF) (place_pts_uninit T env p .discard ty) := by
  unfold place_pts_uninit; infer_instance

instance place_pts_timeless (T : Type) [Target T] {GF : BundledGFunctors} [G : BasicMemGS T GF]
    (env : GlobalEnv (BasicMem T)) (p : Place (BasicProvenance Unit)) (dq : DFrac)
    (v : Value (BasicProvenance Unit)) (ty : Ty) :
    Timeless (PROP := IProp GF) (place_pts T env p dq v ty) := by
  unfold place_pts; infer_instance

instance place_pts_persistent (T : Type) [Target T] {GF : BundledGFunctors} [G : BasicMemGS T GF]
    (env : GlobalEnv (BasicMem T)) (p : Place (BasicProvenance Unit))
    (v : Value (BasicProvenance Unit)) (ty : Ty) :
    Persistent (PROP := IProp GF) (place_pts T env p .discard v ty) := by
  unfold place_pts; infer_instance

theorem place_pts_raw_combine (T : Type) [Target T] {GF : BundledGFunctors} [G : BasicMemGS T GF]
    (env : GlobalEnv (BasicMem T)) (p : Place (BasicProvenance Unit)) (dq1 dq2 : DFrac)
    (bs1 bs2 : SpecList (AbstractByte (BasicProvenance Unit))) (ty : Ty) :
    ⊢@{IProp GF} place_pts_raw T env p dq1 bs1 ty -∗ place_pts_raw T env p dq2 bs2 ty -∗
      place_pts_raw T env p (dq1 • dq2) bs1 ty ∗ ⌜bs1 = bs2⌝ := by
  iintro H1 H2
  icases (place_pts_raw_iff_meta T env p dq1 bs1 ty).mp $$ H1 with
    ⟨%id1, %off1, %sz1, %al1, ⟨%hlay1, %hlen1⟩, #Hm1, Hsl1⟩
  icases (place_pts_raw_iff_meta T env p dq2 bs2 ty).mp $$ H2 with
    ⟨%id2, %off2, %sz2, %al2, ⟨%hlay2, %hlen2⟩, #Hm2, Hsl2⟩
  ihave %heq := place_meta_agree T p ty id1 id2 off1 off2 $$ Hm1 Hm2
  obtain ⟨rfl, rfl⟩ := heq
  rw [hlay1] at hlay2; cases hlay2
  have hlen : bs1.length = bs2.length := hlen1.trans hlen2.symm
  ihave ⟨Hsl, %hbs⟩ := alloc_slice_pts_combine (T := T) id1 off1 dq1 dq2 bs1 bs2 hlen $$ Hsl1 Hsl2
  isplitl [Hsl]
  · iapply (place_pts_raw_iff_meta T env p (dq1 • dq2) bs1 ty).mpr
    iexists id1, off1, sz1, al1
    isplitr; · ipureintro; exact ⟨hlay1, hlen1⟩
    isplitr; · iexact Hm1
    iexact Hsl
  · ipureintro; exact hbs

theorem place_pts_raw_combine_eq (T : Type) [Target T] {GF : BundledGFunctors} [G : BasicMemGS T GF]
    (env : GlobalEnv (BasicMem T)) (p : Place (BasicProvenance Unit)) (dq1 dq2 : DFrac)
    (bs : SpecList (AbstractByte (BasicProvenance Unit))) (ty : Ty) :
    ⊢@{IProp GF} place_pts_raw T env p dq1 bs ty -∗ place_pts_raw T env p dq2 bs ty -∗
      place_pts_raw T env p (dq1 • dq2) bs ty := by
  iintro H1 H2
  ihave ⟨H, _⟩ := place_pts_raw_combine T env p dq1 dq2 bs bs ty $$ H1 H2
  iexact H

theorem place_pts_raw_to_uninit (T : Type) [Target T] {GF : BundledGFunctors} [G : BasicMemGS T GF]
    (env : GlobalEnv (BasicMem T)) (p : Place (BasicProvenance Unit)) (dq : DFrac)
    (bs : SpecList (AbstractByte (BasicProvenance Unit))) (ty : Ty) :
    place_pts_raw T env p dq bs ty ⊢@{IProp GF} place_pts_uninit T env p dq ty := by
  unfold place_pts_uninit
  iintro H; iexists bs; iexact H

theorem place_pts_to_uninit (T : Type) [Target T] {GF : BundledGFunctors} [G : BasicMemGS T GF]
    (env : GlobalEnv (BasicMem T)) (p : Place (BasicProvenance Unit)) (dq : DFrac)
    (v : Value (BasicProvenance Unit)) (ty : Ty) :
    place_pts T env p dq v ty ⊢@{IProp GF} place_pts_uninit T env p dq ty := by
  unfold place_pts place_pts_uninit
  iintro ⟨%bs, _, Hraw, _⟩
  iexists bs; iexact Hraw

theorem place_pts_uninit_split (T : Type) [Target T] {GF : BundledGFunctors} [G : BasicMemGS T GF]
    (env : GlobalEnv (BasicMem T)) (p : Place (BasicProvenance Unit)) (q1 q2 : Qp) (ty : Ty) :
    place_pts_uninit T env p (.own (q1 + q2)) ty ⊣⊢@{IProp GF}
      place_pts_uninit T env p (.own q1) ty ∗ place_pts_uninit T env p (.own q2) ty := by
  unfold place_pts_uninit
  isplit
  · iintro ⟨%bs, Hraw⟩
    ihave ⟨H1, H2⟩ := (place_pts_raw_split T env p q1 q2 bs ty).mp $$ Hraw
    isplitl [H1]
    · iexists bs; iexact H1
    · iexists bs; iexact H2
  · iintro ⟨⟨%bs1, H1⟩, ⟨%bs2, H2⟩⟩
    ihave ⟨H, %hbs⟩ := place_pts_raw_combine T env p (.own q1) (.own q2) bs1 bs2 ty $$ H1 H2
    iexists bs1
    have hdq : DFrac.own q1 • DFrac.own q2 = DFrac.own (q1 + q2) := rfl
    rw [← hdq]
    iexact H

theorem place_pts_uninit_combine (T : Type) [Target T] {GF : BundledGFunctors} [G : BasicMemGS T GF]
    (env : GlobalEnv (BasicMem T)) (p : Place (BasicProvenance Unit)) (dq1 dq2 : DFrac) (ty : Ty) :
    ⊢@{IProp GF} place_pts_uninit T env p dq1 ty -∗ place_pts_uninit T env p dq2 ty -∗
      place_pts_uninit T env p (dq1 • dq2) ty := by
  unfold place_pts_uninit
  iintro ⟨%bs1, H1⟩ ⟨%bs2, H2⟩
  ihave ⟨H, _⟩ := place_pts_raw_combine T env p dq1 dq2 bs1 bs2 ty $$ H1 H2
  iexists bs1; iexact H

theorem place_pts_uninit_persist (T : Type) [Target T] {GF : BundledGFunctors} [G : BasicMemGS T GF]
    (env : GlobalEnv (BasicMem T)) (p : Place (BasicProvenance Unit)) (dq : DFrac) (ty : Ty) :
    ⊢@{IProp GF} place_pts_uninit T env p dq ty ==∗ place_pts_uninit T env p .discard ty := by
  unfold place_pts_uninit
  iintro ⟨%bs, Hraw⟩
  imod place_pts_raw_persist T env p dq bs ty $$ Hraw with Hraw'
  imodintro; iexists bs; iexact Hraw'

theorem place_pts_uninit_dup_dfrac (T : Type) [Target T] {GF : BundledGFunctors} [G : BasicMemGS T GF]
    (env : GlobalEnv (BasicMem T)) (p : Place (BasicProvenance Unit)) (dq : DFrac) (ty : Ty) :
    ⊢@{IProp GF} place_pts_uninit T env p dq ty -∗
      ∃ dq1, ∃ dq2, place_pts_uninit T env p dq1 ty ∗ place_pts_uninit T env p dq2 ty := by
  unfold place_pts_uninit
  iintro ⟨%bs, Hraw⟩
  icases (place_pts_raw_iff_meta T env p dq bs ty).mp $$ Hraw with
    ⟨%id, %off, %sz, %al, %hp, #Hm, Hsl⟩
  icases alloc_slice_pts_dup_dfrac (T := T) id off dq bs $$ Hsl with ⟨%dq1, %dq2, Hsl1, Hsl2⟩
  iexists dq1, dq2
  isplitl [Hsl1]
  · iexists bs
    iapply (place_pts_raw_iff_meta T env p dq1 bs ty).mpr
    iexists id, off, sz, al; isplitr; · ipureintro; exact hp
    isplitr; · iexact Hm
    iexact Hsl1
  · iexists bs
    iapply (place_pts_raw_iff_meta T env p dq2 bs ty).mpr
    iexists id, off, sz, al; isplitr; · ipureintro; exact hp
    isplitr; · iexact Hm
    iexact Hsl2

theorem place_pts_combine_same (T : Type) [Target T] {GF : BundledGFunctors} [G : BasicMemGS T GF]
    (env : GlobalEnv (BasicMem T)) (p : Place (BasicProvenance Unit)) (dq1 dq2 : DFrac)
    (v : Value (BasicProvenance Unit)) (ty : Ty) :
    ⊢@{IProp GF} place_pts T env p dq1 v ty -∗ place_pts T env p dq2 v ty -∗
      place_pts T env p (dq1 • dq2) v ty := by
  unfold place_pts
  iintro ⟨%bs1, %henc1, H1, Hv1⟩ ⟨%bs2, %henc2, H2, _⟩
  have hbs : bs1 = bs2 := by rw [henc1] at henc2; exact ITree.ret.inj henc2
  subst hbs
  ihave H := place_pts_raw_combine_eq T env p dq1 dq2 bs1 ty $$ H1 H2
  iexists bs1
  isplitr; · ipureintro; exact henc1
  isplitl [H]; · iexact H
  iexact Hv1

theorem place_pts_combine (T : Type) [Target T] {GF : BundledGFunctors} [G : BasicMemGS T GF]
    (env : GlobalEnv (BasicMem T)) (p : Place (BasicProvenance Unit)) (dq1 dq2 : DFrac)
    (v1 v2 : Value (BasicProvenance Unit)) (ty : Ty) (hwf : ty.Wf T env.prog) :
    ⊢@{IProp GF} place_pts T env p dq1 v1 ty -∗ place_pts T env p dq2 v2 ty -∗
      place_pts T env p (dq1 • dq2) v1 ty ∗ ⌜v1 = v2⌝ := by
  iintro H1 H2
  icases place_pts_decode T env p dq1 v1 ty hwf $$ H1 with ⟨%bs1, ⟨%henc1, %hdec1⟩, Hraw1, Hv1⟩
  icases place_pts_decode T env p dq2 v2 ty hwf $$ H2 with ⟨%bs2, ⟨%henc2, %hdec2⟩, Hraw2, _⟩
  ihave ⟨Hraw, %hbs⟩ := place_pts_raw_combine T env p dq1 dq2 bs1 bs2 ty $$ Hraw1 Hraw2
  have hv : v1 = v2 := by
    subst hbs; rw [hdec1] at hdec2; injection hdec2 with hsome; exact Option.some.inj hsome
  isplitl [Hraw Hv1]
  · unfold place_pts; iexists bs1
    isplitr; · ipureintro; exact henc1
    isplitl [Hraw]; · iexact Hraw
    iexact Hv1
  · ipureintro; exact hv

theorem place_pts_split_iff (T : Type) [Target T] {GF : BundledGFunctors} [G : BasicMemGS T GF]
    (env : GlobalEnv (BasicMem T)) (p : Place (BasicProvenance Unit)) (q1 q2 : Qp)
    (v : Value (BasicProvenance Unit)) (ty : Ty) :
    place_pts T env p (.own (q1 + q2)) v ty ⊣⊢@{IProp GF}
      place_pts T env p (.own q1) v ty ∗ place_pts T env p (.own q2) v ty := by
  isplit
  · exact place_pts_split T env p q1 q2 v ty
  · iintro ⟨H1, H2⟩
    have hdq : DFrac.own q1 • DFrac.own q2 = DFrac.own (q1 + q2) := rfl
    rw [← hdq]
    iapply place_pts_combine_same $$ H1 H2

theorem place_pts_persist (T : Type) [Target T] {GF : BundledGFunctors} [G : BasicMemGS T GF]
    (env : GlobalEnv (BasicMem T)) (p : Place (BasicProvenance Unit)) (dq : DFrac)
    (v : Value (BasicProvenance Unit)) (ty : Ty) :
    ⊢@{IProp GF} place_pts T env p dq v ty ==∗ place_pts T env p .discard v ty := by
  unfold place_pts
  iintro ⟨%bs, %henc, Hraw, Hv⟩
  imod place_pts_raw_persist T env p dq bs ty $$ Hraw with Hraw'
  imodintro
  iexists bs; isplitr; · ipureintro; exact henc
  isplitl [Hraw']; · iexact Hraw'
  iexact Hv

theorem place_pts_dup_dfrac (T : Type) [Target T] {GF : BundledGFunctors} [G : BasicMemGS T GF]
    (env : GlobalEnv (BasicMem T)) (p : Place (BasicProvenance Unit)) (dq : DFrac)
    (v : Value (BasicProvenance Unit)) (ty : Ty) :
    ⊢@{IProp GF} place_pts T env p dq v ty -∗
      ∃ dq1, ∃ dq2, place_pts T env p dq1 v ty ∗ place_pts T env p dq2 v ty := by
  unfold place_pts
  iintro ⟨%bs, %henc, Hraw, Hv⟩
  icases (place_pts_raw_iff_meta T env p dq bs ty).mp $$ Hraw with
    ⟨%id, %off, %sz, %al, %hp, #Hm, Hsl⟩
  icases alloc_slice_pts_dup_dfrac (T := T) id off dq bs $$ Hsl with ⟨%dq1, %dq2, Hsl1, Hsl2⟩
  icases val_valid_dup T env v ty $$ Hv with ⟨Hv1, Hv2⟩
  iexists dq1, dq2
  isplitl [Hsl1 Hv1]
  · iexists bs; isplitr; · ipureintro; exact henc
    isplitl [Hsl1]
    · iapply (place_pts_raw_iff_meta T env p dq1 bs ty).mpr
      iexists id, off, sz, al; isplitr; · ipureintro; exact hp
      isplitr; · iexact Hm
      iexact Hsl1
    · iexact Hv1
  · iexists bs; isplitr; · ipureintro; exact henc
    isplitl [Hsl2]
    · iapply (place_pts_raw_iff_meta T env p dq2 bs ty).mpr
      iexists id, off, sz, al; isplitr; · ipureintro; exact hp
      isplitr; · iexact Hm
      iexact Hsl2
    · iexact Hv2

/-! ### Zero-Sized Types (ZST) -/

theorem place_pts_raw_zst (T : Type) [Target T] {GF : BundledGFunctors} [G : BasicMemGS T GF]
    (env : GlobalEnv (BasicMem T)) (p : Place (BasicProvenance Unit)) (dq : DFrac)
    (bs : SpecList (AbstractByte (BasicProvenance Unit))) (ty : Ty) (al : Align)
    (hlay : ty.layout? T = some (.Sized Size.ZERO al)) :
    place_pts_raw T env p dq bs ty ⊣⊢@{IProp GF}
      ⌜bs = []⌝ ∗ ∃ id, ∃ off, place_meta T p ty id off := by
  isplit
  · iintro Hraw
    icases (place_pts_raw_iff_meta T env p dq bs ty).mp $$ Hraw with
      ⟨%id, %off, %sz, %al', ⟨%hl, %hlen⟩, #Hm, _⟩
    rw [hlay] at hl; cases hl
    have hbs : bs = [] := List.length_eq_zero_iff.mp hlen
    isplitr; · ipureintro; exact hbs
    iexists id, off; iexact Hm
  · iintro ⟨%hbs, %id, %off, #Hm⟩
    subst hbs
    iapply (place_pts_raw_iff_meta T env p dq [] ty).mpr
    iexists id, off, Size.ZERO, al
    isplitr; · ipureintro; exact ⟨hlay, rfl⟩
    isplitr; · iexact Hm
    unfold alloc_slice_pts; itrivial

theorem place_pts_uninit_zst (T : Type) [Target T] {GF : BundledGFunctors} [G : BasicMemGS T GF]
    (env : GlobalEnv (BasicMem T)) (p : Place (BasicProvenance Unit)) (dq : DFrac)
    (ty : Ty) (al : Align) (hlay : ty.layout? T = some (.Sized Size.ZERO al)) :
    place_pts_uninit T env p dq ty ⊣⊢@{IProp GF}
      ∃ id, ∃ off, place_meta T p ty id off := by
  unfold place_pts_uninit
  isplit
  · iintro ⟨%bs, Hraw⟩
    icases (place_pts_raw_zst T env p dq bs ty al hlay).mp $$ Hraw with ⟨_, H⟩
    iexact H
  · iintro H
    iexists []
    iapply (place_pts_raw_zst T env p dq [] ty al hlay).mpr
    isplitr; · ipureintro; rfl
    iexact H

theorem place_pts_zst (T : Type) [Target T] {GF : BundledGFunctors} [G : BasicMemGS T GF]
    (env : GlobalEnv (BasicMem T)) (p : Place (BasicProvenance Unit)) (dq : DFrac)
    (v : Value (BasicProvenance Unit)) (ty : Ty) (al : Align)
    (hlay : ty.layout? T = some (.Sized Size.ZERO al)) :
    place_pts T env p dq v ty ⊣⊢@{IProp GF}
      ⌜ty.encode T v = .ret []⌝ ∗ (∃ id, ∃ off, place_meta T p ty id off) ∗ val_valid T env v ty := by
  unfold place_pts
  isplit
  · iintro ⟨%bs, %henc, Hraw, Hv⟩
    icases (place_pts_raw_zst T env p dq bs ty al hlay).mp $$ Hraw with ⟨%hbs, Hm⟩
    subst hbs
    isplitr; · ipureintro; exact henc
    isplitl [Hm]; · iexact Hm
    iexact Hv
  · iintro ⟨%henc, Hm, Hv⟩
    iexists []
    isplitr; · ipureintro; exact henc
    isplitl [Hm]
    · iapply (place_pts_raw_zst T env p dq [] ty al hlay).mpr
      isplitr; · ipureintro; rfl
      iexact Hm
    · iexact Hv

theorem place_pts_uninit_zst_change_dfrac (T : Type) [Target T] {GF : BundledGFunctors} [G : BasicMemGS T GF]
    (env : GlobalEnv (BasicMem T)) (p : Place (BasicProvenance Unit)) (dq1 dq2 : DFrac)
    (ty : Ty) (al : Align) (hlay : ty.layout? T = some (.Sized Size.ZERO al)) :
    place_pts_uninit T env p dq1 ty ⊢@{IProp GF} place_pts_uninit T env p dq2 ty := by
  refine (place_pts_uninit_zst T env p dq1 ty al hlay).1.trans ?_
  exact (place_pts_uninit_zst T env p dq2 ty al hlay).2

theorem place_pts_zst_change_dfrac (T : Type) [Target T] {GF : BundledGFunctors} [G : BasicMemGS T GF]
    (env : GlobalEnv (BasicMem T)) (p : Place (BasicProvenance Unit)) (dq1 dq2 : DFrac)
    (v : Value (BasicProvenance Unit)) (ty : Ty) (al : Align)
    (hlay : ty.layout? T = some (.Sized Size.ZERO al)) :
    place_pts T env p dq1 v ty ⊢@{IProp GF} place_pts T env p dq2 v ty := by
  refine (place_pts_zst T env p dq1 v ty al hlay).1.trans ?_
  exact (place_pts_zst T env p dq2 v ty al hlay).2

theorem place_pts_uninit_zst_dup (T : Type) [Target T] {GF : BundledGFunctors} [G : BasicMemGS T GF]
    (env : GlobalEnv (BasicMem T)) (p : Place (BasicProvenance Unit)) (dq1 dq2 dq3 : DFrac)
    (ty : Ty) (al : Align) (hlay : ty.layout? T = some (.Sized Size.ZERO al)) :
    place_pts_uninit T env p dq1 ty ⊢@{IProp GF}
      place_pts_uninit T env p dq2 ty ∗ place_pts_uninit T env p dq3 ty := by
  iintro H
  icases (place_pts_uninit_zst T env p dq1 ty al hlay).mp $$ H with ⟨%id, %off, #Hm⟩
  isplitr
  · iapply (place_pts_uninit_zst T env p dq2 ty al hlay).mpr; iexists id, off; iexact Hm
  · iapply (place_pts_uninit_zst T env p dq3 ty al hlay).mpr; iexists id, off; iexact Hm

theorem place_pts_zst_dup (T : Type) [Target T] {GF : BundledGFunctors} [G : BasicMemGS T GF]
    (env : GlobalEnv (BasicMem T)) (p : Place (BasicProvenance Unit)) (dq1 dq2 dq3 : DFrac)
    (v : Value (BasicProvenance Unit)) (ty : Ty) (al : Align)
    (hlay : ty.layout? T = some (.Sized Size.ZERO al)) :
    place_pts T env p dq1 v ty ⊢@{IProp GF}
      place_pts T env p dq2 v ty ∗ place_pts T env p dq3 v ty := by
  iintro H
  icases (place_pts_zst T env p dq1 v ty al hlay).mp $$ H with ⟨%henc, #Hm, Hv⟩
  icases val_valid_dup T env v ty $$ Hv with ⟨Hv1, Hv2⟩
  isplitl [Hv1]
  · iapply (place_pts_zst T env p dq2 v ty al hlay).mpr
    isplitr; · ipureintro; exact henc
    isplitr; · iexact Hm
    iexact Hv1
  · iapply (place_pts_zst T env p dq3 v ty al hlay).mpr
    isplitr; · ipureintro; exact henc
    isplitr; · iexact Hm
    iexact Hv2

theorem place_pts_unit (T : Type) [Target T] {GF : BundledGFunctors} [G : BasicMemGS T GF]
    (env : GlobalEnv (BasicMem T)) (p : Place (BasicProvenance Unit)) (dq1 dq2 : DFrac) :
    place_pts_uninit T env p dq1 unitTy ⊣⊢@{IProp GF} place_pts T env p dq2 unitValue unitTy := by
  have hlay : unitTy.layout? T = some (.Sized Size.ZERO Align.ONE) := by
    unfold unitTy Ty.layout? TupleHeadLayout.headSizeAndAlign Size.alignTo
    simp [Size.ZERO, Align.ONE, Align.bytesNat]
  have henc : unitTy.encode T (unitValue : Value (BasicProvenance Unit)) = .ret [] := by
    unfold unitTy unitValue Ty.encode Ty.encodeTupleFields
    simp [TupleHeadLayout.headSizeAndAlign, Size.alignTo, Size.ZERO, Align.ONE, Align.bytesNat,
      Size.bytesNat, SpecList.len, assertM, Pure.pure, bind]
    rfl
  isplit
  · iintro H
    icases (place_pts_uninit_zst T env p dq1 unitTy Align.ONE hlay).mp $$ H with Hm
    iapply (place_pts_zst T env p dq2 unitValue unitTy Align.ONE hlay).mpr
    isplitr; · ipureintro; exact henc
    isplitl [Hm]; · iexact Hm
    unfold unitTy unitValue val_valid tuple_fields_valid SpecList.len
    isplitr; · ipureintro; rfl
    itrivial
  · iintro H
    icases (place_pts_zst T env p dq2 unitValue unitTy Align.ONE hlay).mp $$ H with ⟨_, Hm, _⟩
    iapply (place_pts_uninit_zst T env p dq1 unitTy Align.ONE hlay).mpr
    iexact Hm

end MetaAndDFrac

section IntervalSliceAlgebra

/-- Extract `[s, s + len)` from a list via `drop` and `take`. -/
@[inline] def subsliceBytes {α : Type _} (bs : List α) (s len : Nat) : List α :=
  (bs.drop s).take len

@[simp] theorem subsliceBytes_length {α : Type _} (bs : List α) (s len : Nat)
    (hle : s + len ≤ bs.length) :
    (subsliceBytes bs s len).length = len := by
  simp only [subsliceBytes, List.length_take, List.length_drop]
  omega

theorem subsliceBytes_getElem {α : Type _} (bs : List α) (s len k : Nat)
    (hk : k < (subsliceBytes bs s len).length) :
    (subsliceBytes bs s len)[k] = bs[s + k]'(by
      simp only [subsliceBytes, List.length_take, List.length_drop] at hk; omega) := by
  simp only [subsliceBytes, List.getElem_take, List.getElem_drop]

theorem subsliceBytes_zero_full {α : Type _} (bs : List α) :
    subsliceBytes bs 0 bs.length = bs := by
  simp [subsliceBytes]

theorem subsliceWithLengthM_eq_subsliceBytes {α : Type _} (l : List α) (s len : Nat)
    (hle : s + len ≤ l.length) :
    SpecList.subsliceWithLengthM l (Int.ofNat s) (Int.ofNat len) = ITree.ret (subsliceBytes l s len) := by
  have h1 := _root_.MiniRust.subsliceWithLengthM_eq_ret l (Int.ofNat s) (Int.ofNat len)
    (Int.natCast_nonneg s) (Int.natCast_nonneg len) (by simpa using hle)
  simpa [subsliceBytes] using h1

theorem writeSubsliceAtIndexM_getElem {α : Type _} (l src l' : List α) (s : Nat)
    (hw : SpecList.writeSubsliceAtIndexM l (Int.ofNat s) src = ITree.ret l')
    (k : Nat) (hk : k < l'.length) :
    l'[k] = if h : s ≤ k ∧ k < s + src.length then
      src[k - s]'(by omega)
    else
      l[k]'(by
        have hlen := (_root_.MiniRust.writeSubsliceAtIndexM_spec l src l' (Int.ofNat s) hw).2.2.2
        omega) := by
  have ⟨hs_nn, hbound, hspec, hlen⟩ := _root_.MiniRust.writeSubsliceAtIndexM_spec l src l' (Int.ofNat s) hw
  have hs_nat : (Int.ofNat s).toNat = s := Int.toNat_natCast s
  rw [hs_nat] at hbound hspec
  subst hspec
  have htake_len : (l.take s).length = s := List.length_take_of_le (by omega)
  have hpre_len : (l.take s ++ src).length = s + src.length := by
    rw [List.length_append, htake_len]
  by_cases h : s ≤ k ∧ k < s + src.length
  · split
    · rw [List.getElem_append_left (by rw [hpre_len]; exact h.2)]
      rw [List.getElem_append_right (by rw [htake_len]; exact h.1)]
      simp only [htake_len]
    · contradiction
  · split
    · contradiction
    · by_cases hk1 : k < s
      · rw [List.getElem_append_left (by rw [hpre_len]; omega)]
        rw [List.getElem_append_left (by rw [htake_len]; exact hk1)]
        exact List.getElem_take
      · have hk2 : s + src.length ≤ k := by omega
        rw [List.getElem_append_right (by rw [hpre_len]; exact hk2)]
        simp only [List.getElem_drop, hpre_len]
        congr 1; omega

theorem alloc_slice_pts_split_at {T : Type} {GF : BundledGFunctors} [G : BasicMemGS T GF]
    (id : AllocId) (off : Offset) (dq : DFrac) (bs : List ByteVal) (k : Nat) (hk : k ≤ bs.length) :
    (alloc_slice_pts (T := T) id off dq bs : IProp GF) ⊣⊢
      alloc_slice_pts (T := T) id off dq (bs.take k) ∗
      alloc_slice_pts (T := T) id ⟨off.bytesNat + k⟩ dq (bs.drop k) := by
  have hlen : (bs.take k).length = k := List.length_take_of_le hk
  have happ : bs.take k ++ bs.drop k = bs := List.take_append_drop k bs
  conv => lhs; rw [← happ]
  have ha := alloc_slice_pts_append (T := T) (GF := GF) id off dq (bs.take k) (bs.drop k)
  rw [hlen] at ha
  exact ha

theorem alloc_slice_pts_acc_subslice {T : Type} {GF : BundledGFunctors} [G : BasicMemGS T GF]
    (id : AllocId) (off : Offset) (dq : DFrac) (bs : List ByteVal)
    (s len : Nat) (hle : s + len ≤ bs.length) :
    (alloc_slice_pts (T := T) id off dq bs : IProp GF) ⊣⊢
      alloc_slice_pts (T := T) id ⟨off.bytesNat + s⟩ dq (subsliceBytes bs s len) ∗
      (alloc_slice_pts (T := T) id off dq (bs.take s) ∗
       alloc_slice_pts (T := T) id ⟨off.bytesNat + s + len⟩ dq (bs.drop (s + len))) := by
  have h1 := alloc_slice_pts_split_at (T := T) (GF := GF) id off dq bs s (by omega)
  have h2 := alloc_slice_pts_split_at (T := T) (GF := GF) id ⟨off.bytesNat + s⟩ dq (bs.drop s) len
    (by simp [List.length_drop]; omega)
  have hdrop : (bs.drop s).drop len = bs.drop (s + len) := by
    rw [List.drop_drop, Nat.add_comm]
  have hoff : (⟨({ raw := off.bytesNat + s } : Offset).bytesNat + len⟩ : Offset) =
      ⟨off.bytesNat + s + len⟩ := by simp [Size.bytesNat]
  rw [hdrop, hoff] at h2
  isplit
  · iintro H
    icases h1.mp $$ H with ⟨Hpre, Hrest⟩
    icases h2.mp $$ Hrest with ⟨Hsub, Hsuf⟩
    isplitl [Hsub]; · unfold subsliceBytes; iexact Hsub
    isplitl [Hpre]; · iexact Hpre
    iexact Hsuf
  · iintro ⟨Hsub, Hpre, Hsuf⟩
    ihave Hrest := h2.mpr $$ [Hsub Hsuf]
    · isplitl [Hsub]; · unfold subsliceBytes; iexact Hsub
      iexact Hsuf
    iapply h1.mpr
    isplitl [Hpre]; · iexact Hpre
    iexact Hrest

theorem alloc_slice_pts_update_subslice {T : Type} {GF : BundledGFunctors} [G : BasicMemGS T GF]
    (id : AllocId) (off : Offset) (dq : DFrac) (bs : List ByteVal)
    (s len : Nat) (hle : s + len ≤ bs.length) :
    (alloc_slice_pts (T := T) id off dq bs : IProp GF) ⊢
      alloc_slice_pts (T := T) id ⟨off.bytesNat + s⟩ dq (subsliceBytes bs s len) ∗
      (∀ new_sub : List ByteVal, ⌜new_sub.length = len⌝ -∗
        alloc_slice_pts (T := T) id ⟨off.bytesNat + s⟩ dq new_sub -∗
        alloc_slice_pts (T := T) id off dq (bs.take s ++ new_sub ++ bs.drop (s + len))) := by
  iintro H
  icases (alloc_slice_pts_acc_subslice (T := T) id off dq bs s len hle).mp $$ H with ⟨Hsub, Hpre, Hsuf⟩
  isplitl [Hsub]; · iexact Hsub
  iintro %new_sub %hlen Hnew
  have hpre_len : (bs.take s).length = s := List.length_take_of_le (by omega)
  have h1 := (alloc_slice_pts_append (T := T) (GF := GF) id ⟨off.bytesNat + s⟩ dq new_sub (bs.drop (s + len))).mpr
  have hoff1 : (⟨({ raw := off.bytesNat + s } : Offset).bytesNat + new_sub.length⟩ : Offset) =
      ⟨off.bytesNat + s + len⟩ := by simp [Size.bytesNat, hlen]
  rw [hoff1] at h1
  ihave Hmid := h1 $$ [Hnew Hsuf]
  · isplitl [Hnew]; · iexact Hnew
    iexact Hsuf
  have h2 := (alloc_slice_pts_append (T := T) (GF := GF) id off dq (bs.take s) (new_sub ++ bs.drop (s + len))).mpr
  rw [hpre_len] at h2
  have happ : bs.take s ++ new_sub ++ bs.drop (s + len) = bs.take s ++ (new_sub ++ bs.drop (s + len)) :=
    List.append_assoc _ _ _
  rw [happ]
  iapply h2
  isplitl [Hpre]; · iexact Hpre
  iexact Hmid

/-- Complement gap intervals for a sorted, pairwise-disjoint list of intervals inside `[cursor, totalSize)`. -/
def complementGapsSorted (cursor : Nat) (totalSize : Size) : List (Offset × Size) → List (Offset × Size)
  | [] => [(⟨cursor⟩, ⟨totalSize.raw - cursor⟩)]
  | (o, sz) :: rest =>
    (⟨cursor⟩, ⟨o.raw - cursor⟩) :: complementGapsSorted (o.raw + sz.raw) totalSize rest

theorem complementGapsSorted_mem_bounded (cursor : Nat) (totalSize : Size)
    (ivs : List (Offset × Size))
    (hcur : cursor ≤ totalSize.raw)
    (hstart : ∀ iv ∈ ivs, cursor ≤ iv.1.raw)
    (hb : ∀ iv ∈ ivs, iv.1.raw + iv.2.raw ≤ totalSize.raw)
    (hpw : ivs.Pairwise (fun a b => a.1.raw + a.2.raw ≤ b.1.raw)) :
    ∀ g ∈ complementGapsSorted cursor totalSize ivs,
      cursor ≤ g.1.raw ∧ g.1.raw + g.2.raw ≤ totalSize.raw ∧
      (∀ iv ∈ ivs, g.1.raw + g.2.raw ≤ iv.1.raw ∨ iv.1.raw + iv.2.raw ≤ g.1.raw) := by
  induction ivs generalizing cursor with
  | nil =>
    intro g hg
    simp only [complementGapsSorted, List.mem_singleton] at hg
    subst hg
    dsimp only
    refine ⟨Nat.le_refl _, by omega, fun _ hm => by cases hm⟩
  | cons iv rest ih =>
    rcases iv with ⟨o, sz⟩
    intro g hg
    unfold complementGapsSorted at hg
    simp only [List.mem_cons] at hg
    have ho_cur : cursor ≤ o.raw := hstart (o, sz) (by simp)
    have ho_end : o.raw + sz.raw ≤ totalSize.raw := hb (o, sz) (by simp)
    have hpw_cons := List.pairwise_cons.mp hpw
    rcases hg with rfl | hg_rest
    · refine ⟨Nat.le_refl _, by dsimp only; omega, fun iv' hiv' => ?_⟩
      simp only [List.mem_cons] at hiv'
      rcases hiv' with rfl | hiv'_rest
      · exact Or.inl (by dsimp only; omega)
      · have hle := hpw_cons.1 iv' hiv'_rest
        exact Or.inl (by dsimp only at hle ⊢; omega)
    · have ih_res := ih (o.raw + sz.raw) ho_end
        (fun iv' hiv' => hpw_cons.1 iv' hiv')
        (fun iv' hiv' => hb iv' (List.mem_cons_of_mem _ hiv'))
        hpw_cons.2 g hg_rest
      refine ⟨by omega, ih_res.2.1, fun iv' hiv' => ?_⟩
      simp only [List.mem_cons] at hiv'
      rcases hiv' with rfl | hiv'_rest
      · exact Or.inr ih_res.1
      · exact ih_res.2.2 iv' hiv'_rest

theorem complementGapsSorted_cover (cursor : Nat) (totalSize : Size)
    (ivs : List (Offset × Size))
    (hcur : cursor ≤ totalSize.raw)
    (hstart : ∀ iv ∈ ivs, cursor ≤ iv.1.raw)
    (hb : ∀ iv ∈ ivs, iv.1.raw + iv.2.raw ≤ totalSize.raw)
    (hpw : ivs.Pairwise (fun a b => a.1.raw + a.2.raw ≤ b.1.raw)) :
    ∀ k, cursor ≤ k → k < totalSize.raw →
      (∃ iv ∈ ivs, iv.1.raw ≤ k ∧ k < iv.1.raw + iv.2.raw) ∨
      (∃ g ∈ complementGapsSorted cursor totalSize ivs, g.1.raw ≤ k ∧ k < g.1.raw + g.2.raw) := by
  induction ivs generalizing cursor with
  | nil =>
    intro k hk1 hk2
    right
    exact ⟨(⟨cursor⟩, ⟨totalSize.raw - cursor⟩), by simp [complementGapsSorted], hk1, by dsimp only; omega⟩
  | cons iv rest ih =>
    rcases iv with ⟨o, sz⟩
    intro k hk1 hk2
    have ho_cur : cursor ≤ o.raw := hstart (o, sz) (by simp)
    have ho_end : o.raw + sz.raw ≤ totalSize.raw := hb (o, sz) (by simp)
    have hpw_cons := List.pairwise_cons.mp hpw
    by_cases hk_lt : k < o.raw
    · right
      exact ⟨(⟨cursor⟩, ⟨o.raw - cursor⟩), by simp [complementGapsSorted], hk1, by dsimp only; omega⟩
    · by_cases hk_in : k < o.raw + sz.raw
      · left
        exact ⟨(o, sz), by simp, by dsimp only; omega, by dsimp only; omega⟩
      · have hk_ge : o.raw + sz.raw ≤ k := by omega
        rcases ih (o.raw + sz.raw) ho_end (fun iv' hiv' => hpw_cons.1 iv' hiv')
            (fun iv' hiv' => hb iv' (List.mem_cons_of_mem _ hiv')) hpw_cons.2 k hk_ge hk2 with
          ⟨iv', hiv', hin⟩ | ⟨g, hg, hin⟩
        · exact Or.inl ⟨iv', List.mem_cons_of_mem _ hiv', hin⟩
        · exact Or.inr ⟨g, List.mem_cons_of_mem _ hg, hin⟩

private def ivKeyLe (a b : Offset × Size) : Bool :=
  decide (a.1.raw < b.1.raw ∨ (a.1.raw = b.1.raw ∧ a.2.raw ≤ b.2.raw))

private def insertInterval (x : Offset × Size) : List (Offset × Size) → List (Offset × Size)
  | [] => [x]
  | y :: ys => if ivKeyLe x y then x :: y :: ys else y :: insertInterval x ys

/-- Sort intervals lexicographically by `(offset, size)` so zero-sized intervals at an offset precede non-zero ones. -/
def sortIntervals : List (Offset × Size) → List (Offset × Size)
  | [] => []
  | x :: xs => insertInterval x (sortIntervals xs)

private theorem insertInterval_perm (x : Offset × Size) (l : List (Offset × Size)) :
    (insertInterval x l).Perm (x :: l) := by
  induction l with
  | nil => exact .refl _
  | cons y ys ih =>
    unfold insertInterval
    split
    · exact .refl _
    · exact .trans (.cons y ih) (.swap x y ys)

theorem sortIntervals_perm (ivs : List (Offset × Size)) :
    (sortIntervals ivs).Perm ivs := by
  induction ivs with
  | nil => exact .nil
  | cons x xs ih =>
    exact (insertInterval_perm x (sortIntervals xs)).trans (.cons x ih)

private theorem insertInterval_mem (x : Offset × Size) (l : List (Offset × Size)) (z : Offset × Size) :
    z ∈ insertInterval x l ↔ z = x ∨ z ∈ l :=
  (insertInterval_perm x l).mem_iff.trans List.mem_cons

private theorem insertInterval_pairwise (x : Offset × Size) (l : List (Offset × Size))
    (hl : l.Pairwise (fun a b => ivKeyLe a b = true)) :
    (insertInterval x l).Pairwise (fun a b => ivKeyLe a b = true) := by
  induction l with
  | nil => exact List.pairwise_singleton _ _
  | cons y ys ih =>
    have hl' := List.pairwise_cons.mp hl
    unfold insertInterval
    split
    · rename_i hle
      rw [List.pairwise_cons]
      refine ⟨fun z hz => ?_, hl⟩
      simp only [List.mem_cons] at hz
      rcases hz with rfl | hzys
      · exact hle
      · have h1 := of_decide_eq_true hle
        have h2 := of_decide_eq_true (hl'.1 z hzys)
        exact decide_eq_true (by omega)
    · rename_i hnle
      rw [List.pairwise_cons]
      refine ⟨fun z hz => ?_, ih hl'.2⟩
      rw [insertInterval_mem] at hz
      rcases hz with rfl | hzys
      · unfold ivKeyLe at hnle
        have h1 := of_decide_eq_false (Bool.eq_false_iff.mpr hnle)
        exact decide_eq_true (by omega)
      · exact hl'.1 z hzys

theorem sortIntervals_pairwise (ivs : List (Offset × Size))
    (hpw : ivs.Pairwise (fun a b => a.1.raw + a.2.raw ≤ b.1.raw ∨ b.1.raw + b.2.raw ≤ a.1.raw)) :
    (sortIntervals ivs).Pairwise (fun a b => a.1.raw + a.2.raw ≤ b.1.raw) := by
  have hkey : (sortIntervals ivs).Pairwise (fun a b => ivKeyLe a b = true) := by
    induction ivs with
    | nil => exact .nil
    | cons x xs ih =>
      exact insertInterval_pairwise x _ (ih (List.Pairwise.tail hpw))
  have hsym : (sortIntervals ivs).Pairwise
      (fun a b => a.1.raw + a.2.raw ≤ b.1.raw ∨ b.1.raw + b.2.raw ≤ a.1.raw) :=
    (List.Perm.pairwise_iff (fun {a b} (h : a.1.raw + a.2.raw ≤ b.1.raw ∨ b.1.raw + b.2.raw ≤ a.1.raw) =>
      h.symm) (sortIntervals_perm ivs)).mpr hpw
  clear hpw
  generalize sortIntervals ivs = l at hkey hsym ⊢
  induction l with
  | nil => exact .nil
  | cons a rest ih =>
    rw [List.pairwise_cons] at hkey hsym ⊢
    refine ⟨fun b hb => ?_, ih hkey.2 hsym.2⟩
    have hk := of_decide_eq_true (hkey.1 b hb)
    have hs := hsym.1 b hb
    omega

/-- Complement gap intervals for an arbitrary pairwise-disjoint list of intervals inside `[0, totalSize)`. -/
def complementGaps (totalSize : Size) (ivs : List (Offset × Size)) : List (Offset × Size) :=
  complementGapsSorted 0 totalSize (sortIntervals ivs)

theorem complementGaps_mem_bounded (totalSize : Size) (ivs : List (Offset × Size))
    (hb : ∀ iv ∈ ivs, iv.1.raw + iv.2.raw ≤ totalSize.raw)
    (hpw : ivs.Pairwise (fun a b => a.1.raw + a.2.raw ≤ b.1.raw ∨ b.1.raw + b.2.raw ≤ a.1.raw)) :
    ∀ g ∈ complementGaps totalSize ivs,
      g.1.raw + g.2.raw ≤ totalSize.raw ∧
      (∀ iv ∈ ivs, g.1.raw + g.2.raw ≤ iv.1.raw ∨ iv.1.raw + iv.2.raw ≤ g.1.raw) := by
  have hperm := sortIntervals_perm ivs
  have hb' : ∀ iv ∈ sortIntervals ivs, iv.1.raw + iv.2.raw ≤ totalSize.raw :=
    fun iv hiv => hb iv (hperm.mem_iff.mp hiv)
  have hpw' := sortIntervals_pairwise ivs hpw
  intro g hg
  unfold complementGaps at hg
  have hres := complementGapsSorted_mem_bounded 0 totalSize (sortIntervals ivs)
    (Nat.zero_le _) (fun _ _ => Nat.zero_le _) hb' hpw' g hg
  exact ⟨hres.2.1, fun iv hiv => hres.2.2 iv (hperm.mem_iff.mpr hiv)⟩

theorem complementGaps_cover (totalSize : Size) (ivs : List (Offset × Size))
    (hb : ∀ iv ∈ ivs, iv.1.raw + iv.2.raw ≤ totalSize.raw)
    (hpw : ivs.Pairwise (fun a b => a.1.raw + a.2.raw ≤ b.1.raw ∨ b.1.raw + b.2.raw ≤ a.1.raw)) :
    ∀ k, k < totalSize.raw →
      (∃ iv ∈ ivs, iv.1.raw ≤ k ∧ k < iv.1.raw + iv.2.raw) ∨
      (∃ g ∈ complementGaps totalSize ivs, g.1.raw ≤ k ∧ k < g.1.raw + g.2.raw) := by
  have hperm := sortIntervals_perm ivs
  have hb' : ∀ iv ∈ sortIntervals ivs, iv.1.raw + iv.2.raw ≤ totalSize.raw :=
    fun iv hiv => hb iv (hperm.mem_iff.mp hiv)
  have hpw' := sortIntervals_pairwise ivs hpw
  intro k hk
  rcases complementGapsSorted_cover 0 totalSize (sortIntervals ivs)
      (Nat.zero_le _) (fun _ _ => Nat.zero_le _) hb' hpw' k (Nat.zero_le _) hk with
    ⟨iv, hiv, hin⟩ | ⟨g, hg, hin⟩
  · exact Or.inl ⟨iv, hperm.mem_iff.mp hiv, hin⟩
  · exact Or.inr ⟨g, hg, hin⟩

private theorem alloc_slice_pts_split_sorted {T : Type} {GF : BundledGFunctors} [G : BasicMemGS T GF]
    (id : AllocId) (off : Offset) (dq : DFrac) :
    ∀ (cursor : Nat) (totalSize : Size) (ivs : List (Offset × Size)) (bs : List ByteVal),
      cursor ≤ totalSize.raw →
      (∀ iv ∈ ivs, cursor ≤ iv.1.raw) →
      (∀ iv ∈ ivs, iv.1.raw + iv.2.raw ≤ totalSize.raw) →
      ivs.Pairwise (fun a b => a.1.raw + a.2.raw ≤ b.1.raw) →
      bs.length = totalSize.raw - cursor →
      (alloc_slice_pts (T := T) id ⟨off.bytesNat + cursor⟩ dq bs : IProp GF) ⊣⊢
        ([∗list] iv ∈ ivs, alloc_slice_pts (T := T) id ⟨off.bytesNat + iv.1.bytesNat⟩ dq
          (subsliceBytes bs (iv.1.bytesNat - cursor) iv.2.bytesNat)) ∗
        ([∗list] g ∈ complementGapsSorted cursor totalSize ivs,
          alloc_slice_pts (T := T) id ⟨off.bytesNat + g.1.bytesNat⟩ dq
            (subsliceBytes bs (g.1.bytesNat - cursor) g.2.bytesNat))
  | cursor, totalSize, [], bs, hcur, _, _, _, hlen => by
    unfold complementGapsSorted
    rw [(BigSepL.bigSepL_nil (PROP := IProp GF)).to_eq,
      (BigSepL.bigSepL_singleton (PROP := IProp GF)).to_eq]
    have hsub : subsliceBytes bs (({ raw := cursor } : Offset).bytesNat - cursor)
        ({ raw := totalSize.raw - cursor } : Size).bytesNat = bs := by
      simp only [subsliceBytes, Size.bytesNat, Nat.sub_self, List.drop_zero]
      exact List.take_of_length_le (by omega)
    dsimp only
    rw [hsub]
    exact BI.emp_sep.symm
  | cursor, totalSize, (o, sz) :: rest, bs, hcur, hstart, hb, hpw, hlen => by
    have ho_cur : cursor ≤ o.raw := hstart (o, sz) (by simp)
    have ho_end : o.raw + sz.raw ≤ totalSize.raw := hb (o, sz) (by simp)
    have hpw_cons := List.pairwise_cons.mp hpw
    have hgap_len : o.raw - cursor ≤ bs.length := by omega
    have h1 := alloc_slice_pts_split_at (T := T) (GF := GF) id ⟨off.bytesNat + cursor⟩ dq bs
      (o.raw - cursor) hgap_len
    have hiv_len : sz.raw ≤ (bs.drop (o.raw - cursor)).length := by
      simp only [List.length_drop]; omega
    have h2 := alloc_slice_pts_split_at (T := T) (GF := GF) id
      ⟨({ raw := off.bytesNat + cursor } : Offset).bytesNat + (o.raw - cursor)⟩ dq
      (bs.drop (o.raw - cursor)) sz.raw hiv_len
    have hoff1 : ({ raw := ({ raw := off.bytesNat + cursor } : Offset).bytesNat + (o.raw - cursor) } : Offset) =
        ⟨off.bytesNat + o.bytesNat⟩ := by
      simp only [Size.bytesNat]; congr 1; omega
    rw [hoff1] at h1 h2
    have hoff2 : ({ raw := ({ raw := off.bytesNat + o.bytesNat } : Offset).bytesNat + sz.raw } : Offset) =
        ⟨off.bytesNat + (o.raw + sz.raw)⟩ := by
      simp only [Size.bytesNat]; congr 1; omega
    have hdrop2 : (bs.drop (o.raw - cursor)).drop sz.raw = bs.drop ((o.raw + sz.raw) - cursor) := by
      rw [List.drop_drop]; congr 1; omega
    rw [hoff2, hdrop2] at h2
    have hih := alloc_slice_pts_split_sorted (T := T) (GF := GF) id off dq (o.raw + sz.raw) totalSize rest
      (bs.drop ((o.raw + sz.raw) - cursor)) ho_end
      (fun iv hiv => hpw_cons.1 iv hiv)
      (fun iv hiv => hb iv (List.mem_cons_of_mem _ hiv))
      hpw_cons.2
      (by simp only [List.length_drop]; omega)
    have hsub_rest : ∀ iv : Offset × Size, o.raw + sz.raw ≤ iv.1.raw →
        subsliceBytes (bs.drop ((o.raw + sz.raw) - cursor)) (iv.1.bytesNat - (o.raw + sz.raw)) iv.2.bytesNat =
        subsliceBytes bs (iv.1.bytesNat - cursor) iv.2.bytesNat := by
      intro iv hiv
      simp only [subsliceBytes, List.drop_drop, Size.bytesNat]
      congr 2; omega
    have hrest_ivs : (([∗list] iv ∈ rest, alloc_slice_pts (T := T) id ⟨off.bytesNat + iv.1.bytesNat⟩ dq
          (subsliceBytes (bs.drop ((o.raw + sz.raw) - cursor)) (iv.1.bytesNat - (o.raw + sz.raw)) iv.2.bytesNat)) : IProp GF) =
        ([∗list] iv ∈ rest, alloc_slice_pts (T := T) id ⟨off.bytesNat + iv.1.bytesNat⟩ dq
          (subsliceBytes bs (iv.1.bytesNat - cursor) iv.2.bytesNat)) := by
      apply BigSepL.bigSepL_eq
      intro k iv hiv
      have hge := hpw_cons.1 iv (List.mem_of_getElem? hiv)
      rw [hsub_rest iv hge]
    have hrest_gaps : (([∗list] g ∈ complementGapsSorted (o.raw + sz.raw) totalSize rest,
          alloc_slice_pts (T := T) id ⟨off.bytesNat + g.1.bytesNat⟩ dq
            (subsliceBytes (bs.drop ((o.raw + sz.raw) - cursor)) (g.1.bytesNat - (o.raw + sz.raw)) g.2.bytesNat)) : IProp GF) =
        ([∗list] g ∈ complementGapsSorted (o.raw + sz.raw) totalSize rest,
          alloc_slice_pts (T := T) id ⟨off.bytesNat + g.1.bytesNat⟩ dq
            (subsliceBytes bs (g.1.bytesNat - cursor) g.2.bytesNat)) := by
      apply BigSepL.bigSepL_eq
      intro k g hg
      have hg_b := complementGapsSorted_mem_bounded (o.raw + sz.raw) totalSize rest ho_end
        (fun iv hiv => hpw_cons.1 iv hiv)
        (fun iv hiv => hb iv (List.mem_cons_of_mem _ hiv))
        hpw_cons.2 g (List.mem_of_getElem? hg)
      rw [hsub_rest g hg_b.1]
    rw [hrest_ivs, hrest_gaps] at hih
    unfold complementGapsSorted
    change _ ⊣⊢
      (alloc_slice_pts (T := T) id ⟨off.bytesNat + o.bytesNat⟩ dq
          (subsliceBytes bs (o.bytesNat - cursor) sz.bytesNat) ∗
        [∗list] iv ∈ rest, alloc_slice_pts (T := T) id ⟨off.bytesNat + iv.1.bytesNat⟩ dq
          (subsliceBytes bs (iv.1.bytesNat - cursor) iv.2.bytesNat)) ∗
      (alloc_slice_pts (T := T) id ⟨off.bytesNat + cursor⟩ dq
          (subsliceBytes bs (({ raw := cursor } : Offset).bytesNat - cursor)
            ({ raw := o.raw - cursor } : Size).bytesNat) ∗
        [∗list] g ∈ complementGapsSorted (o.raw + sz.raw) totalSize rest,
          alloc_slice_pts (T := T) id ⟨off.bytesNat + g.1.bytesNat⟩ dq
            (subsliceBytes bs (g.1.bytesNat - cursor) g.2.bytesNat))
    have hgap0 : subsliceBytes bs (({ raw := cursor } : Offset).bytesNat - cursor)
        ({ raw := o.raw - cursor } : Size).bytesNat = bs.take (o.raw - cursor) := by
      simp [subsliceBytes, Size.bytesNat]
    have hiv0 : subsliceBytes bs (o.bytesNat - cursor) sz.bytesNat =
        (bs.drop (o.raw - cursor)).take sz.raw := rfl
    rw [hgap0, hiv0]
    isplit
    · iintro H
      icases h1.mp $$ H with ⟨Hgap0, Hdrop⟩
      icases h2.mp $$ Hdrop with ⟨Hiv0, Htail⟩
      icases hih.mp $$ Htail with ⟨Hivs, Hgaps⟩
      isplitl [Hiv0 Hivs]
      · isplitl [Hiv0]; · iexact Hiv0
        iexact Hivs
      · isplitl [Hgap0]; · iexact Hgap0
        iexact Hgaps
    · iintro ⟨⟨Hiv0, Hivs⟩, ⟨Hgap0, Hgaps⟩⟩
      ihave Htail := hih.mpr $$ [Hivs Hgaps]
      · isplitl [Hivs]; · iexact Hivs
        iexact Hgaps
      ihave Hdrop := h2.mpr $$ [Hiv0 Htail]
      · isplitl [Hiv0]; · iexact Hiv0
        iexact Htail
      iapply h1.mpr
      isplitl [Hgap0]; · iexact Hgap0
      iexact Hdrop

theorem alloc_slice_pts_split_intervals {T : Type} {GF : BundledGFunctors} [G : BasicMemGS T GF]
    (id : AllocId) (off : Offset) (dq : DFrac)
    (totalSize : Size) (ivs : List (Offset × Size)) (bs : List ByteVal)
    (hb : ∀ iv ∈ ivs, iv.1.raw + iv.2.raw ≤ totalSize.raw)
    (hpw : ivs.Pairwise (fun a b => a.1.raw + a.2.raw ≤ b.1.raw ∨ b.1.raw + b.2.raw ≤ a.1.raw))
    (hlen : bs.length = totalSize.raw) :
    (alloc_slice_pts (T := T) id off dq bs : IProp GF) ⊣⊢
      ([∗list] iv ∈ ivs, alloc_slice_pts (T := T) id ⟨off.bytesNat + iv.1.bytesNat⟩ dq
        (subsliceBytes bs iv.1.bytesNat iv.2.bytesNat)) ∗
      ([∗list] g ∈ complementGaps totalSize ivs,
        alloc_slice_pts (T := T) id ⟨off.bytesNat + g.1.bytesNat⟩ dq
          (subsliceBytes bs g.1.bytesNat g.2.bytesNat)) := by
  have hperm := sortIntervals_perm ivs
  have hb' : ∀ iv ∈ sortIntervals ivs, iv.1.raw + iv.2.raw ≤ totalSize.raw :=
    fun iv hiv => hb iv (hperm.mem_iff.mp hiv)
  have hpw' := sortIntervals_pairwise ivs hpw
  have hsplit := alloc_slice_pts_split_sorted (T := T) (GF := GF) id off dq 0 totalSize (sortIntervals ivs) bs
    (Nat.zero_le _) (fun _ _ => Nat.zero_le _) hb' hpw' (by simpa using hlen)
  have hoff0 : (⟨off.bytesNat + 0⟩ : Offset) = off := by cases off; rfl
  rw [hoff0] at hsplit
  simp only [Nat.sub_zero] at hsplit
  have hperm_sep : ([∗list] iv ∈ ivs, alloc_slice_pts (T := T) id ⟨off.bytesNat + iv.1.bytesNat⟩ dq
        (subsliceBytes bs iv.1.bytesNat iv.2.bytesNat)) ⊣⊢
      ([∗list] iv ∈ sortIntervals ivs, alloc_slice_pts (T := T) id ⟨off.bytesNat + iv.1.bytesNat⟩ dq
        (subsliceBytes bs iv.1.bytesNat iv.2.bytesNat)) :=
    (BigSepL.bigSepL_perm (PROP := IProp GF) hperm).symm
  unfold complementGaps
  isplit
  · iintro H
    icases hsplit.mp $$ H with ⟨Hivs, Hgaps⟩
    isplitl [Hivs]
    · iapply hperm_sep.mpr; iexact Hivs
    · iexact Hgaps
  · iintro ⟨Hivs, Hgaps⟩
    ihave Hivs' := hperm_sep.mp $$ Hivs
    iapply hsplit.mpr
    isplitl [Hivs']; · iexact Hivs'
    iexact Hgaps

private theorem alloc_slice_pts_recombine_sorted {T : Type} {GF : BundledGFunctors} [G : BasicMemGS T GF]
    (id : AllocId) (off : Offset) (dq : DFrac) :
    ∀ (cursor : Nat) (totalSize : Size) (ivs : List (Offset × Size))
      (f_iv : Offset × Size → List ByteVal) (f_g : Offset × Size → List ByteVal),
      cursor ≤ totalSize.raw →
      (∀ iv ∈ ivs, cursor ≤ iv.1.raw) →
      (∀ iv ∈ ivs, iv.1.raw + iv.2.raw ≤ totalSize.raw) →
      ivs.Pairwise (fun a b => a.1.raw + a.2.raw ≤ b.1.raw) →
      (∀ iv ∈ ivs, (f_iv iv).length = iv.2.raw) →
      (∀ g ∈ complementGapsSorted cursor totalSize ivs, (f_g g).length = g.2.raw) →
      ([∗list] iv ∈ ivs, alloc_slice_pts (T := T) id ⟨off.bytesNat + iv.1.bytesNat⟩ dq (f_iv iv)) ∗
      ([∗list] g ∈ complementGapsSorted cursor totalSize ivs,
        alloc_slice_pts (T := T) id ⟨off.bytesNat + g.1.bytesNat⟩ dq (f_g g)) ⊢@{IProp GF}
      ∃ bs : List ByteVal,
        ⌜bs.length = totalSize.raw - cursor ∧
          (∀ iv ∈ ivs, subsliceBytes bs (iv.1.bytesNat - cursor) iv.2.bytesNat = f_iv iv) ∧
          (∀ g ∈ complementGapsSorted cursor totalSize ivs,
            subsliceBytes bs (g.1.bytesNat - cursor) g.2.bytesNat = f_g g)⌝ ∗
        alloc_slice_pts (T := T) id ⟨off.bytesNat + cursor⟩ dq bs
  | cursor, totalSize, [], f_iv, f_g, hcur, _, _, _, _, hfg => by
    unfold complementGapsSorted at hfg ⊢
    have hlen : (f_g (⟨cursor⟩, ⟨totalSize.raw - cursor⟩)).length = totalSize.raw - cursor :=
      hfg _ (List.mem_singleton.mpr rfl)
    iintro ⟨_, Hg, _⟩
    iexists (f_g (⟨cursor⟩, ⟨totalSize.raw - cursor⟩))
    isplitr
    · ipureintro
      refine ⟨hlen, fun _ hm => False.elim (List.not_mem_nil hm), fun g hg => ?_⟩
      simp only [List.mem_singleton] at hg
      subst hg
      simp only [subsliceBytes, Size.bytesNat, Nat.sub_self, List.drop_zero]
      exact List.take_of_length_le (Nat.le_of_eq hlen)
    · dsimp only [Size.bytesNat]; iexact Hg
  | cursor, totalSize, (o, sz) :: rest, f_iv, f_g, hcur, hstart, hb, hpw, hfiv, hfg => by
    have ho_cur : cursor ≤ o.raw := hstart (o, sz) (by simp)
    have ho_end : o.raw + sz.raw ≤ totalSize.raw := hb (o, sz) (by simp)
    have hpw_cons := List.pairwise_cons.mp hpw
    let g0 : Offset × Size := (⟨cursor⟩, ⟨o.raw - cursor⟩)
    have hg0_len : (f_g g0).length = o.raw - cursor := hfg g0 (by simp [complementGapsSorted, g0])
    have hiv0_len : (f_iv (o, sz)).length = sz.raw := hfiv (o, sz) (by simp)
    have hih := alloc_slice_pts_recombine_sorted (T := T) (GF := GF) id off dq (o.raw + sz.raw) totalSize rest f_iv f_g
      ho_end (fun iv hiv => hpw_cons.1 iv hiv)
      (fun iv hiv => hb iv (List.mem_cons_of_mem _ hiv))
      hpw_cons.2
      (fun iv hiv => hfiv iv (List.mem_cons_of_mem _ hiv))
      (fun g hg => hfg g (by unfold complementGapsSorted; exact List.mem_cons_of_mem _ hg))
    unfold complementGapsSorted
    change
      ((alloc_slice_pts (T := T) id ⟨off.bytesNat + o.bytesNat⟩ dq (f_iv (o, sz)) ∗
         [∗list] iv ∈ rest, alloc_slice_pts (T := T) id ⟨off.bytesNat + iv.1.bytesNat⟩ dq (f_iv iv)) ∗
       (alloc_slice_pts (T := T) id ⟨off.bytesNat + cursor⟩ dq (f_g g0) ∗
         [∗list] g ∈ complementGapsSorted (o.raw + sz.raw) totalSize rest,
           alloc_slice_pts (T := T) id ⟨off.bytesNat + g.1.bytesNat⟩ dq (f_g g))) ⊢ _
    iintro ⟨⟨Hiv0, Hivs⟩, ⟨Hg0, Hgaps⟩⟩
    icases hih $$ [Hivs Hgaps] with ⟨%bs_rest, ⟨%hlen_rest, %hsub_ivs, %hsub_gaps⟩, Hrest⟩
    · isplitl [Hivs]; · iexact Hivs
      iexact Hgaps
    let bs := f_g g0 ++ f_iv (o, sz) ++ bs_rest
    iexists bs
    isplitr
    · ipureintro
      refine ⟨?_, ?_, ?_⟩
      · simp only [bs, List.length_append, hg0_len, hiv0_len, hlen_rest]; omega
      · intro iv hiv
        simp only [List.mem_cons] at hiv
        rcases hiv with rfl | hiv_rest
        · simp only [bs, subsliceBytes, Size.bytesNat, List.append_assoc]
          rw [List.drop_append, List.drop_eq_nil_of_le (by rw [hg0_len]; exact Nat.le_refl _),
            List.nil_append, hg0_len, Nat.sub_self, List.drop_zero]
          rw [List.take_append_of_le_length (by rw [hiv0_len]; exact Nat.le_refl _),
            List.take_of_length_le (by rw [hiv0_len]; exact Nat.le_refl _)]
        · have hge := hpw_cons.1 iv hiv_rest
          have hpre_len : (f_g g0 ++ f_iv (o, sz)).length = o.raw + sz.raw - cursor := by
            simp only [List.length_append, hg0_len, hiv0_len]; omega
          have h1 : subsliceBytes bs (iv.1.bytesNat - cursor) iv.2.bytesNat =
              subsliceBytes bs_rest (iv.1.bytesNat - (o.raw + sz.raw)) iv.2.bytesNat := by
            simp only [bs, subsliceBytes, Size.bytesNat]
            rw [List.drop_append, List.drop_eq_nil_of_le (by rw [hpre_len]; dsimp only at hge; omega),
              List.nil_append, hpre_len]
            congr 2; dsimp only at hge; omega
          rw [h1]
          exact hsub_ivs iv hiv_rest
      · intro g hg
        simp only [List.mem_cons] at hg
        rcases hg with rfl | hg_rest
        · simp only [bs, g0, subsliceBytes, Size.bytesNat, Nat.sub_self, List.drop_zero, List.append_assoc]
          rw [List.take_append_of_le_length (by rw [hg0_len]; exact Nat.le_refl _),
            List.take_of_length_le (by rw [hg0_len]; exact Nat.le_refl _)]
        · have hg_b := complementGapsSorted_mem_bounded (o.raw + sz.raw) totalSize rest ho_end
            (fun iv hiv => hpw_cons.1 iv hiv)
            (fun iv hiv => hb iv (List.mem_cons_of_mem _ hiv))
            hpw_cons.2 g hg_rest
          have hpre_len : (f_g g0 ++ f_iv (o, sz)).length = o.raw + sz.raw - cursor := by
            simp only [List.length_append, hg0_len, hiv0_len]; omega
          have h1 : subsliceBytes bs (g.1.bytesNat - cursor) g.2.bytesNat =
              subsliceBytes bs_rest (g.1.bytesNat - (o.raw + sz.raw)) g.2.bytesNat := by
            simp only [bs, subsliceBytes, Size.bytesNat]
            rw [List.drop_append, List.drop_eq_nil_of_le (by rw [hpre_len]; have := hg_b.1; omega),
              List.nil_append, hpre_len]
            congr 2; have := hg_b.1; omega
          rw [h1]
          exact hsub_gaps g hg_rest
    · have h2 := (alloc_slice_pts_append (T := T) (GF := GF) id ⟨off.bytesNat + o.bytesNat⟩ dq
          (f_iv (o, sz)) bs_rest).mpr
      have hoff2 : (⟨({ raw := off.bytesNat + o.bytesNat } : Offset).bytesNat + (f_iv (o, sz)).length⟩ : Offset) =
          ⟨off.bytesNat + (o.raw + sz.raw)⟩ := by
        simp only [Size.bytesNat, hiv0_len]; congr 1; omega
      rw [hoff2] at h2
      ihave Hmid := h2 $$ [Hiv0 Hrest]
      · isplitl [Hiv0]; · iexact Hiv0
        iexact Hrest
      have h1 := (alloc_slice_pts_append (T := T) (GF := GF) id ⟨off.bytesNat + cursor⟩ dq
          (f_g g0) (f_iv (o, sz) ++ bs_rest)).mpr
      have hoff1 : (⟨({ raw := off.bytesNat + cursor } : Offset).bytesNat + (f_g g0).length⟩ : Offset) =
          ⟨off.bytesNat + o.bytesNat⟩ := by
        simp only [Size.bytesNat, hg0_len]; congr 1; omega
      rw [hoff1] at h1
      have happ : f_g g0 ++ f_iv (o, sz) ++ bs_rest = f_g g0 ++ (f_iv (o, sz) ++ bs_rest) :=
        List.append_assoc _ _ _
      dsimp only [bs]
      rw [happ]
      iapply h1
      isplitl [Hg0]; · dsimp only [g0]; iexact Hg0
      iexact Hmid

theorem alloc_slice_pts_recombine_intervals {T : Type} {GF : BundledGFunctors} [G : BasicMemGS T GF]
    (id : AllocId) (off : Offset) (dq : DFrac)
    (totalSize : Size) (ivs : List (Offset × Size))
    (f_iv : Offset × Size → List ByteVal) (f_g : Offset × Size → List ByteVal)
    (hb : ∀ iv ∈ ivs, iv.1.raw + iv.2.raw ≤ totalSize.raw)
    (hpw : ivs.Pairwise (fun a b => a.1.raw + a.2.raw ≤ b.1.raw ∨ b.1.raw + b.2.raw ≤ a.1.raw))
    (hfiv : ∀ iv ∈ ivs, (f_iv iv).length = iv.2.raw)
    (hfg : ∀ g ∈ complementGaps totalSize ivs, (f_g g).length = g.2.raw) :
    ([∗list] iv ∈ ivs, alloc_slice_pts (T := T) id ⟨off.bytesNat + iv.1.bytesNat⟩ dq (f_iv iv)) ∗
    ([∗list] g ∈ complementGaps totalSize ivs,
      alloc_slice_pts (T := T) id ⟨off.bytesNat + g.1.bytesNat⟩ dq (f_g g)) ⊢@{IProp GF}
    ∃ bs : List ByteVal,
      ⌜bs.length = totalSize.raw ∧
        (∀ iv ∈ ivs, subsliceBytes bs iv.1.bytesNat iv.2.bytesNat = f_iv iv) ∧
        (∀ g ∈ complementGaps totalSize ivs, subsliceBytes bs g.1.bytesNat g.2.bytesNat = f_g g)⌝ ∗
      alloc_slice_pts (T := T) id off dq bs := by
  have hperm := sortIntervals_perm ivs
  have hb' : ∀ iv ∈ sortIntervals ivs, iv.1.raw + iv.2.raw ≤ totalSize.raw :=
    fun iv hiv => hb iv (hperm.mem_iff.mp hiv)
  have hpw' := sortIntervals_pairwise ivs hpw
  have hfiv' : ∀ iv ∈ sortIntervals ivs, (f_iv iv).length = iv.2.raw :=
    fun iv hiv => hfiv iv (hperm.mem_iff.mp hiv)
  have hrec := alloc_slice_pts_recombine_sorted (T := T) (GF := GF) id off dq 0 totalSize (sortIntervals ivs)
    f_iv f_g (Nat.zero_le _) (fun _ _ => Nat.zero_le _) hb' hpw' hfiv' hfg
  have hoff0 : (⟨off.bytesNat + 0⟩ : Offset) = off := by cases off; rfl
  rw [hoff0] at hrec
  simp only [Nat.sub_zero] at hrec
  have hperm_sep : ([∗list] iv ∈ ivs, alloc_slice_pts (T := T) id ⟨off.bytesNat + iv.1.bytesNat⟩ dq (f_iv iv)) ⊢@{IProp GF}
      ([∗list] iv ∈ sortIntervals ivs, alloc_slice_pts (T := T) id ⟨off.bytesNat + iv.1.bytesNat⟩ dq (f_iv iv)) :=
    (BigSepL.bigSepL_perm (PROP := IProp GF) hperm).2
  unfold complementGaps
  iintro ⟨Hivs, Hgaps⟩
  ihave Hivs' := hperm_sep $$ Hivs
  icases hrec $$ [Hivs' Hgaps] with ⟨%bs, ⟨%hlen, %hs1, %hs2⟩, Hbs⟩
  · isplitl [Hivs']; · iexact Hivs'
    iexact Hgaps
  iexists bs
  isplitr
  · ipureintro
    exact ⟨hlen, fun iv hiv => hs1 iv (hperm.mem_iff.mpr hiv), hs2⟩
  · iexact Hbs

end IntervalSliceAlgebra

section SizedTupleAlgebra

/-- Extract `(offset, size)` intervals for a list of sized tuple fields. -/
def tupleFieldIntervals (T : Type) [Target T] (fields : List (Offset × Ty)) : List (Offset × Size) :=
  fields.map (fun (o, ty) => match ty.layout? T with | some (.Sized sz _) => (o, sz) | _ => (o, Size.ZERO))

@[simp] theorem tupleFieldIntervals_length (T : Type) [Target T] (fields : List (Offset × Ty)) :
    (tupleFieldIntervals T fields).length = fields.length := by
  simp [tupleFieldIntervals]

/-- Padding gap intervals of a sized tuple `.Tuple sized_fields headLay none`. -/
def tuplePaddingGaps (T : Type) [Target T] (headLay : TupleHeadLayout)
    (fields : List (Offset × Ty)) : List (Offset × Size) :=
  complementGaps headLay.headSizeAndAlign.1 (tupleFieldIntervals T fields)

private theorem tupleFieldIntervals_wf_props (T : Type) [Target T] (prog : Program)
    (sized_fields : List (Offset × Ty)) (headLay : TupleHeadLayout)
    (hwf : (Ty.Tuple sized_fields headLay none).Wf T prog) :
    (∀ iv ∈ tupleFieldIntervals T sized_fields, iv.1.raw + iv.2.raw ≤ headLay.headSizeAndAlign.1.raw) ∧
    (tupleFieldIntervals T sized_fields).Pairwise
      (fun a b => a.1.raw + a.2.raw ≤ b.1.raw ∨ b.1.raw + b.2.raw ≤ a.1.raw) := by
  obtain ⟨hf_wf, hpw⟩ := Ty.wf_tuple_none T prog sized_fields headLay hwf
  have hle_end : headLay.«end».raw ≤ headLay.headSizeAndAlign.1.raw := by
    unfold TupleHeadLayout.headSizeAndAlign
    exact Size.le_alignTo headLay.«end» headLay.align
  refine ⟨?_, ?_⟩
  · intro iv hiv
    simp only [tupleFieldIntervals, List.mem_map] at hiv
    rcases hiv with ⟨⟨o, fty⟩, hf_mem, rfl⟩
    obtain ⟨_, sz, al, hlay, hbound⟩ := hf_wf (o, fty) hf_mem
    rw [hlay]
    dsimp only at hbound ⊢
    omega
  · unfold tupleFieldIntervals
    rw [List.pairwise_map]
    refine hpw.imp ?_
    intro ⟨o1, t1⟩ ⟨o2, t2⟩ ⟨sza, ala, szb, alb, h1, h2, hor⟩
    dsimp only at h1 h2 hor ⊢
    rw [h1, h2]
    exact hor

private theorem encodeTupleFields_len (T : Type) [Target T] {Prov : Type}
    (fields : List (Offset × Ty)) (vals : List (Value Prov))
    (bytes res : SpecList (AbstractByte Prov))
    (h : Ty.encodeTupleFields T fields vals bytes = ITree.ret res) :
    res.length = bytes.length := by
  induction fields generalizing vals bytes with
  | nil =>
    cases vals with
    | nil => unfold Ty.encodeTupleFields at h; simp [Pure.pure, ITree.pure] at h; subst h; rfl
    | cons _ _ => unfold Ty.encodeTupleFields at h; simp [specPanic] at h
  | cons f fs ih =>
    cases vals with
    | nil => unfold Ty.encodeTupleFields at h; simp [specPanic] at h
    | cons v vs =>
      unfold Ty.encodeTupleFields at h
      obtain ⟨enc, _, h1⟩ := panic_bind_eq_ret _ _ _ h
      obtain ⟨bytes', hw, h2⟩ := panic_bind_eq_ret _ _ _ h1
      have hlen1 := (_root_.MiniRust.writeSubsliceAtIndexM_spec bytes enc bytes' f.1.bytes hw).2.2.2
      rw [ih vs bytes' h2, hlen1]

private theorem encodeTupleFields_preserves_disjoint_subslice (T : Type) [Target T] {Prov : Type} (prog : Program)
    (fields : List (Offset × Ty)) (vals : List (Value Prov))
    (bytes res : SpecList (AbstractByte Prov)) (s len : Nat)
    (hbound : s + len ≤ bytes.length)
    (hfwf : ∀ f ∈ fields, f.2.Wf T prog)
    (hflay : ∀ f ∈ fields, ∃ sz al, f.2.layout? T = some (.Sized sz al))
    (hdisj : ∀ f ∈ fields, ∀ sz al, f.2.layout? T = some (.Sized sz al) →
      s + len ≤ f.1.raw ∨ f.1.raw + sz.raw ≤ s)
    (hrun : Ty.encodeTupleFields T fields vals bytes = ITree.ret res) :
    subsliceBytes res s len = subsliceBytes bytes s len := by
  have hlen_res := encodeTupleFields_len T fields vals bytes res hrun
  induction fields generalizing vals bytes with
  | nil =>
    cases vals with
    | nil => unfold Ty.encodeTupleFields at hrun; simp [Pure.pure, ITree.pure] at hrun; subst hrun; rfl
    | cons _ _ => unfold Ty.encodeTupleFields at hrun; simp [specPanic] at hrun
  | cons f fs ih =>
    cases vals with
    | nil => unfold Ty.encodeTupleFields at hrun; simp [specPanic] at hrun
    | cons v vs =>
      unfold Ty.encodeTupleFields at hrun
      obtain ⟨enc, henc, h1⟩ := panic_bind_eq_ret _ _ _ hrun
      obtain ⟨bytes', hw, h2⟩ := panic_bind_eq_ret _ _ _ h1
      obtain ⟨fsz, fal, hlay_f⟩ := hflay f (by simp)
      have henc_len : enc.length = fsz.raw :=
        Ty.encode_length prog f.2 v enc fsz fal (hfwf f (by simp)) hlay_f ((runPanic_eq_ok_iff _ _).mpr henc)
      have hlen_b' : bytes'.length = bytes.length :=
        (_root_.MiniRust.writeSubsliceAtIndexM_spec bytes enc bytes' f.1.bytes hw).2.2.2
      have hdisj_f := hdisj f (by simp) fsz fal hlay_f
      have hpres := _root_.MiniRust.subsliceWithLengthM_writeSubsliceAtIndexM_disjoint bytes enc bytes'
        f.1.bytes (Int.ofNat s) (Int.ofNat len) hw (Int.natCast_nonneg s) (Int.natCast_nonneg len)
        (by simpa using hbound) (by simpa [Size.bytes, henc_len] using hdisj_f)
      have hs1 := subsliceWithLengthM_eq_subsliceBytes bytes' s len (by rw [hlen_b']; exact hbound)
      have hs2 := subsliceWithLengthM_eq_subsliceBytes bytes s len hbound
      rw [hs1, hs2] at hpres
      have hsub_b' := ITree.ret.inj hpres
      have hih := ih vs bytes' (by rw [hlen_b']; exact hbound)
        (fun g hg => hfwf g (List.mem_cons_of_mem _ hg))
        (fun g hg => hflay g (List.mem_cons_of_mem _ hg))
        (fun g hg => hdisj g (List.mem_cons_of_mem _ hg))
        h2 (by rw [hlen_res, hlen_b'])
      exact hih.trans hsub_b'

private theorem encodeTupleFields_getElem (T : Type) [Target T] {Prov : Type} (prog : Program)
    (fields : List (Offset × Ty)) (vals : List (Value Prov))
    (bytes res : SpecList (AbstractByte Prov))
    (hfwf : ∀ f ∈ fields, f.2.Wf T prog)
    (hflay : ∀ f ∈ fields, ∃ sz al, f.2.layout? T = some (.Sized sz al) ∧ f.1.raw + sz.raw ≤ bytes.length)
    (hpw : fields.Pairwise (fun a b =>
      ∃ sza ala szb alb, a.2.layout? T = some (.Sized sza ala) ∧
        b.2.layout? T = some (.Sized szb alb) ∧
        (a.1.raw + sza.raw ≤ b.1.raw ∨ b.1.raw + szb.raw ≤ a.1.raw)))
    (hrun : Ty.encodeTupleFields T fields vals bytes = ITree.ret res) :
    res.length = bytes.length ∧
    (vals.length = fields.length) ∧
    (∀ (k : Nat) (f : Offset × Ty) (v : Value Prov) (fsz : Size) (fal : Align),
      fields[k]? = some f → vals[k]? = some v → f.2.layout? T = some (.Sized fsz fal) →
      ∃ bs_f, f.2.encode T v = ITree.ret bs_f ∧
        bs_f.length = fsz.bytesNat ∧
        subsliceBytes res f.1.bytesNat fsz.bytesNat = bs_f) ∧
    (∀ idx (hidx : idx < bytes.length),
      (∀ f ∈ fields, ∀ fsz fal, f.2.layout? T = some (.Sized fsz fal) →
        ¬ (f.1.raw ≤ idx ∧ idx < f.1.raw + fsz.raw)) →
      res[idx]'(by rw [encodeTupleFields_len T fields vals bytes res hrun]; exact hidx) =
        bytes[idx]) := by
  induction fields generalizing vals bytes with
  | nil =>
    cases vals with
    | nil =>
      unfold Ty.encodeTupleFields at hrun
      simp only [Pure.pure, ITree.pure, ITree.ret.injEq] at hrun
      subst hrun
      refine ⟨rfl, rfl, fun k f v fsz fal hk => by simp at hk, fun idx _ _ => rfl⟩
    | cons _ _ =>
      unfold Ty.encodeTupleFields at hrun
      simp [specPanic] at hrun
  | cons f fs ih =>
    cases vals with
    | nil =>
      unfold Ty.encodeTupleFields at hrun
      simp [specPanic] at hrun
    | cons v vs =>
      rcases f with ⟨off, fty⟩
      unfold Ty.encodeTupleFields at hrun
      obtain ⟨enc, henc, h1⟩ := panic_bind_eq_ret _ _ _ hrun
      obtain ⟨bytes', hw, h2⟩ := panic_bind_eq_ret _ _ _ h1
      obtain ⟨fsz, fal, hlay_f, hbound_f⟩ := hflay (off, fty) (by simp)
      have hwf_f := hfwf (off, fty) (by simp)
      have henc_len : enc.length = fsz.raw :=
        Ty.encode_length prog fty v enc fsz fal hwf_f hlay_f ((runPanic_eq_ok_iff _ _).mpr henc)
      have hlen_b' : bytes'.length = bytes.length :=
        (_root_.MiniRust.writeSubsliceAtIndexM_spec bytes enc bytes' off.bytes hw).2.2.2
      have hpw_cons := List.pairwise_cons.mp hpw
      have hih := ih vs bytes'
        (fun g hg => hfwf g (List.mem_cons_of_mem _ hg))
        (fun g hg => by
          obtain ⟨gsz, gal, hgl, hgb⟩ := hflay g (List.mem_cons_of_mem _ hg)
          exact ⟨gsz, gal, hgl, by rw [hlen_b']; exact hgb⟩)
        hpw_cons.2 h2
      rcases hih with ⟨hlen_res, hlen_vs, ih_f, ih_out⟩
      refine ⟨hlen_res.trans hlen_b', by simp [hlen_vs], fun k g w gsz gal hgk hwk hgl => ?_, ?_⟩
      · cases k with
        | zero =>
          simp only [List.getElem?_cons_zero, Option.some.injEq] at hgk hwk
          subst hgk; subst hwk
          rw [hlay_f] at hgl; cases hgl
          refine ⟨enc, henc, henc_len, ?_⟩
          have hdisj : ∀ g ∈ fs, ∀ gsz gal, g.2.layout? T = some (.Sized gsz gal) →
              off.raw + fsz.raw ≤ g.1.raw ∨ g.1.raw + gsz.raw ≤ off.raw := by
            intro g hg gsz' gal' hgl'
            obtain ⟨sza, ala, szb, alb, ha, hb, hor⟩ := hpw_cons.1 g hg
            rw [hlay_f] at ha; cases ha
            rw [hgl'] at hb; cases hb
            exact hor
          have hpres := encodeTupleFields_preserves_disjoint_subslice T prog fs vs bytes' res
            off.raw fsz.raw (by rw [hlen_b']; exact hbound_f)
            (fun g hg => hfwf g (List.mem_cons_of_mem _ hg))
            (fun g hg => by
              obtain ⟨gsz', gal', hgl', _⟩ := hflay g (List.mem_cons_of_mem _ hg)
              exact ⟨gsz', gal', hgl'⟩)
            hdisj h2
          have hsame := _root_.MiniRust.subsliceWithLengthM_writeSubsliceAtIndexM_same bytes enc bytes' off.bytes hw
          have hs_b' := subsliceWithLengthM_eq_subsliceBytes bytes' off.bytesNat enc.length
            (by rw [hlen_b', henc_len]; exact hbound_f)
          change bytes'.subsliceWithLengthM (Int.ofNat off.bytesNat) (Int.ofNat enc.length) = ITree.ret enc at hsame
          rw [hs_b'] at hsame
          have hsub_enc : subsliceBytes bytes' off.bytesNat fsz.bytesNat = enc := by
            simpa [Size.bytesNat, henc_len] using ITree.ret.inj hsame
          exact hpres.trans hsub_enc
        | succ k' =>
          simp only [List.getElem?_cons_succ] at hgk hwk
          exact ih_f k' g w gsz gal hgk hwk hgl
      · intro idx hidx hnot
        have hnot_fs : ∀ g ∈ fs, ∀ gsz gal, g.2.layout? T = some (.Sized gsz gal) →
            ¬ (g.1.raw ≤ idx ∧ idx < g.1.raw + gsz.raw) :=
          fun g hg => hnot g (List.mem_cons_of_mem _ hg)
        have h1 := ih_out idx (by rw [hlen_b']; exact hidx) hnot_fs
        have hnot_f : ¬ (off.raw ≤ idx ∧ idx < off.raw + enc.length) := by
          rw [henc_len]; exact hnot (off, fty) (by simp) fsz fal hlay_f
        have h2' := writeSubsliceAtIndexM_getElem bytes enc bytes' off.raw
          (by simpa [Size.bytes] using hw) idx (by rw [hlen_b']; exact hidx)
        simp only [hnot_f, ↓reduceDIte] at h2'
        exact h1.trans h2'

private theorem encodeTupleFields_exists (T : Type) [Target T] {Prov : Type} (prog : Program)
    (fields : List (Offset × Ty)) (vals : List (Value Prov)) (bytes : SpecList (AbstractByte Prov))
    (hfwf : ∀ f ∈ fields, f.2.Wf T prog)
    (hflay : ∀ f ∈ fields, ∃ sz al, f.2.layout? T = some (.Sized sz al) ∧ f.1.raw + sz.raw ≤ bytes.length)
    (hlen_vals : vals.length = fields.length)
    (hfields_enc : ∀ (k : Nat) (f : Offset × Ty) (v : Value Prov),
      fields[k]? = some f → vals[k]? = some v → ∃ bs_f, f.2.encode T v = ITree.ret bs_f) :
    ∃ res', Ty.encodeTupleFields T fields vals bytes = ITree.ret res' := by
  induction fields generalizing vals bytes with
  | nil =>
    cases vals with
    | nil => unfold Ty.encodeTupleFields; exact ⟨bytes, rfl⟩
    | cons _ _ => simp at hlen_vals
  | cons f fs ih =>
    cases vals with
    | nil => simp at hlen_vals
    | cons v vs =>
      rcases f with ⟨off, fty⟩
      obtain ⟨fsz, fal, hlay_f, hbound_f⟩ := hflay (off, fty) (by simp)
      obtain ⟨bs_f, henc_f⟩ := hfields_enc 0 (off, fty) v rfl rfl
      have hlen_f : bs_f.length = fsz.raw :=
        Ty.encode_length prog fty v bs_f fsz fal (hfwf (off, fty) (by simp)) hlay_f
          ((runPanic_eq_ok_iff _ _).mpr henc_f)
      have hw := _root_.MiniRust.writeSubsliceAtIndexM_eq_ret bytes bs_f off.bytes
        (Int.natCast_nonneg _) (by simpa [Size.bytes, hlen_f] using hbound_f)
      let bytes1 := bytes.take off.bytes.toNat ++ bs_f ++ bytes.drop (off.bytes.toNat + bs_f.length)
      have hlen1 : bytes1.length = bytes.length :=
        (_root_.MiniRust.writeSubsliceAtIndexM_spec bytes bs_f bytes1 off.bytes hw).2.2.2
      obtain ⟨res', hrest⟩ := ih vs bytes1
        (fun g hg => hfwf g (List.mem_cons_of_mem _ hg))
        (fun g hg => by
          obtain ⟨gsz, gal, hgl, hgb⟩ := hflay g (List.mem_cons_of_mem _ hg)
          exact ⟨gsz, gal, hgl, by rw [hlen1]; exact hgb⟩)
        (by simpa using hlen_vals)
        (fun k g w hgk hwk => hfields_enc (k + 1) g w hgk hwk)
      refine ⟨res', ?_⟩
      unfold Ty.encodeTupleFields
      simp only [henc_f, hw, Bind.bind, ITree.bind]
      exact hrest

private theorem encodeTupleFields_of_subslice (T : Type) [Target T] {Prov : Type} (prog : Program)
    (fields : List (Offset × Ty)) (vals : List (Value Prov))
    (bytes res : SpecList (AbstractByte Prov))
    (hfwf : ∀ f ∈ fields, f.2.Wf T prog)
    (hflay : ∀ f ∈ fields, ∃ sz al, f.2.layout? T = some (.Sized sz al) ∧ f.1.raw + sz.raw ≤ bytes.length)
    (hpw : fields.Pairwise (fun a b =>
      ∃ sza ala szb alb, a.2.layout? T = some (.Sized sza ala) ∧
        b.2.layout? T = some (.Sized szb alb) ∧
        (a.1.raw + sza.raw ≤ b.1.raw ∨ b.1.raw + szb.raw ≤ a.1.raw)))
    (hlen_vals : vals.length = fields.length)
    (hlen_res : res.length = bytes.length)
    (hfields_sub : ∀ (k : Nat) (f : Offset × Ty) (v : Value Prov) (fsz : Size) (fal : Align),
      fields[k]? = some f → vals[k]? = some v → f.2.layout? T = some (.Sized fsz fal) →
      ∃ bs_f, f.2.encode T v = ITree.ret bs_f ∧
        subsliceBytes res f.1.bytesNat fsz.bytesNat = bs_f)
    (hout_eq : ∀ idx (hidx : idx < bytes.length),
      (∀ f ∈ fields, ∀ fsz fal, f.2.layout? T = some (.Sized fsz fal) →
        ¬ (f.1.raw ≤ idx ∧ idx < f.1.raw + fsz.raw)) →
      res[idx]'(by rw [hlen_res]; exact hidx) = bytes[idx]) :
    Ty.encodeTupleFields T fields vals bytes = ITree.ret res := by
  obtain ⟨res', hrun⟩ := encodeTupleFields_exists T prog fields vals bytes hfwf hflay hlen_vals
    (fun k f v hfk hvk => by
      obtain ⟨fsz, fal, hfl, _⟩ := hflay f (List.mem_of_getElem? hfk)
      obtain ⟨bs_f, henc_f, _⟩ := hfields_sub k f v fsz fal hfk hvk hfl
      exact ⟨bs_f, henc_f⟩)
  have hspec := encodeTupleFields_getElem T prog fields vals bytes res' hfwf hflay hpw hrun
  have heq : res' = res := by
    apply List.ext_getElem (hspec.1.trans hlen_res.symm)
    intro idx h1 h2
    have hidx : idx < bytes.length := by rw [← hlen_res]; exact h2
    by_cases hin : ∃ f ∈ fields, ∃ fsz fal, f.2.layout? T = some (.Sized fsz fal) ∧
        (f.1.raw ≤ idx ∧ idx < f.1.raw + fsz.raw)
    · rcases hin with ⟨f, hf_mem, fsz, fal, hlay_f, hlo, hhi⟩
      obtain ⟨fsz', fal', hlay_f', hbound_f⟩ := hflay f hf_mem
      rw [hlay_f] at hlay_f'; cases hlay_f'
      obtain ⟨k, hk_lt, hget_f⟩ := List.mem_iff_getElem.mp hf_mem
      have hget_f' : fields[k]? = some f := List.getElem?_eq_some_iff.mpr ⟨hk_lt, hget_f⟩
      have hk_v : k < vals.length := by rw [hlen_vals]; exact hk_lt
      let v := vals[k]'hk_v
      have hget_v' : vals[k]? = some v := List.getElem?_eq_some_iff.mpr ⟨hk_v, rfl⟩
      obtain ⟨bs1, henc1, hlen1, hsub1⟩ := hspec.2.2.1 k f v fsz fal hget_f' hget_v' hlay_f
      obtain ⟨bs2, henc2, hsub2⟩ := hfields_sub k f v fsz fal hget_f' hget_v' hlay_f
      have hbs_eq : bs1 = bs2 := by rw [henc1] at henc2; exact ITree.ret.inj henc2
      subst hbs_eq
      have hj1 : idx - f.1.raw < fsz.bytesNat := by simp [Size.bytesNat]; omega
      have hg1 : (subsliceBytes res' f.1.bytesNat fsz.bytesNat)[idx - f.1.raw]? = some res'[idx] := by
        rw [List.getElem?_eq_some_iff]
        refine ⟨by rw [subsliceBytes_length _ _ _ (by rw [hspec.1]; exact hbound_f)]; exact hj1, ?_⟩
        rw [subsliceBytes_getElem]
        congr 1; simp [Size.bytesNat]; omega
      have hg2 : (subsliceBytes res f.1.bytesNat fsz.bytesNat)[idx - f.1.raw]? = some res[idx] := by
        rw [List.getElem?_eq_some_iff]
        refine ⟨by rw [subsliceBytes_length _ _ _ (by rw [hlen_res]; exact hbound_f)]; exact hj1, ?_⟩
        rw [subsliceBytes_getElem]
        congr 1; simp [Size.bytesNat]; omega
      rw [hsub1] at hg1
      rw [hsub2] at hg2
      rw [hg1] at hg2
      exact Option.some.inj hg2
    · simp only [not_exists, not_and] at hin
      exact hspec.2.2.2 idx hidx (fun f hf fsz fal hlay ⟨h1, h2⟩ => hin f hf fsz fal hlay h1 h2) |>.trans
        (hout_eq idx hidx (fun f hf fsz fal hlay ⟨h1, h2⟩ => hin f hf fsz fal hlay h1 h2)).symm
  subst heq
  exact hrun

private theorem tuple_fields_bigSepL2_to_intervals {T : Type} [Target T] {GF : BundledGFunctors} [G : BasicMemGS T GF]
    (env : GlobalEnv (BasicMem T)) (p : Place (BasicProvenance Unit)) (dq : DFrac)
    (id : AllocId) (off : Offset) (baseTy : Ty)
    (sized_fields : List (Offset × Ty)) (vals : List (Value (BasicProvenance Unit)))
    (hfwf : ∀ f ∈ sized_fields, f.2.Wf T env.prog ∧
      ∃ sz al, f.2.layout? T = some (.Sized sz al)) :
    ⊢@{IProp GF} place_meta T p baseTy id off -∗
      ([∗list] f; v ∈ sized_fields; vals, place_pts T env (placeOffset p f.1) dq v f.2) -∗
      ∃ bss : List (List ByteVal),
        ⌜bss.length = sized_fields.length ∧ vals.length = sized_fields.length ∧
          ∀ (k : Nat) (f : Offset × Ty) (v : Value (BasicProvenance Unit)) (bs_f : List ByteVal),
            sized_fields[k]? = some f → vals[k]? = some v → bss[k]? = some bs_f →
            f.2.encode T v = ITree.ret bs_f ∧
            (∀ fsz fal, f.2.layout? T = some (.Sized fsz fal) → bs_f.length = fsz.bytesNat)⌝ ∗
        ([∗list] f; bs_f ∈ sized_fields; bss,
          alloc_slice_pts (T := T) id ⟨off.bytesNat + f.1.bytesNat⟩ dq bs_f) ∗
        tuple_fields_valid T env vals sized_fields := by
  induction sized_fields generalizing vals with
  | nil =>
    cases vals with
    | nil =>
      unfold tuple_fields_valid
      iintro _ _
      iexists []
      isplitr
      · ipureintro
        exact ⟨rfl, rfl, fun _ _ _ _ h => by simp at h⟩
      · isplitr
        · iapply (BigSepL2.bigSepL2_nil).mpr; itrivial
        · itrivial
    | cons v vs =>
      iintro _ H
      icases (BigSepL2.bigSepL2_nil_inv_left) $$ H with %heq
      cases heq
  | cons f fs ih =>
    cases vals with
    | nil =>
      iintro _ H
      icases (BigSepL2.bigSepL2_nil_inv_right) $$ H with %heq
      cases heq
    | cons v vs =>
      rcases f with ⟨foff, fty⟩
      have hih := ih vs (fun g hg => hfwf g (List.mem_cons_of_mem _ hg))
      iintro #Hm Hlist
      icases (BigSepL2.bigSepL2_cons).mp $$ Hlist with ⟨Hf, Hrest⟩
      icases hih $$ Hm Hrest with ⟨%bss, ⟨%hbss_len, %hvs_len, %hbss_spec⟩, Hsl_rest, Hvalid_rest⟩
      unfold place_pts
      icases Hf with ⟨%bs_f, %henc_f, Hraw_f, Hvalid_f⟩
      icases (place_pts_raw_iff_meta T env (placeOffset p foff) dq bs_f fty).mp $$ Hraw_f with
        ⟨%id_f, %off_f, %fsz_f, %fal_f, ⟨%hlay_f, %hlen_f⟩, #Hm_f, Hsl_f⟩
      icases place_meta_layout_size T (placeOffset p foff) fty id_f off_f $$ Hm_f with
        ⟨⟨%fsz', %fal', %hlay', %hal_f⟩, _⟩
      rw [hlay_f] at hlay'; cases hlay'
      have hm_shift := place_meta_shift (GF := GF) T p baseTy fty id off foff
        fsz_f fal_f hlay_f (by simpa [placeOffset_addr] using hal_f)
      ihave #Hm_shift := hm_shift $$ Hm
      ihave %heq := place_meta_agree T (placeOffset p foff) fty id_f id off_f ⟨off.bytesNat + foff.bytesNat⟩ $$ Hm_f Hm_shift
      obtain ⟨rfl, rfl⟩ := heq
      iexists (bs_f :: bss)
      isplitr
      · ipureintro
        refine ⟨by simp [hbss_len], by simp [hvs_len], fun k g w bs_g hgk hwk hbk => ?_⟩
        cases k with
        | zero =>
          simp only [List.getElem?_cons_zero, Option.some.injEq] at hgk hwk hbk
          subst hgk; subst hwk; subst hbk
          refine ⟨henc_f, fun fsz' fal' hlay' => ?_⟩
          rw [hlay_f] at hlay'; cases hlay'; exact hlen_f
        | succ k' =>
          exact hbss_spec k' g w bs_g hgk hwk hbk
      · isplitl [Hsl_f Hsl_rest]
        · iapply (BigSepL2.bigSepL2_cons).mpr
          isplitl [Hsl_f]; · iexact Hsl_f
          iexact Hsl_rest
        · have h_ent : (val_valid (GF := GF) T env v fty ∗
              tuple_fields_valid (GF := GF) T env vs fs ⊢@{IProp GF}
              tuple_fields_valid (GF := GF) T env (v :: vs) ((foff, fty) :: fs)) := by
            conv => rhs; unfold tuple_fields_valid
          iapply h_ent
          isplitl [Hvalid_f]; · iexact Hvalid_f
          iexact Hvalid_rest

private theorem tuple_fields_bs_to_intervals {T : Type} [Target T] {GF : BundledGFunctors} [G : BasicMemGS T GF]
    (id : AllocId) (off : Offset) (dq : DFrac)
    (sized_fields : List (Offset × Ty)) (bss : List (List ByteVal))
    (hflay : ∀ f ∈ sized_fields, ∃ sz al, f.2.layout? T = some (.Sized sz al))
    (hpw : sized_fields.Pairwise (fun a b =>
      ∃ sza ala szb alb, a.2.layout? T = some (.Sized sza ala) ∧
        b.2.layout? T = some (.Sized szb alb) ∧
        (a.1.raw + sza.raw ≤ b.1.raw ∨ b.1.raw + szb.raw ≤ a.1.raw)))
    (hlen : bss.length = sized_fields.length)
    (hbss_len : ∀ (k : Nat) (f : Offset × Ty) (bs_f : List ByteVal) (fsz : Size) (fal : Align),
      sized_fields[k]? = some f → bss[k]? = some bs_f →
      f.2.layout? T = some (.Sized fsz fal) → bs_f.length = fsz.bytesNat) :
    ∃ f_iv : Offset × Size → List ByteVal,
      (∀ iv ∈ tupleFieldIntervals T sized_fields, (f_iv iv).length = iv.2.raw) ∧
      (∀ (k : Nat) (f : Offset × Ty) (bs_f : List ByteVal) (fsz : Size) (fal : Align),
        sized_fields[k]? = some f → bss[k]? = some bs_f →
        f.2.layout? T = some (.Sized fsz fal) → f_iv (f.1, fsz) = bs_f) ∧
      (([∗list] f; bs_f ∈ sized_fields; bss,
          alloc_slice_pts (T := T) id ⟨off.bytesNat + f.1.bytesNat⟩ dq bs_f) ⊢@{IProp GF}
        ([∗list] iv ∈ tupleFieldIntervals T sized_fields,
          alloc_slice_pts (T := T) id ⟨off.bytesNat + iv.1.bytesNat⟩ dq (f_iv iv))) := by
  let pairs := sized_fields.zip bss
  let f_iv : Offset × Size → List ByteVal := fun iv =>
    if iv.2.raw == 0 then []
    else match pairs.find? (fun p => p.1.1.raw == iv.1.raw &&
      match p.1.2.layout? T with | some (.Sized sz _) => sz.raw == iv.2.raw | _ => false) with
      | some p => p.2
      | none => List.replicate iv.2.raw .Uninit
  have hf_match : ∀ (k : Nat) (f : Offset × Ty) (bs_f : List ByteVal) (fsz : Size) (fal : Align),
      sized_fields[k]? = some f → bss[k]? = some bs_f →
      f.2.layout? T = some (.Sized fsz fal) → f_iv (f.1, fsz) = bs_f := by
    intro k f bs_f fsz fal hfk hbk hlay
    dsimp only [f_iv]
    by_cases hz : fsz.raw = 0
    · have hbeq : (fsz.raw == 0) = true := beq_iff_eq.mpr hz
      simp only [hbeq, ↓reduceIte]
      have hbs0 := hbss_len k f bs_f fsz fal hfk hbk hlay
      simp only [Size.bytesNat, hz] at hbs0
      exact (List.length_eq_zero_iff.mp hbs0).symm
    · have hbeq : (fsz.raw == 0) = false := beq_false_of_ne hz
      simp only [hbeq, Bool.false_eq_true, ↓reduceIte]
      have hmem : (f, bs_f) ∈ pairs := by
        have hp : (sized_fields.zip bss)[k]? = some (f, bs_f) :=
          List.getElem?_zip_eq_some.mpr ⟨hfk, hbk⟩
        exact List.mem_of_getElem? hp
      have hpred : (f.1.raw == f.1.raw &&
          match f.2.layout? T with | some (.Sized sz _) => sz.raw == fsz.raw | _ => false) = true := by
        simp [hlay]
      cases hfind : pairs.find? (fun p => p.1.1.raw == f.1.raw &&
          match p.1.2.layout? T with | some (.Sized sz _) => sz.raw == fsz.raw | _ => false) with
      | none =>
        exact absurd hpred (List.find?_eq_none.mp hfind (f, bs_f) hmem)
      | some q =>
        rcases q with ⟨g, bs_g⟩
        have hq_mem := List.mem_of_find?_eq_some hfind
        have hq_pred := List.find?_some hfind
        simp only [Bool.and_eq_true, beq_iff_eq] at hq_pred
        have hg_mem := (List.of_mem_zip hq_mem).1
        obtain ⟨k', hk'1, hget_zip⟩ := List.mem_iff_getElem.mp hq_mem
        have hzip_k' : pairs[k']? = some (g, bs_g) := List.getElem?_eq_some_iff.mpr ⟨hk'1, hget_zip⟩
        have hg_k' : sized_fields[k']? = some g := (List.getElem?_zip_eq_some.mp hzip_k').1
        have hbs_k' : bss[k']? = some bs_g := (List.getElem?_zip_eq_some.mp hzip_k').2
        obtain ⟨gsz, gal, hgl⟩ := hflay g hg_mem
        rw [hgl] at hq_pred
        have hgsz : gsz.raw = fsz.raw := beq_iff_eq.mp hq_pred.2
        have hg_off : g.1.raw = f.1.raw := hq_pred.1
        have hk_eq : k' = k := by
          apply Classical.byContradiction
          intro hne
          have hk'_sf : k' < sized_fields.length := (List.getElem?_eq_some_iff.mp hg_k').1
          have hk_sf : k < sized_fields.length := (List.getElem?_eq_some_iff.mp hfk).1
          have hgk_val : sized_fields[k']'hk'_sf = g := (List.getElem?_eq_some_iff.mp hg_k').2
          have hfk_val : sized_fields[k]'hk_sf = f := (List.getElem?_eq_some_iff.mp hfk).2
          rcases Nat.lt_trichotomy k' k with hlt | h_eq | hgt
          · have hrel := List.pairwise_iff_getElem.mp hpw k' k hk'_sf hk_sf hlt
            rw [hgk_val, hfk_val] at hrel
            obtain ⟨sza, ala, szb, alb, ha, hb, hor⟩ := hrel
            rw [hgl] at ha; cases ha
            rw [hlay] at hb; cases hb
            omega
          · exact hne h_eq
          · have hrel := List.pairwise_iff_getElem.mp hpw k k' hk_sf hk'_sf hgt
            rw [hfk_val, hgk_val] at hrel
            obtain ⟨sza, ala, szb, alb, ha, hb, hor⟩ := hrel
            rw [hlay] at ha; cases ha
            rw [hgl] at hb; cases hb
            omega
        subst hk_eq
        rcases Option.some.inj (hg_k'.symm.trans hfk) with rfl
        rcases Option.some.inj (hbs_k'.symm.trans hbk) with rfl
        rfl
  refine ⟨f_iv, ?_, hf_match, ?_⟩
  · intro iv hiv
    simp only [tupleFieldIntervals, List.mem_map] at hiv
    rcases hiv with ⟨f, hf_mem, rfl⟩
    obtain ⟨k, hk, hget_f⟩ := List.mem_iff_getElem.mp hf_mem
    have hfk : sized_fields[k]? = some f := List.getElem?_eq_some_iff.mpr ⟨hk, hget_f⟩
    have hk_b : k < bss.length := by rw [hlen]; exact hk
    have hbk : bss[k]? = some (bss[k]'hk_b) := List.getElem?_eq_some_iff.mpr ⟨hk_b, rfl⟩
    obtain ⟨fsz, fal, hlay⟩ := hflay f hf_mem
    rw [hlay]
    rw [hf_match k f (bss[k]'hk_b) fsz fal hfk hbk hlay]
    exact hbss_len k f (bss[k]'hk_b) fsz fal hfk hbk hlay
  · have hstep : ∀ (l1 : List (Offset × Ty)) (l2 : List (List ByteVal)),
        l2.length = l1.length →
        (∀ (k : Nat) (f : Offset × Ty) (bs_f : List ByteVal) (fsz : Size) (fal : Align),
          l1[k]? = some f → l2[k]? = some bs_f →
          f.2.layout? T = some (.Sized fsz fal) → f_iv (f.1, fsz) = bs_f) →
        (∀ f ∈ l1, ∃ sz al, f.2.layout? T = some (.Sized sz al)) →
        (([∗list] f; bs_f ∈ l1; l2,
            alloc_slice_pts (T := T) id ⟨off.bytesNat + f.1.bytesNat⟩ dq bs_f) ⊢@{IProp GF}
          ([∗list] iv ∈ tupleFieldIntervals T l1,
            alloc_slice_pts (T := T) id ⟨off.bytesNat + iv.1.bytesNat⟩ dq (f_iv iv))) := by
      intro l1 l2 hlen_l hmatch_l hflay_l
      induction l1 generalizing l2 with
      | nil =>
        cases l2 with
        | nil =>
          unfold tupleFieldIntervals
          simp only [List.map_nil]
          iintro _
          iapply (BigSepL.bigSepL_nil (PROP := IProp GF)).mpr
          itrivial
        | cons _ _ => simp at hlen_l
      | cons g gs ihg =>
        cases l2 with
        | nil => simp at hlen_l
        | cons b bs =>
          obtain ⟨gsz, gal, hgl⟩ := hflay_l g (by simp)
          have h0 := hmatch_l 0 g b gsz gal rfl rfl hgl
          have hih := ihg bs (by simpa using hlen_l)
            (fun k f bs_f fsz fal h1 h2 h3 => hmatch_l (k + 1) f bs_f fsz fal h1 h2 h3)
            (fun f hf => hflay_l f (List.mem_cons_of_mem _ hf))
          have hmap : tupleFieldIntervals T (g :: gs) =
              (g.1, gsz) :: tupleFieldIntervals T gs := by
            simp only [tupleFieldIntervals, List.map_cons, hgl]
          rw [hmap]
          iintro H
          icases (BigSepL2.bigSepL2_cons).mp $$ H with ⟨H0, Hrest⟩
          iapply (BigSepL.bigSepL_cons (PROP := IProp GF)).mpr
          isplitl [H0]
          · rw [h0]; iexact H0
          · iapply hih $$ Hrest
    exact hstep sized_fields bss hlen hf_match hflay

theorem tuple_fields_aligned_of_le_dvd (sized_fields : List (Offset × Ty)) (headLay : TupleHeadLayout)
    (T : Type) [Target T] (addr : Int)
    (hal : headLay.align.isAligned addr = true)
    (hle_dvd : ∀ f ∈ sized_fields, ∀ fsz fal, f.2.layout? T = some (.Sized fsz fal) →
      fal ≤ headLay.align ∧ fal.bytes ∣ f.1.bytes) :
    ∀ f ∈ sized_fields, ∀ fsz fal, f.2.layout? T = some (.Sized fsz fal) →
      fal.isAligned (addr + f.1.bytes) = true := by
  intro f hf fsz fal hlay
  obtain ⟨hle, hdvd⟩ := hle_dvd f hf fsz fal hlay
  exact Align.isAligned_add_of_le_of_dvd hle hal hdvd

theorem place_pts_tuple_split (T : Type) [Target T] {GF : BundledGFunctors} [G : BasicMemGS T GF]
    (env : GlobalEnv (BasicMem T)) (p : Place (BasicProvenance Unit)) (dq : DFrac)
    (vals : List (Value (BasicProvenance Unit)))
    (sized_fields : List (Offset × Ty)) (headLay : TupleHeadLayout)
    (hwf : (Ty.Tuple sized_fields headLay none).Wf T env.prog)
    (haligned : ∀ f ∈ sized_fields, ∀ fsz fal, f.2.layout? T = some (.Sized fsz fal) →
      fal.isAligned (p.ptr.thin_pointer.addr + f.1.bytes) = true) :
    place_pts T env p dq (.Tuple vals) (.Tuple sized_fields headLay none) ⊣⊢@{IProp GF}
      ∃ id, ∃ off, place_meta T p (.Tuple sized_fields headLay none) id off ∗
        ⌜vals.length = sized_fields.length⌝ ∗
        ([∗list] f; v ∈ sized_fields; vals, place_pts T env (placeOffset p f.1) dq v f.2) ∗
        ([∗list] g ∈ tuplePaddingGaps T headLay sized_fields,
          alloc_slice_pts (T := T) id ⟨off.bytesNat + g.1.bytesNat⟩ dq (List.replicate g.2.bytesNat .Uninit)) := by
  let tupleTy := Ty.Tuple sized_fields headLay none
  let totalSize := headLay.headSizeAndAlign.1
  let totalAlign := headLay.headSizeAndAlign.2
  have hlay_tup : tupleTy.layout? T = some (.Sized totalSize totalAlign) := rfl
  obtain ⟨hf_wf, hpw⟩ := Ty.wf_tuple_none T env.prog sized_fields headLay hwf
  obtain ⟨hiv_b, hiv_pw⟩ := tupleFieldIntervals_wf_props T env.prog sized_fields headLay hwf
  have hle_end : headLay.«end».raw ≤ totalSize.raw := Size.le_alignTo headLay.«end» headLay.align
  isplit
  · iintro Hpts
    icases (show place_pts T env p dq (.Tuple vals) tupleTy ⊢@{IProp GF}
        ∃ bs, ⌜tupleTy.encode T (.Tuple vals) = ITree.ret bs⌝ ∗
          place_pts_raw T env p dq bs tupleTy ∗ val_valid T env (.Tuple vals) tupleTy from by
      unfold place_pts; exact .rfl) $$ Hpts with ⟨%bs, %henc, Hraw, Hval⟩
    icases (place_pts_raw_iff_meta T env p dq bs tupleTy).mp $$ Hraw with
      ⟨%id, %off, %sz, %al, ⟨%hlay', %hlen_bs⟩, #Hm, Hsl⟩
    rw [hlay_tup] at hlay'; cases hlay'
    icases (show val_valid T env (.Tuple vals) tupleTy ⊢@{IProp GF}
        ⌜SpecList.len vals = SpecList.len sized_fields⌝ ∗ tuple_fields_valid T env vals sized_fields from by
      unfold val_valid; exact .rfl) $$ Hval with ⟨%hlen_vals, Hfv⟩
    have hlen_vals' : vals.length = sized_fields.length := Int.ofNat.inj hlen_vals
    have henc_tf : Ty.encodeTupleFields T sized_fields vals
        (List.replicate totalSize.bytesNat .Uninit) = ITree.ret bs := by
      unfold Ty.encode at henc
      obtain ⟨_, _, h1⟩ := panic_bind_eq_ret _ _ _ henc
      obtain ⟨_, _, h2⟩ := panic_bind_eq_ret _ _ _ h1
      exact h2
    have hspec := encodeTupleFields_getElem T env.prog sized_fields vals
      (List.replicate totalSize.bytesNat .Uninit) bs
      (fun f hf => (hf_wf f hf).1)
      (fun f hf => by
        obtain ⟨_, fsz, fal, hfl, hfb⟩ := hf_wf f hf
        exact ⟨fsz, fal, hfl, by simp [Size.bytesNat]; omega⟩)
      hpw henc_tf
    icases (alloc_slice_pts_split_intervals (T := T) id off dq totalSize
        (tupleFieldIntervals T sized_fields) bs hiv_b hiv_pw hlen_bs).mp $$ Hsl with ⟨Hivs, Hgaps⟩
    -- Transform `Hivs` + `Hfv` into `[∗list] f; v ∈ sized_fields; vals, place_pts ...`
    have hivs_to_fields : ∀ (l1 : List (Offset × Ty)) (l2 : List (Value (BasicProvenance Unit))) (k0 : Nat),
        l2.length = l1.length →
        (∀ f ∈ l1, f.2.Wf T env.prog ∧ ∃ sz al, f.2.layout? T = some (.Sized sz al)) →
        (∀ f ∈ l1, ∀ fsz fal, f.2.layout? T = some (.Sized fsz fal) →
          fal.isAligned (p.ptr.thin_pointer.addr + f.1.bytes) = true) →
        (∀ (k : Nat) (f : Offset × Ty) (v : Value (BasicProvenance Unit)) (fsz : Size) (fal : Align),
          l1[k]? = some f → l2[k]? = some v → f.2.layout? T = some (.Sized fsz fal) →
          ∃ bs_f, f.2.encode T v = ITree.ret bs_f ∧
            bs_f.length = fsz.bytesNat ∧
            subsliceBytes bs f.1.bytesNat fsz.bytesNat = bs_f) →
        ⊢@{IProp GF} place_meta T p tupleTy id off -∗
        ([∗list] iv ∈ tupleFieldIntervals T l1,
            alloc_slice_pts (T := T) id ⟨off.bytesNat + iv.1.bytesNat⟩ dq
              (subsliceBytes bs iv.1.bytesNat iv.2.bytesNat)) ∗
          tuple_fields_valid T env l2 l1 -∗
        ([∗list] f; v ∈ l1; l2, place_pts T env (placeOffset p f.1) dq v f.2) := by
      intro l1 l2 k0 hlen_l hfwf_l hfal_l hsub_l
      induction l1 generalizing l2 with
      | nil =>
        cases l2 with
        | nil =>
          iintro _ _
          iapply (BigSepL2.bigSepL2_nil).mpr; itrivial
        | cons _ _ => simp at hlen_l
      | cons f fs ih =>
        cases l2 with
        | nil => simp at hlen_l
        | cons v vs =>
          rcases f with ⟨foff, fty⟩
          obtain ⟨_, fsz, fal, hfl⟩ := hfwf_l (foff, fty) (by simp)
          have hal_f := hfal_l (foff, fty) (by simp) fsz fal hfl
          obtain ⟨bs_f, henc_f, hlen_f, hsub_f⟩ := hsub_l 0 (foff, fty) v fsz fal rfl rfl hfl
          have hih := ih vs (by simpa using hlen_l)
            (fun g hg => hfwf_l g (List.mem_cons_of_mem _ hg))
            (fun g hg => hfal_l g (List.mem_cons_of_mem _ hg))
            (fun k g w gsz gal h1 h2 h3 => hsub_l (k + 1) g w gsz gal h1 h2 h3)
          have hmap : tupleFieldIntervals T ((foff, fty) :: fs) =
              (foff, fsz) :: tupleFieldIntervals T fs := by
            simp only [tupleFieldIntervals, List.map_cons, hfl]
          rw [hmap]
          unfold tuple_fields_valid
          iintro #Hm_f ⟨Hiv_all, ⟨Hv, Hvs⟩⟩
          icases (BigSepL.bigSepL_cons (PROP := IProp GF)).mp $$ Hiv_all with ⟨Hiv0, Hiv_rest⟩
          iapply (BigSepL2.bigSepL2_cons).mpr
          isplitl [Hiv0 Hv]
          · unfold place_pts
            iexists bs_f
            isplitr; · ipureintro; exact henc_f
            isplitl [Hiv0]
            · iapply (place_pts_raw_iff_meta T env (placeOffset p foff) dq bs_f fty).mpr
              iexists id, ⟨off.bytesNat + foff.bytesNat⟩, fsz, fal
              isplitr; · ipureintro; exact ⟨hfl, hlen_f⟩
              isplitr
              · ihave Hm_shift := (place_meta_shift (GF := GF) T p tupleTy fty id off foff fsz fal hfl
                  (by simpa [placeOffset_addr] using hal_f)) $$ Hm_f
                iexact Hm_shift
              · rw [← hsub_f]; iexact Hiv0
            · iexact Hv
          · iapply hih $$ Hm_f
            isplitl [Hiv_rest]; · iexact Hiv_rest
            iexact Hvs
    have hgap_uninit : (([∗list] g ∈ tuplePaddingGaps T headLay sized_fields,
          alloc_slice_pts (T := T) id ⟨off.bytesNat + g.1.bytesNat⟩ dq
            (subsliceBytes bs g.1.bytesNat g.2.bytesNat)) : IProp GF) =
        ([∗list] g ∈ tuplePaddingGaps T headLay sized_fields,
          alloc_slice_pts (T := T) id ⟨off.bytesNat + g.1.bytesNat⟩ dq
            (List.replicate g.2.bytesNat .Uninit)) := by
      apply BigSepL.bigSepL_eq
      intro k g hg
      have hg_b := complementGaps_mem_bounded totalSize (tupleFieldIntervals T sized_fields)
        hiv_b hiv_pw g (List.mem_of_getElem? hg)
      have hsub_eq : subsliceBytes bs g.1.bytesNat g.2.bytesNat = List.replicate g.2.bytesNat .Uninit := by
        apply List.ext_getElem
        · rw [subsliceBytes_length bs g.1.bytesNat g.2.bytesNat (by rw [hlen_bs]; exact hg_b.1),
            List.length_replicate]
        · intro j hj1 hj2
          rw [subsliceBytes_getElem bs g.1.bytesNat g.2.bytesNat j hj1, List.getElem_replicate]
          have hj_lt : j < g.2.raw := by simpa [List.length_replicate, Size.bytesNat] using hj2
          have hidx_lt : g.1.raw + j < (List.replicate totalSize.bytesNat (AbstractByte.Uninit : ByteVal)).length := by
            simp only [List.length_replicate, Size.bytesNat]; omega
          have hnot_f : ∀ f ∈ sized_fields, ∀ fsz fal, f.2.layout? T = some (.Sized fsz fal) →
              ¬ (f.1.raw ≤ g.1.raw + j ∧ g.1.raw + j < f.1.raw + fsz.raw) := by
            intro f hf fsz fal hfl
            have hiv_mem : (f.1, fsz) ∈ tupleFieldIntervals T sized_fields := by
              simp only [tupleFieldIntervals, List.mem_map]
              exact ⟨f, hf, by simp [hfl]⟩
            have hdisj := hg_b.2 (f.1, fsz) hiv_mem
            dsimp only at hdisj
            omega
          have hget_bs := hspec.2.2.2 (g.1.raw + j) hidx_lt hnot_f
          simpa [Size.bytesNat] using hget_bs
      rw [hsub_eq]
    iexists id, off
    isplitr; · iexact Hm
    isplitr; · ipureintro; exact hlen_vals'
    isplitl [Hivs Hfv]
    · iapply (hivs_to_fields sized_fields vals 0 hlen_vals'
        (fun f hf => let ⟨h1, sz, al, hl, _⟩ := hf_wf f hf; ⟨h1, sz, al, hl⟩)
        haligned hspec.2.2.1) $$ Hm
      isplitl [Hivs]; · iexact Hivs
      iexact Hfv
    · unfold tuplePaddingGaps at hgap_uninit ⊢
      rw [← hgap_uninit]
      iexact Hgaps
  · iintro ⟨%id, %off, #Hm, %hlen_vals, Hfields, Hgaps⟩
    icases (tuple_fields_bigSepL2_to_intervals (GF := GF) env p dq id off tupleTy sized_fields vals
      (fun f hf => let ⟨hw1, fsz, fal, hl, _⟩ := hf_wf f hf; ⟨hw1, fsz, fal, hl⟩)) $$ Hm Hfields with
      ⟨%bss, ⟨%hbss_len, _, %hbss_spec⟩, Hsl_fields, Hfv⟩
    obtain ⟨f_iv, hfiv_len, hfiv_eq, hconv⟩ := tuple_fields_bs_to_intervals (GF := GF) id off dq sized_fields bss
      (fun f hf => let ⟨_, fsz, fal, hl, _⟩ := hf_wf f hf; ⟨fsz, fal, hl⟩) hpw hbss_len
      (fun k f bs_f fsz fal h1 h2 h3 =>
        have hk : k < sized_fields.length := (List.getElem?_eq_some_iff.mp h1).1
        (hbss_spec k f (vals[k]'(by omega)) bs_f h1
          (List.getElem?_eq_some_iff.mpr ⟨by omega, rfl⟩) h2).2 fsz fal h3)
    ihave Hivs := hconv $$ Hsl_fields
    have hg_len : ∀ g ∈ tuplePaddingGaps T headLay sized_fields,
        (List.replicate g.2.bytesNat (AbstractByte.Uninit : ByteVal)).length = g.2.raw :=
      fun g _ => List.length_replicate
    icases (alloc_slice_pts_recombine_intervals (T := T) id off dq totalSize
        (tupleFieldIntervals T sized_fields) f_iv (fun g => List.replicate g.2.bytesNat .Uninit)
        hiv_b hiv_pw hfiv_len hg_len) $$ [Hivs Hgaps] with
      ⟨%full_bs, ⟨%hfull_len, %hsub_ivs, %hsub_gaps⟩, Hfull_sl⟩
    · isplitl [Hivs]; · iexact Hivs
      icases (show ([∗list] g ∈ tuplePaddingGaps T headLay sized_fields,
          alloc_slice_pts (T := T) id ⟨off.bytesNat + g.1.bytesNat⟩ dq
            (List.replicate g.2.bytesNat AbstractByte.Uninit)) ⊢@{IProp GF}
          ([∗list] g ∈ complementGaps totalSize (tupleFieldIntervals T sized_fields),
          alloc_slice_pts (T := T) id ⟨off.bytesNat + g.1.bytesNat⟩ dq
            (List.replicate g.2.bytesNat AbstractByte.Uninit)) from .rfl) $$ Hgaps with Hgaps'
      iexact Hgaps'
    have henc_tf : Ty.encodeTupleFields T sized_fields vals
        (List.replicate totalSize.bytesNat .Uninit) = ITree.ret full_bs := by
      refine encodeTupleFields_of_subslice T env.prog sized_fields vals
        (List.replicate totalSize.bytesNat .Uninit) full_bs
        (fun f hf => (hf_wf f hf).1)
        (fun f hf => by
          obtain ⟨_, fsz, fal, hfl, hfb⟩ := hf_wf f hf
          exact ⟨fsz, fal, hfl, by simp [Size.bytesNat]; omega⟩)
        hpw hlen_vals (by simp [Size.bytesNat, hfull_len]) ?_ ?_
      · intro k f v fsz fal hfk hvk hfl
        have hk_lt : k < bss.length := by rw [hbss_len]; exact (List.getElem?_eq_some_iff.mp hfk).1
        let bs_f := bss[k]'hk_lt
        have hbk : bss[k]? = some bs_f := List.getElem?_eq_some_iff.mpr ⟨hk_lt, rfl⟩
        obtain ⟨henc_f, _⟩ := hbss_spec k f v bs_f hfk hvk hbk
        have hiv_mem : (f.1, fsz) ∈ tupleFieldIntervals T sized_fields := by
          simp only [tupleFieldIntervals, List.mem_map]
          exact ⟨f, List.mem_of_getElem? hfk, by simp [hfl]⟩
        refine ⟨bs_f, henc_f, ?_⟩
        rw [hsub_ivs (f.1, fsz) hiv_mem, hfiv_eq k f bs_f fsz fal hfk hbk hfl]
      · intro idx hidx hnot
        have hidx_lt : idx < totalSize.raw := by simpa [Size.bytesNat] using hidx
        rw [List.getElem_replicate]
        rcases complementGaps_cover totalSize (tupleFieldIntervals T sized_fields) hiv_b hiv_pw idx hidx_lt with
          ⟨iv, hiv_mem, hlo, hhi⟩ | ⟨g, hg_mem, hlo, hhi⟩
        · exfalso
          simp only [tupleFieldIntervals, List.mem_map] at hiv_mem
          rcases hiv_mem with ⟨f, hf_mem, rfl⟩
          obtain ⟨_, fsz, fal, hfl, _⟩ := hf_wf f hf_mem
          rw [hfl] at hlo hhi
          exact hnot f hf_mem fsz fal hfl ⟨hlo, hhi⟩
        · have hj : idx - g.1.raw < (subsliceBytes full_bs g.1.bytesNat g.2.bytesNat).length := by
            rw [hsub_gaps g hg_mem, List.length_replicate]; simp only [Size.bytesNat]; omega
          have hget := subsliceBytes_getElem full_bs g.1.bytesNat g.2.bytesNat (idx - g.1.raw) hj
          have hadd : g.1.bytesNat + (idx - g.1.raw) = idx := by simp [Size.bytesNat]; omega
          simp only [hadd] at hget
          have hsub_get : (subsliceBytes full_bs g.1.bytesNat g.2.bytesNat)[idx - g.1.raw]? =
              some AbstractByte.Uninit := by
            rw [hsub_gaps g hg_mem, List.getElem?_replicate]
            have hlt : idx - g.1.raw < g.2.bytesNat := by simp [Size.bytesNat]; omega
            simp [hlt]
          have hget_some : (subsliceBytes full_bs g.1.bytesNat g.2.bytesNat)[idx - g.1.raw]? =
              some full_bs[idx] := by
            rw [List.getElem?_eq_some_iff]
            exact ⟨hj, hget⟩
          exact Option.some.inj (hget_some.symm.trans hsub_get)
    have henc_tup : tupleTy.encode T (.Tuple vals) = ITree.ret full_bs := by
      unfold Ty.encode assertM
      simp only [Option.isNone_none, ↓reduceIte, SpecList.len, hlen_vals, beq_self_eq_true, Size.bytesNat,
        Pure.pure, Bind.bind, ITree.pure, ITree.bind]
      simpa [Size.bytesNat] using henc_tf
    unfold place_pts
    iexists full_bs
    isplitr; · ipureintro; exact henc_tup
    isplitl [Hfull_sl]
    · iapply (place_pts_raw_iff_meta T env p dq full_bs tupleTy).mpr
      iexists id, off, totalSize, totalAlign
      isplitr; · ipureintro; exact ⟨hlay_tup, hfull_len⟩
      isplitr; · iexact Hm
      iexact Hfull_sl
    · unfold val_valid
      isplitr; · ipureintro; simp [SpecList.len, hlen_vals]
      iexact Hfv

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

private theorem complementGaps_pairwise (totalSize : Size) (ivs : List (Offset × Size))
    (hb : ∀ iv ∈ ivs, iv.1.raw + iv.2.raw ≤ totalSize.raw)
    (hpw : ivs.Pairwise (fun a b => a.1.raw + a.2.raw ≤ b.1.raw ∨ b.1.raw + b.2.raw ≤ a.1.raw)) :
    (complementGaps totalSize ivs).Pairwise (fun a b => a.1.raw + a.2.raw ≤ b.1.raw) := by
  unfold complementGaps
  have hperm := sortIntervals_perm ivs
  exact complementGapsSorted_pairwise 0 totalSize (sortIntervals ivs) (Nat.zero_le _)
    (fun _ _ => Nat.zero_le _) (fun x hx => hb x (hperm.mem_iff.mp hx))
    (sortIntervals_pairwise ivs hpw)

private theorem bigSepL_slice_to_exists_slice {T : Type} [Target T] {GF : BundledGFunctors} [G : BasicMemGS T GF]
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

private theorem bigSepL_exists_slice_extract {T : Type} [Target T] {GF : BundledGFunctors} [G : BasicMemGS T GF]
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

private theorem tuple_fields_uninit_to_bss {T : Type} [Target T] {GF : BundledGFunctors} [G : BasicMemGS T GF]
    (env : GlobalEnv (BasicMem T)) (p : Place (BasicProvenance Unit)) (dq : DFrac)
    (id : AllocId) (off : Offset) (baseTy : Ty) (sized_fields : List (Offset × Ty))
    (hfwf : ∀ f ∈ sized_fields, ∃ sz al, f.2.layout? T = some (.Sized sz al)) :
    ⊢@{IProp GF} place_meta T p baseTy id off -∗
      ([∗list] f ∈ sized_fields, place_pts_uninit T env (placeOffset p f.1) dq f.2) -∗
      ∃ bss : List (List ByteVal),
        ⌜bss.length = sized_fields.length ∧
          ∀ (k : Nat) (f : Offset × Ty) (bs_f : List ByteVal) (fsz : Size) (fal : Align),
            sized_fields[k]? = some f → bss[k]? = some bs_f →
            f.2.layout? T = some (.Sized fsz fal) → bs_f.length = fsz.bytesNat⌝ ∗
        ([∗list] f; bs_f ∈ sized_fields; bss,
          alloc_slice_pts (T := T) id ⟨off.bytesNat + f.1.bytesNat⟩ dq bs_f) := by
  induction sized_fields with
  | nil =>
    iintro _ _
    iexists []
    isplitr; · ipureintro; exact ⟨rfl, fun _ _ _ _ _ h => by simp at h⟩
    iapply (BigSepL2.bigSepL2_nil).mpr; itrivial
  | cons f fs ih =>
    rcases f with ⟨foff, fty⟩
    obtain ⟨fsz_f, fal_f, hlay_f⟩ := hfwf (foff, fty) (by simp)
    have hih := ih (fun g hg => hfwf g (List.mem_cons_of_mem _ hg))
    iintro #Hm Hlist
    icases (BigSepL.bigSepL_cons (PROP := IProp GF)).mp $$ Hlist with ⟨Hf, Hrest⟩
    icases hih $$ Hm Hrest with ⟨%bss, ⟨%hbss_len, %hbss_spec⟩, Hsl_rest⟩
    icases (show place_pts_uninit T env (placeOffset p foff) dq fty ⊢@{IProp GF}
        ∃ bs_f, place_pts_raw T env (placeOffset p foff) dq bs_f fty from by
      unfold place_pts_uninit; exact .rfl) $$ Hf with ⟨%bs_f, Hraw_f⟩
    icases (place_pts_raw_iff_meta T env (placeOffset p foff) dq bs_f fty).mp $$ Hraw_f with
      ⟨%id_f, %off_f, %fsz', %fal', ⟨%hlay', %hlen'⟩, #Hm_f, Hsl_f⟩
    rw [hlay_f] at hlay'; cases hlay'
    icases place_meta_layout_size T (placeOffset p foff) fty id_f off_f $$ Hm_f with
      ⟨⟨%fsz'', %fal'', %hlay'', %hal_f⟩, _⟩
    rw [hlay_f] at hlay''; cases hlay''
    have hm_shift := place_meta_shift (GF := GF) T p baseTy fty id off foff
      fsz_f fal_f hlay_f (by simpa [placeOffset_addr] using hal_f)
    ihave #Hm_shift := hm_shift $$ Hm
    ihave %heq := place_meta_agree T (placeOffset p foff) fty id_f id off_f ⟨off.bytesNat + foff.bytesNat⟩ $$ Hm_f Hm_shift
    obtain ⟨rfl, rfl⟩ := heq
    iexists (bs_f :: bss)
    isplitr
    · ipureintro
      refine ⟨by simp [hbss_len], fun k g bs_g fsz gal hgk hbk hgl => ?_⟩
      cases k with
      | zero =>
        simp only [List.getElem?_cons_zero, Option.some.injEq] at hgk hbk
        subst hgk; subst hbk
        rw [hlay_f] at hgl; cases hgl; exact hlen'
      | succ k' => exact hbss_spec k' g bs_g fsz gal hgk hbk hgl
    · iapply (BigSepL2.bigSepL2_cons).mpr
      isplitl [Hsl_f]; · iexact Hsl_f
      iexact Hsl_rest

/-- Full-split decomposition of `place_pts_uninit` for a sized tuple `.Tuple sized_fields headLay none`
into per-field `place_pts_uninit` plus raw padding byte slices. -/
theorem place_pts_uninit_tuple_split (T : Type) [Target T] {GF : BundledGFunctors} [G : BasicMemGS T GF]
    (env : GlobalEnv (BasicMem T)) (p : Place (BasicProvenance Unit)) (dq : DFrac)
    (sized_fields : List (Offset × Ty)) (headLay : TupleHeadLayout)
    (hwf : (Ty.Tuple sized_fields headLay none).Wf T env.prog)
    (haligned : ∀ f ∈ sized_fields, ∀ fsz fal, f.2.layout? T = some (.Sized fsz fal) →
      fal.isAligned (p.ptr.thin_pointer.addr + f.1.bytes) = true) :
    place_pts_uninit T env p dq (.Tuple sized_fields headLay none) ⊣⊢@{IProp GF}
      ∃ id, ∃ off, place_meta T p (.Tuple sized_fields headLay none) id off ∗
        ([∗list] f ∈ sized_fields, place_pts_uninit T env (placeOffset p f.1) dq f.2) ∗
        ([∗list] g ∈ tuplePaddingGaps T headLay sized_fields,
          ∃ g_bs : List ByteVal, ⌜g_bs.length = g.2.bytesNat⌝ ∗
            alloc_slice_pts (T := T) id ⟨off.bytesNat + g.1.bytesNat⟩ dq g_bs) := by
  let tupleTy := Ty.Tuple sized_fields headLay none
  let totalSize := headLay.headSizeAndAlign.1
  let totalAlign := headLay.headSizeAndAlign.2
  have hlay_tup : tupleTy.layout? T = some (.Sized totalSize totalAlign) := rfl
  obtain ⟨hf_wf, hpw⟩ := Ty.wf_tuple_none T env.prog sized_fields headLay hwf
  obtain ⟨hiv_b, hiv_pw⟩ := tupleFieldIntervals_wf_props T env.prog sized_fields headLay hwf
  have hle_end : headLay.«end».raw ≤ totalSize.raw := Size.le_alignTo headLay.«end» headLay.align
  isplit
  · iintro Hun
    icases (show place_pts_uninit T env p dq tupleTy ⊢@{IProp GF}
        ∃ bs, place_pts_raw T env p dq bs tupleTy from by
      unfold place_pts_uninit; exact .rfl) $$ Hun with ⟨%bs, Hraw⟩
    icases (place_pts_raw_iff_meta T env p dq bs tupleTy).mp $$ Hraw with
      ⟨%id, %off, %sz, %al, ⟨%hlay', %hlen_bs'⟩, #Hm, Hsl⟩
    rw [hlay_tup] at hlay'; cases hlay'
    icases (alloc_slice_pts_split_intervals (T := T) id off dq totalSize
        (tupleFieldIntervals T sized_fields) bs hiv_b hiv_pw hlen_bs').mp $$ Hsl with ⟨Hivs, Hgaps⟩
    have hivs_to_uninit : ∀ (l1 : List (Offset × Ty)),
        (∀ f ∈ l1, ∃ sz al, f.2.layout? T = some (.Sized sz al) ∧ f.1.raw + sz.raw ≤ totalSize.raw) →
        (∀ f ∈ l1, ∀ fsz fal, f.2.layout? T = some (.Sized fsz fal) →
          fal.isAligned (p.ptr.thin_pointer.addr + f.1.bytes) = true) →
        ⊢@{IProp GF} place_meta T p tupleTy id off -∗
        ([∗list] iv ∈ tupleFieldIntervals T l1,
          alloc_slice_pts (T := T) id ⟨off.bytesNat + iv.1.bytesNat⟩ dq
            (subsliceBytes bs iv.1.bytesNat iv.2.bytesNat)) -∗
        ([∗list] f ∈ l1, place_pts_uninit T env (placeOffset p f.1) dq f.2) := by
      intro l1 hfl_l hfal_l
      induction l1 with
      | nil =>
        iintro _ _
        unfold tupleFieldIntervals; simp only [List.map_nil]
        iapply (BigSepL.bigSepL_nil (PROP := IProp GF)).mpr; itrivial
      | cons f fs ih =>
        rcases f with ⟨foff, fty⟩
        obtain ⟨fsz, fal, hfl, hbound⟩ := hfl_l (foff, fty) (by simp)
        have hal_f := hfal_l (foff, fty) (by simp) fsz fal hfl
        have hih := ih (fun g hg => hfl_l g (List.mem_cons_of_mem _ hg))
          (fun g hg => hfal_l g (List.mem_cons_of_mem _ hg))
        have hmap : tupleFieldIntervals T ((foff, fty) :: fs) =
            (foff, fsz) :: tupleFieldIntervals T fs := by simp [tupleFieldIntervals, hfl]
        rw [hmap]
        iintro #Hm_f Hiv_all
        icases (BigSepL.bigSepL_cons (PROP := IProp GF)).mp $$ Hiv_all with ⟨Hiv0, Hiv_rest⟩
        iapply (BigSepL.bigSepL_cons (PROP := IProp GF)).mpr
        isplitl [Hiv0]
        · have hsub_len : (subsliceBytes bs foff.bytesNat fsz.bytesNat).length = fsz.bytesNat :=
            subsliceBytes_length bs foff.bytesNat fsz.bytesNat (by rw [hlen_bs']; simp [Size.bytesNat]; omega)
          iapply (show (place_pts_raw T env (placeOffset p foff) dq
              (subsliceBytes bs foff.bytesNat fsz.bytesNat) fty) ⊢@{IProp GF}
              place_pts_uninit T env (placeOffset p foff) dq fty from by
            exact place_pts_raw_to_uninit T env _ dq _ fty)
          iapply (place_pts_raw_iff_meta T env (placeOffset p foff) dq _ fty).mpr
          iexists id, ⟨off.bytesNat + foff.bytesNat⟩, fsz, fal
          isplitr; · ipureintro; exact ⟨hfl, hsub_len⟩
          isplitr
          · ihave Hm_shift := (place_meta_shift (GF := GF) T p tupleTy fty id off foff fsz fal hfl
              (by simpa [placeOffset_addr] using hal_f)) $$ Hm_f
            iexact Hm_shift
          · iexact Hiv0
        · iapply hih $$ Hm_f Hiv_rest
    iexists id, off
    isplitr; · iexact Hm
    isplitl [Hivs]
    · iapply (hivs_to_uninit sized_fields
        (fun f hf => let ⟨_, fsz, fal, hl, hb⟩ := hf_wf f hf; ⟨fsz, fal, hl, by omega⟩)
        haligned) $$ Hm Hivs
    · unfold tuplePaddingGaps
      iapply (bigSepL_slice_to_exists_slice (GF := GF) id off dq bs
        (complementGaps totalSize (tupleFieldIntervals T sized_fields)) (fun g hg => by
          have hg_b := complementGaps_mem_bounded totalSize (tupleFieldIntervals T sized_fields)
            hiv_b hiv_pw g hg
          rw [hlen_bs']; exact hg_b.1)) $$ Hgaps
  · iintro ⟨%id, %off, #Hm, Hfields, Hgaps⟩
    icases (tuple_fields_uninit_to_bss (GF := GF) env p dq id off tupleTy sized_fields
      (fun f hf => let ⟨_, fsz, fal, hl, _⟩ := hf_wf f hf; ⟨fsz, fal, hl⟩)) $$ Hm Hfields with
      ⟨%bss, ⟨%hbss_len, %hbss_spec⟩, Hsl_fields⟩
    obtain ⟨f_iv, hfiv_len, _, hconv⟩ := tuple_fields_bs_to_intervals (GF := GF) id off dq sized_fields bss
      (fun f hf => let ⟨_, fsz, fal, hl, _⟩ := hf_wf f hf; ⟨fsz, fal, hl⟩) hpw hbss_len hbss_spec
    ihave Hivs := hconv $$ Hsl_fields
    have hpw_gaps := complementGaps_pairwise totalSize (tupleFieldIntervals T sized_fields) hiv_b hiv_pw
    icases (bigSepL_exists_slice_extract (GF := GF) id off dq (tuplePaddingGaps T headLay sized_fields) hpw_gaps) $$ Hgaps with
      ⟨%g_fn, %hg_len, Hgaps_sl⟩
    have hg_len' : ∀ g ∈ complementGaps totalSize (tupleFieldIntervals T sized_fields), (g_fn g).length = g.2.raw :=
      hg_len
    icases (alloc_slice_pts_recombine_intervals (T := T) id off dq totalSize
        (tupleFieldIntervals T sized_fields) f_iv g_fn hiv_b hiv_pw hfiv_len hg_len') $$ [Hivs Hgaps_sl] with
      ⟨%full_bs, ⟨%hfull_len, _, _⟩, Hfull_sl⟩
    · isplitl [Hivs]; · iexact Hivs
      icases (show ([∗list] g ∈ tuplePaddingGaps T headLay sized_fields,
          alloc_slice_pts (T := T) id ⟨off.bytesNat + g.1.bytesNat⟩ dq (g_fn g)) ⊢@{IProp GF}
          ([∗list] g ∈ complementGaps totalSize (tupleFieldIntervals T sized_fields),
          alloc_slice_pts (T := T) id ⟨off.bytesNat + g.1.bytesNat⟩ dq (g_fn g)) from .rfl) $$ Hgaps_sl with Hgaps'
      iexact Hgaps'
    iapply (place_pts_raw_to_uninit T env p dq full_bs tupleTy)
    iapply (place_pts_raw_iff_meta T env p dq full_bs tupleTy).mpr
    iexists id, off, totalSize, totalAlign
    isplitr; · ipureintro; exact ⟨hlay_tup, hfull_len⟩
    isplitr; · iexact Hm
    iexact Hfull_sl

/-- Single-field read accessor for a sized tuple `.Tuple sized_fields headLay none` (arbitrary `dq`),
framing away all other fields and hiding padding byte slices inside the returned wand. -/
theorem place_pts_tuple_field_acc_read (T : Type) [Target T] {GF : BundledGFunctors} [G : BasicMemGS T GF]
    (env : GlobalEnv (BasicMem T)) (p : Place (BasicProvenance Unit)) (dq : DFrac)
    (vals : List (Value (BasicProvenance Unit)))
    (sized_fields : List (Offset × Ty)) (headLay : TupleHeadLayout)
    (i : Nat) (foff : Offset) (fty : Ty)
    (hwf : (Ty.Tuple sized_fields headLay none).Wf T env.prog)
    (haligned : ∀ f ∈ sized_fields, ∀ fsz fal, f.2.layout? T = some (.Sized fsz fal) →
      fal.isAligned (p.ptr.thin_pointer.addr + f.1.bytes) = true)
    (hfield : sized_fields[i]? = some (foff, fty)) :
    place_pts T env p dq (.Tuple vals) (.Tuple sized_fields headLay none) ⊢@{IProp GF}
      ∃ v_i : Value (BasicProvenance Unit),
        ⌜vals[i]? = some v_i⌝ ∗
        place_pts T env (placeOffset p foff) dq v_i fty ∗
        (place_pts T env (placeOffset p foff) dq v_i fty -∗
          place_pts T env p dq (.Tuple vals) (.Tuple sized_fields headLay none)) := by
  have hi_sf := (List.getElem?_eq_some_iff.mp hfield).1
  iintro Hpts
  icases (place_pts_tuple_split T env p dq vals sized_fields headLay hwf haligned).mp $$ Hpts with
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
  iapply (place_pts_tuple_split T env p dq vals sized_fields headLay hwf haligned).mpr
  iexists id, off
  isplitr; · iexact Hm
  isplitr; · ipureintro; exact hlen
  isplitl [Hfields']; · iexact Hfields'
  iexact Hgaps

/-- Single-field write accessor for a sized tuple `.Tuple sized_fields headLay none` (`dq = .own 1`),
allowing field `i` to be updated to any value `v_i'` while hiding all other fields and padding bytes. -/
theorem place_pts_tuple_field_acc_write (T : Type) [Target T] {GF : BundledGFunctors} [G : BasicMemGS T GF]
    (env : GlobalEnv (BasicMem T)) (p : Place (BasicProvenance Unit))
    (vals : List (Value (BasicProvenance Unit)))
    (sized_fields : List (Offset × Ty)) (headLay : TupleHeadLayout)
    (i : Nat) (foff : Offset) (fty : Ty)
    (hwf : (Ty.Tuple sized_fields headLay none).Wf T env.prog)
    (haligned : ∀ f ∈ sized_fields, ∀ fsz fal, f.2.layout? T = some (.Sized fsz fal) →
      fal.isAligned (p.ptr.thin_pointer.addr + f.1.bytes) = true)
    (hfield : sized_fields[i]? = some (foff, fty)) :
    place_pts T env p (.own 1) (.Tuple vals) (.Tuple sized_fields headLay none) ⊢@{IProp GF}
      ∃ v_i : Value (BasicProvenance Unit),
        ⌜vals[i]? = some v_i⌝ ∗
        place_pts T env (placeOffset p foff) (.own 1) v_i fty ∗
        (∀ v_i' : Value (BasicProvenance Unit),
          place_pts T env (placeOffset p foff) (.own 1) v_i' fty -∗
          place_pts T env p (.own 1) (.Tuple (vals.set i v_i')) (.Tuple sized_fields headLay none)) := by
  obtain ⟨hi_sf, hget_sf⟩ := List.getElem?_eq_some_iff.mp hfield
  iintro Hpts
  icases (place_pts_tuple_split T env p (.own 1) vals sized_fields headLay hwf haligned).mp $$ Hpts with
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
  iapply (place_pts_tuple_split T env p (.own 1) (vals.set i v_i') sized_fields headLay hwf haligned).mpr
  iexists id, off
  isplitr; · iexact Hm
  isplitr; · ipureintro; simp [hlen]
  isplitl [Hfields']
  · iapply (show ([∗list] f; v ∈ sized_fields.set i (foff, fty); vals.set i v_i',
        place_pts T env (placeOffset p f.1) (.own 1) v f.2) ⊢@{IProp GF}
      ([∗list] f; v ∈ sized_fields; vals.set i v_i',
        place_pts T env (placeOffset p f.1) (.own 1) v f.2) from by rw [hset_sf])
    iexact Hfields'
  · iexact Hgaps

/-- Single-field accessor for `place_pts_uninit` of a sized tuple, framing away all other fields and padding bytes. -/
theorem place_pts_uninit_tuple_field_acc (T : Type) [Target T] {GF : BundledGFunctors} [G : BasicMemGS T GF]
    (env : GlobalEnv (BasicMem T)) (p : Place (BasicProvenance Unit)) (dq : DFrac)
    (sized_fields : List (Offset × Ty)) (headLay : TupleHeadLayout)
    (i : Nat) (foff : Offset) (fty : Ty)
    (hwf : (Ty.Tuple sized_fields headLay none).Wf T env.prog)
    (haligned : ∀ f ∈ sized_fields, ∀ fsz fal, f.2.layout? T = some (.Sized fsz fal) →
      fal.isAligned (p.ptr.thin_pointer.addr + f.1.bytes) = true)
    (hfield : sized_fields[i]? = some (foff, fty)) :
    place_pts_uninit T env p dq (.Tuple sized_fields headLay none) ⊢@{IProp GF}
      place_pts_uninit T env (placeOffset p foff) dq fty ∗
      (place_pts_uninit T env (placeOffset p foff) dq fty -∗
        place_pts_uninit T env p dq (.Tuple sized_fields headLay none)) := by
  obtain ⟨hi_sf, hget_sf⟩ := List.getElem?_eq_some_iff.mp hfield
  iintro Hun
  icases (place_pts_uninit_tuple_split T env p dq sized_fields headLay hwf haligned).mp $$ Hun with
    ⟨%id, %off, #Hm, Hfields, Hgaps⟩
  icases (BigSepL.bigSepL_lookup_acc hfield) $$ Hfields with ⟨Hf, Hclose⟩
  isplitl [Hf]; · iexact Hf
  iintro Hf'
  ihave Hfields' := Hclose $$ %(foff, fty) Hf'
  have hset_sf : sized_fields.set i (foff, fty) = sized_fields := by
    rw [← hget_sf]; exact List.set_getElem_self hi_sf
  iapply (place_pts_uninit_tuple_split T env p dq sized_fields headLay hwf haligned).mpr
  iexists id, off
  isplitr; · iexact Hm
  isplitl [Hfields']
  · iapply (show ([∗list] f ∈ sized_fields.set i (foff, fty),
        place_pts_uninit T env (placeOffset p f.1) dq f.2) ⊢@{IProp GF}
      ([∗list] f ∈ sized_fields,
        place_pts_uninit T env (placeOffset p f.1) dq f.2) from by rw [hset_sf])
    iexact Hfields'
  · iexact Hgaps

end SizedTupleAlgebra




