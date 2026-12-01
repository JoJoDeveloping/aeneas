import MiniRust.Iris.PlaceAlgebraSum
import MiniRust.Iris.LangWP

/-!
# Enum & Union Weakest Precondition Rules in Iris (`IProp GF`)

Milestone 5 of the MiniRust Iris program logic: `iwp_itree` WP rules for:

1. **`PlaceExpr.Downcast`** (`iwp_evalPlace_downcast`, `iwp_evalPlace_downcast_wf`)
2. **`PlaceExpr.Field` on `.Union`** (`iwp_evalPlace_field_union`, `iwp_evalPlace_field_union_wf`)
3. **`ValueExpr.Union`** (`iwp_evalValue_union_enc`, `iwp_evalValue_union`, `iwp_evalValue_union_maybeUninit`)
4. **`ValueExpr.GetDiscriminant`** (`iwp_evalValue_getDiscriminant_raw`, `iwp_evalValue_getDiscriminant`)
5. **`Statement.SetDiscriminant`** (`iwp_evalStatement_setDiscriminant_raw`,
   `iwp_evalStatement_setDiscriminant_place`, `iwp_evalStatement_setDiscriminant_recombine`)
-/

open _root_.Iris _root_.Iris.Std _root_.Iris.BI _root_.Iris.ProofMode
open _root_.Iris.Algebra
open Specr MiniRust

namespace MiniRust.Iris

section SharedEnumUnionHelpers

private theorem specInt_inBounds_pos_raw {x : Int} {signed : Signedness} {sz : Size}
    (h : SpecInt.inBounds x signed sz = true) : 0 < sz.raw := by
  unfold SpecInt.inBounds at h
  simp only [Bool.and_eq_true, Bool.not_eq_true', Size.isZero, beq_eq_false_iff_ne, ne_eq] at h
  exact Nat.pos_of_ne_zero h.1

private theorem specInt_inBounds_unsigned_iff {x : Int} {sz : Size} (hpos : 0 < sz.raw) :
    SpecInt.inBounds x .Unsigned sz = true ↔
      0 ≤ x ∧ x < Int.ofNat (2 ^ (sz.raw * 8)) := by
  have hnz : sz.isZero = false := by
    simp only [Size.isZero, beq_eq_false_iff_ne, ne_eq]
    omega
  have hmpos : (0 : Int) < Int.ofNat (2 ^ (sz.raw * 8)) :=
    Int.natCast_pos.mpr (Nat.two_pow_pos _)
  unfold SpecInt.inBounds SpecInt.bringInBounds
  simp only [hnz, Bool.not_false, Bool.false_eq_true, ↓reduceIte, Bool.true_and, beq_iff_eq]
  constructor
  · intro h
    rw [h]
    exact ⟨Int.emod_nonneg x (by omega), Int.emod_lt_of_pos x hmpos⟩
  · intro ⟨hge, hlt⟩
    exact (Int.emod_eq_of_lt hge hlt).symm

private theorem specInt_inBounds_signed_iff {x : Int} {sz : Size} (hpos : 0 < sz.raw) :
    SpecInt.inBounds x .Signed sz = true ↔
      -(Int.ofNat (2 ^ (sz.raw * 8 - 1))) ≤ x ∧ x < Int.ofNat (2 ^ (sz.raw * 8 - 1)) := by
  have hnz : sz.isZero = false := by
    simp only [Size.isZero, beq_eq_false_iff_ne, ne_eq]
    omega
  have hbits : sz.raw * 8 = (sz.raw * 8 - 1) + 1 := by omega
  have hpow_nat : 2 ^ (sz.raw * 8) = 2 * 2 ^ (sz.raw * 8 - 1) := by
    conv => lhs; rw [hbits]
    rw [Nat.pow_succ, Nat.mul_comm]
  have hpow : Int.ofNat (2 ^ (sz.raw * 8)) = 2 * Int.ofNat (2 ^ (sz.raw * 8 - 1)) := by
    rw [hpow_nat, Nat.two_mul]
    change Int.ofNat (2 ^ (sz.raw * 8 - 1) + 2 ^ (sz.raw * 8 - 1)) = _
    simp only [Int.ofNat_eq_natCast, Int.natCast_add]; omega
  have hhalf_pos : (0 : Int) < Int.ofNat (2 ^ (sz.raw * 8 - 1)) :=
    Int.natCast_pos.mpr (Nat.two_pow_pos _)
  have hm_pos : (0 : Int) < Int.ofNat (2 ^ (sz.raw * 8)) :=
    Int.natCast_pos.mpr (Nat.two_pow_pos _)
  unfold SpecInt.inBounds SpecInt.bringInBounds
  simp only [hnz, Bool.not_false, Bool.false_eq_true, ↓reduceIte, Bool.true_and, beq_iff_eq]
  constructor
  · intro heq
    rw [heq]
    have hrem0 : 0 ≤ x.emod (Int.ofNat (2 ^ (sz.raw * 8))) := Int.emod_nonneg x (by omega)
    have hrem_lt : x.emod (Int.ofNat (2 ^ (sz.raw * 8))) < Int.ofNat (2 ^ (sz.raw * 8)) :=
      Int.emod_lt_of_pos x hm_pos
    split
    · omega
    · omega
  · rintro ⟨hlo, hhi⟩
    by_cases hnonneg : 0 ≤ x
    · have hlt_m : x < Int.ofNat (2 ^ (sz.raw * 8)) := by omega
      have hrem : x.emod (Int.ofNat (2 ^ (sz.raw * 8))) = x := Int.emod_eq_of_lt hnonneg hlt_m
      have hge_false : ¬ (x.emod (Int.ofNat (2 ^ (sz.raw * 8))) ≥ Int.ofNat (2 ^ (sz.raw * 8 - 1))) := by
        rw [hrem]; omega
      simp only [hge_false, ↓reduceIte]
      exact hrem.symm
    · have hneg : x < 0 := Int.not_le.mp hnonneg
      have hxm_nn : 0 ≤ x + Int.ofNat (2 ^ (sz.raw * 8)) := by omega
      have hxm_lt : x + Int.ofNat (2 ^ (sz.raw * 8)) < Int.ofNat (2 ^ (sz.raw * 8)) := by omega
      have hrem : x.emod (Int.ofNat (2 ^ (sz.raw * 8))) = x + Int.ofNat (2 ^ (sz.raw * 8)) := by
        change x % Int.ofNat (2 ^ (sz.raw * 8)) = x + Int.ofNat (2 ^ (sz.raw * 8))
        have hadd : (x + Int.ofNat (2 ^ (sz.raw * 8))) % Int.ofNat (2 ^ (sz.raw * 8)) =
            x % Int.ofNat (2 ^ (sz.raw * 8)) := by simp
        rw [← hadd]
        exact Int.emod_eq_of_lt hxm_nn hxm_lt
      have hge_true : x.emod (Int.ofNat (2 ^ (sz.raw * 8))) ≥ Int.ofNat (2 ^ (sz.raw * 8 - 1)) := by
        rw [hrem]; omega
      rw [hrem]
      simp only [show x + Int.ofNat (2 ^ (sz.raw * 8)) ≥ Int.ofNat (2 ^ (sz.raw * 8 - 1)) from by omega, ↓reduceIte]
      omega

private theorem specInt_inBounds_unsigned_le {x y : Int} {sz : Size}
    (h0 : 0 ≤ x) (hle : x ≤ y) (hy : SpecInt.inBounds y .Unsigned sz = true) :
    SpecInt.inBounds x .Unsigned sz = true := by
  have hpos : 0 < sz.raw := specInt_inBounds_pos_raw hy
  obtain ⟨_, hlt⟩ := (specInt_inBounds_unsigned_iff hpos).mp hy
  exact (specInt_inBounds_unsigned_iff hpos).mpr ⟨h0, by omega⟩

private theorem specInt_inBounds_signed_le {x y : Int} {sz : Size}
    (h0 : 0 ≤ x) (hle : x ≤ y) (hy : SpecInt.inBounds y .Signed sz = true) :
    SpecInt.inBounds x .Signed sz = true := by
  have hpos : 0 < sz.raw := specInt_inBounds_pos_raw hy
  obtain ⟨hlo, hhi⟩ := (specInt_inBounds_signed_iff hpos).mp hy
  exact (specInt_inBounds_signed_iff hpos).mpr ⟨by omega, by omega⟩

private theorem ptr_inbounds_alive_shrink {T : Type} [Target T] {GF : BundledGFunctors} [BasicMemGS T GF]
    (ptr : ThinPointer (BasicProvenance Unit)) (off size : Size) (dq : DFrac)
    (hle : off.raw ≤ size.raw) :
    ptr_inbounds_alive T ptr size.bytes dq ⊢@{IProp GF}
      ptr_inbounds_alive T ptr off.bytes dq ∗
      (ptr_inbounds_alive T ptr off.bytes dq -∗ ptr_inbounds_alive T ptr size.bytes dq) := by
  by_cases hoff0 : off.bytes = 0
  · unfold ptr_inbounds_alive
    simp only [hoff0, ↓reduceIte]
    iintro Hs
    isplitr; · itrivial
    iintro _; iexact Hs
  · have hoff_pos : off.bytes > 0 := by simp [Size.bytes] at hoff0 ⊢; omega
    have hsz_ne : size.bytes ≠ 0 := by simp [Size.bytes] at hoff0 ⊢; omega
    have hsz_pos : size.bytes > 0 := by simp [Size.bytes] at hoff0 ⊢; omega
    unfold ptr_inbounds_alive
    simp only [hoff0, ↓reduceIte, hoff_pos, hsz_ne, hsz_pos]
    iintro ⟨%id, %kind, %base_addr, %alloc_sz, %alloc_al, ⟨%hprov, %hge, %hle_sz⟩, #Hinfo, Halive⟩
    isplitl [Halive]
    · iexists id, kind, base_addr, alloc_sz, alloc_al
      isplitr
      · ipureintro
        refine ⟨hprov, hge, ?_⟩
        have hle_int : off.bytes ≤ size.bytes := Int.ofNat_le.mpr hle
        exact Int.le_trans (Int.add_le_add_left hle_int _) hle_sz
      isplitr; · iexact Hinfo
      iexact Halive
    · iintro ⟨%id', %kind', %ba', %asz', %aal', ⟨%hprov', %hge', %hle'⟩, #Hinfo', Halive'⟩
      have hid : id' = id := by rw [hprov] at hprov'; cases hprov'; rfl
      rcases hid with rfl
      ihave %hieq := alloc_info_agree (T := T) id' kind' kind ba' base_addr asz' alloc_sz aal' alloc_al $$ Hinfo' Hinfo
      obtain ⟨rfl, rfl, rfl, rfl⟩ := hieq
      iexists id', kind', ba', asz', aal'
      isplitr; · ipureintro; exact ⟨hprov, hge, hle_sz⟩
      isplitr; · iexact Hinfo
      iexact Halive'

private theorem specList_indexAtM_eq_ret {α : Type} (l : SpecList α) (i : Int) (x : α)
    (hge : 0 ≤ i) (hget : l[i.toNat]? = some x) :
    SpecList.indexAtM l i = .ret x := by
  unfold SpecList.indexAtM assertM
  have hb : decide (i ≥ 0) = true := decide_eq_true (by omega)
  simp only [hb, ↓reduceIte, pure_bind, Option.unwrapM, hget]
  rfl

private theorem specMap_indexAtM_eq_ret {K V : Type} [Ord K] (m : SpecMap K V) (k : K) (v : V)
    (hget : m.get k = some v) :
    m.indexAtM k = .ret v := by
  unfold SpecMap.indexAtM Option.unwrapM
  rw [hget]; rfl

private theorem liftM_panic_ret {T α : Type} [Target T] (m : PanicM α) (a : α) (hm : m = .ret a) :
    (liftM m : LangStepM (BasicMem T) α) = pure a := by
  change ITree.liftPanic (Functor.map Except.ok m) = _
  rw [hm]; rfl

private theorem ty_enum_checkWf_parts {T : Type} [Target T] (prog : Program)
    (variants : SpecMap Int Variant) (dt : IntType) (disc : Discriminator)
    (size : Size) (align : Align)
    (hwf : (Ty.Enum variants dt disc size align).Wf T prog) :
    Discriminator.checkWf size variants disc = .ok () := by
  have hwf' : Ty.checkWf T prog (.Enum variants dt disc size align) = .ok () := by
    unfold Ty.Wf at hwf
    cases hc : Ty.checkWf T prog (.Enum variants dt disc size align) <;> rw [hc] at hwf <;>
      simp [Except.isOk, Except.toBool] at hwf
  rcases variants with ⟨entries⟩
  unfold Ty.checkWf at hwf'
  obtain ⟨_, _, h1⟩ := wf_bind_ok _ _ _ hwf'
  obtain ⟨_, _, h2⟩ := wf_bind_ok _ _ _ h1
  obtain ⟨_, hdisc, _⟩ := wf_bind_ok _ _ _ h2
  exact hdisc

private theorem discriminator_checkChildren_mem {size : Size} {variants : SpecMap Int Variant}
    {allEntries : List ((Int × Int) × Discriminator)} {idx : Nat} {vty : IntType} :
    ∀ (entries : List ((Int × Int) × Discriminator)),
      Discriminator.checkChildren size variants allEntries idx vty entries = .ok () →
      ∀ e ∈ entries, Discriminator.checkWf size variants e.2 = .ok ()
  | [], _, _, hm => by cases hm
  | ((start, «end»), disc) :: rest, h, e, hm => by
    unfold Discriminator.checkChildren at h
    obtain ⟨_, _, h1⟩ := wf_bind_ok _ _ _ h
    obtain ⟨_, _, h2⟩ := wf_bind_ok _ _ _ h1
    obtain ⟨_, _, h3⟩ := wf_bind_ok _ _ _ h2
    obtain ⟨_, _, h4⟩ := wf_bind_ok _ _ _ h3
    obtain ⟨_, hdisc, hrest⟩ := wf_bind_ok _ _ _ h4
    simp only [List.mem_cons] at hm
    rcases hm with rfl | hm'
    · exact hdisc
    · exact discriminator_checkChildren_mem rest hrest e hm'

private theorem discriminator_branch_wf {size : Size} {variants : SpecMap Int Variant}
    {off : Offset} {vty : IntType} {fb : Discriminator} {children : SpecMap (Int × Int) Discriminator}
    (h : Discriminator.checkWf size variants (.Branch off vty fb children) = .ok ()) :
    off.raw + vty.size.raw ≤ size.raw ∧
    Discriminator.checkWf size variants fb = .ok () ∧
    (∀ e ∈ children.entries, Discriminator.checkWf size variants e.2 = .ok ()) := by
  unfold Discriminator.checkWf at h
  obtain ⟨_, _, h1⟩ := wf_bind_ok _ _ _ h
  obtain ⟨_, hbound, h2⟩ := wf_bind_ok _ _ _ h1
  obtain ⟨_, hfb, hch⟩ := wf_bind_ok _ _ _ h2
  have hle : off.raw + vty.size.raw ≤ size.raw := of_decide_eq_true (ensureWfPure_ok _ _ hbound)
  exact ⟨hle, hfb, discriminator_checkChildren_mem children.entries hch⟩

private theorem tagger_intervals_to_slices_aux (T : Type) [Target T] {GF : BundledGFunctors} [G : BasicMemGS T GF]
    (id : AllocId) (off : Offset) (dq : DFrac) (bs : List ByteVal)
    (entries : List (Offset × (IntType × Int)))
    (htags : ∀ e ∈ entries, ∃ tb : List ByteVal,
      encodeIntBytes T e.2.1 (Prov := BasicProvenance Unit) e.2.2 = ITree.ret tb ∧
      subsliceBytes bs e.1.bytesNat e.2.1.size.bytesNat = tb) :
    ([∗list] iv ∈ entries.map (fun (e : Offset × (IntType × Int)) => (e.1, e.2.1.size)),
        alloc_slice_pts (T := T) id ⟨off.bytesNat + iv.1.bytesNat⟩ dq
          (subsliceBytes bs iv.1.bytesNat iv.2.bytesNat)) ⊢@{IProp GF}
      ([∗list] e ∈ entries, iprop(∃ tb : List ByteVal,
        ⌜encodeIntBytes T e.2.1 (Prov := BasicProvenance Unit) e.2.2 = ITree.ret tb⌝ ∗
        alloc_slice_pts (T := T) id ⟨off.bytesNat + e.1.bytesNat⟩ dq tb)) := by
  induction entries with
  | nil =>
    simp only [List.map_nil]
    iintro _
    iapply (BigSepL.bigSepL_nil (PROP := IProp GF)).mpr; itrivial
  | cons e es ih =>
    obtain ⟨tb, henc, hsub⟩ := htags e (by simp)
    have hih := ih (fun e' he' => htags e' (List.mem_cons_of_mem _ he'))
    simp only [List.map_cons]
    iintro H
    icases (BigSepL.bigSepL_cons (PROP := IProp GF)).mp $$ H with ⟨H0, Hrest⟩
    iapply (BigSepL.bigSepL_cons (PROP := IProp GF)).mpr
    isplitl [H0]
    · iexists tb
      isplitr; · ipureintro; exact henc
      rw [← hsub]; iexact H0
    · iapply hih $$ Hrest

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

end SharedEnumUnionHelpers

section DowncastAndUnionPlaceWP

/-- `PlaceExpr.Downcast` WP rule: evaluates `rootExpr` to an `.Enum` place and projects to the
variant's payload type `var.ty` without modifying the pointer or emitting memory events. -/
theorem iwp_evalPlace_downcast {T : Type} [Target T]
    {hlc : HasLC} {GF : BundledGFunctors} [InvGS_gen hlc GF] [BasicMemGS T GF] [OutputGS GF]
    (H_conc : iHandler (ConcSig (BasicMem T)) GF)
    (TermPost : TerminationInfo → IProp GF)
    {LeakPost : IProp GF}
    (self : Thread (BasicMem T)) (env : GlobalEnv (BasicMem T))
    (rootExpr : PlaceExpr) (discr : Int)
    (Φ : (Place (BasicProvenance Unit) × Ty) × Thread (BasicMem T) → IProp GF)
    (P : IProp GF)
    (hroot : P ⊢ iwp_itree (lang_iHandler T H_conc LeakPost) NoErrPost (self.evalPlaceLang env rootExpr).run
      (fun ((root, ty), th1) => iprop(∃ variants discr_ty disc size align var,
        ⌜ty = .Enum variants discr_ty disc size align ∧
          variants.get discr = some var⌝ ∗
        Φ ((root, var.ty), th1)))) :
    P ⊢ iwp_itree (lang_iHandler T H_conc LeakPost) TermPost
      (self.evalPlaceLang env (.Downcast rootExpr discr)).run Φ := by
  iintro HP
  unfold Thread.evalPlaceLang
  iapply (iwp_itree_noErr_bind (lang_iHandler T H_conc LeakPost) TermPost (self.evalPlaceLang env rootExpr))
  ihave H1 := hroot $$ HP
  iapply iwp_itree_mono $$ H1
  intro ((root, ty), th1)
  iintro ⟨%variants, %discr_ty, %disc, %size, %align, %var, ⟨%hty, %hget⟩, HΦ⟩
  subst hty
  have hidx : (liftM (variants.indexAtM discr) : LangStepM (BasicMem T) Variant) = pure var :=
    liftM_panic_ret _ _ (specMap_indexAtM_eq_ret variants discr var hget)
  dsimp only
  rw [hidx, pure_bind]
  dsimp only [Bind.bind, ExceptT.bind, ExceptT.bindCont, ExceptT.run, ExceptT.mk, ITree.bind,
    ITree.pure, Pure.pure, ExceptT.pure, iwp_itree]
  imodintro
  iexact HΦ

/-- Well-formed `PlaceExpr.Downcast` WP rule: also establishes layout/alignment preservation
(`var.ty.Wf`, `var.ty.layout? T = some (.Sized size var_al)`, `var_al ≤ align`, and preserved alignment). -/
theorem iwp_evalPlace_downcast_wf {T : Type} [Target T]
    {hlc : HasLC} {GF : BundledGFunctors} [InvGS_gen hlc GF] [BasicMemGS T GF] [OutputGS GF]
    (H_conc : iHandler (ConcSig (BasicMem T)) GF)
    (TermPost : TerminationInfo → IProp GF)
    {LeakPost : IProp GF}
    (self : Thread (BasicMem T)) (env : GlobalEnv (BasicMem T))
    (rootExpr : PlaceExpr) (discr : Int)
    (Φ : (Place (BasicProvenance Unit) × Ty) × Thread (BasicMem T) → IProp GF)
    (P : IProp GF)
    (hroot : P ⊢ iwp_itree (lang_iHandler T H_conc LeakPost) NoErrPost (self.evalPlaceLang env rootExpr).run
      (fun ((root, ty), th1) => iprop(∃ variants discr_ty disc size align var,
        ⌜ty = .Enum variants discr_ty disc size align ∧
          ty.Wf T env.prog ∧
          variants.get discr = some var⌝ ∗
        (∀ var_al : Align,
          ⌜var.ty.Wf T env.prog ∧
            var.ty.layout? T = some (.Sized size var_al) ∧
            var_al ≤ align ∧
            (align.isAligned root.ptr.thin_pointer.addr = true →
              var_al.isAligned root.ptr.thin_pointer.addr = true)⌝ -∗
          Φ ((root, var.ty), th1))))) :
    P ⊢ iwp_itree (lang_iHandler T H_conc LeakPost) TermPost
      (self.evalPlaceLang env (.Downcast rootExpr discr)).run Φ := by
  iapply (iwp_evalPlace_downcast H_conc TermPost self env rootExpr discr Φ P)
  iintro HP
  ihave H1 := hroot $$ HP
  iapply iwp_itree_mono $$ H1
  intro ((root, ty), th1)
  iintro ⟨%variants, %discr_ty, %disc, %size, %align, %var, ⟨%hty, %hwf, %hget⟩, HΦ⟩
  subst hty
  obtain ⟨hvwf, ⟨var_al, hvlay, hle⟩, _, _, _, _, _⟩ :=
    enum_variant_wf_props T env.prog variants discr_ty disc size align hwf discr var hget
  iexists variants, discr_ty, disc, size, align, var
  isplitr; · ipureintro; exact ⟨rfl, hget⟩
  iapply HΦ
  ipureintro
  exact ⟨hvwf, hvlay, hle, fun hal => Align.isAligned_of_le hle hal⟩

/-- `PlaceExpr.Field` WP rule for `.Union`: evaluates `rootExpr` to a union place, verifies bounds
`0 ≤ field < fields.len`, performs `ptrOffsetInboundsLang` at `offset`, and returns the exact
projected place `({ root with ptr := ptr' }, field_ty)` matching `evalPlaceLang`. -/
theorem iwp_evalPlace_field_union {T : Type} [Target T]
    {hlc : HasLC} {GF : BundledGFunctors} [InvGS_gen hlc GF] [BasicMemGS T GF] [OutputGS GF]
    (H_conc : iHandler (ConcSig (BasicMem T)) GF)
    (TermPost : TerminationInfo → IProp GF)
    {LeakPost : IProp GF}
    (self : Thread (BasicMem T)) (env : GlobalEnv (BasicMem T))
    (rootExpr : PlaceExpr) (field : Int)
    (Φ : (Place (BasicProvenance Unit) × Ty) × Thread (BasicMem T) → IProp GF)
    (P : IProp GF)
    (hroot : P ⊢ iwp_itree (lang_iHandler T H_conc LeakPost) NoErrPost (self.evalPlaceLang env rootExpr).run
      (fun ((root, ty), th1) => iprop(∃ fields chunks size align offset field_ty totalSize fieldLay dq,
        ⌜ty = .Union fields chunks size align ∧
          0 ≤ field ∧ field < SpecList.len fields ∧
          fields[field.toNat]? = some (offset, field_ty) ∧
          env.computeSize (.Sized size align) root.ptr.metadata = .ret totalSize ∧
          offset ≤ totalSize ∧ field_ty.layout T = .ret fieldLay ∧
          SpecInt.inBounds offset.bytes .Signed (Target.ptrSize T) = true ∧
          SpecInt.inBounds (root.ptr.thin_pointer.addr + offset.bytes) .Unsigned (Target.ptrSize T) = true⌝ ∗
        ptr_inbounds_alive T root.ptr.thin_pointer offset.bytes dq ∗
        (ptr_inbounds_alive T root.ptr.thin_pointer offset.bytes dq -∗
          let ptr_off : ThinPointer (BasicProvenance Unit) :=
            { addr := root.ptr.thin_pointer.addr + offset.bytes, provenance := root.ptr.thin_pointer.provenance }
          let ptr' := if !fieldLay.isSized then ptr_off.widen root.ptr.metadata else ptr_off.widen none
          Φ (({ root with ptr := ptr' }, field_ty), th1))))) :
    P ⊢ iwp_itree (lang_iHandler T H_conc LeakPost) TermPost
      (self.evalPlaceLang env (.Field rootExpr field)).run Φ := by
  iintro HP
  unfold Thread.evalPlaceLang
  iapply (iwp_itree_noErr_bind (lang_iHandler T H_conc LeakPost) TermPost (self.evalPlaceLang env rootExpr))
  ihave H1 := hroot $$ HP
  iapply iwp_itree_mono $$ H1
  intro ((root, ty), th1)
  iintro ⟨%fields, %chunks, %size, %align, %offset, %field_ty, %totalSize, %fieldLay, %dq,
    ⟨%hty, %hge, %hlt, %hfget, %hsz, %hle, %hflay, %hinb_off, %hinb_res⟩, Hslice, Hwand⟩
  subst hty
  have h0 : (liftM (SpecList.indexAtM fields field) : LangStepM (BasicMem T) (Offset × Ty)) =
      pure (offset, field_ty) :=
    liftM_panic_ret _ _ (specList_indexAtM_eq_ret fields field (offset, field_ty) hge hfget)
  have h1 : (liftM (Ty.layout (Memory.T (BasicMem T)) (.Union fields chunks size align)) :
      LangStepM (BasicMem T) LayoutStrategy) = pure (.Sized size align) := rfl
  have h2 : (liftM (env.computeSize (.Sized size align) root.ptr.metadata) :
      LangStepM (BasicMem T) Size) = pure totalSize := by
    change ITree.liftPanic (Functor.map Except.ok (env.computeSize (.Sized size align) root.ptr.metadata)) = _
    rw [hsz]; rfl
  have hb_le : decide (offset ≤ totalSize) = true := decide_eq_true hle
  have h3 : (liftM (assertM (offset ≤ totalSize) "evalPlace Field: offset exceeds type size" : ITree PanicSig Unit) :
      LangStepM (BasicMem T) Unit) = pure () := by
    unfold assertM; simp [hb_le]
  have h4 : (liftM (field_ty.layout (Memory.T (BasicMem T))) : LangStepM (BasicMem T) LayoutStrategy) =
      pure fieldLay := by
    change ITree.liftPanic (Functor.map Except.ok (field_ty.layout T)) = _; rw [hflay]; rfl
  dsimp only
  rw [h0, pure_bind, h1, pure_bind, h2, pure_bind, h3, pure_bind]
  iapply (iwp_itree_noErr_bind (lang_iHandler T H_conc LeakPost) TermPost
    (env.ptrOffsetInboundsLang root.ptr.thin_pointer offset.bytes))
  ihave H2 := iwp_ptrOffsetInboundsLang H_conc NoErrPost env root.ptr.thin_pointer offset.bytes dq
    hinb_off hinb_res $$ Hslice
  ihave Hw := iwp_itree_frame_r (lang_iHandler T H_conc LeakPost) NoErrPost _ _ _ $$ Hwand H2
  iapply iwp_itree_mono $$ Hw
  intro p'; iintro ⟨⟨%hp', Hslice'⟩, Hwand⟩
  subst hp'
  rw [h4, pure_bind]
  dsimp only [ExceptT.run, ExceptT.mk, ITree.pure, Pure.pure, ExceptT.pure, iwp_itree]; imodintro
  iapply Hwand; iexact Hslice'

/-- Well-formed `PlaceExpr.Field` WP rule for `.Union`: derives `offset ≤ size` and
`field_ty.layout? T = some (.Sized fsz fal)` from `unionTy.Wf T env.prog` and yields
`(placeOffset root offset, field_ty)`. -/
theorem iwp_evalPlace_field_union_wf {T : Type} [Target T]
    {hlc : HasLC} {GF : BundledGFunctors} [InvGS_gen hlc GF] [BasicMemGS T GF] [OutputGS GF]
    (H_conc : iHandler (ConcSig (BasicMem T)) GF)
    (TermPost : TerminationInfo → IProp GF)
    {LeakPost : IProp GF}
    (self : Thread (BasicMem T)) (env : GlobalEnv (BasicMem T))
    (rootExpr : PlaceExpr) (field : Int)
    (Φ : (Place (BasicProvenance Unit) × Ty) × Thread (BasicMem T) → IProp GF)
    (P : IProp GF)
    (hroot : P ⊢ iwp_itree (lang_iHandler T H_conc LeakPost) NoErrPost (self.evalPlaceLang env rootExpr).run
      (fun ((root, ty), th1) => iprop(∃ fields chunks size align offset field_ty dq,
        ⌜ty = .Union fields chunks size align ∧
          ty.Wf T env.prog ∧
          root.ptr.metadata = none ∧
          0 ≤ field ∧ field < SpecList.len fields ∧
          fields[field.toNat]? = some (offset, field_ty) ∧
          SpecInt.inBounds offset.bytes .Signed (Target.ptrSize T) = true ∧
          SpecInt.inBounds (root.ptr.thin_pointer.addr + offset.bytes) .Unsigned (Target.ptrSize T) = true⌝ ∗
        ptr_inbounds_alive T root.ptr.thin_pointer offset.bytes dq ∗
        (ptr_inbounds_alive T root.ptr.thin_pointer offset.bytes dq -∗
          Φ ((placeOffset root offset, field_ty), th1))))) :
    P ⊢ iwp_itree (lang_iHandler T H_conc LeakPost) TermPost
      (self.evalPlaceLang env (.Field rootExpr field)).run Φ := by
  iapply (iwp_evalPlace_field_union H_conc TermPost self env rootExpr field Φ P)
  iintro HP
  ihave H1 := hroot $$ HP
  iapply iwp_itree_mono $$ H1
  intro ((root, ty), th1)
  iintro ⟨%fields, %chunks, %size, %align, %offset, %field_ty, %dq,
    ⟨%hty, %hwf, %hmeta, %hge, %hlt, %hfget, %hinb_off, %hinb_res⟩, Hslice, Hwand⟩
  subst hty
  obtain ⟨_, fsz, fal, hflay_opt, hfit⟩ :=
    wf_union_field T env.prog fields chunks size align hwf field.toNat offset field_ty hfget
  have hflay : field_ty.layout T = .ret (.Sized fsz fal) :=
    Ty.layout_eq_ret_of_layout? T field_ty (.Sized fsz fal) hflay_opt
  have hsz : env.computeSize (.Sized size align) root.ptr.metadata = .ret size := by
    rw [hmeta]; rfl
  have hle : offset ≤ size := by change offset.raw ≤ size.raw; omega
  iexists fields, chunks, size, align, offset, field_ty, size, (.Sized fsz fal), dq
  isplitr
  · ipureintro
    exact ⟨rfl, hge, hlt, hfget, hsz, hle, hflay, hinb_off, hinb_res⟩
  isplitl [Hslice]; · iexact Hslice
  iintro Hslice'
  dsimp only
  have hpl : ({ root with ptr := if !(LayoutStrategy.Sized fsz fal).isSized then
      ({ addr := root.ptr.thin_pointer.addr + offset.bytes, provenance := root.ptr.thin_pointer.provenance } :
        ThinPointer (BasicProvenance Unit)).widen root.ptr.metadata
    else
      ({ addr := root.ptr.thin_pointer.addr + offset.bytes, provenance := root.ptr.thin_pointer.provenance } :
        ThinPointer (BasicProvenance Unit)).widen none } : Place (BasicProvenance Unit)) =
      placeOffset root offset := rfl
  rw [hpl]
  iapply Hwand; iexact Hslice'

end DowncastAndUnionPlaceWP

section UnionValueWP

private theorem union_chunks_mapM_subslice {Prov : Type} (data : SpecList (AbstractByte Prov))
    (size : Size) (hlen : data.length = size.bytesNat) :
    ∀ (chunks : List (Offset × Size)),
      (∀ c ∈ chunks, c.1.raw + c.2.raw ≤ size.raw) →
      (chunks.mapM (fun (p : Offset × Size) =>
        (liftM (data.subsliceWithLengthM p.1.bytes p.2.bytes) : OptionM PanicSig (SpecList (AbstractByte Prov))))).run =
      ITree.ret (some (chunks.map fun c => subsliceBytes data c.1.bytesNat c.2.bytesNat))
  | [], _ => rfl
  | (off, csz) :: rest, hb => by
    have h0 := hb (off, csz) (by simp)
    have hsub := subsliceWithLengthM_eq_subsliceBytes data off.bytesNat csz.bytesNat
      (by rw [hlen]; simp only [Size.bytesNat]; exact h0)
    have hrest := union_chunks_mapM_subslice data size hlen rest
      (fun c hc => hb c (List.mem_cons_of_mem _ hc))
    have hlift : OptionT.run (liftM (data.subsliceWithLengthM off.bytes csz.bytes) :
        OptionM PanicSig (SpecList (AbstractByte Prov))) =
        ITree.ret (some (subsliceBytes data off.bytesNat csz.bytesNat)) := by
      change ITree.bind (data.subsliceWithLengthM (Int.ofNat off.bytesNat) (Int.ofNat csz.bytesNat)) _ = _
      rw [hsub]; rfl
    rw [List.mapM_cons]
    change OptionT.run (liftM (data.subsliceWithLengthM off.bytes csz.bytes) >>= fun y =>
      rest.mapM (fun (p : Offset × Size) =>
        (liftM (data.subsliceWithLengthM p.1.bytes p.2.bytes) : OptionM PanicSig _)) >>= fun ys =>
      Pure.pure (y :: ys)) = _
    rw [OptionT.run_bind, hlift]
    simp only [Option.elimM, Bind.bind, ITree.bind, Option.elim]
    change OptionT.run ((rest.mapM (fun (p : Offset × Size) =>
        (liftM (data.subsliceWithLengthM p.1.bytes p.2.bytes) : OptionM PanicSig _))) >>= fun ys =>
      Pure.pure (subsliceBytes data off.bytesNat csz.bytesNat :: ys)) = _
    rw [OptionT.run_bind, hrest]
    simp only [Option.elimM, Bind.bind, ITree.bind, Pure.pure, Option.elim]
    rfl

private theorem union_decode_of_bytes {T : Type} [Target T] {Prov : Type} [BEq Prov]
    (prog : Program) (fields : List (Offset × Ty)) (chunks : List (Offset × Size))
    (size : Size) (align : Align) (data : SpecList (AbstractByte Prov))
    (hwf : (Ty.Union fields chunks size align).Wf T prog)
    (hlen : data.length = size.bytesNat) :
    OptionT.run ((Ty.Union fields chunks size align).decode T data) =
      ITree.ret (some (.Union (chunks.map fun c => subsliceBytes data c.1.bytesNat c.2.bytesNat))) := by
  obtain ⟨hbounds, _⟩ := Ty.wf_union T prog fields chunks size align hwf
  unfold Ty.decode
  have hne : (SpecList.len data != size.bytes) = false := by
    simp [SpecList.len, Size.bytes, Size.bytesNat, hlen]
  simp only [hne, Bool.false_eq_true, ↓reduceIte]
  change OptionT.run ((chunks.mapM (fun (p : Offset × Size) =>
      (liftM (data.subsliceWithLengthM p.1.bytes p.2.bytes) : OptionM PanicSig _))) >>= fun chunk_data =>
    Pure.pure (Value.Union chunk_data)) = _
  rw [OptionT.run_bind, union_chunks_mapM_subslice data size hlen chunks hbounds]
  simp only [Option.elimM, Bind.bind, ITree.bind, Pure.pure, ITree.pure]
  rfl

private theorem union_chunkData_val_valid {T : Type} [Target T] {GF : BundledGFunctors} [BasicMemGS T GF]
    (env : GlobalEnv (BasicMem T))
    (fields : List (Offset × Ty)) (chunks : List (Offset × Size))
    (size : Size) (align : Align) (data : List ByteVal)
    (hwf : (Ty.Union fields chunks size align).Wf T env.prog)
    (hlen : data.length = size.bytesNat) :
    (emp : IProp GF) ⊢
      val_valid T env (.Union (chunks.map fun c => subsliceBytes data c.1.bytesNat c.2.bytesNat))
        (.Union fields chunks size align) := by
  obtain ⟨hbounds, _⟩ := Ty.wf_union T env.prog fields chunks size align hwf
  iintro _
  unfold val_valid
  ipureintro
  refine ⟨by simp, ?_⟩
  intro ⟨d, c⟩ hmem
  obtain ⟨k, hk, hget⟩ := List.mem_iff_getElem.mp hmem
  have hzip : ((chunks.map fun c => subsliceBytes data c.1.bytesNat c.2.bytesNat).zip chunks)[k]? =
      some (d, c) := List.getElem?_eq_some_iff.mpr ⟨hk, hget⟩
  have hdk := (List.getElem?_zip_eq_some.mp hzip).1
  have hck := (List.getElem?_zip_eq_some.mp hzip).2
  simp only [List.getElem?_map, hck, Option.map_some, Option.some.injEq] at hdk
  subst hdk
  have hsub := subsliceBytes_length data c.1.bytesNat c.2.bytesNat
    (by rw [hlen]; exact hbounds c (List.mem_of_getElem? hck))
  simp only [SpecList.len, Size.bytes, Size.bytesNat] at hsub ⊢
  congr 1

/-- `ValueExpr.Union` WP rule given an explicit field encoding `expr_ty.encode T v = .ret enc`:
evaluates `expr` at `v`, writes `enc` at `offset` into an `.Uninit` buffer of length `size`,
decodes the union chunks, and yields `(Value.Union chunkData, union_ty)` with `val_valid`. -/
theorem iwp_evalValue_union_enc {T : Type} [Target T]
    {hlc : HasLC} {GF : BundledGFunctors} [InvGS_gen hlc GF] [BasicMemGS T GF] [OutputGS GF]
    (H_conc : iHandler (ConcSig (BasicMem T)) GF)
    (TermPost : TerminationInfo → IProp GF)
    {LeakPost : IProp GF}
    (self : Thread (BasicMem T)) (env : GlobalEnv (BasicMem T))
    (field : Int) (expr : ValueExpr)
    (fields : List (Offset × Ty)) (chunks : List (Offset × Size)) (size : Size) (align : Align)
    (offset : Offset) (expr_ty : Ty)
    (hwf : (Ty.Union fields chunks size align).Wf T env.prog)
    (hge : 0 ≤ field)
    (hfget : fields[field.toNat]? = some (offset, expr_ty))
    (Φ : (Value (BasicProvenance Unit) × Ty) × Thread (BasicMem T) → IProp GF)
    (P : IProp GF)
    (hexpr : P ⊢ iwp_itree (lang_iHandler T H_conc LeakPost) NoErrPost (self.evalValueLang env expr).run
      (fun ((v, _), th1) => iprop(∃ enc : List ByteVal,
        ⌜expr_ty.encode T v = .ret enc⌝ ∗
        (let data0 : List ByteVal := List.replicate size.bytesNat .Uninit
         let data1 : List ByteVal := data0.take offset.bytesNat ++ enc ++ data0.drop (offset.bytesNat + enc.length)
         let chunkData := chunks.map fun c => subsliceBytes data1 c.1.bytesNat c.2.bytesNat
         iprop(val_valid T env (.Union chunkData) (.Union fields chunks size align) -∗
           Φ ((.Union chunkData, .Union fields chunks size align), th1)))))) :
    P ⊢ iwp_itree (lang_iHandler T H_conc LeakPost) TermPost
      (self.evalValueLang env (.Union field expr (.Union fields chunks size align))).run Φ := by
  obtain ⟨hewf, fsz, fal, hflay_opt, hfit⟩ :=
    wf_union_field T env.prog fields chunks size align hwf field.toNat offset expr_ty hfget
  have hidx : (liftM (SpecList.indexAtM fields field) : LangStepM (BasicMem T) (Offset × Ty)) =
      pure (offset, expr_ty) :=
    liftM_panic_ret _ _ (specList_indexAtM_eq_ret fields field (offset, expr_ty) hge hfget)
  iintro HP
  unfold Thread.evalValueLang
  dsimp only
  rw [hidx, pure_bind]
  iapply (iwp_itree_noErr_bind (lang_iHandler T H_conc LeakPost) TermPost (self.evalValueLang env expr))
  ihave H1 := hexpr $$ HP
  iapply iwp_itree_mono $$ H1
  intro ((v, _), th1)
  iintro ⟨%enc, %henc, HΦ⟩
  have henc_len : enc.length = fsz.bytesNat :=
    Ty.encode_length env.prog expr_ty v enc fsz fal hewf hflay_opt ((runPanic_eq_ok_iff _ _).mpr henc)
  let data0 : List ByteVal := List.replicate size.bytesNat .Uninit
  have hdata0_len : data0.length = size.bytesNat := List.length_replicate
  have hbound : offset.bytesNat + enc.length ≤ data0.length := by
    rw [hdata0_len, henc_len]; simp [Size.bytesNat]; exact hfit
  have hwr_eq : SpecList.writeSubsliceAtIndexM data0 offset.bytes enc =
      .ret (data0.take offset.bytesNat ++ enc ++ data0.drop (offset.bytesNat + enc.length)) := by
    simpa [Size.bytes, Size.bytesNat] using
      (writeSubsliceAtIndexM_eq_ret data0 enc offset.bytes (Int.natCast_nonneg _) (by simpa [Size.bytes, Size.bytesNat] using hbound))
  let data1 : List ByteVal := data0.take offset.bytesNat ++ enc ++ data0.drop (offset.bytesNat + enc.length)
  have hdata1_len : data1.length = size.bytesNat := by
    simp only [data1, List.length_append, List.length_take, List.length_drop, hdata0_len]
    have hbound' : offset.bytesNat + enc.length ≤ size.bytesNat := by rw [← hdata0_len]; exact hbound
    omega
  have hdec_eq := @union_decode_of_bytes T _ (Memory.Provenance (BasicMem T)) inferInstance
    env.prog fields chunks size align data1 hwf hdata1_len
  let chunkData := chunks.map fun c => subsliceBytes data1 c.1.bytesNat c.2.bytesNat
  have hl1 : (liftM (expr_ty.encode (Memory.T (BasicMem T)) v) : LangStepM (BasicMem T) (SpecList ByteVal)) =
      pure enc := liftM_panic_ret _ _ henc
  have hl2 : (liftM (SpecList.writeSubsliceAtIndexM data0 offset.bytes enc) :
      LangStepM (BasicMem T) (SpecList ByteVal)) = pure data1 := liftM_panic_ret _ _ hwr_eq
  have hl3 : (liftM (OptionT.run (@Ty.decode (Memory.T (BasicMem T)) _ (Memory.Provenance (BasicMem T))
      inferInstance (.Union fields chunks size align) data1)) :
      LangStepM (BasicMem T) (Option (Value (BasicProvenance Unit)))) =
      pure (some (.Union chunkData)) := liftM_panic_ret _ _ hdec_eq
  have hl4 : (liftM (Option.unwrapM (some (.Union chunkData)) "ValueExpr::Union: decode failed") :
      LangStepM (BasicMem T) (Value (BasicProvenance Unit))) = pure (.Union chunkData) := rfl
  dsimp only
  rw [hl1, pure_bind, hl2, pure_bind, hl3, pure_bind, hl4, pure_bind]
  dsimp only [ExceptT.run, ExceptT.mk, ITree.pure, Pure.pure, ExceptT.pure, iwp_itree]
  imodintro
  ihave Hval_u := (union_chunkData_val_valid env fields chunks size align data1 hwf hdata1_len) $$ []
  · itrivial
  iapply HΦ $$ Hval_u

/-- `ValueExpr.Union` WP rule: evaluates `expr` at `v` with `val_valid T env v expr_ty`, encodes
`v` into union chunk bytes with `.Uninit` padding, and returns `(Value.Union chunkData, union_ty)`. -/
theorem iwp_evalValue_union {T : Type} [Target T] (hwide : Target.WidePtrWf T)
    {hlc : HasLC} {GF : BundledGFunctors} [InvGS_gen hlc GF] [BasicMemGS T GF] [OutputGS GF]
    (H_conc : iHandler (ConcSig (BasicMem T)) GF)
    (TermPost : TerminationInfo → IProp GF)
    {LeakPost : IProp GF}
    (self : Thread (BasicMem T)) (env : GlobalEnv (BasicMem T))
    (field : Int) (expr : ValueExpr)
    (fields : List (Offset × Ty)) (chunks : List (Offset × Size)) (size : Size) (align : Align)
    (offset : Offset) (expr_ty : Ty)
    (hwf : (Ty.Union fields chunks size align).Wf T env.prog)
    (hge : 0 ≤ field)
    (hfget : fields[field.toNat]? = some (offset, expr_ty))
    (Φ : (Value (BasicProvenance Unit) × Ty) × Thread (BasicMem T) → IProp GF)
    (P : IProp GF)
    (hexpr : P ⊢ iwp_itree (lang_iHandler T H_conc LeakPost) NoErrPost (self.evalValueLang env expr).run
      (fun ((v, _), th1) => iprop(
        val_valid T env v expr_ty ∗
        (∀ (enc data1 : List ByteVal),
          ⌜expr_ty.encode T v = .ret enc ∧
            data1 = (List.replicate size.bytesNat .Uninit).take offset.bytesNat ++ enc ++
              (List.replicate size.bytesNat .Uninit).drop (offset.bytesNat + enc.length)⌝ -∗
          (let chunkData := chunks.map fun c => subsliceBytes data1 c.1.bytesNat c.2.bytesNat
           iprop(val_valid T env (.Union chunkData) (.Union fields chunks size align) -∗
             Φ ((.Union chunkData, .Union fields chunks size align), th1))))))) :
    P ⊢ iwp_itree (lang_iHandler T H_conc LeakPost) TermPost
      (self.evalValueLang env (.Union field expr (.Union fields chunks size align))).run Φ := by
  obtain ⟨hewf, _, _, _, _⟩ :=
    wf_union_field T env.prog fields chunks size align hwf field.toNat offset expr_ty hfget
  iapply (iwp_evalValue_union_enc H_conc TermPost self env field expr fields chunks size align
    offset expr_ty hwf hge hfget Φ P)
  iintro HP
  ihave H1 := hexpr $$ HP
  iapply iwp_itree_mono $$ H1
  intro ((v, _), th1)
  iintro ⟨Hv, Hwand⟩
  icases (val_valid_imp_ValueValid T env v expr_ty) $$ Hv with ⟨%hvv, _⟩
  obtain ⟨enc, henc⟩ := ty_encode_exists T hwide env.prog expr_ty v hewf hvv
  iexists enc
  isplitr; · ipureintro; exact henc
  iintro Hval_u
  iapply Hwand
  · ipureintro; exact ⟨henc, rfl⟩
  · iexact Hval_u

/-- `MaybeUninit<T>` single-chunk specialization of `ValueExpr.Union`:
for `chunks = [(Size.ZERO, size)]`, `offset = Size.ZERO`, and `expr_ty.layout? T = some (.Sized size fal)`,
evaluates `ValueExpr.Union field expr unionTy` to `((.Union [enc], unionTy), th1)`. -/
theorem iwp_evalValue_union_maybeUninit {T : Type} [Target T] (hwide : Target.WidePtrWf T)
    {hlc : HasLC} {GF : BundledGFunctors} [InvGS_gen hlc GF] [BasicMemGS T GF] [OutputGS GF]
    (H_conc : iHandler (ConcSig (BasicMem T)) GF)
    (TermPost : TerminationInfo → IProp GF)
    {LeakPost : IProp GF}
    (self : Thread (BasicMem T)) (env : GlobalEnv (BasicMem T))
    (field : Int) (expr : ValueExpr)
    (fields : List (Offset × Ty)) (size : Size) (align : Align)
    (expr_ty : Ty) (fal : Align)
    (hwf : (Ty.Union fields [(Size.ZERO, size)] size align).Wf T env.prog)
    (hge : 0 ≤ field)
    (hfget : fields[field.toNat]? = some (Size.ZERO, expr_ty))
    (hflay : expr_ty.layout? T = some (.Sized size fal))
    (Φ : (Value (BasicProvenance Unit) × Ty) × Thread (BasicMem T) → IProp GF)
    (P : IProp GF)
    (hexpr : P ⊢ iwp_itree (lang_iHandler T H_conc LeakPost) NoErrPost (self.evalValueLang env expr).run
      (fun ((v, _), th1) => iprop(
        val_valid T env v expr_ty ∗
        (∀ enc : List ByteVal,
          ⌜expr_ty.encode T v = .ret enc⌝ -∗
          val_valid T env (.Union [enc]) (.Union fields [(Size.ZERO, size)] size align) -∗
            Φ ((.Union [enc], .Union fields [(Size.ZERO, size)] size align), th1))))) :
    P ⊢ iwp_itree (lang_iHandler T H_conc LeakPost) TermPost
      (self.evalValueLang env (.Union field expr (.Union fields [(Size.ZERO, size)] size align))).run Φ := by
  obtain ⟨hewf, fsz', fal', hflay', _⟩ :=
    wf_union_field T env.prog fields [(Size.ZERO, size)] size align hwf field.toNat Size.ZERO expr_ty hfget
  rw [hflay] at hflay'; cases hflay'
  iapply (iwp_evalValue_union hwide H_conc TermPost self env field expr fields [(Size.ZERO, size)]
    size align Size.ZERO expr_ty hwf hge hfget Φ P)
  iintro HP
  ihave H1 := hexpr $$ HP
  iapply iwp_itree_mono $$ H1
  intro ((v, _), th1)
  iintro ⟨Hv, Hwand⟩
  isplitl [Hv]; · iexact Hv
  iintro %enc %data1 ⟨%henc, %hdata1⟩ Hval_u
  have henc_len : enc.length = size.bytesNat :=
    Ty.encode_length env.prog expr_ty v enc size fal hewf hflay ((runPanic_eq_ok_iff _ _).mpr henc)
  have hdata1_eq : data1 = enc := by
    rw [hdata1]
    have hlen_raw : enc.length = size.raw := by simpa [Size.bytesNat] using henc_len
    have hd0 : (List.replicate size.bytesNat (AbstractByte.Uninit : ByteVal)).drop (Size.ZERO.bytesNat + enc.length) = [] := by
      apply List.drop_eq_nil_of_le
      simp only [List.length_replicate, Size.ZERO, Size.bytesNat, hlen_raw, Nat.zero_add, Nat.le_refl]
    simp only [Size.ZERO, Size.bytesNat] at hd0 ⊢
    rw [hd0]
    simp only [List.take_zero, List.nil_append, List.append_nil]
  have hchunks_eq : ([(Size.ZERO, size)].map fun c => subsliceBytes data1 c.1.bytesNat c.2.bytesNat) = [enc] := by
    rw [hdata1_eq]
    simpa [Size.ZERO, Size.bytesNat, henc_len] using subsliceBytes_zero_full enc
  rw [hchunks_eq]
  iapply Hwand
  · ipureintro; exact henc
  · rw [← hchunks_eq]; iexact Hval_u

end UnionValueWP

section GetDiscriminantWP

private theorem iwp_decodeDiscriminant_raw {T : Type} [Target T]
    {hlc : HasLC} {GF : BundledGFunctors} [InvGS_gen hlc GF] [BasicMemGS T GF] [OutputGS GF]
    (H_conc : iHandler (ConcSig (BasicMem T)) GF)
    (TermPost : TerminationInfo → IProp GF)
    {LeakPost : IProp GF}
    (env : GlobalEnv (BasicMem T))
    (p : Place (BasicProvenance Unit))
    (id : AllocId) (off : Offset) (dq dq_alive : DFrac)
    (kind : AllocationKind) (base_addr : Address) (alloc_sz : Size) (alloc_al : Align)
    (variants : SpecMap Int Variant) (size : Size) (bs : List ByteVal) (d : Int)
    (hprov : p.ptr.thin_pointer.provenance = some (id, ()))
    (hoff : off.bytes = p.ptr.thin_pointer.addr - base_addr)
    (hlen : bs.length = size.bytesNat)
    (hinb_sz : SpecInt.inBounds size.bytes .Signed (Target.ptrSize T) = true)
    (hinb_base : SpecInt.inBounds p.ptr.thin_pointer.addr .Unsigned (Target.ptrSize T) = true)
    (hinb_end : SpecInt.inBounds (p.ptr.thin_pointer.addr + size.bytes) .Unsigned (Target.ptrSize T) = true) :
    ∀ (d_tree : Discriminator),
      Discriminator.checkWf size variants d_tree = .ok () →
      decodeDiscriminant T (fun offset sz => SpecList.subsliceWithLengthM bs offset.bytes sz.bytes) d_tree =
        ITree.ret (some d) →
      alloc_info (T := T) id kind base_addr alloc_sz alloc_al ∗
      alloc_slice_pts (T := T) id off dq bs ∗
      ptr_inbounds_alive T p.ptr.thin_pointer size.bytes dq_alive ⊢
        iwp_itree (lang_iHandler T H_conc LeakPost) TermPost
          (decodeDiscriminant T (fun idx sz => do
            let ptr ← env.ptrOffsetInboundsLang p.ptr.thin_pointer idx.bytes
            triggerMem (.load ptr sz Align.ONE .None)) d_tree).run
          (fun res => iprop(⌜res = some d⌝ ∗
            alloc_slice_pts (T := T) id off dq bs ∗
            ptr_inbounds_alive T p.ptr.thin_pointer size.bytes dq_alive)) := by
  intro d_tree
  refine Nat.strongRecOn (motive := fun m => ∀ (d_tree : Discriminator),
      sizeOf d_tree ≤ m →
      Discriminator.checkWf size variants d_tree = .ok () →
      decodeDiscriminant T (fun offset sz => SpecList.subsliceWithLengthM bs offset.bytes sz.bytes) d_tree =
        ITree.ret (some d) →
      alloc_info (T := T) id kind base_addr alloc_sz alloc_al ∗
      alloc_slice_pts (T := T) id off dq bs ∗
      ptr_inbounds_alive T p.ptr.thin_pointer size.bytes dq_alive ⊢
        iwp_itree (lang_iHandler T H_conc LeakPost) TermPost
          (decodeDiscriminant T (fun idx sz => do
            let ptr ← env.ptrOffsetInboundsLang p.ptr.thin_pointer idx.bytes
            triggerMem (.load ptr sz Align.ONE .None)) d_tree).run
          (fun res => iprop(⌜res = some d⌝ ∗
            alloc_slice_pts (T := T) id off dq bs ∗
            ptr_inbounds_alive T p.ptr.thin_pointer size.bytes dq_alive)))
    (sizeOf d_tree) ?_ d_tree (Nat.le_refl _)
  intro m ih d_tree hsz_m hwf_d hdec
  cases d_tree with
  | Known val =>
    unfold decodeDiscriminant at hdec ⊢
    simp only [Pure.pure, ITree.pure, ITree.ret.injEq, Option.some.injEq] at hdec
    subst hdec
    dsimp only [ExceptT.run, ExceptT.mk, ITree.pure, Pure.pure, ExceptT.pure, iwp_itree]
    iintro ⟨_, Hsl, Hal⟩
    imodintro
    isplitr; · ipureintro; rfl
    isplitl [Hsl]; · iexact Hsl
    iexact Hal
  | Invalid =>
    unfold decodeDiscriminant at hdec
    simp [Pure.pure, ITree.pure] at hdec
  | Branch offset value_type fallback children =>
    obtain ⟨hfit, hwf_fb, hwf_ch⟩ := discriminator_branch_wf hwf_d
    have hle_off_sz : offset.raw ≤ size.raw := by omega
    have hinb_off : SpecInt.inBounds offset.bytes .Signed (Target.ptrSize T) = true :=
      specInt_inBounds_signed_le (Int.natCast_nonneg _) (by simp [Size.bytes]; exact hle_off_sz) hinb_sz
    have hpos_base : 0 ≤ p.ptr.thin_pointer.addr := by
      have hpos_ptr : 0 < (Target.ptrSize T).raw := specInt_inBounds_pos_raw hinb_base
      exact ((specInt_inBounds_unsigned_iff hpos_ptr).mp hinb_base).1
    have hinb_res : SpecInt.inBounds (p.ptr.thin_pointer.addr + offset.bytes) .Unsigned (Target.ptrSize T) = true :=
      specInt_inBounds_unsigned_le (Int.add_nonneg hpos_base (Int.natCast_nonneg _))
        (by simp [Size.bytes]; exact hle_off_sz) hinb_end
    let sub := subsliceBytes bs offset.bytesNat value_type.size.bytesNat
    have hsub_le : offset.bytesNat + value_type.size.bytesNat ≤ bs.length := by
      rw [hlen]; simp only [Size.bytesNat]; exact hfit
    have hsub_len : sub.length = value_type.size.bytesNat :=
      subsliceBytes_length bs offset.bytesNat value_type.size.bytesNat hsub_le
    have hsub_m : SpecList.subsliceWithLengthM bs offset.bytes value_type.size.bytes = ITree.ret sub := by
      simpa [Size.bytes, Size.bytesNat, sub] using
        subsliceWithLengthM_eq_subsliceBytes bs offset.bytesNat value_type.size.bytesNat hsub_le
    rw [decodeDiscriminant.eq_3] at hdec ⊢
    change ITree.bind (SpecList.subsliceWithLengthM bs offset.bytes value_type.size.bytes) _ = _ at hdec
    rw [hsub_m] at hdec
    simp only [ITree.bind] at hdec
    have hdec_int_ex : ∃ valOpt, OptionT.run (decodeIntBytes T value_type sub) = ITree.ret valOpt := by
      cases hd : OptionT.run (decodeIntBytes T value_type sub) with
      | ret x => exact ⟨x, rfl⟩
      | vis q k =>
        exfalso
        change ITree.bind (OptionT.run (decodeIntBytes T value_type sub)) _ = _ at hdec
        rw [hd] at hdec
        cases q
        simp only [ITree.bind] at hdec
        cases hdec
    obtain ⟨valOpt, hdec_int_ret⟩ := hdec_int_ex
    change ITree.bind (OptionT.run (decodeIntBytes T value_type sub)) _ = _ at hdec
    rw [hdec_int_ret] at hdec
    simp only [ITree.bind] at hdec
    cases valOpt with
    | none =>
      simp [Pure.pure, ITree.pure] at hdec
    | some val =>
      dsimp only at hdec
      iintro ⟨Hinfo, Hsl, Hal⟩
      iapply (iwp_itree_noErr_bind (lang_iHandler T H_conc LeakPost) TermPost)
      iapply (iwp_itree_noErr_bind (lang_iHandler T H_conc LeakPost) NoErrPost
        (env.ptrOffsetInboundsLang p.ptr.thin_pointer offset.bytes))
      icases (ptr_inbounds_alive_shrink (T := T) (GF := GF) p.ptr.thin_pointer offset size dq_alive hle_off_sz) $$ Hal with
        ⟨Hal_off, Hal_back⟩
      ihave Hptr := iwp_ptrOffsetInboundsLang H_conc NoErrPost env p.ptr.thin_pointer offset.bytes dq_alive
        hinb_off hinb_res $$ Hal_off
      ihave Hw_ptr := iwp_itree_frame_r (lang_iHandler T H_conc LeakPost) NoErrPost _ _
        (iprop((ptr_inbounds_alive T p.ptr.thin_pointer offset.bytes dq_alive -∗
          ptr_inbounds_alive T p.ptr.thin_pointer size.bytes dq_alive) ∗
          alloc_info (T := T) id kind base_addr alloc_sz alloc_al ∗
          alloc_slice_pts (T := T) id off dq bs)) $$ [Hal_back Hinfo Hsl] Hptr
      · isplitl [Hal_back]; · iexact Hal_back
        isplitl [Hinfo]; · iexact Hinfo
        iexact Hsl
      iapply iwp_itree_mono $$ Hw_ptr
      intro ptr'; iintro ⟨⟨%hptr', Hal_off'⟩, Hal_back, Hinfo, Hsl⟩
      subst hptr'
      ihave Hal' := Hal_back $$ Hal_off'
      icases (alloc_slice_pts_acc_subslice (T := T) id off dq bs offset.bytesNat value_type.size.bytesNat hsub_le).mp $$ Hsl with
        ⟨Hsub, Hrest⟩
      let ptr' : ThinPointer (BasicProvenance Unit) :=
        { addr := p.ptr.thin_pointer.addr + offset.bytes, provenance := p.ptr.thin_pointer.provenance }
      have hal1 : Align.ONE.isAligned ptr'.addr = true := by
        simp only [Align.isAligned, Align.ONE, Align.bytes, Align.bytesNat, beq_iff_eq]; exact Int.emod_one _
      have hoff' : (⟨off.bytesNat + offset.bytesNat⟩ : Offset).bytes = ptr'.addr - base_addr := by
        simp only [ptr', Size.bytes, Size.bytesNat]
        have h1 : off.bytes = p.ptr.thin_pointer.addr - base_addr := hoff
        change (off.raw : Int) = p.ptr.thin_pointer.addr - base_addr at h1
        change ((off.raw + offset.raw : Nat) : Int) = p.ptr.thin_pointer.addr + (offset.raw : Int) - base_addr
        omega
      have hld_wp : alloc_info (T := T) id kind base_addr alloc_sz alloc_al ∗
          alloc_slice_pts (T := T) id ⟨off.bytesNat + offset.bytesNat⟩ dq sub ⊢
          iwp_itree (lang_iHandler T H_conc LeakPost) NoErrPost
            (triggerMem (M := BasicMem T) (.load ptr' value_type.size Align.ONE .None)).run
            (fun bs' => iprop(⌜bs' = sub⌝ ∗
              alloc_info (T := T) id kind base_addr alloc_sz alloc_al ∗
              alloc_slice_pts (T := T) id ⟨off.bytesNat + offset.bytesNat⟩ dq sub)) := by
        iintro ⟨#Hi_in, Hsub_in⟩
        iapply (iwp_lang_triggerMem H_conc NoErrPost (.load ptr' value_type.size Align.ONE .None))
        dsimp only [basicMem_iHandler, basicMem_handle, basicMem_load_spec]
        isplit; · ipureintro; exact hal1
        by_cases hz : value_type.size.isZero = true
        · have hsub_nil : sub = [] := List.length_eq_zero_iff.mp
            (hsub_len.trans (by simp [Size.isZero, Size.bytesNat] at hz ⊢; omega))
          ileft; isplit; · ipureintro; exact hz
          rw [hsub_nil]; isplit; · ipureintro; rfl
          isplitr; · iexact Hi_in
          iexact Hsub_in
        · have hnz : value_type.size.isZero = false := Bool.eq_false_iff.mpr hz
          iright; isplit; · ipureintro; exact hnz
          iexists id, kind, base_addr, alloc_sz, alloc_al, ⟨off.bytesNat + offset.bytesNat⟩, dq, sub
          isplit; · ipureintro; exact ⟨hprov, hoff', hsub_len⟩
          isplit; · iexact Hi_in
          isplitl [Hsub_in]; · iexact Hsub_in
          iintro Hsub'; isplit; · ipureintro; rfl
          isplitr; · iexact Hi_in
          iexact Hsub'
      ihave Hld := hld_wp $$ [Hinfo Hsub]
      · isplitl [Hinfo]; · iexact Hinfo
        iexact Hsub
      ihave Hw_ld := iwp_itree_frame_r (lang_iHandler T H_conc LeakPost) NoErrPost _ _
        (iprop((alloc_slice_pts (T := T) id off dq (bs.take offset.bytesNat) ∗
          alloc_slice_pts (T := T) id ⟨off.bytesNat + offset.bytesNat + value_type.size.bytesNat⟩ dq
            (bs.drop (offset.bytesNat + value_type.size.bytesNat))) ∗
          ptr_inbounds_alive T p.ptr.thin_pointer size.bytes dq_alive)) $$ [Hrest Hal'] Hld
      · isplitl [Hrest]; · iexact Hrest
        iexact Hal'
      iapply iwp_itree_mono $$ Hw_ld
      intro bytes'; iintro ⟨⟨%hbytes', Hinfo, Hsub'⟩, Hrest, Hal''⟩
      subst hbytes'
      ihave Hsl' := (alloc_slice_pts_acc_subslice (T := T) id off dq bs offset.bytesNat value_type.size.bytesNat hsub_le).mpr $$
        [Hsub' Hrest]
      · isplitl [Hsub']; · iexact Hsub'
        iexact Hrest
      have hl_dec : (liftM (decodeIntBytes T value_type sub).run :
          LangStepM (BasicMem T) (Option Int)) = pure (some val) :=
        liftM_panic_ret _ _ hdec_int_ret
      dsimp only
      rw [hl_dec, pure_bind]
      dsimp only
      rcases children with ⟨centries⟩
      cases hfind : centries.find? (fun ((start, «end»), _) => decide (start ≤ val) && decide (val < «end»)) with
      | some p_ch =>
        rcases p_ch with ⟨⟨s, e⟩, child⟩
        dsimp only at hdec
        rw [hfind] at hdec
        have hmem_c := List.mem_of_find?_eq_some hfind
        have hwf_c := hwf_ch ((s, e), child) hmem_c
        have hlt_c : sizeOf child < sizeOf (Discriminator.Branch offset value_type fallback ⟨centries⟩) := by
          have hm := List.sizeOf_lt_of_mem hmem_c
          simp [Prod.mk.sizeOf_spec] at hm ⊢; omega
        iapply (ih (m - 1) (by omega) child (by omega) hwf_c hdec)
        isplitl [Hinfo]; · iexact Hinfo
        isplitl [Hsl']; · iexact Hsl'
        iexact Hal''
      | none =>
        dsimp only at hdec
        rw [hfind] at hdec
        have hlt_fb : sizeOf fallback < sizeOf (Discriminator.Branch offset value_type fallback ⟨centries⟩) := by
          simp [Discriminator.Branch.sizeOf_spec]; omega
        iapply (ih (m - 1) (by omega) fallback (by omega) hwf_fb hdec)
        isplitl [Hinfo]; · iexact Hinfo
        isplitl [Hsl']; · iexact Hsl'
        iexact Hal''

/-- Raw byte-slice WP rule for `ValueExpr.GetDiscriminant`: given `place_pts_raw` of an enum
place whose bytes decode via `decodeDiscriminant` to `some d`, evaluates `GetDiscriminant` to
`(.Int d, .Int discr_ty)` and returns `place_pts_raw` and `ptr_inbounds_alive` intact. -/
theorem iwp_evalValue_getDiscriminant_raw {T : Type} [Target T]
    {hlc : HasLC} {GF : BundledGFunctors} [InvGS_gen hlc GF] [BasicMemGS T GF] [OutputGS GF]
    (H_conc : iHandler (ConcSig (BasicMem T)) GF)
    (TermPost : TerminationInfo → IProp GF)
    {LeakPost : IProp GF}
    (self : Thread (BasicMem T)) (env : GlobalEnv (BasicMem T))
    (placeExpr : PlaceExpr)
    (Φ : (Value (BasicProvenance Unit) × Ty) × Thread (BasicMem T) → IProp GF)
    (P : IProp GF)
    (hplace : P ⊢ iwp_itree (lang_iHandler T H_conc LeakPost) NoErrPost (self.evalPlaceLang env placeExpr).run
      (fun ((p, ty), th1) => iprop(∃ variants discr_ty disc size align dq dq_alive bs d,
        ⌜ty = .Enum variants discr_ty disc size align ∧
          ty.Wf T env.prog ∧
          decodeDiscriminant T (fun offset sz => SpecList.subsliceWithLengthM bs offset.bytes sz.bytes) disc =
            ITree.ret (some d) ∧
          SpecInt.inBounds size.bytes .Signed (Target.ptrSize T) = true ∧
          SpecInt.inBounds p.ptr.thin_pointer.addr .Unsigned (Target.ptrSize T) = true ∧
          SpecInt.inBounds (p.ptr.thin_pointer.addr + size.bytes) .Unsigned (Target.ptrSize T) = true⌝ ∗
        place_pts_raw T env p dq bs ty ∗
        ptr_inbounds_alive T p.ptr.thin_pointer size.bytes dq_alive ∗
        (place_pts_raw T env p dq bs ty -∗
          ptr_inbounds_alive T p.ptr.thin_pointer size.bytes dq_alive -∗
          Φ ((.Int d, .Int discr_ty), th1))))) :
    P ⊢ iwp_itree (lang_iHandler T H_conc LeakPost) TermPost
      (self.evalValueLang env (.GetDiscriminant placeExpr)).run Φ := by
  iintro HP
  unfold Thread.evalValueLang
  iapply (iwp_itree_noErr_bind (lang_iHandler T H_conc LeakPost) TermPost (self.evalPlaceLang env placeExpr))
  ihave H1 := hplace $$ HP
  iapply iwp_itree_mono $$ H1
  intro ((p, ty), th1)
  iintro ⟨%variants, %discr_ty, %disc, %size, %align, %dq, %dq_alive, %bs, %d,
    ⟨%hty, %hwf, %hdec, %hinb_sz, %hinb_base, %hinb_end⟩, Hraw, Hal, Hwand⟩
  subst hty
  let enumTy := Ty.Enum variants discr_ty disc size align
  have hlay_e : enumTy.layout? T = some (.Sized size align) := rfl
  have hwf_disc := ty_enum_checkWf_parts env.prog variants discr_ty disc size align hwf
  icases (place_pts_raw_iff_meta T env p dq bs enumTy).mp $$ Hraw with
    ⟨%id, %off, %sz', %al', ⟨%hlay', %hlen_bs⟩, #Hm, Hsl⟩
  rw [hlay_e] at hlay'; cases hlay'
  icases (show place_meta T p enumTy id off ⊢@{IProp GF}
      place_meta T p enumTy id off ∗
      iprop(∃ kind base_addr alloc_sz alloc_al,
        ⌜p.aligned = true ∧ p.ptr.thin_pointer.provenance = some (id, ()) ∧
          off.bytes = p.ptr.thin_pointer.addr - base_addr⌝ ∗
        alloc_info (T := T) id kind base_addr alloc_sz alloc_al) from by
      unfold place_meta
      iintro ⟨%k, %ba, %asz, %aal, %s, %a, %hp, #Hi⟩
      isplitr
      · iexists k, ba, asz, aal, s, a
        isplitr; · ipureintro; exact hp
        iexact Hi
      · iexists k, ba, asz, aal
        isplitr; · ipureintro; exact ⟨hp.1, hp.2.1, hp.2.2.1⟩
        iexact Hi) $$ Hm with ⟨Hm', ⟨%kind, %base_addr, %alloc_sz, %alloc_al, ⟨%hpa, %hprov, %hoff⟩, Hinfo⟩⟩
  dsimp only
  simp only [hpa, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
  iapply (iwp_itree_noErr_bind (lang_iHandler T H_conc LeakPost) TermPost)
  ihave Hdisc := iwp_decodeDiscriminant_raw H_conc NoErrPost env p id off dq dq_alive
    kind base_addr alloc_sz alloc_al variants size bs d hprov hoff hlen_bs hinb_sz hinb_base hinb_end
    disc hwf_disc hdec $$ [Hinfo Hsl Hal]
  · isplitl [Hinfo]; · iexact Hinfo
    isplitl [Hsl]; · iexact Hsl
    iexact Hal
  ihave Hw := iwp_itree_frame_r (lang_iHandler T H_conc LeakPost) NoErrPost _ _
    (iprop(place_meta T p enumTy id off ∗
      (place_pts_raw T env p dq bs enumTy -∗
        ptr_inbounds_alive T p.ptr.thin_pointer size.bytes dq_alive -∗
        Φ ((Value.Int d, Ty.Int discr_ty), th1)))) $$ [Hm' Hwand] Hdisc
  · isplitl [Hm']; · iexact Hm'
    iexact Hwand
  iapply iwp_itree_mono $$ Hw
  intro discOpt; iintro ⟨⟨%hopt, Hsl', Hal'⟩, Hm', Hwand⟩
  subst hopt
  dsimp only [ExceptT.run, ExceptT.mk, ITree.pure, Pure.pure, ExceptT.pure, iwp_itree]
  imodintro
  have hmk : (place_meta T p enumTy id off ∗ alloc_slice_pts (T := T) id off dq bs ⊢@{IProp GF}
      place_pts_raw T env p dq bs enumTy) := by
    iintro ⟨#Hm_in, Hsl_in⟩
    iapply (place_pts_raw_iff_meta T env p dq bs enumTy).mpr
    iexists id, off, size, align
    isplitr; · ipureintro; exact ⟨hlay_e, hlen_bs⟩
    isplitr; · iexact Hm_in
    iexact Hsl_in
  ihave Hraw' := hmk $$ [Hm' Hsl']
  · isplitl [Hm']; · iexact Hm'
    iexact Hsl'
  iapply Hwand $$ Hraw' Hal'

/-- Typed `place_pts` WP rule for `ValueExpr.GetDiscriminant`: using
`PlaceAlgebraSum.place_pts_enum_to_raw_tagger`, evaluates `GetDiscriminant` on a `place_pts` of
`.Variant d data` directly to `(.Int d, .Int discr_ty)` and returns `place_pts` intact. -/
theorem iwp_evalValue_getDiscriminant {T : Type} [Target T]
    {hlc : HasLC} {GF : BundledGFunctors} [InvGS_gen hlc GF] [BasicMemGS T GF] [OutputGS GF]
    (H_conc : iHandler (ConcSig (BasicMem T)) GF)
    (TermPost : TerminationInfo → IProp GF)
    {LeakPost : IProp GF}
    (self : Thread (BasicMem T)) (env : GlobalEnv (BasicMem T))
    (placeExpr : PlaceExpr)
    (Φ : (Value (BasicProvenance Unit) × Ty) × Thread (BasicMem T) → IProp GF)
    (P : IProp GF)
    (hplace : P ⊢ iwp_itree (lang_iHandler T H_conc LeakPost) NoErrPost (self.evalPlaceLang env placeExpr).run
      (fun ((p, ty), th1) => iprop(∃ variants discr_ty disc size align dq dq_alive d data,
        ⌜ty = .Enum variants discr_ty disc size align ∧
          ty.Wf T env.prog ∧
          SpecInt.inBounds size.bytes .Signed (Target.ptrSize T) = true ∧
          SpecInt.inBounds p.ptr.thin_pointer.addr .Unsigned (Target.ptrSize T) = true ∧
          SpecInt.inBounds (p.ptr.thin_pointer.addr + size.bytes) .Unsigned (Target.ptrSize T) = true⌝ ∗
        place_pts T env p dq (.Variant d data) ty ∗
        ptr_inbounds_alive T p.ptr.thin_pointer size.bytes dq_alive ∗
        (place_pts T env p dq (.Variant d data) ty -∗
          ptr_inbounds_alive T p.ptr.thin_pointer size.bytes dq_alive -∗
          Φ ((.Int d, .Int discr_ty), th1))))) :
    P ⊢ iwp_itree (lang_iHandler T H_conc LeakPost) TermPost
      (self.evalValueLang env (.GetDiscriminant placeExpr)).run Φ := by
  iapply (iwp_evalValue_getDiscriminant_raw H_conc TermPost self env placeExpr Φ P)
  iintro HP
  ihave H1 := hplace $$ HP
  iapply iwp_itree_mono $$ H1
  intro ((p, ty), th1)
  iintro ⟨%variants, %discr_ty, %disc, %size, %align, %dq, %dq_alive, %d, %data,
    ⟨%hty, %hwf, %hinb_sz, %hinb_base, %hinb_end⟩, Hpts, Hal, Hwand⟩
  subst hty
  let enumTy := Ty.Enum variants discr_ty disc size align
  have hlay_e : enumTy.layout? T = some (.Sized size align) := rfl
  icases (show place_pts T env p dq (.Variant d data) enumTy ⊢@{IProp GF}
      place_pts T env p dq (.Variant d data) enumTy ∗ ⌜∃ var, variants.get d = some var⌝ from by
    iintro Hp
    icases (show place_pts T env p dq (.Variant d data) enumTy ⊢@{IProp GF}
        ∃ bs, ⌜enumTy.encode T (.Variant d data) = ITree.ret bs⌝ ∗
          place_pts_raw T env p dq bs enumTy ∗ val_valid T env (.Variant d data) enumTy from by
      unfold place_pts; exact .rfl) $$ Hp with ⟨%bs, %henc, Hraw, #Hv⟩
    have hv_get : (val_valid T env (.Variant d data) enumTy ⊢@{IProp GF} ⌜∃ var, variants.get d = some var⌝) := by
      cases hg : variants.get d with
      | none =>
        conv => lhs; unfold val_valid
        dsimp only; rw [hg]
        iintro Hf; iexfalso; iexact Hf
      | some v =>
        iintro _; ipureintro; exact ⟨v, rfl⟩
    ihave %hget := hv_get $$ Hv
    isplitl [Hraw]
    · unfold place_pts; iexists bs; isplitr; · ipureintro; exact henc
      isplitl [Hraw]; · iexact Hraw
      iexact Hv
    · ipureintro; exact hget) $$ Hpts with ⟨Hpts, %hex⟩
  obtain ⟨var, hget⟩ := hex
  obtain ⟨_, _, _, _, _, hbounds, hpw_sym⟩ :=
    enum_variant_wf_props T env.prog variants discr_ty disc size align hwf d var hget
  icases (place_pts_enum_to_raw_tagger T env p dq d data variants discr_ty disc size align var hwf hget) $$ Hpts with
    ⟨%id, %off, %bs, %bytes0, %var_al,
      ⟨_, _, _, %hbs_len, _, %hdisc_dec, _, %htags, _⟩,
      #Hm, _, Htags, Hgaps, Hrecomb⟩
  ihave Htags_iv := (tagger_slices_to_intervals_aux T id off dq bs var.tagger.entries
    (fun e he => let ⟨tb, h1, _, h3⟩ := htags e he; ⟨tb, h1, h3⟩)) $$ [Htags]
  · unfold tagger_slices; iexact Htags
  ihave Hsl := (alloc_slice_pts_split_intervals (T := T) id off dq size
      (taggerIntervals var.tagger) bs hbounds hpw_sym hbs_len).mpr $$ [Htags_iv Hgaps]
  · isplitl [Htags_iv]; · unfold taggerIntervals; iexact Htags_iv
    iexact Hgaps
  iexists variants, discr_ty, disc, size, align, dq, dq_alive, bs, d
  isplitr
  · ipureintro; exact ⟨rfl, hwf, hdisc_dec, hinb_sz, hinb_base, hinb_end⟩
  isplitl [Hsl]
  · iapply (place_pts_raw_iff_meta T env p dq bs enumTy).mpr
    iexists id, off, size, align
    isplitr; · ipureintro; exact ⟨hlay_e, hbs_len⟩
    isplitr; · iexact Hm
    iexact Hsl
  isplitl [Hal]; · iexact Hal
  iintro Hraw' Hal'
  icases (place_pts_raw_iff_meta T env p dq bs enumTy).mp $$ Hraw' with
    ⟨%id', %off', %sz', %al', ⟨%hlay', %hbs_len'⟩, #Hm', Hsl'⟩
  rw [hlay_e] at hlay'; cases hlay'
  ihave %heq := place_meta_agree T p enumTy id' id off' off $$ Hm' Hm
  obtain ⟨rfl, rfl⟩ := heq
  icases (alloc_slice_pts_split_intervals (T := T) id' off' dq size
      (taggerIntervals var.tagger) bs hbounds hpw_sym hbs_len').mp $$ Hsl' with ⟨Htags_iv', Hgaps'⟩
  ihave Htags' := (tagger_intervals_to_slices_aux T id' off' dq bs var.tagger.entries
    (fun e he => let ⟨tb, h1, _, h3⟩ := htags e he; ⟨tb, h1, h3⟩)) $$ [Htags_iv']
  · unfold taggerIntervals at *; iexact Htags_iv'
  ihave Hpts' := Hrecomb $$ [Htags'] Hgaps'
  · unfold tagger_slices; iexact Htags'
  iapply Hwand $$ Hpts' Hal'

end GetDiscriminantWP

section SetDiscriminantWP

private theorem iwp_forIn_encodeDiscriminant_raw {T : Type} [Target T]
    {hlc : HasLC} {GF : BundledGFunctors} [InvGS_gen hlc GF] [BasicMemGS T GF] [OutputGS GF]
    (H_conc : iHandler (ConcSig (BasicMem T)) GF)
    (TermPost : TerminationInfo → IProp GF)
    {LeakPost : IProp GF}
    (env : GlobalEnv (BasicMem T))
    (p : Place (BasicProvenance Unit))
    (id : AllocId) (off : Offset) (size : Size) (dq_alive : DFrac)
    (kind : AllocationKind) (base_addr : Address) (alloc_sz : Size) (alloc_al : Align)
    (hprov : p.ptr.thin_pointer.provenance = some (id, ()))
    (hoff : off.bytes = p.ptr.thin_pointer.addr - base_addr)
    (hinb_sz : SpecInt.inBounds size.bytes .Signed (Target.ptrSize T) = true)
    (hinb_base : SpecInt.inBounds p.ptr.thin_pointer.addr .Unsigned (Target.ptrSize T) = true)
    (hinb_end : SpecInt.inBounds (p.ptr.thin_pointer.addr + size.bytes) .Unsigned (Target.ptrSize T) = true) :
    ∀ (entries : List (Offset × (IntType × Int))),
      (∀ e ∈ entries, 0 < e.2.1.size.raw ∧ e.2.1.canRepresent e.2.2 = true ∧
        e.1.raw + e.2.1.size.raw ≤ size.raw) →
      alloc_info (T := T) id kind base_addr alloc_sz alloc_al ∗
      ptr_inbounds_alive T p.ptr.thin_pointer size.bytes dq_alive ∗
      ([∗list] e ∈ entries, iprop(∃ old_tb : List ByteVal,
        ⌜old_tb.length = e.2.1.size.bytesNat⌝ ∗
        alloc_slice_pts (T := T) id ⟨off.bytesNat + e.1.bytesNat⟩ (.own 1) old_tb)) ⊢
        iwp_itree (lang_iHandler T H_conc LeakPost) TermPost
          (forIn entries PUnit.unit (fun (x : Offset × (IntType × Int)) _ => do
            let bytes ← liftM (encodeIntBytes T x.2.1 (Prov := BasicProvenance Unit) x.2.2)
            let ptr ← env.ptrOffsetInboundsLang p.ptr.thin_pointer x.1.bytes
            triggerMem (.store ptr bytes Align.ONE .None)
            pure (ForInStep.yield PUnit.unit))).run
          (fun () => iprop(
            ([∗list] e ∈ entries, iprop(∃ tb : List ByteVal,
              ⌜encodeIntBytes T e.2.1 (Prov := BasicProvenance Unit) e.2.2 = ITree.ret tb⌝ ∗
              alloc_slice_pts (T := T) id ⟨off.bytesNat + e.1.bytesNat⟩ (.own 1) tb)) ∗
            ptr_inbounds_alive T p.ptr.thin_pointer size.bytes dq_alive))
  | [], _ => by
    simp only [List.forIn_nil, Pure.pure, ITree.pure, ExceptT.pure, ExceptT.run, ExceptT.mk, iwp_itree]
    iintro ⟨_, Hal, _⟩
    imodintro
    isplitr
    · iapply (BigSepL.bigSepL_nil (PROP := IProp GF)).mpr; itrivial
    · iexact Hal
  | (toff, (tity, tval)) :: rest, hfit => by
    obtain ⟨hpos, hrep, hbound⟩ := hfit (toff, (tity, tval)) (by simp)
    dsimp only at hpos hrep hbound
    have hrest_fit : ∀ e ∈ rest, 0 < e.2.1.size.raw ∧ e.2.1.canRepresent e.2.2 = true ∧
        e.1.raw + e.2.1.size.raw ≤ size.raw :=
      fun e he => hfit e (List.mem_cons_of_mem _ he)
    obtain ⟨bs_u8, _, henc, hbslen⟩ := encodeIntBytes_eq_ret T tity tval (Prov := BasicProvenance Unit) hrep
    let tb : List ByteVal := bs_u8.map (fun b => .Init b none)
    have htb_len : tb.length = tity.size.bytesNat := by simp [tb, hbslen]
    have htb_ne : tb ≠ [] := by
      intro hnil
      have hl0 : tb.length = 0 := by rw [hnil]; rfl
      rw [htb_len] at hl0
      simp [Size.bytesNat] at hl0; omega
    have hle_off_sz : toff.raw ≤ size.raw := by omega
    have hinb_off : SpecInt.inBounds toff.bytes .Signed (Target.ptrSize T) = true :=
      specInt_inBounds_signed_le (Int.natCast_nonneg _) (by simp [Size.bytes]; exact hle_off_sz) hinb_sz
    have hpos_base : 0 ≤ p.ptr.thin_pointer.addr := by
      have hpos_ptr : 0 < (Target.ptrSize T).raw := specInt_inBounds_pos_raw hinb_base
      exact ((specInt_inBounds_unsigned_iff hpos_ptr).mp hinb_base).1
    have hinb_res : SpecInt.inBounds (p.ptr.thin_pointer.addr + toff.bytes) .Unsigned (Target.ptrSize T) = true :=
      specInt_inBounds_unsigned_le (Int.add_nonneg hpos_base (Int.natCast_nonneg _))
        (by simp [Size.bytes]; exact hle_off_sz) hinb_end
    have hl_enc : (liftM (encodeIntBytes T tity (Prov := BasicProvenance Unit) tval) :
        LangStepM (BasicMem T) (SpecList ByteVal)) = pure tb :=
      liftM_panic_ret _ _ henc
    simp only [List.forIn_cons]
    simp only [bind_assoc, hl_enc, pure_bind]
    iintro ⟨Hinfo, Hal, Hslices⟩
    icases (BigSepL.bigSepL_cons (PROP := IProp GF)).mp $$ Hslices with ⟨⟨%old_tb, %hold_len, Hsl0⟩, Hrest⟩
    icases (ptr_inbounds_alive_shrink (T := T) (GF := GF) p.ptr.thin_pointer toff size dq_alive hle_off_sz) $$ Hal with
      ⟨Hal_off, Hal_back⟩
    iapply (iwp_itree_noErr_bind (lang_iHandler T H_conc LeakPost) TermPost
      (env.ptrOffsetInboundsLang p.ptr.thin_pointer toff.bytes))
    ihave Hptr := iwp_ptrOffsetInboundsLang H_conc NoErrPost env p.ptr.thin_pointer toff.bytes dq_alive
      hinb_off hinb_res $$ Hal_off
    ihave Hw_ptr := iwp_itree_frame_r (lang_iHandler T H_conc LeakPost) NoErrPost _ _
      (iprop((ptr_inbounds_alive T p.ptr.thin_pointer toff.bytes dq_alive -∗
        ptr_inbounds_alive T p.ptr.thin_pointer size.bytes dq_alive) ∗
        alloc_info (T := T) id kind base_addr alloc_sz alloc_al ∗
        alloc_slice_pts (T := T) id ⟨off.bytesNat + toff.bytesNat⟩ (.own 1) old_tb ∗
        ([∗list] e ∈ rest, iprop(∃ old_tb : List ByteVal, ⌜old_tb.length = e.2.1.size.bytesNat⌝ ∗
          alloc_slice_pts (T := T) id ⟨off.bytesNat + e.1.bytesNat⟩ (.own 1) old_tb)))) $$
      [Hal_back Hinfo Hsl0 Hrest] Hptr
    · isplitl [Hal_back]; · iexact Hal_back
      isplitl [Hinfo]; · iexact Hinfo
      isplitl [Hsl0]; · iexact Hsl0
      iexact Hrest
    iapply iwp_itree_mono $$ Hw_ptr
    intro ptr'; iintro ⟨⟨%hptr', Hal_off'⟩, Hal_back, Hinfo, Hsl0, Hrest⟩
    subst hptr'
    ihave Hal' := Hal_back $$ Hal_off'
    let ptr' : ThinPointer (BasicProvenance Unit) :=
      { addr := p.ptr.thin_pointer.addr + toff.bytes, provenance := p.ptr.thin_pointer.provenance }
    have hal1 : Align.ONE.isAligned ptr'.addr = true := by
      simp only [Align.isAligned, Align.ONE, Align.bytes, Align.bytesNat, beq_iff_eq]; exact Int.emod_one _
    have hoff' : (⟨off.bytesNat + toff.bytesNat⟩ : Offset).bytes = ptr'.addr - base_addr := by
      simp only [ptr', Size.bytes, Size.bytesNat]
      have h1 : off.bytes = p.ptr.thin_pointer.addr - base_addr := hoff
      change (off.raw : Int) = p.ptr.thin_pointer.addr - base_addr at h1
      change ((off.raw + toff.raw : Nat) : Int) = p.ptr.thin_pointer.addr + (toff.raw : Int) - base_addr
      omega
    have hst_wp : alloc_info (T := T) id kind base_addr alloc_sz alloc_al ∗
        alloc_slice_pts (T := T) id ⟨off.bytesNat + toff.bytesNat⟩ (.own 1) old_tb ⊢
        iwp_itree (lang_iHandler T H_conc LeakPost) NoErrPost
          (triggerMem (M := BasicMem T) (.store ptr' tb Align.ONE .None)).run
          (fun () => iprop(alloc_info (T := T) id kind base_addr alloc_sz alloc_al ∗
            alloc_slice_pts (T := T) id ⟨off.bytesNat + toff.bytesNat⟩ (.own 1) tb)) := by
      iintro ⟨#Hi_in, Hsl_in⟩
      iapply (iwp_lang_triggerMem H_conc NoErrPost (.store ptr' tb Align.ONE .None))
      dsimp only [basicMem_iHandler, basicMem_handle, basicMem_store_spec]
      isplitr [Hsl_in]; · ipureintro; exact hal1
      iright; isplitr [Hsl_in]; · ipureintro; exact htb_ne
      iexists id, kind, base_addr, alloc_sz, alloc_al, ⟨off.bytesNat + toff.bytesNat⟩, old_tb
      isplitr [Hsl_in]; · ipureintro; exact ⟨hprov, hoff', hold_len.trans htb_len.symm⟩
      isplitr; · iexact Hi_in
      isplitl [Hsl_in]; · iexact Hsl_in
      iintro Hsl_out
      isplitr; · iexact Hi_in
      iexact Hsl_out
    iapply (iwp_itree_noErr_bind (lang_iHandler T H_conc LeakPost) TermPost
      (triggerMem (.store ptr' tb Align.ONE .None)))
    ihave Hst := hst_wp $$ [Hinfo Hsl0]
    · isplitl [Hinfo]; · iexact Hinfo
      iexact Hsl0
    ihave Hw_st := iwp_itree_frame_r (lang_iHandler T H_conc LeakPost) NoErrPost _ _
      (iprop(ptr_inbounds_alive T p.ptr.thin_pointer size.bytes dq_alive ∗
        ([∗list] e ∈ rest, iprop(∃ old_tb : List ByteVal, ⌜old_tb.length = e.2.1.size.bytesNat⌝ ∗
          alloc_slice_pts (T := T) id ⟨off.bytesNat + e.1.bytesNat⟩ (.own 1) old_tb)))) $$
      [Hal' Hrest] Hst
    · isplitl [Hal']; · iexact Hal'
      iexact Hrest
    iapply iwp_itree_mono $$ Hw_st
    intro (); iintro ⟨⟨Hinfo, Hsl0'⟩, Hal'', Hrest⟩
    ihave Hih := iwp_forIn_encodeDiscriminant_raw H_conc TermPost env p id off size dq_alive
      kind base_addr alloc_sz alloc_al hprov hoff hinb_sz hinb_base hinb_end rest hrest_fit $$
      [Hinfo Hal'' Hrest]
    · isplitl [Hinfo]; · iexact Hinfo
      isplitl [Hal'']; · iexact Hal''
      iexact Hrest
    ihave Hw_ih := iwp_itree_frame_l (lang_iHandler T H_conc LeakPost) TermPost _
      (alloc_slice_pts (T := T) id ⟨off.bytesNat + toff.bytesNat⟩ (.own 1) tb) _ $$ Hsl0' Hih
    iapply iwp_itree_mono $$ Hw_ih
    intro (); iintro ⟨Hsl0'', Hrest', Hal_end⟩
    isplitr [Hal_end]
    · iapply (BigSepL.bigSepL_cons (PROP := IProp GF)).mpr
      isplitl [Hsl0'']
      · iexists tb
        isplitr; · ipureintro; exact henc
        iexact Hsl0''
      · iexact Hrest'
    · iexact Hal_end

/-- Raw tagger WP rule for `Statement.SetDiscriminant`: overwrites every `(toff, (tity, tval)) ∈
var.tagger.entries` byte slice via `encodeDiscriminant`, producing `tagger_slices T id off (.own 1) var.tagger`. -/
theorem iwp_evalStatement_setDiscriminant_raw {T : Type} [Target T]
    {hlc : HasLC} {GF : BundledGFunctors} [InvGS_gen hlc GF] [BasicMemGS T GF] [OutputGS GF]
    (H_conc : iHandler (ConcSig (BasicMem T)) GF)
    (TermPost : TerminationInfo → IProp GF)
    {LeakPost : IProp GF}
    (self : Thread (BasicMem T)) (env : GlobalEnv (BasicMem T))
    (dst : PlaceExpr) (value : Int)
    (Φ : Thread (BasicMem T) → IProp GF)
    (P : IProp GF)
    (hdst : P ⊢ iwp_itree (lang_iHandler T H_conc LeakPost) NoErrPost (self.evalPlaceLang env dst).run
      (fun ((p, ty), th1) => iprop(∃ variants discr_ty disc size align var id off dq_alive,
        ⌜ty = .Enum variants discr_ty disc size align ∧
          ty.Wf T env.prog ∧
          variants.get value = some var ∧
          SpecInt.inBounds size.bytes .Signed (Target.ptrSize T) = true ∧
          SpecInt.inBounds p.ptr.thin_pointer.addr .Unsigned (Target.ptrSize T) = true ∧
          SpecInt.inBounds (p.ptr.thin_pointer.addr + size.bytes) .Unsigned (Target.ptrSize T) = true⌝ ∗
        place_meta T p ty id off ∗
        ([∗list] e ∈ var.tagger.entries, iprop(∃ old_tb : List ByteVal,
          ⌜old_tb.length = e.2.1.size.bytesNat⌝ ∗
          alloc_slice_pts (T := T) id ⟨off.bytesNat + e.1.bytesNat⟩ (.own 1) old_tb)) ∗
        ptr_inbounds_alive T p.ptr.thin_pointer size.bytes dq_alive ∗
        (tagger_slices T id off (.own 1) var.tagger -∗
          ptr_inbounds_alive T p.ptr.thin_pointer size.bytes dq_alive -∗
          Φ th1)))) :
    P ⊢ iwp_itree (lang_iHandler T H_conc LeakPost) TermPost
      (self.evalStatementLang env (.SetDiscriminant dst value)).run Φ := by
  iintro HP
  unfold Thread.evalStatementLang; dsimp only
  iapply (iwp_itree_noErr_bind (lang_iHandler T H_conc LeakPost) TermPost)
  ihave H1 := hdst $$ HP
  iapply iwp_itree_mono $$ H1
  intro ((p, ty), th1)
  iintro ⟨%variants, %discr_ty, %disc, %size, %align, %var, %id, %off, %dq_alive,
    ⟨%hty, %hwf, %hget, %hinb_sz, %hinb_base, %hinb_end⟩, #Hm, Hslices, Hal, Hwand⟩
  subst hty
  let enumTy := Ty.Enum variants discr_ty disc size align
  obtain ⟨_, _, _, _, htag, _, _⟩ :=
    enum_variant_wf_props T env.prog variants discr_ty disc size align hwf value var hget
  icases (show place_meta T p enumTy id off ⊢@{IProp GF}
      iprop(∃ kind base_addr alloc_sz alloc_al,
        ⌜p.aligned = true ∧ p.ptr.thin_pointer.provenance = some (id, ()) ∧
          off.bytes = p.ptr.thin_pointer.addr - base_addr⌝ ∗
        alloc_info (T := T) id kind base_addr alloc_sz alloc_al) from by
      unfold place_meta
      iintro ⟨%k, %ba, %asz, %aal, %s, %a, %hp, #Hi⟩
      iexists k, ba, asz, aal
      isplitr; · ipureintro; exact ⟨hp.1, hp.2.1, hp.2.2.1⟩
      iexact Hi) $$ Hm with ⟨%kind, %base_addr, %alloc_sz, %alloc_al, ⟨%hpa, %hprov, %hoff⟩, #Hinfo⟩
  dsimp only
  simp only [hpa, Bool.not_true, Bool.false_eq_true, ↓reduceIte, hget]
  iapply (iwp_itree_noErr_bind (lang_iHandler T H_conc LeakPost) TermPost)
  have henc_wp : alloc_info (T := T) id kind base_addr alloc_sz alloc_al ∗
      ptr_inbounds_alive T p.ptr.thin_pointer size.bytes dq_alive ∗
      ([∗list] e ∈ var.tagger.entries, iprop(∃ old_tb : List ByteVal,
        ⌜old_tb.length = e.2.1.size.bytesNat⌝ ∗
        alloc_slice_pts (T := T) id ⟨off.bytesNat + e.1.bytesNat⟩ (.own 1) old_tb)) ⊢
      iwp_itree (lang_iHandler T H_conc LeakPost) NoErrPost
        (encodeDiscriminant T (fun offset bytes => do
          let ptr ← env.ptrOffsetInboundsLang p.ptr.thin_pointer offset.bytes
          triggerMem (.store ptr bytes Align.ONE .None)) var.tagger).run
        (fun () => iprop(tagger_slices T id off (.own 1) var.tagger ∗
          ptr_inbounds_alive T p.ptr.thin_pointer size.bytes dq_alive)) := by
    iintro ⟨Hi_in, Hal_in, Hsl_in⟩
    have hrun_eq : (encodeDiscriminant T (fun offset bytes => do
          let ptr ← env.ptrOffsetInboundsLang p.ptr.thin_pointer offset.bytes
          triggerMem (.store ptr bytes Align.ONE .None)) var.tagger).run =
        ((do
          forIn var.tagger.entries PUnit.unit (fun (x : Offset × (IntType × Int)) _ => do
            let bytes ← liftM (encodeIntBytes T x.2.1 (Prov := BasicProvenance Unit) x.2.2)
            let ptr ← env.ptrOffsetInboundsLang p.ptr.thin_pointer x.1.bytes
            triggerMem (.store ptr bytes Align.ONE .None)
            pure (ForInStep.yield PUnit.unit))
          pure ()) : LangStepM (BasicMem T) Unit).run := by
      unfold encodeDiscriminant
      dsimp only
      congr 3
      funext ⟨xo, ⟨xt, xv⟩⟩ _
      simp only [bind_assoc]; rfl
    rw [hrun_eq]
    iapply (iwp_itree_noErr_bind (lang_iHandler T H_conc LeakPost) NoErrPost)
    ihave Hfor := iwp_forIn_encodeDiscriminant_raw H_conc NoErrPost (LeakPost := LeakPost) env p id off size dq_alive
      kind base_addr alloc_sz alloc_al hprov hoff hinb_sz hinb_base hinb_end var.tagger.entries htag $$
      [Hi_in Hal_in Hsl_in]
    · isplitl [Hi_in]; · iexact Hi_in
      isplitl [Hal_in]; · iexact Hal_in
      iexact Hsl_in
    iapply iwp_itree_mono $$ Hfor
    intro (); iintro ⟨Htags_out, Hal_out⟩
    dsimp only [ExceptT.run, ExceptT.mk, ITree.pure, Pure.pure, ExceptT.pure, iwp_itree]
    imodintro
    isplitl [Htags_out]
    · unfold tagger_slices; iexact Htags_out
    · iexact Hal_out
  ihave Henc := henc_wp $$ [Hinfo Hslices Hal]
  · isplitl [Hinfo]; · iexact Hinfo
    isplitl [Hal]; · iexact Hal
    iexact Hslices
  ihave Hw := iwp_itree_frame_r (lang_iHandler T H_conc LeakPost) NoErrPost _ _ _ $$ Hwand Henc
  iapply iwp_itree_mono $$ Hw
  intro (); iintro ⟨⟨Htags, Hal'⟩, Hwand⟩
  dsimp only [ExceptT.run, ExceptT.mk, ITree.pure, Pure.pure, ExceptT.pure, iwp_itree]
  imodintro
  iapply Hwand $$ Htags Hal'

/-- Typed `Statement.SetDiscriminant` WP rule from an initialized variant payload:
consumes `place_pts T env p (.own 1) data var.ty` via `PlaceAlgebraSum.place_pts_enum_setDiscriminant_acc`,
writes the variant's tagger bytes via `encodeDiscriminant`, and yields
`place_pts T env p (.own 1) (.Variant value data) (.Enum variants discr_ty disc size align)`. -/
theorem iwp_evalStatement_setDiscriminant_place {T : Type} [Target T]
    {hlc : HasLC} {GF : BundledGFunctors} [InvGS_gen hlc GF] [BasicMemGS T GF] [OutputGS GF]
    (H_conc : iHandler (ConcSig (BasicMem T)) GF)
    (TermPost : TerminationInfo → IProp GF)
    {LeakPost : IProp GF}
    (self : Thread (BasicMem T)) (env : GlobalEnv (BasicMem T))
    (dst : PlaceExpr) (value : Int)
    (Φ : Thread (BasicMem T) → IProp GF)
    (P : IProp GF)
    (hdst : P ⊢ iwp_itree (lang_iHandler T H_conc LeakPost) NoErrPost (self.evalPlaceLang env dst).run
      (fun ((p, ty), th1) => iprop(∃ variants discr_ty disc size align var data dq_alive,
        ⌜ty = .Enum variants discr_ty disc size align ∧
          ty.Wf T env.prog ∧
          variants.get value = some var ∧
          align.isAligned p.ptr.thin_pointer.addr = true ∧
          SpecInt.inBounds size.bytes .Signed (Target.ptrSize T) = true ∧
          SpecInt.inBounds p.ptr.thin_pointer.addr .Unsigned (Target.ptrSize T) = true ∧
          SpecInt.inBounds (p.ptr.thin_pointer.addr + size.bytes) .Unsigned (Target.ptrSize T) = true⌝ ∗
        place_pts T env p (.own 1) data var.ty ∗
        ptr_inbounds_alive T p.ptr.thin_pointer size.bytes dq_alive ∗
        (place_pts T env p (.own 1) (.Variant value data) ty -∗
          ptr_inbounds_alive T p.ptr.thin_pointer size.bytes dq_alive -∗
          Φ th1)))) :
    P ⊢ iwp_itree (lang_iHandler T H_conc LeakPost) TermPost
      (self.evalStatementLang env (.SetDiscriminant dst value)).run Φ := by
  iapply (iwp_evalStatement_setDiscriminant_raw H_conc TermPost self env dst value Φ P)
  iintro HP
  ihave H1 := hdst $$ HP
  iapply iwp_itree_mono $$ H1
  intro ((p, ty), th1)
  iintro ⟨%variants, %discr_ty, %disc, %size, %align, %var, %data, %dq_alive,
    ⟨%hty, %hwf, %hget, %hal, %hinb_sz, %hinb_base, %hinb_end⟩, Hdata, Hal, Hwand⟩
  subst hty
  icases (place_pts_enum_setDiscriminant_acc T env p value data variants discr_ty disc size align var hwf hget hal) $$ Hdata with
    ⟨%id, %off, #Hm, Hslices, Hrecomb⟩
  iexists variants, discr_ty, disc, size, align, var, id, off, dq_alive
  isplitr
  · ipureintro; exact ⟨rfl, hwf, hget, hinb_sz, hinb_base, hinb_end⟩
  isplitr; · iexact Hm
  isplitl [Hslices]; · iexact Hslices
  isplitl [Hal]; · iexact Hal
  iintro Htags Hal'
  ihave Hpts := Hrecomb $$ Htags
  iapply Hwand $$ Hpts Hal'

/-- Raw-payload recombination `Statement.SetDiscriminant` WP rule:
starting from `place_meta`, `val_valid`, non-tagger `complementGaps` slices encoded from `data`,
and old tagger slices, executes `SetDiscriminant dst value` and recombines via
`PlaceAlgebraSum.place_pts_enum_setDiscriminant_recombine` into full `place_pts` of `.Variant value data`. -/
theorem iwp_evalStatement_setDiscriminant_recombine {T : Type} [Target T]
    {hlc : HasLC} {GF : BundledGFunctors} [InvGS_gen hlc GF] [BasicMemGS T GF] [OutputGS GF]
    (H_conc : iHandler (ConcSig (BasicMem T)) GF)
    (TermPost : TerminationInfo → IProp GF)
    {LeakPost : IProp GF}
    (self : Thread (BasicMem T)) (env : GlobalEnv (BasicMem T))
    (dst : PlaceExpr) (value : Int)
    (Φ : Thread (BasicMem T) → IProp GF)
    (P : IProp GF)
    (hdst : P ⊢ iwp_itree (lang_iHandler T H_conc LeakPost) NoErrPost (self.evalPlaceLang env dst).run
      (fun ((p, ty), th1) => iprop(∃ variants discr_ty disc size align var id off data bytes0 dq_alive,
        ⌜ty = .Enum variants discr_ty disc size align ∧
          ty.Wf T env.prog ∧
          variants.get value = some var ∧
          var.ty.encode T data = ITree.ret bytes0 ∧
          SpecInt.inBounds size.bytes .Signed (Target.ptrSize T) = true ∧
          SpecInt.inBounds p.ptr.thin_pointer.addr .Unsigned (Target.ptrSize T) = true ∧
          SpecInt.inBounds (p.ptr.thin_pointer.addr + size.bytes) .Unsigned (Target.ptrSize T) = true⌝ ∗
        place_meta T p ty id off ∗
        val_valid T env data var.ty ∗
        ([∗list] g ∈ complementGaps size (taggerIntervals var.tagger),
          alloc_slice_pts (T := T) id ⟨off.bytesNat + g.1.bytesNat⟩ (.own 1)
            (subsliceBytes bytes0 g.1.bytesNat g.2.bytesNat)) ∗
        ([∗list] e ∈ var.tagger.entries, iprop(∃ old_tb : List ByteVal,
          ⌜old_tb.length = e.2.1.size.bytesNat⌝ ∗
          alloc_slice_pts (T := T) id ⟨off.bytesNat + e.1.bytesNat⟩ (.own 1) old_tb)) ∗
        ptr_inbounds_alive T p.ptr.thin_pointer size.bytes dq_alive ∗
        (place_pts T env p (.own 1) (.Variant value data) ty -∗
          ptr_inbounds_alive T p.ptr.thin_pointer size.bytes dq_alive -∗
          Φ th1)))) :
    P ⊢ iwp_itree (lang_iHandler T H_conc LeakPost) TermPost
      (self.evalStatementLang env (.SetDiscriminant dst value)).run Φ := by
  iapply (iwp_evalStatement_setDiscriminant_raw H_conc TermPost self env dst value Φ P)
  iintro HP
  ihave H1 := hdst $$ HP
  iapply iwp_itree_mono $$ H1
  intro ((p, ty), th1)
  iintro ⟨%variants, %discr_ty, %disc, %size, %align, %var, %id, %off, %data, %bytes0, %dq_alive,
    ⟨%hty, %hwf, %hget, %henc0, %hinb_sz, %hinb_base, %hinb_end⟩, #Hm, Hval, Hgaps, Hslices, Hal, Hwand⟩
  subst hty
  iexists variants, discr_ty, disc, size, align, var, id, off, dq_alive
  isplitr
  · ipureintro; exact ⟨rfl, hwf, hget, hinb_sz, hinb_base, hinb_end⟩
  isplitr; · iexact Hm
  isplitl [Hslices]; · iexact Hslices
  isplitl [Hal]; · iexact Hal
  iintro Htags Hal'
  ihave Hpts := (place_pts_enum_setDiscriminant_recombine T env p (.own 1) id off value data
    variants discr_ty disc size align var bytes0 hwf hget henc0) $$ Hm Hval Hgaps Htags
  iapply Hwand $$ Hpts Hal'

end SetDiscriminantWP

end MiniRust.Iris
