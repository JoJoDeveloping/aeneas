import Proofs.LLBC.ValShare

/-!
# Non-Packed Bridging Lemmas for Enums (`LLBC/ValShareNonPacked.lean`)

Resolves `ValShare` Pass 1 review finding **P2-1** by bridging MiniRust's syntactic enum
well-formedness (`Ty.Wf`, specifically `checkTaggerDisjointAux` over `Ty.usedBytes`) and
`resolvePoly?_enum_inv` alignment invariants to `NonPackedTy T (.Enum ...) = true` for
enums whose variant payloads are **dense and non-ZST** (scalars, thin/wide pointers,
patterned primitives, non-ZST arrays of dense elements, and non-padded structs with dense fields).

- **Section 1**: `DenseNonZstTy` predicate and concrete discharge lemmas (`denseNonZstTy_bool`,
  `denseNonZstTy_int`, `denseNonZstTy_ptr`, `denseNonZstTy_patternedPrim`,
  `denseNonZstTy_array`, `denseNonZstTy_tuple`).
- **Section 2**: Core tagger-vs-field disjointness bridge
  (`intervalsDisjoint_of_checkTaggerDisjoint_dense`, `intervalsDisjoint_of_enum_wf_dense`).
- **Section 3**: Main enum bridging theorems (`nonPackedTy_enum_of_wf_dense`,
  `nonPackedTy_of_resolvePoly?_enum_dense`, `nonPackedTy_of_tyApp_resolve?_enum_dense`).
- **Section 4**: Abstract-oracle non-vacuity witnesses (`nonPackedTy_option_scalar_of_wf`,
  `nonPackedTy_option_box_of_wf`, `shareablePoly_option_scalar_of_wf`).
-/

namespace LLBC

open Iris Iris.Std Iris.BI Iris.ProofMode Specr MiniRust MiniRust.Poly MiniRust.Iris LLBC.Poly

private theorem except_bind_ok_np {ε α β : Type _} {x : Except ε α} {f : α → Except ε β} {b : β}
    (h : (x >>= f) = .ok b) : ∃ a, x = .ok a ∧ f a = .ok b := by
  cases hx : x with
  | error _ => simp [hx, bind, Except.bind] at h
  | ok a => simp [hx, bind, Except.bind] at h; exact ⟨a, rfl, h⟩

/-! ## Section 1: `DenseNonZstTy` & Concrete Discharge Lemmas -/

section DenseNonZst

/-- A MiniRust type `ty` is dense and non-ZST under target `T` if it has a sized layout
    with strictly positive byte size `sz` and every byte index `k < sz.raw` belongs to at least
    one `(uoff, usz)` interval in `ty.usedBytes T`.
    Note: `Ty.usedBytes T ty` returns `List (Offset × Size)` (for example, wide pointers
    produce two intervals `[(Size.ZERO, psz), (psz, psz)]`), so interval coverage captures
    every non-ZST type without internal padding. -/
def DenseNonZstTy (T : Type) [Target T] (ty : Ty) : Prop :=
  ∃ sz al, ty.layout? T = some (.Sized sz al) ∧ 0 < sz.raw ∧
    ∀ k : Nat, k < sz.raw →
      ∃ uoff usz, (uoff, usz) ∈ ty.usedBytes T ∧ uoff.raw ≤ k ∧ k < uoff.raw + usz.raw

theorem denseNonZstTy_bool (T : Type) [Target T] : DenseNonZstTy T .Bool := by
  refine ⟨Size.fromBytesConst 1, Align.ONE, rfl, by decide, fun k hk => ?_⟩
  refine ⟨Size.ZERO, Size.fromBytesConst 1, ?_, ?_, ?_⟩
  · simp [Ty.usedBytes]
  · change 0 ≤ k; omega
  · change k < 0 + 1; change k < 1 at hk; omega

private theorem isPowerOfTwo_pos {a : Int} (h : SpecInt.isPowerOfTwo a = true) : 0 < a := by
  unfold SpecInt.isPowerOfTwo at h
  split at h
  · cases h
  · omega

theorem denseNonZstTy_int (T : Type) [Target T] {it : IntType}
    (hwf : it.checkWf = .ok ()) :
    DenseNonZstTy T (.Int it) := by
  have hpow : SpecInt.isPowerOfTwo it.size.bytes = true :=
    ensureWfPure_ok _ _ hwf
  have hpos_bytes : 0 < it.size.bytes := isPowerOfTwo_pos hpow
  have hpos_raw : 0 < it.size.raw := by
    cases hsz : it.size.raw with
    | zero => simp [Size.bytes, hsz] at hpos_bytes
    | succ n => exact Nat.zero_lt_succ n
  obtain ⟨nat_al, hfb⟩ : ∃ nat_al, Align.fromBytes it.size.bytes = some nat_al := by
    refine ⟨⟨it.size.bytes.toNat.log2⟩, ?_⟩
    simp [Align.fromBytes, hpow]
  have hal : it.align? T = some (min nat_al (Target.intMaxAlign T)) := by
    simp [IntType.align?, hfb]
  refine ⟨it.size, min nat_al (Target.intMaxAlign T), ?_, hpos_raw, fun k hk => ?_⟩
  · simp [Ty.layout?, hal]
  · refine ⟨Size.ZERO, it.size, ?_, ?_, ?_⟩
    · simp [Ty.usedBytes, hpos_raw]
    · change 0 ≤ k; omega
    · change k < 0 + it.size.raw; omega

theorem denseNonZstTy_int_of_wf (T : Type) [Target T] {prog : Program} {it : IntType}
    (hwf : (Ty.Int it).Wf T prog) :
    DenseNonZstTy T (.Int it) := by
  have hwf' : Ty.checkWf T prog (.Int it) = .ok () := by
    unfold Ty.Wf at hwf
    cases hc : Ty.checkWf T prog (.Int it) with
    | error _ => rw [hc] at hwf; simp [Except.isOk, Except.toBool] at hwf
    | ok _ => rfl
  unfold Ty.checkWf at hwf'
  obtain ⟨_, hit, _⟩ := wf_bind_ok _ _ _ hwf'
  exact denseNonZstTy_int T hit

theorem denseNonZstTy_int_of_layout (T : Type) [Target T] {it : IntType} {sz : Size} {al : Align}
    (hlay : (Ty.Int it).layout? T = some (.Sized sz al)) :
    DenseNonZstTy T (.Int it) := by
  unfold Ty.layout? at hlay
  cases hal : it.align? T with
  | none => rw [hal] at hlay; cases hlay
  | some al' =>
    unfold IntType.align? at hal
    cases hfb : Align.fromBytes it.size.bytes with
    | none => rw [hfb] at hal; cases hal
    | some nat_al =>
      unfold Align.fromBytes at hfb
      split at hfb
      · rename_i hpow
        exact denseNonZstTy_int T (by simp [IntType.checkWf, ensureWfPure, hpow])
      · cases hfb

theorem denseNonZstTy_ptr (T : Type) [Target T] (pt : PtrType)
    (hpsz : 0 < (Target.ptrSize T).raw) :
    DenseNonZstTy T (.Ptr pt) := by
  by_cases hmk : pt.metaKind == .None
  · refine ⟨Target.ptrSize T, Target.ptrAlign T, ?_, hpsz, fun k hk => ?_⟩
    · simp [Ty.layout?, hmk]
    · refine ⟨Size.ZERO, Target.ptrSize T, ?_, ?_, ?_⟩
      · simp [Ty.usedBytes, hpsz, hmk]
      · change 0 ≤ k; omega
      · change k < 0 + (Target.ptrSize T).raw; omega
  · refine ⟨(Target.ptrSize T).mulNat 2, Target.ptrAlign T, ?_, ?_, fun k hk => ?_⟩
    · simp [Ty.layout?, hmk]
    · simp [Size.mulNat]; omega
    · simp only [Size.mulNat] at hk
      by_cases hk1 : k < (Target.ptrSize T).raw
      · refine ⟨Size.ZERO, Target.ptrSize T, ?_, ?_, ?_⟩
        · simp [Ty.usedBytes, hpsz, hmk]
        · change 0 ≤ k; omega
        · change k < 0 + (Target.ptrSize T).raw; omega
      · refine ⟨Target.ptrSize T, Target.ptrSize T, ?_, by omega, by omega⟩
        simp [Ty.usedBytes, hpsz, hmk]

theorem denseNonZstTy_patternedPrim (T : Type) [Target T] (inner : Ty) (pat : PrimPattern)
    (h : DenseNonZstTy T inner) :
    DenseNonZstTy T (.PatternedPrim inner pat) := by
  rcases h with ⟨sz, al, hlay, hpos, hcov⟩
  refine ⟨sz, al, by simpa [Ty.layout?] using hlay, hpos, fun k hk => ?_⟩
  obtain ⟨uoff, usz, humem, hlo, hhi⟩ := hcov k hk
  exact ⟨uoff, usz, by simpa [Ty.usedBytes] using humem, hlo, hhi⟩

theorem denseNonZstTy_array (T : Type) [Target T] {elem : Ty} {count : Int}
    {totalSz : Size} {al : Align}
    (helem : DenseNonZstTy T elem) (hcnt : 0 < count)
    (hlay : (Ty.Array elem count).layout? T = some (.Sized totalSz al)) :
    DenseNonZstTy T (.Array elem count) := by
  rcases helem with ⟨esz, eal, helay, hepos, hecov⟩
  have hnc : ¬ (count < 0) := by omega
  have hlay' := hlay
  unfold Ty.layout? at hlay'
  simp only [hnc, ↓reduceIte, helay] at hlay'
  cases hfb : Size.fromBytes (esz.bytes * count) with
  | none => rw [hfb] at hlay'; cases hlay'
  | some tsz =>
    rw [hfb] at hlay'
    injection hlay' with hs_eq
    cases hs_eq
    unfold Size.fromBytes at hfb
    have hnn : ¬ (esz.bytes * count < 0) :=
      Int.not_lt.mpr (Int.mul_nonneg (Int.natCast_nonneg _) (by omega))
    simp only [hnn, ↓reduceIte, Option.some.injEq] at hfb
    have htsz_raw : totalSz.raw = esz.raw * count.toNat := by
      rw [← hfb]
      have hc_eq : count = Int.ofNat count.toNat := (Int.toNat_of_nonneg (by omega)).symm
      change (Int.ofNat esz.raw * count).toNat = _
      rw [hc_eq]
      simp only [Int.ofNat_eq_natCast, ← Int.natCast_mul, Int.toNat_natCast]
    have hpos_total : 0 < totalSz.raw := by
      rw [htsz_raw]
      have hcpos : 0 < count.toNat := by omega
      exact Nat.mul_pos hepos hcpos
    have hne_eb : (elem.usedBytes T).isEmpty = false := by
      obtain ⟨uoff, usz, hmem, _⟩ := hecov 0 hepos
      cases hub : elem.usedBytes T with
      | nil => rw [hub] at hmem; cases hmem
      | cons _ _ => rfl
    refine ⟨totalSz, al, hlay, hpos_total, fun k hk => ?_⟩
    rw [htsz_raw] at hk
    let i := k / esz.raw
    let r := k % esz.raw
    have hr_lt : r < esz.raw := Nat.mod_lt k hepos
    have hi_lt : i < count.toNat := Nat.div_lt_of_lt_mul hk
    have hkr : i * esz.raw + r = k := by
      simpa [Nat.mul_comm] using Nat.div_add_mod k esz.raw
    obtain ⟨uoff, usz, hu_mem, hu_lo, hu_hi⟩ := hecov r hr_lt
    refine ⟨⟨i * esz.raw⟩ + uoff, usz, ?_, ?_, ?_⟩
    · unfold Ty.usedBytes
      have hcnt_le : decide (count ≤ 0) = false := decide_eq_false (by omega)
      simp only [hne_eb, hcnt_le, helay]
      change (⟨i * esz.raw⟩ + uoff, usz) ∈
        (List.range count.toNat).flatMap (fun j => shiftUsedBytes ⟨j * esz.raw⟩ (elem.usedBytes T))
      rw [List.mem_flatMap]
      refine ⟨i, List.mem_range.mpr hi_lt, ?_⟩
      unfold shiftUsedBytes
      exact List.mem_map.mpr ⟨(uoff, usz), hu_mem, rfl⟩
    · change i * esz.raw + uoff.raw ≤ k
      omega
    · change k < (i * esz.raw + uoff.raw) + usz.raw
      omega

private theorem mem_tupleFieldsUsedBytes_of_mem (T : Type) [Target T]
    {off : Offset} {fty : Ty} {uoff : Offset} {usz : Size} :
    ∀ {fields : List (Offset × Ty)},
      (off, fty) ∈ fields →
      (uoff, usz) ∈ fty.usedBytes T →
      (off + uoff, usz) ∈ tupleFieldsUsedBytes T fields
  | [], hmem, _ => by cases hmem
  | (o, t) :: rest, hmem, hu => by
    unfold tupleFieldsUsedBytes
    simp only [List.mem_cons, List.mem_append] at hmem ⊢
    rcases hmem with heq | hrest
    · cases heq
      left
      unfold shiftUsedBytes
      exact List.mem_map.mpr ⟨(uoff, usz), hu, rfl⟩
    · right
      exact mem_tupleFieldsUsedBytes_of_mem T hrest hu

theorem denseNonZstTy_tuple (T : Type) [Target T]
    {fields : List (Offset × Ty)} {head : TupleHeadLayout}
    (hpos : 0 < head.«end».raw)
    (hnotail : head.«end».alignTo head.align = head.«end»)
    (hcov : ∀ k : Nat, k < head.«end».raw →
      ∃ off fty fsz fal, (off, fty) ∈ fields ∧
        fty.layout? T = some (.Sized fsz fal) ∧
        off.raw ≤ k ∧ k < off.raw + fsz.raw)
    (hdense : ∀ p ∈ fields, DenseNonZstTy T p.2) :
    DenseNonZstTy T (.Tuple fields head none) := by
  have hlay : (Ty.Tuple fields head none).layout? T = some (.Sized head.«end» head.align) := by
    simp [Ty.layout?, TupleHeadLayout.headSizeAndAlign, hnotail]
  refine ⟨head.«end», head.align, hlay, hpos, fun k hk => ?_⟩
  obtain ⟨off, fty, fsz, fal, hf_mem, hflay, hlo, hhi⟩ := hcov k hk
  obtain ⟨fsz', fal', hflay', _, hfcov⟩ := hdense (off, fty) hf_mem
  rw [hflay] at hflay'
  injection hflay' with hs_eq
  cases hs_eq
  obtain ⟨uoff, usz, hu_mem, hu_lo, hu_hi⟩ := hfcov (k - off.raw) (by omega)
  refine ⟨off + uoff, usz, ?_, ?_, ?_⟩
  · simp only [Ty.usedBytes, Option.isNone_none, ↓reduceIte]
    exact mem_tupleFieldsUsedBytes_of_mem T hf_mem hu_mem
  · change off.raw + uoff.raw ≤ k
    omega
  · change k < (off.raw + uoff.raw) + usz.raw
    omega

end DenseNonZst

/-! ## Section 2: Tagger Disjointness & Enum `Ty.Wf` Extraction Helpers -/

section TaggerDisjointBridge

theorem checkTaggerDisjointAux_forall_rangeDisjoint :
    ∀ (entries : List (Offset × (IntType × Int))) (used : List (Offset × Size)),
      checkTaggerDisjointAux entries used = .ok () →
      ∀ ot it val ou su,
        (ot, (it, val)) ∈ entries → (ou, su) ∈ used →
        rangeDisjoint ot it.size ou su = true
  | [], _, _, _, _, _, _, _, hmem, _ => by cases hmem
  | (ot0, (it0, v0)) :: rest, used, h, ot, it, val, ou, su, hmem, hused_mem => by
    unfold checkTaggerDisjointAux at h
    obtain ⟨_, _, h1⟩ := wf_bind_ok _ _ _ h
    obtain ⟨_, hused, hrest⟩ := wf_bind_ok _ _ _ h1
    simp only [List.mem_cons] at hmem
    rcases hmem with heq | hmem_rest
    · cases heq
      have hall := ensureWfPure_ok _ _ hused
      rw [List.all_eq_true] at hall
      exact hall (ou, su) hused_mem
    · exact checkTaggerDisjointAux_forall_rangeDisjoint rest used hrest ot it val ou su hmem_rest hused_mem

/-- Core disjointness bridge: if every field of a sized tuple variant `var.ty = .Tuple vSized vHead none`
    is `DenseNonZstTy T`, and `var.tagger` passes `checkTaggerDisjointAux` against `var.ty.usedBytes T`
    with positive tagger integer widths, then `tupleFieldIntervals T vSized` and `taggerIntervals var.tagger`
    are interval-disjoint. -/
theorem intervalsDisjoint_of_checkTaggerDisjoint_dense (T : Type) [Target T]
    (vSized : List (Offset × Ty)) (vHead : TupleHeadLayout)
    (vtagger : SpecMap Offset (IntType × Int))
    (hdisj : checkTaggerDisjointAux vtagger.entries ((Ty.Tuple vSized vHead none).usedBytes T) = .ok ())
    (htag_pos : ∀ ot it val, (ot, (it, val)) ∈ vtagger.entries → 0 < it.size.raw)
    (hdense : ∀ p ∈ vSized, DenseNonZstTy T p.2) :
    intervalsDisjoint (tupleFieldIntervals T vSized) (taggerIntervals vtagger) = true := by
  unfold intervalsDisjoint
  rw [List.all_eq_true]
  intro a ha
  rw [List.all_eq_true]
  intro b hb
  simp only [tupleFieldIntervals, List.mem_map] at ha
  rcases ha with ⟨⟨off, fty⟩, hf_mem, rfl⟩
  simp only [taggerIntervals, List.mem_map] at hb
  rcases hb with ⟨⟨ot, ⟨it, val⟩⟩, htag_mem, rfl⟩
  obtain ⟨fsz, fal, hflay, hfpos, hfcov⟩ := hdense (off, fty) hf_mem
  dsimp only at hflay hfpos hfcov
  rw [hflay]
  dsimp only
  simp only [decide_eq_true_eq]
  have hit_pos := htag_pos ot it val htag_mem
  by_cases h1 : off.raw + fsz.raw ≤ ot.raw
  · exact Or.inl h1
  · by_cases h2 : ot.raw + it.size.raw ≤ off.raw
    · exact Or.inr h2
    · exfalso
      have hlt1 : ot.raw < off.raw + fsz.raw := Nat.lt_of_not_le h1
      have hlt2 : off.raw < ot.raw + it.size.raw := Nat.lt_of_not_le h2
      have hk : ot.raw - off.raw < fsz.raw := by omega
      obtain ⟨uoff, usz, hu_mem, hu_lo, hu_hi⟩ := hfcov (ot.raw - off.raw) hk
      have hu_used : (off + uoff, usz) ∈ (Ty.Tuple vSized vHead none).usedBytes T := by
        simp only [Ty.usedBytes, Option.isNone_none, ↓reduceIte]
        exact mem_tupleFieldsUsedBytes_of_mem T hf_mem hu_mem
      have hrd := checkTaggerDisjointAux_forall_rangeDisjoint vtagger.entries
        ((Ty.Tuple vSized vHead none).usedBytes T) hdisj ot it val (off + uoff) usz htag_mem hu_used
      simp only [rangeDisjoint, Bool.or_eq_true, decide_eq_true_eq] at hrd
      change ot.raw + it.size.raw ≤ off.raw + uoff.raw ∨ (off.raw + uoff.raw) + usz.raw ≤ ot.raw at hrd
      omega

private theorem forIn_tagger_intType_wf :
    ∀ (entries : List (Offset × (IntType × Int))) (size : Size),
      (forIn entries PUnit.unit (fun x (_ : PUnit) =>
        match x with
        | (offset, value_type, value) => do
          value_type.checkWf
          ensureWfPure (value_type.canRepresent value) "Type::Enum: invalid tagger value"
          ensureWfPure (offset + value_type.size ≤ size) "Type::Enum tagger type size too big for enum"
          Pure.pure (ForInStep.yield PUnit.unit)) : WfM PUnit) = .ok PUnit.unit →
      ∀ ot it val, (ot, (it, val)) ∈ entries → it.checkWf = .ok ()
  | [], _, _, _, _, _, hmem => by cases hmem
  | (ot0, (it0, val0)) :: rest, size, h, ot, it, val, hmem => by
    simp only [List.forIn_cons, bind, Except.bind] at h
    cases hc : it0.checkWf with
    | error e => simp [hc] at h
    | ok u =>
      cases u
      simp only [hc] at h
      cases hrep : ensureWfPure (it0.canRepresent val0) "Type::Enum: invalid tagger value" with
      | error e => simp [hrep] at h
      | ok u1 =>
        cases u1
        simp only [hrep] at h
        cases hsz : ensureWfPure (ot0 + it0.size ≤ size) "Type::Enum tagger type size too big for enum" with
        | error e => simp [hsz] at h
        | ok u2 =>
          cases u2
          simp only [hsz, Pure.pure] at h
          simp only [List.mem_cons] at hmem
          rcases hmem with heq | hmem_rest
          · cases heq; exact hc
          · exact forIn_tagger_intType_wf rest size h ot it val hmem_rest

private theorem checkEnumVariantsWf_mem_variant (T : Type) [Target T] (prog : Program)
    (dt : IntType) (size : Size) (align : Align) :
    ∀ (entries : List (Int × Variant)),
      Ty.checkEnumVariantsWf T prog entries dt size align = .ok () →
      ∀ d var, (d, var) ∈ entries →
        (∃ vsz val, var.ty.layout? T = some (.Sized vsz val) ∧ vsz = size ∧ val ≤ align) ∧
        (∀ ot it val, (ot, (it, val)) ∈ var.tagger.entries → 0 < it.size.raw)
  | [], _, _, _, hmem => by cases hmem
  | (d0, ⟨vty0, vtag0⟩) :: rest, h, d, var, hmem => by
    unfold Ty.checkEnumVariantsWf at h
    obtain ⟨_, _, h1⟩ := wf_bind_ok _ _ _ h
    obtain ⟨_, hv0, hrest⟩ := wf_bind_ok _ _ _ h1
    simp only [List.mem_cons] at hmem
    rcases hmem with heq | hmem_rest
    · cases heq
      unfold Ty.checkVariantWf at hv0
      obtain ⟨_, _, hv1⟩ := wf_bind_ok _ _ _ hv0
      cases hlay : vty0.layout? T with
      | none => rw [hlay] at hv1; cases hv1
      | some lay =>
        rw [hlay] at hv1
        cases lay with
        | Sized vsz val =>
          dsimp only at hv1
          obtain ⟨_, hsz, hv2⟩ := wf_bind_ok _ _ _ hv1
          obtain ⟨_, hal, hfor⟩ := wf_bind_ok _ _ _ hv2
          have hsz' : vsz = size := by
            have hbeq := ensureWfPure_ok _ _ hsz
            cases vsz; cases size; congr; exact beq_iff_eq.mp hbeq
          have hal' : val ≤ align := of_decide_eq_true (ensureWfPure_ok _ _ hal)
          refine ⟨⟨vsz, val, rfl, hsz', hal'⟩, fun ot it v htag_mem => ?_⟩
          obtain ⟨u_for, hfor_in, _⟩ := wf_bind_ok _ _ _ hfor
          cases u_for
          have hit_wf := forIn_tagger_intType_wf vtag0.entries size hfor_in ot it v htag_mem
          have hp := isPowerOfTwo_pos (ensureWfPure_ok _ _ hit_wf)
          cases hsz_it : it.size.raw with
          | zero => simp [Size.bytes, hsz_it] at hp
          | succ n => exact Nat.zero_lt_succ n
        | _ => dsimp only at hv1; cases hv1
    · exact checkEnumVariantsWf_mem_variant T prog dt size align rest hrest d var hmem_rest

private theorem checkEnumVariantsLocalGaloisWf_mem (T : Type) [Target T] (disc : Discriminator) :
    ∀ (entries : List (Int × Variant)),
      checkEnumVariantsLocalGaloisWf T disc entries = .ok () →
      ∀ d var, (d, var) ∈ entries →
        checkTaggerDisjointAux var.tagger.entries (var.ty.usedBytes T) = .ok ()
  | [], _, _, _, hmem => by cases hmem
  | (d0, ⟨vty0, vtag0⟩) :: rest, h, d, var, hmem => by
    unfold checkEnumVariantsLocalGaloisWf at h
    obtain ⟨_, hdisj, h1⟩ := wf_bind_ok _ _ _ h
    simp only [List.mem_cons] at hmem
    rcases hmem with heq | hmem_rest
    · cases heq; exact hdisj
    · cases hinh : vty0.isInhabited
      · simp only [hinh, Bool.false_eq_true, ↓reduceIte] at h1
        exact checkEnumVariantsLocalGaloisWf_mem T disc rest h1 d var hmem_rest
      · simp only [hinh, ↓reduceIte] at h1
        obtain ⟨_, _, hrest⟩ := wf_bind_ok _ _ _ h1
        exact checkEnumVariantsLocalGaloisWf_mem T disc rest hrest d var hmem_rest

private theorem ty_wf_enum_inv (T : Type) [Target T] (prog : Program)
    (vmap : SpecMap Int Variant) (dt : IntType) (disc : Discriminator)
    (size : Size) (align : Align)
    (hwf : (Ty.Enum vmap dt disc size align).Wf T prog) :
    ∀ d var, (d, var) ∈ vmap.entries →
      (∃ vsz val, var.ty.layout? T = some (.Sized vsz val) ∧ vsz = size ∧ val ≤ align) ∧
      (∀ ot it val, (ot, (it, val)) ∈ var.tagger.entries → 0 < it.size.raw) ∧
      checkTaggerDisjointAux var.tagger.entries (var.ty.usedBytes T) = .ok () := by
  cases vmap with | mk entries =>
  have hwf' : Ty.checkWf T prog (.Enum ⟨entries⟩ dt disc size align) = .ok () := by
    unfold Ty.Wf at hwf
    cases hc : Ty.checkWf T prog (.Enum ⟨entries⟩ dt disc size align) with
    | error _ => rw [hc] at hwf; simp [Except.isOk, Except.toBool] at hwf
    | ok _ => rfl
  unfold Ty.checkWf at hwf'
  obtain ⟨_, _, h1⟩ := wf_bind_ok _ _ _ hwf'
  obtain ⟨_, hen, h2⟩ := wf_bind_ok _ _ _ h1
  obtain ⟨_, _, h3⟩ := wf_bind_ok _ _ _ h2
  obtain ⟨_, hloc, _⟩ := wf_bind_ok _ _ _ h3
  intro d var hmem
  have hmem_var := checkEnumVariantsWf_mem_variant T prog dt size align entries hen d var hmem
  have hmem_disj := checkEnumVariantsLocalGaloisWf_mem T disc entries hloc d var hmem
  exact ⟨hmem_var.1, hmem_var.2, hmem_disj⟩

theorem intervalsDisjoint_of_enum_wf_dense (T : Type) [Target T] (prog : Program)
    (vmap : SpecMap Int Variant) (dt : IntType) (disc : Discriminator)
    (size : Size) (align : Align)
    (hwf : (Ty.Enum vmap dt disc size align).Wf T prog)
    (d : Int) (var : Variant) (hmem : (d, var) ∈ vmap.entries)
    (vSized : List (Offset × Ty)) (vHead : TupleHeadLayout)
    (hvty : var.ty = .Tuple vSized vHead none)
    (hdense : ∀ p ∈ vSized, DenseNonZstTy T p.2) :
    intervalsDisjoint (tupleFieldIntervals T vSized) (taggerIntervals var.tagger) = true := by
  obtain ⟨_, htag_pos, hdisj⟩ := ty_wf_enum_inv T prog vmap dt disc size align hwf d var hmem
  rw [hvty] at hdisj
  exact intervalsDisjoint_of_checkTaggerDisjoint_dense T vSized vHead var.tagger hdisj htag_pos hdense

end TaggerDisjointBridge

/-! ## Section 3: Main Enum `NonPackedTy` Bridging Theorems -/

section EnumNonPackedBridge

/-- Any well-formed enum whose variants have aligned fields (as guaranteed by
    `resolvePoly?_enum_inv`) and dense non-ZST payload fields satisfies `NonPackedTy = true`. -/
theorem nonPackedTy_enum_of_wf_dense (T : Type) [Target T] (prog : Program)
    (vmap : SpecMap Int Variant) (discTy : IntType) (disc : Discriminator)
    (size : Size) (align : Align)
    (hwf : (Ty.Enum vmap discTy disc size align).Wf T prog)
    (hvar_align : ∀ d var vSized vHead, (d, var) ∈ vmap.entries →
      var.ty = .Tuple vSized vHead none →
      ∀ off fty fsz fal, (off, fty) ∈ vSized →
        fty.layout? T = some (.Sized fsz fal) →
        fal ≤ vHead.align ∧ fal.bytes ∣ off.bytes)
    (hdense : ∀ d var, (d, var) ∈ vmap.entries →
      match var.ty with
      | .Tuple vSized _ none => ∀ p ∈ vSized, DenseNonZstTy T p.2
      | _ => True) :
    NonPackedTy T (.Enum vmap discTy disc size align) = true := by
  unfold NonPackedTy
  rw [List.all_eq_true]
  intro ⟨d, var⟩ hmem
  dsimp only
  cases hvty : var.ty with
  | Tuple vSized vHead unsized =>
    cases unsized with
    | some _ => trivial
    | none =>
      dsimp only
      obtain ⟨⟨vsz, val, hvlay, _, hval_le⟩, htag_pos, hdisj⟩ :=
        ty_wf_enum_inv T prog vmap discTy disc size align hwf d var hmem
      have hvhead_le : vHead.align ≤ align := by
        rw [hvty] at hvlay
        simp only [Ty.layout?, Option.some.injEq, LayoutStrategy.Sized.injEq] at hvlay
        have hal_eq : vHead.align = val := hvlay.2
        rw [hal_eq]; exact hval_le
      have hdense_v : ∀ p ∈ vSized, DenseNonZstTy T p.2 := by
        have hd := hdense d var hmem
        rw [hvty] at hd
        exact hd
      have hdisj_true :
          intervalsDisjoint (tupleFieldIntervals T vSized) (taggerIntervals var.tagger) = true := by
        rw [hvty] at hdisj
        exact intervalsDisjoint_of_checkTaggerDisjoint_dense T vSized vHead var.tagger
          hdisj htag_pos hdense_v
      simp only [Bool.and_eq_true, decide_eq_true_eq]
      refine ⟨⟨hdisj_true, hvhead_le⟩, ?_⟩
      rw [List.all_eq_true]
      intro ⟨off, fty⟩ hf_mem
      obtain ⟨fsz, fal, hflay, _⟩ := hdense_v (off, fty) hf_mem
      obtain ⟨hle, hdvd⟩ := hvar_align d var vSized vHead hmem hvty off fty fsz fal hf_mem hflay
      rw [hflay]
      simp only [Bool.and_eq_true, decide_eq_true_eq, Align.isAligned, beq_iff_eq]
      exact ⟨hle, Int.emod_eq_zero_of_dvd hdvd⟩
  | Bool | Int _ | Ptr _ | PatternedPrim _ _ | Array _ _ | Slice _
  | Union _ _ _ _ | Enum _ _ _ _ _ | TraitObject _ => trivial

private theorem int_compare_eq_iff (a b : Int) : (compare a b == .eq) = true ↔ a = b := by
  simp only [beq_iff_eq, compare, compareOfLessAndEq]
  split
  · constructor <;> intro h <;> simp_all
  · split
    · constructor <;> intro <;> simp_all
    · constructor <;> intro h <;> simp_all

private theorem nodup_map_fst_unique_np {α β : Type} {xs : List (α × β)}
    (hnd : (xs.map Prod.fst).Nodup) {p1 p2 : α × β}
    (h1 : p1 ∈ xs) (h2 : p2 ∈ xs) (heq : p1.1 = p2.1) : p1 = p2 := by
  induction xs with
  | nil => cases h1
  | cons hd tl ih =>
    have hndc := List.nodup_cons.mp hnd
    cases h1 with
    | head =>
      cases h2 with
      | head => rfl
      | tail _ h2' =>
        exfalso; apply hndc.1
        rw [heq]; exact List.mem_map.mpr ⟨p2, h2', rfl⟩
    | tail _ h1' =>
      cases h2 with
      | head =>
        exfalso; apply hndc.1
        rw [← heq]; exact List.mem_map.mpr ⟨p1, h1', rfl⟩
      | tail _ h2' => exact ih hndc.2 h1' h2'

private theorem list_nodup_subset_eq_length_np {α : Type} {l1 l2 : List α}
    (hnd : l1.Nodup) (hlen : l2.length = l1.length) (hsub : ∀ x ∈ l1, x ∈ l2) :
    (∀ y ∈ l2, y ∈ l1) ∧ l2.Nodup := by
  induction l1 generalizing l2 with
  | nil =>
    simp only [List.length_nil] at hlen
    have hl2 : l2 = [] := List.length_eq_zero_iff.mp hlen
    subst hl2
    exact ⟨fun _ hy => (by cases hy), List.nodup_nil⟩
  | cons a t1 ih =>
    have hnd_cons := List.nodup_cons.mp hnd
    have ha_mem : a ∈ l2 := hsub a (List.Mem.head _)
    obtain ⟨pre, suf, rfl⟩ := List.mem_iff_append.mp ha_mem
    have hlen' : (pre ++ suf).length = t1.length := by simp at hlen ⊢; omega
    have hsub' : ∀ x ∈ t1, x ∈ pre ++ suf := by
      intro x hx
      have hne : x ≠ a := fun heq => hnd_cons.1 (heq ▸ hx)
      have hmem := hsub x (List.Mem.tail _ hx)
      simp only [List.mem_append, List.mem_cons] at hmem ⊢
      rcases hmem with h1 | rfl | h3
      · exact Or.inl h1
      · exact absurd rfl hne
      · exact Or.inr h3
    obtain ⟨hy_sub, hnd'⟩ := ih hnd_cons.2 hlen' hsub'
    have ha_not : a ∉ pre ++ suf := fun hmem => hnd_cons.1 (hy_sub a hmem)
    refine ⟨fun y hy => ?_, ?_⟩
    · simp only [List.mem_append, List.mem_cons] at hy
      rcases hy with h1 | rfl | h3
      · exact List.Mem.tail _ (hy_sub y (by simp [h1]))
      · exact List.Mem.head _
      · exact List.Mem.tail _ (hy_sub y (by simp [h3]))
    · have hnd_pre_suf := List.nodup_append.mp hnd'
      rw [List.nodup_append, List.nodup_cons]
      refine ⟨hnd_pre_suf.1, ⟨fun hmem => ha_not (by simp [hmem]), hnd_pre_suf.2.1⟩, fun x hx y hy => ?_⟩
      simp only [List.mem_cons] at hy
      rcases hy with rfl | h3
      · intro heq; subst heq; exact ha_not (by simp [hx])
      · exact hnd_pre_suf.2.2 x hx y h3

private theorem vmap_mem_of_enum_inv_nodup {T : Type} [Target T]
    {rVariants : List (Int × List ResolvedTy)} {vmap : SpecMap Int Variant} {size : Size} {align : Align}
    (hlen : vmap.entries.length = rVariants.length)
    (hnodup : (rVariants.map Prod.fst).Nodup)
    (hfwd : ∀ d rFs, (d, rFs) ∈ rVariants →
      ∃ var vSized vHead,
        vmap.get d = some var ∧
        var.ty = .Tuple vSized vHead none ∧
        vHead.«end» = size ∧ vHead.align = align ∧
        vSized.length = rFs.length ∧
        (∀ i (hi : i < rFs.length) (hs : i < vSized.length), (vSized[i]'hs).2 = (rFs[i]'hi).ty) ∧
        (∀ off fty fsz fal, (off, fty) ∈ vSized →
          fty.layout? T = some (.Sized fsz fal) →
          fal ≤ align ∧ fal.bytes ∣ off.bytes))
    {d : Int} {var : Variant} (hmem : (d, var) ∈ vmap.entries) :
    ∃ rFs vSized vHead,
      (d, rFs) ∈ rVariants ∧
      var.ty = .Tuple vSized vHead none ∧
      vHead.«end» = size ∧ vHead.align = align ∧
      vSized.length = rFs.length ∧
      (∀ i (hi : i < rFs.length) (hs : i < vSized.length), (vSized[i]'hs).2 = (rFs[i]'hi).ty) ∧
      (∀ off fty fsz fal, (off, fty) ∈ vSized →
        fty.layout? T = some (.Sized fsz fal) →
        fal ≤ align ∧ fal.bytes ∣ off.bytes) := by
  have hsub : ∀ x ∈ rVariants.map Prod.fst, x ∈ vmap.entries.map Prod.fst := by
    intro x hx
    rw [List.mem_map] at hx
    obtain ⟨⟨d0, rFs0⟩, hd0, rfl⟩ := hx
    obtain ⟨var0, _, _, hget0, _⟩ := hfwd d0 rFs0 hd0
    unfold SpecMap.get at hget0
    cases hfind : vmap.entries.find? (fun (ek, _) => compare ek d0 == .eq) with
    | none => simp [hfind] at hget0
    | some p =>
      have hp_mem := List.mem_of_find?_eq_some hfind
      have hpred := List.find?_some hfind
      dsimp only at hpred
      have heq_p : p.1 = d0 := (int_compare_eq_iff p.1 d0).mp hpred
      exact List.mem_map.mpr ⟨p, hp_mem, heq_p⟩
  obtain ⟨hy_sub, hnd_vmap⟩ := list_nodup_subset_eq_length_np hnodup (by simpa using hlen) hsub
  have hd_in : d ∈ rVariants.map Prod.fst := hy_sub d (List.mem_map.mpr ⟨(d, var), hmem, rfl⟩)
  rw [List.mem_map] at hd_in
  obtain ⟨⟨d0, rFs⟩, hrFs, heq_d⟩ := hd_in
  dsimp only at heq_d; subst d0
  obtain ⟨var', vSized, vHead, hget', hvty, hend, hal, hlen_v, hfs, halign⟩ := hfwd d rFs hrFs
  unfold SpecMap.get at hget'
  cases hfind : vmap.entries.find? (fun (ek, _) => compare ek d == .eq) with
  | none => simp [hfind] at hget'
  | some p =>
    simp only [hfind, Option.some.injEq] at hget'
    have hp_mem := List.mem_of_find?_eq_some hfind
    have hpred := List.find?_some hfind
    dsimp only at hpred
    have heq_p : p.1 = d := (int_compare_eq_iff p.1 d).mp hpred
    have hp_eq_var := nodup_map_fst_unique_np hnd_vmap hp_mem hmem heq_p
    have hvar_eq : var' = var := by rw [← hget', hp_eq_var]
    subst hvar_eq
    exact ⟨rFs, vSized, vHead, hrFs, hvty, hend, hal, hlen_v, hfs, halign⟩

private theorem mapM_enum_variants_mem {T : Type} [Target T] {bundle : PolyBundle} {adtEnv : MonoEnv} :
    ∀ {variants : List (String × Int × List PolyTyId)} {rVariants : List (Int × List ResolvedTy)},
      variants.mapM (fun (_, disc, fs) => do
        let rFs ← fs.mapM (MiniRust.Poly.resolvePoly? T bundle adtEnv)
        pure (disc, rFs)) = .ok rVariants →
      rVariants.map Prod.fst = variants.map (·.2.1) ∧
      ∀ d rFs, (d, rFs) ∈ rVariants →
        ∃ vn fs, (vn, d, fs) ∈ variants ∧
          fs.mapM (MiniRust.Poly.resolvePoly? T bundle adtEnv) = .ok rFs
  | [], rVariants, h => by
    simp only [List.mapM_nil, Pure.pure, Except.pure, Except.ok.injEq] at h
    subst h
    exact ⟨rfl, fun _ _ hm => by cases hm⟩
  | (vn, vd, fs) :: rest, rVariants, h => by
    simp only [List.mapM_cons, bind, Except.bind, Pure.pure, Except.pure] at h
    obtain ⟨rFs0, hrFs0, hrest1⟩ := except_bind_ok_np h
    obtain ⟨rRest, hrRest, hret⟩ := except_bind_ok_np hrest1
    simp only [Except.ok.injEq] at hret
    subst hret
    obtain ⟨rFs0', hrFs0', hrFs0_eq⟩ := except_bind_ok_np hrFs0
    simp only [Except.ok.injEq] at hrFs0_eq
    subst hrFs0_eq
    obtain ⟨hfst_eq, hmem_rest⟩ := mapM_enum_variants_mem hrRest
    refine ⟨by simp [hfst_eq], fun d rFs hm => ?_⟩
    simp only [List.mem_cons] at hm
    rcases hm with heq | hm_rest
    · rcases heq with ⟨rfl, rfl⟩
      exact ⟨vn, fs, List.mem_cons_self, hrFs0'⟩
    · obtain ⟨vn', fs', hmem', hmap'⟩ := hmem_rest d rFs hm_rest
      exact ⟨vn', fs', List.mem_cons_of_mem _ hmem', hmap'⟩

private theorem mem_of_mapM_ok_np {ε α β : Type} {f : α → Except ε β} {xs : List α} {ys : List β}
    (h : xs.mapM f = .ok ys) {y : β} (hy : y ∈ ys) :
    ∃ x ∈ xs, f x = .ok y := by
  induction xs generalizing ys with
  | nil =>
    simp only [List.mapM_nil, Pure.pure, Except.pure, Except.ok.injEq] at h
    subst h; cases hy
  | cons x xs ih =>
    simp only [List.mapM_cons, bind, Except.bind, Pure.pure, Except.pure] at h
    obtain ⟨y0, hy0, hrest⟩ := except_bind_ok_np h
    obtain ⟨ys0, hys0, hret⟩ := except_bind_ok_np hrest
    simp only [Except.ok.injEq] at hret; subst hret
    rcases List.mem_cons.mp hy with rfl | hmem
    · exact ⟨x, List.mem_cons_self, hy0⟩
    · obtain ⟨x', hx', hfx'⟩ := ih hys0 hmem
      exact ⟨x', List.mem_cons_of_mem _ hx', hfx'⟩

private theorem nonPackedTy_of_enum_inv_parts {T : Type} [Target T] {prog : Program}
    {rVariants : List (Int × List ResolvedTy)} {vmap : SpecMap Int Variant}
    {discTy : IntType} {disc : Discriminator} {size : Size} {align : Align}
    (hwf : (Ty.Enum vmap discTy disc size align).Wf T prog)
    (hlen : vmap.entries.length = rVariants.length)
    (hnodup : (rVariants.map Prod.fst).Nodup)
    (hfwd : ∀ d rFs, (d, rFs) ∈ rVariants →
      ∃ var vSized vHead,
        vmap.get d = some var ∧
        var.ty = .Tuple vSized vHead none ∧
        vHead.«end» = size ∧ vHead.align = align ∧
        vSized.length = rFs.length ∧
        (∀ i (hi : i < rFs.length) (hs : i < vSized.length), (vSized[i]'hs).2 = (rFs[i]'hi).ty) ∧
        (∀ off fty fsz fal, (off, fty) ∈ vSized →
          fty.layout? T = some (.Sized fsz fal) →
          fal ≤ align ∧ fal.bytes ∣ off.bytes))
    (hdense_rFs : ∀ d rFs, (d, rFs) ∈ rVariants → ∀ rf ∈ rFs, DenseNonZstTy T rf.ty) :
    NonPackedTy T (.Enum vmap discTy disc size align) = true := by
  refine nonPackedTy_enum_of_wf_dense T prog vmap discTy disc size align hwf ?_ ?_
  · intro d var vSized vHead hmem hvty off fty fsz fal hf_mem hflay
    obtain ⟨rFs, vSized', vHead', _, hvty', _, hal', _, _, halign⟩ :=
      vmap_mem_of_enum_inv_nodup hlen hnodup hfwd hmem
    rw [hvty] at hvty'
    injection hvty' with h1 h2
    subst h1; subst h2
    rw [hal']
    exact halign off fty fsz fal hf_mem hflay
  · intro d var hmem
    obtain ⟨rFs, vSized', vHead', hrFs, hvty', _, _, hlen_v, hfs, _⟩ :=
      vmap_mem_of_enum_inv_nodup hlen hnodup hfwd hmem
    rw [hvty']
    intro ⟨off, fty⟩ hf_mem
    obtain ⟨i, hi, hi_eq⟩ := List.mem_iff_getElem.mp hf_mem
    have hlt_r : i < rFs.length := by omega
    have hty_eq : fty = (rFs[i]'hlt_r).ty := by
      have h1 := congrArg Prod.snd hi_eq
      dsimp only at h1
      rw [← h1]
      exact hfs i hlt_r hi
    rw [hty_eq]
    exact hdense_rFs d rFs hrFs (rFs[i]'hlt_r) (List.getElem_mem hlt_r)

/-- Main bridging theorem for `InstCtx.resolvePoly?` on an enum ADT: derives `NonPackedTy T rty.ty = true`
    directly from `InstCtx.resolvePoly?_enum_inv` whenever every resolved variant field is `DenseNonZstTy T`. -/
theorem nonPackedTy_of_resolvePoly?_enum_dense {T : Type} [Target T] {GF : BundledGFunctors} {hlc : HasLC}
    [InvGS_gen hlc GF] [BasicMemGS T GF] [LLBCBaseGS GF]
    {pc : ProgCtx T} {sem : SemCtx T GF pc} (κ : InstCtx T GF pc sem)
    {id : PolyTyId} {declId : Nat} {tArgs : List PolyTyId} {cArgs : List PolyConst}
    {trArgs : List TraitRefId} {adt : PolyAdtDecl}
    {variants : List (String × Int × List PolyTyId)} {fuel : Nat} {rty : ResolvedTy}
    (hget : getPolyTy? pc.bundle id = .ok (.Adt declId tArgs cArgs trArgs))
    (hadt : findAdt? pc.bundle declId = .ok adt)
    (hnotBox : adt.isBox = false)
    (hkind : adt.kind = .Enum variants)
    (hnodup : (variants.map (·.2.1)).Nodup)
    (hres : κ.resolvePoly? id false (fuel + 1) = .ok rty)
    (hdense : ∀ (rTys rCallerTys : List ResolvedTy) (mConsts : List Int)
        (rTraits : List ResolvedTraitRef),
      let adtEnv : MonoEnv := { tyArgs := rTys, constArgs := mConsts, traitArgs := rTraits }
      LLBC.Poly.MonoEnvWf T pc.env.prog adtEnv →
      tArgs.zipIdx.mapM (fun (p : PolyTyId × Nat) =>
        MiniRust.Poly.resolvePoly? T pc.bundle κ.monoEnv p.1 (!adtUsesTypeVarByValue pc.bundle adt p.2) fuel
          (pc.bundle.hasPointeeOnly &&
            adtUsesTypeVarByValue pc.bundle adt p.2 (includeZeroArray := true)) true) = .ok rCallerTys →
      rTys.map (·.ty) = rCallerTys.map (·.ty) →
      cArgs.mapM (fun c => resolveConstInt? T pc.bundle κ.monoEnv c fuel) = .ok mConsts →
      ∀ vn vd fs fid rf, (vn, vd, fs) ∈ variants → fid ∈ fs →
        MiniRust.Poly.resolvePoly? T pc.bundle.withFreshClosures adtEnv fid false 64 = .ok rf →
        DenseNonZstTy T rf.ty) :
    NonPackedTy T rty.ty = true := by
  obtain ⟨rTys, mConsts, rTraits, rVariants, vmap, discTy, disc, size, align,
    hadtEnv_wf, hmap, hty, hwf, _, _, _, hlen, hfwd, _, _, _, _, hcMap, _,
    rCallerTys, _, htMap, _, _, hty_eq, _⟩ :=
    κ.resolvePoly?_enum_inv hget hadt hnotBox hkind hres
  rw [hty] at hwf ⊢
  obtain ⟨hfst_eq, hvar_mem⟩ := mapM_enum_variants_mem hmap
  have hnd_rVars : (rVariants.map Prod.fst).Nodup := by rw [hfst_eq]; exact hnodup
  refine nonPackedTy_of_enum_inv_parts hwf hlen hnd_rVars hfwd ?_
  intro d rFs hrFs rf hrf_mem
  obtain ⟨vn, fs, hv_mem, hfs_map⟩ := hvar_mem d rFs hrFs
  obtain ⟨fid, hfid_mem, hrf_res⟩ := mem_of_mapM_ok_np hfs_map hrf_mem
  exact hdense rTys rCallerTys mConsts rTraits hadtEnv_wf htMap hty_eq hcMap
    vn d fs fid rf hv_mem hfid_mem hrf_res

/-- `TyApp.resolve?` bridging theorem on `.poly` enum nodes (as in `ShareablePolyNode`):
    derives `NonPackedTy T rty.ty = true` from `TyApp.resolve?` + `TyApp.TraitRefsWf` + `DenseNonZstTy`
    on resolved variant payloads. -/
theorem nonPackedTy_of_tyApp_resolve?_enum_dense {T : Type} [Target T] {GF : BundledGFunctors} {hlc : HasLC}
    [InvGS_gen hlc GF] [BasicMemGS T GF] [LLBCBaseGS GF]
    {pc : ProgCtx T} {sem : SemCtx T GF pc} (κ : InstCtx T GF pc sem)
    {id : PolyTyId} {tyApps : List TyApp} {cArgs : List Int} {trArgs : List (TraitArg TyApp)}
    {declId : Nat} {tArgs : List PolyTyId} {cArgs' : List PolyConst} {trArgs' : List TraitRefId}
    {adt : PolyAdtDecl} {variants : List (String × Int × List PolyTyId)} {rty : ResolvedTy}
    (htr_ty : ∀ a ∈ tyApps, TyApp.TraitRefsWf T pc.env.prog a)
    (htr_tr : ∀ tr ∈ trArgs, TyApp.TraitRefsWf.TraitRefsWfTraitArg T pc.env.prog tr)
    (hget : getPolyTy? pc.bundle id = .ok (.Adt declId tArgs cArgs' trArgs'))
    (hadt : findAdt? pc.bundle declId = .ok adt)
    (hnotBox : adt.isBox = false)
    (hkind : adt.kind = .Enum variants)
    (hnodup : (variants.map (·.2.1)).Nodup)
    (hres : TyApp.resolve? T pc κ (.poly id tyApps cArgs trArgs) false 64 = .ok rty)
    (hdense : ∀ (rTys rCallerTys : List ResolvedTy) (mConsts : List Int)
        (rTraits : List ResolvedTraitRef) (rTyApps : List ResolvedTy) (rTrArgs : List ResolvedTraitRef),
      let callerEnv : MonoEnv := { tyArgs := rTyApps, constArgs := cArgs, traitArgs := rTrArgs }
      let adtEnv : MonoEnv := { tyArgs := rTys, constArgs := mConsts, traitArgs := rTraits }
      TyApp.resolveList? T pc κ tyApps true 64 = .ok rTyApps →
      TyApp.resolveTraitArgs? T pc κ trArgs = .ok rTrArgs →
      LLBC.Poly.MonoEnvWf T pc.env.prog adtEnv →
      tArgs.zipIdx.mapM (fun (p : PolyTyId × Nat) =>
        MiniRust.Poly.resolvePoly? T pc.bundle callerEnv p.1 (!adtUsesTypeVarByValue pc.bundle adt p.2) 63
          (pc.bundle.hasPointeeOnly &&
            adtUsesTypeVarByValue pc.bundle adt p.2 (includeZeroArray := true)) true) = .ok rCallerTys →
      rTys.map (·.ty) = rCallerTys.map (·.ty) →
      cArgs'.mapM (fun c => resolveConstInt? T pc.bundle callerEnv c 63) = .ok mConsts →
      ∀ vn vd fs fid rf, (vn, vd, fs) ∈ variants → fid ∈ fs →
        MiniRust.Poly.resolvePoly? T pc.bundle.withFreshClosures adtEnv fid false 64 = .ok rf →
        DenseNonZstTy T rf.ty) :
    NonPackedTy T rty.ty = true := by
  unfold TyApp.resolve? at hres
  obtain ⟨rTyApps, hlist, hrest0⟩ := except_bind_ok_np hres
  obtain ⟨rTrArgs, htrs, hpoly⟩ := except_bind_ok_np hrest0
  have hrTyApps_wf := TyApp.resolveList?_wf pc κ htr_ty hlist
  have hrTrArgs_wf := TyApp.resolveTraitArgs?_wf pc κ htr_tr htrs
  have hcaller_wf : LLBC.Poly.MonoEnvWf T pc.env.prog
      { tyArgs := rTyApps, constArgs := cArgs, traitArgs := rTrArgs } :=
    LLBC.Poly.MonoEnvWf.of_empty_parents rfl hrTyApps_wf hrTrArgs_wf (fun _ h => by cases h)
  obtain ⟨rTys, mConsts, rTraits, rVariants, vmap, discTy, disc, size, align,
    hadtEnv_wf, hmap, hty, hwf, _, _, _, hlen, hfwd, _, _, _, _, hcMap, _,
    rCallerTys, _, htMap, _, hty_eq, _⟩ :=
    LLBC.Poly.resolvePoly?_enum_inv pc.oracleValid pc.polyTysWf hcaller_wf
      hget hadt hnotBox hkind (pc.oracleExact declId) hpoly
  rw [hty] at hwf ⊢
  obtain ⟨hfst_eq, hvar_mem⟩ := mapM_enum_variants_mem hmap
  have hnd_rVars : (rVariants.map Prod.fst).Nodup := by rw [hfst_eq]; exact hnodup
  refine nonPackedTy_of_enum_inv_parts hwf hlen hnd_rVars hfwd ?_
  intro d rFs hrFs rf hrf_mem
  obtain ⟨vn, fs, hv_mem, hfs_map⟩ := hvar_mem d rFs hrFs
  obtain ⟨fid, hfid_mem, hrf_res⟩ := mem_of_mapM_ok_np hfs_map hrf_mem
  exact hdense rTys rCallerTys mConsts rTraits rTyApps rTrArgs hlist htrs hadtEnv_wf
    htMap hty_eq hcMap vn d fs fid rf hv_mem hfid_mem hrf_res

end EnumNonPackedBridge

/-! ## Section 4: Concrete Abstract-Oracle Non-Vacuity Witnesses -/

section OptionWitnesses

private theorem scalarResolved_bind_ty_eq_np (T : Type) [Target T] (ty : Ty) (inh : Bool := true)
    {f : ResolvedTy → ResolvedTy} {rty : ResolvedTy}
    (hr : (do
      let r : ResolvedTy ← (do
        let some layout := ty.layout? T | throw s!"cannot compute layout for {repr ty}"
        return { ty := ty, pointee := { layout := layout, inhabited := inh, unsafe_cells := .Sized [], freeze := true, unpin := true } })
      Pure.pure (f r) : Except String ResolvedTy) = .ok rty)
    (hf : ∀ r, (f r).ty = r.ty := by intro _; rfl) :
    rty.ty = ty := by
  obtain ⟨r0, hr0, hret⟩ := except_bind_ok_np hr
  simp only [Pure.pure, Except.pure, Except.ok.injEq] at hret
  subst hret
  rw [hf]
  cases hlay : ty.layout? T with
  | none => simp [hlay, throw, throwThe, MonadExceptOf.throw] at hr0
  | some lay =>
    simp only [hlay, Pure.pure, Except.pure, Except.ok.injEq] at hr0
    subst hr0; rfl

private theorem except_ite_throw_ok_np {α : Type} {c : Bool} {msg : String} {k : Except String α} {x : α}
    (h : (if c = true then match (throw msg : Except String Unit) with
            | .error err => .error err
            | .ok _ => k
          else k) = .ok x) : k = .ok x := by
  cases c
  · simpa using h
  · simp [throw, throwThe, MonadExceptOf.throw] at h

private theorem box_precheck_ok_np {α : Type} {bundle : PolyBundle} {allocId : PolyTyId}
    {k : Except String α} {x : α}
    (h : (do
      if let .ok (.Adt adtId tArgs cArgs _) := getPolyTy? bundle allocId then
        if let .ok aAdt := findAdt? bundle adtId then
          if !(aAdt.kind matches .Alias _) &&
              !(aAdt.isGlobalAlloc && tArgs.isEmpty && cArgs.isEmpty) then
            throw s!"out-of-scope: custom-box-allocator: only alloc::alloc::Global is supported for Box<T, A> (got `{aAdt.name}`)"
      k) = .ok x) :
    k = .ok x := by
  cases h1 : getPolyTy? bundle allocId with
  | error _ => simpa [h1] using h
  | ok p =>
    cases p with
    | Adt adtId tArgs cArgs _ =>
      cases h2 : findAdt? bundle adtId with
      | error _ => simpa [h1, h2] using h
      | ok aAdt =>
        simp only [h1, h2] at h
        by_cases hc : (!(aAdt.kind matches .Alias _) &&
            !(aAdt.isGlobalAlloc && tArgs.isEmpty && cArgs.isEmpty)) = true
        · simp only [hc, ↓reduceIte] at h
          cases h
        · simp only [hc, Bool.false_eq_true, ↓reduceIte] at h
          exact h
    | _ => simpa [h1] using h

private theorem resolvePoly?_typeVar0_ty {T : Type} [Target T] {bundle : PolyBundle}
    {env : MonoEnv} {tv0Id : PolyTyId} {allowPo : Bool} {fuel : Nat}
    {nst nnt : Bool} {rf : ResolvedTy}
    (htv : getPolyTy? bundle tv0Id = .ok (.TypeVar 0 0))
    (hres : MiniRust.Poly.resolvePoly? T bundle env tv0Id allowPo (fuel + 1) nst nnt = .ok rf) :
    ∃ r0, env.tyArgs[0]? = some r0 ∧ rf.ty = r0.ty := by
  unfold MiniRust.Poly.resolvePoly? at hres
  rw [htv] at hres
  dsimp only [bind, Except.bind] at hres
  have h01 : (0 != 0) = false := rfl
  simp only [h01, Bool.false_eq_true, ↓reduceIte] at hres
  cases h0 : env.tyArgs[0]? with
  | none => simp [h0, throw, throwThe, MonadExceptOf.throw] at hres
  | some r0 =>
    rw [h0] at hres; dsimp only at hres
    by_cases hc : (r0.isPointeeOnly && !allowPo) = true
    · simp [hc, throw, throwThe, MonadExceptOf.throw] at hres
    · simp only [hc, Bool.false_eq_true, ↓reduceIte, Pure.pure, Except.pure, Except.ok.injEq] at hres
      subst hres
      exact ⟨r0, rfl, rfl⟩

private theorem resolvePoly?_int_ty {T : Type} [Target T] {bundle : PolyBundle}
    {env : MonoEnv} {argId : PolyTyId} {it : IntType} {allowPo : Bool} {fuel : Nat}
    {nst nnt : Bool} {rf : ResolvedTy}
    (hint : getPolyTy? bundle argId = .ok (.Int it))
    (hres : MiniRust.Poly.resolvePoly? T bundle env argId allowPo fuel nst nnt = .ok rf) :
    rf.ty = .Int it := by
  cases fuel with
  | zero => simp [MiniRust.Poly.resolvePoly?, throw, throwThe, MonadExceptOf.throw] at hres
  | succ fuel' =>
    unfold MiniRust.Poly.resolvePoly? at hres
    rw [hint] at hres
    dsimp only [bind, Except.bind] at hres
    exact scalarResolved_bind_ty_eq_np T (.Int it) true hres

private theorem resolvePoly?_box_ty {T : Type} [Target T] {bundle : PolyBundle}
    {env : MonoEnv} {argId innerId : PolyTyId} {alloc? : Option PolyTyId}
    {allowPo : Bool} {fuel : Nat} {nst nnt : Bool} {rf : ResolvedTy}
    (hbox : getPolyTy? bundle argId = .ok (.Box innerId alloc?))
    (hres : MiniRust.Poly.resolvePoly? T bundle env argId allowPo fuel nst nnt = .ok rf) :
    ∃ pi, rf.ty = .Ptr (.Box pi) := by
  cases fuel with
  | zero => simp [MiniRust.Poly.resolvePoly?, throw, throwThe, MonadExceptOf.throw] at hres
  | succ fuel' =>
    unfold MiniRust.Poly.resolvePoly? at hres
    rw [hbox] at hres
    dsimp only [bind, Except.bind] at hres
    have ⟨allocCyc, allocInhab, allocKey?, hrest⟩ :
        ∃ (allocCyc allocInhab : Bool) (allocKey? : Option NominalTyKey),
        (do
          let rPt ← MiniRust.Poly.resolvePoly? T bundle env innerId true fuel' false false
          let r ← (do
            let some layout := Ty.layout? T (.Ptr (.Box rPt.pointee))
              | throw s!"cannot compute layout for {repr (Ty.Ptr (.Box rPt.pointee))}"
            return ({ ty := .Ptr (.Box rPt.pointee), pointee := { layout := layout, inhabited := rPt.pointee.inhabited && allocInhab, unsafe_cells := .Sized [], freeze := true, unpin := true } } : ResolvedTy))
          return { r with isCycleStub := allocCyc || rPt.isCycleStub, nominalKey := .box rPt.nominalKey allocKey? }) = .ok rf := by
      cases alloc? with
      | none => exact ⟨false, true, none, hres⟩
      | some allocId =>
        dsimp only at hres
        replace hres := box_precheck_ok_np hres
        cases ha : MiniRust.Poly.resolvePoly? T bundle env allocId allowPo fuel' false false with
        | error err =>
          rw [ha] at hres; dsimp only at hres
          split at hres <;> simp [throw, throwThe, MonadExceptOf.throw] at hres
        | ok rAlloc =>
          rw [ha] at hres; dsimp only [bind, Except.bind, Pure.pure, Except.pure] at hres
          replace hres := except_ite_throw_ok_np hres
          split at hres
          · split at hres
            · simp [throw, throwThe, MonadExceptOf.throw] at hres
            · exact ⟨_, _, _, hres⟩
          · exact ⟨_, _, _, hres⟩
    obtain ⟨rPt, _, h1⟩ := except_bind_ok_np hrest
    exact ⟨rPt.pointee, scalarResolved_bind_ty_eq_np T (.Ptr (.Box rPt.pointee))
      (rPt.pointee.inhabited && allocInhab) h1⟩

/-- Shared helper for `Option<T>`-shaped enums (`[(noneName, dNone, []), (someName, dSome, [tv0Id])]`):
    if resolving the payload type argument `argId` yields a `DenseNonZstTy T`, then `NonPackedTy T rty.ty = true`. -/
theorem nonPackedTy_option_of_dense {T : Type} [Target T] {GF : BundledGFunctors} {hlc : HasLC}
    [InvGS_gen hlc GF] [BasicMemGS T GF] [LLBCBaseGS GF]
    {pc : ProgCtx T} {sem : SemCtx T GF pc} (κ : InstCtx T GF pc sem)
    {optId tv0Id argId : PolyTyId} {optDeclId : Nat} {optAdt : PolyAdtDecl}
    {noneName someName : String} {dNone dSome : Int} {fuel : Nat} {rty : ResolvedTy}
    (hgetOpt : getPolyTy? pc.bundle optId = .ok (.Adt optDeclId [argId] [] []))
    (hadt : findAdt? pc.bundle optDeclId = .ok optAdt)
    (hnotBox : optAdt.isBox = false)
    (hkind : optAdt.kind = .Enum [(noneName, dNone, []), (someName, dSome, [tv0Id])])
    (hne : dNone ≠ dSome)
    (htv0 : getPolyTy? pc.bundle tv0Id = .ok (.TypeVar 0 0))
    (hres : κ.resolvePoly? optId false (fuel + 1) = .ok rty)
    (harg_dense : ∀ rArg allowPo nst nnt,
      MiniRust.Poly.resolvePoly? T pc.bundle κ.monoEnv argId allowPo fuel nst nnt = .ok rArg →
      DenseNonZstTy T rArg.ty) :
    NonPackedTy T rty.ty = true := by
  have hnodup : ([(noneName, dNone, ([] : List PolyTyId)), (someName, dSome, [tv0Id])].map (·.2.1)).Nodup := by
    simp [hne]
  refine nonPackedTy_of_resolvePoly?_enum_dense κ hgetOpt hadt hnotBox hkind hnodup hres ?_
  intro rTys rCallerTys mConsts rTraits adtEnv _ htMap hty_eq _ vn vd fs fid rf hv_mem hfid_mem hrf_res
  cases hv_mem with
  | head => cases hfid_mem
  | tail _ hv_mem2 =>
    cases hv_mem2 with
    | head =>
      simp only [List.mem_singleton] at hfid_mem; subst hfid_mem
      have htv0' : getPolyTy? pc.bundle.withFreshClosures fid = .ok (.TypeVar 0 0) := htv0
      obtain ⟨r0, hr0, hrf_ty⟩ := resolvePoly?_typeVar0_ty htv0' hrf_res
      change ([ (argId, 0) ]).mapM (fun (p : PolyTyId × Nat) =>
        MiniRust.Poly.resolvePoly? T pc.bundle κ.monoEnv p.1 (!adtUsesTypeVarByValue pc.bundle optAdt p.2) fuel
          (pc.bundle.hasPointeeOnly &&
            adtUsesTypeVarByValue pc.bundle optAdt p.2 (includeZeroArray := true)) true) = .ok rCallerTys at htMap
      simp only [List.mapM_cons, List.mapM_nil, bind, Except.bind, Pure.pure, Except.pure] at htMap
      obtain ⟨rc0, hrc0, hret⟩ := except_bind_ok_np htMap
      simp only [Except.ok.injEq] at hret; subst hret
      simp only [List.map_cons] at hty_eq
      cases rTys with
      | nil => cases hty_eq
      | cons rt0 rtRest =>
        simp only [List.map_cons, List.cons.injEq] at hty_eq
        dsimp only [adtEnv] at hr0
        simp only [List.getElem?_cons_zero, Option.some.injEq] at hr0
        subst hr0
        rw [hrf_ty, hty_eq.1]
        exact harg_dense rc0 _ _ _ hrc0
    | tail _ hv_mem3 => cases hv_mem3

/-- Abstract-oracle non-vacuity witness for `Option<Int>` (e.g., `Option<u32>`):
    for ANY target `T`, ANY `ProgCtx T`, ANY valid layout oracle (whether niche-optimized or
    tagged-union), and ANY well-formed integer type `it`, `NonPackedTy T rty.ty = true`. -/
theorem nonPackedTy_option_scalar_of_wf {T : Type} [Target T] {GF : BundledGFunctors} {hlc : HasLC}
    [InvGS_gen hlc GF] [BasicMemGS T GF] [LLBCBaseGS GF]
    {pc : ProgCtx T} {sem : SemCtx T GF pc} (κ : InstCtx T GF pc sem)
    {optId tv0Id argId : PolyTyId} {optDeclId : Nat} {optAdt : PolyAdtDecl}
    {noneName someName : String} {dNone dSome : Int} {it : IntType} {fuel : Nat} {rty : ResolvedTy}
    (hgetOpt : getPolyTy? pc.bundle optId = .ok (.Adt optDeclId [argId] [] []))
    (hadt : findAdt? pc.bundle optDeclId = .ok optAdt)
    (hnotBox : optAdt.isBox = false)
    (hkind : optAdt.kind = .Enum [(noneName, dNone, []), (someName, dSome, [tv0Id])])
    (hne : dNone ≠ dSome)
    (htv0 : getPolyTy? pc.bundle tv0Id = .ok (.TypeVar 0 0))
    (harg : getPolyTy? pc.bundle argId = .ok (.Int it))
    (hit : it.checkWf = .ok ())
    (hres : κ.resolvePoly? optId false (fuel + 1) = .ok rty) :
    NonPackedTy T rty.ty = true :=
  nonPackedTy_option_of_dense κ hgetOpt hadt hnotBox hkind hne htv0 hres fun rArg _ _ _ hr => by
    rw [resolvePoly?_int_ty harg hr]
    exact denseNonZstTy_int T hit

/-- Abstract-oracle non-vacuity witness for `Option<Box<T>>`:
    for ANY target `T` with positive pointer size, ANY `ProgCtx T`, and ANY valid layout oracle,
    `NonPackedTy T rty.ty = true`. -/
theorem nonPackedTy_option_box_of_wf {T : Type} [Target T] {GF : BundledGFunctors} {hlc : HasLC}
    [InvGS_gen hlc GF] [BasicMemGS T GF] [LLBCBaseGS GF]
    {pc : ProgCtx T} {sem : SemCtx T GF pc} (κ : InstCtx T GF pc sem)
    {optId tv0Id argId innerId : PolyTyId} {alloc? : Option PolyTyId}
    {optDeclId : Nat} {optAdt : PolyAdtDecl}
    {noneName someName : String} {dNone dSome : Int} {fuel : Nat} {rty : ResolvedTy}
    (hpsz : 0 < (Target.ptrSize T).raw)
    (hgetOpt : getPolyTy? pc.bundle optId = .ok (.Adt optDeclId [argId] [] []))
    (hadt : findAdt? pc.bundle optDeclId = .ok optAdt)
    (hnotBox : optAdt.isBox = false)
    (hkind : optAdt.kind = .Enum [(noneName, dNone, []), (someName, dSome, [tv0Id])])
    (hne : dNone ≠ dSome)
    (htv0 : getPolyTy? pc.bundle tv0Id = .ok (.TypeVar 0 0))
    (harg : getPolyTy? pc.bundle argId = .ok (.Box innerId alloc?))
    (hres : κ.resolvePoly? optId false (fuel + 1) = .ok rty) :
    NonPackedTy T rty.ty = true :=
  nonPackedTy_option_of_dense κ hgetOpt hadt hnotBox hkind hne htv0 hres fun rArg _ _ _ hr => by
    obtain ⟨pi, hty⟩ := resolvePoly?_box_ty harg hr
    rw [hty]
    exact denseNonZstTy_ptr T (.Box pi) hpsz

private theorem shareableApp_int {T : Type} [Target T] {GF : BundledGFunctors} {hlc : HasLC}
    [InvGS_gen hlc GF] [BasicMemGS T GF] [LLBCBaseGS GF]
    {pc : ProgCtx T} {sem : SemCtx T GF pc} (κ : InstCtx T GF pc sem)
    {argId : PolyTyId} {tyApps : List TyApp} {cArgs : List Int}
    {trArgs : List (TraitArg TyApp)} {it : IntType}
    (harg : getPolyTy? pc.bundle argId = .ok (.Int it)) :
    ∀ nst : Bool, ShareableApp κ (TyApp.polyWith nst argId tyApps cArgs trArgs) := by
  intro nst t' hr
  cases hr with
  | refl _ =>
    rw [ShareableNode.polyWith]
    intro rty _
    rw [harg]
    trivial
  | head hs _ =>
    exfalso
    generalize hteq : TyApp.polyWith nst argId tyApps cArgs trArgs = t0 at hs
    cases hs with
    | refMut hgp | box hgp | array hgp | pattern hgp | typeVar hgp _ | traitType hgp _ _ _
    | adtAlias hgp _ _ _ _ _ | adtBox hgp _ _ _ _ _ _ _
    | adtStruct hgp _ _ _ _ _ _ _ _ _ | adtEnum hgp _ _ _ _ _ _ _ _ _ _ =>
      simp only [TyApp.polyWith] at hteq
      split at hteq <;> split at hteq <;> cases hteq
      all_goals (rw [harg] at hgp; injection hgp with hc; cases hc)

private theorem shareableApp_typeVar0 {T : Type} [Target T] {GF : BundledGFunctors} {hlc : HasLC}
    [InvGS_gen hlc GF] [BasicMemGS T GF] [LLBCBaseGS GF]
    {pc : ProgCtx T} {sem : SemCtx T GF pc} (κ : InstCtx T GF pc sem)
    {tv0Id : PolyTyId} {subApps : List TyApp} {mConsts' : List Int} {subTrArgs : List (TraitArg TyApp)}
    {a : TyApp}
    (htv0 : getPolyTy? pc.bundle tv0Id = .ok (.TypeVar 0 0))
    (hidx : subApps[0]? = some a)
    (ha : ShareableApp κ a) :
    ShareableApp κ (TyApp.poly tv0Id subApps mConsts' subTrArgs) := by
  intro t' hr
  cases hr with
  | refl _ =>
    intro rty _; rw [htv0]; trivial
  | head hs hr' =>
    generalize hteq : TyApp.poly tv0Id subApps mConsts' subTrArgs = t0 at hs
    cases hs with
    | typeVar hgp h0 =>
      simp only [TyApp.polyWith] at hteq
      split at hteq <;> cases hteq
      rw [htv0] at hgp; injection hgp with h2; cases h2
      rw [hidx] at h0; injection h0 with h3; subst h3
      exact ha _ hr'
    | refMut hgp | box hgp | array hgp | pattern hgp | traitType hgp _ _ _
    | adtAlias hgp _ _ _ _ _ | adtBox hgp _ _ _ _ _ _ _
    | adtStruct hgp _ _ _ _ _ _ _ _ _ | adtEnum hgp _ _ _ _ _ _ _ _ _ _ =>
      simp only [TyApp.polyWith] at hteq
      split at hteq <;> cases hteq
      rw [htv0] at hgp; cases hgp

/-- End-to-end `ShareablePoly` witness for `Option<Int>` under an abstract layout oracle
    (when `Option` is structural in `sem`, i.e., `sem.adtEnv optDeclId = none`). -/
theorem shareablePoly_option_scalar_of_wf {T : Type} [Target T] {GF : BundledGFunctors} {hlc : HasLC}
    [InvGS_gen hlc GF] [BasicMemGS T GF] [LLBCBaseGS GF]
    {pc : ProgCtx T} {sem : SemCtx T GF pc} (κ : InstCtx T GF pc sem)
    {optId tv0Id argId : PolyTyId} {optDeclId : Nat} {optAdt : PolyAdtDecl}
    {noneName someName : String} {dNone dSome : Int} {it : IntType}
    (hgetOpt : getPolyTy? pc.bundle optId = .ok (.Adt optDeclId [argId] [] []))
    (hadt : findAdt? pc.bundle optDeclId = .ok optAdt)
    (hnotBox : optAdt.isBox = false)
    (hkind : optAdt.kind = .Enum [(noneName, dNone, []), (someName, dSome, [tv0Id])])
    (hne : dNone ≠ dSome)
    (htv0 : getPolyTy? pc.bundle tv0Id = .ok (.TypeVar 0 0))
    (harg : getPolyTy? pc.bundle argId = .ok (.Int it))
    (hit : it.checkWf = .ok ()) :
    ShareablePoly κ optId := by
  intro t' hr
  cases hr with
  | refl _ =>
    rw [TyApp.ofPoly]
    change ShareablePolyNode κ true optId _ _ _
    intro rty hres
    rw [hgetOpt]
    intro adt' hadt' _ _ _ _
    have hres' : κ.resolvePoly? optId false 64 = .ok rty :=
      (TyApp.resolve?_ofPoly pc κ optId false 64).symm.trans hres
    exact nonPackedTy_option_scalar_of_wf κ hgetOpt hadt hnotBox hkind hne htv0 harg hit hres'
  | head hs hr' =>
    generalize hteq : TyApp.ofPoly κ optId = t0 at hs
    cases hs with
    | adtEnum hgp _ _ hadt' _ _ _ _ hkind' hmem hfid =>
      simp only [TyApp.ofPoly, TyApp.polyWith] at hteq
      split at hteq <;> cases hteq
      rw [hgetOpt] at hgp; injection hgp with hpEq; cases hpEq
      rw [hadt] at hadt'; injection hadt' with haEq; subst haEq
      rw [hkind] at hkind'; injection hkind' with hkEq; subst hkEq
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
      rcases hmem with heq | heq
      · rcases heq with ⟨rfl, rfl, rfl⟩; cases hfid
      · rcases heq with ⟨rfl, rfl, rfl⟩
        simp only [List.mem_singleton] at hfid; rw [hfid] at hr'
        let subNst := pc.bundle.hasPointeeOnly &&
          adtUsesTypeVarByValue pc.bundle optAdt 0 (includeZeroArray := true)
        let elemApp := TyApp.polyWith subNst argId
          ((List.range κ.tyArgs.length).map .base) κ.constArgs
          ((List.range κ.traitArgs.length).map .clause)
        refine shareableApp_typeVar0 κ htv0 (a := elemApp) ?_ (shareableApp_int κ harg subNst) _ hr'
        rename_i hnst _ _ _ _ _ _
        rw [hnst]
        rfl
    | adtAlias hgp _ _ hadt' _ hkind' =>
      simp only [TyApp.ofPoly, TyApp.polyWith] at hteq; split at hteq <;> cases hteq
      rw [hgetOpt] at hgp; injection hgp with hpEq; cases hpEq
      rw [hadt] at hadt'; injection hadt' with haEq; subst haEq
      rw [hkind] at hkind'; cases hkind'
    | adtBox hgp _ _ hadt' _ _ hbox _ =>
      simp only [TyApp.ofPoly, TyApp.polyWith] at hteq; split at hteq <;> cases hteq
      rw [hgetOpt] at hgp; injection hgp with hpEq; cases hpEq
      rw [hadt] at hadt'; injection hadt' with haEq; subst haEq
      rw [hnotBox] at hbox; cases hbox
    | adtStruct hgp _ _ hadt' _ _ _ _ hkind' _ =>
      simp only [TyApp.ofPoly, TyApp.polyWith] at hteq; split at hteq <;> cases hteq
      rw [hgetOpt] at hgp; injection hgp with hpEq; cases hpEq
      rw [hadt] at hadt'; injection hadt' with haEq; subst haEq
      rw [hkind] at hkind'; cases hkind'
    | refMut hgp | box hgp | array hgp | pattern hgp | typeVar hgp _ | traitType hgp _ _ _ =>
      simp only [TyApp.ofPoly, TyApp.polyWith] at hteq
      split at hteq <;> cases hteq
      rw [hgetOpt] at hgp; cases hgp

end OptionWitnesses

end LLBC
