import Proofs.MiniRust.Iris.LangWPBase
import Proofs.MiniRust.Iris.MachineInit
import Proofs.MiniRust.Iris.PlaceAlgebra

/-!
# Expression & Operator Weakest Preconditions (`ExprWP`)

Milestone 4 of the MiniRust Iris program logic: weakest-precondition rules for core
sized and slice expressions, operators, and pointer constants:

1. **Pointer `Constant`s:** `FnPointer` (direct and via `fn_init_res`), `GlobalPointer`
   (wrapping, in-bounds offset, and via `global_init_res`), and `PointerWithoutProvenance`.
2. **`BinOp`s:** All 7 `RelOp`s (`Lt`, `Gt`, `Le`, `Ge`, `Eq`, `Ne`, `Cmp`) on `.Int`,
   `.Bool`, and `.Ptr`; `IntWithOverflow` (`Add`, `Sub`, `Mul`); `PtrOffset false`
   (wrapping); `PtrOffsetFrom inbounds nonneg`; and `ConstructWidePointer` for
   `ElementCount` slice pointers (raw and safe `&[T]`/`&mut [T]`/`Box<[T]>`).
3. **`UnOp`s:** `Cast (.IntToInt target_ty)`, `Cast (.Transmute target_ty)` (general
   encode/decode roundtrip + `noSafePtrs` + `Bool ↔ u8`, `Int ↔ PatternedPrim`, and
   raw-pointer corollaries), `GetThinPointer`, `GetMetadata` (`ElementCount`), and
   `ComputeSize` / `ComputeAlign` (sized and slice).
4. **Slice `PlaceExpr` Extension:** `iwp_evalPlace_index_slice` for `.Slice elem_ty`
   with `ElementCount` metadata.
-/

open _root_.Iris _root_.Iris.BI _root_.Iris.OFE _root_.Iris.Std _root_.Iris.ProofMode
open _root_.Iris.Algebra
open _root_.IrisITree
open Specr MiniRust

namespace MiniRust.Iris

section SpecIntAndConstHelpers

theorem specInt_inBounds_pos_raw {x : Int} {signed : Signedness} {sz : Size}
    (h : SpecInt.inBounds x signed sz = true) : 0 < sz.raw := by
  unfold SpecInt.inBounds at h
  simp only [Bool.and_eq_true, Bool.not_eq_true', Size.isZero, beq_eq_false_iff_ne, ne_eq] at h
  exact Nat.pos_of_ne_zero h.1

theorem specInt_bringInBounds_eq_of_inBounds {x : Int} {signed : Signedness} {sz : Size}
    (h : SpecInt.inBounds x signed sz = true) :
    SpecInt.bringInBounds x signed sz = x := by
  unfold SpecInt.inBounds at h
  simp only [Bool.and_eq_true, beq_iff_eq] at h
  exact h.2.symm

theorem specInt_inBounds_unsigned_iff {x : Int} {sz : Size} (hpos : 0 < sz.raw) :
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

theorem specInt_inBounds_unsigned_le {x y : Int} {sz : Size}
    (h0 : 0 ≤ x) (hle : x ≤ y) (hy : SpecInt.inBounds y .Unsigned sz = true) :
    SpecInt.inBounds x .Unsigned sz = true := by
  have hpos : 0 < sz.raw := specInt_inBounds_pos_raw hy
  obtain ⟨_, hlt⟩ := (specInt_inBounds_unsigned_iff hpos).mp hy
  exact (specInt_inBounds_unsigned_iff hpos).mpr ⟨h0, by omega⟩

theorem specInt_inBounds_bringInBounds (x : Int) (signed : Signedness) (sz : Size)
    (hpos : 0 < sz.raw) :
    SpecInt.inBounds (SpecInt.bringInBounds x signed sz) signed sz = true := by
  have hnz : sz.isZero = false := by
    simp only [Size.isZero, beq_eq_false_iff_ne, ne_eq]
    omega
  have hmpos : (0 : Int) < Int.ofNat (2 ^ (sz.raw * 8)) :=
    Int.natCast_pos.mpr (Nat.two_pow_pos _)
  unfold SpecInt.inBounds SpecInt.bringInBounds
  simp only [hnz, Bool.not_false, Bool.false_eq_true, ↓reduceIte, Bool.true_and, beq_iff_eq]
  cases signed with
  | Unsigned =>
    exact (Int.emod_emod _ _).symm
  | Signed =>
    dsimp only
    have hrem0 : 0 ≤ x.emod (Int.ofNat (2 ^ (sz.raw * 8))) := Int.emod_nonneg x (by omega)
    have hremlt : x.emod (Int.ofNat (2 ^ (sz.raw * 8))) < Int.ofNat (2 ^ (sz.raw * 8)) :=
      Int.emod_lt_of_pos x hmpos
    by_cases hge : x.emod (Int.ofNat (2 ^ (sz.raw * 8))) ≥ Int.ofNat (2 ^ (sz.raw * 8 - 1))
    · have hmod : (x.emod (Int.ofNat (2 ^ (sz.raw * 8))) - Int.ofNat (2 ^ (sz.raw * 8))).emod
          (Int.ofNat (2 ^ (sz.raw * 8))) = x.emod (Int.ofNat (2 ^ (sz.raw * 8))) := by
        change (x.emod (Int.ofNat (2 ^ (sz.raw * 8))) - Int.ofNat (2 ^ (sz.raw * 8))) %
            Int.ofNat (2 ^ (sz.raw * 8)) =
          x.emod (Int.ofNat (2 ^ (sz.raw * 8)))
        rw [Int.sub_emod, Int.emod_self, Int.sub_zero, Int.emod_emod]
        exact Int.emod_eq_of_lt hrem0 hremlt
      simp only [hge, ↓reduceIte, hmod]
    · have hmod : (x.emod (Int.ofNat (2 ^ (sz.raw * 8)))).emod (Int.ofNat (2 ^ (sz.raw * 8))) =
          x.emod (Int.ofNat (2 ^ (sz.raw * 8))) := Int.emod_eq_of_lt hrem0 hremlt
      simp only [hge, ↓reduceIte, hmod]

theorem thinPointer_wrappingOffset_eq_add {Prov : Type} (T : Type) [Target T]
    (ptr : ThinPointer Prov) (off : Int)
    (hinb : SpecInt.inBounds (ptr.addr + off) .Unsigned (Target.ptrSize T) = true) :
    ptr.wrappingOffset T off = { addr := ptr.addr + off, provenance := ptr.provenance } := by
  unfold ThinPointer.wrappingOffset
  rw [specInt_bringInBounds_eq_of_inBounds hinb]

end SpecIntAndConstHelpers

section PointerConstantsWP

/-- Evaluating `Constant.FnPointer fnName` given `env.fn_ptrs.get fnName = some fnPtr`. -/
theorem iwp_evalValue_constant_fnPointer {T : Type} [Target T]
    {hlc : HasLC} {GF : BundledGFunctors}
    [InvGS_gen hlc GF] [BasicMemGS T GF] [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF]
    (SpawnOblig : ThreadId → Thread (BasicMem T) → IProp GF)
    (TermPost : TerminationInfo → IProp GF) (tid : ThreadId) {Ms : CoPset}
    (self : Thread (BasicMem T)) (env : GlobalEnv (BasicMem T))
    (fnName : FnName) (ty : Ty) (fnPtr : ThinPointer (BasicProvenance Unit))
    (hptr : env.fn_ptrs.get fnName = some fnPtr) :
    (emp : IProp GF) ⊢
      WPi (embedLangStep tid (self.evalValueLang env (.Constant (.FnPointer fnName) ty)).run) @>
        langH T SpawnOblig TermPost; Ms
        {{ res, ⌜res = ((.Ptr (fnPtr.widen none), ty), self)⌝ }} := by
  rw [evalValueLang_constant_fn self env fnName ty fnPtr hptr, embedLangStep_pure]
  iintro _; iapply wpi_pure; ipureintro; rfl

/-- Evaluating `Constant.FnPointer fnName` using `fn_init_res` from machine initialization. -/
theorem iwp_evalValue_constant_fnPointer_init {T : Type} [Target T]
    {hlc : HasLC} {GF : BundledGFunctors}
    [InvGS_gen hlc GF] [BasicMemGS T GF] [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF]
    (SpawnOblig : ThreadId → Thread (BasicMem T) → IProp GF)
    (TermPost : TerminationInfo → IProp GF) (tid : ThreadId) {Ms : CoPset}
    (self : Thread (BasicMem T)) (env : GlobalEnv (BasicMem T))
    (fnName : FnName) (fn : Function) (ty : Ty) :
    fn_init_res T env (fnName, fn) ⊢
      WPi (embedLangStep tid (self.evalValueLang env (.Constant (.FnPointer fnName) ty)).run) @>
        langH T SpawnOblig TermPost; Ms
        {{ res, ∃ fnPtr id,
          ⌜env.fn_ptrs.get fnName = some fnPtr ∧ fnPtr.provenance = some (id, ()) ∧
            0 < fnPtr.addr ∧
            SpecInt.inBounds fnPtr.addr .Unsigned (Target.ptrSize T) = true ∧
            res = ((.Ptr (fnPtr.widen none), ty), self)⌝ ∗
          alloc_info (T := T) id .Function fnPtr.addr Size.ZERO Align.ONE ∗
          alloc_alive (T := T) id .Function Size.ZERO (.own 1) }} := by
  unfold fn_init_res
  iintro ⟨%fnPtr, %id, ⟨%hget, %hprov, %hpos, %hinb⟩, Hinfo, Halive⟩
  rw [evalValueLang_constant_fn self env fnName ty fnPtr hget, embedLangStep_pure]
  iapply wpi_pure
  iexists fnPtr, id
  isplitr [Hinfo Halive]; · ipureintro; exact ⟨hget, hprov, hpos, hinb, rfl⟩
  isplitl [Hinfo]; · iexact Hinfo
  · iexact Halive

/-- Evaluating `Constant.GlobalPointer rel` in general wrapping form. -/
theorem iwp_evalValue_constant_globalPointer_wrapping {T : Type} [Target T]
    {hlc : HasLC} {GF : BundledGFunctors}
    [InvGS_gen hlc GF] [BasicMemGS T GF] [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF]
    (SpawnOblig : ThreadId → Thread (BasicMem T) → IProp GF)
    (TermPost : TerminationInfo → IProp GF) (tid : ThreadId) {Ms : CoPset}
    (self : Thread (BasicMem T)) (env : GlobalEnv (BasicMem T))
    (rel : Relocation) (ty : Ty) (basePtr : ThinPointer (BasicProvenance Unit))
    (hptr : env.global_ptrs.get rel.name = some basePtr) :
    (emp : IProp GF) ⊢
      WPi (embedLangStep tid (self.evalValueLang env (.Constant (.GlobalPointer rel) ty)).run) @>
        langH T SpawnOblig TermPost; Ms
        {{ res, ⌜res = ((.Ptr ((basePtr.wrappingOffset T rel.offset.bytes).widen none), ty), self)⌝ }} := by
  rw [evalValueLang_constant_global self env rel ty basePtr hptr, embedLangStep_pure]
  iintro _; iapply wpi_pure; ipureintro; rfl

/-- Evaluating `Constant.GlobalPointer rel` with an explicit in-bounds offset, eliminating wrapping. -/
theorem iwp_evalValue_constant_globalPointer {T : Type} [Target T]
    {hlc : HasLC} {GF : BundledGFunctors}
    [InvGS_gen hlc GF] [BasicMemGS T GF] [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF]
    (SpawnOblig : ThreadId → Thread (BasicMem T) → IProp GF)
    (TermPost : TerminationInfo → IProp GF) (tid : ThreadId) {Ms : CoPset}
    (self : Thread (BasicMem T)) (env : GlobalEnv (BasicMem T))
    (rel : Relocation) (ty : Ty) (basePtr : ThinPointer (BasicProvenance Unit))
    (hptr : env.global_ptrs.get rel.name = some basePtr)
    (hinb : SpecInt.inBounds (basePtr.addr + rel.offset.bytes) .Unsigned (Target.ptrSize T) = true) :
    (emp : IProp GF) ⊢
      WPi (embedLangStep tid (self.evalValueLang env (.Constant (.GlobalPointer rel) ty)).run) @>
        langH T SpawnOblig TermPost; Ms
        {{ fun res =>
          let ptr' : ThinPointer (BasicProvenance Unit) :=
            { addr := basePtr.addr + rel.offset.bytes, provenance := basePtr.provenance }
          iprop(⌜res = ((.Ptr (ptr'.widen none), ty), self)⌝) }} := by
  iintro Hemp
  have hwrap := thinPointer_wrappingOffset_eq_add T basePtr rel.offset.bytes hinb
  ihave Hwp := iwp_evalValue_constant_globalPointer_wrapping SpawnOblig TermPost tid (Ms := Ms)
    self env rel ty basePtr hptr $$ Hemp
  iapply wpi_wand $$ Hwp
  iintro %res %hres
  ipureintro
  rw [hres, hwrap]

/-- Evaluating `Constant.GlobalPointer rel` using `global_init_res` and proving the relocation
offset is in-bounds of the global allocation and target pointer range. -/
theorem iwp_evalValue_constant_globalPointer_init {T : Type} [Target T]
    {hlc : HasLC} {GF : BundledGFunctors}
    [InvGS_gen hlc GF] [BasicMemGS T GF] [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF]
    (SpawnOblig : ThreadId → Thread (BasicMem T) → IProp GF)
    (TermPost : TerminationInfo → IProp GF) (tid : ThreadId) {Ms : CoPset}
    (self : Thread (BasicMem T)) (env : GlobalEnv (BasicMem T))
    (rel : Relocation) (g : Global) (ty : Ty)
    (hrel_le : rel.offset ≤ ⟨g.bytes.length⟩) :
    global_init_res T env (rel.name, g) ⊢
      WPi (embedLangStep tid (self.evalValueLang env (.Constant (.GlobalPointer rel) ty)).run) @>
        langH T SpawnOblig TermPost; Ms
        {{ res, ∃ basePtr id bs,
          ⌜env.global_ptrs.get rel.name = some basePtr ∧
            basePtr.provenance = some (id, ()) ∧
            0 < basePtr.addr ∧
            g.align.isAligned basePtr.addr = true ∧
            SpecInt.inBounds (basePtr.addr + g.bytes.length) .Unsigned (Target.ptrSize T) = true ∧
            SpecInt.inBounds (basePtr.addr + rel.offset.bytes) .Unsigned (Target.ptrSize T) = true ∧
            initGlobalBytes T env.global_ptrs g = .ret bs ∧
            res = ((.Ptr (({ addr := basePtr.addr + rel.offset.bytes, provenance := basePtr.provenance } :
              ThinPointer (BasicProvenance Unit)).widen none), ty), self)⌝ ∗
          alloc_info (T := T) id .Global basePtr.addr ⟨g.bytes.length⟩ g.align ∗
          alloc_alive (T := T) id .Global ⟨g.bytes.length⟩ (.own 1) ∗
          alloc_slice_pts (T := T) id ⟨0⟩ (.own 1) bs }} := by
  unfold global_init_res
  iintro ⟨%basePtr, %id, %bs, ⟨%hget, %hprov, %hpos, %hal, %hinb_end, %hinit⟩, Hinfo, Halive, Hslice⟩
  dsimp only at hget hprov hpos hal hinb_end hinit
  have hrel_nn : 0 ≤ rel.offset.bytes := Int.natCast_nonneg _
  have hrel_le_int : rel.offset.bytes ≤ (g.bytes.length : Int) := by
    change (rel.offset.raw : Int) ≤ (g.bytes.length : Int)
    exact Int.ofNat_le.mpr hrel_le
  have hpos_int : (0 : Int) < basePtr.addr := hpos
  have hinb_off : SpecInt.inBounds (basePtr.addr + rel.offset.bytes) .Unsigned (Target.ptrSize T) = true :=
    specInt_inBounds_unsigned_le (Int.add_nonneg (Int.le_of_lt hpos_int) hrel_nn)
      (Int.add_le_add_left hrel_le_int _) hinb_end
  rw [evalValueLang_constant_global self env rel ty basePtr hget]
  dsimp only [Memory.T]
  rw [thinPointer_wrappingOffset_eq_add T basePtr rel.offset.bytes hinb_off, embedLangStep_pure]
  iapply wpi_pure
  iexists basePtr, id, bs
  isplitr [Hinfo Halive Hslice]
  · ipureintro; exact ⟨hget, hprov, hpos, hal, hinb_end, hinb_off, hinit, rfl⟩
  isplitl [Hinfo]; · iexact Hinfo
  isplitl [Halive]; · iexact Halive
  · iexact Hslice

/-- Evaluating `Constant.PointerWithoutProvenance addr` (null and dangling integer pointers). -/
theorem iwp_evalValue_constant_ptrWithoutProvenance {T : Type} [Target T]
    {hlc : HasLC} {GF : BundledGFunctors}
    [InvGS_gen hlc GF] [BasicMemGS T GF] [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF]
    (SpawnOblig : ThreadId → Thread (BasicMem T) → IProp GF)
    (TermPost : TerminationInfo → IProp GF) (tid : ThreadId) {Ms : CoPset}
    (self : Thread (BasicMem T)) (env : GlobalEnv (BasicMem T))
    (addr : Int) (ty : Ty) :
    (emp : IProp GF) ⊢
      WPi (embedLangStep tid (self.evalValueLang env (.Constant (.PointerWithoutProvenance addr) ty)).run) @>
        langH T SpawnOblig TermPost; Ms
        {{ fun res =>
          let ptr : ThinPointer (BasicProvenance Unit) := { addr := addr, provenance := none }
          iprop(⌜res = ((.Ptr (ptr.widen none), ty), self)⌝) }} := by
  rw [evalValueLang_constant_ptrWithoutProv, embedLangStep_pure]
  iintro _; iapply wpi_pure; ipureintro; rfl

/-- Null raw pointer constant convenience corollary. -/
theorem iwp_evalValue_constant_nullPtr {T : Type} [Target T]
    {hlc : HasLC} {GF : BundledGFunctors}
    [InvGS_gen hlc GF] [BasicMemGS T GF] [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF]
    (SpawnOblig : ThreadId → Thread (BasicMem T) → IProp GF)
    (TermPost : TerminationInfo → IProp GF) (tid : ThreadId) {Ms : CoPset}
    (self : Thread (BasicMem T)) (env : GlobalEnv (BasicMem T)) (ty : Ty) :
    (emp : IProp GF) ⊢
      WPi (embedLangStep tid (self.evalValueLang env (.Constant (.PointerWithoutProvenance 0) ty)).run) @>
        langH T SpawnOblig TermPost; Ms
        {{ fun res =>
          let ptr : ThinPointer (BasicProvenance Unit) := { addr := 0, provenance := none }
          iprop(⌜res = ((.Ptr (ptr.widen none), ty), self)⌝) }} :=
  iwp_evalValue_constant_ptrWithoutProvenance SpawnOblig TermPost tid self env 0 ty

end PointerConstantsWP

section BinOpWP

private theorem intType_withOverflow_of_align {T : Type} [Target T]
    (int_ty : IntType) (al : Align)
    (hal : int_ty.align T = .ret al) :
    int_ty.withOverflow T =
      .ret (.Tuple [(Size.ZERO, .Int int_ty), (int_ty.size, .Bool)]
        ⟨int_ty.size + ⟨al.bytesNat⟩, al, none⟩ none) := by
  unfold IntType.withOverflow
  have hsb : Size.fromBytes al.bytes = some ⟨al.bytesNat⟩ := by
    unfold Size.fromBytes Align.bytes Align.bytesNat
    have hnn : ¬ (Int.ofNat (2 ^ al.log2) < 0) := Int.not_lt.mpr (Int.natCast_nonneg _)
    simp only [hnn, ↓reduceIte]
    rfl
  dsimp only
  change (Specr.ITree.bind (IntType.align T int_ty) _) = _
  rw [hal]
  simp only [Specr.ITree.bind, hsb, Option.unwrapM, Pure.pure, Specr.ITree.pure]
  rfl

/-- Relational binary operators (`Lt`, `Gt`, `Le`, `Ge`, `Eq`, `Ne`, `Cmp`) on `.Int`, `.Bool`, and `.Ptr`. -/
theorem iwp_evalValue_binOp_rel {T : Type} [Target T]
    {hlc : HasLC} {GF : BundledGFunctors}
    [InvGS_gen hlc GF] [BasicMemGS T GF] [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF]
    (SpawnOblig : ThreadId → Thread (BasicMem T) → IProp GF)
    (TermPost : TerminationInfo → IProp GF) (tid : ThreadId) {Ms : CoPset}
    (self : Thread (BasicMem T)) (env : GlobalEnv (BasicMem T))
    (rel_op : RelOp) (left right : ValueExpr)
    (Φ : (Value (BasicProvenance Unit) × Ty) × Thread (BasicMem T) → IProp GF)
    (P : IProp GF)
    (hstep : P ⊢ WPi (embedLangStep tid (self.evalValueLang env left).run) @>
      langH T SpawnOblig NoErrPost; Ms
      {{ fun ((lv, lty), th1) =>
        WPi (embedLangStep tid (th1.evalValueLang env right).run) @>
          langH T SpawnOblig NoErrPost; Ms
          {{ fun ((rv, _), th2) => iprop(∃ ord,
            ⌜(∃ int_ty l r, lty = .Int int_ty ∧ lv = .Int l ∧ rv = .Int r ∧ ord = compare l r) ∨
             (∃ l r, lty = .Bool ∧ lv = .Bool l ∧ rv = .Bool r ∧
               ord = (match l, r with
                 | false, false | true, true => .eq
                 | false, true => .lt
                 | true, false => .gt)) ∨
             (∃ ptr_ty l r, lty = .Ptr ptr_ty ∧ lv = .Ptr l ∧ rv = .Ptr r ∧
               GlobalEnv.comparePtr l r = .ret ord)⌝ ∗
            Φ (GlobalEnv.evalRelOp rel_op ord, th2)) }} }}) :
    P ⊢ WPi (embedLangStep tid (self.evalValueLang env (.BinOp (.Rel rel_op) left right)).run) @>
      langH T SpawnOblig TermPost; Ms {{ Φ }} := by
  iintro HP
  unfold Thread.evalValueLang
  iapply (wpi_lang_noErr_bind SpawnOblig TermPost tid Ms Ms Ms)
  ihave H1 := hstep $$ HP
  iapply wpi_wand $$ H1
  iintro %res1 Hright
  rcases res1 with ⟨⟨lv, lty⟩, th1⟩
  iapply (wpi_lang_noErr_bind SpawnOblig TermPost tid Ms Ms Ms)
  iapply wpi_wand $$ Hright
  iintro %res2 ⟨%ord, %hord, HΦ⟩
  rcases res2 with ⟨⟨rv, rty⟩, th2⟩
  rcases hord with ⟨int_ty, l, r, rfl, rfl, rfl, rfl⟩ |
      ⟨l, r, rfl, rfl, rfl, rfl⟩ |
      ⟨ptr_ty, l, r, rfl, rfl, rfl, hcmp⟩
  · dsimp only
    rw [evalBinOpLang_rel_int env rel_op l r int_ty rty, pure_bind, embedLangStep_pure]
    iapply wpi_pure; iexact HΦ
  · dsimp only
    have hev : env.evalBinOpLang (.Rel rel_op) (.Bool l, .Bool) (.Bool r, rty) =
        pure (GlobalEnv.evalRelOp rel_op (match l, r with
          | false, false | true, true => .eq
          | false, true => .lt
          | true, false => .gt)) := rfl
    rw [hev, pure_bind, embedLangStep_pure]
    iapply wpi_pure; iexact HΦ
  · dsimp only
    have hev : env.evalBinOpLang (.Rel rel_op) (.Ptr l, .Ptr ptr_ty) (.Ptr r, rty) =
        pure (GlobalEnv.evalRelOp rel_op ord) := by
      unfold GlobalEnv.evalBinOpLang
      have h1 : (liftM (GlobalEnv.comparePtr l r) : LangStepM (BasicMem T) Ordering) = pure ord := by
        change Specr.ITree.liftPanic (Functor.map Except.ok (GlobalEnv.comparePtr l r)) = _
        rw [hcmp]; rfl
      dsimp only
      rw [h1, pure_bind]
    rw [hev, pure_bind, embedLangStep_pure]
    iapply wpi_pure; iexact HΦ

/-- Specialized integer relational operator WP. -/
theorem iwp_evalValue_binOp_rel_int {T : Type} [Target T]
    {hlc : HasLC} {GF : BundledGFunctors}
    [InvGS_gen hlc GF] [BasicMemGS T GF] [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF]
    (SpawnOblig : ThreadId → Thread (BasicMem T) → IProp GF)
    (TermPost : TerminationInfo → IProp GF) (tid : ThreadId) {Ms : CoPset}
    (self : Thread (BasicMem T)) (env : GlobalEnv (BasicMem T))
    (rel_op : RelOp) (left right : ValueExpr)
    (Φ : (Value (BasicProvenance Unit) × Ty) × Thread (BasicMem T) → IProp GF)
    (P : IProp GF)
    (hstep : P ⊢ WPi (embedLangStep tid (self.evalValueLang env left).run) @>
      langH T SpawnOblig NoErrPost; Ms
      {{ fun ((lv, lty), th1) =>
        WPi (embedLangStep tid (th1.evalValueLang env right).run) @>
          langH T SpawnOblig NoErrPost; Ms
          {{ fun ((rv, _), th2) => iprop(∃ int_ty l r,
            ⌜lty = .Int int_ty ∧ lv = .Int l ∧ rv = .Int r⌝ ∗
            Φ (GlobalEnv.evalRelOp rel_op (compare l r), th2)) }} }}) :
    P ⊢ WPi (embedLangStep tid (self.evalValueLang env (.BinOp (.Rel rel_op) left right)).run) @>
      langH T SpawnOblig TermPost; Ms {{ Φ }} := by
  iapply (iwp_evalValue_binOp_rel SpawnOblig TermPost tid self env rel_op left right Φ P)
  iintro HP
  ihave H1 := hstep $$ HP
  iapply wpi_wand $$ H1
  iintro %res1 Hright
  rcases res1 with ⟨⟨lv, lty⟩, th1⟩
  iapply wpi_wand $$ Hright
  iintro %res2 ⟨%int_ty, %l, %r, ⟨%hlty, %hlv, %hrv⟩, HΦ⟩
  rcases res2 with ⟨⟨rv, rty⟩, th2⟩
  iexists (compare l r)
  isplitr [HΦ]; · ipureintro; left; exact ⟨int_ty, l, r, hlty, hlv, hrv, rfl⟩
  · iexact HΦ

/-- Specialized boolean relational operator WP. -/
theorem iwp_evalValue_binOp_rel_bool {T : Type} [Target T]
    {hlc : HasLC} {GF : BundledGFunctors}
    [InvGS_gen hlc GF] [BasicMemGS T GF] [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF]
    (SpawnOblig : ThreadId → Thread (BasicMem T) → IProp GF)
    (TermPost : TerminationInfo → IProp GF) (tid : ThreadId) {Ms : CoPset}
    (self : Thread (BasicMem T)) (env : GlobalEnv (BasicMem T))
    (rel_op : RelOp) (left right : ValueExpr)
    (Φ : (Value (BasicProvenance Unit) × Ty) × Thread (BasicMem T) → IProp GF)
    (P : IProp GF)
    (hstep : P ⊢ WPi (embedLangStep tid (self.evalValueLang env left).run) @>
      langH T SpawnOblig NoErrPost; Ms
      {{ fun ((lv, lty), th1) =>
        WPi (embedLangStep tid (th1.evalValueLang env right).run) @>
          langH T SpawnOblig NoErrPost; Ms
          {{ fun ((rv, _), th2) => iprop(∃ l r,
            ⌜lty = .Bool ∧ lv = .Bool l ∧ rv = .Bool r⌝ ∗
            Φ (GlobalEnv.evalRelOp rel_op (match l, r with
              | false, false | true, true => Ordering.eq
              | false, true => Ordering.lt
              | true, false => Ordering.gt), th2)) }} }}) :
    P ⊢ WPi (embedLangStep tid (self.evalValueLang env (.BinOp (.Rel rel_op) left right)).run) @>
      langH T SpawnOblig TermPost; Ms {{ Φ }} := by
  iapply (iwp_evalValue_binOp_rel SpawnOblig TermPost tid self env rel_op left right Φ P)
  iintro HP
  ihave H1 := hstep $$ HP
  iapply wpi_wand $$ H1
  iintro %res1 Hright
  rcases res1 with ⟨⟨lv, lty⟩, th1⟩
  iapply wpi_wand $$ Hright
  iintro %res2 ⟨%l, %r, ⟨%hlty, %hlv, %hrv⟩, HΦ⟩
  rcases res2 with ⟨⟨rv, rty⟩, th2⟩
  cases l <;> cases r
  · iexists .eq; isplitr [HΦ]; · ipureintro; right; left; exact ⟨false, false, hlty, hlv, hrv, rfl⟩
    · iexact HΦ
  · iexists .lt; isplitr [HΦ]; · ipureintro; right; left; exact ⟨false, true, hlty, hlv, hrv, rfl⟩
    · iexact HΦ
  · iexists .gt; isplitr [HΦ]; · ipureintro; right; left; exact ⟨true, false, hlty, hlv, hrv, rfl⟩
    · iexact HΦ
  · iexists .eq; isplitr [HΦ]; · ipureintro; right; left; exact ⟨true, true, hlty, hlv, hrv, rfl⟩
    · iexact HΦ

/-- Specialized pointer relational operator WP (thin or wide pointers with matching metadata). -/
theorem iwp_evalValue_binOp_rel_ptr {T : Type} [Target T]
    {hlc : HasLC} {GF : BundledGFunctors}
    [InvGS_gen hlc GF] [BasicMemGS T GF] [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF]
    (SpawnOblig : ThreadId → Thread (BasicMem T) → IProp GF)
    (TermPost : TerminationInfo → IProp GF) (tid : ThreadId) {Ms : CoPset}
    (self : Thread (BasicMem T)) (env : GlobalEnv (BasicMem T))
    (rel_op : RelOp) (left right : ValueExpr)
    (Φ : (Value (BasicProvenance Unit) × Ty) × Thread (BasicMem T) → IProp GF)
    (P : IProp GF)
    (hstep : P ⊢ WPi (embedLangStep tid (self.evalValueLang env left).run) @>
      langH T SpawnOblig NoErrPost; Ms
      {{ fun ((lv, lty), th1) =>
        WPi (embedLangStep tid (th1.evalValueLang env right).run) @>
          langH T SpawnOblig NoErrPost; Ms
          {{ fun ((rv, _), th2) => iprop(∃ ptr_ty l r ord,
            ⌜lty = .Ptr ptr_ty ∧ lv = .Ptr l ∧ rv = .Ptr r ∧
              GlobalEnv.comparePtr l r = .ret ord⌝ ∗
            Φ (GlobalEnv.evalRelOp rel_op ord, th2)) }} }}) :
    P ⊢ WPi (embedLangStep tid (self.evalValueLang env (.BinOp (.Rel rel_op) left right)).run) @>
      langH T SpawnOblig TermPost; Ms {{ Φ }} := by
  iapply (iwp_evalValue_binOp_rel SpawnOblig TermPost tid self env rel_op left right Φ P)
  iintro HP
  ihave H1 := hstep $$ HP
  iapply wpi_wand $$ H1
  iintro %res1 Hright
  rcases res1 with ⟨⟨lv, lty⟩, th1⟩
  iapply wpi_wand $$ Hright
  iintro %res2 ⟨%ptr_ty, %l, %r, %ord, ⟨%hlty, %hlv, %hrv, %hcmp⟩, HΦ⟩
  rcases res2 with ⟨⟨rv, rty⟩, th2⟩
  iexists ord
  isplitr [HΦ]; · ipureintro; right; right; exact ⟨ptr_ty, l, r, hlty, hlv, hrv, hcmp⟩
  · iexact HΦ

/-- Specialized thin-pointer relational operator WP. -/
theorem iwp_evalValue_binOp_rel_thinPtr {T : Type} [Target T]
    {hlc : HasLC} {GF : BundledGFunctors}
    [InvGS_gen hlc GF] [BasicMemGS T GF] [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF]
    (SpawnOblig : ThreadId → Thread (BasicMem T) → IProp GF)
    (TermPost : TerminationInfo → IProp GF) (tid : ThreadId) {Ms : CoPset}
    (self : Thread (BasicMem T)) (env : GlobalEnv (BasicMem T))
    (rel_op : RelOp) (left right : ValueExpr)
    (Φ : (Value (BasicProvenance Unit) × Ty) × Thread (BasicMem T) → IProp GF)
    (P : IProp GF)
    (hstep : P ⊢ WPi (embedLangStep tid (self.evalValueLang env left).run) @>
      langH T SpawnOblig NoErrPost; Ms
      {{ fun ((lv, lty), th1) =>
        WPi (embedLangStep tid (th1.evalValueLang env right).run) @>
          langH T SpawnOblig NoErrPost; Ms
          {{ fun ((rv, _), th2) => iprop(∃ ptr_ty l r,
            ⌜lty = .Ptr ptr_ty ∧
              lv = .Ptr (ThinPointer.widen l none) ∧
              rv = .Ptr (ThinPointer.widen r none)⌝ ∗
            Φ (GlobalEnv.evalRelOp rel_op (compare (ThinPointer.addr l) (ThinPointer.addr r)), th2)) }} }}) :
    P ⊢ WPi (embedLangStep tid (self.evalValueLang env (.BinOp (.Rel rel_op) left right)).run) @>
      langH T SpawnOblig TermPost; Ms {{ Φ }} := by
  iapply (iwp_evalValue_binOp_rel_ptr SpawnOblig TermPost tid self env rel_op left right Φ P)
  iintro HP
  ihave H1 := hstep $$ HP
  iapply wpi_wand $$ H1
  iintro %res1 Hright
  rcases res1 with ⟨⟨lv, lty⟩, th1⟩
  iapply wpi_wand $$ Hright
  iintro %res2 ⟨%ptr_ty, %l, %r, ⟨%hlty, %hlv, %hrv⟩, HΦ⟩
  rcases res2 with ⟨⟨rv, rty⟩, th2⟩
  iexists ptr_ty, (l.widen none), (r.widen none), (compare l.addr r.addr)
  have hcmp : GlobalEnv.comparePtr (l.widen none) (r.widen none) = .ret (compare l.addr r.addr) := by
    unfold GlobalEnv.comparePtr ThinPointer.widen
    dsimp only [Pure.pure, Specr.ITree.pure]
    simp only [bind, Specr.ITree.bind]
    cases compare l.addr r.addr <;> rfl
  isplitr [HΦ]; · ipureintro; exact ⟨hlty, hlv, hrv, hcmp⟩
  · iexact HΦ

/-- Specialized wide slice-pointer (`ElementCount`) relational operator WP. -/
theorem iwp_evalValue_binOp_rel_slicePtr {T : Type} [Target T]
    {hlc : HasLC} {GF : BundledGFunctors}
    [InvGS_gen hlc GF] [BasicMemGS T GF] [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF]
    (SpawnOblig : ThreadId → Thread (BasicMem T) → IProp GF)
    (TermPost : TerminationInfo → IProp GF) (tid : ThreadId) {Ms : CoPset}
    (self : Thread (BasicMem T)) (env : GlobalEnv (BasicMem T))
    (rel_op : RelOp) (left right : ValueExpr)
    (Φ : (Value (BasicProvenance Unit) × Ty) × Thread (BasicMem T) → IProp GF)
    (P : IProp GF)
    (hstep : P ⊢ WPi (embedLangStep tid (self.evalValueLang env left).run) @>
      langH T SpawnOblig NoErrPost; Ms
      {{ fun ((lv, lty), th1) =>
        WPi (embedLangStep tid (th1.evalValueLang env right).run) @>
          langH T SpawnOblig NoErrPost; Ms
          {{ fun ((rv, _), th2) => iprop(∃ ptr_ty lt rt lc rc,
            ⌜lty = .Ptr ptr_ty ∧
              lv = .Ptr (ThinPointer.widen lt (some (.ElementCount lc))) ∧
              rv = .Ptr (ThinPointer.widen rt (some (.ElementCount rc)))⌝ ∗
            let thin_cmp := compare (ThinPointer.addr lt) (ThinPointer.addr rt)
            let ord := if thin_cmp != .eq then thin_cmp else compare lc rc
            Φ (GlobalEnv.evalRelOp rel_op ord, th2)) }} }}) :
    P ⊢ WPi (embedLangStep tid (self.evalValueLang env (.BinOp (.Rel rel_op) left right)).run) @>
      langH T SpawnOblig TermPost; Ms {{ Φ }} := by
  iapply (iwp_evalValue_binOp_rel_ptr SpawnOblig TermPost tid self env rel_op left right Φ P)
  iintro HP
  ihave H1 := hstep $$ HP
  iapply wpi_wand $$ H1
  iintro %res1 Hright
  rcases res1 with ⟨⟨lv, lty⟩, th1⟩
  iapply wpi_wand $$ Hright
  iintro %res2 ⟨%ptr_ty, %lt, %rt, %lc, %rc, ⟨%hlty, %hlv, %hrv⟩, HΦ⟩
  rcases res2 with ⟨⟨rv, rty⟩, th2⟩
  let thin_cmp := compare lt.addr rt.addr
  let ord := if thin_cmp != .eq then thin_cmp else compare lc rc
  iexists ptr_ty, (lt.widen (some (.ElementCount lc))), (rt.widen (some (.ElementCount rc))), ord
  have hcmp : GlobalEnv.comparePtr (lt.widen (some (.ElementCount lc)))
      (rt.widen (some (.ElementCount rc))) = .ret ord := by
    unfold GlobalEnv.comparePtr ThinPointer.widen
    rfl
  isplitr [HΦ]; · ipureintro; exact ⟨hlty, hlv, hrv, hcmp⟩
  · iexact HΦ

/-- Checked/overflowing integer binary operator (`Add`, `Sub`, `Mul`), returning
`(.Tuple [.Int res, .Bool overflow], ty)` where `ty = int_ty.withOverflow T`. -/
theorem iwp_evalValue_binOp_intWithOverflow {T : Type} [Target T]
    {hlc : HasLC} {GF : BundledGFunctors}
    [InvGS_gen hlc GF] [BasicMemGS T GF] [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF]
    (SpawnOblig : ThreadId → Thread (BasicMem T) → IProp GF)
    (TermPost : TerminationInfo → IProp GF) (tid : ThreadId) {Ms : CoPset}
    (self : Thread (BasicMem T)) (env : GlobalEnv (BasicMem T))
    (op : IntBinOpWithOverflow) (left right : ValueExpr)
    (Φ : (Value (BasicProvenance Unit) × Ty) × Thread (BasicMem T) → IProp GF)
    (P : IProp GF)
    (hstep : P ⊢ WPi (embedLangStep tid (self.evalValueLang env left).run) @>
      langH T SpawnOblig NoErrPost; Ms
      {{ fun ((lv, lty), th1) =>
        WPi (embedLangStep tid (th1.evalValueLang env right).run) @>
          langH T SpawnOblig NoErrPost; Ms
          {{ fun ((rv, _), th2) => iprop(∃ l r int_ty ty,
            ⌜lv = .Int l ∧ lty = .Int int_ty ∧ rv = .Int r ∧
              int_ty.withOverflow T = .ret ty⌝ ∗
            let raw := match op with
              | .Add => l + r
              | .Sub => l - r
              | .Mul => l * r
            let overflow := !int_ty.canRepresent raw
            let res := int_ty.bringInBounds raw
            Φ ((.Tuple [.Int res, .Bool overflow], ty), th2)) }} }}) :
    P ⊢ WPi (embedLangStep tid (self.evalValueLang env (.BinOp (.IntWithOverflow op) left right)).run) @>
      langH T SpawnOblig TermPost; Ms {{ Φ }} := by
  iintro HP
  unfold Thread.evalValueLang
  iapply (wpi_lang_noErr_bind SpawnOblig TermPost tid Ms Ms Ms)
  ihave H1 := hstep $$ HP
  iapply wpi_wand $$ H1
  iintro %res1 Hright
  rcases res1 with ⟨⟨lv, lty⟩, th1⟩
  iapply (wpi_lang_noErr_bind SpawnOblig TermPost tid Ms Ms Ms)
  iapply wpi_wand $$ Hright
  iintro %res2 ⟨%l, %r, %int_ty, %ty, ⟨%hlv, %hlty, %hrv, %hty⟩, HΦ⟩
  rcases res2 with ⟨⟨rv, rty⟩, th2⟩
  subst hlv hlty hrv
  have hev : env.evalBinOpLang (.IntWithOverflow op) (.Int l, .Int int_ty) (.Int r, rty) =
      pure (let raw := match op with | .Add => l + r | .Sub => l - r | .Mul => l * r
            (.Tuple [.Int (int_ty.bringInBounds raw), .Bool (!int_ty.canRepresent raw)], ty)) := by
    unfold GlobalEnv.evalBinOpLang
    have h1 : (liftM (int_ty.withOverflow (Memory.T (BasicMem T))) : LangStepM (BasicMem T) Ty) = pure ty := by
      change Specr.ITree.liftPanic (Functor.map Except.ok (int_ty.withOverflow T)) = _
      rw [hty]; rfl
    dsimp only
    rw [h1, pure_bind]
    cases op <;> rfl
  dsimp only
  rw [hev, pure_bind, embedLangStep_pure]
  iapply wpi_pure
  cases op <;> iexact HΦ

/-- Wrapping pointer offset (`BinOp.PtrOffset false`): pure modular address arithmetic
with no allocation liveness (`ptr_inbounds_alive`) required. -/
theorem iwp_evalValue_ptrOffset_wrapping {T : Type} [Target T]
    {hlc : HasLC} {GF : BundledGFunctors}
    [InvGS_gen hlc GF] [BasicMemGS T GF] [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF]
    (SpawnOblig : ThreadId → Thread (BasicMem T) → IProp GF)
    (TermPost : TerminationInfo → IProp GF) (tid : ThreadId) {Ms : CoPset}
    (self : Thread (BasicMem T)) (env : GlobalEnv (BasicMem T))
    (left right : ValueExpr)
    (Φ : (Value (BasicProvenance Unit) × Ty) × Thread (BasicMem T) → IProp GF)
    (P : IProp GF)
    (hstep : P ⊢ WPi (embedLangStep tid (self.evalValueLang env left).run) @>
      langH T SpawnOblig NoErrPost; Ms
      {{ fun ((lv, lty), th1) =>
        WPi (embedLangStep tid (th1.evalValueLang env right).run) @>
          langH T SpawnOblig NoErrPost; Ms
          {{ fun ((rv, _), th2) => iprop(∃ ptr off,
            ⌜lv = .Ptr (ThinPointer.widen ptr none) ∧ rv = .Int off⌝ ∗
            Φ ((.Ptr (ThinPointer.widen (ThinPointer.wrappingOffset T ptr off) none), lty), th2)) }} }}) :
    P ⊢ WPi (embedLangStep tid (self.evalValueLang env (.BinOp (.PtrOffset false) left right)).run) @>
      langH T SpawnOblig TermPost; Ms {{ Φ }} := by
  iintro HP
  unfold Thread.evalValueLang
  iapply (wpi_lang_noErr_bind SpawnOblig TermPost tid Ms Ms Ms)
  ihave H1 := hstep $$ HP
  iapply wpi_wand $$ H1
  iintro %res1 Hright
  rcases res1 with ⟨⟨lv, lty⟩, th1⟩
  iapply (wpi_lang_noErr_bind SpawnOblig TermPost tid Ms Ms Ms)
  iapply wpi_wand $$ Hright
  iintro %res2 ⟨%ptr, %off, ⟨%hlv, %hrv⟩, HΦ⟩
  rcases res2 with ⟨⟨rv, rty⟩, th2⟩
  subst hlv hrv
  dsimp only
  rw [evalBinOpLang_ptrOffset_wrapping env ptr off lty rty, pure_bind, embedLangStep_pure]
  dsimp only [GlobalEnv.ptrOffsetWrapping, Memory.T]
  iapply wpi_pure; iexact HΦ

/-- Helper WP for `signedDereferenceableLang` backed by `ptr_inbounds_alive`. -/
theorem iwp_signedDereferenceableLang {T : Type} [Target T]
    {hlc : HasLC} {GF : BundledGFunctors}
    [InvGS_gen hlc GF] [BasicMemGS T GF] [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF]
    (SpawnOblig : ThreadId → Thread (BasicMem T) → IProp GF)
    (TermPost : TerminationInfo → IProp GF) (tid : ThreadId) {Ms : CoPset}
    (ptr : ThinPointer (BasicProvenance Unit)) (offset : Int) (dq : DFrac) :
    ptr_inbounds_alive T ptr offset dq ⊢
      WPi (embedLangStep tid (signedDereferenceableLang (M := BasicMem T) ptr offset).run) @>
        langH T SpawnOblig TermPost; Ms
        {{ fun () => ptr_inbounds_alive T ptr offset dq }} := by
  iintro Halive
  by_cases hz : offset = 0
  · subst hz
    have hgt : ¬ ((0 : Int) > 0) := by omega
    have hsz : Size.fromBytes 0 = some ⟨0⟩ := by simp [Size.fromBytes]
    have hrun : (signedDereferenceableLang (M := BasicMem T) ptr 0).run =
        (triggerMem (.dereferenceable { addr := ptr.addr + 0, provenance := ptr.provenance } ⟨0⟩) :
          LangStepM (BasicMem T) Unit).run := by
      unfold signedDereferenceableLang
      simp [hgt, Option.unwrapM, hsz]
    rw [hrun, embedLangStep_triggerMem]
    iapply (wpi_mem_dereferenceable_zero (T := T) (H := langH T SpawnOblig TermPost)
      Ms Ms { addr := ptr.addr + 0, provenance := ptr.provenance } ⟨0⟩ rfl)
    imodintro
    iexact Halive
  · unfold ptr_inbounds_alive; simp only [hz, ↓reduceIte]
    icases Halive with ⟨%id, %kind, %base_addr, %alloc_sz, %alloc_al, ⟨%hprov, %hge, %hle⟩, #Hinfo, Halive⟩
    by_cases hpos : offset > 0
    · have hsz : Size.fromBytes offset = some ⟨offset.toNat⟩ := by simp [Size.fromBytes]; omega
      have hnz : (⟨offset.toNat⟩ : Size).isZero = false := by simp [Size.isZero]; omega
      have hrun : (signedDereferenceableLang (M := BasicMem T) ptr offset).run =
          (triggerMem (.dereferenceable ptr ⟨offset.toNat⟩) : LangStepM (BasicMem T) Unit).run := by
        unfold signedDereferenceableLang
        simp [hpos, Option.unwrapM, hsz]
      rw [hrun, embedLangStep_triggerMem]
      have hlen_pos : (⟨offset.toNat⟩ : Size).bytes = (offset.natAbs : Int) := by
        simp only [Size.bytes, Int.ofNat_natAbs_of_nonneg (by omega : 0 ≤ offset)]
        exact Int.toNat_of_nonneg (by omega : 0 ≤ offset)
      iapply (wpi_mem_dereferenceable_alive (T := T) (H := langH T SpawnOblig TermPost)
        Ms Ms ptr ⟨offset.toNat⟩ id kind base_addr alloc_sz alloc_al dq hnz hprov
        (by simpa [hpos] using hge) (by rw [hlen_pos]; simpa [hpos] using hle)) $$ Hinfo Halive
      iintro Halive'
      imodintro
      iexists id, kind, base_addr, alloc_sz, alloc_al
      isplitr [Halive']; · ipureintro; exact ⟨hprov, hge, hle⟩
      isplitr; · iexact Hinfo
      · iexact Halive'
    · have hneg : offset < 0 := by omega
      have hsz : Size.fromBytes (-offset) = some ⟨(-offset).toNat⟩ := by simp [Size.fromBytes]; omega
      have hnz : (⟨(-offset).toNat⟩ : Size).isZero = false := by simp [Size.isZero]; omega
      have hrun : (signedDereferenceableLang (M := BasicMem T) ptr offset).run =
          (triggerMem (.dereferenceable { addr := ptr.addr + offset, provenance := ptr.provenance }
            ⟨(-offset).toNat⟩) : LangStepM (BasicMem T) Unit).run := by
        unfold signedDereferenceableLang
        simp [hpos, Option.unwrapM, hsz]
      rw [hrun, embedLangStep_triggerMem]
      have hlen_neg : (⟨(-offset).toNat⟩ : Size).bytes = (offset.natAbs : Int) := by
        simp only [Size.bytes, Int.ofNat_natAbs_of_nonpos (by omega : offset ≤ 0)]
        exact Int.toNat_of_nonneg (by omega : 0 ≤ -offset)
      iapply (wpi_mem_dereferenceable_alive (T := T) (H := langH T SpawnOblig TermPost)
        Ms Ms { addr := ptr.addr + offset, provenance := ptr.provenance } ⟨(-offset).toNat⟩
        id kind base_addr alloc_sz alloc_al dq hnz hprov
        (by simpa [hpos] using hge) (by rw [hlen_neg]; simpa [hpos] using hle)) $$ Hinfo Halive
      iintro Halive'
      imodintro
      iexists id, kind, base_addr, alloc_sz, alloc_al
      isplitr [Halive']; · ipureintro; exact ⟨hprov, hge, hle⟩
      isplitr; · iexact Hinfo
      · iexact Halive'

/-- Symmetric flip of `ptr_inbounds_alive` between `rightPtr` (offset `leftPtr.addr - rightPtr.addr`)
and `leftPtr` (offset `-(leftPtr.addr - rightPtr.addr)`), used by `PtrOffsetFrom`. -/
private theorem int_neg_sub_begin_eq (a b : Int) :
    (if -(a - b) > 0 then a else a + -(a - b)) =
      (if a - b > 0 then b else b + (a - b)) := by
  split <;> split <;> omega

/-- Symmetric flip of `ptr_inbounds_alive` between `rightPtr` (offset `leftPtr.addr - rightPtr.addr`)
and `leftPtr` (offset `-(leftPtr.addr - rightPtr.addr)`), used by `PtrOffsetFrom`. -/
theorem ptr_inbounds_alive_flip (T : Type) [Target T] {GF : BundledGFunctors} [BasicMemGS T GF]
    (leftPtr rightPtr : ThinPointer (BasicProvenance Unit)) (dq : DFrac)
    (hprov : leftPtr.addr = rightPtr.addr ∨ leftPtr.provenance = rightPtr.provenance) :
    ptr_inbounds_alive T rightPtr (leftPtr.addr - rightPtr.addr) dq ⊢@{IProp GF}
      ptr_inbounds_alive T leftPtr (-(leftPtr.addr - rightPtr.addr)) dq := by
  rcases leftPtr with ⟨laddr, lprov⟩
  rcases rightPtr with ⟨raddr, rprov⟩
  dsimp only at hprov ⊢
  by_cases hz : laddr - raddr = 0
  · have hnz : -(laddr - raddr) = 0 := Int.neg_eq_zero.mpr hz
    unfold ptr_inbounds_alive
    simp only [hz, ↓reduceIte]
    exact .rfl
  · have hne : (laddr : Int) ≠ raddr := fun h => hz (Int.sub_eq_zero.mpr h)
    have hpeq : lprov = rprov := hprov.resolve_left hne
    have hnz : -(laddr - raddr) ≠ 0 := fun h => hz (Int.neg_eq_zero.mp h)
    unfold ptr_inbounds_alive
    simp only [hz, hnz, ↓reduceIte]
    iintro ⟨%id, %kind, %base_addr, %alloc_sz, %alloc_al, ⟨%hpr, %hge, %hle⟩, #Hinfo, Halive⟩
    iexists id, kind, base_addr, alloc_sz, alloc_al
    have hbegin := int_neg_sub_begin_eq laddr raddr
    have hlen : (-((laddr : Int) - raddr)).natAbs = ((laddr : Int) - raddr).natAbs :=
      Int.natAbs_neg _
    isplitr [Halive]
    · ipureintro
      refine ⟨hpeq.trans hpr, ?_, ?_⟩
      · rw [hbegin]; exact hge
      · rw [hbegin, hlen]; exact hle
    isplitr; · iexact Hinfo
    · iexact Halive

/-- Pointer difference `BinOp.PtrOffsetFrom inbounds nonneg`, covering both wrapping
(`inbounds = false`) and in-bounds (`inbounds = true`, via `signedDereferenceable` /
`ptr_inbounds_alive`), as well as the `nonneg` side condition. -/
theorem iwp_evalValue_ptrOffsetFrom {T : Type} [Target T]
    {hlc : HasLC} {GF : BundledGFunctors}
    [InvGS_gen hlc GF] [BasicMemGS T GF] [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF]
    (SpawnOblig : ThreadId → Thread (BasicMem T) → IProp GF)
    (TermPost : TerminationInfo → IProp GF) (tid : ThreadId) {Ms : CoPset}
    (self : Thread (BasicMem T)) (env : GlobalEnv (BasicMem T))
    (inbounds nonneg : Bool) (left right : ValueExpr)
    (Φ : (Value (BasicProvenance Unit) × Ty) × Thread (BasicMem T) → IProp GF)
    (P : IProp GF)
    (hstep : P ⊢ WPi (embedLangStep tid (self.evalValueLang env left).run) @>
      langH T SpawnOblig NoErrPost; Ms
      {{ fun ((lv, _), th1) =>
        WPi (embedLangStep tid (th1.evalValueLang env right).run) @>
          langH T SpawnOblig NoErrPost; Ms
          {{ fun ((rv, _), th2) => iprop(∃ leftPtr rightPtr dq,
            ⌜lv = .Ptr (ThinPointer.widen leftPtr none) ∧
              rv = .Ptr (ThinPointer.widen rightPtr none) ∧
              (nonneg = true →
                0 ≤ (if inbounds then ThinPointer.addr leftPtr - ThinPointer.addr rightPtr
                     else SpecInt.bringInBounds (ThinPointer.addr leftPtr - ThinPointer.addr rightPtr)
                       .Signed (Target.ptrSize T))) ∧
              (inbounds = true → ThinPointer.addr leftPtr = ThinPointer.addr rightPtr ∨
                ThinPointer.provenance leftPtr = ThinPointer.provenance rightPtr)⌝ ∗
            (if inbounds then ptr_inbounds_alive T rightPtr (ThinPointer.addr leftPtr - ThinPointer.addr rightPtr) dq else emp) ∗
            ((if inbounds then ptr_inbounds_alive T rightPtr (ThinPointer.addr leftPtr - ThinPointer.addr rightPtr) dq else emp) -∗
              let distance :=
                if inbounds then ThinPointer.addr leftPtr - ThinPointer.addr rightPtr
                else SpecInt.bringInBounds (ThinPointer.addr leftPtr - ThinPointer.addr rightPtr) .Signed (Target.ptrSize T)
              Φ ((.Int distance, .Int { signed := .Signed, size := Target.ptrSize T }), th2))) }} }}) :
    P ⊢ WPi (embedLangStep tid (self.evalValueLang env (.BinOp (.PtrOffsetFrom inbounds nonneg) left right)).run) @>
      langH T SpawnOblig TermPost; Ms {{ Φ }} := by
  iintro HP
  unfold Thread.evalValueLang
  iapply (wpi_lang_noErr_bind SpawnOblig TermPost tid Ms Ms Ms)
  ihave H1 := hstep $$ HP
  iapply wpi_wand $$ H1
  iintro %res1 Hright
  rcases res1 with ⟨⟨lv, lty⟩, th1⟩
  iapply (wpi_lang_noErr_bind SpawnOblig TermPost tid Ms Ms Ms)
  iapply wpi_wand $$ Hright
  iintro %res2 ⟨%leftPtr, %rightPtr, %dq, ⟨%hlv, %hrv, %hnn, %hprov⟩, Hres, Hwand⟩
  rcases res2 with ⟨⟨rv, rty⟩, th2⟩
  subst hlv hrv
  dsimp only
  cases inbounds
  · simp only [Bool.false_eq_true, ↓reduceIte] at hnn
    let raw_distance := leftPtr.addr - rightPtr.addr
    let distance := SpecInt.bringInBounds raw_distance .Signed (Target.ptrSize T)
    have hnonneg_cond : (nonneg && decide (distance < 0)) = false := by
      cases nonneg
      · rfl
      · have hlt : ¬ (distance < 0) := Int.not_lt.mpr (hnn rfl)
        simp [hlt]
    have hev : env.evalBinOpLang (.PtrOffsetFrom false nonneg)
        (.Ptr (leftPtr.widen none), lty) (.Ptr (rightPtr.widen none), rty) =
        pure (.Int distance, .Int { signed := .Signed, size := Target.ptrSize T }) := by
      unfold GlobalEnv.evalBinOpLang ThinPointer.widen
      simp only [Bool.false_eq_true, ↓reduceIte, pure_bind]
      change (if nonneg && decide (distance < 0) then _ else _) = _
      rw [hnonneg_cond]
      rfl
    rw [hev, pure_bind, embedLangStep_pure]
    iapply wpi_pure
    simp only [Bool.false_eq_true, ↓reduceIte]
    iapply Hwand $$ Hres
  · simp only [↓reduceIte] at hnn hprov
    let raw_distance := leftPtr.addr - rightPtr.addr
    have hnonneg_cond : (nonneg && decide (raw_distance < 0)) = false := by
      cases nonneg
      · rfl
      · have hlt : ¬ (raw_distance < 0) := Int.not_lt.mpr (hnn rfl)
        simp [hlt]
    have hrun_ev : env.evalBinOpLang (.PtrOffsetFrom true nonneg)
        (.Ptr (leftPtr.widen none), lty) (.Ptr (rightPtr.widen none), rty) = (do
          signedDereferenceableLang (M := BasicMem T) leftPtr (-raw_distance)
          signedDereferenceableLang (M := BasicMem T) rightPtr raw_distance
          pure (.Int raw_distance, .Int { signed := .Signed, size := Target.ptrSize T })) := by
      unfold GlobalEnv.evalBinOpLang ThinPointer.widen
      simp only [↓reduceIte, pure_bind]
      congr 1; funext _; congr 1; funext _
      change (if nonneg && decide (raw_distance < 0) then _ else _) = _
      rw [hnonneg_cond]
      rfl
    rw [hrun_ev]
    simp only [↓reduceIte]
    iapply (wpi_lang_noErr_bind SpawnOblig TermPost tid Ms Ms Ms)
    iapply (wpi_lang_noErr_bind SpawnOblig NoErrPost tid Ms Ms Ms)
    ihave Hflip := ptr_inbounds_alive_flip T leftPtr rightPtr dq (hprov trivial) $$ Hres
    ihave Hd1 := iwp_signedDereferenceableLang SpawnOblig NoErrPost tid (Ms := Ms) leftPtr (-raw_distance) dq $$ Hflip
    iapply wpi_wand $$ Hd1
    iintro %u Hleft; cases u
    have hprov_sym : rightPtr.addr = leftPtr.addr ∨ rightPtr.provenance = leftPtr.provenance := by
      rcases hprov trivial with heq | hp
      · left; exact heq.symm
      · right; exact hp.symm
    have hflip_ent : ptr_inbounds_alive T leftPtr (-raw_distance) dq ⊢@{IProp GF}
        ptr_inbounds_alive T rightPtr raw_distance dq := by
      have hflip1 : -raw_distance = rightPtr.addr - leftPtr.addr := Int.neg_sub leftPtr.addr rightPtr.addr
      have hflip2 : -(rightPtr.addr - leftPtr.addr) = raw_distance := Int.neg_sub rightPtr.addr leftPtr.addr
      rw [hflip1, ← hflip2]
      exact ptr_inbounds_alive_flip T rightPtr leftPtr dq hprov_sym
    ihave Hres' := hflip_ent $$ Hleft
    iapply (wpi_lang_noErr_bind SpawnOblig NoErrPost tid Ms Ms Ms)
    ihave Hd2 := iwp_signedDereferenceableLang SpawnOblig NoErrPost tid (Ms := Ms) rightPtr raw_distance dq $$ Hres'
    iapply wpi_wand $$ Hd2
    iintro %u Hright'; cases u
    rw [embedLangStep_pure]
    iapply wpi_pure
    rw [embedLangStep_pure]
    iapply wpi_pure
    iapply Hwand $$ Hright'

/-- Wrapping pointer difference (`BinOp.PtrOffsetFrom false nonneg`) requiring no `ptr_inbounds_alive`. -/
theorem iwp_evalValue_ptrOffsetFrom_wrapping {T : Type} [Target T]
    {hlc : HasLC} {GF : BundledGFunctors}
    [InvGS_gen hlc GF] [BasicMemGS T GF] [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF]
    (SpawnOblig : ThreadId → Thread (BasicMem T) → IProp GF)
    (TermPost : TerminationInfo → IProp GF) (tid : ThreadId) {Ms : CoPset}
    (self : Thread (BasicMem T)) (env : GlobalEnv (BasicMem T))
    (nonneg : Bool) (left right : ValueExpr)
    (Φ : (Value (BasicProvenance Unit) × Ty) × Thread (BasicMem T) → IProp GF)
    (P : IProp GF)
    (hstep : P ⊢ WPi (embedLangStep tid (self.evalValueLang env left).run) @>
      langH T SpawnOblig NoErrPost; Ms
      {{ fun ((lv, _), th1) =>
        WPi (embedLangStep tid (th1.evalValueLang env right).run) @>
          langH T SpawnOblig NoErrPost; Ms
          {{ fun ((rv, _), th2) => iprop(∃ leftPtr rightPtr,
            ⌜lv = .Ptr (ThinPointer.widen leftPtr none) ∧
              rv = .Ptr (ThinPointer.widen rightPtr none) ∧
              (nonneg = true →
                0 ≤ SpecInt.bringInBounds (ThinPointer.addr leftPtr - ThinPointer.addr rightPtr)
                  .Signed (Target.ptrSize T))⌝ ∗
            let distance := SpecInt.bringInBounds (ThinPointer.addr leftPtr - ThinPointer.addr rightPtr)
              .Signed (Target.ptrSize T)
            Φ ((.Int distance, .Int { signed := .Signed, size := Target.ptrSize T }), th2)) }} }}) :
    P ⊢ WPi (embedLangStep tid (self.evalValueLang env (.BinOp (.PtrOffsetFrom false nonneg) left right)).run) @>
      langH T SpawnOblig TermPost; Ms {{ Φ }} := by
  iapply (iwp_evalValue_ptrOffsetFrom SpawnOblig TermPost tid self env false nonneg left right Φ P)
  iintro HP
  ihave H1 := hstep $$ HP
  iapply wpi_wand $$ H1
  iintro %res1 Hright
  rcases res1 with ⟨⟨lv, lty⟩, th1⟩
  iapply wpi_wand $$ Hright
  iintro %res2 ⟨%leftPtr, %rightPtr, ⟨%hlv, %hrv, %hnn⟩, HΦ⟩
  rcases res2 with ⟨⟨rv, rty⟩, th2⟩
  iexists leftPtr, rightPtr, .discard
  isplitr [HΦ]; · ipureintro; exact ⟨hlv, hrv, hnn, fun h => Bool.noConfusion h⟩
  simp only [Bool.false_eq_true, ↓reduceIte]
  isplitr [HΦ]; · itrivial
  iintro _; iexact HΦ

/-- In-bounds pointer difference (`BinOp.PtrOffsetFrom true nonneg`) using `ptr_inbounds_alive`. -/
theorem iwp_evalValue_ptrOffsetFrom_inbounds {T : Type} [Target T]
    {hlc : HasLC} {GF : BundledGFunctors}
    [InvGS_gen hlc GF] [BasicMemGS T GF] [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF]
    (SpawnOblig : ThreadId → Thread (BasicMem T) → IProp GF)
    (TermPost : TerminationInfo → IProp GF) (tid : ThreadId) {Ms : CoPset}
    (self : Thread (BasicMem T)) (env : GlobalEnv (BasicMem T))
    (nonneg : Bool) (left right : ValueExpr)
    (Φ : (Value (BasicProvenance Unit) × Ty) × Thread (BasicMem T) → IProp GF)
    (P : IProp GF)
    (hstep : P ⊢ WPi (embedLangStep tid (self.evalValueLang env left).run) @>
      langH T SpawnOblig NoErrPost; Ms
      {{ fun ((lv, _), th1) =>
        WPi (embedLangStep tid (th1.evalValueLang env right).run) @>
          langH T SpawnOblig NoErrPost; Ms
          {{ fun ((rv, _), th2) => iprop(∃ leftPtr rightPtr dq,
            ⌜lv = .Ptr (ThinPointer.widen leftPtr none) ∧
              rv = .Ptr (ThinPointer.widen rightPtr none) ∧
              (nonneg = true → 0 ≤ ThinPointer.addr leftPtr - ThinPointer.addr rightPtr) ∧
              (ThinPointer.addr leftPtr = ThinPointer.addr rightPtr ∨
                ThinPointer.provenance leftPtr = ThinPointer.provenance rightPtr)⌝ ∗
            ptr_inbounds_alive T rightPtr (ThinPointer.addr leftPtr - ThinPointer.addr rightPtr) dq ∗
            (ptr_inbounds_alive T rightPtr (ThinPointer.addr leftPtr - ThinPointer.addr rightPtr) dq -∗
              Φ ((.Int (ThinPointer.addr leftPtr - ThinPointer.addr rightPtr),
                .Int { signed := .Signed, size := Target.ptrSize T }), th2))) }} }}) :
    P ⊢ WPi (embedLangStep tid (self.evalValueLang env (.BinOp (.PtrOffsetFrom true nonneg) left right)).run) @>
      langH T SpawnOblig TermPost; Ms {{ Φ }} := by
  iapply (iwp_evalValue_ptrOffsetFrom SpawnOblig TermPost tid self env true nonneg left right Φ P)
  iintro HP
  ihave H1 := hstep $$ HP
  iapply wpi_wand $$ H1
  iintro %res1 Hright
  rcases res1 with ⟨⟨lv, lty⟩, th1⟩
  iapply wpi_wand $$ Hright
  iintro %res2 ⟨%leftPtr, %rightPtr, %dq, ⟨%hlv, %hrv, %hnn, %hprov⟩, Hal, Hwand⟩
  rcases res2 with ⟨⟨rv, rty⟩, th2⟩
  iexists leftPtr, rightPtr, dq
  isplitr [Hal Hwand]; · ipureintro; exact ⟨hlv, hrv, hnn, fun _ => hprov⟩
  simp only [↓reduceIte]
  isplitl [Hal]; · iexact Hal
  · iexact Hwand

/-- Reusable `checkPtrDerefLang` lemma for safe pointers backed by `ptr_inbounds_alive`. -/
theorem iwp_checkPtrDerefLang_inbounds_alive {T : Type} [Target T]
    {hlc : HasLC} {GF : BundledGFunctors}
    [InvGS_gen hlc GF] [BasicMemGS T GF] [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF]
    (SpawnOblig : ThreadId → Thread (BasicMem T) → IProp GF)
    (TermPost : TerminationInfo → IProp GF) (tid : ThreadId) {Ms : CoPset}
    (env : GlobalEnv (BasicMem T))
    (ptr : Pointer (BasicProvenance Unit)) (ptr_ty : PtrType)
    (pointee : PointeeInfo) (size : Size) (dq : DFrac)
    (hsp : ptr_ty.safePointee = some pointee)
    (hsz : env.computeSize pointee.layout ptr.metadata = .ret size) :
    ptr_inbounds_alive T ptr.thin_pointer size.bytes dq ⊢
      WPi (embedLangStep tid (env.checkPtrDerefLang ptr ptr_ty).run) @>
        langH T SpawnOblig TermPost; Ms
        {{ fun () => ptr_inbounds_alive T ptr.thin_pointer size.bytes dq }} := by
  iintro Halive
  by_cases hz : size.isZero = true
  · ihave Hwp : WPi (embedLangStep tid (env.checkPtrDerefLang ptr ptr_ty).run) @>
        langH T SpawnOblig TermPost; Ms {{ fun () => emp }} $$ []
    · iapply (iwp_checkPtrDerefLang_zst SpawnOblig TermPost tid (Ms := Ms)
        env ptr ptr_ty pointee size hsp hsz hz)
      itrivial
    iapply wpi_wand $$ Hwp
    iintro %u _; cases u
    iexact Halive
  · have hnz : size.isZero = false := Bool.eq_false_iff.mpr hz
    have hne0 : size.bytes ≠ 0 := by simp [Size.isZero, Size.bytes] at hz ⊢; omega
    have hpos : size.bytes > 0 := by simp [Size.isZero, Size.bytes] at hz ⊢; omega
    unfold ptr_inbounds_alive; simp only [hne0, ↓reduceIte, hpos]
    icases Halive with ⟨%id, %kind, %base_addr, %alloc_sz, %alloc_al,
      ⟨%hprov, %hge, %hle⟩, #Hinfo, Halive⟩
    have hle' : (ptr.thin_pointer.addr - base_addr) + size.bytes ≤ alloc_sz.bytes := by
      simpa [Size.bytes] using hle
    ihave Hwp := iwp_checkPtrDerefLang_alive SpawnOblig TermPost tid (Ms := Ms)
      env ptr ptr_ty pointee size id kind base_addr alloc_sz alloc_al dq hsp hsz hprov hge hle' $$ [Halive]
    · isplitr [Halive]; · iexact Hinfo
      · iexact Halive
    iapply wpi_wand $$ Hwp
    iintro %u Halive'; cases u
    iexists id, kind, base_addr, alloc_sz, alloc_al
    isplitr [Halive']; · ipureintro; exact ⟨hprov, hge, hle⟩
    isplitr; · iexact Hinfo
    · iexact Halive'

/-- Constructing a wide slice pointer (`BinOp.ConstructWidePointer ptr_ty` for
`ptr_ty.metaKind = .ElementCount`), general form supporting both raw and safe slice pointers. -/
theorem iwp_evalValue_constructWidePointer_slice {T : Type} [Target T]
    {hlc : HasLC} {GF : BundledGFunctors}
    [InvGS_gen hlc GF] [BasicMemGS T GF] [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF]
    (SpawnOblig : ThreadId → Thread (BasicMem T) → IProp GF)
    (TermPost : TerminationInfo → IProp GF) (tid : ThreadId) {Ms : CoPset}
    (self : Thread (BasicMem T)) (env : GlobalEnv (BasicMem T))
    (ptr_ty : PtrType) (left right : ValueExpr)
    (hmk : ptr_ty.metaKind = .ElementCount)
    (Φ : (Value (BasicProvenance Unit) × Ty) × Thread (BasicMem T) → IProp GF)
    (P : IProp GF)
    (hstep : P ⊢ WPi (embedLangStep tid (self.evalValueLang env left).run) @>
      langH T SpawnOblig NoErrPost; Ms
      {{ fun ((lv, _), th1) =>
        WPi (embedLangStep tid (th1.evalValueLang env right).run) @>
          langH T SpawnOblig NoErrPost; Ms
          {{ fun ((rv, _), th2) => iprop(∃ thin_ptr count D,
            ⌜lv = .Ptr (ThinPointer.widen thin_ptr none) ∧ rv = .Int count ∧
              (D ⊢ WPi (embedLangStep tid
                  (env.checkPtrDerefLang (ThinPointer.widen thin_ptr (some (.ElementCount count))) ptr_ty).run) @>
                langH T SpawnOblig NoErrPost; Ms {{ fun () => D }})⌝ ∗
            ptr_valid T env (ThinPointer.widen thin_ptr (some (.ElementCount count))) ptr_ty ∗ D ∗
            (ptr_valid T env (ThinPointer.widen thin_ptr (some (.ElementCount count))) ptr_ty ∗ D -∗
              Φ ((.Ptr (ThinPointer.widen thin_ptr (some (.ElementCount count))), .Ptr ptr_ty), th2))) }} }}) :
    P ⊢ WPi (embedLangStep tid (self.evalValueLang env (.BinOp (.ConstructWidePointer ptr_ty) left right)).run) @>
      langH T SpawnOblig TermPost; Ms {{ Φ }} := by
  iintro HP
  unfold Thread.evalValueLang
  iapply (wpi_lang_noErr_bind SpawnOblig TermPost tid Ms Ms Ms)
  ihave H1 := hstep $$ HP
  iapply wpi_wand $$ H1
  iintro %res1 Hright
  rcases res1 with ⟨⟨lv, lty⟩, th1⟩
  iapply (wpi_lang_noErr_bind SpawnOblig TermPost tid Ms Ms Ms)
  iapply wpi_wand $$ Hright
  iintro %res2 ⟨%thin_ptr, %count, %D, ⟨%hlv, %hrv, %hDeref⟩, #Hpv, HD, Hwand⟩
  rcases res2 with ⟨⟨rv, rty⟩, th2⟩
  subst hlv hrv
  let wide_ptr : Pointer (BasicProvenance Unit) := thin_ptr.widen (some (.ElementCount count))
  ihave %hck := ptr_valid_checkPtr env wide_ptr ptr_ty $$ Hpv
  have hck_lift : (liftM (env.checkValue (.Ptr wide_ptr) (.Ptr ptr_ty)) : LangStepM (BasicMem T) Unit) = pure () := by
    change Specr.ITree.liftPanic (ExceptT.run (env.checkValue (.Ptr wide_ptr) (.Ptr ptr_ty))) = _
    have hcv : (env.checkValue (.Ptr wide_ptr) (.Ptr ptr_ty)).run = .ret (.ok ()) := by
      conv => lhs; arg 1; unfold GlobalEnv.checkValue
      exact hck
    rw [hcv]; rfl
  have hdec_lift : (liftM (ptr_ty.metaKind.decodeValue (.Int count)) :
      LangStepM (BasicMem T) (Option (PointerMeta (BasicProvenance Unit)))) =
      pure (some (.ElementCount count)) := by
    change Specr.ITree.liftPanic (Functor.map Except.ok (ptr_ty.metaKind.decodeValue (.Int count))) = _
    rw [hmk]; rfl
  have hrun_ev : env.evalBinOpLang (.ConstructWidePointer ptr_ty)
      (.Ptr (thin_ptr.widen none), lty) (.Int count, rty) = (do
        env.checkPtrDerefLang wide_ptr ptr_ty
        return (.Ptr wide_ptr, .Ptr ptr_ty)) := by
    unfold GlobalEnv.evalBinOpLang ThinPointer.widen
    dsimp only
    rw [hdec_lift, pure_bind]
    exact congrArg (· >>= _) hck_lift |>.trans (pure_bind _ _)
  dsimp only
  rw [hrun_ev]
  iapply (wpi_lang_noErr_bind SpawnOblig TermPost tid Ms Ms Ms)
  iapply (wpi_lang_noErr_bind SpawnOblig NoErrPost tid Ms Ms Ms)
  ihave Hdf := hDeref $$ HD
  iapply wpi_wand $$ Hdf
  iintro %u HD'; cases u
  rw [embedLangStep_pure]
  iapply wpi_pure
  rw [embedLangStep_pure]
  iapply wpi_pure
  iapply Hwand
  isplitr; · iexact Hpv
  · iexact HD'

/-- Specialized raw slice pointer construction (`*const [T]` / `*mut [T]`, no `ptr_inbounds_alive` needed). -/
theorem iwp_evalValue_constructWidePointer_slice_raw {T : Type} [Target T]
    {hlc : HasLC} {GF : BundledGFunctors}
    [InvGS_gen hlc GF] [BasicMemGS T GF] [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF]
    (SpawnOblig : ThreadId → Thread (BasicMem T) → IProp GF)
    (TermPost : TerminationInfo → IProp GF) (tid : ThreadId) {Ms : CoPset}
    (self : Thread (BasicMem T)) (env : GlobalEnv (BasicMem T))
    (ptr_ty : PtrType) (left right : ValueExpr)
    (hmk : ptr_ty.metaKind = .ElementCount)
    (hsafe : ptr_ty.safePointee = none)
    (Φ : (Value (BasicProvenance Unit) × Ty) × Thread (BasicMem T) → IProp GF)
    (P : IProp GF)
    (hstep : P ⊢ WPi (embedLangStep tid (self.evalValueLang env left).run) @>
      langH T SpawnOblig NoErrPost; Ms
      {{ fun ((lv, _), th1) =>
        WPi (embedLangStep tid (th1.evalValueLang env right).run) @>
          langH T SpawnOblig NoErrPost; Ms
          {{ fun ((rv, _), th2) => iprop(∃ thin_ptr count,
            ⌜lv = .Ptr (ThinPointer.widen thin_ptr none) ∧ rv = .Int count ∧
              SpecInt.inBounds (ThinPointer.addr thin_ptr) .Unsigned (Target.ptrSize T) = true ∧
              (IntType.usizeTy T).canRepresent count = true⌝ ∗
            Φ ((.Ptr (ThinPointer.widen thin_ptr (some (.ElementCount count))), .Ptr ptr_ty), th2)) }} }}) :
    P ⊢ WPi (embedLangStep tid (self.evalValueLang env (.BinOp (.ConstructWidePointer ptr_ty) left right)).run) @>
      langH T SpawnOblig TermPost; Ms {{ Φ }} := by
  iapply (iwp_evalValue_constructWidePointer_slice SpawnOblig TermPost tid self env ptr_ty left right hmk Φ P)
  iintro HP
  ihave H1 := hstep $$ HP
  iapply wpi_wand $$ H1
  iintro %res1 Hright
  rcases res1 with ⟨⟨lv, lty⟩, th1⟩
  iapply wpi_wand $$ Hright
  iintro %res2 ⟨%thin_ptr, %count, ⟨%hlv, %hrv, %haddr, %hcnt⟩, HΦ⟩
  rcases res2 with ⟨⟨rv, rty⟩, th2⟩
  iexists thin_ptr, count, iprop(emp)
  have hnot_vt : ∀ tn, ptr_ty ≠ .VTablePtr tn := by
    intro tn h; subst h; simp [PtrType.metaKind] at hmk
  have hpv : (emp : IProp GF) ⊢ ptr_valid T env (thin_ptr.widen (some (.ElementCount count))) ptr_ty := by
    iintro _
    unfold ptr_valid
    isplitr; · ipureintro; exact haddr
    isplitr; · ipureintro; rw [hmk]; exact hcnt
    rw [hsafe]
    cases ptr_ty with
    | VTablePtr tn => exact absurd rfl (hnot_vt tn)
    | FnPtr => simp [PtrType.metaKind] at hmk
    | _ => itrivial
  isplitr [HΦ]
  · ipureintro; refine ⟨hlv, hrv, ?_⟩
    exact iwp_checkPtrDerefLang_nonSafe SpawnOblig NoErrPost tid (Ms := Ms) env
      (thin_ptr.widen (some (.ElementCount count))) ptr_ty hsafe
  isplitr [HΦ]
  · iapply hpv; itrivial
  isplitr [HΦ]; · itrivial
  iintro _; iexact HΦ

/-- Specialized safe slice pointer construction (`&[T]`, `&mut [T]`, `Box<[T]>`),
verifying `checkPtrDerefLang` via `ptr_inbounds_alive`. -/
theorem iwp_evalValue_constructWidePointer_slice_safe {T : Type} [Target T]
    {hlc : HasLC} {GF : BundledGFunctors}
    [InvGS_gen hlc GF] [BasicMemGS T GF] [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF]
    (SpawnOblig : ThreadId → Thread (BasicMem T) → IProp GF)
    (TermPost : TerminationInfo → IProp GF) (tid : ThreadId) {Ms : CoPset}
    (self : Thread (BasicMem T)) (env : GlobalEnv (BasicMem T))
    (ptr_ty : PtrType) (pointee : PointeeInfo) (elem_size : Size) (elem_align : Align)
    (left right : ValueExpr)
    (hsafe : ptr_ty.safePointee = some pointee)
    (hlay : pointee.layout = .Slice elem_size elem_align)
    (Φ : (Value (BasicProvenance Unit) × Ty) × Thread (BasicMem T) → IProp GF)
    (P : IProp GF)
    (hstep : P ⊢ WPi (embedLangStep tid (self.evalValueLang env left).run) @>
      langH T SpawnOblig NoErrPost; Ms
      {{ fun ((lv, _), th1) =>
        WPi (embedLangStep tid (th1.evalValueLang env right).run) @>
          langH T SpawnOblig NoErrPost; Ms
          {{ fun ((rv, _), th2) => iprop(∃ thin_ptr count dq,
            ⌜lv = .Ptr (ThinPointer.widen thin_ptr none) ∧ rv = .Int count ∧
              SpecInt.inBounds thin_ptr.addr .Unsigned (Target.ptrSize T) = true ∧
              (IntType.usizeTy T).canRepresent count = true ∧
              SpecInt.inBounds (⟨elem_size.bytesNat * count.toNat⟩ : Size).bytes .Signed (Target.ptrSize T) = true ∧
              thin_ptr.addr ≠ 0 ∧
              elem_align.isAligned thin_ptr.addr = true ∧
              pointee.inhabited = true⌝ ∗
            ptr_inbounds_alive T thin_ptr (⟨elem_size.bytesNat * count.toNat⟩ : Size).bytes dq ∗
            (ptr_inbounds_alive T thin_ptr (⟨elem_size.bytesNat * count.toNat⟩ : Size).bytes dq -∗
              Φ ((.Ptr (ThinPointer.widen thin_ptr (some (.ElementCount count))), .Ptr ptr_ty), th2))) }} }}) :
    P ⊢ WPi (embedLangStep tid (self.evalValueLang env (.BinOp (.ConstructWidePointer ptr_ty) left right)).run) @>
      langH T SpawnOblig TermPost; Ms {{ Φ }} := by
  have hmk : ptr_ty.metaKind = .ElementCount := by
    cases ptr_ty with
    | Ref _ p | Box p =>
      simp only [PtrType.safePointee, Option.some.injEq] at hsafe
      subst hsafe
      simp [PtrType.metaKind, hlay, LayoutStrategy.metaKind]
    | Raw _ | FnPtr | VTablePtr _ => simp [PtrType.safePointee] at hsafe
  iapply (iwp_evalValue_constructWidePointer_slice SpawnOblig TermPost tid self env ptr_ty left right hmk Φ P)
  iintro HP
  ihave H1 := hstep $$ HP
  iapply wpi_wand $$ H1
  iintro %res1 Hright
  rcases res1 with ⟨⟨lv, lty⟩, th1⟩
  iapply wpi_wand $$ Hright
  iintro %res2 ⟨%thin_ptr, %count, %dq, ⟨%hlv, %hrv, %haddr, %hcnt, %hsz_inb, %hnz, %hal, %hinh⟩, Halive, Hwand⟩
  rcases res2 with ⟨⟨rv, rty⟩, th2⟩
  have hcnt_nn : 0 ≤ count := by
    have hpos_ptr : 0 < (Target.ptrSize T).raw := specInt_inBounds_pos_raw haddr
    exact ((specInt_inBounds_unsigned_iff hpos_ptr).mp hcnt).1
  let total_size : Size := ⟨elem_size.bytesNat * count.toNat⟩
  have hmul : elem_size.mulM count = .ret total_size := by
    unfold Size.mulM Size.fromBytes
    have hce : count = Int.ofNat count.toNat := (Int.toNat_of_nonneg hcnt_nn).symm
    have hnn : ¬ (elem_size.bytes * count < 0) :=
      Int.not_lt.mpr (Int.mul_nonneg (Int.natCast_nonneg _) hcnt_nn)
    simp only [hnn, ↓reduceIte, Option.unwrapM, Pure.pure]
    congr 1; congr 1
    change (elem_size.bytes * count).toNat = elem_size.bytesNat * count.toNat
    conv => lhs; arg 1; arg 2; rw [hce]
    change (Int.ofNat elem_size.bytesNat * Int.ofNat count.toNat).toNat = _
    simp only [Int.ofNat_eq_natCast, ← Int.natCast_mul, Int.toNat_natCast]
  have hcomp_sz : env.computeSize pointee.layout (some (.ElementCount count)) = .ret total_size := by
    unfold GlobalEnv.computeSize
    rw [hlay]
    unfold LayoutStrategy.computeSizeAndAlign
    rw [hmul]
    rfl
  have hcomp_al : env.computeAlign pointee.layout (some (.ElementCount count)) = .ret elem_align := by
    unfold GlobalEnv.computeAlign
    rw [hlay]
    unfold LayoutStrategy.computeSizeAndAlign
    rw [hmul]
    rfl
  iexists thin_ptr, count, ptr_inbounds_alive T thin_ptr total_size.bytes dq
  have hpv : (emp : IProp GF) ⊢ ptr_valid T env (thin_ptr.widen (some (.ElementCount count))) ptr_ty := by
    iintro _
    unfold ptr_valid
    isplitr; · ipureintro; exact haddr
    isplitr; · ipureintro; rw [hmk]; exact hcnt
    rw [hsafe]
    iexists total_size, elem_align
    ipureintro; exact ⟨hcomp_sz, hcomp_al, hsz_inb, hnz, hal, hinh⟩
  isplitr [Halive Hwand]
  · ipureintro; refine ⟨hlv, hrv, ?_⟩
    exact iwp_checkPtrDerefLang_inbounds_alive SpawnOblig NoErrPost tid (Ms := Ms) env
      (thin_ptr.widen (some (.ElementCount count))) ptr_ty pointee total_size dq hsafe hcomp_sz
  isplitr [Halive Hwand]
  · iapply hpv; itrivial
  isplitl [Halive]
  · iexact Halive
  iintro ⟨_, Halive'⟩
  iapply Hwand $$ Halive'

end BinOpWP

section UnOpWP

private instance instLawfulBEqBasicProvExpr : LawfulBEq (BasicProvenance Unit) where
  rfl {a} := by
    rcases a with ⟨⟨x⟩, ⟨⟩⟩
    change (x == x && (() == ())) = true
    simp
  eq_of_beq {a b} h := by
    rcases a with ⟨⟨x⟩, ⟨⟩⟩
    rcases b with ⟨⟨y⟩, ⟨⟩⟩
    change (x == y && (() == ())) = true at h
    simp only [Bool.and_eq_true, beq_iff_eq] at h
    rcases h with ⟨rfl, _⟩
    rfl

private theorem beq_eq_of_lawful_expr {α : Type} (b1 b2 : BEq α)
    (l1 : @LawfulBEq α b1) (l2 : @LawfulBEq α b2) : b1 = b2 := by
  have hfn : b1.beq = b2.beq := by
    funext x y
    apply Bool.eq_iff_iff.mpr
    constructor
    · intro h; have heq := @eq_of_beq α b1 l1 x y h; subst heq; exact @beq_self_eq_true α b2 l2.toReflBEq x
    · intro h; have heq := @eq_of_beq α b2 l2 x y h; subst heq; exact @beq_self_eq_true α b1 l1.toReflBEq x
  cases b1; cases b2; cases hfn; rfl

private theorem basicProv_beq_eq {T : Type} [Target T] :
    (@instBEqOfDecidableEq (Memory.Provenance (BasicMem T)) (@Memory.provDecEq (BasicMem T) _)) =
      (instBEqProd : BEq (BasicProvenance Unit)) :=
  beq_eq_of_lawful_expr _ _ inferInstance instLawfulBEqBasicProvExpr

private theorem ty_decode_basicProv_to_mem {T : Type} [Target T] (ty : Ty)
    (bytes : SpecList (AbstractByte (BasicProvenance Unit))) (v : Value (BasicProvenance Unit))
    (h : @OptionT.run _ _ (@Ty.decode T _ (BasicProvenance Unit) instBEqProd ty bytes) = .ret (some v)) :
    @OptionT.run _ _ (@Ty.decode T _ (Memory.Provenance (BasicMem T))
      (@instBEqOfDecidableEq (Memory.Provenance (BasicMem T)) (@Memory.provDecEq (BasicMem T) _)) ty bytes) =
      .ret (some v) := by
  rw [basicProv_beq_eq (T := T)]
  exact h

private theorem transmute_decode_lift_eq {T : Type} [Target T]
    (target_ty : Ty) (bytes : SpecList (AbstractByte (Memory.Provenance (BasicMem T))))
    (raw_val : Value (Memory.Provenance (BasicMem T)))
    (hdec : OptionT.run (target_ty.decode T bytes) = .ret (some raw_val)) :
    (liftM (OptionT.run (@Ty.decode (Memory.T (BasicMem T)) _ (Memory.Provenance (BasicMem T))
        (@instBEqOfDecidableEq (Memory.Provenance (BasicMem T)) (@Memory.provDecEq (BasicMem T) _))
        target_ty bytes)) :
        LangStepM (BasicMem T) (Option (Value (Memory.Provenance (BasicMem T))))) = Pure.pure (some raw_val) := by
  have hdec' : OptionT.run (@Ty.decode (Memory.T (BasicMem T)) _ (Memory.Provenance (BasicMem T))
      (@instBEqOfDecidableEq (Memory.Provenance (BasicMem T)) (@Memory.provDecEq (BasicMem T) _))
      target_ty bytes) = .ret (some raw_val) := hdec
  exact (congrArg (fun x => (liftM x : LangStepM (BasicMem T) (Option (Value (Memory.Provenance (BasicMem T)))))) hdec')

/-- Integer-to-integer cast (`UnOp.Cast (.IntToInt target_ty)`): truncation, zero-extension,
or sign-extension via `target_ty.bringInBounds`. -/
theorem iwp_evalValue_unOp_cast_intToInt {T : Type} [Target T]
    {hlc : HasLC} {GF : BundledGFunctors}
    [InvGS_gen hlc GF] [BasicMemGS T GF] [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF]
    (SpawnOblig : ThreadId → Thread (BasicMem T) → IProp GF)
    (TermPost : TerminationInfo → IProp GF) (tid : ThreadId) {Ms : CoPset}
    (self : Thread (BasicMem T)) (env : GlobalEnv (BasicMem T))
    (target_ty : IntType) (operand : ValueExpr)
    (Φ : (Value (BasicProvenance Unit) × Ty) × Thread (BasicMem T) → IProp GF)
    (P : IProp GF)
    (hop : P ⊢ WPi (embedLangStep tid (self.evalValueLang env operand).run) @>
      langH T SpawnOblig NoErrPost; Ms
      {{ fun ((v, _), th1) => iprop(∃ i,
        ⌜v = .Int i⌝ ∗
        Φ ((.Int (target_ty.bringInBounds i), .Int target_ty), th1)) }}) :
    P ⊢ WPi (embedLangStep tid (self.evalValueLang env (.UnOp (.Cast (.IntToInt target_ty)) operand)).run) @>
      langH T SpawnOblig TermPost; Ms {{ Φ }} := by
  iintro HP
  unfold Thread.evalValueLang
  iapply (wpi_lang_noErr_bind SpawnOblig TermPost tid Ms Ms Ms)
  ihave H1 := hop $$ HP
  iapply wpi_wand $$ H1
  iintro %res1 ⟨%i, %hv, HΦ⟩
  rcases res1 with ⟨⟨v, old_ty⟩, th1⟩
  subst hv
  have hev : env.evalUnOpLang (.Cast (.IntToInt target_ty)) (.Int i, old_ty) =
      pure (.Int (target_ty.bringInBounds i), .Int target_ty) := rfl
  dsimp only
  rw [hev, pure_bind, embedLangStep_pure]
  iapply wpi_pure; iexact HΦ

/-- General byte-roundtrip transmute (`UnOp.Cast (.Transmute target_ty)`), using
`Ty.encode`, `Ty.decode`, `val_valid` (for `checkValue`), and `checkValueDerefLang`. -/
theorem iwp_evalValue_unOp_cast_transmute {T : Type} [Target T]
    {hlc : HasLC} {GF : BundledGFunctors}
    [InvGS_gen hlc GF] [BasicMemGS T GF] [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF]
    (SpawnOblig : ThreadId → Thread (BasicMem T) → IProp GF)
    (TermPost : TerminationInfo → IProp GF) (tid : ThreadId) {Ms : CoPset}
    (self : Thread (BasicMem T)) (env : GlobalEnv (BasicMem T))
    (target_ty : Ty) (operand : ValueExpr)
    (Φ : (Value (BasicProvenance Unit) × Ty) × Thread (BasicMem T) → IProp GF)
    (P : IProp GF)
    (hop : P ⊢ WPi (embedLangStep tid (self.evalValueLang env operand).run) @>
      langH T SpawnOblig NoErrPost; Ms
      {{ fun ((v, old_ty), th1) => iprop(∃ oldAl newAl sz bytes raw_val D,
        ⌜old_ty.layout T = .ret (.Sized sz oldAl) ∧
          target_ty.layout T = .ret (.Sized sz newAl) ∧
          old_ty.encode T v = .ret bytes ∧
          OptionT.run (target_ty.decode T bytes) = .ret (some raw_val) ∧
          (D ⊢ WPi (embedLangStep tid (env.checkValueDerefLang raw_val target_ty).run) @>
            langH T SpawnOblig NoErrPost; Ms {{ fun () => D }})⌝ ∗
        val_valid T env raw_val target_ty ∗ D ∗
        (val_valid T env raw_val target_ty ∗ D -∗ Φ ((raw_val, target_ty), th1))) }}) :
    P ⊢ WPi (embedLangStep tid (self.evalValueLang env (.UnOp (.Cast (.Transmute target_ty)) operand)).run) @>
      langH T SpawnOblig TermPost; Ms {{ Φ }} := by
  iintro HP
  unfold Thread.evalValueLang
  iapply (wpi_lang_noErr_bind SpawnOblig TermPost tid Ms Ms Ms)
  ihave H1 := hop $$ HP
  iapply wpi_wand $$ H1
  iintro %res1 ⟨%oldAl, %newAl, %sz, %bytes, %raw_val, %D,
    ⟨%holay, %hnlay, %henc, %hdec, %hDeref⟩, #Hv, HD, Hwand⟩
  rcases res1 with ⟨⟨v, old_ty⟩, th1⟩
  ihave %hck := val_valid_checkValue env raw_val target_ty $$ Hv
  have hl1 : (liftM (old_ty.layout (Memory.T (BasicMem T))) : LangStepM (BasicMem T) LayoutStrategy) =
      pure (.Sized sz oldAl) := by
    change Specr.ITree.liftPanic (Functor.map Except.ok (old_ty.layout T)) = _
    rw [holay]; rfl
  have hl2 : (liftM (target_ty.layout (Memory.T (BasicMem T))) : LangStepM (BasicMem T) LayoutStrategy) =
      pure (.Sized sz newAl) := by
    change Specr.ITree.liftPanic (Functor.map Except.ok (target_ty.layout T)) = _
    rw [hnlay]; rfl
  have henc_lift : (liftM (old_ty.encode (Memory.T (BasicMem T)) v) :
      LangStepM (BasicMem T) (SpecList (AbstractByte (BasicProvenance Unit)))) = pure bytes := by
    change Specr.ITree.liftPanic (Functor.map Except.ok (old_ty.encode T v)) = _
    rw [henc]; rfl
  have hdec_lift := transmute_decode_lift_eq target_ty bytes raw_val hdec
  have hck_lift : (liftM (env.checkValue raw_val target_ty) : LangStepM (BasicMem T) Unit) = pure () := by
    change Specr.ITree.liftPanic (E := LangStepSig (BasicMem T)) (ExceptT.run (env.checkValue raw_val target_ty)) = _
    rw [hck]; rfl
  have hsz_neq : (sz != sz) = false := by
    cases sz with | mk r => change (!(r == r)) = false; simp
  have hsz_eq : (sz == sz) = true := by
    cases sz with | mk r => change (r == r) = true; simp
  have hpure_sz : (liftM (Pure.pure sz : PanicM Size) : LangStepM (BasicMem T) Size) = pure sz := rfl
  have htrans_ev : env.transmuteLang v old_ty target_ty = (do
      env.checkValueDerefLang raw_val target_ty
      return raw_val) := by
    unfold GlobalEnv.transmuteLang
    rw [hl1, pure_bind, hl2, pure_bind]
    dsimp only [LayoutStrategy.expectSize]
    rw [hpure_sz, pure_bind, pure_bind]
    have hassert : (liftM (assertM (sz == sz) "transmute: sizes differ") : LangStepM (BasicMem T) Unit) = pure () := by
      simp [hsz_eq, assertM]
    rw [hassert, pure_bind, henc_lift, pure_bind, hdec_lift, pure_bind]
    dsimp only
    rw [hck_lift, pure_bind]
  have hev : env.evalUnOpLang (.Cast (.Transmute target_ty)) (v, old_ty) = (do
      env.checkValueDerefLang raw_val target_ty
      return (raw_val, target_ty)) := by
    unfold GlobalEnv.evalUnOpLang GlobalEnv.evalCastOpLang
    dsimp only
    rw [hl1, pure_bind, hl2, pure_bind]
    dsimp only [LayoutStrategy.expectSize]
    rw [hpure_sz, pure_bind, pure_bind]
    simp only [hsz_neq, Bool.false_eq_true, ↓reduceIte]
    rw [htrans_ev, bind_assoc, pure_bind]
  dsimp only
  rw [hev, bind_assoc]
  iapply (wpi_lang_noErr_bind SpawnOblig TermPost tid Ms Ms Ms)
  ihave Hdf := hDeref $$ HD
  iapply wpi_wand $$ Hdf
  iintro %u HD'; cases u
  rw [pure_bind, embedLangStep_pure]
  iapply wpi_pure
  iapply Hwand
  isplitr; · iexact Hv
  · iexact HD'

/-- Transmute when `target_ty.hasNoSafePtrs = true`, discharging `checkValueDerefLang` automatically. -/
theorem iwp_evalValue_unOp_cast_transmute_noSafePtrs {T : Type} [Target T]
    {hlc : HasLC} {GF : BundledGFunctors}
    [InvGS_gen hlc GF] [BasicMemGS T GF] [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF]
    (SpawnOblig : ThreadId → Thread (BasicMem T) → IProp GF)
    (TermPost : TerminationInfo → IProp GF) (tid : ThreadId) {Ms : CoPset}
    (self : Thread (BasicMem T)) (env : GlobalEnv (BasicMem T))
    (target_ty : Ty) (operand : ValueExpr)
    (hno : target_ty.hasNoSafePtrs = true)
    (Φ : (Value (BasicProvenance Unit) × Ty) × Thread (BasicMem T) → IProp GF)
    (P : IProp GF)
    (hop : P ⊢ WPi (embedLangStep tid (self.evalValueLang env operand).run) @>
      langH T SpawnOblig NoErrPost; Ms
      {{ fun ((v, old_ty), th1) => iprop(∃ oldAl newAl sz bytes raw_val,
        ⌜old_ty.layout T = .ret (.Sized sz oldAl) ∧
          target_ty.layout T = .ret (.Sized sz newAl) ∧
          old_ty.encode T v = .ret bytes ∧
          OptionT.run (target_ty.decode T bytes) = .ret (some raw_val)⌝ ∗
        val_valid T env raw_val target_ty ∗
        (val_valid T env raw_val target_ty -∗ Φ ((raw_val, target_ty), th1))) }}) :
    P ⊢ WPi (embedLangStep tid (self.evalValueLang env (.UnOp (.Cast (.Transmute target_ty)) operand)).run) @>
      langH T SpawnOblig TermPost; Ms {{ Φ }} := by
  iapply (iwp_evalValue_unOp_cast_transmute SpawnOblig TermPost tid self env target_ty operand Φ P)
  iintro HP
  ihave H1 := hop $$ HP
  iapply wpi_wand $$ H1
  iintro %res1 ⟨%oldAl, %newAl, %sz, %bytes, %raw_val, ⟨%holay, %hnlay, %henc, %hdec⟩, #Hv, Hwand⟩
  rcases res1 with ⟨⟨v, old_ty⟩, th1⟩
  iexists oldAl, newAl, sz, bytes, raw_val, (val_valid T env raw_val target_ty)
  have hDeref : val_valid T env raw_val target_ty ⊢
      WPi (embedLangStep tid (env.checkValueDerefLang raw_val target_ty).run) @>
        langH T SpawnOblig NoErrPost; Ms {{ fun () => val_valid T env raw_val target_ty }} := by
    iintro #Hv'
    ihave Hdf := iwp_checkValueDerefLang_of_noSafePtrs SpawnOblig NoErrPost tid (Ms := Ms) env raw_val target_ty hno $$ Hv'
    iapply wpi_wand $$ Hdf
    iintro %u _; cases u; iexact Hv'
  isplitr [Hwand]; · ipureintro; exact ⟨holay, hnlay, henc, hdec, hDeref⟩
  isplitr [Hwand]; · iexact Hv
  isplitr [Hwand]; · iexact Hv
  iintro ⟨Hv', _⟩; iapply Hwand $$ Hv'

private theorem u8_layout_ret (T : Type) [Target T] :
    (Ty.Int ⟨.Unsigned, Size.fromBytesConst 1⟩).layout T =
      .ret (.Sized (Size.fromBytesConst 1) Align.ONE) := by
  unfold Ty.layout IntType.align
  have hal : Align.fromBytes (Size.fromBytesConst 1).bytes = some Align.ONE := by
    unfold Align.fromBytes Size.fromBytesConst Size.bytes SpecInt.isPowerOfTwo
    simp [Align.ONE]
  have hmin : min Align.ONE (Target.intMaxAlign T) = Align.ONE := by
    change (if Align.ONE ≤ Target.intMaxAlign T then Align.ONE else Target.intMaxAlign T) = Align.ONE
    have hle : Align.ONE ≤ Target.intMaxAlign T := Nat.zero_le _
    simp [hle]
  simp only [hal, Option.unwrapM, pure_bind, hmin]
  rfl

private theorem u8_encode_01 (T : Type) [Target T] {Prov : Type} (b : Bool) :
    (Ty.encode T (.Int ⟨.Unsigned, Size.fromBytesConst 1⟩) (.Int (if b then 1 else 0)) :
      PanicM (SpecList (AbstractByte Prov))) =
      .ret [.Init (if b then 1 else 0) none] := by
  unfold Ty.encode encodeIntBytes
  cases b
  · have he1 : (Target.endianness T).encode .Unsigned (Size.fromBytesConst 1) 0 = some [0] := by
      cases Target.endianness T <;> decide
    change (do
      let bytes_data ← ((Target.endianness T).encode .Unsigned (Size.fromBytesConst 1) 0).unwrapM _
      return bytes_data.map (fun b => (AbstractByte.Init b none : AbstractByte Prov))) = _
    rw [he1]; rfl
  · have he1 : (Target.endianness T).encode .Unsigned (Size.fromBytesConst 1) 1 = some [1] := by
      cases Target.endianness T <;> decide
    change (do
      let bytes_data ← ((Target.endianness T).encode .Unsigned (Size.fromBytesConst 1) 1).unwrapM _
      return bytes_data.map (fun b => (AbstractByte.Init b none : AbstractByte Prov))) = _
    rw [he1]; rfl

private theorem u8_decode_01 (T : Type) [Target T] {Prov : Type} [BEq Prov] (b : Bool) :
    OptionT.run (Ty.decode T (.Int ⟨.Unsigned, Size.fromBytesConst 1⟩)
      ([.Init (if b then 1 else 0) none] : SpecList (AbstractByte Prov))) =
      .ret (some (.Int (if b then 1 else 0))) := by
  have henc : runPanic (encodeIntBytes T ⟨.Unsigned, Size.fromBytesConst 1⟩ (if b then 1 else 0) (Prov := Prov)) =
      .ok [.Init (if b then 1 else 0) none] := by
    have h := u8_encode_01 T (Prov := Prov) b
    unfold Ty.encode at h
    rw [runPanic_eq_ok_iff]; exact h
  have hdec := decodeIntBytes_encodeIntBytes_ret T ⟨.Unsigned, Size.fromBytesConst 1⟩ (if b then 1 else 0)
    ([.Init (if b then 1 else 0) none] : SpecList (AbstractByte Prov)) henc
  unfold Ty.decode
  simp only [OptionT.run_bind, hdec, Option.elimM]; rfl

/-- Specialized transmute corollary: `Bool → u8` (`0` or `1`). -/
theorem iwp_evalValue_unOp_cast_transmute_bool_to_u8 {T : Type} [Target T]
    {hlc : HasLC} {GF : BundledGFunctors}
    [InvGS_gen hlc GF] [BasicMemGS T GF] [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF]
    (SpawnOblig : ThreadId → Thread (BasicMem T) → IProp GF)
    (TermPost : TerminationInfo → IProp GF) (tid : ThreadId) {Ms : CoPset}
    (self : Thread (BasicMem T)) (env : GlobalEnv (BasicMem T))
    (operand : ValueExpr)
    (Φ : (Value (BasicProvenance Unit) × Ty) × Thread (BasicMem T) → IProp GF)
    (P : IProp GF)
    (hop : P ⊢ WPi (embedLangStep tid (self.evalValueLang env operand).run) @>
      langH T SpawnOblig NoErrPost; Ms
      {{ fun ((v, old_ty), th1) => iprop(∃ b,
        ⌜v = .Bool b ∧ old_ty = .Bool⌝ ∗
        Φ ((.Int (if b then 1 else 0), .Int ⟨.Unsigned, Size.fromBytesConst 1⟩), th1)) }}) :
    P ⊢ WPi (embedLangStep tid
        (self.evalValueLang env (.UnOp (.Cast (.Transmute (.Int ⟨.Unsigned, Size.fromBytesConst 1⟩))) operand)).run) @>
      langH T SpawnOblig TermPost; Ms {{ Φ }} := by
  iapply (iwp_evalValue_unOp_cast_transmute_noSafePtrs SpawnOblig TermPost tid self env
    (.Int ⟨.Unsigned, Size.fromBytesConst 1⟩) operand (by simp [Ty.hasNoSafePtrs]) Φ P)
  iintro HP
  ihave H1 := hop $$ HP
  iapply wpi_wand $$ H1
  iintro %res1 ⟨%b, ⟨%hv, %hold⟩, HΦ⟩
  rcases res1 with ⟨⟨v, old_ty⟩, th1⟩
  subst hv hold
  iexists Align.ONE, Align.ONE, (Size.fromBytesConst 1),
    [.Init (if b then 1 else 0) none], (.Int (if b then 1 else 0))
  have hrep : ({ signed := Signedness.Unsigned, size := Size.fromBytesConst 1 } : IntType).canRepresent
      (if b then 1 else 0) = true := by cases b <;> decide
  have henc : (Ty.encode T .Bool (.Bool b) : PanicM (SpecList (AbstractByte (Memory.Provenance (BasicMem T))))) =
      .ret [.Init (if b then 1 else 0) none] := by
    cases b <;> unfold Ty.encode <;> rfl
  isplitr [HΦ]
  · ipureintro
    exact ⟨rfl, u8_layout_ret T, henc, u8_decode_01 T b⟩
  isplitr [HΦ]
  · unfold val_valid; ipureintro; exact hrep
  iintro _; iexact HΦ

/-- Specialized transmute corollary: `u8 → Bool` (when the `u8` value is `0` or `1`). -/
theorem iwp_evalValue_unOp_cast_transmute_u8_to_bool {T : Type} [Target T]
    {hlc : HasLC} {GF : BundledGFunctors}
    [InvGS_gen hlc GF] [BasicMemGS T GF] [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF]
    (SpawnOblig : ThreadId → Thread (BasicMem T) → IProp GF)
    (TermPost : TerminationInfo → IProp GF) (tid : ThreadId) {Ms : CoPset}
    (self : Thread (BasicMem T)) (env : GlobalEnv (BasicMem T))
    (operand : ValueExpr)
    (Φ : (Value (BasicProvenance Unit) × Ty) × Thread (BasicMem T) → IProp GF)
    (P : IProp GF)
    (hop : P ⊢ WPi (embedLangStep tid (self.evalValueLang env operand).run) @>
      langH T SpawnOblig NoErrPost; Ms
      {{ fun ((v, old_ty), th1) => iprop(∃ b : Bool,
        ⌜v = .Int (if b then 1 else 0) ∧ old_ty = .Int ⟨.Unsigned, Size.fromBytesConst 1⟩⌝ ∗
        Φ ((.Bool b, .Bool), th1)) }}) :
    P ⊢ WPi (embedLangStep tid (self.evalValueLang env (.UnOp (.Cast (.Transmute .Bool)) operand)).run) @>
      langH T SpawnOblig TermPost; Ms {{ Φ }} := by
  iapply (iwp_evalValue_unOp_cast_transmute_noSafePtrs SpawnOblig TermPost tid self env .Bool operand
    (by simp [Ty.hasNoSafePtrs]) Φ P)
  iintro HP
  ihave H1 := hop $$ HP
  iapply wpi_wand $$ H1
  iintro %res1 ⟨%b, ⟨%hv, %hold⟩, HΦ⟩
  rcases res1 with ⟨⟨v, old_ty⟩, th1⟩
  subst hv hold
  iexists Align.ONE, Align.ONE, (Size.fromBytesConst 1),
    [.Init (if b then 1 else 0) none], (.Bool b)
  have hdec : OptionT.run (@Ty.decode T _ (BasicProvenance Unit) instBEqProd .Bool
      ([.Init (if b then 1 else 0) none] : SpecList (AbstractByte (BasicProvenance Unit)))) =
      .ret (some (.Bool b)) := by
    cases b
    · have hi : (SpecList.indexAtM ([.Init 0 none] : SpecList (AbstractByte (BasicProvenance Unit))) 0 :
          PanicM (AbstractByte (BasicProvenance Unit))) = .ret (.Init 0 none) := by
        simp [SpecList.indexAtM, assertM, Option.unwrapM]; rfl
      have hl : (liftM (SpecList.indexAtM ([.Init 0 none] : SpecList (AbstractByte (BasicProvenance Unit))) 0) :
          OptionM PanicSig (AbstractByte (BasicProvenance Unit))) =
          liftM (.ret (.Init 0 none) : PanicM _) :=
        congrArg (fun x => (liftM x : OptionM PanicSig _)) hi
      unfold Ty.decode
      rw [ite_eq_right (by decide), OptionT.run_bind]
      simp only [Bool.false_eq_true, ↓reduceIte]
      rw [hl]
      rw [show OptionT.run (liftM (Specr.ITree.ret (AbstractByte.Init 0 none) : PanicM _) : OptionM PanicSig _) =
        Specr.ITree.ret (some (AbstractByte.Init 0 none)) from rfl]
      simp only [Option.elimM, Option.elim, Bind.bind, Specr.ITree.bind, OptionT.run, OptionT.mk,
        OptionT.pure, Pure.pure, Specr.ITree.pure]
    · have hi : (SpecList.indexAtM ([.Init 1 none] : SpecList (AbstractByte (BasicProvenance Unit))) 0 :
          PanicM (AbstractByte (BasicProvenance Unit))) = .ret (.Init 1 none) := by
        simp [SpecList.indexAtM, assertM, Option.unwrapM]; rfl
      have hl : (liftM (SpecList.indexAtM ([.Init 1 none] : SpecList (AbstractByte (BasicProvenance Unit))) 0) :
          OptionM PanicSig (AbstractByte (BasicProvenance Unit))) =
          liftM (.ret (.Init 1 none) : PanicM _) :=
        congrArg (fun x => (liftM x : OptionM PanicSig _)) hi
      unfold Ty.decode
      rw [ite_eq_right (by decide), OptionT.run_bind]
      simp only [↓reduceIte]
      rw [hl]
      rw [show OptionT.run (liftM (Specr.ITree.ret (AbstractByte.Init 1 none) : PanicM _) : OptionM PanicSig _) =
        Specr.ITree.ret (some (AbstractByte.Init 1 none)) from rfl]
      simp only [Option.elimM, Option.elim, Bind.bind, Specr.ITree.bind, OptionT.run, OptionT.mk,
        OptionT.pure, Pure.pure, Specr.ITree.pure]
  isplitr [HΦ]
  · ipureintro
    exact ⟨u8_layout_ret T, rfl, u8_encode_01 T b, ty_decode_basicProv_to_mem _ _ _ hdec⟩
  isplitr [HΦ]
  · unfold val_valid; itrivial
  iintro _; iexact HΦ

/-- Specialized transmute corollary: `Int int_ty → PatternedPrim (.Int int_ty) (.PatternedInt niches)`
(e.g., `u32 → char` or `u8 → NonZeroU8`). -/
theorem iwp_evalValue_unOp_cast_transmute_int_to_patterned {T : Type} [Target T]
    {hlc : HasLC} {GF : BundledGFunctors}
    [InvGS_gen hlc GF] [BasicMemGS T GF] [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF]
    (SpawnOblig : ThreadId → Thread (BasicMem T) → IProp GF)
    (TermPost : TerminationInfo → IProp GF) (tid : ThreadId) {Ms : CoPset}
    (self : Thread (BasicMem T)) (env : GlobalEnv (BasicMem T))
    (int_ty : IntType) (niches : SpecList (Int × Int)) (operand : ValueExpr)
    (Φ : (Value (BasicProvenance Unit) × Ty) × Thread (BasicMem T) → IProp GF)
    (P : IProp GF)
    (hop : P ⊢ WPi (embedLangStep tid (self.evalValueLang env operand).run) @>
      langH T SpawnOblig NoErrPost; Ms
      {{ fun ((v, old_ty), th1) => iprop(∃ i al,
        ⌜v = .Int i ∧ old_ty = .Int int_ty ∧
          int_ty.align T = .ret al ∧
          int_ty.canRepresent i = true ∧
          niches.any (fun (s, e) => s ≤ i && i < e) = false⌝ ∗
        Φ ((.Int i, .PatternedPrim (.Int int_ty) (.PatternedInt niches)), th1)) }}) :
    P ⊢ WPi (embedLangStep tid (self.evalValueLang env
        (.UnOp (.Cast (.Transmute (.PatternedPrim (.Int int_ty) (.PatternedInt niches)))) operand)).run) @>
      langH T SpawnOblig TermPost; Ms {{ Φ }} := by
  iapply (iwp_evalValue_unOp_cast_transmute_noSafePtrs SpawnOblig TermPost tid self env
    (.PatternedPrim (.Int int_ty) (.PatternedInt niches)) operand (by simp [Ty.hasNoSafePtrs]) Φ P)
  iintro HP
  ihave H1 := hop $$ HP
  iapply wpi_wand $$ H1
  iintro %res1 ⟨%i, %al, ⟨%hv, %hold, %hal, %hrep, %hniche⟩, HΦ⟩
  rcases res1 with ⟨⟨v, old_ty⟩, th1⟩
  subst hv hold
  obtain ⟨bs_u8, _, henc_raw, _⟩ := encodeIntBytes_eq_ret T int_ty i (Prov := BasicProvenance Unit) hrep
  let bs := bs_u8.map (fun b => (AbstractByte.Init b none : AbstractByte (BasicProvenance Unit)))
  have henc_ty : Ty.encode T (.Int int_ty) (.Int i) = .ret bs := by
    unfold Ty.encode; exact henc_raw
  have hdec_int : OptionT.run (decodeIntBytes T int_ty bs) = .ret (some i) :=
    decodeIntBytes_encodeIntBytes_ret T int_ty i bs ((runPanic_eq_ok_iff _ _).mpr henc_raw)
  have hdec_ty : OptionT.run (@Ty.decode T _ (BasicProvenance Unit) instBEqProd
      (.PatternedPrim (.Int int_ty) (.PatternedInt niches)) bs) = .ret (some (.Int i)) := by
    have hdec1 : OptionT.run (@Ty.decode T _ (BasicProvenance Unit) instBEqProd (.Int int_ty) bs) =
        .ret (some (.Int i)) := by
      unfold Ty.decode
      simp only [OptionT.run_bind, hdec_int, Pure.pure, Option.elimM]; rfl
    have hniche' : (List.any niches fun x => decide (x.fst ≤ i) && decide (i < x.snd)) = false := by
      simpa using hniche
    unfold Ty.decode
    rw [OptionT.run_bind, hdec1]
    simp only [Option.elimM, Option.elim, Bind.bind, Specr.ITree.bind, OptionT.run, OptionT.mk, OptionT.pure,
      Pure.pure, Specr.ITree.pure, hniche', Bool.false_eq_true, ↓reduceIte]
  have hlay : (Ty.Int int_ty).layout T = .ret (.Sized int_ty.size al) := by
    unfold Ty.layout
    change Specr.ITree.bind (IntType.align T int_ty) _ = _
    rw [hal]; rfl
  iexists al, al, int_ty.size, bs, (.Int i)
  isplitr [HΦ]
  · ipureintro; exact ⟨hlay, hlay, henc_ty, ty_decode_basicProv_to_mem _ _ _ hdec_ty⟩
  isplitr [HΦ]
  · unfold val_valid
    isplitr
    · unfold val_valid; ipureintro; exact hrep
    · ipureintro; exact hniche
  iintro _; iexact HΦ

/-- Specialized transmute corollary: `PatternedPrim (.Int int_ty) (.PatternedInt niches) → Int int_ty`. -/
theorem iwp_evalValue_unOp_cast_transmute_patterned_to_int {T : Type} [Target T]
    {hlc : HasLC} {GF : BundledGFunctors}
    [InvGS_gen hlc GF] [BasicMemGS T GF] [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF]
    (SpawnOblig : ThreadId → Thread (BasicMem T) → IProp GF)
    (TermPost : TerminationInfo → IProp GF) (tid : ThreadId) {Ms : CoPset}
    (self : Thread (BasicMem T)) (env : GlobalEnv (BasicMem T))
    (int_ty : IntType) (niches : SpecList (Int × Int)) (operand : ValueExpr)
    (Φ : (Value (BasicProvenance Unit) × Ty) × Thread (BasicMem T) → IProp GF)
    (P : IProp GF)
    (hop : P ⊢ WPi (embedLangStep tid (self.evalValueLang env operand).run) @>
      langH T SpawnOblig NoErrPost; Ms
      {{ fun ((v, old_ty), th1) => iprop(∃ i al,
        ⌜v = .Int i ∧ old_ty = .PatternedPrim (.Int int_ty) (.PatternedInt niches) ∧
          int_ty.align T = .ret al ∧
          int_ty.canRepresent i = true⌝ ∗
        Φ ((.Int i, .Int int_ty), th1)) }}) :
    P ⊢ WPi (embedLangStep tid (self.evalValueLang env (.UnOp (.Cast (.Transmute (.Int int_ty))) operand)).run) @>
      langH T SpawnOblig TermPost; Ms {{ Φ }} := by
  iapply (iwp_evalValue_unOp_cast_transmute_noSafePtrs SpawnOblig TermPost tid self env (.Int int_ty) operand
    (by simp [Ty.hasNoSafePtrs]) Φ P)
  iintro HP
  ihave H1 := hop $$ HP
  iapply wpi_wand $$ H1
  iintro %res1 ⟨%i, %al, ⟨%hv, %hold, %hal, %hrep⟩, HΦ⟩
  rcases res1 with ⟨⟨v, old_ty⟩, th1⟩
  subst hv hold
  obtain ⟨bs_u8, _, henc_raw, _⟩ := encodeIntBytes_eq_ret T int_ty i (Prov := BasicProvenance Unit) hrep
  let bs := bs_u8.map (fun b => (AbstractByte.Init b none : AbstractByte (BasicProvenance Unit)))
  have henc_ty : Ty.encode T (.PatternedPrim (.Int int_ty) (.PatternedInt niches)) (.Int i) = .ret bs := by
    unfold Ty.encode; unfold Ty.encode; exact henc_raw
  have hdec_int : OptionT.run (decodeIntBytes T int_ty bs) = .ret (some i) :=
    decodeIntBytes_encodeIntBytes_ret T int_ty i bs ((runPanic_eq_ok_iff _ _).mpr henc_raw)
  have hdec_ty : OptionT.run (@Ty.decode T _ (BasicProvenance Unit) instBEqProd (.Int int_ty) bs) =
      .ret (some (.Int i)) := by
    unfold Ty.decode
    simp only [OptionT.run_bind, hdec_int, Pure.pure, Option.elimM]; rfl
  have hlay : (Ty.Int int_ty).layout T = .ret (.Sized int_ty.size al) := by
    unfold Ty.layout
    change Specr.ITree.bind (IntType.align T int_ty) _ = _
    rw [hal]; rfl
  iexists al, al, int_ty.size, bs, (.Int i)
  isplitr [HΦ]
  · ipureintro; exact ⟨hlay, hlay, henc_ty, ty_decode_basicProv_to_mem _ _ _ hdec_ty⟩
  isplitr [HΦ]
  · unfold val_valid; ipureintro; exact hrep
  iintro _; iexact HΦ

/-- Specialized transmute corollary for thin raw pointers (`*const T ↔ *mut U`, or any thin
pointer types with `metaKind = .None` and `safePointee = none` and not `VTablePtr`). -/
theorem iwp_evalValue_unOp_cast_transmute_rawPtr {T : Type} [Target T]
    {hlc : HasLC} {GF : BundledGFunctors}
    [InvGS_gen hlc GF] [BasicMemGS T GF] [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF]
    (SpawnOblig : ThreadId → Thread (BasicMem T) → IProp GF)
    (TermPost : TerminationInfo → IProp GF) (tid : ThreadId) {Ms : CoPset}
    (self : Thread (BasicMem T)) (env : GlobalEnv (BasicMem T))
    (new_ptr_ty : PtrType) (operand : ValueExpr)
    (hnew_mk : new_ptr_ty.metaKind = .None)
    (hnew_safe : new_ptr_ty.safePointee = none)
    (hnot_vt : ∀ tn, new_ptr_ty ≠ .VTablePtr tn)
    (hnot_fn : new_ptr_ty ≠ .FnPtr)
    (Φ : (Value (BasicProvenance Unit) × Ty) × Thread (BasicMem T) → IProp GF)
    (P : IProp GF)
    (hop : P ⊢ WPi (embedLangStep tid (self.evalValueLang env operand).run) @>
      langH T SpawnOblig NoErrPost; Ms
      {{ fun ((v, old_ty), th1) => iprop(∃ old_ptr_ty thin_ptr,
        ⌜v = .Ptr (ThinPointer.widen thin_ptr none) ∧
          old_ty = .Ptr old_ptr_ty ∧
          old_ptr_ty.metaKind = .None ∧
          SpecInt.inBounds thin_ptr.addr .Unsigned (Target.ptrSize T) = true⌝ ∗
        Φ ((.Ptr (ThinPointer.widen thin_ptr none), .Ptr new_ptr_ty), th1)) }}) :
    P ⊢ WPi (embedLangStep tid (self.evalValueLang env (.UnOp (.Cast (.Transmute (.Ptr new_ptr_ty))) operand)).run) @>
      langH T SpawnOblig TermPost; Ms {{ Φ }} := by
  have hno : (Ty.Ptr new_ptr_ty).hasNoSafePtrs = true := by
    simp [Ty.hasNoSafePtrs, hnew_safe]
  iapply (iwp_evalValue_unOp_cast_transmute_noSafePtrs SpawnOblig TermPost tid self env (.Ptr new_ptr_ty) operand hno Φ P)
  iintro HP
  ihave H1 := hop $$ HP
  iapply wpi_wand $$ H1
  iintro %res1 ⟨%old_ptr_ty, %thin_ptr, ⟨%hv, %hold, %hold_mk, %haddr⟩, HΦ⟩
  rcases res1 with ⟨⟨v, old_ty⟩, th1⟩
  subst hv hold
  obtain ⟨bs_u8, _, henc_raw, _⟩ := encodePtr_eq_ret T thin_ptr haddr
  let bs : SpecList (AbstractByte (Memory.Provenance (BasicMem T))) :=
    SpecList.mapWithIdx bs_u8 fun i b =>
      AbstractByte.Init b (thin_ptr.provenance.map fun p => ⟨p, i⟩)
  have hlay_old : (Ty.Ptr old_ptr_ty).layout T = .ret (.Sized (Target.ptrSize T) (Target.ptrAlign T)) := by
    simp [Ty.layout, hold_mk]; rfl
  have hlay_new : (Ty.Ptr new_ptr_ty).layout T = .ret (.Sized (Target.ptrSize T) (Target.ptrAlign T)) := by
    simp [Ty.layout, hnew_mk]; rfl
  have henc_old : Ty.encode T (.Ptr old_ptr_ty) (.Ptr (thin_ptr.widen none)) = .ret bs := by
    unfold Ty.encode
    have hwp : old_ptr_ty.asWidePair T = .ret none := by simp [PtrType.asWidePair, hold_mk]; rfl
    simp only [hwp, ThinPointer.widen, Option.isNone_none, assertM, ↓reduceIte, pure_bind]
    exact henc_raw
  have hdec_ptr : OptionT.run (decodePtr T bs) = .ret (some thin_ptr) :=
    decodePtr_encodePtr_ret T thin_ptr bs ((runPanic_eq_ok_iff _ _).mpr henc_raw)
  have hdec_new : OptionT.run (Ty.decode T (.Ptr new_ptr_ty) bs) =
      .ret (some (.Ptr (thin_ptr.widen none))) := by
    unfold Ty.decode
    have hwp : new_ptr_ty.asWidePair T = .ret none := by simp [PtrType.asWidePair, hnew_mk]; rfl
    simp only [OptionT.run_bind, hwp]
    change OptionT.run (do let ptr ← decodePtr T bs; return Value.Ptr (ptr.widen none)) = _
    simp only [OptionT.run_bind, hdec_ptr, Pure.pure, Option.elimM]; rfl
  iexists (Target.ptrAlign T), (Target.ptrAlign T), (Target.ptrSize T), bs, (.Ptr (thin_ptr.widen none))
  isplitr [HΦ]
  · ipureintro; exact ⟨hlay_old, hlay_new, henc_old, hdec_new⟩
  isplitr [HΦ]
  · unfold val_valid ptr_valid
    isplitr; · ipureintro; exact haddr
    isplitr; · ipureintro; rw [hnew_mk]; trivial
    rw [hnew_safe]
    cases new_ptr_ty with
    | VTablePtr tn => exact absurd rfl (hnot_vt tn)
    | FnPtr => exact absurd rfl hnot_fn
    | _ => itrivial
  iintro _; iexact HΦ

private theorem ptrType_eq_raw_elementCount {p : PtrType}
    (hmk : p.metaKind = .ElementCount) (hsafe : p.safePointee = none) :
    p = .Raw .ElementCount := by
  cases p with
  | Raw mk => simp [PtrType.metaKind] at hmk; subst hmk; rfl
  | Ref _ _ | Box _ => simp [PtrType.safePointee] at hsafe
  | FnPtr | VTablePtr _ => simp [PtrType.metaKind] at hmk

/-- Specialized transmute corollary for wide raw slice pointers (`*const [T] ↔ *mut [U]`,
`metaKind = .ElementCount`, `safePointee = none`). -/
theorem iwp_evalValue_unOp_cast_transmute_rawSlicePtr {T : Type} [Target T]
    (hwide : Target.WidePtrWf T)
    {hlc : HasLC} {GF : BundledGFunctors}
    [InvGS_gen hlc GF] [BasicMemGS T GF] [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF]
    (SpawnOblig : ThreadId → Thread (BasicMem T) → IProp GF)
    (TermPost : TerminationInfo → IProp GF) (tid : ThreadId) {Ms : CoPset}
    (self : Thread (BasicMem T)) (env : GlobalEnv (BasicMem T))
    (new_ptr_ty : PtrType) (operand : ValueExpr)
    (hwf : (Ty.Ptr (.Raw .ElementCount)).Wf T env.prog)
    (hnew_mk : new_ptr_ty.metaKind = .ElementCount)
    (hnew_safe : new_ptr_ty.safePointee = none)
    (Φ : (Value (BasicProvenance Unit) × Ty) × Thread (BasicMem T) → IProp GF)
    (P : IProp GF)
    (hop : P ⊢ WPi (embedLangStep tid (self.evalValueLang env operand).run) @>
      langH T SpawnOblig NoErrPost; Ms
      {{ fun ((v, old_ty), th1) => iprop(∃ old_ptr_ty thin_ptr count,
        ⌜v = .Ptr (ThinPointer.widen thin_ptr (some (.ElementCount count))) ∧
          old_ty = .Ptr old_ptr_ty ∧
          old_ptr_ty.metaKind = .ElementCount ∧
          old_ptr_ty.safePointee = none ∧
          SpecInt.inBounds thin_ptr.addr .Unsigned (Target.ptrSize T) = true ∧
          (IntType.usizeTy T).canRepresent count = true⌝ ∗
        Φ ((.Ptr (ThinPointer.widen thin_ptr (some (.ElementCount count))), .Ptr new_ptr_ty), th1)) }}) :
    P ⊢ WPi (embedLangStep tid (self.evalValueLang env (.UnOp (.Cast (.Transmute (.Ptr new_ptr_ty))) operand)).run) @>
      langH T SpawnOblig TermPost; Ms {{ Φ }} := by
  have hnew_eq : new_ptr_ty = .Raw .ElementCount := ptrType_eq_raw_elementCount hnew_mk hnew_safe
  subst hnew_eq
  have hno : (Ty.Ptr (.Raw .ElementCount)).hasNoSafePtrs = true := by
    simp [Ty.hasNoSafePtrs, PtrType.safePointee]
  iapply (iwp_evalValue_unOp_cast_transmute_noSafePtrs SpawnOblig TermPost tid self env
    (.Ptr (.Raw .ElementCount)) operand hno Φ P)
  iintro HP
  ihave H1 := hop $$ HP
  iapply wpi_wand $$ H1
  iintro %res1 ⟨%old_ptr_ty, %thin_ptr, %count,
    ⟨%hv, %hold, %hold_mk, %hold_safe, %haddr, %hcnt⟩, HΦ⟩
  rcases res1 with ⟨⟨v, old_ty⟩, th1⟩
  have hold_eq : old_ptr_ty = .Raw .ElementCount := ptrType_eq_raw_elementCount hold_mk hold_safe
  subst hv hold hold_eq
  let wptr : Pointer (Memory.Provenance (BasicMem T)) := thin_ptr.widen (some (.ElementCount count))
  have hvv : ValueValid T env.prog (.Ptr wptr) (.Ptr (.Raw .ElementCount)) := by
    unfold ValueValid
    exact ⟨haddr, hcnt, trivial⟩
  obtain ⟨bs, henc⟩ := ty_encode_exists T hwide env.prog (.Ptr (.Raw .ElementCount)) (.Ptr wptr) hwf hvv
  have hdec := Ty.decode_encode_roundtrip_ret env.prog (.Ptr (.Raw .ElementCount)) (.Ptr wptr) bs
    hwf hvv (by rw [henc]; rfl)
  have hmul2 : (Target.ptrSize T).mulM 2 = .ret ((Target.ptrSize T).mulNat 2) := by
    unfold Size.mulM Size.fromBytes
    have hnn : ¬ ((Target.ptrSize T).bytes * 2 < 0) :=
      Int.not_lt.mpr (Int.mul_nonneg (Int.natCast_nonneg _) (by omega))
    simp only [hnn, ↓reduceIte, Option.unwrapM, Pure.pure]
    congr 1
  have hlay : (Ty.Ptr (.Raw .ElementCount)).layout T =
      .ret (.Sized ((Target.ptrSize T).mulNat 2) (Target.ptrAlign T)) := by
    unfold Ty.layout
    rw [ite_eq_right (by intro h; cases h)]
    change Specr.ITree.bind ((Target.ptrSize T).mulM 2) _ = _
    rw [hmul2]; rfl
  iexists (Target.ptrAlign T), (Target.ptrAlign T), ((Target.ptrSize T).mulNat 2), bs, (.Ptr wptr)
  isplitr [HΦ]
  · ipureintro; exact ⟨hlay, hlay, henc, hdec⟩
  isplitr [HΦ]
  · unfold val_valid ptr_valid
    isplitr; · ipureintro; exact haddr
    isplitr; · ipureintro; exact hcnt
    dsimp only [PtrType.safePointee]
    itrivial
  iintro _; iexact HΦ

/-- Extracting the thin pointer from a thin or wide pointer (`UnOp.GetThinPointer`). -/
theorem iwp_evalValue_unOp_getThinPointer {T : Type} [Target T]
    {hlc : HasLC} {GF : BundledGFunctors}
    [InvGS_gen hlc GF] [BasicMemGS T GF] [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF]
    (SpawnOblig : ThreadId → Thread (BasicMem T) → IProp GF)
    (TermPost : TerminationInfo → IProp GF) (tid : ThreadId) {Ms : CoPset}
    (self : Thread (BasicMem T)) (env : GlobalEnv (BasicMem T))
    (operand : ValueExpr)
    (Φ : (Value (BasicProvenance Unit) × Ty) × Thread (BasicMem T) → IProp GF)
    (P : IProp GF)
    (hop : P ⊢ WPi (embedLangStep tid (self.evalValueLang env operand).run) @>
      langH T SpawnOblig NoErrPost; Ms
      {{ fun ((v, ty), th1) => iprop(∃ ptr ptr_ty,
        ⌜v = .Ptr ptr ∧ ty = .Ptr ptr_ty⌝ ∗
        Φ ((.Ptr { ptr with metadata := none }, .Ptr (.Raw .None)), th1)) }}) :
    P ⊢ WPi (embedLangStep tid (self.evalValueLang env (.UnOp .GetThinPointer operand)).run) @>
      langH T SpawnOblig TermPost; Ms {{ Φ }} := by
  iintro HP
  unfold Thread.evalValueLang
  iapply (wpi_lang_noErr_bind SpawnOblig TermPost tid Ms Ms Ms)
  ihave H1 := hop $$ HP
  iapply wpi_wand $$ H1
  iintro %res1 ⟨%ptr, %ptr_ty, ⟨%hv, %hty⟩, HΦ⟩
  rcases res1 with ⟨⟨v, ty⟩, th1⟩
  subst hv hty
  dsimp only
  rw [evalUnOpLang_getThinPointer env ptr ptr_ty, pure_bind, embedLangStep_pure]
  iapply wpi_pure; iexact HΦ

/-- Extracting `ElementCount` metadata from a slice pointer (`UnOp.GetMetadata`). -/
theorem iwp_evalValue_unOp_getMetadata {T : Type} [Target T]
    {hlc : HasLC} {GF : BundledGFunctors}
    [InvGS_gen hlc GF] [BasicMemGS T GF] [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF]
    (SpawnOblig : ThreadId → Thread (BasicMem T) → IProp GF)
    (TermPost : TerminationInfo → IProp GF) (tid : ThreadId) {Ms : CoPset}
    (self : Thread (BasicMem T)) (env : GlobalEnv (BasicMem T))
    (operand : ValueExpr)
    (Φ : (Value (BasicProvenance Unit) × Ty) × Thread (BasicMem T) → IProp GF)
    (P : IProp GF)
    (hop : P ⊢ WPi (embedLangStep tid (self.evalValueLang env operand).run) @>
      langH T SpawnOblig NoErrPost; Ms
      {{ fun ((v, ty), th1) => iprop(∃ ptr ptr_ty count,
        ⌜v = .Ptr ptr ∧ ty = .Ptr ptr_ty ∧
          ptr_ty.metaKind = .ElementCount ∧
          ptr.metadata = some (.ElementCount count) ∧
          (IntType.usizeTy T).canRepresent count = true⌝ ∗
        Φ ((.Int count, .Int (IntType.usizeTy T)), th1)) }}) :
    P ⊢ WPi (embedLangStep tid (self.evalValueLang env (.UnOp .GetMetadata operand)).run) @>
      langH T SpawnOblig TermPost; Ms {{ Φ }} := by
  iintro HP
  unfold Thread.evalValueLang
  iapply (wpi_lang_noErr_bind SpawnOblig TermPost tid Ms Ms Ms)
  ihave H1 := hop $$ HP
  iapply wpi_wand $$ H1
  iintro %res1 ⟨%ptr, %ptr_ty, %count, ⟨%hv, %hty, %hmk, %hmeta, %hrep⟩, HΦ⟩
  rcases res1 with ⟨⟨v, ty⟩, th1⟩
  subst hv hty
  have hev : env.evalUnOpLang .GetMetadata (.Ptr ptr, .Ptr ptr_ty) =
      pure (.Int count, .Int (IntType.usizeTy T)) := by
    unfold GlobalEnv.evalUnOpLang
    dsimp only
    have h1 : (liftM (ptr_ty.metaKind.encodeAsValue ptr.metadata) :
        LangStepM (BasicMem T) (Value (BasicProvenance Unit))) = pure (.Int count) := by
      change Specr.ITree.liftPanic (Functor.map Except.ok _) = _
      rw [hmk, hmeta]; rfl
    have h2 : ptr_ty.metaKind.ty (Memory.T (BasicMem T)) = .Int (IntType.usizeTy T) := by
      rw [hmk]; rfl
    have hck : (ResultPanicM.unwrapM (env.checkValue (.Int count) (.Int (IntType.usizeTy T))) :
        PanicM Unit) = .ret () := by
      unfold ResultPanicM.unwrapM GlobalEnv.checkValue ensureElseUb
      simp only [hrep, Bool.not_true, Bool.false_eq_true, ↓reduceIte]; rfl
    have hck_lift : (liftM (ResultPanicM.unwrapM (env.checkValue (.Int count) (.Int (IntType.usizeTy T)))) :
        LangStepM (BasicMem T) Unit) = pure () := by
      change Specr.ITree.liftPanic (Functor.map Except.ok _) = _
      rw [hck]; rfl
    rw [h1, pure_bind, h2, hck_lift, pure_bind]
  dsimp only
  rw [hev, pure_bind, embedLangStep_pure]
  iapply wpi_pure; iexact HΦ

private theorem ty_layout_sized_metaKind_none (T : Type) [Target T] (ty : Ty) (sz : Size) (al : Align)
    (hlay : ty.layout T = .ret (.Sized sz al)) : ty.metaKind = .None := by
  cases ty with
  | Int _ | Bool | Ptr _ | PatternedPrim _ _ => rfl
  | Tuple _ _ unsized =>
    cases unsized with
    | none => rfl
    | some tail =>
      unfold Ty.layout at hlay
      cases hl : tail.layout T with
      | ret l =>
        rw [hl] at hlay
        simp only [Bind.bind, Specr.ITree.bind] at hlay
        cases hlay
      | vis q k =>
        rw [hl] at hlay
        simp only [Bind.bind, Specr.ITree.bind] at hlay
        cases hlay
  | Array _ _ => rfl
  | Slice elem =>
    unfold Ty.layout at hlay
    cases hl : elem.layout T with
    | ret l =>
      rw [hl] at hlay
      cases l <;> simp only [Bind.bind, Specr.ITree.bind, LayoutStrategy.expectSize,
        LayoutStrategy.expectAlign, specPanic] at hlay <;> cases hlay
    | vis q k =>
      rw [hl] at hlay
      simp only [Bind.bind, Specr.ITree.bind] at hlay
      cases hlay
  | Union _ _ _ _ | Enum _ _ _ _ _ => rfl
  | TraitObject _ => unfold Ty.layout at hlay; cases hlay

/-- Computing size of a sized type (`UnOp.ComputeSize ty` with unit metadata `()`). -/
theorem iwp_evalValue_unOp_computeSize_sized {T : Type} [Target T]
    {hlc : HasLC} {GF : BundledGFunctors}
    [InvGS_gen hlc GF] [BasicMemGS T GF] [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF]
    (SpawnOblig : ThreadId → Thread (BasicMem T) → IProp GF)
    (TermPost : TerminationInfo → IProp GF) (tid : ThreadId) {Ms : CoPset}
    (self : Thread (BasicMem T)) (env : GlobalEnv (BasicMem T))
    (ty : Ty) (operand : ValueExpr)
    (Φ : (Value (BasicProvenance Unit) × Ty) × Thread (BasicMem T) → IProp GF)
    (P : IProp GF)
    (hop : P ⊢ WPi (embedLangStep tid (self.evalValueLang env operand).run) @>
      langH T SpawnOblig NoErrPost; Ms
      {{ fun ((v, _), th1) => iprop(∃ sz al,
        ⌜v = unitValue ∧ ty.layout T = .ret (.Sized sz al)⌝ ∗
        Φ ((.Int sz.bytes, .Int (IntType.usizeTy T)), th1)) }}) :
    P ⊢ WPi (embedLangStep tid (self.evalValueLang env (.UnOp (.ComputeSize ty) operand)).run) @>
      langH T SpawnOblig TermPost; Ms {{ Φ }} := by
  iintro HP
  unfold Thread.evalValueLang
  iapply (wpi_lang_noErr_bind SpawnOblig TermPost tid Ms Ms Ms)
  ihave H1 := hop $$ HP
  iapply wpi_wand $$ H1
  iintro %res1 ⟨%sz, %al, ⟨%hv, %hlay⟩, HΦ⟩
  rcases res1 with ⟨⟨v, op_ty⟩, th1⟩
  subst hv
  have hmk : ty.metaKind = .None := ty_layout_sized_metaKind_none T ty sz al hlay
  have hev : env.evalUnOpLang (.ComputeSize ty) (unitValue, op_ty) =
      pure (.Int sz.bytes, .Int (IntType.usizeTy T)) := by
    unfold GlobalEnv.evalUnOpLang
    dsimp only
    have h1 : (liftM (ty.metaKind.decodeValue (unitValue : Value (BasicProvenance Unit))) :
        LangStepM (BasicMem T) (Option (PointerMeta (BasicProvenance Unit)))) = pure none := by
      change Specr.ITree.liftPanic (Functor.map Except.ok _) = _
      rw [hmk]; rfl
    have h2 : (liftM (ty.layout (Memory.T (BasicMem T))) : LangStepM (BasicMem T) LayoutStrategy) =
        pure (.Sized sz al) := by
      change Specr.ITree.liftPanic (Functor.map Except.ok (ty.layout T)) = _
      rw [hlay]; rfl
    have h3 : (liftM (env.computeSize (.Sized sz al) none) : LangStepM (BasicMem T) Size) = pure sz := by
      rfl
    rw [h1, pure_bind, h2, pure_bind, h3, pure_bind]; rfl
  dsimp only
  rw [hev, pure_bind, embedLangStep_pure]
  iapply wpi_pure; iexact HΦ

/-- Computing alignment of a sized type (`UnOp.ComputeAlign ty` with unit metadata `()`). -/
theorem iwp_evalValue_unOp_computeAlign_sized {T : Type} [Target T]
    {hlc : HasLC} {GF : BundledGFunctors}
    [InvGS_gen hlc GF] [BasicMemGS T GF] [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF]
    (SpawnOblig : ThreadId → Thread (BasicMem T) → IProp GF)
    (TermPost : TerminationInfo → IProp GF) (tid : ThreadId) {Ms : CoPset}
    (self : Thread (BasicMem T)) (env : GlobalEnv (BasicMem T))
    (ty : Ty) (operand : ValueExpr)
    (Φ : (Value (BasicProvenance Unit) × Ty) × Thread (BasicMem T) → IProp GF)
    (P : IProp GF)
    (hop : P ⊢ WPi (embedLangStep tid (self.evalValueLang env operand).run) @>
      langH T SpawnOblig NoErrPost; Ms
      {{ fun ((v, _), th1) => iprop(∃ sz al,
        ⌜v = unitValue ∧ ty.layout T = .ret (.Sized sz al)⌝ ∗
        Φ ((.Int al.bytes, .Int (IntType.usizeTy T)), th1)) }}) :
    P ⊢ WPi (embedLangStep tid (self.evalValueLang env (.UnOp (.ComputeAlign ty) operand)).run) @>
      langH T SpawnOblig TermPost; Ms {{ Φ }} := by
  iintro HP
  unfold Thread.evalValueLang
  iapply (wpi_lang_noErr_bind SpawnOblig TermPost tid Ms Ms Ms)
  ihave H1 := hop $$ HP
  iapply wpi_wand $$ H1
  iintro %res1 ⟨%sz, %al, ⟨%hv, %hlay⟩, HΦ⟩
  rcases res1 with ⟨⟨v, op_ty⟩, th1⟩
  subst hv
  have hmk : ty.metaKind = .None := ty_layout_sized_metaKind_none T ty sz al hlay
  have hev : env.evalUnOpLang (.ComputeAlign ty) (unitValue, op_ty) =
      pure (.Int al.bytes, .Int (IntType.usizeTy T)) := by
    unfold GlobalEnv.evalUnOpLang
    dsimp only
    have h1 : (liftM (ty.metaKind.decodeValue (unitValue : Value (BasicProvenance Unit))) :
        LangStepM (BasicMem T) (Option (PointerMeta (BasicProvenance Unit)))) = pure none := by
      change Specr.ITree.liftPanic (Functor.map Except.ok _) = _
      rw [hmk]; rfl
    have h2 : (liftM (ty.layout (Memory.T (BasicMem T))) : LangStepM (BasicMem T) LayoutStrategy) =
        pure (.Sized sz al) := by
      change Specr.ITree.liftPanic (Functor.map Except.ok (ty.layout T)) = _
      rw [hlay]; rfl
    have h3 : (liftM (env.computeAlign (.Sized sz al) none) : LangStepM (BasicMem T) Align) = pure al := by
      rfl
    rw [h1, pure_bind, h2, pure_bind, h3, pure_bind]; rfl
  dsimp only
  rw [hev, pure_bind, embedLangStep_pure]
  iapply wpi_pure; iexact HΦ

private theorem size_mulM_of_nonneg (s : Size) (n : Int) (hn : 0 ≤ n) :
    s.mulM n = .ret ⟨s.bytesNat * n.toNat⟩ := by
  unfold Size.mulM Size.fromBytes
  have hce : n = Int.ofNat n.toNat := (Int.toNat_of_nonneg hn).symm
  have hnn : ¬ (s.bytes * n < 0) := Int.not_lt.mpr (Int.mul_nonneg (Int.natCast_nonneg _) hn)
  simp only [hnn, ↓reduceIte, Option.unwrapM, Pure.pure]
  congr 1; congr 1
  change (s.bytes * n).toNat = s.bytesNat * n.toNat
  conv => lhs; arg 1; arg 2; rw [hce]
  change (Int.ofNat s.bytesNat * Int.ofNat n.toNat).toNat = _
  simp only [Int.ofNat_eq_natCast, ← Int.natCast_mul, Int.toNat_natCast]

private theorem size_mulNat_bytes (s : Size) (n : Int) (hn : 0 ≤ n) :
    (⟨s.bytesNat * n.toNat⟩ : Size).bytes = s.bytes * n := by
  have hce : n = Int.ofNat n.toNat := (Int.toNat_of_nonneg hn).symm
  change (Int.ofNat (s.bytesNat * n.toNat)) = s.bytes * n
  conv => rhs; arg 2; rw [hce]
  change Int.ofNat (s.bytesNat * n.toNat) = Int.ofNat s.bytesNat * Int.ofNat n.toNat
  simp only [Int.ofNat_eq_natCast, Int.natCast_mul]

/-- Computing size of a slice type (`UnOp.ComputeSize (.Slice elem_ty)` with element count). -/
theorem iwp_evalValue_unOp_computeSize_slice {T : Type} [Target T]
    {hlc : HasLC} {GF : BundledGFunctors}
    [InvGS_gen hlc GF] [BasicMemGS T GF] [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF]
    (SpawnOblig : ThreadId → Thread (BasicMem T) → IProp GF)
    (TermPost : TerminationInfo → IProp GF) (tid : ThreadId) {Ms : CoPset}
    (self : Thread (BasicMem T)) (env : GlobalEnv (BasicMem T))
    (elem_ty : Ty) (operand : ValueExpr)
    (Φ : (Value (BasicProvenance Unit) × Ty) × Thread (BasicMem T) → IProp GF)
    (P : IProp GF)
    (hop : P ⊢ WPi (embedLangStep tid (self.evalValueLang env operand).run) @>
      langH T SpawnOblig NoErrPost; Ms
      {{ fun ((v, _), th1) => iprop(∃ count elem_size elem_align,
        ⌜v = .Int count ∧ 0 ≤ count ∧
          elem_ty.layout T = .ret (.Sized elem_size elem_align)⌝ ∗
        Φ ((.Int (elem_size.bytes * count), .Int (IntType.usizeTy T)), th1)) }}) :
    P ⊢ WPi (embedLangStep tid (self.evalValueLang env (.UnOp (.ComputeSize (.Slice elem_ty)) operand)).run) @>
      langH T SpawnOblig TermPost; Ms {{ Φ }} := by
  iintro HP
  unfold Thread.evalValueLang
  iapply (wpi_lang_noErr_bind SpawnOblig TermPost tid Ms Ms Ms)
  ihave H1 := hop $$ HP
  iapply wpi_wand $$ H1
  iintro %res1 ⟨%count, %elem_size, %elem_align, ⟨%hv, %hcnt, %helay⟩, HΦ⟩
  rcases res1 with ⟨⟨v, op_ty⟩, th1⟩
  subst hv
  have hlay_slice : (Ty.Slice elem_ty).layout T = .ret (.Slice elem_size elem_align) := by
    unfold Ty.layout
    change Specr.ITree.bind (elem_ty.layout T) _ = _
    rw [helay]; rfl
  have hmul := size_mulM_of_nonneg elem_size count hcnt
  have hbytes := size_mulNat_bytes elem_size count hcnt
  have hev : env.evalUnOpLang (.ComputeSize (.Slice elem_ty)) (.Int count, op_ty) =
      pure (.Int (elem_size.bytes * count), .Int (IntType.usizeTy T)) := by
    unfold GlobalEnv.evalUnOpLang
    dsimp only
    have h1 : (liftM ((Ty.Slice elem_ty).metaKind.decodeValue (.Int count : Value (BasicProvenance Unit))) :
        LangStepM (BasicMem T) (Option (PointerMeta (BasicProvenance Unit)))) =
        pure (some (.ElementCount count)) := rfl
    have h2 : (liftM ((Ty.Slice elem_ty).layout (Memory.T (BasicMem T))) :
        LangStepM (BasicMem T) LayoutStrategy) = pure (.Slice elem_size elem_align) := by
      change Specr.ITree.liftPanic (Functor.map Except.ok ((Ty.Slice elem_ty).layout T)) = _
      rw [hlay_slice]; rfl
    have h3 : (liftM (env.computeSize (.Slice elem_size elem_align) (some (.ElementCount count))) :
        LangStepM (BasicMem T) Size) = pure ⟨elem_size.bytesNat * count.toNat⟩ := by
      change Specr.ITree.liftPanic (Functor.map Except.ok _) = _
      unfold GlobalEnv.computeSize LayoutStrategy.computeSizeAndAlign
      rw [hmul]; rfl
    rw [h1, pure_bind, h2, pure_bind, h3, pure_bind, hbytes]; rfl
  dsimp only
  rw [hev, pure_bind, embedLangStep_pure]
  iapply wpi_pure; iexact HΦ

/-- Computing alignment of a slice type (`UnOp.ComputeAlign (.Slice elem_ty)` with element count). -/
theorem iwp_evalValue_unOp_computeAlign_slice {T : Type} [Target T]
    {hlc : HasLC} {GF : BundledGFunctors}
    [InvGS_gen hlc GF] [BasicMemGS T GF] [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF]
    (SpawnOblig : ThreadId → Thread (BasicMem T) → IProp GF)
    (TermPost : TerminationInfo → IProp GF) (tid : ThreadId) {Ms : CoPset}
    (self : Thread (BasicMem T)) (env : GlobalEnv (BasicMem T))
    (elem_ty : Ty) (operand : ValueExpr)
    (Φ : (Value (BasicProvenance Unit) × Ty) × Thread (BasicMem T) → IProp GF)
    (P : IProp GF)
    (hop : P ⊢ WPi (embedLangStep tid (self.evalValueLang env operand).run) @>
      langH T SpawnOblig NoErrPost; Ms
      {{ fun ((v, _), th1) => iprop(∃ count elem_size elem_align,
        ⌜v = .Int count ∧ 0 ≤ count ∧
          elem_ty.layout T = .ret (.Sized elem_size elem_align)⌝ ∗
        Φ ((.Int elem_align.bytes, .Int (IntType.usizeTy T)), th1)) }}) :
    P ⊢ WPi (embedLangStep tid (self.evalValueLang env (.UnOp (.ComputeAlign (.Slice elem_ty)) operand)).run) @>
      langH T SpawnOblig TermPost; Ms {{ Φ }} := by
  iintro HP
  unfold Thread.evalValueLang
  iapply (wpi_lang_noErr_bind SpawnOblig TermPost tid Ms Ms Ms)
  ihave H1 := hop $$ HP
  iapply wpi_wand $$ H1
  iintro %res1 ⟨%count, %elem_size, %elem_align, ⟨%hv, %hcnt, %helay⟩, HΦ⟩
  rcases res1 with ⟨⟨v, op_ty⟩, th1⟩
  subst hv
  have hlay_slice : (Ty.Slice elem_ty).layout T = .ret (.Slice elem_size elem_align) := by
    unfold Ty.layout
    change Specr.ITree.bind (elem_ty.layout T) _ = _
    rw [helay]; rfl
  have hmul := size_mulM_of_nonneg elem_size count hcnt
  have hev : env.evalUnOpLang (.ComputeAlign (.Slice elem_ty)) (.Int count, op_ty) =
      pure (.Int elem_align.bytes, .Int (IntType.usizeTy T)) := by
    unfold GlobalEnv.evalUnOpLang
    dsimp only
    have h1 : (liftM ((Ty.Slice elem_ty).metaKind.decodeValue (.Int count : Value (BasicProvenance Unit))) :
        LangStepM (BasicMem T) (Option (PointerMeta (BasicProvenance Unit)))) =
        pure (some (.ElementCount count)) := rfl
    have h2 : (liftM ((Ty.Slice elem_ty).layout (Memory.T (BasicMem T))) :
        LangStepM (BasicMem T) LayoutStrategy) = pure (.Slice elem_size elem_align) := by
      change Specr.ITree.liftPanic (Functor.map Except.ok ((Ty.Slice elem_ty).layout T)) = _
      rw [hlay_slice]; rfl
    have h3 : (liftM (env.computeAlign (.Slice elem_size elem_align) (some (.ElementCount count))) :
        LangStepM (BasicMem T) Align) = pure elem_align := by
      change Specr.ITree.liftPanic (Functor.map Except.ok _) = _
      unfold GlobalEnv.computeAlign LayoutStrategy.computeSizeAndAlign
      rw [hmul]; rfl
    rw [h1, pure_bind, h2, pure_bind, h3, pure_bind]; rfl
  dsimp only
  rw [hev, pure_bind, embedLangStep_pure]
  iapply wpi_pure; iexact HΦ

end UnOpWP

section SlicePlaceWP

/-- Slice indexing (`PlaceExpr.Index rootExpr indexExpr`) when `root` has type `.Slice elem_ty`
and `root.ptr.metadata = some (.ElementCount count)`, discharging bounds check `0 ≤ index < count`,
offset computation `offset = elem_size * index`, and `ptr_inbounds_alive`. -/
theorem iwp_evalPlace_index_slice {T : Type} [Target T]
    {hlc : HasLC} {GF : BundledGFunctors}
    [InvGS_gen hlc GF] [BasicMemGS T GF] [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF]
    (SpawnOblig : ThreadId → Thread (BasicMem T) → IProp GF)
    (TermPost : TerminationInfo → IProp GF) (tid : ThreadId) {Ms : CoPset}
    (self : Thread (BasicMem T)) (env : GlobalEnv (BasicMem T))
    (rootExpr : PlaceExpr) (indexExpr : ValueExpr)
    (Φ : (Place (BasicProvenance Unit) × Ty) × Thread (BasicMem T) → IProp GF)
    (P : IProp GF)
    (hstep : P ⊢ WPi (embedLangStep tid (self.evalPlaceLang env rootExpr).run) @>
      langH T SpawnOblig NoErrPost; Ms
      {{ fun ((root, ty), th1) =>
        WPi (embedLangStep tid (th1.evalValueLang env indexExpr).run) @>
          langH T SpawnOblig NoErrPost; Ms
          {{ fun ((idxVal, _), th2) => iprop(∃ elem_ty count index elem_size elem_align dq,
            ⌜ty = .Slice elem_ty ∧
              root.ptr.metadata = some (.ElementCount count) ∧
              idxVal = .Int index ∧
              0 ≤ index ∧ index < count ∧
              elem_ty.layout T = .ret (.Sized elem_size elem_align) ∧
              SpecInt.inBounds (elem_size.bytes * index) .Signed (Target.ptrSize T) = true ∧
              SpecInt.inBounds (root.ptr.thin_pointer.addr + elem_size.bytes * index) .Unsigned
                (Target.ptrSize T) = true⌝ ∗
            ptr_inbounds_alive T root.ptr.thin_pointer (elem_size.bytes * index) dq ∗
            (ptr_inbounds_alive T root.ptr.thin_pointer (elem_size.bytes * index) dq -∗
              let ptr' : ThinPointer (BasicProvenance Unit) :=
                { addr := root.ptr.thin_pointer.addr + elem_size.bytes * index,
                  provenance := root.ptr.thin_pointer.provenance }
              Φ (({ root with ptr := ptr'.widen none }, elem_ty), th2))) }} }}) :
    P ⊢ WPi (embedLangStep tid (self.evalPlaceLang env (.Index rootExpr indexExpr)).run) @>
      langH T SpawnOblig TermPost; Ms {{ Φ }} := by
  iintro HP
  unfold Thread.evalPlaceLang
  iapply (wpi_lang_noErr_bind SpawnOblig TermPost tid Ms Ms Ms (self.evalPlaceLang env rootExpr))
  ihave H1 := hstep $$ HP
  iapply wpi_wand $$ H1
  iintro %res1 Hstep1
  rcases res1 with ⟨⟨root, ty⟩, th1⟩
  iapply (wpi_lang_noErr_bind SpawnOblig TermPost tid Ms Ms Ms (th1.evalValueLang env indexExpr))
  iapply wpi_wand $$ Hstep1
  iintro %res2 ⟨%elem_ty, %count, %index, %elem_size, %elem_align, %dq,
    ⟨%hty, %hmeta, %hidx, %hge, %hlt, %helay, %hinb_off, %hinb_res⟩, Hslice, Hwand⟩
  rcases res2 with ⟨⟨idxVal, _⟩, th2⟩
  subst hty hidx
  have hcnt_nn : 0 ≤ count := by omega
  have h0 : (decide (index < 0) || decide (index ≥ count)) = false := by simp; omega
  have h1 : (liftM (elem_ty.layout (Memory.T (BasicMem T))) : LangStepM (BasicMem T) LayoutStrategy) =
      pure (.Sized elem_size elem_align) := by
    change Specr.ITree.liftPanic (Functor.map Except.ok (elem_ty.layout T)) = _; rw [helay]; rfl
  have h2 : (liftM (LayoutStrategy.expectSize (.Sized elem_size elem_align)
      "WF ensures array & slice elements are sized") : LangStepM (BasicMem T) Size) = pure elem_size := rfl
  have hmul_idx := size_mulM_of_nonneg elem_size index hge
  have hmul_cnt := size_mulM_of_nonneg elem_size count hcnt_nn
  have hbytes_idx := size_mulNat_bytes elem_size index hge
  have h3 : (liftM (elem_size.mulM index) : LangStepM (BasicMem T) Size) =
      pure ⟨elem_size.bytesNat * index.toNat⟩ := by
    change Specr.ITree.liftPanic (Functor.map Except.ok _) = _; rw [hmul_idx]; rfl
  have hlay_slice : (Ty.Slice elem_ty).layout T = .ret (.Slice elem_size elem_align) := by
    unfold Ty.layout
    change Specr.ITree.bind (elem_ty.layout T) _ = _
    rw [helay]; rfl
  have h4 : (liftM (Ty.layout (Memory.T (BasicMem T)) (.Slice elem_ty)) : LangStepM (BasicMem T) LayoutStrategy) =
      pure (.Slice elem_size elem_align) := by
    change Specr.ITree.liftPanic (Functor.map Except.ok ((Ty.Slice elem_ty).layout T)) = _
    rw [hlay_slice]; rfl
  have h5 : (liftM (env.computeSize (.Slice elem_size elem_align) (some (.ElementCount count))) :
      LangStepM (BasicMem T) Size) = pure ⟨elem_size.bytesNat * count.toNat⟩ := by
    change Specr.ITree.liftPanic (Functor.map Except.ok _) = _
    unfold GlobalEnv.computeSize LayoutStrategy.computeSizeAndAlign
    rw [hmul_cnt]; rfl
  have hle_sz : (⟨elem_size.bytesNat * index.toNat⟩ : Size) ≤ ⟨elem_size.bytesNat * count.toNat⟩ := by
    change elem_size.bytesNat * index.toNat ≤ elem_size.bytesNat * count.toNat
    exact Nat.mul_le_mul_left _ (by omega)
  have h6 : (liftM (assertM ((⟨elem_size.bytesNat * index.toNat⟩ : Size) ≤ ⟨elem_size.bytesNat * count.toNat⟩)
      "sanity check: the indexed offset should not be outside what the type allows.") :
      LangStepM (BasicMem T) Unit) = pure () := by simp [hle_sz, assertM]
  dsimp only
  rw [hmeta]; dsimp only; rw [pure_bind]; dsimp only
  rw [h0]; simp only [Bool.false_eq_true, ↓reduceIte]
  rw [h1, pure_bind, h2, pure_bind, h3, pure_bind, h4, pure_bind, h5, pure_bind, h6, pure_bind]
  rw [hbytes_idx]
  iapply (wpi_lang_noErr_bind SpawnOblig TermPost tid Ms Ms Ms
    (env.ptrOffsetInboundsLang root.ptr.thin_pointer (elem_size.bytes * index)))
  ihave H2 := iwp_ptrOffsetInboundsLang SpawnOblig NoErrPost tid (Ms := Ms) env
    root.ptr.thin_pointer (elem_size.bytes * index) dq hinb_off hinb_res $$ Hslice
  iapply wpi_wand $$ H2
  iintro %p' ⟨%hp', Hslice'⟩
  subst hp'
  rw [embedLangStep_pure]
  iapply wpi_pure
  iapply Hwand $$ Hslice'

end SlicePlaceWP

end MiniRust.Iris
