/-
  Layer-2 `HiTyRel` Constructors, Primitive Instances, and Derived Transport Laws
  (`Aeneas.HiRel.HiTyRelLaws`).

  Implements `M12` over untouched Layer-3 `SemCtx.empty`:
  - Section 1: `SemTyInterp` & `mkPrimSemTyInterp` structural, timeless, fractional-split,
      and `IsCopyInterp` / `IsShrCopyInterp` lemmas, plus `semTyInterp_char` and
      `semTyInterp_rawPtr`.
  - Section 2: Reusable Layer-2 0-step `HiTyRel` builders (`mkNoSafePtrHiTyRel`,
      `mkPureLeafHiTyRel`, `mkPrimHiTyRel`) and marker-class builders.
  - Section 3: Scalar bitwidth and representation bridges between `Aeneas.Std` (`UScalar`,
      `IScalar`) and `MiniRust.IntType`.
  - Section 4: Concrete primitive `HiTyRel` instances (`unitHiTyRel`, `boolHiTyRel`,
      `charHiTyRel`, `uScalarHiTyRel`, `iScalarHiTyRel`, `fnDefHiTyRel`, `rawPtrHiTyRel`)
      with `[HiCopy]`, `[HiPureDrop]`, `[HiSend]`, `[HiSync]`, and `[HiAgree]` instances
      and characterization lemmas.
  - Section 5: Derived `[HiCopy]`, `[HiSend]`, `[HiSync]`, `[HiAgree]`, `[HiPureDrop]`, and
      Layer 2+3 structural/transport laws (`hiOwnVal_dup`, `ownRel_dup`, `copy_ownHiPlace`, etc.).
-/
import Proofs.Aeneas.HiRel.HiTyRelDefs
import Proofs.Aeneas.Std.ScalarDefs
import Proofs.LLBC.ValOwnPlaceIff
import Proofs.LLBC.ValCopy

set_option autoImplicit false
set_option relaxedAutoImplicit false

local stepindex Nat

namespace Aeneas.HiRel

open _root_.Iris _root_.Iris.Std _root_.Iris.BI _root_.Iris.ProofMode
open _root_.IrisITree
open _root_.Specr _root_.MiniRust _root_.MiniRust.Poly _root_.MiniRust.Iris _root_.LLBC

/-! ## Section 1: `SemTyInterp` & `mkPrimSemTyInterp` Structural Helpers -/

section PrimSemTyHelpers

variable {T : Type} [Target T] {GF : BundledGFunctors} {hlc : HasLC}
  [InvGS_gen hlc GF] [BasicMemGS T GF] [LLBCBaseGS GF]

section MkPrimLemmas

variable (pc : ProgCtx T) (rty : ResolvedTy)
  (hwf : LLBC.Poly.ResolvedTyWf T pc.env.prog rty)
  (hns : rty.isCycleStub = false)
  (P : LLBCVal → MrValue → Prop)
  (hValid : ∀ {v mv}, P v mv → ⊢@{IProp GF} val_valid T pc.env mv rty.ty)
  (hShare : ∀ {v mv}, P v mv → ShareRel v v)

@[simp] theorem mkPrimSemTyInterp_resolvedTy :
    (mkPrimSemTyInterp (GF := GF) pc rty hwf hns P hValid hShare).resolvedTy = rty := rfl

@[simp] theorem mkPrimSemTyInterp_concretizes (v : LLBCVal) (mv : MrValue) :
    (mkPrimSemTyInterp (GF := GF) pc rty hwf hns P hValid hShare).concretizes v mv =
      iprop(⌜P v mv⌝) := rfl

@[simp] theorem mkPrimSemTyInterp_ownNoAddr (γt : LLBCThreadId) (v : LLBCVal) :
    (mkPrimSemTyInterp (GF := GF) pc rty hwf hns P hValid hShare).ownNoAddr γt v =
      iprop(⌜∃ mv, P v mv⌝) := rfl

@[simp] theorem mkPrimSemTyInterp_unshareMask (v_sh : LLBCVal) :
    (mkPrimSemTyInterp (GF := GF) pc rty hwf hns P hValid hShare).unshareMask v_sh = ∅ := rfl

@[simp] theorem mkPrimSemTyInterp_shareSteps (v : LLBCVal) :
    (mkPrimSemTyInterp (GF := GF) pc rty hwf hns P hValid hShare).shareSteps v = 0 := rfl

@[simp] theorem mkPrimSemTyInterp_unshareSteps (v_sh : LLBCVal) :
    (mkPrimSemTyInterp (GF := GF) pc rty hwf hns P hValid hShare).unshareSteps v_sh = 0 := rfl

theorem mkPrimSemTyInterp_zeroShareSteps (v : LLBCVal) :
    (mkPrimSemTyInterp (GF := GF) pc rty hwf hns P hValid hShare).shareSteps v = 0 ∧
    (mkPrimSemTyInterp (GF := GF) pc rty hwf hns P hValid hShare).unshareSteps v = 0 :=
  ⟨rfl, rfl⟩

instance instTimelessMkPrimConcretizes (v : LLBCVal) (mv : MrValue) :
    Timeless (PROP := IProp GF)
      ((mkPrimSemTyInterp (GF := GF) pc rty hwf hns P hValid hShare).concretizes v mv) := by
  rw [mkPrimSemTyInterp_concretizes]; infer_instance

instance instPersistentMkPrimOwnNoAddr (γt : LLBCThreadId) (v : LLBCVal) :
    Persistent (PROP := IProp GF)
      ((mkPrimSemTyInterp (GF := GF) pc rty hwf hns P hValid hShare).ownNoAddr γt v) := by
  rw [mkPrimSemTyInterp_ownNoAddr]; infer_instance

instance instTimelessMkPrimOwnNoAddr (γt : LLBCThreadId) (v : LLBCVal) :
    Timeless (PROP := IProp GF)
      ((mkPrimSemTyInterp (GF := GF) pc rty hwf hns P hValid hShare).ownNoAddr γt v) := by
  rw [mkPrimSemTyInterp_ownNoAddr]; infer_instance

instance instTimelessMkPrimShrPlace (γt : LLBCThreadId) (q : Qp) (p : MrPlace) (u : LLBCVal) :
    Timeless (PROP := IProp GF)
      ((mkPrimSemTyInterp (GF := GF) pc rty hwf hns P hValid hShare).shrPlace γt q p u) := by
  unfold mkPrimSemTyInterp
  dsimp only
  split
  · infer_instance
  · cases u <;> infer_instance

/-- Timeless-core / persistent-spine decomposition for `mkPrimSemTyInterp.shrPlace`. -/
theorem mkPrimSemTyInterp_shrPlace_split_timeless (p : MrPlace) (u : LLBCVal) :
    ∃ (Spine : IProp GF) (Core : Qp → IProp GF),
      Persistent (PROP := IProp GF) Spine ∧ Fractional (PROP := IProp GF) Core ∧
      (∀ q, Timeless (PROP := IProp GF) (Core q)) ∧
      (∀ γt q,
        (mkPrimSemTyInterp (GF := GF) pc rty hwf hns P hValid hShare).shrPlace γt q p u ⊣⊢@{IProp GF}
          Spine ∗ Core q) := by
  let I := mkPrimSemTyInterp (GF := GF) pc rty hwf hns P hValid hShare
  let Core : Qp → IProp GF := fun q =>
    if u.hasOuterLoan then iprop(⌜False⌝)
    else match u with
    | .bot => iprop(⌜False⌝)
    | _ => iprop(∃ mv, live_place_pts T pc.env p (.own q) mv rty.ty ∗ ⌜P u mv⌝ ∗ ⌜∃ mv', P u mv'⌝)
  have hfrac : Fractional (PROP := IProp GF) Core := by
    constructor
    intro q₁ q₂
    dsimp only [Core]
    by_cases hno : u.hasOuterLoan = true
    · simp only [hno, ↓reduceIte]
      isplit
      · iintro %h; cases h
      · iintro ⟨%h, _⟩; ipureintro; exact h
    · have hno' : u.hasOuterLoan = false := Bool.eq_false_iff.mpr hno
      cases u with
      | bot =>
        simp only [hno', Bool.false_eq_true, ↓reduceIte]
        isplit
        · iintro %h; cases h
        · iintro ⟨%h, _⟩; ipureintro; exact h
      | _ =>
        simp only [hno', Bool.false_eq_true, ↓reduceIte]
        isplit
        · iintro ⟨%mv, Hpts, %hp, %hex⟩
          ihave ⟨Hp1, Hp2⟩ := (live_place_pts_split_iff pc.env p q₁ q₂ mv rty.ty).mp $$ Hpts
          isplitl [Hp1]
          · iexists mv; isplitl [Hp1]; · iexact Hp1
            isplitr <;> ipureintro <;> assumption
          · iexists mv; isplitl [Hp2]; · iexact Hp2
            isplitr <;> ipureintro <;> assumption
        · iintro ⟨⟨%mv₁, Hp1, %hp1, %hex1⟩, ⟨%mv₂, Hp2, %hp2, %hex2⟩⟩
          ihave %heq := live_place_pts_agree pc.env p (.own q₁) (.own q₂) mv₁ mv₂ rty.ty $$ Hp1 Hp2
          subst heq
          iexists mv₁
          isplitl [Hp1 Hp2]
          · iapply (live_place_pts_split_iff pc.env p q₁ q₂ mv₁ rty.ty).mpr
            iframe Hp1 Hp2
          · isplitr <;> ipureintro <;> assumption
  have htim : ∀ q, Timeless (PROP := IProp GF) (Core q) := fun q => by
    dsimp only [Core]
    split
    · infer_instance
    · cases u <;> infer_instance
  refine ⟨iprop(emp), Core, inferInstance, hfrac, htim, fun γt q => ?_⟩
  change I.shrPlace γt q p u ⊣⊢@{IProp GF} iprop(emp ∗ Core q)
  have heq : I.shrPlace γt q p u = Core q := rfl
  rw [heq]
  exact BI.emp_sep.symm

theorem mkPrimSemTyInterp_isCopyInterp :
    IsCopyInterp (mkPrimSemTyInterp (GF := GF) pc rty hwf hns P hValid hShare) := by
  intro γt v
  iintro #H
  isplitr <;> iexact H

theorem mkPrimSemTyInterp_isShrCopyInterp :
    IsShrCopyInterp pc (mkPrimSemTyInterp (GF := GF) pc rty hwf hns P hValid hShare) := by
  intro γt q p v_sh
  unfold mkPrimSemTyInterp
  dsimp only
  by_cases hno : v_sh.hasOuterLoan = true
  · simp only [hno, ↓reduceIte]
    iintro %hf; cases hf
  · have hno' : v_sh.hasOuterLoan = false := Bool.eq_false_iff.mpr hno
    simp only [hno', Bool.false_eq_true, ↓reduceIte]
    cases v_sh with
    | bot => iintro %hf; cases hf
    | loanMut ℓ => simp at hno'
    | loanShr ℓ snap => simp at hno'
    | _ =>
      all_goals
        iintro ⟨%mv, Hpts, %hp, %hex⟩
        iexists mv
        isplitr; · ipureintro; trivial
        isplitl [Hpts]; · iexact Hpts
        isplitr
        · iintro Hpts'
          iexists mv
          isplitl [Hpts']; · iexact Hpts'
          isplitr <;> ipureintro <;> assumption
        isplitr
        · ipureintro; exact hp
        · ipureintro; exact hex

end MkPrimLemmas

/-! ### `char` and `RawPtr` `SemTyInterp` Builders -/

/-- Pure niche validity predicate for Rust `char` (`UInt32` outside `[0xD800, 0xE000)` and `>= 0x110000`). -/
def charUInt32Valid (c : UInt32) : Prop :=
  [(0xD800, 0xE000), (0x110000, 0x100000000)].any
    (fun (s, e) => s ≤ Int.ofNat c.toNat && Int.ofNat c.toNat < e) = false

theorem charUInt32Valid_iff_isValidChar (c : UInt32) :
    charUInt32Valid c ↔ c.isValidChar := by
  unfold charUInt32Valid UInt32.isValidChar Nat.isValidChar
  simp only [List.any_cons, List.any_nil, Bool.or_false, Bool.or_eq_false_iff,
    Bool.and_eq_false_iff, decide_eq_false_iff_not, Int.ofNat_eq_natCast]
  have hlt : c.toNat < 0x100000000 := c.toNat_lt
  constructor
  · intro ⟨h1, h2⟩
    have hlt1 : c.toNat < 0x110000 := by omega
    by_cases hlo : c.toNat < 0xd800
    · exact Or.inl hlo
    · refine Or.inr ⟨?_, hlt1⟩
      rcases h1 with h1 | h1 <;> omega
  · intro h
    rcases h with h | ⟨h1, h2⟩
    · exact ⟨Or.inl (by omega), Or.inl (by omega)⟩
    · exact ⟨Or.inr (by omega), Or.inl (by omega)⟩

theorem char_val_charUInt32Valid (c : Char) : charUInt32Valid c.val :=
  (charUInt32Valid_iff_isValidChar c.val).mpr c.valid

theorem char_u32_canRepresent {c : UInt32} (h : charUInt32Valid c) :
    IntType.U32.canRepresent (Int.ofNat c.toNat) = true := by
  have _ := (charUInt32Valid_iff_isValidChar c).mp h
  have hc_lt : c.toNat < 2 ^ 32 := c.toNat_lt
  unfold IntType.canRepresent SpecInt.inBounds SpecInt.bringInBounds IntType.U32 Size.fromBytesConst
  simp only [Size.isZero, beq_iff_eq]
  have hne0 : (4 : Nat) ≠ 0 := by decide
  simp only [hne0, ↓reduceIte]
  change (Int.ofNat c.toNat == Int.emod (Int.ofNat c.toNat) (Int.ofNat (2 ^ (4 * 8)))) = true
  simp only [Int.ofNat_eq_natCast]
  have hlt_int : (c.toNat : Int) < ((2 ^ (4 * 8) : Nat) : Int) := by
    exact_mod_cast (by simpa using hc_lt : c.toNat < 2 ^ (4 * 8))
  have heq : Int.emod (c.toNat : Int) ((2 ^ (4 * 8) : Nat) : Int) = (c.toNat : Int) :=
    Int.emod_eq_of_lt (Int.natCast_nonneg c.toNat) hlt_int
  rw [heq, beq_self_eq_true]

/-- Canonical `ResolvedTy` for Rust `char` on target `T`. -/
def charResolvedTy (T : Type) [Target T] : ResolvedTy where
  ty := IntType.charType
  pointee := {
    layout := .Sized (Size.fromBytesConst 4) (min ⟨2⟩ (Target.intMaxAlign T))
    inhabited := true
    unsafe_cells := .Sized []
    freeze := true
    unpin := true
  }
  nominalKey := .char

theorem charResolvedTy_wf (pc : ProgCtx T) :
    LLBC.Poly.ResolvedTyWf T pc.env.prog (charResolvedTy T) := by
  have htwf := pc.polyTysWf.target_wf
  unfold LLBC.Poly.TargetBasicWf at htwf
  simp only [Bool.and_eq_true] at htwf
  have hv4 : Target.validSize T (Size.fromBytesConst 4) = true := htwf.1.1.1.2
  let al : Align := min ⟨2⟩ (Target.intMaxAlign T)
  have hal : IntType.U32.align? T = some al := rfl
  have hpow : SpecInt.isPowerOfTwo IntType.U32.size.bytes = true := rfl
  have hmod : IntType.U32.size.bytes % al.bytes = 0 := by
    change (4 : Int) % al.bytes = 0
    have hal_le : al.log2 ≤ 2 := by
      dsimp only [al]
      change (if (⟨2⟩ : Align) ≤ Target.intMaxAlign T then (⟨2⟩ : Align) else Target.intMaxAlign T).log2 ≤ 2
      split
      · exact Nat.le_refl 2
      · rename_i hnot
        have hlt : (Target.intMaxAlign T).log2 < 2 := Nat.lt_of_not_ge hnot
        exact Nat.le_of_lt hlt
    have hdvd : 2 ^ al.log2 ∣ 4 := by
      have h4 : (4 : Nat) = 2 ^ 2 := by decide
      rw [h4]
      exact Nat.pow_dvd_pow 2 hal_le
    have halbytes : al.bytes = Int.ofNat (2 ^ al.log2) := rfl
    rw [halbytes]
    exact Int.emod_eq_zero_of_dvd (Int.ofNat_dvd.mpr hdvd)
  have hmod_b : (IntType.U32.size.bytes % al.bytes == 0) = true := beq_iff_eq.mpr hmod
  have hwf_u32 : Ty.checkWf T pc.env.prog (.Int IntType.U32) = .ok () := by
    simp only [Ty.checkWf, IntType.checkWf, ensureWfPure, hpow, bind, Except.bind]
    show (do
      let some layout := Ty.layout? T (.Int IntType.U32) | throwWf "Type: invalid layout"
      layout.checkWf T pc.env.prog
      layout.checkAligned
      ensureWfPure (layout.metaKind == Ty.metaKind (.Int IntType.U32))
        "Type::meta_kind() must match the Type::layout()'s kind") = .ok ()
    have hv_u32 : Target.validSize T IntType.U32.size = true := hv4
    simp only [Ty.layout?, hal, Ty.metaKind, LayoutStrategy.checkWf, LayoutStrategy.checkAligned,
      LayoutStrategy.metaKind, ensureWfPure, hv_u32, hmod_b, bind, Except.bind]
    rfl
  have hwf_char : Ty.checkWf T pc.env.prog IntType.charType = .ok () := by
    change (do
      Ty.checkWf T pc.env.prog (.Int IntType.U32)
      for x in [(0xD800, 0xE000), (0x110000, 0x100000000)] do
        ensureWfPure (x.1 < x.2) "Type::PatternedPrim: Niches must be non-empty intervals!"
        ensureWfPure (IntType.U32.canRepresent x.1) "Type::PatternedPrim: Niches must be contained in possible values of type!"
        ensureWfPure (IntType.U32.canRepresent (x.2 - 1)) "Type::PatternedPrim: Niches must be contained in possible values of type!"
      let some layout := IntType.charType.layout? T | throwWf "Type: invalid layout"
      layout.checkWf T pc.env.prog
      layout.checkAligned
      ensureWfPure (layout.metaKind == IntType.charType.metaKind)
        "Type::meta_kind() must match the Type::layout()'s kind") = .ok ()
    have hpat : (for x in [(0xD800, 0xE000), (0x110000, 0x100000000)] do
        ensureWfPure (x.1 < x.2) "Type::PatternedPrim: Niches must be non-empty intervals!"
        ensureWfPure (IntType.U32.canRepresent x.1) "Type::PatternedPrim: Niches must be contained in possible values of type!"
        ensureWfPure (IntType.U32.canRepresent (x.2 - 1)) "Type::PatternedPrim: Niches must be contained in possible values of type!" : WfM Unit) = .ok () := rfl
    have hlay_c : IntType.charType.layout? T = some (.Sized IntType.U32.size al) := by
      simp [IntType.charType, Ty.layout?, hal]
    rw [hwf_u32]
    show (do
      let _ ← (for x in [(0xD800, 0xE000), (0x110000, 0x100000000)] do
        ensureWfPure (x.1 < x.2) "Type::PatternedPrim: Niches must be non-empty intervals!"
        ensureWfPure (IntType.U32.canRepresent x.1) "Type::PatternedPrim: Niches must be contained in possible values of type!"
        ensureWfPure (IntType.U32.canRepresent (x.2 - 1)) "Type::PatternedPrim: Niches must be contained in possible values of type!" : WfM Unit)
      let some layout := IntType.charType.layout? T | throwWf "Type: invalid layout"
      layout.checkWf T pc.env.prog
      layout.checkAligned
      ensureWfPure (layout.metaKind == IntType.charType.metaKind)
        "Type::meta_kind() must match the Type::layout()'s kind") = .ok ()
    rw [hpat]
    have hv_u32 : Target.validSize T IntType.U32.size = true := hv4
    change (do
      let some layout := IntType.charType.layout? T | throwWf "Type: invalid layout"
      layout.checkWf T pc.env.prog
      layout.checkAligned
      ensureWfPure (layout.metaKind == IntType.charType.metaKind)
        "Type::meta_kind() must match the Type::layout()'s kind") = .ok ()
    rw [hlay_c]
    simp only [IntType.charType, Ty.metaKind, LayoutStrategy.checkWf, LayoutStrategy.checkAligned,
      LayoutStrategy.metaKind, ensureWfPure, hv_u32, hmod_b, bind, Except.bind]
    rfl
  refine ⟨by rw [charResolvedTy, Ty.Wf, hwf_char]; rfl, ?_, ?_, trivial⟩
  · simp only [charResolvedTy, IntType.charType, Ty.layout?, hal]
    rfl
  · simp only [charResolvedTy, PointeeInfo.checkWf, LayoutStrategy.checkWf,
      UnsafeCellStrategy.checkWf, ensureWfPure, hv4, bind, Except.bind]
    have hcells : UnsafeCellStrategy.checkCells [] (Size.fromBytesConst 4) = .ok () := rfl
    simp [hcells]

/-- Layer-3 semantic interpretation for Rust `char`. -/
def semTyInterp_char (pc : ProgCtx T) : SemTyInterp T GF pc :=
  mkPrimSemTyInterp pc (charResolvedTy T) (charResolvedTy_wf pc) rfl
    (fun v mv => ∃ c : UInt32, v = .char c ∧ mv = .Int (Int.ofNat c.toNat) ∧ charUInt32Valid c)
    (by
      rintro v mv ⟨c, rfl, rfl, hc⟩
      simp only [charResolvedTy, IntType.charType, val_valid]
      isplitr
      · ipureintro; exact char_u32_canRepresent hc
      · ipureintro; exact hc)
    (by
      rintro v mv ⟨c, rfl, rfl, _⟩
      exact ShareRel.char c)

theorem semTyInterp_char_send (pc : ProgCtx T) :
    IsSemSend (semTyInterp_char (GF := GF) pc) :=
  mkPrimSemTyInterp_send pc _ _ _ _
    (by
      rintro v mv ⟨c, rfl, rfl, hc⟩
      simp only [charResolvedTy, IntType.charType, val_valid]
      isplitr
      · ipureintro; exact char_u32_canRepresent hc
      · ipureintro; exact hc)
    (by rintro v mv ⟨c, rfl, rfl, _⟩; exact ShareRel.char c)

theorem semTyInterp_char_sync (pc : ProgCtx T) :
    IsSemSync (semTyInterp_char (GF := GF) pc) :=
  mkPrimSemTyInterp_sync pc _ _ _ _
    (by
      rintro v mv ⟨c, rfl, rfl, hc⟩
      simp only [charResolvedTy, IntType.charType, val_valid]
      isplitr
      · ipureintro; exact char_u32_canRepresent hc
      · ipureintro; exact hc)
    (by rintro v mv ⟨c, rfl, rfl, _⟩; exact ShareRel.char c)

/-- Pure validity predicate matching `ptr_valid T env ptr (.Raw mk)`. -/
def RawPtrValid (T : Type) [Target T] (env : GlobalEnv (BasicMem T))
    (mk : PointerMetaKind) (ptr : MrPtr) : Prop :=
  SpecInt.inBounds ptr.thin_pointer.addr .Unsigned (Target.ptrSize T) = true ∧
  match mk, ptr.metadata with
  | .None, none => True
  | .ElementCount, some (.ElementCount num) => (IntType.usizeTy T).canRepresent num = true
  | .VTablePointer trait_name, some (.VTablePointer vptr) =>
    SpecInt.inBounds vptr.addr .Unsigned (Target.ptrSize T) = true ∧
    ∃ vt, (env.vtableFromPtr vptr).run = .ret (.ok vt) ∧ vt.trait_name = trait_name
  | _, _ => False

omit [InvGS_gen hlc GF] [LLBCBaseGS GF] in
theorem val_valid_rawPtr_iff (env : GlobalEnv (BasicMem T)) (mk : PointerMetaKind) (ptr : MrPtr) :
    val_valid T env (.Ptr ptr) (.Ptr (.Raw mk)) ⊣⊢@{IProp GF} ⌜RawPtrValid T env mk ptr⌝ := by
  simp only [val_valid, ptr_valid, PtrType.metaKind, PtrType.safePointee]
  isplit
  · iintro ⟨%h1, %h2, _⟩
    ipureintro; exact ⟨h1, h2⟩
  · iintro %h
    rcases h with ⟨h1, h2⟩
    isplitr; · ipureintro; exact h1
    isplitr; · ipureintro; exact h2
    itrivial

/-- Canonical `ResolvedTy` for a raw pointer `*const / *mut` with metadata kind `mk`. -/
def rawPtrResolvedTy (T : Type) [Target T] (mk : PointerMetaKind) : ResolvedTy where
  ty := .Ptr (.Raw mk)
  pointee := {
    layout := if mk == .None then .Sized (Target.ptrSize T) (Target.ptrAlign T)
              else .Sized ((Target.ptrSize T).mulNat 2) (Target.ptrAlign T)
    inhabited := true
    unsafe_cells := .Sized []
    freeze := true
    unpin := true
  }

theorem rawPtrResolvedTy_wf (pc : ProgCtx T) (mk : PointerMetaKind)
    (hpt : (PtrType.Raw mk).checkWf T pc.env.prog = .ok ()) :
    LLBC.Poly.ResolvedTyWf T pc.env.prog (rawPtrResolvedTy T mk) := by
  have htwf := pc.polyTysWf.target_wf
  unfold LLBC.Poly.TargetBasicWf at htwf
  simp only [Bool.and_eq_true, beq_iff_eq] at htwf
  have hvptr : Target.validSize T (Target.ptrSize T) = true := htwf.1.1.2
  have hvptr2 : Target.validSize T ((Target.ptrSize T).mulNat 2) = true := htwf.1.2
  have hmod : (Target.ptrSize T).bytes % (Target.ptrAlign T).bytes = 0 := htwf.2
  have hmod2 : ((Target.ptrSize T).mulNat 2).bytes % (Target.ptrAlign T).bytes = 0 := by
    have hm : ((Target.ptrSize T).mulNat 2).bytes = (Target.ptrSize T).bytes * 2 := by
      simp [Size.mulNat, Size.bytes, Int.natCast_mul]
    rw [hm, Int.mul_emod, hmod]
    simp
  have hcells0 : ∀ sz : Size, UnsafeCellStrategy.checkCells [] sz = .ok () := fun sz => by
    have hle : Size.ZERO ≤ sz := by cases sz with | mk r => exact Nat.zero_le r
    simp [UnsafeCellStrategy.checkCells, ensureWfPure, hle]
  cases mk with
  | None =>
    have hlay : (Ty.Ptr (.Raw .None)).layout? T = some (.Sized (Target.ptrSize T) (Target.ptrAlign T)) := rfl
    have hwf : Ty.checkWf T pc.env.prog (.Ptr (.Raw .None)) = .ok () := by
      unfold Ty.checkWf
      rw [hpt]
      show (do
        let some layout := (Ty.Ptr (.Raw .None)).layout? T | throwWf "Type: invalid layout"
        layout.checkWf T pc.env.prog
        layout.checkAligned
        ensureWfPure (layout.metaKind == (Ty.Ptr (.Raw .None)).metaKind)
          "Type::meta_kind() must match the Type::layout()'s kind") = .ok ()
      simp only [hlay, Ty.metaKind, LayoutStrategy.checkWf,
        LayoutStrategy.checkAligned, LayoutStrategy.metaKind, ensureWfPure, hvptr, hmod,
        beq_self_eq_true, bind, Except.bind]
      rfl
    refine ⟨by rw [rawPtrResolvedTy, Ty.Wf, hwf]; rfl, rfl, ?_, trivial⟩
    simp only [rawPtrResolvedTy, PointeeInfo.checkWf, LayoutStrategy.checkWf,
      UnsafeCellStrategy.checkWf, ensureWfPure, hvptr, bind, Except.bind, reduceIte,
      beq_self_eq_true]
    exact hcells0 (Target.ptrSize T)
  | ElementCount =>
    have hlay : (Ty.Ptr (.Raw .ElementCount)).layout? T =
        some (.Sized ((Target.ptrSize T).mulNat 2) (Target.ptrAlign T)) := rfl
    have hwf : Ty.checkWf T pc.env.prog (.Ptr (.Raw .ElementCount)) = .ok () := by
      unfold Ty.checkWf
      rw [hpt]
      show (do
        let some layout := (Ty.Ptr (.Raw .ElementCount)).layout? T | throwWf "Type: invalid layout"
        layout.checkWf T pc.env.prog
        layout.checkAligned
        ensureWfPure (layout.metaKind == (Ty.Ptr (.Raw .ElementCount)).metaKind)
          "Type::meta_kind() must match the Type::layout()'s kind") = .ok ()
      simp only [hlay, Ty.metaKind, LayoutStrategy.checkWf,
        LayoutStrategy.checkAligned, LayoutStrategy.metaKind, ensureWfPure, hvptr2, hmod2,
        beq_self_eq_true, bind, Except.bind]
      rfl
    refine ⟨by rw [rawPtrResolvedTy, Ty.Wf, hwf]; rfl, rfl, ?_, trivial⟩
    have hne : (PointerMetaKind.ElementCount == .None) = false := rfl
    have hcells : UnsafeCellStrategy.checkWf (.Sized []) (.Sized ((Target.ptrSize T).mulNat 2) (Target.ptrAlign T)) = .ok () := by
      unfold UnsafeCellStrategy.checkWf; exact hcells0 ((Target.ptrSize T).mulNat 2)
    have hlwf : LayoutStrategy.checkWf T pc.env.prog (.Sized ((Target.ptrSize T).mulNat 2) (Target.ptrAlign T)) = .ok () := by
      simp [LayoutStrategy.checkWf, ensureWfPure, hvptr2]
    show PointeeInfo.checkWf T pc.env.prog
      { layout := if PointerMetaKind.ElementCount == .None then .Sized (Target.ptrSize T) (Target.ptrAlign T)
                  else .Sized ((Target.ptrSize T).mulNat 2) (Target.ptrAlign T),
        inhabited := true, unsafe_cells := .Sized [], freeze := true, unpin := true } = .ok ()
    rw [hne]; simp only [Bool.false_eq_true, ↓reduceIte]
    unfold PointeeInfo.checkWf; rw [hlwf, hcells]; rfl
  | VTablePointer tn =>
    have hlay : (Ty.Ptr (.Raw (.VTablePointer tn))).layout? T =
        some (.Sized ((Target.ptrSize T).mulNat 2) (Target.ptrAlign T)) := rfl
    have hwf : Ty.checkWf T pc.env.prog (.Ptr (.Raw (.VTablePointer tn))) = .ok () := by
      unfold Ty.checkWf
      rw [hpt]
      show (do
        let some layout := (Ty.Ptr (.Raw (.VTablePointer tn))).layout? T | throwWf "Type: invalid layout"
        layout.checkWf T pc.env.prog
        layout.checkAligned
        ensureWfPure (layout.metaKind == (Ty.Ptr (.Raw (.VTablePointer tn))).metaKind)
          "Type::meta_kind() must match the Type::layout()'s kind") = .ok ()
      simp only [hlay, Ty.metaKind, LayoutStrategy.checkWf,
        LayoutStrategy.checkAligned, LayoutStrategy.metaKind, ensureWfPure, hvptr2, hmod2,
        beq_self_eq_true, bind, Except.bind]
      rfl
    refine ⟨by rw [rawPtrResolvedTy, Ty.Wf, hwf]; rfl, rfl, ?_, trivial⟩
    have hne : (PointerMetaKind.VTablePointer tn == .None) = false := rfl
    have hcells : UnsafeCellStrategy.checkWf (.Sized []) (.Sized ((Target.ptrSize T).mulNat 2) (Target.ptrAlign T)) = .ok () := by
      unfold UnsafeCellStrategy.checkWf; exact hcells0 ((Target.ptrSize T).mulNat 2)
    have hlwf : LayoutStrategy.checkWf T pc.env.prog (.Sized ((Target.ptrSize T).mulNat 2) (Target.ptrAlign T)) = .ok () := by
      simp [LayoutStrategy.checkWf, ensureWfPure, hvptr2]
    show PointeeInfo.checkWf T pc.env.prog
      { layout := if PointerMetaKind.VTablePointer tn == .None then .Sized (Target.ptrSize T) (Target.ptrAlign T)
                  else .Sized ((Target.ptrSize T).mulNat 2) (Target.ptrAlign T),
        inhabited := true, unsafe_cells := .Sized [], freeze := true, unpin := true } = .ok ()
    rw [hne]; simp only [Bool.false_eq_true, ↓reduceIte]
    unfold PointeeInfo.checkWf; rw [hlwf, hcells]; rfl

/-- Layer-3 semantic interpretation for raw pointers `*const / *mut` with metadata kind `mk`. -/
def semTyInterp_rawPtr (pc : ProgCtx T) (mk : PointerMetaKind)
    (hpt : (PtrType.Raw mk).checkWf T pc.env.prog = .ok () := by rfl) : SemTyInterp T GF pc :=
  mkPrimSemTyInterp pc (rawPtrResolvedTy T mk) (rawPtrResolvedTy_wf pc mk hpt) rfl
    (fun v mv => ∃ ptr : MrPtr, v = .rawPtr ptr ∧ mv = .Ptr ptr ∧ RawPtrValid T pc.env mk ptr)
    (by
      rintro v mv ⟨ptr, rfl, rfl, hvalid⟩
      exact (BI.pure_intro hvalid).trans (val_valid_rawPtr_iff (GF := GF) pc.env mk ptr).mpr)
    (by
      rintro v mv ⟨ptr, rfl, rfl, _⟩
      exact ShareRel.rawPtr ptr)

theorem semTyInterp_rawPtr_send (pc : ProgCtx T) (mk : PointerMetaKind)
    (hpt : (PtrType.Raw mk).checkWf T pc.env.prog = .ok () := by rfl) :
    IsSemSend (semTyInterp_rawPtr (GF := GF) pc mk hpt) :=
  mkPrimSemTyInterp_send pc _ _ _ _
    (by
      rintro v mv ⟨ptr, rfl, rfl, hvalid⟩
      exact (BI.pure_intro hvalid).trans (val_valid_rawPtr_iff (GF := GF) pc.env mk ptr).mpr)
    (by rintro v mv ⟨ptr, rfl, rfl, _⟩; exact ShareRel.rawPtr ptr)

theorem semTyInterp_rawPtr_sync (pc : ProgCtx T) (mk : PointerMetaKind)
    (hpt : (PtrType.Raw mk).checkWf T pc.env.prog = .ok () := by rfl) :
    IsSemSync (semTyInterp_rawPtr (GF := GF) pc mk hpt) :=
  mkPrimSemTyInterp_sync pc _ _ _ _
    (by
      rintro v mv ⟨ptr, rfl, rfl, hvalid⟩
      exact (BI.pure_intro hvalid).trans (val_valid_rawPtr_iff (GF := GF) pc.env mk ptr).mpr)
    (by rintro v mv ⟨ptr, rfl, rfl, _⟩; exact ShareRel.rawPtr ptr)

end PrimSemTyHelpers

/-! ## Section 2: Reusable Layer-2 `HiTyRel` Builders -/

section HiTyRelBuilders

variable {T : Type} [Target T] {GF : BundledGFunctors} {hlc : HasLC}
  [InvGS_gen hlc GF] [BasicMemGS T GF] [LLBCBaseGS GF]
  {Eff : _root_.ITree.Effect.{0}} {pc : ProgCtx T}

omit [Target T] [InvGS_gen hlc GF] [BasicMemGS T GF] [LLBCBaseGS GF] in
private theorem entails_pure_keep_local {P : IProp GF} {φ : Prop}
    (h : P ⊢@{IProp GF} ⌜φ⌝) : P ⊢@{IProp GF} ⌜φ⌝ ∗ P :=
  (BI.and_intro h .rfl).trans <| BI.imp_elim <| BI.pure_elim' fun hφ =>
    BI.imp_intro <| BI.and_elim_r.trans (by
      iintro HP
      isplitr
      · ipureintro; exact hφ
      · iexact HP)

/-- Generic 0-step Layer-2 `HiTyRel` builder for sized types whose Layer-3 `semInterp` has
    `shareSteps = 0`, `unshareSteps = 0`, `hasNoSafePtrs = true`, and whose `ownRel` guarantees
    `v.hasNoOuterUnsafeCell = true`.
    Discharges `hi_load_val`, `hi_store_val`, `hiDerefTok`, and `hi_check_deref` automatically
    via `SemTyInterp.ownPlace_iff_ownVal` and `iwp_checkValueDerefLang_of_noSafePtrs`. -/
def mkNoSafePtrHiTyRel
    (HiTy : Type) (ShrWit : Type := Unit) [inh : Inhabited HiTy]
    (semInterp : SemTyInterp T GF pc)
    (zeroShareSteps : ∀ v, semInterp.shareSteps v = 0 ∧ semInterp.unshareSteps v = 0)
    (noSafePtrs : semInterp.resolvedTy.ty.hasNoSafePtrs = true)
    (ownRel : LLBCThreadId → HiTy → LLBCVal → IProp GF)
    (shrRel : LLBCThreadId → Qp → HiTy → ShrWit → LLBCVal → IProp GF)
    (ownRel_wf : ∀ γt a v, ownRel γt a v ⊢@{IProp GF}
      ⌜v.isUnshared = true ∧ v.hasNoLoans = true ∧ v.hasNoBot = true ∧
        v.hasNoOuterAdt = true ∧ v.hasNoOuterUnsafeCell = true⌝)
    (shrRel_wf : ∀ γt q a w u, shrRel γt q a w u ⊢@{IProp GF}
      ⌜u.hasNoLoans = true ∧ u.hasNoBot = true ∧ u.hasNoOuterAdt = true⌝)
    (shrRel_fractional : ∀ γt a w u, Fractional (PROP := IProp GF) (fun q => shrRel γt q a w u))
    (hiUnshareMask : HiTy → ShrWit → LLBCVal → CoPset)
    (hiUnshareMask_sub : ∀ a w u, hiUnshareMask a w u ⊆ ↑syncN)
    (semUnshareMask_le : ∀ a w u, semInterp.unshareMask u ⊆ hiUnshareMask a w u)
    (shareRel_step : ∀ γt a v u E F,
      ↑syncN ⊆ E → ShareRel v u →
      ownRel γt a v ∗ NaPool γt F ⊢@{IProp GF}
        |={E}=> ∃ w : ShrWit, shrRel γt 1 a w u ∗ NaPool γt F)
    (unshareRel_step : ∀ γt a w u v' E F,
      hiUnshareMask a w u ⊆ E → ShareRel v' u →
      shrRel γt 1 a w u ∗ NaPool γt F ⊢@{IProp GF}
        |={E}=> ownRel γt a v' ∗ NaPool γt F)
    (dropItree : HiTy → _root_.ITree.ITree (termE ⊕ₑ Eff) Unit := fun _ => pure ())
    (deinitPlace : MrPlace → IProp GF :=
      fun p => live_place_pts_uninit T pc.env p (.own 1) semInterp.resolvedTy.ty) :
    HiTyRel T GF Eff pc where
  HiTy := HiTy
  ShrWit := ShrWit
  inh := inh
  semInterp := semInterp
  zeroShareSteps := zeroShareSteps
  ownRel := ownRel
  hiOwnVal γt a mv := iprop(∃ v : LLBCVal,
    semInterp.concretizes v mv ∗ semInterp.ownNoAddr γt v ∗ ownRel γt a v)
  shrRel := shrRel
  ownRel_wf γt a v := by
    iintro Hown
    icases ownRel_wf γt a v $$ Hown with %hwf
    ipureintro
    exact ⟨hwf.1, hwf.2.1, hwf.2.2.1, hwf.2.2.2.1⟩
  shrRel_wf := shrRel_wf
  shrRel_fractional := shrRel_fractional
  hiUnshareMask := hiUnshareMask
  hiUnshareMask_sub := hiUnshareMask_sub
  hi_share γt p a v E F hsub := by
    iintro ⟨Hown, Hpl, Hpool⟩
    icases entails_pure_keep_local (ownRel_wf γt a v) $$ Hown with ⟨%hwf, Hown⟩
    imod (semInterp.share_keyed_zero γt p v E F hwf.2.1 hwf.2.2.1 (zeroShareSteps v).1) $$ [Hpl Hpool] with
      ⟨%u, %hsh, Hspl, Hpool'⟩
    · iframe Hpl Hpool
    imod (shareRel_step γt a v u E F hsub hsh) $$ [Hown Hpool'] with ⟨%w, Hshr, Hpool''⟩
    · iframe Hown Hpool'
    imodintro
    iexists w, u
    isplitr; · ipureintro; exact hsh
    iframe Hshr Hspl Hpool''
  hi_unshare γt p a w u E F hsub := by
    iintro ⟨Hshr, Hspl, Hpool⟩
    have hsem_sub : semInterp.unshareMask u ⊆ E :=
      CoPset.subseteq_trans (semUnshareMask_le a w u) hsub
    imod (semInterp.unshare_keyed_zero γt p u E F hsem_sub (zeroShareSteps u).2) $$ [Hspl Hpool] with
      ⟨%v', %hsh, Hpl, Hpool'⟩
    · iframe Hspl Hpool
    imod (unshareRel_step γt a w u v' E F hsub hsh) $$ [Hshr Hpool'] with ⟨Hown, Hpool''⟩
    · iframe Hshr Hpool'
    imodintro
    iexists v'
    isplitr; · ipureintro; exact hsh
    iframe Hown Hpl Hpool''
  hi_load_val γt p a v hsized := by
    iintro ⟨Hown, Hpl⟩
    icases entails_pure_keep_local (ownRel_wf γt a v) $$ Hown with ⟨%hwf, Hown⟩
    have houter : v.hasOuterLoan = false := LLBCVal.hasOuterLoan_eq_false_of_hasNoLoans hwf.2.1
    icases (semInterp.ownPlace_to_ownVal γt p v hsized houter hwf.2.2.1 hwf.2.2.2.2
        (Or.inr hwf.2.2.2.1)) $$ Hpl with
      ⟨%mv, Hpts, #Hc, Hna⟩
    ihave #Hval := semInterp.concretizes_valid v mv $$ Hc
    iexists mv
    isplitl [Hpts]; · iexact Hpts
    isplitr; · iexact Hval
    iexists v
    iframe Hc Hna Hown
  hiDerefTok mv := val_valid T pc.env mv semInterp.resolvedTy.ty
  hiDerefTok_timeless mv := inferInstance
  hiOwnVal_acc_deref γt a mv := by
    iintro ⟨%v, #Hc, Hna, Hown⟩
    ihave #Hval := semInterp.concretizes_valid v mv $$ Hc
    isplitl []
    · iexact Hval
    · iintro _
      iexists v
      iframe Hc Hna Hown
  hi_check_deref SpawnOblig Ms tid mv := by
    iintro #Hval
    ihave Hwp := iwp_checkValueDerefLang_of_noSafePtrs SpawnOblig NoErrPost tid (Ms := Ms)
      pc.env mv semInterp.resolvedTy.ty noSafePtrs $$ Hval
    iapply wpi_wand $$ Hwp
    iintro %u _
    cases u
    iexact Hval
  hi_store_val γt p' a mv E hsized _ := by
    iintro ⟨Hpts, ⟨%v, #Hc, Hna, Hown⟩⟩
    icases entails_pure_keep_local (ownRel_wf γt a v) $$ Hown with ⟨%hwf, Hown⟩
    have houter : v.hasOuterLoan = false := LLBCVal.hasOuterLoan_eq_false_of_hasNoLoans hwf.2.1
    ihave Hpl := (semInterp.ownPlace_of_ownVal γt p' v hsized houter hwf.2.2.1 hwf.2.2.2.2
        (Or.inr hwf.2.2.2.1)) $$ [Hpts Hna]
    · iexists mv; iframe Hpts Hc Hna
    imodintro
    iexists v
    iframe Hown Hpl
  dropItree := dropItree
  deinitPlace := deinitPlace

section NoSafePtrMarkerBuilders

theorem mkNoSafePtrHiTyRel_hiPureDrop
    (HiTy : Type) (ShrWit : Type) [inh : Inhabited HiTy]
    (semInterp : SemTyInterp T GF pc)
    (zeroShareSteps : ∀ v, semInterp.shareSteps v = 0 ∧ semInterp.unshareSteps v = 0)
    (noSafePtrs : semInterp.resolvedTy.ty.hasNoSafePtrs = true)
    (ownRel : LLBCThreadId → HiTy → LLBCVal → IProp GF)
    (shrRel : LLBCThreadId → Qp → HiTy → ShrWit → LLBCVal → IProp GF)
    (ownRel_wf : ∀ γt a v, ownRel γt a v ⊢@{IProp GF}
      ⌜v.isUnshared = true ∧ v.hasNoLoans = true ∧ v.hasNoBot = true ∧
        v.hasNoOuterAdt = true ∧ v.hasNoOuterUnsafeCell = true⌝)
    (shrRel_wf : ∀ γt q a w u, shrRel γt q a w u ⊢@{IProp GF}
      ⌜u.hasNoLoans = true ∧ u.hasNoBot = true ∧ u.hasNoOuterAdt = true⌝)
    (shrRel_fractional : ∀ γt a w u, Fractional (PROP := IProp GF) (fun q => shrRel γt q a w u))
    (hiUnshareMask : HiTy → ShrWit → LLBCVal → CoPset)
    (hiUnshareMask_sub : ∀ a w u, hiUnshareMask a w u ⊆ ↑syncN)
    (semUnshareMask_le : ∀ a w u, semInterp.unshareMask u ⊆ hiUnshareMask a w u)
    (shareRel_step : ∀ γt a v u E F,
      ↑syncN ⊆ E → ShareRel v u →
      ownRel γt a v ∗ NaPool γt F ⊢@{IProp GF}
        |={E}=> ∃ w : ShrWit, shrRel γt 1 a w u ∗ NaPool γt F)
    (unshareRel_step : ∀ γt a w u v' E F,
      hiUnshareMask a w u ⊆ E → ShareRel v' u →
      shrRel γt 1 a w u ∗ NaPool γt F ⊢@{IProp GF}
        |={E}=> ownRel γt a v' ∗ NaPool γt F)
    (deinitPlace : MrPlace → IProp GF :=
      fun p => live_place_pts_uninit T pc.env p (.own 1) semInterp.resolvedTy.ty) :
    HiPureDrop (mkNoSafePtrHiTyRel (Eff := Eff) HiTy ShrWit semInterp zeroShareSteps noSafePtrs
      ownRel shrRel ownRel_wf shrRel_wf shrRel_fractional hiUnshareMask hiUnshareMask_sub
      semUnshareMask_le shareRel_step unshareRel_step (fun _ => pure ()) deinitPlace) :=
  ⟨fun _ => rfl⟩

theorem mkNoSafePtrHiTyRel_hiSend
    (HiTy : Type) (ShrWit : Type) [inh : Inhabited HiTy]
    (semInterp : SemTyInterp T GF pc)
    (zeroShareSteps : ∀ v, semInterp.shareSteps v = 0 ∧ semInterp.unshareSteps v = 0)
    (noSafePtrs : semInterp.resolvedTy.ty.hasNoSafePtrs = true)
    (ownRel : LLBCThreadId → HiTy → LLBCVal → IProp GF)
    (shrRel : LLBCThreadId → Qp → HiTy → ShrWit → LLBCVal → IProp GF)
    (ownRel_wf : ∀ γt a v, ownRel γt a v ⊢@{IProp GF}
      ⌜v.isUnshared = true ∧ v.hasNoLoans = true ∧ v.hasNoBot = true ∧
        v.hasNoOuterAdt = true ∧ v.hasNoOuterUnsafeCell = true⌝)
    (shrRel_wf : ∀ γt q a w u, shrRel γt q a w u ⊢@{IProp GF}
      ⌜u.hasNoLoans = true ∧ u.hasNoBot = true ∧ u.hasNoOuterAdt = true⌝)
    (shrRel_fractional : ∀ γt a w u, Fractional (PROP := IProp GF) (fun q => shrRel γt q a w u))
    (hiUnshareMask : HiTy → ShrWit → LLBCVal → CoPset)
    (hiUnshareMask_sub : ∀ a w u, hiUnshareMask a w u ⊆ ↑syncN)
    (semUnshareMask_le : ∀ a w u, semInterp.unshareMask u ⊆ hiUnshareMask a w u)
    (shareRel_step : ∀ γt a v u E F,
      ↑syncN ⊆ E → ShareRel v u →
      ownRel γt a v ∗ NaPool γt F ⊢@{IProp GF}
        |={E}=> ∃ w : ShrWit, shrRel γt 1 a w u ∗ NaPool γt F)
    (unshareRel_step : ∀ γt a w u v' E F,
      hiUnshareMask a w u ⊆ E → ShareRel v' u →
      shrRel γt 1 a w u ∗ NaPool γt F ⊢@{IProp GF}
        |={E}=> ownRel γt a v' ∗ NaPool γt F)
    (dropItree : HiTy → _root_.ITree.ITree (termE ⊕ₑ Eff) Unit := fun _ => pure ())
    (deinitPlace : MrPlace → IProp GF :=
      fun p => live_place_pts_uninit T pc.env p (.own 1) semInterp.resolvedTy.ty)
    (hSemSend : IsSemSend semInterp)
    (hOwnSend : ∀ γt₁ γt₂ a v, ownRel γt₁ a v ⊢@{IProp GF} ownRel γt₂ a v) :
    HiSend (mkNoSafePtrHiTyRel (Eff := Eff) HiTy ShrWit semInterp zeroShareSteps noSafePtrs
      ownRel shrRel ownRel_wf shrRel_wf shrRel_fractional hiUnshareMask hiUnshareMask_sub
      semUnshareMask_le shareRel_step unshareRel_step dropItree deinitPlace) where
  sem_send := hSemSend
  ownRel_send := hOwnSend
  hiOwnVal_send γt₁ γt₂ a mv := by
    dsimp only [mkNoSafePtrHiTyRel]
    iintro ⟨%v, #Hc, Hna, Hown⟩
    iexists v
    isplitr; · iexact Hc
    isplitl [Hna]
    · iapply hSemSend.2 γt₁ γt₂ v $$ Hna
    · iapply hOwnSend γt₁ γt₂ a v $$ Hown

theorem mkNoSafePtrHiTyRel_hiAgree
    (HiTy : Type) (ShrWit : Type) [inh : Inhabited HiTy]
    (semInterp : SemTyInterp T GF pc)
    (zeroShareSteps : ∀ v, semInterp.shareSteps v = 0 ∧ semInterp.unshareSteps v = 0)
    (noSafePtrs : semInterp.resolvedTy.ty.hasNoSafePtrs = true)
    (ownRel : LLBCThreadId → HiTy → LLBCVal → IProp GF)
    (shrRel : LLBCThreadId → Qp → HiTy → ShrWit → LLBCVal → IProp GF)
    (ownRel_wf : ∀ γt a v, ownRel γt a v ⊢@{IProp GF}
      ⌜v.isUnshared = true ∧ v.hasNoLoans = true ∧ v.hasNoBot = true ∧
        v.hasNoOuterAdt = true ∧ v.hasNoOuterUnsafeCell = true⌝)
    (shrRel_wf : ∀ γt q a w u, shrRel γt q a w u ⊢@{IProp GF}
      ⌜u.hasNoLoans = true ∧ u.hasNoBot = true ∧ u.hasNoOuterAdt = true⌝)
    (shrRel_fractional : ∀ γt a w u, Fractional (PROP := IProp GF) (fun q => shrRel γt q a w u))
    (hiUnshareMask : HiTy → ShrWit → LLBCVal → CoPset)
    (hiUnshareMask_sub : ∀ a w u, hiUnshareMask a w u ⊆ ↑syncN)
    (semUnshareMask_le : ∀ a w u, semInterp.unshareMask u ⊆ hiUnshareMask a w u)
    (shareRel_step : ∀ γt a v u E F,
      ↑syncN ⊆ E → ShareRel v u →
      ownRel γt a v ∗ NaPool γt F ⊢@{IProp GF}
        |={E}=> ∃ w : ShrWit, shrRel γt 1 a w u ∗ NaPool γt F)
    (unshareRel_step : ∀ γt a w u v' E F,
      hiUnshareMask a w u ⊆ E → ShareRel v' u →
      shrRel γt 1 a w u ∗ NaPool γt F ⊢@{IProp GF}
        |={E}=> ownRel γt a v' ∗ NaPool γt F)
    (dropItree : HiTy → _root_.ITree.ITree (termE ⊕ₑ Eff) Unit := fun _ => pure ())
    (deinitPlace : MrPlace → IProp GF :=
      fun p => live_place_pts_uninit T pc.env p (.own 1) semInterp.resolvedTy.ty)
    (hOwnAgree : ∀ γt a₁ a₂ v, ownRel γt a₁ v -∗ ownRel γt a₂ v -∗ (⌜a₁ = a₂⌝ : IProp GF))
    (hShrAgree : ∀ γt q₁ q₂ a₁ a₂ w₁ w₂ u,
      shrRel γt q₁ a₁ w₁ u -∗ shrRel γt q₂ a₂ w₂ u -∗ (⌜a₁ = a₂⌝ : IProp GF)) :
    HiAgree (mkNoSafePtrHiTyRel (Eff := Eff) HiTy ShrWit semInterp zeroShareSteps noSafePtrs
      ownRel shrRel ownRel_wf shrRel_wf shrRel_fractional hiUnshareMask hiUnshareMask_sub
      semUnshareMask_le shareRel_step unshareRel_step dropItree deinitPlace) where
  ownRel_agree := hOwnAgree
  shrRel_agree := hShrAgree

end NoSafePtrMarkerBuilders

/-- Specialized 0-step Layer-2 `HiTyRel` builder for deep-freeze leaf types (`ShrWit := Unit`,
    `shrRel γt _ a _ u := ownRel γt a u`, `hiUnshareMask _ _ _ := ∅`, `dropItree := pure ()`). -/
def mkPureLeafHiTyRel
    (HiTy : Type) [inh : Inhabited HiTy]
    (semInterp : SemTyInterp T GF pc)
    (zeroShareSteps : ∀ v, semInterp.shareSteps v = 0 ∧ semInterp.unshareSteps v = 0)
    (noSafePtrs : semInterp.resolvedTy.ty.hasNoSafePtrs = true)
    (unshareMask_empty : ∀ u, semInterp.unshareMask u = ∅)
    (ownRel : LLBCThreadId → HiTy → LLBCVal → IProp GF)
    (ownRel_wf : ∀ γt a v, ownRel γt a v ⊢@{IProp GF}
      ⌜v.isUnshared = true ∧ v.hasNoLoans = true ∧ v.hasNoBot = true ∧
        v.hasNoOuterAdt = true ∧ v.hasNoOuterUnsafeCell = true ∧ v.isDeepFreezeVal = true⌝)
    (ownRel_persistent : ∀ γt a v, Persistent (PROP := IProp GF) (ownRel γt a v)) :
    HiTyRel T GF Eff pc :=
  mkNoSafePtrHiTyRel HiTy Unit semInterp zeroShareSteps noSafePtrs
    ownRel (fun γt _ a _ u => ownRel γt a u)
    (fun γt a v => by
      iintro H
      icases ownRel_wf γt a v $$ H with %hwf
      ipureintro
      exact ⟨hwf.1, hwf.2.1, hwf.2.2.1, hwf.2.2.2.1, hwf.2.2.2.2.1⟩)
    (fun γt _ a _ u => by
      iintro H
      icases ownRel_wf γt a u $$ H with %hwf
      ipureintro
      exact ⟨hwf.2.1, hwf.2.2.1, hwf.2.2.2.1⟩)
    (fun γt a _ u => by
      letI := ownRel_persistent γt a u
      constructor; intro _ _
      isplit
      · iintro #H; isplitr <;> iexact H
      · iintro ⟨H, _⟩; iexact H)
    (fun _ _ _ => ∅)
    (fun _ _ _ => LawfulSet.empty_subset)
    (fun _ _ u => by rw [unshareMask_empty u])
    (fun γt a v u _ _ _ hsh => by
      iintro ⟨Hown, Hpool⟩
      icases entails_pure_keep_local (ownRel_wf γt a v) $$ Hown with ⟨%hwf, Hown⟩
      have heq : u = v := ShareRel.eq_of_isDeepFreezeVal_left hsh hwf.2.2.2.2.2
      subst heq
      imodintro
      iexists ()
      iframe Hown Hpool)
    (fun γt a _ u v' _ _ _ hsh => by
      iintro ⟨Hshr, Hpool⟩
      icases entails_pure_keep_local (ownRel_wf γt a u) $$ Hshr with ⟨%hwf, Hshr⟩
      have heq : v' = u := ShareRel.eq_of_isDeepFreezeVal_right hsh hwf.2.2.2.2.2
      subst heq
      imodintro
      iframe Hshr Hpool)

section PureLeafMarkerBuilders

theorem mkPureLeafHiTyRel_hiPureDrop
    (HiTy : Type) [inh : Inhabited HiTy]
    (semInterp : SemTyInterp T GF pc)
    (zeroShareSteps : ∀ v, semInterp.shareSteps v = 0 ∧ semInterp.unshareSteps v = 0)
    (noSafePtrs : semInterp.resolvedTy.ty.hasNoSafePtrs = true)
    (unshareMask_empty : ∀ u, semInterp.unshareMask u = ∅)
    (ownRel : LLBCThreadId → HiTy → LLBCVal → IProp GF)
    (ownRel_wf : ∀ γt a v, ownRel γt a v ⊢@{IProp GF}
      ⌜v.isUnshared = true ∧ v.hasNoLoans = true ∧ v.hasNoBot = true ∧
        v.hasNoOuterAdt = true ∧ v.hasNoOuterUnsafeCell = true ∧ v.isDeepFreezeVal = true⌝)
    (ownRel_persistent : ∀ γt a v, Persistent (PROP := IProp GF) (ownRel γt a v)) :
    HiPureDrop (mkPureLeafHiTyRel (Eff := Eff) HiTy semInterp zeroShareSteps noSafePtrs
      unshareMask_empty ownRel ownRel_wf ownRel_persistent) :=
  ⟨fun _ => rfl⟩

theorem mkPureLeafHiTyRel_hiCopy
    (HiTy : Type) [inh : Inhabited HiTy]
    (semInterp : SemTyInterp T GF pc)
    (zeroShareSteps : ∀ v, semInterp.shareSteps v = 0 ∧ semInterp.unshareSteps v = 0)
    (noSafePtrs : semInterp.resolvedTy.ty.hasNoSafePtrs = true)
    (unshareMask_empty : ∀ u, semInterp.unshareMask u = ∅)
    (ownRel : LLBCThreadId → HiTy → LLBCVal → IProp GF)
    (ownRel_wf : ∀ γt a v, ownRel γt a v ⊢@{IProp GF}
      ⌜v.isUnshared = true ∧ v.hasNoLoans = true ∧ v.hasNoBot = true ∧
        v.hasNoOuterAdt = true ∧ v.hasNoOuterUnsafeCell = true ∧ v.isDeepFreezeVal = true⌝)
    (ownRel_persistent : ∀ γt a v, Persistent (PROP := IProp GF) (ownRel γt a v))
    (ownRel_timeless : ∀ γt a v, Timeless (PROP := IProp GF) (ownRel γt a v))
    (hConcTimeless : ∀ v mv, Timeless (PROP := IProp GF) (semInterp.concretizes v mv))
    (hOwnNoAddrPersistent : ∀ γt v, Persistent (PROP := IProp GF) (semInterp.ownNoAddr γt v))
    (hOwnNoAddrTimeless : ∀ γt v, Timeless (PROP := IProp GF) (semInterp.ownNoAddr γt v)) :
    HiCopy (mkPureLeafHiTyRel (Eff := Eff) HiTy semInterp zeroShareSteps noSafePtrs
      unshareMask_empty ownRel ownRel_wf ownRel_persistent) where
  ownRel_persistent := ownRel_persistent
  ownRel_timeless := ownRel_timeless
  hiOwnVal_persistent γt a mv := by
    change Persistent (PROP := IProp GF)
      iprop(∃ v : LLBCVal, semInterp.concretizes v mv ∗ semInterp.ownNoAddr γt v ∗ ownRel γt a v)
    haveI : ∀ v, Persistent (PROP := IProp GF) (semInterp.ownNoAddr γt v) := hOwnNoAddrPersistent γt
    haveI : ∀ v, Persistent (PROP := IProp GF) (ownRel γt a v) := fun v => ownRel_persistent γt a v
    infer_instance
  hiOwnVal_timeless γt a mv := by
    change Timeless (PROP := IProp GF)
      iprop(∃ v : LLBCVal, semInterp.concretizes v mv ∗ semInterp.ownNoAddr γt v ∗ ownRel γt a v)
    haveI : ∀ v, Timeless (PROP := IProp GF) (semInterp.concretizes v mv) := fun v => hConcTimeless v mv
    haveI : ∀ v, Timeless (PROP := IProp GF) (semInterp.ownNoAddr γt v) := hOwnNoAddrTimeless γt
    haveI : ∀ v, Timeless (PROP := IProp GF) (ownRel γt a v) := fun v => ownRel_timeless γt a v
    infer_instance
  ownRel_deepFreeze γt a v := by
    dsimp only [mkPureLeafHiTyRel, mkNoSafePtrHiTyRel]
    iintro H
    icases ownRel_wf γt a v $$ H with %hwf
    ipureintro
    exact hwf.2.2.2.2.2

theorem mkPureLeafHiTyRel_hiSend
    (HiTy : Type) [inh : Inhabited HiTy]
    (semInterp : SemTyInterp T GF pc)
    (zeroShareSteps : ∀ v, semInterp.shareSteps v = 0 ∧ semInterp.unshareSteps v = 0)
    (noSafePtrs : semInterp.resolvedTy.ty.hasNoSafePtrs = true)
    (unshareMask_empty : ∀ u, semInterp.unshareMask u = ∅)
    (ownRel : LLBCThreadId → HiTy → LLBCVal → IProp GF)
    (ownRel_wf : ∀ γt a v, ownRel γt a v ⊢@{IProp GF}
      ⌜v.isUnshared = true ∧ v.hasNoLoans = true ∧ v.hasNoBot = true ∧
        v.hasNoOuterAdt = true ∧ v.hasNoOuterUnsafeCell = true ∧ v.isDeepFreezeVal = true⌝)
    (ownRel_persistent : ∀ γt a v, Persistent (PROP := IProp GF) (ownRel γt a v))
    (hSemSend : IsSemSend semInterp)
    (hOwnSend : ∀ γt₁ γt₂ a v, ownRel γt₁ a v ⊢@{IProp GF} ownRel γt₂ a v) :
    HiSend (mkPureLeafHiTyRel (Eff := Eff) HiTy semInterp zeroShareSteps noSafePtrs
      unshareMask_empty ownRel ownRel_wf ownRel_persistent) where
  sem_send := hSemSend
  ownRel_send := hOwnSend
  hiOwnVal_send γt₁ γt₂ a mv := by
    dsimp only [mkPureLeafHiTyRel, mkNoSafePtrHiTyRel]
    iintro ⟨%v, #Hc, Hna, Hown⟩
    iexists v
    isplitr; · iexact Hc
    isplitl [Hna]
    · iapply hSemSend.2 γt₁ γt₂ v $$ Hna
    · iapply hOwnSend γt₁ γt₂ a v $$ Hown

theorem mkPureLeafHiTyRel_hiSync
    (HiTy : Type) [inh : Inhabited HiTy]
    (semInterp : SemTyInterp T GF pc)
    (zeroShareSteps : ∀ v, semInterp.shareSteps v = 0 ∧ semInterp.unshareSteps v = 0)
    (noSafePtrs : semInterp.resolvedTy.ty.hasNoSafePtrs = true)
    (unshareMask_empty : ∀ u, semInterp.unshareMask u = ∅)
    (ownRel : LLBCThreadId → HiTy → LLBCVal → IProp GF)
    (ownRel_wf : ∀ γt a v, ownRel γt a v ⊢@{IProp GF}
      ⌜v.isUnshared = true ∧ v.hasNoLoans = true ∧ v.hasNoBot = true ∧
        v.hasNoOuterAdt = true ∧ v.hasNoOuterUnsafeCell = true ∧ v.isDeepFreezeVal = true⌝)
    (ownRel_persistent : ∀ γt a v, Persistent (PROP := IProp GF) (ownRel γt a v))
    (hSemSync : IsSemSync semInterp)
    (hOwnSync : ∀ γt₁ γt₂ a v, ownRel γt₁ a v ⊢@{IProp GF} ownRel γt₂ a v)
    (hOwnSpine : ∀ a u, ∃ Spine : IProp GF,
      Persistent (PROP := IProp GF) Spine ∧ (∀ γt, ownRel γt a u ⊣⊢@{IProp GF} Spine))
    (hShrPlaceSplit : ∀ p u,
      ∃ (Spine : IProp GF) (Core : Qp → IProp GF),
        Persistent (PROP := IProp GF) Spine ∧ Fractional (PROP := IProp GF) Core ∧
        (∀ q, Timeless (PROP := IProp GF) (Core q)) ∧
        (∀ γt q, semInterp.shrPlace γt q p u ⊣⊢@{IProp GF} Spine ∗ Core q)) :
    HiSync (mkPureLeafHiTyRel (Eff := Eff) HiTy semInterp zeroShareSteps noSafePtrs
      unshareMask_empty ownRel ownRel_wf ownRel_persistent) where
  sem_sync := hSemSync
  shrRel_sync γt₁ γt₂ _ a _ u := hOwnSync γt₁ γt₂ a u
  shrRel_split_timeless a _ u := by
    obtain ⟨Spine, hP, hEq⟩ := hOwnSpine a u
    refine ⟨Spine, fun _ => iprop(emp), hP, inferInstance, fun _ => inferInstance, fun γt _ => ?_⟩
    exact (hEq γt).trans BI.sep_emp.symm
  shrPlace_split_timeless := hShrPlaceSplit

theorem mkPureLeafHiTyRel_hiAgree
    (HiTy : Type) [inh : Inhabited HiTy]
    (semInterp : SemTyInterp T GF pc)
    (zeroShareSteps : ∀ v, semInterp.shareSteps v = 0 ∧ semInterp.unshareSteps v = 0)
    (noSafePtrs : semInterp.resolvedTy.ty.hasNoSafePtrs = true)
    (unshareMask_empty : ∀ u, semInterp.unshareMask u = ∅)
    (ownRel : LLBCThreadId → HiTy → LLBCVal → IProp GF)
    (ownRel_wf : ∀ γt a v, ownRel γt a v ⊢@{IProp GF}
      ⌜v.isUnshared = true ∧ v.hasNoLoans = true ∧ v.hasNoBot = true ∧
        v.hasNoOuterAdt = true ∧ v.hasNoOuterUnsafeCell = true ∧ v.isDeepFreezeVal = true⌝)
    (ownRel_persistent : ∀ γt a v, Persistent (PROP := IProp GF) (ownRel γt a v))
    (hOwnAgree : ∀ γt a₁ a₂ v, ownRel γt a₁ v -∗ ownRel γt a₂ v -∗ (⌜a₁ = a₂⌝ : IProp GF)) :
    HiAgree (mkPureLeafHiTyRel (Eff := Eff) HiTy semInterp zeroShareSteps noSafePtrs
      unshareMask_empty ownRel ownRel_wf ownRel_persistent) where
  ownRel_agree := hOwnAgree
  shrRel_agree γt _ _ a₁ a₂ _ _ u := hOwnAgree γt a₁ a₂ u

end PureLeafMarkerBuilders

/-! ### `mkPrimHiTyRel`: Zero-Boilerplate Builder over `mkPrimSemTyInterp` -/

section PrimHiTyRelBuilder

/-- Bundled specification for zero-boilerplate Layer-2 primitive `HiTyRel` construction. -/
structure PrimHiSpec (T : Type) [Target T] (GF : BundledGFunctors) {hlc : HasLC}
    [InvGS_gen hlc GF] [BasicMemGS T GF] [LLBCBaseGS GF] (pc : ProgCtx T) where
  HiTy : Type
  [inh : Inhabited HiTy]
  rty : ResolvedTy
  hwf : LLBC.Poly.ResolvedTyWf T pc.env.prog rty
  hns : rty.isCycleStub = false
  noSafePtrs : rty.ty.hasNoSafePtrs = true
  P : LLBCVal → MrValue → Prop
  hValid : ∀ {v mv}, P v mv → ⊢@{IProp GF} val_valid T pc.env mv rty.ty
  hShare : ∀ {v mv}, P v mv → ShareRel v v
  ownRel : HiTy → LLBCVal → IProp GF
  ownRel_wf : ∀ a v, ownRel a v ⊢@{IProp GF}
    ⌜v.isUnshared = true ∧ v.hasNoLoans = true ∧ v.hasNoBot = true ∧
      v.hasNoOuterAdt = true ∧ v.hasNoOuterUnsafeCell = true ∧ v.isDeepFreezeVal = true⌝
  ownRel_persistent : ∀ a v, Persistent (PROP := IProp GF) (ownRel a v)

attribute [instance] PrimHiSpec.inh

/-- Zero-boilerplate Layer-2 `HiTyRel` builder from a `PrimHiSpec`. -/
def mkPrimHiTyRelOfSpec (spec : PrimHiSpec T GF pc) : HiTyRel T GF Eff pc :=
  mkPureLeafHiTyRel spec.HiTy
    (mkPrimSemTyInterp pc spec.rty spec.hwf spec.hns spec.P spec.hValid spec.hShare)
    (mkPrimSemTyInterp_zeroShareSteps pc spec.rty spec.hwf spec.hns spec.P spec.hValid spec.hShare)
    spec.noSafePtrs
    (mkPrimSemTyInterp_unshareMask pc spec.rty spec.hwf spec.hns spec.P spec.hValid spec.hShare)
    (fun _ => spec.ownRel)
    (fun _ a v => spec.ownRel_wf a v)
    (fun _ a v => spec.ownRel_persistent a v)

theorem mkPrimHiTyRelOfSpec_hiPureDrop (spec : PrimHiSpec T GF pc) :
    HiPureDrop (mkPrimHiTyRelOfSpec (Eff := Eff) spec) :=
  ⟨fun _ => rfl⟩

theorem mkPrimHiTyRelOfSpec_hiCopy (spec : PrimHiSpec T GF pc)
    (ownRel_timeless : ∀ a v, Timeless (PROP := IProp GF) (spec.ownRel a v) := by
      intro _ _; infer_instance) :
    HiCopy (mkPrimHiTyRelOfSpec (Eff := Eff) spec) :=
  mkPureLeafHiTyRel_hiCopy spec.HiTy
    (mkPrimSemTyInterp pc spec.rty spec.hwf spec.hns spec.P spec.hValid spec.hShare)
    (mkPrimSemTyInterp_zeroShareSteps pc spec.rty spec.hwf spec.hns spec.P spec.hValid spec.hShare)
    spec.noSafePtrs
    (mkPrimSemTyInterp_unshareMask pc spec.rty spec.hwf spec.hns spec.P spec.hValid spec.hShare)
    (fun _ => spec.ownRel)
    (fun _ a v => spec.ownRel_wf a v)
    (fun _ a v => spec.ownRel_persistent a v)
    (fun _ a v => ownRel_timeless a v)
    (fun _ _ => inferInstance) (fun _ _ => inferInstance) (fun _ _ => inferInstance)

theorem mkPrimHiTyRelOfSpec_hiSend (spec : PrimHiSpec T GF pc) :
    HiSend (mkPrimHiTyRelOfSpec (Eff := Eff) spec) :=
  mkPureLeafHiTyRel_hiSend spec.HiTy
    (mkPrimSemTyInterp pc spec.rty spec.hwf spec.hns spec.P spec.hValid spec.hShare)
    (mkPrimSemTyInterp_zeroShareSteps pc spec.rty spec.hwf spec.hns spec.P spec.hValid spec.hShare)
    spec.noSafePtrs
    (mkPrimSemTyInterp_unshareMask pc spec.rty spec.hwf spec.hns spec.P spec.hValid spec.hShare)
    (fun _ => spec.ownRel)
    (fun _ a v => spec.ownRel_wf a v)
    (fun _ a v => spec.ownRel_persistent a v)
    (mkPrimSemTyInterp_send pc spec.rty spec.hwf spec.hns spec.P spec.hValid spec.hShare)
    (fun _ _ _ _ => .rfl)

theorem mkPrimHiTyRelOfSpec_hiSync (spec : PrimHiSpec T GF pc) :
    HiSync (mkPrimHiTyRelOfSpec (Eff := Eff) spec) :=
  mkPureLeafHiTyRel_hiSync spec.HiTy
    (mkPrimSemTyInterp pc spec.rty spec.hwf spec.hns spec.P spec.hValid spec.hShare)
    (mkPrimSemTyInterp_zeroShareSteps pc spec.rty spec.hwf spec.hns spec.P spec.hValid spec.hShare)
    spec.noSafePtrs
    (mkPrimSemTyInterp_unshareMask pc spec.rty spec.hwf spec.hns spec.P spec.hValid spec.hShare)
    (fun _ => spec.ownRel)
    (fun _ a v => spec.ownRel_wf a v)
    (fun _ a v => spec.ownRel_persistent a v)
    (mkPrimSemTyInterp_sync pc spec.rty spec.hwf spec.hns spec.P spec.hValid spec.hShare)
    (fun _ _ _ _ => .rfl)
    (fun a u => ⟨spec.ownRel a u, spec.ownRel_persistent a u, fun _ => .rfl⟩)
    (mkPrimSemTyInterp_shrPlace_split_timeless pc spec.rty spec.hwf spec.hns spec.P spec.hValid spec.hShare)

theorem mkPrimHiTyRelOfSpec_hiAgree (spec : PrimHiSpec T GF pc)
    (hAgree : ∀ a₁ a₂ v, spec.ownRel a₁ v -∗ spec.ownRel a₂ v -∗ (⌜a₁ = a₂⌝ : IProp GF)) :
    HiAgree (mkPrimHiTyRelOfSpec (Eff := Eff) spec) :=
  mkPureLeafHiTyRel_hiAgree spec.HiTy
    (mkPrimSemTyInterp pc spec.rty spec.hwf spec.hns spec.P spec.hValid spec.hShare)
    (mkPrimSemTyInterp_zeroShareSteps pc spec.rty spec.hwf spec.hns spec.P spec.hValid spec.hShare)
    spec.noSafePtrs
    (mkPrimSemTyInterp_unshareMask pc spec.rty spec.hwf spec.hns spec.P spec.hValid spec.hShare)
    (fun _ => spec.ownRel)
    (fun _ a v => spec.ownRel_wf a v)
    (fun _ a v => spec.ownRel_persistent a v)
    (fun _ a₁ a₂ v => hAgree a₁ a₂ v)

/-- Zero-boilerplate Layer-2 `HiTyRel` builder directly over `mkPrimSemTyInterp` and a
    thread-independent, persistent `ownRel : HiTy → LLBCVal → IProp GF`. -/
def mkPrimHiTyRel
    (HiTy : Type) [inh : Inhabited HiTy]
    (rty : ResolvedTy) (hwf : LLBC.Poly.ResolvedTyWf T pc.env.prog rty)
    (hns : rty.isCycleStub = false)
    (noSafePtrs : rty.ty.hasNoSafePtrs = true)
    (P : LLBCVal → MrValue → Prop)
    (hValid : ∀ {v mv}, P v mv → ⊢@{IProp GF} val_valid T pc.env mv rty.ty)
    (hShare : ∀ {v mv}, P v mv → ShareRel v v)
    (ownRel : HiTy → LLBCVal → IProp GF)
    (ownRel_wf : ∀ a v, ownRel a v ⊢@{IProp GF}
      ⌜v.isUnshared = true ∧ v.hasNoLoans = true ∧ v.hasNoBot = true ∧
        v.hasNoOuterAdt = true ∧ v.hasNoOuterUnsafeCell = true ∧ v.isDeepFreezeVal = true⌝)
    (ownRel_persistent : ∀ a v, Persistent (PROP := IProp GF) (ownRel a v)) :
    HiTyRel T GF Eff pc :=
  mkPrimHiTyRelOfSpec ⟨HiTy, rty, hwf, hns, noSafePtrs, P, hValid, hShare, ownRel, ownRel_wf,
    ownRel_persistent⟩

theorem mkPrimHiTyRel_hiPureDrop
    (HiTy : Type) [inh : Inhabited HiTy]
    (rty : ResolvedTy) (hwf : LLBC.Poly.ResolvedTyWf T pc.env.prog rty)
    (hns : rty.isCycleStub = false) (noSafePtrs : rty.ty.hasNoSafePtrs = true)
    (P : LLBCVal → MrValue → Prop)
    (hValid : ∀ {v mv}, P v mv → ⊢@{IProp GF} val_valid T pc.env mv rty.ty)
    (hShare : ∀ {v mv}, P v mv → ShareRel v v)
    (ownRel : HiTy → LLBCVal → IProp GF)
    (ownRel_wf : ∀ a v, ownRel a v ⊢@{IProp GF}
      ⌜v.isUnshared = true ∧ v.hasNoLoans = true ∧ v.hasNoBot = true ∧
        v.hasNoOuterAdt = true ∧ v.hasNoOuterUnsafeCell = true ∧ v.isDeepFreezeVal = true⌝)
    (ownRel_persistent : ∀ a v, Persistent (PROP := IProp GF) (ownRel a v)) :
    HiPureDrop (mkPrimHiTyRel (Eff := Eff) HiTy rty hwf hns noSafePtrs P hValid hShare
      ownRel ownRel_wf ownRel_persistent) :=
  mkPrimHiTyRelOfSpec_hiPureDrop ..

theorem mkPrimHiTyRel_hiCopy
    (HiTy : Type) [inh : Inhabited HiTy]
    (rty : ResolvedTy) (hwf : LLBC.Poly.ResolvedTyWf T pc.env.prog rty)
    (hns : rty.isCycleStub = false) (noSafePtrs : rty.ty.hasNoSafePtrs = true)
    (P : LLBCVal → MrValue → Prop)
    (hValid : ∀ {v mv}, P v mv → ⊢@{IProp GF} val_valid T pc.env mv rty.ty)
    (hShare : ∀ {v mv}, P v mv → ShareRel v v)
    (ownRel : HiTy → LLBCVal → IProp GF)
    (ownRel_wf : ∀ a v, ownRel a v ⊢@{IProp GF}
      ⌜v.isUnshared = true ∧ v.hasNoLoans = true ∧ v.hasNoBot = true ∧
        v.hasNoOuterAdt = true ∧ v.hasNoOuterUnsafeCell = true ∧ v.isDeepFreezeVal = true⌝)
    (ownRel_persistent : ∀ a v, Persistent (PROP := IProp GF) (ownRel a v))
    (ownRel_timeless : ∀ a v, Timeless (PROP := IProp GF) (ownRel a v) := by
      intro _ _; infer_instance) :
    HiCopy (mkPrimHiTyRel (Eff := Eff) HiTy rty hwf hns noSafePtrs P hValid hShare
      ownRel ownRel_wf ownRel_persistent) :=
  mkPrimHiTyRelOfSpec_hiCopy _ ownRel_timeless

theorem mkPrimHiTyRel_hiSend
    (HiTy : Type) [inh : Inhabited HiTy]
    (rty : ResolvedTy) (hwf : LLBC.Poly.ResolvedTyWf T pc.env.prog rty)
    (hns : rty.isCycleStub = false) (noSafePtrs : rty.ty.hasNoSafePtrs = true)
    (P : LLBCVal → MrValue → Prop)
    (hValid : ∀ {v mv}, P v mv → ⊢@{IProp GF} val_valid T pc.env mv rty.ty)
    (hShare : ∀ {v mv}, P v mv → ShareRel v v)
    (ownRel : HiTy → LLBCVal → IProp GF)
    (ownRel_wf : ∀ a v, ownRel a v ⊢@{IProp GF}
      ⌜v.isUnshared = true ∧ v.hasNoLoans = true ∧ v.hasNoBot = true ∧
        v.hasNoOuterAdt = true ∧ v.hasNoOuterUnsafeCell = true ∧ v.isDeepFreezeVal = true⌝)
    (ownRel_persistent : ∀ a v, Persistent (PROP := IProp GF) (ownRel a v)) :
    HiSend (mkPrimHiTyRel (Eff := Eff) HiTy rty hwf hns noSafePtrs P hValid hShare
      ownRel ownRel_wf ownRel_persistent) :=
  mkPrimHiTyRelOfSpec_hiSend ..

theorem mkPrimHiTyRel_hiSync
    (HiTy : Type) [inh : Inhabited HiTy]
    (rty : ResolvedTy) (hwf : LLBC.Poly.ResolvedTyWf T pc.env.prog rty)
    (hns : rty.isCycleStub = false) (noSafePtrs : rty.ty.hasNoSafePtrs = true)
    (P : LLBCVal → MrValue → Prop)
    (hValid : ∀ {v mv}, P v mv → ⊢@{IProp GF} val_valid T pc.env mv rty.ty)
    (hShare : ∀ {v mv}, P v mv → ShareRel v v)
    (ownRel : HiTy → LLBCVal → IProp GF)
    (ownRel_wf : ∀ a v, ownRel a v ⊢@{IProp GF}
      ⌜v.isUnshared = true ∧ v.hasNoLoans = true ∧ v.hasNoBot = true ∧
        v.hasNoOuterAdt = true ∧ v.hasNoOuterUnsafeCell = true ∧ v.isDeepFreezeVal = true⌝)
    (ownRel_persistent : ∀ a v, Persistent (PROP := IProp GF) (ownRel a v)) :
    HiSync (mkPrimHiTyRel (Eff := Eff) HiTy rty hwf hns noSafePtrs P hValid hShare
      ownRel ownRel_wf ownRel_persistent) :=
  mkPrimHiTyRelOfSpec_hiSync ..

theorem mkPrimHiTyRel_hiAgree
    (HiTy : Type) [inh : Inhabited HiTy]
    (rty : ResolvedTy) (hwf : LLBC.Poly.ResolvedTyWf T pc.env.prog rty)
    (hns : rty.isCycleStub = false) (noSafePtrs : rty.ty.hasNoSafePtrs = true)
    (P : LLBCVal → MrValue → Prop)
    (hValid : ∀ {v mv}, P v mv → ⊢@{IProp GF} val_valid T pc.env mv rty.ty)
    (hShare : ∀ {v mv}, P v mv → ShareRel v v)
    (ownRel : HiTy → LLBCVal → IProp GF)
    (ownRel_wf : ∀ a v, ownRel a v ⊢@{IProp GF}
      ⌜v.isUnshared = true ∧ v.hasNoLoans = true ∧ v.hasNoBot = true ∧
        v.hasNoOuterAdt = true ∧ v.hasNoOuterUnsafeCell = true ∧ v.isDeepFreezeVal = true⌝)
    (ownRel_persistent : ∀ a v, Persistent (PROP := IProp GF) (ownRel a v))
    (hAgree : ∀ a₁ a₂ v, ownRel a₁ v -∗ ownRel a₂ v -∗ (⌜a₁ = a₂⌝ : IProp GF)) :
    HiAgree (mkPrimHiTyRel (Eff := Eff) HiTy rty hwf hns noSafePtrs P hValid hShare
      ownRel ownRel_wf ownRel_persistent) :=
  mkPrimHiTyRelOfSpec_hiAgree _ hAgree

end PrimHiTyRelBuilder

end HiTyRelBuilders

/-! ## Section 3: Scalar Bitwidth & Representation Bridges (`UScalar` / `IScalar` ↔ `IntType`) -/

section ScalarBridges

open _root_.Aeneas.Std

/-- Convert `MiniRust.LLBC.UIntTy` to `MiniRust.IntType` under `[Target T]`. -/
@[reducible] def UIntTy.toMiniIntType (T : Type) [Target T] (uty : MiniRust.LLBC.UIntTy) : IntType :=
  { signed := .Unsigned, size := ⟨(MiniRust.LLBC.IntegerTy.Unsigned uty).byteSize (Target.ptrSize T).bytesNat⟩ }

/-- Convert `MiniRust.LLBC.IntTy` to `MiniRust.IntType` under `[Target T]`. -/
@[reducible] def IntTy.toMiniIntType (T : Type) [Target T] (ity : MiniRust.LLBC.IntTy) : IntType :=
  { signed := .Signed, size := ⟨(MiniRust.LLBC.IntegerTy.Signed ity).byteSize (Target.ptrSize T).bytesNat⟩ }

theorem UIntTy.toMiniIntType_numBits (T : Type) [Target T] (uty : MiniRust.LLBC.UIntTy) :
    _root_.Aeneas.Std.UIntTy.numBits ((Target.ptrSize T).bytesNat * 8) uty =
      (UIntTy.toMiniIntType T uty).size.bytesNat * 8 := by
  cases uty <;> rfl

theorem IntTy.toMiniIntType_numBits (T : Type) [Target T] (ity : MiniRust.LLBC.IntTy) :
    _root_.Aeneas.Std.IntTy.numBits ((Target.ptrSize T).bytesNat * 8) ity =
      (IntTy.toMiniIntType T ity).size.bytesNat * 8 := by
  cases ity <;> rfl

theorem UIntTy.toMiniIntType_signed (T : Type) [Target T] (uty : MiniRust.LLBC.UIntTy) :
    (UIntTy.toMiniIntType T uty).signed = .Unsigned := by
  cases uty <;> rfl

theorem IntTy.toMiniIntType_signed (T : Type) [Target T] (ity : MiniRust.LLBC.IntTy) :
    (IntTy.toMiniIntType T ity).signed = .Signed := by
  cases ity <;> rfl

theorem intType_size_pos_of_align? {T : Type} [Target T] {it : IntType} {al : Align}
    (hal : it.align? T = some al) : 0 < it.size.bytesNat := by
  unfold IntType.align? at hal
  cases hab : Align.fromBytes it.size.bytes with
  | none => simp [hab] at hal
  | some natAl =>
    unfold Align.fromBytes at hab
    cases hpow : SpecInt.isPowerOfTwo it.size.bytes with
    | false => simp [hpow] at hab
    | true =>
      unfold SpecInt.isPowerOfTwo at hpow
      by_cases hle : it.size.bytes ≤ 0
      · simp [hle] at hpow
      · change 0 < it.size.raw
        have hpos : (0 : Int) < Int.ofNat it.size.raw := Int.lt_of_not_ge hle
        exact Int.ofNat_lt.mp hpos

theorem UScalar.toMiniIntType_canRepresent {T : Type} [Target T]
    {uty : MiniRust.LLBC.UIntTy} {al : Align}
    (hal : (UIntTy.toMiniIntType T uty).align? T = some al)
    (a : UScalar ((Target.ptrSize T).bytesNat * 8) uty) :
    (UIntTy.toMiniIntType T uty).canRepresent a.val = true := by
  have hpos : 0 < (UIntTy.toMiniIntType T uty).size.bytesNat := intType_size_pos_of_align? hal
  have hne0 : (UIntTy.toMiniIntType T uty).size.isZero = false := by
    unfold Size.isZero
    exact beq_false_of_ne (Nat.ne_of_gt hpos)
  have hbits : _root_.Aeneas.Std.UIntTy.numBits ((Target.ptrSize T).bytesNat * 8) uty =
      (UIntTy.toMiniIntType T uty).size.raw * 8 :=
    UIntTy.toMiniIntType_numBits T uty
  have hlt_nat : a.bv.toNat < 2 ^ ((UIntTy.toMiniIntType T uty).size.raw * 8) := by
    rw [← hbits]
    exact a.bv.isLt
  have hlt_int : (a.bv.toNat : Int) < ((2 ^ ((UIntTy.toMiniIntType T uty).size.raw * 8) : Nat) : Int) := by
    exact_mod_cast hlt_nat
  unfold IntType.canRepresent SpecInt.inBounds SpecInt.bringInBounds
  simp only [hne0, UIntTy.toMiniIntType_signed, Bool.false_eq_true, ↓reduceIte,
    Bool.not_false, Bool.true_and, beq_iff_eq]
  have haval : a.val = (a.bv.toNat : Int) := rfl
  rw [haval, Int.ofNat_eq_natCast]
  exact (Int.emod_eq_of_lt (Int.natCast_nonneg _) hlt_int).symm

theorem IScalar.toMiniIntType_canRepresent {T : Type} [Target T]
    {ity : MiniRust.LLBC.IntTy} {al : Align}
    (hal : (IntTy.toMiniIntType T ity).align? T = some al)
    (a : IScalar ((Target.ptrSize T).bytesNat * 8) ity) :
    (IntTy.toMiniIntType T ity).canRepresent a.val = true := by
  have hpos : 0 < (IntTy.toMiniIntType T ity).size.bytesNat := intType_size_pos_of_align? hal
  have hne0 : (IntTy.toMiniIntType T ity).size.isZero = false := by
    unfold Size.isZero
    exact beq_false_of_ne (Nat.ne_of_gt hpos)
  have hw_eq : _root_.Aeneas.Std.IntTy.numBits ((Target.ptrSize T).bytesNat * 8) ity =
      (IntTy.toMiniIntType T ity).size.raw * 8 :=
    IntTy.toMiniIntType_numBits T ity
  have hw_pos : 0 < (IntTy.toMiniIntType T ity).size.raw * 8 := Nat.mul_pos hpos (by decide)
  have hb := a.hBounds
  rw [hw_eq] at hb
  let w := (IntTy.toMiniIntType T ity).size.raw * 8
  have hw_split : w = (w - 1) + 1 := by omega
  have hpow_m : ((2 ^ w : Nat) : Int) = 2 * ((2 ^ (w - 1) : Nat) : Int) := by
    have hnat : 2 ^ w = 2 * 2 ^ (w - 1) := by
      conv => lhs; rw [hw_split]
      rw [Nat.pow_succ, Nat.mul_comm]
    exact_mod_cast hnat
  have hlo : -((2 ^ (w - 1) : Nat) : Int) ≤ a.val := by
    have := hb.1
    push_cast at this ⊢
    exact this
  have hhi : a.val < ((2 ^ (w - 1) : Nat) : Int) := by
    have := hb.2
    push_cast at this ⊢
    exact this
  unfold IntType.canRepresent SpecInt.inBounds SpecInt.bringInBounds
  simp only [hne0, IntTy.toMiniIntType_signed, Bool.false_eq_true, ↓reduceIte,
    Bool.not_false, Bool.true_and, beq_iff_eq, Int.ofNat_eq_natCast]
  change a.val = if Int.emod a.val ((2 ^ w : Nat) : Int) ≥ ((2 ^ (w - 1) : Nat) : Int) then
    Int.emod a.val ((2 ^ w : Nat) : Int) - ((2 ^ w : Nat) : Int)
  else Int.emod a.val ((2 ^ w : Nat) : Int)
  by_cases hnonneg : 0 ≤ a.val
  · have hmod : Int.emod a.val ((2 ^ w : Nat) : Int) = a.val :=
      Int.emod_eq_of_lt hnonneg (by omega)
    rw [hmod]
    have hnotge : ¬ (a.val ≥ ((2 ^ (w - 1) : Nat) : Int)) := by omega
    split <;> omega
  · have hadd_nn : 0 ≤ a.val + ((2 ^ w : Nat) : Int) := by omega
    have hadd_lt : a.val + ((2 ^ w : Nat) : Int) < ((2 ^ w : Nat) : Int) := by omega
    have hmod : Int.emod a.val ((2 ^ w : Nat) : Int) = a.val + ((2 ^ w : Nat) : Int) := by
      change a.val % ((2 ^ w : Nat) : Int) = a.val + ((2 ^ w : Nat) : Int)
      rw [← Int.add_emod_right a.val ((2 ^ w : Nat) : Int), Int.emod_eq_of_lt hadd_nn hadd_lt]
    rw [hmod]
    have hge : a.val + ((2 ^ w : Nat) : Int) ≥ ((2 ^ (w - 1) : Nat) : Int) := by omega
    split <;> omega

theorem UScalar.exists_of_toMiniIntType_canRepresent {T : Type} [Target T]
    {uty : MiniRust.LLBC.UIntTy} {al : Align}
    (hal : (UIntTy.toMiniIntType T uty).align? T = some al) {x : Int}
    (hrep : (UIntTy.toMiniIntType T uty).canRepresent x = true) :
    ∃ a : UScalar ((Target.ptrSize T).bytesNat * 8) uty, a.val = x := by
  have hpos : 0 < (UIntTy.toMiniIntType T uty).size.bytesNat := intType_size_pos_of_align? hal
  have hne0 : (UIntTy.toMiniIntType T uty).size.isZero = false := by
    unfold Size.isZero; exact beq_false_of_ne (Nat.ne_of_gt hpos)
  unfold IntType.canRepresent SpecInt.inBounds SpecInt.bringInBounds at hrep
  simp only [hne0, UIntTy.toMiniIntType_signed, Bool.false_eq_true, ↓reduceIte,
    Bool.not_false, Bool.true_and, beq_iff_eq, Int.ofNat_eq_natCast] at hrep
  have hm_pos : (0 : Int) < ((2 ^ ((UIntTy.toMiniIntType T uty).size.raw * 8) : Nat) : Int) := by
    exact_mod_cast Nat.pow_pos (n := (UIntTy.toMiniIntType T uty).size.raw * 8) (by decide : 0 < 2)
  have hlo : 0 ≤ x := by
    rw [hrep]
    exact Int.emod_nonneg x (Int.ne_of_gt hm_pos)
  have hhi : x < ((2 ^ ((UIntTy.toMiniIntType T uty).size.raw * 8) : Nat) : Int) := by
    rw [hrep]
    exact Int.emod_lt_of_pos x hm_pos
  have hlt_nat : x.toNat < 2 ^ (_root_.Aeneas.Std.UIntTy.numBits ((Target.ptrSize T).bytesNat * 8) uty) := by
    rw [UIntTy.toMiniIntType_numBits T uty]
    have h1 : (x.toNat : Int) < ((2 ^ ((UIntTy.toMiniIntType T uty).size.raw * 8) : Nat) : Int) := by
      rw [Int.toNat_of_nonneg hlo]; exact hhi
    exact Int.ofNat_lt.mp h1
  refine ⟨UScalar.ofNatCore x.toNat hlt_nat, ?_⟩
  simp only [UScalar.ofNatCore_val, Int.ofNat_eq_natCast]
  exact Int.toNat_of_nonneg hlo

theorem IScalar.exists_of_toMiniIntType_canRepresent {T : Type} [Target T]
    {ity : MiniRust.LLBC.IntTy} {al : Align}
    (hal : (IntTy.toMiniIntType T ity).align? T = some al) {x : Int}
    (hrep : (IntTy.toMiniIntType T ity).canRepresent x = true) :
    ∃ a : IScalar ((Target.ptrSize T).bytesNat * 8) ity, a.val = x := by
  have hpos : 0 < (IntTy.toMiniIntType T ity).size.bytesNat := intType_size_pos_of_align? hal
  have hne0 : (IntTy.toMiniIntType T ity).size.isZero = false := by
    unfold Size.isZero; exact beq_false_of_ne (Nat.ne_of_gt hpos)
  have hw_eq : _root_.Aeneas.Std.IntTy.numBits ((Target.ptrSize T).bytesNat * 8) ity =
      (IntTy.toMiniIntType T ity).size.raw * 8 :=
    IntTy.toMiniIntType_numBits T ity
  have hw_pos : 0 < _root_.Aeneas.Std.IntTy.numBits ((Target.ptrSize T).bytesNat * 8) ity := by
    rw [hw_eq]; exact Nat.mul_pos hpos (by decide)
  let w := (IntTy.toMiniIntType T ity).size.raw * 8
  have hw_split : w = (w - 1) + 1 := by omega
  have hpow_m : ((2 ^ w : Nat) : Int) = 2 * ((2 ^ (w - 1) : Nat) : Int) := by
    have hnat : 2 ^ w = 2 * 2 ^ (w - 1) := by
      conv => lhs; rw [hw_split]
      rw [Nat.pow_succ, Nat.mul_comm]
    exact_mod_cast hnat
  have hm_pos : (0 : Int) < ((2 ^ w : Nat) : Int) := by
    exact_mod_cast Nat.pow_pos (n := w) (by decide : 0 < 2)
  unfold IntType.canRepresent SpecInt.inBounds SpecInt.bringInBounds at hrep
  simp only [hne0, IntTy.toMiniIntType_signed, Bool.false_eq_true, ↓reduceIte,
    Bool.not_false, Bool.true_and, beq_iff_eq, Int.ofNat_eq_natCast] at hrep
  change x = if Int.emod x ((2 ^ w : Nat) : Int) ≥ ((2 ^ (w - 1) : Nat) : Int) then
    Int.emod x ((2 ^ w : Nat) : Int) - ((2 ^ w : Nat) : Int)
  else Int.emod x ((2 ^ w : Nat) : Int) at hrep
  have hrem_lo : 0 ≤ Int.emod x ((2 ^ w : Nat) : Int) := Int.emod_nonneg x (Int.ne_of_gt hm_pos)
  have hrem_hi : Int.emod x ((2 ^ w : Nat) : Int) < ((2 ^ w : Nat) : Int) := Int.emod_lt_of_pos x hm_pos
  have hbounds : IScalar.min ((Target.ptrSize T).bytesNat * 8) ity ≤ x ∧
      x ≤ IScalar.max ((Target.ptrSize T).bytesNat * 8) ity := by
    simp only [IScalar.min, IScalar.max, hw_eq]
    have h2 : ((2 ^ (w - 1) : Nat) : Int) = (2 : Int) ^ (w - 1) := by push_cast; rfl
    rw [← h2]
    split at hrep <;> omega
  exact ⟨IScalar.ofIntCore x hw_pos hbounds, IScalar.ofIntCore_val x hw_pos hbounds⟩

@[simp] theorem UIntTy.toMiniIntType_validSize_x86_64 (uty : MiniRust.LLBC.UIntTy) :
    Target.validSize X86_64 (UIntTy.toMiniIntType X86_64 uty).size = true := by
  cases uty <;> decide

@[simp] theorem IntTy.toMiniIntType_validSize_x86_64 (ity : MiniRust.LLBC.IntTy) :
    Target.validSize X86_64 (IntTy.toMiniIntType X86_64 ity).size = true := by
  cases ity <;> decide

@[simp] theorem UIntTy.toMiniIntType_align?_x86_64 (uty : MiniRust.LLBC.UIntTy) :
    (UIntTy.toMiniIntType X86_64 uty).align? X86_64 =
      some ⟨(UIntTy.toMiniIntType X86_64 uty).size.bytesNat.log2⟩ := by
  cases uty <;> decide

@[simp] theorem IntTy.toMiniIntType_align?_x86_64 (ity : MiniRust.LLBC.IntTy) :
    (IntTy.toMiniIntType X86_64 ity).align? X86_64 =
      some ⟨(IntTy.toMiniIntType X86_64 ity).size.bytesNat.log2⟩ := by
  cases ity <;> decide

end ScalarBridges

/-! ## Section 4: Concrete Primitive `HiTyRel` Instances & Marker Instances -/

section ConcretePrimitiveHiTyRels

variable {T : Type} [Target T] {GF : BundledGFunctors} {hlc : HasLC}
  [InvGS_gen hlc GF] [BasicMemGS T GF] [LLBCBaseGS GF]
  {Eff : _root_.ITree.Effect.{0}}

/-! ### 4.1 `unitHiTyRel` (`()`) -/

@[reducible] private def unitHiSpec (pc : ProgCtx T) : PrimHiSpec T GF pc where
  HiTy := Unit
  rty := unitResolvedTy
  hwf := unitResolvedTy_wf pc
  hns := rfl
  noSafePtrs := by simp [unitResolvedTy, MiniRust.Poly.unitTy, Ty.hasNoSafePtrs, Ty.hasNoSafePtrsFields]
  P v mv := v = .unit ∧ mv = .Tuple []
  hValid := by
    rintro v mv ⟨rfl, rfl⟩
    simp only [unitResolvedTy, MiniRust.Poly.unitTy, val_valid, tuple_fields_valid, SpecList.len]
    isplitr
    · ipureintro; rfl
    · itrivial
  hShare := by rintro v mv ⟨rfl, rfl⟩; exact ShareRel.tuple .nil
  ownRel _ v := iprop(⌜v = .unit⌝)
  ownRel_wf _ v := by
    iintro %hv; subst hv; ipureintro
    simp [LLBCVal.unit, LLBCVal.hasNoOuterAdt, LLBCVal.hasNoOuterUnsafeCell]
  ownRel_persistent _ _ := inferInstance

/-- Layer-2 `HiTyRel` for Rust unit `()` (`HiTy := Unit`, `v = .unit`). -/
def unitHiTyRel (pc : ProgCtx T) : HiTyRel T GF Eff pc :=
  mkPrimHiTyRelOfSpec (unitHiSpec pc)

instance instHiPureDropUnitHiTyRel (pc : ProgCtx T) :
    HiPureDrop (unitHiTyRel (GF := GF) (Eff := Eff) pc) :=
  mkPrimHiTyRelOfSpec_hiPureDrop (unitHiSpec pc)

instance instHiCopyUnitHiTyRel (pc : ProgCtx T) :
    HiCopy (unitHiTyRel (GF := GF) (Eff := Eff) pc) :=
  mkPrimHiTyRelOfSpec_hiCopy (unitHiSpec pc)

instance instHiSendUnitHiTyRel (pc : ProgCtx T) :
    HiSend (unitHiTyRel (GF := GF) (Eff := Eff) pc) :=
  mkPrimHiTyRelOfSpec_hiSend (unitHiSpec pc)

instance instHiSyncUnitHiTyRel (pc : ProgCtx T) :
    HiSync (unitHiTyRel (GF := GF) (Eff := Eff) pc) :=
  mkPrimHiTyRelOfSpec_hiSync (unitHiSpec pc)

instance instHiAgreeUnitHiTyRel (pc : ProgCtx T) :
    HiAgree (unitHiTyRel (GF := GF) (Eff := Eff) pc) :=
  mkPrimHiTyRelOfSpec_hiAgree (unitHiSpec pc)
    (fun () () _ => by iintro _ _; ipureintro; rfl)

@[simp] theorem unitHiTyRel_resolvedTy (pc : ProgCtx T) :
    (unitHiTyRel (GF := GF) (Eff := Eff) pc).semInterp.resolvedTy = unitResolvedTy := rfl

@[simp] theorem unitHiTyRel_ownRel (pc : ProgCtx T) (γt : LLBCThreadId) (a : Unit) (v : LLBCVal) :
    (unitHiTyRel (GF := GF) (Eff := Eff) pc).ownRel γt a v = iprop(⌜v = .unit⌝) := rfl

@[simp] theorem unitHiTyRel_shrRel (pc : ProgCtx T) (γt : LLBCThreadId) (q : Qp)
    (a : Unit) (w : Unit) (u : LLBCVal) :
    (unitHiTyRel (GF := GF) (Eff := Eff) pc).shrRel γt q a w u = iprop(⌜u = .unit⌝) := rfl

theorem unitHiTyRel_hiOwnVal_iff (pc : ProgCtx T) (γt : LLBCThreadId) (a : Unit) (mv : MrValue) :
    (unitHiTyRel (GF := GF) (Eff := Eff) pc).hiOwnVal γt a mv ⊣⊢@{IProp GF} ⌜mv = .Tuple []⌝ := by
  dsimp only [unitHiTyRel, unitHiSpec, mkPrimHiTyRelOfSpec, mkPureLeafHiTyRel,
    mkNoSafePtrHiTyRel, mkPrimSemTyInterp]
  isplit
  · iintro ⟨%v, ⟨%hv, %hmv⟩, _, _⟩
    ipureintro; exact hmv
  · iintro %hmv
    iexists .unit
    isplitr; · ipureintro; exact ⟨rfl, hmv⟩
    isplitr; · ipureintro; exact ⟨.Tuple [], rfl, rfl⟩
    ipureintro; rfl

/-! ### 4.2 `boolHiTyRel` (`Bool`) -/

@[reducible] private def boolHiSpec (pc : ProgCtx T) : PrimHiSpec T GF pc where
  HiTy := Bool
  rty := boolResolvedTy
  hwf := boolResolvedTy_wf pc
  hns := rfl
  noSafePtrs := by simp [boolResolvedTy, Ty.hasNoSafePtrs]
  P v mv := ∃ b : Bool, v = .bool b ∧ mv = .Bool b
  hValid := by rintro v mv ⟨b, rfl, rfl⟩; simp only [boolResolvedTy, val_valid]; itrivial
  hShare := by rintro v mv ⟨b, rfl, rfl⟩; exact ShareRel.bool b
  ownRel b v := iprop(⌜v = .bool b⌝)
  ownRel_wf _ v := by
    iintro %hv; subst hv; ipureintro
    simp [LLBCVal.hasNoOuterAdt, LLBCVal.hasNoOuterUnsafeCell]
  ownRel_persistent _ _ := inferInstance

/-- Layer-2 `HiTyRel` for Rust `bool` (`HiTy := Bool`, `v = .bool b`). -/
def boolHiTyRel (pc : ProgCtx T) : HiTyRel T GF Eff pc :=
  mkPrimHiTyRelOfSpec (boolHiSpec pc)

instance instHiPureDropBoolHiTyRel (pc : ProgCtx T) :
    HiPureDrop (boolHiTyRel (GF := GF) (Eff := Eff) pc) :=
  mkPrimHiTyRelOfSpec_hiPureDrop (boolHiSpec pc)

instance instHiCopyBoolHiTyRel (pc : ProgCtx T) :
    HiCopy (boolHiTyRel (GF := GF) (Eff := Eff) pc) :=
  mkPrimHiTyRelOfSpec_hiCopy (boolHiSpec pc)

instance instHiSendBoolHiTyRel (pc : ProgCtx T) :
    HiSend (boolHiTyRel (GF := GF) (Eff := Eff) pc) :=
  mkPrimHiTyRelOfSpec_hiSend (boolHiSpec pc)

instance instHiSyncBoolHiTyRel (pc : ProgCtx T) :
    HiSync (boolHiTyRel (GF := GF) (Eff := Eff) pc) :=
  mkPrimHiTyRelOfSpec_hiSync (boolHiSpec pc)

instance instHiAgreeBoolHiTyRel (pc : ProgCtx T) :
    HiAgree (boolHiTyRel (GF := GF) (Eff := Eff) pc) :=
  mkPrimHiTyRelOfSpec_hiAgree (boolHiSpec pc)
    (fun b₁ b₂ v => by
      iintro %h1 %h2
      rw [h1] at h2
      ipureintro
      exact LLBCVal.bool.inj h2)

@[simp] theorem boolHiTyRel_resolvedTy (pc : ProgCtx T) :
    (boolHiTyRel (GF := GF) (Eff := Eff) pc).semInterp.resolvedTy = boolResolvedTy := rfl

@[simp] theorem boolHiTyRel_ownRel (pc : ProgCtx T) (γt : LLBCThreadId) (b : Bool) (v : LLBCVal) :
    (boolHiTyRel (GF := GF) (Eff := Eff) pc).ownRel γt b v = iprop(⌜v = .bool b⌝) := rfl

@[simp] theorem boolHiTyRel_shrRel (pc : ProgCtx T) (γt : LLBCThreadId) (q : Qp)
    (b : Bool) (w : Unit) (u : LLBCVal) :
    (boolHiTyRel (GF := GF) (Eff := Eff) pc).shrRel γt q b w u = iprop(⌜u = .bool b⌝) := rfl

theorem boolHiTyRel_hiOwnVal_iff (pc : ProgCtx T) (γt : LLBCThreadId) (b : Bool) (mv : MrValue) :
    (boolHiTyRel (GF := GF) (Eff := Eff) pc).hiOwnVal γt b mv ⊣⊢@{IProp GF} ⌜mv = .Bool b⌝ := by
  dsimp only [boolHiTyRel, boolHiSpec, mkPrimHiTyRelOfSpec, mkPureLeafHiTyRel,
    mkNoSafePtrHiTyRel, mkPrimSemTyInterp]
  isplit
  · iintro ⟨%v, ⟨%b', %hv, %hmv⟩, _, %hvb⟩
    rw [hvb] at hv
    obtain rfl := LLBCVal.bool.inj hv
    ipureintro; exact hmv
  · iintro %hmv
    iexists (.bool b)
    isplitr; · ipureintro; exact ⟨b, rfl, hmv⟩
    isplitr; · ipureintro; exact ⟨.Bool b, b, rfl, rfl⟩
    ipureintro; rfl

/-! ### 4.3 `charHiTyRel` (`Char`) -/

@[reducible] private def charHiSpec (pc : ProgCtx T) : PrimHiSpec T GF pc where
  HiTy := Char
  rty := charResolvedTy T
  hwf := charResolvedTy_wf pc
  hns := rfl
  noSafePtrs := by simp [charResolvedTy, IntType.charType, Ty.hasNoSafePtrs]
  P v mv := ∃ c : UInt32, v = .char c ∧ mv = .Int (Int.ofNat c.toNat) ∧ charUInt32Valid c
  hValid := by
    rintro v mv ⟨c, rfl, rfl, hc⟩
    simp only [charResolvedTy, IntType.charType, val_valid]
    isplitr
    · ipureintro; exact char_u32_canRepresent hc
    · ipureintro; exact hc
  hShare := by rintro v mv ⟨c, rfl, rfl, _⟩; exact ShareRel.char c
  ownRel c v := iprop(⌜v = .char c.val⌝)
  ownRel_wf _ v := by
    iintro %hv; subst hv; ipureintro
    simp [LLBCVal.hasNoOuterAdt, LLBCVal.hasNoOuterUnsafeCell]
  ownRel_persistent _ _ := inferInstance

/-- Layer-2 `HiTyRel` for Rust `char` (`HiTy := Char`, `v = .char c.val`). -/
def charHiTyRel (pc : ProgCtx T) : HiTyRel T GF Eff pc :=
  mkPrimHiTyRelOfSpec (charHiSpec pc)

instance instHiPureDropCharHiTyRel (pc : ProgCtx T) :
    HiPureDrop (charHiTyRel (GF := GF) (Eff := Eff) pc) :=
  mkPrimHiTyRelOfSpec_hiPureDrop (charHiSpec pc)

instance instHiCopyCharHiTyRel (pc : ProgCtx T) :
    HiCopy (charHiTyRel (GF := GF) (Eff := Eff) pc) :=
  mkPrimHiTyRelOfSpec_hiCopy (charHiSpec pc)

instance instHiSendCharHiTyRel (pc : ProgCtx T) :
    HiSend (charHiTyRel (GF := GF) (Eff := Eff) pc) :=
  mkPrimHiTyRelOfSpec_hiSend (charHiSpec pc)

instance instHiSyncCharHiTyRel (pc : ProgCtx T) :
    HiSync (charHiTyRel (GF := GF) (Eff := Eff) pc) :=
  mkPrimHiTyRelOfSpec_hiSync (charHiSpec pc)

instance instHiAgreeCharHiTyRel (pc : ProgCtx T) :
    HiAgree (charHiTyRel (GF := GF) (Eff := Eff) pc) :=
  mkPrimHiTyRelOfSpec_hiAgree (charHiSpec pc)
    (fun c₁ c₂ v => by
      iintro %h1 %h2
      rw [h1] at h2
      ipureintro
      exact Char.ext (LLBCVal.char.inj h2))

@[simp] theorem charHiTyRel_resolvedTy (pc : ProgCtx T) :
    (charHiTyRel (GF := GF) (Eff := Eff) pc).semInterp.resolvedTy = charResolvedTy T := rfl

@[simp] theorem charHiTyRel_ownRel (pc : ProgCtx T) (γt : LLBCThreadId) (c : Char) (v : LLBCVal) :
    (charHiTyRel (GF := GF) (Eff := Eff) pc).ownRel γt c v = iprop(⌜v = .char c.val⌝) := rfl

@[simp] theorem charHiTyRel_shrRel (pc : ProgCtx T) (γt : LLBCThreadId) (q : Qp)
    (c : Char) (w : Unit) (u : LLBCVal) :
    (charHiTyRel (GF := GF) (Eff := Eff) pc).shrRel γt q c w u = iprop(⌜u = .char c.val⌝) := rfl

theorem charHiTyRel_hiOwnVal_iff (pc : ProgCtx T) (γt : LLBCThreadId) (c : Char) (mv : MrValue) :
    (charHiTyRel (GF := GF) (Eff := Eff) pc).hiOwnVal γt c mv ⊣⊢@{IProp GF}
      ⌜mv = .Int (Int.ofNat c.val.toNat)⌝ := by
  dsimp only [charHiTyRel, charHiSpec, mkPrimHiTyRelOfSpec, mkPureLeafHiTyRel,
    mkNoSafePtrHiTyRel, mkPrimSemTyInterp]
  isplit
  · iintro ⟨%v, ⟨%c', %hv, %hmv, _⟩, _, %hvc⟩
    rw [hvc] at hv
    obtain rfl := LLBCVal.char.inj hv
    ipureintro; exact hmv
  · iintro %hmv
    iexists (.char c.val)
    isplitr; · ipureintro; exact ⟨c.val, rfl, hmv, char_val_charUInt32Valid c⟩
    isplitr; · ipureintro; exact ⟨.Int (Int.ofNat c.val.toNat), c.val, rfl, rfl, char_val_charUInt32Valid c⟩
    ipureintro; rfl

/-! ### 4.4 `uScalarHiTyRel` & `iScalarHiTyRel` (`UScalar` / `IScalar`) -/

@[reducible] private def uScalarHiSpec (pc : ProgCtx T) (uty : MiniRust.LLBC.UIntTy) (al : Align)
    (hsz : Target.validSize T (UIntTy.toMiniIntType T uty).size = true)
    (hal : (UIntTy.toMiniIntType T uty).align? T = some al) : PrimHiSpec T GF pc where
  HiTy := _root_.Aeneas.Std.UScalar ((Target.ptrSize T).bytesNat * 8) uty
  rty := intResolvedTy (UIntTy.toMiniIntType T uty) al
  hwf := intResolvedTy_wf pc (UIntTy.toMiniIntType T uty) al hsz hal
  hns := rfl
  noSafePtrs := by simp [intResolvedTy, Ty.hasNoSafePtrs]
  P v mv := ∃ n : Int, v = .int n ∧ mv = .Int n ∧ (UIntTy.toMiniIntType T uty).canRepresent n = true
  hValid := by
    rintro v mv ⟨n, rfl, rfl, hrep⟩
    simp only [intResolvedTy, val_valid]
    ipureintro; exact hrep
  hShare := by rintro v mv ⟨n, rfl, rfl, _⟩; exact ShareRel.int n
  ownRel a v := iprop(⌜v = .int a.val⌝)
  ownRel_wf _ v := by
    iintro %hv; subst hv; ipureintro
    simp [LLBCVal.hasNoOuterAdt, LLBCVal.hasNoOuterUnsafeCell]
  ownRel_persistent _ _ := inferInstance

/-- Layer-2 `HiTyRel` for unsigned machine integers `UScalar ((Target.ptrSize T).bytesNat * 8) uty`. -/
def uScalarHiTyRel (pc : ProgCtx T) (uty : MiniRust.LLBC.UIntTy) (al : Align)
    (hsz : Target.validSize T (UIntTy.toMiniIntType T uty).size = true)
    (hal : (UIntTy.toMiniIntType T uty).align? T = some al) :
    HiTyRel T GF Eff pc :=
  mkPrimHiTyRelOfSpec (uScalarHiSpec pc uty al hsz hal)

instance instHiPureDropUScalarHiTyRel (pc : ProgCtx T) (uty : MiniRust.LLBC.UIntTy) (al : Align)
    (hsz : Target.validSize T (UIntTy.toMiniIntType T uty).size = true)
    (hal : (UIntTy.toMiniIntType T uty).align? T = some al) :
    HiPureDrop (uScalarHiTyRel (GF := GF) (Eff := Eff) pc uty al hsz hal) :=
  mkPrimHiTyRelOfSpec_hiPureDrop (uScalarHiSpec pc uty al hsz hal)

instance instHiCopyUScalarHiTyRel (pc : ProgCtx T) (uty : MiniRust.LLBC.UIntTy) (al : Align)
    (hsz : Target.validSize T (UIntTy.toMiniIntType T uty).size = true)
    (hal : (UIntTy.toMiniIntType T uty).align? T = some al) :
    HiCopy (uScalarHiTyRel (GF := GF) (Eff := Eff) pc uty al hsz hal) :=
  mkPrimHiTyRelOfSpec_hiCopy (uScalarHiSpec pc uty al hsz hal)

instance instHiSendUScalarHiTyRel (pc : ProgCtx T) (uty : MiniRust.LLBC.UIntTy) (al : Align)
    (hsz : Target.validSize T (UIntTy.toMiniIntType T uty).size = true)
    (hal : (UIntTy.toMiniIntType T uty).align? T = some al) :
    HiSend (uScalarHiTyRel (GF := GF) (Eff := Eff) pc uty al hsz hal) :=
  mkPrimHiTyRelOfSpec_hiSend (uScalarHiSpec pc uty al hsz hal)

instance instHiSyncUScalarHiTyRel (pc : ProgCtx T) (uty : MiniRust.LLBC.UIntTy) (al : Align)
    (hsz : Target.validSize T (UIntTy.toMiniIntType T uty).size = true)
    (hal : (UIntTy.toMiniIntType T uty).align? T = some al) :
    HiSync (uScalarHiTyRel (GF := GF) (Eff := Eff) pc uty al hsz hal) :=
  mkPrimHiTyRelOfSpec_hiSync (uScalarHiSpec pc uty al hsz hal)

instance instHiAgreeUScalarHiTyRel (pc : ProgCtx T) (uty : MiniRust.LLBC.UIntTy) (al : Align)
    (hsz : Target.validSize T (UIntTy.toMiniIntType T uty).size = true)
    (hal : (UIntTy.toMiniIntType T uty).align? T = some al) :
    HiAgree (uScalarHiTyRel (GF := GF) (Eff := Eff) pc uty al hsz hal) :=
  mkPrimHiTyRelOfSpec_hiAgree (uScalarHiSpec pc uty al hsz hal)
    (fun a₁ a₂ v => by
      iintro %h1 %h2
      rw [h1] at h2
      ipureintro
      exact (_root_.Aeneas.Std.UScalar.eq_iff_val_eq a₁ a₂).mpr (LLBCVal.int.inj h2))

@[simp] theorem uScalarHiTyRel_resolvedTy (pc : ProgCtx T) (uty : MiniRust.LLBC.UIntTy) (al : Align)
    (hsz : Target.validSize T (UIntTy.toMiniIntType T uty).size = true)
    (hal : (UIntTy.toMiniIntType T uty).align? T = some al) :
    (uScalarHiTyRel (GF := GF) (Eff := Eff) pc uty al hsz hal).semInterp.resolvedTy =
      intResolvedTy (UIntTy.toMiniIntType T uty) al := rfl

@[simp] theorem uScalarHiTyRel_ownRel (pc : ProgCtx T) (uty : MiniRust.LLBC.UIntTy) (al : Align)
    (hsz : Target.validSize T (UIntTy.toMiniIntType T uty).size = true)
    (hal : (UIntTy.toMiniIntType T uty).align? T = some al)
    (γt : LLBCThreadId) (a : _root_.Aeneas.Std.UScalar ((Target.ptrSize T).bytesNat * 8) uty)
    (v : LLBCVal) :
    (uScalarHiTyRel (GF := GF) (Eff := Eff) pc uty al hsz hal).ownRel γt a v =
      iprop(⌜v = .int a.val⌝) := rfl

@[simp] theorem uScalarHiTyRel_shrRel (pc : ProgCtx T) (uty : MiniRust.LLBC.UIntTy) (al : Align)
    (hsz : Target.validSize T (UIntTy.toMiniIntType T uty).size = true)
    (hal : (UIntTy.toMiniIntType T uty).align? T = some al)
    (γt : LLBCThreadId) (q : Qp)
    (a : _root_.Aeneas.Std.UScalar ((Target.ptrSize T).bytesNat * 8) uty)
    (w : Unit) (u : LLBCVal) :
    (uScalarHiTyRel (GF := GF) (Eff := Eff) pc uty al hsz hal).shrRel γt q a w u =
      iprop(⌜u = .int a.val⌝) := rfl

theorem uScalarHiTyRel_hiOwnVal_iff (pc : ProgCtx T) (uty : MiniRust.LLBC.UIntTy) (al : Align)
    (hsz : Target.validSize T (UIntTy.toMiniIntType T uty).size = true)
    (hal : (UIntTy.toMiniIntType T uty).align? T = some al)
    (γt : LLBCThreadId) (a : _root_.Aeneas.Std.UScalar ((Target.ptrSize T).bytesNat * 8) uty)
    (mv : MrValue) :
    (uScalarHiTyRel (GF := GF) (Eff := Eff) pc uty al hsz hal).hiOwnVal γt a mv ⊣⊢@{IProp GF}
      ⌜mv = .Int a.val⌝ := by
  dsimp only [uScalarHiTyRel, uScalarHiSpec, mkPrimHiTyRelOfSpec, mkPureLeafHiTyRel,
    mkNoSafePtrHiTyRel, mkPrimSemTyInterp]
  isplit
  · iintro ⟨%v, ⟨%n, %hv, %hmv, _⟩, _, %hva⟩
    rw [hva] at hv
    obtain rfl := LLBCVal.int.inj hv
    ipureintro; exact hmv
  · iintro %hmv
    have hrep := _root_.Aeneas.HiRel.UScalar.toMiniIntType_canRepresent hal a
    iexists (.int a.val)
    isplitr; · ipureintro; exact ⟨a.val, rfl, hmv, hrep⟩
    isplitr; · ipureintro; exact ⟨.Int a.val, a.val, rfl, rfl, hrep⟩
    ipureintro; rfl

@[reducible] private def iScalarHiSpec (pc : ProgCtx T) (ity : MiniRust.LLBC.IntTy) (al : Align)
    (hsz : Target.validSize T (IntTy.toMiniIntType T ity).size = true)
    (hal : (IntTy.toMiniIntType T ity).align? T = some al) : PrimHiSpec T GF pc where
  HiTy := _root_.Aeneas.Std.IScalar ((Target.ptrSize T).bytesNat * 8) ity
  rty := intResolvedTy (IntTy.toMiniIntType T ity) al
  hwf := intResolvedTy_wf pc (IntTy.toMiniIntType T ity) al hsz hal
  hns := rfl
  noSafePtrs := by simp [intResolvedTy, Ty.hasNoSafePtrs]
  P v mv := ∃ n : Int, v = .int n ∧ mv = .Int n ∧ (IntTy.toMiniIntType T ity).canRepresent n = true
  hValid := by
    rintro v mv ⟨n, rfl, rfl, hrep⟩
    simp only [intResolvedTy, val_valid]
    ipureintro; exact hrep
  hShare := by rintro v mv ⟨n, rfl, rfl, _⟩; exact ShareRel.int n
  ownRel a v := iprop(⌜v = .int a.val⌝)
  ownRel_wf _ v := by
    iintro %hv; subst hv; ipureintro
    simp [LLBCVal.hasNoOuterAdt, LLBCVal.hasNoOuterUnsafeCell]
  ownRel_persistent _ _ := inferInstance

/-- Layer-2 `HiTyRel` for signed machine integers `IScalar ((Target.ptrSize T).bytesNat * 8) ity`. -/
def iScalarHiTyRel (pc : ProgCtx T) (ity : MiniRust.LLBC.IntTy) (al : Align)
    (hsz : Target.validSize T (IntTy.toMiniIntType T ity).size = true)
    (hal : (IntTy.toMiniIntType T ity).align? T = some al) :
    HiTyRel T GF Eff pc :=
  mkPrimHiTyRelOfSpec (iScalarHiSpec pc ity al hsz hal)

instance instHiPureDropIScalarHiTyRel (pc : ProgCtx T) (ity : MiniRust.LLBC.IntTy) (al : Align)
    (hsz : Target.validSize T (IntTy.toMiniIntType T ity).size = true)
    (hal : (IntTy.toMiniIntType T ity).align? T = some al) :
    HiPureDrop (iScalarHiTyRel (GF := GF) (Eff := Eff) pc ity al hsz hal) :=
  mkPrimHiTyRelOfSpec_hiPureDrop (iScalarHiSpec pc ity al hsz hal)

instance instHiCopyIScalarHiTyRel (pc : ProgCtx T) (ity : MiniRust.LLBC.IntTy) (al : Align)
    (hsz : Target.validSize T (IntTy.toMiniIntType T ity).size = true)
    (hal : (IntTy.toMiniIntType T ity).align? T = some al) :
    HiCopy (iScalarHiTyRel (GF := GF) (Eff := Eff) pc ity al hsz hal) :=
  mkPrimHiTyRelOfSpec_hiCopy (iScalarHiSpec pc ity al hsz hal)

instance instHiSendIScalarHiTyRel (pc : ProgCtx T) (ity : MiniRust.LLBC.IntTy) (al : Align)
    (hsz : Target.validSize T (IntTy.toMiniIntType T ity).size = true)
    (hal : (IntTy.toMiniIntType T ity).align? T = some al) :
    HiSend (iScalarHiTyRel (GF := GF) (Eff := Eff) pc ity al hsz hal) :=
  mkPrimHiTyRelOfSpec_hiSend (iScalarHiSpec pc ity al hsz hal)

instance instHiSyncIScalarHiTyRel (pc : ProgCtx T) (ity : MiniRust.LLBC.IntTy) (al : Align)
    (hsz : Target.validSize T (IntTy.toMiniIntType T ity).size = true)
    (hal : (IntTy.toMiniIntType T ity).align? T = some al) :
    HiSync (iScalarHiTyRel (GF := GF) (Eff := Eff) pc ity al hsz hal) :=
  mkPrimHiTyRelOfSpec_hiSync (iScalarHiSpec pc ity al hsz hal)

instance instHiAgreeIScalarHiTyRel (pc : ProgCtx T) (ity : MiniRust.LLBC.IntTy) (al : Align)
    (hsz : Target.validSize T (IntTy.toMiniIntType T ity).size = true)
    (hal : (IntTy.toMiniIntType T ity).align? T = some al) :
    HiAgree (iScalarHiTyRel (GF := GF) (Eff := Eff) pc ity al hsz hal) :=
  mkPrimHiTyRelOfSpec_hiAgree (iScalarHiSpec pc ity al hsz hal)
    (fun a₁ a₂ v => by
      iintro %h1 %h2
      rw [h1] at h2
      ipureintro
      exact (_root_.Aeneas.Std.IScalar.eq_iff_val_eq a₁ a₂).mpr (LLBCVal.int.inj h2))

@[simp] theorem iScalarHiTyRel_resolvedTy (pc : ProgCtx T) (ity : MiniRust.LLBC.IntTy) (al : Align)
    (hsz : Target.validSize T (IntTy.toMiniIntType T ity).size = true)
    (hal : (IntTy.toMiniIntType T ity).align? T = some al) :
    (iScalarHiTyRel (GF := GF) (Eff := Eff) pc ity al hsz hal).semInterp.resolvedTy =
      intResolvedTy (IntTy.toMiniIntType T ity) al := rfl

@[simp] theorem iScalarHiTyRel_ownRel (pc : ProgCtx T) (ity : MiniRust.LLBC.IntTy) (al : Align)
    (hsz : Target.validSize T (IntTy.toMiniIntType T ity).size = true)
    (hal : (IntTy.toMiniIntType T ity).align? T = some al)
    (γt : LLBCThreadId) (a : _root_.Aeneas.Std.IScalar ((Target.ptrSize T).bytesNat * 8) ity)
    (v : LLBCVal) :
    (iScalarHiTyRel (GF := GF) (Eff := Eff) pc ity al hsz hal).ownRel γt a v =
      iprop(⌜v = .int a.val⌝) := rfl

@[simp] theorem iScalarHiTyRel_shrRel (pc : ProgCtx T) (ity : MiniRust.LLBC.IntTy) (al : Align)
    (hsz : Target.validSize T (IntTy.toMiniIntType T ity).size = true)
    (hal : (IntTy.toMiniIntType T ity).align? T = some al)
    (γt : LLBCThreadId) (q : Qp)
    (a : _root_.Aeneas.Std.IScalar ((Target.ptrSize T).bytesNat * 8) ity)
    (w : Unit) (u : LLBCVal) :
    (iScalarHiTyRel (GF := GF) (Eff := Eff) pc ity al hsz hal).shrRel γt q a w u =
      iprop(⌜u = .int a.val⌝) := rfl

theorem iScalarHiTyRel_hiOwnVal_iff (pc : ProgCtx T) (ity : MiniRust.LLBC.IntTy) (al : Align)
    (hsz : Target.validSize T (IntTy.toMiniIntType T ity).size = true)
    (hal : (IntTy.toMiniIntType T ity).align? T = some al)
    (γt : LLBCThreadId) (a : _root_.Aeneas.Std.IScalar ((Target.ptrSize T).bytesNat * 8) ity)
    (mv : MrValue) :
    (iScalarHiTyRel (GF := GF) (Eff := Eff) pc ity al hsz hal).hiOwnVal γt a mv ⊣⊢@{IProp GF}
      ⌜mv = .Int a.val⌝ := by
  dsimp only [iScalarHiTyRel, iScalarHiSpec, mkPrimHiTyRelOfSpec, mkPureLeafHiTyRel,
    mkNoSafePtrHiTyRel, mkPrimSemTyInterp]
  isplit
  · iintro ⟨%v, ⟨%n, %hv, %hmv, _⟩, _, %hva⟩
    rw [hva] at hv
    obtain rfl := LLBCVal.int.inj hv
    ipureintro; exact hmv
  · iintro %hmv
    have hrep := _root_.Aeneas.HiRel.IScalar.toMiniIntType_canRepresent hal a
    iexists (.int a.val)
    isplitr; · ipureintro; exact ⟨a.val, rfl, hmv, hrep⟩
    isplitr; · ipureintro; exact ⟨.Int a.val, a.val, rfl, rfl, hrep⟩
    ipureintro; rfl

/-! ### 4.5 `fnDefHiTyRel` (`FnDef`) -/

@[reducible] private def fnDefHiSpec (pc : ProgCtx T) : PrimHiSpec T GF pc where
  HiTy := Unit
  rty := unitResolvedTy
  hwf := unitResolvedTy_wf pc
  hns := rfl
  noSafePtrs := by simp [unitResolvedTy, MiniRust.Poly.unitTy, Ty.hasNoSafePtrs, Ty.hasNoSafePtrsFields]
  P v mv := v = .fnDef ∧ mv = .Tuple []
  hValid := by
    rintro v mv ⟨rfl, rfl⟩
    simp only [unitResolvedTy, MiniRust.Poly.unitTy, val_valid, tuple_fields_valid, SpecList.len]
    isplitr
    · ipureintro; rfl
    · itrivial
  hShare := by rintro v mv ⟨rfl, rfl⟩; exact ShareRel.fnDef
  ownRel _ v := iprop(⌜v = .fnDef⌝)
  ownRel_wf _ v := by
    iintro %hv; subst hv; ipureintro
    simp [LLBCVal.hasNoOuterAdt, LLBCVal.hasNoOuterUnsafeCell]
  ownRel_persistent _ _ := inferInstance

/-- Layer-2 `HiTyRel` for zero-sized function-item types `FnDef` (`HiTy := Unit`, `v = .fnDef`). -/
def fnDefHiTyRel (pc : ProgCtx T) : HiTyRel T GF Eff pc :=
  mkPrimHiTyRelOfSpec (fnDefHiSpec pc)

instance instHiPureDropFnDefHiTyRel (pc : ProgCtx T) :
    HiPureDrop (fnDefHiTyRel (GF := GF) (Eff := Eff) pc) :=
  mkPrimHiTyRelOfSpec_hiPureDrop (fnDefHiSpec pc)

instance instHiCopyFnDefHiTyRel (pc : ProgCtx T) :
    HiCopy (fnDefHiTyRel (GF := GF) (Eff := Eff) pc) :=
  mkPrimHiTyRelOfSpec_hiCopy (fnDefHiSpec pc)

instance instHiSendFnDefHiTyRel (pc : ProgCtx T) :
    HiSend (fnDefHiTyRel (GF := GF) (Eff := Eff) pc) :=
  mkPrimHiTyRelOfSpec_hiSend (fnDefHiSpec pc)

instance instHiSyncFnDefHiTyRel (pc : ProgCtx T) :
    HiSync (fnDefHiTyRel (GF := GF) (Eff := Eff) pc) :=
  mkPrimHiTyRelOfSpec_hiSync (fnDefHiSpec pc)

instance instHiAgreeFnDefHiTyRel (pc : ProgCtx T) :
    HiAgree (fnDefHiTyRel (GF := GF) (Eff := Eff) pc) :=
  mkPrimHiTyRelOfSpec_hiAgree (fnDefHiSpec pc)
    (fun () () _ => by iintro _ _; ipureintro; rfl)

@[simp] theorem fnDefHiTyRel_resolvedTy (pc : ProgCtx T) :
    (fnDefHiTyRel (GF := GF) (Eff := Eff) pc).semInterp.resolvedTy = unitResolvedTy := rfl

@[simp] theorem fnDefHiTyRel_ownRel (pc : ProgCtx T) (γt : LLBCThreadId) (a : Unit) (v : LLBCVal) :
    (fnDefHiTyRel (GF := GF) (Eff := Eff) pc).ownRel γt a v = iprop(⌜v = .fnDef⌝) := rfl

@[simp] theorem fnDefHiTyRel_shrRel (pc : ProgCtx T) (γt : LLBCThreadId) (q : Qp)
    (a : Unit) (w : Unit) (u : LLBCVal) :
    (fnDefHiTyRel (GF := GF) (Eff := Eff) pc).shrRel γt q a w u = iprop(⌜u = .fnDef⌝) := rfl

theorem fnDefHiTyRel_hiOwnVal_iff (pc : ProgCtx T) (γt : LLBCThreadId) (a : Unit) (mv : MrValue) :
    (fnDefHiTyRel (GF := GF) (Eff := Eff) pc).hiOwnVal γt a mv ⊣⊢@{IProp GF} ⌜mv = .Tuple []⌝ := by
  dsimp only [fnDefHiTyRel, fnDefHiSpec, mkPrimHiTyRelOfSpec, mkPureLeafHiTyRel,
    mkNoSafePtrHiTyRel, mkPrimSemTyInterp]
  isplit
  · iintro ⟨%v, ⟨%hv, %hmv⟩, _, _⟩
    ipureintro; exact hmv
  · iintro %hmv
    iexists .fnDef
    isplitr; · ipureintro; exact ⟨rfl, hmv⟩
    isplitr; · ipureintro; exact ⟨.Tuple [], rfl, rfl⟩
    ipureintro; rfl

/-! ### 4.6 `rawPtrHiTyRel` (`*const / *mut`) -/

section RawPtrHiTyRel

local instance : Inhabited MrPtr := ⟨⟨⟨0, none⟩, none⟩⟩

@[reducible] private def rawPtrHiSpec (pc : ProgCtx T) (mk : PointerMetaKind)
    (hpt : (PtrType.Raw mk).checkWf T pc.env.prog = .ok () := by rfl) : PrimHiSpec T GF pc where
  HiTy := MrPtr
  rty := rawPtrResolvedTy T mk
  hwf := rawPtrResolvedTy_wf pc mk hpt
  hns := rfl
  noSafePtrs := by cases mk <;> simp [rawPtrResolvedTy, Ty.hasNoSafePtrs, PtrType.safePointee]
  P v mv := ∃ ptr : MrPtr, v = .rawPtr ptr ∧ mv = .Ptr ptr ∧ RawPtrValid T pc.env mk ptr
  hValid := by
    rintro v mv ⟨ptr, rfl, rfl, hvalid⟩
    exact (BI.pure_intro hvalid).trans (val_valid_rawPtr_iff (GF := GF) pc.env mk ptr).mpr
  hShare := by rintro v mv ⟨ptr, rfl, rfl, _⟩; exact ShareRel.rawPtr ptr
  ownRel ptr v := iprop(⌜v = .rawPtr ptr ∧ RawPtrValid T pc.env mk ptr⌝)
  ownRel_wf _ v := by
    iintro ⟨%hv, _⟩; subst hv; ipureintro
    simp [LLBCVal.hasNoOuterAdt, LLBCVal.hasNoOuterUnsafeCell]
  ownRel_persistent _ _ := inferInstance

/-- Layer-2 `HiTyRel` for raw pointers `*const / *mut` with metadata kind `mk`. -/
def rawPtrHiTyRel (pc : ProgCtx T) (mk : PointerMetaKind)
    (hpt : (PtrType.Raw mk).checkWf T pc.env.prog = .ok () := by rfl) :
    HiTyRel T GF Eff pc :=
  mkPrimHiTyRelOfSpec (rawPtrHiSpec pc mk hpt)

instance instHiPureDropRawPtrHiTyRel (pc : ProgCtx T) (mk : PointerMetaKind)
    (hpt : (PtrType.Raw mk).checkWf T pc.env.prog = .ok () := by rfl) :
    HiPureDrop (rawPtrHiTyRel (GF := GF) (Eff := Eff) pc mk hpt) :=
  mkPrimHiTyRelOfSpec_hiPureDrop (rawPtrHiSpec pc mk hpt)

instance instHiCopyRawPtrHiTyRel (pc : ProgCtx T) (mk : PointerMetaKind)
    (hpt : (PtrType.Raw mk).checkWf T pc.env.prog = .ok () := by rfl) :
    HiCopy (rawPtrHiTyRel (GF := GF) (Eff := Eff) pc mk hpt) :=
  mkPrimHiTyRelOfSpec_hiCopy (rawPtrHiSpec pc mk hpt)

instance instHiSendRawPtrHiTyRel (pc : ProgCtx T) (mk : PointerMetaKind)
    (hpt : (PtrType.Raw mk).checkWf T pc.env.prog = .ok () := by rfl) :
    HiSend (rawPtrHiTyRel (GF := GF) (Eff := Eff) pc mk hpt) :=
  mkPrimHiTyRelOfSpec_hiSend (rawPtrHiSpec pc mk hpt)

instance instHiSyncRawPtrHiTyRel (pc : ProgCtx T) (mk : PointerMetaKind)
    (hpt : (PtrType.Raw mk).checkWf T pc.env.prog = .ok () := by rfl) :
    HiSync (rawPtrHiTyRel (GF := GF) (Eff := Eff) pc mk hpt) :=
  mkPrimHiTyRelOfSpec_hiSync (rawPtrHiSpec pc mk hpt)

instance instHiAgreeRawPtrHiTyRel (pc : ProgCtx T) (mk : PointerMetaKind)
    (hpt : (PtrType.Raw mk).checkWf T pc.env.prog = .ok () := by rfl) :
    HiAgree (rawPtrHiTyRel (GF := GF) (Eff := Eff) pc mk hpt) :=
  mkPrimHiTyRelOfSpec_hiAgree (rawPtrHiSpec pc mk hpt)
    (fun ptr₁ ptr₂ v => by
      iintro ⟨%h1, _⟩ ⟨%h2, _⟩
      rw [h1] at h2
      ipureintro
      exact LLBCVal.rawPtr.inj h2)

end RawPtrHiTyRel

@[simp] theorem rawPtrHiTyRel_resolvedTy (pc : ProgCtx T) (mk : PointerMetaKind)
    (hpt : (PtrType.Raw mk).checkWf T pc.env.prog = .ok () := by rfl) :
    (rawPtrHiTyRel (GF := GF) (Eff := Eff) pc mk hpt).semInterp.resolvedTy =
      rawPtrResolvedTy T mk := rfl

@[simp] theorem rawPtrHiTyRel_ownRel (pc : ProgCtx T) (mk : PointerMetaKind)
    (hpt : (PtrType.Raw mk).checkWf T pc.env.prog = .ok () := by rfl)
    (γt : LLBCThreadId) (ptr : MrPtr) (v : LLBCVal) :
    (rawPtrHiTyRel (GF := GF) (Eff := Eff) pc mk hpt).ownRel γt ptr v =
      iprop(⌜v = .rawPtr ptr ∧ RawPtrValid T pc.env mk ptr⌝) := rfl

@[simp] theorem rawPtrHiTyRel_shrRel (pc : ProgCtx T) (mk : PointerMetaKind)
    (hpt : (PtrType.Raw mk).checkWf T pc.env.prog = .ok () := by rfl)
    (γt : LLBCThreadId) (q : Qp) (ptr : MrPtr) (w : Unit) (u : LLBCVal) :
    (rawPtrHiTyRel (GF := GF) (Eff := Eff) pc mk hpt).shrRel γt q ptr w u =
      iprop(⌜u = .rawPtr ptr ∧ RawPtrValid T pc.env mk ptr⌝) := rfl

theorem rawPtrHiTyRel_hiOwnVal_iff (pc : ProgCtx T) (mk : PointerMetaKind)
    (hpt : (PtrType.Raw mk).checkWf T pc.env.prog = .ok () := by rfl)
    (γt : LLBCThreadId) (ptr : MrPtr) (mv : MrValue) :
    (rawPtrHiTyRel (GF := GF) (Eff := Eff) pc mk hpt).hiOwnVal γt ptr mv ⊣⊢@{IProp GF}
      iprop(⌜mv = .Ptr ptr⌝ ∗ val_valid T pc.env (.Ptr ptr) (.Ptr (.Raw mk))) := by
  dsimp only [rawPtrHiTyRel, rawPtrHiSpec, mkPrimHiTyRelOfSpec, mkPureLeafHiTyRel,
    mkNoSafePtrHiTyRel, mkPrimSemTyInterp]
  isplit
  · iintro ⟨%v, ⟨%ptr', %hv, %hmv, _⟩, _, %hvp, %hvalid⟩
    rw [hvp] at hv
    obtain rfl := LLBCVal.rawPtr.inj hv
    isplitr; · ipureintro; exact hmv
    iapply (val_valid_rawPtr_iff (GF := GF) pc.env mk ptr).mpr
    ipureintro; exact hvalid
  · iintro ⟨%hmv, Hval⟩
    ihave %hvalid := (val_valid_rawPtr_iff (GF := GF) pc.env mk ptr).mp $$ Hval
    iexists (.rawPtr ptr)
    isplitr; · ipureintro; exact ⟨ptr, rfl, hmv, hvalid⟩
    isplitr; · ipureintro; exact ⟨.Ptr ptr, ptr, rfl, rfl, hvalid⟩
    ipureintro; exact ⟨rfl, hvalid⟩

end ConcretePrimitiveHiTyRels

/-! ## Section 5: Derived `[HiCopy]`, `[HiSend]`, `[HiSync]`, `[HiAgree]`, & Layer-2/3 Transport Laws -/

section DerivedTransportLaws

variable {T : Type} [Target T] {GF : BundledGFunctors} {hlc : HasLC}
  [InvGS_gen hlc GF] [BasicMemGS T GF] [LLBCBaseGS GF]
  {Eff : _root_.ITree.Effect.{0}} {pc : ProgCtx T}

/-! ### 5.1 `[HiCopy]` Duplication & Zero-Change Sharing Laws -/

section CopyLaws

theorem ownRel_dup {H : HiTyRel T GF Eff pc} [HiCopy H]
    (γt : LLBCThreadId) (a : H.HiTy) (v : LLBCVal) :
    H.ownRel γt a v ⊢@{IProp GF} H.ownRel γt a v ∗ H.ownRel γt a v :=
  HiCopy.ownRel_dup γt a v

theorem hiOwnVal_dup {H : HiTyRel T GF Eff pc} [HiCopy H]
    (γt : LLBCThreadId) (a : H.HiTy) (mv : MrValue) :
    H.hiOwnVal γt a mv ⊢@{IProp GF} H.hiOwnVal γt a mv ∗ H.hiOwnVal γt a mv :=
  HiCopy.hiOwnVal_dup γt a mv

/-- Duplicate the persistent Layer-2 `ownRel` out of `H.ownHiPlace` for `[HiCopy H]`. -/
theorem copy_ownHiPlace {H : HiTyRel T GF Eff pc} [HiCopy H]
    (γt : LLBCThreadId) (p : MrPlace) (a : H.HiTy) (v : LLBCVal) :
    H.ownHiPlace γt p a v ⊢@{IProp GF} H.ownRel γt a v ∗ H.ownHiPlace γt p a v := by
  unfold HiTyRel.ownHiPlace
  iintro ⟨#Hown, Hpl⟩
  isplitr; · iexact Hown
  iframe Hown Hpl

/-- Extract decoded `mv`, `val_valid`, persistent `hiOwnVal`, and a write-back wand to
    `ownHiPlace` from `H.ownHiPlace` for a sized `[HiCopy H]` type. -/
theorem copy_ownHiPlace_load {H : HiTyRel T GF Eff pc} [HiCopy H]
    (γt : LLBCThreadId) (p : MrPlace) (a : H.HiTy) (v : LLBCVal) (E : CoPset)
    (hsized : H.semInterp.resolvedTy.pointee.layout.isSized = true)
    (hsub : ↑syncN ⊆ E) :
    H.ownHiPlace γt p a v ⊢@{IProp GF}
      ∃ mv, live_place_pts T pc.env p (.own 1) mv H.semInterp.resolvedTy.ty ∗
        val_valid T pc.env mv H.semInterp.resolvedTy.ty ∗
        H.hiOwnVal γt a mv ∗
        (live_place_pts T pc.env p (.own 1) mv H.semInterp.resolvedTy.ty -∗
          |={E}=> ∃ v', H.ownHiPlace γt p a v') := by
  iintro Hhi
  icases H.hi_load_val_hiPlace γt p a v hsized $$ Hhi with ⟨%mv, Hpts, #Hval, #Hmv⟩
  iexists mv
  isplitl [Hpts]; · iexact Hpts
  isplitr; · iexact Hval
  isplitr; · iexact Hmv
  iintro Hpts'
  iapply H.hi_store_val_hiPlace γt p a mv E hsized hsub
  iframe Hpts' Hmv

/-- Load `mv` while keeping a persistent `H.hiOwnVal γt a mv` copy when `[HiCopy H]`. -/
theorem hi_load_val_hiPlace_dup {H : HiTyRel T GF Eff pc} [HiCopy H]
    (γt : LLBCThreadId) (p : MrPlace) (a : H.HiTy) (v : LLBCVal)
    (hsized : H.semInterp.resolvedTy.pointee.layout.isSized = true) :
    H.ownHiPlace γt p a v ⊢@{IProp GF}
      ∃ mv, live_place_pts T pc.env p (.own 1) mv H.semInterp.resolvedTy.ty ∗
        val_valid T pc.env mv H.semInterp.resolvedTy.ty ∗
        H.hiOwnVal γt a mv ∗ H.hiOwnVal γt a mv := by
  iintro Hhi
  icases H.hi_load_val_hiPlace γt p a v hsized $$ Hhi with ⟨%mv, Hpts, #Hval, #Hmv⟩
  iexists mv
  isplitl [Hpts]; · iexact Hpts
  isplitr; · iexact Hval
  isplitr <;> iexact Hmv

/-- Sharing a `[HiCopy H]` value preserves `v` unchanged (`u = v`). -/
theorem hi_share_hiPlace_of_copy {H : HiTyRel T GF Eff pc} [HiCopy H]
    (γt : LLBCThreadId) (p : MrPlace) (a : H.HiTy) (v : LLBCVal) (E F : CoPset)
    (hsub : ↑syncN ⊆ E) :
    H.ownHiPlace γt p a v ∗ NaPool γt F ⊢@{IProp GF}
      |={E}=> ∃ (w : H.ShrWit), H.shrHiPlace γt 1 p a w v ∗ NaPool γt F := by
  iintro ⟨Hhi, Hpool⟩
  icases copy_ownHiPlace γt p a v $$ Hhi with ⟨Hown, Hhi⟩
  icases HiCopy.shareRel_eq_of_ownRel γt a v $$ Hown with %heq_all
  imod (H.hi_share_hiPlace γt p a v E F hsub) $$ [Hhi Hpool] with ⟨%w, %u, %hsh, Hshr, Hpool'⟩
  · iframe Hhi Hpool
  have hu : u = v := heq_all u hsh
  subst hu
  imodintro
  iexists w
  iframe Hshr Hpool'

theorem hi_share_hiPlace_top_of_copy {H : HiTyRel T GF Eff pc} [HiCopy H]
    (γt : LLBCThreadId) (p : MrPlace) (a : H.HiTy) (v : LLBCVal) (F : CoPset) :
    H.ownHiPlace γt p a v ∗ NaPool γt F ⊢@{IProp GF}
      |={⊤}=> ∃ (w : H.ShrWit), H.shrHiPlace γt 1 p a w v ∗ NaPool γt F :=
  hi_share_hiPlace_of_copy γt p a v ⊤ F CoPset.subseteq_top

/-- Unsharing a `[HiCopy H]` value restores `u` unchanged (`v' = u`). -/
theorem hi_unshare_hiPlace_of_copy {H : HiTyRel T GF Eff pc} [HiCopy H]
    (γt : LLBCThreadId) (p : MrPlace) (a : H.HiTy) (w : H.ShrWit) (u : LLBCVal)
    (E F : CoPset) (hsub : H.hiUnshareMask a w u ⊆ E) :
    H.shrHiPlace γt 1 p a w u ∗ NaPool γt F ⊢@{IProp GF}
      |={E}=> H.ownHiPlace γt p a u ∗ NaPool γt F := by
  iintro ⟨Hshr, Hpool⟩
  imod (H.hi_unshare_hiPlace γt p a w u E F hsub) $$ [Hshr Hpool] with ⟨%v', %hsh, Hown, Hpool'⟩
  · iframe Hshr Hpool
  icases copy_ownHiPlace γt p a v' $$ Hown with ⟨Hrel, Hown⟩
  icases HiCopy.ownRel_deepFreeze γt a v' $$ Hrel with %hdf
  have heq : u = v' := ShareRel.eq_of_isDeepFreezeVal_left hsh hdf
  subst heq
  imodintro
  iframe Hown Hpool'

theorem hi_unshare_hiPlace_top_of_copy {H : HiTyRel T GF Eff pc} [HiCopy H]
    (γt : LLBCThreadId) (p : MrPlace) (a : H.HiTy) (w : H.ShrWit) (u : LLBCVal) (F : CoPset) :
    H.shrHiPlace γt 1 p a w u ∗ NaPool γt F ⊢@{IProp GF}
      |={⊤}=> H.ownHiPlace γt p a u ∗ NaPool γt F :=
  hi_unshare_hiPlace_of_copy γt p a w u ⊤ F
    (CoPset.subseteq_trans (H.hiUnshareMask_sub a w u) CoPset.subseteq_top)

end CopyLaws

/-! ### 5.2 `[HiSend]`, `[HiSync]`, `[HiAgree]`, & `[HiPureDrop]` Transport Helpers -/

section SendSyncAgreeLaws

theorem send_ownRel {H : HiTyRel T GF Eff pc} [hs : HiSend H]
    (γt₁ γt₂ : LLBCThreadId) (a : H.HiTy) (v : LLBCVal) :
    H.ownRel γt₁ a v ⊢@{IProp GF} H.ownRel γt₂ a v :=
  hs.ownRel_send γt₁ γt₂ a v

theorem send_ownRel_iff {H : HiTyRel T GF Eff pc} [HiSend H]
    (γt₁ γt₂ : LLBCThreadId) (a : H.HiTy) (v : LLBCVal) :
    H.ownRel γt₁ a v ⊣⊢@{IProp GF} H.ownRel γt₂ a v :=
  HiSend.ownRel_iff γt₁ γt₂ a v

theorem send_hiOwnVal {H : HiTyRel T GF Eff pc} [hs : HiSend H]
    (γt₁ γt₂ : LLBCThreadId) (a : H.HiTy) (mv : MrValue) :
    H.hiOwnVal γt₁ a mv ⊢@{IProp GF} H.hiOwnVal γt₂ a mv :=
  hs.hiOwnVal_send γt₁ γt₂ a mv

theorem send_hiOwnVal_iff {H : HiTyRel T GF Eff pc} [HiSend H]
    (γt₁ γt₂ : LLBCThreadId) (a : H.HiTy) (mv : MrValue) :
    H.hiOwnVal γt₁ a mv ⊣⊢@{IProp GF} H.hiOwnVal γt₂ a mv :=
  HiSend.hiOwnVal_iff γt₁ γt₂ a mv

theorem send_ownHiPlace {H : HiTyRel T GF Eff pc} [HiSend H]
    (γt₁ γt₂ : LLBCThreadId) (p : MrPlace) (a : H.HiTy) (v : LLBCVal) :
    H.ownHiPlace γt₁ p a v ⊢@{IProp GF} H.ownHiPlace γt₂ p a v :=
  HiSend.ownHiPlace γt₁ γt₂ p a v

theorem send_ownHiPlace_iff {H : HiTyRel T GF Eff pc} [HiSend H]
    (γt₁ γt₂ : LLBCThreadId) (p : MrPlace) (a : H.HiTy) (v : LLBCVal) :
    H.ownHiPlace γt₁ p a v ⊣⊢@{IProp GF} H.ownHiPlace γt₂ p a v :=
  HiSend.ownHiPlace_iff γt₁ γt₂ p a v

theorem sync_shrRel {H : HiTyRel T GF Eff pc} [hs : HiSync H]
    (γt₁ γt₂ : LLBCThreadId) (q : Qp) (a : H.HiTy) (w : H.ShrWit) (u : LLBCVal) :
    H.shrRel γt₁ q a w u ⊢@{IProp GF} H.shrRel γt₂ q a w u :=
  hs.shrRel_sync γt₁ γt₂ q a w u

theorem sync_shrRel_iff {H : HiTyRel T GF Eff pc} [HiSync H]
    (γt₁ γt₂ : LLBCThreadId) (q : Qp) (a : H.HiTy) (w : H.ShrWit) (u : LLBCVal) :
    H.shrRel γt₁ q a w u ⊣⊢@{IProp GF} H.shrRel γt₂ q a w u :=
  HiSync.shrRel_iff γt₁ γt₂ q a w u

theorem sync_shrHiPlace {H : HiTyRel T GF Eff pc} [HiSync H]
    (γt₁ γt₂ : LLBCThreadId) (q : Qp) (p : MrPlace) (a : H.HiTy)
    (w : H.ShrWit) (u : LLBCVal) :
    H.shrHiPlace γt₁ q p a w u ⊢@{IProp GF} H.shrHiPlace γt₂ q p a w u :=
  HiSync.shrHiPlace γt₁ γt₂ q p a w u

theorem sync_shrHiPlace_iff {H : HiTyRel T GF Eff pc} [HiSync H]
    (γt₁ γt₂ : LLBCThreadId) (q : Qp) (p : MrPlace) (a : H.HiTy)
    (w : H.ShrWit) (u : LLBCVal) :
    H.shrHiPlace γt₁ q p a w u ⊣⊢@{IProp GF} H.shrHiPlace γt₂ q p a w u :=
  HiSync.shrHiPlace_iff γt₁ γt₂ q p a w u

/-- Split `H.shrHiPlace γt₁ (q₁ + q₂)` across arbitrary target threads `γt₂`, `γt₃`. -/
theorem shrHiPlace_cross_thread_split {H : HiTyRel T GF Eff pc} [HiSync H]
    (γt₁ γt₂ γt₃ : LLBCThreadId) (q₁ q₂ : Qp) (p : MrPlace) (a : H.HiTy)
    (w : H.ShrWit) (u : LLBCVal) :
    H.shrHiPlace γt₁ (q₁ + q₂) p a w u ⊢@{IProp GF}
      H.shrHiPlace γt₂ q₁ p a w u ∗ H.shrHiPlace γt₃ q₂ p a w u := by
  iintro Hshr
  icases (H.shrHiPlace_split γt₁ q₁ q₂ p a w u).mp $$ Hshr with ⟨H1, H2⟩
  isplitl [H1]
  · iapply sync_shrHiPlace γt₁ γt₂ q₁ p a w u $$ H1
  · iapply sync_shrHiPlace γt₁ γt₃ q₂ p a w u $$ H2

theorem ownRel_agree {H : HiTyRel T GF Eff pc} [ha : HiAgree H]
    (γt : LLBCThreadId) (a₁ a₂ : H.HiTy) (v : LLBCVal) :
    H.ownRel γt a₁ v -∗ H.ownRel γt a₂ v -∗ (⌜a₁ = a₂⌝ : IProp GF) :=
  ha.ownRel_agree γt a₁ a₂ v

theorem shrRel_agree {H : HiTyRel T GF Eff pc} [ha : HiAgree H]
    (γt : LLBCThreadId) (q₁ q₂ : Qp) (a₁ a₂ : H.HiTy) (w₁ w₂ : H.ShrWit) (u : LLBCVal) :
    H.shrRel γt q₁ a₁ w₁ u -∗ H.shrRel γt q₂ a₂ w₂ u -∗ (⌜a₁ = a₂⌝ : IProp GF) :=
  ha.shrRel_agree γt q₁ q₂ a₁ a₂ w₁ w₂ u

theorem ownHiPlace_agree {H : HiTyRel T GF Eff pc} [HiAgree H]
    (γt : LLBCThreadId) (p₁ p₂ : MrPlace) (a₁ a₂ : H.HiTy) (v : LLBCVal) :
    H.ownHiPlace γt p₁ a₁ v -∗ H.ownHiPlace γt p₂ a₂ v -∗ (⌜a₁ = a₂⌝ : IProp GF) :=
  HiAgree.ownHiPlace_agree γt p₁ p₂ a₁ a₂ v

theorem shrHiPlace_agree {H : HiTyRel T GF Eff pc} [HiAgree H]
    (γt : LLBCThreadId) (q₁ q₂ : Qp) (p₁ p₂ : MrPlace) (a₁ a₂ : H.HiTy)
    (w₁ w₂ : H.ShrWit) (u : LLBCVal) :
    H.shrHiPlace γt q₁ p₁ a₁ w₁ u -∗ H.shrHiPlace γt q₂ p₂ a₂ w₂ u -∗
      (⌜a₁ = a₂⌝ : IProp GF) :=
  HiAgree.shrHiPlace_agree γt q₁ q₂ p₁ p₂ a₁ a₂ w₁ w₂ u

theorem pureDrop_dropItree {H : HiTyRel T GF Eff pc} [hd : HiPureDrop H] (a : H.HiTy) :
    H.dropItree a = pure () :=
  hd.dropItree_eq a

end SendSyncAgreeLaws

/-! ### 5.3 General `HiTyRel` Structural & Mask-Convenience Helpers -/

section GeneralHiTyRelLaws

theorem ownHiPlace_isUnshared (H : HiTyRel T GF Eff pc) (γt : LLBCThreadId)
    (p : MrPlace) (a : H.HiTy) (v : LLBCVal) :
    H.ownHiPlace γt p a v ⊢@{IProp GF} ⌜v.isUnshared = true⌝ := by
  iintro Hhi
  icases H.ownHiPlace_wf γt p a v $$ Hhi with %hwf
  ipureintro; exact hwf.1

theorem ownHiPlace_hasNoLoans (H : HiTyRel T GF Eff pc) (γt : LLBCThreadId)
    (p : MrPlace) (a : H.HiTy) (v : LLBCVal) :
    H.ownHiPlace γt p a v ⊢@{IProp GF} ⌜v.hasNoLoans = true⌝ := by
  iintro Hhi
  icases H.ownHiPlace_wf γt p a v $$ Hhi with %hwf
  ipureintro; exact hwf.2.1

theorem ownHiPlace_hasNoBot (H : HiTyRel T GF Eff pc) (γt : LLBCThreadId)
    (p : MrPlace) (a : H.HiTy) (v : LLBCVal) :
    H.ownHiPlace γt p a v ⊢@{IProp GF} ⌜v.hasNoBot = true⌝ := by
  iintro Hhi
  icases H.ownHiPlace_wf γt p a v $$ Hhi with %hwf
  ipureintro; exact hwf.2.2.1

theorem ownHiPlace_hasNoOuterAdt (H : HiTyRel T GF Eff pc) (γt : LLBCThreadId)
    (p : MrPlace) (a : H.HiTy) (v : LLBCVal) :
    H.ownHiPlace γt p a v ⊢@{IProp GF} ⌜v.hasNoOuterAdt = true⌝ := by
  iintro Hhi
  icases H.ownHiPlace_wf γt p a v $$ Hhi with %hwf
  ipureintro; exact hwf.2.2.2

theorem ownHiPlace_hasOuterLoan_false (H : HiTyRel T GF Eff pc) (γt : LLBCThreadId)
    (p : MrPlace) (a : H.HiTy) (v : LLBCVal) :
    H.ownHiPlace γt p a v ⊢@{IProp GF} ⌜v.hasOuterLoan = false⌝ := by
  iintro Hhi
  icases ownHiPlace_hasNoLoans H γt p a v $$ Hhi with %hloans
  ipureintro; exact LLBCVal.hasOuterLoan_eq_false_of_hasNoLoans hloans

theorem shrHiPlace_hasNoLoans (H : HiTyRel T GF Eff pc) (γt : LLBCThreadId)
    (q : Qp) (p : MrPlace) (a : H.HiTy) (w : H.ShrWit) (u : LLBCVal) :
    H.shrHiPlace γt q p a w u ⊢@{IProp GF} ⌜u.hasNoLoans = true⌝ := by
  iintro Hhi
  icases H.shrHiPlace_wf γt q p a w u $$ Hhi with %hwf
  ipureintro; exact hwf.1

theorem shrHiPlace_hasNoBot (H : HiTyRel T GF Eff pc) (γt : LLBCThreadId)
    (q : Qp) (p : MrPlace) (a : H.HiTy) (w : H.ShrWit) (u : LLBCVal) :
    H.shrHiPlace γt q p a w u ⊢@{IProp GF} ⌜u.hasNoBot = true⌝ := by
  iintro Hhi
  icases H.shrHiPlace_wf γt q p a w u $$ Hhi with %hwf
  ipureintro; exact hwf.2.1

theorem shrHiPlace_hasNoOuterAdt (H : HiTyRel T GF Eff pc) (γt : LLBCThreadId)
    (q : Qp) (p : MrPlace) (a : H.HiTy) (w : H.ShrWit) (u : LLBCVal) :
    H.shrHiPlace γt q p a w u ⊢@{IProp GF} ⌜u.hasNoOuterAdt = true⌝ := by
  iintro Hhi
  icases H.shrHiPlace_wf γt q p a w u $$ Hhi with %hwf
  ipureintro; exact hwf.2.2

theorem shrHiPlace_hasOuterLoan_false (H : HiTyRel T GF Eff pc) (γt : LLBCThreadId)
    (q : Qp) (p : MrPlace) (a : H.HiTy) (w : H.ShrWit) (u : LLBCVal) :
    H.shrHiPlace γt q p a w u ⊢@{IProp GF} ⌜u.hasOuterLoan = false⌝ := by
  iintro Hhi
  icases shrHiPlace_hasNoLoans H γt q p a w u $$ Hhi with %hloans
  ipureintro; exact LLBCVal.hasOuterLoan_eq_false_of_hasNoLoans hloans

theorem hi_store_val_top (H : HiTyRel T GF Eff pc) (γt : LLBCThreadId) (p' : MrPlace)
    (a : H.HiTy) (mv : MrValue)
    (hsized : H.semInterp.resolvedTy.pointee.layout.isSized = true) :
    live_place_pts T pc.env p' (.own 1) mv H.semInterp.resolvedTy.ty ∗
      H.hiOwnVal γt a mv ⊢@{IProp GF}
      |={⊤}=> ∃ v', H.ownRel γt a v' ∗ H.semInterp.ownPlace γt p' v' :=
  H.hi_store_val γt p' a mv ⊤ hsized CoPset.subseteq_top

theorem hi_store_val_hiPlace_top (H : HiTyRel T GF Eff pc) (γt : LLBCThreadId) (p' : MrPlace)
    (a : H.HiTy) (mv : MrValue)
    (hsized : H.semInterp.resolvedTy.pointee.layout.isSized = true) :
    live_place_pts T pc.env p' (.own 1) mv H.semInterp.resolvedTy.ty ∗
      H.hiOwnVal γt a mv ⊢@{IProp GF}
      |={⊤}=> ∃ v', H.ownHiPlace γt p' a v' :=
  H.hi_store_val_hiPlace γt p' a mv ⊤ hsized CoPset.subseteq_top

theorem hi_check_deref_top (H : HiTyRel T GF Eff pc)
    [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF]
    (SpawnOblig : ThreadId → Thread (BasicMem T) → IProp GF)
    (tid : ThreadId) (mv : MrValue) :
    H.hiDerefTok mv ⊢@{IProp GF}
      WPi (embedLangStep tid (pc.env.checkValueDerefLang mv H.semInterp.resolvedTy.ty).run) @>
        langH T SpawnOblig NoErrPost; ⊤ {{ fun () => H.hiDerefTok mv }} :=
  H.hi_check_deref SpawnOblig ⊤ tid mv

theorem hiOwnVal_check_deref_top (H : HiTyRel T GF Eff pc)
    [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF]
    (SpawnOblig : ThreadId → Thread (BasicMem T) → IProp GF)
    (tid : ThreadId) (γt : LLBCThreadId) (a : H.HiTy) (mv : MrValue) :
    H.hiOwnVal γt a mv ⊢@{IProp GF}
      WPi (embedLangStep tid (pc.env.checkValueDerefLang mv H.semInterp.resolvedTy.ty).run) @>
        langH T SpawnOblig NoErrPost; ⊤ {{ fun () => H.hiOwnVal γt a mv }} :=
  H.hiOwnVal_check_deref SpawnOblig ⊤ tid γt a mv

end GeneralHiTyRelLaws

end DerivedTransportLaws

end Aeneas.HiRel
